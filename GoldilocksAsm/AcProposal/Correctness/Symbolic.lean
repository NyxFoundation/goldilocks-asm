module

public import GoldilocksAsm.AcProposal.Program
public import GoldilocksAsm.AcProposal.Correctness.Model
public import GoldilocksAsm.Common.Ac.Subroutines.Parts
public import GoldilocksAsm.Common.Ac.Subroutines.SlotStart
public import GoldilocksAsm.Common.Ac.Subroutines.BlockTable
public import GoldilocksAsm.Common.Ac.Subroutines.Slot
public import GoldilocksAsm.Common.Ac.Subroutines.Locks
public import GoldilocksAsm.Common.Ac.Subroutines.ViewFill
public import GoldilocksAsm.Common.Ac.Subroutines.PoolView
public import GoldilocksAsm.Common.Ac.Subroutines.Unlock
public import GoldilocksAsm.Common.Ac.Subroutines.HeadWalk
public import GoldilocksAsm.Common.Machine.StackFrame
import Kraken.X64.Sep

/-! # The execution of `ac_proposal`

`acProposal_exec` runs the instructions of the procedure of `ac_proposal` (`acProposalCode`,
`AcProposal/Program.lean`) in kraken's x86-64 semantics (`step1`), from its entry to the return
address, in any program that has them and the subroutines they call. The proof follows the program:
the checks on the time and the slot (`Common/Ac/Subroutines/SlotStart.lean`), the subroutines one
after the other (`Common/Ac/Subroutines/`), and the loop that writes the payload. Nothing in this
file defines how an instruction executes. -/

public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks
open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

-- The labels of the program are looked up directive by directive.
set_option maxRecDepth 100000

private instance : Std.Associative (sep (key := BitVec 64) (value := UInt8)) := ⟨sep_assoc⟩

private instance : Std.Commutative (sep (key := BitVec 64) (value := UInt8)) := ⟨sep_comm⟩

/-- The payload first, from the order of a call with tables. -/
private theorem out_first (B T S W X : Mem 64 → Prop) :
    (B ⋆ (T ⋆ (S ⋆ (W ⋆ X)))) = W ⋆ (B ⋆ (T ⋆ (S ⋆ X))) := by ac_rfl

/-- The bit 0 of the flags of a vote of a view table: whether it is in the support. -/
private theorem flags_support (a b c : Bool) :
    flagsOf a b c &&& 1#64 = if a then 1#64 else 0#64 := by
  cases a <;> cases b <;> cases c <;> decide

/-- The current slot after the move is the slot of the call. -/
private theorem MovedTo.slot {B B' : List UInt8} {σ : BitVec 64} (h : MovedTo B B' σ) :
    qwordAt B' 788679 = σ := by
  rcases h with ⟨e, rfl⟩ | ⟨-, h⟩
  · exact e.symm
  · exact h.slot

/-- The saved registers first, with the payload after the concrete state. -/
private theorem to_setup (S T U B W X : Mem 64 → Prop) :
    (U ⋆ (S ⋆ (T ⋆ (B ⋆ (W ⋆ X))))) = B ⋆ (T ⋆ (S ⋆ (W ⋆ (U ⋆ X)))) := by ac_rfl

/-- **What a call returns**, for the time `t` and the slot `σ`: 0, with the concrete state and the
payload as they were, when the checks reject; else the current slot has moved, and the call returns
1, with the payload as it was, for a node that has not joined, and 2 for one that has, with the root
of the block at the end of the walk in `rdx` and the votes of the pool in the payload. The view
table of the call has the votes `poolViewValue` of the whole pool, the walk goes through the viable
tree `c` from the anchor `d` of the locks unlocked against that view. -/
@[expose] def ProposalOutcome (Δ κ n committee : Nat) (B B' W W' : List UInt8)
    (t σ rax rdx : BitVec 64) : Prop :=
  (rax = 0#64 ∧ B' = B ∧ W' = W ∧
    ¬ SlotPasses Δ κ (qwordAt B acAt).toNat t.toNat σ.toNat) ∨
  (SlotPasses Δ κ (qwordAt B acAt).toNat t.toNat σ.toNat ∧ MovedTo B B' σ ∧
    ((rax = 1#64 ∧ W' = W ∧ ¬ JoinedAt Δ B' σ.toNat) ∨
     (rax = 2#64 ∧ JoinedAt Δ B' σ.toNat ∧
       ∃ c d, BlockSet B' c (ViableAt B') ∧
         IsAnchor n B' (unlockedLocks n committee B' (poolViewValue n B' σ 0#64 0#64 3#64)
           (lockItems B') 1#64 σ) σ.toNat d ∧
         rdx = qwordAt B' (102 + 49167 *
           headIndex B' (poolViewValue n B' σ 0#64 0#64 3#64) c σ d) ∧
         PayloadHolds (payloadList n B' (poolViewValue n B' σ 0#64 0#64 3#64) σ) (σ - 1#64) W W')))

section
variable {P : Program} [layout : WellFormedLayout P] {post : MachineState → Prop} {b : Nat}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

set_option maxHeartbeats 2000000 in
/-- The end of the procedure for a node that has joined, from the parent on: the payload gets the
votes of the pool of the slot before, each with the support flag of its vote of the view table. -/
private theorem payload_run {Δ κ n : Nat} (hn : n < 2 ^ 64)
    (hQ : HasAt P (acProposalCode Δ κ n) b) {s : MachineData} {g : Reg64s} {f : StatusFlags}
    {m : Mem 64} {B T S W : List UInt8} {p q w o : BitVec 64} {X : Mem 64 → Prop} {k : Nat}
    {V : List ViewVote} {σ r : BitVec 64}
    (h : Setup p q w (Eq (W.At o) ⋆ X) g m B T S k) (hW : W.length = 520)
    (hV : ViewTable B T V) (hS : Sealed T V) (hN : (qwordAt B 788680).toNat ≤ 16)
    (hfound : σ ≠ 0#64 → ∀ i, i < (qwordAt B 788680).toNat →
      (qwordAt B (788681 + 3 * i)).toNat < n →
      viewIdx V (qwordAt B (788681 + 3 * i)) (qwordAt B (788682 + 3 * i)) < V.length)
    (hbx : g.get64 .rbx = σ) (hbp : g.get64 .rbp = o) (h12 : g.get64 .r12 = r)
    (done : ∀ g' f' m' W', Keeps (.rbx :: lockRegs) g g' →
      Setup p q w (Eq (W'.At o) ⋆ X) g' m' B T S k → g'.get64 .rax = 2#64 →
      g'.get64 .rdx = r → PayloadHolds (payloadList n B V σ) (σ - 1#64) W W' →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 107)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf (b + 60)⟩ := by
  have hBl := h.stateLength
  have hTl := hV.length
  have hVf := hV.fits
  have hTle := h.tableLe
  have setup : ∀ {g' : Reg64s} {m' : Mem 64} {W' : List UInt8}, Keeps (.rbx :: lockRegs) g g' →
      (m' =⋆ Eq (W'.At o) ⋆ (Eq (B.At p) ⋆ (Eq (T.At q) ⋆ (Eq (S.At w) ⋆ X)))) →
      Setup p q w (Eq (W'.At o) ⋆ X) g' m' B T S k := fun hg hm' =>
    { h with
      mem := by rw [out_first]; exact hm'
      rdi := (hg .rdi (by decide)).trans h.rdi
      rsi := (hg .rsi (by decide)).trans h.rsi
      rsp := (hg .rsp (by decide)).trans h.rsp }
  -- From `.LacProposalDone` on.
  have done_ : ∀ g' f' m' W', Keeps (.rbx :: lockRegs) g g' →
      (m' =⋆ Eq (W'.At o) ⋆ (Eq (B.At p) ⋆ (Eq (T.At q) ⋆ (Eq (S.At w) ⋆ X)))) →
      PayloadHolds (payloadList n B V σ) (σ - 1#64) W W' →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 100)⟩ := by
    intro g' f' m' W' hg hm' hw
    refine label_step (hQ.code 100 _ rfl) (const_step (hQ.code 101 _ rfl) (c := 2#64) rfl
      (mov_step (hQ.code 102 _ rfl) (reads_reg ((get64_set64_ne _ _ (by decide)).trans
        ((hg .r12 (by decide)).trans h12))) (jump_step _ (hQ.code 103 _ rfl) (hQ.label _ 107 rfl)
        ?_)))
    exact done _ _ _ W' ((hg.set (by decide) _).set (by decide) _)
      (setup ((hg.set (by decide) _).set (by decide) _) hm')
      ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (get64_set64_self _ _ _) hw
  have hmW := h.mem
  rw [out_first] at hmW
  refine clear_step (hQ.code 60 _ rfl) fun f0 => store_step 0 (hQ.code 61 _ rfl) hmW (by omega)
    (by omega) (addr_of ((get64_set64_ne _ _ (by decide)).trans hbp) rfl) (get64_set64_self _ _ _)
    fun m1 hm1 => ?_
  have hw1 : PayloadHolds [] (σ - 1#64) W (setQword W 0 0#64) := PayloadHolds.nil (by omega)
  generalize setQword W 0 0#64 = W1 at hm1 hw1
  refine test_step (hQ.code 62 _ rfl) ((get64_set64_ne _ _ (by decide)).trans hbx) fun f1 hz =>
    jz_step _ (hQ.code 63 _ rfl) (hQ.label _ 100 rfl) hz (fun h0 => ?_) fun h0 => ?_
  · exact done_ _ _ _ W1 (by keeps_set) hm1 (by
      unfold payloadList; rw [ite_eq_left h0]; exact hw1)
  have hL : payloadList n B V σ = payloadItems n B V (qwordAt B 788680).toNat := by
    unfold payloadList; rw [ite_eq_right h0]
  rw [hL] at done_
  have hfound' := hfound h0
  refine dec_step (hQ.code 64 _ rfl) (v := σ - 1#64)
    (by rw [get64_set64_ne _ _ (by decide), hbx]) fun f2 _ =>
    lea_step (hQ.code 65 _ rfl) (v := o + BitVec.ofNat 64 (8 * 1))
      (addr_of ((get64_set64_ne _ _ (by decide)).trans
        ((get64_set64_ne _ _ (by decide)).trans hbp)) rfl)
      (clear_step (hQ.code 66 _ rfl) fun f3 => clear_step (hQ.code 67 _ rfl) fun f4 => ?_)
  refine regs_named fun g2 e2 => ?_
  have hk2 : Keeps (.rbx :: lockRegs) g g2 := by rw [e2]; keeps_set
  have hbx2 : g2.get64 .rbx = σ - 1#64 := by rw [e2]; reg_read
  have h92 : g2.get64 .r9 = o + BitVec.ofNat 64 (8 * 1) := by rw [e2]; reg_read
  have h102 : g2.get64 .r10 = 0#64 := by rw [e2]; reg_read
  have h112 : g2.get64 .r11 = 0#64 := by rw [e2]; reg_read
  clear e2
  -- The loop over the votes of the pool.
  have loop : ∀ e i g' f' m' W', i + e = (qwordAt B 788680).toNat →
      Keeps (.rbx :: lockRegs) g g' →
      (m' =⋆ Eq (W'.At o) ⋆ (Eq (B.At p) ⋆ (Eq (T.At q) ⋆ (Eq (S.At w) ⋆ X)))) →
      g'.get64 .rbx = σ - 1#64 → g'.get64 .r10 = BitVec.ofNat 64 i →
      g'.get64 .r11 = BitVec.ofNat 64 (3 * i) →
      g'.get64 .r9 = o + BitVec.ofNat 64 (8 * (1 + 4 * (payloadItems n B V i).length)) →
      PayloadHolds (payloadItems n B V i) (σ - 1#64) W W' →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 68)⟩ := by
    intro e
    induction e with
    | zero =>
      intro i g' f' m' W' hi hg hm' hbx' h10 h11 h9 hw
      have hmB := (setup hg hm').mem
      refine label_step (hQ.code 68 _ rfl) (compare_step (hQ.code 69 _ rfl) (reads_reg h10)
        (reads_mem 788680 hmB (by omega) (by omega)
          (addr_of ((hg .rdi (by decide)).trans h.rdi) rfl) rfl) fun f1 _ hcf =>
        jae_step _ (hQ.code 70 _ rfl) (hQ.label _ 100 rfl) hcf (fun _ => ?_) fun hlt => ?_)
      · rw [show i = (qwordAt B 788680).toNat by omega] at hw
        exact done_ _ _ _ W' hg hm' hw
      · rw [toNat_small (by omega)] at hlt; omega
    | succ e ih =>
      intro i g' f' m' W' hi hg hm' hbx' h10 h11 h9 hw
      have hmB := (setup hg hm').mem
      have hmT := (setup hg hm').table
      have hdi' : g'.get64 .rdi = p := (hg .rdi (by decide)).trans h.rdi
      have hsi' : g'.get64 .rsi = q := (hg .rsi (by decide)).trans h.rsi
      have hbp' : g'.get64 .rbp = o := (hg .rbp (by decide)).trans hbp
      have hiN : i < (qwordAt B 788680).toNat := by omega
      have hWl := hw.length
      have hlenle := length_payloadItems n B V i
      -- From `.LacProposalNext` on.
      have next : ∀ g'' f'' m'' W'', Keeps (.rbx :: lockRegs) g g'' →
          (m'' =⋆ Eq (W''.At o) ⋆ (Eq (B.At p) ⋆ (Eq (T.At q) ⋆ (Eq (S.At w) ⋆ X)))) →
          g''.get64 .rbx = σ - 1#64 → g''.get64 .r10 = BitVec.ofNat 64 i →
          g''.get64 .r11 = BitVec.ofNat 64 (3 * i) →
          g''.get64 .r9 =
            o + BitVec.ofNat 64 (8 * (1 + 4 * (payloadItems n B V (i + 1)).length)) →
          PayloadHolds (payloadItems n B V (i + 1)) (σ - 1#64) W W'' →
          Runs ⟨stateOf s g'' f'' m'', (exe).addrOf (b + 96)⟩ := by
        intro g'' f'' m'' W'' hg'' hm'' hb'' h10'' h11'' h9'' hw''
        refine label_step (hQ.code 96 _ rfl) (inc_step (hQ.code 97 _ rfl)
          (v := BitVec.ofNat 64 (i + 1)) (by rw [h10'']; exact ofNat_succ i) fun fa =>
          add_const_step (hQ.code 98 _ rfl) (w := BitVec.ofNat 64 (3 * (i + 1)))
            (by
              rw [get64_set64_ne _ _ (by decide), h11'']
              exact (BitVec.ofNat_add (3 * i) 3).symm)
            fun fb => jump_step _ (hQ.code 99 _ rfl) (hQ.label _ 68 rfl) ?_)
        exact ih (i + 1) _ _ _ W'' (by omega) ((hg''.set (by decide) _).set (by decide) _) hm''
          ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hb''))
          ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
          (get64_set64_self _ _ _)
          ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h9''))
          hw''
      refine label_step (hQ.code 68 _ rfl) (compare_step (hQ.code 69 _ rfl) (reads_reg h10)
        (reads_mem 788680 hmB (by omega) (by omega) (addr_of hdi' rfl) rfl) fun f1 _ hcf =>
        jae_step _ (hQ.code 70 _ rfl) (hQ.label _ 100 rfl) hcf (fun hge => ?_) fun _ => ?_)
      · rw [toNat_small (by omega)] at hge; omega
      refine mov_step (hQ.code 71 _ rfl) (v := qwordAt B (788681 + 3 * i))
        (reads_index (788681 + 3 * i) hmB (by omega) (by omega)
          (addr_index (b := 788681) (i := 3 * i) hdi' h11 rfl) rfl)
        (const_step (hQ.code 72 _ rfl) (c := BitVec.ofNat 64 n) Int64.toBitVec_ofNat' ?_)
      have hitem := payloadItems_succ n B V i
      unfold payloadItem at hitem
      have hfi := hfound' i hiN
      generalize qwordAt B (788681 + 3 * i) = v at hitem hfi ⊢
      refine compare_step (hQ.code 73 _ rfl) (reads_reg ((get64_set64_ne _ _ (by decide)).trans
        (get64_set64_self _ _ _))) (reads_reg (get64_set64_self _ _ _)) fun f2 _ hcf2 =>
        jae_step _ (hQ.code 74 _ rfl) (hQ.label _ 96 rfl) hcf2 (fun hge => ?_) fun hvn => ?_
      · rw [toNat_small hn] at hge
        rw [ite_eq_right hge] at hitem
        have hnone : payloadItems n B V (i + 1) = payloadItems n B V i :=
          hitem.trans (List.append_nil _)
        exact next _ _ _ W' ((hg.set (by decide) _).set (by decide) _) hm'
          ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hbx'))
          ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h10))
          ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h11))
          (by
            rw [hnone]
            exact (get64_set64_ne _ _ (by decide)).trans
              ((get64_set64_ne _ _ (by decide)).trans h9))
          (by rw [hnone]; exact hw)
      rw [toNat_small hn] at hvn
      rw [ite_eq_left hvn] at hitem
      have hj0 := hfi hvn
      refine mov_step (hQ.code 75 _ rfl) (v := qwordAt B (788682 + 3 * i))
        (reads_index (788682 + 3 * i) hmB (by omega) (by omega)
          (addr_index (b := 788682) (i := 3 * i)
            ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hdi'))
            ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h11))
            rfl) rfl)
        (lea_step (hQ.code 76 _ rfl) (v := q + BitVec.ofNat 64 (8 * (22 + 4 * 0)))
          (addr_of ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
            ((get64_set64_ne _ _ (by decide)).trans hsi'))) rfl) ?_)
      generalize qwordAt B (788682 + 3 * i) = hd at hitem hj0 ⊢
      obtain ⟨hjv, hjh⟩ := viewIdx_spec hj0
      have hbefore : ∀ j, j < viewIdx V v hd →
          ¬ ((voteAt V j).1 = v ∧ (voteAt V j).2.1 = hd) := fun j hj => viewIdx_before hj
      generalize viewIdx V v hd = j0 at hitem hj0 hjv hjh hbefore
      refine regs_named fun g3 e3 => ?_
      have hk3 : Keeps [.rax, .rcx, .r8] g' g3 := by rw [e3]; keeps_set
      have hax3 : g3.get64 .rax = v := by rw [e3]; reg_read
      have h83 : g3.get64 .r8 = hd := by rw [e3]; reg_read
      have hcx3 : g3.get64 .rcx = q + BitVec.ofNat 64 (8 * (22 + 4 * 0)) := by rw [e3]; reg_read
      clear e3
      -- From `.LacProposalFound` on: the vote is written.
      have found : ∀ g'' f'', Keeps [.rcx] g3 g'' →
          g''.get64 .rcx = q + BitVec.ofNat 64 (8 * (22 + 4 * j0)) →
          Runs ⟨stateOf s g'' f'' m', (exe).addrOf (b + 85)⟩ := by
        intro g4 f4 hk4 hcx4
        obtain ⟨fa, fc, hfl, -, -⟩ := hS j0 hj0
        have hk04 : Keeps [.rax, .rcx, .r8] g' g4 := hk3.trans (hk4.mono (by decide))
        refine label_step (hQ.code 85 _ rfl) (mov_step (hQ.code 86 _ rfl)
          (v := flagsOf (voteAt V j0).2.2 fa fc)
          (reads_mem (22 + 4 * j0 + 3) hmT (by omega) hTle (addr_add hcx4 rfl)
            (by rw [show 22 + 4 * j0 + 3 = 25 + 4 * j0 by omega]; exact hfl))
          (and_step (hQ.code 87 _ rfl) (reads_const (v := 1#64) rfl) (get64_set64_self _ _ _)
            fun f5 => ?_))
        rw [flags_support]
        refine regs_named fun g5 e5 => ?_
        have hk5 : Keeps [.rdx] g4 g5 := by rw [e5]; keeps_set
        have hdx5 : g5.get64 .rdx = if (voteAt V j0).2.2 then 1#64 else 0#64 := by
          rw [e5]; reg_read
        clear e5
        have hk05 : Keeps [.rax, .rcx, .rdx, .r8] g' g5 :=
          (hk04.mono (by decide)).trans (hk5.mono (by decide))
        have h95 : g5.get64 .r9 =
            o + BitVec.ofNat 64 (8 * (1 + 4 * (payloadItems n B V i).length)) :=
          (hk05 .r9 (by decide)).trans h9
        have hax5 : g5.get64 .rax = v :=
          (hk5 .rax (by decide)).trans ((hk4 .rax (by decide)).trans hax3)
        have h85 : g5.get64 .r8 = hd :=
          (hk5 .r8 (by decide)).trans ((hk4 .r8 (by decide)).trans h83)
        have hbx5 : g5.get64 .rbx = σ - 1#64 := (hk05 .rbx (by decide)).trans hbx'
        have hbp5 : g5.get64 .rbp = o := (hk05 .rbp (by decide)).trans hbp'
        have hpush := hw.push (v, hd, (voteAt V j0).2.2) (by omega)
        have hcount := hw.count
        generalize hlen : (payloadItems n B V i).length = len at h95 hpush hcount hlenle
        have l0 : W'.length = 520 := hWl.trans hW
        have l1 := (length_setQword (B := W') (j := 1 + 4 * len) v (by omega)).trans l0
        refine store_step (1 + 4 * len) (hQ.code 88 _ rfl) hm' (by omega) (by omega)
          ((BitVec.add_zero _).trans h95) hax5 fun m5 hm5 => ?_
        have c1 : qwordAt (setQword W' (1 + 4 * len) v) 0 = qwordAt W' 0 :=
          qwordAt_setQword_ne _ (by omega) (by omega)
        generalize setQword W' (1 + 4 * len) v = Wa at hm5 hpush l1 c1
        have l2 := (length_setQword (B := Wa) (j := 2 + 4 * len) (σ - 1#64) (by omega)).trans l1
        refine store_step (2 + 4 * len) (hQ.code 89 _ rfl) hm5 (by omega) (by omega)
          (by rw [show 2 + 4 * len = 1 + 4 * len + 1 by omega]; exact addr_add h95 rfl) hbx5
          fun m6 hm6 => ?_
        have c2 : qwordAt (setQword Wa (2 + 4 * len) (σ - 1#64)) 0 = qwordAt W' 0 :=
          (qwordAt_setQword_ne _ (by omega) (by omega)).trans c1
        generalize setQword Wa (2 + 4 * len) (σ - 1#64) = Wb at hm6 hpush l2 c2
        have l3 := (length_setQword (B := Wb) (j := 3 + 4 * len) hd (by omega)).trans l2
        refine store_step (3 + 4 * len) (hQ.code 90 _ rfl) hm6 (by omega) (by omega)
          (by rw [show 3 + 4 * len = 1 + 4 * len + 2 by omega]; exact addr_add h95 rfl) h85
          fun m7 hm7 => ?_
        have c3 : qwordAt (setQword Wb (3 + 4 * len) hd) 0 = qwordAt W' 0 :=
          (qwordAt_setQword_ne _ (by omega) (by omega)).trans c2
        generalize setQword Wb (3 + 4 * len) hd = Wc at hm7 hpush l3 c3
        have l4 := (length_setQword (B := Wc) (j := 4 + 4 * len)
          (if (voteAt V j0).2.2 then 1#64 else 0#64) (by omega)).trans l3
        refine store_step (4 + 4 * len) (hQ.code 91 _ rfl) hm7 (by omega) (by omega)
          (by rw [show 4 + 4 * len = 1 + 4 * len + 3 by omega]; exact addr_add h95 rfl) hdx5
          fun m8 hm8 => ?_
        have c4 : qwordAt (setQword Wc (4 + 4 * len)
            (if (voteAt V j0).2.2 then 1#64 else 0#64)) 0 = qwordAt W' 0 :=
          (qwordAt_setQword_ne _ (by omega) (by omega)).trans c3
        generalize setQword Wc (4 + 4 * len) (if (voteAt V j0).2.2 then 1#64 else 0#64) = Wd
          at hm8 hpush l4 c4
        refine add_const_step (hQ.code 92 _ rfl)
          (w := o + BitVec.ofNat 64 (8 * (1 + 4 * (len + 1))))
          (by
            rw [h95, show (32 : Int64).toBitVec = BitVec.ofNat 64 (8 * 4) from rfl, add_qwords,
              show 1 + 4 * (len + 1) = 1 + 4 * len + 4 by omega])
          fun f6 => mov_step (hQ.code 93 _ rfl) (v := BitVec.ofNat 64 len)
            (reads_mem 0 hm8 (by omega) (by omega)
              (addr_of ((get64_set64_ne _ _ (by decide)).trans hbp5) rfl) (c4.trans hcount))
            (inc_step (hQ.code 94 _ rfl) (v := BitVec.ofNat 64 (len + 1))
              (by rw [get64_set64_self]; exact ofNat_succ len) fun f7 =>
              store_step 0 (hQ.code 95 _ rfl) hm8 (by omega) (by omega)
                (addr_of ((get64_set64_ne _ _ (by decide)).trans
                  ((get64_set64_ne _ _ (by decide)).trans
                    ((get64_set64_ne _ _ (by decide)).trans hbp5))) rfl)
                (get64_set64_self _ _ _) fun m9 hm9 => ?_)
        have hlen1 : (payloadItems n B V (i + 1)).length = len + 1 := by
          rw [hitem, List.length_append, hlen]
          rfl
        refine regs_named fun g6 e6 => ?_
        have hk6 : Keeps [.r9, .rdx] g5 g6 := by rw [e6]; keeps_set
        have h96 : g6.get64 .r9 = o + BitVec.ofNat 64 (8 * (1 + 4 * (len + 1))) := by
          rw [e6]; reg_read
        clear e6
        have hk06 : Keeps [.rax, .rcx, .rdx, .r8, .r9] g' g6 :=
          (hk05.mono (by decide)).trans (hk6.mono (by decide))
        exact next _ _ _ _ (hg.trans (hk06.mono (by decide))) hm9
          ((hk06 .rbx (by decide)).trans hbx') ((hk06 .r10 (by decide)).trans h10)
          ((hk06 .r11 (by decide)).trans h11) (by rw [hlen1]; exact h96)
          (by rw [hitem]; exact hpush)
      -- The search of the view table.
      have step : ∀ j g'' f'', j ≤ j0 → Keeps [.rcx] g3 g'' →
          g''.get64 .rcx = q + BitVec.ofNat 64 (8 * (22 + 4 * j)) →
          (j ≠ j0 → ∀ f''', Runs ⟨stateOf s (g''.set64 .rcx
            (q + BitVec.ofNat 64 (8 * (22 + 4 * (j + 1))))) f''' m', (exe).addrOf (b + 77)⟩) →
          Runs ⟨stateOf s g'' f'' m', (exe).addrOf (b + 77)⟩ := by
        intro j g4 f4 hj hk4 hcx4 cont
        have hjl : j < V.length := by omega
        have other : ∀ fo, j ≠ j0 → Runs ⟨stateOf s g4 fo m', (exe).addrOf (b + 82)⟩ :=
          fun fo hne => label_step (hQ.code 82 _ rfl) (add_const_step (hQ.code 83 _ rfl)
            (next_vote hcx4) fun fp => jump_step _ (hQ.code 84 _ rfl) (hQ.label _ 77 rfl)
            (cont hne fp))
        have hmiss : j ≠ j0 → ¬ ((voteAt V j).1 = v ∧ (voteAt V j).2.1 = hd) :=
          fun hne => hbefore j (by omega)
        refine label_step (hQ.code 77 _ rfl) (compare_step (hQ.code 78 _ rfl)
          (reads_mem (22 + 4 * j) hmT (by omega) hTle ((BitVec.add_zero _).trans hcx4)
            (hV.val j hjl)) (reads_reg ((hk4 .rax (by decide)).trans hax3)) fun fq hz _ =>
          jnz_step _ (hQ.code 79 _ rfl) (hQ.label _ 82 rfl) hz (fun hne => ?_) fun heq => ?_)
        · refine other _ fun e => hne ?_
          rw [e]; exact hjv
        refine compare_step (hQ.code 80 _ rfl) (x := (voteAt V j).2.1)
          (reads_mem (22 + 4 * j + 1) hmT (by omega) hTle (addr_add hcx4 rfl)
            (by rw [show 22 + 4 * j + 1 = 23 + 4 * j by omega]; exact hV.head j hjl))
          (reads_reg ((hk4 .r8 (by decide)).trans h83)) fun fr hz2 _ =>
          jz_step _ (hQ.code 81 _ rfl) (hQ.label _ 85 rfl) hz2 (fun heq2 => ?_) fun hne2 => ?_
        · have e : j = j0 := Classical.not_not.1 fun hne => hmiss hne ⟨heq, heq2⟩
          rw [e] at hcx4
          exact found _ _ hk4 hcx4
        · refine other _ fun e => hne2 ?_
          rw [e]; exact hjh
      have find : ∀ e j g'' f'', j + e = j0 → Keeps [.rcx] g3 g'' →
          g''.get64 .rcx = q + BitVec.ofNat 64 (8 * (22 + 4 * j)) →
          Runs ⟨stateOf s g'' f'' m', (exe).addrOf (b + 77)⟩ := by
        intro e
        induction e with
        | zero =>
          intro j g4 f4 hj hk4 hcx4
          exact step j g4 f4 (by omega) hk4 hcx4 fun hne => absurd (by omega) hne
        | succ e ih2 =>
          intro j g4 f4 hj hk4 hcx4
          exact step j g4 f4 (by omega) hk4 hcx4 fun _ fo =>
            ih2 (j + 1) _ _ (by omega) (hk4.set (by decide) _) (get64_set64_self _ _ _)
      exact find j0 0 _ _ (Nat.zero_add _) (Keeps.refl _ _) hcx3
  exact loop _ 0 g2 _ m1 W1 (Nat.zero_add _) hk2 hm1 hbx2 h102 h112 h92 hw1

set_option maxHeartbeats 4000000 in
/-- **The execution of `ac_proposal`**: entered with the time in `rsi`, the slot in `rdx` and the
pointer `o` to the payload in `rcx`, it returns what `ProposalOutcome` says. -/
theorem acProposal_exec {Δ κ n committee : Nat} (hΔl : Δ < 2 ^ 64) (hκ : κ ≤ lockWindowLimit)
    (hn : n < 2 ^ 64) (hcm : committee < 2 ^ 64) (hQ : HasAt P (acProposalCode Δ κ n) b)
    (parts : AcParts P) (hJ : ∃ b, HasAt P (joined Δ) b) (hPV : ∃ b, HasAt P (poolView n) b)
    (hUL : ∃ b, HasAt P (unlock committee) b) (hHD : ∃ b, HasAt P head b)
    {pre rest : Program} (hpre : pre.length = b + 5)
    (hP : P = pre ++ (slotCheck Δ κ ".LacProposalRefuse" ++ rest))
    (hreject : ".LacProposalRefuse" ∈
      Kraken.Program.labels (slotCheck Δ κ ".LacProposalRefuse" ++ rest : Program))
    (hbound : (slotCheck Δ κ ".LacProposalRefuse" ++ rest : Program).usedLabels ⊆
      Kraken.Program.labels (slotCheck Δ κ ".LacProposalRefuse" ++ rest : Program))
    (s : MachineData) (ra : Int64) (B W : List UInt8) (p o : BitVec 64) (R : Mem 64 → Prop)
    (hB : B.length = 6310912) (hW : W.length = 520) (hI : InvNode n B)
    (hdi : s.regs.rdi.toBitVec = p) (hcx : s.regs.rcx.toBitVec = o)
    (hmem : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆
      (Reserve 9592 s.regs.rsp.toBitVec ⋆ (Eq (B.At p) ⋆ (Eq (W.At o) ⋆ R))))
    (done : ∀ (st : MachineData) (B' W' : List UInt8), st.df = s.df →
      Keeps (.rsp :: .rsi :: lockRegs) s.regs st.regs →
      st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8 → B'.length = 6310912 → W'.length = 520 →
      (st.dmem =⋆ Owned 8 s.regs.rsp.toBitVec ⋆
        (Reserve 9592 s.regs.rsp.toBitVec ⋆ (Eq (B'.At p) ⋆ (Eq (W'.At o) ⋆ R)))) →
      ProposalOutcome Δ κ n committee B B' W W' s.regs.rsi.toBitVec s.regs.rdx.toBitVec
        st.regs.rax.toBitVec st.regs.rdx.toBitVec →
      post ⟨st, ra⟩) :
    Runs ⟨s, (exe).addrOf b⟩ := by
  obtain ⟨⟨bi, hBI⟩, ⟨bt, hBT⟩, ⟨bd, hBD⟩, ⟨bv, hBV⟩, ⟨bs, hBS⟩, ⟨bl, hBL⟩, ⟨ba, hBA⟩, ⟨bo, hBO⟩,
    ⟨bva, hBVA⟩, ⟨bvs, hBVS⟩, ⟨bvt, hBVT⟩, ⟨bvu, hBVU⟩, ⟨bvo, hBVO⟩⟩ := parts
  obtain ⟨bj, hBJ⟩ := hJ
  obtain ⟨bp, hBP⟩ := hPV
  obtain ⟨bu, hBU⟩ := hUL
  obtain ⟨bh, hBH⟩ := hHD
  obtain ⟨S, T, U, hS, hT, hU, hUra, hm⟩ := cut_stack 104 9464 3 (by decide) hmem
  have hU' : U.length = 32 := hU
  generalize hsp : s.regs.rsp.toBitVec = r at hmem hm done
  generalize hw : r - BitVec.ofNat 64 (104 + (9464 + 8 * 3)) = w at hm
  generalize hu : r - BitVec.ofNat 64 (8 * 3) = u at hm
  generalize hq : w + BitVec.ofNat 64 104 = q at hm
  have hru : r = u + BitVec.ofNat 64 (8 * 3) := by rw [← hu]; exact (BitVec.sub_add_cancel _ _).symm
  have huq : u = q + BitVec.ofNat 64 9464 := by
    have hrw : r = w + BitVec.ofNat 64 (104 + (9464 + 8 * 3)) := by
      rw [← hw]; exact (BitVec.sub_add_cancel _ _).symm
    rw [← hu, ← hq, hrw, show 104 + (9464 + 8 * 3) = 104 + 9464 + 8 * 3 from rfl,
      BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc]
    exact BitVec.add_sub_cancel _ _
  rw [saved_first] at hm
  generalize hσ : s.regs.rdx.toBitVec = σ at done
  generalize hτ : s.regs.rsi.toBitVec = τ at done
  let l' : List Reg64 := .rsp :: .rbx :: .rbp :: .r12 :: .rsi :: lockRegs
  -- The three registers go on the stack, and the pointer to the payload to `rbp`.
  refine label_step (s := s) (g := s.regs) (f := s.status) (m := s.dmem) (hQ.code 0 _ rfl)
    (push_step (hQ.code 1 _ rfl) hm (k := 2) (by omega) (by omega) (hsp.trans hru) rfl
      fun m1 hm1 => ?_)
  have la : (setQword U 2 (s.regs.get64 .rbx)).length = 32 :=
    (length_setQword _ (by omega)).trans hU'
  have a2 : qwordAt (setQword U 2 (s.regs.get64 .rbx)) 2 = s.regs.get64 .rbx :=
    qwordAt_setQword_self _ (by omega)
  have a3 : qwordAt (setQword U 2 (s.regs.get64 .rbx)) 3 = ra.toBitVec :=
    (qwordAt_setQword_ne _ (by omega) (by omega)).trans hUra
  generalize setQword U 2 (s.regs.get64 .rbx) = Ua at hm1 la a2 a3
  refine push_step (hQ.code 2 _ rfl) hm1 (k := 1) (by omega) (by omega) (get64_set64_self _ _ _)
    (v := s.regs.get64 .rbp) (get64_set64_ne _ _ (by decide)) fun m2 hm2 => ?_
  have lb : (setQword Ua 1 (s.regs.get64 .rbp)).length = 32 :=
    (length_setQword _ (by omega)).trans la
  have b1 : qwordAt (setQword Ua 1 (s.regs.get64 .rbp)) 1 = s.regs.get64 .rbp :=
    qwordAt_setQword_self _ (by omega)
  have b2 : qwordAt (setQword Ua 1 (s.regs.get64 .rbp)) 2 = s.regs.get64 .rbx :=
    (qwordAt_setQword_ne _ (by omega) (by omega)).trans a2
  have b3 : qwordAt (setQword Ua 1 (s.regs.get64 .rbp)) 3 = ra.toBitVec :=
    (qwordAt_setQword_ne _ (by omega) (by omega)).trans a3
  generalize setQword Ua 1 (s.regs.get64 .rbp) = Ub at hm2 lb b1 b2 b3
  refine push_step (hQ.code 3 _ rfl) hm2 (k := 0) (by omega) (by omega) (get64_set64_self _ _ _)
    (v := s.regs.get64 .r12) ((get64_set64_ne _ _ (by decide)).trans
      (get64_set64_ne _ _ (by decide))) fun m3 hm3 => ?_
  have lc : (setQword Ub 0 (s.regs.get64 .r12)).length = 32 :=
    (length_setQword _ (by omega)).trans lb
  have c0 : qwordAt (setQword Ub 0 (s.regs.get64 .r12)) 0 = s.regs.get64 .r12 :=
    qwordAt_setQword_self _ (by omega)
  have c1 : qwordAt (setQword Ub 0 (s.regs.get64 .r12)) 1 = s.regs.get64 .rbp :=
    (qwordAt_setQword_ne _ (by omega) (by omega)).trans b1
  have c2 : qwordAt (setQword Ub 0 (s.regs.get64 .r12)) 2 = s.regs.get64 .rbx :=
    (qwordAt_setQword_ne _ (by omega) (by omega)).trans b2
  have c3 : qwordAt (setQword Ub 0 (s.regs.get64 .r12)) 3 = ra.toBitVec :=
    (qwordAt_setQword_ne _ (by omega) (by omega)).trans b3
  generalize setQword Ub 0 (s.regs.get64 .r12) = Uc at hm3 lc c0 c1 c2 c3
  refine mov_step (hQ.code 4 _ rfl) (reads_reg (v := o) ((get64_set64_ne _ _ (by decide)).trans
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hcx)))) ?_
  refine regs_named fun g0 e0 => ?_
  have hk0 : Keeps [.rsp, .rbp] s.regs g0 := by rw [e0]; keeps_set
  have hsp0 : g0.get64 .rsp = u + BitVec.ofNat 64 (8 * 0) := by rw [e0]; reg_read
  have hbp0 : g0.get64 .rbp = o := by rw [e0]; reg_read
  clear e0
  have hdi0 : g0.get64 .rdi = p := (hk0 .rdi (by decide)).trans hdi
  have hsi0 : g0.get64 .rsi = τ := (hk0 .rsi (by decide)).trans hτ
  have hdx0 : g0.get64 .rdx = σ := (hk0 .rdx (by decide)).trans hσ
  have hg00 : Keeps l' s.regs g0 := hk0.mono (by decide)
  -- From `.LacProposalLeave` on: the registers of the caller are back, and the call returns.
  have leave_ : ∀ (s1 : MachineData) (g1 : Reg64s) (f1 : StatusFlags) (m1 : Mem 64)
      (B' S' T' W' : List UInt8), s1.df = s.df → Keeps l' s.regs g1 →
      g1.get64 .rsp = u + BitVec.ofNat 64 (8 * 0) → B'.length = 6310912 → S'.length = 104 →
      T'.length = 9464 → W'.length = 520 →
      (m1 =⋆ Eq (Uc.At u) ⋆ (Eq (S'.At w) ⋆ (Eq (T'.At q) ⋆ (Eq (B'.At p) ⋆
        (Eq (W'.At o) ⋆ R))))) →
      ProposalOutcome Δ κ n committee B B' W W' τ σ (g1.get64 .rax) (g1.get64 .rdx) →
      Runs ⟨stateOf s1 g1 f1 m1, (exe).addrOf (b + 109)⟩ := by
    intro s1 g1 f1 m1 B' S' T' W' hdf hg1 hsp1 hB' hS' hT' hW' hm1 hout
    refine label_step (hQ.code 109 _ rfl) (pop_step (hQ.code 110 _ rfl) hm1 (k := 0) (by omega)
      (by omega) hsp1 c0 (pop_step (hQ.code 111 _ rfl) hm1 (k := 1) (by omega) (by omega)
        ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) c1
        (pop_step (hQ.code 112 _ rfl) hm1 (k := 2) (by omega) (by omega)
          ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) c2
          (return_step (hQ.code 113 _ rfl) hm1 (k := 3) (by omega) (by omega)
            ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) c3
            (Eventually.done _ ?_)))))
    refine done _ B' W' hdf ?_ ?_ hB' hW' ?_ ?_
    · intro a ha
      have e2 : a ≠ .rsp := fun e => ha (by rw [e]; exact List.mem_cons_self)
      by_cases ebx : a = .rbx
      · subst ebx
        exact (get64_set64_ne (r := .rsp) _ _ (by decide)).trans (get64_set64_self _ _ _)
      by_cases ebp : a = .rbp
      · subst ebp
        exact (get64_set64_ne (r := .rsp) _ _ (by decide)).trans
          ((get64_set64_ne (r := .rbx) _ _ (by decide)).trans
            ((get64_set64_ne (r := .rsp) _ _ (by decide)).trans (get64_set64_self _ _ _)))
      by_cases e12 : a = .r12
      · subst e12
        exact (get64_set64_ne (r := .rsp) _ _ (by decide)).trans
          ((get64_set64_ne (r := .rbx) _ _ (by decide)).trans
            ((get64_set64_ne (r := .rsp) _ _ (by decide)).trans
              ((get64_set64_ne (r := .rbp) _ _ (by decide)).trans
                ((get64_set64_ne (r := .rsp) _ _ (by decide)).trans (get64_set64_self _ _ _)))))
      refine (get64_set64_ne _ _ e2).trans ((get64_set64_ne _ _ ebx).trans
        ((get64_set64_ne _ _ e2).trans ((get64_set64_ne _ _ ebp).trans
          ((get64_set64_ne _ _ e2).trans ((get64_set64_ne _ _ e12).trans
            ((get64_set64_ne _ _ e2).trans (hg1 a fun hm => ?_)))))))
      rcases List.mem_cons.1 hm with e | hm
      · exact e2 e
      rcases List.mem_cons.1 hm with e | hm
      · exact ebx e
      rcases List.mem_cons.1 hm with e | hm
      · exact ebp e
      rcases List.mem_cons.1 hm with e | hm
      · exact e12 e
      · exact ha (List.mem_cons_of_mem _ hm)
    · rw [hru]
      exact (add_qwords u 3 1).symm
    · rw [← saved_first] at hm1
      rw [← hq, ← hw, ← hu] at hm1
      exact join_stack (lo := 104) (t := 9464) (j := 3) (by decide) hS' hT' lc hm1
    · exact hout
  have hmB := hm3
  rw [to_setup] at hmB
  have hacAt : acAt = 788679 := rfl
  show Runs ⟨_, (exe).addrOf (b + 5)⟩
  rw [← hpre]
  refine slot_run hP hreject hbound (hQ.label _ 114 rfl) hΔl hκ (stateOf s g0 s.status m3) B p _
    (by omega) (by omega) hdi0 hmB (fun s1 hk1 hdx1 hpass => ?_) fun s1 hk1 hno => ?_
  rotate_left
  · -- The call is rejected.
    have hg1 : Keeps [.rax, .rcx, .rdx, .r8] g0 s1.regs := slot_keeps hk1
    have hno' : ¬ SlotPasses Δ κ (qwordAt B acAt).toNat τ.toNat σ.toNat := by
      rw [← hsi0, ← hdx0]; exact hno
    have hg01 : Keeps l' s.regs s1.regs := hg00.trans (hg1.mono (by decide))
    refine label_step (s := s1) (g := s1.regs) (f := s1.status) (m := s1.dmem) (hQ.code 114 _ rfl)
      (clear_step (hQ.code 115 _ rfl) fun f => clear_step (hQ.code 116 _ rfl) fun f =>
      jump_step _ (hQ.code 117 _ rfl) (hQ.label _ 109 rfl) ?_)
    refine leave_ s1 _ _ _ B S T W hk1.2.2.1 ((hg01.set (by decide) _).set (by decide) _) ?_ hB hS
      hT hW ?_ (.inl ⟨(get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _), rfl, rfl,
        hno'⟩)
    · exact (get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
        ((hg1 .rsp (by decide)).trans hsp0))
    · rw [hk1.2.2.2.1]; exact hm3
  have hg1 : Keeps [.rax, .rcx, .rdx, .r8] g0 s1.regs := slot_keeps hk1
  have hpass' : SlotPasses Δ κ (qwordAt B acAt).toNat τ.toNat σ.toNat := by
    rw [← hsi0, ← hdx0]; exact hpass
  have hdx1' : s1.regs.get64 .rdx = σ := by
    rw [← hdx0]; exact congrArg UInt64.toBitVec hdx1
  have hsp1 : s1.regs.get64 .rsp = u + BitVec.ofNat 64 (8 * 0) :=
    (hg1 .rsp (by decide)).trans hsp0
  have hdi1 : s1.regs.get64 .rdi = p := (hg1 .rdi (by decide)).trans hdi0
  have hbp1 : s1.regs.get64 .rbp = o := (hg1 .rbp (by decide)).trans hbp0
  have hg01 : Keeps l' s.regs s1.regs := hg00.trans (hg1.mono (by decide))
  have hm1' : s1.dmem =⋆ Eq (B.At p) ⋆ (Eq (T.At q) ⋆ (Eq (S.At w) ⋆ (Eq (W.At o) ⋆
      (Eq (Uc.At u) ⋆ R)))) := by
    rw [hk1.2.2.2.1]; exact hmB
  have hdf1 := hk1.2.2.1
  show Runs ⟨stateOf s1 s1.regs s1.status s1.dmem, _⟩
  rw [hpre, show b + 5 + 27 = b + 32 from rfl]
  generalize s1.regs = g1 at *
  generalize s1.dmem = m4 at *
  -- The bounds the checks give.
  have hσ4 : 4 * (Δ * σ.toNat) < 2 ^ 62 := by
    have h1 : Δ * σ.toNat ≤ Δ * (σ.toNat + κ + 2) := Nat.mul_le_mul_left Δ (by omega)
    have h2 := hpass'.2.2.2
    have h3 : timeLimit = 2 ^ 62 := rfl
    omega
  have hmle : (qwordAt B 788679).toNat ≤ σ.toNat := hpass'.2.2.1
  have hσn : BitVec.ofNat 64 σ.toNat = σ := by simp
  refine mov_step (hQ.code 32 _ rfl) (reads_reg hdx1') (sub_step (hQ.code 33 _ rfl)
    (reads_const (v := BitVec.ofNat 64 9464) rfl) (x := u) (w := q)
    ((get64_set64_ne _ _ (by decide)).trans (hsp1.trans (BitVec.add_zero u)))
    (by rw [huq]; exact BitVec.add_sub_cancel _ _) fun f _ _ => mov_step (hQ.code 34 _ rfl)
    (reads_reg (v := q) (get64_set64_self _ _ _)) ?_)
  have hg2 : Keeps [.rbx, .rsp, .rsi] g1 (((g1.set64 .rbx σ).set64 .rsp q).set64 .rsi q) := by
    keeps_set
  have hbx2 : (((g1.set64 .rbx σ).set64 .rsp q).set64 .rsi q).get64 .rbx = σ :=
    (get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      (get64_set64_self _ _ _))
  have h2 : Setup p q w (Eq (W.At o) ⋆ (Eq (Uc.At u) ⋆ R))
      (((g1.set64 .rbx σ).set64 .rsp q).set64 .rsi q) m4 B T S 13 :=
    { mem := hm1'
      rdi := (hg2 .rdi (by decide)).trans hdi1
      rsi := get64_set64_self _ _ _
      rsp := ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)).trans hq.symm
      stateLength := hB
      tableLength := by rw [hT]; decide
      tableLe := by rw [hT]; decide
      stackLength := by rw [hS]; decide }
  have hg02 := hg01.trans (hg2.mono (l' := l') (by decide))
  generalize ((g1.set64 .rbx σ).set64 .rsp q).set64 .rsi q = g2 at hg2 hbx2 h2 hg02
  have hbp2 : g2.get64 .rbp = o := (hg2 .rbp (by decide)).trans hbp1
  -- From `.LacProposalOut` on.
  have out : ∀ g' f' m' B' T' S' W', Keeps l' s.regs g' →
      Setup p q w (Eq (W'.At o) ⋆ (Eq (Uc.At u) ⋆ R)) g' m' B' T' S' 13 → S'.length = 104 →
      T'.length = 9464 → W'.length = 520 →
      ProposalOutcome Δ κ n committee B B' W W' τ σ (g'.get64 .rax) (g'.get64 .rdx) →
      Runs ⟨stateOf s1 g' f' m', (exe).addrOf (b + 107)⟩ := by
    intro g' f' m' B' T' S' W' hg' h' hS' hT' hW' hout
    refine label_step (hQ.code 107 _ rfl) (add_const_step (hQ.code 108 _ rfl)
      (w := u + BitVec.ofNat 64 (8 * 0)) ?_ fun f => ?_)
    · rw [h'.rsp, show w + BitVec.ofNat 64 (8 * 13) = q from hq, huq,
        show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
      rfl
    · have hm' := h'.mem
      rw [← to_setup] at hm'
      exact leave_ s1 _ _ _ B' S' T' W' hdf1 (hg'.set (by decide) _) (get64_set64_self _ _ _)
        h'.stateLength hS' hT' hW' hm' (by
          rw [get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide)]; exact hout)
  refine call_sub _ (hQ.code 35 _ rfl) (hBS.label _ 0 rfl) h2 (by omega)
    fun m5 S5 h5 hS5 hra5 => ?_
  refine advanceSlot_exec hBS h5 (σ := σ) ((get64_set64_ne _ _ (by decide)).trans
    ((hg2 .rdx (by decide)).trans hdx1')) hmle (by rw [hS5.1]; omega) hra5
    fun g6 f6 m6 B' hg6 h6 hmv => ?_
  have hS5l := hS5.1
  have hmv' : MovedTo B B' σ := hmv
  have hI' : InvNode n B' := by
    rcases hmv with ⟨-, e⟩ | ⟨-, e⟩
    · rw [e]; exact hI
    · exact InvNode_advanced hI e
  have hw' : ParentsFirst (tree B') := hI'.sigma.parentsFirst
  have hc' : blockCount B' ≤ 16 := hI'.sigma.blockCount_le
  have hl' : (qwordAt B' 788794).toNat ≤ 16 := hI'.lockCount_le
  have hpool : (qwordAt B' 788680).toNat ≤ 16 := (hI'.pools 0 (by decide)).1
  have hslot : qwordAt B' 788679 = σ := hmv'.slot
  have hg26 : Keeps [.rax, .rcx, .r8, .r9, .r10] g2 g6 :=
    (((Keeps.refl (.rsp :: [.rax, .rcx, .r8, .r9, .r10]) g2).set (by decide) _).trans
      (hg6.mono (by decide))).restore (h6.rsp.trans h2.rsp.symm)
  refine call_blockTable (hQ.code 36 _ rfl) hBT hBI (k := 11) h6 hw' hc' (by omega)
    fun g7 f7 m7 T7 S7 hg7 h7 hS7 hT7 hT7' => ?_
  have hS7l := hS7.1
  refine call_sub _ (hQ.code 37 _ rfl) (hBO.label _ 0 rfl) h7 (by omega)
    fun m8 S8 h8 hS8 hra8 => ?_
  have hS8l := hS8.1
  have hT7l : T7.length = 9464 := hT7'.1.trans hT
  refine lockLoad_exec hBO h8 (by omega) hl' (by omega) hra8
    fun g9 f9 m9 T9 hg9 h9 hL9 hT9l hT9 => ?_
  have hT9l := hT9l.trans hT7l
  have hT9' : IsTable B' T9 := hT7.of_same fun j hj => hT9 j (by omega)
  have hg79 : Keeps [.rax, .rcx, .r8] g7 g9 :=
    (((Keeps.refl (.rsp :: [.rax, .rcx, .r8]) g7).set (by decide) _).trans
      (hg9.mono (by decide))).restore (h9.rsp.trans h7.rsp.symm)
  have hg29 : Keeps tableRegs g2 g9 :=
    ((hg26.mono (by decide)).trans hg7).trans (hg79.mono (by decide))
  have hbx9 : g9.get64 .rbx = σ := (hg29 .rbx (by decide)).trans hbx2
  refine mov_step (hQ.code 38 _ rfl) (reads_reg hbx9) (call_sub _ (hQ.code 39 _ rfl)
    (hBJ.label _ 0 rfl) (h9.keeps (l := [.rdx]) (by keeps_set) (by decide)) (by omega)
    fun m10 S10 h10 hS10 hra10 => ?_)
  have hS10l := hS10.1
  refine joined_exec hBJ h10 (σ := σ.toNat) ((get64_set64_ne _ _ (by decide)).trans
    ((get64_set64_self _ _ _).trans hσn.symm)) σ.isLt hΔl (by omega) (by omega) hra10
    fun g11 f11 c hg11 h11 hax11 hc11 => ?_
  have hg911 : Keeps tableRegs g9 g11 :=
    ((((Keeps.refl (.rsp :: tableRegs) g9).set (r := .rdx) (by decide) _).set (r := .rsp)
      (by decide) _).trans (hg11.mono (by decide))).restore (h11.rsp.trans h9.rsp.symm)
  have hdx11 : g11.get64 .rdx = σ := (hg11 .rdx (by decide)).trans
    ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
  have hg211 : Keeps lockRegs g2 g11 := hg29.trans hg911
  have hg011 : Keeps l' s.regs g11 := hg02.trans (hg211.mono (by decide))
  refine test_step (hQ.code 40 _ rfl) hax11 fun f hz => jz_step _ (hQ.code 41 _ rfl)
    (hQ.label _ 104 rfl) hz (fun h0 => ?_) fun h0 => ?_
  · -- The node has not joined.
    refine label_step (hQ.code 104 _ rfl) (const_step (hQ.code 105 _ rfl) (c := 1#64) rfl
      (clear_step (hQ.code 106 _ rfl) fun f => ?_))
    exact out _ _ _ B' T9 S10 W ((hg011.set (by decide) _).set (by decide) _)
      (h11.keeps (l := [.rax, .rdx]) (by keeps_set) (by decide)) (by omega) hT9l hW
      (.inr ⟨hpass', hmv', .inl ⟨(get64_set64_ne _ _ (by decide)).trans
        (get64_set64_self _ _ _), rfl, hc11.1 h0⟩⟩)
  have hj := Classical.not_not.1 (mt hc11.2 h0)
  have hLl : (lockItems B').length ≤ 18 := by rw [length_lockItems]; omega
  -- The view of the whole pool.
  refine clear_step (hQ.code 42 _ rfl) fun f => clear_step (hQ.code 43 _ rfl) fun f =>
    const_step (hQ.code 44 _ rfl) (c := 3#64) rfl ?_
  refine regs_named fun g12 e12 => ?_
  have hk12 : Keeps [.rcx, .r8, .r9] g11 g12 := by rw [e12]; keeps_set
  have hcx12 : g12.get64 .rcx = 0#64 := by rw [e12]; reg_read
  have h812 : g12.get64 .r8 = 0#64 := by rw [e12]; reg_read
  have h912 : g12.get64 .r9 = 3#64 := by rw [e12]; reg_read
  clear e12
  refine call_poolView n hn (hQ.code 45 _ rfl) hBP hBI hBVA (k := 5)
    (h11.keeps hk12 (by decide)) hT9' (by omega) hc' hpool
    ((hk12 .rdx (by decide)).trans hdx11) hcx12 h812 h912 (by omega)
    fun g13 f13 m13 T13 S13 hg13 h13 hS13 hV13 hU13 hl13 hs13 => ?_
  have hS13l := hS13.1
  have hT13l : T13.length = 9464 := hl13.trans hT9l
  generalize hVe : poolViewValue n B' σ 0#64 0#64 3#64 = V at hV13 hU13
  refine call_viewSeal (hQ.code 46 _ rfl) hBVS (k := 12) h13 hV13 hU13 (by omega)
    fun g14 f14 m14 T14 S14 hg14 h14 hS14 hV14 hSe14 hl14 hs14 => ?_
  have hS14l := hS14.1
  have hT14l : T14.length = 9464 := hl14.trans hT13l
  have hT14 : IsTable B' T14 := hT9'.of_same fun j hj =>
    (hs14 j (.inl hj)).trans (hs13 j (.inl hj))
  have hL14 : LockTable T14 (lockItems B') := hL9.same (hl14.trans hl13) fun j hj =>
    (hs14 j (.inr hj)).trans (hs13 j (.inr hj))
  have hg1114 : Keeps lockRegs g11 g14 :=
    ((hk12.mono (by decide)).trans hg13).trans (hg14.mono (by decide))
  have hbx14 : g14.get64 .rbx = σ :=
    (hg1114 .rbx (by decide)).trans ((hg911 .rbx (by decide)).trans hbx9)
  -- The locks are unlocked against it.
  refine mov_step (hQ.code 47 _ rfl) (reads_reg hbx14) (const_step (hQ.code 48 _ rfl)
    (c := 1#64) rfl ?_)
  refine call_unlock n committee hcm (hQ.code 49 _ rfl) hBU hBI hBV hBVO hBVT (k := 4)
    (h14.keeps (l := [.rdx, .rcx]) (by keeps_set) (by decide)) hT14 hw' hc' hL14 hLl hV14 hSe14
    (σ := σ) (c := 1#64) ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
    (get64_set64_self _ _ _) (by omega)
    fun g15 f15 m15 T15 S15 hg15 h15 hS15 hL15 hl15 hs15 => ?_
  have hS15l := hS15.1
  have hT15l : T15.length = 9464 := hl15.trans hT14l
  have hT15 : IsTable B' T15 := hT14.of_same fun j hj => hs15 j (by omega)
  have hV15 : ViewTable B' T15 V := hV14.of_same hl15 fun j _ hj => hs15 j hj
  have hSe15 : Sealed T15 V := hSe14.same hV14.fits hs15
  have hg1115 : Keeps lockRegs g11 g15 :=
    ((hg1114.set (by decide) _).set (by decide) _).trans hg15
  have hbx15 : g15.get64 .rbx = σ :=
    (hg1115 .rbx (by decide)).trans ((hg911 .rbx (by decide)).trans hbx9)
  generalize hLe : unlockedLocks n committee B' V (lockItems B') 1#64 σ = L at hL15
  have hLl15 : L.length ≤ 18 := by
    rw [← hLe]
    unfold unlockedLocks liveLocksValue
    rw [List.length_map]
    exact Nat.le_trans (List.length_filterMap_le _ _) hLl
  -- The anchor, and the walk to the head.
  refine mov_step (hQ.code 50 _ rfl) (reads_reg hbx15) ?_
  refine call_anchor n (hQ.code 51 _ rfl) hBA hBI hBV hBD hBL (k := 8)
    (h15.keeps (l := [.rdx]) (by keeps_set) (by decide)) hT15 hw' hc' hL15 hLl15 (σ := σ)
    (get64_set64_self _ _ _) (by omega) fun g16 f16 m16 S16 d hg16 h16 hS16 hax16 hd16 => ?_
  have hS16l := hS16.1
  have hdle : d < blockCount B' ∨ d = 16 := by
    rcases hd16 with ⟨h, -⟩ | ⟨h, -⟩
    · exact .inl h
    · exact .inr h
  have hg1116 : Keeps lockRegs g11 g16 := (hg1115.set (by decide) _).trans hg16
  have hbx16 : g16.get64 .rbx = σ :=
    (hg1116 .rbx (by decide)).trans ((hg911 .rbx (by decide)).trans hbx9)
  refine mov_step (hQ.code 52 _ rfl) (reads_reg hax16) (mov_step (hQ.code 53 _ rfl)
    (v := qwordAt T15 19) (reads_mem 19 h16.table (by omega) h16.tableLe
      (addr_of ((get64_set64_ne _ _ (by decide)).trans h16.rsi) rfl) rfl)
    (mov_step (hQ.code 54 _ rfl) (reads_reg ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans hbx16))) ?_))
  refine call_head (hQ.code 55 _ rfl) hBH hBVT hBVU (k := 0)
    (h16.keeps (l := [.rdx, .rcx, .r8]) (by keeps_set) (by decide)) hT15 hc' hV15 hSe15
    (d := d) (c := qwordAt T15 19) (σ := σ) (by omega)
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      (get64_set64_self _ _ _)))
    ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (get64_set64_self _ _ _)
    (by omega) fun g17 f17 m17 S17 hg17 h17 hS17 hax17 => ?_
  have hS17l := hS17.1
  have hg1117 : Keeps lockRegs g11 g17 :=
    (((hg1116.set (by decide) _).set (by decide) _).set (by decide) _).trans hg17
  have hhle := headIndex_le (V := V) (c := qwordAt T15 19) (σ := σ) hw' hc' hdle
  generalize hxe : headIndex B' V (qwordAt T15 19) σ d = x at hax17 hhle
  have hB'l := h17.stateLength
  refine mov_step (hQ.code 56 _ rfl) (reads_reg hax17) (const_step (hQ.code 57 _ rfl)
    (c := BitVec.ofNat 64 49167) rfl (mulx_step (hQ.code 58 _ rfl) (x := BitVec.ofNat 64 x)
      (y := BitVec.ofNat 64 49167) (w := BitVec.ofNat 64 (49167 * x))
      ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (get64_set64_self _ _ _)
      (by rw [toNat_small (by omega), toNat_small (by decide), toNat_small (by omega)])
      fun z => ?_))
  refine regs_named fun g18 e18 => ?_
  have hk18 : Keeps [.rdx, .rcx, .r8] g17 g18 := by rw [e18]; keeps_set
  have hcx18 : g18.get64 .rcx = BitVec.ofNat 64 (49167 * x) := by rw [e18]; reg_read
  clear e18
  have h18 := h17.keeps hk18 (by decide)
  refine mov_step (hQ.code 59 _ rfl) (v := qwordAt B' (102 + 49167 * x))
    (reads_index (102 + 49167 * x) h18.mem (by omega) h18.stateLe
      (addr_index (b := 102) (i := 49167 * x) h18.rdi hcx18 rfl) rfl) ?_
  have hk19 : Keeps (.r12 :: lockRegs) g11 (g18.set64 .r12 (qwordAt B' (102 + 49167 * x))) :=
    ((hg1117.mono (by decide)).trans (hk18.mono (by decide))).set (by decide) _
  have h19 := h18.keeps (l := [.r12]) (g' := g18.set64 .r12 (qwordAt B' (102 + 49167 * x)))
    (by keeps_set) (by decide)
  have h1219 := get64_set64_self g18 .r12 (qwordAt B' (102 + 49167 * x))
  generalize g18.set64 .r12 (qwordAt B' (102 + 49167 * x)) = g19 at hk19 h19 h1219
  have hbx19 : g19.get64 .rbx = σ :=
    (hk19 .rbx (by decide)).trans ((hg911 .rbx (by decide)).trans hbx9)
  have hbp19 : g19.get64 .rbp = o :=
    (hk19 .rbp (by decide)).trans ((hg211 .rbp (by decide)).trans hbp2)
  -- The payload.
  have hcur : σ.toNat = currentSlot B' := by
    show σ.toNat = (qwordAt B' acAt).toNat
    rw [hacAt, hslot]
  have hview := poolView_whole (n := n) (c₁ := 0#64) (c₂ := 0#64) hw' hc' hcur
  rw [hVe] at hview
  refine payload_run hn hQ h19 hW hV15 hSe15 hpool (fun h0 i hi hin =>
    payload_found (fun e => h0 (BitVec.eq_of_toNat_eq (by rw [hcur, e]; rfl))) hview hi hin)
    hbx19 hbp19 h1219 fun g20 f20 m20 W' hg20 h20 hax20 hdx20 hwr => ?_
  subst hLe
  subst hxe
  subst hVe
  exact out _ _ _ B' T15 S17 W'
    ((hg011.trans (hk19.mono (by decide))).trans (hg20.mono (by decide))) h20 (by omega) hT15l
    (hwr.length.trans hW) (.inr ⟨hpass', hmv', .inr ⟨hax20, hj, qwordAt T15 19, d, hT15.viable,
      hd16, hdx20, hwr⟩⟩)

end

end GoldilocksAsm
