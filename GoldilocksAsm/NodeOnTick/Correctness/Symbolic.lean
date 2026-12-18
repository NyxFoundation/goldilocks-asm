module

public import GoldilocksAsm.NodeOnTick.Program
public import GoldilocksAsm.AcOnTick.Correctness.Symbolic
public import GoldilocksAsm.AcProposal.Correctness.Symbolic
public import GoldilocksAsm.MkBlock.Correctness.Symbolic
public import GoldilocksAsm.AcToFG.Correctness.Symbolic
public import GoldilocksAsm.Attest.Correctness.Symbolic
public import GoldilocksAsm.Common.Machine.Append
public import GoldilocksAsm.Common.Machine.Window
public import GoldilocksAsm.NodeOnBlock.Correctness.Run
public import GoldilocksAsm.Common.Ac.Subroutines.AcCopy
public import GoldilocksAsm.Common.Ac.Subroutines.BlockCopy
public import GoldilocksAsm.Common.Ac.Subroutines.Blocks
public import GoldilocksAsm.Common.Ac.Subroutines.Memory
public import GoldilocksAsm.Common.Machine.SavedRegisters
public import GoldilocksAsm.Common.Machine.StackFrame
import Kraken.X64.Sep

/-! # The execution of the node handler of a tick

The instructions of the procedure of the node handler of a tick (`nodeOnTickCode`,
`NodeOnTick/Program.lean`), run in kraken's x86-64 semantics (`step1`) in any program that has
them. This file has the parts of the procedure:

* `tickWipe_exec` and `call_tickWipe`: the subroutine `.LtickWipe` writes the tick output with
  zeros (`Wiped`);
* `nodeOnTick_frame`: the callee-saved registers go to the stack, the call takes its frame below
  them, the arguments go to the registers that keep them, the proposer goes to the frame, the two
  copies of the concrete state go to the frame (`.LacSave`, `.LblockSave`), and the tick output is
  wiped;
* `nodeOnTick_proposer`: the call goes on when the proposer is below `n`, and to `.LtickReject`
  when it is not;
* `nodeOnTick_tick`: the call of the procedure of `ac_on_tick` (`acOnTick_exec`,
  `AcOnTick/Correctness/Symbolic.lean`); when it rejects, the call goes to `.LtickReject`, and when
  it returns a vote, the tick output gets it;
* `nodeOnTick_due`: whether a proposal is due at the time and the slot of the call
  (`ProposalDue`);
* `nodeOnTick_proposal`: the call of the procedure of `ac_proposal` (`acProposal_exec`,
  `AcProposal/Correctness/Symbolic.lean`), which writes the payload of the proposal in its
  quadwords of the tick output (a `window` of it);
* `nodeOnTick_block`: the call of the procedure that builds the block of the proposal
  (`mkBlock_exec`, `MkBlock/Correctness/Symbolic.lean`), with the pointer to the quadwords of the
  block in the tick output on the stack;
* `nodeOnTick_node`: the call of the procedure of the node handler of a block for the block of the
  proposal (`nodeOnBlock_exec`, `NodeOnBlock/Correctness/Run.lean`), with the block and the payload
  the tick output holds; when it added the block, the tick output says so, and gets the vote the
  procedure returned;
* `nodeOnTick_source`: when the FG update is due, the call of the procedure of `ac_to_fg`
  (`acToFG_exec`, `AcToFG/Correctness/Symbolic.lean`); the tick output gets the source it returns;
* `call_attest` and `nodeOnTick_attest`: the call of the procedure of the attestation duty of the
  FG for that source, in a program that has that procedure after other directives (`attest_exec`,
  `Attest/Correctness/Symbolic.lean`), which writes the attestation in its quadwords of the tick
  output;
* `nodeOnTick_reject`: from `.LtickReject`, the two copies go back to the concrete state
  (`.LblockRestore`, `.LacRestore`), the tick output is wiped, and `rax` gets 0;
* `nodeOnTick_accept` and `nodeOnTick_out`: `rax` gets 1; the frame is left, the callee-saved
  registers come back, and the call returns.

`tick_undo` says that the way back gives the concrete state before the call, when the call wrote
only what the two copies hold. `call_reserve` and `return_reserve` give a called procedure the part
of the stack it reserves, and take it back; `cut_top` and `join_top` take the last quadword of the
stack apart, for an argument the call pushes. `NodeOnTick/Correctness/Run.lean` joins the parts
into one execution of the procedure.

Nothing in this file defines how an instruction executes. -/

public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks
open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64 Kraken.X64.Stack
open Std.ExtHashMap

private instance : Std.Associative (sep (key := BitVec 64) (value := UInt8)) := ⟨sep_assoc⟩

private instance : Std.Commutative (sep (key := BitVec 64) (value := UInt8)) := ⟨sep_comm⟩

/-! ## The memory of the call

The memory of the call is the callee-saved registers with the return address `U`, its frame `T`,
the stack `S` of what the call calls, the concrete state `B`, the tick output `W`, and the stack
slot `Y` of the pointer to `W`. Each part of the procedure takes them in its own order. -/

/-- The stack slot of the pointer to the tick output first. -/
private theorem order_arg (U T S B W Y X : Mem 64 → Prop) :
    (U ⋆ (T ⋆ (S ⋆ (B ⋆ (W ⋆ (Y ⋆ X)))))) = Y ⋆ (U ⋆ (T ⋆ (S ⋆ (B ⋆ (W ⋆ X))))) := by ac_rfl

/-- The memory of the two copies, from the memory with the frame first. -/
private theorem order_copy (U T S B W Y X : Mem 64 → Prop) :
    (T ⋆ (U ⋆ (S ⋆ (B ⋆ (W ⋆ (Y ⋆ X)))))) = B ⋆ (T ⋆ (S ⋆ (U ⋆ (W ⋆ (Y ⋆ X))))) := by ac_rfl

/-- The memory of the wipe of the tick output, from that of the two copies. -/
private theorem order_wipe (U T S B W Y X : Mem 64 → Prop) :
    (B ⋆ (T ⋆ (S ⋆ (U ⋆ (W ⋆ (Y ⋆ X)))))) = W ⋆ (S ⋆ (B ⋆ (T ⋆ (U ⋆ (Y ⋆ X))))) := by ac_rfl

/-- The memory of the call again, from that of the wipe of the tick output. -/
private theorem order_back (U T S B W Y X : Mem 64 → Prop) :
    (W ⋆ (S ⋆ (B ⋆ (T ⋆ (U ⋆ (Y ⋆ X)))))) = U ⋆ (T ⋆ (S ⋆ (B ⋆ (W ⋆ (Y ⋆ X))))) := by ac_rfl

/-- The tick output and the stack first, from the memory of the way back. -/
private theorem output_first (B T S W X : Mem 64 → Prop) :
    (B ⋆ (T ⋆ (S ⋆ (W ⋆ X)))) = W ⋆ (S ⋆ (B ⋆ (T ⋆ X))) := by ac_rfl

/-- The stack slot of the ninth argument, from the stack pointer at the frame. -/
private theorem output_addr (q : BitVec 64) :
    q + (396912 : Int64).toBitVec =
      q + BitVec.ofNat 64 396840 + BitVec.ofNat 64 (8 * 6) + 16#64 + 8#64 +
        BitVec.ofNat 64 (8 * 0) := by
  show q + 396912#64 = q + 396840#64 + 48#64 + 16#64 + 8#64 + 0#64
  bv_omega

/-! ## The stack of a called procedure

The call keeps the stack below its frame as bytes, and the procedures it calls reserve less than
all of it. A called procedure takes the top of these bytes as its reserved stack; the bytes below
stay owned, and come back with the reserved stack when the procedure returns. -/

/-- The reserved stack of `M` bytes above `w`, as the `N` bytes at its top reserved and the bytes
below them owned. -/
theorem reserve_cut (N : Nat) {M : Nat} (w : BitVec 64) (hN : N ≤ M) (hM : M ≤ 2 ^ 64) :
    Reserve M (w + BitVec.ofNat 64 M) =
      (Reserve N (w + BitVec.ofNat 64 M) ⋆ Owned (M - N) w) := by
  show Owned M (w + BitVec.ofNat 64 M - BitVec.ofNat 64 M) =
    (Owned N (w + BitVec.ofNat 64 M - BitVec.ofNat 64 N) ⋆ Owned (M - N) w)
  have e : w + BitVec.ofNat 64 M - BitVec.ofNat 64 N = w + BitVec.ofNat 64 (M - N) := by
    bv_omega
  have h := Owned.split (M - N) N w (by omega)
  rw [Nat.sub_add_cancel hN] at h
  rw [BitVec.add_sub_cancel, e, h]
  exact sep_comm _ _

/-- The bytes below the reserved stack, after the first part of the rest of the memory. -/
private theorem low_last (C A O X : Mem 64 → Prop) : ((C ⋆ O) ⋆ (A ⋆ X)) = C ⋆ (A ⋆ (O ⋆ X)) := by
  ac_rfl

/-- The stack of a called procedure that reserves `N` bytes, from the bytes of the stack after the
call wrote the return address `ra` in their last quadword: the cell of the return address, the `N`
bytes below it reserved, and the bytes below these owned. -/
theorem call_reserve {S : List UInt8} {k : Nat} {w : BitVec 64} {ra : Int64} {m : Mem 64}
    {A X : Mem 64 → Prop} (N : Nat) (hS : S.length = 8 * (k + 1)) (hl : S.length ≤ 2 ^ 64)
    (hN : N ≤ 8 * k) (h : m =⋆ Eq ((setQword S k ra.toBitVec).At w) ⋆ (A ⋆ X)) :
    m =⋆ RetCell ra (w + BitVec.ofNat 64 (8 * k)) ⋆
      (Reserve N (w + BitVec.ofNat 64 (8 * k)) ⋆ (A ⋆ (Owned (8 * k - N) w ⋆ X))) := by
  have h1 := call_stack hS hl h
  rw [reserve_cut N w hN (by omega), low_last] at h1
  exact h1

/-- The bytes of the stack again, after a called procedure that reserves `N` bytes returned. -/
theorem return_reserve {k N : Nat} {w r : BitVec 64} {m : Mem 64} {A X : Mem 64 → Prop}
    (hr : r = w + BitVec.ofNat 64 (8 * k)) (hk : 8 * (k + 1) ≤ 2 ^ 64) (hN : N ≤ 8 * k)
    (h : m =⋆ Owned 8 r ⋆ (Reserve N r ⋆ (A ⋆ (Owned (8 * k - N) w ⋆ X)))) :
    ∃ S : List UInt8, S.length = 8 * (k + 1) ∧ (m =⋆ Eq (S.At w) ⋆ (A ⋆ X)) := by
  subst hr
  rw [← low_last (Reserve N _) A (Owned (8 * k - N) w) X,
    ← reserve_cut N w hN (by omega)] at h
  exact return_stack rfl hk h

/-- The stack as the quadwords below its last one, and the last one, first. -/
theorem cut_top {S : List UInt8} {k : Nat} {w : BitVec 64} {m : Mem 64} {X : Mem 64 → Prop}
    (hS : S.length = 8 * (k + 1)) (hl : S.length ≤ 2 ^ 64) (h : m =⋆ Eq (S.At w) ⋆ X) :
    ∃ L C : List UInt8, L.length = 8 * k ∧ C.length = 8 ∧
      (m =⋆ Eq (C.At (w + BitVec.ofNat 64 (8 * k))) ⋆ (Eq (L.At w) ⋆ X)) := by
  have h1 : (S.take (8 * k)).length = 8 * k := by rw [List.length_take]; omega
  have h2 : (S.drop (8 * k)).length = 8 := by rw [List.length_drop]; omega
  have e := Mem.At_append_sep (S.take (8 * k)) (S.drop (8 * k)) w (by rw [h1, h2]; omega)
  rw [List.take_append_drop, h1] at e
  rw [e, sep_assoc] at h
  exact ⟨_, _, h1, h2, swap h⟩

/-- The stack again, from the quadwords below its last one and the last one. -/
theorem join_top {L C : List UInt8} {k : Nat} {w : BitVec 64} {m : Mem 64} {X : Mem 64 → Prop}
    (hL : L.length = 8 * k) (hC : C.length = 8) (hk : 8 * (k + 1) ≤ 2 ^ 64)
    (h : m =⋆ Eq (C.At (w + BitVec.ofNat 64 (8 * k))) ⋆ (Eq (L.At w) ⋆ X)) :
    ∃ S : List UInt8, S.length = 8 * (k + 1) ∧ (m =⋆ Eq (S.At w) ⋆ X) := by
  have h' := swap h
  rw [← sep_assoc, ← hL, ← Mem.At_append_sep L C w (by rw [hL, hC]; omega)] at h'
  exact ⟨L ++ C, by rw [List.length_append, hL, hC]; omega, h'⟩

/-- Eight bytes with their quadword replaced are the bytes of the quadword. -/
theorem setQword_cell {C : List UInt8} (v : BitVec 64) (hC : C.length = 8) :
    setQword C 0 v = Int.toBytes 8 v.toInt := by
  rw [setQword, Nat.mul_zero, List.take_zero, List.nil_append,
    List.drop_of_length_le (by omega), List.append_nil]

/-- The quadword `v` in the quadword `j` of the stack is the argument on the stack of a procedure
whose return address is in the quadword before. -/
theorem stackArg_eq (w v : BitVec 64) {j k : Nat} (hj : j = k + 1) :
    Eq ((Int.toBytes 8 v.toInt).At (w + BitVec.ofNat 64 (8 * j))) =
      StackArg v (w + BitVec.ofNat 64 (8 * k)) := by
  subst hj
  rw [StackArg, ← add_qwords w k 1]

/-! ## The way back -/

/-- **The way back gives the concrete state before the call.** The frame `T` holds the two copies
of the concrete state `B`, which has `n` blocks: what a call of the AC can write, at the quadword 2,
and what adding a block can write, at the quadword 219. The call wrote only quadwords of these two
kinds, which gave `B₁`; then `.LblockRestore` and `.LacRestore` wrote the copies back. -/
theorem tick_undo {B B₁ B₂ B₃ T : List UInt8} {n : Nat} (ha : AcSaved B T T 2)
    (hb : BlockSaved B T T 219) (hl : B₁.length = B.length) (hn : (qwordAt B 97).toNat = n)
    (hB : ∀ x, ¬ BlockWritten n x → ¬ AcWritten x → qwordAt B₁ x = qwordAt B x)
    (hr : BlockRestored T B₁ B₂ 219) (hr' : AcRestored T B₂ B₃ 2) (hlen : B.length = 6310912) :
    B₃ = B := by
  have hn2 : (qwordAt T (219 + 97)).toNat = n := by rw [hb.head 97 (by decide)]; exact hn
  refine eq_of_qwordAt 788864 (by rw [hr'.length, hr.length, hl, hlen]) (by rw [hlen])
    fun x hx => ?_
  by_cases h1 : 788679 ≤ x
  · obtain ⟨y, rfl⟩ : ∃ y, x = 788679 + y := ⟨x - 788679, by omega⟩
    rw [hr'.ac y (by omega), ha.ac y (by omega)]
  · by_cases h2 : ∃ i, i < 16 ∧ (x = 786889 + 117 * i ∨ x = 786889 + 117 * i + 1)
    · obtain ⟨i, hi, rfl | rfl⟩ := h2
      · exact (hr'.stamps i 0 hi (by decide)).trans (ha.stamps i 0 hi (by decide))
      · exact (hr'.stamps i 1 hi (by decide)).trans (ha.stamps i 1 hi (by decide))
    · have hna : ¬ AcWritten x := fun h => h.elim (fun h' => h1 h'.1) h2
      rw [hr'.rest x hna]
      by_cases h3 : x < 102
      · rw [hr.head x h3, hb.head x h3]
      · by_cases h4 : n < 16 ∧ 102 + 49167 * n ≤ x ∧ x < 102 + 49167 * n + 49167
        · obtain ⟨h16, h5, h6⟩ := h4
          obtain ⟨y, rfl⟩ : ∃ y, x = 102 + 49167 * n + y := ⟨x - (102 + 49167 * n), by omega⟩
          rw [hr.block n hn2 h16 y (by omega), hb.block n hn h16 y (by omega)]
        · by_cases h5 : n < 16 ∧ 786774 + 117 * n ≤ x ∧ x < 786774 + 117 * n + 117
          · obtain ⟨h16, h6, h7⟩ := h5
            obtain ⟨y, rfl⟩ : ∃ y, x = 786774 + 117 * n + y := ⟨x - (786774 + 117 * n), by omega⟩
            rw [hr.metadata n hn2 h16 y (by omega), hb.metadata n hn h16 y (by omega)]
          · have hw : ¬ BlockWritten n x := fun h =>
              h.elim h3 fun h' => h'.2.elim (fun a => h4 ⟨h'.1, a⟩) fun a => h5 ⟨h'.1, a⟩
            rw [hr.rest n hn2 x hw, hB x hw hna]

/-! ## The wipe of the tick output -/

/-- The bytes `W` are a tick output of zeros. -/
@[expose] def Wiped (W : List UInt8) : Prop := W.length = 1064 ∧ ∀ j, j < 133 → qwordAt W j = 0#64

-- The quadwords of a tick output and of the frame of the call, tied to the constants of the layout.
example : tickQwords = 133 ∧ 8 * tickQwords = 1064 ∧ acCopyQwords = 217 ∧
    2 + acCopyQwords = 219 ∧ 8 * (2 + acCopyQwords + blockCopyQwords) = 396840 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

section
variable {P : Program} [layout : WellFormedLayout P] {post : MachineState → Prop} {b : Nat}
  {s : MachineData} {f : StatusFlags} {g : Reg64s} {m : Mem 64} {B T S U W : List UInt8}
  {p q w u o r : BitVec 64} {R : Mem 64 → Prop}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

set_option maxRecDepth 100000 in
/-- **`.LtickWipe`**: the 133 quadwords of the tick output `W`, to which `r15` points, get 0. Only
`rax`, `rcx` and the x86-64 flags change. -/
theorem tickWipe_exec {Δ n k : Nat} {ra : Int64} (hQ : HasAt P (nodeOnTickCode Δ n) b)
    (hm : m =⋆ Eq (W.At o) ⋆ (Eq (S.At w) ⋆ R)) (hW : W.length = 1064) (hS : S.length ≤ 2 ^ 64)
    (h15 : g.get64 .r15 = o) (hsp : g.get64 .rsp = w + BitVec.ofNat 64 (8 * k))
    (hk : 8 * (k + 1) ≤ S.length) (hra : qwordAt S k = ra.toBitVec)
    (done : ∀ g' f' m' W', Keeps [.rax, .rcx, .rsp] g g' →
      g'.get64 .rsp = w + BitVec.ofNat 64 (8 * (k + 1)) →
      (m' =⋆ Eq (W'.At o) ⋆ (Eq (S.At w) ⋆ R)) → Wiped W' → Runs ⟨stateOf s g' f' m', ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf (b + 131)⟩ := by
  have hAgain : P.findIdx? (·.isLabel ".LtickWipeQword") = some (b + 134) := hQ.label _ 134 rfl
  -- One quadword: the quadword `j` gets 0, and the counter goes to `j + 1`.
  have body : ∀ j g' f' m' W', j < 133 → Keeps [.rax, .rcx] g g' → g'.get64 .rax = 0#64 →
      g'.get64 .rcx = BitVec.ofNat 64 j → (m' =⋆ Eq (W'.At o) ⋆ (Eq (S.At w) ⋆ R)) →
      W'.length = 1064 → (∀ i, i < j → qwordAt W' i = 0#64) →
      (∀ g2 f2 m2 W2, Keeps [.rax, .rcx] g g2 → g2.get64 .rax = 0#64 →
        g2.get64 .rcx = BitVec.ofNat 64 (j + 1) →
        (m2 =⋆ Eq (W2.At o) ⋆ (Eq (S.At w) ⋆ R)) → W2.length = 1064 →
        (∀ i, i < j + 1 → qwordAt W2 i = 0#64) → f2.cf = decide (j + 1 < 133) →
        Runs ⟨stateOf s g2 f2 m2, (exe).addrOf (b + 138)⟩) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 134)⟩ := by
    intro j g' f' m' W' hj hg hax hcx hm' hl hz cont
    refine label_step (hQ.code 134 _ rfl) ?_
    refine store_index_step j (hQ.code 135 _ rfl) hm' (by omega) (by omega)
      ((addr_index (b := 0) ((hg .r15 (by decide)).trans h15) hcx rfl).trans
        (by rw [Nat.zero_add])) hax fun m2 hm2 => ?_
    refine inc_step (hQ.code 136 _ rfl) (v := BitVec.ofNat 64 (j + 1))
      (by rw [hcx]; exact ofNat_succ j) fun f1 => ?_
    refine cmp_const_step (hQ.code 137 _ rfl) (w := BitVec.ofNat 64 (j + 1))
      (get64_set64_self _ _ _) (c := 133#64) rfl fun f2 _ hcf => ?_
    refine cont _ f2 m2 _ (hg.set (by decide) _) ((get64_set64_ne _ _ (by decide)).trans hax)
      (get64_set64_self _ _ _) hm2 ((length_setQword _ (by omega)).trans hl) (fun i hi => ?_) ?_
    · by_cases e : i = j
      · rw [e]; exact qwordAt_setQword_self _ (by omega)
      · rw [qwordAt_setQword_ne _ (by omega) (by omega)]; exact hz i (by omega)
    · rw [hcf, toNat_small (by omega)]
      rfl
  -- The quadwords, one by one: `j` of them are written, and `c + 1` are left.
  have loop : ∀ c j g' f' m' W', j + c = 132 → Keeps [.rax, .rcx] g g' → g'.get64 .rax = 0#64 →
      g'.get64 .rcx = BitVec.ofNat 64 j → (m' =⋆ Eq (W'.At o) ⋆ (Eq (S.At w) ⋆ R)) →
      W'.length = 1064 → (∀ i, i < j → qwordAt W' i = 0#64) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 134)⟩ := by
    intro c
    induction c with
    | zero =>
      intro j g' f' m' W' hj hg hax hcx hm' hl hz
      refine body j g' f' m' W' (by omega) hg hax hcx hm' hl hz
        fun g2 f2 m2 W2 hg2 _ _ hm2 hl2 hz2 hcf => ?_
      refine jb_step _ (hQ.code 138 _ rfl) hAgain hcf (fun h => absurd h (by omega)) fun _ => ?_
      refine return_step (hQ.code 139 _ rfl) (swap hm2) (by omega) hS
        ((hg2 .rsp (by decide)).trans hsp) hra ?_
      exact done _ _ _ W2 ((hg2.mono (by decide)).set (by decide) _) (get64_set64_self _ _ _)
        hm2 ⟨hl2, fun i hi => hz2 i (by omega)⟩
    | succ c ih =>
      intro j g' f' m' W' hj hg hax hcx hm' hl hz
      refine body j g' f' m' W' (by omega) hg hax hcx hm' hl hz
        fun g2 f2 m2 W2 hg2 hax2 hcx2 hm2 hl2 hz2 hcf => ?_
      exact jb_step _ (hQ.code 138 _ rfl) hAgain hcf
        (fun _ => ih (j + 1) g2 f2 m2 W2 (by omega) hg2 hax2 hcx2 hm2 hl2 hz2)
        fun h => absurd (show j + 1 < 133 by omega) h
  refine label_step (hQ.code 131 _ rfl) (clear_step (hQ.code 132 _ rfl) fun _ =>
    clear_step (hQ.code 133 _ rfl) fun f2 => ?_)
  exact loop 132 0 _ f2 m W (by omega) (by keeps_set)
    ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (get64_set64_self _ _ _)
    hm hW fun i hi => absurd hi (Nat.not_lt_zero i)

set_option maxRecDepth 100000 in
/-- A call of `.LtickWipe`. The stack gets the return address. -/
theorem call_tickWipe {Δ n k i : Nat} (hd : P[i]? = some (callTo ".LtickWipe"))
    (hQ : HasAt P (nodeOnTickCode Δ n) b) (hm : m =⋆ Eq (W.At o) ⋆ (Eq (S.At w) ⋆ R))
    (hW : W.length = 1064) (hS : S.length ≤ 2 ^ 64) (h15 : g.get64 .r15 = o)
    (hsp : g.get64 .rsp = w + BitVec.ofNat 64 (8 * (k + 1))) (hk : 8 * (k + 1) ≤ S.length)
    (done : ∀ g' f' m' W' S', Keeps [.rax, .rcx] g g' →
      (m' =⋆ Eq (W'.At o) ⋆ (Eq (S'.At w) ⋆ R)) → SameAbove (k + 1) S S' → Wiped W' →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine call_step _ hd (hQ.label _ 131 rfl) (swap hm) (by omega) hS hsp fun m1 hm1 => ?_
  refine tickWipe_exec hQ (swap hm1) hW (by rw [length_setQword _ (by omega)]; exact hS)
    ((get64_set64_ne _ _ (by decide)).trans h15) (get64_set64_self _ _ _)
    (by rw [length_setQword _ (by omega)]; exact hk) (qwordAt_setQword_self _ (by omega))
    fun g2 f2 m2 W2 hg2 hsp2 hm2 hw2 => ?_
  exact done _ _ _ _ _
    ((((Keeps.refl [.rsp, .rax, .rcx] g).set (by decide) _).trans (hg2.mono (by decide))).restore
      (hsp2.trans hsp.symm))
    hm2 (SameAbove.set _ (by omega) (Nat.lt_succ_self _)) hw2

/-! ## The frame -/

/-- The registers the start of the call writes. -/
@[expose] def tickFrameRegs : List Reg64 :=
  [.rsp, .rbx, .rbp, .r12, .r13, .r14, .r15, .r11, .rax, .rcx, .rdx, .r8, .r9, .r10]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **The frame of the node handler of a tick**: entered with the pointer to the concrete state `B`
in `rdi`, the proposer `π` in `r8` and the pointer to the tick output `W` in the third stack slot
above the return address, the callee-saved registers go to the stack `U`, and the call takes its
frame `T` below them, of `2 + acCopyQwords + blockCopyQwords` quadwords. The call goes on with the
concrete state in `rbx`, the time in `rbp`, the slot in `r12`, the validator in `r13`, its vote
permission in `r14` and the tick output in `r15`. The quadword 0 of the frame gets `π`, the
quadwords from 2 on the copy of what a call of the AC can write of the concrete state (`AcSaved`),
and those from 219 on the copy of what adding a block can write (`BlockSaved`); the tick output is
wiped. The stack `S` below the frame is that of the procedures and the subroutines the call
calls. -/
theorem nodeOnTick_frame {Δ n ba bs bc : Nat} {π : BitVec 64}
    (hQ : HasAt P (nodeOnTickCode Δ n) b) (hAS : HasAt P acSave ba) (hBS : HasAt P blockSave bs)
    (hCP : HasAt P quadwordCopy bc)
    (hm : m =⋆ Eq (U.At u) ⋆ (Eq (T.At q) ⋆ (Eq (S.At w) ⋆ (Eq (B.At p) ⋆ (Eq (W.At o) ⋆
      (StackArg o (r + 16#64) ⋆ R))))))
    (hU : U.length = 56) (hT : T.length = 396840) (hS : S.length = 8 * 50914)
    (hB : B.length = 6310912) (hW : W.length = 1064)
    (hq : q = w + BitVec.ofNat 64 (8 * 50914)) (hu : u = q + BitVec.ofNat 64 396840)
    (hr : r = u + BitVec.ofNat 64 (8 * 6)) (hsp : g.get64 .rsp = r) (hdi : g.get64 .rdi = p)
    (h8 : g.get64 .r8 = π)
    (done : ∀ (g' : Reg64s) (f' : StatusFlags) (m' : Mem 64) (U' T' S' W' : List UInt8),
      Keeps tickFrameRegs g g' → g'.get64 .rsp = q → SavedOnStack U' g →
      qwordAt U' 6 = qwordAt U 6 →
      (m' =⋆ Eq (U'.At u) ⋆ (Eq (T'.At q) ⋆ (Eq (S'.At w) ⋆ (Eq (B.At p) ⋆ (Eq (W'.At o) ⋆
        (StackArg o (r + 16#64) ⋆ R)))))) →
      g'.get64 .rbx = p → g'.get64 .rbp = g.get64 .rsi → g'.get64 .r12 = g.get64 .rdx →
      g'.get64 .r13 = g.get64 .rcx → g'.get64 .r14 = g.get64 .r9 → g'.get64 .r15 = o →
      T'.length = 396840 → S'.length = 8 * 50914 → qwordAt T' 0 = π → AcSaved B T' T' 2 →
      BlockSaved B T' T' 219 → Wiped W' →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 20)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  refine label_step (hQ.code 0 _ rfl) ?_
  refine push_saved (i := b + 1) (hQ.code 1 _ rfl) (hQ.code 2 _ rfl) (hQ.code 3 _ rfl)
    (hQ.code 4 _ rfl) (hQ.code 5 _ rfl) (hQ.code 6 _ rfl) hm hU (hsp.trans hr)
    fun g0 m0 U0 hg0 hsp0 hU0 hra0 hm0 => ?_
  have hmY := hm0
  rw [order_arg] at hmY
  -- The frame, and the arguments go to the registers that keep them.
  show Runs ⟨_, (exe).addrOf (b + 7)⟩
  refine sub_step (hQ.code 7 _ rfl) (reads_const (v := BitVec.ofNat 64 396840) rfl) (x := u)
    (w := q) (hsp0.trans (BitVec.add_zero u)) (by rw [hu]; exact BitVec.add_sub_cancel _ _)
    fun f1 _ _ => ?_
  refine mov_step (hQ.code 8 _ rfl) (reads_reg (v := p)
    ((get64_set64_ne _ _ (by decide)).trans ((hg0 .rdi (by decide)).trans hdi))) ?_
  refine mov_step (hQ.code 9 _ rfl) (reads_reg (v := g.get64 .rsi)
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      (hg0 .rsi (by decide))))) ?_
  refine mov_step (hQ.code 10 _ rfl) (reads_reg (v := g.get64 .rdx)
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans (hg0 .rdx (by decide)))))) ?_
  refine mov_step (hQ.code 11 _ rfl) (reads_reg (v := g.get64 .rcx)
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
        (hg0 .rcx (by decide))))))) ?_
  refine mov_step (hQ.code 12 _ rfl) (reads_reg (v := g.get64 .r9)
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
        ((get64_set64_ne _ _ (by decide)).trans (hg0 .r9 (by decide)))))))) ?_
  refine mov_step (hQ.code 13 _ rfl)
    (reads_mem (X := Int.toBytes 8 o.toInt) (p := r + 16#64 + 8#64) (v := o) 0 hmY
      (by rw [Int.toBytes_length]) (by rw [Int.toBytes_length]; omega)
      (by
        rw [get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide),
          get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide),
          get64_set64_ne _ _ (by decide), get64_set64_self, hr, hu]
        exact output_addr q)
      (qwordAt_toBytes o)) ?_
  refine regs_named fun g1 e1 => ?_
  have hk1 : Keeps [.rsp, .rbx, .rbp, .r12, .r13, .r14, .r15] g0 g1 := by
    rw [e1]
    exact (((((((Keeps.refl _ g0).set (by decide) _).set (by decide) _).set (by decide) _).set
      (by decide) _).set (by decide) _).set (by decide) _).set (by decide) _
  have hsp1 : g1.get64 .rsp = q := by rw [e1]; reg_read
  have hbx1 : g1.get64 .rbx = p := by rw [e1]; reg_read
  have hbp1 : g1.get64 .rbp = g.get64 .rsi := by rw [e1]; reg_read
  have h121 : g1.get64 .r12 = g.get64 .rdx := by rw [e1]; reg_read
  have h131 : g1.get64 .r13 = g.get64 .rcx := by rw [e1]; reg_read
  have h141 : g1.get64 .r14 = g.get64 .r9 := by rw [e1]; reg_read
  have h151 : g1.get64 .r15 = o := by rw [e1]; reg_read
  clear e1
  have hdi1 : g1.get64 .rdi = p := (hk1 .rdi (by decide)).trans ((hg0 .rdi (by decide)).trans hdi)
  have h81 : g1.get64 .r8 = π := (hk1 .r8 (by decide)).trans ((hg0 .r8 (by decide)).trans h8)
  -- The proposer goes to the frame.
  refine store_step 0 (hQ.code 14 _ rfl) (swap hm0) (by rw [hT]; decide) (by rw [hT]; decide)
    (addr_of hsp1 rfl) h81 fun m1 hm1 => ?_
  have hT1 : (setQword T 0 π).length = 396840 :=
    (length_setQword π (by rw [hT]; decide)).trans hT
  -- The copy of what a call of the AC can write.
  refine lea_step (hQ.code 15 _ rfl) (v := q + BitVec.ofNat 64 (8 * 2)) (addr_of hsp1 rfl) ?_
  rw [order_copy] at hm1
  refine call_acSave (hQ.code 16 _ rfl) hAS hCP (k := 50912) (c := 2) hm1 hB
    (by rw [hT1]; decide) (by rw [hS]; decide) ((get64_set64_ne _ _ (by decide)).trans hdi1)
    (get64_set64_self _ _ _) (by rw [hT1]; decide)
    ((get64_set64_ne _ _ (by decide)).trans (hsp1.trans hq)) (by rw [hS])
    fun g2 f2 m2 T2 S2 hk2 hm2 hS2 hsv2 => ?_
  have hT2 : T2.length = 396840 := hsv2.length.trans hT1
  have hS2l : S2.length = 8 * 50914 := hS2.1.trans hS
  have hsp2 : g2.get64 .rsp = q :=
    (hk2 .rsp (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hsp1)
  have hdi2 : g2.get64 .rdi = p :=
    (hk2 .rdi (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hdi1)
  -- The copy of what adding a block can write.
  refine lea_step (hQ.code 17 _ rfl) (v := q + BitVec.ofNat 64 (8 * 219)) (addr_of hsp2 rfl) ?_
  refine call_blockSave (hQ.code 18 _ rfl) hBS hCP (k := 50912) (c := 219) hm2 hB
    (by rw [hT2]; decide) (by rw [hS2l]; decide) ((get64_set64_ne _ _ (by decide)).trans hdi2)
    (get64_set64_self _ _ _) (by rw [hT2])
    ((get64_set64_ne _ _ (by decide)).trans (hsp2.trans hq)) (by rw [hS2l])
    fun g3 f3 m3 T3 S3 hk3 hm3 hS3 hsv3 => ?_
  have hT3 : T3.length = 396840 := hsv3.length.trans hT2
  have hS3l : S3.length = 8 * 50914 := hS3.1.trans hS2l
  have k12 : Keeps [.r11, .rax, .rcx, .rdx, .r8, .r9, .r10] g1 g2 :=
    ((Keeps.refl _ g1).set (by decide) _).trans (hk2.mono (by decide))
  have k13 : Keeps [.r11, .rax, .rcx, .rdx, .r8, .r9, .r10] g1 g3 :=
    (k12.set (by decide) _).trans (hk3.mono (by decide))
  -- The tick output is wiped.
  rw [order_wipe] at hm3
  refine call_tickWipe (hQ.code 19 _ rfl) hQ (k := 50913) hm3 hW (by rw [hS3l]; decide)
    ((k13 .r15 (by decide)).trans h151) (((k13 .rsp (by decide)).trans hsp1).trans hq)
    (by rw [hS3l]) fun g4 f4 m4 W4 S4 hk4 hm4 hS4 hw4 => ?_
  rw [order_back] at hm4
  have k14 : Keeps [.r11, .rax, .rcx, .rdx, .r8, .r9, .r10] g1 g4 :=
    k13.trans (hk4.mono (by decide))
  refine done g4 f4 m4 U0 T3 S4 W4
    (((hg0.mono (by decide)).trans (hk1.mono (by decide))).trans (k14.mono (by decide)))
    ((k14 .rsp (by decide)).trans hsp1) hU0 hra0 hm4 ((k14 .rbx (by decide)).trans hbx1)
    ((k14 .rbp (by decide)).trans hbp1) ((k14 .r12 (by decide)).trans h121)
    ((k14 .r13 (by decide)).trans h131) ((k14 .r14 (by decide)).trans h141)
    ((k14 .r15 (by decide)).trans h151) hT3 (hS4.1.trans hS3l) ?_
    ⟨rfl, fun x hx => (hsv3.rest _ (.inl (by omega))).trans (hsv2.ac x hx),
      fun i x hi hx => (hsv3.rest _ (.inl (by omega))).trans (hsv2.stamps i x hi hx),
      fun _ _ => rfl⟩
    ⟨rfl, hsv3.head, hsv3.block, hsv3.metadata, fun _ _ => rfl⟩ hw4
  rw [hsv3.rest 0 (.inl (by decide)), hsv2.rest 0 (.inl (by decide))]
  exact qwordAt_setQword_self π (by rw [hT]; decide)

/-! ## The proposer -/

set_option maxRecDepth 100000 in
/-- **The proposer of the slot**: the frame `T` keeps it in its quadword 0. When it is below `n`
the call goes on, and when it is not the call goes to `.LtickReject`. -/
theorem nodeOnTick_proposer {Δ n : Nat} {π : BitVec 64} (hn : n < 2 ^ 64)
    (hQ : HasAt P (nodeOnTickCode Δ n) b) (hm : m =⋆ Eq (T.At q) ⋆ R) (hT : T.length = 396840)
    (hsp : g.get64 .rsp = q) (hπ : qwordAt T 0 = π)
    (reject : ¬ π.toNat < n → ∀ (g' : Reg64s) (f' : StatusFlags), Keeps [.rax, .rcx] g g' →
      Runs ⟨stateOf s g' f' m, (exe).addrOf (b + 114)⟩)
    (pass : π.toNat < n → ∀ (g' : Reg64s) (f' : StatusFlags), Keeps [.rax, .rcx] g g' →
      Runs ⟨stateOf s g' f' m, (exe).addrOf (b + 24)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf (b + 20)⟩ := by
  have hRej : P.findIdx? (·.isLabel ".LtickReject") = some (b + 114) := hQ.label _ 114 rfl
  refine mov_step (hQ.code 20 _ rfl) (reads_mem (X := T) (p := q) 0 hm (by rw [hT]; decide)
    (by rw [hT]; decide) (addr_of hsp rfl) hπ) ?_
  refine const_step (hQ.code 21 _ rfl) (c := BitVec.ofNat 64 n) Int64.toBitVec_ofNat' ?_
  refine compare_step (hQ.code 22 _ rfl)
    (reads_reg (v := π) ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)))
    (reads_reg (v := BitVec.ofNat 64 n) (get64_set64_self _ _ _)) fun f2 _ hcf => ?_
  rw [toNat_small hn] at hcf
  exact jae_step _ (hQ.code 23 _ rfl) hRej hcf (fun h => reject h _ f2 (by keeps_set))
    fun h => pass h _ f2 (by keeps_set)

/-! ## The call of `ac_on_tick` -/

/-- The registers the calls of the procedures write: those the calling convention lets a procedure
write. -/
@[expose] def tickCallRegs : List Reg64 := [.rdi, .rsi, .rax, .rcx, .rdx, .r8, .r9, .r10, .r11]

/-- **What the procedure of `ac_on_tick` leaves**, called on the concrete state `B` at the time `τ`
of the slot `σ`, for the validator `v` with the vote permission `pm`: the concrete state `B'`, and
`x` in `rax` and `y` in `rdx`. Either the time and the slot do not pass its checks or `v` is not
below `n`, and it returns 0 in both registers and leaves `B`; or it leaves what `AcOnTickLeft`
says. -/
@[expose] def TickAcLeft (sp : AC.ACParams) (Δ : Nat) (B B' : List UInt8)
    (σ τ v pm x y : BitVec 64) : Prop :=
  (x = 0#64 ∧ y = 0#64 ∧ B' = B ∧
      ¬ (SlotPasses Δ sp.k (qwordAt B acAt).toNat τ.toNat σ.toNat ∧ v.toNat < sp.n)) ∨
    (SlotPasses Δ sp.k (qwordAt B acAt).toNat τ.toNat σ.toNat ∧ ∃ hv : v.toNat < sp.n,
      AcOnTickLeft sp B B' σ τ pm ⟨v.toNat, hv⟩ x y)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **The call of the procedure of `ac_on_tick`**: with the concrete state `B` in `rbx`, the time
`τ` in `rbp`, the slot `σ` in `r12`, the validator `v` in `r13`, its vote permission `pm` in `r14`
and the tick output `W` in `r15`, the call passes them, and the procedure returns with the stack
pointer and the registers it may not write as they were. What it leaves is `TickAcLeft`, for the
concrete state `B`, which satisfies the representation invariant and has a block with the root of
`F`. When it returns 0 the call goes to `.LtickReject`. Else the call goes on at `.LtickProposal`;
when it returned 2, a vote, the quadword 0 of the tick output gets 1 and the quadword 1 the head of
the vote. -/
theorem nodeOnTick_tick (sp : AC.ACParams) {Δ bt : Nat} {τ σ v pm : BitVec 64}
    (hΔ : sp.Δ = (Δ : Int)) (hΔl : Δ < 2 ^ 64) (hn : sp.n ≤ validatorLimit)
    (hk : sp.k ≤ lockWindowLimit) (hcm : sp.committeeSize < 2 ^ 64) (hcc : sp.c < 2 ^ 64)
    (hgr : sp.genesisRoot < 2 ^ 64) (hQ : HasAt P (nodeOnTickCode Δ sp.n) b)
    (hAT : HasAt P (acOnTickCode Δ sp.k sp.n) bt)
    (vp : VoteParts P Δ sp.k sp.c sp.n sp.committeeSize sp.optimistic) {bcf : Nat}
    (hCf : HasAt P (confirmation Δ sp.k sp.genesisRoot sp.committeeSize) bcf)
    {pre rest : Program} (hpre : pre.length = bt + 1 + 9)
    (hP : P = pre ++ (slotCheck Δ sp.k (".LacOnTick" ++ "Refuse") ++ rest))
    (hreject : (".LacOnTick" ++ "Refuse") ∈
      Kraken.Program.labels (slotCheck Δ sp.k (".LacOnTick" ++ "Refuse") ++ rest : Program))
    (hbound : (slotCheck Δ sp.k (".LacOnTick" ++ "Refuse") ++ rest : Program).usedLabels ⊆
      Kraken.Program.labels (slotCheck Δ sp.k (".LacOnTick" ++ "Refuse") ++ rest : Program))
    (hm : m =⋆ Eq (S.At w) ⋆ (Eq (B.At p) ⋆ (Eq (W.At o) ⋆ R)))
    (hB : B.length = 6310912) (hI : InvNode sp.n B)
    (hF : ∃ i, i < blockCount B ∧ blockRoot B i = rootF B) (hS : S.length = 8 * 50914)
    (hW : W.length = 1064) (hq : q = w + BitVec.ofNat 64 (8 * 50914)) (hsp : g.get64 .rsp = q)
    (hbx : g.get64 .rbx = p) (hbp : g.get64 .rbp = τ) (h12 : g.get64 .r12 = σ)
    (h13 : g.get64 .r13 = v) (h14 : g.get64 .r14 = pm) (h15 : g.get64 .r15 = o)
    (reject : ∀ (s1 : MachineData) (g1 : Reg64s) (f1 : StatusFlags) (m1 : Mem 64)
      (B' S' : List UInt8) (y : BitVec 64), s1.df = s.df → Keeps tickCallRegs g g1 →
      B'.length = 6310912 → S'.length = 8 * 50914 →
      (m1 =⋆ Eq (S'.At w) ⋆ (Eq (B'.At p) ⋆ (Eq (W.At o) ⋆ R))) →
      TickAcLeft sp Δ B B' σ τ v pm 0#64 y →
      Runs ⟨stateOf s1 g1 f1 m1, (exe).addrOf (b + 114)⟩)
    (done : ∀ (s1 : MachineData) (g1 : Reg64s) (f1 : StatusFlags) (m1 : Mem 64)
      (B' S' W' : List UInt8) (x y : BitVec 64), s1.df = s.df → Keeps tickCallRegs g g1 →
      B'.length = 6310912 → S'.length = 8 * 50914 → W'.length = 1064 →
      (m1 =⋆ Eq (S'.At w) ⋆ (Eq (B'.At p) ⋆ (Eq (W'.At o) ⋆ R))) → x ≠ 0#64 →
      TickAcLeft sp Δ B B' σ τ v pm x y →
      ((x ≠ 2#64 ∧ W' = W) ∨ (x = 2#64 ∧ W' = setQword (setQword W 0 1#64) 1 y)) →
      Runs ⟨stateOf s1 g1 f1 m1, (exe).addrOf (b + 37)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf (b + 24)⟩ := by
  have hRej : P.findIdx? (·.isLabel ".LtickReject") = some (b + 114) := hQ.label _ 114 rfl
  have hProp : P.findIdx? (·.isLabel ".LtickProposal") = some (b + 37) := hQ.label _ 37 rfl
  -- The arguments.
  refine mov_step (hQ.code 24 _ rfl) (reads_reg hbx) ?_
  refine mov_step (hQ.code 25 _ rfl)
    (reads_reg (v := τ) ((get64_set64_ne _ _ (by decide)).trans hbp)) ?_
  refine mov_step (hQ.code 26 _ rfl) (reads_reg (v := σ) (by reg_read; exact h12)) ?_
  refine mov_step (hQ.code 27 _ rfl) (reads_reg (v := v) (by reg_read; exact h13)) ?_
  refine mov_step (hQ.code 28 _ rfl) (reads_reg (v := pm) (by reg_read; exact h14)) ?_
  refine regs_named fun g1 e1 => ?_
  have hk1 : Keeps (.rsp :: tickCallRegs) g g1 := by
    rw [e1]
    exact (((((Keeps.refl _ g).set (by decide) _).set (by decide) _).set (by decide) _).set
      (by decide) _).set (by decide) _
  have hdi1 : g1.get64 .rdi = p := by rw [e1]; reg_read
  have hsi1 : g1.get64 .rsi = τ := by rw [e1]; reg_read
  have hdx1 : g1.get64 .rdx = σ := by rw [e1]; reg_read
  have hcx1 : g1.get64 .rcx = v := by rw [e1]; reg_read
  have h81 : g1.get64 .r8 = pm := by rw [e1]; reg_read
  have hsp1 : g1.get64 .rsp = w + BitVec.ofNat 64 (8 * (50913 + 1)) := by
    rw [e1]; reg_read; exact hsp.trans hq
  clear e1
  -- The call.
  refine call_step _ (hQ.code 29 _ rfl) (hAT.label _ 0 rfl) hm (by rw [hS])
    (by rw [hS]; decide) hsp1 fun m1 hm1 => ?_
  refine eventually_trans _ _ _ _ (acOnTick_exec
    (post := fun x => Eventually (step1 exe) post x) sp hΔ hΔl hn hk hcm hcc hgr hAT vp hCf hpre
    hP hreject hbound (stateOf s (g1.set64 .rsp (w + BitVec.ofNat 64 (8 * 50913))) f m1)
    ((exe).addrOf (b + 29 + 1)) B p σ τ v pm
    (Owned (8 * 50913 - 12144) w ⋆ (Eq (W.At o) ⋆ R)) hB hI hF
    ((get64_set64_ne _ _ (by decide)).trans hdi1) ((get64_set64_ne _ _ (by decide)).trans hsi1)
    ((get64_set64_ne _ _ (by decide)).trans hdx1) ((get64_set64_ne _ _ (by decide)).trans hcx1)
    ((get64_set64_ne _ _ (by decide)).trans h81)
    (call_reserve 12144 (k := 50913) hS (by rw [hS]; decide) (by decide) hm1) ?_) fun _ h => h
  intro st B' hdf hkeep hsp' hB' hmem hcase
  obtain ⟨S', hS', hmem'⟩ := return_reserve (k := 50913) (w := w)
    (r := w + BitVec.ofNat 64 (8 * 50913)) rfl (by decide) (by decide) hmem
  have hspq : st.regs.get64 .rsp = g.get64 .rsp :=
    (hsp'.trans (add_qwords w 50913 1)).trans (hsp.trans hq).symm
  have hkk : Keeps tickCallRegs g st.regs :=
    ((hk1.set (by decide) _).trans (hkeep.mono (by decide))).restore hspq
  have hleft : TickAcLeft sp Δ B B' σ τ v pm (st.regs.get64 .rax) (st.regs.get64 .rdx) := hcase
  have h15' : st.regs.get64 .r15 = o := (hkk .r15 (by decide)).trans h15
  -- Its result.
  show Runs ⟨stateOf st st.regs st.status st.dmem, (exe).addrOf (b + 30)⟩
  refine test_step (hQ.code 30 _ rfl) rfl fun f1 hz =>
    jz_step _ (hQ.code 31 _ rfl) hRej hz (fun h0 => ?_) fun hne => ?_
  · rw [h0] at hleft
    exact reject st st.regs f1 st.dmem B' S' _ hdf hkk hB' hS' hmem' hleft
  refine cmp_const_step (hQ.code 32 _ rfl) rfl (c := 2#64) rfl fun f2 hz2 _ =>
    jnz_step _ (hQ.code 33 _ rfl) hProp hz2 (fun h2 => ?_) fun h2 => ?_
  · exact done st st.regs f2 st.dmem B' S' W _ _ hdf hkk hB' hS' hW hmem' hne hleft
      (.inl ⟨h2, rfl⟩)
  -- The vote goes to the tick output.
  refine const_step (hQ.code 34 _ rfl) (c := 1#64) rfl ?_
  rw [third_first] at hmem'
  refine store_step 0 (hQ.code 35 _ rfl) hmem' (by rw [hW]; decide) (by rw [hW]; decide)
    (addr_of ((get64_set64_ne _ _ (by decide)).trans h15') rfl) (get64_set64_self _ _ _)
    fun m2 hm2 => ?_
  have hW1 : (setQword W 0 1#64).length = 1064 :=
    (length_setQword _ (by rw [hW]; decide)).trans hW
  refine store_step 1 (hQ.code 36 _ rfl) hm2 (by rw [hW1]; decide) (by rw [hW1]; decide)
    (addr_of ((get64_set64_ne _ _ (by decide)).trans h15') rfl)
    (v := st.regs.get64 .rdx) (get64_set64_ne _ _ (by decide)) fun m3 hm3 => ?_
  rw [← third_first] at hm3
  exact done st _ f2 m3 B' S' _ _ _ hdf (hkk.set (by decide) _) hB' hS'
    ((length_setQword _ (by rw [hW1]; decide)).trans hW1) hm3 hne hleft (.inr ⟨h2, rfl⟩)

/-! ## Whether a proposal is due -/

/-- **A proposal is due** at the time `τ` of the slot `σ`, for the validator `v` and the proposer
`π` of the slot: the slot is after 0, `v` is the proposer, and `τ` is the start of the slot. -/
@[expose] def ProposalDue (Δ : Nat) (σ τ v π : BitVec 64) : Prop :=
  σ ≠ 0#64 ∧ π = v ∧ τ.toNat = 4 * (Δ * σ.toNat)

/-- A quadword is `4·D` when it is the quadword of `D + D + (D + D)`, which fits. -/
private theorem start_iff {τ : BitVec 64} {D : Nat} (h : 4 * D < 2 ^ 64) :
    τ = BitVec.ofNat 64 (D + D + (D + D)) ↔ τ.toNat = 4 * D := by
  constructor
  · intro e
    rw [e, toNat_small (by omega)]
    omega
  · intro e
    refine BitVec.eq_of_toNat_eq ?_
    rw [e, toNat_small (by omega)]
    omega

set_option maxRecDepth 100000 in
/-- **Whether a proposal is due**: from `.LtickProposal`, with the time `τ` in `rbp`, the slot `σ`
in `r12`, the validator `v` in `r13` and the proposer `π` in the quadword 0 of the frame `T`, where
`4Δ·σ` fits in a quadword. When a proposal is due (`ProposalDue`) the call goes on, with `σ` in
`rdx`; else it goes to `.LtickFG`. -/
theorem nodeOnTick_due {Δ n : Nat} {τ σ v π : BitVec 64} (hΔl : Δ < 2 ^ 64)
    (hfit : 4 * (Δ * σ.toNat) < 2 ^ 64) (hQ : HasAt P (nodeOnTickCode Δ n) b)
    (hm : m =⋆ Eq (T.At q) ⋆ R) (hT : T.length = 396840) (hsp : g.get64 .rsp = q)
    (hπ : qwordAt T 0 = π) (hbp : g.get64 .rbp = τ) (h12 : g.get64 .r12 = σ)
    (h13 : g.get64 .r13 = v)
    (skip : ¬ ProposalDue Δ σ τ v π → ∀ (g' : Reg64s) (f' : StatusFlags),
      Keeps [.rax, .rcx, .rdx] g g' → Runs ⟨stateOf s g' f' m, (exe).addrOf (b + 87)⟩)
    (due : ProposalDue Δ σ τ v π → ∀ (g' : Reg64s) (f' : StatusFlags),
      Keeps [.rax, .rcx, .rdx] g g' → g'.get64 .rdx = σ →
      Runs ⟨stateOf s g' f' m, (exe).addrOf (b + 49)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf (b + 37)⟩ := by
  have hFG : P.findIdx? (·.isLabel ".LtickFG") = some (b + 87) := hQ.label _ 87 rfl
  have hD : Δ * σ.toNat < 2 ^ 64 := by omega
  refine label_step (hQ.code 37 _ rfl) (test_step (hQ.code 38 _ rfl) h12 fun f1 hz =>
    jz_step _ (hQ.code 39 _ rfl) hFG hz (fun h0 => skip (fun h => h.1 h0) _ f1 (Keeps.refl _ _))
      fun hσ => ?_)
  refine cmp_mem_step 0 (hQ.code 40 _ rfl) hm (by rw [hT]; decide) (by rw [hT]; decide)
    (addr_of hsp rfl) h13 fun f2 hz2 _ =>
    jnz_step _ (hQ.code 41 _ rfl) hFG hz2
      (fun hne => skip (fun h => hne (hπ.trans h.2.1)) _ f2 (Keeps.refl _ _)) fun hv => ?_
  -- `4Δ·σ`.
  refine mov_step (hQ.code 42 _ rfl) (reads_reg h12) ?_
  refine const_step (hQ.code 43 _ rfl) (c := BitVec.ofNat 64 Δ) Int64.toBitVec_ofNat' ?_
  refine mulx_step (hQ.code 44 _ rfl) (x := σ) (y := BitVec.ofNat 64 Δ)
    (w := BitVec.ofNat 64 (Δ * σ.toNat))
    ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (get64_set64_self _ _ _)
    (by rw [toNat_small hD, toNat_small hΔl]) fun hi => ?_
  refine add_step (hQ.code 45 _ rfl)
    (v := BitVec.ofNat 64 (Δ * σ.toNat + Δ * σ.toNat))
    (by
      rw [get64_set64_ne _ _ (by decide), get64_set64_self]
      exact (BitVec.ofNat_add ..).symm) fun f3 => ?_
  refine add_step (hQ.code 46 _ rfl)
    (v := BitVec.ofNat 64 (Δ * σ.toNat + Δ * σ.toNat + (Δ * σ.toNat + Δ * σ.toNat)))
    (by
      rw [get64_set64_self]
      exact (BitVec.ofNat_add ..).symm) fun f4 => ?_
  refine regs_named fun g1 e1 => ?_
  have hk1 : Keeps [.rax, .rcx, .rdx] g g1 := by
    rw [e1]
    exact ((((((Keeps.refl _ g).set (by decide) _).set (by decide) _).set (by decide) _).set
      (by decide) _).set (by decide) _).set (by decide) _
  have hax1 : g1.get64 .rax =
      BitVec.ofNat 64 (Δ * σ.toNat + Δ * σ.toNat + (Δ * σ.toNat + Δ * σ.toNat)) := by
    rw [e1]; reg_read
  have hdx1 : g1.get64 .rdx = σ := by rw [e1]; reg_read
  clear e1
  refine compare_step (hQ.code 47 _ rfl) (reads_reg ((hk1 .rbp (by decide)).trans hbp))
    (reads_reg hax1) fun f5 hz5 _ =>
    jnz_step _ (hQ.code 48 _ rfl) hFG hz5
      (fun hne => skip (fun h => hne ((start_iff hfit).2 h.2.2)) _ f5 hk1) fun hτ => ?_
  exact due ⟨hσ, hπ.symm.trans hv, (start_iff hfit).1 hτ⟩ _ f5 hk1 hdx1

/-! ## The call of `ac_proposal` -/

/-- The bytes below the reserved stack, after the output of a called procedure. -/
private theorem reserve_order (C N B O V Y : Mem 64 → Prop) :
    (C ⋆ (N ⋆ (B ⋆ (O ⋆ (V ⋆ Y))))) = C ⋆ (N ⋆ (B ⋆ (V ⋆ (O ⋆ Y)))) := by ac_rfl

-- The quadwords of the payload of a proposal in a tick output, tied to the constants of the layout.
example : tickPayloadAt = 59 ∧ payloadQwords = 65 ∧ 8 * tickPayloadAt = 472 := ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **The call of the procedure of `ac_proposal`**: when a proposal is due, with the concrete state
`B` in `rbx`, the time `τ` in `rbp`, the slot `σ` in `rdx` and the tick output `W` in `r15`, the
call passes them and the pointer to the 65 quadwords of the payload in `W`, from the quadword 59 on,
and the procedure returns with the stack pointer and the registers it may not write as they were.
What it leaves is `ProposalOutcome`, with the bytes `V'` in the place of the payload. When it
returns 0 the call goes to `.LtickReject`, with the concrete state and the tick output as they
were; when it returns 2, a parent, the call goes on, with the root of the parent in `rdx`; else it
goes to `.LtickFG`. -/
theorem nodeOnTick_proposal {Δ κ c n committee bp : Nat} {on : Bool} {τ σ : BitVec 64}
    (hΔl : Δ < 2 ^ 64) (hκ : κ ≤ lockWindowLimit) (hn : n < 2 ^ 64) (hcm : committee < 2 ^ 64)
    (hQ : HasAt P (nodeOnTickCode Δ n) b) (hAP : HasAt P (acProposalCode Δ κ n) bp)
    (vp : VoteParts P Δ κ c n committee on) {pre rest : Program} (hpre : pre.length = bp + 5)
    (hP : P = pre ++ (slotCheck Δ κ ".LacProposalRefuse" ++ rest))
    (hreject : ".LacProposalRefuse" ∈
      Kraken.Program.labels (slotCheck Δ κ ".LacProposalRefuse" ++ rest : Program))
    (hbound : (slotCheck Δ κ ".LacProposalRefuse" ++ rest : Program).usedLabels ⊆
      Kraken.Program.labels (slotCheck Δ κ ".LacProposalRefuse" ++ rest : Program))
    (hm : m =⋆ Eq (S.At w) ⋆ (Eq (B.At p) ⋆ (Eq (W.At o) ⋆ R)))
    (hB : B.length = 6310912) (hI : InvNode n B) (hS : S.length = 8 * 50914)
    (hW : W.length = 1064) (hq : q = w + BitVec.ofNat 64 (8 * 50914)) (hsp : g.get64 .rsp = q)
    (hbx : g.get64 .rbx = p) (hbp : g.get64 .rbp = τ) (hdx : g.get64 .rdx = σ)
    (h15 : g.get64 .r15 = o)
    (reject : ∀ (s1 : MachineData) (g1 : Reg64s) (f1 : StatusFlags) (m1 : Mem 64)
      (S' : List UInt8), s1.df = s.df → Keeps tickCallRegs g g1 → S'.length = 8 * 50914 →
      (m1 =⋆ Eq (S'.At w) ⋆ (Eq (B.At p) ⋆ (Eq (W.At o) ⋆ R))) →
      ¬ SlotPasses Δ κ (qwordAt B acAt).toNat τ.toNat σ.toNat →
      Runs ⟨stateOf s1 g1 f1 m1, (exe).addrOf (b + 114)⟩)
    (skip : ∀ (s1 : MachineData) (g1 : Reg64s) (f1 : StatusFlags) (m1 : Mem 64)
      (B' S' V' : List UInt8) (x y : BitVec 64), s1.df = s.df → Keeps tickCallRegs g g1 →
      B'.length = 6310912 → S'.length = 8 * 50914 → V'.length = 520 →
      (m1 =⋆ Eq (S'.At w) ⋆ (Eq (B'.At p) ⋆ (Eq ((setWindow W 59 V').At o) ⋆ R))) →
      x ≠ 0#64 → x ≠ 2#64 →
      ProposalOutcome Δ κ n committee B B' (window W 59 65) V' τ σ x y →
      Runs ⟨stateOf s1 g1 f1 m1, (exe).addrOf (b + 87)⟩)
    (done : ∀ (s1 : MachineData) (g1 : Reg64s) (f1 : StatusFlags) (m1 : Mem 64)
      (B' S' V' : List UInt8) (y : BitVec 64), s1.df = s.df → Keeps tickCallRegs g g1 →
      B'.length = 6310912 → S'.length = 8 * 50914 → V'.length = 520 →
      (m1 =⋆ Eq (S'.At w) ⋆ (Eq (B'.At p) ⋆ (Eq ((setWindow W 59 V').At o) ⋆ R))) →
      g1.get64 .rdx = y →
      ProposalOutcome Δ κ n committee B B' (window W 59 65) V' τ σ 2#64 y →
      Runs ⟨stateOf s1 g1 f1 m1, (exe).addrOf (b + 57)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf (b + 49)⟩ := by
  have hRej : P.findIdx? (·.isLabel ".LtickReject") = some (b + 114) := hQ.label _ 114 rfl
  have hFG : P.findIdx? (·.isLabel ".LtickFG") = some (b + 87) := hQ.label _ 87 rfl
  have hwl : 8 * (59 + 65) ≤ W.length := by rw [hW]; decide
  have hV : (window W 59 65).length = 8 * 65 := length_window hwl
  -- The memory of the payload in the tick output.
  have e : ∀ V : List UInt8, V.length = 8 * 65 →
      (Eq ((setWindow W 59 V).At o) ⋆ R) =
        Eq (V.At (o + BitVec.ofNat 64 (8 * 59))) ⋆ (Around W o 59 65 ⋆ R) := fun V hVl => by
    rw [window_sep o hVl hwl (by rw [hW]; decide), sep_assoc]
  -- The arguments.
  refine mov_step (hQ.code 49 _ rfl) (reads_reg hbx) ?_
  refine mov_step (hQ.code 50 _ rfl)
    (reads_reg (v := τ) ((get64_set64_ne _ _ (by decide)).trans hbp)) ?_
  refine lea_step (hQ.code 51 _ rfl) (v := o + BitVec.ofNat 64 (8 * 59))
    (addr_of (by reg_read; exact h15) rfl) ?_
  refine regs_named fun g1 e1 => ?_
  have hk1 : Keeps (.rsp :: tickCallRegs) g g1 := by
    rw [e1]
    exact (((Keeps.refl _ g).set (by decide) _).set (by decide) _).set (by decide) _
  have hdi1 : g1.get64 .rdi = p := by rw [e1]; reg_read
  have hsi1 : g1.get64 .rsi = τ := by rw [e1]; reg_read
  have hcx1 : g1.get64 .rcx = o + BitVec.ofNat 64 (8 * 59) := by rw [e1]; reg_read
  have hdx1 : g1.get64 .rdx = σ := by rw [e1]; reg_read; exact hdx
  have hsp1 : g1.get64 .rsp = w + BitVec.ofNat 64 (8 * (50913 + 1)) := by
    rw [e1]; reg_read; exact hsp.trans hq
  clear e1
  -- The call.
  refine call_step _ (hQ.code 52 _ rfl) (hAP.label _ 0 rfl) hm (by rw [hS])
    (by rw [hS]; decide) hsp1 fun m1 hm1 => ?_
  rw [← setWindow_window hwl, e _ hV] at hm1
  have hc := call_reserve 9592 (k := 50913) hS (by rw [hS]; decide) (by decide) hm1
  rw [reserve_order] at hc
  refine eventually_trans _ _ _ _ (acProposal_exec
    (post := fun x => Eventually (step1 exe) post x) hΔl hκ hn hcm hAP vp.shared vp.joined
    vp.poolView vp.unlock vp.head hpre hP hreject hbound
    (stateOf s (g1.set64 .rsp (w + BitVec.ofNat 64 (8 * 50913))) f m1)
    ((exe).addrOf (b + 52 + 1)) B (window W 59 65) p (o + BitVec.ofNat 64 (8 * 59))
    (Owned (8 * 50913 - 9592) w ⋆ (Around W o 59 65 ⋆ R)) hB hV hI
    ((get64_set64_ne _ _ (by decide)).trans hdi1) ((get64_set64_ne _ _ (by decide)).trans hcx1)
    hc ?_) fun _ h => h
  intro st B' V' hdf hkeep hsp' hB' hV' hmem hcase
  rw [← reserve_order] at hmem
  obtain ⟨S', hS', hmem'⟩ := return_reserve (k := 50913) (w := w)
    (r := w + BitVec.ofNat 64 (8 * 50913)) rfl (by decide) (by decide) hmem
  rw [← e V' hV'] at hmem'
  have hspq : st.regs.get64 .rsp = g.get64 .rsp :=
    (hsp'.trans (add_qwords w 50913 1)).trans (hsp.trans hq).symm
  have hkk : Keeps tickCallRegs g st.regs :=
    ((hk1.set (by decide) _).trans (hkeep.mono (by decide))).restore hspq
  have key : ∀ t' σ' : BitVec 64, t' = τ → σ' = σ →
      ProposalOutcome Δ κ n committee B B' (window W 59 65) V' t' σ' (st.regs.get64 .rax)
        (st.regs.get64 .rdx) →
      ProposalOutcome Δ κ n committee B B' (window W 59 65) V' τ σ (st.regs.get64 .rax)
        (st.regs.get64 .rdx) := fun _ _ h1 h2 h => h1 ▸ h2 ▸ h
  have hout := key _ _ ((get64_set64_ne _ _ (by decide)).trans hsi1)
    ((get64_set64_ne _ _ (by decide)).trans hdx1) hcase
  -- Its result.
  show Runs ⟨stateOf st st.regs st.status st.dmem, (exe).addrOf (b + 53)⟩
  refine test_step (hQ.code 53 _ rfl) rfl fun f1 hz =>
    jz_step _ (hQ.code 54 _ rfl) hRej hz (fun h0 => ?_) fun hne => ?_
  · rcases hout with ⟨-, hBe, hVe, hno⟩ | ⟨-, -, (⟨h1, -⟩ | ⟨h2, -⟩)⟩
    · rw [hBe, hVe, setWindow_window hwl] at hmem'
      exact reject st st.regs f1 st.dmem S' hdf hkk hS' hmem' hno
    · exact absurd (h1.symm.trans h0) (by decide)
    · exact absurd (h2.symm.trans h0) (by decide)
  refine cmp_const_step (hQ.code 55 _ rfl) rfl (c := 2#64) rfl fun f2 hz2 _ =>
    jnz_step _ (hQ.code 56 _ rfl) hFG hz2 (fun h2 => ?_) fun h2 => ?_
  · exact skip st st.regs f2 st.dmem B' S' V' _ _ hdf hkk hB' hS' hV' hmem' hne h2 hout
  · rw [h2] at hout
    exact done st st.regs f2 st.dmem B' S' V' _ hdf hkk hB' hS' hV' hmem' rfl hout

/-! ## The call of the procedure that builds the block -/

/-- The stack slot of the digest first. -/
private theorem digest_first (S B W D X : Mem 64 → Prop) :
    (S ⋆ (B ⋆ (W ⋆ (D ⋆ X)))) = D ⋆ (S ⋆ (B ⋆ (W ⋆ X))) := by ac_rfl

/-- The bytes below the reserved stack, after the output of a procedure with an argument on the
stack. -/
private theorem reserve_arg (C N A O B V Y : Mem 64 → Prop) :
    (C ⋆ (N ⋆ (A ⋆ (O ⋆ (B ⋆ (V ⋆ Y)))))) = C ⋆ (N ⋆ (A ⋆ (B ⋆ (V ⋆ (O ⋆ Y))))) := by ac_rfl

/-- The stack slot of the eighth argument, from the stack pointer at the frame. -/
private theorem digest_addr (q : BitVec 64) :
    q + (396904 : Int64).toBitVec =
      q + BitVec.ofNat 64 396840 + BitVec.ofNat 64 (8 * 6) + 8#64 + 8#64 +
        BitVec.ofNat 64 (8 * 0) := by
  show q + 396904#64 = q + 396840#64 + 48#64 + 8#64 + 8#64 + 0#64
  bv_omega

-- The quadwords of the block of a proposal in a tick output, tied to the constants of the layout.
example : tickBlockAt = 5 ∧ argQwords = 54 ∧ 8 * tickBlockAt = 40 ∧ argBytes = 432 :=
  ⟨rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **The call of the procedure that builds the block of the proposal**: after the procedure of
`ac_proposal` returned the root `h` of the parent in `rdx`, with the concrete state `B` in `rbx`,
the time `τ` in `rbp`, the slot `σ` in `r12`, the validator `v` in `r13`, the tick output `W` in
`r15` and the digest `dg` in the second stack slot above the return address of the call, the call
passes them and, on the stack, the pointer to the 54 quadwords of the block in `W`, from the
quadword 5 on. The procedure returns with the stack pointer and the registers it may not write as
they were, and what it leaves is `MkBlockOutcome`, with the bytes `V'` in the place of the block.
When it returns 0 the call goes to `.LtickReject`, and else it goes on. -/
theorem nodeOnTick_block {Δ κ n bm : Nat} {τ σ v h dg : BitVec 64} (hΔl : Δ < 2 ^ 64)
    (hκ : κ ≤ lockWindowLimit) (hn : n < 2 ^ 64) (hQ : HasAt P (nodeOnTickCode Δ n) b)
    (hMB : HasAt P (mkBlockCode Δ κ n) bm) (parts : AcParts P)
    (hC : ∃ b, HasAt P attCarried b) (hY : ∃ b, HasAt P quadwordCopy b)
    {pre rest : Program} (hpre : pre.length = bm + 10)
    (hP : P = pre ++ (slotCheck Δ κ ".LmkBlockRefuse" ++ rest))
    (hreject : ".LmkBlockRefuse" ∈
      Kraken.Program.labels (slotCheck Δ κ ".LmkBlockRefuse" ++ rest : Program))
    (hbound : (slotCheck Δ κ ".LmkBlockRefuse" ++ rest : Program).usedLabels ⊆
      Kraken.Program.labels (slotCheck Δ κ ".LmkBlockRefuse" ++ rest : Program))
    (hm : m =⋆ Eq (S.At w) ⋆ (Eq (B.At p) ⋆ (Eq (W.At o) ⋆ (StackArg dg (r + 8#64) ⋆ R))))
    (hB : B.length = 6310912) (hI : InvNode n B) (hS : S.length = 8 * 50914)
    (hW : W.length = 1064) (hq : q = w + BitVec.ofNat 64 (8 * 50914))
    (hrq : r = q + BitVec.ofNat 64 396840 + BitVec.ofNat 64 (8 * 6)) (hsp : g.get64 .rsp = q)
    (hbx : g.get64 .rbx = p) (hbp : g.get64 .rbp = τ) (h12 : g.get64 .r12 = σ)
    (h13 : g.get64 .r13 = v) (h15 : g.get64 .r15 = o) (hdx : g.get64 .rdx = h)
    (reject : ∀ (s1 : MachineData) (g1 : Reg64s) (f1 : StatusFlags) (m1 : Mem 64)
      (B' S' V' : List UInt8), s1.df = s.df → Keeps tickCallRegs g g1 →
      B'.length = 6310912 → S'.length = 8 * 50914 → V'.length = 432 →
      (m1 =⋆ Eq (S'.At w) ⋆ (Eq (B'.At p) ⋆ (Eq ((setWindow W 5 V').At o) ⋆
        (StackArg dg (r + 8#64) ⋆ R)))) →
      MkBlockOutcome Δ κ n B B' (window W 5 54) V' τ σ v h dg 0#64 →
      Runs ⟨stateOf s1 g1 f1 m1, (exe).addrOf (b + 114)⟩)
    (done : ∀ (s1 : MachineData) (g1 : Reg64s) (f1 : StatusFlags) (m1 : Mem 64)
      (B' S' V' : List UInt8) (x : BitVec 64), s1.df = s.df → Keeps tickCallRegs g g1 →
      B'.length = 6310912 → S'.length = 8 * 50914 → V'.length = 432 →
      (m1 =⋆ Eq (S'.At w) ⋆ (Eq (B'.At p) ⋆ (Eq ((setWindow W 5 V').At o) ⋆
        (StackArg dg (r + 8#64) ⋆ R)))) →
      x ≠ 0#64 → MkBlockOutcome Δ κ n B B' (window W 5 54) V' τ σ v h dg x →
      Runs ⟨stateOf s1 g1 f1 m1, (exe).addrOf (b + 69)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf (b + 57)⟩ := by
  have hRej : P.findIdx? (·.isLabel ".LtickReject") = some (b + 114) := hQ.label _ 114 rfl
  have hwl : 8 * (5 + 54) ≤ W.length := by rw [hW]; decide
  have hV : (window W 5 54).length = 8 * 54 := length_window hwl
  have hSl : S.length ≤ 2 ^ 64 := by rw [hS]; decide
  -- The memory of the block in the tick output.
  have e : ∀ V : List UInt8, V.length = 8 * 54 →
      (Eq ((setWindow W 5 V).At o) ⋆ (StackArg dg (r + 8#64) ⋆ R)) =
        Eq (V.At (o + BitVec.ofNat 64 (8 * 5))) ⋆
          (Around W o 5 54 ⋆ (StackArg dg (r + 8#64) ⋆ R)) := fun V hVl => by
    rw [window_sep o hVl hwl (by rw [hW]; decide), sep_assoc]
  have hmD := hm
  rw [digest_first] at hmD
  -- The arguments.
  refine mov_step (hQ.code 57 _ rfl) (reads_reg hbx) ?_
  refine mov_step (hQ.code 58 _ rfl)
    (reads_reg (v := τ) ((get64_set64_ne _ _ (by decide)).trans hbp)) ?_
  refine mov_step (hQ.code 59 _ rfl) (reads_reg (v := h) (by reg_read; exact hdx)) ?_
  refine mov_step (hQ.code 60 _ rfl) (reads_reg (v := σ) (by reg_read; exact h12)) ?_
  refine mov_step (hQ.code 61 _ rfl) (reads_reg (v := v) (by reg_read; exact h13)) ?_
  refine mov_step (hQ.code 62 _ rfl)
    (reads_mem (X := Int.toBytes 8 dg.toInt) (p := r + 8#64 + 8#64) (v := dg) 0 hmD
      (by rw [Int.toBytes_length]) (by rw [Int.toBytes_length]; omega)
      (by
        rw [get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide),
          get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide),
          get64_set64_ne _ _ (by decide), hsp, hrq]
        exact digest_addr q)
      (qwordAt_toBytes dg)) ?_
  refine lea_step (hQ.code 63 _ rfl) (v := o + BitVec.ofNat 64 (8 * 5))
    (addr_of (by reg_read; exact h15) rfl) ?_
  refine regs_named fun g1 e1 => ?_
  have hk1 : Keeps (.rsp :: tickCallRegs) g g1 := by
    rw [e1]
    exact (((((((Keeps.refl _ g).set (by decide) _).set (by decide) _).set (by decide) _).set
      (by decide) _).set (by decide) _).set (by decide) _).set (by decide) _
  have hdi1 : g1.get64 .rdi = p := by rw [e1]; reg_read
  have hsi1 : g1.get64 .rsi = τ := by rw [e1]; reg_read
  have hdx1 : g1.get64 .rdx = σ := by rw [e1]; reg_read
  have hcx1 : g1.get64 .rcx = v := by rw [e1]; reg_read
  have h81 : g1.get64 .r8 = h := by rw [e1]; reg_read
  have h91 : g1.get64 .r9 = dg := by rw [e1]; reg_read
  have hax1 : g1.get64 .rax = o + BitVec.ofNat 64 (8 * 5) := by rw [e1]; reg_read
  have hsp1 : g1.get64 .rsp = q := by rw [e1]; reg_read; exact hsp
  clear e1
  -- The pointer to the block goes on the stack.
  rw [← setWindow_window hwl, e _ hV] at hm
  obtain ⟨L, C, hL, hCl, hmC⟩ := cut_top (k := 50913) hS hSl hm
  refine push_step (hQ.code 64 _ rfl) hmC (k := 0) (by rw [hCl]) (by rw [hCl]; decide)
    (hsp1.trans (hq.trans (add_qwords w 50913 1).symm)) hax1 fun m1 hm1 => ?_
  rw [setQword_cell _ hCl] at hm1
  -- The call.
  refine call_step _ (hQ.code 65 _ rfl) (hMB.label _ 0 rfl) (swap hm1) (k := 50912)
    (by rw [hL]) (by rw [hL]; decide) ((get64_set64_self _ _ _).trans (BitVec.add_zero _))
    fun m2 hm2 => ?_
  have hc := call_reserve 232 (k := 50912) hL (by rw [hL]; decide) (by decide) hm2
  rw [stackArg_eq w _ (show 50913 = 50912 + 1 from rfl), reserve_arg] at hc
  refine regs_named fun g2 e2 => ?_
  have hk2 : Keeps [.rsp] g1 g2 := by
    rw [e2]
    exact ((Keeps.refl _ g1).set (by decide) _).set (by decide) _
  have hsp2 : g2.get64 .rsp = w + BitVec.ofNat 64 (8 * 50912) := by rw [e2]; reg_read
  clear e2
  have hc' : (stateOf s g2 f m2).dmem =⋆ RetCell ((exe).addrOf (b + 65 + 1))
      (stateOf s g2 f m2).regs.rsp.toBitVec ⋆ (Reserve 232 (stateOf s g2 f m2).regs.rsp.toBitVec ⋆
        (StackArg (o + BitVec.ofNat 64 (8 * 5)) (stateOf s g2 f m2).regs.rsp.toBitVec ⋆
          (Eq (B.At p) ⋆ (Eq ((window W 5 54).At (o + BitVec.ofNat 64 (8 * 5))) ⋆
            (Owned (8 * 50912 - 232) w ⋆ (Around W o 5 54 ⋆
              (StackArg dg (r + 8#64) ⋆ R))))))) := by
    show m2 =⋆ RetCell _ (g2.get64 .rsp) ⋆ (Reserve 232 (g2.get64 .rsp) ⋆
      (StackArg _ (g2.get64 .rsp) ⋆ _))
    rw [hsp2]
    exact hc
  refine eventually_trans _ _ _ _ (mkBlock_exec
    (post := fun x => Eventually (step1 exe) post x) hΔl hκ hn hMB parts hC hY hpre hP hreject
    hbound (stateOf s g2 f m2) ((exe).addrOf (b + 65 + 1)) B (window W 5 54) p
    (o + BitVec.ofNat 64 (8 * 5))
    (Owned (8 * 50912 - 232) w ⋆ (Around W o 5 54 ⋆ (StackArg dg (r + 8#64) ⋆ R))) hB hV hI
    ((hk2 .rdi (by decide)).trans hdi1) hc' ?_) fun _ h => h
  intro st B' V' hdf hkeep hsp' hB' hV' hmem hcase
  have hsp'' : st.regs.get64 .rsp = w + BitVec.ofNat 64 (8 * 50912) + 8#64 := by
    have h1 : st.regs.get64 .rsp = g2.get64 .rsp + 8#64 := hsp'
    rw [h1, hsp2]
  have hmem0 : st.dmem =⋆ Owned 8 (w + BitVec.ofNat 64 (8 * 50912)) ⋆
      (Reserve 232 (w + BitVec.ofNat 64 (8 * 50912)) ⋆
        (StackArg (o + BitVec.ofNat 64 (8 * 5)) (w + BitVec.ofNat 64 (8 * 50912)) ⋆
          (Eq (B'.At p) ⋆ (Eq (V'.At (o + BitVec.ofNat 64 (8 * 5))) ⋆
            (Owned (8 * 50912 - 232) w ⋆ (Around W o 5 54 ⋆
              (StackArg dg (r + 8#64) ⋆ R))))))) := by
    have h1 : st.dmem =⋆ Owned 8 (g2.get64 .rsp) ⋆ (Reserve 232 (g2.get64 .rsp) ⋆
      (StackArg _ (g2.get64 .rsp) ⋆ _)) := hmem
    rw [hsp2] at h1
    exact h1
  rw [← reserve_arg, ← stackArg_eq w _ (show 50913 = 50912 + 1 from rfl)] at hmem0
  obtain ⟨L', hL', hmem1⟩ := return_reserve (k := 50912) (w := w)
    (r := w + BitVec.ofNat 64 (8 * 50912)) rfl (by decide) (by decide) hmem0
  obtain ⟨S', hS', hmem2⟩ := join_top (k := 50913) hL' (Int.toBytes_length _ _) (by decide)
    (swap hmem1)
  rw [← e V' hV'] at hmem2
  have key : ∀ t' σ' v' h' d' : BitVec 64, t' = τ → σ' = σ → v' = v → h' = h → d' = dg →
      MkBlockOutcome Δ κ n B B' (window W 5 54) V' t' σ' v' h' d' (st.regs.get64 .rax) →
      MkBlockOutcome Δ κ n B B' (window W 5 54) V' τ σ v h dg (st.regs.get64 .rax) :=
    fun _ _ _ _ _ h1 h2 h3 h4 h5 hh => h1 ▸ h2 ▸ h3 ▸ h4 ▸ h5 ▸ hh
  have hout := key _ _ _ _ _ ((hk2 .rsi (by decide)).trans hsi1)
    ((hk2 .rdx (by decide)).trans hdx1) ((hk2 .rcx (by decide)).trans hcx1)
    ((hk2 .r8 (by decide)).trans h81) ((hk2 .r9 (by decide)).trans h91) hcase
  -- The pointer leaves the stack.
  show Runs ⟨stateOf st st.regs st.status st.dmem, (exe).addrOf (b + 66)⟩
  refine pop_step (hQ.code 66 _ rfl) (swap hmem1) (k := 0) (by rw [Int.toBytes_length])
    (by rw [Int.toBytes_length]; omega)
    (hsp''.trans ((add_qwords w 50912 1).trans (BitVec.add_zero _).symm)) (qwordAt_toBytes _) ?_
  refine regs_named fun g3 e3 => ?_
  have hax3 : g3.get64 .rax = st.regs.get64 .rax := by rw [e3]; reg_read
  have hsp3 : g3.get64 .rsp = g.get64 .rsp := by
    rw [e3]; reg_read
    exact (add_qwords w 50913 1).trans (hsp.trans hq).symm
  have hk3 : Keeps tickCallRegs g g3 := by
    have k1 : Keeps (.rsp :: tickCallRegs) g st.regs :=
      (hk1.trans (hk2.mono (by decide))).trans (hkeep.mono (by decide))
    have k2 : Keeps (.rsp :: tickCallRegs) g g3 := by
      rw [e3]
      exact (k1.set (by decide) _).set (by decide) _
    exact k2.restore hsp3
  clear e3
  -- Its result.
  refine test_step (hQ.code 67 _ rfl) hax3 fun f1 hz =>
    jz_step _ (hQ.code 68 _ rfl) hRej hz (fun h0 => ?_) fun hne => ?_
  · rw [h0] at hout
    exact reject st g3 f1 st.dmem B' S' V' hdf hk3 hB' hS' hV' hmem2 hout
  · exact done st g3 f1 st.dmem B' S' V' _ hdf hk3 hB' hS' hV' hmem2 hne hout

/-! ## The call of the node handler of a block -/

/-- The bytes below the reserved stack and the argument on the stack, after the concrete state and
the two arguments in memory. -/
private theorem reserve_node (C N Y O B A D Z : Mem 64 → Prop) :
    (C ⋆ (N ⋆ (Y ⋆ (O ⋆ (B ⋆ (A ⋆ (D ⋆ Z))))))) = C ⋆ (N ⋆ (B ⋆ (A ⋆ (D ⋆ (Y ⋆ (O ⋆ Z)))))) := by
  ac_rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **The call of the procedure of the node handler of a block**, for the block of the proposal:
with the concrete state `B` in `rbx`, the time `τ` in `rbp`, the slot `σ` in `r12`, the validator
`v` in `r13`, its vote permission `pm` in `r14` and the tick output `W` in `r15`, the call passes
them, the pointer to the block in `W` (its 54 quadwords from the quadword 5 on) and, on the stack,
the pointer to the payload in `W` (its 65 quadwords from the quadword 59 on). The procedure returns
with the stack pointer and the registers it may not write as they were, and what it leaves is
`NodeOnBlockLeft`, for the concrete state `B`, which satisfies the representation invariant and has
a block with the root of `F`. When it returns 0 the call goes to `.LtickReject`. Else the quadword
4 of the tick output gets 1, a block is proposed, and the call goes on at `.LtickFG`; when the
procedure returned 2, a vote, the quadword 2 of the tick output gets 1 and the quadword 3 the head
of the vote. -/
theorem nodeOnTick_node (sp : AC.ACParams) {Δ bn ba bs br bc : Nat} {τ σ v pm : BitVec 64}
    (hD : sp.Δ = (Δ : Int)) (hΔl : Δ < 2 ^ 64) (hn : sp.n ≤ validatorLimit)
    (hk : sp.k ≤ lockWindowLimit) (hcm : sp.committeeSize < 2 ^ 64) (hcc : sp.c < 2 ^ 64)
    (hδ : sp.toParams.δt < 2 ^ 64) (hQ : HasAt P (nodeOnTickCode Δ sp.n) b)
    (hNB : HasAt P (nodeOnBlockCode sp.n) bn) (hAC : HasAt P (acOnBlockCode Δ sp.k sp.n) ba)
    (hBS : HasAt P blockSave bs) (hBR : HasAt P blockRestore br)
    (hCP : HasAt P quadwordCopy bc)
    (vp : VoteParts P Δ sp.k sp.c sp.n sp.committeeSize sp.optimistic)
    {pre₁ rest₁ : Program} (hP₁ : P = pre₁ ++ (onBlockProg sp.n sp.toParams.δt ++ rest₁))
    (hown : (onBlockProg sp.n sp.toParams.δt).usedLabels ⊆
      Kraken.Program.labels (onBlockProg sp.n sp.toParams.δt))
    (hbound₁ : (onBlockProg sp.n sp.toParams.δt ++ rest₁ : Program).usedLabels ⊆
      Kraken.Program.labels (onBlockProg sp.n sp.toParams.δt ++ rest₁ : Program))
    (hl : P.findIdx? (·.isLabel "onBlock") = some pre₁.length)
    {pre₂ rest₂ : Program} (hpre : pre₂.length = ba + 1 + 9)
    (hP₂ : P = pre₂ ++ (slotCheck Δ sp.k (".LacOnBlock" ++ "Refuse") ++ rest₂))
    (hreject : (".LacOnBlock" ++ "Refuse") ∈
      Kraken.Program.labels (slotCheck Δ sp.k (".LacOnBlock" ++ "Refuse") ++ rest₂ : Program))
    (hbound₂ : (slotCheck Δ sp.k (".LacOnBlock" ++ "Refuse") ++ rest₂ : Program).usedLabels ⊆
      Kraken.Program.labels (slotCheck Δ sp.k (".LacOnBlock" ++ "Refuse") ++ rest₂ : Program))
    (hm : m =⋆ Eq (S.At w) ⋆ (Eq (B.At p) ⋆ (Eq (W.At o) ⋆ R)))
    (hB : B.length = 6310912) (hI : InvNode sp.n B)
    (hF : ∃ i, i < blockCount B ∧ blockRoot B i = rootF B) (hS : S.length = 8 * 50914)
    (hW : W.length = 1064) (hq : q = w + BitVec.ofNat 64 (8 * 50914)) (hsp : g.get64 .rsp = q)
    (hbx : g.get64 .rbx = p) (hbp : g.get64 .rbp = τ) (h12 : g.get64 .r12 = σ)
    (h13 : g.get64 .r13 = v) (h14 : g.get64 .r14 = pm) (h15 : g.get64 .r15 = o)
    (reject : ∀ (s1 : MachineData) (g1 : Reg64s) (f1 : StatusFlags) (m1 : Mem 64)
      (B' S' : List UInt8) (y : BitVec 64), s1.df = s.df → Keeps tickCallRegs g g1 →
      B'.length = 6310912 → S'.length = 8 * 50914 →
      (m1 =⋆ Eq (S'.At w) ⋆ (Eq (B'.At p) ⋆ (Eq (W.At o) ⋆ R))) →
      NodeOnBlockLeft sp Δ B (window W 5 54) (window W 59 65) B' σ τ v pm 0#64 y →
      Runs ⟨stateOf s1 g1 f1 m1, (exe).addrOf (b + 114)⟩)
    (done : ∀ (s1 : MachineData) (g1 : Reg64s) (f1 : StatusFlags) (m1 : Mem 64)
      (B' S' W' : List UInt8) (x y : BitVec 64), s1.df = s.df → Keeps tickCallRegs g g1 →
      B'.length = 6310912 → S'.length = 8 * 50914 → W'.length = 1064 →
      (m1 =⋆ Eq (S'.At w) ⋆ (Eq (B'.At p) ⋆ (Eq (W'.At o) ⋆ R))) → x ≠ 0#64 →
      NodeOnBlockLeft sp Δ B (window W 5 54) (window W 59 65) B' σ τ v pm x y →
      ((x ≠ 2#64 ∧ W' = setQword W 4 1#64) ∨
        (x = 2#64 ∧ W' = setQword (setQword (setQword W 4 1#64) 2 1#64) 3 y)) →
      Runs ⟨stateOf s1 g1 f1 m1, (exe).addrOf (b + 87)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf (b + 69)⟩ := by
  have hRej : P.findIdx? (·.isLabel ".LtickReject") = some (b + 114) := hQ.label _ 114 rfl
  have hFG : P.findIdx? (·.isLabel ".LtickFG") = some (b + 87) := hQ.label _ 87 rfl
  have hwl : 8 * (59 + 65) ≤ W.length := by rw [hW]; decide
  have hA : (window W 5 54).length = 8 * 54 := length_window (by rw [hW]; decide)
  have hDl : (window W 59 65).length = 8 * 65 := length_window hwl
  have hSl : S.length ≤ 2 ^ 64 := by rw [hS]; decide
  -- The memory of the block and of the payload in the tick output.
  have eW : (Eq (W.At o) ⋆ R) =
      Eq ((window W 5 54).At (o + BitVec.ofNat 64 (8 * 5))) ⋆
        (Eq ((window W 59 65).At (o + BitVec.ofNat 64 (8 * 59))) ⋆
          (AroundTwo W o 5 54 59 65 ⋆ R)) := by
    rw [window_sep_two o (a := 5) (n := 54) (by decide) hwl (by rw [hW]; decide)]
    ac_rfl
  -- The arguments.
  refine mov_step (hQ.code 69 _ rfl) (reads_reg hbx) ?_
  refine mov_step (hQ.code 70 _ rfl)
    (reads_reg (v := τ) ((get64_set64_ne _ _ (by decide)).trans hbp)) ?_
  refine mov_step (hQ.code 71 _ rfl) (reads_reg (v := σ) (by reg_read; exact h12)) ?_
  refine mov_step (hQ.code 72 _ rfl) (reads_reg (v := v) (by reg_read; exact h13)) ?_
  refine mov_step (hQ.code 73 _ rfl) (reads_reg (v := pm) (by reg_read; exact h14)) ?_
  refine lea_step (hQ.code 74 _ rfl) (v := o + BitVec.ofNat 64 (8 * 5))
    (addr_of (by reg_read; exact h15) rfl) ?_
  refine lea_step (hQ.code 75 _ rfl) (v := o + BitVec.ofNat 64 (8 * 59))
    (addr_of (by reg_read; exact h15) rfl) ?_
  refine regs_named fun g1 e1 => ?_
  have hk1 : Keeps (.rsp :: tickCallRegs) g g1 := by
    rw [e1]
    exact (((((((Keeps.refl _ g).set (by decide) _).set (by decide) _).set (by decide) _).set
      (by decide) _).set (by decide) _).set (by decide) _).set (by decide) _
  have hdi1 : g1.get64 .rdi = p := by rw [e1]; reg_read
  have hsi1 : g1.get64 .rsi = τ := by rw [e1]; reg_read
  have hdx1 : g1.get64 .rdx = σ := by rw [e1]; reg_read
  have hcx1 : g1.get64 .rcx = v := by rw [e1]; reg_read
  have h81 : g1.get64 .r8 = pm := by rw [e1]; reg_read
  have h91 : g1.get64 .r9 = o + BitVec.ofNat 64 (8 * 5) := by rw [e1]; reg_read
  have hax1 : g1.get64 .rax = o + BitVec.ofNat 64 (8 * 59) := by rw [e1]; reg_read
  have hsp1 : g1.get64 .rsp = q := by rw [e1]; reg_read; exact hsp
  clear e1
  -- The pointer to the payload goes on the stack.
  rw [eW] at hm
  obtain ⟨L, C, hL, hCl, hmC⟩ := cut_top (k := 50913) hS hSl hm
  refine push_step (hQ.code 76 _ rfl) hmC (k := 0) (by rw [hCl]) (by rw [hCl]; decide)
    (hsp1.trans (hq.trans (add_qwords w 50913 1).symm)) hax1 fun m1 hm1 => ?_
  rw [setQword_cell _ hCl] at hm1
  -- The call.
  refine call_step _ (hQ.code 77 _ rfl) (hNB.label _ 0 rfl) (swap hm1) (k := 50912)
    (by rw [hL]) (by rw [hL]; decide) ((get64_set64_self _ _ _).trans (BitVec.add_zero _))
    fun m2 hm2 => ?_
  have hc := call_reserve 407296 (k := 50912) hL (by rw [hL]; decide) (by decide) hm2
  rw [stackArg_eq w _ (show 50913 = 50912 + 1 from rfl), reserve_node] at hc
  refine regs_named fun g2 e2 => ?_
  have hk2 : Keeps [.rsp] g1 g2 := by
    rw [e2]
    exact ((Keeps.refl _ g1).set (by decide) _).set (by decide) _
  have hsp2 : g2.get64 .rsp = w + BitVec.ofNat 64 (8 * 50912) := by rw [e2]; reg_read
  clear e2
  have hc' : (stateOf s g2 f m2).dmem =⋆ RetCell ((exe).addrOf (b + 77 + 1))
      (stateOf s g2 f m2).regs.rsp.toBitVec ⋆
        (Reserve 407296 (stateOf s g2 f m2).regs.rsp.toBitVec ⋆ (Eq (B.At p) ⋆
          (Eq ((window W 5 54).At (o + BitVec.ofNat 64 (8 * 5))) ⋆
            (Eq ((window W 59 65).At (o + BitVec.ofNat 64 (8 * 59))) ⋆
              (StackArg (o + BitVec.ofNat 64 (8 * 59)) (stateOf s g2 f m2).regs.rsp.toBitVec ⋆
                (Owned (8 * 50912 - 407296) w ⋆ (AroundTwo W o 5 54 59 65 ⋆ R))))))) := by
    show m2 =⋆ RetCell _ (g2.get64 .rsp) ⋆ (Reserve 407296 (g2.get64 .rsp) ⋆ (_ ⋆ (_ ⋆ (_ ⋆
      (StackArg _ (g2.get64 .rsp) ⋆ _)))))
    rw [hsp2]
    exact hc
  refine eventually_trans _ _ _ _ (nodeOnBlock_exec
    (post := fun x => Eventually (step1 exe) post x) sp hD hΔl hn hk hcm hcc hδ hNB hAC hBS hBR
    hCP vp hP₁ hown hbound₁ hl hpre hP₂ hreject hbound₂ (stateOf s g2 f m2)
    ((exe).addrOf (b + 77 + 1)) B (window W 5 54) (window W 59 65) p
    (o + BitVec.ofNat 64 (8 * 5)) (o + BitVec.ofNat 64 (8 * 59)) σ τ v pm
    (Owned (8 * 50912 - 407296) w ⋆ (AroundTwo W o 5 54 59 65 ⋆ R)) hB hA hDl hI hF
    ((hk2 .rdi (by decide)).trans hdi1) ((hk2 .rsi (by decide)).trans hsi1)
    ((hk2 .rdx (by decide)).trans hdx1) ((hk2 .rcx (by decide)).trans hcx1)
    ((hk2 .r8 (by decide)).trans h81) ((hk2 .r9 (by decide)).trans h91) hc' ?_) fun _ h => h
  intro st B' hdf hkeep hsp' hB' hmem hcase
  have hsp'' : st.regs.get64 .rsp = w + BitVec.ofNat 64 (8 * 50912) + 8#64 := by
    have h1 : st.regs.get64 .rsp = g2.get64 .rsp + 8#64 := hsp'
    rw [h1, hsp2]
  have hmem0 : st.dmem =⋆ Owned 8 (w + BitVec.ofNat 64 (8 * 50912)) ⋆
      (Reserve 407296 (w + BitVec.ofNat 64 (8 * 50912)) ⋆ (Eq (B'.At p) ⋆
        (Eq ((window W 5 54).At (o + BitVec.ofNat 64 (8 * 5))) ⋆
          (Eq ((window W 59 65).At (o + BitVec.ofNat 64 (8 * 59))) ⋆
            (StackArg (o + BitVec.ofNat 64 (8 * 59)) (w + BitVec.ofNat 64 (8 * 50912)) ⋆
              (Owned (8 * 50912 - 407296) w ⋆ (AroundTwo W o 5 54 59 65 ⋆ R))))))) := by
    have h1 : st.dmem =⋆ Owned 8 (g2.get64 .rsp) ⋆ (Reserve 407296 (g2.get64 .rsp) ⋆ (_ ⋆ (_ ⋆
      (_ ⋆ (StackArg _ (g2.get64 .rsp) ⋆ _))))) := hmem
    rw [hsp2] at h1
    exact h1
  rw [← reserve_node, ← stackArg_eq w _ (show 50913 = 50912 + 1 from rfl)] at hmem0
  obtain ⟨L', hL', hmem1⟩ := return_reserve (k := 50912) (w := w)
    (r := w + BitVec.ofNat 64 (8 * 50912)) rfl (by decide) (by decide) hmem0
  obtain ⟨S', hS', hmem2⟩ := join_top (k := 50913) hL' (Int.toBytes_length _ _) (by decide)
    (swap hmem1)
  rw [← eW] at hmem2
  have hleft : NodeOnBlockLeft sp Δ B (window W 5 54) (window W 59 65) B' σ τ v pm
      (st.regs.get64 .rax) (st.regs.get64 .rdx) := hcase
  -- The pointer leaves the stack.
  show Runs ⟨stateOf st st.regs st.status st.dmem, (exe).addrOf (b + 78)⟩
  refine pop_step (hQ.code 78 _ rfl) (swap hmem1) (k := 0) (by rw [Int.toBytes_length])
    (by rw [Int.toBytes_length]; omega)
    (hsp''.trans ((add_qwords w 50912 1).trans (BitVec.add_zero _).symm)) (qwordAt_toBytes _) ?_
  refine regs_named fun g3 e3 => ?_
  have hax3 : g3.get64 .rax = st.regs.get64 .rax := by rw [e3]; reg_read
  have hdx3 : g3.get64 .rdx = st.regs.get64 .rdx := by rw [e3]; reg_read
  have hsp3 : g3.get64 .rsp = g.get64 .rsp := by
    rw [e3]; reg_read
    exact (add_qwords w 50913 1).trans (hsp.trans hq).symm
  have hk3 : Keeps tickCallRegs g g3 := by
    have k1 : Keeps (.rsp :: tickCallRegs) g st.regs :=
      (hk1.trans (hk2.mono (by decide))).trans (hkeep.mono (by decide))
    have k2 : Keeps (.rsp :: tickCallRegs) g g3 := by
      rw [e3]
      exact (k1.set (by decide) _).set (by decide) _
    exact k2.restore hsp3
  clear e3
  have h153 : g3.get64 .r15 = o := (hk3 .r15 (by decide)).trans h15
  -- Its result.
  refine test_step (hQ.code 79 _ rfl) hax3 fun f1 hz =>
    jz_step _ (hQ.code 80 _ rfl) hRej hz (fun h0 => ?_) fun hne => ?_
  · rw [h0] at hleft
    exact reject st g3 f1 st.dmem B' S' _ hdf hk3 hB' hS' hmem2 hleft
  -- A block is proposed.
  refine const_step (hQ.code 81 _ rfl) (c := 1#64) rfl ?_
  rw [third_first] at hmem2
  refine store_step 4 (hQ.code 82 _ rfl) hmem2 (by rw [hW]; decide) (by rw [hW]; decide)
    (addr_of ((get64_set64_ne _ _ (by decide)).trans h153) rfl) (get64_set64_self _ _ _)
    fun m4 hm4 => ?_
  have hW4 : (setQword W 4 1#64).length = 1064 :=
    (length_setQword _ (by rw [hW]; decide)).trans hW
  refine cmp_const_step (hQ.code 83 _ rfl) ((get64_set64_ne _ _ (by decide)).trans hax3)
    (c := 2#64) rfl fun f2 hz2 _ =>
    jnz_step _ (hQ.code 84 _ rfl) hFG hz2 (fun h2 => ?_) fun h2 => ?_
  · rw [← third_first] at hm4
    exact done st _ f2 m4 B' S' _ _ _ hdf (hk3.set (by decide) _) hB' hS' hW4 hm4 hne hleft
      (.inl ⟨h2, rfl⟩)
  -- The vote goes to the tick output.
  refine store_step 2 (hQ.code 85 _ rfl) hm4 (by rw [hW4]; decide) (by rw [hW4]; decide)
    (addr_of ((get64_set64_ne _ _ (by decide)).trans h153) rfl) (get64_set64_self _ _ _)
    fun m5 hm5 => ?_
  have hW5 : (setQword (setQword W 4 1#64) 2 1#64).length = 1064 :=
    (length_setQword _ (by rw [hW4]; decide)).trans hW4
  refine store_step 3 (hQ.code 86 _ rfl) hm5 (by rw [hW5]; decide) (by rw [hW5]; decide)
    (addr_of ((get64_set64_ne _ _ (by decide)).trans h153) rfl)
    ((get64_set64_ne _ _ (by decide)).trans hdx3) fun m6 hm6 => ?_
  rw [← third_first] at hm6
  exact done st _ f2 m6 B' S' _ _ _ hdf (hk3.set (by decide) _) hB' hS'
    ((length_setQword _ (by rw [hW5]; decide)).trans hW5) hm6 hne hleft (.inr ⟨h2, rfl⟩)

/-! ## The FG update -/

/-- The stack slot of the seventh argument, from the stack pointer at the frame. -/
private theorem due_addr (q : BitVec 64) :
    q + (396896 : Int64).toBitVec =
      q + BitVec.ofNat 64 396840 + BitVec.ofNat 64 (8 * 6) + 8#64 + BitVec.ofNat 64 (8 * 0) := by
  show q + 396896#64 = q + 396840#64 + 48#64 + 8#64 + 0#64
  bv_omega

/-- **What the procedure of `ac_to_fg` leaves**, called on the concrete state `B` at the time `τ`
of the slot `σ`: the concrete state `B'`, and `x` in `rax` and `y` in `rdx`. Either the time and
the slot do not pass its checks, and it returns 0 and leaves `B`; or the current slot has moved
(`MovedTo`) and it returns what `Returns` says. -/
@[expose] def TickFgLeft (sp : AC.ACParams) (Δ : Nat) (B B' : List UInt8) (σ τ x y : BitVec 64) :
    Prop :=
  (x = 0#64 ∧ B' = B ∧ ¬ SlotPasses Δ sp.k (qwordAt B acAt).toNat τ.toNat σ.toNat) ∨
    (SlotPasses Δ sp.k (qwordAt B acAt).toNat τ.toNat σ.toNat ∧ MovedTo B B' σ ∧
      Returns sp Δ B' σ.toNat x y)

-- The quadwords of the source and of the attestation in a tick output, tied to the constants of
-- the layout.
example : 8 * tickSourceAt = 992 ∧ tickSourceAt + 2 = 126 ∧ tickAttAt = 127 ∧ itemQwords = 6 ∧
    8 * tickAttAt = 1016 := ⟨rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **The source of the FG update**: from `.LtickFG`, with the quadword `fd` in the first stack slot
above the return address of the call. When `fd` is 0, no FG update is due, and the call goes to
`.LtickAccept`. Else the call passes the concrete state `B`, the time `τ` and the slot `σ` to the
procedure of `ac_to_fg`, which returns with the stack pointer and the registers it may not write as
they were, and leaves what `TickFgLeft` says. When it returns 0 the call goes to `.LtickReject`;
when it returns 2, a block, the quadword 124 of the tick output gets 1 and the quadword 125 the
root of the block, the source, which stays in `rdx`, and the call goes on; else the call goes to
`.LtickAccept`. -/
theorem nodeOnTick_source (sp : AC.ACParams) {Δ bf : Nat} {τ σ fd : BitVec 64}
    (hΔ : sp.Δ = (Δ : Int)) (hΔl : Δ < 2 ^ 64) (hg : sp.genesisRoot < 2 ^ 64)
    (hDl : ∀ D, sp.deepDepth = some D → D < 2 ^ 64) (hk : sp.k ≤ lockWindowLimit)
    (hQ : HasAt P (nodeOnTickCode Δ sp.n) b) (hTF : HasAt P (acToFGCode Δ sp.k) bf)
    (parts : AcParts P) (hJ : ∃ b, HasAt P (joined Δ) b)
    (hFS : ∃ b, HasAt P (fgSource Δ sp.genesisRoot sp.deepDepth) b)
    {pre rest : Program} (hpre : pre.length = bf + 2)
    (hP : P = pre ++ (slotCheck Δ sp.k ".LacToFGRefuse" ++ rest))
    (hreject : ".LacToFGRefuse" ∈
      Kraken.Program.labels (slotCheck Δ sp.k ".LacToFGRefuse" ++ rest : Program))
    (hbound : (slotCheck Δ sp.k ".LacToFGRefuse" ++ rest : Program).usedLabels ⊆
      Kraken.Program.labels (slotCheck Δ sp.k ".LacToFGRefuse" ++ rest : Program))
    (hm : m =⋆ Eq (S.At w) ⋆ (Eq (B.At p) ⋆ (Eq (W.At o) ⋆ (StackArg fd r ⋆ R))))
    (hB : B.length = 6310912) (hI : InvNode sp.n B) (hS : S.length = 8 * 50914)
    (hW : W.length = 1064) (hq : q = w + BitVec.ofNat 64 (8 * 50914))
    (hrq : r = q + BitVec.ofNat 64 396840 + BitVec.ofNat 64 (8 * 6)) (hsp : g.get64 .rsp = q)
    (hbx : g.get64 .rbx = p) (hbp : g.get64 .rbp = τ) (h12 : g.get64 .r12 = σ)
    (h15 : g.get64 .r15 = o)
    (idle : fd = 0#64 → ∀ f' : StatusFlags, Runs ⟨stateOf s g f' m, (exe).addrOf (b + 111)⟩)
    (reject : fd ≠ 0#64 → ∀ (s1 : MachineData) (g1 : Reg64s) (f1 : StatusFlags) (m1 : Mem 64)
      (B' S' : List UInt8) (y : BitVec 64), s1.df = s.df → Keeps tickCallRegs g g1 →
      B'.length = 6310912 → S'.length = 8 * 50914 →
      (m1 =⋆ Eq (S'.At w) ⋆ (Eq (B'.At p) ⋆ (Eq (W.At o) ⋆ (StackArg fd r ⋆ R)))) →
      TickFgLeft sp Δ B B' σ τ 0#64 y →
      Runs ⟨stateOf s1 g1 f1 m1, (exe).addrOf (b + 114)⟩)
    (none : fd ≠ 0#64 → ∀ (s1 : MachineData) (g1 : Reg64s) (f1 : StatusFlags) (m1 : Mem 64)
      (B' S' : List UInt8) (x y : BitVec 64), s1.df = s.df → Keeps tickCallRegs g g1 →
      B'.length = 6310912 → S'.length = 8 * 50914 →
      (m1 =⋆ Eq (S'.At w) ⋆ (Eq (B'.At p) ⋆ (Eq (W.At o) ⋆ (StackArg fd r ⋆ R)))) →
      x ≠ 0#64 → x ≠ 2#64 → TickFgLeft sp Δ B B' σ τ x y →
      Runs ⟨stateOf s1 g1 f1 m1, (exe).addrOf (b + 111)⟩)
    (done : fd ≠ 0#64 → ∀ (s1 : MachineData) (g1 : Reg64s) (f1 : StatusFlags) (m1 : Mem 64)
      (B' S' : List UInt8) (y : BitVec 64), s1.df = s.df → Keeps tickCallRegs g g1 →
      B'.length = 6310912 → S'.length = 8 * 50914 →
      (m1 =⋆ Eq (S'.At w) ⋆ (Eq (B'.At p) ⋆
        (Eq ((setQword (setQword W 124 1#64) 125 y).At o) ⋆ (StackArg fd r ⋆ R)))) →
      g1.get64 .rdx = y → TickFgLeft sp Δ B B' σ τ 2#64 y →
      Runs ⟨stateOf s1 g1 f1 m1, (exe).addrOf (b + 101)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf (b + 87)⟩ := by
  have hRej : P.findIdx? (·.isLabel ".LtickReject") = some (b + 114) := hQ.label _ 114 rfl
  have hAcc : P.findIdx? (·.isLabel ".LtickAccept") = some (b + 111) := hQ.label _ 111 rfl
  have hmF := hm
  rw [digest_first] at hmF
  -- Whether the FG update is due.
  refine label_step (hQ.code 87 _ rfl) ?_
  refine cmp_mem_const_step 0 (hQ.code 88 _ rfl) (X := Int.toBytes 8 fd.toInt) (p := r + 8#64)
    hmF (by rw [Int.toBytes_length]) (by rw [Int.toBytes_length]; omega)
    (by rw [hsp, hrq]; exact due_addr q) (c := 0#64) rfl fun f1 hz _ => ?_
  rw [qwordAt_toBytes] at hz
  refine jz_step _ (hQ.code 89 _ rfl) hAcc hz (fun h0 => idle h0 f1) fun hfd => ?_
  -- The arguments.
  refine mov_step (hQ.code 90 _ rfl) (reads_reg hbx) ?_
  refine mov_step (hQ.code 91 _ rfl)
    (reads_reg (v := τ) ((get64_set64_ne _ _ (by decide)).trans hbp)) ?_
  refine mov_step (hQ.code 92 _ rfl) (reads_reg (v := σ) (by reg_read; exact h12)) ?_
  refine regs_named fun g1 e1 => ?_
  have hk1 : Keeps (.rsp :: tickCallRegs) g g1 := by
    rw [e1]
    exact (((Keeps.refl _ g).set (by decide) _).set (by decide) _).set (by decide) _
  have hdi1 : g1.get64 .rdi = p := by rw [e1]; reg_read
  have hsi1 : g1.get64 .rsi = τ := by rw [e1]; reg_read
  have hdx1 : g1.get64 .rdx = σ := by rw [e1]; reg_read
  have hsp1 : g1.get64 .rsp = w + BitVec.ofNat 64 (8 * (50913 + 1)) := by
    rw [e1]; reg_read; exact hsp.trans hq
  clear e1
  -- The call.
  refine call_step _ (hQ.code 93 _ rfl) (hTF.label _ 0 rfl) hm (by rw [hS])
    (by rw [hS]; decide) hsp1 fun m1 hm1 => ?_
  refine eventually_trans _ _ _ _ (acToFG_exec
    (post := fun x => Eventually (step1 exe) post x) sp hΔ hΔl hg hDl hk hTF parts hJ hFS hpre hP
    hreject hbound (stateOf s (g1.set64 .rsp (w + BitVec.ofNat 64 (8 * 50913))) f1 m1)
    ((exe).addrOf (b + 93 + 1)) B p
    (Owned (8 * 50913 - 9528) w ⋆ (Eq (W.At o) ⋆ (StackArg fd r ⋆ R))) hB hI
    ((get64_set64_ne _ _ (by decide)).trans hdi1)
    (call_reserve 9528 (k := 50913) hS (by rw [hS]; decide) (by decide) hm1) ?_) fun _ h => h
  intro st B' hdf hkeep hsp' hB' hmem hcase
  obtain ⟨S', hS', hmem'⟩ := return_reserve (k := 50913) (w := w)
    (r := w + BitVec.ofNat 64 (8 * 50913)) rfl (by decide) (by decide) hmem
  have hspq : st.regs.get64 .rsp = g.get64 .rsp :=
    (hsp'.trans (add_qwords w 50913 1)).trans (hsp.trans hq).symm
  have hkk : Keeps tickCallRegs g st.regs :=
    ((hk1.set (by decide) _).trans (hkeep.mono (by decide))).restore hspq
  have key : ∀ t' σ' : BitVec 64, t' = τ → σ' = σ →
      ((st.regs.get64 .rax = 0#64 ∧ B' = B ∧
          ¬ SlotPasses Δ sp.k (qwordAt B acAt).toNat t'.toNat σ'.toNat) ∨
        (SlotPasses Δ sp.k (qwordAt B acAt).toNat t'.toNat σ'.toNat ∧ MovedTo B B' σ' ∧
          Returns sp Δ B' σ'.toNat (st.regs.get64 .rax) (st.regs.get64 .rdx))) →
      TickFgLeft sp Δ B B' σ τ (st.regs.get64 .rax) (st.regs.get64 .rdx) :=
    fun _ _ h1 h2 hh => h1 ▸ h2 ▸ hh
  have hleft := key _ _ ((get64_set64_ne _ _ (by decide)).trans hsi1)
    ((get64_set64_ne _ _ (by decide)).trans hdx1) hcase
  have h15' : st.regs.get64 .r15 = o := (hkk .r15 (by decide)).trans h15
  -- Its result.
  show Runs ⟨stateOf st st.regs st.status st.dmem, (exe).addrOf (b + 94)⟩
  refine test_step (hQ.code 94 _ rfl) rfl fun f2 hz2 =>
    jz_step _ (hQ.code 95 _ rfl) hRej hz2 (fun h0 => ?_) fun hne => ?_
  · rw [h0] at hleft
    exact reject hfd st st.regs f2 st.dmem B' S' _ hdf hkk hB' hS' hmem' hleft
  refine cmp_const_step (hQ.code 96 _ rfl) rfl (c := 2#64) rfl fun f3 hz3 _ =>
    jnz_step _ (hQ.code 97 _ rfl) hAcc hz3 (fun h2 => ?_) fun h2 => ?_
  · exact none hfd st st.regs f3 st.dmem B' S' _ _ hdf hkk hB' hS' hmem' hne h2 hleft
  -- The source goes to the tick output.
  refine const_step (hQ.code 98 _ rfl) (c := 1#64) rfl ?_
  rw [third_first] at hmem'
  refine store_step 124 (hQ.code 99 _ rfl) hmem' (by rw [hW]; decide) (by rw [hW]; decide)
    (addr_of ((get64_set64_ne _ _ (by decide)).trans h15') rfl) (get64_set64_self _ _ _)
    fun m2 hm2 => ?_
  have hW1 : (setQword W 124 1#64).length = 1064 :=
    (length_setQword _ (by rw [hW]; decide)).trans hW
  refine store_step 125 (hQ.code 100 _ rfl) hm2 (by rw [hW1]; decide) (by rw [hW1]; decide)
    (addr_of ((get64_set64_ne _ _ (by decide)).trans h15') rfl)
    (v := st.regs.get64 .rdx) (get64_set64_ne _ _ (by decide)) fun m3 hm3 => ?_
  rw [← third_first] at hm3
  rw [h2] at hleft
  exact done hfd st _ f3 m3 B' S' _ hdf (hkk.set (by decide) _) hB' hS' hm3
    (get64_set64_ne _ _ (by decide)) hleft

/-- The memory of the procedure of the attestation duty, from the memory of the call with the stack
cut at the cell of the return address. -/
private theorem attest_order (T C B V Z : Mem 64 → Prop) :
    ((T ⋆ C) ⋆ (B ⋆ (V ⋆ Z))) = C ⋆ (B ⋆ (V ⋆ (T ⋆ Z))) := by ac_rfl

/-- The first directive of the start `p₁` of a program has the address it has in the program. -/
private theorem start_of (p₁ p₂ : Program) [l : WellFormedLayout (p₁ ++ p₂)] :
    (letI := l.take p₁; p₁.toExecutable.addrOf 0) = (p₁ ++ p₂).toExecutable.addrOf 0 := by
  rw [Kraken.Executable.addrOf_zero, Kraken.Executable.addrOf_zero]
  rfl

/-- **A call of the procedure of the attestation duty of the FG**, in a program that has it after
the directives `pre`: with the concrete state `B` in `rdi`, the validator `v` in `rsi`, the root
`src` of the source in `rdx` and the attestation output `V` in `rcx`, the procedure returns to the
directive after the call with the callee-saved registers and the stack pointer as they were, and
what it leaves is `AttestOutcome`. Of the stack `S` it writes the last quadword alone, which gets
its return address. -/
theorem call_attest {n k i : Nat} {V : List UInt8} {oa v src : BitVec 64} {pre rest : Program}
    (hn : n < 2 ^ 64) (hP : P = pre ++ (attestProg n ++ rest))
    (hown : (attestProg n).usedLabels ⊆ Kraken.Program.labels (attestProg n))
    (hbound : (attestProg n ++ rest : Program).usedLabels ⊆
      Kraken.Program.labels (attestProg n ++ rest : Program))
    (hd : P[i]? = some (callTo "attest"))
    (hl : P.findIdx? (·.isLabel "attest") = some pre.length)
    (hm : m =⋆ Eq (S.At w) ⋆ (Eq (B.At p) ⋆ (Eq (V.At oa) ⋆ R)))
    (hS : S.length = 8 * (k + 1)) (hSl : S.length ≤ 2 ^ 64) (hB : B.length = stateBytes)
    (hV : V.length = 8 * itemQwords) (hc : blockCount B ≤ blockCapacity)
    (hcap : (recordItems B).length ≤ recordCapacity)
    (hb : ∀ it ∈ recordItems B, it.timeouts.length ≤ timeoutCapacity)
    (hsame : ∀ it ∈ recordItems B, ∀ it' ∈ recordItems B, it.height = it'.height →
      it.target = it'.target)
    (hsp : g.get64 .rsp = w + BitVec.ofNat 64 (8 * (k + 1))) (hdi : g.get64 .rdi = p)
    (hsi : g.get64 .rsi = v) (hdx : g.get64 .rdx = src) (hcx : g.get64 .rcx = oa)
    (done : ∀ (s1 : MachineData) (g1 : Reg64s) (f1 : StatusFlags) (m1 : Mem 64)
      (B' V' : List UInt8), s1.df = s.df →
      (g1.get64 .rbx = g.get64 .rbx ∧ g1.get64 .rbp = g.get64 .rbp ∧
        g1.get64 .r12 = g.get64 .r12 ∧ g1.get64 .r13 = g.get64 .r13 ∧
        g1.get64 .r14 = g.get64 .r14 ∧ g1.get64 .r15 = g.get64 .r15) →
      g1.get64 .rsp = w + BitVec.ofNat 64 (8 * (k + 1)) →
      (m1 =⋆ Eq ((setQword S k ((exe).addrOf (i + 1)).toBitVec).At w) ⋆
        (Eq (B'.At p) ⋆ (Eq (V'.At oa) ⋆ R))) →
      AttestOutcome n B v src (g1.get64 .rax) B' V' →
      Runs ⟨stateOf s1 g1 f1 m1, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine call_step _ hd hl hm (by omega) hSl hsp fun m1 hm1 => ?_
  have hm2 := hm1
  rw [top_cell w _ hS hSl, attest_order] at hm2
  subst hP
  let l1 : WellFormedLayout (attestProg n ++ rest) := layout.drop pre
  let l2 : WellFormedLayout (attestProg n) := l1.take (attestProg n)
  have haddr : (attestProg n).toExecutable.addrOf 0 =
      (pre ++ (attestProg n ++ rest)).toExecutable.addrOf pre.length := by
    have e1 := addrOf_append pre (attestProg n ++ rest) 0
    rw [Nat.add_zero] at e1
    rw [← e1]
    exact start_of (attestProg n) rest
  have h0 := attest_exec (n := n)
    (t := stateOf s (g.set64 .rsp (w + BitVec.ofNat 64 (8 * k))) f m1)
    (ra := (pre ++ (attestProg n ++ rest)).toExecutable.addrOf (i + 1)) (p := p) (q := oa)
    (R := Eq ((S.take (8 * k)).At w) ⋆ R) hn B V (v := v) (src := src) hB hV hc hcap hb hsame
    ((get64_set64_ne _ _ (by decide)).trans hdi) ((get64_set64_ne _ _ (by decide)).trans hsi)
    ((get64_set64_ne _ _ (by decide)).trans hdx) ((get64_set64_ne _ _ (by decide)).trans hcx)
    hm2
  have h1 := Eventually.append_left (attestProg n) rest hown _ _ h0
  have h2 := Eventually.append_right pre (attestProg n ++ rest) hbound _ _ h1
  rw [haddr] at h2
  refine eventually_trans _ _ _ _ h2 ?_
  rintro ⟨st, pc⟩ ⟨hpc, hsp', hdf, hsv, X, V', hout, hmem⟩
  dsimp only at hpc hsp' hdf hsv hout hmem
  subst hpc
  have hreg : st.regs.get64 .rbx = g.get64 .rbx ∧ st.regs.get64 .rbp = g.get64 .rbp ∧
      st.regs.get64 .r12 = g.get64 .r12 ∧ st.regs.get64 .r13 = g.get64 .r13 ∧
      st.regs.get64 .r14 = g.get64 .r14 ∧ st.regs.get64 .r15 = g.get64 .r15 :=
    ⟨congrArg UInt64.toBitVec hsv.1, congrArg UInt64.toBitVec hsv.2.1,
      congrArg UInt64.toBitVec hsv.2.2.1, congrArg UInt64.toBitVec hsv.2.2.2.1,
      congrArg UInt64.toBitVec hsv.2.2.2.2.1, congrArg UInt64.toBitVec hsv.2.2.2.2.2⟩
  have hsp1 : st.regs.get64 .rsp = w + BitVec.ofNat 64 (8 * (k + 1)) :=
    hsp'.trans (add_qwords w k 1)
  refine done st st.regs st.status st.dmem X V' hdf hreg hsp1 ?_ hout
  rw [top_cell w _ hS hSl, attest_order]
  exact hmem

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **The attestation of the FG update**: after the procedure of `ac_to_fg` returned the root `src`
of the source in `rdx`, with the concrete state `B` in `rbx`, the validator `v` in `r13` and the
tick output `W` in `r15`, the call passes them and the pointer to the 6 quadwords of the
attestation in `W`, from the quadword 127 on, to the procedure of the attestation duty, which
returns with the stack pointer and the callee-saved registers as they were. What it leaves is
`AttestOutcome`, with the bytes `V'` in the place of the attestation. When it returns 0 the call
goes to `.LtickReject`. Else the call goes to `.LtickAccept`, and when the procedure returned 2, an
attestation, the quadword 126 of the tick output gets 1. -/
theorem nodeOnTick_attest {Δ n : Nat} {v src : BitVec 64} {pre rest : Program} (hn : n < 2 ^ 64)
    (hQ : HasAt P (nodeOnTickCode Δ n) b) (hP : P = pre ++ (attestProg n ++ rest))
    (hown : (attestProg n).usedLabels ⊆ Kraken.Program.labels (attestProg n))
    (hbound : (attestProg n ++ rest : Program).usedLabels ⊆
      Kraken.Program.labels (attestProg n ++ rest : Program))
    (hl : P.findIdx? (·.isLabel "attest") = some pre.length)
    (hm : m =⋆ Eq (S.At w) ⋆ (Eq (B.At p) ⋆ (Eq (W.At o) ⋆ R)))
    (hB : B.length = 6310912) (hc : blockCount B ≤ blockCapacity)
    (hcap : (recordItems B).length ≤ recordCapacity)
    (hb : ∀ it ∈ recordItems B, it.timeouts.length ≤ timeoutCapacity)
    (hsame : ∀ it ∈ recordItems B, ∀ it' ∈ recordItems B, it.height = it'.height →
      it.target = it'.target)
    (hS : S.length = 8 * 50914) (hW : W.length = 1064)
    (hq : q = w + BitVec.ofNat 64 (8 * 50914)) (hsp : g.get64 .rsp = q)
    (hbx : g.get64 .rbx = p) (h13 : g.get64 .r13 = v) (h15 : g.get64 .r15 = o)
    (hdx : g.get64 .rdx = src)
    (reject : ∀ (s1 : MachineData) (g1 : Reg64s) (f1 : StatusFlags) (m1 : Mem 64)
      (B' S' V' : List UInt8), s1.df = s.df → Keeps tickCallRegs g g1 →
      S'.length = 8 * 50914 →
      (m1 =⋆ Eq (S'.At w) ⋆ (Eq (B'.At p) ⋆ (Eq ((setWindow W 127 V').At o) ⋆ R))) →
      AttestOutcome n B v src 0#64 B' V' →
      Runs ⟨stateOf s1 g1 f1 m1, (exe).addrOf (b + 114)⟩)
    (done : ∀ (s1 : MachineData) (g1 : Reg64s) (f1 : StatusFlags) (m1 : Mem 64)
      (B' S' V' W' : List UInt8) (x : BitVec 64), s1.df = s.df → Keeps tickCallRegs g g1 →
      S'.length = 8 * 50914 → W'.length = 1064 →
      (m1 =⋆ Eq (S'.At w) ⋆ (Eq (B'.At p) ⋆ (Eq (W'.At o) ⋆ R))) → x ≠ 0#64 →
      AttestOutcome n B v src x B' V' →
      ((x ≠ 2#64 ∧ W' = setWindow W 127 V') ∨
        (x = 2#64 ∧ W' = setQword (setWindow W 127 V') 126 1#64)) →
      Runs ⟨stateOf s1 g1 f1 m1, (exe).addrOf (b + 111)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf (b + 101)⟩ := by
  have hRej : P.findIdx? (·.isLabel ".LtickReject") = some (b + 114) := hQ.label _ 114 rfl
  have hAcc : P.findIdx? (·.isLabel ".LtickAccept") = some (b + 111) := hQ.label _ 111 rfl
  have hwl : 8 * (127 + 6) ≤ W.length := by rw [hW]
  have hV : (window W 127 6).length = 8 * 6 := length_window hwl
  -- The memory of the attestation in the tick output.
  have e : ∀ V : List UInt8, V.length = 8 * 6 →
      (Eq ((setWindow W 127 V).At o) ⋆ R) =
        Eq (V.At (o + BitVec.ofNat 64 (8 * 127))) ⋆ (Around W o 127 6 ⋆ R) := fun V hVl => by
    rw [window_sep o hVl hwl (by rw [hW]; decide), sep_assoc]
  -- The arguments.
  refine mov_step (hQ.code 101 _ rfl) (reads_reg hbx) ?_
  refine mov_step (hQ.code 102 _ rfl)
    (reads_reg (v := v) ((get64_set64_ne _ _ (by decide)).trans h13)) ?_
  refine lea_step (hQ.code 103 _ rfl) (v := o + BitVec.ofNat 64 (8 * 127))
    (addr_of (by reg_read; exact h15) rfl) ?_
  refine regs_named fun g1 e1 => ?_
  have hk1 : Keeps (.rsp :: tickCallRegs) g g1 := by
    rw [e1]
    exact (((Keeps.refl _ g).set (by decide) _).set (by decide) _).set (by decide) _
  have hdi1 : g1.get64 .rdi = p := by rw [e1]; reg_read
  have hsi1 : g1.get64 .rsi = v := by rw [e1]; reg_read
  have hcx1 : g1.get64 .rcx = o + BitVec.ofNat 64 (8 * 127) := by rw [e1]; reg_read
  have hdx1 : g1.get64 .rdx = src := by rw [e1]; reg_read; exact hdx
  have hsp1 : g1.get64 .rsp = w + BitVec.ofNat 64 (8 * (50913 + 1)) := by
    rw [e1]; reg_read; exact hsp.trans hq
  clear e1
  -- The call.
  rw [← setWindow_window hwl, e _ hV] at hm
  refine call_attest (k := 50913) hn hP hown hbound (hQ.code 104 _ rfl) hl hm hS
    (by rw [hS]; decide) hB hV hc hcap hb hsame hsp1 hdi1 hsi1 hdx1 hcx1 ?_
  intro st g2 f2 m2 B' V' hdf hreg hsp2 hm2 hout
  have hV' : V'.length = 8 * 6 := hout.1
  obtain ⟨S', hS', hm2⟩ : ∃ S' : List UInt8, S'.length = 8 * 50914 ∧
      (m2 =⋆ Eq (S'.At w) ⋆ (Eq (B'.At p) ⋆ (Eq (V'.At (o + BitVec.ofNat 64 (8 * 127))) ⋆
        (Around W o 127 6 ⋆ R)))) := ⟨_, (length_setQword _ (by rw [hS])).trans hS, hm2⟩
  rw [← e V' hV'] at hm2
  have hWl : (setWindow W 127 V').length = 1064 := (length_setWindow hV' hwl).trans hW
  have hkk : Keeps tickCallRegs g g2 := by
    intro a ha
    cases a
    case rbx => exact hreg.1.trans (hk1 .rbx (by decide))
    case rbp => exact hreg.2.1.trans (hk1 .rbp (by decide))
    case r12 => exact hreg.2.2.1.trans (hk1 .r12 (by decide))
    case r13 => exact hreg.2.2.2.1.trans (hk1 .r13 (by decide))
    case r14 => exact hreg.2.2.2.2.1.trans (hk1 .r14 (by decide))
    case r15 => exact hreg.2.2.2.2.2.trans (hk1 .r15 (by decide))
    case rsp => exact hsp2.trans (hsp.trans hq).symm
    all_goals exact absurd (by decide) ha
  have h152 : g2.get64 .r15 = o := (hkk .r15 (by decide)).trans h15
  -- Its result.
  refine test_step (hQ.code 105 _ rfl) rfl fun f3 hz =>
    jz_step _ (hQ.code 106 _ rfl) hRej hz (fun h0 => ?_) fun hne => ?_
  · rw [h0] at hout
    exact reject st g2 f3 m2 B' S' V' hdf hkk hS' hm2 hout
  refine cmp_const_step (hQ.code 107 _ rfl) rfl (c := 2#64) rfl fun f4 hz4 _ =>
    jnz_step _ (hQ.code 108 _ rfl) hAcc hz4 (fun h2 => ?_) fun h2 => ?_
  · exact done st g2 f4 m2 B' S' V' _ _ hdf hkk hS' hWl hm2 hne hout (.inl ⟨h2, rfl⟩)
  -- An attestation is signed.
  refine const_step (hQ.code 109 _ rfl) (c := 1#64) rfl ?_
  rw [third_first] at hm2
  refine store_step 126 (hQ.code 110 _ rfl) hm2 (by rw [hWl]; decide) (by rw [hWl]; decide)
    (addr_of ((get64_set64_ne _ _ (by decide)).trans h152) rfl) (get64_set64_self _ _ _)
    fun m3 hm3 => ?_
  rw [← third_first] at hm3
  exact done st _ f4 m3 B' S' V' _ _ hdf (hkk.set (by decide) _) hS'
    ((length_setQword _ (by rw [hWl]; decide)).trans hWl) hm3 hne hout (.inr ⟨h2, rfl⟩)

/-! ## The way out -/

/-- The registers the way back writes. -/
@[expose] def tickRejectRegs : List Reg64 := [.rdi, .r11, .rax, .rcx, .rdx, .r8, .r9, .r10]

set_option maxRecDepth 100000 in
/-- **The way back of a call that is rejected**: from `.LtickReject`, the quadwords that adding a
block can write go back from the copy at the quadword 219 of the frame `T` (`.LblockRestore`,
`BlockRestored`), then those a call of the AC can write go back from the copy at the quadword 2
(`.LacRestore`, `AcRestored`), the tick output is wiped, and `rax` gets 0. -/
theorem nodeOnTick_reject {Δ n br ba bc : Nat} (hQ : HasAt P (nodeOnTickCode Δ n) b)
    (hBR : HasAt P blockRestore br) (hAR : HasAt P acRestore ba) (hCP : HasAt P quadwordCopy bc)
    (hm : m =⋆ Eq (B.At p) ⋆ (Eq (T.At q) ⋆ (Eq (S.At w) ⋆ (Eq (W.At o) ⋆ R))))
    (hB : B.length = 6310912) (hT : T.length = 396840) (hS : S.length = 8 * 50914)
    (hW : W.length = 1064) (hq : q = w + BitVec.ofNat 64 (8 * 50914)) (hsp : g.get64 .rsp = q)
    (hbx : g.get64 .rbx = p) (h15 : g.get64 .r15 = o)
    (done : ∀ (g' : Reg64s) (f' : StatusFlags) (m' : Mem 64) (B₁ B' S' W' : List UInt8),
      Keeps tickRejectRegs g g' → g'.get64 .rax = 0#64 →
      (m' =⋆ Eq (B'.At p) ⋆ (Eq (T.At q) ⋆ (Eq (S'.At w) ⋆ (Eq (W'.At o) ⋆ R)))) →
      S'.length = 8 * 50914 → BlockRestored T B B₁ 219 → AcRestored T B₁ B' 2 → Wiped W' →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 122)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf (b + 114)⟩ := by
  refine label_step (hQ.code 114 _ rfl) ?_
  refine mov_step (hQ.code 115 _ rfl) (reads_reg hbx) ?_
  refine lea_step (hQ.code 116 _ rfl) (v := q + BitVec.ofNat 64 (8 * 219))
    (addr_of ((get64_set64_ne _ _ (by decide)).trans hsp) rfl) ?_
  refine call_blockRestore (hQ.code 117 _ rfl) hBR hCP (k := 50912) (c := 219) hm hB
    (by rw [hT]; decide) (by rw [hS]; decide)
    ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (get64_set64_self _ _ _)
    (by rw [hT])
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      (hsp.trans hq)))
    (by rw [hS]) fun g2 f2 m2 B2 S2 hk2 hm2 hS2 hrs2 => ?_
  have hB2 : B2.length = 6310912 := hrs2.length.trans hB
  have hS2l : S2.length = 8 * 50914 := hS2.1.trans hS
  have k2 : Keeps tickRejectRegs g g2 :=
    (((Keeps.refl _ g).set (by decide) _).set (by decide) _).trans (hk2.mono (by decide))
  have hsp2 : g2.get64 .rsp = q := (k2 .rsp (by decide)).trans hsp
  have hdi2 : g2.get64 .rdi = p :=
    (hk2 .rdi (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
  refine lea_step (hQ.code 118 _ rfl) (v := q + BitVec.ofNat 64 (8 * 2)) (addr_of hsp2 rfl) ?_
  refine call_acRestore (hQ.code 119 _ rfl) hAR hCP (k := 50912) (c := 2) hm2 hB2
    (by rw [hT]; decide) (by rw [hS2l]; decide) ((get64_set64_ne _ _ (by decide)).trans hdi2)
    (get64_set64_self _ _ _) (by rw [hT]; decide)
    ((get64_set64_ne _ _ (by decide)).trans (hsp2.trans hq)) (by rw [hS2l])
    fun g3 f3 m3 B3 S3 hk3 hm3 hS3 hrs3 => ?_
  have hS3l : S3.length = 8 * 50914 := hS3.1.trans hS2l
  have k3 : Keeps tickRejectRegs g g3 := (k2.set (by decide) _).trans (hk3.mono (by decide))
  rw [output_first] at hm3
  refine call_tickWipe (hQ.code 120 _ rfl) hQ (k := 50913) hm3 hW (by rw [hS3l]; decide)
    ((k3 .r15 (by decide)).trans h15) (((k3 .rsp (by decide)).trans hsp).trans hq)
    (by rw [hS3l]) fun g4 f4 m4 W4 S4 hk4 hm4 hS4 hw4 => ?_
  rw [← output_first] at hm4
  refine clear_step (hQ.code 121 _ rfl) fun f5 => ?_
  exact done _ f5 m4 B2 B3 S4 W4 ((k3.trans (hk4.mono (by decide))).set (by decide) _)
    (get64_set64_self _ _ _) hm4 (hS4.1.trans hS3l) hrs2 hrs3 hw4

set_option maxRecDepth 100000 in
/-- **The way out of a call that ran**: from `.LtickAccept`, `rax` gets 1. -/
theorem nodeOnTick_accept {Δ n : Nat} (hQ : HasAt P (nodeOnTickCode Δ n) b)
    (done : ∀ g' : Reg64s, Keeps [.rax] g g' → g'.get64 .rax = 1#64 →
      Runs ⟨stateOf s g' f m, (exe).addrOf (b + 122)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf (b + 111)⟩ :=
  label_step (hQ.code 111 _ rfl) (const_step (hQ.code 112 _ rfl) (c := 1#64) rfl
    (jump_step _ (hQ.code 113 _ rfl) (hQ.label _ 122 rfl)
      (done _ (by keeps_set) (get64_set64_self _ _ _))))

set_option maxRecDepth 100000 in
/-- **The end of the call**: from `.LtickOut`, the stack pointer goes back above the frame, the
callee-saved registers of the caller, `g0`, come back from the stack `U`, and the call returns with
`rax` as it is. -/
theorem nodeOnTick_out {Δ n : Nat} {g0 : Reg64s} {l : List Reg64} {ra : Int64}
    (hQ : HasAt P (nodeOnTickCode Δ n) b) (hm : m =⋆ Eq (U.At u) ⋆ R)
    (hU : SavedOnStack U g0) (hra : qwordAt U 6 = ra.toBitVec)
    (hu : u = q + BitVec.ofNat 64 396840) (hsp : g.get64 .rsp = q)
    (hg : Keeps (savedRegs ++ .rsp :: l) g0 g)
    (done : ∀ (g' : Reg64s) (f' : StatusFlags), Keeps (.rsp :: l) g0 g' →
      g'.get64 .rax = g.get64 .rax → g'.get64 .rsp = u + BitVec.ofNat 64 (8 * 7) →
      Runs ⟨stateOf s g' f' m, ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf (b + 122)⟩ := by
  refine label_step (hQ.code 122 _ rfl) (add_const_step (hQ.code 123 _ rfl)
    (w := u + BitVec.ofNat 64 (8 * 0)) (by rw [hsp, hu]; exact (BitVec.add_zero _).symm)
    fun f1 => ?_)
  refine pop_saved (i := b + 124) (l := l) (hQ.code 124 _ rfl) (hQ.code 125 _ rfl)
    (hQ.code 126 _ rfl) (hQ.code 127 _ rfl) (hQ.code 128 _ rfl) (hQ.code 129 _ rfl)
    (hQ.code 130 _ rfl) hm hU hra (get64_set64_self _ _ _)
    (hg.set (List.mem_append_right _ (List.mem_cons_self ..)) _) fun g' hg' hsame hsp' => ?_
  exact done g' f1 hg' ((hsame .rax (by decide)).trans (get64_set64_ne _ _ (by decide))) hsp'

end

end GoldilocksAsm
