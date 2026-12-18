module

public import GoldilocksAsm.AcToFG.Program
public import GoldilocksAsm.Common.Ac.Subroutines.FgSource
public import GoldilocksAsm.Common.Ac.Subroutines.Parts
public import GoldilocksAsm.Common.Ac.Subroutines.SlotStart
public import GoldilocksAsm.Common.Machine.StackFrame
import Kraken.X64.Sep

/-! # The execution of `ac_to_fg`

`acToFG_exec` runs the instructions of the procedure of `ac_to_fg` (`acToFGCode`,
`AcToFG/Program.lean`) in kraken's x86-64 semantics (`step1`), from its entry to the return address,
in any program that has them and the subroutines they call. The proof follows the program: the
checks on the time and the slot (`Common/Ac/Subroutines/SlotStart.lean`), then the subroutines
one after the other (`Common/Ac/Subroutines/`). Nothing in this file defines how an instruction
executes. -/

public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks
open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

/-- What the call returns, for the concrete state `B'` after the move of the slot: 1 for no block,
and 2 with the root of the block in `rdx`. -/
@[expose] def Returns (sp : AC.ACParams) (Δ : Nat) (B' : List UInt8) (σ : Nat)
    (rax rdx : BitVec 64) : Prop :=
  (rax = 1#64 ∧ ¬ (JoinedAt Δ B' σ ∧ fgSourceValue sp (absNodeValue sp.n B') σ ≠ none)) ∨
    (rax = 2#64 ∧ JoinedAt Δ B' σ ∧
      fgSourceValue sp (absNodeValue sp.n B') σ = some rdx.toNat)

section
variable {P : Program} [layout : WellFormedLayout P] {post : MachineState → Prop} {b : Nat}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

set_option maxHeartbeats 1000000 in
/-- **The execution of `ac_to_fg`**: entered with the time in `rsi` and the slot in `rdx`, it
returns 0 and leaves the concrete state as it was when they do not pass the checks, and else it
moves the current slot and returns what `Returns` says. -/
theorem acToFG_exec (sp : AC.ACParams) {Δ : Nat} (hΔ : sp.Δ = (Δ : Int)) (hΔl : Δ < 2 ^ 64)
    (hg : sp.genesisRoot < 2 ^ 64) (hDl : ∀ D, sp.deepDepth = some D → D < 2 ^ 64)
    (hk : sp.k ≤ lockWindowLimit) (hQ : HasAt P (acToFGCode Δ sp.k) b) (parts : AcParts P)
    (hJ : ∃ b, HasAt P (joined Δ) b) (hF : ∃ b, HasAt P (fgSource Δ sp.genesisRoot sp.deepDepth) b)
    {pre rest : Program} (hpre : pre.length = b + 2)
    (hP : P = pre ++ (slotCheck Δ sp.k ".LacToFGRefuse" ++ rest))
    (hreject : ".LacToFGRefuse" ∈
      Kraken.Program.labels (slotCheck Δ sp.k ".LacToFGRefuse" ++ rest : Program))
    (hbound : (slotCheck Δ sp.k ".LacToFGRefuse" ++ rest : Program).usedLabels ⊆
      Kraken.Program.labels (slotCheck Δ sp.k ".LacToFGRefuse" ++ rest : Program))
    (s : MachineData) (ra : Int64) (B : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (hB : B.length = 6310912) (hI : InvNode sp.n B) (hdi : s.regs.rdi.toBitVec = p)
    (hmem : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆
      (Reserve 9528 s.regs.rsp.toBitVec ⋆ (Eq (B.At p) ⋆ R)))
    (done : ∀ (st : MachineData) (B' : List UInt8), st.df = s.df →
      Keeps (.rsp :: .rsi :: lockRegs) s.regs st.regs →
      st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8 → B'.length = 6310912 →
      (st.dmem =⋆ Owned 8 s.regs.rsp.toBitVec ⋆
        (Reserve 9528 s.regs.rsp.toBitVec ⋆ (Eq (B'.At p) ⋆ R))) →
      ((st.regs.rax.toBitVec = 0#64 ∧ B' = B ∧
          ¬ SlotPasses Δ sp.k (qwordAt B acAt).toNat s.regs.rsi.toBitVec.toNat
            s.regs.rdx.toBitVec.toNat) ∨
        (SlotPasses Δ sp.k (qwordAt B acAt).toNat s.regs.rsi.toBitVec.toNat
            s.regs.rdx.toBitVec.toNat ∧ MovedTo B B' s.regs.rdx.toBitVec ∧
          Returns sp Δ B' s.regs.rdx.toBitVec.toNat st.regs.rax.toBitVec st.regs.rdx.toBitVec)) →
      post ⟨st, ra⟩) :
    Runs ⟨s, (exe).addrOf b⟩ := by
  obtain ⟨⟨bi, hBI⟩, ⟨bt, hBT⟩, ⟨bd, hBD⟩, ⟨bv, hBV⟩, ⟨bs, hBS⟩, ⟨bl, hBL⟩, ⟨ba, hBA⟩, ⟨bo, hBO⟩⟩ :=
    parts
  obtain ⟨bj, hBJ⟩ := hJ
  obtain ⟨bf, hBF⟩ := hF
  obtain ⟨S, T, U, hS, hT, hU, hUra, hm⟩ := cut_stack 56 9464 1 (by decide) hmem
  generalize hsp : s.regs.rsp.toBitVec = r at hmem hm done
  generalize hw : r - BitVec.ofNat 64 (56 + (9464 + 8 * 1)) = w at hm
  generalize hu : r - BitVec.ofNat 64 (8 * 1) = u at hm
  generalize hq : w + BitVec.ofNat 64 56 = q at hm
  have hru : r = u + BitVec.ofNat 64 (8 * 1) := by rw [← hu]; exact (BitVec.sub_add_cancel _ _).symm
  have huq : u = q + BitVec.ofNat 64 9464 := by
    have hrw : r = w + BitVec.ofNat 64 (56 + (9464 + 8 * 1)) := by
      rw [← hw]; exact (BitVec.sub_add_cancel _ _).symm
    rw [← hu, ← hq, hrw, show 56 + (9464 + 8 * 1) = 56 + 9464 + 8 * 1 from rfl, BitVec.ofNat_add,
      BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc]
    exact BitVec.add_sub_cancel _ _
  rw [saved_first] at hm
  generalize hσ : s.regs.rdx.toBitVec = σ at done
  generalize hτ : s.regs.rsi.toBitVec = τ at done
  let l' : List Reg64 := .rsp :: .rbx :: .rsi :: lockRegs
  -- From `.LacToFGLeave` on: `rbx` of the caller is back, and the call returns.
  have leave_ : ∀ (s1 : MachineData) (g1 : Reg64s) (f1 : StatusFlags) (m1 : Mem 64)
      (B' S' T' U' : List UInt8), s1.df = s.df → Keeps l' s.regs g1 →
      g1.get64 .rsp = u + BitVec.ofNat 64 (8 * 0) → B'.length = 6310912 → S'.length = 56 →
      T'.length = 9464 → U'.length = 16 → qwordAt U' 0 = s.regs.get64 .rbx →
      qwordAt U' 1 = ra.toBitVec →
      (m1 =⋆ Eq (U'.At u) ⋆ (Eq (S'.At w) ⋆ (Eq (T'.At q) ⋆ (Eq (B'.At p) ⋆ R)))) →
      ((g1.get64 .rax = 0#64 ∧ B' = B ∧
          ¬ SlotPasses Δ sp.k (qwordAt B acAt).toNat τ.toNat σ.toNat) ∨
        (SlotPasses Δ sp.k (qwordAt B acAt).toNat τ.toNat σ.toNat ∧ MovedTo B B' σ ∧
          Returns sp Δ B' σ.toNat (g1.get64 .rax) (g1.get64 .rdx))) →
      Runs ⟨stateOf s1 g1 f1 m1, (exe).addrOf (b + 53)⟩ := by
    intro s1 g1 f1 m1 B' S' T' U' hdf hg1 hsp1 hB' hS' hT' hU' hu0 hu1 hm1 hcase
    refine label_step (hQ.code 53 _ rfl) (pop_step (hQ.code 54 _ rfl) hm1 (by omega)
      (by omega) hsp1 hu0 (return_step (hQ.code 55 _ rfl) hm1 (k := 1) (by omega) (by omega)
        rfl hu1 (Eventually.done _ ?_)))
    refine done _ B' hdf ?_ ?_ hB' ?_ ?_
    · intro a ha
      by_cases e1 : a = .rbx
      · subst e1; rfl
      have e2 : a ≠ .rsp := fun e => ha (by rw [e]; exact List.mem_cons_self)
      refine (get64_set64_ne _ _ e2).trans ((get64_set64_ne _ _ e1).trans
        ((get64_set64_ne _ _ e2).trans (hg1 a fun hm => ?_)))
      rcases List.mem_cons.1 hm with e | hm
      · exact e2 e
      rcases List.mem_cons.1 hm with e | hm
      · exact e1 e
      · exact ha (List.mem_cons_of_mem _ hm)
    · rw [hru]
      exact (add_qwords u 1 1).symm
    · rw [← saved_first] at hm1
      rw [← hq, ← hw, ← hu] at hm1
      exact join_stack (lo := 56) (t := 9464) (j := 1) (by decide) hS' hT' hU' hm1
    · exact hcase
  have hb2 : b + 2 = pre.length := hpre.symm
  refine label_step (s := s) (g := s.regs) (f := s.status) (m := s.dmem) (hQ.code 0 _ rfl)
    (push_step (hQ.code 1 _ rfl) hm (k := 0) (by omega) (by omega) (hsp.trans hru) rfl
      fun m1 hm1 => ?_)
  have hU1 : (setQword U 0 (s.regs.get64 .rbx)).length = 16 :=
    (length_setQword _ (by omega)).trans hU
  have hu0 : qwordAt (setQword U 0 (s.regs.get64 .rbx)) 0 = s.regs.get64 .rbx :=
    qwordAt_setQword_self _ (by omega)
  have hu1 : qwordAt (setQword U 0 (s.regs.get64 .rbx)) 1 = ra.toBitVec :=
    (qwordAt_setQword_ne _ (by omega) (by omega)).trans hUra
  generalize setQword U 0 (s.regs.get64 .rbx) = U1 at hm1 hU1 hu0 hu1
  have hmB := hm1
  rw [state_first] at hmB
  show Runs ⟨_, (exe).addrOf (b + 2)⟩
  rw [hb2]
  have hacAt : acAt = 788679 := rfl
  refine slot_run hP hreject hbound (hQ.label _ 56 rfl) hΔl hk
    (stateOf s (s.regs.set64 .rsp (u + BitVec.ofNat 64 (8 * 0))) s.status m1) B p _ (by omega)
    (by omega) hdi hmB (fun s1 hk1 hdx1 hpass => ?_) fun s1 hk1 hno => ?_
  rotate_left
  · -- The call is rejected.
    have hg1 : Keeps [.rax, .rcx, .rdx, .r8]
        (s.regs.set64 .rsp (u + BitVec.ofNat 64 (8 * 0))) s1.regs := slot_keeps hk1
    have hno' : ¬ SlotPasses Δ sp.k (qwordAt B acAt).toNat τ.toNat σ.toNat := by
      rw [← hτ, ← hσ]; exact hno
    have hg01 : Keeps l' s.regs s1.regs :=
      ((Keeps.refl _ s.regs).set (r := .rsp) (by decide) _).trans (hg1.mono (by decide))
    refine label_step (s := s1) (g := s1.regs) (f := s1.status) (m := s1.dmem) (hQ.code 56 _ rfl)
      (clear_step (hQ.code 57 _ rfl) fun f => clear_step (hQ.code 58 _ rfl) fun f =>
      jump_step _ (hQ.code 59 _ rfl) (hQ.label _ 53 rfl) ?_)
    refine leave_ s1 _ _ _ B S T U1 hk1.2.2.1 ((hg01.set (by decide) _).set (by decide) _) ?_ hB hS
      hT hU1 hu0 hu1 ?_ (.inl ⟨(get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _), rfl,
        hno'⟩)
    · exact (get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
        ((hg1 .rsp (by decide)).trans (get64_set64_self _ _ _)))
    · rw [hk1.2.2.2.1]; exact hm1
  · have hg1 : Keeps [.rax, .rcx, .rdx, .r8]
        (s.regs.set64 .rsp (u + BitVec.ofNat 64 (8 * 0))) s1.regs := slot_keeps hk1
    have hpass' : SlotPasses Δ sp.k (qwordAt B acAt).toNat τ.toNat σ.toNat := by
      rw [← hτ, ← hσ]; exact hpass
    have hdx1' : s1.regs.get64 .rdx = σ := by
      rw [← hσ]; exact congrArg UInt64.toBitVec hdx1
    have hsp1 : s1.regs.get64 .rsp = u + BitVec.ofNat 64 (8 * 0) :=
      (hg1 .rsp (by decide)).trans (get64_set64_self _ _ _)
    have hdi1 : s1.regs.get64 .rdi = p :=
      (hg1 .rdi (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hdi)
    have hg01 : Keeps l' s.regs s1.regs :=
      ((Keeps.refl _ s.regs).set (r := .rsp) (by decide) _).trans (hg1.mono (by decide))
    have hm1' : s1.dmem =⋆ Eq (B.At p) ⋆ (Eq (T.At q) ⋆ (Eq (S.At w) ⋆ (Eq (U1.At u) ⋆ R))) := by
      rw [hk1.2.2.2.1]; exact hmB
    have hdf1 := hk1.2.2.1
    show Runs ⟨stateOf s1 s1.regs s1.status s1.dmem, _⟩
    rw [hpre, show b + 2 + 27 = b + 29 from rfl]
    generalize s1.regs = g1 at *
    generalize s1.dmem = m2 at *
    -- The bounds the checks give.
    have hσ4 : 4 * (Δ * σ.toNat) < 2 ^ 62 := by
      have h1 : Δ * σ.toNat ≤ Δ * (σ.toNat + sp.k + 2) := Nat.mul_le_mul_left Δ (by omega)
      have h2 := hpass'.2.2.2
      have h3 : timeLimit = 2 ^ 62 := rfl
      omega
    have hmle : (qwordAt B 788679).toNat ≤ σ.toNat := hpass'.2.2.1
    have hσn : BitVec.ofNat 64 σ.toNat = σ := by simp
    refine mov_step (hQ.code 29 _ rfl) (reads_reg hdx1') (sub_step (hQ.code 30 _ rfl)
      (reads_const (v := BitVec.ofNat 64 9464) rfl) (x := u) (w := q)
      ((get64_set64_ne _ _ (by decide)).trans (hsp1.trans (BitVec.add_zero u)))
      (by rw [huq]; exact BitVec.add_sub_cancel _ _) fun f _ _ => mov_step (hQ.code 31 _ rfl)
      (reads_reg (v := q) (get64_set64_self _ _ _)) ?_)
    have hg2 : Keeps [.rbx, .rsp, .rsi] g1 (((g1.set64 .rbx σ).set64 .rsp q).set64 .rsi q) := by
      keeps_set
    have hbx2 : (((g1.set64 .rbx σ).set64 .rsp q).set64 .rsi q).get64 .rbx = σ :=
      (get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
        (get64_set64_self _ _ _))
    have h2 : Setup p q w (Eq (U1.At u) ⋆ R) (((g1.set64 .rbx σ).set64 .rsp q).set64 .rsi q) m2
        B T S 7 :=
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
    -- From `.LacToFGOut` on.
    have out : ∀ g' f' m' B' T' S', Keeps l' s.regs g' →
        Setup p q w (Eq (U1.At u) ⋆ R) g' m' B' T' S' 7 → S'.length = 56 → T'.length = 9464 →
        MovedTo B B' σ →
        Returns sp Δ B' σ.toNat (g'.get64 .rax) (g'.get64 .rdx) →
        Runs ⟨stateOf s1 g' f' m', (exe).addrOf (b + 51)⟩ := by
      intro g' f' m' B' T' S' hg' h' hS' hT' hmv hret
      refine label_step (hQ.code 51 _ rfl) (add_const_step (hQ.code 52 _ rfl)
        (w := u + BitVec.ofNat 64 (8 * 0)) ?_ fun f => ?_)
      · rw [h'.rsp, show w + BitVec.ofNat 64 (8 * 7) = q from hq, huq,
          show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
        rfl
      · have hm' := h'.mem
        rw [← state_first] at hm'
        exact leave_ s1 _ _ _ B' S' T' U1 hdf1 (hg'.set (by decide) _) (get64_set64_self _ _ _)
          h'.stateLength hS' hT' hU1 hu0 hu1 hm' (.inr ⟨hpass', hmv, by
            rw [get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide)]; exact hret⟩)
    -- No block.
    have none_ : ∀ g' f' m' B' T' S', Keeps l' s.regs g' →
        Setup p q w (Eq (U1.At u) ⋆ R) g' m' B' T' S' 7 → S'.length = 56 → T'.length = 9464 →
        MovedTo B B' σ →
        ¬ (JoinedAt Δ B' σ.toNat ∧ fgSourceValue sp (absNodeValue sp.n B') σ.toNat ≠ none) →
        Runs ⟨stateOf s1 g' f' m', (exe).addrOf (b + 48)⟩ := by
      intro g' f' m' B' T' S' hg' h' hS' hT' hmv hno
      refine label_step (hQ.code 48 _ rfl) (const_step (hQ.code 49 _ rfl) (c := 1#64) rfl
        (clear_step (hQ.code 50 _ rfl) fun f => ?_))
      exact out _ _ _ B' T' S' ((hg'.set (by decide) _).set (by decide) _)
        (h'.keeps (l := [.rax, .rdx]) (by keeps_set) (by decide)) hS' hT' hmv
        (.inl ⟨(get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _), hno⟩)
    refine call_sub _ (hQ.code 32 _ rfl) (hBS.label _ 0 rfl) h2 (by omega)
      fun m3 S3 h3 hS3 hra3 => ?_
    refine advanceSlot_exec hBS h3 (σ := σ) ((get64_set64_ne _ _ (by decide)).trans
      ((hg2 .rdx (by decide)).trans hdx1')) hmle (by rw [hS3.1]; omega) hra3
      fun g4 f4 m4 B' hg4 h4 hmv => ?_
    have hS3l := hS3.1
    have hmv' : MovedTo B B' σ := hmv
    have hI' : InvNode sp.n B' := by
      rcases hmv with ⟨-, e⟩ | ⟨-, e⟩
      · rw [e]; exact hI
      · exact InvNode_advanced hI e
    have hw' : ParentsFirst (tree B') := hI'.sigma.parentsFirst
    have hc' : blockCount B' ≤ 16 := hI'.sigma.blockCount_le
    have hl' : (qwordAt B' 788794).toNat ≤ 16 := hI'.lockCount_le
    have hg24 : Keeps [.rax, .rcx, .r8, .r9, .r10] g2 g4 :=
      (((Keeps.refl (.rsp :: [.rax, .rcx, .r8, .r9, .r10]) g2).set (by decide) _).trans
        (hg4.mono (by decide))).restore (h4.rsp.trans h2.rsp.symm)
    refine call_blockTable (hQ.code 33 _ rfl) hBT hBI (k := 5) h4 hw' hc' (by omega)
      fun g5 f5 m5 T5 S5 hg5 h5 hS5 hT5 hT5' => ?_
    have hS5l := hS5.1
    refine call_sub _ (hQ.code 34 _ rfl) (hBO.label _ 0 rfl) h5 (by omega)
      fun m6 S6 h6 hS6 hra6 => ?_
    have hS6l := hS6.1
    have hT5l : T5.length = 9464 := hT5'.1.trans hT
    refine lockLoad_exec hBO h6 (by omega) hl' (by omega) hra6
      fun g7 f7 m7 T7 hg7 h7 hL7 hT7l hT7 => ?_
    have hT7l := hT7l.trans hT5l
    have hT7' : IsTable B' T7 := hT5.of_same fun j hj => hT7 j (by omega)
    have hg57 : Keeps [.rax, .rcx, .r8] g5 g7 :=
      (((Keeps.refl (.rsp :: [.rax, .rcx, .r8]) g5).set (by decide) _).trans
        (hg7.mono (by decide))).restore (h7.rsp.trans h5.rsp.symm)
    have hg27 : Keeps tableRegs g2 g7 :=
      ((hg24.mono (by decide)).trans hg5).trans (hg57.mono (by decide))
    have hbx7 : g7.get64 .rbx = σ := (hg27 .rbx (by decide)).trans hbx2
    refine mov_step (hQ.code 35 _ rfl) (reads_reg hbx7) (call_sub _ (hQ.code 36 _ rfl)
      (hBJ.label _ 0 rfl) (h7.keeps (l := [.rdx]) (by keeps_set) (by decide)) (by omega)
      fun m8 S8 h8 hS8 hra8 => ?_)
    have hS8l := hS8.1
    refine joined_exec hBJ h8 (σ := σ.toNat) ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_self _ _ _).trans hσn.symm)) σ.isLt hΔl (by omega) (by omega) hra8
      fun g9 f9 c hg9 h9 hax9 hc9 => ?_
    have hg79 : Keeps tableRegs g7 g9 :=
      ((((Keeps.refl (.rsp :: tableRegs) g7).set (r := .rdx) (by decide) _).set (r := .rsp)
        (by decide) _).trans (hg9.mono (by decide))).restore (h9.rsp.trans h7.rsp.symm)
    have hdx9 : g9.get64 .rdx = BitVec.ofNat 64 σ.toNat := (hg9 .rdx (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_self _ _ _).trans hσn.symm))
    have hg09 : Keeps l' s.regs g9 := hg02.trans ((hg27.trans hg79).mono (by decide))
    refine test_step (hQ.code 37 _ rfl) hax9 fun f hz => jz_step _ (hQ.code 38 _ rfl)
      (hQ.label _ 48 rfl) hz (fun h0 => none_ _ _ _ B' T7 S8 hg09 h9 (by omega) hT7l hmv'
        fun h => (hc9.1 h0) h.1) fun h0 => ?_
    have hj := Classical.not_not.1 (mt hc9.2 h0)
    have hLl : (lockItems B').length ≤ 18 := by rw [length_lockItems]; omega
    refine call_sub _ (hQ.code 39 _ rfl) (hBF.label _ 0 rfl) h9 (by omega)
      fun m10 S10 h10 hS10 hra10 => ?_
    have hS10l := hS10.1
    refine fgSource_exec sp hΔ hΔl hg hDl hBF hBI hBV hBD hBL hBA (k := 0) h10 hT7' hw' hc' hL7 hLl
      (σ := σ.toNat) ((get64_set64_ne _ _ (by decide)).trans hdx9) σ.isLt (by omega) (by omega)
      hra10 fun g11 f11 m11 S11 d hg11 h11 hS11 hax11 hd16 hval => ?_
    have hS11l := hS11.1
    have hg011 : Keeps l' s.regs g11 := (hg09.set (r := .rsp) (by decide) _).trans
      (hg11.mono (by decide))
    refine compare_step (hQ.code 40 _ rfl) (reads_reg hax11)
      (reads_const (v := BitVec.ofNat 64 16) rfl) fun f hz _ => jz_step _ (hQ.code 41 _ rfl)
      (hQ.label _ 48 rfl) hz (fun he => none_ _ _ _ B' T7 S11 hg011 h11 (by omega) hT7l hmv'
        fun h => h.2 ?_) fun hne => ?_
    · have : d = 16 := by
        have := congrArg BitVec.toNat he
        rwa [toNat_small (by omega), toNat_small (by decide)] at this
      rw [← hval]; exact ite_eq_right (by omega)
    have hB'l := h11.stateLength
    have hdc : d < blockCount B' := hd16.resolve_left fun e => hne (by rw [e])
    have hat := blockAt_eq d
    refine mov_step (hQ.code 42 _ rfl) (reads_reg hax11) (const_step (hQ.code 43 _ rfl)
      (c := BitVec.ofNat 64 49167) rfl (mulx_step (hQ.code 44 _ rfl) (x := BitVec.ofNat 64 d)
        (y := BitVec.ofNat 64 49167) (w := BitVec.ofNat 64 (49167 * d))
        ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (get64_set64_self _ _ _)
        (by rw [toNat_small (by omega), toNat_small (by decide), toNat_small (by omega)])
        fun z => ?_))
    have h12 := h11.keeps (l := [.rdx, .rcx, .r8]) (g' := (((g11.set64 .rdx (BitVec.ofNat 64
      d)).set64 .rcx (BitVec.ofNat 64 49167)).set64 .rcx (BitVec.ofNat 64 (49167 * d))).set64 .r8
      z) (by keeps_set) (by decide)
    refine mov_step (hQ.code 45 _ rfl) (v := qwordAt B' (blockAt d)) (reads_index (102 + 49167 * d)
      h12.mem (by omega) h12.stateLe (addr_index (b := 102) (i := 49167 * d) h12.rdi
        ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) rfl) (by rw [hat]))
      (const_step (hQ.code 46 _ rfl) (c := 2#64) rfl (jump_step _ (hQ.code 47 _ rfl)
        (hQ.label _ 51 rfl) ?_))
    refine out _ _ _ B' T7 S11 (((((hg011.set (by decide) _).set (by decide) _).set (by decide)
      _).set (by decide) _).set (by decide) _ |>.set (by decide) _)
      (h12.keeps (l := [.rdx, .rax]) (by keeps_set) (by decide)) (by omega) hT7l hmv'
      (.inr ⟨get64_set64_self _ _ _, hj, ?_⟩)
    rw [get64_set64_ne _ _ (by decide), get64_set64_self, ← hval]
    exact ite_eq_left hdc

end

end GoldilocksAsm
