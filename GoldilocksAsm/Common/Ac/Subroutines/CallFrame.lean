module

public import GoldilocksAsm.Common.Ac.Call
public import GoldilocksAsm.Common.Ac.Subroutines.AcCopy
public import GoldilocksAsm.Common.Ac.Subroutines.BlockTable
public import GoldilocksAsm.Common.Ac.Subroutines.LockWrite
public import GoldilocksAsm.Common.Ac.Subroutines.Slot
public import GoldilocksAsm.Common.Ac.Subroutines.SlotStart
public import GoldilocksAsm.Common.Machine.SavedRegisters
public import GoldilocksAsm.Common.Machine.StackFrame
import Kraken.X64.Sep

/-! # The start and the end of a call that can vote

The procedures of `ac_on_tick`, `ac_on_message` and `ac_on_block` start with `callStart` and end
with `callEnd` (`Common/Ac/Call.lean`). This file runs these instructions in kraken's x86-64
semantics (`step1`), in any program that has them, for any prefix of the labels:

* `callStart_checks`: the callee-saved registers go to the stack, and the call goes on when the
  time, the slot and the validator pass the checks, and to its `Refuse` label when they do not;
* `callStart_frame`: the call takes its frame, copies what it can write (`AcSaved`), moves the
  current slot (`MovedTo`), and fills the block table and the lock table;
* `callEnd_exec`: the locks go back to the concrete state (`LocksStored`) and the call returns what
  the voting transition gave, or, when a vote or the locks do not fit, the concrete state is the one
  before the call again and the call returns 0 (`callEnd_back`, `callEnd_refuse`).

The memory of such a call is the concrete state `B`, the tables `T`, the stack `S` of the
subroutines, the copy `C`, and the callee-saved registers with the return address `U`, in this
order (`cut_frame` cuts the stack of the calling convention into the last four, and puts them
together again). Nothing in this file defines how an instruction executes. -/

public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks
open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

private instance : Std.Associative (sep (key := BitVec 64) (value := UInt8)) := ⟨sep_assoc⟩

private instance : Std.Commutative (sep (key := BitVec 64) (value := UInt8)) := ⟨sep_comm⟩

/-! ## The memory of the call -/

/-- The memory of a call that can vote, from the order in which `cut_frame` gives the parts. -/
theorem frame_order (U S T C B X : Mem 64 → Prop) :
    (U ⋆ (S ⋆ (T ⋆ (C ⋆ (B ⋆ X))))) = B ⋆ (T ⋆ (S ⋆ (C ⋆ (U ⋆ X)))) := by ac_rfl

/-- The saved registers first. -/
private theorem saved_front (B T S C U X : Mem 64 → Prop) :
    (B ⋆ (T ⋆ (S ⋆ (C ⋆ (U ⋆ X))))) = U ⋆ (B ⋆ (T ⋆ (S ⋆ (C ⋆ X)))) := by ac_rfl

/-- The copy in the place of the tables, and the tables in its place. -/
private theorem copy_second (B T S C X : Mem 64 → Prop) :
    (B ⋆ (T ⋆ (S ⋆ (C ⋆ X)))) = B ⋆ (C ⋆ (S ⋆ (T ⋆ X))) := by ac_rfl

/-- The parts of the stack, from the order in which `cut_stack` gives them, the tables cut in
two. -/
private theorem cut_order (S T C U X : Mem 64 → Prop) :
    (S ⋆ ((T ⋆ C) ⋆ (U ⋆ X))) = U ⋆ (S ⋆ (T ⋆ (C ⋆ X))) := by ac_rfl

/-- **The stack of a call that can vote**, cut into its parts: the reserved stack and the return
address are the stack of the subroutines (`S`, of `K` quadwords, at `w`), the tables (`T`, at `q`),
the copy of what the call can write (`C`, at `c`), and the callee-saved registers with the return
address after them (`U`, at `u`). The parts, whatever they hold by then, are the reserved stack
again. -/
theorem cut_frame {m : Mem 64} {ra : Int64} {r : BitVec 64} {X : Mem 64 → Prop} (K : Nat)
    (hK : 8 * K + (11200 + (8 * 6 + 8)) ≤ 2 ^ 64)
    (h : m =⋆ RetCell ra r ⋆ (Reserve (8 * K + (11200 + 8 * 6)) r ⋆ X)) :
    ∃ (S T C U : List UInt8) (w q c u : BitVec 64), S.length = 8 * K ∧ T.length = 9464 ∧
      C.length = 1736 ∧ U.length = 56 ∧ qwordAt U 6 = ra.toBitVec ∧
      q = w + BitVec.ofNat 64 (8 * K) ∧ c = q + BitVec.ofNat 64 9464 ∧
      u = q + BitVec.ofNat 64 11200 ∧ r = u + BitVec.ofNat 64 (8 * 6) ∧
      (m =⋆ Eq (U.At u) ⋆ (Eq (S.At w) ⋆ (Eq (T.At q) ⋆ (Eq (C.At c) ⋆ X)))) ∧
      ∀ (m' : Mem 64) (X' : Mem 64 → Prop) (S' T' C' U' : List UInt8), S'.length = 8 * K →
        T'.length = 9464 → C'.length = 1736 → U'.length = 56 →
        (m' =⋆ Eq (U'.At u) ⋆ (Eq (S'.At w) ⋆ (Eq (T'.At q) ⋆ (Eq (C'.At c) ⋆ X')))) →
        m' =⋆ Owned 8 r ⋆ (Reserve (8 * K + (11200 + 8 * 6)) r ⋆ X') := by
  obtain ⟨S, T0, U, hS, hT0, hU, hUra, hm⟩ := cut_stack (8 * K) 11200 6 hK h
  have hjoin := fun (m' : Mem 64) (X' : Mem 64 → Prop) (S' T0' U' : List UInt8) =>
    join_stack (m := m') (r := r) (X := X') (lo := 8 * K) (t := 11200) (j := 6) (S := S')
      (T := T0') (U := U') hK
  generalize hw : r - BitVec.ofNat 64 (8 * K + (11200 + 8 * 6)) = w at hm hjoin
  generalize hu : r - BitVec.ofNat 64 (8 * 6) = u at hm hjoin
  have hr : r = w + BitVec.ofNat 64 (8 * K + (11200 + 8 * 6)) := by
    rw [← hw]; exact (BitVec.sub_add_cancel _ _).symm
  have hru : r = u + BitVec.ofNat 64 (8 * 6) := by
    rw [← hu]; exact (BitVec.sub_add_cancel _ _).symm
  have huq : u = w + BitVec.ofNat 64 (8 * K) + BitVec.ofNat 64 11200 := by
    rw [← hu, hr, ← Nat.add_assoc, BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc,
      ← BitVec.add_assoc]
    exact BitVec.add_sub_cancel _ _
  generalize hq : w + BitVec.ofNat 64 (8 * K) = q at hm hjoin huq
  have hcut := Mem.At_append_sep (T0.take 9464) (T0.drop 9464) q
    (by rw [List.length_take, List.length_drop]; omega)
  have hTa : (T0.take 9464).length = 9464 := by rw [List.length_take]; omega
  rw [List.take_append_drop, hTa] at hcut
  rw [hcut, cut_order] at hm
  refine ⟨S, T0.take 9464, T0.drop 9464, U, w, q, _, u, hS, hTa,
    by rw [List.length_drop]; omega, hU, hUra, hq.symm, rfl, huq, hru, hm,
    fun m' X' S' T' C' U' hS' hT' hC' hU' hm' => ?_⟩
  have hcut' := Mem.At_append_sep T' C' q (by omega)
  rw [hT'] at hcut'
  refine hjoin m' X' S' (T' ++ C') U' hS' (by rw [List.length_append]; omega) hU' ?_
  rw [hcut', cut_order]
  exact hm'

/-! ## The concrete state of the call -/

/-- The current slot after the move is the slot of the call. -/
theorem MovedTo.current {B B' : List UInt8} {σ : BitVec 64} (h : MovedTo B B' σ) :
    qwordAt B' 788679 = σ := by
  rcases h with ⟨e, rfl⟩ | ⟨-, h⟩
  · exact e.symm
  · exact h.slot

/-- **What the end of a call asks of its concrete state.** A concrete state `B₁` of the length of
`B` that has the quadwords of `B` before the part of `𝒜`, but for the kinds and the times of the
receipts of the blocks, differs from `B` only in quadwords a call of the AC can write. -/
theorem unwritten_of_before {B B₁ : List UInt8} (hl : B₁.length = B.length)
    (hB : B.length = 6310912)
    (h : ∀ x, x < 788679 → (∀ i, i < 16 → x ≠ 786889 + 117 * i ∧ x ≠ 786890 + 117 * i) →
      qwordAt B₁ x = qwordAt B x) :
    ∀ x, ¬ AcWritten x → qwordAt B₁ x = qwordAt B x := by
  intro x hx
  by_cases h1 : x < 788679
  · exact h x h1 fun i hi =>
      ⟨fun e => hx (.inr ⟨i, hi, .inl e⟩), fun e => hx (.inr ⟨i, hi, .inr (by omega)⟩)⟩
  · have h2 : 788864 ≤ x := Nat.le_of_not_lt fun h2 => hx (.inl ⟨Nat.le_of_not_lt h1, h2⟩)
    unfold qwordAt
    rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]

/-! ## The registers -/

/-- The registers `callStart_checks` writes. -/
@[expose] def checkRegs : List Reg64 := [.rsp, .r12, .r13, .r14, .rax, .rcx, .rdx, .r8]

/-- The registers `callStart_frame` writes. -/
@[expose] def frameRegs : List Reg64 := .rbx :: .rbp :: .rsp :: .rsi :: lockRegs

section
variable {P : Program} [layout : WellFormedLayout P] {post : MachineState → Prop} {i e : Nat}
  {s : MachineData} {f : StatusFlags} {g : Reg64s} {m : Mem 64} {B T S C U : List UInt8}
  {p q w c u : BitVec 64} {R : Mem 64 → Prop}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

/-! ## The start -/

/-- **The checks of a call that can vote**: the callee-saved registers go to the stack `U`, `self`,
the vote permission and the sixth argument go to `r12`, `r13` and `r14`, and the call goes on, with
`n` in `rax`, when the time and the slot pass the checks and `self` is below `n`; else it is at its
`Refuse` label. -/
theorem callStart_checks {l : String} {Δ κ n nr : Nat} (hΔ : Δ < 2 ^ 64)
    (hκ : κ ≤ lockWindowLimit) (hn : n < 2 ^ 64)
    (hQ : ∀ k d, (callChecks l Δ κ n)[k]? = some d → P[i + k]? = some d)
    {pre rest : Program} (hpre : pre.length = i + 9)
    (hP : P = pre ++ (slotCheck Δ κ (l ++ "Refuse") ++ rest))
    (hreject : (l ++ "Refuse") ∈
      Kraken.Program.labels (slotCheck Δ κ (l ++ "Refuse") ++ rest : Program))
    (hbound : (slotCheck Δ κ (l ++ "Refuse") ++ rest : Program).usedLabels ⊆
      Kraken.Program.labels (slotCheck Δ κ (l ++ "Refuse") ++ rest : Program))
    (hR : P.findIdx? (·.isLabel (l ++ "Refuse")) = some nr)
    (hm : m =⋆ Eq (B.At p) ⋆ (Eq (T.At q) ⋆ (Eq (S.At w) ⋆ (Eq (C.At c) ⋆ (Eq (U.At u) ⋆ R)))))
    (hU : U.length = 56) (hB : B.length = 6310912)
    (hsp : g.get64 .rsp = u + BitVec.ofNat 64 (8 * 6)) (hdi : g.get64 .rdi = p)
    (pass : ∀ (s1 : MachineData) (g1 : Reg64s) (f1 : StatusFlags) (m1 : Mem 64)
      (U1 : List UInt8), s1.df = s.df → Keeps checkRegs g g1 →
      g1.get64 .rsp = u + BitVec.ofNat 64 (8 * 0) → SavedOnStack U1 g →
      qwordAt U1 6 = qwordAt U 6 →
      (m1 =⋆ Eq (B.At p) ⋆ (Eq (T.At q) ⋆ (Eq (S.At w) ⋆ (Eq (C.At c) ⋆ (Eq (U1.At u) ⋆ R))))) →
      g1.get64 .r12 = g.get64 .rcx → g1.get64 .r13 = g.get64 .r8 →
      g1.get64 .r14 = g.get64 .r9 → g1.get64 .rdx = g.get64 .rdx →
      SlotPasses Δ κ (qwordAt B acAt).toNat (g.get64 .rsi).toNat (g.get64 .rdx).toNat →
      (g.get64 .rcx).toNat < n → g1.get64 .rax = BitVec.ofNat 64 n →
      Runs ⟨stateOf s1 g1 f1 m1, (exe).addrOf (i + 39)⟩)
    (refuse : ∀ (s1 : MachineData) (g1 : Reg64s) (f1 : StatusFlags) (m1 : Mem 64)
      (U1 : List UInt8), s1.df = s.df → Keeps checkRegs g g1 →
      g1.get64 .rsp = u + BitVec.ofNat 64 (8 * 0) → SavedOnStack U1 g →
      qwordAt U1 6 = qwordAt U 6 →
      (m1 =⋆ Eq (B.At p) ⋆ (Eq (T.At q) ⋆ (Eq (S.At w) ⋆ (Eq (C.At c) ⋆ (Eq (U1.At u) ⋆ R))))) →
      (¬ SlotPasses Δ κ (qwordAt B acAt).toNat (g.get64 .rsi).toNat (g.get64 .rdx).toNat ∨
        n ≤ (g.get64 .rcx).toNat) → Runs ⟨stateOf s1 g1 f1 m1, (exe).addrOf nr⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  have hmU := hm
  rw [saved_front] at hmU
  refine push_saved (hQ 0 _ rfl) (hQ 1 _ rfl) (hQ 2 _ rfl) (hQ 3 _ rfl) (hQ 4 _ rfl)
    (hQ 5 _ rfl) hmU hU hsp fun g0 m0 U0 hg0 hsp0 hU0 hra0 hm0 => ?_
  rw [← saved_front] at hm0
  refine mov_step (hQ 6 _ rfl) (reads_reg (v := g.get64 .rcx) (hg0 .rcx (by decide)))
    (mov_step (hQ 7 _ rfl) (reads_reg (v := g.get64 .r8) ((get64_set64_ne _ _ (by decide)).trans
      (hg0 .r8 (by decide)))) (mov_step (hQ 8 _ rfl) (reads_reg (v := g.get64 .r9)
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
        (hg0 .r9 (by decide))))) ?_))
  refine regs_named fun g1 e1 => ?_
  have hg1 : Keeps [.r12, .r13, .r14] g0 g1 := by rw [e1]; keeps_set
  have h121 : g1.get64 .r12 = g.get64 .rcx := by rw [e1]; reg_read
  have h131 : g1.get64 .r13 = g.get64 .r8 := by rw [e1]; reg_read
  have h141 : g1.get64 .r14 = g.get64 .r9 := by rw [e1]; reg_read
  clear e1
  have hg01 : Keeps checkRegs g g1 := (hg0.mono (by decide)).trans (hg1.mono (by decide))
  have hsp1 := (hg1 .rsp (by decide)).trans hsp0
  have hdi1 : g1.get64 .rdi = p := (hg1 .rdi (by decide)).trans ((hg0 .rdi (by decide)).trans hdi)
  have hsi1 : g1.get64 .rsi = g.get64 .rsi :=
    (hg1 .rsi (by decide)).trans (hg0 .rsi (by decide))
  have hdx1 : g1.get64 .rdx = g.get64 .rdx :=
    (hg1 .rdx (by decide)).trans (hg0 .rdx (by decide))
  show Runs ⟨_, (exe).addrOf (i + 9)⟩
  rw [← hpre]
  refine slot_run hP hreject hbound hR hΔ hκ (stateOf s g1 f m0) B p _ (by rw [hB]; decide)
    (by rw [hB]; decide) hdi1 hm0 (fun s2 hk2 hdx2 hpass => ?_) fun s2 hk2 hno => ?_
  rotate_left
  · have hg2 : Keeps [.rax, .rcx, .rdx, .r8] g1 s2.regs := slot_keeps hk2
    refine refuse s2 s2.regs s2.status s2.dmem U0 hk2.2.2.1
      (hg01.trans (hg2.mono (by decide))) ((hg2 .rsp (by decide)).trans hsp1) hU0 hra0
      (by rw [hk2.2.2.2.1]; exact hm0) (.inl ?_)
    rw [← hsi1, ← hdx1]; exact hno
  have hg2 : Keeps [.rax, .rcx, .rdx, .r8] g1 s2.regs := slot_keeps hk2
  have hpass' : SlotPasses Δ κ (qwordAt B acAt).toNat (g.get64 .rsi).toNat
      (g.get64 .rdx).toNat := by
    rw [← hsi1, ← hdx1]; exact hpass
  have hdx2' : s2.regs.get64 .rdx = g.get64 .rdx :=
    (congrArg UInt64.toBitVec hdx2).trans hdx1
  have hdf2 : s2.df = s.df := hk2.2.2.1
  have hm2 : s2.dmem =⋆ Eq (B.At p) ⋆ (Eq (T.At q) ⋆ (Eq (S.At w) ⋆ (Eq (C.At c) ⋆
      (Eq (U0.At u) ⋆ R)))) := by rw [hk2.2.2.2.1]; exact hm0
  show Runs ⟨stateOf s2 s2.regs s2.status s2.dmem, _⟩
  rw [hpre, show i + 9 + 27 = i + 36 from rfl]
  generalize s2.regs = g2 at hg2 hdx2' ⊢
  generalize s2.dmem = m2 at hm2 ⊢
  have hg02 : Keeps checkRegs g g2 := hg01.trans (hg2.mono (by decide))
  have hsp2 := (hg2 .rsp (by decide)).trans hsp1
  have h122 := (hg2 .r12 (by decide)).trans h121
  refine const_step (hQ 36 _ rfl) (c := BitVec.ofNat 64 n) Int64.toBitVec_ofNat' (compare_step
    (hQ 37 _ rfl) (reads_reg ((get64_set64_ne _ _ (by decide)).trans h122))
    (reads_reg (get64_set64_self _ _ _)) fun f2 _ hcf =>
    jae_step _ (hQ 38 _ rfl) hR hcf (fun hge => ?_) fun hvn => ?_)
  · rw [toNat_small hn] at hge
    exact refuse s2 _ _ _ U0 hdf2 (hg02.set (by decide) _)
      ((get64_set64_ne _ _ (by decide)).trans hsp2) hU0 hra0 hm2 (.inr (Nat.not_lt.1 hge))
  · rw [toNat_small hn] at hvn
    exact pass s2 _ _ _ U0 hdf2 (hg02.set (by decide) _)
      ((get64_set64_ne _ _ (by decide)).trans hsp2) hU0 hra0 hm2
      ((get64_set64_ne _ _ (by decide)).trans h122)
      ((get64_set64_ne _ _ (by decide)).trans ((hg2 .r13 (by decide)).trans h131))
      ((get64_set64_ne _ _ (by decide)).trans ((hg2 .r14 (by decide)).trans h141))
      ((get64_set64_ne _ _ (by decide)).trans hdx2') hpass' hvn (get64_set64_self _ _ _)

/-- **The frame of a call that can vote**: with the slot `σ` in `rdx` and the time `τ` in `rsi`,
and the stack pointer above the frame, the call takes its frame; the copy `C` gets what the call
can write of the concrete state, the current slot moves to `σ`, and the tables get the block table
and the locks of the concrete state. `rbx` holds `σ` and `rbp` holds `τ` from then on. -/
theorem callStart_frame {n K : Nat} {σ τ : BitVec 64} {bs bc : Nat}
    (hF : ∀ k d, callFrame[k]? = some d → P[i + k]? = some d) (parts : AcParts P)
    (hAS : HasAt P acSave bs) (hCP : HasAt P quadwordCopy bc)
    (hm : m =⋆ Eq (B.At p) ⋆ (Eq (T.At q) ⋆ (Eq (S.At w) ⋆ (Eq (C.At c) ⋆ R))))
    (hB : B.length = 6310912) (hI : InvNode n B) (hT : T.length = 9464) (hC : C.length = 1736)
    (hS : 8 * (K + 2) ≤ S.length) (hSl : S.length ≤ 2 ^ 64)
    (hq : q = w + BitVec.ofNat 64 (8 * (K + 2))) (hc : c = q + BitVec.ofNat 64 9464)
    (hu : u = q + BitVec.ofNat 64 11200) (hdi : g.get64 .rdi = p) (hsp : g.get64 .rsp = u)
    (hdx : g.get64 .rdx = σ) (hsi : g.get64 .rsi = τ)
    (hle : (qwordAt B 788679).toNat ≤ σ.toNat)
    (done : ∀ g' f' m' (B' T' S' C' : List UInt8), Keeps frameRegs g g' → g'.get64 .rbx = σ →
      g'.get64 .rbp = τ → Setup p q w (Eq (C'.At c) ⋆ R) g' m' B' T' S' (K + 2) →
      S'.length = S.length → T'.length = 9464 → C'.length = 1736 → AcSaved B C C' 0 →
      MovedTo B B' σ → InvNode n B' → IsTable B' T' → LockTable T' (lockItems B') →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 10)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  obtain ⟨bi, hBI⟩ := parts.blockIndex
  obtain ⟨bt, hBT⟩ := parts.blockTable
  obtain ⟨ba, hBS⟩ := parts.advanceSlot
  obtain ⟨bo, hBO⟩ := parts.lockLoad
  refine mov_step (hF 0 _ rfl) (reads_reg hdx) (mov_step (hF 1 _ rfl) (reads_reg (v := τ)
    ((get64_set64_ne _ _ (by decide)).trans hsi)) (sub_step (hF 2 _ rfl)
    (reads_const (v := BitVec.ofNat 64 11200) rfl) (x := u) (w := q)
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hsp))
    (by rw [hu]; exact BitVec.add_sub_cancel _ _) fun f1 _ _ =>
    mov_step (hF 3 _ rfl) (reads_reg (v := q) (get64_set64_self _ _ _))
      (lea_step (hF 4 _ rfl) (v := c) (by rw [get64_set64_self, hc]; rfl) ?_)))
  refine regs_named fun g1 e1 => ?_
  have hk1 : Keeps [.rbx, .rbp, .rsp, .rsi, .r11] g g1 := by rw [e1]; keeps_set
  have hbx1 : g1.get64 .rbx = σ := by rw [e1]; reg_read
  have hbp1 : g1.get64 .rbp = τ := by rw [e1]; reg_read
  have hsp1 : g1.get64 .rsp = q := by rw [e1]; reg_read
  have hsi1 : g1.get64 .rsi = q := by rw [e1]; reg_read
  have h111 : g1.get64 .r11 = c := by rw [e1]; reg_read
  clear e1
  have hdi1 : g1.get64 .rdi = p := (hk1 .rdi (by decide)).trans hdi
  have hmC := hm
  rw [copy_second] at hmC
  refine call_acSave (hF 5 _ rfl) hAS hCP (k := K) (c := 0) hmC hB (by rw [hC]; decide) hSl hdi1
    (h111.trans (BitVec.add_zero c).symm) (by rw [hC]) (hsp1.trans hq) hS
    fun g2 f2 m2 C' S2 hk12 hm2 hS2 hsv => ?_
  rw [copy_second] at hm2
  have hC' : C'.length = 1736 := hsv.length.trans hC
  have h2 : Setup p q w (Eq (C'.At c) ⋆ R) g2 m2 B T S2 (K + 2) :=
    { mem := hm2
      rdi := (hk12 .rdi (by decide)).trans hdi1
      rsi := (hk12 .rsi (by decide)).trans hsi1
      rsp := (hk12 .rsp (by decide)).trans (hsp1.trans hq)
      stateLength := hB
      tableLength := by rw [hT]; decide
      tableLe := by rw [hT]; decide
      stackLength := by rw [hS2.1]; exact hSl }
  have hS2l : S2.length = S.length := hS2.1
  have hbx2 : g2.get64 .rbx = σ := (hk12 .rbx (by decide)).trans hbx1
  refine mov_step (hF 6 _ rfl) (reads_reg hbx2) (call_sub _ (hF 7 _ rfl) (hBS.label _ 0 rfl)
    (h2.keeps (l := [.rdx]) (g' := g2.set64 .rdx σ) (by keeps_set) (by decide)) (by omega)
    fun m3 S3 h3 hS3 hra3 => ?_)
  have hS3l : S3.length = S.length := hS3.1.trans hS2l
  refine advanceSlot_exec hBS h3 (σ := σ) ((get64_set64_ne _ _ (by decide)).trans
    (get64_set64_self _ _ _)) hle (by omega) hra3 fun g4 f4 m4 B' hg4 h4 hmv => ?_
  have hmv' : MovedTo B B' σ := hmv
  have hI' : InvNode n B' := by
    rcases hmv with ⟨-, e⟩ | ⟨-, e⟩
    · rw [e]; exact hI
    · exact InvNode_advanced hI e
  have hl' : (qwordAt B' 788794).toNat ≤ 16 := hI'.lockCount_le
  have hk24 : Keeps (.rsp :: lockRegs) g2 g4 :=
    (((Keeps.refl (.rsp :: lockRegs) g2).set (r := .rdx) (by decide) _).set (r := .rsp)
      (by decide) _).trans (hg4.mono (by decide))
  refine call_blockTable (hF 8 _ rfl) hBT hBI (k := K) h4 hI'.sigma.parentsFirst
    hI'.sigma.blockCount_le (by omega) fun g5 f5 m5 T5 S5 hg5 h5 hS5 hT5 hT5' => ?_
  have hS5l : S5.length = S.length := hS5.1.trans hS3l
  have hT5l : T5.length = 9464 := hT5'.1.trans hT
  refine call_sub _ (hF 9 _ rfl) (hBO.label _ 0 rfl) h5 (by omega) fun m6 S6 h6 hS6 hra6 => ?_
  have hS6l : S6.length = S.length := hS6.1.trans hS5l
  refine lockLoad_exec hBO h6 (by omega) hl' (by omega) hra6
    fun g7 f7 m7 T7 hg7 h7 hL7 hT7l hT7 => ?_
  have hk47 : Keeps (.rsp :: lockRegs) g4 g7 :=
    ((hg5.mono (by decide)).set (r := .rsp) (by decide) _).trans (hg7.mono (by decide))
  have hk17 : Keeps (.rsp :: lockRegs) g1 g7 := ((hk12.mono (by decide)).trans hk24).trans hk47
  exact done g7 f7 m7 B' T7 S6 C' ((hk1.mono (by decide)).trans (hk17.mono (by decide)))
    ((hk17 .rbx (by decide)).trans hbx1) ((hk17 .rbp (by decide)).trans hbp1) h7 hS6l
    (hT7l.trans hT5l) hC' hsv hmv' hI' (hT5.of_same fun j hj => hT7 j (by omega)) hL7

/-! ## The end -/

/-- **A call rejected** (the `Refuse` label): the call returns 0 in `rax` and in `rdx`, with the
callee-saved registers of the caller, `g0`, back. -/
theorem callEnd_refuse {l : String} {g0 : Reg64s} {ra : Int64}
    (hE : ∀ k d, (callEnd l)[k]? = some d → P[e + k]? = some d)
    (hLeave : P.findIdx? (·.isLabel (l ++ "Leave")) = some (e + 15))
    (hm : m =⋆ Eq (B.At p) ⋆ (Eq (T.At q) ⋆ (Eq (S.At w) ⋆ (Eq (C.At c) ⋆ (Eq (U.At u) ⋆ R)))))
    (hU : SavedOnStack U g0) (hra : qwordAt U 6 = ra.toBitVec)
    (hsp : g.get64 .rsp = u + BitVec.ofNat 64 (8 * 0))
    (hg : Keeps (savedRegs ++ .rsp :: .rsi :: lockRegs) g0 g)
    (done : ∀ g' f', Keeps (.rsp :: .rsi :: lockRegs) g0 g' → g'.get64 .rax = 0#64 →
      g'.get64 .rdx = 0#64 → g'.get64 .rsp = u + BitVec.ofNat 64 (8 * 7) →
      Runs ⟨stateOf s g' f' m, ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf (e + 27)⟩ := by
  have hmU := hm
  rw [saved_front] at hmU
  refine label_step (hE 27 _ rfl) (clear_step (hE 28 _ rfl) fun f1 =>
    clear_step (hE 29 _ rfl) fun f2 => jump_step _ (hE 30 _ rfl) hLeave
      (label_step (hE 15 _ rfl) ?_))
  refine pop_saved (hE 16 _ rfl) (hE 17 _ rfl) (hE 18 _ rfl) (hE 19 _ rfl) (hE 20 _ rfl)
    (hE 21 _ rfl) (hE 22 _ rfl) hmU hU hra
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hsp))
    ((hg.set (by decide) _).set (by decide) _) fun g' hg' hsame hsp' => ?_
  exact done g' f2 hg'
    ((hsame .rax (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      (get64_set64_self _ _ _)))
    ((hsame .rdx (by decide)).trans (get64_set64_self _ _ _)) hsp'

/-- **The way back** (the `Back` label): the concrete state `B₁`, in which the call wrote only what
a call of the AC can write of the concrete state `B` it started with, is `B` again from the copy
`C`, and the call returns as one rejected. -/
theorem callEnd_back {l : String} {g0 : Reg64s} {ra : Int64} {K br bc : Nat}
    {B₁ C₀ : List UInt8}
    (hE : ∀ k d, (callEnd l)[k]? = some d → P[e + k]? = some d)
    (hLeave : P.findIdx? (·.isLabel (l ++ "Leave")) = some (e + 15))
    (hAR : HasAt P acRestore br) (hCP : HasAt P quadwordCopy bc)
    (h : Setup p q w (Eq (C.At c) ⋆ (Eq (U.At u) ⋆ R)) g m B₁ T S (K + 2))
    (hS : 8 * (K + 2) ≤ S.length) (hC : C.length = 1736)
    (hq : q = w + BitVec.ofNat 64 (8 * (K + 2))) (hc : c = q + BitVec.ofNat 64 9464)
    (hu : u = q + BitVec.ofNat 64 11200) (hB : B.length = 6310912) (hsv : AcSaved B C₀ C 0)
    (hW : ∀ x, ¬ AcWritten x → qwordAt B₁ x = qwordAt B x)
    (hU : SavedOnStack U g0) (hra : qwordAt U 6 = ra.toBitVec)
    (hg : Keeps (savedRegs ++ .rsp :: .rsi :: lockRegs) g0 g)
    (done : ∀ g' f' m' (S' : List UInt8), Keeps (.rsp :: .rsi :: lockRegs) g0 g' →
      g'.get64 .rax = 0#64 → g'.get64 .rdx = 0#64 →
      g'.get64 .rsp = u + BitVec.ofNat 64 (8 * 7) →
      (m' =⋆ Eq (B.At p) ⋆ (Eq (T.At q) ⋆ (Eq (S'.At w) ⋆ (Eq (C.At c) ⋆ (Eq (U.At u) ⋆ R))))) →
      S'.length = S.length → Runs ⟨stateOf s g' f' m', ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf (e + 23)⟩ := by
  have hmC := h.mem
  rw [copy_second] at hmC
  refine label_step (hE 23 _ rfl) (lea_step (hE 24 _ rfl) (v := c) (by rw [h.rsi, hc]; rfl) ?_)
  refine call_acRestore (hE 25 _ rfl) hAR hCP (k := K) (c := 0) hmC h.stateLength
    (by rw [hC]; decide) h.stackLength ((get64_set64_ne _ _ (by decide)).trans h.rdi)
    ((get64_set64_self _ _ _).trans (BitVec.add_zero c).symm) (by rw [hC])
    ((get64_set64_ne _ _ (by decide)).trans h.rsp) hS fun g2 f2 m2 B₂ S2 hk2 hm2 hS2 hrs => ?_
  have hB₂ : B₂ = B := AcRestored.undo hsv (fun _ _ _ => rfl) (h.stateLength.trans hB.symm) hW
    hrs hB
  subst hB₂
  rw [copy_second] at hm2
  have hsp2 : g2.get64 .rsp = q :=
    (hk2 .rsp (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans (h.rsp.trans hq.symm))
  refine add_const_step (hE 26 _ rfl) (w := u + BitVec.ofNat 64 (8 * 0)) (by
    rw [hsp2, hu, show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]; rfl)
    fun f3 => ?_
  exact callEnd_refuse hE hLeave hm2 hU hra (get64_set64_self _ _ _)
    (((hg.set (r := .r11) (by decide) _).trans (hk2.mono (by decide))).set (by decide) _)
    fun g' f' hg' hax hdx hsp' => done g' f' m2 S2 hg' hax hdx hsp' hm2 hS2.1

/-- **The end of a call that can vote** (the `End` label), with what the voting transition gave in
`rax` and in `rdx`, the locks `L` in the lock table, and the concrete state `B₁`, in which the call
wrote only what a call of the AC can write of the concrete state `B` it started with. When `rax` is
0 or the locks do not fit, the concrete state is `B` again and the call returns 0 in both
registers. Else the locks are stored, and the call returns `rax`, with `rdx` after 2 and 0 there
after another quadword. -/
theorem callEnd_exec {l : String} {g0 : Reg64s} {ra : Int64} {K bl br bc : Nat}
    {B₁ C₀ : List UInt8} {L : List AC.Lock} {x d : BitVec 64}
    (hE : ∀ k d, (callEnd l)[k]? = some d → P[e + k]? = some d)
    (hOut : P.findIdx? (·.isLabel (l ++ "Out")) = some (e + 13))
    (hLeave : P.findIdx? (·.isLabel (l ++ "Leave")) = some (e + 15))
    (hBack : P.findIdx? (·.isLabel (l ++ "Back")) = some (e + 23))
    (hLS : HasAt P lockStore bl) (hAR : HasAt P acRestore br) (hCP : HasAt P quadwordCopy bc)
    (h : Setup p q w (Eq (C.At c) ⋆ (Eq (U.At u) ⋆ R)) g m B₁ T S (K + 2))
    (hS : 8 * (K + 2) ≤ S.length) (hC : C.length = 1736)
    (hq : q = w + BitVec.ofNat 64 (8 * (K + 2))) (hc : c = q + BitVec.ofNat 64 9464)
    (hu : u = q + BitVec.ofNat 64 11200) (hB : B.length = 6310912) (hsv : AcSaved B C₀ C 0)
    (hW : ∀ x, ¬ AcWritten x → qwordAt B₁ x = qwordAt B x)
    (hLT : LockTable T L) (hLl : L.length ≤ 18)
    (hU : SavedOnStack U g0) (hra : qwordAt U 6 = ra.toBitVec)
    (hg : Keeps (savedRegs ++ .rsp :: .rsi :: lockRegs) g0 g)
    (hax : g.get64 .rax = x) (hdx : g.get64 .rdx = d)
    (done : ∀ g' f' m' (B' T' S' : List UInt8), Keeps (.rsp :: .rsi :: lockRegs) g0 g' →
      g'.get64 .rsp = u + BitVec.ofNat 64 (8 * 7) →
      (m' =⋆ Eq (B'.At p) ⋆ (Eq (T'.At q) ⋆ (Eq (S'.At w) ⋆ (Eq (C.At c) ⋆
        (Eq (U.At u) ⋆ R))))) →
      T'.length = T.length → S'.length = S.length →
      ((g'.get64 .rax = 0#64 ∧ g'.get64 .rdx = 0#64 ∧ B' = B ∧
          (x = 0#64 ∨ 16 < L.dedup.length)) ∨
        (x ≠ 0#64 ∧ L.dedup.length ≤ 16 ∧ LocksStored B₁ B' L.dedup ∧ g'.get64 .rax = x ∧
          g'.get64 .rdx = if x = 2#64 then d else 0#64)) →
      Runs ⟨stateOf s g' f' m', ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf e⟩ := by
  refine label_step (hE 0 _ rfl) (test_step (hE 1 _ rfl) hax fun f1 hz =>
    jz_step _ (hE 2 _ rfl) hBack hz (fun h0 => ?_) fun h0 => ?_)
  · exact callEnd_back hE hLeave hAR hCP h hS hC hq hc hu hB hsv hW hU hra hg
      fun g' f' m' S' hg' hax' hdx' hsp' hm' hS' =>
        done g' f' m' B T S' hg' hsp' hm' rfl hS' (.inl ⟨hax', hdx', rfl, .inl h0⟩)
  refine mov_step (hE 3 _ rfl) (reads_reg hax) (mov_step (hE 4 _ rfl)
    (reads_reg ((get64_set64_ne _ _ (by decide)).trans hdx)) ?_)
  refine regs_named fun g1 e1 => ?_
  have hk1 : Keeps [.r12, .r13] g g1 := by rw [e1]; keeps_set
  have h121 : g1.get64 .r12 = x := by rw [e1]; reg_read
  have h131 : g1.get64 .r13 = d := by rw [e1]; reg_read
  clear e1
  have hg1 : Keeps (savedRegs ++ .rsp :: .rsi :: lockRegs) g0 g1 :=
    hg.trans (hk1.mono (by decide))
  refine call_lockStore (hE 5 _ rfl) hLS (k := K + 1) (h.keeps hk1 (by decide)) hLT hLl hS
    fun g2 f2 m2 T2 B₂ S2 hk2 h2 hS2 hLT2 hT2 _ hres => ?_
  have hg2 : Keeps (savedRegs ++ .rsp :: .rsi :: lockRegs) g0 g2 :=
    hg1.trans (hk2.mono (by decide))
  have hS2l : 8 * (K + 2) ≤ S2.length := by rw [hS2.1]; exact hS
  rcases hres with ⟨hfit, hax2, hst⟩ | ⟨hover, hax2, rfl⟩
  rotate_left
  · -- The locks do not fit.
    refine test_step (hE 6 _ rfl) hax2 fun f3 hz3 => jz_step _ (hE 7 _ rfl) hBack hz3
      (fun _ => ?_) fun hne => absurd rfl hne
    exact callEnd_back hE hLeave hAR hCP h2 hS2l hC hq hc hu hB hsv hW hU hra hg2
      fun g' f' m' S' hg' hax' hdx' hsp' hm' hS' =>
        done g' f' m' B T2 S' hg' hsp' hm' hT2 (hS'.trans hS2.1)
          (.inl ⟨hax', hdx', rfl, .inr hover⟩)
  -- The locks are stored.
  have h122 : g2.get64 .r12 = x := (hk2 .r12 (by decide)).trans h121
  have h132 : g2.get64 .r13 = d := (hk2 .r13 (by decide)).trans h131
  have hmU := h2.mem
  rw [saved_front] at hmU
  -- From the `Out` label on.
  have out_ : ∀ g3 f3, Keeps [.rax, .rdx] g2 g3 → g3.get64 .rax = x →
      (g3.get64 .rdx = if x = 2#64 then d else 0#64) →
      Runs ⟨stateOf s g3 f3 m2, (exe).addrOf (e + 14)⟩ := by
    intro g3 f3 hk3 hax3 hdx3
    have hsp3 : g3.get64 .rsp = q := (hk3 .rsp (by decide)).trans (h2.rsp.trans hq.symm)
    refine add_const_step (hE 14 _ rfl) (w := u + BitVec.ofNat 64 (8 * 0)) (by
      rw [hsp3, hu, show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]; rfl)
      fun f4 => label_step (hE 15 _ rfl) ?_
    refine pop_saved (hE 16 _ rfl) (hE 17 _ rfl) (hE 18 _ rfl) (hE 19 _ rfl) (hE 20 _ rfl)
      (hE 21 _ rfl) (hE 22 _ rfl) hmU hU hra (get64_set64_self _ _ _)
      ((hg2.trans (hk3.mono (by decide))).set (by decide) _) fun g' hg' hsame hsp' => ?_
    refine done g' f4 m2 B₂ T2 S2 hg' hsp' h2.mem hT2 hS2.1 (.inr ⟨h0, hfit, hst, ?_, ?_⟩)
    · exact (hsame .rax (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hax3)
    · exact (hsame .rdx (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hdx3)
  refine test_step (hE 6 _ rfl) hax2 fun f3 hz3 => jz_step _ (hE 7 _ rfl) hBack hz3
    (fun h1 => absurd h1 (by decide)) fun _ => ?_
  refine mov_step (hE 8 _ rfl) (reads_reg h122) (clear_step (hE 9 _ rfl) fun f4 =>
    compare_step (hE 10 _ rfl) (reads_reg (v := x) ((get64_set64_ne _ _ (by decide)).trans
      (get64_set64_self _ _ _))) (reads_const (v := 2#64) rfl) fun f5 hz5 _ =>
    jnz_step _ (hE 11 _ rfl) hOut hz5 (fun hne => label_step (hE 13 _ rfl) ?_) fun he => ?_)
  · exact out_ _ f5 (by keeps_set)
      ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
      ((get64_set64_self _ _ _).trans (ite_eq_right hne).symm)
  · refine mov_step (hE 12 _ rfl) (reads_reg (v := d) ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans h132))) (label_step (hE 13 _ rfl) ?_)
    exact out_ _ f5 (by keeps_set)
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
        (get64_set64_self _ _ _)))
      ((get64_set64_self _ _ _).trans (ite_eq_left he).symm)

end

end GoldilocksAsm
