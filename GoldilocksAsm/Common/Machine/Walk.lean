module

public import GoldilocksAsm.Common.Program
public import GoldilocksAsm.Common.Machine.Qwords
public import GoldilocksAsm.Common.ConcreteState.Tree
import GoldilocksAsm.Common.Machine.StatusFlags
public import Kraken.X64.ProcSpec
import Kraken.Tactics
import Kraken.X64.Sep

/-! # The walk up the tree

Several procedures decide whether a block is an ancestor of another one with the same twelve
directives (`walkCode`), each with labels of its own: they go over the blocks of a concrete state
from a block to the oldest. `walk_exec` runs them once, in kraken's x86-64 semantics (`step1`), in
any program that has them at any place, and says that the walk decides `anc` on the tree of the
blocks it goes over (`treeTo`, `Common/ConcreteState/Tree.lean`). Nothing in this file defines how
an instruction executes. -/

namespace GoldilocksAsm

open Kraken (WellFormedLayout Labels)
open Std.ExtHashMap

-- `kstep` unfolds kraken's interpreter by definitional reduction, which nests deeply.
set_option maxRecDepth 100000
-- The same list of rewriting rules is used for every memory access, whichever of them apply.
set_option linter.unusedSimpArgs false

/-- The walk up the tree, with its labels: `again` starts the look at one block, `next` goes on to
the block before, `found` is where the walk goes when it finds the ancestor, and `missed` where it
goes at a block with no parent. `r8` points past the block to look at, `rcx` counts the blocks left,
`r9` holds the root of the ancestor and `r10` the root the walk looks for. When no block is left the
walk goes on after its last instruction. -/
@[expose] public def walkCode (again next found missed : String) : List Directive :=
  [ .label again
  , ins (.sub (.reg .r8) (.imm (.int64 393336)))
  , ins (.cmp (.mem (at_ .r8 0)) (.reg .r10))
  , ins (.jcc .nz next)
  , ins (.cmp (.reg .r10) (.reg .r9))
  , ins (.jcc .z found)
  , ins (.cmp (.mem (at_ .r8 8)) (.imm (.int64 0)))
  , ins (.jcc .z missed)
  , ins (.mov (.reg .r10) (.mem (at_ .r8 16)))
  , .label next
  , ins (.dec (.reg .rcx))
  , ins (.jcc .nz again) ]

/-- The address of the block at index `i` of the concrete state at `p`. -/
@[expose] public def blockAddr (p : BitVec 64) (i : Nat) : BitVec 64 :=
  p + BitVec.ofNat 64 (8 * blockAt i)

public theorem blockAddr_succ (p : BitVec 64) (i : Nat) :
    blockAddr p i + 393336#64 = blockAddr p (i + 1) := by
  unfold blockAddr
  rw [show (393336#64 : BitVec 64) = BitVec.ofNat 64 (8 * 49167) from rfl, add_qwords,
    show blockAt i + 49167 = blockAt (i + 1) by rw [blockAt_eq, blockAt_eq]; omega]

/-- What a walk changes, from the state `s` to the state `st`: `rcx`, `r8`, `r10` and the x86-64
flags, and nothing else. -/
@[expose] public def Walked (s st : MachineData) : Prop :=
  ∃ (c r8 r10 : UInt64) (f : StatusFlags),
    st = { s with regs := { s.regs with rcx := c, r8 := r8, r10 := r10 }, status := f }

private theorem Walked.trans {a b c : MachineData} (h1 : Walked a b) (h2 : Walked b c) :
    Walked a c := by
  obtain ⟨_, _, _, _, rfl⟩ := h1
  obtain ⟨_, _, _, _, rfl⟩ := h2
  exact ⟨_, _, _, _, rfl⟩

section
variable {P : Program} [WellFormedLayout P] {again next found missed : String} {i : Nat}

local notation "exe" => Kraken.Program.toExecutable P
local notation "labelAt" => @Labels.label! (Kraken.Executable.labels exe)

/-- One block of the walk, at the index `j`: its root is compared with the root in `r10`. -/
private theorem walk_look
    (hP : ∀ k, k < 12 → P[i + k]? = (walkCode again next found missed)[k]?)
    (s : MachineData) (X : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (j : Nat) (hX : 8 * (blockAt j + 2) + 8 ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (h8 : s.regs.r8.toBitVec = blockAddr p (j + 1)) (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 exe)
      (fun st => Walked s st.data ∧ st.data.regs.rcx = s.regs.rcx ∧
        st.data.regs.r8.toBitVec = blockAddr p j ∧
        ((st.pc = labelAt found ∧ qwordAt X (blockAt j) = s.regs.r10.toBitVec ∧
            s.regs.r10.toBitVec = s.regs.r9.toBitVec) ∨
         (st.pc = labelAt missed ∧ qwordAt X (blockAt j) = s.regs.r10.toBitVec ∧
            s.regs.r10.toBitVec ≠ s.regs.r9.toBitVec ∧ qwordAt X (blockAt j + 1) = 0#64) ∨
         ((st.pc = labelAt next ∨ st.pc = (exe).addrOf (i + 9)) ∧
            ((qwordAt X (blockAt j) ≠ s.regs.r10.toBitVec ∧ st.data.regs.r10 = s.regs.r10) ∨
             (qwordAt X (blockAt j) = s.regs.r10.toBitVec ∧
              s.regs.r10.toBitVec ≠ s.regs.r9.toBitVec ∧ qwordAt X (blockAt j + 1) ≠ 0#64 ∧
              st.data.regs.r10.toBitVec = qwordAt X (blockAt j + 2))))))
      ⟨s, (exe).addrOf i⟩ := by
  have hadd1 : blockAddr p j + 8#64 = p + BitVec.ofNat 64 (8 * (blockAt j + 1)) :=
    add_qwords p (blockAt j) 1
  have hadd2 : blockAddr p j + 16#64 = p + BitVec.ofNat 64 (8 * (blockAt j + 2)) :=
    add_qwords p (blockAt j) 2
  refine step_at (hP 0 (by decide)) ?_
  simp only [Directive.interp, Effects.All]
  refine step_at (hP 1 (by decide)) ?_
  sym =>
  kstep 0
  tactic =>
  rename_i d f0
  have hd : d = blockAddr p j := by
    simp only [d, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [h8, ← blockAddr_succ]
    exact BitVec.add_sub_cancel _ _
  clear_value d f0
  refine step_at (hP 2 (by decide)) ?_
  sym =>
  kstep 0
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
      BitVec.ofInt_ofNat, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
    rw [hd]
    exact qword_sep (blockAt j) hm (by omega) hXl
  case h_len => exact length_qword (blockAt j) (by omega)
  kstep 0
  tactic =>
  refine step_at (hP 3 (by decide)) ?_
  sym =>
  kstep 0
  tactic =>
  rename_i v0 f1
  have hv0 : (v0 == BitVec.zero 64) = decide (qwordAt X (blockAt j) = s.regs.r10.toBitVec) := by
    rw [← sub_beq_zero]; rfl
  by_cases e0 : qwordAt X (blockAt j) = s.regs.r10.toBitVec
  · have hz : (!v0 == BitVec.zero 64) = false := by rw [hv0, decide_eq_true e0]; rfl
    simp only [hz, Bool.false_eq_true, ↓reduceIte, Effects.All]
    clear hv0 hz
    clear_value v0 f1
    refine step_at (hP 4 (by decide)) ?_
    sym =>
    kstep 0
    tactic =>
    refine step_at (hP 5 (by decide)) ?_
    sym =>
    kstep 0
    tactic =>
    rename_i v1 f2
    have hv1 : (v1 == BitVec.zero 64) = decide (s.regs.r10.toBitVec = s.regs.r9.toBitVec) := by
      rw [← sub_beq_zero]
      simp only [v1, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    by_cases e1 : s.regs.r10.toBitVec = s.regs.r9.toBitVec
    · have hz : (v1 == BitVec.zero 64) = true := by rw [hv1]; exact decide_eq_true e1
      simp only [hz, ↓reduceIte, Effects.All]
      exact Eventually.done _ ⟨⟨_, _, _, _, rfl⟩, rfl, hd, .inl ⟨rfl, e0, e1⟩⟩
    · have hz : (v1 == BitVec.zero 64) = false := by rw [hv1]; exact decide_eq_false e1
      simp only [hz, Bool.false_eq_true, ↓reduceIte, Effects.All]
      clear hv1 hz
      clear_value v1 f2
      refine step_at (hP 6 (by decide)) ?_
      sym =>
      kstep 0
      case h_mem => tactic =>
        simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
          BitVec.ofInt_ofNat, Nat.shiftRight_zero, BitVec.ofNat_toNat,
          show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl, BitVec.add_zero]
        rw [hd, hadd1]
        exact qword_sep (blockAt j + 1) hm (by omega) hXl
      case h_len => exact length_qword (blockAt j + 1) (by omega)
      kstep 0
      tactic =>
      refine step_at (hP 7 (by decide)) ?_
      sym =>
      kstep 0
      tactic =>
      rename_i v2 f3
      have hv2 : (v2 == BitVec.zero 64) = decide (qwordAt X (blockAt j + 1) = 0#64) := by
        rw [← sub_beq_zero]; rfl
      by_cases z : qwordAt X (blockAt j + 1) = 0#64
      · have hz : (v2 == BitVec.zero 64) = true := by rw [hv2]; exact decide_eq_true z
        simp only [hz, ↓reduceIte, Effects.All]
        exact Eventually.done _ ⟨⟨_, _, _, _, rfl⟩, rfl, hd, .inr (.inl ⟨rfl, e0, e1, z⟩)⟩
      · have hz : (v2 == BitVec.zero 64) = false := by rw [hv2]; exact decide_eq_false z
        simp only [hz, Bool.false_eq_true, ↓reduceIte, Effects.All]
        clear hv2 hz
        clear_value v2 f3
        refine step_at (hP 8 (by decide)) ?_
        sym =>
        kstep 0
        case h_mem => tactic =>
          simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
            BitVec.ofInt_ofNat, Nat.shiftRight_zero, BitVec.ofNat_toNat,
            show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl, BitVec.add_zero]
          rw [hd, hadd2]
          exact qword_sep (blockAt j + 2) hm (by omega) hXl
        case h_len => exact length_qword (blockAt j + 2) (by omega)
        kstep 0
        tactic =>
        exact Eventually.done _ ⟨⟨_, _, _, _, rfl⟩, rfl, hd,
          .inr (.inr ⟨.inr rfl, .inr ⟨e0, e1, z, rfl⟩⟩)⟩
  · have hz : (!v0 == BitVec.zero 64) = true := by rw [hv0, decide_eq_false e0]; rfl
    simp only [hz, ↓reduceIte, Effects.All]
    exact Eventually.done _
      ⟨⟨_, _, _, _, rfl⟩, rfl, hd, .inr (.inr ⟨.inl rfl, .inl ⟨e0, rfl⟩⟩)⟩

/-- The end of one block of the walk: one block fewer is left. -/
private theorem walk_next
    (hP : ∀ k, k < 12 → P[i + k]? = (walkCode again next found missed)[k]?)
    (s : MachineData) :
    Eventually (step1 exe)
      (fun st => Walked s st.data ∧ st.data.regs.r10 = s.regs.r10 ∧
        st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.rcx.toBitVec = s.regs.rcx.toBitVec - 1#64 ∧
        st.pc = (if s.regs.rcx.toBitVec - 1#64 = 0#64 then (exe).addrOf (i + 12)
          else labelAt again))
      ⟨s, (exe).addrOf (i + 9)⟩ := by
  refine step_at (hP 9 (by decide)) ?_
  simp only [Directive.interp, Effects.All]
  refine step_at (hP 10 (by decide)) ?_
  sym =>
  kstep 0
  tactic =>
  refine step_at (hP 11 (by decide)) ?_
  sym =>
  kstep 0
  tactic =>
  rename_i a f
  have ha : a = s.regs.rcx.toBitVec - 1#64 := by
    simp only [a, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  by_cases h0 : s.regs.rcx.toBitVec - 1#64 = 0#64
  · have hz : (!a == BitVec.zero 64) = false := by rw [ha, h0]; rfl
    simp only [hz, Bool.false_eq_true, ↓reduceIte, Effects.All]
    exact Eventually.done _ ⟨⟨_, _, _, _, rfl⟩, rfl, rfl, ha, (ite_eq_left h0).symm⟩
  · have hz : (!a == BitVec.zero 64) = true := by rw [ha]; simpa using h0
    simp only [hz, ↓reduceIte, Effects.All]
    exact Eventually.done _ ⟨⟨_, _, _, _, rfl⟩, rfl, rfl, ha, (ite_eq_right h0).symm⟩

/-- **The walk up the tree**, over the first `c` blocks of the concrete state `X` at `p`. When the
program has the walk from index `i` on (`walkCode`), every execution from there in kraken's
semantics reaches `found` if the root in `r9` is that of an ancestor of the block whose root is in
`r10` (`anc`, on the tree of these blocks), and otherwise `missed` or the directive after the walk.
Only `rcx`, `r8`, `r10` and the x86-64 flags change (`Walked`). -/
public theorem walk_exec
    (hP : ∀ k, k < 12 → P[i + k]? = (walkCode again next found missed)[k]?)
    (hagain : labelAt again = (exe).addrOf i) (hnext : labelAt next = (exe).addrOf (i + 9))
    (s : MachineData) (X : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (c : Nat) (hc1 : 1 ≤ c) (hX : 8 * blockAt c ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (hcx : s.regs.rcx.toBitVec.toNat = c) (h8 : s.regs.r8.toBitVec = blockAddr p c)
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 exe)
      (fun st => Walked s st.data ∧
        ((st.pc = labelAt found ∧
            anc (treeTo X c) s.regs.r9.toBitVec.toNat s.regs.r10.toBitVec.toNat = true) ∨
         ((st.pc = labelAt missed ∨ st.pc = (exe).addrOf (i + 12)) ∧
            anc (treeTo X c) s.regs.r9.toBitVec.toNat s.regs.r10.toBitVec.toNat = false)))
      ⟨s, (exe).addrOf i⟩ := by
  refine tailrec_loop
    (onLoop := fun (j : Nat) st => st.pc = (exe).addrOf i ∧ Walked s st.data ∧
      st.data.regs.rcx.toBitVec.toNat = j ∧ 1 ≤ j ∧ j ≤ c ∧
      st.data.regs.r8.toBitVec = blockAddr p j ∧
      anc (treeTo X j) s.regs.r9.toBitVec.toNat st.data.regs.r10.toBitVec.toNat =
        anc (treeTo X c) s.regs.r9.toBitVec.toNat s.regs.r10.toBitVec.toNat)
    (onExit := fun _ st => Walked s st.data ∧
        ((st.pc = labelAt found ∧
            anc (treeTo X c) s.regs.r9.toBitVec.toNat s.regs.r10.toBitVec.toNat = true) ∨
         ((st.pc = labelAt missed ∨ st.pc = (exe).addrOf (i + 12)) ∧
            anc (treeTo X c) s.regs.r9.toBitVec.toNat s.regs.r10.toBitVec.toNat = false)))
    (· < ·) Nat.lt_wfRel.wf c ?_ ?_ (fun _ h => h)
  · exact ⟨rfl, ⟨_, _, _, _, rfl⟩, hcx, hc1, Nat.le_refl c, h8, rfl⟩
  · rintro j ⟨st, pc⟩ ⟨hpc, hk, hcx', hj1, hjc, h8', hA⟩
    dsimp only at hpc hk hcx' h8' hA
    subst hpc
    have h9 : st.regs.r9 = s.regs.r9 := by obtain ⟨_, _, _, _, rfl⟩ := hk; rfl
    have hd : st.dmem = s.dmem := by obtain ⟨_, _, _, _, rfl⟩ := hk; rfl
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    have hatm := blockAt_eq m
    have hatc := blockAt_eq c
    rw [anc_treeTo_succ] at hA
    refine eventually_trans _ _ _ _
      (walk_look hP st X p R m (by omega) hXl h8' (by rw [hd]; exact hm)) ?_
    rintro ⟨st1, pc1⟩ ⟨hk1, hcx1, h81,
      (⟨hpc1, e0, e1⟩ | ⟨hpc1, e0, e1, z⟩ | ⟨hpc1, hcase⟩)⟩
    · rw [h9] at e1
      rw [ite_eq_left e0, ite_eq_left e1] at hA
      exact .done _ (.break ⟨hk.trans hk1, .inl ⟨hpc1, hA.symm⟩⟩)
    · rw [h9] at e1
      rw [ite_eq_left e0, ite_eq_right e1, ite_eq_left z] at hA
      exact .done _ (.break ⟨hk.trans hk1, .inr ⟨.inl hpc1, hA.symm⟩⟩)
    · dsimp only at hk1 hcx1 h81 hpc1 hcase
      rw [hnext, or_self] at hpc1
      subst hpc1
      have hA1 : anc (treeTo X m) s.regs.r9.toBitVec.toNat st1.regs.r10.toBitVec.toNat =
          anc (treeTo X c) s.regs.r9.toBitVec.toNat s.regs.r10.toBitVec.toNat := by
        rcases hcase with ⟨e0, h10⟩ | ⟨e0, e1, z, h10⟩
        · rw [ite_eq_right e0] at hA
          rw [h10]; exact hA
        · rw [h9] at e1
          rw [ite_eq_left e0, ite_eq_right e1, ite_eq_right z] at hA
          rw [h10]; exact hA
      refine eventually_weaken _ _ _ _ ?_ (walk_next hP st1)
      rintro ⟨st2, pc2⟩ ⟨hk2, h102, h82, hcx2, hpc2⟩
      dsimp only at hk2 h102 h82 hcx2 hpc2
      have hlt := st.regs.rcx.toBitVec.isLt
      rw [hcx'] at hlt
      have hcx3 : st2.regs.rcx.toBitVec.toNat = m := by
        rw [hcx2, hcx1, BitVec.toNat_sub, hcx']
        simp only [show (1#64).toNat = 1 from rfl]
        omega
      by_cases hz : m = 0
      · have h0 : st1.regs.rcx.toBitVec - 1#64 = 0#64 := by
          apply BitVec.eq_of_toNat_eq
          rw [← hcx2, hcx3, hz]; rfl
        rw [ite_eq_left h0] at hpc2
        subst hz
        exact .break ⟨(hk.trans hk1).trans hk2, .inr ⟨.inr hpc2, hA1.symm.trans rfl⟩⟩
      · have h0 : ¬ st1.regs.rcx.toBitVec - 1#64 = 0#64 := by
          intro h
          have := congrArg BitVec.toNat h
          rw [← hcx2, hcx3] at this
          simp at this; omega
        rw [ite_eq_right h0, hagain] at hpc2
        refine .loop m ⟨hpc2, (hk.trans hk1).trans hk2,
          hcx3, by omega, by omega, by rw [h82]; exact h81, by rw [h102]; exact hA1⟩
          (by omega) (fun _ h => h)

end
end GoldilocksAsm
