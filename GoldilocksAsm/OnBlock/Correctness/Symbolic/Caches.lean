module

public import GoldilocksAsm.OnBlock.Correctness.Symbolic.Events
import GoldilocksAsm.Common.Machine.StatusFlags
import Kraken.Tactics
import Kraken.X64.Sep

/-! # The execution of the update of `hmax`, `J` and `hj` of the concrete state

This file runs the fifth part of the block procedure that writes, in the program
`onBlockProg n δt` (`OnBlock/Program.lean`), in kraken's x86-64 semantics (`step1`). Nothing in it
defines how an instruction executes.

`onBlock_takes` runs the program from the label `.LblockEvents`, with the pointer to the concrete
state in `rdi` and the pointer to the item of the new block in `rdx`, and says that the execution
reaches the label `.LblockTaken` with `hmax`, `J` and `hj` of the concrete state changed as
`justState` (`OnBlock/Correctness/Model/Caches.lean`) says. `hmax` is raised to the height of the
new chain state. The `J` and `hj` of the new chain state become those of the concrete state when
they are greater in the lexicographic order and `F` is the block with that root `J` or one of its
ancestors, in the tree of the blocks of the concrete state and the new block. It leaves the stack
pointer, the callee-saved registers, the two pointers (`Saved`) and `rdx` as they were, and of the
memory it changes the concrete state only.

The proofs follow the program: the write of `hmax` (`max_put`), the comparison in the
lexicographic order (`lex_test`), the instructions before the walk (`up_head`), one block of the
walk (`up_look` and `up_next`), kraken's loop rule `tailrec_loop` around them (`up_loop`), and the
writes of `J` and `hj` (`take_put`). `takes` puts them together. -/

namespace GoldilocksAsm

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

-- `kstep` unfolds kraken's interpreter by definitional reduction, which nests deeply.
set_option maxRecDepth 100000
-- The same list of rewriting rules is used for every memory access, whichever of them apply.
set_option linter.unusedSimpArgs false

/-- The rewriting rules that bring the address of a memory operand to the form
`register + displacement`. -/
local macro "addrs" : tactic => `(tactic|
  simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
    Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.add_zero,
    show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 40) = BitVec.ofNat 64 (8 * 5) from rfl,
    show BitVec.ofInt 64 (Int64.toInt 64) = BitVec.ofNat 64 (8 * 8) from rfl,
    show BitVec.ofInt 64 (Int64.toInt 72) = BitVec.ofNat 64 (8 * 9) from rfl,
    show BitVec.ofInt 64 (Int64.toInt 776) = BitVec.ofNat 64 (8 * 97) from rfl,
    show BitVec.ofInt 64 (Int64.toInt 784) = BitVec.ofNat 64 (8 * 98) from rfl,
    show BitVec.ofInt 64 (Int64.toInt 792) = BitVec.ofNat 64 (8 * 99) from rfl,
    show BitVec.ofInt 64 (Int64.toInt 800) = BitVec.ofNat 64 (8 * 100) from rfl,
    show BitVec.ofInt 64 (Int64.toInt 808) = BitVec.ofNat 64 (8 * 101) from rfl])

section
variable (n : Nat) {δt : Nat} [WellFormedLayout (onBlockProg n δt)]

set_option maxHeartbeats 1600000 in
/-- The update of `hmax`: it becomes the height `h` of the chain state of the item at the quadword
`I` of `X` when it is below that. -/
private theorem max_put (s : MachineData) (X : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (I : Nat) (hI : 102 ≤ I) (hX : 8 * (I + 12) ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (hdi : s.regs.rdi.toBitVec = p) (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * I))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Saved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧
        (st.data.dmem =⋆ Eq ((raiseMax X I).At p) ⋆ R) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 330)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 325⟩ := by
  have hmX : Holds s.dmem X p R (I + 12) := ⟨hm, hX, hXl⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdx, add_qwords p I 5]
    exact Holds.qword hmX (I + 5) (by omega)
  case h_len => exact Holds.len hmX (I + 5) (by omega)
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdi]
    exact Holds.qword hmX 101 (by omega)
  case h_len => exact Holds.len hmX 101 (by omega)
  kstep 1
  tactic =>
  rename_i v st0
  refine ite_elim (Effects.All _) _ _ _ (fun hc => ?_) (fun hc => ?_)
  · simp only [v, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, cf_sub,
      Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Nat.not_lt] at hc
    have hc' : ¬ (qwordAt X 101).toNat < (qwordAt X (I + 5)).toNat := Nat.not_lt.2 hc
    rw [raiseMax, ite_eq_right hc']
    exact Eventually.done _ ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, hm, rfl⟩
  · simp only [v, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, cf_sub,
      Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Nat.not_lt, Nat.not_le] at hc
    have hc' : (qwordAt X 101).toNat < (qwordAt X (I + 5)).toNat := hc
    rw [raiseMax, ite_eq_left hc']
    clear_value v st0
    sym =>
    kstep 1
    case h_mem => tactic =>
      addrs
      rw [hdi]
      exact Holds.qword hmX 101 (by omega)
    case h_len => exact Holds.len hmX 101 (by omega)
    tactic =>
    sym =>
    kstep 0
    tactic =>
    refine Eventually.done _ ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, ?_, rfl⟩
    have hs := (Holds.store hmX 101 (qwordAt X (I + 5)) (by omega)).1
    addrs
    rw [hdi]
    exact hs

set_option maxHeartbeats 1600000 in
/-- The comparison in the lexicographic order: `hj` and `J` of the concrete state `X` against those
of the chain state of the item at the quadword `I`. -/
private theorem lex_test (s : MachineData) (X : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (I : Nat) (hI : 102 ≤ I) (hX : 8 * (I + 12) ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (hdi : s.regs.rdi.toBitVec = p) (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * I))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Unwritten s st.data ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 338 ∧
            ((qwordAt X 100).toNat < (qwordAt X (I + 9)).toNat ∨
              (qwordAt X 100 = qwordAt X (I + 9) ∧
                (qwordAt X 99).toNat < (qwordAt X (I + 8)).toNat))) ∨
          (st.pc = (onBlockProg n δt).toExecutable.addrOf 362 ∧
            ¬ ((qwordAt X 100).toNat < (qwordAt X (I + 9)).toNat ∨
              (qwordAt X 100 = qwordAt X (I + 9) ∧
                (qwordAt X 99).toNat < (qwordAt X (I + 8)).toNat)))))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 330⟩ := by
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdx, add_qwords p I 9]
    exact qword_sep (I + 9) hm (by omega) hXl
  case h_len => exact length_qword (I + 9) (by omega)
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdi]
    exact qword_sep 100 hm (by omega) hXl
  case h_len => exact length_qword 100 (by omega)
  kstep 1
  tactic =>
  rename_i v st0
  refine ite_elim (Effects.All _) _ _ _ (fun hc => ?_) (fun hc => ?_)
  · simp only [v, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, cf_sub,
      decide_eq_true_eq] at hc
    have hc' : (qwordAt X 100).toNat < (qwordAt X (I + 9)).toNat := hc
    exact Eventually.done _ ⟨⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl⟩,
      .inl ⟨rfl, .inl hc'⟩⟩
  · simp only [v, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, cf_sub,
      decide_eq_true_eq, Nat.not_lt] at hc
    have hc' : (qwordAt X (I + 9)).toNat ≤ (qwordAt X 100).toNat := hc
    have hv : (v == BitVec.zero 64) = decide (qwordAt X 100 = qwordAt X (I + 9)) := by
      rw [← sub_beq_zero]; rfl
    by_cases e : qwordAt X 100 = qwordAt X (I + 9)
    · have hz : (!v == BitVec.zero 64) = false := by rw [hv, decide_eq_true e]; rfl
      sym =>
      kstep 1
      tactic =>
      simp only [hz, Bool.false_eq_true, ↓reduceIte]
      clear hv hz
      clear_value v st0
      sym =>
      kstep 1
      case h_mem => tactic =>
        addrs
        rw [hdx, add_qwords p I 8]
        exact qword_sep (I + 8) hm (by omega) hXl
      case h_len => exact length_qword (I + 8) (by omega)
      kstep 1
      case h_mem => tactic =>
        addrs
        rw [hdi]
        exact qword_sep 99 hm (by omega) hXl
      case h_len => exact length_qword 99 (by omega)
      kstep 1
      tactic =>
      rename_i v1 st1
      refine ite_elim (Effects.All _) _ _ _ (fun hd => ?_) (fun hd => ?_)
      · simp only [v1, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, cf_sub,
          Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Nat.not_lt] at hd
        have hd' : (qwordAt X (I + 8)).toNat ≤ (qwordAt X 99).toNat := hd
        exact Eventually.done _ ⟨⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl⟩,
          .inr ⟨rfl, fun h => by
            rcases h with h | ⟨_, h⟩
            · omega
            · omega⟩⟩
      · simp only [v1, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, cf_sub,
          Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Nat.not_lt,
          Nat.not_le] at hd
        have hd' : (qwordAt X 99).toNat < (qwordAt X (I + 8)).toNat := hd
        exact Eventually.done _ ⟨⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl⟩,
          .inl ⟨rfl, .inr ⟨e, hd'⟩⟩⟩
    · have hz : (!v == BitVec.zero 64) = true := by rw [hv, decide_eq_false e]; rfl
      sym =>
      kstep 1
      tactic =>
      simp only [hz, ↓reduceIte]
      exact Eventually.done _ ⟨⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl⟩,
        .inr ⟨rfl, fun h => by
          rcases h with h | ⟨h, _⟩
          · omega
          · exact e h⟩⟩

/-- Before the walk: the root of `F` goes to `r9`, the `J` of the chain state of the item at the
quadword `I` to `r10`, the number of blocks and one to `rcx`, and the pointer past the item to
`r8`. -/
private theorem up_head (s : MachineData) (X : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (I : Nat) (hI : 102 ≤ I) (hX : 8 * (I + 12) ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (hdi : s.regs.rdi.toBitVec = p) (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * I))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Unwritten s st.data ∧
        st.data.regs.r9.toBitVec = qwordAt X 98 ∧ st.data.regs.r10.toBitVec = qwordAt X (I + 8) ∧
        st.data.regs.rcx.toBitVec = qwordAt X 97 + 1#64 ∧
        st.data.regs.r8.toBitVec = p + BitVec.ofNat 64 (8 * (I + 49167)) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 344)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 338⟩ := by
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdi]
    exact qword_sep 98 hm (by omega) hXl
  case h_len => exact length_qword 98 (by omega)
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdx, add_qwords p I 8]
    exact qword_sep (I + 8) hm (by omega) hXl
  case h_len => exact length_qword (I + 8) (by omega)
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdi]
    exact qword_sep 97 hm (by omega) hXl
  case h_len => exact length_qword 97 (by omega)
  kstep 2
  tactic =>
  rename_i k sk
  refine Eventually.done _ ⟨⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl⟩,
    rfl, rfl, ?_, ?_, rfl⟩
  · simp only [k, qwordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  · addrs
    rw [hdx, show BitVec.ofInt 64 (Int64.toInt 393336) = BitVec.ofNat 64 (8 * 49167) from rfl,
      add_qwords]

/-- One block of the walk, up to the count: the block before, at the quadword `j` of the concrete
state, is compared with the root looked for. -/
private theorem up_look (s : MachineData) (X : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (j : Nat) (hj : 8 * (j + 2) + 8 ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (h8 : s.regs.r8.toBitVec - 393336#64 = p + BitVec.ofNat 64 (8 * j))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Unwritten s st.data ∧ st.data.regs.r9 = s.regs.r9 ∧
        st.data.regs.rcx = s.regs.rcx ∧ st.data.regs.r8.toBitVec = s.regs.r8.toBitVec - 393336#64 ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 357 ∧ qwordAt X j = s.regs.r10.toBitVec ∧
            s.regs.r10.toBitVec = s.regs.r9.toBitVec) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 362 ∧ qwordAt X j = s.regs.r10.toBitVec ∧
            s.regs.r10.toBitVec ≠ s.regs.r9.toBitVec ∧ qwordAt X (j + 1) = 0#64) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 353 ∧
            ((qwordAt X j ≠ s.regs.r10.toBitVec ∧ st.data.regs.r10 = s.regs.r10) ∨
             (qwordAt X j = s.regs.r10.toBitVec ∧ s.regs.r10.toBitVec ≠ s.regs.r9.toBitVec ∧
              qwordAt X (j + 1) ≠ 0#64 ∧ st.data.regs.r10.toBitVec = qwordAt X (j + 2))))))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 344⟩ := by
  have same : ∀ (d r10 : UInt64) (st : StatusFlags),
      Unwritten s { s with regs := { s.regs with r8 := d, r10 := r10 }, status := st } :=
    fun _ _ _ => ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl⟩
  sym =>
  kstep 1
  tactic =>
  rename_i k' st0
  have hk0 : k' = s.regs.r8.toBitVec - 393336#64 := by
    simp only [k', Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hk : k' = p + BitVec.ofNat 64 (8 * j) := hk0.trans h8
  clear_value k' st0
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hk]
    exact qword_sep j hm (by omega) hXl
  case h_len => exact length_qword j (by omega)
  kstep 1
  tactic =>
  rename_i v0 st1
  have hv0 : (v0 == BitVec.zero 64) = decide (qwordAt X j = s.regs.r10.toBitVec) := by
    rw [← sub_beq_zero]; rfl
  by_cases e0 : qwordAt X j = s.regs.r10.toBitVec
  · have hz : (!v0 == BitVec.zero 64) = false := by rw [hv0, decide_eq_true e0]; rfl
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    clear hv0 hz
    clear_value v0 st1
    sym =>
    kstep 2
    tactic =>
    rename_i v1 st2
    have hv1 : (v1 == BitVec.zero 64) = decide (s.regs.r10.toBitVec = s.regs.r9.toBitVec) := by
      rw [← sub_beq_zero]
      simp only [v1, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    by_cases e1 : s.regs.r10.toBitVec = s.regs.r9.toBitVec
    · have hz : (v1 == BitVec.zero 64) = true := by rw [hv1]; exact decide_eq_true e1
      simp only [hz, ↓reduceIte]
      exact Eventually.done _ ⟨same _ _ _, rfl, rfl, hk0, .inl ⟨rfl, e0, e1⟩⟩
    · have hz : (v1 == BitVec.zero 64) = false := by rw [hv1]; exact decide_eq_false e1
      simp only [hz, Bool.false_eq_true, ↓reduceIte]
      clear hv1 hz
      clear_value v1 st2
      have hadd1 : p + BitVec.ofNat 64 (8 * j) + 8#64 = p + BitVec.ofNat 64 (8 * (j + 1)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]
      have hadd2 : p + BitVec.ofNat 64 (8 * j) + 16#64 = p + BitVec.ofNat 64 (8 * (j + 2)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
      sym =>
      kstep 1
      case h_mem => tactic =>
        simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
          BitVec.ofInt_ofNat,
          show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl, BitVec.add_zero]
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hk, hadd1]
        exact qword_sep (j + 1) hm (by omega) hXl
      case h_len => exact length_qword (j + 1) (by omega)
      kstep 1
      tactic =>
      rename_i v2 st3
      have hv2 : (v2 == BitVec.zero 64) = decide (qwordAt X (j + 1) = 0#64) := by
        rw [← sub_beq_zero]; rfl
      by_cases z : qwordAt X (j + 1) = 0#64
      · have hz : (v2 == BitVec.zero 64) = true := by rw [hv2]; exact decide_eq_true z
        simp only [hz, ↓reduceIte]
        exact Eventually.done _ ⟨same _ _ _, rfl, rfl, hk0, .inr (.inl ⟨rfl, e0, e1, z⟩)⟩
      · have hz : (v2 == BitVec.zero 64) = false := by rw [hv2]; exact decide_eq_false z
        simp only [hz, Bool.false_eq_true, ↓reduceIte]
        clear hv2 hz
        clear_value v2 st3
        sym =>
        kstep 1
        case h_mem => tactic =>
          simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
            BitVec.ofInt_ofNat,
            show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl, BitVec.add_zero]
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hk, hadd2]
          exact qword_sep (j + 2) hm (by omega) hXl
        case h_len => exact length_qword (j + 2) (by omega)
        kstep 0
        tactic =>
        exact Eventually.done _ ⟨same _ _ _, rfl, rfl, hk0,
          .inr (.inr ⟨rfl, .inr ⟨e0, e1, z, rfl⟩⟩)⟩
  · have hz : (!v0 == BitVec.zero 64) = true := by rw [hv0, decide_eq_false e0]; rfl
    simp only [hz, ↓reduceIte]
    exact Eventually.done _ ⟨same _ _ _, rfl, rfl, hk0, .inr (.inr ⟨rfl, .inl ⟨e0, rfl⟩⟩)⟩

/-- The end of one turn of the walk: one block fewer is left, and the walk goes on while that is
not 0. -/
private theorem up_next (s : MachineData) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Unwritten s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.r9 = s.regs.r9 ∧
        st.data.regs.r10 = s.regs.r10 ∧
        st.data.regs.rcx.toBitVec = s.regs.rcx.toBitVec - 1#64 ∧
        st.pc = (if s.regs.rcx.toBitVec - 1#64 = 0#64
          then (onBlockProg n δt).toExecutable.addrOf 356
          else (onBlockProg n δt).toExecutable.addrOf 344))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 353⟩ := by
  have same : ∀ (c : UInt64) (st : StatusFlags),
      Unwritten s { s with regs := { s.regs with rcx := c }, status := st } :=
    fun _ _ => ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl⟩
  sym =>
  kstep 2
  tactic =>
  rename_i a' st1
  have ha : a' = s.regs.rcx.toBitVec - 1#64 := by
    simp only [a', Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  by_cases h0 : s.regs.rcx.toBitVec - 1#64 = 0#64
  · have hz : (!a' == BitVec.zero 64) = false := by rw [ha, h0]; rfl
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact Eventually.done _ ⟨same _ _, rfl, rfl, rfl, ha, (ite_eq_left h0).symm⟩
  · have hz : (!a' == BitVec.zero 64) = true := by rw [ha]; simpa using h0
    simp only [hz, ↓reduceIte]
    exact Eventually.done _ ⟨same _ _, rfl, rfl, rfl, ha, (ite_eq_right h0).symm⟩

/-- After the walk has gone over every block: the jump past the writes. -/
private theorem up_jmp (s : MachineData) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Unwritten s st.data ∧ st.pc = (onBlockProg n δt).toExecutable.addrOf 362)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 356⟩ := by
  sym =>
  kstep 1
  tactic =>
  exact Eventually.done _ ⟨Unwritten.refl s, rfl⟩

/-- The walk up the tree, with at least one block to look at: ancestry in the tree of the first
`c` blocks, of the root in `r9` for the root in `r10`. -/
private theorem up_loop (s : MachineData) (X : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (c : Nat) (hc1 : 1 ≤ c) (hX : 8 * (102 + 49167 * c) ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (hcx : s.regs.rcx.toBitVec.toNat = c)
    (h8 : s.regs.r8.toBitVec = p + BitVec.ofNat 64 (8 * blockAt c))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Unwritten s st.data ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 357 ∧
            anc (treeTo X c) s.regs.r9.toBitVec.toNat s.regs.r10.toBitVec.toNat = true) ∨
         ((st.pc = (onBlockProg n δt).toExecutable.addrOf 362 ∨
             st.pc = (onBlockProg n δt).toExecutable.addrOf 356) ∧
            anc (treeTo X c) s.regs.r9.toBitVec.toNat s.regs.r10.toBitVec.toNat = false)))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 344⟩ := by
  refine tailrec_loop
    (onLoop := fun (k : Nat) st => st.pc = (onBlockProg n δt).toExecutable.addrOf 344 ∧
      Unwritten s st.data ∧ st.data.regs.r9 = s.regs.r9 ∧
      st.data.regs.rcx.toBitVec.toNat = k ∧ 1 ≤ k ∧ k ≤ c ∧
      st.data.regs.r8.toBitVec = p + BitVec.ofNat 64 (8 * blockAt k) ∧
      anc (treeTo X k) s.regs.r9.toBitVec.toNat st.data.regs.r10.toBitVec.toNat =
        anc (treeTo X c) s.regs.r9.toBitVec.toNat s.regs.r10.toBitVec.toNat)
    (onExit := fun _ st => Unwritten s st.data ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 357 ∧
            anc (treeTo X c) s.regs.r9.toBitVec.toNat s.regs.r10.toBitVec.toNat = true) ∨
         ((st.pc = (onBlockProg n δt).toExecutable.addrOf 362 ∨
             st.pc = (onBlockProg n δt).toExecutable.addrOf 356) ∧
            anc (treeTo X c) s.regs.r9.toBitVec.toNat s.regs.r10.toBitVec.toNat = false)))
    (· < ·) Nat.lt_wfRel.wf c ?_ ?_ (fun _ h => h)
  · exact ⟨rfl, Unwritten.refl s, rfl, hcx, hc1, Nat.le_refl c, h8, rfl⟩
  · rintro k ⟨st, pc⟩ ⟨hpc, hk, h9, hcx', hk1, hkc, h8', hR⟩
    dsimp only at hpc hk h9 hcx' h8' hR
    subst hpc
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hat : blockAt (m + 1) = blockAt m + 49167 := by rw [blockAt_eq, blockAt_eq]; omega
    have hatm := blockAt_eq m
    have hsub : st.regs.r8.toBitVec - 393336#64 = p + BitVec.ofNat 64 (8 * blockAt m) := by
      rw [h8', hat, Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc]
      exact BitVec.add_sub_cancel _ _
    rw [anc_treeTo_succ] at hR
    refine eventually_trans _ _ _ _
      (up_look n st X p R (blockAt m) (by omega) hXl hsub (by rw [hk.2.2]; exact hm)) ?_
    rintro ⟨st1, pc1⟩ ⟨hk1', h91, hcx1, h81, (⟨hpc1, e0, e1⟩ | ⟨hpc1, e0, e1, z⟩ | ⟨hpc1, hcase⟩)⟩
    · rw [h9] at e1
      rw [ite_eq_left e0, ite_eq_left e1] at hR
      exact .done _ (.break ⟨hk.trans hk1', .inl ⟨hpc1, hR.symm⟩⟩)
    · rw [h9] at e1
      rw [ite_eq_left e0, ite_eq_right e1, ite_eq_left z] at hR
      exact .done _ (.break ⟨hk.trans hk1', .inr ⟨.inl hpc1, hR.symm⟩⟩)
    · dsimp only at h91 hcx1 h81 hpc1 hcase
      subst hpc1
      have hR1 : anc (treeTo X m) s.regs.r9.toBitVec.toNat st1.regs.r10.toBitVec.toNat =
          anc (treeTo X c) s.regs.r9.toBitVec.toNat s.regs.r10.toBitVec.toNat := by
        rcases hcase with ⟨e0, h10⟩ | ⟨e0, e1, z, h10⟩
        · rw [ite_eq_right e0] at hR
          rw [h10]; exact hR
        · rw [h9] at e1
          rw [ite_eq_left e0, ite_eq_right e1, ite_eq_right z] at hR
          rw [h10]; exact hR
      refine eventually_weaken _ _ _ _ ?_ (up_next n st1)
      rintro ⟨st2, pc2⟩ ⟨hk2, h82, h92, h102, hcx2, hpc2⟩
      dsimp only at hk2 h82 h92 h102 hcx2 hpc2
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
        exact .break ⟨(hk.trans hk1').trans hk2, .inr ⟨.inr hpc2, hR1.symm.trans rfl⟩⟩
      · have h0 : ¬ st1.regs.rcx.toBitVec - 1#64 = 0#64 := by
          intro h
          have := congrArg BitVec.toNat h
          rw [← hcx2, hcx3] at this
          simp at this; omega
        rw [ite_eq_right h0] at hpc2
        refine .loop m ⟨hpc2, (hk.trans hk1').trans hk2, (h92.trans h91).trans h9,
          hcx3, by omega, by omega, ?_, ?_⟩ (by omega) (fun _ h => h)
        · rw [congrArg UInt64.toBitVec h82, h81, hsub]
        · rw [h102]; exact hR1

set_option maxHeartbeats 1600000 in
/-- The writes of `J` and `hj` of the concrete state `X`: those of the chain state of the item at
the quadword `I`. -/
private theorem take_put (s : MachineData) (X : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (I : Nat) (hI : 102 ≤ I) (hX : 8 * (I + 12) ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (hdi : s.regs.rdi.toBitVec = p) (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * I))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Saved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧
        (st.data.dmem =⋆
          Eq ((setQword (setQword X 99 (qwordAt X (I + 8))) 100 (qwordAt X (I + 9))).At p) ⋆ R) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 362)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 357⟩ := by
  have hmX : Holds s.dmem X p R (I + 12) := ⟨hm, hX, hXl⟩
  have e9 : qwordAt (setQword X 99 (qwordAt X (I + 8))) (I + 9) = qwordAt X (I + 9) :=
    qwordAt_setQword_ne _ (by omega) (by omega)
  rw [← e9]
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdx, add_qwords p I 8]
    exact Holds.qword hmX (I + 8) (by omega)
  case h_len => exact Holds.len hmX (I + 8) (by omega)
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdi]
    exact Holds.qword hmX 99 (by omega)
  case h_len => exact Holds.len hmX 99 (by omega)
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdi, hdx, add_qwords p I 9]
    exact Holds.qword (Holds.store hmX 99 (qwordAt X (I + 8)) (by omega)) (I + 9) (by omega)
  case h_len =>
    exact Holds.len (Holds.store hmX 99 (qwordAt X (I + 8)) (by omega)) (I + 9) (by omega)
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdi]
    exact Holds.qword (Holds.store hmX 99 (qwordAt X (I + 8)) (by omega)) 100 (by omega)
  case h_len => exact Holds.len (Holds.store hmX 99 (qwordAt X (I + 8)) (by omega)) 100 (by omega)
  tactic =>
  sym =>
  kstep 0
  tactic =>
  refine Eventually.done _ ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, ?_, rfl⟩
  have hs := (Holds.store (Holds.store hmX 99 (qwordAt X (I + 8)) (by omega)) 100
    (qwordAt (setQword X 99 (qwordAt X (I + 8))) (I + 9)) (by omega)).1
  addrs
  rw [hdi]
  exact hs

/-- The update of `hmax`, `J` and `hj` of the concrete state `X`, which counts `K` blocks and has
the item of a new block after them: from the label `.LblockEvents` to the label `.LblockTaken`. -/
private theorem takes (s : MachineData) (X : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (K : Nat) (hK : (qwordAt X 97).toNat = K) (hK16 : K < blockCapacity)
    (hX : 8 * stateQwords ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (hdi : s.regs.rdi.toBitVec = p)
    (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * blockAt K))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Saved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧
        (st.data.dmem =⋆ Eq ((takeJ (raiseMax X (blockAt K)) (K + 1) (blockAt K)).At p) ⋆ R) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 362)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 325⟩ := by
  have hrq : stateQwords = 788864 := rfl
  have hbc : blockCapacity = 16 := rfl
  have hat := blockAt_eq K
  have hI : 102 ≤ blockAt K := by omega
  have hXI : 8 * (blockAt K + 12) ≤ X.length := by omega
  refine eventually_trans _ _ _ _ (max_put n s X p R (blockAt K) hI hXI hXl hdi hdx hm) ?_
  rintro ⟨s1, pc1⟩ ⟨hs1, hd1, hm1, hpc1⟩
  dsimp only at hs1 hd1 hm1 hpc1
  subst hpc1
  obtain ⟨Y, hY⟩ : ∃ Y, Y = raiseMax X (blockAt K) := ⟨_, rfl⟩
  rw [← hY] at hm1 ⊢
  have hl : Y.length = X.length := by rw [hY]; exact length_raiseMax (by omega)
  have h97 : qwordAt Y 97 = qwordAt X 97 := by
    rw [hY]; exact qwordAt_raiseMax_of_ne (by omega) (by omega)
  have hYI : 8 * (blockAt K + 12) ≤ Y.length := by rw [hl]; exact hXI
  have hYl : Y.length ≤ 2 ^ 64 := by rw [hl]; exact hXl
  have hdi1 : s1.regs.rdi.toBitVec = p := by rw [hs1.2.2.2.1]; exact hdi
  have hdx1 : s1.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * blockAt K) := by rw [hd1]; exact hdx
  refine eventually_trans _ _ _ _ (lex_test n s1 Y p R (blockAt K) hI hYI hYl hdi1 hdx1 hm1) ?_
  rintro ⟨s2, pc2⟩ ⟨hs2, hpc2⟩
  dsimp only at hs2 hpc2
  have hm2 : s2.dmem =⋆ Eq (Y.At p) ⋆ R := by rw [hs2.2.2]; exact hm1
  rcases hpc2 with ⟨hpc2, hlex⟩ | ⟨hpc2, hlex⟩
  swap
  · have e : takeJ Y (K + 1) (blockAt K) = Y :=
      ite_eq_right (fun (h : TakesJ Y (K + 1) (blockAt K)) => hlex h.1)
    rw [e]
    exact Eventually.done _ ⟨hs1.trans hs2.1, hs2.2.1.trans hd1, hm2, hpc2⟩
  subst hpc2
  have hdi2 : s2.regs.rdi.toBitVec = p := by rw [hs2.1.2.2.2.1]; exact hdi1
  have hdx2 : s2.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * blockAt K) := by
    rw [hs2.2.1]; exact hdx1
  refine eventually_trans _ _ _ _ (up_head n s2 Y p R (blockAt K) hI hYI hYl hdi2 hdx2 hm2) ?_
  rintro ⟨s3, pc3⟩ ⟨hs3, h9, h10, hcx, h8, hpc3⟩
  dsimp only at hs3 h9 h10 hcx h8 hpc3
  subst hpc3
  have hcx3 : s3.regs.rcx.toBitVec.toNat = K + 1 := by
    rw [hcx, h97, BitVec.toNat_add, hK]
    simp only [show (1#64).toNat = 1 from rfl]
    omega
  have hnext : blockAt K + 49167 = blockAt (K + 1) := by rw [blockAt_eq, blockAt_eq]; omega
  have h83 : s3.regs.r8.toBitVec = p + BitVec.ofNat 64 (8 * blockAt (K + 1)) := by
    rw [h8, hnext]
  have hm3 : s3.dmem =⋆ Eq (Y.At p) ⋆ R := by rw [hs3.2.2]; exact hm2
  refine eventually_trans _ _ _ _
    (up_loop n s3 Y p R (K + 1) (by omega) (by rw [hl]; omega) hYl hcx3 h83 hm3) ?_
  rintro ⟨s4, pc4⟩ ⟨hs4, hres⟩
  dsimp only at hs4 hres
  rw [h9, h10] at hres
  have hS4 : Saved s s4 := ((hs1.trans hs2.1).trans hs3.1).trans hs4.1
  have hd4 : s4.regs.rdx = s.regs.rdx := ((hs4.2.1.trans hs3.2.1).trans hs2.2.1).trans hd1
  have hm4 : s4.dmem =⋆ Eq (Y.At p) ⋆ R := by rw [hs4.2.2]; exact hm3
  rcases hres with ⟨hpc4, ht⟩ | ⟨hpc4 | hpc4, hf⟩
  · subst hpc4
    have hT : TakesJ Y (K + 1) (blockAt K) := ⟨hlex, ht⟩
    have e : takeJ Y (K + 1) (blockAt K) =
        setQword (setQword Y 99 (qwordAt Y (blockAt K + 8))) 100 (qwordAt Y (blockAt K + 9)) :=
      ite_eq_left hT
    rw [e]
    refine eventually_weaken _ _ _ _ ?_
      (take_put n s4 Y p R (blockAt K) hI hYI hYl (by rw [hS4.2.2.2.1]; exact hdi)
        (by rw [hd4]; exact hdx) hm4)
    rintro ⟨s5, pc5⟩ ⟨hs5, hd5, hm5, hpc5⟩
    exact ⟨hS4.trans hs5, hd5.trans hd4, hm5, hpc5⟩
  · have e : takeJ Y (K + 1) (blockAt K) = Y :=
      ite_eq_right (fun (h : TakesJ Y (K + 1) (blockAt K)) => by
        rw [h.2] at hf; exact Bool.noConfusion hf)
    rw [e]
    exact Eventually.done _ ⟨hS4, hd4, hm4, hpc4⟩
  · subst hpc4
    have e : takeJ Y (K + 1) (blockAt K) = Y :=
      ite_eq_right (fun (h : TakesJ Y (K + 1) (blockAt K)) => by
        rw [h.2] at hf; exact Bool.noConfusion hf)
    rw [e]
    refine eventually_weaken _ _ _ _ ?_ (up_jmp n s4)
    rintro ⟨s5, pc5⟩ ⟨hs5, hpc5⟩
    exact ⟨hS4.trans hs5.1, hs5.2.1.trans hd4, by rw [hs5.2.2]; exact hm4, hpc5⟩

/-- **The update of `hmax`, `J` and `hj` of the concrete state.** From the label `.LblockEvents`,
with the pointer `p` to the concrete state in `rdi` and in `rdx` the pointer to the item of the new
block, whose chain state has gone through the height events (`eventState`), every execution in
kraken's semantics reaches the label `.LblockTaken` with the concrete state changed as `justState`
(`OnBlock/Correctness/Model/Caches.lean`) says. `hmax` is the height `h` of the new chain state when
it was below that. `J` and `hj` are those of the new chain state when they are greater in the
lexicographic order (first `hj`, then `J`) and the block with the root of `F` is the block with that
root `J` or one of its ancestors, in the tree of the blocks of the concrete state and the new block.
The stack pointer, the callee-saved registers, the two pointers (`Saved`) and `rdx` are as they
were, and so is the memory outside the concrete state. -/
public theorem onBlock_takes (s : MachineData) (A B : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (i : Nat)
    (hB : 8 * stateQwords ≤ B.length) (hBl : B.length ≤ 2 ^ 64)
    (hc : blockCount B < blockCapacity)
    (hv : ∀ k < (qwordAt A 5).toNat, (qwordAt A (6 + 6 * k)).toNat < validatorLimit)
    (hdi : s.regs.rdi.toBitVec = p)
    (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * blockAt (blockCount B)))
    (hm : s.dmem =⋆ Eq ((eventState n δt A B i).At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Saved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧
        (st.data.dmem =⋆ Eq ((justState n δt A B i).At p) ⋆ R) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 362)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 325⟩ := by
  have hl := length_eventState (n := n) (δt := δt) (i := i) hB hc hv
  have e : blockAt (blockCount B) = 102 + 49167 * blockCount B := rfl
  have h97 : (qwordAt (eventState n δt A B i) 97).toNat = blockCount B := by
    rw [qwordAt_eventState_of_lt hB hc hv (by omega)]; rfl
  exact takes n s (eventState n δt A B i) p R (blockCount B) h97 hc (by rw [hl]; exact hB)
    (by rw [hl]; exact hBl) hdi hdx hm

end
end GoldilocksAsm
