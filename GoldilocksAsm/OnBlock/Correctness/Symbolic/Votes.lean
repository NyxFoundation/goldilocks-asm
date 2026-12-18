module

public import GoldilocksAsm.OnBlock.Correctness.Symbolic.Start
import GoldilocksAsm.Common.Machine.StatusFlags
import Kraken.Tactics
import Kraken.X64.Sep

/-! # The execution of the votes of the new block

This file runs the second part of the block procedure that writes, in the program `onBlockProg n δt`
(`OnBlock/Program.lean`), in kraken's x86-64 semantics (`step1`). Nothing in it defines how an
instruction executes.

`onBlock_votes` runs the program from the label `.LblockCopied`, with the pointer to the item of the
new block in `rdx`, and says that the execution reaches the label `.LblockVoted` with the chain
state of that item changed as `voteState` (`OnBlock/Correctness/Model/Votes.lean`) says: its latest
block is the `root` of the argument, its slot is the `slot` of the argument, and each attestation
the argument carries has set the bit of its validator in the sets it votes in. It leaves the stack
pointer, the callee-saved registers, the two pointers (`Saved`) and `rdx` as they were, and of the
memory it changes the concrete state only.

The proofs follow the program: the two quadwords written first (`vote_put`), the instructions before
the loop (`vote_head`), and one turn of the loop in five parts: the quadword and the bit of the
validator (`vote_bit`), the finality vote (`vote_fin`), the test for the entry of the chain state
(`vote_look`), the vote for it (`vote_own`), and the step to the next item (`vote_next`).
`vote_turn` puts the parts together and `vote_loop` is kraken's loop rule `tailrec_loop` around it.
The memory holds the concrete state and the block argument side by side: the concrete state is
written through `Holds.store` (`Common/Machine/Qwords.lean`), and the argument is read through
`qword_sep` after the two are swapped (`arg_of`). -/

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
    show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 32) = 32#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 48) = 48#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 96) = 96#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 104) = 104#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 112) = 112#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 120) = 120#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 131192) = 131192#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 262264) = 262264#64 from rfl])

/-- Memory that holds the concrete state and then the block argument holds the block argument and
then the concrete state. -/
private theorem arg_of {m : Mem 64} {X A : List UInt8} {p q : BitVec 64} {R : Mem 64 → Prop}
    (h : m =⋆ Eq (X.At p) ⋆ (Eq (A.At q) ⋆ R)) : m =⋆ Eq (A.At q) ⋆ (Eq (X.At p) ⋆ R) := by
  rw [sep_comm_l]; exact h

/-- What one turn of the loop over the attestations leaves as it was: what `Saved` says, and
`rdx`, `rcx` and `r8`. -/
private def Fixed (s st : MachineData) : Prop :=
  Saved s st ∧ st.regs.rdx = s.regs.rdx ∧ st.regs.rcx = s.regs.rcx ∧ st.regs.r8 = s.regs.r8

private theorem Fixed.trans {a b c : MachineData} (h1 : Fixed a b) (h2 : Fixed b c) : Fixed a c :=
  ⟨h1.1.trans h2.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

section
variable (n : Nat) {δt : Nat} [WellFormedLayout (onBlockProg n δt)]

/-- The two quadwords written first in the chain state of the new block, whose item is at the
quadword `J` of the concrete state: the latest block is the `root` of the argument, and the slot is
its `slot`. -/
private theorem vote_put (s : MachineData) (A X : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (J : Nat) (hA : 8 * 54 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hX : 8 * (J + 5) ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (hsi : s.regs.rsi.toBitVec = q) (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * J))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ (Eq (A.At q) ⋆ R)) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Saved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧
        (st.data.dmem =⋆ Eq ((setQword (setQword X (J + 3) (qwordAt A 0)) (J + 4)
          (qwordAt A 3)).At p) ⋆ (Eq (A.At q) ⋆ R)) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 203)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 198⟩ := by
  have hmX : Holds s.dmem X p (Eq (A.At q) ⋆ R) (J + 5) := ⟨hm, hX, hXl⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hsi]
    have h := qword_sep 0 (arg_of hm) (by omega) hAl
    rw [show q + BitVec.ofNat 64 (8 * 0) = q from BitVec.add_zero q] at h
    exact h
  case h_len => exact length_qword 0 (by omega)
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdx, add_qwords p J 3]
    exact Holds.qword hmX (J + 3) (by omega)
  case h_len => exact Holds.len hmX (J + 3) (by omega)
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hsi, hdx, add_qwords p J 3]
    exact qword_sep 3 (arg_of (Holds.store hmX (J + 3) (qwordAt A 0) (by omega)).1) (by omega) hAl
  case h_len => exact length_qword 3 (by omega)
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdx, add_qwords p J 3, add_qwords p J 4]
    exact Holds.qword (Holds.store hmX (J + 3) (qwordAt A 0) (by omega)) (J + 4) (by omega)
  case h_len =>
    exact Holds.len (Holds.store hmX (J + 3) (qwordAt A 0) (by omega))
      (J + 4) (by omega)
  tactic =>
  sym =>
  kstep 0
  tactic =>
  refine Eventually.done _ ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, ?_, rfl⟩
  addrs
  rw [hdx, add_qwords p J 3, add_qwords p J 4]
  exact (Holds.store (Holds.store hmX (J + 3) (qwordAt A 0) (by omega)) (J + 4) (qwordAt A 3)
    (by omega)).1

/-- Before the loop over the attestations: their number goes to `rcx` and the pointer to the first
item to `r8`. The loop starts there, unless there are none. -/
private theorem vote_head (s : MachineData) (A : List UInt8) (q : BitVec 64)
    (RA : Mem 64 → Prop) (hA : 8 * 54 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hsi : s.regs.rsi.toBitVec = q) (hmA : s.dmem =⋆ Eq (A.At q) ⋆ RA) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.rcx.toBitVec = qwordAt A 5 ∧ st.data.regs.r8.toBitVec = q + 48#64 ∧
        st.pc = (if qwordAt A 5 = 0#64 then (onBlockProg n δt).toExecutable.addrOf 242
          else (onBlockProg n δt).toExecutable.addrOf 207))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 203⟩ := by
  have same : ∀ (c r8 : UInt64) (st : StatusFlags),
      Preserved s { s with regs := { s.regs with rcx := c, r8 := r8 }, status := st } :=
    fun _ _ _ => ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hsi]
    exact qword_sep 5 hmA (by omega) hAl
  case h_len => exact length_qword 5 (by omega)
  kstep 3
  tactic =>
  rename_i v4 st4
  have hv4 : v4 = qwordAt A 5 := by
    simp only [v4, qwordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.and_self]
  have h8 : BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 s.regs.rsi.toNat).toInt +
      BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 48)) = q + 48#64 := by
    addrs
    rw [hsi]
  by_cases h4 : qwordAt A 5 = 0#64
  · have hz : (v4 == BitVec.zero 64) = true := by rw [hv4, h4]; rfl
    simp only [hz, ↓reduceIte]
    exact Eventually.done _ ⟨same _ _ _, rfl, rfl, h8, (ite_eq_left h4).symm⟩
  · have hz : (v4 == BitVec.zero 64) = false := by rw [hv4]; simpa using h4
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact Eventually.done _ ⟨same _ _ _, rfl, rfl, h8, (ite_eq_right h4).symm⟩

omit [WellFormedLayout (onBlockProg n δt)] in
/-- The pointer to the quadword of the bit of the validator `v`, from the pointer to the quadword
`J`. -/
private theorem bit_qword (p : BitVec 64) (J : Nat) (v : BitVec 64) :
    p + BitVec.ofNat 64 (8 * J) + v.ushiftRight 6 * 8#64 =
      p + BitVec.ofNat 64 (8 * (J + v.toNat / 64)) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.ushiftRight_eq,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

/-- The quadword and the bit of the validator of the item at the quadword `m` of the argument:
the pointer to the quadword of its bit, from the item of the new block, goes to `r10`, and the bit
to `r11`. -/
private theorem vote_bit (s : MachineData) (A : List UInt8) (p q : BitVec 64)
    (RA : Mem 64 → Prop) (J m : Nat) (hA : 8 * m + 8 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (h8 : s.regs.r8.toBitVec = q + BitVec.ofNat 64 (8 * m))
    (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * J))
    (hmA : s.dmem =⋆ Eq (A.At q) ⋆ RA) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Fixed s st.data ∧ st.data.dmem = s.dmem ∧
        st.data.regs.r10.toBitVec = p + BitVec.ofNat 64 (8 * (J + (qwordAt A m).toNat / 64)) ∧
        st.data.regs.r11.toBitVec = 1#64 <<< ((qwordAt A m).toNat % 64) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 214)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 207⟩ := by
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [h8]
    exact qword_sep m hmA hA hAl
  case h_len => exact length_qword m hA
  kstep 5
  tactic =>
  rename_i c1 v1 c2 v2
  refine Eventually.done _ ⟨⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
    rfl, ?_, ?_, rfl⟩
  · have e1 : v1 = (qwordAt A m).ushiftRight 6 := by
      simp only [v1, c1, qwordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      BitVec.ofNat_toNat, BitVec.add_zero, BitVec.ofInt_mul,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl]
    rw [hdx, e1]
    exact bit_qword p J _
  · simp only [v2, c2, qwordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

-- The proof goes through four tests and a write, which takes more than the default budget.
set_option maxHeartbeats 1600000 in
/-- The finality vote of the item at the quadword `m` of the argument, in the chain state of the new
block, whose item is at the quadword `J` of the concrete state `X`. -/
private theorem vote_fin (s : MachineData) (A X : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (J m : Nat) (hA : 8 * (m + 5) + 8 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hX : 8 * (J + 3 + chainQwords) ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (hv : (qwordAt A m).toNat < validatorLimit)
    (h8 : s.regs.r8.toBitVec = q + BitVec.ofNat 64 (8 * m))
    (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * J))
    (h10 : s.regs.r10.toBitVec = p + BitVec.ofNat 64 (8 * (J + (qwordAt A m).toNat / 64)))
    (h11 : s.regs.r11.toBitVec = 1#64 <<< ((qwordAt A m).toNat % 64))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ (Eq (A.At q) ⋆ R)) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Fixed s st.data ∧ st.data.regs.r10 = s.regs.r10 ∧ st.data.regs.r11 = s.regs.r11 ∧
        (st.data.dmem =⋆ Eq ((voteFin X (J + 3) (itemAt A m)).At p) ⋆ (Eq (A.At q) ⋆ R)) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 226)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 214⟩ := by
  have hsq : setQwords = 16384 := rfl
  have hcq : chainQwords = 49164 := rfl
  have hvl : validatorLimit = 1048576 := rfl
  have hmA := arg_of hm
  have hmX : Holds s.dmem X p (Eq (A.At q) ⋆ R) (J + 3 + chainQwords) := ⟨hm, hX, hXl⟩
  have same : ∀ (a : UInt64) (st : StatusFlags),
      Fixed s { s with regs := { s.regs with rax := a }, status := st } :=
    fun _ _ => ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  have no : ¬ (¬ qwordAt A (m + 3) &&& 2#64 = 0#64 ∧ ¬ qwordAt X (J + 12) = 0#64 ∧
      qwordAt X (J + 13) = qwordAt A (m + 4) ∧ qwordAt X (J + 14) = qwordAt A (m + 5)) →
      (s.dmem =⋆ Eq ((voteFin X (J + 3) (itemAt A m)).At p) ⋆ (Eq (A.At q) ⋆ R)) := by
    intro h
    have e : voteFin X (J + 3) (itemAt A m) = X := ite_eq_right h
    rw [e]; exact hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [h8, add_qwords q m 3]
    exact qword_sep (m + 3) hmA (by omega) hAl
  case h_len => exact length_qword (m + 3) (by omega)
  kstep 2
  tactic =>
  rename_i v1 st1
  have hv1 : v1 = qwordAt A (m + 3) &&& 2#64 := by
    simp only [v1, qwordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  by_cases hp : qwordAt A (m + 3) &&& 2#64 = 0#64
  · have hz : (v1 == BitVec.zero 64) = true := by rw [hv1, hp]; rfl
    simp only [hz, ↓reduceIte]
    exact Eventually.done _ ⟨same _ _, rfl, rfl, no fun h => h.1 hp, rfl⟩
  · have hz : (v1 == BitVec.zero 64) = false := by rw [hv1]; simpa using hp
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    clear hz hv1
    clear_value v1
    sym =>
    kstep 1
    case h_mem => tactic =>
      addrs
      rw [hdx, add_qwords p J 12]
      exact qword_sep (J + 12) hm (by omega) hXl
    case h_len => exact length_qword (J + 12) (by omega)
    kstep 1
    tactic =>
    rename_i v4 st4
    have hv4 : (v4 == BitVec.zero 64) = decide (qwordAt X (J + 12) = 0#64) := by
      rw [← sub_beq_zero]; rfl
    by_cases hpz : qwordAt X (J + 12) = 0#64
    · have hz : (v4 == BitVec.zero 64) = true := by rw [hv4]; exact decide_eq_true hpz
      simp only [hz, ↓reduceIte]
      exact Eventually.done _ ⟨same _ _, rfl, rfl, no fun h => h.2.1 hpz, rfl⟩
    · have hz : (v4 == BitVec.zero 64) = false := by rw [hv4]; exact decide_eq_false hpz
      simp only [hz, Bool.false_eq_true, ↓reduceIte]
      clear hv4 hz
      clear_value v4 st4
      sym =>
      kstep 1
      case h_mem => tactic =>
        addrs
        rw [h8, add_qwords q m 4]
        exact qword_sep (m + 4) hmA (by omega) hAl
      case h_len => exact length_qword (m + 4) (by omega)
      kstep 1
      case h_mem => tactic =>
        addrs
        rw [hdx, add_qwords p J 13]
        exact qword_sep (J + 13) hm (by omega) hXl
      case h_len => exact length_qword (J + 13) (by omega)
      kstep 1
      tactic =>
      rename_i v5 st5
      have hv5 : (v5 == BitVec.zero 64) = decide (qwordAt X (J + 13) = qwordAt A (m + 4)) := by
        rw [← sub_beq_zero]; rfl
      by_cases e1 : qwordAt X (J + 13) = qwordAt A (m + 4)
      · have hz : (!v5 == BitVec.zero 64) = false := by rw [hv5, decide_eq_true e1]; rfl
        simp only [hz, Bool.false_eq_true, ↓reduceIte]
        clear hv5 hz
        clear_value v5 st5
        sym =>
        kstep 1
        case h_mem => tactic =>
          addrs
          rw [h8, add_qwords q m 5]
          exact qword_sep (m + 5) hmA (by omega) hAl
        case h_len => exact length_qword (m + 5) (by omega)
        kstep 1
        case h_mem => tactic =>
          addrs
          rw [hdx, add_qwords p J 14]
          exact qword_sep (J + 14) hm (by omega) hXl
        case h_len => exact length_qword (J + 14) (by omega)
        kstep 1
        tactic =>
        rename_i v6 st6
        have hv6 : (v6 == BitVec.zero 64) = decide (qwordAt X (J + 14) = qwordAt A (m + 5)) := by
          rw [← sub_beq_zero]; rfl
        by_cases e2 : qwordAt X (J + 14) = qwordAt A (m + 5)
        · have hz : (!v6 == BitVec.zero 64) = false := by rw [hv6, decide_eq_true e2]; rfl
          simp only [hz, Bool.false_eq_true, ↓reduceIte]
          clear hv6 hz
          clear_value v6 st6
          have ek : J + (qwordAt A m).toNat / 64 + 32783 =
              J + 3 + 12 + 2 * setQwords + (qwordAt A m).toNat / 64 := by omega
          sym =>
          kstep 1
          case h_mem => tactic =>
            addrs
            rw [h10, add_qwords p _ 32783, ek]
            exact Holds.qword hmX _ (by omega)
          case h_len =>
            exact Holds.len hmX
              (J + 3 + 12 + 2 * setQwords + (qwordAt A m).toNat / 64) (by omega)
          tactic =>
          sym =>
          kstep 0
          case h_mem => tactic =>
            addrs
            rw [h10, add_qwords p _ 32783, ek]
            exact Holds.qword hmX _ (by omega)
          case h_len =>
            exact Holds.len hmX (J + 3 + 12 + 2 * setQwords + (qwordAt A m).toNat / 64) (by omega)
          tactic =>
          sym =>
          kstep 0
          tactic =>
          refine Eventually.done _ ⟨⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
            rfl⟩, rfl, rfl, rfl⟩,
            rfl, rfl, ?_, rfl⟩
          have hs := (Holds.store hmX (J + 3 + 12 + 2 * setQwords + (qwordAt A m).toNat / 64)
            (qwordAt X (J + 3 + 12 + 2 * setQwords + (qwordAt A m).toNat / 64) |||
              s.regs.r11.toBitVec) (by omega)).1
          have e : voteFin X (J + 3) (itemAt A m) =
              setBit X (J + 3 + 12 + 2 * setQwords) (qwordAt A m) := ite_eq_left ⟨hp, hpz, e1, e2⟩
          rw [e, setBit, ← h11]
          addrs
          rw [h10, add_qwords p _ 32783, ek]
          exact hs
        · have hz : (!v6 == BitVec.zero 64) = true := by rw [hv6, decide_eq_false e2]; rfl
          simp only [hz, ↓reduceIte]
          exact Eventually.done _ ⟨same _ _, rfl, rfl, no fun h => e2 h.2.2.2, rfl⟩
      · have hz : (!v5 == BitVec.zero 64) = true := by rw [hv5, decide_eq_false e1]; rfl
        simp only [hz, ↓reduceIte]
        exact Eventually.done _ ⟨same _ _, rfl, rfl, no fun h => e1 h.2.2.1, rfl⟩

/-- Whether the item at the quadword `m` of the argument names the entry of the chain state of the
new block, whose item is at the quadword `J` of the concrete state `X`: its `h` is the height and
its `T` is the block `Th` of the chain state. -/
private theorem vote_look (s : MachineData) (A X : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (J m : Nat) (hA : 8 * (m + 5) + 8 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hX : 8 * (J + 3 + chainQwords) ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (h8 : s.regs.r8.toBitVec = q + BitVec.ofNat 64 (8 * m))
    (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * J))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ (Eq (A.At q) ⋆ R)) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Fixed s st.data ∧ st.data.regs.r10 = s.regs.r10 ∧ st.data.regs.r11 = s.regs.r11 ∧
        st.data.dmem = s.dmem ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 238 ∧
            ¬ (qwordAt X (J + 5) = qwordAt A (m + 1) ∧ qwordAt X (J + 6) = qwordAt A (m + 2))) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 233 ∧
            (qwordAt X (J + 5) = qwordAt A (m + 1) ∧ qwordAt X (J + 6) = qwordAt A (m + 2)))))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 226⟩ := by
  have hcq : chainQwords = 49164 := rfl
  have hmA := arg_of hm
  have same : ∀ (a : UInt64) (st : StatusFlags),
      Fixed s { s with regs := { s.regs with rax := a }, status := st } :=
    fun _ _ => ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [h8, add_qwords q m 1]
    exact qword_sep (m + 1) hmA (by omega) hAl
  case h_len => exact length_qword (m + 1) (by omega)
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdx, add_qwords p J 5]
    exact qword_sep (J + 5) hm (by omega) hXl
  case h_len => exact length_qword (J + 5) (by omega)
  kstep 1
  tactic =>
  rename_i v5 st5
  have hv5 : (v5 == BitVec.zero 64) = decide (qwordAt X (J + 5) = qwordAt A (m + 1)) := by
    rw [← sub_beq_zero]; rfl
  by_cases e1 : qwordAt X (J + 5) = qwordAt A (m + 1)
  · have hz : (!v5 == BitVec.zero 64) = false := by rw [hv5, decide_eq_true e1]; rfl
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    clear hv5 hz
    clear_value v5 st5
    sym =>
    kstep 1
    case h_mem => tactic =>
      addrs
      rw [h8, add_qwords q m 2]
      exact qword_sep (m + 2) hmA (by omega) hAl
    case h_len => exact length_qword (m + 2) (by omega)
    kstep 1
    case h_mem => tactic =>
      addrs
      rw [hdx, add_qwords p J 6]
      exact qword_sep (J + 6) hm (by omega) hXl
    case h_len => exact length_qword (J + 6) (by omega)
    kstep 1
    tactic =>
    rename_i v6 st6
    have hv6 : (v6 == BitVec.zero 64) = decide (qwordAt X (J + 6) = qwordAt A (m + 2)) := by
      rw [← sub_beq_zero]; rfl
    by_cases e2 : qwordAt X (J + 6) = qwordAt A (m + 2)
    · have hz : (!v6 == BitVec.zero 64) = false := by rw [hv6, decide_eq_true e2]; rfl
      simp only [hz, Bool.false_eq_true, ↓reduceIte]
      exact Eventually.done _ ⟨same _ _, rfl, rfl, rfl, .inr ⟨rfl, e1, e2⟩⟩
    · have hz : (!v6 == BitVec.zero 64) = true := by rw [hv6, decide_eq_false e2]; rfl
      simp only [hz, ↓reduceIte]
      exact Eventually.done _ ⟨same _ _, rfl, rfl, rfl, .inl ⟨rfl, fun h => e2 h.2⟩⟩
  · have hz : (!v5 == BitVec.zero 64) = true := by rw [hv5, decide_eq_false e1]; rfl
    simp only [hz, ↓reduceIte]
    exact Eventually.done _ ⟨same _ _, rfl, rfl, rfl, .inl ⟨rfl, fun h => e1 h.1⟩⟩

-- The proof goes through two writes and a test, which takes more than the default budget.
set_option maxHeartbeats 1600000 in
/-- The vote of the item at the quadword `m` of the argument for the entry of the chain state of the
new block, whose item is at the quadword `J` of the concrete state `X`: the bit of its validator is
set in `prog`, and, unless the item is a timeout, in `target`. -/
private theorem vote_own (s : MachineData) (A X : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (J m : Nat) (hA : 8 * (m + 5) + 8 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hX : 8 * (J + 3 + chainQwords) ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (hv : (qwordAt A m).toNat < validatorLimit)
    (h8 : s.regs.r8.toBitVec = q + BitVec.ofNat 64 (8 * m))
    (h10 : s.regs.r10.toBitVec = p + BitVec.ofNat 64 (8 * (J + (qwordAt A m).toNat / 64)))
    (h11 : s.regs.r11.toBitVec = 1#64 <<< ((qwordAt A m).toNat % 64))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ (Eq (A.At q) ⋆ R)) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Fixed s st.data ∧
        (st.data.dmem =⋆ Eq ((if qwordAt A (m + 3) &&& 1#64 = 0#64 then
            setBit (setBit X (J + 3 + 12 + setQwords) (qwordAt A m)) (J + 3 + 12) (qwordAt A m)
          else setBit X (J + 3 + 12 + setQwords) (qwordAt A m)).At p) ⋆ (Eq (A.At q) ⋆ R)) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 238)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 233⟩ := by
  have hsq : setQwords = 16384 := rfl
  have hcq : chainQwords = 49164 := rfl
  have hvl : validatorLimit = 1048576 := rfl
  have hmX : Holds s.dmem X p (Eq (A.At q) ⋆ R) (J + 3 + chainQwords) := ⟨hm, hX, hXl⟩
  have ek : J + (qwordAt A m).toNat / 64 + 16399 = J + 3 + 12 + setQwords +
    (qwordAt A m).toNat / 64 := by
    omega
  have et : J + (qwordAt A m).toNat / 64 + 15 = J + 3 + 12 + (qwordAt A m).toNat / 64 := by omega
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [h10, add_qwords p _ 16399, ek]
    exact Holds.qword hmX _ (by omega)
  case h_len => exact Holds.len hmX (J + 3 + 12 + setQwords + (qwordAt A m).toNat / 64) (by omega)
  tactic =>
  sym =>
  kstep 0
  case h_mem => tactic =>
    addrs
    rw [h10, add_qwords p _ 16399, ek]
    exact Holds.qword hmX _ (by omega)
  case h_len => exact Holds.len hmX (J + 3 + 12 + setQwords + (qwordAt A m).toNat / 64) (by omega)
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [h8, h10, add_qwords q m 3, add_qwords p _ 16399, ek]
    exact qword_sep (m + 3) (arg_of (Holds.store hmX (J + 3 + 12 + setQwords + (qwordAt A m).toNat /
      64) (qwordAt X (J + 3 + 12 + setQwords + (qwordAt A m).toNat / 64) ||| s.regs.r11.toBitVec)
      (by omega)).1) (by omega) hAl
  case h_len => exact length_qword (m + 3) (by omega)
  kstep 2
  tactic =>
  rename_i v1 st1
  have hv1 : v1 = qwordAt A (m + 3) &&& 1#64 := by
    simp only [v1, qwordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  by_cases ht : qwordAt A (m + 3) &&& 1#64 = 0#64
  · have hz : (!v1 == BitVec.zero 64) = false := by rw [hv1, ht]; rfl
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    clear hz hv1
    clear_value v1
    sym =>
    kstep 1
    case h_mem => tactic =>
      addrs
      rw [h10, add_qwords p _ 16399, ek, add_qwords p _ 15, et]
      exact Holds.qword (Holds.store hmX (J + 3 + 12 + setQwords + (qwordAt A m).toNat / 64)
        (qwordAt X (J + 3 + 12 + setQwords + (qwordAt A m).toNat / 64) ||| s.regs.r11.toBitVec)
        (by omega)) _ (by omega)
    case h_len =>
      exact Holds.len (Holds.store hmX (J + 3 + 12 + setQwords + (qwordAt A m).toNat / 64)
        (qwordAt X (J + 3 + 12 + setQwords + (qwordAt A m).toNat / 64) ||| s.regs.r11.toBitVec)
        (by omega)) (J + 3 + 12 + (qwordAt A m).toNat / 64) (by omega)
    tactic =>
    sym =>
    kstep 0
    case h_mem => tactic =>
      addrs
      rw [h10, add_qwords p _ 16399, ek, add_qwords p _ 15, et]
      exact Holds.qword (Holds.store hmX (J + 3 + 12 + setQwords + (qwordAt A m).toNat / 64)
        (qwordAt X (J + 3 + 12 + setQwords + (qwordAt A m).toNat / 64) ||| s.regs.r11.toBitVec)
        (by omega)) _ (by omega)
    case h_len =>
      exact Holds.len (Holds.store hmX (J + 3 + 12 + setQwords + (qwordAt A m).toNat / 64)
        (qwordAt X (J + 3 + 12 + setQwords + (qwordAt A m).toNat / 64) ||| s.regs.r11.toBitVec)
        (by omega)) (J + 3 + 12 + (qwordAt A m).toNat / 64) (by omega)
    tactic =>
    sym =>
    kstep 0
    tactic =>
    refine Eventually.done _ ⟨⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
      ?_, rfl⟩
    have hs := (Holds.store (Holds.store hmX (J + 3 + 12 + setQwords + (qwordAt A m).toNat / 64)
      (qwordAt X (J + 3 + 12 + setQwords + (qwordAt A m).toNat / 64) ||| s.regs.r11.toBitVec)
      (by omega)) (J + 3 + 12 + (qwordAt A m).toNat / 64)
      (qwordAt (setQword X (J + 3 + 12 + setQwords + (qwordAt A m).toNat / 64)
      (qwordAt X (J + 3 + 12 + setQwords + (qwordAt A m).toNat / 64) ||| s.regs.r11.toBitVec))
      (J + 3 + 12 + (qwordAt A m).toNat / 64) ||| s.regs.r11.toBitVec) (by omega)).1
    rw [ite_eq_left ht, setBit, setBit, ← h11]
    addrs
    rw [h10, add_qwords p _ 16399, ek, add_qwords p _ 15, et]
    exact hs
  · have hz : (!v1 == BitVec.zero 64) = true := by rw [hv1]; simpa using ht
    simp only [hz, ↓reduceIte]
    refine Eventually.done _ ⟨⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
      ?_, rfl⟩
    rw [ite_eq_right ht, setBit, ← h11]
    addrs
    rw [h10, add_qwords p _ 16399, ek]
    exact (Holds.store hmX (J + 3 + 12 + setQwords + (qwordAt A m).toNat / 64) (qwordAt X
      (J + 3 + 12 + setQwords + (qwordAt A m).toNat / 64) ||| s.regs.r11.toBitVec) (by omega)).1

/-- The step to the next item: `r8` goes on by one item, and one fewer is left in `rcx`. -/
private theorem vote_next (s : MachineData) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.r8.toBitVec = s.regs.r8.toBitVec + 48#64 ∧
        st.data.regs.rcx.toBitVec = s.regs.rcx.toBitVec - 1#64 ∧
        st.pc = (if s.regs.rcx.toBitVec - 1#64 = 0#64
          then (onBlockProg n δt).toExecutable.addrOf 242
          else (onBlockProg n δt).toExecutable.addrOf 207))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 238⟩ := by
  have same : ∀ (c r8 : UInt64) (st : StatusFlags),
      Preserved s { s with regs := { s.regs with rcx := c, r8 := r8 }, status := st } :=
    fun _ _ _ => ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  sym =>
  kstep 3
  tactic =>
  rename_i k' st1 a' st2
  have hk : k' = s.regs.r8.toBitVec + 48#64 := by
    simp only [k', Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact BitVec.add_comm _ _
  have ha : a' = s.regs.rcx.toBitVec - 1#64 := by
    simp only [a', Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  by_cases h0 : s.regs.rcx.toBitVec - 1#64 = 0#64
  · have hz : (!a' == BitVec.zero 64) = false := by rw [ha, h0]; rfl
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact Eventually.done _ ⟨same _ _ _, rfl, hk, ha, (ite_eq_left h0).symm⟩
  · have hz : (!a' == BitVec.zero 64) = true := by rw [ha]; simpa using h0
    simp only [hz, ↓reduceIte]
    exact Eventually.done _ ⟨same _ _ _, rfl, hk, ha, (ite_eq_right h0).symm⟩

/-- One turn of the loop over the attestations: the votes of the item at the quadword `m` of the
argument, in the chain state of the new block, whose item is at the quadword `J` of the concrete
state `X`. -/
private theorem vote_turn (s : MachineData) (A X : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (J m : Nat) (hA : 8 * (m + 5) + 8 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hX : 8 * (J + 3 + chainQwords) ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (hv : (qwordAt A m).toNat < validatorLimit)
    (h8 : s.regs.r8.toBitVec = q + BitVec.ofNat 64 (8 * m))
    (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * J))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ (Eq (A.At q) ⋆ R)) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Saved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.r8.toBitVec = s.regs.r8.toBitVec + 48#64 ∧
        st.data.regs.rcx.toBitVec = s.regs.rcx.toBitVec - 1#64 ∧
        (st.data.dmem =⋆ Eq ((voteItem X (J + 3) (itemAt A m)).At p) ⋆ (Eq (A.At q) ⋆ R)) ∧
        st.pc = (if s.regs.rcx.toBitVec - 1#64 = 0#64
          then (onBlockProg n δt).toExecutable.addrOf 242
          else (onBlockProg n δt).toExecutable.addrOf 207))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 207⟩ := by
  have hw : (itemAt A m).val.toNat < validatorLimit := hv
  have hl : (voteFin X (J + 3) (itemAt A m)).length = X.length := length_voteFin hw hX
  refine eventually_trans _ _ _ _ (vote_bit n s A p q _ J m (by omega) hAl h8 hdx (arg_of hm)) ?_
  rintro ⟨s1, pc1⟩ ⟨hf1, hd1, h101, h111, hpc1⟩
  dsimp only at hf1 hd1 h101 h111 hpc1
  subst hpc1
  refine eventually_trans _ _ _ _
    (vote_fin n s1 A X p q R J m hA hAl hX hXl hv (by rw [hf1.2.2.2]; exact h8)
      (by rw [hf1.2.1]; exact hdx) h101 h111 (by rw [hd1]; exact hm)) ?_
  rintro ⟨s2, pc2⟩ ⟨hf2, h102, h112, hm2, hpc2⟩
  dsimp only at hf2 h102 h112 hm2 hpc2
  subst hpc2
  have hf12 := hf1.trans hf2
  refine eventually_trans _ _ _ _
    (vote_look n s2 A _ p q R J m hA hAl (by rw [hl]; exact hX) (by rw [hl]; exact hXl)
      (by rw [hf12.2.2.2]; exact h8) (by rw [hf12.2.1]; exact hdx) hm2) ?_
  rintro ⟨s3, pc3⟩ ⟨hf3, h103, h113, hd3, hown⟩
  dsimp only at hf3 h103 h113 hd3 hown
  have hf13 := hf12.trans hf3
  have hm3 : s3.dmem =⋆ Eq ((voteFin X (J + 3) (itemAt A m)).At p) ⋆ (Eq (A.At q) ⋆ R) := by
    rw [hd3]; exact hm2
  rcases hown with ⟨hpc3, hno⟩ | ⟨hpc3, hyes⟩
  · subst hpc3
    have e : voteItem X (J + 3) (itemAt A m) = voteFin X (J + 3) (itemAt A m) := ite_eq_right hno
    refine eventually_weaken _ _ _ _ ?_ (vote_next n s3)
    rintro ⟨s4, pc4⟩ ⟨hp4, hdx4, h84, hcx4, hpc4⟩
    dsimp only at hp4 hdx4 h84 hcx4 hpc4
    refine ⟨hf13.1.trans hp4.saved, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdx4]; exact hf13.2.1
    · rw [h84, hf13.2.2.2]
    · rw [hcx4, hf13.2.2.1]
    · rw [e, hp4.2.2.2.1]; exact hm3
    · rw [hf13.2.2.1] at hpc4; exact hpc4
  · subst hpc3
    have e : voteItem X (J + 3) (itemAt A m) =
        (if qwordAt A (m + 3) &&& 1#64 = 0#64 then
          setBit (setBit (voteFin X (J + 3) (itemAt A m)) (J + 3 + 12 + setQwords) (qwordAt A m))
            (J + 3 + 12) (qwordAt A m)
        else setBit (voteFin X (J + 3) (itemAt A m)) (J + 3 + 12 + setQwords) (qwordAt A m)) :=
      ite_eq_left hyes
    refine eventually_trans _ _ _ _
      (vote_own n s3 A _ p q R J m hA hAl (by rw [hl]; exact hX) (by rw [hl]; exact hXl) hv
        (by rw [hf13.2.2.2]; exact h8) (by rw [h103, h102]; exact h101)
        (by rw [h113, h112]; exact h111) hm3) ?_
    rintro ⟨s4, pc4⟩ ⟨hf4, hm4, hpc4⟩
    dsimp only at hf4 hm4 hpc4
    subst hpc4
    have hf14 := hf13.trans hf4
    refine eventually_weaken _ _ _ _ ?_ (vote_next n s4)
    rintro ⟨s5, pc5⟩ ⟨hp5, hdx5, h85, hcx5, hpc5⟩
    dsimp only at hp5 hdx5 h85 hcx5 hpc5
    refine ⟨hf14.1.trans hp5.saved, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdx5]; exact hf14.2.1
    · rw [h85, hf14.2.2.2]
    · rw [hcx5, hf14.2.2.1]
    · rw [e, hp5.2.2.2.1]; exact hm4
    · rw [hf14.2.2.1] at hpc5; exact hpc5

/-- The loop over the attestations: the votes of the `N` items of the argument, of which there is at
least one, in the chain state of the new block, whose item is at the quadword `J` of the concrete
state `X`. -/
private theorem vote_loop (s : MachineData) (A X : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (J N : Nat) (hN1 : 1 ≤ N) (hN : N ≤ blockAttCapacity)
    (hA : 8 * 54 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hX : 8 * (J + 3 + chainQwords) ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (hv : ∀ k < N, (qwordAt A (6 + 6 * k)).toNat < validatorLimit)
    (hcx : s.regs.rcx.toBitVec.toNat = N) (h8 : s.regs.r8.toBitVec = q + 48#64)
    (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * J))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ (Eq (A.At q) ⋆ R)) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Saved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧
        (st.data.dmem =⋆ Eq ((voteItems A X (J + 3) N).At p) ⋆ (Eq (A.At q) ⋆ R)) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 242)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 207⟩ := by
  have hcap : blockAttCapacity = 8 := rfl
  refine tailrec_loop
    (onLoop := fun (k : Nat) st => st.pc = (onBlockProg n δt).toExecutable.addrOf 207 ∧
      Saved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧ st.data.regs.rcx.toBitVec.toNat = k ∧
      1 ≤ k ∧ k ≤ N ∧
      st.data.regs.r8.toBitVec = q + BitVec.ofNat 64 (8 * (6 + 6 * (N - k))) ∧
      (st.data.dmem =⋆ Eq ((voteItems A X (J + 3) (N - k)).At p) ⋆ (Eq (A.At q) ⋆ R)))
    (onExit := fun _ st => Saved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧
        (st.data.dmem =⋆ Eq ((voteItems A X (J + 3) N).At p) ⋆ (Eq (A.At q) ⋆ R)) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 242)
    (· < ·) Nat.lt_wfRel.wf N ?_ ?_ (fun _ h => h)
  · refine ⟨rfl, Saved.refl s, rfl, hcx, hN1, Nat.le_refl N, ?_, ?_⟩
    · rw [h8, Nat.sub_self]
    · rw [Nat.sub_self]; exact hm
  · rintro k ⟨st, pc⟩ ⟨hpc, hk, hdx', hcx', hk1, hkN, h8', hm'⟩
    dsimp only at hpc hk hdx' hcx' h8' hm'
    subst hpc
    have hlen : (voteItems A X (J + 3) (N - k)).length = X.length :=
      length_voteItems (fun j hj => hv j (by omega)) hX
    refine eventually_weaken _ _ _ _ ?_
      (vote_turn n st A (voteItems A X (J + 3) (N - k)) p q R J (6 + 6 * (N - k)) (by omega) hAl
        (by rw [hlen]; exact hX) (by rw [hlen]; exact hXl) (hv (N - k) (by omega)) h8'
        (by rw [hdx']; exact hdx) hm')
    rintro ⟨st2, pc2⟩ ⟨hk2, hdx2, h82, hcx2, hm2, hpc2⟩
    dsimp only at hk2 hdx2 h82 hcx2 hm2 hpc2
    have hm3 : st2.dmem =⋆ Eq ((voteItems A X (J + 3) (N - k + 1)).At p) ⋆ (Eq (A.At q) ⋆ R) := hm2
    have h83 : st2.regs.r8.toBitVec = q + BitVec.ofNat 64 (8 * (6 + 6 * (N - k + 1))) := by
      rw [h82, h8', show (48#64 : BitVec 64) = BitVec.ofNat 64 (8 * 6) from rfl, add_qwords,
        show 6 + 6 * (N - k) + 6 = 6 + 6 * (N - k + 1) by omega]
    have hcx3 : st2.regs.rcx.toBitVec.toNat = k - 1 := by
      rw [hcx2, BitVec.toNat_sub, hcx']
      have := st.regs.rcx.toBitVec.isLt
      simp only [show (1#64).toNat = 1 from rfl]
      omega
    have hkk := hk.trans hk2
    have hdd := hdx2.trans hdx'
    by_cases hz : k = 1
    · have h0 : st.regs.rcx.toBitVec - 1#64 = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [← hcx2, hcx3, hz]; rfl
      rw [ite_eq_left h0] at hpc2
      refine .break ⟨hkk, hdd, ?_, hpc2⟩
      rw [show N - k + 1 = N by omega] at hm3
      exact hm3
    · have h0 : ¬ st.regs.rcx.toBitVec - 1#64 = 0#64 := by
        intro h
        have := congrArg BitVec.toNat h
        rw [← hcx2, hcx3] at this
        simp at this; omega
      rw [ite_eq_right h0] at hpc2
      have e : N - k + 1 = N - (k - 1) := by omega
      refine .loop (k - 1) ⟨hpc2, hkk, hdd, hcx3, by omega, by omega, ?_, ?_⟩
        (by omega) (fun _ h => h)
      · rw [h83, e]
      · rw [← e]; exact hm3

/-- The votes in the chain state of the new block, whose item is at the quadword `J` of the concrete
state `X`: from the label `.LblockCopied` to the label `.LblockVoted`. -/
private theorem votes (s : MachineData) (A X : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (J : Nat) (hA : 8 * 54 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hX : 8 * (J + 3 + chainQwords) ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (hN : (qwordAt A 5).toNat ≤ blockAttCapacity)
    (hv : ∀ k < (qwordAt A 5).toNat, (qwordAt A (6 + 6 * k)).toNat < validatorLimit)
    (hsi : s.regs.rsi.toBitVec = q) (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * J))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ (Eq (A.At q) ⋆ R)) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Saved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧
        (st.data.dmem =⋆ Eq ((voteItems A (setQword (setQword X (J + 3) (qwordAt A 0)) (J + 4)
          (qwordAt A 3)) (J + 3) (qwordAt A 5).toNat).At p) ⋆ (Eq (A.At q) ⋆ R)) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 242)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 198⟩ := by
  have hcq : chainQwords = 49164 := rfl
  have hlen : (setQword (setQword X (J + 3) (qwordAt A 0)) (J + 4) (qwordAt A 3)).length =
      X.length := by
    rw [length_setQword _ (by rw [length_setQword _ (by omega)]; omega),
      length_setQword _ (by omega)]
  refine eventually_trans _ _ _ _ (vote_put n s A X p q R J hA hAl (by omega) hXl hsi hdx hm) ?_
  rintro ⟨s1, pc1⟩ ⟨hs1, hdx1, hm1, hpc1⟩
  dsimp only at hs1 hdx1 hm1 hpc1
  subst hpc1
  refine eventually_trans _ _ _ _
    (vote_head n s1 A q _ hA hAl (by rw [hs1.2.2.2.2]; exact hsi) (arg_of hm1)) ?_
  rintro ⟨s2, pc2⟩ ⟨hp2, hdx2, hcx2, h82, hpc2⟩
  dsimp only at hp2 hdx2 hcx2 h82 hpc2
  have hs2 := hs1.trans hp2.saved
  have hdd := hdx2.trans hdx1
  have hm2 : s2.dmem =⋆ Eq ((setQword (setQword X (J + 3) (qwordAt A 0)) (J + 4)
      (qwordAt A 3)).At p) ⋆ (Eq (A.At q) ⋆ R) := by rw [hp2.2.2.2.1]; exact hm1
  by_cases h0 : qwordAt A 5 = 0#64
  · rw [ite_eq_left h0] at hpc2
    refine Eventually.done _ ⟨hs2, hdd, ?_, hpc2⟩
    rw [h0]
    exact hm2
  · rw [ite_eq_right h0] at hpc2
    subst hpc2
    have h1 : 1 ≤ (qwordAt A 5).toNat := by
      have : (qwordAt A 5).toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
      omega
    refine eventually_weaken _ _ _ _ ?_
      (vote_loop n s2 A _ p q R J (qwordAt A 5).toNat h1 hN hA hAl (by rw [hlen]; exact hX)
        (by rw [hlen]; exact hXl) hv (by rw [hcx2]) h82 (by rw [hdd]; exact hdx) hm2)
    rintro ⟨s3, pc3⟩ ⟨hs3, hdx3, hm3, hpc3⟩
    dsimp only at hs3 hdx3 hm3 hpc3
    exact ⟨hs2.trans hs3, hdx3.trans hdd, hm3, hpc3⟩

omit [WellFormedLayout (onBlockProg n δt)] in
private theorem chain_bounds {B : List UInt8} (hB : 8 * stateQwords ≤ B.length)
    (hc : blockCount B < blockCapacity) :
    8 * (blockAt (blockCount B) + 3 + chainQwords) ≤ B.length := by
  have e : blockAt (blockCount B) = 102 + 49167 * blockCount B := rfl
  have h1 : chainQwords = 49164 := rfl
  have h2 : stateQwords = 788864 := rfl
  have h3 : blockCapacity = 16 := rfl
  omega

/-- **The votes of the new block.** From the label `.LblockCopied`, with the pointer `p` to the
concrete state in `rdi`, the pointer `q` to the block argument `A` in `rsi`, and in `rdx` the
pointer to the item of the new block, which the concrete state holds after its blocks
(`startState`), when the argument carries at most `blockAttCapacity` attestations and the `val` of
each is below `validatorLimit`, every execution in kraken's semantics reaches the label
`.LblockVoted` with the chain state of the new block changed as `voteState`
(`OnBlock/Correctness/Model/Votes.lean`) says: its latest block and its slot are those of the
argument, and the attestations of the argument have voted. The stack pointer, the callee-saved
registers, the two pointers (`Saved`) and `rdx` are then as they were, and so are the block argument
and the memory outside the concrete state. -/
public theorem onBlock_votes (s : MachineData) (A B : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (i : Nat) (hA : 8 * 54 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hB : 8 * stateQwords ≤ B.length) (hBl : B.length ≤ 2 ^ 64)
    (hc : blockCount B < blockCapacity) (hN : (qwordAt A 5).toNat ≤ blockAttCapacity)
    (hv : ∀ k < (qwordAt A 5).toNat, (qwordAt A (6 + 6 * k)).toNat < validatorLimit)
    (hsi : s.regs.rsi.toBitVec = q)
    (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * blockAt (blockCount B)))
    (hm : s.dmem =⋆ Eq ((startState A B i).At p) ⋆ (Eq (A.At q) ⋆ R)) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Saved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧
        (st.data.dmem =⋆ Eq ((voteState A B i).At p) ⋆ (Eq (A.At q) ⋆ R)) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 242)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 198⟩ :=
  votes n s A (startState A B i) p q R (blockAt (blockCount B)) hA hAl
    (by rw [length_startState hB hc]; exact chain_bounds hB hc)
    (by rw [length_startState hB hc]; exact hBl) hN hv hsi hdx hm

end
end GoldilocksAsm
