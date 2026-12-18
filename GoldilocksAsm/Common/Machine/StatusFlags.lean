module

public import Kraken.X64.Semantics

/-! # The x86-64 flags after a comparison and after an addition, and branching on them

`cmp` subtracts its second operand from its first and keeps only the x86-64 flags. The facts here
read the flags that the programs branch on, in the form kraken's semantics computes them: after
`cmp` the zero flag says whether the two quadwords are equal, and the carry flag says whether the
first is below the second as unsigned numbers; after `add` the carry flag says whether the sum does
not fit in a quadword. -/

public section

namespace GoldilocksAsm

/-- The zero flag after `cmp`: the difference is zero exactly when the two quadwords are equal. -/
theorem sub_beq_zero (a b : BitVec 64) : (a - b == BitVec.zero 64) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro h0; apply h
    have e : a - b + b = BitVec.zero 64 + b := by rw [h0]
    rw [BitVec.sub_add_cancel] at e
    simpa using e

/-- The carry flag after `cmp`: the unsigned difference wraps exactly when the first quadword is
below the second. -/
theorem cf_sub (a b : BitVec 64) :
    ((a - b).unsigned != a.unsigned - b.unsigned) = decide (a.toNat < b.toNat) := by
  simp only [BitVec.unsigned, bne, BitVec.toNat_sub]
  by_cases h : a.toNat < b.toNat
  · simp only [h, decide_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]; omega
  · simp only [h, decide_false, Bool.not_eq_false', beq_iff_eq]; omega

/-- The carry flag after `add`: the unsigned sum wraps exactly when it does not fit in a
quadword. -/
theorem cf_add (a b : BitVec 64) :
    ((a + b).unsigned != a.unsigned + b.unsigned) = decide (2 ^ 64 ≤ a.toNat + b.toNat) := by
  have := a.isLt
  have := b.isLt
  simp only [BitVec.unsigned, bne, BitVec.toNat_add]
  by_cases h : 2 ^ 64 ≤ a.toNat + b.toNat
  · simp only [h, decide_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]; omega
  · simp only [h, decide_false, Bool.not_eq_false', beq_iff_eq]; omega

/-- A property of a conditional holds when it holds of each side under the condition: how the
proofs split an execution at a conditional jump. -/
theorem ite_elim {α : Sort _} (Q : α → Prop) (c : Prop) [Decidable c] (a b : α)
    (ht : c → Q a) (hf : ¬ c → Q b) : Q (if c then a else b) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ht h
  · simp only [h, ↓reduceIte]; exact hf h

end GoldilocksAsm
