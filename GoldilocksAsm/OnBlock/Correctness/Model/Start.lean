module

public import GoldilocksAsm.OnBlock.Correctness.Model.Checks

/-! # The block procedure, step by step: the item of the new block

What the procedure writes first once a block is accepted (`startState`): after the blocks of the
concrete state, the `root` and the `parent` of the argument, and a copy of the chain state of the
parent. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus.Goldilocks

/-! ## The item of the new block -/

/-- The concrete state `B` with the item of a new block started after its blocks: the `root` and the
`parent` of the block argument `A`, and a copy of the chain state of the block at index `i`. The
number of blocks is as it was, so the abstract value of the concrete state is unchanged. -/
def startState (A B : List UInt8) (i : Nat) : List UInt8 :=
  copyQwords
    (setQword (setQword (setQword B (blockAt (blockCount B)) (qwordAt A 0))
      (blockAt (blockCount B) + 1) 1#64) (blockAt (blockCount B) + 2) (qwordAt A 2))
    (blockAt i + 3) (blockAt (blockCount B) + 3) chainQwords

/-- The concrete state with the three quadwords before the chain state of the new block written. -/
theorem startState_eq (A B : List UInt8) (i : Nat) :
    startState A B i = copyQwords
      (setQword (setQword (setQword B (blockAt (blockCount B)) (qwordAt A 0))
        (blockAt (blockCount B) + 1) 1#64) (blockAt (blockCount B) + 2) (qwordAt A 2))
      (blockAt i + 3) (blockAt (blockCount B) + 3) chainQwords := rfl

section
variable {A B : List UInt8} {i : Nat}

theorem slot_bounds (hc : blockCount B < blockCapacity) :
    blockAt (blockCount B) + 3 + chainQwords ≤ stateQwords := by
  have e : blockAt (blockCount B) = 102 + 49167 * blockCount B := rfl
  have h1 : chainQwords = 49164 := rfl
  have h2 : stateQwords = 788864 := rfl
  have h3 : blockCapacity = 16 := rfl
  omega

private theorem length_head (hB : 8 * stateQwords ≤ B.length) (hc : blockCount B < blockCapacity) :
    (setQword (setQword (setQword B (blockAt (blockCount B)) (qwordAt A 0))
      (blockAt (blockCount B) + 1) 1#64) (blockAt (blockCount B) + 2) (qwordAt A 2)).length =
      B.length := by
  have := slot_bounds hc
  rw [length_setQword _ (by rw [length_setQword _ (by rw [length_setQword _ (by omega)]; omega),
      length_setQword _ (by omega)]; omega),
    length_setQword _ (by rw [length_setQword _ (by omega)]; omega), length_setQword _ (by omega)]

private theorem qwordAt_head (hB : 8 * stateQwords ≤ B.length) (hc : blockCount B < blockCapacity)
    (j : Nat) :
    qwordAt (setQword (setQword (setQword B (blockAt (blockCount B)) (qwordAt A 0))
      (blockAt (blockCount B) + 1) 1#64) (blockAt (blockCount B) + 2) (qwordAt A 2)) j =
      if j = blockAt (blockCount B) then qwordAt A 0
      else if j = blockAt (blockCount B) + 1 then 1#64
      else if j = blockAt (blockCount B) + 2 then qwordAt A 2 else qwordAt B j := by
  have := slot_bounds hc
  have l1 : (setQword B (blockAt (blockCount B)) (qwordAt A 0)).length = B.length :=
    length_setQword _ (by omega)
  have l2 : (setQword (setQword B (blockAt (blockCount B)) (qwordAt A 0))
      (blockAt (blockCount B) + 1) 1#64).length = B.length := by
    rw [length_setQword _ (by omega), l1]
  by_cases e2 : j = blockAt (blockCount B) + 2
  · subst e2
    rw [qwordAt_setQword_self _ (by omega)]
    simp only [show ¬ blockAt (blockCount B) + 2 = blockAt (blockCount B) by omega,
      show ¬ blockAt (blockCount B) + 2 = blockAt (blockCount B) + 1 by omega, ↓reduceIte]
  · rw [qwordAt_setQword_ne _ (by omega) e2]
    by_cases e1 : j = blockAt (blockCount B) + 1
    · subst e1
      rw [qwordAt_setQword_self _ (by omega)]
      simp only [show ¬ blockAt (blockCount B) + 1 = blockAt (blockCount B) by omega, ↓reduceIte]
    · rw [qwordAt_setQword_ne _ (by omega) e1]
      by_cases e0 : j = blockAt (blockCount B)
      · subst e0
        rw [qwordAt_setQword_self _ (by omega)]
        simp only [↓reduceIte]
      · rw [qwordAt_setQword_ne _ (by omega) e0]
        simp only [e0, e1, e2, ↓reduceIte]

theorem length_startState (hB : 8 * stateQwords ≤ B.length) (hc : blockCount B < blockCapacity) :
    (startState A B i).length = B.length := by
  have := slot_bounds hc
  rw [startState, length_copyQwords (by rw [length_head hB hc]; omega), length_head hB hc]

/-- Starting the new block leaves every quadword before its item as it was: the attestations, the
number of blocks, the roots of `F` and `J`, `hj`, `hmax`, and the blocks the concrete state has. -/
theorem qwordAt_startState_of_lt (hB : 8 * stateQwords ≤ B.length)
    (hc : blockCount B < blockCapacity) {j : Nat} (hj : j < blockAt (blockCount B)) :
    qwordAt (startState A B i) j = qwordAt B j := by
  have := slot_bounds hc
  rw [startState, qwordAt_copyQwords_of_lt (by rw [length_head hB hc]; omega) (by omega),
    qwordAt_head hB hc]
  simp only [show ¬ j = blockAt (blockCount B) by omega,
    show ¬ j = blockAt (blockCount B) + 1 by omega,
    show ¬ j = blockAt (blockCount B) + 2 by omega, ↓reduceIte]

/-- The `root` of the new block is that of the argument. -/
theorem qwordAt_startState_root (hB : 8 * stateQwords ≤ B.length)
    (hc : blockCount B < blockCapacity) :
    qwordAt (startState A B i) (blockAt (blockCount B)) = qwordAt A 0 := by
  have := slot_bounds hc
  rw [startState, qwordAt_copyQwords_of_lt (by rw [length_head hB hc]; omega) (by omega),
    qwordAt_head hB hc]
  simp only [↓reduceIte]

/-- The new block has a parent. -/
theorem qwordAt_startState_has (hB : 8 * stateQwords ≤ B.length)
    (hc : blockCount B < blockCapacity) :
    qwordAt (startState A B i) (blockAt (blockCount B) + 1) = 1#64 := by
  have := slot_bounds hc
  rw [startState, qwordAt_copyQwords_of_lt (by rw [length_head hB hc]; omega) (by omega),
    qwordAt_head hB hc]
  simp only [show ¬ blockAt (blockCount B) + 1 = blockAt (blockCount B) by omega, ↓reduceIte]

/-- The `parent` of the new block is that of the argument. -/
theorem qwordAt_startState_parent (hB : 8 * stateQwords ≤ B.length)
    (hc : blockCount B < blockCapacity) :
    qwordAt (startState A B i) (blockAt (blockCount B) + 2) = qwordAt A 2 := by
  have := slot_bounds hc
  rw [startState, qwordAt_copyQwords_of_lt (by rw [length_head hB hc]; omega) (by omega),
    qwordAt_head hB hc]
  simp only [show ¬ blockAt (blockCount B) + 2 = blockAt (blockCount B) by omega,
    show ¬ blockAt (blockCount B) + 2 = blockAt (blockCount B) + 1 by omega, ↓reduceIte]

/-- The chain state of the new block is a copy of that of the block at index `i`. -/
theorem qwordAt_startState_chain (hB : 8 * stateQwords ≤ B.length)
    (hc : blockCount B < blockCapacity) {j : Nat} (hj : j < chainQwords) :
    qwordAt (startState A B i) (blockAt (blockCount B) + 3 + j) = qwordAt B
      (blockAt i + 3 + j) := by
  have := slot_bounds hc
  have e : ∀ k, blockAt k = 102 + 49167 * k := fun _ => rfl
  have h1 : chainQwords = 49164 := rfl
  have ei := e i
  have ec := e (blockCount B)
  rw [startState, qwordAt_copyQwords (by rw [length_head hB hc]; omega) hj, qwordAt_head hB hc]
  simp only [show ¬ blockAt i + 3 + j = blockAt (blockCount B) by omega,
    show ¬ blockAt i + 3 + j = blockAt (blockCount B) + 1 by omega,
    show ¬ blockAt i + 3 + j = blockAt (blockCount B) + 2 by omega, ↓reduceIte]

end

end GoldilocksAsm
