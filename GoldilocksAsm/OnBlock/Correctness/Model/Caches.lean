module

public import GoldilocksAsm.OnBlock.Correctness.Model.Events

/-! # The block procedure, step by step: the finality caches of the concrete state

After the height events, the concrete state itself follows the new chain state: `hmax` is raised and
`J` and `hj` are taken when the new justification is greater (`justState`), and `F` moves to the new
finalization when it has a viable descendant (`cachedState`). -/

@[expose] public section

namespace GoldilocksAsm

open Consensus.Goldilocks

/-! ## The finality caches of the concrete state after the height events -/

/-- `hmax` of the concrete state `X` raised to the height `h` of the chain state of the item at the
quadword `I`. -/
def raiseMax (X : List UInt8) (I : Nat) : List UInt8 :=
  if (qwordAt X 101).toNat < (qwordAt X (I + 5)).toNat then setQword X 101 (qwordAt X (I + 5))
  else X

/-- The test for taking the justification of the chain state of the item at the quadword `I` of `X`,
in the tree of the first `k` blocks: its `hj` and `J` are greater than those of the concrete state
in the lexicographic order, and `F` is the block with the root `J` of the chain state or one of its
ancestors. -/
def TakesJ (X : List UInt8) (k I : Nat) : Prop :=
  ((qwordAt X 100).toNat < (qwordAt X (I + 9)).toNat ∨
    (qwordAt X 100 = qwordAt X (I + 9) ∧ (qwordAt X 99).toNat < (qwordAt X (I + 8)).toNat)) ∧
  anc (treeTo X k) (qwordAt X 98).toNat (qwordAt X (I + 8)).toNat = true

instance (X : List UInt8) (k I : Nat) : Decidable (TakesJ X k I) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- `J` and `hj` of the concrete state `X` after the chain state of the item at the quadword `I`:
those of the chain state when the test `TakesJ` holds. -/
def takeJ (X : List UInt8) (k I : Nat) : List UInt8 :=
  if TakesJ X k I then setQword (setQword X 99 (qwordAt X (I + 8))) 100 (qwordAt X (I + 9)) else X

theorem length_raiseMax {X : List UInt8} {I : Nat} (h : 8 * 102 ≤ X.length) :
    (raiseMax X I).length = X.length := by
  unfold raiseMax
  split
  · exact length_setQword _ (by omega)
  · rfl

/-- Raising `hmax` leaves every other quadword as it was. -/
theorem qwordAt_raiseMax_of_ne {X : List UInt8} {I j : Nat} (h : 8 * 102 ≤ X.length)
    (hj : j ≠ 101) : qwordAt (raiseMax X I) j = qwordAt X j := by
  unfold raiseMax
  split
  · exact qwordAt_setQword_ne _ (by omega) hj
  · rfl

theorem length_takeJ {X : List UInt8} {k I : Nat} (h : 8 * 102 ≤ X.length) :
    (takeJ X k I).length = X.length := by
  unfold takeJ
  split
  · rw [length_setQword _ (by rw [length_setQword _ (by omega)]; omega),
      length_setQword _ (by omega)]
  · rfl

/-- Taking the justification leaves every quadword but `J` and `hj` of the concrete state as it
was. -/
theorem qwordAt_takeJ_of_ne {X : List UInt8} {k I j : Nat} (h : 8 * 102 ≤ X.length)
    (h99 : j ≠ 99) (h100 : j ≠ 100) : qwordAt (takeJ X k I) j = qwordAt X j := by
  unfold takeJ
  split
  · rw [qwordAt_setQword_ne _ (by rw [length_setQword _ (by omega)]; omega) h100,
      qwordAt_setQword_ne _ (by omega) h99]
  · rfl

/-- The concrete state `B` after the height events of a new block (`eventState`) and then the update
of `hmax`, `J` and `hj` of the concrete state from the chain state of its item, for `n` validators
and the timeout delay `δt`. The tree is that of the blocks of the concrete state and the new
block. -/
def justState (n δt : Nat) (A B : List UInt8) (i : Nat) : List UInt8 :=
  takeJ (raiseMax (eventState n δt A B i) (blockAt (blockCount B))) (blockCount B + 1)
    (blockAt (blockCount B))

section
variable {n δt : Nat} {A B : List UInt8} {i : Nat}

theorem length_justState (hB : 8 * stateQwords ≤ B.length) (hc : blockCount B < blockCapacity)
    (hv : ∀ k < (qwordAt A 5).toNat, (qwordAt A (6 + 6 * k)).toNat < validatorLimit) :
    (justState n δt A B i).length = B.length := by
  have h2 : stateQwords = 788864 := rfl
  have hl := length_eventState (n := n) (δt := δt) (i := i) hB hc hv
  rw [justState, length_takeJ (by rw [length_raiseMax (by omega)]; omega),
    length_raiseMax (by omega), hl]

/-- The update of `hmax`, `J` and `hj` of the concrete state leaves every other quadword as the
height events left it. -/
theorem qwordAt_justState_of_ne (hB : 8 * stateQwords ≤ B.length)
    (hc : blockCount B < blockCapacity)
    (hv : ∀ k < (qwordAt A 5).toNat, (qwordAt A (6 + 6 * k)).toNat < validatorLimit) {j : Nat}
    (h99 : j ≠ 99) (h100 : j ≠ 100) (h101 : j ≠ 101) :
    qwordAt (justState n δt A B i) j = qwordAt (eventState n δt A B i) j := by
  have h2 : stateQwords = 788864 := rfl
  have hl := length_eventState (n := n) (δt := δt) (i := i) hB hc hv
  rw [justState, qwordAt_takeJ_of_ne (by rw [length_raiseMax (by omega)]; omega) h99 h100,
    qwordAt_raiseMax_of_ne (by omega) h101]

end

/-! ## `F` of the concrete state after the update of `J` and `hj` -/

/-- The block at index `e` of `X` is viable below the finalization of the chain state of the item at
the quadword `I`, in the tree of the first `k` blocks: it is the block with that root `F` or one of
its descendants, and its height `h` is at least `hmax`, or is one below `hmax` while `hj` is more
than one below `hmax` or the block is the block with the root `J` of the concrete state or one of
its descendants. -/
def Viable (X : List UInt8) (k I e : Nat) : Prop :=
  anc (treeTo X k) (qwordAt X (I + 10)).toNat (qwordAt X (blockAt e)).toNat = true ∧
  ((qwordAt X 101).toNat ≤ (qwordAt X (blockAt e + 5)).toNat ∨
    ((qwordAt X (blockAt e + 5)).toNat + 1 = (qwordAt X 101).toNat ∧
      ((qwordAt X 100).toNat + 1 < (qwordAt X 101).toNat ∨
        anc (treeTo X k) (qwordAt X 99).toNat (qwordAt X (blockAt e)).toNat = true)))

instance (X : List UInt8) (k I e : Nat) : Decidable (Viable X k I e) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The test for taking the finalization of the chain state of the item at the quadword `I` of `X`,
in the tree of the first `k` blocks: its `F` is another root than `F` of the concrete state, `F` of
the concrete state is one of its ancestors, it is the block with the root `J` of the concrete state
or one of its ancestors, and one of the `k` blocks is viable below it. -/
def MovesF (X : List UInt8) (k I : Nat) : Prop :=
  qwordAt X 98 ≠ qwordAt X (I + 10) ∧
  anc (treeTo X k) (qwordAt X 98).toNat (qwordAt X (I + 10)).toNat = true ∧
  anc (treeTo X k) (qwordAt X (I + 10)).toNat (qwordAt X 99).toNat = true ∧
  ∃ e, e < k ∧ Viable X k I e

instance (X : List UInt8) (k I : Nat) : Decidable (MovesF X k I) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- `F` of the concrete state `X` after the chain state of the item at the quadword `I`: that of the
chain state when the test `MovesF` holds. -/
def moveF (X : List UInt8) (k I : Nat) : List UInt8 :=
  if MovesF X k I then setQword X 98 (qwordAt X (I + 10)) else X

theorem length_moveF {X : List UInt8} {k I : Nat} (h : 8 * 102 ≤ X.length) :
    (moveF X k I).length = X.length := by
  unfold moveF
  split
  · exact length_setQword _ (by omega)
  · rfl

/-- Taking the finalization leaves every quadword but `F` of the concrete state as it was. -/
theorem qwordAt_moveF_of_ne {X : List UInt8} {k I j : Nat} (h : 8 * 102 ≤ X.length)
    (hj : j ≠ 98) : qwordAt (moveF X k I) j = qwordAt X j := by
  unfold moveF
  split
  · exact qwordAt_setQword_ne _ (by omega) hj
  · rfl

/-- The concrete state `B` after the update of `hmax`, `J` and `hj` from the chain state of the item
of a new block (`justState`) and then the update of `F` of the concrete state from it, for `n`
validators and the timeout delay `δt`. The tree is that of the blocks of the concrete state and the
new block. -/
def cachedState (n δt : Nat) (A B : List UInt8) (i : Nat) : List UInt8 :=
  moveF (justState n δt A B i) (blockCount B + 1) (blockAt (blockCount B))

section
variable {n δt : Nat} {A B : List UInt8} {i : Nat}

theorem length_cachedState (hB : 8 * stateQwords ≤ B.length) (hc : blockCount B < blockCapacity)
    (hv : ∀ k < (qwordAt A 5).toNat, (qwordAt A (6 + 6 * k)).toNat < validatorLimit) :
    (cachedState n δt A B i).length = B.length := by
  have h2 : stateQwords = 788864 := rfl
  have hl := length_justState (n := n) (δt := δt) (i := i) hB hc hv
  rw [cachedState, length_moveF (by omega), hl]

/-- The update of `F` of the concrete state leaves every other quadword as the update of `hmax`, `J`
and `hj` left it. -/
theorem qwordAt_cachedState_of_ne (hB : 8 * stateQwords ≤ B.length)
    (hc : blockCount B < blockCapacity)
    (hv : ∀ k < (qwordAt A 5).toNat, (qwordAt A (6 + 6 * k)).toNat < validatorLimit) {j : Nat}
    (h98 : j ≠ 98) : qwordAt (cachedState n δt A B i) j = qwordAt (justState n δt A B i) j := by
  have h2 : stateQwords = 788864 := rfl
  have hl := length_justState (n := n) (δt := δt) (i := i) hB hc hv
  rw [cachedState, qwordAt_moveF_of_ne (by omega) h98]

end

end GoldilocksAsm
