module

public import GoldilocksAsm.OnBlock.Correctness.ReadBack.ConcreteState

/-! # The parts after the part of `Σ` when a block is accepted

The block procedure writes only the part of `Σ` of a concrete state: the item of the new block, the
caches, the attestations and the number of blocks. So the metadata of the blocks, the part of `Λ`
and the part of `𝒜` are as they were (`qwordAt_acceptedState_after`), and so are the items of the
blocks it has no block for yet (`qwordAt_acceptedState_past`). `SameFrom e X Y` says that the bytes
`Y` have the length of `X` and its quadwords from the index `e` on; each step of the procedure
(`OnBlock/Correctness/Model/`) keeps it. Nothing here depends on the machine. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus.Goldilocks

/-- The bytes `Y` have the length of `X`, and its quadwords from the index `e` on. -/
def SameFrom (e : Nat) (X Y : List UInt8) : Prop :=
  Y.length = X.length ∧ ∀ j, e ≤ j → qwordAt Y j = qwordAt X j

section
variable {e c : Nat} {X Y Z : List UInt8}

theorem SameFrom.refl : SameFrom e X X := ⟨rfl, fun _ _ => rfl⟩

theorem SameFrom.trans (h : SameFrom e X Y) (h' : SameFrom e Y Z) : SameFrom e X Z :=
  ⟨h'.1.trans h.1, fun j hj => (h'.2 j hj).trans (h.2 j hj)⟩

/-- One more quadword before the index `e` is written. -/
theorem SameFrom.set (h : SameFrom e X Y) {j : Nat} (v : BitVec 64) (hj : j < e)
    (hX : 8 * e ≤ X.length) : SameFrom e X (setQword Y j v) := by
  have hl : 8 * j + 8 ≤ Y.length := by rw [h.1]; omega
  exact ⟨(length_setQword v hl).trans h.1,
    fun k hk => (qwordAt_setQword_ne v hl (by omega)).trans (h.2 k hk)⟩

private theorem SameFrom.ite {p : Prop} [Decidable p] (h : SameFrom e X Y) (h' : SameFrom e X Z) :
    SameFrom e X (if p then Y else Z) := by
  split
  · exact h
  · exact h'

/-! ## The steps of the procedure -/

private theorem same_setBit (h : SameFrom e X Y) (hX : 8 * e ≤ X.length) {j : Nat} {v : BitVec 64}
    (hv : v.toNat < validatorLimit) (hj : j + setQwords ≤ e) : SameFrom e X (setBit Y j v) := by
  have h1 : setQwords = 16384 := rfl
  have h2 : validatorLimit = 1048576 := rfl
  exact h.set _ (by omega) hX

private theorem same_voteItem (h : SameFrom e X Y) (hX : 8 * e ≤ X.length) {w : Item}
    (hv : w.val.toNat < validatorLimit) (hc : c + chainQwords ≤ e) :
    SameFrom e X (voteItem Y c w) := by
  have h1 : setQwords = 16384 := rfl
  have h2 : chainQwords = 49164 := rfl
  have hf : SameFrom e X (voteFin Y c w) :=
    SameFrom.ite (same_setBit h hX hv (by omega)) h
  have hp := same_setBit (j := c + 12 + setQwords) hf hX hv (by omega)
  exact SameFrom.ite (SameFrom.ite (same_setBit hp hX hv (by omega)) hp) hf

private theorem same_voteItems (h : SameFrom e X Y) (hX : 8 * e ≤ X.length) {A : List UInt8}
    (hc : c + chainQwords ≤ e) :
    ∀ N, (∀ k < N, (qwordAt A (6 + 6 * k)).toNat < validatorLimit) →
      SameFrom e X (voteItems A Y c N)
  | 0, _ => h
  | N + 1, hv =>
    same_voteItem (same_voteItems h hX hc N fun k hk => hv k (by omega)) hX
      (w := itemAt A (6 + 6 * N)) (hv N (by omega)) hc

private theorem same_finalChain (h : SameFrom e X Y) (hX : 8 * e ≤ X.length) {q : Nat}
    (hc : c + 12 ≤ e) : SameFrom e X (finalChain q Y c) := by
  have hf : SameFrom e X (finalizeChain q Y c) :=
    SameFrom.ite ((h.set _ (by omega) hX).set _ (by omega) hX) h
  exact SameFrom.ite (hf.set _ (by omega) hX) hf

private theorem same_wipe (h : SameFrom e X Y) (hX : 8 * e ≤ X.length) {j : Nat} :
    ∀ k, j + k ≤ e → SameFrom e X (wipe Y j k)
  | 0, _ => h
  | k + 1, hk => (same_wipe h hX k (by omega)).set _ (by omega) hX

private theorem same_advanceChain (h : SameFrom e X Y) (hX : 8 * e ≤ X.length) {k : Nat}
    (hc : c + 12 + k ≤ e) : SameFrom e X (advanceChain Y c k) :=
  same_wipe (((h.set _ (by omega) hX).set _ (by omega) hX).set _ (by omega) hX) hX k hc

private theorem same_eventChain (h : SameFrom e X Y) (hX : 8 * e ≤ X.length) {q δt : Nat}
    (hc : c + chainQwords ≤ e) : SameFrom e X (eventChain q δt Y c) := by
  have h1 : setQwords = 16384 := rfl
  have h2 : chainQwords = 49164 := rfl
  have hj : SameFrom e X (justifyChain Y c) :=
    ((((h.set _ (by omega) hX).set _ (by omega) hX).set _ (by omega) hX).set _ (by omega) hX).set _
      (by omega) hX
  exact SameFrom.ite (same_advanceChain hj hX (by omega))
    (SameFrom.ite (same_advanceChain h hX (by omega)) h)

private theorem same_copyQwords (h : SameFrom e X Y) (hX : 8 * e ≤ X.length) {src dst : Nat} :
    ∀ k, dst + k ≤ e → SameFrom e X (copyQwords Y src dst k)
  | 0, _ => h
  | k + 1, hk => (same_copyQwords h hX k (by omega)).set _ (by omega) hX

end

/-! ## The concrete state after a block is accepted -/

/-- **The quadwords after the item of the new block are as they were when a block is accepted**:
the items of the blocks the concrete state has no block for yet, and everything after the part of
`Σ`. -/
theorem qwordAt_acceptedState_past {n δt : Nat} {A B : List UInt8} {i : Nat}
    (hN : n ≤ validatorLimit) (hB : B.length = stateBytes) (hcB : attCount B ≤ attCapacity)
    (h : Accepts n A B i) {j : Nat} (hj : blockAt (blockCount B) + blockQwords ≤ j) :
    qwordAt (acceptedState n δt A B i) j = qwordAt B j := by
  have h1 : blockQwords = 49167 := rfl
  have h2 : stateBytes = 6310912 := rfl
  have h3 : chainQwords = 49164 := rfl
  have h4 : attQwords = 97 := rfl
  have h5 : blockCapacity = 16 := rfl
  have h6 : blockAt (blockCount B) = 102 + 49167 * blockCount B := rfl
  have hc : blockCount B < blockCapacity := h.1.2.2.2.1
  have hX : 8 * (blockAt (blockCount B) + blockQwords) ≤ B.length := by omega
  have hs : SameFrom (blockAt (blockCount B) + blockQwords) B (startState A B i) :=
    same_copyQwords (((SameFrom.refl.set _ (by omega) hX).set _ (by omega) hX).set _ (by omega) hX)
      hX _ (by omega)
  have hv : SameFrom (blockAt (blockCount B) + blockQwords) B (voteState A B i) :=
    same_voteItems ((hs.set _ (by omega) hX).set _ (by omega) hX) hX (by omega) _
      (vals_of_argChecked hN h.1)
  have he : SameFrom (blockAt (blockCount B) + blockQwords) B (eventState n δt A B i) :=
    same_eventChain (same_finalChain hv hX (by omega)) hX (by omega)
  have hm : SameFrom (blockAt (blockCount B) + blockQwords) B
      (raiseMax (eventState n δt A B i) (blockAt (blockCount B))) :=
    SameFrom.ite (he.set _ (by omega) hX) he
  have hJ : SameFrom (blockAt (blockCount B) + blockQwords) B (justState n δt A B i) :=
    SameFrom.ite ((hm.set _ (by omega) hX).set _ (by omega) hX) hm
  have hF : SameFrom (blockAt (blockCount B) + blockQwords) B (cachedState n δt A B i) :=
    SameFrom.ite (hJ.set _ (by omega) hX) hJ
  rw [qwordAt_acceptedState_of_lt hN hB hcB h (by omega)]
  exact hF.2 j hj

/-- **The quadwords after the part of `Σ` are as they were when a block is accepted.** -/
theorem qwordAt_acceptedState_after {n δt : Nat} {A B : List UInt8} {i : Nat}
    (hN : n ≤ validatorLimit) (hB : B.length = stateBytes) (hcB : attCount B ≤ attCapacity)
    (h : Accepts n A B i) {j : Nat} (hj : sigmaQwords ≤ j) :
    qwordAt (acceptedState n δt A B i) j = qwordAt B j := by
  have h1 : sigmaQwords = 786774 := rfl
  have h2 : blockQwords = 49167 := rfl
  have h3 : blockCapacity = 16 := rfl
  have h4 : blockAt (blockCount B) = 102 + 49167 * blockCount B := rfl
  have hc : blockCount B < blockCapacity := h.1.2.2.2.1
  exact qwordAt_acceptedState_past hN hB hcB h (by omega)

end GoldilocksAsm
