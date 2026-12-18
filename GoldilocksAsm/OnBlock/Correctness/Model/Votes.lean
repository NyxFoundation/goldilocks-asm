module

public import GoldilocksAsm.OnBlock.Correctness.Model.Start

/-! # The block procedure, step by step: the votes

The state transition starts on the chain state of the new block (`voteState`): its latest block
and its slot become those of the argument, and each attestation the argument carries sets the bit
of its validator in the sets it votes for (`voteItem`). -/

@[expose] public section

namespace GoldilocksAsm

open Consensus.Goldilocks

/-! ## The votes of the new block -/

/-- The bytes `X` with the bit of the validator `v` set, in the set of validators that starts at the
quadword `j`. -/
def setBit (X : List UInt8) (j : Nat) (v : BitVec 64) : List UInt8 :=
  setQword X (j + v.toNat / 64) (qwordAt X (j + v.toNat / 64) ||| 1#64 <<< (v.toNat % 64))

/-- The finality vote of the item `w` in the chain state at the quadword `c` of `X`: when `w` has a
finality pair and it is the pending pair of the chain state, the bit of its validator is set in
the set `fin` of the pending height. -/
def voteFin (X : List UInt8) (c : Nat) (w : Item) : List UInt8 :=
  if ¬ w.flags &&& 2#64 = 0#64 ∧ ¬ qwordAt X (c + 9) = 0#64 ∧ qwordAt X (c + 10) = w.f1 ∧
      qwordAt X (c + 11) = w.f2 then
    setBit X (c + 12 + 2 * setQwords) w.val
  else X

/-- The vote of the item `w` for the entry of the chain state at the quadword `c` of `X`: when `w`
names the height and the block `Th` of the chain state, the bit of its validator is set in `prog`,
and, unless `w` is a timeout, in `target`. -/
def voteOwn (X : List UInt8) (c : Nat) (w : Item) : List UInt8 :=
  if qwordAt X (c + 2) = w.h ∧ qwordAt X (c + 3) = w.T then
    if w.flags &&& 1#64 = 0#64 then setBit (setBit X (c + 12 + setQwords) w.val) (c + 12) w.val
    else setBit X (c + 12 + setQwords) w.val
  else X

/-- The votes of the item `w` in the chain state at the quadword `c` of `X`: the finality vote,
then the vote for the entry. -/
def voteItem (X : List UInt8) (c : Nat) (w : Item) : List UInt8 := voteOwn (voteFin X c w) c w

/-- The votes of the first `k` items of the block argument `A`, in order, in the chain state at
the quadword `c` of `X`. -/
def voteItems (A X : List UInt8) (c : Nat) : Nat → List UInt8
  | 0 => X
  | k + 1 => voteItem (voteItems A X c k) c (itemAt A (6 + 6 * k))

/-- The concrete state `B` after the item of a new block is started (`startState`) and, in the chain
state of that item, the latest block is the `root` of the block argument `A`, the slot is its
`slot`, and the attestations it carries have voted. The number of blocks is as it was, so the
abstract value of the concrete state is unchanged. -/
def voteState (A B : List UInt8) (i : Nat) : List UInt8 :=
  voteItems A
    (setQword (setQword (startState A B i) (blockAt (blockCount B) + 3) (qwordAt A 0))
      (blockAt (blockCount B) + 4) (qwordAt A 3))
    (blockAt (blockCount B) + 3) (qwordAt A 5).toNat

section
variable {X : List UInt8} {c : Nat} {w : Item}

theorem length_setBit {j : Nat} {v : BitVec 64} (h : 8 * (j + v.toNat / 64) + 8 ≤ X.length) :
    (setBit X j v).length = X.length := length_setQword _ h

theorem qwordAt_setBit_of_lt {j k : Nat} {v : BitVec 64} (h : 8 * (j + v.toNat / 64) + 8 ≤ X.length)
    (hk : k < j) : qwordAt (setBit X j v) k = qwordAt X k :=
  qwordAt_setQword_ne _ h (by omega)

theorem length_voteFin (hv : w.val.toNat < validatorLimit) (hX : 8 * (c + chainQwords) ≤ X.length) :
    (voteFin X c w).length = X.length := by
  have h1 : setQwords = 16384 := rfl
  have h2 : chainQwords = 49164 := rfl
  have h3 : validatorLimit = 1048576 := rfl
  unfold voteFin
  split
  · exact length_setBit (by omega)
  · rfl

/-- The finality vote leaves every quadword before the sets of the chain state as it was. -/
theorem qwordAt_voteFin_of_lt (hv : w.val.toNat < validatorLimit)
    (hX : 8 * (c + chainQwords) ≤ X.length) {k : Nat} (hk : k < c + 12) :
    qwordAt (voteFin X c w) k = qwordAt X k := by
  have h1 : setQwords = 16384 := rfl
  have h2 : chainQwords = 49164 := rfl
  have h3 : validatorLimit = 1048576 := rfl
  unfold voteFin
  split
  · exact qwordAt_setBit_of_lt (by omega) (by omega)
  · rfl

theorem length_voteOwn (hv : w.val.toNat < validatorLimit) (hX : 8 * (c + chainQwords) ≤ X.length) :
    (voteOwn X c w).length = X.length := by
  have h1 : setQwords = 16384 := rfl
  have h2 : chainQwords = 49164 := rfl
  have h3 : validatorLimit = 1048576 := rfl
  have e : (setBit X (c + 12 + setQwords) w.val).length = X.length := length_setBit (by omega)
  unfold voteOwn
  split
  · split
    · rw [length_setBit (by rw [e]; omega), e]
    · exact e
  · rfl

/-- The vote for the entry leaves every quadword before the sets of the chain state as it was. -/
theorem qwordAt_voteOwn_of_lt (hv : w.val.toNat < validatorLimit)
    (hX : 8 * (c + chainQwords) ≤ X.length) {k : Nat} (hk : k < c + 12) :
    qwordAt (voteOwn X c w) k = qwordAt X k := by
  have h1 : setQwords = 16384 := rfl
  have h2 : chainQwords = 49164 := rfl
  have h3 : validatorLimit = 1048576 := rfl
  have e : (setBit X (c + 12 + setQwords) w.val).length = X.length := length_setBit (by omega)
  have q : qwordAt (setBit X (c + 12 + setQwords) w.val) k = qwordAt X k :=
    qwordAt_setBit_of_lt (by omega) (by omega)
  unfold voteOwn
  split
  · split
    · rw [qwordAt_setBit_of_lt (by rw [e]; omega) hk, q]
    · exact q
  · rfl

theorem length_voteItem (hv : w.val.toNat < validatorLimit)
    (hX : 8 * (c + chainQwords) ≤ X.length) :
    (voteItem X c w).length = X.length := by
  rw [voteItem, length_voteOwn hv (by rw [length_voteFin hv hX]; exact hX), length_voteFin hv hX]

/-- The votes of an item leave every quadword before the sets of the chain state as it was. -/
theorem qwordAt_voteItem_of_lt (hv : w.val.toNat < validatorLimit)
    (hX : 8 * (c + chainQwords) ≤ X.length) {k : Nat} (hk : k < c + 12) :
    qwordAt (voteItem X c w) k = qwordAt X k := by
  rw [voteItem, qwordAt_voteOwn_of_lt hv (by rw [length_voteFin hv hX]; exact hX) hk,
    qwordAt_voteFin_of_lt hv hX hk]

end

section
variable {A X : List UInt8} {c N : Nat}

theorem length_voteItems (hv : ∀ k < N, (qwordAt A (6 + 6 * k)).toNat < validatorLimit)
    (hX : 8 * (c + chainQwords) ≤ X.length) : (voteItems A X c N).length = X.length := by
  induction N with
  | zero => rfl
  | succ k ih =>
    have e := ih fun j hj => hv j (by omega)
    rw [voteItems, length_voteItem (hv k (by omega)) (by rw [e]; exact hX), e]

/-- The votes leave every quadword before the sets of the chain state as it was. -/
theorem qwordAt_voteItems_of_lt (hv : ∀ k < N, (qwordAt A (6 + 6 * k)).toNat < validatorLimit)
    (hX : 8 * (c + chainQwords) ≤ X.length) {j : Nat} (hj : j < c + 12) :
    qwordAt (voteItems A X c N) j = qwordAt X j := by
  induction N with
  | zero => rfl
  | succ k ih =>
    have e := length_voteItems (N := k) (fun j hj => hv j (by omega)) hX
    rw [voteItems, qwordAt_voteItem_of_lt (hv k (by omega)) (by rw [e]; exact hX) hj,
      ih fun j hj => hv j (by omega)]

end

section
variable {A B : List UInt8} {i : Nat}

private theorem length_flagged (hB : 8 * stateQwords ≤ B.length)
    (hc : blockCount B < blockCapacity) :
    (setQword (setQword (startState A B i) (blockAt (blockCount B) + 3) (qwordAt A 0))
      (blockAt (blockCount B) + 4) (qwordAt A 3)).length = B.length := by
  have := slot_bounds hc
  have h1 : chainQwords = 49164 := rfl
  have e := length_startState (A := A) (i := i) hB hc
  rw [length_setQword _ (by rw [length_setQword _ (by omega), e]; omega),
    length_setQword _ (by omega), e]

theorem length_voteState (hB : 8 * stateQwords ≤ B.length) (hc : blockCount B < blockCapacity)
    (hv : ∀ k < (qwordAt A 5).toNat, (qwordAt A (6 + 6 * k)).toNat < validatorLimit) :
    (voteState A B i).length = B.length := by
  have := slot_bounds hc
  rw [voteState, length_voteItems hv (by rw [length_flagged hB hc]; omega), length_flagged hB hc]

/-- The votes of the new block leave every quadword before its item as it was: the attestations, the
number of blocks, the roots of `F` and `J`, `hj`, `hmax`, and the blocks the concrete state has. -/
theorem qwordAt_voteState_of_lt (hB : 8 * stateQwords ≤ B.length)
    (hc : blockCount B < blockCapacity)
    (hv : ∀ k < (qwordAt A 5).toNat, (qwordAt A (6 + 6 * k)).toNat < validatorLimit) {j : Nat}
    (hj : j < blockAt (blockCount B)) : qwordAt (voteState A B i) j = qwordAt B j := by
  have := slot_bounds hc
  have h1 : chainQwords = 49164 := rfl
  have e := length_startState (A := A) (i := i) hB hc
  rw [voteState, qwordAt_voteItems_of_lt hv (by rw [length_flagged hB hc]; omega) (by omega),
    qwordAt_setQword_ne _ (by rw [length_setQword _ (by omega), e]; omega) (by omega),
    qwordAt_setQword_ne _ (by omega) (by omega), qwordAt_startState_of_lt hB hc hj]

end

end GoldilocksAsm
