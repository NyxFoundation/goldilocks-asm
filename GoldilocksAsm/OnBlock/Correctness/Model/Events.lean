module

public import GoldilocksAsm.OnBlock.Correctness.Model.Votes

/-! # The block procedure, step by step: the height events

After the votes, the height events of the chain state of the new block: the finality step
(`finalState`: a pending pair with a quorum in `fin` becomes final, and a pair that is no longer
above `hF` is pruned), then the justification step or else the timeout step (`eventState`), each of
which takes the chain state to the next height. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus.Goldilocks

/-! ## The finality step of the height events -/

/-- The number of bits set in the `k` quadwords of `X` from the index `j` on. -/
def bitCount (X : List UInt8) (j : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => bitCount X j k + (qwordAt X (j + k)).cpop.toNat

/-- `k` quadwords have at most `64 * k` bits. -/
theorem bitCount_le (X : List UInt8) (j k : Nat) : bitCount X j k ≤ 64 * k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    have := BitVec.toNat_cpop_le (qwordAt X (j + k))
    rw [bitCount]
    omega

/-- The finality step in the chain state at the quadword `c` of `X`, for the quorum `q`: when the
chain state has a pending pair and the set `fin` of its height has at least `q` validators, the
pair becomes `F` and `hF`. -/
def finalizeChain (q : Nat) (X : List UInt8) (c : Nat) : List UInt8 :=
  if ¬ qwordAt X (c + 9) = 0#64 ∧ q ≤ bitCount X (c + 12 + 2 * setQwords) setQwords then
    setQword (setQword X (c + 7) (qwordAt X (c + 11))) (c + 8) (qwordAt X (c + 10))
  else X

/-- The prune in the chain state at the quadword `c` of `X`: the pending pair is dropped unless
its height is above `hF`. -/
def pruneChain (X : List UInt8) (c : Nat) : List UInt8 :=
  if ¬ qwordAt X (c + 9) = 0#64 ∧ ¬ (qwordAt X (c + 8)).toNat < (qwordAt X (c + 10)).toNat then
    setQword X (c + 9) 0#64
  else X

theorem length_finalizeChain {q : Nat} {X : List UInt8} {c : Nat} (h : 8 * (c + 12) ≤ X.length) :
    (finalizeChain q X c).length = X.length := by
  rw [finalizeChain]
  split
  · rw [length_setQword _ (by rw [length_setQword _ (by omega)]; omega),
      length_setQword _ (by omega)]
  · rfl

theorem length_pruneChain {X : List UInt8} {c : Nat} (h : 8 * (c + 12) ≤ X.length) :
    (pruneChain X c).length = X.length := by
  rw [pruneChain]
  split
  · rw [length_setQword _ (by omega)]
  · rfl

/-- The finality step changes only the quadwords of `F` and `hF` of the chain state. -/
theorem qwordAt_finalizeChain_of_ne {q : Nat} {X : List UInt8} {c j : Nat}
    (h : 8 * (c + 12) ≤ X.length) (h7 : j ≠ c + 7) (h8 : j ≠ c + 8) :
    qwordAt (finalizeChain q X c) j = qwordAt X j := by
  rw [finalizeChain]
  split
  · rw [qwordAt_setQword_ne _ (by rw [length_setQword _ (by omega)]; omega) h8,
      qwordAt_setQword_ne _ (by omega) h7]
  · rfl

/-- The prune changes only the quadword of the number of pending pairs of the chain state. -/
theorem qwordAt_pruneChain_of_ne {X : List UInt8} {c j : Nat}
    (h : 8 * (c + 12) ≤ X.length) (h9 : j ≠ c + 9) :
    qwordAt (pruneChain X c) j = qwordAt X j := by
  rw [pruneChain]
  split
  · rw [qwordAt_setQword_ne _ (by omega) h9]
  · rfl

/-- The count of bits reads only the quadwords it runs over. -/
theorem bitCount_congr {X Y : List UInt8} {j k : Nat}
    (h : ∀ d < k, qwordAt Y (j + d) = qwordAt X (j + d)) : bitCount Y j k = bitCount X j k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bitCount, bitCount, ih fun d hd => h d (by omega), h k (by omega)]

/-- The finality step and then the prune, in the chain state at the quadword `c` of `X`: the
part `finalizePrune` of the height events of the abstract specification. -/
def finalChain (q : Nat) (X : List UInt8) (c : Nat) : List UInt8 :=
  pruneChain (finalizeChain q X c) c

theorem length_finalChain {q : Nat} {X : List UInt8} {c : Nat} (h : 8 * (c + 12) ≤ X.length) :
    (finalChain q X c).length = X.length := by
  rw [finalChain, length_pruneChain (by rw [length_finalizeChain h]; exact h),
    length_finalizeChain h]

/-- The finality step and the prune change only the quadwords of `F`, of `hF` and of the number
of pending pairs of the chain state. -/
theorem qwordAt_finalChain_of_ne {q : Nat} {X : List UInt8} {c j : Nat}
    (h : 8 * (c + 12) ≤ X.length) (h7 : j ≠ c + 7) (h8 : j ≠ c + 8) (h9 : j ≠ c + 9) :
    qwordAt (finalChain q X c) j = qwordAt X j := by
  rw [finalChain, qwordAt_pruneChain_of_ne (by rw [length_finalizeChain h]; exact h) h9,
    qwordAt_finalizeChain_of_ne h h7 h8]

/-- The finality step and the prune leave the sets of the chain state as they were. -/
theorem bitCount_finalChain {q : Nat} {X : List UInt8} {c j k : Nat}
    (h : 8 * (c + 12) ≤ X.length) (hj : c + 12 ≤ j) :
    bitCount (finalChain q X c) j k = bitCount X j k :=
  bitCount_congr fun _ _ => qwordAt_finalChain_of_ne h (by omega) (by omega) (by omega)

/-- The concrete state `B` after the votes of a new block (`voteState`) and then the finality step
and the prune in the chain state of its item, for `n` validators. The number of blocks is as it was,
so the abstract value of the concrete state is unchanged. -/
def finalState (n : Nat) (A B : List UInt8) (i : Nat) : List UInt8 :=
  finalChain ((2 * n + 2) / 3) (voteState A B i) (blockAt (blockCount B) + 3)

section
variable {n : Nat} {A B : List UInt8} {i : Nat}

theorem length_finalState (hB : 8 * stateQwords ≤ B.length) (hc : blockCount B < blockCapacity)
    (hv : ∀ k < (qwordAt A 5).toNat, (qwordAt A (6 + 6 * k)).toNat < validatorLimit) :
    (finalState n A B i).length = B.length := by
  have := slot_bounds hc
  have h1 : chainQwords = 49164 := rfl
  rw [finalState, length_finalChain (by rw [length_voteState hB hc hv]; omega),
    length_voteState hB hc hv]

/-- The finality step and the prune of the new block leave every quadword before its item as it
was. -/
theorem qwordAt_finalState_of_lt (hB : 8 * stateQwords ≤ B.length)
    (hc : blockCount B < blockCapacity)
    (hv : ∀ k < (qwordAt A 5).toNat, (qwordAt A (6 + 6 * k)).toNat < validatorLimit) {j : Nat}
    (hj : j < blockAt (blockCount B)) : qwordAt (finalState n A B i) j = qwordAt B j := by
  have := slot_bounds hc
  have h1 : chainQwords = 49164 := rfl
  rw [finalState, qwordAt_finalChain_of_ne (by rw [length_voteState hB hc hv]; omega) (by omega)
    (by omega) (by omega), qwordAt_voteState_of_lt hB hc hv hj]

end

/-! ## The justification step of the height events -/

/-- `X` with the `k` quadwords from the index `j` on set to zero. -/
def wipe (X : List UInt8) (j : Nat) : Nat → List UInt8
  | 0 => X
  | k + 1 => setQword (wipe X j k) (j + k) 0#64

theorem length_wipe {X : List UInt8} {j k : Nat} (h : 8 * (j + k) ≤ X.length) :
    (wipe X j k).length = X.length := by
  induction k with
  | zero => rfl
  | succ k ih => rw [wipe, length_setQword _ (by rw [ih (by omega)]; omega), ih (by omega)]

/-- Emptying leaves the quadwords before the first one as they were. -/
theorem qwordAt_wipe_of_lt {X : List UInt8} {j k i : Nat} (h : 8 * (j + k) ≤ X.length)
    (hi : i < j) : qwordAt (wipe X j k) i = qwordAt X i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [wipe, qwordAt_setQword_ne _ (by rw [length_wipe (by omega)]; omega) (by omega),
      ih (by omega)]

/-- Emptying leaves the quadwords after the last one as they were. -/
theorem qwordAt_wipe_of_ge {X : List UInt8} {j k i : Nat} (h : 8 * (j + k) ≤ X.length)
    (hi : j + k ≤ i) : qwordAt (wipe X j k) i = qwordAt X i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [wipe, qwordAt_setQword_ne _ (by rw [length_wipe (by omega)]; omega) (by omega),
      ih (by omega) (by omega)]

/-- The emptied quadwords are zero. -/
theorem qwordAt_wipe {X : List UInt8} {j k i : Nat} (h : 8 * (j + k) ≤ X.length) (hi : i < k) :
    qwordAt (wipe X j k) (j + i) = 0#64 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [wipe]
    by_cases e : i = k
    · subst e
      exact qwordAt_setQword_self _ (by rw [length_wipe (by omega)]; omega)
    · rw [qwordAt_setQword_ne _ (by rw [length_wipe (by omega)]; omega) (by omega),
        ih (by omega) (by omega)]

/-- The justification test in the chain state at the quadword `c` of `X`, for the quorum `q`: the
set `target` has at least `q` validators, and, when the height before `h` is the justified height
`hj` and is not 0, `hF` is `hj`. -/
def Justifies (q : Nat) (X : List UInt8) (c : Nat) : Prop :=
  q ≤ bitCount X (c + 12) setQwords ∧
  (¬ (0 < (qwordAt X (c + 6)).toNat ∧ (qwordAt X (c + 6)).toNat + 1 = (qwordAt X (c + 2)).toNat) ∨
    qwordAt X (c + 8) = qwordAt X (c + 6))

instance (q : Nat) (X : List UInt8) (c : Nat) : Decidable (Justifies q X c) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The justification in the chain state at the quadword `c` of `X`: its entry (`h` and `Th`)
becomes `hj` and `J`, and its one pending pair. -/
def justifyChain (X : List UInt8) (c : Nat) : List UInt8 :=
  setQword (setQword (setQword (setQword (setQword X (c + 5) (qwordAt X (c + 3))) (c + 11)
    (qwordAt X (c + 3))) (c + 6) (qwordAt X (c + 2))) (c + 10) (qwordAt X (c + 2))) (c + 9) 1#64

/-- The next height in the chain state at the quadword `c` of `X`: `h` is one more, the entry is
the latest block and its slot, and the first `k` quadwords of its sets are emptied. -/
def advanceChain (X : List UInt8) (c k : Nat) : List UInt8 :=
  wipe (setQword (setQword (setQword X (c + 2) (qwordAt X (c + 2) + 1#64)) (c + 3) (qwordAt X c))
    (c + 4) (qwordAt X (c + 1))) (c + 12) k

theorem length_justifyChain {X : List UInt8} {c : Nat} (h : 8 * (c + 12) ≤ X.length) :
    (justifyChain X c).length = X.length := by
  have l1 := length_setQword (B := X) (j := c + 5) (qwordAt X (c + 3)) (by omega)
  have l2 := length_setQword (B := setQword X (c + 5) (qwordAt X (c + 3))) (j := c + 11)
    (qwordAt X (c + 3)) (by omega)
  have l3 := length_setQword (B := setQword (setQword X (c + 5) (qwordAt X (c + 3))) (c + 11)
    (qwordAt X (c + 3))) (j := c + 6) (qwordAt X (c + 2)) (by omega)
  have l4 := length_setQword (B := setQword (setQword (setQword X (c + 5) (qwordAt X (c + 3)))
    (c + 11) (qwordAt X (c + 3))) (c + 6) (qwordAt X (c + 2))) (j := c + 10) (qwordAt X (c + 2))
    (by omega)
  rw [justifyChain, length_setQword _ (by omega)]
  omega

/-- The justification leaves every quadword before the chain state as it was. -/
theorem qwordAt_justifyChain_of_lt {X : List UInt8} {c j : Nat} (h : 8 * (c + 12) ≤ X.length)
    (hj : j < c) : qwordAt (justifyChain X c) j = qwordAt X j := by
  have l1 := length_setQword (B := X) (j := c + 5) (qwordAt X (c + 3)) (by omega)
  have l2 := length_setQword (B := setQword X (c + 5) (qwordAt X (c + 3))) (j := c + 11)
    (qwordAt X (c + 3)) (by omega)
  have l3 := length_setQword (B := setQword (setQword X (c + 5) (qwordAt X (c + 3))) (c + 11)
    (qwordAt X (c + 3))) (j := c + 6) (qwordAt X (c + 2)) (by omega)
  have l4 := length_setQword (B := setQword (setQword (setQword X (c + 5) (qwordAt X (c + 3)))
    (c + 11) (qwordAt X (c + 3))) (c + 6) (qwordAt X (c + 2))) (j := c + 10) (qwordAt X (c + 2))
    (by omega)
  rw [justifyChain, qwordAt_setQword_ne _ (by omega) (by omega),
    qwordAt_setQword_ne _ (by omega) (by omega), qwordAt_setQword_ne _ (by omega) (by omega),
    qwordAt_setQword_ne _ (by omega) (by omega), qwordAt_setQword_ne _ (by omega) (by omega)]

theorem length_advanceChain {X : List UInt8} {c k : Nat} (h : 8 * (c + 12 + k) ≤ X.length) :
    (advanceChain X c k).length = X.length := by
  have e : (setQword (setQword (setQword X (c + 2) (qwordAt X (c + 2) + 1#64)) (c + 3)
      (qwordAt X c)) (c + 4) (qwordAt X (c + 1))).length = X.length := by
    rw [length_setQword _ (by rw [length_setQword _ (by rw [length_setQword _ (by omega)]; omega),
        length_setQword _ (by omega)]; omega),
      length_setQword _ (by rw [length_setQword _ (by omega)]; omega),
      length_setQword _ (by omega)]
  rw [advanceChain, length_wipe (by rw [e]; exact h), e]

/-- The timeout test in the chain state at the quadword `c` of `X`, for the quorum `q` and the
timeout delay `δt`: the set `prog` has at least `q` validators, and the entry is at least `δt`
slots old. -/
def TimesOut (q δt : Nat) (X : List UInt8) (c : Nat) : Prop :=
  q ≤ bitCount X (c + 12 + setQwords) setQwords ∧
  (qwordAt X (c + 4)).toNat + δt ≤ (qwordAt X (c + 1)).toNat

instance (q δt : Nat) (X : List UInt8) (c : Nat) : Decidable (TimesOut q δt X c) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The justification step and the timeout step of the height events in the chain state at the
quadword `c` of `X`, for the quorum `q` and the timeout delay `δt`. When the justification test
holds, the entry is justified and becomes the pending pair, the chain state goes to the next
height, and its three sets are emptied. Otherwise, when the timeout test holds, the chain state
goes to the next height, and its sets `target` and `prog` are emptied. -/
def eventChain (q δt : Nat) (X : List UInt8) (c : Nat) : List UInt8 :=
  if Justifies q X c then advanceChain (justifyChain X c) c (3 * setQwords)
  else if TimesOut q δt X c then advanceChain X c (2 * setQwords)
  else X

/-- The next height leaves every quadword before the chain state as it was. -/
theorem qwordAt_advanceChain_of_lt {X : List UInt8} {c k j : Nat}
    (h : 8 * (c + 12 + k) ≤ X.length) (hj : j < c) :
    qwordAt (advanceChain X c k) j = qwordAt X j := by
  rw [advanceChain, qwordAt_wipe_of_lt (by
      rw [length_setQword _ (by rw [length_setQword _ (by rw [length_setQword _ (by omega)]; omega),
          length_setQword _ (by omega)]; omega),
        length_setQword _ (by rw [length_setQword _ (by omega)]; omega),
        length_setQword _ (by omega)]; omega) (by omega),
    qwordAt_setQword_ne _ (by rw [length_setQword _ (by rw [length_setQword _ (by omega)]; omega),
        length_setQword _ (by omega)]; omega) (by omega),
    qwordAt_setQword_ne _ (by rw [length_setQword _ (by omega)]; omega) (by omega),
    qwordAt_setQword_ne _ (by omega) (by omega)]

theorem length_eventChain {q δt : Nat} {X : List UInt8} {c : Nat}
    (h : 8 * (c + chainQwords) ≤ X.length) : (eventChain q δt X c).length = X.length := by
  have h1 : chainQwords = 49164 := rfl
  have h2 : setQwords = 16384 := rfl
  rw [eventChain]
  split
  · rw [length_advanceChain (by rw [length_justifyChain (by omega)]; omega),
      length_justifyChain (by omega)]
  · split
    · exact length_advanceChain (by omega)
    · rfl

/-- The two steps leave every quadword before the chain state as it was. -/
theorem qwordAt_eventChain_of_lt {q δt : Nat} {X : List UInt8} {c j : Nat}
    (h : 8 * (c + chainQwords) ≤ X.length) (hj : j < c) :
    qwordAt (eventChain q δt X c) j = qwordAt X j := by
  have h1 : chainQwords = 49164 := rfl
  have h2 : setQwords = 16384 := rfl
  have hl := length_justifyChain (X := X) (c := c) (by omega)
  rw [eventChain]
  split
  · rw [qwordAt_advanceChain_of_lt (by omega) hj]
    exact qwordAt_justifyChain_of_lt (by omega) hj
  · split
    · exact qwordAt_advanceChain_of_lt (by omega) hj
    · rfl

/-- The concrete state `B` after the finality step of a new block (`finalState`) and then the
justification step and the timeout step in the chain state of its item, for `n` validators and the
timeout delay `δt`. The number of blocks is as it was, so the abstract value of the concrete state
is unchanged. -/
def eventState (n δt : Nat) (A B : List UInt8) (i : Nat) : List UInt8 :=
  eventChain ((2 * n + 2) / 3) δt (finalState n A B i) (blockAt (blockCount B) + 3)

section
variable {n δt : Nat} {A B : List UInt8} {i : Nat}

theorem length_eventState (hB : 8 * stateQwords ≤ B.length) (hc : blockCount B < blockCapacity)
    (hv : ∀ k < (qwordAt A 5).toNat, (qwordAt A (6 + 6 * k)).toNat < validatorLimit) :
    (eventState n δt A B i).length = B.length := by
  have := slot_bounds hc
  have h1 : chainQwords = 49164 := rfl
  rw [eventState, length_eventChain (by rw [length_finalState hB hc hv]; omega),
    length_finalState hB hc hv]

/-- The justification step and the timeout step of the new block leave every quadword before its
item as it was. -/
theorem qwordAt_eventState_of_lt (hB : 8 * stateQwords ≤ B.length)
    (hc : blockCount B < blockCapacity)
    (hv : ∀ k < (qwordAt A 5).toNat, (qwordAt A (6 + 6 * k)).toNat < validatorLimit) {j : Nat}
    (hj : j < blockAt (blockCount B)) : qwordAt (eventState n δt A B i) j = qwordAt B j := by
  have := slot_bounds hc
  have h1 : chainQwords = 49164 := rfl
  rw [eventState, qwordAt_eventChain_of_lt (by rw [length_finalState hB hc hv]; omega) (by omega),
    qwordAt_finalState_of_lt hB hc hv hj]

end

end GoldilocksAsm
