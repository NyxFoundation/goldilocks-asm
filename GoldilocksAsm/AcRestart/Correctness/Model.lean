module

public import GoldilocksAsm.Common.ConcreteState.Tree
public import GoldilocksAsm.Common.ConcreteState.Node
public import GoldilocksAsm.Common.ConcreteState.SigmaPart

/-! # The restart of the AC, step by step on quadwords

What the procedure of the restart (`AcRestart/Program.lean`) writes, on the quadwords of the
concrete state and with no machine in sight: the part of `𝒜` (`restartAc`), then the time of each
block, from the newest to the oldest (`stampBlocks`). `AcRestart/Correctness/Symbolic.lean` proves
that the assembly does exactly that, and `AcRestart/Correctness/ReadBack.lean` that the abstract
value of the result is what `acRestartExecutable` returns. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus.Goldilocks

/-- The quadwords the restart sets to 0: the numbers of votes of the two pools, the sixteen of
`saved`, and the two of `voted_slot`. -/
def clearedAt : List Nat :=
  [788680, 788729, 788778, 788779, 788780, 788781, 788782, 788783, 788784, 788785, 788786, 788787,
    788788, 788789, 788790, 788791, 788792, 788793, 788860, 788861]

/-- The concrete state `B` after the restart at the time `t` of the slot `s` has written the part of
`𝒜`: `m` is `s`, the pools, `saved` and `voted_slot` are empty, and `restart_time` is `t`. -/
def restartAc (t s : BitVec 64) (B : List UInt8) : List UInt8 :=
  setQword (setQword (fillQwords (setQword B acAt s) clearedAt 0#64) restartTimeAt 1#64)
    (restartTimeAt + 1) t

/-- The two quadwords of the time the restart gives the block at index `i` of `B`, for the genesis
root `g` and the time `t`: −∞ for genesis, `t` for a block of which `F` is an ancestor, and +∞ for
any other block. The walk goes over the blocks up to the block itself (`treeTo`). -/
def stampOf (g t : BitVec 64) (B : List UInt8) (i : Nat) : BitVec 64 × BitVec 64 :=
  if qwordAt B (blockAt i) = g then (0#64, 0#64)
  else if anc (treeTo B (i + 1)) (qwordAt B 98).toNat (qwordAt B (blockAt i)).toNat = true then
    (1#64, t)
  else (2#64, 0#64)

/-- The concrete state `B` with the time of the block at index `i` written. -/
def stampBlock (g t : BitVec 64) (B : List UInt8) (i : Nat) : List UInt8 :=
  setQword (setQword B (metaAt i + metaStampAt) (stampOf g t B i).1) (metaAt i + metaStampAt + 1)
    (stampOf g t B i).2

/-- The concrete state `B` with the times of the first `k` blocks written, the newest first. -/
def stampBlocks (g t : BitVec 64) (B : List UInt8) : Nat → List UInt8
  | 0 => B
  | k + 1 => stampBlocks g t (stampBlock g t B k) k

/-- The concrete state `B` after the restart at the time `t` of the slot `s`, for the genesis root
`g`. -/
def restartedState (g t s : BitVec 64) (B : List UInt8) : List UInt8 :=
  stampBlocks g t (restartAc t s B) (blockCount B)

theorem metaAt_eq (i : Nat) : metaAt i = 786774 + 117 * i := rfl

/-! ## The part of `𝒜` -/

section
variable {B : List UInt8} (t s : BitVec 64)

private theorem clearedAt_lt : ∀ j ∈ clearedAt, 788680 ≤ j ∧ j < 788862 := by decide

private theorem length_cleared (hB : B.length = stateBytes) :
    (setQword B acAt s).length = stateBytes ∧
      (fillQwords (setQword B acAt s) clearedAt 0#64).length = stateBytes ∧
      (setQword (fillQwords (setQword B acAt s) clearedAt 0#64) restartTimeAt 1#64).length =
        stateBytes := by
  have hb : stateBytes = 6310912 := rfl
  have ha : acAt = 788679 := rfl
  have hr : restartTimeAt = 788862 := rfl
  have l1 := length_setQword (B := B) (j := acAt) s (by omega)
  have l2 := length_fillQwords 0#64 clearedAt (B := setQword B acAt s)
    (fun j hj => by have := clearedAt_lt j hj; omega)
  have l3 := length_setQword (B := fillQwords (setQword B acAt s) clearedAt 0#64)
    (j := restartTimeAt) 1#64 (by omega)
  exact ⟨l1.trans hB, (l2.trans l1).trans hB, ((l3.trans l2).trans l1).trans hB⟩

theorem length_restartAc (hB : B.length = stateBytes) :
    (restartAc t s B).length = stateBytes := by
  have hb : stateBytes = 6310912 := rfl
  have hr : restartTimeAt = 788862 := rfl
  obtain ⟨-, -, l3⟩ := length_cleared s hB
  rw [restartAc, length_setQword _ (by omega), l3]

/-- The quadwords of a concrete state after the restart has written the part of `𝒜`. -/
theorem qwordAt_restartAc (hB : B.length = stateBytes) (j : Nat) :
    qwordAt (restartAc t s B) j =
      if j = restartTimeAt + 1 then t else if j = restartTimeAt then 1#64
      else if j ∈ clearedAt then 0#64 else if j = acAt then s else qwordAt B j := by
  have hb : stateBytes = 6310912 := rfl
  have ha : acAt = 788679 := rfl
  have hr : restartTimeAt = 788862 := rfl
  obtain ⟨l1, l2, l3⟩ := length_cleared s hB
  unfold restartAc
  by_cases h1 : j = restartTimeAt + 1
  · rw [ite_eq_left h1, h1, qwordAt_setQword_self _ (by omega)]
  rw [ite_eq_right h1, qwordAt_setQword_ne _ (by omega) h1]
  by_cases h2 : j = restartTimeAt
  · rw [ite_eq_left h2, h2, qwordAt_setQword_self _ (by omega)]
  rw [ite_eq_right h2, qwordAt_setQword_ne _ (by omega) h2,
    qwordAt_fillQwords _ _ _ (fun i hi => by have := clearedAt_lt i hi; omega)]
  by_cases h3 : j ∈ clearedAt
  · rw [ite_eq_left h3, ite_eq_left h3]
  rw [ite_eq_right h3, ite_eq_right h3]
  by_cases h4 : j = acAt
  · rw [ite_eq_left h4, h4, qwordAt_setQword_self _ (by omega)]
  · rw [ite_eq_right h4, qwordAt_setQword_ne _ (by omega) h4]

/-- The quadwords before the part of `𝒜` are as they were. -/
theorem qwordAt_restartAc_of_lt (hB : B.length = stateBytes) {j : Nat} (hj : j < acAt) :
    qwordAt (restartAc t s B) j = qwordAt B j := by
  have ha : acAt = 788679 := rfl
  have hr : restartTimeAt = 788862 := rfl
  rw [qwordAt_restartAc t s hB, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (fun h => by have := clearedAt_lt j h; omega), ite_eq_right (by omega)]

end

/-! ## The times of the blocks -/

section
variable {B : List UInt8} (g t : BitVec 64)

theorem length_stampBlock {i : Nat} (hB : B.length = stateBytes) (hi : i < blockCapacity) :
    (stampBlock g t B i).length = B.length := by
  have hb : stateBytes = 6310912 := rfl
  have hc : blockCapacity = 16 := rfl
  have hm := metaAt_eq i
  have hs : metaStampAt = 115 := rfl
  have l1 := length_setQword (B := B) (j := metaAt i + metaStampAt) (stampOf g t B i).1 (by omega)
  rw [stampBlock, length_setQword _ (by omega), l1]

/-- The two quadwords of a time that `stampBlock` writes. -/
theorem qwordAt_stampBlock {i : Nat} (hB : B.length = stateBytes) (hi : i < blockCapacity)
    (j : Nat) :
    qwordAt (stampBlock g t B i) j =
      if j = metaAt i + metaStampAt + 1 then (stampOf g t B i).2
      else if j = metaAt i + metaStampAt then (stampOf g t B i).1 else qwordAt B j := by
  have hb : stateBytes = 6310912 := rfl
  have hc : blockCapacity = 16 := rfl
  have hm := metaAt_eq i
  have hs : metaStampAt = 115 := rfl
  have l1 := length_setQword (B := B) (j := metaAt i + metaStampAt) (stampOf g t B i).1 (by omega)
  unfold stampBlock
  by_cases h1 : j = metaAt i + metaStampAt + 1
  · rw [ite_eq_left h1, h1, qwordAt_setQword_self _ (by omega)]
  rw [ite_eq_right h1, qwordAt_setQword_ne _ (by omega) h1]
  by_cases h2 : j = metaAt i + metaStampAt
  · rw [ite_eq_left h2, h2, qwordAt_setQword_self _ (by omega)]
  · rw [ite_eq_right h2, qwordAt_setQword_ne _ (by omega) h2]

/-- The time of a block depends only on the part of `Σ`. -/
theorem stampOf_congr {B' : List UInt8} (h : ∀ j, j < sigmaQwords → qwordAt B' j = qwordAt B j)
    {i : Nat} (hi : i < blockCapacity) : stampOf g t B' i = stampOf g t B i := by
  have hc : blockCapacity = 16 := rfl
  have hq : sigmaQwords = 786774 := rfl
  have hat := blockAt_eq i
  have ht : treeTo B' (i + 1) = treeTo B (i + 1) := by
    unfold treeTo
    refine congrArg List.reverse (List.map_congr_left fun a ha => ?_)
    have ha' := List.mem_range.1 ha
    rw [blockRoot_of_sigma h (by omega), blockParent_of_sigma h (by omega)]
  unfold stampOf
  rw [h (blockAt i) (by omega), h 98 (by omega), ht]

/-- The length of a concrete state, and its quadwords other than the times of the first `c` blocks,
are the same after `stampBlocks`, and the times are those `stampOf` gives. -/
theorem stampBlocks_spec : ∀ (c : Nat) (B : List UInt8), c ≤ blockCapacity →
    B.length = stateBytes →
    (stampBlocks g t B c).length = stateBytes ∧
    (∀ j, (∀ i, i < c → j ≠ metaAt i + metaStampAt ∧ j ≠ metaAt i + metaStampAt + 1) →
      qwordAt (stampBlocks g t B c) j = qwordAt B j) ∧
    ∀ i, i < c →
      qwordAt (stampBlocks g t B c) (metaAt i + metaStampAt) = (stampOf g t B i).1 ∧
      qwordAt (stampBlocks g t B c) (metaAt i + metaStampAt + 1) = (stampOf g t B i).2
  | 0, _, _, hB => ⟨hB, fun _ _ => rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | c + 1, B, hc, hB => by
    have hq : sigmaQwords = 786774 := rfl
    have hs : metaStampAt = 115 := rfl
    have hmc := metaAt_eq c
    have hl := (length_stampBlock g t hB (show c < blockCapacity by omega)).trans hB
    have hq1 := qwordAt_stampBlock g t hB (show c < blockCapacity by omega)
    obtain ⟨i1, i2, i3⟩ := stampBlocks_spec c (stampBlock g t B c) (by omega) hl
    have hσ : ∀ j, j < sigmaQwords → qwordAt (stampBlock g t B c) j = qwordAt B j := fun j hj => by
      rw [hq1, ite_eq_right (by omega), ite_eq_right (by omega)]
    refine ⟨i1, fun j hj => ?_, fun i hi => ?_⟩
    · obtain ⟨n1, n2⟩ := hj c (by omega)
      show qwordAt (stampBlocks g t (stampBlock g t B c) c) j = _
      rw [i2 j fun i hi => hj i (by omega), hq1, ite_eq_right n2, ite_eq_right n1]
    · show qwordAt (stampBlocks g t (stampBlock g t B c) c) _ = _ ∧
        qwordAt (stampBlocks g t (stampBlock g t B c) c) _ = _
      by_cases h : i = c
      · subst h
        have hne : ∀ a, a < i → metaAt a + 117 ≤ metaAt i := fun a ha => by
          rw [metaAt_eq, metaAt_eq]; omega
        rw [i2 _ fun a ha => by have := hne a ha; omega,
          i2 _ fun a ha => by have := hne a ha; omega, hq1, hq1, ite_eq_right (by omega),
          ite_eq_left rfl, ite_eq_left rfl]
        exact ⟨rfl, rfl⟩
      · obtain ⟨j1, j2⟩ := i3 i (by omega)
        rw [j1, j2, stampOf_congr g t hσ (by omega)]
        exact ⟨rfl, rfl⟩

end

end GoldilocksAsm
