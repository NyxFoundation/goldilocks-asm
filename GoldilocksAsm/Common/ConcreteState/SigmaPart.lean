module

public import GoldilocksAsm.Common.ConcreteState.AbstractValue

/-! # A change that leaves the part of `Σ`

The calls of the AC write only the parts of a concrete state after the part of `Σ`. This file proves
that the part of `Σ` then reads the same (`absValue_of_sigma`) and that the representation invariant
of the part of `Σ` is kept (`Inv.of_sigma`). The quadwords of the part are those below
`sigmaQwords`. Nothing here depends on the machine. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus.Goldilocks

variable {n : Nat} {B B' : List UInt8}

private theorem block_lt {i k : Nat} (hi : i < blockCapacity) (hk : k < blockQwords) :
    blockAt i + k < sigmaQwords := by
  have h1 : blockCapacity = 16 := rfl
  have h2 : blockQwords = 49167 := rfl
  have h3 : sigmaQwords = 786774 := rfl
  have h4 := blockAt_eq i
  omega

private theorem attItem_of_sigma (h : ∀ j, j < sigmaQwords → qwordAt B' j = qwordAt B j) {i : Nat}
    (hi : i < attCapacity) : attItem B' i = attItem B i := by
  have h1 : attCapacity = 16 := rfl
  have h2 : sigmaQwords = 786774 := rfl
  exact itemAt_congr fun k hk => h _ (by omega)

private theorem attCount_of_sigma (h : ∀ j, j < sigmaQwords → qwordAt B' j = qwordAt B j) :
    attCount B' = attCount B := by
  unfold attCount; rw [h 0 (by decide)]

theorem blockCount_of_sigma (h : ∀ j, j < sigmaQwords → qwordAt B' j = qwordAt B j) :
    blockCount B' = blockCount B := by
  unfold blockCount; rw [h attQwords (by decide)]

theorem blockRoot_of_sigma (h : ∀ j, j < sigmaQwords → qwordAt B' j = qwordAt B j) {i : Nat}
    (hi : i < blockCapacity) : blockRoot B' i = blockRoot B i := by
  unfold blockRoot; rw [h (blockAt i) (block_lt (k := 0) hi (by decide))]

theorem blockParent_of_sigma (h : ∀ j, j < sigmaQwords → qwordAt B' j = qwordAt B j) {i : Nat}
    (hi : i < blockCapacity) : blockParent B' i = blockParent B i := by
  unfold blockParent
  rw [h _ (block_lt (k := 1) hi (by decide)), h _ (block_lt (k := 2) hi (by decide))]

/-- The tree is that of the part of `Σ`. -/
theorem tree_of_sigma (hc : blockCount B ≤ blockCapacity)
    (h : ∀ j, j < sigmaQwords → qwordAt B' j = qwordAt B j) : tree B' = tree B := by
  unfold tree
  rw [blockCount_of_sigma h]
  refine congrArg List.reverse (List.map_congr_left fun i hi => ?_)
  have hi' := Nat.lt_of_lt_of_le (List.mem_range.1 hi) hc
  rw [blockRoot_of_sigma h hi', blockParent_of_sigma h hi']

private theorem bitSet_congr (hn : n ≤ validatorLimit) {j : Nat}
    (h : ∀ d, d < setQwords → qwordAt B' (j + d) = qwordAt B (j + d)) :
    bitSet n B' j = bitSet n B j := by
  have h1 : validatorLimit = 1048576 := rfl
  have h2 : setQwords = 16384 := rfl
  unfold bitSet
  refine Finset.filter_congr fun v _ => ?_
  rw [h _ (by have := v.isLt; omega)]

private theorem blockChain_of_sigma (hn : n ≤ validatorLimit)
    (h : ∀ j, j < sigmaQwords → qwordAt B' j = qwordAt B j) {i : Nat} (hi : i < blockCapacity) :
    blockChain n B' i = blockChain n B i := by
  have h1 : blockQwords = 49167 := rfl
  have h2 : setQwords = 16384 := rfl
  have q : ∀ k, k < 12 → qwordAt B' (blockAt i + 3 + k) = qwordAt B (blockAt i + 3 + k) :=
    fun k hk => by rw [Nat.add_assoc]; exact h _ (block_lt hi (by omega))
  have b : ∀ k, k < 3 → bitSet n B' (blockAt i + 3 + 12 + k * setQwords) =
      bitSet n B (blockAt i + 3 + 12 + k * setQwords) := fun k hk =>
    bitSet_congr hn fun d hd => by
      rw [show blockAt i + 3 + 12 + k * setQwords + d = blockAt i + (15 + k * setQwords + d) by
        omega]
      refine h _ (block_lt hi ?_)
      have : k * setQwords ≤ 2 * setQwords := Nat.mul_le_mul_right _ (by omega)
      omega
  have q0 := q 0 (by omega)
  have b0 := b 0 (by omega)
  have b1 := b 1 (by omega)
  have b2 := b 2 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at q0 b0 b1
  simp only [blockChain, chainAt, q0, q 1 (by omega), q 2 (by omega), q 3 (by omega),
    q 4 (by omega), q 5 (by omega), q 6 (by omega), q 7 (by omega), q 8 (by omega),
    q 9 (by omega), q 10 (by omega), q 11 (by omega), b0, b1, b2]

/-- **The part of `Σ` reads the same** when its quadwords are the same. -/
theorem absValue_of_sigma (hn : n ≤ validatorLimit) (hI : Inv n B)
    (h : ∀ j, j < sigmaQwords → qwordAt B' j = qwordAt B j) : absValue n B' = absValue n B := by
  have e1 : atts n B' = atts n B := by
    unfold atts
    rw [attCount_of_sigma h]
    refine List.filterMap_congr fun i hi => ?_
    rw [attItem_of_sigma h (Nat.lt_of_lt_of_le (List.mem_range.1 hi) hI.attCount_le)]
  have e2 : ((List.range (blockCount B')).map fun i =>
      (blockRoot B' i, blockParent B' i, blockChain n B' i)) =
      (List.range (blockCount B)).map fun i =>
        (blockRoot B i, blockParent B i, blockChain n B i) := by
    rw [blockCount_of_sigma h]
    refine List.map_congr_left fun i hi => ?_
    have hi' := Nat.lt_of_lt_of_le (List.mem_range.1 hi) hI.blockCount_le
    rw [blockRoot_of_sigma h hi', blockParent_of_sigma h hi', blockChain_of_sigma hn h hi']
  unfold absValue
  rw [e1, e2]
  simp only [rootF, rootJ, heightJ, heightMax, h (attQwords + 1) (by decide),
    h (attQwords + 2) (by decide), h (attQwords + 3) (by decide), h (attQwords + 4) (by decide)]

/-- **The representation invariant of the part of `Σ` is kept** when the quadwords of the part are
the same. -/
theorem Inv.of_sigma (hI : Inv n B) (h : ∀ j, j < sigmaQwords → qwordAt B' j = qwordAt B j) :
    Inv n B' := by
  have h1 : blockQwords = 49167 := rfl
  have h2 : setQwords = 16384 := rfl
  have hc := blockCount_of_sigma h
  refine ⟨by rw [attCount_of_sigma h]; exact hI.attCount_le, fun i hi => ?_,
    by rw [hc]; exact hI.blockCount_le, ?_, fun i hi => ?_⟩
  · rw [attCount_of_sigma h] at hi
    rw [attItem_of_sigma h (Nat.lt_of_lt_of_le hi hI.attCount_le)]
    exact hI.items i hi
  · rw [tree_of_sigma hI.blockCount_le h]; exact hI.parentsFirst
  · rw [hc] at hi
    have hi' := Nat.lt_of_lt_of_le hi hI.blockCount_le
    obtain ⟨⟨s1, s2, s3⟩, hh⟩ := hI.chains i hi
    have w : ∀ a, a + setQwords ≤ blockQwords → Within n B (blockAt i + a) →
        Within n B' (blockAt i + a) := fun a ha hw d hd b hb hbit => by
      rw [Nat.add_assoc, h _ (block_lt hi' (by omega)), ← Nat.add_assoc] at hbit
      exact hw d hd b hb hbit
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · have := w 15 (by omega)
      exact this s1
    · have := w (15 + setQwords) (by omega)
      rw [← Nat.add_assoc] at this
      exact this s2
    · have := w (15 + 2 * setQwords) (by omega)
      rw [← Nat.add_assoc] at this
      exact this s3
    · have := h _ (block_lt (k := 5) hi' (by omega))
      show (qwordAt B' (blockAt i + 5)).toNat ≤ i + 1
      rw [this]; exact hh

end GoldilocksAsm
