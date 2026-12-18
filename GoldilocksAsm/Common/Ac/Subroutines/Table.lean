module

public import GoldilocksAsm.Common.ConcreteState.Tree
public import GoldilocksAsm.Common.ConcreteState.SigmaPart
public import GoldilocksAsm.Common.Ac.Basic
import GoldilocksAsm.Common.Ac.BasicSpec
import GoldilocksAsm.OnBlock.Correctness.ReadBack.ChainSteps

/-! # What a filled block table holds

The subroutines the calls of the AC share read the tree of the frame in a block table
(`Common/Layout.lean`). This file says what each of its quadwords is for a concrete state
(`IsTable`), with a set of blocks read as the bits that are set (`Bits`), and relates the index of
a block with a root (`indexTo`), the deepest block of a set (`IsDeepest`) and the newest ancestor
candidate (`IsViableAncestor`) to the functions on abstract values (`Common/Ac/Basic.lean`). Nothing
here depends on the machine. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-! ## A set of blocks -/

/-- The bits of `x` that are set are those that satisfy `φ`. -/
def Bits (x : BitVec 64) (φ : Nat → Prop) : Prop := ∀ a, a < 64 → (x.getLsbD a = true ↔ φ a)

section
variable {x y : BitVec 64} {φ ψ : Nat → Prop}

theorem Bits.congr (h : Bits x φ) (e : ∀ a, a < 64 → (φ a ↔ ψ a)) : Bits x ψ :=
  fun a ha => (h a ha).trans (e a ha)

theorem Bits.or (h : Bits x φ) (h' : Bits y ψ) : Bits (x ||| y) fun a => φ a ∨ ψ a := fun a ha => by
  rw [BitVec.getLsbD_or, Bool.or_eq_true, h a ha, h' a ha]

theorem Bits.and (h : Bits x φ) (h' : Bits y ψ) : Bits (x &&& y) fun a => φ a ∧ ψ a :=
  fun a ha => by rw [BitVec.getLsbD_and, Bool.and_eq_true, h a ha, h' a ha]

theorem Bits.zero : Bits 0#64 fun _ => False := fun a _ => by simp

theorem Bits.one {i : Nat} (_ : i < 64) : Bits (1#64 <<< i) fun a => a = i := fun a ha => by
  rw [BitVec.getLsbD_shiftLeft]
  simp only [BitVec.getLsbD_one, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not]
  omega

theorem Bits.ext (h : Bits x φ) (h' : Bits y φ) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro a ha
  rw [Bool.eq_iff_iff, h a ha, h' a ha]

/-- A set with no element is zero. -/
theorem Bits.eq_zero (h : Bits x φ) : x = 0#64 ↔ ∀ a, a < 64 → ¬ φ a := by
  constructor
  · intro e a ha hp
    subst e
    exact absurd ((h a ha).2 hp) (by simp)
  · intro hn
    exact h.ext fun a ha => ⟨fun hb => absurd hb (by simp), fun hp => absurd hp (hn a ha)⟩

/-- `test` with one bit. -/
theorem Bits.test (h : Bits x φ) {i : Nat} (hi : i < 64) : x &&& 1#64 <<< i = 0#64 ↔ ¬ φ i := by
  rw [(h.and (Bits.one hi)).eq_zero]
  exact ⟨fun hn hp => hn i hi ⟨hp, rfl⟩, fun hn a _ hp => hn (by rw [← hp.2]; exact hp.1)⟩

theorem Bits.test' (h : Bits x φ) {i : Nat} (hi : i < 64) : 1#64 <<< i &&& x = 0#64 ↔ ¬ φ i := by
  rw [BitVec.and_comm]; exact h.test hi

theorem toNat_one_shiftLeft {i : Nat} (hi : i < 64) : (1#64 <<< i).toNat = 2 ^ i := by
  rw [BitVec.toNat_shiftLeft, show (1#64).toNat = 1 from rfl, Nat.one_shiftLeft]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hi)

/-- Below the bit `i` as a number: no bit from `i` on is set. -/
theorem Bits.none_from (h : Bits x φ) {i : Nat} (hi : i < 64)
    (hlt : x.toNat < (1#64 <<< i).toNat) : ∀ a, a < 64 → i ≤ a → ¬ φ a := by
  intro a ha hia hp
  rw [toNat_one_shiftLeft hi] at hlt
  have hb := (h a ha).2 hp
  rw [BitVec.getLsbD, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt
    (Nat.pow_le_pow_right (by decide) hia))] at hb
  exact absurd hb (by decide)

/-- Not below the bit `i`, when the set is below `c`: then `i` is below `c`. -/
theorem Bits.lt_of_ge (h : Bits x φ) {c i : Nat} (hc : ∀ a, φ a → a < c) (hi : i < 64)
    (hge : ¬ x.toNat < (1#64 <<< i).toNat) : i < c := by
  rw [toNat_one_shiftLeft hi] at hge
  refine Nat.lt_of_not_le fun hci => hge (Nat.lt_pow_two_of_testBit _ fun j hj => ?_)
  by_cases h64 : j < 64
  · have := h j h64
    rw [BitVec.getLsbD] at this
    rw [Bool.eq_false_iff]
    intro hb
    have := hc j (this.1 hb)
    omega
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt
      (Nat.pow_le_pow_right (by decide) (by omega)))

end

/-! ## The index of a block -/

/-- The index of the newest of the first `k` blocks with the root `r`, or 16 when there is none. -/
def indexTo (B : List UInt8) (r : BitVec 64) : Nat → Nat
  | 0 => 16
  | k + 1 => if qwordAt B (blockAt k) = r then k else indexTo B r k

/-- The index of the block of a concrete state with the root `r`, or 16 when there is none. -/
def indexOf (B : List UInt8) (r : BitVec 64) : Nat := indexTo B r (blockCount B)

theorem indexTo_spec (B : List UInt8) (r : BitVec 64) : ∀ k,
    (indexTo B r k = 16 ∧ ∀ i, i < k → qwordAt B (blockAt i) ≠ r) ∨
      (indexTo B r k < k ∧ qwordAt B (blockAt (indexTo B r k)) = r)
  | 0 => .inl ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | k + 1 => by
    unfold indexTo
    by_cases h : qwordAt B (blockAt k) = r
    · rw [ite_eq_left h]; exact .inr ⟨Nat.lt_succ_self k, h⟩
    · rw [ite_eq_right h]
      rcases indexTo_spec B r k with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine .inl ⟨h1, fun i hi => ?_⟩
        by_cases e : i = k
        · rw [e]; exact h
        · exact h2 i (by omega)
      · exact .inr ⟨by omega, h2⟩

theorem indexTo_le (B : List UInt8) (r : BitVec 64) {k : Nat} (hk : k ≤ 16) :
    indexTo B r k ≤ 16 := by
  rcases indexTo_spec B r k with ⟨h, -⟩ | ⟨h, -⟩ <;> omega

/-! ## Ancestry by indices -/

/-- The block at index `a` is the block at index `i` or an ancestor of it. -/
def AncOf (B : List UInt8) (a i : Nat) : Prop :=
  anc (tree B) (blockRoot B a) (blockRoot B i) = true

section
variable {B : List UInt8}

theorem blockRoot_inj' (hw : ParentsFirst (tree B)) {i j : Nat} (hi : i < blockCount B)
    (hj : j < blockCount B) (h : blockRoot B i = blockRoot B j) : i = j :=
  blockRoot_inj B (blockCount B) hw i j hi hj h

theorem indexOf_blockRoot (hw : ParentsFirst (tree B)) {i : Nat} (hi : i < blockCount B) :
    indexOf B (qwordAt B (blockAt i)) = i := by
  rcases indexTo_spec B (qwordAt B (blockAt i)) (blockCount B) with ⟨-, h⟩ | ⟨h1, h2⟩
  · exact absurd rfl (h i hi)
  · exact blockRoot_inj' hw h1 hi (congrArg BitVec.toNat h2)

theorem indexOf_le (hc : blockCount B ≤ 16) (r : BitVec 64) : indexOf B r ≤ 16 := indexTo_le B r hc

/-- A root of the tree is that of a block. -/
theorem mem_tree_root {r : Nat} (h : r ∈ (tree B).map Prod.fst) :
    ∃ i, i < blockCount B ∧ blockRoot B i = r := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
  rw [tree, List.mem_reverse] at he
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
  exact ⟨j, List.mem_range.1 hj, rfl⟩

/-- Ancestry between the root `r` and a block, by the index of the block with the root `r`. -/
theorem anc_index (hc : blockCount B ≤ 16) (r : BitVec 64) {b : Nat} :
    anc (tree B) r.toNat b = true ↔
      indexOf B r < blockCount B ∧ anc (tree B) (blockRoot B (indexOf B r)) b = true := by
  rcases indexTo_spec B r (blockCount B) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e : indexOf B r = 16 := h1
    constructor
    · intro h
      obtain ⟨j, hj, hr⟩ := mem_tree_root (anc_mem_left h)
      exact absurd (BitVec.eq_of_toNat_eq hr) (h2 j hj)
    · rintro ⟨hlt, -⟩
      rw [e] at hlt; omega
  · have e : blockRoot B (indexOf B r) = r.toNat := congrArg BitVec.toNat h2
    rw [e]
    exact ⟨fun h => ⟨h1, h⟩, fun h => h.2⟩

theorem anc_index_right (hc : blockCount B ≤ 16) (r : BitVec 64) {a : Nat} :
    anc (tree B) a r.toNat = true ↔
      indexOf B r < blockCount B ∧ anc (tree B) a (blockRoot B (indexOf B r)) = true := by
  rcases indexTo_spec B r (blockCount B) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e : indexOf B r = 16 := h1
    constructor
    · intro h
      obtain ⟨j, hj, hr⟩ := mem_tree_root (anc_mem h)
      exact absurd (BitVec.eq_of_toNat_eq hr) (h2 j hj)
    · rintro ⟨hlt, -⟩
      rw [e] at hlt; omega
  · have e : blockRoot B (indexOf B r) = r.toNat := congrArg BitVec.toNat h2
    rw [e]
    exact ⟨fun h => ⟨h1, h⟩, fun h => h.2⟩

theorem parentsFirst_treeTo (hw : ParentsFirst (tree B)) : ∀ d k, k + d = blockCount B →
    ParentsFirst (treeTo B k)
  | 0, k, h => by rw [show k = blockCount B by omega]; exact hw
  | d + 1, k, h => by
    have := parentsFirst_treeTo hw d (k + 1) (by omega)
    rw [treeTo_succ] at this
    exact this.2.2

/-- An ancestor is not newer. -/
theorem AncOf.le (hw : ParentsFirst (tree B)) {a i : Nat} (ha : a < blockCount B)
    (hi : i < blockCount B) (h : AncOf B a i) : a ≤ i := by
  have h' : anc (treeTo B (i + 1)) (blockRoot B a) (blockRoot B i) = true := by
    rw [← anc_treeTo_root B (blockRoot B a) i (blockCount B) hi hw]; exact h
  have hm := anc_mem_left h'
  simp only [treeTo, List.map_reverse, List.map_map, List.mem_reverse, List.mem_map,
    List.mem_range, Function.comp_apply] at hm
  obtain ⟨j, hj, e⟩ := hm
  have := blockRoot_inj' hw (by omega) ha e
  omega

/-- The ancestors of a block with no parent. -/
theorem anc_root (hw : ParentsFirst (tree B)) {a i : Nat} (ha : a < blockCount B)
    (hi : i < blockCount B) (h0 : qwordAt B (blockAt i + 1) = 0#64) : AncOf B a i ↔ a = i := by
  unfold AncOf
  rw [show tree B = treeTo B (blockCount B) from rfl,
    anc_treeTo_root B (blockRoot B a) i (blockCount B) hi hw]
  unfold blockRoot
  rw [anc_treeTo_succ, ite_eq_left rfl, ite_eq_left h0]
  by_cases e : qwordAt B (blockAt i) = qwordAt B (blockAt a)
  · rw [ite_eq_left e]
    exact ⟨fun _ => blockRoot_inj' hw ha hi (congrArg BitVec.toNat e.symm), fun _ => rfl⟩
  · rw [ite_eq_right e]
    exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd (by rw [h]) e⟩

/-- The parent of a block is an older block, and the ancestors of the block are the block and those
of its parent. -/
theorem anc_parent (hw : ParentsFirst (tree B)) {i : Nat} (hi : i < blockCount B)
    (h0 : qwordAt B (blockAt i + 1) ≠ 0#64) :
    ∃ j, j < i ∧ qwordAt B (blockAt j) = qwordAt B (blockAt i + 2) ∧
      ∀ a, a < blockCount B → (AncOf B a i ↔ a = i ∨ AncOf B a j) := by
  have hp := parentsFirst_treeTo hw (blockCount B - (i + 1)) (i + 1) (by omega)
  rw [treeTo_succ] at hp
  have hpar : blockParent B i = some (qwordAt B (blockAt i + 2)).toNat := by
    unfold blockParent; rw [ite_eq_right h0]
  have hm := hp.2.1 _ hpar
  simp only [treeTo, List.map_reverse, List.map_map, List.mem_reverse, List.mem_map,
    List.mem_range, Function.comp_apply] at hm
  obtain ⟨j, hj, e⟩ := hm
  refine ⟨j, hj, BitVec.eq_of_toNat_eq e, fun a ha => ?_⟩
  have h1 : AncOf B a i ↔ anc (treeTo B (i + 1)) (qwordAt B (blockAt a)).toNat
      (qwordAt B (blockAt i)).toNat = true := by
    unfold AncOf
    rw [show tree B = treeTo B (blockCount B) from rfl,
      anc_treeTo_root B (blockRoot B a) i (blockCount B) hi hw]
    rfl
  have h2 : AncOf B a j ↔ anc (treeTo B i) (qwordAt B (blockAt a)).toNat
      (qwordAt B (blockAt i + 2)).toNat = true := by
    unfold AncOf
    rw [← e, show tree B = treeTo B (blockCount B) from rfl,
      anc_treeTo_root B (blockRoot B a) j (blockCount B) (by omega) hw]
    show _ ↔ anc (treeTo B i) (blockRoot B a) (blockRoot B j) = true
    rw [anc_treeTo_root B (blockRoot B a) j i hj hp.2.2]
  rw [h1, h2, anc_treeTo_succ, ite_eq_left rfl]
  by_cases e : qwordAt B (blockAt i) = qwordAt B (blockAt a)
  · rw [ite_eq_left e]
    exact ⟨fun _ => .inl (blockRoot_inj' hw ha hi (congrArg BitVec.toNat e.symm)), fun _ => rfl⟩
  · rw [ite_eq_right e, ite_eq_right h0]
    exact ⟨.inr, fun h => h.resolve_left fun h => e (by rw [h])⟩

end

/-! ## The sets of the table -/

/-- The block at index `a` is in the tree of the frame. -/
def FrameAt (B : List UInt8) (a : Nat) : Prop := anc (tree B) (rootF B) (blockRoot B a) = true

/-- The block at index `a` is a viable head. -/
def HeadAt (B : List UInt8) (a : Nat) : Prop :=
  FrameAt B a ∧ viable (tree B) (rootJ B) (heightJ B) (heightMax B) (blockRoot B a)
    (qwordAt B (blockAt a + 5)).toNat = true

/-- The block at index `a` is in the viable tree. -/
def ViableAt (B : List UInt8) (a : Nat) : Prop :=
  FrameAt B a ∧ ∃ i, i < blockCount B ∧ HeadAt B i ∧ AncOf B a i

/-- The block at index `a` is an ancestor candidate. -/
def CandidateAt (B : List UInt8) (a : Nat) : Prop :=
  anc (tree B) (blockRoot B a) (rootF B) = true ∨ ViableAt B a

/-- The set of a property of the blocks of a concrete state. -/
abbrev BlockSet (B : List UInt8) (x : BitVec 64) (φ : Nat → Prop) : Prop :=
  Bits x fun a => a < blockCount B ∧ φ a

/-- **What a filled block table holds**: the table starts at the first quadword of `T`. -/
structure IsTable (B T : List UInt8) : Prop where
  /-- For each index, the block and its ancestors; no block for an index of no block. -/
  entry : ∀ i, i ≤ 16 → BlockSet B (qwordAt T i) fun a => i < blockCount B ∧ AncOf B a i
  /-- The blocks of the tree of the frame. -/
  frame : BlockSet B (qwordAt T 17) (FrameAt B)
  /-- The viable heads. -/
  heads : BlockSet B (qwordAt T 18) (HeadAt B)
  /-- The viable tree. -/
  viable : BlockSet B (qwordAt T 19) (ViableAt B)
  /-- The ancestor candidates. -/
  candidates : BlockSet B (qwordAt T 20) (CandidateAt B)

/-- The table depends on its own quadwords alone. -/
theorem IsTable.of_same {B T T' : List UInt8} (h : IsTable B T)
    (e : ∀ j, j < 21 → qwordAt T' j = qwordAt T j) : IsTable B T' :=
  ⟨fun i hi => by rw [e i (by omega)]; exact h.entry i hi, by rw [e 17 (by omega)]; exact h.frame,
    by rw [e 18 (by omega)]; exact h.heads, by rw [e 19 (by omega)]; exact h.viable,
    by rw [e 20 (by omega)]; exact h.candidates⟩

/-- The table is that of the part of `Σ` of a concrete state alone. -/
theorem IsTable.of_sigma {B B' T : List UInt8} (h : IsTable B T) (hc : blockCount B ≤ 16)
    (e : ∀ j, j < sigmaQwords → qwordAt B' j = qwordAt B j) : IsTable B' T := by
  have hs : sigmaQwords = 786774 := rfl
  have hbc := blockCount_of_sigma e
  have ht := tree_of_sigma (show blockCount B ≤ blockCapacity from hc) e
  have hr : ∀ a, a < blockCount B → blockRoot B' a = blockRoot B a := fun a ha =>
    blockRoot_of_sigma e (Nat.lt_of_lt_of_le ha hc)
  have hF : rootF B' = rootF B := by unfold rootF; rw [e _ (by decide)]
  have hJ : rootJ B' = rootJ B := by unfold rootJ; rw [e _ (by decide)]
  have hhj : heightJ B' = heightJ B := by unfold heightJ; rw [e _ (by decide)]
  have hhm : heightMax B' = heightMax B := by unfold heightMax; rw [e _ (by decide)]
  have anc' : ∀ a i, a < blockCount B → i < blockCount B → (AncOf B' a i ↔ AncOf B a i) := by
    intro a i ha hi
    unfold AncOf
    rw [ht, hr a ha, hr i hi]
  have frame' : ∀ a, a < blockCount B → (FrameAt B' a ↔ FrameAt B a) := by
    intro a ha
    unfold FrameAt
    rw [ht, hF, hr a ha]
  have head' : ∀ a, a < blockCount B → (HeadAt B' a ↔ HeadAt B a) := by
    intro a ha
    unfold HeadAt
    rw [frame' a ha, ht, hJ, hhj, hhm, hr a ha,
      e (blockAt a + 5) (by have := blockAt_eq a; omega)]
  have viable' : ∀ a, a < blockCount B → (ViableAt B' a ↔ ViableAt B a) := by
    intro a ha
    unfold ViableAt
    rw [frame' a ha, hbc]
    exact and_congr_right fun _ => exists_congr fun i => and_congr_right fun hi => by
      rw [head' i hi, anc' a i ha hi]
  have cand' : ∀ a, a < blockCount B → (CandidateAt B' a ↔ CandidateAt B a) := by
    intro a ha
    unfold CandidateAt
    rw [ht, hF, hr a ha, viable' a ha]
  refine ⟨fun i hi => (h.entry i hi).congr fun a _ => ?_, h.frame.congr fun a _ => ?_,
    h.heads.congr fun a _ => ?_, h.viable.congr fun a _ => ?_,
    h.candidates.congr fun a _ => ?_⟩
  · rw [hbc]
    exact and_congr_right fun ha => and_congr_right fun hi => (anc' a i ha hi).symm
  · rw [hbc]; exact and_congr_right fun ha => (frame' a ha).symm
  · rw [hbc]; exact and_congr_right fun ha => (head' a ha).symm
  · rw [hbc]; exact and_congr_right fun ha => (viable' a ha).symm
  · rw [hbc]; exact and_congr_right fun ha => (cand' a ha).symm

section
variable {n : Nat} {B : List UInt8}

theorem inFrame_iff {a : Nat} : inFrame (absValue n B) (blockRoot B a) = true ↔ FrameAt B a := by
  unfold inFrame FrameAt
  rw [tree_absValue]; rfl

theorem inViableTree_iff {a : Nat} :
    inViableTree (absValue n B) (blockRoot B a) = true ↔ ViableAt B a := by
  unfold inViableTree ViableAt
  rw [Bool.and_eq_true, inFrame_iff, List.any_eq_true]
  refine and_congr_right fun _ => ?_
  unfold toFrameExecutable
  simp only [List.mem_map, List.mem_filter, tree_absValue]
  constructor
  · rintro ⟨_, ⟨e, ⟨he, hv⟩, rfl⟩, ha⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    rw [Bool.and_eq_true] at hv
    exact ⟨i, List.mem_range.1 hi, hv, ha⟩
  · rintro ⟨i, hi, hh, ha⟩
    exact ⟨blockRoot B i, ⟨_, ⟨List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩,
      by rw [Bool.and_eq_true]; exact hh⟩, rfl⟩, ha⟩

theorem candidate_iff' {a : Nat} :
    ancestorCandidate (absValue n B) (blockRoot B a) = true ↔ CandidateAt B a := by
  unfold ancestorCandidate CandidateAt
  rw [Bool.or_eq_true, inViableTree_iff, tree_absValue]; rfl

/-! ## The depth of a block and the deepest block of a set -/

/-- The depth of the block at index `a`. -/
def depthAt (n : Nat) (B : List UInt8) (a : Nat) : Nat := depthValue (absValue n B) (blockRoot B a)

private theorem lowBits_eq_countP (x : BitVec 64) : ∀ m,
    lowBits x m = (List.range m).countP fun a => x.getLsbD a
  | 0 => rfl
  | m + 1 => by
    rw [lowBits, lowBits_eq_countP x m, List.range_succ, List.countP_append]
    cases h : x.getLsbD m <;> simp [h]

private theorem countP_range (p : Nat → Bool) (c : Nat) (h : ∀ a, p a = true → a < c) : ∀ d,
    (List.range (c + d)).countP p = (List.range c).countP p
  | 0 => rfl
  | d + 1 => by
    rw [← Nat.add_assoc, List.range_succ, List.countP_append, countP_range p c h d]
    have : p (c + d) = false := Bool.eq_false_iff.2 fun hp => by have := h _ hp; omega
    simp [this]

/-- The population count of a set of indices below `c` is the number of them. -/
theorem Bits.cpop {x : BitVec 64} {φ : Nat → Prop} (h : Bits x φ) {c : Nat} (hc : c ≤ 64)
    (hφ : ∀ a, φ a → a < c) :
    x.cpop.toNat = (List.range c).countP fun a => x.getLsbD a := by
  have e64 : List.range 64 = List.range (c + (64 - c)) := congrArg List.range (by omega)
  rw [toNat_cpop_eq_lowBits, lowBits_eq_countP, e64]
  refine countP_range _ c (fun a ha => ?_) _
  by_cases h64 : a < 64
  · exact hφ a ((h a h64).1 ha)
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)] at ha
    exact absurd ha (by decide)

/-- **The depth**, as the population count of a conjunction reads it. -/
theorem depth_cpop {T : List UInt8} (hT : IsTable B T) (hc : blockCount B ≤ 16) {a : Nat}
    (ha : a < blockCount B) :
    (qwordAt T a &&& qwordAt T 17).cpop.toNat = depthAt n B a := by
  rw [toNat_cpop_eq_lowBits, lowBits_eq_countP]
  have hb := (hT.entry a (by omega)).and hT.frame
  have e64 : List.range 64 = List.range (blockCount B + (64 - blockCount B)) :=
    congrArg List.range (by omega)
  rw [e64, countP_range _ (blockCount B) (fun x hx => ?_)]
  · unfold depthAt depthValue
    rw [← List.countP_eq_length_filter, tree_absValue, tree, List.countP_reverse, List.countP_map]
    refine List.countP_congr fun x hx => ?_
    have hx' := List.mem_range.1 hx
    rw [hb x (by omega)]
    show _ ↔ (inFrame (absValue n B) (blockRoot B x) &&
      anc (tree B) (blockRoot B x) (blockRoot B a)) = true
    rw [Bool.and_eq_true, inFrame_iff]
    exact ⟨fun h => ⟨h.2.2, h.1.2.2⟩, fun h => ⟨⟨hx', ha, h.2⟩, hx', h.1⟩⟩
  · by_cases h64 : x < 64
    · exact ((hb x h64).1 hx).1.1
    · rw [BitVec.getLsbD_of_ge _ _ (by omega)] at hx
      exact absurd hx (by decide)

/-- The block at index `d` goes before the one at index `a`: it is deeper, or as deep with the
smaller root. -/
def Deeper (n : Nat) (B : List UInt8) (d a : Nat) : Prop :=
  depthAt n B a < depthAt n B d ∨ (depthAt n B a = depthAt n B d ∧ blockRoot B d < blockRoot B a)

/-- `d` is the index of the deepest of the first `k` blocks that satisfy `φ`, or 16 when there is
none. -/
def IsDeepestTo (n : Nat) (B : List UInt8) (φ : Nat → Prop) (k d : Nat) : Prop :=
  (d = 16 ∧ ∀ a, a < k → ¬ φ a) ∨ (d < k ∧ φ d ∧ ∀ a, a < k → φ a → a = d ∨ Deeper n B d a)

/-- `d` is the index of the deepest block that satisfies `φ`, or 16 when there is none. -/
def IsDeepest (n : Nat) (B : List UInt8) (φ : Nat → Prop) (d : Nat) : Prop :=
  IsDeepestTo n B φ (blockCount B) d

/-- The root of the block at an index, none for an index of no block. -/
def rootOption (B : List UInt8) (d : Nat) : Option Nat :=
  if d < blockCount B then some (blockRoot B d) else none

theorem IsDeepest.value {φ : Nat → Prop} {d : Nat} {R : List Nat} (hc : blockCount B ≤ 16)
    (h : IsDeepest n B φ d)
    (hR : ∀ r, r ∈ R ↔ ∃ a, a < blockCount B ∧ φ a ∧ blockRoot B a = r) :
    deepestValue (absValue n B) R = rootOption B d := by
  unfold rootOption
  rcases h with ⟨rfl, h⟩ | ⟨hd, hp, h⟩
  · rw [ite_eq_right (by omega)]
    have : R = [] := by
      refine List.eq_nil_iff_forall_not_mem.2 fun r hr => ?_
      obtain ⟨a, ha, hpa, -⟩ := (hR r).1 hr
      exact h a ha hpa
    rw [this]; rfl
  · rw [ite_eq_left hd]
    have hm : blockRoot B d ∈ R := (hR _).2 ⟨d, hd, hp, rfl⟩
    unfold deepestValue
    cases hf : R.find? (fun b => R.all fun c => c == b ||
        decide (depthValue (absValue n B) c < depthValue (absValue n B) b) ||
        (depthValue (absValue n B) c == depthValue (absValue n B) b && decide (b < c))) with
    | none =>
      refine absurd ?_ (List.find?_eq_none.1 hf _ hm)
      rw [List.all_eq_true]
      intro c hcR
      obtain ⟨a, ha, hpa, rfl⟩ := (hR c).1 hcR
      rcases h a ha hpa with e | e | ⟨e1, e2⟩
      · simp [e]
      · have e' : depthValue (absValue n B) (blockRoot B a) <
          depthValue (absValue n B) (blockRoot B d) := e
        simp [e']
      · have e' : depthValue (absValue n B) (blockRoot B a) =
          depthValue (absValue n B) (blockRoot B d) := e1
        simp [e', e2]
    | some b =>
      have hs := List.find?_some hf
      have hb := List.all_eq_true.1 hs _ hm
      obtain ⟨a, ha, hpa, rfl⟩ := (hR b).1 (List.mem_of_find?_eq_some hf)
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
      rcases h a ha hpa with e | e
      · rw [e]
      · have : Deeper n B d a := e
        unfold Deeper depthAt at this
        rcases hb with (hb | hb) | hb
        · rw [hb]
        · omega
        · omega

/-! ## The newest ancestor candidate -/

/-- `d` is the index of the newest of the first `k` blocks that satisfy `φ`, or 16 when there is
none. -/
def IsNewestTo (φ : Nat → Prop) (k d : Nat) : Prop :=
  (d = 16 ∧ ∀ a, a < k → ¬ φ a) ∨ (d < k ∧ φ d ∧ ∀ a, a < k → φ a → a ≤ d)

theorem IsNewestTo.value {d i : Nat} (hc : blockCount B ≤ 16) (hw : ParentsFirst (tree B))
    (h : IsNewestTo (fun a => AncOf B a i ∧ CandidateAt B a) (blockCount B) d) :
    viableAncestorValue (absValue n B) (blockRoot B i) = rootOption B d := by
  unfold rootOption viableAncestorValue
  rw [tree_absValue]
  cases hf : firstAncestor (ancestorCandidate (absValue n B)) (tree B) (blockRoot B i) with
  | none =>
    have hn := firstAncestor_none _ (tree B) _ hf
    rcases h with ⟨rfl, -⟩ | ⟨-, hp, -⟩
    · rw [ite_eq_right (by omega)]
    · have := hn _ hp.1
      rw [candidate_iff'.2 hp.2] at this
      exact absurd this (by decide)
  | some x =>
    obtain ⟨h1, h2, h3⟩ := firstAncestor_some _ (tree B) hw _ _ hf
    obtain ⟨e, he, rfl⟩ := mem_tree_root (anc_mem_left h1)
    have hce := candidate_iff'.1 h2
    rcases h with ⟨-, h⟩ | ⟨hd, hp, h⟩
    · exact absurd ⟨h1, hce⟩ (h e he)
    · have a1 := h e he ⟨h1, hce⟩
      have a2 := AncOf.le hw hd he (h3 _ hp.1 (candidate_iff'.2 hp.2))
      rw [ite_eq_left hd, show e = d by omega]

end

end GoldilocksAsm
