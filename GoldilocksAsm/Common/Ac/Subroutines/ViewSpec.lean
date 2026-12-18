module

public import GoldilocksAsm.Common.Ac.Subroutines.HeadWalk
public import GoldilocksAsm.Common.Ac.Subroutines.Unlock
import GoldilocksAsm.Common.Ac.HeadSpec

/-! # The counts of a view table and the views of the abstract values

The subroutines that count votes read them in a view table and count by the indices of the votes
(`Common/Ac/Subroutines/ViewTable.lean`). The functions on abstract values count validators in
lists without their repeats (`Common/Ac/Head.lean`). This file says when the votes of a view table
stand for a view of the abstract values (`ViewOf`), and proves that the counts then agree: the
validators with a vote, those with two votes, the head score of a block (`scoreAt`) and the number
of its opponents (`opponentsAt`). It also proves that the votes `.LpoolView` takes from the pool of
the slot before (`poolViewValue`) stand for the view of that pool (`voteViewValue`), and that, for
votes that stand for a view, the index `.Lhead` returns and the locks `.Lunlock` leaves are the head
and the unlocking of the abstract values (`headValue`, `unlockValue`); the walk is also stated for
any set of blocks (`ViewOf.walk`). Nothing here depends on the machine. -/

public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-! ## Counting -/

/-- The count of the indices below `k` with a property is the length of the list of them. -/
theorem countTo_eq_filter (φ : Nat → Prop) [DecidablePred φ] : ∀ k,
    countTo φ k = ((List.range k).filter fun i => decide (φ i)).length
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, ← countTo_eq_filter φ k]
    by_cases h : φ k
    · rw [countTo_pos h]; simp [h]
    · rw [countTo_neg h]; simp [h]

/-- The count of two properties that exclude each other. -/
theorem countTo_or {φ ψ : Nat → Prop} [DecidablePred φ] [DecidablePred ψ]
    (h : ∀ i, φ i → ¬ ψ i) : ∀ k,
    countTo (fun i => φ i ∨ ψ i) k = countTo φ k + countTo ψ k
  | 0 => rfl
  | k + 1 => by
    have ih := countTo_or h k
    by_cases h1 : φ k
    · rw [countTo_pos (φ := fun i => φ i ∨ ψ i) (.inl h1), countTo_pos h1, countTo_neg (h k h1),
        ih]
      omega
    · by_cases h2 : ψ k
      · rw [countTo_pos (φ := fun i => φ i ∨ ψ i) (.inr h2), countTo_neg h1, countTo_pos h2, ih]
        omega
      · rw [countTo_neg (φ := fun i => φ i ∨ ψ i) (fun h' => h'.elim h1 h2), countTo_neg h1,
          countTo_neg h2, ih]

/-- **A count by indices is a number of validators**: when the indices with the property name
different validators, and the validators they name are those of a list, the count is the length of
the list without its repeats. -/
theorem countTo_dedup {n : Nat} (φ : Nat → Prop) [DecidablePred φ] (f : Nat → Nat) (k : Nat)
    (L : List (Fin n))
    (inj : ∀ i i', i < k → i' < k → φ i → φ i' → f i = f i' → i = i')
    (h1 : ∀ y, y ∈ L → ∃ i, i < k ∧ φ i ∧ f i = y.val)
    (h2 : ∀ i, i < k → φ i → ∃ y, y ∈ L ∧ y.val = f i) :
    countTo φ k = L.dedup.length := by
  rw [countTo_eq_filter]
  have hnd : (((List.range k).filter fun i => decide (φ i)).map f).Nodup := by
    refine List.Nodup.map_on (fun x hx y hy e => ?_) (List.nodup_range.filter _)
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hx hy
    exact inj x y hx.1 hy.1 hx.2 hy.2 e
  rw [← List.length_map (f := f), ← List.toFinset_card_of_nodup hnd, ← List.card_toFinset,
    ← Finset.card_image_of_injective _ Fin.val_injective]
  congr 1
  ext y
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq,
    Finset.mem_image]
  constructor
  · rintro ⟨i, ⟨hi, hp⟩, rfl⟩
    obtain ⟨y, hy, e⟩ := h2 i hi hp
    exact ⟨y, hy, e⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hi, hp, e⟩ := h1 x hx
    exact ⟨i, ⟨hi, hp⟩, e⟩

/-! ## The votes of a validator -/

/-- Each vote has a first vote of its validator, not after it. -/
theorem exists_first (V : List ViewVote) (i : Nat) :
    ∃ i0, i0 ≤ i ∧ FirstAt V i0 ∧ (voteAt V i0).1 = (voteAt V i).1 := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    by_cases h : FirstAt V i
    · exact ⟨i, Nat.le_refl i, h, rfl⟩
    · have : ∃ j, j < i ∧ (voteAt V j).1 = (voteAt V i).1 :=
        Classical.byContradiction fun hc => h fun j hj e => hc ⟨j, hj, e⟩
      obtain ⟨j, hj, e⟩ := this
      obtain ⟨i0, h0, hf, e0⟩ := ih j hj
      exact ⟨i0, by omega, hf, e0.trans e⟩

/-- A validator with two votes has them at each of its votes. -/
theorem MultiAt.same {V : List ViewVote} {i i0 : Nat} (hm : MultiAt V i) (hi : i < V.length)
    (e : (voteAt V i0).1 = (voteAt V i).1) : MultiAt V i0 := by
  by_cases e' : i0 = i
  · rw [e']; exact hm
  · exact ⟨i, hi, fun h => e' h.symm, e.symm⟩

/-- Two votes of a validator with one vote are one vote. -/
theorem eq_of_single {V : List ViewVote} {i i' : Nat} (hi : i < V.length)
    (e : (voteAt V i).1 = (voteAt V i').1) (hn : ¬ MultiAt V i') : i = i' :=
  Classical.byContradiction fun hne => hn ⟨i, hi, hne, e⟩

/-- Two first votes of one validator are one vote. -/
theorem eq_of_first {V : List ViewVote} {i i' : Nat} (hf : FirstAt V i) (hf' : FirstAt V i')
    (e : (voteAt V i).1 = (voteAt V i').1) : i = i' := by
  rcases Nat.lt_trichotomy i i' with hlt | heq | hgt
  · exact absurd e (hf' i hlt)
  · exact heq
  · exact absurd e.symm (hf i' hgt)

/-- The validators `equivocatorsValue` lists. -/
theorem mem_equivocatorsValue {n : Nat} (l : List (AC.Vote n)) (y : Fin n) :
    y ∈ equivocatorsValue l ↔
      ∃ x, x ∈ l ∧ (∃ x', x' ∈ l ∧ x' ≠ x ∧ x'.val = x.val) ∧ x.val = y := by
  unfold equivocatorsValue
  simp only [List.mem_map, List.mem_filter, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨x, ⟨hx, x', hx', hne, he⟩, hy⟩
    exact ⟨x, hx, ⟨x', hx', hne, he⟩, hy⟩
  · rintro ⟨x, hx, ⟨x', hx', hne, he⟩, hy⟩
    exact ⟨x, ⟨hx, x', hx', hne, he⟩, hy⟩

/-! ## The votes of a view table as a view -/

/-- **The votes `V` of a view table stand for the view `P` of the slot `j`**, for the concrete
state `B`: no two votes of `V` have the same `val` and the same `head`; the votes of `P` are those
of the slot `j` with the `val` and the `head` of a vote of `V`, and its support those of them whose
vote of `V` is in the support; each `val` is below `n`; and the head of each vote of the support is
a block of the tree of the frame. -/
structure ViewOf (n : Nat) (B : List UInt8) (j : Int) (V : List ViewVote)
    (P : List (AC.Vote n) × List (AC.Vote n)) : Prop where
  /-- No two votes have the same `val` and the same `head`. -/
  distinct : ∀ i i', i < V.length → i' < V.length → (voteAt V i).1 = (voteAt V i').1 →
    (voteAt V i).2.1 = (voteAt V i').2.1 → i = i'
  /-- Each `val` is below `n`. -/
  bound : ∀ i, i < V.length → (voteAt V i).1.toNat < n
  /-- The slot is one of a vote, when there is a vote. -/
  slot : V = [] ∨ 0 ≤ j
  /-- The votes of the view. -/
  votes : ∀ x : AC.Vote n, x ∈ P.1 ↔ (x.slot : Int) = j ∧ ∃ i, i < V.length ∧
    (voteAt V i).1.toNat = x.val.val ∧ (voteAt V i).2.1.toNat = x.head
  /-- The support of the view. -/
  support : ∀ x : AC.Vote n, x ∈ P.2 ↔ (x.slot : Int) = j ∧ ∃ i, i < V.length ∧
    (voteAt V i).1.toNat = x.val.val ∧ (voteAt V i).2.1.toNat = x.head ∧
      (voteAt V i).2.2 = true
  /-- The head of a vote of the support is a block of the tree of the frame. -/
  framed : ∀ x : AC.Vote n, x ∈ P.2 → anc (tree B) (rootF B) x.head = true

section
variable {n : Nat} {B : List UInt8} {j : Int} {V : List ViewVote}
  {P : List (AC.Vote n) × List (AC.Vote n)}

/-- The vote of the view for the vote `i` of the table. -/
theorem ViewOf.vote_mem (h : ViewOf n B j V P) {i : Nat} (hi : i < V.length) :
    ∃ x : AC.Vote n, x ∈ P.1 ∧ (voteAt V i).1.toNat = x.val.val ∧
      (voteAt V i).2.1.toNat = x.head ∧ (x.slot : Int) = j ∧
      ((voteAt V i).2.2 = true → x ∈ P.2) := by
  have hj : 0 ≤ j := h.slot.resolve_left fun e => by rw [e] at hi; exact Nat.not_lt_zero _ hi
  have hs : ((j.toNat : Nat) : Int) = j := Int.toNat_of_nonneg hj
  exact ⟨⟨⟨_, h.bound i hi⟩, j.toNat, (voteAt V i).2.1.toNat⟩,
    (h.votes _).2 ⟨hs, i, hi, rfl, rfl⟩, rfl, rfl, hs,
    fun hf => (h.support _).2 ⟨hs, i, hi, rfl, rfl, hf⟩⟩

/-- A vote of the view is a vote of the table, in the support of the one exactly when it is in the
support of the other. -/
theorem ViewOf.find (h : ViewOf n B j V P) {x : AC.Vote n} (hx : x ∈ P.1) :
    ∃ i, i < V.length ∧ (voteAt V i).1.toNat = x.val.val ∧ (voteAt V i).2.1.toNat = x.head ∧
      ((voteAt V i).2.2 = true ↔ x ∈ P.2) := by
  obtain ⟨hs, i, hi, hv, hh⟩ := (h.votes x).1 hx
  refine ⟨i, hi, hv, hh, fun hf => (h.support x).2 ⟨hs, i, hi, hv, hh, hf⟩, fun hx2 => ?_⟩
  obtain ⟨-, i', hi', hv', hh', hf'⟩ := (h.support x).1 hx2
  rw [h.distinct i i' hi hi' (BitVec.eq_of_toNat_eq (hv.trans hv'.symm))
    (BitVec.eq_of_toNat_eq (hh.trans hh'.symm))]
  exact hf'

/-- The validator of the vote `i` is an equivocator of the view exactly when another vote of the
table has its `val`. -/
theorem ViewOf.equivocator (h : ViewOf n B j V P) {i : Nat} (hi : i < V.length) {y : Fin n}
    (hy : (voteAt V i).1.toNat = y.val) : y ∈ equivocatorsValue P.1 ↔ MultiAt V i := by
  rw [mem_equivocatorsValue]
  constructor
  · rintro ⟨x, hx, ⟨x', hx', hne, he⟩, rfl⟩
    obtain ⟨hs, a, ha, hav, hah⟩ := (h.votes x).1 hx
    obtain ⟨hs', a', ha', hav', hah'⟩ := (h.votes x').1 hx'
    have e1 : (voteAt V a).1 = (voteAt V i).1 := BitVec.eq_of_toNat_eq (hav.trans hy.symm)
    have e2 : (voteAt V a').1 = (voteAt V i).1 :=
      BitVec.eq_of_toNat_eq ((hav'.trans (congrArg Fin.val he)).trans hy.symm)
    have hne' : a' ≠ a := fun e => by
      rw [e] at hav' hah'
      apply hne
      obtain ⟨xv, xs, xh⟩ := x
      obtain ⟨xv', xs', xh'⟩ := x'
      have h1 : xv' = xv := Fin.ext (hav'.symm.trans hav)
      have h2 : xs' = xs := Int.ofNat.inj (hs'.trans hs.symm)
      have h3 : xh' = xh := hah'.symm.trans hah
      rw [h1, h2, h3]
    by_cases ea : a = i
    · exact ⟨a', ha', fun e => hne' (e.trans ea.symm), e2⟩
    · exact ⟨a, ha, ea, e1⟩
  · rintro ⟨i', hi', hne, e⟩
    obtain ⟨x, hx, hxv, hxh, hxs, -⟩ := h.vote_mem hi
    obtain ⟨x', hx', hxv', hxh', hxs', -⟩ := h.vote_mem hi'
    have hval : x'.val = x.val := Fin.ext (by rw [← hxv', ← hxv, e])
    refine ⟨x, hx, ⟨x', hx', fun ex => hne ?_, hval⟩, Fin.ext (hxv.symm.trans hy)⟩
    refine h.distinct i' i hi' hi e (BitVec.eq_of_toNat_eq ?_)
    rw [hxh', hxh, ex]

/-- **The validators with a vote.** -/
theorem ViewOf.voters (h : ViewOf n B j V P) :
    countTo (FirstAt V) V.length = (P.1.map fun x => x.val).dedup.length := by
  refine countTo_dedup _ (fun i => (voteAt V i).1.toNat) _ _ ?_ ?_ ?_
  · intro i i' _ _ hf hf' e
    exact eq_of_first hf hf' (BitVec.eq_of_toNat_eq e)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    obtain ⟨-, i, hi, hv, -⟩ := (h.votes x).1 hx
    obtain ⟨i0, h0, hf, e0⟩ := exists_first V i
    exact ⟨i0, by omega, hf, (congrArg BitVec.toNat e0).trans hv⟩
  · intro i hi _
    obtain ⟨x, hx, hv, -⟩ := h.vote_mem hi
    exact ⟨x.val, List.mem_map.2 ⟨x, hx, rfl⟩, hv.symm⟩

/-- **The validators with two votes.** -/
theorem ViewOf.equivocators (h : ViewOf n B j V P) :
    countTo (fun i => FirstAt V i ∧ MultiAt V i) V.length =
      (equivocatorsValue P.1).dedup.length := by
  refine countTo_dedup _ (fun i => (voteAt V i).1.toNat) _ _ ?_ ?_ ?_
  · intro i i' _ _ hf hf' e
    exact eq_of_first hf.1 hf'.1 (BitVec.eq_of_toNat_eq e)
  · intro y hy
    obtain ⟨x, hx, -, rfl⟩ := (mem_equivocatorsValue _ _).1 hy
    obtain ⟨-, i, hi, hv, -⟩ := (h.votes x).1 hx
    have hm := (h.equivocator hi hv).1 hy
    obtain ⟨i0, h0, hf, e0⟩ := exists_first V i
    exact ⟨i0, by omega, ⟨hf, hm.same hi e0⟩, (congrArg BitVec.toNat e0).trans hv⟩
  · intro i hi hp
    exact ⟨⟨_, h.bound i hi⟩, (h.equivocator hi rfl).2 hp.2, rfl⟩

variable {v : AbsNodeValue n}

/-- **The supporters of a block.** -/
theorem ViewOf.supporters (h : ViewOf n B j V P) (hc : blockCount B ≤ 16)
    (hv : v.sigma = absValue n B) {a : Nat} (ha : a < blockCount B) :
    countTo (SupportsAt B V a) V.length =
      (supportersValue v P j (blockRoot B a)).dedup.length := by
  have hmem : ∀ y, y ∈ supportersValue v P j (blockRoot B a) ↔ ∃ x, x ∈ P.2 ∧
      x.val ∉ equivocatorsValue P.1 ∧ (x.slot : Int) = j ∧
      anc (tree B) (blockRoot B a) x.head = true ∧ x.val = y := by
    intro y
    unfold supportersValue inFrame
    rw [hv, tree_absValue]
    simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨x, ⟨hx, ⟨⟨h1, h2⟩, -⟩, h4⟩, rfl⟩
      exact ⟨x, hx, h1, h2, h4, rfl⟩
    · rintro ⟨x, hx, h1, h2, h4, rfl⟩
      exact ⟨x, ⟨hx, ⟨⟨h1, h2⟩, h.framed x hx⟩, h4⟩, rfl⟩
  refine countTo_dedup _ (fun i => (voteAt V i).1.toNat) _ _ ?_ ?_ ?_
  · intro i i' hi _ _ hs' e
    exact eq_of_single hi (BitVec.eq_of_toNat_eq e) hs'.2.1
  · intro y hy
    obtain ⟨x, hx, hne, hs, han, rfl⟩ := (hmem y).1 hy
    obtain ⟨-, i, hi, hxv, hxh, hf⟩ := (h.support x).1 hx
    rw [← hxh] at han
    exact ⟨i, hi, ⟨hf, fun hm => hne ((h.equivocator hi hxv).2 hm), ha,
      (anc_index_right hc _).1 han⟩, hxv⟩
  · intro i hi hs
    obtain ⟨x, hx, hxv, hxh, hxs, hsup⟩ := h.vote_mem hi
    refine ⟨x.val, (hmem _).2 ⟨x, hsup hs.1, fun he => hs.2.1 ((h.equivocator hi hxv).1 he), hxs,
      ?_, rfl⟩, hxv.symm⟩
    rw [← hxh]
    exact (anc_index_right hc _).2 hs.2.2.2

/-- **The head score of a block**: what `.Lhead` counts is the head score of the view. -/
theorem ViewOf.scoreAt (h : ViewOf n B j V P) (hc : blockCount B ≤ 16)
    (hv : v.sigma = absValue n B) {a : Nat} (ha : a < blockCount B) :
    scoreAt B V a = headScoreValue v P j (blockRoot B a) := by
  unfold GoldilocksAsm.scoreAt headScoreValue
  rw [h.supporters hc hv ha, h.equivocators]
  omega

/-- **The opponents of a block**: what `.LviewOpponents` counts is the number of the opponents of
the view. -/
theorem ViewOf.opponentsAt (h : ViewOf n B j V P) (hc : blockCount B ≤ 16)
    (hv : v.sigma = absValue n B) {a : Nat} (ha : a < blockCount B) :
    opponentsAt B V a = (opponentsValue v P j (blockRoot B a)).dedup.length := by
  have hmem : ∀ y, y ∈ opponentsValue v P j (blockRoot B a) ↔ y ∈ equivocatorsValue P.1 ∨
      ∃ x, x ∈ P.2 ∧ (x.slot : Int) = j ∧ anc (tree B) x.head (blockRoot B a) ≠ true ∧
        anc (tree B) (blockRoot B a) x.head ≠ true ∧ x.val = y := by
    intro y
    unfold opponentsValue inFrame
    rw [hv, tree_absValue]
    simp only [List.mem_append, List.mem_map, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_false_iff]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨x, ⟨hx, ⟨h2, -⟩, h3, h4⟩, rfl⟩
      exact ⟨x, hx, h2, by rw [h3]; decide, by rw [h4]; decide, rfl⟩
    · rintro ⟨x, hx, h2, h3, h4, rfl⟩
      exact ⟨x, ⟨hx, ⟨h2, h.framed x hx⟩, Bool.eq_false_iff.2 h3, Bool.eq_false_iff.2 h4⟩, rfl⟩
  unfold GoldilocksAsm.opponentsAt
  rw [← countTo_or (fun i hp ho => ho.2.1 hp.2)]
  refine countTo_dedup _ (fun i => (voteAt V i).1.toNat) _ _ ?_ ?_ ?_
  · intro i i' hi hi' hp hp' e
    have e' := BitVec.eq_of_toNat_eq e
    rcases hp with hp | hp
    · rcases hp' with hp' | hp'
      · exact eq_of_first hp.1 hp'.1 e'
      · exact eq_of_single hi e' hp'.2.1
    · exact (eq_of_single hi' e'.symm hp.2.1).symm
  · intro y hy
    rcases (hmem y).1 hy with he | ⟨x, hx, hs, h3, h4, rfl⟩
    · obtain ⟨x, hx, -, rfl⟩ := (mem_equivocatorsValue _ _).1 he
      obtain ⟨-, i, hi, hxv, -⟩ := (h.votes x).1 hx
      have hm := (h.equivocator hi hxv).1 he
      obtain ⟨i0, h0, hf, e0⟩ := exists_first V i
      exact ⟨i0, by omega, .inl ⟨hf, hm.same hi e0⟩, (congrArg BitVec.toNat e0).trans hxv⟩
    · obtain ⟨-, i, hi, hxv, hxh, hf⟩ := (h.support x).1 hx
      rw [← hxh] at h3 h4
      by_cases hm : MultiAt V i
      · obtain ⟨i0, h0, hf0, e0⟩ := exists_first V i
        exact ⟨i0, by omega, .inl ⟨hf0, hm.same hi e0⟩, (congrArg BitVec.toNat e0).trans hxv⟩
      · exact ⟨i, hi, .inr ⟨hf, hm, fun hh => h3 ((anc_index hc _).2 ⟨hh.1, hh.2.2⟩),
          fun hh => h4 ((anc_index_right hc _).2 hh.2)⟩, hxv⟩
  · intro i hi hp
    rcases hp with hp | hp
    · exact ⟨⟨_, h.bound i hi⟩, (hmem _).2 (.inl ((h.equivocator hi rfl).2 hp.2)), rfl⟩
    · obtain ⟨x, hx, hxv, hxh, hxs, hsup⟩ := h.vote_mem hi
      refine ⟨x.val, (hmem _).2 (.inr ⟨x, hsup hp.1, hxs, ?_, ?_, rfl⟩), hxv.symm⟩
      · rw [← hxh]
        exact fun hh => hp.2.2.1 ⟨((anc_index hc _).1 hh).1, ha, ((anc_index hc _).1 hh).2⟩
      · rw [← hxh]
        exact fun hh => hp.2.2.2 ⟨ha, (anc_index_right hc _).1 hh⟩

end

/-! ## The pool of the slot before, read as votes -/

/-- The vote `i` of the pool of the slot before, read as a vote of the slot `S` with the time it
was accepted. -/
private def poolEntry (n : Nat) (B : List UInt8) (S i : Nat) : Option (AC.Vote n × Time) :=
  if h : (qwordAt B (788681 + 3 * i)).toNat < n then
    some (⟨⟨(qwordAt B (788681 + 3 * i)).toNat, h⟩, S, (qwordAt B (788682 + 3 * i)).toNat⟩,
      ((qwordAt B (788683 + 3 * i)).toNat : Int))
  else none

private theorem poolVotes_eq (n : Nat) (B : List UInt8) (S : Nat) :
    poolVotes n B 0 S = (List.range (qwordAt B 788680).toNat).filterMap (poolEntry n B S) := by
  have e0 : poolAt 0 = 788680 := rfl
  have ev : voteQwords = 3 := rfl
  unfold poolVotes
  rw [e0]
  congr 1
  funext i
  unfold poolEntry
  rw [show 788680 + 1 + voteQwords * i = 788681 + 3 * i by rw [ev],
    show 788681 + 3 * i + 1 = 788682 + 3 * i by omega,
    show 788681 + 3 * i + 2 = 788683 + 3 * i by omega]

section
variable {n : Nat} {B : List UInt8} {S : Nat}

private theorem poolEntry_some {i : Nat} (h : (qwordAt B (788681 + 3 * i)).toNat < n) :
    poolEntry n B S i =
      some (⟨⟨(qwordAt B (788681 + 3 * i)).toNat, h⟩, S, (qwordAt B (788682 + 3 * i)).toNat⟩,
        ((qwordAt B (788683 + 3 * i)).toNat : Int)) := by
  unfold poolEntry; rw [dite_eq_left h]

private theorem poolEntry_none {i : Nat} (h : ¬ (qwordAt B (788681 + 3 * i)).toNat < n) :
    poolEntry n B S i = none := by
  unfold poolEntry; rw [dite_eq_right h]

/-- The votes of the pool. -/
private theorem mem_pool {N : Nat} {x : AC.Vote n} :
    x ∈ ((List.range N).filterMap (poolEntry n B S)).map Prod.fst ↔
      ∃ i, i < N ∧ ∃ h : (qwordAt B (788681 + 3 * i)).toNat < n,
        x = ⟨⟨(qwordAt B (788681 + 3 * i)).toNat, h⟩, S, (qwordAt B (788682 + 3 * i)).toNat⟩ := by
  simp only [List.mem_map, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨p, ⟨i, hi, hp⟩, rfl⟩
    by_cases h : (qwordAt B (788681 + 3 * i)).toNat < n
    · rw [poolEntry_some h] at hp
      exact ⟨i, hi, h, by rw [← Option.some.inj hp]⟩
    · rw [poolEntry_none h] at hp; exact nomatch hp
  · rintro ⟨i, hi, h, rfl⟩
    exact ⟨_, ⟨i, hi, poolEntry_some h⟩, rfl⟩

/-- **What `firstFrom` returns**: the first index from `j` on with the `val` and the `head`. -/
private theorem firstFrom_spec (B : List UInt8) (w hd : BitVec 64) : ∀ fuel j,
    j ≤ firstFrom B w hd fuel j ∧ firstFrom B w hd fuel j ≤ j + fuel ∧
      (∀ l, j ≤ l → l < firstFrom B w hd fuel j →
        ¬ (qwordAt B (788681 + 3 * l) = w ∧ qwordAt B (788682 + 3 * l) = hd)) ∧
      (firstFrom B w hd fuel j < j + fuel →
        qwordAt B (788681 + 3 * firstFrom B w hd fuel j) = w ∧
          qwordAt B (788682 + 3 * firstFrom B w hd fuel j) = hd)
  | 0, j => ⟨Nat.le_refl j, Nat.le_refl j, fun l h1 h2 => absurd h2 (Nat.not_lt.2 h1),
      fun h => absurd h (Nat.lt_irrefl j)⟩
  | fuel + 1, j => by
    by_cases hc : qwordAt B (788681 + 3 * j) = w ∧ qwordAt B (788682 + 3 * j) = hd
    · rw [firstFrom_hit hc]
      exact ⟨Nat.le_refl j, by omega, fun l h1 h2 => absurd h2 (Nat.not_lt.2 h1), fun _ => hc⟩
    · rw [firstFrom_miss hc]
      obtain ⟨h1, h2, h3, h4⟩ := firstFrom_spec B w hd fuel (j + 1)
      refine ⟨by omega, by omega, fun l hl1 hl2 => ?_, fun h => h4 (by omega)⟩
      by_cases e : l = j
      · rw [e]; exact hc
      · exact h3 l (by omega) hl2

/-- The first index does not depend on how far the search goes past a vote with the `val` and the
`head`. -/
private theorem firstFrom_first {w hd : BitVec 64} {i fuel : Nat} (hi : i < fuel)
    (hit : qwordAt B (788681 + 3 * i) = w ∧ qwordAt B (788682 + 3 * i) = hd) :
    firstFrom B w hd fuel 0 = firstFrom B w hd i 0 := by
  obtain ⟨-, a2, a3, a4⟩ := firstFrom_spec B w hd fuel 0
  obtain ⟨-, b2, b3, b4⟩ := firstFrom_spec B w hd i 0
  have ha : firstFrom B w hd fuel 0 ≤ i :=
    Nat.not_lt.1 fun hlt => a3 i (Nat.zero_le i) hlt hit
  have hita := a4 (by omega)
  have hitb : qwordAt B (788681 + 3 * firstFrom B w hd i 0) = w ∧
      qwordAt B (788682 + 3 * firstFrom B w hd i 0) = hd := by
    by_cases e : firstFrom B w hd i 0 < 0 + i
    · exact b4 e
    · rw [show firstFrom B w hd i 0 = i by omega]; exact hit
  rcases Nat.lt_trichotomy (firstFrom B w hd fuel 0) (firstFrom B w hd i 0) with hlt | heq | hgt
  · exact absurd hita (b3 _ (Nat.zero_le _) hlt)
  · exact heq
  · exact absurd hitb (a3 _ (Nat.zero_le _) hgt)

/-- The time the pool gives for a vote: that of its first vote with the `val` and the `head`. -/
private theorem lookup_pool {w hd : BitVec 64} (hw : w.toNat < n) : ∀ fuel j,
    ((List.range' j fuel).filterMap (poolEntry n B S)).lookup
        (⟨⟨w.toNat, hw⟩, S, hd.toNat⟩ : AC.Vote n) =
      if firstFrom B w hd fuel j < j + fuel then
        some ((qwordAt B (788683 + 3 * firstFrom B w hd fuel j)).toNat : Int)
      else none
  | 0, j => (ite_eq_right (Nat.lt_irrefl j)).symm
  | fuel + 1, j => by
    rw [List.range'_succ]
    by_cases hc : qwordAt B (788681 + 3 * j) = w ∧ qwordAt B (788682 + 3 * j) = hd
    · have hj : (qwordAt B (788681 + 3 * j)).toNat < n := by rw [hc.1]; exact hw
      have e : poolEntry n B S j = some (⟨⟨w.toNat, hw⟩, S, hd.toNat⟩,
          ((qwordAt B (788683 + 3 * j)).toNat : Int)) := by
        rw [poolEntry_some hj]
        obtain ⟨rfl, rfl⟩ := hc
        rfl
      rw [List.filterMap_cons_some e, List.lookup_cons_self, firstFrom_hit hc,
        ite_eq_left (by omega)]
    · rw [firstFrom_miss hc]
      have ih := lookup_pool (hd := hd) hw fuel (j + 1)
      rw [show j + 1 + fuel = j + (fuel + 1) by omega] at ih
      rw [← ih]
      by_cases hj : (qwordAt B (788681 + 3 * j)).toNat < n
      · rw [List.filterMap_cons_some (poolEntry_some hj), List.lookup_cons]
        have hne : ((⟨⟨w.toNat, hw⟩, S, hd.toNat⟩ : AC.Vote n) ==
            ⟨⟨(qwordAt B (788681 + 3 * j)).toNat, hj⟩, S, (qwordAt B (788682 + 3 * j)).toNat⟩) =
            false := by
          rw [beq_eq_false_iff_ne]
          intro e
          injection e with e1 e2 e3
          exact hc ⟨(BitVec.eq_of_toNat_eq (Fin.mk.inj e1)).symm, (BitVec.eq_of_toNat_eq e3).symm⟩
        rw [hne]
      · rw [List.filterMap_cons_none (poolEntry_none hj)]

/-- The time a vote of the pool was accepted, as the pool of the abstract value gives it. -/
private theorem voteStamp_pool {i N : Nat} (hi : i < N)
    (h : (qwordAt B (788681 + 3 * i)).toNat < n) :
    voteStampValue ((List.range N).filterMap (poolEntry n B S))
        ⟨⟨(qwordAt B (788681 + 3 * i)).toNat, h⟩, S, (qwordAt B (788682 + 3 * i)).toNat⟩ =
      AC.ETime.of ((poolStamp B i).toNat : Int) := by
  unfold voteStampValue poolStamp
  rw [List.range_eq_range', lookup_pool h N 0, firstFrom_first hi ⟨rfl, rfl⟩]
  have := firstFrom_le B (qwordAt B (788681 + 3 * i)) (qwordAt B (788682 + 3 * i)) i 0
  rw [ite_eq_left (by omega)]
  rfl

/-- Two votes of the pool with the same `val` and the same `head` have the time of the first. -/
private theorem poolStamp_same {i i' : Nat}
    (e1 : qwordAt B (788681 + 3 * i) = qwordAt B (788681 + 3 * i'))
    (e2 : qwordAt B (788682 + 3 * i) = qwordAt B (788682 + 3 * i')) :
    poolStamp B i = poolStamp B i' := by
  have a := firstFrom_first (B := B) (w := qwordAt B (788681 + 3 * i))
    (hd := qwordAt B (788682 + 3 * i)) (fuel := i + i' + 1) (i := i) (by omega) ⟨rfl, rfl⟩
  have b := firstFrom_first (B := B) (w := qwordAt B (788681 + 3 * i))
    (hd := qwordAt B (788682 + 3 * i)) (fuel := i + i' + 1) (i := i') (by omega)
    ⟨e1.symm, e2.symm⟩
  unfold poolStamp
  rw [← e1, ← e2, ← a, ← b]

variable {σ c₁ c₂ ch : BitVec 64}

/-- When a vote of the pool gives a vote to the view, and which. -/
private theorem poolVote_some_iff {i : Nat} {y : ViewVote} :
    poolVote n B σ c₁ c₂ ch i = some y ↔
      ((qwordAt B (788681 + 3 * i)).toNat < n ∧
        (ch &&& 1#64 ≠ 0#64 ∨ (poolStamp B i).toNat < c₁.toNat)) ∧
      y = (qwordAt B (788681 + 3 * i), qwordAt B (788682 + 3 * i),
        decide (PoolSupport B σ c₂ ch (poolStamp B i) (qwordAt B (788682 + 3 * i)))) := by
  unfold poolVote
  by_cases hc : (qwordAt B (788681 + 3 * i)).toNat < n ∧
      (ch &&& 1#64 ≠ 0#64 ∨ (poolStamp B i).toNat < c₁.toNat)
  · rw [ite_eq_left hc]
    exact ⟨fun h => ⟨hc, (Option.some.inj h).symm⟩, fun h => by rw [h.2]⟩
  · rw [ite_eq_right hc]
    exact ⟨fun h => (nomatch h), fun h => absurd h.1 hc⟩

/-- Two votes of the pool with the same `val` and the same `head` give the same to the view. -/
private theorem poolVote_same {i i' : Nat}
    (e1 : qwordAt B (788681 + 3 * i) = qwordAt B (788681 + 3 * i'))
    (e2 : qwordAt B (788682 + 3 * i) = qwordAt B (788682 + 3 * i')) :
    poolVote n B σ c₁ c₂ ch i = poolVote n B σ c₁ c₂ ch i' := by
  unfold poolVote
  rw [poolStamp_same e1 e2, e1, e2]

/-- A vote the list holds, with the same support, changes nothing. -/
private theorem addVote_mem {V : List ViewVote} {x : ViewVote} {i : Nat} (hi : i < V.length)
    (e : voteAt V i = x)
    (hd : ∀ a a', a < V.length → a' < V.length → (voteAt V a).1 = (voteAt V a').1 →
      (voteAt V a).2.1 = (voteAt V a').2.1 → a = a') :
    addVote V x = V := by
  rw [addVote_found hi (fun a ha hm => by
    have := hd a i (by omega) hi (hm.1.trans (by rw [e])) (hm.2.trans (by rw [e]))
    omega) (by rw [e]) (by rw [e]), e, Bool.or_self]
  have : (x.1, x.2.1, x.2.2) = V[i] := by rw [← voteAt_eq hi, e]
  rw [this, List.set_getElem_self]

/-- **The votes of the view after the first `k` votes of the pool**: no two have the same `val`
and the same `head`, and they are what the votes of the pool give. -/
private theorem poolViewTo_inv (n : Nat) (B : List UInt8) (σ c₁ c₂ ch : BitVec 64) : ∀ k,
    (∀ a a', a < (poolViewTo n B σ c₁ c₂ ch k).length →
      a' < (poolViewTo n B σ c₁ c₂ ch k).length →
      (voteAt (poolViewTo n B σ c₁ c₂ ch k) a).1 = (voteAt (poolViewTo n B σ c₁ c₂ ch k) a').1 →
      (voteAt (poolViewTo n B σ c₁ c₂ ch k) a).2.1 =
        (voteAt (poolViewTo n B σ c₁ c₂ ch k) a').2.1 → a = a') ∧
    (∀ a, a < (poolViewTo n B σ c₁ c₂ ch k).length → ∃ i, i < k ∧
      poolVote n B σ c₁ c₂ ch i = some (voteAt (poolViewTo n B σ c₁ c₂ ch k) a)) ∧
    (∀ i x, i < k → poolVote n B σ c₁ c₂ ch i = some x →
      ∃ a, a < (poolViewTo n B σ c₁ c₂ ch k).length ∧ voteAt (poolViewTo n B σ c₁ c₂ ch k) a = x)
  | 0 => ⟨fun a _ ha => absurd ha (Nat.not_lt_zero _), fun a ha => absurd ha (Nat.not_lt_zero _),
      fun i x hi => absurd hi (Nat.not_lt_zero _)⟩
  | k + 1 => by
    obtain ⟨hd, hA, hC⟩ := poolViewTo_inv n B σ c₁ c₂ ch k
    cases hx : poolVote n B σ c₁ c₂ ch k with
    | none =>
      rw [poolViewTo_none hx]
      refine ⟨hd, fun a ha => ?_, fun i x hi hp => ?_⟩
      · obtain ⟨i, hi, hp⟩ := hA a ha
        exact ⟨i, by omega, hp⟩
      · by_cases e : i = k
        · rw [e, hx] at hp; exact nomatch hp
        · exact hC i x (by omega) hp
    | some x =>
      rw [poolViewTo_some hx]
      generalize poolViewTo n B σ c₁ c₂ ch k = V at hd hA hC
      by_cases hex : ∃ a, a < V.length ∧ (voteAt V a).1 = x.1 ∧ (voteAt V a).2.1 = x.2.1
      · obtain ⟨a, ha, e1, e2⟩ := hex
        obtain ⟨i, hi, hp⟩ := hA a ha
        have hsame : voteAt V a = x := by
          obtain ⟨-, ey⟩ := poolVote_some_iff.1 hp
          obtain ⟨-, ex⟩ := poolVote_some_iff.1 hx
          rw [ey, ex] at e1 e2
          have hpp := poolVote_same (n := n) (σ := σ) (c₁ := c₁) (c₂ := c₂) (ch := ch) e1 e2
          rw [hp, hx] at hpp
          exact Option.some.inj hpp
        rw [addVote_mem ha hsame hd]
        refine ⟨hd, fun a' ha' => ?_, fun i' y hi' hp' => ?_⟩
        · obtain ⟨i, hi, hp⟩ := hA a' ha'
          exact ⟨i, by omega, hp⟩
        · by_cases e : i' = k
          · rw [e, hx] at hp'; exact ⟨a, ha, hsame.trans (Option.some.inj hp')⟩
          · exact hC i' y (by omega) hp'
      · rw [addVote_new fun a ha hm => hex ⟨a, ha, hm⟩]
        have hlen : (V ++ [x]).length = V.length + 1 := by rw [List.length_append]; rfl
        refine ⟨fun a a' ha ha' e1 e2 => ?_, fun a ha => ?_, fun i y hi hp => ?_⟩
        · rw [hlen] at ha ha'
          by_cases ea : a = V.length <;> by_cases ea' : a' = V.length
          · omega
          · exfalso
            rw [ea, voteAt_append_self, voteAt_append_left (by omega)] at e1 e2
            exact hex ⟨a', by omega, e1.symm, e2.symm⟩
          · exfalso
            rw [ea', voteAt_append_self, voteAt_append_left (by omega)] at e1 e2
            exact hex ⟨a, by omega, e1, e2⟩
          · rw [voteAt_append_left (by omega), voteAt_append_left (by omega)] at e1 e2
            exact hd a a' (by omega) (by omega) e1 e2
        · rw [hlen] at ha
          by_cases ea : a = V.length
          · rw [ea, voteAt_append_self]; exact ⟨k, Nat.lt_succ_self k, hx⟩
          · rw [voteAt_append_left (by omega)]
            obtain ⟨i, hi, hp⟩ := hA a (by omega)
            exact ⟨i, by omega, hp⟩
        · by_cases e : i = k
          · rw [e, hx] at hp
            exact ⟨V.length, by rw [hlen]; omega,
              by rw [voteAt_append_self]; exact Option.some.inj hp⟩
          · obtain ⟨a, ha, e'⟩ := hC i y (by omega) hp
            exact ⟨a, by rw [hlen]; omega, by rw [voteAt_append_left ha]; exact e'⟩

/-! ## The metadata of the block of a head -/

private theorem find_zip {α β : Type} (F : Nat → α) (G : Nat → β) (p : α → Bool) (i : Nat) :
    ∀ fuel j, j ≤ i → i < j + fuel → p (F i) = true → (∀ l, j ≤ l → l < i → p (F l) = false) →
    (((List.range' j fuel).map F).zip ((List.range' j fuel).map G)).find? (fun x => p x.1) =
      some (F i, G i)
  | 0, j, h1, h2, _, _ => by omega
  | fuel + 1, j, h1, h2, hp, hn => by
    rw [List.range'_succ, List.map_cons, List.map_cons, List.zip_cons_cons]
    by_cases e : j = i
    · rw [e]; simp only [List.find?_cons, hp]
    · have hpj := hn j (Nat.le_refl j) (by omega)
      simp only [List.find?_cons, hpj]
      exact find_zip F G p i fuel (j + 1) (by omega) (by omega) hp
        fun l hl hl' => hn l (by omega) hl'

/-- The metadata `metaOf` finds for the root of the block at index `i`. -/
theorem metaOf_at (hw : ParentsFirst (tree B)) {i : Nat} (hi : i < blockCount B) :
    metaOf (absNodeValue n B) (blockRoot B i) =
      if FrameAt B i then some (blockMetadata n B i) else none := by
  show (if inFrame (absValue n B) (blockRoot B i) = true then
    ((((absValue n B).blocks.zip (absNodeValue n B).metadata).find?
      fun x => x.1.1 == blockRoot B i).map fun x => x.2) else none) = _
  by_cases hf : FrameAt B i
  · rw [ite_eq_left hf, ite_eq_left (inFrame_iff.2 hf)]
    have key := find_zip (fun l => (blockRoot B l, blockParent B l, blockChain n B l))
      (blockMetadata n B) (fun e => e.1 == blockRoot B i) i (blockCount B) 0 (Nat.zero_le i)
      (by omega) (beq_self_eq_true _)
      (fun l _ hl => beq_eq_false_iff_ne.2 fun e => by
        have := blockRoot_inj' hw (by omega) hi e
        omega)
    rw [← List.range_eq_range'] at key
    exact congrArg (Option.map fun x => x.2) key
  · rw [ite_eq_right hf, ite_eq_right fun h => hf (inFrame_iff.1 h)]

/-- The metadata `metaOf` finds for a root, by the index of its block. -/
theorem metaOf_head (hw : ParentsFirst (tree B)) (hc : blockCount B ≤ 16)
    (hd : BitVec 64) :
    metaOf (absNodeValue n B) hd.toNat =
      if indexOf B hd < blockCount B ∧ FrameAt B (indexOf B hd) then
        some (blockMetadata n B (indexOf B hd))
      else none := by
  rcases indexTo_spec B hd (blockCount B) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e : indexOf B hd = 16 := h1
    rw [ite_eq_right fun h => by rw [e] at h; omega]
    show (if inFrame (absValue n B) hd.toNat = true then _ else none) = none
    refine ite_eq_right fun hin => ?_
    unfold inFrame at hin
    rw [tree_absValue] at hin
    obtain ⟨l, hl, hr⟩ := mem_tree_root (anc_mem hin)
    exact h2 l hl (BitVec.eq_of_toNat_eq hr)
  · have e : blockRoot B (indexOf B hd) = hd.toNat := congrArg BitVec.toNat h2
    have h1' : indexOf B hd < blockCount B := h1
    rw [← e, metaOf_at hw h1']
    by_cases hf : FrameAt B (indexOf B hd)
    · rw [ite_eq_left hf, ite_eq_left ⟨h1', hf⟩]
    · rw [ite_eq_right hf, ite_eq_right fun h => hf h.2]

variable {cutoff : AC.ETime}

/-- **The support of the view of a pool**: a vote of the slot before `σ`, accepted at `t`, is
resolved before the cutoff exactly when `.LpoolView` puts it in the support. -/
private theorem resolution_pool (hw : ParentsFirst (tree B)) (hc : blockCount B ≤ 16)
    (h2 : ∀ t : BitVec 64, (ch &&& 2#64 ≠ 0#64 ∨ t.toNat < c₂.toNat) ↔
      AC.ETime.of (t.toNat : Int) < cutoff)
    (hbot : (⊥ : AC.ETime) < cutoff) {E : List (AC.Vote n × Time)} {x : AC.Vote n}
    {t hd : BitVec 64} (hs : x.slot + 1 = σ.toNat) (hh : x.head = hd.toNat)
    (ht : voteStampValue E x = AC.ETime.of (t.toNat : Int)) :
    resolutionValue (absNodeValue n B) E x < cutoff ↔ PoolSupport B σ c₂ ch t hd := by
  unfold resolutionValue
  rw [hh, metaOf_head hw hc hd]
  unfold PoolSupport
  by_cases hf : indexOf B hd < blockCount B ∧ FrameAt B (indexOf B hd)
  · rw [ite_eq_left hf]
    show (if x.slot < (qwordAt B (metaAt (indexOf B hd))).toNat then ⊤
      else max (voteStampValue E x) (stampAt B (metaAt (indexOf B hd) + metaStampAt))) < cutoff ↔ _
    have e1 : metaAt (indexOf B hd) = 786774 + 117 * indexOf B hd := rfl
    have e2 : metaAt (indexOf B hd) + metaStampAt = 786889 + 117 * indexOf B hd := by
      have : metaStampAt = 115 := rfl
      omega
    rw [e2, e1]
    by_cases hsl : x.slot < (qwordAt B (786774 + 117 * indexOf B hd)).toNat
    · rw [ite_eq_left hsl]
      exact ⟨fun h => absurd h not_top_lt, fun h => absurd h.2.2.1 (by omega)⟩
    · rw [ite_eq_right hsl, max_lt_iff, ht, ← h2 t]
      have hst : stampAt B (786889 + 117 * indexOf B hd) < cutoff ↔
          (qwordAt B (786889 + 117 * indexOf B hd) = 0#64 ∨
            (qwordAt B (786889 + 117 * indexOf B hd) = 1#64 ∧ (ch &&& 2#64 ≠ 0#64 ∨
              (qwordAt B (786890 + 117 * indexOf B hd)).toNat < c₂.toNat))) := by
        unfold stampAt
        rw [show 786889 + 117 * indexOf B hd + 1 = 786890 + 117 * indexOf B hd by omega]
        by_cases k0 : qwordAt B (786889 + 117 * indexOf B hd) = 0#64
        · rw [ite_eq_left k0]; exact ⟨fun _ => .inl k0, fun _ => hbot⟩
        · rw [ite_eq_right k0]
          by_cases k1 : qwordAt B (786889 + 117 * indexOf B hd) = 1#64
          · rw [ite_eq_left k1, ← h2]
            exact ⟨fun h => .inr ⟨k1, h⟩, fun h => (h.resolve_left k0).2⟩
          · rw [ite_eq_right k1]
            exact ⟨fun h => absurd h not_top_lt, fun h => absurd (h.resolve_left k0).1 k1⟩
      rw [hst]
      exact ⟨fun ⟨a, b⟩ => ⟨a, hf, by omega, b⟩, fun ⟨a, _, _, b⟩ => ⟨a, b⟩⟩
  · rw [ite_eq_right hf]
    exact ⟨fun h => absurd h not_top_lt, fun h => absurd h.2.1 hf⟩

/-! ## The view `.LpoolView` makes -/

/-- The view of the votes of a slot with two cutoffs, from the pool `entries` of that slot: the
votes accepted before the first, and those of them resolved before the second. With one cutoff for
both it is `voteViewValue`. -/
@[expose] def cutViewValue {n : Nat} (v : AbsNodeValue n) (entries : List (AC.Vote n × Time))
    (cut₁ cut₂ : AC.ETime) : List (AC.Vote n) × List (AC.Vote n) :=
  (((entries.map Prod.fst).filter fun x => decide (voteStampValue entries x < cut₁)),
    ((entries.map Prod.fst).filter fun x => decide (voteStampValue entries x < cut₁)).filter
      fun x => decide (resolutionValue v entries x < cut₂))

/-- **The view of the pool of the slot before, with two cutoffs**: for a concrete state whose
current slot is the slot `σ` of the call, a cutoff `cut₁` that the first time and the choice of the
call stand for and a cutoff that the second time and the choice stand for, the votes `.LpoolView`
leaves in the view table stand for the view of the pool of the slot before with these cutoffs
(`cutViewValue`), which is empty in the slot 0. -/
theorem poolView_cutoffs {cut₁ : AC.ETime} (hw : ParentsFirst (tree B)) (hc : blockCount B ≤ 16)
    (hσ : σ.toNat = currentSlot B)
    (h1 : ∀ t : BitVec 64, (ch &&& 1#64 ≠ 0#64 ∨ t.toNat < c₁.toNat) ↔
      AC.ETime.of (t.toNat : Int) < cut₁)
    (h2 : ∀ t : BitVec 64, (ch &&& 2#64 ≠ 0#64 ∨ t.toNat < c₂.toNat) ↔
      AC.ETime.of (t.toNat : Int) < cutoff)
    (hbot : (⊥ : AC.ETime) < cutoff) :
    ViewOf n B ((currentSlot B : Int) - 1) (poolViewValue n B σ c₁ c₂ ch)
      (cutViewValue (absNodeValue n B)
        (if currentSlot B = 0 then [] else (absNodeValue n B).poolBefore) cut₁ cutoff) := by
  by_cases hs : currentSlot B = 0
  · have hσ0 : σ = 0#64 := BitVec.eq_of_toNat_eq (by rw [hσ, hs]; rfl)
    have hV : poolViewValue n B σ c₁ c₂ ch = [] := by unfold poolViewValue; rw [ite_eq_left hσ0]
    rw [hV, ite_eq_left hs]
    exact ⟨fun i i' hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _),
      .inl rfl,
      fun x => ⟨fun h => (List.not_mem_nil h).elim,
        fun ⟨_, i, hi, _⟩ => absurd hi (Nat.not_lt_zero _)⟩,
      fun x => ⟨fun h => (List.not_mem_nil h).elim,
        fun ⟨_, i, hi, _⟩ => absurd hi (Nat.not_lt_zero _)⟩,
      fun x h => (List.not_mem_nil h).elim⟩
  · have hσ0 : σ ≠ 0#64 := fun e => hs (by rw [← hσ, e]; rfl)
    have hV : poolViewValue n B σ c₁ c₂ ch =
        poolViewTo n B σ c₁ c₂ ch (qwordAt B 788680).toNat := by
      unfold poolViewValue; rw [ite_eq_right hσ0]
    rw [hV, ite_eq_right hs]
    obtain ⟨hd, hA, hC⟩ := poolViewTo_inv n B σ c₁ c₂ ch (qwordAt B 788680).toNat
    generalize poolViewTo n B σ c₁ c₂ ch (qwordAt B 788680).toNat = V at hd hA hC
    have hE : (absNodeValue n B).poolBefore = (List.range (qwordAt B 788680).toNat).filterMap
        (poolEntry n B (currentSlot B - 1)) := poolVotes_eq n B _
    have hS1 : currentSlot B - 1 + 1 = σ.toNat := by omega
    have hSi : ((currentSlot B - 1 : Nat) : Int) = (currentSlot B : Int) - 1 := by omega
    rw [hE, ← hSi]
    generalize currentSlot B - 1 = S at hS1
    generalize (qwordAt B 788680).toNat = N at hA hC
    have hP1 : ∀ x : AC.Vote n, x ∈ (cutViewValue (absNodeValue n B)
        ((List.range N).filterMap (poolEntry n B S)) cut₁ cutoff).1 ↔
        ∃ i, i < N ∧ ∃ h : (qwordAt B (788681 + 3 * i)).toNat < n,
          x = ⟨⟨(qwordAt B (788681 + 3 * i)).toNat, h⟩, S, (qwordAt B (788682 + 3 * i)).toNat⟩ ∧
          (ch &&& 1#64 ≠ 0#64 ∨ (poolStamp B i).toNat < c₁.toNat) := by
      intro x
      show x ∈ List.filter _ (List.map Prod.fst _) ↔ _
      rw [List.mem_filter, decide_eq_true_eq, mem_pool]
      constructor
      · rintro ⟨⟨i, hi, h, rfl⟩, hst⟩
        rw [voteStamp_pool hi h] at hst
        exact ⟨i, hi, h, rfl, (h1 _).2 hst⟩
      · rintro ⟨i, hi, h, rfl, hst⟩
        exact ⟨⟨i, hi, h, rfl⟩, by rw [voteStamp_pool hi h]; exact (h1 _).1 hst⟩
    have hP2 : ∀ x : AC.Vote n, x ∈ (cutViewValue (absNodeValue n B)
        ((List.range N).filterMap (poolEntry n B S)) cut₁ cutoff).2 ↔
        ∃ i, i < N ∧ ∃ h : (qwordAt B (788681 + 3 * i)).toNat < n,
          x = ⟨⟨(qwordAt B (788681 + 3 * i)).toNat, h⟩, S, (qwordAt B (788682 + 3 * i)).toNat⟩ ∧
          (ch &&& 1#64 ≠ 0#64 ∨ (poolStamp B i).toNat < c₁.toNat) ∧
          PoolSupport B σ c₂ ch (poolStamp B i) (qwordAt B (788682 + 3 * i)) := by
      intro x
      show x ∈ List.filter _ (cutViewValue (absNodeValue n B)
        ((List.range N).filterMap (poolEntry n B S)) cut₁ cutoff).1 ↔ _
      rw [List.mem_filter, decide_eq_true_eq, hP1]
      constructor
      · rintro ⟨⟨i, hi, h, rfl, hc1⟩, hres⟩
        exact ⟨i, hi, h, rfl, hc1,
          (resolution_pool hw hc h2 hbot hS1 rfl (voteStamp_pool hi h)).1 hres⟩
      · rintro ⟨i, hi, h, rfl, hc1, hps⟩
        exact ⟨⟨i, hi, h, rfl, hc1⟩,
          (resolution_pool hw hc h2 hbot hS1 rfl (voteStamp_pool hi h)).2 hps⟩
    refine ⟨hd, fun a ha => ?_, .inr (Int.natCast_nonneg S), fun x => ?_, fun x => ?_,
      fun x hx => ?_⟩
    · obtain ⟨i, hi, hp⟩ := hA a ha
      obtain ⟨hcnd, ey⟩ := poolVote_some_iff.1 hp
      rw [ey]; exact hcnd.1
    · rw [hP1]
      constructor
      · rintro ⟨i, hi, h, rfl, hc1⟩
        obtain ⟨a, ha, ea⟩ := hC i _ hi (poolVote_some_iff.2 ⟨⟨h, hc1⟩, rfl⟩)
        exact ⟨rfl, a, ha, by rw [ea], by rw [ea]⟩
      · rintro ⟨hsl, a, ha, hv, hh⟩
        obtain ⟨i, hi, hp⟩ := hA a ha
        obtain ⟨hcnd, ey⟩ := poolVote_some_iff.1 hp
        rw [ey] at hv hh
        refine ⟨i, hi, hcnd.1, ?_, hcnd.2⟩
        obtain ⟨xv, xs, xh⟩ := x
        have e1 : xv = ⟨_, hcnd.1⟩ := Fin.ext hv.symm
        have e2 : xs = S := Int.ofNat.inj hsl
        have e3 : xh = (qwordAt B (788682 + 3 * i)).toNat := hh.symm
        rw [e1, e2, e3]
    · rw [hP2]
      constructor
      · rintro ⟨i, hi, h, rfl, hc1, hps⟩
        obtain ⟨a, ha, ea⟩ := hC i _ hi (poolVote_some_iff.2 ⟨⟨h, hc1⟩, rfl⟩)
        exact ⟨rfl, a, ha, by rw [ea], by rw [ea], by rw [ea]; exact decide_eq_true hps⟩
      · rintro ⟨hsl, a, ha, hv, hh, hfl⟩
        obtain ⟨i, hi, hp⟩ := hA a ha
        obtain ⟨hcnd, ey⟩ := poolVote_some_iff.1 hp
        rw [ey] at hv hh hfl
        refine ⟨i, hi, hcnd.1, ?_, hcnd.2, of_decide_eq_true hfl⟩
        obtain ⟨xv, xs, xh⟩ := x
        have e1 : xv = ⟨_, hcnd.1⟩ := Fin.ext hv.symm
        have e2 : xs = S := Int.ofNat.inj hsl
        have e3 : xh = (qwordAt B (788682 + 3 * i)).toNat := hh.symm
        rw [e1, e2, e3]
    · obtain ⟨i, hi, h, rfl, -, hps⟩ := (hP2 x).1 hx
      have hfr := hps.2.1
      rcases indexTo_spec B (qwordAt B (788682 + 3 * i)) (blockCount B) with ⟨h16, -⟩ | ⟨-, hr⟩
      · have e : indexOf B (qwordAt B (788682 + 3 * i)) = 16 := h16
        have := hfr.1
        omega
      · have e : blockRoot B (indexOf B (qwordAt B (788682 + 3 * i))) =
            (qwordAt B (788682 + 3 * i)).toNat := congrArg BitVec.toNat hr
        show anc (tree B) (rootF B) (qwordAt B (788682 + 3 * i)).toNat = true
        rw [← e]; exact hfr.2

/-- **The view of the pool of the slot before**: for a concrete state whose current slot is the
slot `σ` of the call, and a cutoff that the two times and the choice of the call stand for, the
votes `.LpoolView` leaves in the view table stand for the view of the pool of the slot before
(`voteViewValue`), which is empty in the slot 0. -/
theorem poolView_viewOf (hw : ParentsFirst (tree B)) (hc : blockCount B ≤ 16)
    (hσ : σ.toNat = currentSlot B)
    (h1 : ∀ t : BitVec 64, (ch &&& 1#64 ≠ 0#64 ∨ t.toNat < c₁.toNat) ↔
      AC.ETime.of (t.toNat : Int) < cutoff)
    (h2 : ∀ t : BitVec 64, (ch &&& 2#64 ≠ 0#64 ∨ t.toNat < c₂.toNat) ↔
      AC.ETime.of (t.toNat : Int) < cutoff)
    (hbot : (⊥ : AC.ETime) < cutoff) :
    ViewOf n B ((currentSlot B : Int) - 1) (poolViewValue n B σ c₁ c₂ ch)
      (voteViewValue (absNodeValue n B)
        (if currentSlot B = 0 then [] else (absNodeValue n B).poolBefore) cutoff) :=
  poolView_cutoffs hw hc hσ h1 h2 hbot

/-- **The view of the whole pool of the slot before**: with both times +∞ (the choice 3), the
votes `.LpoolView` leaves stand for the view with no cutoff, the payload of a proposal. -/
theorem poolView_whole (hw : ParentsFirst (tree B)) (hc : blockCount B ≤ 16)
    (hσ : σ.toNat = currentSlot B) :
    ViewOf n B ((currentSlot B : Int) - 1) (poolViewValue n B σ c₁ c₂ 3#64)
      (voteViewValue (absNodeValue n B)
        (if currentSlot B = 0 then [] else (absNodeValue n B).poolBefore) ⊤) :=
  poolView_viewOf hw hc hσ
    (fun t => ⟨fun _ => WithBot.coe_lt_coe.2 (WithTop.coe_lt_top _), fun _ => .inl (by decide)⟩)
    (fun t => ⟨fun _ => WithBot.coe_lt_coe.2 (WithTop.coe_lt_top _), fun _ => .inl (by decide)⟩)
    (WithBot.bot_lt_coe _)

end

/-! ## The walk and the unlocking, by the views -/

section
variable {n : Nat} {B : List UInt8} {j : Int} {V : List ViewVote}
  {P : List (AC.Vote n) × List (AC.Vote n)}

/-- The number of the blocks of the tree of the frame of the abstract value. -/
theorem frame_length : (toFrameExecutable (absValue n B)).tree.length = frameCount B := by
  unfold toFrameExecutable frameCount
  rw [← List.countP_eq_length_filter, tree_absValue, tree, List.countP_reverse, List.countP_map]
  refine List.countP_congr fun a _ => ?_
  rw [decide_eq_true_iff]
  rfl

/-- The viable heads of the abstract value. -/
private theorem mem_viableHeads {w : Nat} :
    w ∈ (toFrameExecutable (absValue n B)).viableHeads ↔
      ∃ i, i < blockCount B ∧ HeadAt B i ∧ blockRoot B i = w := by
  unfold toFrameExecutable
  simp only [List.mem_map, List.mem_filter, tree_absValue]
  constructor
  · rintro ⟨e, ⟨he, hv⟩, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    rw [Bool.and_eq_true] at hv
    exact ⟨i, List.mem_range.1 hi, hv, rfl⟩
  · rintro ⟨i, hi, hh, rfl⟩
    exact ⟨_, ⟨List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩, by rw [Bool.and_eq_true]; exact hh⟩,
      rfl⟩

/-- The parent of the block at index `a` is the block at index `x`, by their quadwords. -/
private theorem parent_iff {a x : Nat} :
    blockParent B a = some (blockRoot B x) ↔
      qwordAt B (103 + 49167 * a) ≠ 0#64 ∧
        qwordAt B (104 + 49167 * a) = qwordAt B (102 + 49167 * x) := by
  have e : blockAt a = 102 + 49167 * a := rfl
  have e1 : blockAt a + 1 = 103 + 49167 * a := by omega
  have e2 : blockAt a + 2 = 104 + 49167 * a := by omega
  unfold blockParent
  rw [e1, e2]
  show (if qwordAt B (103 + 49167 * a) = 0#64 then none
    else some (qwordAt B (104 + 49167 * a)).toNat) = some (qwordAt B (102 + 49167 * x)).toNat ↔ _
  by_cases h0 : qwordAt B (103 + 49167 * a) = 0#64
  · rw [ite_eq_left h0]
    exact ⟨fun h => (nomatch h), fun h => absurd h0 h.1⟩
  · rw [ite_eq_right h0]
    exact ⟨fun h => ⟨h0, BitVec.eq_of_toNat_eq (Option.some.inj h)⟩, fun h => by rw [h.2]⟩

/-- Whether the walk may go to a child, by the indices. -/
private theorem eligible_iff (h : ViewOf n B j V P) (hw : ParentsFirst (tree B))
    (hc : blockCount B ≤ 16) {σ : BitVec 64} {s : Nat} (hσ : σ.toNat = s) {a x : Nat}
    (ha : a < blockCount B) (hx : x < blockCount B)
    (hp : blockParent B a = some (blockRoot B x)) :
    headEligibleValue (absNodeValue n B) P j s (blockRoot B a, blockParent B a) = true ↔
      (¬ (x < blockCount B ∧ HeadAt B x) ∨
        ((a < blockCount B ∧ FrameAt B a) ∧ qwordAt B (786774 + 117 * a) = σ) ∨
        countTo (FirstAt V) V.length < 2 * scoreAt B V a) := by
  unfold headEligibleValue
  rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, h.voters,
    h.scoreAt (v := absNodeValue n B) hc rfl ha, or_assoc]
  refine or_congr ?_ (or_congr ?_ Iff.rfl)
  · show (!((toFrameExecutable (absValue n B)).viableHeads.any
      fun w => blockParent B a == some w)) = true ↔ _
    rw [hp, Bool.not_eq_true', ← Bool.not_eq_true, List.any_eq_true]
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨w, hw', e⟩
      have e' : blockRoot B x = w := Option.some.inj (beq_iff_eq.1 e)
      rw [← e'] at hw'
      obtain ⟨i, hi, hh, er⟩ := mem_viableHeads.1 hw'
      rw [blockRoot_inj' hw hi hx er] at hh
      exact ⟨hx, hh⟩
    · rintro ⟨-, hh⟩
      exact ⟨_, mem_viableHeads.2 ⟨x, hx, hh, rfl⟩, beq_self_eq_true _⟩
  · show ((metaOf (absNodeValue n B) (blockRoot B a)).map (fun f => f.slot) == some s) = true ↔ _
    rw [metaOf_at hw ha, beq_iff_eq]
    by_cases hf : FrameAt B a
    · rw [ite_eq_left hf]
      show some (qwordAt B (786774 + 117 * a)).toNat = some s ↔ _
      exact ⟨fun e => ⟨⟨ha, hf⟩, BitVec.eq_of_toNat_eq ((Option.some.inj e).trans hσ.symm)⟩,
        fun e => by rw [e.2, hσ]⟩
    · rw [ite_eq_right hf]
      exact ⟨fun e => (nomatch e), fun e => absurd e.1.2 hf⟩

/-- **The walk, by the views**: for votes of a view table that stand for the view `P`, a set `c`
of the blocks whose roots `inT` accepts and the slot `σ`, the walk of the abstract values through
those blocks from the root of the block at index `d` ends at the root of the block `walkTo`
names. -/
theorem ViewOf.walk (h : ViewOf n B j V P) (hw : ParentsFirst (tree B)) (hc : blockCount B ≤ 16)
    {c σ : BitVec 64} {inT : Nat → Bool}
    (hcv : BlockSet B c fun a => inT (blockRoot B a) = true) {s : Nat} (hσ : σ.toNat = s)
    (fuel : Nat) {d : Nat} (hd : d < blockCount B) :
    ghostValue
      (fun p => ((absValue n B).tree.filter fun e =>
        inT e.1 && e.2 == some p && headEligibleValue (absNodeValue n B) P j s e).map Prod.fst)
      (headScoreValue (absNodeValue n B) P j) fuel (blockRoot B d) =
      blockRoot B (walkTo B V c σ fuel d) := by
  refine ghostValue_walkTo hw hc
    (fun a ha' => (h.scoreAt (v := absNodeValue n B) hc rfl ha').symm) (fun x hx r => ?_) fuel d hd
  rw [tree_absValue]
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨e, ⟨he, ⟨hvia, hpar⟩, hel⟩, rfl⟩
    rw [tree, List.mem_reverse] at he
    obtain ⟨a, ha', rfl⟩ := List.mem_map.1 he
    have ha'' := List.mem_range.1 ha'
    exact ⟨a, ha'', ⟨(hcv a (by omega)).2 ⟨ha'', hvia⟩, (parent_iff.1 hpar).1,
      (parent_iff.1 hpar).2, (eligible_iff h hw hc hσ ha'' hx hpar).1 hel⟩, rfl⟩
  · rintro ⟨a, ha', hch, rfl⟩
    have hpar : blockParent B a = some (blockRoot B x) := parent_iff.2 ⟨hch.2.1, hch.2.2.1⟩
    refine ⟨(blockRoot B a, blockParent B a), ⟨?_, ⟨((hcv a (by omega)).1 hch.1).2, hpar⟩,
      (eligible_iff h hw hc hσ ha' hx hpar).2 hch.2.2.2⟩, rfl⟩
    rw [tree, List.mem_reverse]
    exact List.mem_map.2 ⟨a, List.mem_range.2 ha', rfl⟩

/-- **The head, by the views**: for votes of a view table that stand for the view `P`, the set `c`
of the viable tree and the slot `σ`, the head of the walk of the abstract values (`headValue`) from
an anchor that is the block at index `d` is the root of the block `.Lhead` returns. -/
theorem ViewOf.head (h : ViewOf n B j V P) (hw : ParentsFirst (tree B)) (hc : blockCount B ≤ 16)
    {c σ : BitVec 64} (hcv : BlockSet B c (ViableAt B)) {s : Nat} (hσ : σ.toNat = s)
    {locks : List AC.Lock} {d : Nat} (hd : d < blockCount B)
    (ha : anchorValue (absValue n B) locks s = blockRoot B d) :
    headValue (absNodeValue n B) locks P j s = blockRoot B (headIndex B V c σ d) := by
  unfold headValue headIndex
  rw [ite_eq_right (by omega : ¬ d = 16)]
  show ghostValue _ _ (toFrameExecutable (absValue n B)).tree.length
    (anchorValue (absValue n B) locks s) = _
  rw [frame_length, ha]
  exact h.walk hw hc (inT := inViableTree (absValue n B))
    (hcv.congr fun a _ => and_congr_right fun _ => inViableTree_iff.symm) hσ _ hd

/-- The viable ancestor of a block is a block of the tree. -/
private theorem firstAncestor_mem (c : Nat → Bool) : ∀ (t : List (Nat × Option Nat)) (b x : Nat),
    firstAncestor c t b = some x → x ∈ t.map Prod.fst
  | [], _, _, h => nomatch h
  | (r, p) :: l, b, x, h => by
    rw [firstAncestor_cons] at h
    by_cases e : b = r
    · rw [ite_eq_left e] at h
      by_cases hc : c r = true
      · rw [ite_eq_left hc] at h
        rw [← Option.some.inj h]; exact List.mem_cons_self
      · rw [ite_eq_right hc] at h
        cases p with
        | none => exact nomatch h
        | some q => exact List.mem_cons_of_mem _ (firstAncestor_mem c l q x h)
    · rw [ite_eq_right e] at h
      exact List.mem_cons_of_mem _ (firstAncestor_mem c l b x h)

/-- A live lock is on a block of the concrete state. -/
theorem liveLocks_block {L : List AC.Lock} {s : Nat} {l : AC.Lock}
    (hl : l ∈ liveLocksValue (absValue n B) L s) :
    ∃ d, d < blockCount B ∧ l.block = blockRoot B d := by
  unfold liveLocksValue at hl
  obtain ⟨l0, -, e⟩ := List.mem_filterMap.1 hl
  by_cases hc : inFrame (absValue n B) l0.block = true ∧ s ≤ l0.expiry
  · rw [ite_eq_left hc] at e
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 e
    unfold viableAncestorValue at hx
    rw [tree_absValue] at hx
    obtain ⟨d, hd, hr⟩ := mem_tree_root (firstAncestor_mem _ _ _ _ hx)
    exact ⟨d, hd, hr.symm⟩
  · rw [ite_eq_right hc] at e; exact nomatch e

end

/-- **The unlocking, by the views**: for votes of a view table that stand for the view `P` of the
slot before `σ`, the locks `.Lunlock` leaves when it moves the locks (the choice `c` is not 0) are
those of the unlocking of the abstract values (`unlockValue`). -/
theorem ViewOf.unlocked {sp : AC.ACParams} {B : List UInt8} {j : Int} {V : List ViewVote}
    {P : List (AC.Vote sp.n) × List (AC.Vote sp.n)} (h : ViewOf sp.n B j V P)
    (hw : ParentsFirst (tree B)) (hc : blockCount B ≤ 16) {c σ : BitVec 64} (hc0 : c ≠ 0#64)
    (hj : j = (σ.toNat : Int) - 1) (L : List AC.Lock) :
    unlockedLocks sp.n sp.committeeSize B V L c σ =
      unlockValue sp (absNodeValue sp.n B) L σ.toNat j P := by
  unfold unlockedLocks unlockValue
  show List.map _ (liveLocksValue (absValue sp.n B) L σ.toNat) =
    List.map _ (liveLocksValue (absValue sp.n B) L σ.toNat)
  refine List.map_congr_left fun l hl => ?_
  obtain ⟨d, hd, hb⟩ := liveLocks_block hl
  have hslot : l.slot < unlockSlot c σ ↔ (l.slot : Int) < j := by
    unfold unlockSlot
    by_cases h0 : σ = 0#64
    · rw [ite_eq_left (.inr h0), hj, h0]
      exact ⟨fun hlt => absurd hlt (Nat.not_lt_zero _), fun hlt => by
        have : ((0#64 : BitVec 64).toNat : Int) = 0 := rfl
        omega⟩
    · have hne : σ.toNat ≠ 0 := fun e => h0 (BitVec.eq_of_toNat_eq e)
      rw [ite_eq_right (fun hor => hor.elim hc0 h0), hj]
      omega
  by_cases hlt : (l.slot : Int) < j
  · rw [ite_eq_left hlt, unlockLock_move (hslot.2 hlt)]
    refine congrArg (fun x => ({ l with block := x } : AC.Lock)) ?_
    show _ = (deepestValue (absValue sp.n B) (((absValue sp.n B).tree.map Prod.fst).filter fun r =>
      inFrame (absValue sp.n B) r && anc (absValue sp.n B).tree r l.block &&
        decide (2 * (opponentsValue (absNodeValue sp.n B) P j r).dedup.length <
          sp.committeeSize))).getD (rootF B)
    rw [tree_absValue, hb]
    exact (unlockRoot_deepest hw hc
      (opp := fun r => (opponentsValue (absNodeValue sp.n B) P j r).dedup.length)
      (fun a ha => (h.opponentsAt (v := absNodeValue sp.n B) hc rfl ha).symm) hd).symm
  · rw [ite_eq_right hlt, unlockLock_keep fun hlt' => hlt (hslot.1 hlt')]

end GoldilocksAsm
