module

public import GoldilocksAsm.Common.Ac.Subroutines.ViewDeclared
public import GoldilocksAsm.Common.Ac.Subroutines.VoteDomainSpec
public import GoldilocksAsm.Common.Ac.Subroutines.AdmitReadBack

/-! # The votes of `.LviewDeclared` and the merged view of the abstract values

`.LviewDeclared` adds the declared head votes of the blocks of the slot to the votes of a view
table, read as quadwords (`declaredViewValue`, `Common/Ac/Subroutines/ViewDeclared.lean`). The
functions on abstract values put the same votes after those of the view of the pool of the slot
before, as the merged view (`mergedViewValue`, `Common/Ac/Vote.lean`). This file proves that, from
votes that stand for the view of the pool, the votes `.LviewDeclared` leaves stand for the merged
view (`declaredView_viewOf`). Nothing here depends on the machine. -/

public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-! ## The votes `addVote` makes, by where they come from -/

/-- The votes `W` are those of `φ`, once for each `val` and `head`: no two votes of `W` have the
same `val` and the same `head`, each has those of a vote of `φ`, is in the support exactly when a
vote of `φ` with them is, and each vote of `φ` has its `val` and its `head` in `W`. -/
private abbrev Keyed (W : List ViewVote) (φ : ViewVote → Prop) : Prop :=
  (∀ a a', a < W.length → a' < W.length → (voteAt W a).1 = (voteAt W a').1 →
      (voteAt W a).2.1 = (voteAt W a').2.1 → a = a') ∧
    (∀ a, a < W.length → ∃ y, φ y ∧ y.1 = (voteAt W a).1 ∧ y.2.1 = (voteAt W a).2.1) ∧
    (∀ a, a < W.length → ((voteAt W a).2.2 = true ↔
      ∃ y, φ y ∧ y.1 = (voteAt W a).1 ∧ y.2.1 = (voteAt W a).2.1 ∧ y.2.2 = true)) ∧
    (∀ y, φ y → ∃ a, a < W.length ∧ (voteAt W a).1 = y.1 ∧ (voteAt W a).2.1 = y.2.1)

private theorem Keyed.congr {W : List ViewVote} {φ ψ : ViewVote → Prop} (h : Keyed W φ)
    (e : ∀ y, φ y ↔ ψ y) : Keyed W ψ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, fun a ha => ?_, fun a ha => ?_, fun y hy => h4 y ((e y).2 hy)⟩
  · obtain ⟨y, hy, k⟩ := h2 a ha
    exact ⟨y, (e y).1 hy, k⟩
  · rw [h3 a ha]
    exact ⟨fun ⟨y, hy, k⟩ => ⟨y, (e y).1 hy, k⟩, fun ⟨y, hy, k⟩ => ⟨y, (e y).2 hy, k⟩⟩

/-- Votes with no two of the same `val` and the same `head` are their own votes. -/
private theorem Keyed.base {V : List ViewVote}
    (hd : ∀ a a', a < V.length → a' < V.length → (voteAt V a).1 = (voteAt V a').1 →
      (voteAt V a).2.1 = (voteAt V a').2.1 → a = a') :
    Keyed V fun y => ∃ i, i < V.length ∧ voteAt V i = y := by
  refine ⟨hd, fun a ha => ⟨_, ⟨a, ha, rfl⟩, rfl, rfl⟩, fun a ha => ⟨fun hf =>
    ⟨_, ⟨a, ha, rfl⟩, rfl, rfl, hf⟩, ?_⟩, ?_⟩
  · rintro ⟨y, ⟨i, hi, e⟩, k1, k2, k3⟩
    rw [← e] at k1 k2 k3
    rw [← hd i a hi ha k1 k2]
    exact k3
  · rintro y ⟨i, hi, e⟩
    exact ⟨i, hi, by rw [e], by rw [e]⟩

/-- **One more vote.** -/
private theorem Keyed.add {W : List ViewVote} {φ : ViewVote → Prop} (h : Keyed W φ)
    (x : ViewVote) : Keyed (addVote W x) fun y => φ y ∨ y = x := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  by_cases hex : ∃ i, i < W.length ∧ (voteAt W i).1 = x.1 ∧ (voteAt W i).2.1 = x.2.1
  · obtain ⟨i, hi, e1, e2⟩ := hex
    have hfirst : ∀ l, l < i → ¬ ((voteAt W l).1 = x.1 ∧ (voteAt W l).2.1 = x.2.1) :=
      fun l hl hm => by
        have := h1 l i (by omega) hi (hm.1.trans e1.symm) (hm.2.trans e2.symm)
        omega
    rw [addVote_found hi hfirst e1 e2]
    generalize hz : (x.1, x.2.1, (voteAt W i).2.2 || x.2.2) = z
    have hz1 : z.1 = x.1 := by rw [← hz]
    have hz2 : z.2.1 = x.2.1 := by rw [← hz]
    have hz3 : z.2.2 = ((voteAt W i).2.2 || x.2.2) := by rw [← hz]
    have hlen : (W.set i z).length = W.length := List.length_set
    have key1 : ∀ a, (voteAt (W.set i z) a).1 = (voteAt W a).1 := fun a => by
      by_cases ea : a = i
      · rw [ea, voteAt_set_self hi, hz1, e1]
      · rw [voteAt_set_ne ea]
    have key2 : ∀ a, (voteAt (W.set i z) a).2.1 = (voteAt W a).2.1 := fun a => by
      by_cases ea : a = i
      · rw [ea, voteAt_set_self hi, hz2, e2]
      · rw [voteAt_set_ne ea]
    refine ⟨fun a a' ha ha' c1 c2 => ?_, fun a ha => ?_, fun a ha => ?_, fun y hy => ?_⟩
    · rw [hlen] at ha ha'
      rw [key1, key1] at c1
      rw [key2, key2] at c2
      exact h1 a a' ha ha' c1 c2
    · rw [hlen] at ha
      simp only [key1, key2]
      obtain ⟨y, hy, k⟩ := h2 a ha
      exact ⟨y, .inl hy, k⟩
    · rw [hlen] at ha
      simp only [key1, key2]
      by_cases ea : a = i
      · rw [ea, voteAt_set_self hi, hz3, Bool.or_eq_true, h3 i hi]
        constructor
        · rintro (⟨y, hy, k⟩ | hx)
          · exact ⟨y, .inl hy, k⟩
          · exact ⟨x, .inr rfl, e1.symm, e2.symm, hx⟩
        · rintro ⟨y, hy | hy, k1, k2, k3⟩
          · exact .inl ⟨y, hy, k1, k2, k3⟩
          · rw [hy] at k3
            exact .inr k3
      · rw [voteAt_set_ne ea, h3 a ha]
        constructor
        · rintro ⟨y, hy, k⟩
          exact ⟨y, .inl hy, k⟩
        · rintro ⟨y, hy | hy, k1, k2, k3⟩
          · exact ⟨y, hy, k1, k2, k3⟩
          · exfalso
            rw [hy] at k1 k2
            exact ea (h1 a i ha hi (k1.symm.trans e1.symm) (k2.symm.trans e2.symm))
    · rw [hlen]
      rcases hy with hy | hy
      · obtain ⟨a, ha, k1, k2⟩ := h4 y hy
        exact ⟨a, ha, (key1 a).trans k1, (key2 a).trans k2⟩
      · exact ⟨i, hi, by rw [key1, hy]; exact e1, by rw [key2, hy]; exact e2⟩
  · have hno : ∀ l, l < W.length → ¬ ((voteAt W l).1 = x.1 ∧ (voteAt W l).2.1 = x.2.1) :=
      fun l hl hm => hex ⟨l, hl, hm⟩
    rw [addVote_new hno]
    have hlen : (W ++ [x]).length = W.length + 1 := by rw [List.length_append]; rfl
    refine ⟨fun a a' ha ha' c1 c2 => ?_, fun a ha => ?_, fun a ha => ?_, fun y hy => ?_⟩
    · rw [hlen] at ha ha'
      by_cases ea : a = W.length <;> by_cases ea' : a' = W.length
      · omega
      · exfalso
        rw [ea, voteAt_append_self, voteAt_append_left (by omega)] at c1 c2
        exact hex ⟨a', by omega, c1.symm, c2.symm⟩
      · exfalso
        rw [ea', voteAt_append_self, voteAt_append_left (by omega)] at c1 c2
        exact hex ⟨a, by omega, c1, c2⟩
      · rw [voteAt_append_left (by omega), voteAt_append_left (by omega)] at c1 c2
        exact h1 a a' (by omega) (by omega) c1 c2
    · rw [hlen] at ha
      by_cases ea : a = W.length
      · rw [ea, voteAt_append_self]
        exact ⟨x, .inr rfl, rfl, rfl⟩
      · rw [voteAt_append_left (by omega)]
        obtain ⟨y, hy, k⟩ := h2 a (by omega)
        exact ⟨y, .inl hy, k⟩
    · rw [hlen] at ha
      by_cases ea : a = W.length
      · rw [ea, voteAt_append_self]
        constructor
        · intro hx
          exact ⟨x, .inr rfl, rfl, rfl, hx⟩
        · rintro ⟨y, hy | hy, k1, k2, k3⟩
          · exfalso
            obtain ⟨l, hl, m1, m2⟩ := h4 y hy
            exact hex ⟨l, hl, m1.trans k1, m2.trans k2⟩
          · rw [hy] at k3
            exact k3
      · rw [voteAt_append_left (by omega), h3 a (by omega)]
        constructor
        · rintro ⟨y, hy, k⟩
          exact ⟨y, .inl hy, k⟩
        · rintro ⟨y, hy | hy, k1, k2, k3⟩
          · exact ⟨y, hy, k1, k2, k3⟩
          · exfalso
            rw [hy] at k1 k2
            exact hex ⟨a, by omega, k1.symm, k2.symm⟩
    · rcases hy with hy | hy
      · obtain ⟨a, ha, k1, k2⟩ := h4 y hy
        exact ⟨a, by rw [hlen]; omega, by rw [voteAt_append_left ha]; exact k1,
          by rw [voteAt_append_left ha]; exact k2⟩
      · exact ⟨W.length, by rw [hlen]; omega, by rw [voteAt_append_self, hy],
          by rw [voteAt_append_self, hy]⟩

section
variable {n : Nat} {B : List UInt8} {σ : BitVec 64}

/-- The votes after the first `j` declared head votes of a block. -/
private theorem keyed_block (n : Nat) (B : List UInt8) (σ : BitVec 64) (a : Nat)
    {W : List ViewVote} {φ : ViewVote → Prop} (h : Keyed W φ) : ∀ j,
    Keyed (declBlockTo n B σ a W j) fun y => φ y ∨ ∃ k, k < j ∧ declVote n B σ a k = some y
  | 0 => h.congr fun y =>
      ⟨.inl, fun h => h.elim id fun ⟨k, hk, _⟩ => absurd hk (Nat.not_lt_zero k)⟩
  | j + 1 => by
    have ih := keyed_block n B σ a h j
    cases hx : declVote n B σ a j with
    | none =>
      rw [declBlockTo_none hx]
      refine ih.congr fun y => ⟨?_, ?_⟩
      · rintro (hy | ⟨k, hk, e⟩)
        · exact .inl hy
        · exact .inr ⟨k, by omega, e⟩
      · rintro (hy | ⟨k, hk, e⟩)
        · exact .inl hy
        · by_cases ek : k = j
          · rw [ek, hx] at e
            exact nomatch e
          · exact .inr ⟨k, by omega, e⟩
    | some x =>
      rw [declBlockTo_some hx]
      refine (ih.add x).congr fun y => ⟨?_, ?_⟩
      · rintro ((hy | ⟨k, hk, e⟩) | hy)
        · exact .inl hy
        · exact .inr ⟨k, by omega, e⟩
        · exact .inr ⟨j, Nat.lt_succ_self j, by rw [hx, hy]⟩
      · rintro (hy | ⟨k, hk, e⟩)
        · exact .inl (.inl hy)
        · by_cases ek : k = j
          · rw [ek, hx] at e
            exact .inr (Option.some.inj e).symm
          · exact .inl (.inr ⟨k, by omega, e⟩)

/-- **The votes after the declared head votes of the first `a` blocks**: those of `V`, and those
the declared head votes of the blocks of the slot give. -/
private theorem keyed_view (n : Nat) (B : List UInt8) (σ : BitVec 64) {V : List ViewVote}
    (hd : ∀ a a', a < V.length → a' < V.length → (voteAt V a).1 = (voteAt V a').1 →
      (voteAt V a).2.1 = (voteAt V a').2.1 → a = a') : ∀ a,
    Keyed (declViewTo n B σ V a) fun y => (∃ i, i < V.length ∧ voteAt V i = y) ∨
      ∃ b, b < a ∧ DeclTaken B σ b ∧
        ∃ k, k < (qwordAt B (786824 + 117 * b)).toNat ∧ declVote n B σ b k = some y
  | 0 => (Keyed.base hd).congr fun y =>
      ⟨.inl, fun h => h.elim id fun ⟨b, hb, _⟩ => absurd hb (Nat.not_lt_zero b)⟩
  | a + 1 => by
    have ih := keyed_view n B σ hd a
    by_cases ht : DeclTaken B σ a
    · rw [declViewTo_take ht]
      refine (keyed_block n B σ a ih _).congr fun y => ⟨?_, ?_⟩
      · rintro ((hy | ⟨b, hb, e⟩) | ⟨k, hk, e⟩)
        · exact .inl hy
        · exact .inr ⟨b, by omega, e⟩
        · exact .inr ⟨a, Nat.lt_succ_self a, ht, k, hk, e⟩
      · rintro (hy | ⟨b, hb, hbt, k, hk, e⟩)
        · exact .inl (.inl hy)
        · by_cases eb : b = a
          · subst eb
            exact .inr ⟨k, hk, e⟩
          · exact .inl (.inr ⟨b, by omega, hbt, k, hk, e⟩)
    · rw [declViewTo_skip ht]
      refine ih.congr fun y => ⟨?_, ?_⟩
      · rintro (hy | ⟨b, hb, e⟩)
        · exact .inl hy
        · exact .inr ⟨b, by omega, e⟩
      · rintro (hy | ⟨b, hb, hbt, e⟩)
        · exact .inl hy
        · by_cases eb : b = a
          · rw [eb] at hbt
            exact absurd hbt ht
          · exact .inr ⟨b, by omega, hbt, e⟩

/-- When a declared head vote gives a vote to the view, and which. -/
private theorem declVote_some_iff {a j : Nat} {y : ViewVote} :
    declVote n B σ a j = some y ↔
      ((qwordAt B (786825 + (117 * a + 4 * j))).toNat < n ∧
        PoolCounted B 788680 (qwordAt B (786825 + (117 * a + 4 * j)))
          (qwordAt B (786827 + (117 * a + 4 * j)))) ∧
      y.1 = qwordAt B (786825 + (117 * a + 4 * j)) ∧
      y.2.1 = qwordAt B (786827 + (117 * a + 4 * j)) ∧
      (y.2.2 = true ↔ DeclSupport B σ a j (qwordAt B (786827 + (117 * a + 4 * j)))) := by
  by_cases hc : (qwordAt B (786825 + (117 * a + 4 * j))).toNat < n ∧
      PoolCounted B 788680 (qwordAt B (786825 + (117 * a + 4 * j)))
        (qwordAt B (786827 + (117 * a + 4 * j)))
  · constructor
    · intro e
      rw [declVote_take rfl rfl hc
        (sup := decide (DeclSupport B σ a j (qwordAt B (786827 + (117 * a + 4 * j)))))
        decide_eq_true_iff] at e
      obtain rfl := Option.some.inj e
      exact ⟨hc, rfl, rfl, decide_eq_true_iff⟩
    · rintro ⟨-, e1, e2, e3⟩
      obtain ⟨y1, y2, y3⟩ := y
      have e1 : y1 = _ := e1
      have e2 : y2 = _ := e2
      subst e1 e2
      exact declVote_take rfl rfl hc e3
  · rw [declVote_skip rfl rfl hc]
    exact ⟨fun e => (nomatch e), fun h => absurd h.1 hc⟩

end

/-! ## From the votes to a view -/

/-- **The view of votes from two sources**: when the votes `V` stand for the view `P₀`, votes that
are those of `V` and of `S`, once for each `val` and `head`, stand for the view `P₀` with the votes
of `S` after it. -/
private theorem viewOf_keyed {n : Nat} {B : List UInt8} {j : Int} {V W : List ViewVote}
    {P₀ : List (AC.Vote n) × List (AC.Vote n)} {S : ViewVote → Prop}
    {D₁ D₂ : List (AC.Vote n)} (hj : W = [] ∨ 0 ≤ j) (hV : ViewOf n B j V P₀)
    (hK : Keyed W fun y => (∃ i, i < V.length ∧ voteAt V i = y) ∨ S y)
    (hSb : ∀ y, S y → y.1.toNat < n)
    (hSf : ∀ y, S y → y.2.2 = true → anc (tree B) (rootF B) y.2.1.toNat = true)
    (hD1 : ∀ x : AC.Vote n, x ∈ D₁ ↔ (x.slot : Int) = j ∧
      ∃ y, S y ∧ y.1.toNat = x.val.val ∧ y.2.1.toNat = x.head)
    (hD2 : ∀ x : AC.Vote n, x ∈ D₂ ↔ (x.slot : Int) = j ∧
      ∃ y, S y ∧ y.1.toNat = x.val.val ∧ y.2.1.toNat = x.head ∧ y.2.2 = true) :
    ViewOf n B j W (P₀.1 ++ D₁, P₀.2 ++ D₂) := by
  obtain ⟨k1, k2, k3, k4⟩ := hK
  refine ⟨k1, fun a ha => ?_, hj, fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy | hy, e1, -⟩ := k2 a ha
    · obtain ⟨i, hi, rfl⟩ := hy
      rw [← e1]
      exact hV.bound i hi
    · rw [← e1]
      exact hSb y hy
  · show x ∈ P₀.1 ++ D₁ ↔ _
    rw [List.mem_append, hD1, hV.votes]
    constructor
    · rintro (⟨hs, i, hi, e1, e2⟩ | ⟨hs, y, hy, e1, e2⟩)
      · obtain ⟨a, ha, c1, c2⟩ := k4 _ (.inl ⟨i, hi, rfl⟩)
        exact ⟨hs, a, ha, by rw [c1]; exact e1, by rw [c2]; exact e2⟩
      · obtain ⟨a, ha, c1, c2⟩ := k4 y (.inr hy)
        exact ⟨hs, a, ha, by rw [c1]; exact e1, by rw [c2]; exact e2⟩
    · rintro ⟨hs, a, ha, e1, e2⟩
      obtain ⟨y, hy | hy, c1, c2⟩ := k2 a ha
      · obtain ⟨i, hi, rfl⟩ := hy
        exact .inl ⟨hs, i, hi, by rw [c1]; exact e1, by rw [c2]; exact e2⟩
      · exact .inr ⟨hs, y, hy, by rw [c1]; exact e1, by rw [c2]; exact e2⟩
  · show x ∈ P₀.2 ++ D₂ ↔ _
    rw [List.mem_append, hD2, hV.support]
    constructor
    · rintro (⟨hs, i, hi, e1, e2, e3⟩ | ⟨hs, y, hy, e1, e2, e3⟩)
      · obtain ⟨a, ha, c1, c2⟩ := k4 _ (.inl ⟨i, hi, rfl⟩)
        exact ⟨hs, a, ha, by rw [c1]; exact e1, by rw [c2]; exact e2,
          (k3 a ha).2 ⟨_, .inl ⟨i, hi, rfl⟩, c1.symm, c2.symm, e3⟩⟩
      · obtain ⟨a, ha, c1, c2⟩ := k4 y (.inr hy)
        exact ⟨hs, a, ha, by rw [c1]; exact e1, by rw [c2]; exact e2,
          (k3 a ha).2 ⟨y, .inr hy, c1.symm, c2.symm, e3⟩⟩
    · rintro ⟨hs, a, ha, e1, e2, e3⟩
      obtain ⟨y, hy | hy, c1, c2, c3⟩ := (k3 a ha).1 e3
      · obtain ⟨i, hi, rfl⟩ := hy
        exact .inl ⟨hs, i, hi, by rw [c1]; exact e1, by rw [c2]; exact e2, c3⟩
      · exact .inr ⟨hs, y, hy, by rw [c1]; exact e1, by rw [c2]; exact e2, c3⟩
  · rcases List.mem_append.1 hx with h | h
    · exact hV.framed x h
    · obtain ⟨-, y, hy, -, e2, e3⟩ := (hD2 x).1 h
      rw [← e2]
      exact hSf y hy e3

/-! ## The declared head votes of the abstract value, by the quadwords -/

section
variable {n : Nat} {B : List UInt8} {σ : BitVec 64}

private theorem declAt_some_iff {q : Nat} {p : AC.Vote n × Bool} :
    declAt n B q = some p ↔ ∃ h : (qwordAt B q).toNat < n,
      p = (⟨⟨(qwordAt B q).toNat, h⟩, (qwordAt B (q + 1)).toNat, (qwordAt B (q + 2)).toNat⟩,
        decide (qwordAt B (q + 3) ≠ 0#64)) := by
  unfold declAt
  by_cases h : (qwordAt B q).toNat < n
  · rw [dite_eq_left h]
    exact ⟨fun e => ⟨h, (Option.some.inj e).symm⟩, fun ⟨_, e⟩ => by rw [e]⟩
  · rw [dite_eq_right h]
    exact ⟨fun e => (nomatch e), fun ⟨h', _⟩ => absurd h' h⟩

/-- The declared head votes of the metadata of the block at index `a`. -/
private theorem mem_declared {a : Nat} {p : AC.Vote n × Bool} :
    p ∈ (blockMetadata n B a).declared ↔ ∃ k, k < (qwordAt B (786824 + 117 * a)).toNat ∧
      declAt n B (786825 + (117 * a + 4 * k)) = some p := by
  have e0 : metaAt a + metaDeclAt = 786824 + 117 * a := by
    have h1 : metaAt a = 786774 + 117 * a := rfl
    have h2 : metaDeclAt = 50 := rfl
    omega
  have ek : ∀ k, metaAt a + metaDeclAt + 1 + declQwords * k = 786825 + (117 * a + 4 * k) :=
    fun k => by
      have h3 : declQwords * k = 4 * k := rfl
      omega
  show p ∈ (List.range (qwordAt B (metaAt a + metaDeclAt)).toNat).filterMap
    (fun k => declAt n B (metaAt a + metaDeclAt + 1 + declQwords * k)) ↔ _
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨k, hk, e⟩
    have e : declAt n B (metaAt a + metaDeclAt + 1 + declQwords * k) = some p := e
    rw [e0] at hk
    rw [ek] at e
    exact ⟨k, List.mem_range.1 hk, e⟩
  · rintro ⟨k, hk, e⟩
    refine ⟨k, List.mem_range.2 (by rw [e0]; exact hk), ?_⟩
    show declAt n B (metaAt a + metaDeclAt + 1 + declQwords * k) = some p
    rw [ek]
    exact e

/-- A declared head vote of a block is of the slot before that of the block. -/
private theorem declared_slot (hI : InvNode n B) {a : Nat} (ha : a < blockCount B)
    {p : AC.Vote n × Bool} (hp : p ∈ (blockMetadata n B a).declared) :
    p.1.slot + 1 = (qwordAt B (786774 + 117 * a)).toNat :=
  hI.declSlots _ (List.mem_map.2 ⟨a, List.mem_range.2 ha, rfl⟩) p hp

/-- **The declared head votes the merged view goes over**, by the quadwords: those of the blocks of
the slot `s` of the tree of the frame. -/
private theorem mem_decl_at (hI : InvNode n B) {s : Nat} {p : AC.Vote n × Bool} :
    p ∈ ((slotRoots (absNodeValue n B) s).flatMap fun r =>
        ((metaOf (absNodeValue n B) r).map fun f => f.declared).getD []) ↔
      ∃ a k, (a < blockCount B ∧ FrameAt B a) ∧ (qwordAt B (786774 + 117 * a)).toNat = s ∧
        k < (qwordAt B (786824 + 117 * a)).toNat ∧ p.1.slot + 1 = s ∧
        p.1.val.val = (qwordAt B (786825 + (117 * a + 4 * k))).toNat ∧
        p.1.head = (qwordAt B (786827 + (117 * a + 4 * k))).toNat ∧
        (p.2 = true ↔ qwordAt B (786828 + (117 * a + 4 * k)) ≠ 0#64) := by
  have hw := hI.sigma.parentsFirst
  have e2 : ∀ a k, 786825 + (117 * a + 4 * k) + 2 = 786827 + (117 * a + 4 * k) :=
    fun a k => by omega
  have e3 : ∀ a k, 786825 + (117 * a + 4 * k) + 3 = 786828 + (117 * a + 4 * k) :=
    fun a k => by omega
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨r, hr, hp⟩
    obtain ⟨a, ha, hf, hs, rfl⟩ := (slotRoots_at hw).1 hr
    have hp : p ∈ ((metaOf (absNodeValue n B) (blockRoot B a)).map fun f => f.declared).getD
        [] := hp
    rw [metaOf_at hw ha, ite_eq_left hf] at hp
    have hp : p ∈ (blockMetadata n B a).declared := hp
    have hsl := declared_slot hI ha hp
    obtain ⟨k, hk, e⟩ := mem_declared.1 hp
    obtain ⟨h, rfl⟩ := declAt_some_iff.1 e
    refine ⟨a, k, ⟨ha, hf⟩, hs, hk, hsl.trans hs, rfl, ?_, ?_⟩
    · show (qwordAt B (786825 + (117 * a + 4 * k) + 2)).toNat = _
      rw [e2]
    · show decide (qwordAt B (786825 + (117 * a + 4 * k) + 3) ≠ 0#64) = true ↔ _
      rw [e3, decide_eq_true_iff]
  · rintro ⟨a, k, ⟨ha, hf⟩, hs, hk, hps, hpv, hph, hpf⟩
    have hlt : (qwordAt B (786825 + (117 * a + 4 * k))).toNat < n := by
      rw [← hpv]
      exact p.1.val.isLt
    have hp' := mem_declared.2 ⟨k, hk, declAt_some_iff.2 ⟨hlt, rfl⟩⟩
    have hsl : (qwordAt B (786825 + (117 * a + 4 * k) + 1)).toNat + 1 =
        (qwordAt B (786774 + 117 * a)).toNat := declared_slot hI ha hp'
    have hpe : p = (⟨⟨_, hlt⟩, (qwordAt B (786825 + (117 * a + 4 * k) + 1)).toNat,
        (qwordAt B (786825 + (117 * a + 4 * k) + 2)).toNat⟩,
        decide (qwordAt B (786825 + (117 * a + 4 * k) + 3) ≠ 0#64)) := by
      obtain ⟨⟨⟨pv, hpv'⟩, ps, ph⟩, pf⟩ := p
      have h1 : pv = (qwordAt B (786825 + (117 * a + 4 * k))).toNat := hpv
      have h2 : ps = (qwordAt B (786825 + (117 * a + 4 * k) + 1)).toNat := by
        have a1 : ps + 1 = s := hps
        omega
      have h3 : ph = (qwordAt B (786825 + (117 * a + 4 * k) + 2)).toNat := by
        rw [e2]
        exact hph
      have hpf' : pf = true ↔ qwordAt B (786828 + (117 * a + 4 * k)) ≠ 0#64 := hpf
      have h4 : pf = decide (qwordAt B (786825 + (117 * a + 4 * k) + 3) ≠ 0#64) := by
        rw [e3]
        by_cases hq : qwordAt B (786828 + (117 * a + 4 * k)) ≠ 0#64
        · rw [hpf'.2 hq, decide_eq_true hq]
        · rw [decide_eq_false hq]
          exact Bool.eq_false_iff.2 fun hp => hq (hpf'.1 hp)
      subst h1 h2 h3 h4
      rfl
    refine ⟨blockRoot B a, (slotRoots_at hw).2 ⟨a, ha, hf, hs, rfl⟩, ?_⟩
    show p ∈ ((metaOf (absNodeValue n B) (blockRoot B a)).map fun f => f.declared).getD []
    rw [metaOf_at hw ha, ite_eq_left hf, hpe]
    exact hp'

/-- A validator is an equivocator of a list of votes exactly when the list has two votes of it. -/
private theorem equivocator_two (L : List (AC.Vote n)) (x : AC.Vote n) :
    x.val ∈ equivocatorsValue L ↔
      2 ≤ (L.filter fun y => decide (y.val = x.val)).dedup.length := by
  rw [mem_equivocatorsValue]
  constructor
  · rintro ⟨y, hy, ⟨y', hy', hne, he⟩, hv⟩
    exact two_le_dedup (List.mem_filter.2 ⟨hy', decide_eq_true (he.trans hv)⟩)
      (List.mem_filter.2 ⟨hy, decide_eq_true hv⟩) hne
  · intro h
    obtain ⟨a, b, ha, hb, hab⟩ := two_of_dedup h
    obtain ⟨ha1, ha2⟩ := List.mem_filter.1 ha
    obtain ⟨hb1, hb2⟩ := List.mem_filter.1 hb
    exact ⟨a, ha1, ⟨b, hb1, fun e => hab e.symm,
      (of_decide_eq_true hb2).trans (of_decide_eq_true ha2).symm⟩, of_decide_eq_true ha2⟩

/-- **Whether a declared head vote is counted**: for a vote of the slot before the current one,
`countedValue` with the pool of that slot is the test of `.LpoolCounted` on that pool. -/
private theorem counted_at (hI : InvNode n B) {x : AC.Vote n} {v hd : BitVec 64}
    (hs : x.slot = currentSlot B - 1) (hxv : x.val.val = v.toNat) (hxh : x.head = hd.toNat) :
    countedValue (absNodeValue n B).poolBefore x = true ↔ PoolCounted B 788680 v hd := by
  have key := poolCounted_iff (B := B) (k := 0) (hI.pools 0 (by decide)).2 x hxv hxh
  have hpc : PoolCounted B (poolAt 0) v hd ↔ PoolCounted B 788680 v hd := Iff.rfl
  rw [← hpc, key, hs]
  show countedValue (poolVotes n B 0 (currentSlot B - 1)) x = true ↔ _
  unfold countedValue
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, equivocator_two]

/-- **The head of a vote of the support**: its block is in the tree of the frame and of a slot
before `s`, by the index of the block. -/
private theorem support_at (hw : ParentsFirst (tree B)) (hc : blockCount B ≤ 16) {s : Nat}
    (hσ : σ.toNat = s) (hd : BitVec 64) :
    ((metaOf (absNodeValue n B) hd.toNat).any fun f => decide (f.slot + 1 ≤ s)) = true ↔
      (indexOf B hd < blockCount B ∧ FrameAt B (indexOf B hd)) ∧
        (qwordAt B (786774 + 117 * indexOf B hd)).toNat < σ.toNat := by
  rw [metaOf_head hw hc hd, hσ]
  by_cases hf : indexOf B hd < blockCount B ∧ FrameAt B (indexOf B hd)
  · rw [ite_eq_left hf]
    show decide ((qwordAt B (metaAt (indexOf B hd))).toNat + 1 ≤ s) = true ↔ _
    rw [decide_eq_true_eq]
    have e1 : metaAt (indexOf B hd) = 786774 + 117 * indexOf B hd := rfl
    rw [e1]
    exact ⟨fun h => ⟨hf, by omega⟩, fun h => by have := h.2; omega⟩
  · rw [ite_eq_right hf]
    show false = true ↔ _
    exact ⟨fun h => Bool.noConfusion h, fun h => absurd h.1 hf⟩

end

/-! ## The view `.LviewDeclared` makes -/

/-- **The merged view**: for a concrete state whose current slot is the slot `σ` of the call, when
the votes `V` of the view table stand for the view of the pool of the slot before at the vote
freeze (`poolView_viewOf`), the votes `.LviewDeclared` leaves stand for the merged view
(`mergedViewValue`). -/
theorem declaredView_viewOf (sp : AC.ACParams) {B : List UInt8} {σ : BitVec 64}
    {V : List ViewVote} (hI : InvNode sp.n B) (hσ : σ.toNat = currentSlot B)
    (hV : ViewOf sp.n B ((currentSlot B : Int) - 1) V
      (voteViewValue (absNodeValue sp.n B)
        (if currentSlot B = 0 then [] else (absNodeValue sp.n B).poolBefore)
        (freezeValue sp (currentSlot B)))) :
    ViewOf sp.n B ((currentSlot B : Int) - 1) (declaredViewValue sp.n B σ V)
      (mergedViewValue sp (absNodeValue sp.n B) (currentSlot B)) := by
  have hw := hI.sigma.parentsFirst
  have hc : blockCount B ≤ 16 := hI.sigma.blockCount_le
  show ViewOf _ _ _ _ (_ ++ _, _ ++ _)
  by_cases hs : currentSlot B = 0
  · -- In the slot 0 there is no pool of the slot before, and nothing is counted.
    have hσ0 : σ = 0#64 := BitVec.eq_of_toNat_eq (by rw [hσ, hs]; rfl)
    have hW : declaredViewValue sp.n B σ V = V := by
      unfold declaredViewValue
      rw [ite_eq_left hσ0]
    have hc0 : ∀ x : AC.Vote sp.n, countedValue ([] : List (AC.Vote sp.n × Time)) x = false :=
      fun x => by simp [countedValue, equivocatorsValue]
    rw [hW]
    rw [ite_eq_left hs] at hV ⊢
    refine viewOf_keyed (S := fun _ => False) hV.slot hV
      ((Keyed.base hV.distinct).congr fun y => ⟨.inl, fun h => h.elim id False.elim⟩)
      (fun y hy => hy.elim) (fun y hy => hy.elim)
      (fun x => ⟨fun hx => ?_, fun ⟨_, y, hy, _⟩ => hy.elim⟩)
      (fun x => ⟨fun hx => ?_, fun ⟨_, y, hy, _⟩ => hy.elim⟩)
    · obtain ⟨p, hp, -⟩ := List.mem_map.1 hx
      have hp2 := (List.mem_filter.1 hp).2
      rw [hc0] at hp2
      exact Bool.noConfusion hp2
    · obtain ⟨p, hp, -⟩ := List.mem_map.1 hx
      have hp2 := (List.mem_filter.1 hp).2
      rw [Bool.and_eq_true, Bool.and_eq_true, hc0] at hp2
      exact Bool.noConfusion hp2.1.2
  · have hσ0 : σ ≠ 0#64 := fun e => hs (by rw [← hσ, e]; rfl)
    have hW : declaredViewValue sp.n B σ V = declViewTo sp.n B σ V (blockCount B) := by
      unfold declaredViewValue
      rw [ite_eq_right hσ0]
    rw [hW]
    rw [ite_eq_right hs] at hV ⊢
    refine viewOf_keyed (.inr (by omega)) hV (keyed_view sp.n B σ hV.distinct (blockCount B))
      (fun y hy => ?_) (fun y hy hfl => ?_) (fun x => ?_) (fun x => ?_)
    · obtain ⟨b, -, -, k, -, e⟩ := hy
      obtain ⟨⟨hlt, -⟩, e1, -⟩ := declVote_some_iff.1 e
      rw [e1]
      exact hlt
    · obtain ⟨b, -, -, k, -, e⟩ := hy
      obtain ⟨-, -, e2, e3⟩ := declVote_some_iff.1 e
      have hfr := (e3.1 hfl).2.1
      rw [e2]
      rcases indexTo_spec B (qwordAt B (786827 + (117 * b + 4 * k))) (blockCount B) with
        ⟨h16, -⟩ | ⟨-, hr⟩
      · have e16 : indexOf B (qwordAt B (786827 + (117 * b + 4 * k))) = 16 := h16
        have := hfr.1
        omega
      · have er : blockRoot B (indexOf B (qwordAt B (786827 + (117 * b + 4 * k)))) =
            (qwordAt B (786827 + (117 * b + 4 * k))).toNat := congrArg BitVec.toNat hr
        rw [← er]
        exact hfr.2
    · rw [List.mem_map]
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨hp1, hp2⟩ := List.mem_filter.1 hp
        obtain ⟨a, k, haf, hsl, hk, hps, hpv, hph, hpf⟩ := (mem_decl_at hI).1 hp1
        have hpc := (counted_at hI (by omega) hpv hph).1 hp2
        have hlt : (qwordAt B (786825 + (117 * a + 4 * k))).toNat < sp.n := by
          rw [← hpv]
          exact p.1.val.isLt
        have ht : DeclTaken B σ a := And.intro haf (BitVec.eq_of_toNat_eq (hsl.trans hσ.symm))
        exact ⟨by omega, (qwordAt B (786825 + (117 * a + 4 * k)),
          qwordAt B (786827 + (117 * a + 4 * k)),
          decide (DeclSupport B σ a k (qwordAt B (786827 + (117 * a + 4 * k))))),
          ⟨a, haf.1, ht, k, hk,
            declVote_some_iff.2 ⟨⟨hlt, hpc⟩, rfl, rfl, decide_eq_true_iff⟩⟩,
          hpv.symm, hph.symm⟩
      · rintro ⟨hs', y, ⟨a, ha, ht, k, hk, e⟩, hv, hh⟩
        obtain ⟨⟨hlt, hpc⟩, e1, e2, e3⟩ := declVote_some_iff.1 e
        rw [e1] at hv
        rw [e2] at hh
        have hmem := (mem_decl_at hI
          (p := (x, decide (qwordAt B (786828 + (117 * a + 4 * k)) ≠ 0#64)))).2
          ⟨a, k, ht.1, (congrArg BitVec.toNat ht.2).trans hσ, hk,
            (show x.slot + 1 = currentSlot B by omega), hv.symm, hh.symm,
            decide_eq_true_iff⟩
        exact ⟨_, List.mem_filter.2 ⟨hmem,
          (counted_at hI (by omega) hv.symm hh.symm).2 hpc⟩, rfl⟩
    · rw [List.mem_map]
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨hp1, hp2⟩ := List.mem_filter.1 hp
        rw [Bool.and_eq_true, Bool.and_eq_true] at hp2
        obtain ⟨⟨hfl, hcnt⟩, hany⟩ := hp2
        obtain ⟨a, k, haf, hsl, hk, hps, hpv, hph, hpf⟩ := (mem_decl_at hI).1 hp1
        have hpc := (counted_at hI (by omega) hpv hph).1 hcnt
        have hlt : (qwordAt B (786825 + (117 * a + 4 * k))).toNat < sp.n := by
          rw [← hpv]
          exact p.1.val.isLt
        have ht : DeclTaken B σ a := And.intro haf (BitVec.eq_of_toNat_eq (hsl.trans hσ.symm))
        rw [hph] at hany
        have hsup : DeclSupport B σ a k (qwordAt B (786827 + (117 * a + 4 * k))) :=
          And.intro (hpf.1 hfl) ((support_at hw hc hσ _).1 hany)
        exact ⟨by omega, (qwordAt B (786825 + (117 * a + 4 * k)),
          qwordAt B (786827 + (117 * a + 4 * k)),
          decide (DeclSupport B σ a k (qwordAt B (786827 + (117 * a + 4 * k))))),
          ⟨a, haf.1, ht, k, hk,
            declVote_some_iff.2 ⟨⟨hlt, hpc⟩, rfl, rfl, decide_eq_true_iff⟩⟩,
          hpv.symm, hph.symm, decide_eq_true hsup⟩
      · rintro ⟨hs', y, ⟨a, ha, ht, k, hk, e⟩, hv, hh, hfl⟩
        obtain ⟨⟨hlt, hpc⟩, e1, e2, e3⟩ := declVote_some_iff.1 e
        rw [e1] at hv
        rw [e2] at hh
        have hsup := e3.1 hfl
        have hmem := (mem_decl_at hI
          (p := (x, decide (qwordAt B (786828 + (117 * a + 4 * k)) ≠ 0#64)))).2
          ⟨a, k, ht.1, (congrArg BitVec.toNat ht.2).trans hσ, hk,
            (show x.slot + 1 = currentSlot B by omega), hv.symm, hh.symm,
            decide_eq_true_iff⟩
        refine ⟨_, List.mem_filter.2 ⟨hmem, ?_⟩, rfl⟩
        rw [Bool.and_eq_true, Bool.and_eq_true]
        refine ⟨⟨decide_eq_true hsup.1, (counted_at hI (by omega) hv.symm hh.symm).2 hpc⟩, ?_⟩
        show ((metaOf (absNodeValue sp.n B) x.head).any
          fun f => decide (f.slot + 1 ≤ currentSlot B)) = true
        rw [← hh]
        exact (support_at hw hc hσ _).2 hsup.2

end GoldilocksAsm
