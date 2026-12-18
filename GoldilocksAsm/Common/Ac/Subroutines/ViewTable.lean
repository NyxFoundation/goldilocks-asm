module

public import GoldilocksAsm.Common.Ac.Subroutines.Table

/-! # What a view table holds

The subroutines that count votes read them in a view table (`Common/Layout.lean`), right after a
block table. This file says which votes a view table holds (`ViewTable`), what the flags of its
votes are before and after `.LviewSeal` (`Unsealed`, `Sealed`), the list of votes after `.LviewAdd`
(`addVote`), the properties of a vote the subroutines count (`FirstAt`, `MultiAt`, `SupportsAt`,
`OpposesAt`), and the votes `.LpoolView` takes from the pool of the slot before
(`poolViewValue`). The votes are read as quadwords here; how they relate to the views of the
abstract values is in `Common/Ac/Subroutines/ViewSpec.lean`. Nothing here depends on the machine. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-! ## The votes -/

/-- A vote of a view table: its `val`, its `head`, and whether it is in the support. -/
abbrev ViewVote : Type := BitVec 64 × BitVec 64 × Bool

/-- The vote `i` of a list of votes. -/
def voteAt (V : List ViewVote) (i : Nat) : ViewVote := V.getD i (0#64, 0#64, false)

theorem voteAt_eq {V : List ViewVote} {i : Nat} (h : i < V.length) : voteAt V i = V[i] := by
  unfold voteAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem voteAt_append_left {V W : List ViewVote} {i : Nat} (h : i < V.length) :
    voteAt (V ++ W) i = voteAt V i := by
  rw [voteAt_eq (by rw [List.length_append]; omega), voteAt_eq h, List.getElem_append_left h]

theorem voteAt_append_self (V : List ViewVote) (x : ViewVote) : voteAt (V ++ [x]) V.length = x := by
  rw [voteAt_eq (by rw [List.length_append]; exact Nat.lt_succ_self _),
    List.getElem_append_right (Nat.le_refl _)]
  simp

theorem voteAt_set_self {V : List ViewVote} {i : Nat} (h : i < V.length) (x : ViewVote) :
    voteAt (V.set i x) i = x := by
  rw [voteAt_eq (by rw [List.length_set]; exact h), List.getElem_set_self]

theorem voteAt_set_ne {V : List ViewVote} {i j : Nat} (h : j ≠ i) (x : ViewVote) :
    voteAt (V.set i x) j = voteAt V j := by
  unfold voteAt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

/-- The vote `i` is the first of its validator: no vote before it has its `val`. -/
def FirstAt (V : List ViewVote) (i : Nat) : Prop := ∀ j, j < i → (voteAt V j).1 ≠ (voteAt V i).1

/-- Another vote of the list has the `val` of the vote `i`. -/
def MultiAt (V : List ViewVote) (i : Nat) : Prop :=
  ∃ j, j < V.length ∧ (j ≠ i ∧ (voteAt V j).1 = (voteAt V i).1)

instance (V : List ViewVote) (i : Nat) : Decidable (FirstAt V i) := by
  unfold FirstAt; infer_instance

instance (V : List ViewVote) (i : Nat) : Decidable (MultiAt V i) := by
  unfold MultiAt; infer_instance

instance (B : List UInt8) (a i : Nat) : Decidable (AncOf B a i) := by
  unfold AncOf; infer_instance

/-- The vote `i` counts as a supporter of the block at index `d`: it is in the support, no other
vote has its `val`, and the block is the block of its head or an ancestor of it. -/
def SupportsAt (B : List UInt8) (V : List ViewVote) (d i : Nat) : Prop :=
  (voteAt V i).2.2 = true ∧ ¬ MultiAt V i ∧
    (d < blockCount B ∧ (indexOf B (voteAt V i).2.1 < blockCount B ∧
      AncOf B d (indexOf B (voteAt V i).2.1)))

/-- The vote `i` counts as an opponent of the block at index `d`: it is in the support, no other
vote has its `val`, and neither the block of its head nor the block is an ancestor of the other. -/
def OpposesAt (B : List UInt8) (V : List ViewVote) (d i : Nat) : Prop :=
  (voteAt V i).2.2 = true ∧ ¬ MultiAt V i ∧
    ¬ (indexOf B (voteAt V i).2.1 < blockCount B ∧ (d < blockCount B ∧
      AncOf B (indexOf B (voteAt V i).2.1) d)) ∧
    ¬ (d < blockCount B ∧ (indexOf B (voteAt V i).2.1 < blockCount B ∧
      AncOf B d (indexOf B (voteAt V i).2.1)))

instance (B : List UInt8) (V : List ViewVote) (d i : Nat) : Decidable (SupportsAt B V d i) := by
  unfold SupportsAt; infer_instance

instance (B : List UInt8) (V : List ViewVote) (d i : Nat) : Decidable (OpposesAt B V d i) := by
  unfold OpposesAt; infer_instance

/-! ## Counting -/

/-- The number of the indices below `k` with the property `φ`. -/
def countTo (φ : Nat → Prop) [DecidablePred φ] : Nat → Nat
  | 0 => 0
  | k + 1 => countTo φ k + if φ k then 1 else 0

theorem countTo_pos {φ : Nat → Prop} [DecidablePred φ] {k : Nat} (h : φ k) :
    countTo φ (k + 1) = countTo φ k + 1 := by
  show countTo φ k + (if φ k then 1 else 0) = _
  rw [ite_eq_left h]

theorem countTo_neg {φ : Nat → Prop} [DecidablePred φ] {k : Nat} (h : ¬ φ k) :
    countTo φ (k + 1) = countTo φ k := by
  show countTo φ k + (if φ k then 1 else 0) = _
  rw [ite_eq_right h]; rfl

theorem countTo_le (φ : Nat → Prop) [DecidablePred φ] : ∀ k, countTo φ k ≤ k
  | 0 => Nat.le_refl 0
  | k + 1 => by
    have := countTo_le φ k
    by_cases h : φ k
    · rw [countTo_pos h]; omega
    · rw [countTo_neg h]; omega

/-! ## The flags -/

/-- The flags of a vote: the bit 0 for the support, the bit 1 for a validator with another vote, the
bit 2 for the first vote of its validator. -/
def flagsOf (support multi first : Bool) : BitVec 64 :=
  (if support then 1#64 else 0#64) ||| (if multi then 2#64 else 0#64) |||
    (if first then 4#64 else 0#64)

theorem flagsOf_first (a b c : Bool) : flagsOf a b c &&& 4#64 = 0#64 ↔ c = false := by
  cases a <;> cases b <;> cases c <;> decide

theorem flagsOf_multi (a b c : Bool) : flagsOf a b c &&& 2#64 = 0#64 ↔ b = false := by
  cases a <;> cases b <;> cases c <;> decide

theorem flagsOf_single (a b c : Bool) :
    flagsOf a b c &&& 3#64 = 1#64 ↔ a = true ∧ b = false := by
  cases a <;> cases b <;> cases c <;> decide

theorem flagsOf_or (a a' : Bool) :
    flagsOf a false false ||| flagsOf a' false false = flagsOf (a || a') false false := by
  cases a <;> cases a' <;> decide

theorem flagsOf_seal (a b c : Bool) :
    flagsOf a false false ||| flagsOf false b c = flagsOf a b c := by
  cases a <;> cases b <;> cases c <;> decide

/-! ## The table -/

/-- The view table after the block table at the start of `T` holds the votes of the list, in this
order, each with the index of the block of its head; the flags are apart. -/
structure ViewTable (B T : List UInt8) (V : List ViewVote) : Prop where
  length : 8880 ≤ T.length
  fits : V.length ≤ 272
  count : qwordAt T 21 = BitVec.ofNat 64 V.length
  val : ∀ i, i < V.length → qwordAt T (22 + 4 * i) = (voteAt V i).1
  head : ∀ i, i < V.length → qwordAt T (23 + 4 * i) = (voteAt V i).2.1
  block : ∀ i, i < V.length →
    qwordAt T (24 + 4 * i) = BitVec.ofNat 64 (indexOf B (voteAt V i).2.1)

-- The capacity of a view table, and the quadwords of its count and of its first vote.
example : viewCapacity = 272 ∧ viewAt = 21 ∧ 8 * lockTableAt = 8880 := ⟨rfl, rfl, rfl⟩

/-- The flags of a view table that is being filled: the support alone. -/
def Unsealed (T : List UInt8) (V : List ViewVote) : Prop :=
  ∀ i, i < V.length → qwordAt T (25 + 4 * i) = flagsOf (voteAt V i).2.2 false false

/-- The flags of a view table that has all its votes (`.LviewSeal`). -/
def Sealed (T : List UInt8) (V : List ViewVote) : Prop :=
  ∀ i, i < V.length → ∃ a c, qwordAt T (25 + 4 * i) = flagsOf (voteAt V i).2.2 a c ∧
    (a = true ↔ MultiAt V i) ∧ (c = true ↔ FirstAt V i)

/-- The flags of a view table depend on its own quadwords alone. -/
theorem Sealed.same {T T' : List UInt8} {V : List ViewVote} (h : Sealed T V)
    (hV : V.length ≤ 272) (e : ∀ j, j < 1110 → qwordAt T' j = qwordAt T j) : Sealed T' V :=
  fun i hi => by rw [e _ (by omega)]; exact h i hi

/-- The table depends on its own quadwords alone. -/
theorem ViewTable.of_same {B T T' : List UInt8} {V : List ViewVote} (h : ViewTable B T V)
    (hl : T'.length = T.length) (e : ∀ j, 21 ≤ j → j < 1110 → qwordAt T' j = qwordAt T j) :
    ViewTable B T' V :=
  ⟨by rw [hl]; exact h.length, h.fits, by rw [e 21 (by omega) (by omega)]; exact h.count,
    fun i hi => by have := h.fits; rw [e _ (by omega) (by omega)]; exact h.val i hi,
    fun i hi => by have := h.fits; rw [e _ (by omega) (by omega)]; exact h.head i hi,
    fun i hi => by have := h.fits; rw [e _ (by omega) (by omega)]; exact h.block i hi⟩

/-! ## A vote more -/

/-- The votes after `.LviewAdd`: a vote the list holds stays once, in the support when either says
so; a new vote goes after the others. -/
def addVote : List ViewVote → ViewVote → List ViewVote
  | [], x => [x]
  | y :: V, x =>
    if y.1 = x.1 ∧ y.2.1 = x.2.1 then (y.1, y.2.1, y.2.2 || x.2.2) :: V else y :: addVote V x

/-- The list holds the vote at the index `i`, and not before it. -/
theorem addVote_found : ∀ {V : List ViewVote} {x : ViewVote} {i : Nat}, i < V.length →
    (∀ j, j < i → ¬ ((voteAt V j).1 = x.1 ∧ (voteAt V j).2.1 = x.2.1)) →
    (voteAt V i).1 = x.1 → (voteAt V i).2.1 = x.2.1 →
    addVote V x = V.set i (x.1, x.2.1, (voteAt V i).2.2 || x.2.2)
  | [], _, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | y :: V, x, 0, _, _, h1, h2 => by
    have h1' : y.1 = x.1 := h1
    have h2' : y.2.1 = x.2.1 := h2
    show (if y.1 = x.1 ∧ y.2.1 = x.2.1 then _ else _) = _
    rw [ite_eq_left ⟨h1', h2'⟩, ← h1', ← h2']; rfl
  | y :: V, x, i + 1, h, hn, h1, h2 => by
    have h0 : ¬ (y.1 = x.1 ∧ y.2.1 = x.2.1) := hn 0 (Nat.succ_pos i)
    show (if y.1 = x.1 ∧ y.2.1 = x.2.1 then _ else _) = _
    rw [ite_eq_right h0]
    show y :: addVote V x = y :: V.set i _
    rw [addVote_found (V := V) (i := i) (Nat.lt_of_succ_lt_succ h)
      (fun j hj => hn (j + 1) (Nat.succ_lt_succ hj)) h1 h2]
    rfl

/-- The list does not hold the vote. -/
theorem addVote_new : ∀ {V : List ViewVote} {x : ViewVote},
    (∀ j, j < V.length → ¬ ((voteAt V j).1 = x.1 ∧ (voteAt V j).2.1 = x.2.1)) →
    addVote V x = V ++ [x]
  | [], _, _ => rfl
  | y :: V, x, hn => by
    have h0 : ¬ (y.1 = x.1 ∧ y.2.1 = x.2.1) := hn 0 (Nat.succ_pos _)
    show (if y.1 = x.1 ∧ y.2.1 = x.2.1 then _ else _) = _
    rw [ite_eq_right h0, addVote_new (V := V) fun j hj => hn (j + 1) (Nat.succ_lt_succ hj)]
    rfl

theorem length_addVote_le (V : List ViewVote) (x : ViewVote) :
    (addVote V x).length ≤ V.length + 1 := by
  induction V with
  | nil => exact Nat.le_refl _
  | cons y V ih =>
    show (if y.1 = x.1 ∧ y.2.1 = x.2.1 then _ else _ : List ViewVote).length ≤ _
    by_cases h : y.1 = x.1 ∧ y.2.1 = x.2.1
    · rw [ite_eq_left h]; exact Nat.le_succ _
    · rw [ite_eq_right h]; exact Nat.succ_le_succ ih

/-- The bytes of the tables after `.LviewAdd` has written a new vote after the `n` votes of the view
table. -/
def appendVote (B T : List UInt8) (n : Nat) (x : ViewVote) : List UInt8 :=
  setQword (setQword (setQword (setQword (setQword T (22 + 4 * n) x.1) (22 + 4 * n + 1) x.2.1)
    (22 + 4 * n + 3) (flagsOf x.2.2 false false)) 21 (BitVec.ofNat 64 (n + 1))) (22 + 4 * n + 2)
    (BitVec.ofNat 64 (indexOf B x.2.1))

section
variable {B T : List UInt8} {V : List ViewVote}

theorem length_appendVote {n : Nat} (x : ViewVote) (h : 8 * (22 + 4 * n + 3) + 8 ≤ T.length) :
    (appendVote B T n x).length = T.length := by
  unfold appendVote
  repeat rw [length_setQword _ (by qword_bound)]

theorem qwordAt_appendVote_ne {n j : Nat} (x : ViewVote)
    (h : 8 * (22 + 4 * n + 3) + 8 ≤ T.length)
    (hj : j ≠ 21 ∧ (j < 22 + 4 * n ∨ 22 + 4 * n + 3 < j)) :
    qwordAt (appendVote B T n x) j = qwordAt T j := by
  unfold appendVote
  repeat rw [qwordAt_setQword_ne _ (by qword_bound) (by omega)]

/-- A new vote. -/
theorem ViewTable.append (h : ViewTable B T V) (hU : Unsealed T V) (x : ViewVote)
    (hroom : V.length < 272) :
    ViewTable B (appendVote B T V.length x) (V ++ [x]) ∧
      Unsealed (appendVote B T V.length x) (V ++ [x]) := by
  have hTl := h.length
  have hb : 8 * (22 + 4 * V.length + 3) + 8 ≤ T.length := by omega
  have hlen : (V ++ [x]).length = V.length + 1 := by rw [List.length_append]; rfl
  have self : qwordAt (appendVote B T V.length x) (22 + 4 * V.length) = x.1 ∧
      qwordAt (appendVote B T V.length x) (23 + 4 * V.length) = x.2.1 ∧
      qwordAt (appendVote B T V.length x) (24 + 4 * V.length) =
        BitVec.ofNat 64 (indexOf B x.2.1) ∧
      qwordAt (appendVote B T V.length x) (25 + 4 * V.length) = flagsOf x.2.2 false false ∧
      qwordAt (appendVote B T V.length x) 21 = BitVec.ofNat 64 (V.length + 1) := by
    unfold appendVote
    rw [show 23 + 4 * V.length = 22 + 4 * V.length + 1 by omega,
      show 24 + 4 * V.length = 22 + 4 * V.length + 2 by omega,
      show 25 + 4 * V.length = 22 + 4 * V.length + 3 by omega]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      repeat first
        | rw [qwordAt_setQword_self _ (by qword_bound)]
        | rw [qwordAt_setQword_ne _ (by qword_bound) (by omega)]
  obtain ⟨s1, s2, s3, s4, s5⟩ := self
  have old : ∀ i, i < (V ++ [x]).length → i ≠ V.length →
      i < V.length ∧ voteAt (V ++ [x]) i = voteAt V i := fun i hi hne => by
    have : i < V.length := by omega
    exact ⟨this, voteAt_append_left this⟩
  refine ⟨⟨by rw [length_appendVote x hb]; exact hTl, by omega, by rw [s5, hlen],
    fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩, fun i hi => ?_⟩ <;>
    by_cases e : i = V.length
  · subst e; rw [voteAt_append_self, s1]
  · obtain ⟨hi', hv⟩ := old i hi e
    rw [hv, qwordAt_appendVote_ne x hb (by omega)]; exact h.val i hi'
  · subst e; rw [voteAt_append_self, s2]
  · obtain ⟨hi', hv⟩ := old i hi e
    rw [hv, qwordAt_appendVote_ne x hb (by omega)]; exact h.head i hi'
  · subst e; rw [voteAt_append_self, s3]
  · obtain ⟨hi', hv⟩ := old i hi e
    rw [hv, qwordAt_appendVote_ne x hb (by omega)]; exact h.block i hi'
  · subst e; rw [voteAt_append_self, s4]
  · obtain ⟨hi', hv⟩ := old i hi e
    rw [hv, qwordAt_appendVote_ne x hb (by omega)]; exact hU i hi'

/-- A vote the table holds: its support is the support of either. -/
theorem ViewTable.merge (h : ViewTable B T V) (hU : Unsealed T V) {i : Nat} (hi : i < V.length)
    (x : ViewVote) (h1 : (voteAt V i).1 = x.1) (h2 : (voteAt V i).2.1 = x.2.1) :
    ViewTable B (setQword T (22 + 4 * i + 3)
        (qwordAt T (22 + 4 * i + 3) ||| flagsOf x.2.2 false false))
      (V.set i (x.1, x.2.1, (voteAt V i).2.2 || x.2.2)) ∧
    Unsealed (setQword T (22 + 4 * i + 3)
        (qwordAt T (22 + 4 * i + 3) ||| flagsOf x.2.2 false false))
      (V.set i (x.1, x.2.1, (voteAt V i).2.2 || x.2.2)) := by
  have hTl := h.length
  have hfit := h.fits
  have hb : 8 * (22 + 4 * i + 3) + 8 ≤ T.length := by omega
  have hlen : (V.set i (x.1, x.2.1, (voteAt V i).2.2 || x.2.2)).length = V.length :=
    List.length_set
  have hv : ∀ j, (voteAt (V.set i (x.1, x.2.1, (voteAt V i).2.2 || x.2.2)) j).1 = (voteAt V j).1 ∧
      (voteAt (V.set i (x.1, x.2.1, (voteAt V i).2.2 || x.2.2)) j).2.1 = (voteAt V j).2.1 :=
    fun j => by
      by_cases e : j = i
      · subst e; rw [voteAt_set_self hi]; exact ⟨h1.symm, h2.symm⟩
      · rw [voteAt_set_ne e]; exact ⟨rfl, rfl⟩
  refine ⟨⟨by rw [length_setQword _ hb]; exact hTl, by rw [hlen]; exact hfit,
    by rw [hlen, qwordAt_setQword_ne _ hb (by omega)]; exact h.count,
    fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩, fun j hj => ?_⟩
  · rw [hlen] at hj
    rw [(hv j).1, qwordAt_setQword_ne _ hb (by omega)]; exact h.val j hj
  · rw [hlen] at hj
    rw [(hv j).2, qwordAt_setQword_ne _ hb (by omega)]; exact h.head j hj
  · rw [hlen] at hj
    rw [(hv j).2, qwordAt_setQword_ne _ hb (by omega)]; exact h.block j hj
  · rw [hlen] at hj
    by_cases e : j = i
    · subst e
      rw [voteAt_set_self hi, show 25 + 4 * j = 22 + 4 * j + 3 by omega,
        qwordAt_setQword_self _ hb, show 22 + 4 * j + 3 = 25 + 4 * j by omega, hU j hj, flagsOf_or]
    · rw [voteAt_set_ne e, qwordAt_setQword_ne _ hb (by omega)]; exact hU j hj

end

/-! ## The flags of the validators -/

/-- What `.LviewSeal` has in hand for the vote `i`, with the `val` `v`, after it has looked at the
first `j` votes: 4 for the first vote of its validator, and 2 more for a validator with another
vote. -/
def sealTo (V : List ViewVote) (v : BitVec 64) (i : Nat) : Nat → BitVec 64
  | 0 => 4#64
  | j + 1 =>
    if (voteAt V j).1 = v then
      if j = i then sealTo V v i j else if j < i then 2#64 else sealTo V v i j ||| 2#64
    else sealTo V v i j

private theorem flagsOf_later (a c : Bool) :
    flagsOf false a c ||| 2#64 = flagsOf false true c := by
  cases a <;> cases c <;> decide

theorem sealTo_flags (V : List ViewVote) (v : BitVec 64) (i : Nat) : ∀ j,
    ∃ a c, sealTo V v i j = flagsOf false a c ∧
      (a = true ↔ ∃ j', j' < j ∧ (j' ≠ i ∧ (voteAt V j').1 = v)) ∧
      (c = true ↔ ∀ j', j' < j → j' < i → (voteAt V j').1 ≠ v)
  | 0 => ⟨false, true, rfl,
      ⟨fun h => Bool.noConfusion h, fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩,
      ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩⟩
  | j + 1 => by
    obtain ⟨a, c, e, ha, hc⟩ := sealTo_flags V v i j
    have same : (¬ ((voteAt V j).1 = v ∧ j ≠ i)) → (¬ ((voteAt V j).1 = v ∧ j < i)) →
        sealTo V v i (j + 1) = sealTo V v i j →
        ∃ a c, sealTo V v i (j + 1) = flagsOf false a c ∧
          (a = true ↔ ∃ j', j' < j + 1 ∧ (j' ≠ i ∧ (voteAt V j').1 = v)) ∧
          (c = true ↔ ∀ j', j' < j + 1 → j' < i → (voteAt V j').1 ≠ v) := by
      intro n1 n2 es
      refine ⟨a, c, es.trans e, ha.trans ⟨fun ⟨j', h1, h2⟩ => ⟨j', by omega, h2⟩,
        fun ⟨j', h1, h2⟩ => ⟨j', ?_, h2⟩⟩, hc.trans ⟨fun h j' h1 h2 => ?_,
        fun h j' h1 h2 => h j' (by omega) h2⟩⟩
      · by_cases ej : j' = j
        · subst ej; exact absurd ⟨h2.2, h2.1⟩ n1
        · omega
      · by_cases ej : j' = j
        · subst ej; exact fun hv => n2 ⟨hv, h2⟩
        · exact h j' (by omega) h2
    by_cases hv : (voteAt V j).1 = v
    · by_cases hji : j = i
      · exact same (fun h => h.2 hji) (fun h => by omega)
          (by show (if _ then _ else _) = _; rw [ite_eq_left hv, ite_eq_left hji])
      · by_cases hlt : j < i
        · refine ⟨true, false, ?_, ⟨fun _ => ⟨j, Nat.lt_succ_self j, hji, hv⟩, fun _ => rfl⟩,
            ⟨fun h => Bool.noConfusion h, fun h => absurd hv (h j (Nat.lt_succ_self j) hlt)⟩⟩
          show (if _ then _ else _) = _
          rw [ite_eq_left hv, ite_eq_right hji, ite_eq_left hlt]; rfl
        · refine ⟨true, c, ?_, ⟨fun _ => ⟨j, Nat.lt_succ_self j, hji, hv⟩, fun _ => rfl⟩,
            hc.trans ⟨fun h j' h1 h2 => h j' (by omega) h2, fun h j' h1 h2 => h j' (by omega) h2⟩⟩
          show (if _ then _ else _) = _
          rw [ite_eq_left hv, ite_eq_right hji, ite_eq_right hlt, e, flagsOf_later]
    · exact same (fun h => hv h.1) (fun h => hv h.1)
        (by show (if _ then _ else _) = _; rw [ite_eq_right hv])

/-- The flags `.LviewSeal` adds to the vote `i`. -/
theorem sealTo_length {V : List ViewVote} {i : Nat} (hi : i < V.length) :
    ∃ a c, sealTo V (voteAt V i).1 i V.length = flagsOf false a c ∧
      (a = true ↔ MultiAt V i) ∧ (c = true ↔ FirstAt V i) := by
  obtain ⟨a, c, e, ha, hc⟩ := sealTo_flags V (voteAt V i).1 i V.length
  exact ⟨a, c, e, ha, hc.trans ⟨fun h j hj => h j (by omega) hj, fun h j _ hj => h j hj⟩⟩

/-- The flags of a view table of which `.LviewSeal` has done the first `i` votes. -/
def SealedTo (T : List UInt8) (V : List ViewVote) (i : Nat) : Prop :=
  ∀ j, j < V.length →
    (j < i → ∃ a c, qwordAt T (25 + 4 * j) = flagsOf (voteAt V j).2.2 a c ∧
      (a = true ↔ MultiAt V j) ∧ (c = true ↔ FirstAt V j)) ∧
    (i ≤ j → qwordAt T (25 + 4 * j) = flagsOf (voteAt V j).2.2 false false)

theorem Unsealed.sealedTo {T : List UInt8} {V : List ViewVote} (h : Unsealed T V) :
    SealedTo T V 0 := fun j hj => ⟨fun h0 => absurd h0 (Nat.not_lt_zero _), fun _ => h j hj⟩

theorem SealedTo.sealed {T : List UInt8} {V : List ViewVote} (h : SealedTo T V V.length) :
    Sealed T V := fun j hj => (h j hj).1 hj

/-- One vote more is done. -/
theorem SealedTo.step {T : List UInt8} {V : List ViewVote} {i : Nat} (h : SealedTo T V i)
    (hi : i < V.length) (hb : 8 * (22 + 4 * i + 3) + 8 ≤ T.length) :
    SealedTo (setQword T (22 + 4 * i + 3)
      (qwordAt T (22 + 4 * i + 3) ||| sealTo V (voteAt V i).1 i V.length)) V (i + 1) := by
  intro j hj
  by_cases e : j = i
  · subst e
    refine ⟨fun _ => ?_, fun h0 => absurd h0 (by omega)⟩
    obtain ⟨a, c, es, ha, hc⟩ := sealTo_length hj
    refine ⟨a, c, ?_, ha, hc⟩
    rw [show 25 + 4 * j = 22 + 4 * j + 3 by omega, qwordAt_setQword_self _ hb,
      show 22 + 4 * j + 3 = 25 + 4 * j by omega, (h j hj).2 (Nat.le_refl _), es, flagsOf_seal]
  · rw [qwordAt_setQword_ne _ hb (by omega)]
    exact ⟨fun h0 => (h j hj).1 (by omega), fun h0 => (h j hj).2 (by omega)⟩

theorem sealTo_other {V : List ViewVote} {v : BitVec 64} {i j : Nat} (h : (voteAt V j).1 ≠ v) :
    sealTo V v i (j + 1) = sealTo V v i j := by
  show (if _ then _ else _) = _
  rw [ite_eq_right h]

theorem sealTo_same {V : List ViewVote} {v : BitVec 64} {i j : Nat} (h : j = i) :
    sealTo V v i (j + 1) = sealTo V v i j := by
  show (if _ then _ else _) = _
  by_cases hv : (voteAt V j).1 = v
  · rw [ite_eq_left hv, ite_eq_left h]
  · rw [ite_eq_right hv]

theorem sealTo_before {V : List ViewVote} {v : BitVec 64} {i j : Nat} (hv : (voteAt V j).1 = v)
    (h : j < i) : sealTo V v i (j + 1) = 2#64 := by
  show (if _ then _ else _) = _
  rw [ite_eq_left hv, ite_eq_right (Nat.ne_of_lt h), ite_eq_left h]

theorem sealTo_after {V : List ViewVote} {v : BitVec 64} {i j : Nat} (hv : (voteAt V j).1 = v)
    (h : i < j) : sealTo V v i (j + 1) = sealTo V v i j ||| 2#64 := by
  show (if _ then _ else _) = _
  rw [ite_eq_left hv, ite_eq_right (Nat.ne_of_gt h), ite_eq_right (Nat.lt_asymm h)]

/-- The votes of a table do not depend on the flags. -/
theorem ViewTable.setFlags {B T : List UInt8} {V : List ViewVote} (h : ViewTable B T V) {i : Nat}
    (hi : i < V.length) (v : BitVec 64) : ViewTable B (setQword T (22 + 4 * i + 3) v) V := by
  have hTl := h.length
  have hfit := h.fits
  have hb : 8 * (22 + 4 * i + 3) + 8 ≤ T.length := by omega
  exact ⟨by rw [length_setQword _ hb]; exact hTl, hfit,
    by rw [qwordAt_setQword_ne _ hb (by omega)]; exact h.count,
    fun j hj => by rw [qwordAt_setQword_ne _ hb (by omega)]; exact h.val j hj,
    fun j hj => by rw [qwordAt_setQword_ne _ hb (by omega)]; exact h.head j hj,
    fun j hj => by rw [qwordAt_setQword_ne _ hb (by omega)]; exact h.block j hj⟩

/-! ## The view of the pool of the slot before -/

/-- The index of the first vote from `j` on, among `fuel` votes, of the pool of the slot before
with the `val` `v` and the `head` `h`; `j + fuel` when there is none. -/
def firstFrom (B : List UInt8) (v h : BitVec 64) : Nat → Nat → Nat
  | 0, j => j
  | fuel + 1, j =>
    if qwordAt B (788681 + 3 * j) = v ∧ qwordAt B (788682 + 3 * j) = h then j
    else firstFrom B v h fuel (j + 1)

theorem firstFrom_le (B : List UInt8) (v h : BitVec 64) :
    ∀ fuel j, firstFrom B v h fuel j ≤ j + fuel
  | 0, j => Nat.le_refl j
  | fuel + 1, j => by
    show (if _ then _ else _) ≤ _
    by_cases hc : qwordAt B (788681 + 3 * j) = v ∧ qwordAt B (788682 + 3 * j) = h
    · rw [ite_eq_left hc]; omega
    · rw [ite_eq_right hc]
      have := firstFrom_le B v h fuel (j + 1)
      omega

theorem firstFrom_hit {B : List UInt8} {v h : BitVec 64} {fuel j : Nat}
    (hc : qwordAt B (788681 + 3 * j) = v ∧ qwordAt B (788682 + 3 * j) = h) :
    firstFrom B v h (fuel + 1) j = j := by
  show (if _ then _ else _) = _
  rw [ite_eq_left hc]

theorem firstFrom_miss {B : List UInt8} {v h : BitVec 64} {fuel j : Nat}
    (hc : ¬ (qwordAt B (788681 + 3 * j) = v ∧ qwordAt B (788682 + 3 * j) = h)) :
    firstFrom B v h (fuel + 1) j = firstFrom B v h fuel (j + 1) := by
  show (if _ then _ else _) = _
  rw [ite_eq_right hc]

/-- The time the vote `i` of the pool of the slot before was accepted: that of the first vote of
the pool with its `val` and its `head`. -/
def poolStamp (B : List UInt8) (i : Nat) : BitVec 64 :=
  qwordAt B (788683 +
    3 * firstFrom B (qwordAt B (788681 + 3 * i)) (qwordAt B (788682 + 3 * i)) i 0)

theorem poolStamp_eq {B : List UInt8} {i : Nat} {v h : BitVec 64}
    (hv : qwordAt B (788681 + 3 * i) = v) (hh : qwordAt B (788682 + 3 * i) = h) :
    poolStamp B i = qwordAt B (788683 + 3 * firstFrom B v h i 0) := by
  unfold poolStamp; rw [hv, hh]

instance (B : List UInt8) (a : Nat) : Decidable (FrameAt B a) := by
  unfold FrameAt; infer_instance

/-- A vote of the pool with the head `h`, accepted at `t`, is in the support of the view
`.LpoolView` makes for the slot `σ` and the second time `c₂`, which is +∞ when the bit 1 of the
choice `ch` is set: the vote was accepted before `c₂`, the block of its head is in the tree of the
frame and of a slot before `σ`, and that block was received before `c₂`. -/
def PoolSupport (B : List UInt8) (σ c₂ ch t h : BitVec 64) : Prop :=
  (ch &&& 2#64 ≠ 0#64 ∨ t.toNat < c₂.toNat) ∧
    (indexOf B h < blockCount B ∧ FrameAt B (indexOf B h)) ∧
    (qwordAt B (786774 + 117 * indexOf B h)).toNat < σ.toNat ∧
    (qwordAt B (786889 + 117 * indexOf B h) = 0#64 ∨
      (qwordAt B (786889 + 117 * indexOf B h) = 1#64 ∧
        (ch &&& 2#64 ≠ 0#64 ∨ (qwordAt B (786890 + 117 * indexOf B h)).toNat < c₂.toNat)))

instance (B : List UInt8) (σ c₂ ch t h : BitVec 64) : Decidable (PoolSupport B σ c₂ ch t h) := by
  unfold PoolSupport; infer_instance

-- The quadwords of the pool of the slot before, and of the slot and the time of a block.
example : 8 * 788680 = 6309440 ∧ 8 * 786774 = 6294192 ∧ 8 * 786889 = 6295112 := ⟨rfl, rfl, rfl⟩

/-- The vote the vote `i` of the pool of the slot before gives to the view, for the number `n` of
validators: none for a `val` that is not below `n`, and for a vote that was not accepted before the
first time `c₁`, which is +∞ when the bit 0 of the choice is set. -/
def poolVote (n : Nat) (B : List UInt8) (σ c₁ c₂ ch : BitVec 64) (i : Nat) : Option ViewVote :=
  if (qwordAt B (788681 + 3 * i)).toNat < n ∧
      (ch &&& 1#64 ≠ 0#64 ∨ (poolStamp B i).toNat < c₁.toNat) then
    some (qwordAt B (788681 + 3 * i), qwordAt B (788682 + 3 * i),
      decide (PoolSupport B σ c₂ ch (poolStamp B i) (qwordAt B (788682 + 3 * i))))
  else none

/-- The votes of the view after the first `i` votes of the pool. -/
def poolViewTo (n : Nat) (B : List UInt8) (σ c₁ c₂ ch : BitVec 64) : Nat → List ViewVote
  | 0 => []
  | i + 1 =>
    match poolVote n B σ c₁ c₂ ch i with
    | some x => addVote (poolViewTo n B σ c₁ c₂ ch i) x
    | none => poolViewTo n B σ c₁ c₂ ch i

/-- The votes of the view table after `.LpoolView`: none in the slot 0. -/
def poolViewValue (n : Nat) (B : List UInt8) (σ c₁ c₂ ch : BitVec 64) : List ViewVote :=
  if σ = 0#64 then [] else poolViewTo n B σ c₁ c₂ ch (qwordAt B 788680).toNat

section
variable {n : Nat} {B : List UInt8} {σ c₁ c₂ ch : BitVec 64} {i : Nat}

theorem poolViewTo_none (h : poolVote n B σ c₁ c₂ ch i = none) :
    poolViewTo n B σ c₁ c₂ ch (i + 1) = poolViewTo n B σ c₁ c₂ ch i := by
  show (match poolVote n B σ c₁ c₂ ch i with | some x => _ | none => _) = _
  rw [h]

theorem poolViewTo_some {x : ViewVote} (h : poolVote n B σ c₁ c₂ ch i = some x) :
    poolViewTo n B σ c₁ c₂ ch (i + 1) = addVote (poolViewTo n B σ c₁ c₂ ch i) x := by
  show (match poolVote n B σ c₁ c₂ ch i with | some x => _ | none => _) = _
  rw [h]

theorem length_poolViewTo (n : Nat) (B : List UInt8) (σ c₁ c₂ ch : BitVec 64) :
    ∀ i, (poolViewTo n B σ c₁ c₂ ch i).length ≤ i
  | 0 => Nat.le_refl 0
  | i + 1 => by
    have ih := length_poolViewTo n B σ c₁ c₂ ch i
    cases hx : poolVote n B σ c₁ c₂ ch i with
    | none => rw [poolViewTo_none hx]; omega
    | some x =>
      rw [poolViewTo_some hx]
      have := length_addVote_le (poolViewTo n B σ c₁ c₂ ch i) x
      omega

theorem poolVote_skip {v t : BitVec 64} (hv : qwordAt B (788681 + 3 * i) = v)
    (ht : poolStamp B i = t)
    (h : ¬ (v.toNat < n ∧ (ch &&& 1#64 ≠ 0#64 ∨ t.toNat < c₁.toNat))) :
    poolVote n B σ c₁ c₂ ch i = none := by
  unfold poolVote
  rw [hv, ht, ite_eq_right h]

theorem poolVote_take {v hd t : BitVec 64} {sup : Bool} (hv : qwordAt B (788681 + 3 * i) = v)
    (hh : qwordAt B (788682 + 3 * i) = hd) (ht : poolStamp B i = t)
    (h : v.toNat < n ∧ (ch &&& 1#64 ≠ 0#64 ∨ t.toNat < c₁.toNat))
    (hs : sup = true ↔ PoolSupport B σ c₂ ch t hd) :
    poolVote n B σ c₁ c₂ ch i = some (v, hd, sup) := by
  unfold poolVote
  rw [hv, hh, ht, ite_eq_left h]
  congr 3
  cases sup with
  | true => exact decide_eq_true (hs.1 rfl)
  | false => exact decide_eq_false fun hp => Bool.noConfusion (hs.2 hp)

end

end GoldilocksAsm
