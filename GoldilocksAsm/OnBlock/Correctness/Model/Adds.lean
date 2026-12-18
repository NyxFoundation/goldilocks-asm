module

public import GoldilocksAsm.OnBlock.Correctness.Model.Caches

/-! # The attestations of a block, added to those of the concrete state

After the caches of the concrete state the procedure of the block handler adds each attestation the
block carries to the items of the concrete state, unless the concrete state has the same attestation
by then (`addItem`, `addItems`), and last it raises the number of blocks (`raiseBlocks`). This file
states that on the quadwords: `acceptedState` is the concrete state after a block is accepted.
Nothing here depends on the machine.

An item is appended only while the concrete state has room for it. `Fits` says that it has, at the
time each item is appended. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus.Goldilocks


/-- The concrete state `X` has an item that stands for the same attestation as `w`. -/
def HasItem (X : List UInt8) (w : Item) : Prop := ∃ i, i < attCount X ∧ SameItem w (attItem X i)

instance (X : List UInt8) (w : Item) : Decidable (HasItem X w) := by unfold HasItem; infer_instance

/-- The concrete state `X` with the item `w` added: appended in the form in which items are stored,
unless the concrete state has the same attestation. -/
def addItem (X : List UInt8) (w : Item) : List UInt8 :=
  if HasItem X w then X else appendAtt X w.norm

/-- The concrete state `X` with the first `k` items of the argument `A` added, in order. -/
def addItems (A X : List UInt8) : Nat → List UInt8
  | 0 => X
  | k + 1 => addItem (addItems A X k) (argItem A k)

/-- The concrete state `X` has room for each item of the argument `A` at the time it is appended. -/
def Fits (A X : List UInt8) : Prop :=
  ∀ k, k < argCount A → ¬ HasItem (addItems A X k) (argItem A k) →
    attCount (addItems A X k) < attCapacity

/-- The concrete state `X` with the number of blocks raised by one. -/
def raiseBlocks (X : List UInt8) : List UInt8 := setQword X attQwords (qwordAt X attQwords + 1#64)

theorem length_addItems {A X : List UInt8} (hX : X.length = stateBytes) (hf : Fits A X) :
    ∀ k, k ≤ argCount A → (addItems A X k).length = stateBytes
  | 0, _ => hX
  | k + 1, hk => by
    have ih := length_addItems hX hf k (by omega)
    show (addItem (addItems A X k) (argItem A k)).length = stateBytes
    unfold addItem
    split
    · exact ih
    · next h => rw [length_appendAtt _ ih (hf k (by omega) h), ih]

/-- Adding attestations leaves the quadwords after the attestations of the concrete state as they
were. -/
theorem rest_addItems {A X : List UInt8} (hX : X.length = stateBytes) (hf : Fits A X) :
    ∀ k, k ≤ argCount A → rest (addItems A X k) = rest X
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := rest_addItems hX hf k (by omega)
    have hl := length_addItems hX hf k (by omega)
    show rest (addItem (addItems A X k) (argItem A k)) = rest X
    unfold addItem
    split
    · exact ih
    · next h => rw [rest_appendAtt _ hl (hf k (by omega) h), ih]

/-- While the items fit, the number of attestations stays within the capacity. -/
theorem attCount_addItems_le {A X : List UInt8} (hX : X.length = stateBytes)
    (hc : attCount X ≤ attCapacity) (hf : Fits A X) :
    ∀ k, k ≤ argCount A → attCount (addItems A X k) ≤ attCapacity
  | 0, _ => hc
  | k + 1, hk => by
    have ih := attCount_addItems_le hX hc hf k (by omega)
    have hl := length_addItems hX hf k (by omega)
    have hr := hf k (by omega)
    show attCount (addItem (addItems A X k) (argItem A k)) ≤ attCapacity
    unfold addItem
    split
    · exact ih
    · next h => rw [attCount_appendAtt _ hl (hr h)]; have := hr h; omega

/-! ## Room for the items

The count of the procedure (`Room`, `OnBlock/Correctness/Model/Checks.lean`) is made on the concrete
state before anything is written. It gives room for each item at the time it is appended: the items
appended earlier are the new attestations among the earlier items of the argument. -/

theorem SameItem.refl (x : Item) : SameItem x x :=
  ⟨rfl, rfl, rfl, (xor_and_three _ _).2 rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem SameItem.trans {x y z : Item} (h1 : SameItem x y) (h2 : SameItem y z) : SameItem x z := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5⟩ := h2
  rw [xor_and_three] at a4 b4
  refine ⟨a1.trans b1, a2.trans b2, a3.trans b3, (xor_and_three _ _).2 (a4.trans b4), fun h => ?_⟩
  have hy : y.flags.toNat / 2 % 2 = 1 := by omega
  exact ⟨(a5 h).1.trans (b5 hy).1, (a5 h).2.trans (b5 hy).2⟩

/-- An item stands for the same attestation as the form in which it is stored. -/
theorem sameItem_norm (x y : Item) : SameItem x y.norm ↔ SameItem x y := by
  have ht : (y.flags &&& 3#64).toNat = y.flags.toNat % 4 := toNat_and_three _
  have e1 : y.flags.toNat / 2 % 2 = 1 → npair y.flags y.f1 = y.f1 := fun h => by
    rw [npair_eq]; exact ite_eq_left h
  have e2 : y.flags.toNat / 2 % 2 = 1 → npair y.flags y.f2 = y.f2 := fun h => by
    rw [npair_eq]; exact ite_eq_left h
  constructor
  · rintro ⟨a1, a2, a3, a4, a5⟩
    have a4' : x.flags.toNat % 4 = (y.flags &&& 3#64).toNat % 4 := (xor_and_three _ _).1 a4
    refine ⟨a1, a2, a3, (xor_and_three _ _).2 (by omega), fun h => ?_⟩
    have hy : y.flags.toNat / 2 % 2 = 1 := by omega
    obtain ⟨c1, c2⟩ := a5 h
    exact ⟨c1.trans (e1 hy), c2.trans (e2 hy)⟩
  · rintro ⟨a1, a2, a3, a4, a5⟩
    have a4' : x.flags.toNat % 4 = y.flags.toNat % 4 := (xor_and_three _ _).1 a4
    have g : (x.flags ^^^ (y.flags &&& 3#64)) &&& 3#64 = 0#64 := (xor_and_three _ _).2 (by omega)
    refine ⟨a1, a2, a3, g, fun h => ?_⟩
    have hy : y.flags.toNat / 2 % 2 = 1 := by omega
    obtain ⟨c1, c2⟩ := a5 h
    exact ⟨c1.trans (e1 hy).symm, c2.trans (e2 hy).symm⟩

theorem newCount_mono (A X : List UInt8) {a : Nat} : ∀ b, a ≤ b → newCount A X a ≤ newCount A X b
  | 0, h => by
    have : a = 0 := by omega
    subst this; exact Nat.le_refl _
  | b + 1, h => by
    by_cases e : a = b + 1
    · subst e; exact Nat.le_refl _
    · have h1 : newCount A X a ≤ newCount A X b := newCount_mono A X b (by omega)
      have h2 : newCount A X b ≤ newCount A X b + (if NewAt A X b then 1 else 0) :=
        Nat.le_add_right _ _
      exact Nat.le_trans h1 h2

/-- A concrete state `Y` whose items are those of `X` followed by stored forms of earlier items of
the argument, among them each earlier item, has the same attestation as the item at index `k`
exactly when that item is not new. -/
private theorem held_iff {A X Y : List UInt8} {k : Nat} (hc : attCount X ≤ attCount Y)
    (h3 : ∀ i, i < attCount X → attItem Y i = attItem X i)
    (h4 : ∀ i, attCount X ≤ i → i < attCount Y → ∃ j, j < k ∧ attItem Y i = (argItem A j).norm)
    (h5 : ∀ j, j < k → HasItem Y (argItem A j)) :
    HasItem Y (argItem A k) ↔ ¬ NewAt A X k := by
  constructor
  · rintro ⟨i, hi, hs⟩ ⟨n1, n2⟩
    by_cases h : i < attCount X
    · rw [h3 i h] at hs
      exact n1 i h hs
    · obtain ⟨j, hj, e⟩ := h4 i (by omega) hi
      rw [e] at hs
      exact n2 j hj ((sameItem_norm _ _).1 hs)
  · intro hn
    by_cases h1 : ∀ i, i < attCount X → ¬ SameItem (argItem A k) (attItem X i)
    · by_cases h2 : ∀ j, j < k → ¬ SameItem (argItem A k) (argItem A j)
      · exact absurd ⟨h1, h2⟩ hn
      · obtain ⟨j, hj⟩ := Classical.not_forall.1 h2
        obtain ⟨hjk, hs⟩ := Classical.not_imp.1 hj
        obtain ⟨i, hi, hs'⟩ := h5 j hjk
        exact ⟨i, hi, (Classical.not_not.1 hs).trans hs'⟩
    · obtain ⟨i, hi⟩ := Classical.not_forall.1 h1
      obtain ⟨hic, hs⟩ := Classical.not_imp.1 hi
      exact ⟨i, by omega, by rw [h3 i hic]; exact Classical.not_not.1 hs⟩

/-- What the concrete state is after the first `k` items of the argument are added, while the count
has room: the items of `X`, then the stored forms of the new ones among those `k` items. -/
private theorem addItems_spec {A X : List UInt8} (hX : X.length = stateBytes) :
    ∀ k, attCount X + newCount A X k ≤ attCapacity →
      (addItems A X k).length = stateBytes ∧
      attCount (addItems A X k) = attCount X + newCount A X k ∧
      (∀ i, i < attCount X → attItem (addItems A X k) i = attItem X i) ∧
      (∀ i, attCount X ≤ i → i < attCount (addItems A X k) →
        ∃ j, j < k ∧ attItem (addItems A X k) i = (argItem A j).norm) ∧
      (∀ j, j < k → HasItem (addItems A X k) (argItem A j))
  | 0, _ => ⟨hX, rfl, fun _ _ => rfl, fun i h1 h2 => absurd h2 (Nat.not_lt.2 h1),
      fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | k + 1, hle => by
    have hstep : newCount A X (k + 1) = newCount A X k + (if NewAt A X k then 1 else 0) := rfl
    have hk : attCount X + newCount A X k ≤ attCapacity := by rw [hstep] at hle; omega
    obtain ⟨l, c, h3, h4, h5⟩ := addItems_spec hX k hk
    have hiff := held_iff (k := k) (by omega) h3 h4 h5
    show (addItem (addItems A X k) (argItem A k)).length = stateBytes ∧ _
    by_cases hh : HasItem (addItems A X k) (argItem A k)
    · have e : addItem (addItems A X k) (argItem A k) = addItems A X k := ite_eq_left hh
      have hnew : ¬ NewAt A X k := hiff.1 hh
      have hz : newCount A X (k + 1) = newCount A X k := by
        rw [hstep, ite_eq_right hnew]; rfl
      show (addItem (addItems A X k) (argItem A k)).length = stateBytes ∧
        attCount (addItem (addItems A X k) (argItem A k)) = attCount X + newCount A X (k + 1) ∧
        (∀ i, i < attCount X → attItem (addItem (addItems A X k) (argItem A k)) i = attItem X i) ∧
        (∀ i, attCount X ≤ i → i < attCount (addItem (addItems A X k) (argItem A k)) →
          ∃ j, j < k + 1 ∧ attItem (addItem (addItems A X k) (argItem A k)) i =
          (argItem A j).norm) ∧
        (∀ j, j < k + 1 → HasItem (addItem (addItems A X k) (argItem A k)) (argItem A j))
      rw [e, hz]
      refine ⟨l, c, h3, fun i h1 h2 => ?_, fun j hj => ?_⟩
      · obtain ⟨j, hj, ej⟩ := h4 i h1 h2
        exact ⟨j, by omega, ej⟩
      · by_cases hjk : j < k
        · exact h5 j hjk
        · have : j = k := by omega
          subst this; exact hh
    · have e : addItem (addItems A X k) (argItem A k) =
          appendAtt (addItems A X k) (argItem A k).norm := ite_eq_right hh
      have hnew : NewAt A X k := Classical.not_not.1 fun h => hh (hiff.2 h)
      have hz : newCount A X (k + 1) = newCount A X k + 1 := by
        rw [hstep, ite_eq_left hnew]
      have hlt : attCount (addItems A X k) < attCapacity := by rw [hz] at hle; omega
      show (addItem (addItems A X k) (argItem A k)).length = stateBytes ∧
        attCount (addItem (addItems A X k) (argItem A k)) = attCount X + newCount A X (k + 1) ∧
        (∀ i, i < attCount X → attItem (addItem (addItems A X k) (argItem A k)) i = attItem X i) ∧
        (∀ i, attCount X ≤ i → i < attCount (addItem (addItems A X k) (argItem A k)) →
          ∃ j, j < k + 1 ∧ attItem (addItem (addItems A X k) (argItem A k)) i =
          (argItem A j).norm) ∧
        (∀ j, j < k + 1 → HasItem (addItem (addItems A X k) (argItem A k)) (argItem A j))
      rw [e, hz, attCount_appendAtt _ l hlt]
      refine ⟨by rw [length_appendAtt _ l hlt, l], by omega, fun i hi => ?_, fun i h1 h2 => ?_,
        fun j hj => ?_⟩
      · rw [attItem_appendAtt_lt _ l hlt (by omega)]; exact h3 i hi
      · by_cases hi : i < attCount (addItems A X k)
        · rw [attItem_appendAtt_lt _ l hlt hi]
          obtain ⟨j, hj, ej⟩ := h4 i h1 hi
          exact ⟨j, by omega, ej⟩
        · have : i = attCount (addItems A X k) := by omega
          subst this
          exact ⟨k, by omega, attItem_appendAtt_self _ l hlt⟩
      · by_cases hjk : j < k
        · obtain ⟨i, hi, hs⟩ := h5 j hjk
          refine ⟨i, by rw [attCount_appendAtt _ l hlt]; omega, ?_⟩
          rw [attItem_appendAtt_lt _ l hlt hi]; exact hs
        · have : j = k := by omega
          subst this
          refine ⟨attCount (addItems A X j), by rw [attCount_appendAtt _ l hlt]; omega, ?_⟩
          rw [attItem_appendAtt_self _ l hlt]
          exact (sameItem_norm _ _).2 (SameItem.refl _)

/-- A concrete state with room for the new attestations of the argument (`Room`) has room for each
item at the time it is appended. -/
theorem fits_of_room {A X : List UInt8} (hX : X.length = stateBytes) (hr : Room A X) :
    Fits A X := by
  intro k hk hno
  have hstep : newCount A X (k + 1) = newCount A X k + (if NewAt A X k then 1 else 0) := rfl
  have hm := newCount_mono A X (a := k + 1) (argCount A) (by omega)
  have hr' : attCount X + newCount A X (argCount A) ≤ attCapacity := hr
  have hk' : attCount X + newCount A X k ≤ attCapacity := by rw [hstep] at hm; omega
  obtain ⟨-, c, h3, h4, h5⟩ := addItems_spec hX k hk'
  have hnew : NewAt A X k :=
    Classical.not_not.1 fun h => hno ((held_iff (k := k) (by omega) h3 h4 h5).2 h)
  rw [hstep, ite_eq_left hnew] at hm
  omega

/-- The number of attestations after the items of the argument are added. -/
theorem attCount_addItems {A X : List UInt8} (hX : X.length = stateBytes) (hr : Room A X) :
    attCount (addItems A X (argCount A)) = attCount X + newCount A X (argCount A) :=
  (addItems_spec hX (argCount A) hr).2.1

theorem length_raiseBlocks {X : List UInt8} (hX : X.length = stateBytes) :
    (raiseBlocks X).length = stateBytes := by
  have h1 : stateBytes = 6310912 := rfl
  have h2 : attQwords = 97 := rfl
  rw [raiseBlocks, length_setQword _ (by omega), hX]

/-- The concrete state `B` after a block is accepted: after the caches (`cachedState`), with the
attestations of the argument added and the number of blocks raised by one, which makes the item
written for the new block a block of the concrete state. -/
def acceptedState (n δt : Nat) (A B : List UInt8) (i : Nat) : List UInt8 :=
  raiseBlocks (addItems A (cachedState n δt A B i) (argCount A))

end GoldilocksAsm
