module

public import GoldilocksAsm.Code
public import GoldilocksAsm.Words
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers

/-! # Regions, and reading them as attestations

A region is a block of memory: one word holding the number of items, then `capacity` items of six
words. This file reads the words as values of the formal specification (`decode?`, `atts`), states
the invariant of the concrete side (`Inv`), gives the abstraction function into the store of the
formal specification (`absStore`), and proves the facts about them that do not depend on the
machine: the stored form of an item decodes to the same attestation, two stored items that decode
to the same attestation are equal, and appending an item appends its attestation. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus.Goldilocks

/-- The size of a region in bytes. -/
def regionBytes : Nat := 8 * (1 + itemWords * capacity)

/-- The contents of a region: a block of `regionBytes` bytes. -/
structure Region where
  /-- The bytes, in the order of their addresses. -/
  bytes : List UInt8
  size : bytes.length = regionBytes

/-- The number of items of a region: its first word. A region with as many items as `capacity` is
full. -/
def count (B : List UInt8) : Nat := (wordAt B 0).toNat

/-- The item at index `i` of a region. -/
def item (B : List UInt8) (i : Nat) : Item := itemAt B (1 + 6 * i)

/-- Decoding: the attestation that six words stand for. There is none when `val` is not below `n`.
Bit 0 of the flags is the timeout, bit 1 says whether there is a finality pair; the other bits of
the flags, and the words of an absent pair, are not read. -/
def decode? (n : Nat) (w : Item) : Option (FG.Att n) :=
  if h : w.val.toNat < n then
    some { val := ⟨w.val.toNat, h⟩, h := w.h.toNat, T := w.T.toNat,
           timeout := decide (w.flags.toNat % 2 = 1),
           fin := if w.flags.toNat / 2 % 2 = 1 then some (w.f1.toNat, w.f2.toNat) else none }
  else none

/-- The list a region decodes to: its items, from the first, as many as its count. -/
def atts (n : Nat) (B : List UInt8) : List (FG.Att n) :=
  (List.range (count B)).filterMap fun i => decode? n (item B i)

/-- The invariant of the concrete side: the count is at most the capacity, and each of the items
has its `val` below `n` and is in the stored form. -/
def Inv (n : Nat) (B : List UInt8) : Prop :=
  count B ≤ capacity ∧ ∀ i, i < count B → (item B i).val.toNat < n ∧ (item B i).norm = item B i

/-- The abstraction function: the store of the formal specification that a region stands for. It is
the initial store with the list the region decodes to as its attestations. -/
def absStore {P : Params} {ACP : Type} (acp₀ : ACP) (B : List UInt8) : Store P ACP :=
  { Store.init acp₀ with atts := atts P.n B }

/-! ## The flags -/

theorem toNat_and_three (f : BitVec 64) : (f &&& 3#64).toNat = f.toNat % 4 := by
  have h : (3#64).toNat = 2 ^ 2 - 1 := rfl
  rw [BitVec.toNat_and, h, Nat.and_two_pow_sub_one_eq_mod]

theorem flag_cases (g : BitVec 64) (h : g.toNat < 4) : g = 0#64 ∨ g = 1#64 ∨ g = 2#64 ∨ g = 3#64 := by
  have h' : g.toNat = 0 ∨ g.toNat = 1 ∨ g.toNat = 2 ∨ g.toNat = 3 := by omega
  rcases h' with h' | h' | h' | h'
  · exact .inl (BitVec.eq_of_toNat_eq h')
  · exact .inr (.inl (BitVec.eq_of_toNat_eq h'))
  · exact .inr (.inr (.inl (BitVec.eq_of_toNat_eq h')))
  · exact .inr (.inr (.inr (BitVec.eq_of_toNat_eq h')))

theorem npair_eq (f x : BitVec 64) : npair f x = if f.toNat / 2 % 2 = 1 then x else 0#64 := by
  have h4 := toNat_and_three f
  have hlt : (f &&& 3#64).toNat < 4 := by omega
  unfold npair
  rcases flag_cases _ hlt with h | h | h | h <;> rw [h] at h4 ⊢
  · have e : ¬ f.toNat / 2 % 2 = 1 := by have : (0#64).toNat = 0 := rfl; omega
    rw [ite_eq_right e]; rfl
  · have e : ¬ f.toNat / 2 % 2 = 1 := by have : (1#64).toNat = 1 := rfl; omega
    rw [ite_eq_right e]; rfl
  · have e : f.toNat / 2 % 2 = 1 := by have : (2#64).toNat = 2 := rfl; omega
    rw [ite_eq_left e]; rfl
  · have e : f.toNat / 2 % 2 = 1 := by have : (3#64).toNat = 3 := rfl; omega
    rw [ite_eq_left e]; rfl

/-! ## The stored form -/

theorem decode?_norm (n : Nat) (w : Item) : decode? n w.norm = decode? n w := by
  have h2 : w.flags.toNat % 4 % 2 = w.flags.toNat % 2 := by omega
  have h3 : w.flags.toNat % 4 / 2 % 2 = w.flags.toNat / 2 % 2 := by omega
  simp only [decode?, Item.norm, toNat_and_three, npair_eq, h2, h3]
  by_cases hv : w.val.toNat < n
  · simp only [hv, ↓reduceDIte]
    by_cases hp : w.flags.toNat / 2 % 2 = 1
    · simp only [hp, ↓reduceIte]
    · simp only [hp, ↓reduceIte]
  · simp only [hv, ↓reduceDIte]

theorem norm_norm (w : Item) : w.norm.norm = w.norm := by
  have h3 : w.flags.toNat % 4 / 2 % 2 = w.flags.toNat / 2 % 2 := by omega
  have ha : w.flags &&& 3#64 &&& 3#64 = w.flags &&& 3#64 := by rw [BitVec.and_assoc, BitVec.and_self]
  simp only [Item.norm, npair_eq, toNat_and_three, h3, ha]
  by_cases hp : w.flags.toNat / 2 % 2 = 1
  · simp only [hp, ↓reduceIte]
  · simp only [hp, ↓reduceIte]

/-- Two items in the stored form that decode to the same attestation are the same six words. -/
theorem decode?_inj {n : Nat} {w₁ w₂ : Item} {a : FG.Att n} (s₁ : w₁.norm = w₁) (s₂ : w₂.norm = w₂)
    (d₁ : decode? n w₁ = some a) (d₂ : decode? n w₂ = some a) : w₁ = w₂ := by
  obtain ⟨v₁, h₁, T₁, g₁, x₁, y₁⟩ := w₁
  obtain ⟨v₂, h₂, T₂, g₂, x₂, y₂⟩ := w₂
  simp only [Item.norm, Item.mk.injEq, true_and, npair_eq] at s₁ s₂
  obtain ⟨sg₁, sx₁, sy₁⟩ := s₁
  obtain ⟨sg₂, sx₂, sy₂⟩ := s₂
  have lt₁ : g₁.toNat < 4 := by have := toNat_and_three g₁; rw [sg₁] at this; omega
  have lt₂ : g₂.toNat < 4 := by have := toNat_and_three g₂; rw [sg₂] at this; omega
  simp only [decode?] at d₁ d₂
  by_cases hv₁ : v₁.toNat < n
  · by_cases hv₂ : v₂.toNat < n
    · simp only [hv₁, hv₂, ↓reduceDIte, Option.some.injEq] at d₁ d₂
      rw [← d₂] at d₁
      simp only [FG.Att.mk.injEq, Fin.mk.injEq, decide_eq_decide] at d₁
      obtain ⟨ev, eh, eT, et, ef⟩ := d₁
      have eg : g₁ = g₂ := by
        apply BitVec.eq_of_toNat_eq
        by_cases p₁ : g₁.toNat / 2 % 2 = 1 <;> by_cases p₂ : g₂.toNat / 2 % 2 = 1 <;>
          simp only [p₁, p₂, ↓reduceIte, reduceCtorEq] at ef <;> omega
      subst eg
      have exy : x₁ = x₂ ∧ y₁ = y₂ := by
        by_cases p : g₁.toNat / 2 % 2 = 1
        · simp only [p, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at ef
          exact ⟨BitVec.eq_of_toNat_eq ef.1, BitVec.eq_of_toNat_eq ef.2⟩
        · simp only [p, ↓reduceIte] at sx₁ sy₁ sx₂ sy₂
          exact ⟨sx₁.symm.trans sx₂, sy₁.symm.trans sy₂⟩
      simp only [BitVec.eq_of_toNat_eq ev, BitVec.eq_of_toNat_eq eh, BitVec.eq_of_toNat_eq eT,
        exy.1, exy.2]
    · simp only [hv₂, ↓reduceDIte, reduceCtorEq] at d₂
  · simp only [hv₁, ↓reduceDIte, reduceCtorEq] at d₁

/-! ## Writing an item -/

section
variable {B : List UInt8} {j : Nat} (w : Item)

theorem length_putItem (hj : 8 * (j + 5) + 8 ≤ B.length) : (putItem B j w).length = B.length := by
  have L0 : B.length = B.length := rfl
  have L1 : (setWord B j w.val).length = B.length := by
    rw [length_setWord _ (by rw [L0]; omega), L0]
  have L2 : (setWord (setWord B j w.val) (j + 1) w.h).length = B.length := by
    rw [length_setWord _ (by rw [L1]; omega), L1]
  have L3 : (setWord (setWord (setWord B j w.val) (j + 1) w.h) (j + 2) w.T).length = B.length := by
    rw [length_setWord _ (by rw [L2]; omega), L2]
  have L4 : (setWord (setWord (setWord (setWord B j w.val) (j + 1) w.h) (j + 2) w.T) (j + 3) w.flags).length = B.length := by
    rw [length_setWord _ (by rw [L3]; omega), L3]
  have L5 : (setWord (setWord (setWord (setWord (setWord B j w.val) (j + 1) w.h) (j + 2) w.T) (j + 3) w.flags) (j + 4) w.f1).length = B.length := by
    rw [length_setWord _ (by rw [L4]; omega), L4]
  have L6 : (setWord (setWord (setWord (setWord (setWord (setWord B j w.val) (j + 1) w.h) (j + 2) w.T) (j + 3) w.flags) (j + 4) w.f1) (j + 5) w.f2).length = B.length := by
    rw [length_setWord _ (by rw [L5]; omega), L5]
  exact L6

theorem wordAt_putItem_ne {i : Nat} (hj : 8 * (j + 5) + 8 ≤ B.length) (hi : i < j ∨ j + 5 < i) :
    wordAt (putItem B j w) i = wordAt B i := by
  have L0 : B.length = B.length := rfl
  have L1 : (setWord B j w.val).length = B.length := by
    rw [length_setWord _ (by rw [L0]; omega), L0]
  have L2 : (setWord (setWord B j w.val) (j + 1) w.h).length = B.length := by
    rw [length_setWord _ (by rw [L1]; omega), L1]
  have L3 : (setWord (setWord (setWord B j w.val) (j + 1) w.h) (j + 2) w.T).length = B.length := by
    rw [length_setWord _ (by rw [L2]; omega), L2]
  have L4 : (setWord (setWord (setWord (setWord B j w.val) (j + 1) w.h) (j + 2) w.T) (j + 3) w.flags).length = B.length := by
    rw [length_setWord _ (by rw [L3]; omega), L3]
  have L5 : (setWord (setWord (setWord (setWord (setWord B j w.val) (j + 1) w.h) (j + 2) w.T) (j + 3) w.flags) (j + 4) w.f1).length = B.length := by
    rw [length_setWord _ (by rw [L4]; omega), L4]
  have L6 : (setWord (setWord (setWord (setWord (setWord (setWord B j w.val) (j + 1) w.h) (j + 2) w.T) (j + 3) w.flags) (j + 4) w.f1) (j + 5) w.f2).length = B.length := by
    rw [length_setWord _ (by rw [L5]; omega), L5]
  unfold putItem
  rw [wordAt_setWord_ne _ (by rw [L5]; omega) (by omega)]
  rw [wordAt_setWord_ne _ (by rw [L4]; omega) (by omega)]
  rw [wordAt_setWord_ne _ (by rw [L3]; omega) (by omega)]
  rw [wordAt_setWord_ne _ (by rw [L2]; omega) (by omega)]
  rw [wordAt_setWord_ne _ (by rw [L1]; omega) (by omega)]
  rw [wordAt_setWord_ne _ (by rw [L0]; omega) (by omega)]

theorem itemAt_putItem (hj : 8 * (j + 5) + 8 ≤ B.length) : itemAt (putItem B j w) j = w := by
  have L0 : B.length = B.length := rfl
  have L1 : (setWord B j w.val).length = B.length := by
    rw [length_setWord _ (by rw [L0]; omega), L0]
  have L2 : (setWord (setWord B j w.val) (j + 1) w.h).length = B.length := by
    rw [length_setWord _ (by rw [L1]; omega), L1]
  have L3 : (setWord (setWord (setWord B j w.val) (j + 1) w.h) (j + 2) w.T).length = B.length := by
    rw [length_setWord _ (by rw [L2]; omega), L2]
  have L4 : (setWord (setWord (setWord (setWord B j w.val) (j + 1) w.h) (j + 2) w.T) (j + 3) w.flags).length = B.length := by
    rw [length_setWord _ (by rw [L3]; omega), L3]
  have L5 : (setWord (setWord (setWord (setWord (setWord B j w.val) (j + 1) w.h) (j + 2) w.T) (j + 3) w.flags) (j + 4) w.f1).length = B.length := by
    rw [length_setWord _ (by rw [L4]; omega), L4]
  have L6 : (setWord (setWord (setWord (setWord (setWord (setWord B j w.val) (j + 1) w.h) (j + 2) w.T) (j + 3) w.flags) (j + 4) w.f1) (j + 5) w.f2).length = B.length := by
    rw [length_setWord _ (by rw [L5]; omega), L5]
  have e : ∀ a b c d e f : BitVec 64, a = w.val → b = w.h → c = w.T → d = w.flags → e = w.f1 →
      f = w.f2 → (⟨a, b, c, d, e, f⟩ : Item) = w := by
    intro a b c d e f ha hb hc hd he hf; subst ha hb hc hd he hf; rfl
  refine e _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · show wordAt (putItem B j w) j = w.val
    unfold putItem
    rw [wordAt_setWord_ne _ (by rw [L5]; omega) (by omega)]
    rw [wordAt_setWord_ne _ (by rw [L4]; omega) (by omega)]
    rw [wordAt_setWord_ne _ (by rw [L3]; omega) (by omega)]
    rw [wordAt_setWord_ne _ (by rw [L2]; omega) (by omega)]
    rw [wordAt_setWord_ne _ (by rw [L1]; omega) (by omega)]
    exact wordAt_setWord_self _ (by rw [L0]; omega)
  · show wordAt (putItem B j w) (j + 1) = w.h
    unfold putItem
    rw [wordAt_setWord_ne _ (by rw [L5]; omega) (by omega)]
    rw [wordAt_setWord_ne _ (by rw [L4]; omega) (by omega)]
    rw [wordAt_setWord_ne _ (by rw [L3]; omega) (by omega)]
    rw [wordAt_setWord_ne _ (by rw [L2]; omega) (by omega)]
    exact wordAt_setWord_self _ (by rw [L1]; omega)
  · show wordAt (putItem B j w) (j + 2) = w.T
    unfold putItem
    rw [wordAt_setWord_ne _ (by rw [L5]; omega) (by omega)]
    rw [wordAt_setWord_ne _ (by rw [L4]; omega) (by omega)]
    rw [wordAt_setWord_ne _ (by rw [L3]; omega) (by omega)]
    exact wordAt_setWord_self _ (by rw [L2]; omega)
  · show wordAt (putItem B j w) (j + 3) = w.flags
    unfold putItem
    rw [wordAt_setWord_ne _ (by rw [L5]; omega) (by omega)]
    rw [wordAt_setWord_ne _ (by rw [L4]; omega) (by omega)]
    exact wordAt_setWord_self _ (by rw [L3]; omega)
  · show wordAt (putItem B j w) (j + 4) = w.f1
    unfold putItem
    rw [wordAt_setWord_ne _ (by rw [L5]; omega) (by omega)]
    exact wordAt_setWord_self _ (by rw [L4]; omega)
  · show wordAt (putItem B j w) (j + 5) = w.f2
    unfold putItem
    exact wordAt_setWord_self _ (by rw [L5]; omega)

end

theorem itemAt_congr {B₁ B₂ : List UInt8} {j : Nat}
    (h : ∀ k, k < 6 → wordAt B₁ (j + k) = wordAt B₂ (j + k)) : itemAt B₁ j = itemAt B₂ j := by
  have h0 := h 0 (by omega)
  rw [Nat.add_zero] at h0
  simp only [itemAt, h0, h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
    h 5 (by omega)]

/-! ## Appending an item -/

/-- The region `B` with the item `w` appended: `w` written after the last item, and the count
raised by one. -/
def append (B : List UInt8) (w : Item) : List UInt8 :=
  setWord (putItem B (1 + 6 * count B) w) 0 (wordAt B 0 + 1#64)

section
variable {B : List UInt8} (w : Item)

theorem length_append (hB : B.length = regionBytes) (hc : count B < capacity) :
    (append B w).length = B.length := by
  have h1 : regionBytes = 776 := rfl
  have h2 : capacity = 16 := rfl
  have hp := length_putItem (j := 1 + 6 * count B) w (B := B) (by omega)
  rw [append, length_setWord _ (by omega), hp]

theorem count_append (hB : B.length = regionBytes) (hc : count B < capacity) :
    count (append B w) = count B + 1 := by
  have h1 : regionBytes = 776 := rfl
  have h2 : capacity = 16 := rfl
  have hp := length_putItem (j := 1 + 6 * count B) w (B := B) (by omega)
  rw [count, append, wordAt_setWord_self _ (by omega), BitVec.toNat_add]
  have : (1#64).toNat = 1 := rfl
  rw [this]
  unfold count at hc ⊢
  omega

theorem item_append_lt {i : Nat} (hB : B.length = regionBytes) (hc : count B < capacity)
    (hi : i < count B) : item (append B w) i = item B i := by
  have h1 : regionBytes = 776 := rfl
  have h2 : capacity = 16 := rfl
  have hp := length_putItem (j := 1 + 6 * count B) w (B := B) (by omega)
  refine itemAt_congr fun k hk => ?_
  rw [append, wordAt_setWord_ne _ (by omega) (by omega), wordAt_putItem_ne w (by omega) (by omega)]

theorem item_append_self (hB : B.length = regionBytes) (hc : count B < capacity) :
    item (append B w) (count B) = w := by
  have h1 : regionBytes = 776 := rfl
  have h2 : capacity = 16 := rfl
  have hp := length_putItem (j := 1 + 6 * count B) w (B := B) (by omega)
  have e : itemAt (append B w) (1 + 6 * count B) = itemAt (putItem B (1 + 6 * count B) w) (1 + 6 * count B) := by
    refine itemAt_congr fun k hk => ?_
    rw [append, wordAt_setWord_ne _ (by omega) (by omega)]
  rw [item, e, itemAt_putItem w (by omega)]

theorem atts_append {n : Nat} {a : FG.Att n} (hB : B.length = regionBytes) (hc : count B < capacity)
    (hd : decode? n w = some a) : atts n (append B w) = atts n B ++ [a] := by
  rw [atts, count_append w hB hc, List.range_succ, List.filterMap_append]
  congr 1
  · refine List.filterMap_congr fun i hi => ?_
    rw [item_append_lt w hB hc (List.mem_range.1 hi)]
  · simp only [List.filterMap_cons, List.filterMap_nil, item_append_self w hB hc, hd]

theorem Inv_append {n : Nat} (hB : B.length = regionBytes) (hc : count B < capacity)
    (hI : Inv n B) (hv : w.val.toNat < n) (hs : w.norm = w) : Inv n (append B w) := by
  refine ⟨by rw [count_append w hB hc]; omega, fun i hi => ?_⟩
  rw [count_append w hB hc] at hi
  by_cases h : i < count B
  · rw [item_append_lt w hB hc h]; exact hI.2 i h
  · have : i = count B := by omega
    subst this
    rw [item_append_self w hB hc]; exact ⟨hv, hs⟩

/-- Under the invariant, an attestation is in the list a region decodes to exactly when one of the
items is the stored form of words that decode to it. -/
theorem mem_atts_iff {n : Nat} {a : FG.Att n} (hI : Inv n B) (hs : w.norm = w)
    (hd : decode? n w = some a) : a ∈ atts n B ↔ ∃ i, i < count B ∧ item B i = w := by
  simp only [atts, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨i, hi, decode?_inj (hI.2 i hi).2 hs h hd⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨i, hi, by rw [h]; exact hd⟩

end

theorem decode?_of_lt {n : Nat} {w : Item} (h : w.val.toNat < n) : ∃ a, decode? n w = some a := by
  simp only [decode?, h, ↓reduceDIte]; exact ⟨_, rfl⟩

theorem decode?_eq_none {n : Nat} {w : Item} (h : n ≤ w.val.toNat) : decode? n w = none := by
  have : ¬ w.val.toNat < n := by omega
  simp only [decode?, this, ↓reduceDIte]

/-- The attestations of the store after `Store.onAttestation`, from the store a region stands for. -/
theorem atts_onAttestation {P : Params} {ACP : Type} (acp₀ : ACP) (B : List UInt8) (a : FG.Att P.n) :
    (Store.onAttestation (absStore (P := P) acp₀ B) a).atts =
      if a ∈ atts P.n B then atts P.n B else atts P.n B ++ [a] := by
  unfold Store.onAttestation
  by_cases h : a ∈ atts P.n B
  · have h' : a ∈ (absStore (P := P) acp₀ B).atts := h
    rw [ite_eq_left h', ite_eq_left h]; rfl
  · have h' : ¬ a ∈ (absStore (P := P) acp₀ B).atts := h
    rw [ite_eq_right h', ite_eq_right h]; rfl

/-- The store a region stands for is determined by the list it decodes to: if that list is the
`atts` of the store after `Store.onAttestation`, the region stands for that store. -/
theorem absStore_onAttestation {P : Params} {ACP : Type} (acp₀ : ACP) {B B' : List UInt8}
    {a : FG.Att P.n}
    (h : atts P.n B' = (Store.onAttestation (absStore (P := P) acp₀ B) a).atts) :
    absStore (P := P) acp₀ B' = Store.onAttestation (absStore acp₀ B) a := by
  rw [atts_onAttestation] at h
  unfold Store.onAttestation
  by_cases hm : a ∈ atts P.n B
  · have hm' : a ∈ (absStore (P := P) acp₀ B).atts := hm
    rw [ite_eq_left hm] at h
    rw [ite_eq_left hm']
    unfold absStore; rw [h]
  · have hm' : ¬ a ∈ (absStore (P := P) acp₀ B).atts := hm
    rw [ite_eq_right hm] at h
    rw [ite_eq_right hm']
    unfold absStore; rw [h]

end GoldilocksAsm
