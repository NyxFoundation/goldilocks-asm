module

public import GoldilocksAsm.Common.Layout
public import GoldilocksAsm.Common.Machine.Items
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers

/-! # Concrete states, and reading them as attestations

A concrete state is memory of `stateQwords` quadwords (`Common/Layout.lean`). It begins with its
attestations: one quadword holding the number of items, then `attCapacity` items of six quadwords.
The rest (`rest`) holds the blocks, the roots of `F` and `J`, `hj` and `hmax`. This file reads the
quadwords of the attestations as values of the abstract specification (`absItem?`, `atts`), states
the representation invariant (`Inv`), and proves the facts about them that do not depend on the
machine: the stored form of an item has the same abstract value, two stored items with the same
abstract value are equal, and appending an item appends its attestation and leaves the rest of the
concrete state as it was. Of the blocks it reads here only what the representation invariant needs:
their number, and the `root` and `parent` of each (`tree`). -/

@[expose] public section

namespace GoldilocksAsm

open Consensus.Goldilocks

/-- The size of a concrete state in bytes. -/
def stateBytes : Nat := 8 * stateQwords

/-- The contents of a concrete state: a block of `stateBytes` bytes. -/
structure ConcreteState where
  /-- The bytes, in the order of their addresses. -/
  bytes : List UInt8
  size : bytes.length = stateBytes

/-- The rest of a concrete state: everything that follows its attestations, that is the number of
blocks, the roots of `F` and `J`, `hj`, `hmax`, the blocks, their metadata, and the parts of `Λ` and
`𝒜`. -/
def rest (B : List UInt8) : List UInt8 := B.drop (8 * attQwords)

/-- The number of items of a concrete state: its first quadword. A concrete state with as many items
as `attCapacity` is full. -/
def attCount (B : List UInt8) : Nat := (qwordAt B 0).toNat

/-- The item at index `i` of a concrete state. -/
def attItem (B : List UInt8) (i : Nat) : Item := itemAt B (1 + 6 * i)

/-- The abstraction function of an item: the attestation that six quadwords stand for. There is none
when `val` is not below `n`. Bit 0 of the flags is the timeout, bit 1 says whether there is a
finality pair; the other bits of the flags, and the quadwords of an absent pair, are not read. -/
def absItem? (n : Nat) (w : Item) : Option (FG.Att n) :=
  if h : w.val.toNat < n then
    some { val := ⟨w.val.toNat, h⟩, h := w.h.toNat, T := w.T.toNat,
           timeout := decide (w.flags.toNat % 2 = 1),
           fin := if w.flags.toNat / 2 % 2 = 1 then some (w.f1.toNat, w.f2.toNat) else none }
  else none

/-- The abstract value of the attestations of a concrete state: its items, from the first, as many
as its count. -/
def atts (n : Nat) (B : List UInt8) : List (FG.Att n) :=
  (List.range (attCount B)).filterMap fun i => absItem? n (attItem B i)

/-! ## The blocks of a concrete state -/

/-- The number of blocks of a concrete state. -/
def blockCount (B : List UInt8) : Nat := (qwordAt B attQwords).toNat

/-- The index of the first quadword of the block at index `i` of a concrete state. -/
def blockAt (i : Nat) : Nat := attQwords + 5 + blockQwords * i

theorem blockAt_eq (i : Nat) : blockAt i = 102 + 49167 * i := rfl

/-- The `root` of the block at index `i` of a concrete state. -/
def blockRoot (B : List UInt8) (i : Nat) : Nat := (qwordAt B (blockAt i)).toNat

/-- The `parent` of the block at index `i` of a concrete state: none when the quadword that says
whether there is one is zero. -/
def blockParent (B : List UInt8) (i : Nat) : Option Nat :=
  if qwordAt B (blockAt i + 1) = 0#64 then none else some (qwordAt B (blockAt i + 2)).toNat

/-- The tree of a concrete state: the `root` and the `parent` of each of its blocks, the newest
first. -/
def tree (B : List UInt8) : List (Nat × Option Nat) :=
  ((List.range (blockCount B)).map fun i => (blockRoot B i, blockParent B i)).reverse

/-- A tree, the newest block first, in which no two blocks have the same `root` and the `parent`
of each block is the `root` of an older one. -/
def ParentsFirst : List (Nat × Option Nat) → Prop
  | [] => True
  | (r, p) :: l => r ∉ l.map Prod.fst ∧ (∀ q, p = some q → q ∈ l.map Prod.fst) ∧ ParentsFirst l

/-! ## The representation invariant -/

/-- The quadwords of the set of validators that starts at the quadword `j` of `X` have no bit set
for an index that is not below `n`. -/
def Within (n : Nat) (X : List UInt8) (j : Nat) : Prop :=
  ∀ d, d < setQwords → ∀ b, b < 64 → (qwordAt X (j + d)).getLsbD b = true → 64 * d + b < n

/-- The bits of the three sets of the chain state at the quadword `c` of `X` are within the
validators. -/
def SetsWithin (n : Nat) (X : List UInt8) (c : Nat) : Prop :=
  Within n X (c + 12) ∧ Within n X (c + 12 + setQwords) ∧ Within n X (c + 12 + 2 * setQwords)

/-- **The representation invariant**: a condition on the contents of a concrete state alone, which
the initial concrete state satisfies and the procedures of the two handlers of the FG store keep. -/
structure Inv (n : Nat) (B : List UInt8) : Prop where
  /-- The number of attestations is at most the capacity. -/
  attCount_le : attCount B ≤ attCapacity
  /-- Each attestation has its `val` below `n` and is in the stored form. -/
  items : ∀ i, i < attCount B → (attItem B i).val.toNat < n ∧ (attItem B i).norm = attItem B i
  /-- The number of blocks is at most the capacity for blocks. -/
  blockCount_le : blockCount B ≤ blockCapacity
  /-- No two blocks have the same `root`, and the `parent` of each block is the `root` of an older
  one. -/
  parentsFirst : ParentsFirst (tree B)
  /-- In the chain state of each block, the sets have no bit set for an index that is not below
  `n`, and the height `h` is at most one more than the index of the block. -/
  chains : ∀ i, i < blockCount B →
    SetsWithin n B (blockAt i + 3) ∧ (qwordAt B (blockAt i + 3 + 2)).toNat ≤ i + 1

/-- A store whose `atts` is the abstract value of the attestations of a concrete state: the initial
store with that list as its attestations. The specification of the procedure (`onAttestation_spec`)
is stated with it. -/
def absStore {P : Params} {ACP : Type} (acp₀ : ACP) (B : List UInt8) : Store P ACP :=
  { Store.init acp₀ with atts := atts P.n B }

/-! ## The flags of an item -/

theorem toNat_and_three (f : BitVec 64) : (f &&& 3#64).toNat = f.toNat % 4 := by
  have h : (3#64).toNat = 2 ^ 2 - 1 := rfl
  rw [BitVec.toNat_and, h, Nat.and_two_pow_sub_one_eq_mod]

/-- Bit 1 of the flags, as `test` with 2 reads it: the conjunction is zero exactly when the bit is
not set. -/
theorem and_two_eq_zero_iff (f : BitVec 64) : f &&& 2#64 = 0#64 ↔ ¬ f.toNat / 2 % 2 = 1 := by
  have h : (2#64).toNat = 2 ^ 1 := rfl
  have ht : f.toNat.testBit 1 = decide (f.toNat / 2 % 2 = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
  rw [← BitVec.toNat_inj, BitVec.toNat_and, h, show (0#64).toNat = 0 from rfl]
  constructor
  · intro h0 e
    have := congrArg (fun y => y.testBit 1) h0
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit, ht, e] at this
    simp at this
  · intro e
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hi : 1 = i
    · subst hi; simp [ht, e]
    · simp [hi]

theorem flags_cases (g : BitVec 64) (h : g.toNat < 4) :
    g = 0#64 ∨ g = 1#64 ∨ g = 2#64 ∨ g = 3#64 := by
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
  rcases flags_cases _ hlt with h | h | h | h <;> rw [h] at h4 ⊢
  · have e : ¬ f.toNat / 2 % 2 = 1 := by have : (0#64).toNat = 0 := rfl; omega
    rw [ite_eq_right e]; rfl
  · have e : ¬ f.toNat / 2 % 2 = 1 := by have : (1#64).toNat = 1 := rfl; omega
    rw [ite_eq_right e]; rfl
  · have e : f.toNat / 2 % 2 = 1 := by have : (2#64).toNat = 2 := rfl; omega
    rw [ite_eq_left e]; rfl
  · have e : f.toNat / 2 % 2 = 1 := by have : (3#64).toNat = 3 := rfl; omega
    rw [ite_eq_left e]; rfl

/-! ## The stored form -/

theorem absItem?_norm (n : Nat) (w : Item) : absItem? n w.norm = absItem? n w := by
  have h2 : w.flags.toNat % 4 % 2 = w.flags.toNat % 2 := by omega
  have h3 : w.flags.toNat % 4 / 2 % 2 = w.flags.toNat / 2 % 2 := by omega
  simp only [absItem?, Item.norm, toNat_and_three, npair_eq, h2, h3]
  by_cases hv : w.val.toNat < n
  · simp only [hv, ↓reduceDIte]
    by_cases hp : w.flags.toNat / 2 % 2 = 1
    · simp only [hp, ↓reduceIte]
    · simp only [hp, ↓reduceIte]
  · simp only [hv, ↓reduceDIte]

theorem norm_norm (w : Item) : w.norm.norm = w.norm := by
  have h3 : w.flags.toNat % 4 / 2 % 2 = w.flags.toNat / 2 % 2 := by omega
  have ha : w.flags &&& 3#64 &&& 3#64 = w.flags &&& 3#64 := by
    rw [BitVec.and_assoc, BitVec.and_self]
  simp only [Item.norm, npair_eq, toNat_and_three, h3, ha]
  by_cases hp : w.flags.toNat / 2 % 2 = 1
  · simp only [hp, ↓reduceIte]
  · simp only [hp, ↓reduceIte]

/-- Two items in the stored form with the same abstract value are the same six quadwords. -/
theorem absItem?_inj {n : Nat} {w₁ w₂ : Item} {a : FG.Att n} (s₁ : w₁.norm = w₁) (s₂ : w₂.norm = w₂)
    (d₁ : absItem? n w₁ = some a) (d₂ : absItem? n w₂ = some a) : w₁ = w₂ := by
  obtain ⟨v₁, h₁, T₁, g₁, x₁, y₁⟩ := w₁
  obtain ⟨v₂, h₂, T₂, g₂, x₂, y₂⟩ := w₂
  simp only [Item.norm, Item.mk.injEq, true_and, npair_eq] at s₁ s₂
  obtain ⟨sg₁, sx₁, sy₁⟩ := s₁
  obtain ⟨sg₂, sx₂, sy₂⟩ := s₂
  have lt₁ : g₁.toNat < 4 := by have := toNat_and_three g₁; rw [sg₁] at this; omega
  have lt₂ : g₂.toNat < 4 := by have := toNat_and_three g₂; rw [sg₂] at this; omega
  simp only [absItem?] at d₁ d₂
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

/-! ## The rest of a concrete state -/

/-- Two concrete states with the same rest have the same quadwords after the attestations. -/
theorem qwordAt_of_rest {B B' : List UInt8} (h : rest B' = rest B) {j : Nat} (hj : attQwords ≤ j) :
    qwordAt B' j = qwordAt B j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  have e : ∀ X : List UInt8, X.drop (8 * (attQwords + k)) = (rest X).drop (8 * k) := by
    intro X; rw [rest, List.drop_drop, Nat.mul_add]
  rw [qwordAt, qwordAt, e, e, h]

theorem le_blockAt (i k : Nat) : attQwords ≤ blockAt i + k := by
  unfold blockAt
  exact Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

theorem blockCount_of_rest {B B' : List UInt8} (h : rest B' = rest B) :
    blockCount B' = blockCount B := by
  unfold blockCount; rw [qwordAt_of_rest h (Nat.le_refl _)]

theorem blockRoot_of_rest {B B' : List UInt8} (h : rest B' = rest B) (i : Nat) :
    blockRoot B' i = blockRoot B i := by
  unfold blockRoot; rw [qwordAt_of_rest h (j := blockAt i) (le_blockAt i 0)]

theorem blockParent_of_rest {B B' : List UInt8} (h : rest B' = rest B) (i : Nat) :
    blockParent B' i = blockParent B i := by
  unfold blockParent; rw [qwordAt_of_rest h (le_blockAt i 1), qwordAt_of_rest h (le_blockAt i 2)]

/-- Two concrete states with the same rest have the same tree. -/
theorem tree_of_rest {B B' : List UInt8} (h : rest B' = rest B) : tree B' = tree B := by
  unfold tree
  rw [blockCount_of_rest h]
  simp only [blockRoot_of_rest h, blockParent_of_rest h]

/-! ## Appending an item -/

/-- The concrete state `B` with the item `w` appended: `w` written after the last item, and the
count raised by one. -/
def appendAtt (B : List UInt8) (w : Item) : List UInt8 :=
  setQword (putItem B (1 + 6 * attCount B) w) 0 (qwordAt B 0 + 1#64)

section
variable {B : List UInt8} (w : Item)

theorem length_appendAtt (hB : B.length = stateBytes) (hc : attCount B < attCapacity) :
    (appendAtt B w).length = B.length := by
  have h1 : stateBytes = 6310912 := rfl
  have h2 : attCapacity = 16 := rfl
  have hp := length_putItem (j := 1 + 6 * attCount B) w (B := B) (by omega)
  rw [appendAtt, length_setQword _ (by omega), hp]

theorem rest_appendAtt (hB : B.length = stateBytes) (hc : attCount B < attCapacity) :
    rest (appendAtt B w) = rest B := by
  have h1 : stateBytes = 6310912 := rfl
  have h2 : attCapacity = 16 := rfl
  have h3 : attQwords = 97 := rfl
  have hp := length_putItem (j := 1 + 6 * attCount B) w (B := B) (by omega)
  rw [rest, rest, h3, appendAtt, drop_setQword _ (by omega) (by omega),
    drop_putItem w (by omega) (by omega)]

theorem attCount_appendAtt (hB : B.length = stateBytes) (hc : attCount B < attCapacity) :
    attCount (appendAtt B w) = attCount B + 1 := by
  have h1 : stateBytes = 6310912 := rfl
  have h2 : attCapacity = 16 := rfl
  have hp := length_putItem (j := 1 + 6 * attCount B) w (B := B) (by omega)
  rw [attCount, appendAtt, qwordAt_setQword_self _ (by omega), BitVec.toNat_add]
  have : (1#64).toNat = 1 := rfl
  rw [this]
  unfold attCount at hc ⊢
  omega

theorem attItem_appendAtt_lt {i : Nat} (hB : B.length = stateBytes) (hc : attCount B < attCapacity)
    (hi : i < attCount B) : attItem (appendAtt B w) i = attItem B i := by
  have h1 : stateBytes = 6310912 := rfl
  have h2 : attCapacity = 16 := rfl
  have hp := length_putItem (j := 1 + 6 * attCount B) w (B := B) (by omega)
  refine itemAt_congr fun k hk => ?_
  rw [appendAtt, qwordAt_setQword_ne _ (by omega) (by omega),
    qwordAt_putItem_ne w (by omega) (by omega)]

theorem attItem_appendAtt_self (hB : B.length = stateBytes) (hc : attCount B < attCapacity) :
    attItem (appendAtt B w) (attCount B) = w := by
  have h1 : stateBytes = 6310912 := rfl
  have h2 : attCapacity = 16 := rfl
  have hp := length_putItem (j := 1 + 6 * attCount B) w (B := B) (by omega)
  have e : itemAt (appendAtt B w) (1 + 6 * attCount B) = itemAt (putItem B (1 + 6 * attCount B) w)
    (1 + 6 * attCount B) := by
    refine itemAt_congr fun k hk => ?_
    rw [appendAtt, qwordAt_setQword_ne _ (by omega) (by omega)]
  rw [attItem, e, itemAt_putItem w (by omega)]

theorem atts_appendAtt {n : Nat} {a : FG.Att n} (hB : B.length = stateBytes)
    (hc : attCount B < attCapacity)
    (hd : absItem? n w = some a) : atts n (appendAtt B w) = atts n B ++ [a] := by
  rw [atts, attCount_appendAtt w hB hc, List.range_succ, List.filterMap_append]
  congr 1
  · refine List.filterMap_congr fun i hi => ?_
    rw [attItem_appendAtt_lt w hB hc (List.mem_range.1 hi)]
  · simp only [List.filterMap_cons, List.filterMap_nil, attItem_appendAtt_self w hB hc, hd]

theorem Inv_appendAtt {n : Nat} (hB : B.length = stateBytes) (hc : attCount B < attCapacity)
    (hI : Inv n B) (hv : w.val.toNat < n) (hs : w.norm = w) : Inv n (appendAtt B w) := by
  have hr := rest_appendAtt w hB hc
  refine ⟨by rw [attCount_appendAtt w hB hc]; omega, fun i hi => ?_,
    by rw [blockCount_of_rest hr]; exact hI.blockCount_le,
    by rw [tree_of_rest hr]; exact hI.parentsFirst,
    fun i hi => ?_⟩
  · rw [attCount_appendAtt w hB hc] at hi
    by_cases h : i < attCount B
    · rw [attItem_appendAtt_lt w hB hc h]; exact hI.items i h
    · have : i = attCount B := by omega
      subst this
      rw [attItem_appendAtt_self w hB hc]; exact ⟨hv, hs⟩
  · rw [blockCount_of_rest hr] at hi
    have q : ∀ k, blockAt i ≤ k → qwordAt (appendAtt B w) k = qwordAt B k := fun k hk =>
      qwordAt_of_rest hr (Nat.le_trans (le_blockAt i 0) hk)
    have hw : ∀ j, blockAt i ≤ j → Within n B j → Within n (appendAtt B w) j :=
      fun j hj h d hd b hb hbit => h d hd b hb (by rwa [q _ (by omega)] at hbit)
    obtain ⟨⟨s1, s2, s3⟩, hh⟩ := hI.chains i hi
    exact ⟨⟨hw _ (by omega) s1, hw _ (by omega) s2, hw _ (by omega) s3⟩,
      by rw [q _ (by omega)]; exact hh⟩

/-- Under the representation invariant, an attestation is in the abstract value of the attestations
of a concrete state exactly when one of the items is the stored form of quadwords whose abstract
value it is. -/
theorem mem_atts_iff {n : Nat} {a : FG.Att n} (hI : Inv n B) (hs : w.norm = w)
    (hd : absItem? n w = some a) : a ∈ atts n B ↔ ∃ i, i < attCount B ∧ attItem B i = w := by
  simp only [atts, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨i, hi, absItem?_inj (hI.items i hi).2 hs h hd⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨i, hi, by rw [h]; exact hd⟩

end

theorem absItem?_of_lt {n : Nat} {w : Item} (h : w.val.toNat < n) : ∃ a, absItem? n w = some a := by
  simp only [absItem?, h, ↓reduceDIte]; exact ⟨_, rfl⟩

theorem absItem?_eq_none {n : Nat} {w : Item} (h : n ≤ w.val.toNat) : absItem? n w = none := by
  have : ¬ w.val.toNat < n := by omega
  simp only [absItem?, this, ↓reduceDIte]

/-- The attestations of the store after `Store.onAttestation`, from the store `absStore` gives. -/
theorem atts_onAttestation {P : Params} {ACP : Type} (acp₀ : ACP) (B : List UInt8)
    (a : FG.Att P.n) :
    (Store.onAttestation (absStore (P := P) acp₀ B) a).atts =
      if a ∈ atts P.n B then atts P.n B else atts P.n B ++ [a] := by
  unfold Store.onAttestation
  by_cases h : a ∈ atts P.n B
  · have h' : a ∈ (absStore (P := P) acp₀ B).atts := h
    rw [ite_eq_left h', ite_eq_left h]; rfl
  · have h' : ¬ a ∈ (absStore (P := P) acp₀ B).atts := h
    rw [ite_eq_right h', ite_eq_right h]; rfl

end GoldilocksAsm
