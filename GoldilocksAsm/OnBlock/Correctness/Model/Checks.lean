module

public import GoldilocksAsm.Common.ConcreteState.Tree

/-! # The block procedure, step by step: what it decides

`OnBlock/Correctness/Model/` states what the procedure of the block handler does on the quadwords of
the concrete state and of the block argument, one step at a time, with no machine in sight;
`OnBlock/Correctness/Symbolic/` proves that the assembly does exactly that, and
`OnBlock/Correctness/ReadBack/` that the abstract value of the result is what `onBlockExecutable`
returns.

This file is the part that decides, before anything is written, and ties each decision to the
abstract specification: the checks of the argument (`ArgChecked`), the scan of the blocks
(`RootFresh`, `ParentFound`), the assertions of the state transition (`Asserted`), and the room for
the attestations of the block (`Room`). The walk up the tree is in `Common/ConcreteState/Tree.lean`
(`anc_treeTo_succ`). -/

@[expose] public section

namespace GoldilocksAsm

open Consensus.Goldilocks

/-! ## The checks of the procedure on its argument -/

/-- What the procedure of the block handler checks first, on the quadwords of the block argument `A`
and of the concrete state `B`: the number of attestations is at most `blockAttCapacity`, the
`proposer` is below `n`, there is a parent, the concrete state has room for one more block, and the
`val` of each of the attestations is below `n`. -/
def ArgChecked (n : Nat) (A B : List UInt8) : Prop :=
  argCount A ≤ blockAttCapacity ∧ argProposer A < n ∧ qwordAt A 1 ≠ 0#64 ∧
  blockCount B < blockCapacity ∧ ∀ i, i < argCount A → (argItem A i).val.toNat < n

/-- **The checks fail exactly when** the block carries more attestations than `blockAttCapacity`,
the argument does not have an abstract value, it has no parent, or the concrete state is full of
blocks. -/
theorem not_argChecked_iff {n : Nat} (A B : List UInt8) :
    ¬ ArgChecked n A B ↔
      (blockAttCapacity < argCount A ∨ absArg n A = none ∨ argParent A = none ∨
       blockCapacity ≤ blockCount B) := by
  have hp : argParent A = none ↔ qwordAt A 1 = 0#64 := by
    unfold argParent
    by_cases h : qwordAt A 1 = 0#64
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte, reduceCtorEq]
  rw [absArg_eq_none_iff, hp]
  constructor
  · intro h
    by_cases h1 : blockAttCapacity < argCount A
    · exact .inl h1
    by_cases h2 : n ≤ argProposer A
    · exact .inr (.inl (.inl h2))
    by_cases h3 : qwordAt A 1 = 0#64
    · exact .inr (.inr (.inl h3))
    by_cases h4 : blockCapacity ≤ blockCount B
    · exact .inr (.inr (.inr h4))
    by_cases h5 : ∃ i, i < argCount A ∧ i < blockAttCapacity ∧ n ≤ (argItem A i).val.toNat
    · exact .inr (.inl (.inr h5))
    refine absurd ⟨by omega, by omega, h3, by omega, fun i hi => ?_⟩ h
    refine Nat.lt_of_not_le fun hge => h5 ⟨i, hi, by omega, hge⟩
  · rintro (h | (h | ⟨i, hi, -, hge⟩) | h | h) ⟨c1, c2, c3, c4, c5⟩
    · omega
    · omega
    · have := c5 i hi; omega
    · exact c3 h
    · omega

/-! ## The scan of the procedure over the blocks of the concrete state -/

/-- No block of the concrete state `B` has the `root` of the block argument `A`. -/
def RootFresh (A B : List UInt8) : Prop :=
  ∀ i, i < blockCount B → qwordAt B (blockAt i) ≠ qwordAt A 0

/-- The block at index `i` of the concrete state `B` has the root that is the `parent` of the block
argument `A`. -/
def ParentFound (A B : List UInt8) (i : Nat) : Prop :=
  i < blockCount B ∧ qwordAt B (blockAt i) = qwordAt A 2

/-- The roots of the tree of a concrete state are the first quadwords of its blocks. -/
theorem mem_roots_iff (B : List UInt8) (x : BitVec 64) :
    x.toNat ∈ (tree B).map Prod.fst ↔ ∃ i, i < blockCount B ∧ qwordAt B (blockAt i) = x := by
  simp only [tree, blockRoot, List.map_reverse, List.map_map, List.mem_reverse, List.mem_map,
    List.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨i, hi, BitVec.eq_of_toNat_eq h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨i, hi, by rw [h]⟩

/-- **The root is new exactly when** the tree of the concrete state has no block with the `root` of
the argument. -/
theorem rootFresh_iff (A B : List UInt8) : RootFresh A B ↔ argRoot A ∉ (tree B).map Prod.fst := by
  unfold argRoot
  rw [mem_roots_iff]
  constructor
  · rintro h ⟨i, hi, e⟩
    exact h i hi e
  · intro h i hi e
    exact h ⟨i, hi, e⟩

/-- **A parent is found exactly when** the tree of the concrete state has a block whose root is the
`parent` quadword of the argument. -/
theorem parentFound_iff (A B : List UInt8) :
    (∃ i, ParentFound A B i) ↔ (qwordAt A 2).toNat ∈ (tree B).map Prod.fst :=
  (mem_roots_iff B (qwordAt A 2)).symm

/-! ## The assertions of the state transition -/

/-- What the procedure checks on one attestation the block carries, on the quadwords of the item at
the quadword `m` of the block argument `A` and of the chain state at the quadword `c` of the
concrete state `B`: `h` is not 0; a finality pair is below `h`; and the attestation names the entry
of the chain state (`h` and `Th`), or it is an older vote whose finality pair is the pending
pair. -/
def AttAsserted (A B : List UInt8) (c m : Nat) : Prop :=
  qwordAt A (m + 1) ≠ 0#64 ∧
  ((qwordAt A (m + 3)).toNat / 2 % 2 = 1 → (qwordAt A (m + 4)).toNat < (qwordAt A (m + 1)).toNat) ∧
  ((qwordAt A (m + 1) = qwordAt B (c + 2) ∧ qwordAt A (m + 2) = qwordAt B (c + 3)) ∨
   ((qwordAt A (m + 3)).toNat / 2 % 2 = 1 ∧
    (qwordAt A (m + 1)).toNat < (qwordAt B (c + 2)).toNat ∧ qwordAt B (c + 9) ≠ 0#64 ∧
    qwordAt A (m + 4) = qwordAt B (c + 10) ∧ qwordAt A (m + 5) = qwordAt B (c + 11)))

/-- What the procedure checks before the state transition from the chain state of the block at index
`i` of the concrete state `B`, for the block argument `A`: the `slot` of the argument is after the
slot of the chain state, and each attestation the argument carries passes `AttAsserted`. -/
def Asserted (A B : List UInt8) (i : Nat) : Prop :=
  (qwordAt B (blockAt i + 4)).toNat < (qwordAt A 3).toNat ∧
  ∀ k, k < argCount A → AttAsserted A B (blockAt i + 3) (6 + 6 * k)

/-- **The check on one attestation is the assertion of the state transition**: for the abstract
value of an item, it holds exactly when the attestation is well formed and valid against the chain
state. -/
theorem attAsserted_iff {n : Nat} (A B : List UInt8) (c k : Nat) {a : FG.Att n}
    (h : absItem? n (argItem A k) = some a) :
    AttAsserted A B c (6 + 6 * k) ↔ a.WellFormed ∧ (chainAt n B c).validAtt a := by
  unfold absItem? at h
  by_cases hv : (argItem A k).val.toNat < n
  · simp only [hv, ↓reduceDIte, Option.some.injEq] at h
    subst h
    have h0 : qwordAt A (6 + 6 * k + 1) ≠ 0#64 ↔ 1 ≤ (qwordAt A (6 + 6 * k + 1)).toNat := by
      rw [Ne, ← BitVec.toNat_inj]
      simp only [show (0#64).toNat = 0 from rfl]
      omega
    simp only [AttAsserted, FG.Att.WellFormed, FG.ChainState.validAtt, chainAt, argItem, itemAt, h0,
      ← BitVec.toNat_inj (x := qwordAt A _)]
    by_cases hp : (qwordAt A (6 + 6 * k + 3)).toNat / 2 % 2 = 1
    · by_cases hz : qwordAt B (c + 9) = 0#64
      · simp [hp, hz, and_assoc]
      · simp [hp, hz, and_assoc]
        intro _ hlt
        constructor
        · rintro (h | ⟨h1, h2, h3⟩)
          · exact .inl h
          · exact .inr ⟨h2, h3, hlt, h1⟩
        · rintro (h | ⟨h2, h3, -, h1⟩)
          · exact .inl h
          · exact .inr ⟨h1, h2, h3⟩
    · simp [hp]
  · simp only [hv, ↓reduceDIte, reduceCtorEq] at h

/-! ## The room for the attestations of the block

`Store.addAtts` adds each attestation of the block that the store does not have yet, once. The
procedure counts those before it writes anything: for each item of the argument it looks for the
same attestation among the items of the concrete state and among the earlier items of the
argument. -/

/-- Two items stand for the same attestation, as the procedure compares their quadwords: `val`, `h`
and `T` are equal, the two low bits of the flags are equal, and when the first has a finality pair
the pairs are equal. -/
def SameItem (x y : Item) : Prop :=
  x.val = y.val ∧ x.h = y.h ∧ x.T = y.T ∧ (x.flags ^^^ y.flags) &&& 3#64 = 0#64 ∧
  (x.flags.toNat / 2 % 2 = 1 → x.f1 = y.f1 ∧ x.f2 = y.f2)

/-- The two low bits of the flags of two items, as `xor` and `test` with 3 read them: the
conjunction is zero exactly when the bits agree. -/
theorem xor_and_three (x y : BitVec 64) : (x ^^^ y) &&& 3#64 = 0#64 ↔
    x.toNat % 4 = y.toNat % 4 := by
  have e : (x ^^^ y) &&& 3#64 = (x &&& 3#64) ^^^ (y &&& 3#64) := by
    ext i; simp [Bool.and_xor_distrib_right]
  rw [e, BitVec.xor_eq_zero_iff, ← BitVec.toNat_inj, toNat_and_three, toNat_and_three]

/-- **Two items are the same exactly when** they have the same abstract value. -/
theorem sameItem_iff {n : Nat} {x y : Item} {a b : FG.Att n} (hx : absItem? n x = some a)
    (hy : absItem? n y = some b) : SameItem x y ↔ a = b := by
  unfold absItem? at hx hy
  by_cases hvx : x.val.toNat < n
  · by_cases hvy : y.val.toNat < n
    · simp only [hvx, hvy, ↓reduceDIte, Option.some.injEq] at hx hy
      subst hx hy
      simp only [SameItem, xor_and_three]
      simp only [FG.Att.mk.injEq, Fin.mk.injEq, decide_eq_decide, ← BitVec.toNat_inj]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        refine ⟨h1, h2, h3, by omega, ?_⟩
        by_cases p : x.flags.toNat / 2 % 2 = 1
        · have p' : y.flags.toNat / 2 % 2 = 1 := by omega
          simp only [p, p', ↓reduceIte, h5 p]
        · have p' : ¬ y.flags.toNat / 2 % 2 = 1 := by omega
          simp only [p, p', ↓reduceIte]
      · rintro ⟨h1, h2, h3, h4, h5⟩
        by_cases p : x.flags.toNat / 2 % 2 = 1
        · by_cases p' : y.flags.toNat / 2 % 2 = 1
          · simp only [p, p', ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h5
            exact ⟨h1, h2, h3, by omega, fun _ => h5⟩
          · simp only [p, p', ↓reduceIte, reduceCtorEq] at h5
        · by_cases p' : y.flags.toNat / 2 % 2 = 1
          · simp only [p, p', ↓reduceIte, reduceCtorEq] at h5
          · exact ⟨h1, h2, h3, by omega, fun h => absurd h p⟩
    · simp only [hvy, ↓reduceDIte, reduceCtorEq] at hy
  · simp only [hvx, ↓reduceDIte, reduceCtorEq] at hx

instance (x y : Item) : Decidable (SameItem x y) := by unfold SameItem; infer_instance

/-- The attestation at index `k` of the block argument `A` is new: no item of the concrete state `B`
and no earlier item of the argument stands for the same attestation. -/
def NewAt (A B : List UInt8) (k : Nat) : Prop :=
  (∀ i, i < attCount B → ¬ SameItem (argItem A k) (attItem B i)) ∧
  ∀ j, j < k → ¬ SameItem (argItem A k) (argItem A j)

instance (A B : List UInt8) (k : Nat) : Decidable (NewAt A B k) := by unfold NewAt; infer_instance

/-- The number of new attestations among the first `k` of the block argument `A`. -/
def newCount (A B : List UInt8) : Nat → Nat
  | 0 => 0
  | k + 1 => newCount A B k + if NewAt A B k then 1 else 0

/-- At most `k` of the first `k` attestations are new. -/
theorem newCount_le (A B : List UInt8) : ∀ k, newCount A B k ≤ k
  | 0 => Nat.le_refl 0
  | k + 1 => by
    have := newCount_le A B k
    unfold newCount
    by_cases c : NewAt A B k
    · rw [ite_eq_left c]; omega
    · rw [ite_eq_right c]; omega

/-- The concrete state `B` has room for the attestations of the block argument `A`: its attestations
and the new ones of the argument are at most `attCapacity`. -/
def Room (A B : List UInt8) : Prop := attCount B + newCount A B (argCount A) ≤ attCapacity

/-- An attestation is in the list `addList` gives exactly when it was added or was there. -/
theorem mem_addList {n : Nat} (x : FG.Att n) :
    ∀ l acc : List (FG.Att n), x ∈ addList l acc ↔ x ∈ l ∨ x ∈ acc
  | [], acc => by simp only [addList, List.foldl_nil, List.not_mem_nil, false_or]
  | y :: l, acc => by
    have ih := mem_addList x l (if y ∈ acc then acc else acc ++ [y])
    have e : addList (y :: l) acc = addList l (if y ∈ acc then acc else acc ++ [y]) := rfl
    rw [e, ih, List.mem_cons]
    by_cases c : y ∈ acc
    · rw [ite_eq_left c]
      constructor
      · rintro (h | h)
        · exact .inl (.inr h)
        · exact .inr h
      · rintro ((h | h) | h)
        · exact .inr (h ▸ c)
        · exact .inl h
        · exact .inr h
    · rw [ite_eq_right c, List.mem_append, List.mem_singleton]
      constructor
      · rintro (h | h | h)
        · exact .inl (.inr h)
        · exact .inr h
        · exact .inl (.inl h)
      · rintro ((h | h) | h)
        · exact .inr (.inr h)
        · exact .inl h
        · exact .inr (.inl h)

/-- `addList` with one more attestation at the end. -/
theorem addList_concat {n : Nat} (l acc : List (FG.Att n)) (x : FG.Att n) :
    addList (l ++ [x]) acc = if x ∈ addList l acc then addList l acc else addList l acc ++ [x] := by
  unfold addList
  rw [List.foldl_append]
  rfl

/-- A list of `c` values that are all there has length `c`. -/
theorem length_filterMap_range {α : Type} (f : Nat → Option α) :
    ∀ c, (∀ i, i < c → ∃ a, f i = some a) → ((List.range c).filterMap f).length = c
  | 0, _ => rfl
  | c + 1, h => by
    obtain ⟨a, ha⟩ := h c (Nat.lt_succ_self c)
    rw [List.range_succ, List.filterMap_append, List.length_append,
      length_filterMap_range f c fun i hi => h i (Nat.lt_succ_of_lt hi)]
    simp only [List.filterMap_cons, List.filterMap_nil, ha, List.length_singleton]

/-- Under the representation invariant, the abstract value of a concrete state has as many
attestations as its count. -/
theorem length_atts {n : Nat} {B : List UInt8} (hI : Inv n B) : (atts n B).length = attCount B :=
  length_filterMap_range _ _ fun i hi => absItem?_of_lt (hI.items i hi).1

/-- **The count of the procedure is the length of the list after the block**: the attestations of
the concrete state with those of the block added are as many as the count of the concrete state and
the new attestations of the argument. -/
theorem length_addList {n : Nat} {A B : List UInt8} {a : BlockArg n} (hI : Inv n B)
    (hd : absArg n A = some a) (hc : argCount A ≤ blockAttCapacity) :
    (addList a.atts (atts n B)).length = attCount B + newCount A B (argCount A) := by
  have hf := (absArg_eq_some hd).2.2.2.2
  have hlen : a.atts.length = argCount A := by rw [length_atts_of_absArg hd]; omega
  have hlen' : (argItems A).length = argCount A := by rw [hf.length_eq, hlen]
  have hget : ∀ k (hk : k < argCount A),
      absItem? n (argItem A k) = some (a.atts[k]'(by omega)) := by
    intro k hk
    have h := hf.get (i := k) (by omega) (by omega)
    simpa only [argItems, List.get_eq_getElem, List.getElem_map, List.getElem_range] using h
  have key : ∀ k (hk : k ≤ argCount A),
      (addList (a.atts.take k) (atts n B)).length = attCount B + newCount A B k := by
    intro k
    induction k with
    | zero => intro _; simp only [List.take_zero, addList, List.foldl_nil, newCount,
      length_atts hI, Nat.add_zero]
    | succ k ih =>
      intro hk
      have hk' : k < a.atts.length := by omega
      have hx := hget k (by omega)
      rw [← List.take_append_getElem hk', addList_concat]
      have hmem := mem_addList a.atts[k] (a.atts.take k) (atts n B)
      have hnew : NewAt A B k ↔ ¬ (a.atts[k] ∈ a.atts.take k ∨ a.atts[k] ∈ atts n B) := by
        constructor
        · rintro ⟨h1, h2⟩ (h | h)
          · obtain ⟨j, hj, e⟩ := List.mem_take_iff_getElem.1 h
            have hj' : j < k := by omega
            exact h2 j hj' ((sameItem_iff hx (hget j (by omega))).2 e.symm)
          · simp only [atts, List.mem_filterMap, List.mem_range] at h
            obtain ⟨i, hi, e⟩ := h
            exact h1 i hi ((sameItem_iff hx e).2 rfl)
        · intro h
          refine ⟨fun i hi hs => h (.inr ?_), fun j hj hs => h (.inl ?_)⟩
          · obtain ⟨b, hb⟩ := absItem?_of_lt (hI.items i hi).1 (n := n)
            have := (sameItem_iff hx hb).1 hs
            simp only [atts, List.mem_filterMap, List.mem_range]
            exact ⟨i, hi, this ▸ hb⟩
          · have := (sameItem_iff hx (hget j (by omega))).1 hs
            exact List.mem_take_iff_getElem.2 ⟨j, by omega, this.symm⟩
      by_cases c : NewAt A B k
      · rw [ite_eq_right fun h => hnew.1 c (hmem.1 h), List.length_append, ih (by omega),
          List.length_singleton]
        simp only [newCount, c, ↓reduceIte, Nat.add_assoc]
      · rw [ite_eq_left (hmem.2 (Classical.not_not.1 fun h => c (hnew.2 h))), ih (by omega)]
        simp only [newCount, c, ↓reduceIte, Nat.add_zero]
  have := key (argCount A) (Nat.le_refl _)
  rwa [show a.atts.take (argCount A) = a.atts from hlen ▸ List.take_length] at this

/-- **The concrete state has room exactly when** the attestations of the concrete state with those
of the block added are at most `attCapacity`. -/
theorem room_iff {n : Nat} {A B : List UInt8} {a : BlockArg n} (hI : Inv n B)
    (hd : absArg n A = some a) (hc : argCount A ≤ blockAttCapacity) :
    Room A B ↔ (addList a.atts (atts n B)).length ≤ attCapacity := by
  unfold Room
  rw [length_addList hI hd hc]

end GoldilocksAsm
