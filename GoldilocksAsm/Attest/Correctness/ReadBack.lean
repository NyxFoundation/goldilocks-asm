module

public import GoldilocksAsm.Attest.Correctness.Model
public import GoldilocksAsm.Common.ConcreteState.RecordPart

/-! # The part of `Λ` after the writes of the attestation duty, read back

The procedure of the attestation duty writes quadwords of the part of `Λ` alone. `RecordOnly` says
so, and `absNodeValue_of_record` and `InvNode.of_record` that then only the heights of the record
can read differently, and that the representation invariant is kept when the numbers of items are
within the capacities. The rest of the file reads back what the procedure writes: a new item
(`newHeightState`), the height pair in one item (`voteTargetState`, `voteTimeoutState`) and the
finality pair in one item (`lockState`). Nothing here depends on the machine. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-! ## A change of the part of `Λ` alone -/

/-- The bytes `X` are those of the concrete state `B` but for the part of `Λ`. -/
def RecordOnly (B X : List UInt8) : Prop :=
  X.length = stateBytes ∧ ∀ j, j < recordAt ∨ acAt ≤ j → qwordAt X j = qwordAt B j

section
variable {n : Nat} {B X Y : List UInt8}

theorem RecordOnly.refl (hB : B.length = stateBytes) : RecordOnly B B := ⟨hB, fun _ _ => rfl⟩

theorem RecordOnly.trans (h : RecordOnly B X) (h' : RecordOnly X Y) : RecordOnly B Y :=
  ⟨h'.1, fun j hj => (h'.2 j hj).trans (h.2 j hj)⟩

/-- One quadword of the part of `Λ` is written. -/
theorem RecordOnly.set (hX : X.length = stateBytes) {j : Nat} (v : BitVec 64)
    (h : recordAt ≤ j ∧ j < acAt) : RecordOnly X (setQword X j v) := by
  have h1 : stateBytes = 6310912 := rfl
  have h2 : acAt = 788679 := rfl
  exact ⟨by rw [length_setQword v (by omega)]; exact hX,
    fun i hi => qwordAt_setQword_ne v (by omega) (by omega)⟩

private theorem metaAt_eq' (i : Nat) : metaAt i = 786774 + 117 * i := rfl

/-- **Only the heights of the record read differently** when only the part of `Λ` has changed. -/
theorem absNodeValue_of_record (hn : n ≤ validatorLimit) (hI : InvNode n B)
    (h : RecordOnly B X) :
    absNodeValue n X = { absNodeValue n B with record := recordItems X } := by
  have h1 : recordAt = 788646 := rfl
  have h2 : acAt = 788679 := rfl
  have h3 : sigmaQwords = 786774 := rfl
  have h4 : blockCapacity = 16 := rfl
  have h5 : itemQwords = 6 := rfl
  have h6 : declQwords = 4 := rfl
  have h7 : blockAttCapacity = 8 := rfl
  have h8 : declCapacity = 16 := rfl
  have h9 : metaDeclAt = 50 := rfl
  have h10 : metaStampAt = 115 := rfl
  have hσ : ∀ j, j < sigmaQwords → qwordAt X j = qwordAt B j := fun j hj => h.2 j (by omega)
  have q : ∀ {j}, acAt ≤ j → qwordAt X j = qwordAt B j := fun hj => h.2 _ (.inr hj)
  have hc := hI.sigma.blockCount_le
  have e1 := absValue_of_sigma hn hI.sigma hσ
  have e2 : (List.range (blockCount X)).map (blockMetadata n X) =
      (List.range (blockCount B)).map (blockMetadata n B) := by
    rw [blockCount_of_sigma hσ]
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi
    have hat := metaAt_eq' i
    have m : ∀ k, k < 117 → qwordAt X (metaAt i + k) = qwordAt B (metaAt i + k) :=
      fun k hk => h.2 _ (by omega)
    have m0 : qwordAt X (metaAt i) = qwordAt B (metaAt i) := m 0 (by omega)
    have ea : ((List.range (qwordAt B (metaAt i + 1)).toNat).filterMap fun k =>
        absItem? n (itemAt X (metaAt i + 2 + itemQwords * k))) =
        (List.range (qwordAt B (metaAt i + 1)).toNat).filterMap fun k =>
          absItem? n (itemAt B (metaAt i + 2 + itemQwords * k)) := by
      refine List.filterMap_congr fun k hk => ?_
      have hk := List.mem_range.1 hk
      have := (hI.carried i hi).1
      have hm : itemQwords * k = 6 * k := rfl
      have e : itemAt X (metaAt i + 2 + itemQwords * k) =
          itemAt B (metaAt i + 2 + itemQwords * k) := itemAt_congr fun a ha => by
        rw [show metaAt i + 2 + itemQwords * k + a = metaAt i + (2 + itemQwords * k + a) by omega]
        exact m _ (by omega)
      rw [e]
    have ed : ((List.range (qwordAt B (metaAt i + metaDeclAt)).toNat).filterMap fun k =>
        declAt n X (metaAt i + metaDeclAt + 1 + declQwords * k)) =
        (List.range (qwordAt B (metaAt i + metaDeclAt)).toNat).filterMap fun k =>
          declAt n B (metaAt i + metaDeclAt + 1 + declQwords * k) := by
      refine List.filterMap_congr fun k hk => ?_
      have hk := List.mem_range.1 hk
      have := (hI.declared i hi).1
      have hm : declQwords * k = 4 * k := rfl
      have m' : ∀ a, a < 4 → qwordAt X (metaAt i + metaDeclAt + 1 + declQwords * k + a) =
          qwordAt B (metaAt i + metaDeclAt + 1 + declQwords * k + a) := fun a ha => by
        rw [show metaAt i + metaDeclAt + 1 + declQwords * k + a =
          metaAt i + (metaDeclAt + 1 + declQwords * k + a) by omega]
        exact m _ (by omega)
      have m0' := m' 0 (by omega)
      rw [Nat.add_zero] at m0'
      simp only [declAt, m0', m' 1 (by omega), m' 2 (by omega), m' 3 (by omega)]
    simp only [blockMetadata, m0, m 1 (by omega), m metaDeclAt (by omega), ea, ed, stampAt,
      m metaStampAt (by omega), Nat.add_assoc (metaAt i) metaStampAt 1,
      m (metaStampAt + 1) (by omega)]
  have qp : ∀ i k, qwordAt X (poolAt i + k) = qwordAt B (poolAt i + k) := fun i k =>
    q (by have : poolAt i = acAt + 1 + poolQwords * i := rfl; omega)
  have qp0 : ∀ i, qwordAt X (poolAt i) = qwordAt B (poolAt i) := fun i => qp i 0
  have ql : ∀ k, qwordAt X (locksAt + k) = qwordAt B (locksAt + k) := fun k =>
    q (Nat.le_trans (by decide : acAt ≤ locksAt) (Nat.le_add_right _ _))
  have ql0 : qwordAt X locksAt = qwordAt B locksAt := ql 0
  have o : ∀ {j}, acAt ≤ j → optionAt X j = optionAt B j := fun {j} hj => by
    simp only [optionAt, q hj, q (Nat.le_trans hj (Nat.le_add_right j 1))]
  have os : ∀ k, optionAt X (savedAt + k) = optionAt B (savedAt + k) := fun k =>
    o (Nat.le_trans (by decide : acAt ≤ savedAt) (Nat.le_add_right _ _))
  have em : currentSlot X = currentSlot B := by
    simp only [currentSlot, q (Nat.le_refl acAt)]
  unfold absNodeValue
  rw [e1, e2, em]
  simp only [poolVotes, savedRoots, lockItems, Nat.add_assoc, qp, qp0, ql, ql0, os,
    q (by decide : acAt ≤ latestConfirmedAt), o (by decide : acAt ≤ votedSlotAt),
    o (by decide : acAt ≤ restartTimeAt)]

/-- The number of roots of timeouts of an item is the one the concrete state holds. -/
theorem length_timeouts (X : List UInt8) (i : Nat) :
    (recordItem X i).timeouts.length = (qwordAt X (recordItemAt i + 5)).toNat := by
  simp only [recordItem, List.length_map, List.length_range]

/-- **The representation invariant is kept** when only the part of `Λ` has changed, and the numbers
of heights and of roots of timeouts are within the capacities. -/
theorem InvNode.of_record (hn : n ≤ validatorLimit) (hI : InvNode n B) (h : RecordOnly B X)
    (hc : (recordItems X).length ≤ recordCapacity)
    (ht : ∀ it ∈ recordItems X, it.timeouts.length ≤ timeoutCapacity) : InvNode n X := by
  have h1 : recordAt = 788646 := rfl
  have h2 : acAt = 788679 := rfl
  have h3 : sigmaQwords = 786774 := rfl
  have h4 : blockCapacity = 16 := rfl
  have h5 : itemQwords = 6 := rfl
  have h6 : declQwords = 4 := rfl
  have h7 : blockAttCapacity = 8 := rfl
  have h8 : declCapacity = 16 := rfl
  have h9 : metaDeclAt = 50 := rfl
  have hσ : ∀ j, j < sigmaQwords → qwordAt X j = qwordAt B j := fun j hj => h.2 j (by omega)
  have q : ∀ {j}, acAt ≤ j → qwordAt X j = qwordAt B j := fun hj => h.2 _ (.inr hj)
  have hbc := blockCount_of_sigma hσ
  have hcap := hI.sigma.blockCount_le
  have m : ∀ i, i < blockCount B → ∀ k, k < 117 →
      qwordAt X (metaAt i + k) = qwordAt B (metaAt i + k) := fun i hi k hk => by
    have := metaAt_eq' i
    exact h.2 _ (by omega)
  have hl : (recordItems X).length = (qwordAt X recordAt).toNat := by
    simp only [recordItems, List.length_map, List.length_range]
  refine ⟨hI.sigma.of_sigma hσ, ?_, fun i hi => ?_, fun i hi => ?_, hl ▸ hc, fun i hi => ?_,
    fun k hk => ?_, ?_⟩
  · unfold DeclSlots
    rw [absNodeValue_of_record hn hI h]; exact hI.declSlots
  · rw [hbc] at hi
    obtain ⟨c1, c2⟩ := hI.carried i hi
    rw [m i hi 1 (by omega)]
    refine ⟨c1, fun k hk => ?_⟩
    have := c2 k hk
    have hm : itemQwords * k = 6 * k := rfl
    show (qwordAt _ (metaAt i + 2 + itemQwords * k)).toNat < n
    rw [Nat.add_assoc, m i hi _ (by omega), ← Nat.add_assoc]
    exact this
  · rw [hbc] at hi
    obtain ⟨c1, c2⟩ := hI.declared i hi
    rw [m i hi metaDeclAt (by omega)]
    refine ⟨c1, fun k hk => ?_⟩
    have := c2 k hk
    have hm : declQwords * k = 4 * k := rfl
    rw [show metaAt i + metaDeclAt + 1 + declQwords * k =
      metaAt i + (metaDeclAt + 1 + declQwords * k) by omega] at this ⊢
    rw [m i hi _ (by omega)]
    exact this
  · rw [← length_timeouts]
    exact ht _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
  · have hp : ∀ a, qwordAt X (poolAt k + a) = qwordAt B (poolAt k + a) := fun a =>
      q (by have : poolAt k = acAt + 1 + poolQwords * k := rfl; omega)
    obtain ⟨c1, c2⟩ := hI.pools k hk
    rw [show qwordAt X (poolAt k) = qwordAt B (poolAt k) from hp 0]
    refine ⟨c1, fun i hi => ?_⟩
    rw [Nat.add_assoc, hp, ← Nat.add_assoc]
    exact c2 i hi
  · rw [q (by decide)]; exact hI.lockCount_le

/-- The same for the representation invariant of the parts of `Σ` and `Λ`. -/
theorem InvFG.of_record (hI : InvFG n B) (h : RecordOnly B X)
    (hc : (recordItems X).length ≤ recordCapacity)
    (ht : ∀ it ∈ recordItems X, it.timeouts.length ≤ timeoutCapacity) : InvFG n X := by
  have h1 : recordAt = 788646 := rfl
  have h2 : sigmaQwords = 786774 := rfl
  have hl : (recordItems X).length = (qwordAt X recordAt).toNat := by
    simp only [recordItems, List.length_map, List.length_range]
  refine ⟨hI.1.of_sigma fun j hj => h.2 j (by omega), hl ▸ hc, fun i hi => ?_⟩
  rw [← length_timeouts]
  exact ht _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)

/-! ## One item changes -/

/-- The bytes `Y` are the bytes `X` with the item at the index `i` of the record read as `it`:
nothing else of the record reads differently, and nothing outside the part of `Λ` has changed. -/
def ItemSet (X Y : List UInt8) (i : Nat) (it : RecordItem) : Prop :=
  RecordOnly X Y ∧ qwordAt Y recordAt = qwordAt X recordAt ∧ recordItem Y i = it ∧
    ∀ k, k < recordCapacity → k ≠ i → (recordItem X k).timeouts.length ≤ timeoutCapacity →
      recordItem Y k = recordItem X k

/-- An item reads the same when its quadwords are the same. -/
theorem recordItem_congr {i : Nat}
    (h : ∀ k, k < 8 → qwordAt Y (recordItemAt i + k) = qwordAt X (recordItemAt i + k))
    (ht : (recordItem X i).timeouts.length ≤ timeoutCapacity) :
    recordItem Y i = recordItem X i := by
  have h2 : timeoutCapacity = 2 := rfl
  rw [length_timeouts] at ht
  have h0 : qwordAt Y (recordItemAt i) = qwordAt X (recordItemAt i) := h 0 (by omega)
  have e : ((List.range (qwordAt X (recordItemAt i + 5)).toNat).map fun k =>
      (qwordAt Y (recordItemAt i + (6 + k))).toNat) =
      (List.range (qwordAt X (recordItemAt i + 5)).toNat).map fun k =>
        (qwordAt X (recordItemAt i + (6 + k))).toNat := by
    refine List.map_congr_left fun k hk => ?_
    have := List.mem_range.1 hk
    rw [h (6 + k) (by omega)]
  simp only [recordItem, optionAt, h0, h 5 (by omega), e, Nat.add_assoc, Nat.reduceAdd,
    h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega)]

/-- Two writes in the item at the index `i`. -/
private theorem two_writes (hX : X.length = stateBytes) {i a b : Nat} (hi : i < recordCapacity)
    (ha : a < 8) (hb : b < 8) (u v : BitVec 64) :
    RecordOnly X (setQword (setQword X (recordItemAt i + a) u) (recordItemAt i + b) v) ∧
    ∀ j, qwordAt (setQword (setQword X (recordItemAt i + a) u) (recordItemAt i + b) v) j =
      if j = recordItemAt i + b then v else if j = recordItemAt i + a then u else qwordAt X j := by
  have h1 : recordAt = 788646 := rfl
  have h2 : acAt = 788679 := rfl
  have h3 : recordCapacity = 4 := rfl
  have h4 : stateBytes = 6310912 := rfl
  have h5 := recordItemAt_eq i
  have o1 := RecordOnly.set hX (j := recordItemAt i + a) u (by omega)
  have o2 := RecordOnly.set o1.1 (j := recordItemAt i + b) v (by omega)
  refine ⟨o1.trans o2, fun j => ?_⟩
  have l1 := o1.1
  by_cases e1 : j = recordItemAt i + b
  · rw [ite_eq_left e1, e1, qwordAt_setQword_self v (by omega)]
  · rw [ite_eq_right e1, qwordAt_setQword_ne v (by omega) e1]
    by_cases e2 : j = recordItemAt i + a
    · rw [ite_eq_left e2, e2, qwordAt_setQword_self u (by omega)]
    · rw [ite_eq_right e2, qwordAt_setQword_ne u (by omega) e2]

/-- The rest of `ItemSet` after two writes in the item at the index `i`. -/
private theorem itemSet_two (hX : X.length = stateBytes) {i a b : Nat} (hi : i < recordCapacity)
    (ha : a < 8) (hb : b < 8) (u v : BitVec 64) {it : RecordItem}
    (h : recordItem (setQword (setQword X (recordItemAt i + a) u) (recordItemAt i + b) v) i =
      it) :
    ItemSet X (setQword (setQword X (recordItemAt i + a) u) (recordItemAt i + b) v) i it := by
  have h1 : recordAt = 788646 := rfl
  obtain ⟨ho, hq⟩ := two_writes hX hi ha hb u v
  have h5 := recordItemAt_eq i
  refine ⟨ho, ?_, h, fun k _ hne ht => recordItem_congr (fun c hc => ?_) ht⟩
  · rw [hq, ite_eq_right (by omega), ite_eq_right (by omega)]
  · have h6 := recordItemAt_eq k
    rw [hq, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The `target` of an item is written. -/
theorem itemSet_target (hX : X.length = stateBytes) {i : Nat} (hi : i < recordCapacity)
    (v : BitVec 64) :
    ItemSet X (setQword (setQword X (recordItemAt i + 1) 1#64) (recordItemAt i + 2) v) i
      { recordItem X i with target := some v.toNat } := by
  refine itemSet_two hX hi (by omega) (by omega) _ _ ?_
  have h10 : (1#64 : BitVec 64) ≠ 0#64 := by decide
  have hq := (two_writes hX hi (a := 1) (b := 2) (by omega) (by omega) 1#64 v).2
  simp only [recordItem, optionAt, hq, Nat.add_assoc, Nat.reduceAdd, Nat.add_left_cancel_iff,
    Nat.reduceEqDiff, ↓reduceIte, h10, Nat.left_eq_add, reduceCtorEq, OfNat.ofNat_ne_zero]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The `lock` of an item is written. -/
theorem itemSet_lock (hX : X.length = stateBytes) {i : Nat} (hi : i < recordCapacity)
    (v : BitVec 64) :
    ItemSet X (setQword (setQword X (recordItemAt i + 3) 1#64) (recordItemAt i + 4) v) i
      (lockItem v.toNat (recordItem X i)) := by
  refine itemSet_two hX hi (by omega) (by omega) _ _ ?_
  have h10 : (1#64 : BitVec 64) ≠ 0#64 := by decide
  have hq := (two_writes hX hi (a := 3) (b := 4) (by omega) (by omega) 1#64 v).2
  simp only [recordItem, lockItem, optionAt, hq, Nat.add_assoc, Nat.reduceAdd,
    Nat.add_left_cancel_iff, Nat.reduceEqDiff, ↓reduceIte, h10, Nat.left_eq_add,
    OfNat.ofNat_ne_zero]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- One more root of a timeout is written in an item. -/
theorem itemSet_timeout (hX : X.length = stateBytes) {i : Nat} (hi : i < recordCapacity)
    (v : BitVec 64) {c : Nat} (hc : (qwordAt X (recordItemAt i + 5)).toNat = c)
    (ht : c < timeoutCapacity) :
    ItemSet X (setQword (setQword X (recordItemAt i + (6 + c)) v) (recordItemAt i + 5)
      (qwordAt X (recordItemAt i + 5) + 1#64)) i
      { recordItem X i with timeouts := (recordItem X i).timeouts ++ [v.toNat] } := by
  have h2 : timeoutCapacity = 2 := rfl
  refine itemSet_two hX hi (by omega) (by omega) _ _ ?_
  have hq := (two_writes hX hi (a := 6 + c) (b := 5) (by omega) (by omega) v
    (qwordAt X (recordItemAt i + 5) + 1#64)).2
  have hn : (qwordAt X (recordItemAt i + 5) + 1#64).toNat = c + 1 := by
    rw [BitVec.toNat_add, hc, show (1#64).toNat = 1 from rfl]; omega
  have q : ∀ k, k < 5 → qwordAt (setQword (setQword X (recordItemAt i + (6 + c)) v)
      (recordItemAt i + 5) (qwordAt X (recordItemAt i + 5) + 1#64)) (recordItemAt i + k) =
      qwordAt X (recordItemAt i + k) := fun k hk => by
    rw [hq, ite_eq_right (by omega), ite_eq_right (by omega)]
  have q0 := q 0 (by omega)
  rw [Nat.add_zero] at q0
  have q5 : (qwordAt (setQword (setQword X (recordItemAt i + (6 + c)) v)
      (recordItemAt i + 5) (qwordAt X (recordItemAt i + 5) + 1#64)) (recordItemAt i + 5)).toNat =
      c + 1 := by
    rw [hq, ite_eq_left rfl, hn]
  simp only [recordItem, optionAt, q5, hc, Nat.add_assoc, Nat.reduceAdd, q 1 (by omega),
    q 2 (by omega), q 3 (by omega), q 4 (by omega), List.range_succ, List.map_append,
    List.map_cons, List.map_nil]
  congr 2
  · refine List.map_congr_left fun k hk => ?_
    have := List.mem_range.1 hk
    rw [hq, ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [hq, ite_eq_right (by omega), ite_eq_left rfl]

/-! ## A change of every item with a height -/

/-- The loop that changes every item with the height `x` by `f` has gone over the first `k` of the
items of `X`, and `Y` are the bytes then. -/
def ItemsDone (X Y : List UInt8) (x : BitVec 64) (f : RecordItem → RecordItem) (k : Nat) : Prop :=
  RecordOnly X Y ∧ qwordAt Y recordAt = qwordAt X recordAt ∧
    ∀ i, i < (qwordAt X recordAt).toNat → recordItem Y i =
      if i < k ∧ (recordItem X i).height = x.toNat then f (recordItem X i) else recordItem X i

section
variable {x : BitVec 64} {f : RecordItem → RecordItem} {k : Nat}

theorem ItemsDone.start (hX : X.length = stateBytes) : ItemsDone X X x f 0 :=
  ⟨RecordOnly.refl hX, rfl, fun i _ => by rw [ite_eq_right fun h => Nat.not_lt_zero i h.1]⟩

/-- The item the loop comes to is still as it was. -/
theorem ItemsDone.item (h : ItemsDone X Y x f k) (hk : k < (qwordAt X recordAt).toNat) :
    recordItem Y k = recordItem X k := by
  rw [h.2.2 k hk, ite_eq_right fun h => Nat.lt_irrefl k h.1]

/-- An item with another height is passed. -/
theorem ItemsDone.pass (h : ItemsDone X Y x f k) (hne : (recordItem X k).height ≠ x.toNat) :
    ItemsDone X Y x f (k + 1) := by
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  rw [h.2.2 i hi]
  by_cases e : i = k
  · subst e
    rw [ite_eq_right fun h => hne h.2, ite_eq_right fun h => hne h.2]
  · have : (i < k ∧ (recordItem X i).height = x.toNat) ↔
        (i < k + 1 ∧ (recordItem X i).height = x.toNat) := by
      constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by omega, b⟩
    simp only [this]

/-- An item with the height is changed. -/
theorem ItemsDone.change {Z : List UInt8} (h : ItemsDone X Y x f k)
    (hc : (qwordAt X recordAt).toNat ≤ recordCapacity) (hk : k < (qwordAt X recordAt).toNat)
    (he : (recordItem X k).height = x.toNat)
    (hb : ∀ i, i < (qwordAt X recordAt).toNat →
      (recordItem X i).timeouts.length ≤ timeoutCapacity ∧
      ((recordItem X i).height = x.toNat →
        (f (recordItem X i)).timeouts.length ≤ timeoutCapacity))
    (hs : ItemSet Y Z k (f (recordItem X k))) : ItemsDone X Z x f (k + 1) := by
  obtain ⟨s1, s2, s3, s4⟩ := hs
  refine ⟨h.1.trans s1, s2.trans h.2.1, fun i hi => ?_⟩
  by_cases e : i = k
  · subst e
    rw [s3, ite_eq_left ⟨Nat.lt_succ_self i, he⟩]
  · have hY := h.2.2 i hi
    have : (i < k ∧ (recordItem X i).height = x.toNat) ↔
        (i < k + 1 ∧ (recordItem X i).height = x.toNat) := by
      constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by omega, b⟩
    rw [s4 i (by omega) e ?_, hY]
    · simp only [this]
    · rw [hY]
      split
      · rename_i c
        exact (hb i hi).2 c.2
      · exact (hb i hi).1

/-- **The loop is done**: every item with the height is changed. -/
theorem ItemsDone.finish (h : ItemsDone X Y x f (qwordAt X recordAt).toNat) :
    recordItems Y = (recordItems X).map fun it => if it.height = x.toNat then f it else it := by
  unfold recordItems
  rw [h.2.1, List.map_map]
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.1 hi
  rw [h.2.2 i hi]
  by_cases c : (recordItem X i).height = x.toNat
  · simp only [hi, c, and_self, ↓reduceIte, Function.comp_apply]
  · simp only [c, and_false, ↓reduceIte, Function.comp_apply]

end

/-! ## A new item -/

/-- Seven writes: the quadword `r`, and the six quadwords from `y` on. -/
def sevenWrites (X : List UInt8) (r y : Nat) (u x : BitVec 64) : List UInt8 :=
  setQword (setQword (setQword (setQword (setQword (setQword (setQword X r u) y x) (y + 1) 0#64)
    (y + 2) 0#64) (y + 3) 0#64) (y + 4) 0#64) (y + 5) 0#64

private theorem sevenWrites_spec {r y : Nat} (u x : BitVec 64) (hr : r < y)
    (hy : 8 * (y + 6) ≤ X.length) :
    (sevenWrites X r y u x).length = X.length ∧
    qwordAt (sevenWrites X r y u x) r = u ∧ qwordAt (sevenWrites X r y u x) y = x ∧
    (∀ k, 1 ≤ k → k < 6 → qwordAt (sevenWrites X r y u x) (y + k) = 0#64) ∧
    ∀ j, j ≠ r → (j < y ∨ y + 6 ≤ j) → qwordAt (sevenWrites X r y u x) j = qwordAt X j := by
  unfold sevenWrites
  have l1 := length_setQword (B := X) (j := r) u (by omega)
  generalize ha : setQword X r u = X1 at *
  have l2 := length_setQword (B := X1) (j := y) x (by omega)
  generalize hb : setQword X1 y x = X2 at *
  have l3 := length_setQword (B := X2) (j := y + 1) 0#64 (by omega)
  generalize hc : setQword X2 (y + 1) 0#64 = X3 at *
  have l4 := length_setQword (B := X3) (j := y + 2) 0#64 (by omega)
  generalize hd : setQword X3 (y + 2) 0#64 = X4 at *
  have l5 := length_setQword (B := X4) (j := y + 3) 0#64 (by omega)
  generalize he : setQword X4 (y + 3) 0#64 = X5 at *
  have l6 := length_setQword (B := X5) (j := y + 4) 0#64 (by omega)
  generalize hf : setQword X5 (y + 4) 0#64 = X6 at *
  have l7 := length_setQword (B := X6) (j := y + 5) 0#64 (by omega)
  have q : ∀ j, qwordAt (setQword X6 (y + 5) 0#64) j =
      if j = y + 5 then 0#64 else if j = y + 4 then 0#64 else if j = y + 3 then 0#64
      else if j = y + 2 then 0#64 else if j = y + 1 then 0#64 else if j = y then x
      else if j = r then u else qwordAt X j := by
    intro j
    have one : ∀ {Y Z : List UInt8} {a : Nat} {v : BitVec 64}, setQword Y a v = Z →
        8 * a + 8 ≤ Y.length → qwordAt Z j = if j = a then v else qwordAt Y j := by
      rintro Y _ a v rfl h
      by_cases e : j = a
      · rw [ite_eq_left e, e]; exact qwordAt_setQword_self v h
      · rw [ite_eq_right e]; exact qwordAt_setQword_ne v h e
    rw [one rfl (by omega), one hf (by omega), one he (by omega), one hd (by omega),
      one hc (by omega), one hb (by omega), one ha (by omega)]
  refine ⟨by omega, ?_, ?_, fun k h1 h2 => ?_, fun j h1 h2 => ?_⟩
  · rw [q, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  · rw [q, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  · have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rw [q]
    rcases this with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.add_left_cancel_iff, Nat.reduceEqDiff, ↓reduceIte]
  · rw [q, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h1]

/-- The bytes `X` with a new item after the `c` others: the height `x`, and no `target`, no `lock`
and no timeout. -/
def newHeightState (X : List UInt8) (c : Nat) (x : BitVec 64) : List UInt8 :=
  sevenWrites X recordAt (recordItemAt c) (qwordAt X recordAt + 1#64) x

/-- **A new item.** -/
theorem newHeightState_spec (hX : X.length = stateBytes) {c : Nat} (x : BitVec 64)
    (hc : (qwordAt X recordAt).toNat = c) (hlt : c < recordCapacity)
    (ht : ∀ it ∈ recordItems X, it.timeouts.length ≤ timeoutCapacity) :
    RecordOnly X (newHeightState X c x) ∧
      recordItems (newHeightState X c x) =
        recordItems X ++ [⟨x.toNat, none, none, []⟩] := by
  have h1 : recordAt = 788646 := rfl
  have h2 : acAt = 788679 := rfl
  have h3 : recordCapacity = 4 := rfl
  have h4 : stateBytes = 6310912 := rfl
  have h5 := recordItemAt_eq c
  obtain ⟨l, qr, q0, qz, qo⟩ := sevenWrites_spec (X := X) (r := recordAt) (y := recordItemAt c)
    (qwordAt X recordAt + 1#64) x (by omega) (by omega)
  unfold newHeightState
  generalize sevenWrites X recordAt (recordItemAt c) (qwordAt X recordAt + 1#64) x = Y at *
  have qc : (qwordAt Y recordAt).toNat = c + 1 := by
    rw [qr, BitVec.toNat_add, hc, show (1#64).toNat = 1 from rfl]
    omega
  refine ⟨⟨l.trans hX, fun j hj => qo j (by omega) (by omega)⟩, ?_⟩
  unfold recordItems
  rw [qc, hc, List.range_succ, List.map_append]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi
    have h6 := recordItemAt_eq i
    refine recordItem_congr (fun k hk => qo _ (by omega) (by omega)) ?_
    exact ht _ (List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩)
  · simp only [List.map_cons, List.map_nil, recordItem, optionAt, q0, qz 1 (by omega) (by omega),
      qz 3 (by omega) (by omega), qz 5 (by omega) (by omega), ↓reduceIte,
      show (0#64).toNat = 0 from rfl, List.range_zero]

end

end GoldilocksAsm
