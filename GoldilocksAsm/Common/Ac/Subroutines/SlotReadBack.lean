module

public import GoldilocksAsm.Common.Ac.Subroutines.Slot
public import GoldilocksAsm.Common.Ac.Basic
public import GoldilocksAsm.Common.ConcreteState.SigmaPart

/-! # The move of the current slot, read back

`.LadvanceSlot` leaves the quadwords `Advanced` names (`Common/Ac/Subroutines/Slot.lean`). This file
proves that the abstract value of that concrete state is what `advanceSlot` gives
(`absNodeValue_advanced`) and that the representation invariant is kept (`InvNode_advanced`), and
reads `JoinedAt` as `joinedValue`. Nothing here depends on the machine. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

variable {n : Nat} {B B' : List UInt8}

/-! ## The parts before the part of `𝒜` -/

/-- The metadata of a block depend on the quadwords before the part of `𝒜` alone. -/
theorem blockMetadata_of_before (hI : InvNode n B)
    (h : ∀ j, j < 788679 → qwordAt B' j = qwordAt B j) {i : Nat} (hi : i < blockCount B) :
    blockMetadata n B' i = blockMetadata n B i := by
  have hc : blockCount B ≤ 16 := hI.sigma.blockCount_le
  have hm : metaAt i = 786774 + 117 * i := rfl
  have h1 : metaStampAt = 115 := rfl
  have h2 : metaDeclAt = 50 := rfl
  have h5 : blockAttCapacity = 8 := rfl
  have h6 : declCapacity = 16 := rfl
  have ea : ((List.range (qwordAt B (metaAt i + 1)).toNat).filterMap fun k =>
      absItem? n (itemAt B' (metaAt i + 2 + itemQwords * k))) =
      (List.range (qwordAt B (metaAt i + 1)).toNat).filterMap fun k =>
        absItem? n (itemAt B (metaAt i + 2 + itemQwords * k)) := by
    refine List.filterMap_congr fun k hk => ?_
    have hk' := List.mem_range.1 hk
    have := (hI.carried i hi).1
    have hq : itemQwords * k = 6 * k := rfl
    rw [itemAt_congr fun a ha => h _ (by omega)]
  have ed : ((List.range (qwordAt B (metaAt i + metaDeclAt)).toNat).filterMap fun k =>
      declAt n B' (metaAt i + metaDeclAt + 1 + declQwords * k)) =
      (List.range (qwordAt B (metaAt i + metaDeclAt)).toNat).filterMap fun k =>
        declAt n B (metaAt i + metaDeclAt + 1 + declQwords * k) := by
    refine List.filterMap_congr fun k hk => ?_
    have hk' := List.mem_range.1 hk
    have := (hI.declared i hi).1
    have hq : declQwords * k = 4 * k := rfl
    simp only [declAt, h (metaAt i + metaDeclAt + 1 + declQwords * k) (by omega),
      h (metaAt i + metaDeclAt + 1 + declQwords * k + 1) (by omega),
      h (metaAt i + metaDeclAt + 1 + declQwords * k + 2) (by omega),
      h (metaAt i + metaDeclAt + 1 + declQwords * k + 3) (by omega)]
  simp only [blockMetadata, stampAt, h (metaAt i) (by omega), h (metaAt i + 1) (by omega),
    h (metaAt i + metaDeclAt) (by omega), h (metaAt i + metaStampAt) (by omega),
    h (metaAt i + metaStampAt + 1) (by omega), ea, ed]

/-- The record depends on the quadwords before the part of `𝒜` alone. -/
theorem recordItems_of_before (hI : InvNode n B)
    (h : ∀ j, j < 788679 → qwordAt B' j = qwordAt B j) : recordItems B' = recordItems B := by
  have hc := hI.recordCount_le
  have h1 : recordCapacity = 4 := rfl
  have h3 : recordAt = 788646 := rfl
  have h5 : timeoutCapacity = 2 := rfl
  unfold recordItems
  rw [h recordAt (by omega)]
  refine List.map_congr_left fun i hi => ?_
  have hi' := List.mem_range.1 hi
  have h2 : recordItemAt i = 788647 + 8 * i := rfl
  have ht := hI.timeoutCount_le i hi'
  have e : ((List.range (qwordAt B (recordItemAt i + 5)).toNat).map fun k =>
      (qwordAt B' (recordItemAt i + 6 + k)).toNat) =
      (List.range (qwordAt B (recordItemAt i + 5)).toNat).map fun k =>
        (qwordAt B (recordItemAt i + 6 + k)).toNat := by
    refine List.map_congr_left fun k hk => ?_
    have := List.mem_range.1 hk
    rw [h _ (by omega)]
  simp only [recordItem, optionAt, h (recordItemAt i) (by omega), h (recordItemAt i + 1) (by omega),
    h (recordItemAt i + 1 + 1) (by omega), h (recordItemAt i + 3) (by omega),
    h (recordItemAt i + 3 + 1) (by omega), h (recordItemAt i + 5) (by omega), e]

/-! ## The part of `𝒜` -/

private theorem poolVotes_eq {k k' : Nat} (hc : (qwordAt B (poolAt k')).toNat ≤ voteCapacity)
    (h : ∀ j, j < 49 → qwordAt B' (poolAt k + j) = qwordAt B (poolAt k' + j)) (s : Nat) :
    poolVotes n B' k s = poolVotes n B k' s := by
  have h1 : voteCapacity = 16 := rfl
  unfold poolVotes
  rw [show qwordAt B' (poolAt k) = qwordAt B (poolAt k') from h 0 (by omega)]
  refine List.filterMap_congr fun i hi => ?_
  have hi' := List.mem_range.1 hi
  have hq : voteQwords * i = 3 * i := rfl
  have q : ∀ a, a < 3 → qwordAt B' (poolAt k + 1 + voteQwords * i + a) =
      qwordAt B (poolAt k' + 1 + voteQwords * i + a) := fun a ha => by
    have := h (1 + 3 * i + a) (by omega)
    rw [show poolAt k + 1 + voteQwords * i + a = poolAt k + (1 + 3 * i + a) by omega, this]
    congr 1; omega
  have q0 := q 0 (by omega)
  simp only [Nat.add_zero] at q0
  simp only [q0, q 1 (by omega), q 2 (by omega)]

private theorem poolVotes_nil {k : Nat} (h : qwordAt B (poolAt k) = 0#64) (s : Nat) :
    poolVotes n B k s = [] := by
  unfold poolVotes; rw [h]; rfl

/-- **The value after the move of the current slot.** -/
theorem absNodeValue_advanced (hn : n ≤ validatorLimit) (hI : InvNode n B) {s : BitVec 64} {e : Nat}
    (he : 0 < e) (hs : s.toNat = (qwordAt B 788679).toNat + e) (h : Advanced B B' s e) :
    absNodeValue n B' = advanceSlot (absNodeValue n B) s.toNat := by
  have hm : (absNodeValue n B).m = (qwordAt B 788679).toNat := rfl
  have hσ : ∀ j, j < sigmaQwords → qwordAt B' j = qwordAt B j := fun j hj =>
    h.before j (Nat.lt_trans hj (by decide))
  have e1 := absValue_of_sigma hn hI.sigma hσ
  have e2 : ((List.range (blockCount B')).map (blockMetadata n B')) =
      (List.range (blockCount B)).map (blockMetadata n B) := by
    rw [blockCount_of_sigma hσ]
    exact List.map_congr_left fun i hi => blockMetadata_of_before hI h.before (List.mem_range.1 hi)
  have e3 := recordItems_of_before hI h.before
  have e4 : currentSlot B' = s.toNat := congrArg BitVec.toNat h.slot
  have e5 : poolVotes n B' 0 (currentSlot B' - 1) =
      if s.toNat = (absNodeValue n B).m then (absNodeValue n B).poolBefore
      else if s.toNat = (absNodeValue n B).m + 1 then (absNodeValue n B).pool else [] := by
    rw [hm, ite_eq_right (by omega), e4]
    by_cases e1 : e = 1
    · rw [ite_eq_left (by omega), show s.toNat - 1 = currentSlot B by
        show _ = (qwordAt B 788679).toNat; omega]
      exact poolVotes_eq (k := 0) (k' := 1) (hI.pools 1 (by omega)).1 (h.poolNext e1) _
    · rw [ite_eq_right (by omega)]
      exact poolVotes_nil (k := 0) (h.poolLater e1) _
  have e6 : poolVotes n B' 1 (currentSlot B') =
      if s.toNat = (absNodeValue n B).m then (absNodeValue n B).pool else [] := by
    rw [hm, ite_eq_right (by omega)]
    exact poolVotes_nil (k := 1) h.pool _
  have e7 : savedRoots B' = (List.range lockWindowLimit).map fun i =>
      (absNodeValue n B).saved[i + (s.toNat - (absNodeValue n B).m)]?.join := by
    show (List.range lockWindowLimit).map _ = _
    refine List.map_congr_left fun i hi => ?_
    have hi' : i < 8 := List.mem_range.1 hi
    obtain ⟨s1, s2⟩ := h.saved i hi'
    have hd : s.toNat - (absNodeValue n B).m = e := by rw [hm]; omega
    have s1' : qwordAt B' (savedAt + 2 * i) =
      (if i + e < 8 then qwordAt B (788778 + 2 * (i + e)) else 0#64) := s1
    have s2' : qwordAt B' (savedAt + 2 * i + 1) =
        (if i + e < 8 then qwordAt B (788779 + 2 * (i + e)) else 0#64) := by
      rw [← s2]; congr 1
      show 788778 + 2 * i + 1 = _; omega
    unfold optionAt
    rw [hd, s1', s2']
    show _ = ((List.range lockWindowLimit).map fun i => optionAt B (savedAt + 2 * i))[i + e]?.join
    rw [List.getElem?_map]
    by_cases hlt : i + e < 8
    · rw [ite_eq_left hlt, ite_eq_left hlt,
        List.getElem?_range (show i + e < lockWindowLimit from hlt)]
      show _ = optionAt B (savedAt + 2 * (i + e))
      unfold optionAt
      rw [show savedAt + 2 * (i + e) + 1 = 788779 + 2 * (i + e) by
        show 788778 + 2 * (i + e) + 1 = _; omega]
      rfl
    · rw [ite_eq_right hlt, ite_eq_left rfl, List.getElem?_eq_none (by
        rw [List.length_range]; show 8 ≤ _; omega)]
      rfl
  have e8 : lockItems B' = lockItems B := by
    have h1 : locksAt = 788794 := rfl
    unfold lockItems
    rw [h.after locksAt (by omega)]
    refine List.map_congr_left fun i _ => ?_
    rw [h.after _ (by omega), h.after _ (by omega), h.after _ (by omega), h.after _ (by omega)]
  show AbsNodeValue.mk _ _ _ _ _ _ _ _ _ _ _ = _
  rw [e1, e2, e3, e5, e6, e7, e8, e4]
  simp only [optionAt, h.after latestConfirmedAt (by decide), h.after votedSlotAt (by decide),
    h.after (votedSlotAt + 1) (by decide), h.after restartTimeAt (by decide),
    h.after (restartTimeAt + 1) (by decide)]
  rfl

/-- The value does not change when the slot of the call is the current slot. -/
theorem advanceSlot_self (n : Nat) (B : List UInt8) :
    advanceSlot (absNodeValue n B) (absNodeValue n B).m = absNodeValue n B := by
  have hs : ((List.range lockWindowLimit).map fun i =>
      (absNodeValue n B).saved[i + ((absNodeValue n B).m - (absNodeValue n B).m)]?.join) =
      (absNodeValue n B).saved := by
    show _ = (List.range lockWindowLimit).map fun i => optionAt B (savedAt + 2 * i)
    refine List.map_congr_left fun i hi => ?_
    rw [Nat.sub_self, Nat.add_zero]
    show ((List.range lockWindowLimit).map fun i => optionAt B (savedAt + 2 * i))[i]?.join = _
    rw [List.getElem?_map, List.getElem?_range (List.mem_range.1 hi)]
    rfl
  unfold advanceSlot
  rw [hs, ite_eq_left rfl, ite_eq_left rfl]

/-- **The representation invariant after the move of the current slot.** -/
theorem InvNode_advanced (hI : InvNode n B) {s : BitVec 64} {e : Nat} (h : Advanced B B' s e) :
    InvNode n B' := by
  have hσ : ∀ j, j < sigmaQwords → qwordAt B' j = qwordAt B j := fun j hj =>
    h.before j (Nat.lt_trans hj (by decide))
  have hbc := blockCount_of_sigma hσ
  have hc : blockCount B ≤ 16 := hI.sigma.blockCount_le
  have h1 : metaDeclAt = 50 := rfl
  have h2 : recordAt = 788646 := rfl
  have h3 : recordCapacity = 4 := rfl
  have h5 : blockAttCapacity = 8 := rfl
  have h6 : declCapacity = 16 := rfl
  refine ⟨hI.sigma.of_sigma hσ, ?_, fun i hi => ?_, fun i hi => ?_, ?_, fun i hi => ?_,
    fun k hk => ?_, ?_⟩
  · intro f hf x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
    rw [hbc] at hi
    have hi' := List.mem_range.1 hi
    rw [blockMetadata_of_before hI h.before hi'] at hx ⊢
    exact hI.declSlots _ (List.mem_map.2 ⟨i, hi, rfl⟩) x hx
  · rw [hbc] at hi
    have hm : metaAt i = 786774 + 117 * i := rfl
    obtain ⟨c1, c2⟩ := hI.carried i hi
    rw [h.before _ (by omega)]
    refine ⟨c1, fun k hk => ?_⟩
    have hq : itemQwords * k = 6 * k := rfl
    show (qwordAt B' (metaAt i + 2 + itemQwords * k)).toNat < n
    rw [h.before _ (by omega)]
    exact c2 k hk
  · rw [hbc] at hi
    have hm : metaAt i = 786774 + 117 * i := rfl
    obtain ⟨c1, c2⟩ := hI.declared i hi
    rw [h.before _ (by omega)]
    refine ⟨c1, fun k hk => ?_⟩
    have hq : declQwords * k = 4 * k := rfl
    rw [h.before _ (by omega)]
    exact c2 k hk
  · rw [h.before _ (by omega)]; exact hI.recordCount_le
  · rw [h.before _ (by omega)] at hi
    have hr := hI.recordCount_le
    have hm : recordItemAt i = 788647 + 8 * i := rfl
    rw [h.before _ (by omega)]
    exact hI.timeoutCount_le i hi
  · have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl
    · by_cases e1 : e = 1
      · obtain ⟨c1, c2⟩ := hI.pools 1 (by omega)
        have hv : voteCapacity = 16 := rfl
        have q0 : qwordAt B' (poolAt 0) = qwordAt B (poolAt 1) := h.poolNext e1 0 (by omega)
        rw [q0]
        refine ⟨c1, fun i hi => ?_⟩
        have hq : voteQwords * i = 3 * i := rfl
        have q := h.poolNext e1 (1 + 3 * i) (by omega)
        rw [show poolAt 0 + 1 + voteQwords * i = 788680 + (1 + 3 * i) by
          show 788680 + 1 + 3 * i = _; omega, q,
          show 788729 + (1 + 3 * i) = poolAt 1 + 1 + voteQwords * i by
            show _ = 788729 + 1 + 3 * i; omega]
        exact c2 i hi
      · rw [show qwordAt B' (poolAt 0) = 0#64 from h.poolLater e1]
        exact ⟨Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    · rw [show qwordAt B' (poolAt 1) = 0#64 from h.pool]
      exact ⟨Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  · rw [h.after locksAt (by decide)]; exact hI.lockCount_le

/-- `JoinedAt` is `joinedValue`. -/
theorem joined_value (sp : AC.ACParams) {D : Nat} (hD : sp.Δ = (D : Int)) (s : Nat) :
    joinedValue sp (absNodeValue n B) s = true ↔ JoinedAt D B s := by
  have hpos : 0 < D := by
    have : (0 : Int) < sp.Δ := sp.toParams.hΔ
    rw [hD] at this; exact Int.ofNat_lt.1 this
  unfold joinedValue JoinedAt
  show (match optionAt B 788862 with
    | none => true
    | some r => decide ((r : Int) ≤ 4 * sp.Δ * ((s : Int) - 1))) = true ↔ _
  unfold optionAt
  by_cases h0 : qwordAt B 788862 = 0#64
  · rw [ite_eq_left h0]; exact ⟨fun _ => .inl h0, fun _ => rfl⟩
  · rw [ite_eq_right h0]
    show decide _ = true ↔ _
    rw [decide_eq_true_eq]
    by_cases hs : 0 < s
    · have e : 4 * sp.Δ * ((s : Int) - 1) = ((4 * (D * (s - 1)) : Nat) : Int) := by
        rw [hD, Int.mul_assoc, show ((s : Int) - 1) = ((s - 1 : Nat) : Int) by omega,
          Int.natCast_mul, Int.natCast_mul]; rfl
      rw [e, Int.ofNat_le]
      exact ⟨fun h => .inr ⟨hs, h⟩, fun h => (h.resolve_left h0).2⟩
    · have e : 4 * sp.Δ * ((s : Int) - 1) < 0 := by
        rw [hD, show ((s : Int) - 1) = -1 by omega, Int.mul_neg, Int.mul_one]
        exact (show -(4 * (D : Int)) < (0 : Int) by omega)
      refine ⟨fun h => ?_, fun h => absurd (h.resolve_left h0).1 hs⟩
      have : (0 : Int) ≤ ((qwordAt B (788862 + 1)).toNat : Int) := Int.natCast_nonneg _
      exact absurd (Int.lt_of_le_of_lt (Int.le_trans this h) e) (Int.lt_irrefl 0)

end GoldilocksAsm
