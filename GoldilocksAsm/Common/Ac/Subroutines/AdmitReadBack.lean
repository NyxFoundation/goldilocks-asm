module

public import GoldilocksAsm.Common.Ac.Subroutines.Admit
public import GoldilocksAsm.Common.Ac.Subroutines.SlotReadBack

/-! # The admission of a vote, read back

`.LpoolCounted` and `.LadmitVote` are stated on the quadwords of a concrete state
(`Common/Ac/Subroutines/Admit.lean`). This file reads them on the abstract value: what
`PoolCounted` says of the votes of a pool (`poolCounted_iff`), which pool `admitPool` names
(`admitPool_eq`), and the abstract value and the representation invariant of the concrete state
with one more vote (`absNodeValue_admitted`, `InvNode_admitted`). Nothing here depends on the
machine. -/

public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

variable {n : Nat} {B B' : List UInt8}

/-! ## The quadwords outside the pools -/

/-- **The value when the two pools alone have changed.** -/
theorem absNodeValue_pools (hn : n ≤ validatorLimit) (hI : InvNode n B)
    (h : ∀ j, j < 788680 ∨ 788778 ≤ j → qwordAt B' j = qwordAt B j) :
    absNodeValue n B' = { absNodeValue n B with
      poolBefore := poolVotes n B' 0 (currentSlot B - 1)
      pool := poolVotes n B' 1 (currentSlot B) } := by
  have hb : ∀ j, j < 788680 → qwordAt B' j = qwordAt B j := fun j hj => h j (.inl hj)
  have ha : ∀ j, 788778 ≤ j → qwordAt B' j = qwordAt B j := fun j hj => h j (.inr hj)
  have hb' : ∀ j, j < 788679 → qwordAt B' j = qwordAt B j := fun j hj => hb j (by omega)
  have hσ : ∀ j, j < sigmaQwords → qwordAt B' j = qwordAt B j := fun j hj =>
    hb j (Nat.lt_trans hj (by decide))
  have e1 := absValue_of_sigma hn hI.sigma hσ
  have e2 : ((List.range (blockCount B')).map (blockMetadata n B')) =
      (List.range (blockCount B)).map (blockMetadata n B) := by
    rw [blockCount_of_sigma hσ]
    exact List.map_congr_left fun i hi => blockMetadata_of_before hI hb' (List.mem_range.1 hi)
  have e3 := recordItems_of_before hI hb'
  have e4 : currentSlot B' = currentSlot B := by
    show (qwordAt B' acAt).toNat = (qwordAt B acAt).toNat
    rw [hb acAt (by decide)]
  have e7 : savedRoots B' = savedRoots B := by
    have hs : savedAt = 788778 := rfl
    unfold savedRoots optionAt
    refine List.map_congr_left fun i hi => ?_
    rw [ha (savedAt + 2 * i) (by omega), ha (savedAt + 2 * i + 1) (by omega)]
  have e8 : lockItems B' = lockItems B := by
    have hl : locksAt = 788794 := rfl
    unfold lockItems
    rw [ha locksAt (by decide)]
    refine List.map_congr_left fun i hi => ?_
    have hq : lockQwords * i = 4 * i := rfl
    simp only [ha (locksAt + 1 + lockQwords * i) (by omega),
      ha (locksAt + 1 + lockQwords * i + 1) (by omega),
      ha (locksAt + 1 + lockQwords * i + 2) (by omega),
      ha (locksAt + 1 + lockQwords * i + 3) (by omega)]
  show AbsNodeValue.mk _ _ _ _ _ _ _ _ _ _ _ = _
  rw [e1, e2, e3, e4, e7, e8]
  simp only [optionAt, ha latestConfirmedAt (by decide), ha votedSlotAt (by decide),
    ha (votedSlotAt + 1) (by decide), ha restartTimeAt (by decide),
    ha (restartTimeAt + 1) (by decide)]
  rfl

/-- **The representation invariant when the two pools alone have changed**, and the pools keep
theirs. -/
theorem InvNode_pools (hI : InvNode n B)
    (h : ∀ j, j < 788680 ∨ 788778 ≤ j → qwordAt B' j = qwordAt B j)
    (hp : ∀ k, k < 2 → (qwordAt B' (poolAt k)).toNat ≤ voteCapacity ∧
      ∀ i, i < (qwordAt B' (poolAt k)).toNat →
        (qwordAt B' (poolAt k + 1 + voteQwords * i)).toNat < n) : InvNode n B' := by
  have hb : ∀ j, j < 788680 → qwordAt B' j = qwordAt B j := fun j hj => h j (.inl hj)
  have ha : ∀ j, 788778 ≤ j → qwordAt B' j = qwordAt B j := fun j hj => h j (.inr hj)
  have hb' : ∀ j, j < 788679 → qwordAt B' j = qwordAt B j := fun j hj => hb j (by omega)
  have hσ : ∀ j, j < sigmaQwords → qwordAt B' j = qwordAt B j := fun j hj =>
    hb j (Nat.lt_trans hj (by decide))
  have hbc := blockCount_of_sigma hσ
  have hc : blockCount B ≤ 16 := hI.sigma.blockCount_le
  have h1 : metaDeclAt = 50 := rfl
  have h2 : recordAt = 788646 := rfl
  have h3 : recordCapacity = 4 := rfl
  have h5 : blockAttCapacity = 8 := rfl
  have h6 : declCapacity = 16 := rfl
  refine ⟨hI.sigma.of_sigma hσ, ?_, fun i hi => ?_, fun i hi => ?_, ?_, fun i hi => ?_, hp, ?_⟩
  · intro f hf x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
    rw [hbc] at hi
    have hi' := List.mem_range.1 hi
    rw [blockMetadata_of_before hI hb' hi'] at hx ⊢
    exact hI.declSlots _ (List.mem_map.2 ⟨i, hi, rfl⟩) x hx
  · rw [hbc] at hi
    have hm : metaAt i = 786774 + 117 * i := rfl
    obtain ⟨c1, c2⟩ := hI.carried i hi
    rw [hb _ (by omega)]
    refine ⟨c1, fun k hk => ?_⟩
    have hq : itemQwords * k = 6 * k := rfl
    show (qwordAt B' (metaAt i + 2 + itemQwords * k)).toNat < n
    rw [hb _ (by omega)]
    exact c2 k hk
  · rw [hbc] at hi
    have hm : metaAt i = 786774 + 117 * i := rfl
    obtain ⟨c1, c2⟩ := hI.declared i hi
    rw [hb _ (by omega)]
    refine ⟨c1, fun k hk => ?_⟩
    have hq : declQwords * k = 4 * k := rfl
    rw [hb _ (by omega)]
    exact c2 k hk
  · rw [hb _ (by omega)]; exact hI.recordCount_le
  · rw [hb _ (by omega)] at hi
    have hr := hI.recordCount_le
    have hm : recordItemAt i = 788647 + 8 * i := rfl
    rw [hb _ (by omega)]
    exact hI.timeoutCount_le i hi
  · rw [ha locksAt (by decide)]; exact hI.lockCount_le

/-! ## The votes of a pool -/

/-- The votes of a pool whose quadwords are the same. -/
private theorem poolVotes_same {k : Nat}
    (hc : (qwordAt B (poolAt k)).toNat ≤ 16)
    (h : ∀ j, poolAt k ≤ j → j < poolAt k + 49 → qwordAt B' j = qwordAt B j) (s : Nat) :
    poolVotes n B' k s = poolVotes n B k s := by
  unfold poolVotes
  rw [h (poolAt k) (Nat.le_refl _) (by omega)]
  refine List.filterMap_congr fun i hi => ?_
  have hi' := List.mem_range.1 hi
  have hq : voteQwords * i = 3 * i := rfl
  simp only [h (poolAt k + 1 + voteQwords * i) (by omega) (by omega),
    h (poolAt k + 1 + voteQwords * i + 1) (by omega) (by omega),
    h (poolAt k + 1 + voteQwords * i + 2) (by omega) (by omega)]

/-- The votes of a pool with one more vote after the others. -/
private theorem poolVotes_succ {k N : Nat} {v hd t : BitVec 64} (hv : v.toNat < n) (s : Nat)
    (hc' : (qwordAt B' (poolAt k)).toNat = N + 1) (hc : (qwordAt B (poolAt k)).toNat = N)
    (e1 : qwordAt B' (poolAt k + 1 + voteQwords * N) = v)
    (e2 : qwordAt B' (poolAt k + 1 + voteQwords * N + 1) = hd)
    (e3 : qwordAt B' (poolAt k + 1 + voteQwords * N + 2) = t)
    (h : ∀ j, poolAt k < j → j < poolAt k + 1 + 3 * N → qwordAt B' j = qwordAt B j) :
    poolVotes n B' k s =
      poolVotes n B k s ++ [(⟨⟨v.toNat, hv⟩, s, hd.toNat⟩, (t.toNat : Int))] := by
  subst e1 e2 e3
  unfold poolVotes
  rw [hc', hc, List.range_succ, List.filterMap_append]
  congr 1
  · refine List.filterMap_congr fun i hi => ?_
    have hi' := List.mem_range.1 hi
    have hq : voteQwords * i = 3 * i := rfl
    simp only [h (poolAt k + 1 + voteQwords * i) (by omega) (by omega),
      h (poolAt k + 1 + voteQwords * i + 1) (by omega) (by omega),
      h (poolAt k + 1 + voteQwords * i + 2) (by omega) (by omega)]
  · simp only [List.filterMap_cons, List.filterMap_nil, dite_eq_left hv]

/-- The votes of a pool, when each has its `val` below `n`. -/
private theorem mem_pool_fst {k : Nat}
    (hvals : ∀ i, i < (qwordAt B (poolAt k)).toNat →
      (qwordAt B (poolAt k + 1 + voteQwords * i)).toNat < n) {y : AC.Vote n} {s : Nat} :
    y ∈ (poolVotes n B k s).map Prod.fst ↔ ∃ i, i < (qwordAt B (poolAt k)).toNat ∧
      y.val.val = (qwordAt B (poolAt k + 1 + voteQwords * i)).toNat ∧ y.slot = s ∧
      y.head = (qwordAt B (poolAt k + 1 + voteQwords * i + 1)).toNat := by
  unfold poolVotes
  simp only [List.mem_map, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨z, ⟨i, hi, e⟩, rfl⟩
    rw [dite_eq_left (hvals i hi)] at e
    obtain rfl := Option.some.inj e
    exact ⟨i, hi, rfl, rfl, rfl⟩
  · rintro ⟨i, hi, e1, e2, e3⟩
    refine ⟨_, ⟨i, hi, dite_eq_left (hvals i hi)⟩, ?_⟩
    obtain ⟨⟨yv, hyv⟩, ys, yh⟩ := y
    dsimp only at e1 e2 e3
    subst e1 e2 e3
    rfl

private theorem vote_eq {a b : AC.Vote n} (h1 : a.val = b.val) (h2 : a.slot = b.slot)
    (h3 : a.head = b.head) : a = b := by
  cases a; cases b; simp_all

/-- A list with two different members has two members without its repeats. -/
theorem two_le_dedup {α : Type} [DecidableEq α] {L : List α} {a b : α} (ha : a ∈ L)
    (hb : b ∈ L) (hab : a ≠ b) : 2 ≤ L.dedup.length := by
  have hs : [a, b] ⊆ L.dedup := by
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact List.mem_dedup.2 ha
    · rw [List.mem_singleton.1 hz]; exact List.mem_dedup.2 hb
  have hnd : [a, b].Nodup := by simp [hab]
  exact (List.subperm_of_subset hnd hs).length_le

/-- A list with two members without its repeats has two different members. -/
theorem two_of_dedup {α : Type} [DecidableEq α] {L : List α}
    (h : 2 ≤ L.dedup.length) : ∃ a b, a ∈ L ∧ b ∈ L ∧ a ≠ b := by
  generalize hD : L.dedup = D at h
  have hnd : D.Nodup := hD ▸ List.nodup_dedup L
  have hm : ∀ z, z ∈ D → z ∈ L := fun z hz => List.mem_dedup.1 (hD ▸ hz)
  match D, h, hnd, hm with
  | [], h, _, _ => exact absurd h (Nat.not_succ_le_zero 1)
  | [_], h, _, _ => exact absurd h (Nat.not_succ_le_self 1)
  | a :: b :: r, _, hnd, hm =>
    exact ⟨a, b, hm a (by simp), hm b (by simp), fun e => by simp [e] at hnd⟩

/-- **What `.LpoolCounted` tests, on the votes of the pool**: for the vote `x` with the `val` and
the head of the quadwords, the pool of the slot of `x` holds `x` or holds two votes of its
validator. This is the test of `countedValue` and of the admission of a vote. -/
theorem poolCounted_iff {k : Nat}
    (hvals : ∀ i, i < (qwordAt B (poolAt k)).toNat →
      (qwordAt B (poolAt k + 1 + voteQwords * i)).toNat < n)
    {v hd : BitVec 64} (x : AC.Vote n) (hxv : x.val.val = v.toNat) (hxh : x.head = hd.toNat) :
    PoolCounted B (poolAt k) v hd ↔
      x ∈ (poolVotes n B k x.slot).map Prod.fst ∨
        2 ≤ (((poolVotes n B k x.slot).map Prod.fst).filter
          fun y => decide (y.val = x.val)).dedup.length := by
  constructor
  · rintro (⟨i, hi, e1, e2⟩ | ⟨i, j, hi, hj, e1, e2, hne⟩)
    · exact .inl ((mem_pool_fst hvals).2 ⟨i, hi, hxv.trans (congrArg BitVec.toNat e1).symm, rfl,
        hxh.trans (congrArg BitVec.toNat e2).symm⟩)
    · refine .inr (two_le_dedup
        (a := ⟨⟨(qwordAt B (poolAt k + 1 + voteQwords * i)).toNat, hvals i hi⟩, x.slot,
          (qwordAt B (poolAt k + 1 + voteQwords * i + 1)).toNat⟩)
        (b := ⟨⟨(qwordAt B (poolAt k + 1 + voteQwords * j)).toNat, hvals j hj⟩, x.slot,
          (qwordAt B (poolAt k + 1 + voteQwords * j + 1)).toNat⟩)
        (List.mem_filter.2 ⟨(mem_pool_fst hvals).2 ⟨i, hi, rfl, rfl, rfl⟩,
          decide_eq_true (Fin.ext ((congrArg BitVec.toNat e1).trans hxv.symm))⟩)
        (List.mem_filter.2 ⟨(mem_pool_fst hvals).2 ⟨j, hj, rfl, rfl, rfl⟩,
          decide_eq_true (Fin.ext ((congrArg BitVec.toNat e2).trans hxv.symm))⟩)
        fun e => hne (BitVec.eq_of_toNat_eq (congrArg AC.Vote.head e)))
  · rintro (hx | h2)
    · obtain ⟨i, hi, e1, -, e3⟩ := (mem_pool_fst hvals).1 hx
      exact .inl ⟨i, hi, BitVec.eq_of_toNat_eq (e1.symm.trans hxv),
        BitVec.eq_of_toNat_eq (e3.symm.trans hxh)⟩
    · obtain ⟨a, b, ha, hb, hab⟩ := two_of_dedup h2
      obtain ⟨ha1, ha2⟩ := List.mem_filter.1 ha
      obtain ⟨hb1, hb2⟩ := List.mem_filter.1 hb
      have ha2 := of_decide_eq_true ha2
      have hb2 := of_decide_eq_true hb2
      obtain ⟨i, hi, a1, a2, a3⟩ := (mem_pool_fst hvals).1 ha1
      obtain ⟨j, hj, b1, b2, b3⟩ := (mem_pool_fst hvals).1 hb1
      refine .inr ⟨i, j, hi, hj,
        BitVec.eq_of_toNat_eq (a1.symm.trans ((congrArg Fin.val ha2).trans hxv)),
        BitVec.eq_of_toNat_eq (b1.symm.trans ((congrArg Fin.val hb2).trans hxv)), fun e => ?_⟩
      exact hab (vote_eq (ha2.trans hb2.symm) (a2.trans b2.symm)
        (a3.trans ((congrArg BitVec.toNat e).trans b3.symm)))

/-- **The pool a vote enters**: that of the slot `m` for a vote of the slot `m`, that of the slot
`m − 1` for a vote of the slot `m − 1`, and none for a vote of another slot. -/
theorem admitPool_eq (B : List UInt8) (σ : BitVec 64) :
    admitPool B σ = if σ.toNat = currentSlot B then some (poolAt 1)
      else if σ.toNat + 1 = currentSlot B then some (poolAt 0) else none := by
  show admitPool B σ = if σ.toNat = (qwordAt B 788679).toNat then some 788729
    else if σ.toNat + 1 = (qwordAt B 788679).toNat then some 788680 else none
  unfold admitPool
  by_cases h : σ = qwordAt B 788679
  · rw [ite_eq_left h, ite_eq_left (congrArg BitVec.toNat h)]
  · rw [ite_eq_right h, ite_eq_right fun e => h (BitVec.eq_of_toNat_eq e)]

/-! ## The concrete state with one more vote -/

/-- The quadwords of the concrete state with one more vote in the pool at the quadword `a`. -/
private theorem admitted_qwords (hB : B.length = 6310912) {a : Nat} (ha : a + 49 ≤ 788864)
    (hN : (qwordAt B a).toNat < 16) (v hd t : BitVec 64) :
    qwordAt (admittedBytes B a v hd t) a = BitVec.ofNat 64 ((qwordAt B a).toNat + 1) ∧
      qwordAt (admittedBytes B a v hd t) (a + (1 + 3 * (qwordAt B a).toNat)) = v ∧
      qwordAt (admittedBytes B a v hd t) (a + (2 + 3 * (qwordAt B a).toNat)) = hd ∧
      qwordAt (admittedBytes B a v hd t) (a + (3 + 3 * (qwordAt B a).toNat)) = t ∧
      ∀ j, j ≠ a → j < a + (1 + 3 * (qwordAt B a).toNat) ∨
        a + (3 + 3 * (qwordAt B a).toNat) < j →
        qwordAt (admittedBytes B a v hd t) j = qwordAt B j := by
  unfold admittedBytes
  generalize (qwordAt B a).toNat = N at hN
  refine ⟨?_, ?_, ?_, ?_, fun j h1 h2 => ?_⟩ <;>
    repeat first
      | rw [qwordAt_setQword_self _ (by qword_bound)]
      | rw [qwordAt_setQword_ne _ (by qword_bound) (by omega)]

section
variable {k : Nat} {v hd t : BitVec 64}

/-- **The value after a vote enters a pool**: the pool has the vote, with the time it was
received, after its other votes. The pool 0 is that of the slot `m − 1`, and the pool 1 that of the
slot `m`. -/
theorem absNodeValue_admitted (hn : n ≤ validatorLimit) (hI : InvNode n B)
    (hB : B.length = 6310912) (hk : k < 2) (hN : (qwordAt B (poolAt k)).toNat < 16)
    (hv : v.toNat < n) :
    absNodeValue n (admittedBytes B (poolAt k) v hd t) =
      if k = 0 then { absNodeValue n B with
        poolBefore := (absNodeValue n B).poolBefore ++
          [(⟨⟨v.toNat, hv⟩, currentSlot B - 1, hd.toNat⟩, (t.toNat : Int))] }
      else { absNodeValue n B with
        pool := (absNodeValue n B).pool ++
          [(⟨⟨v.toNat, hv⟩, currentSlot B, hd.toNat⟩, (t.toNat : Int))] } := by
  have hp : poolAt k = 788680 + 49 * k := rfl
  have hp0 : poolAt 0 = 788680 := rfl
  have hp1 : poolAt 1 = 788729 := rfl
  have hq : voteQwords * (qwordAt B (poolAt k)).toNat = 3 * (qwordAt B (poolAt k)).toNat := rfl
  obtain ⟨q0, q1, q2, q3, qr⟩ := admitted_qwords hB (a := poolAt k) (by omega) hN v hd t
  have hc0 := (hI.pools 0 (by omega)).1
  have hc1 := (hI.pools 1 (by omega)).1
  have hcap : voteCapacity = 16 := rfl
  rw [absNodeValue_pools hn hI fun j hj => qr j (by omega) (by omega)]
  have hsucc : ∀ s, poolVotes n (admittedBytes B (poolAt k) v hd t) k s =
      poolVotes n B k s ++ [(⟨⟨v.toNat, hv⟩, s, hd.toNat⟩, (t.toNat : Int))] := fun s =>
    poolVotes_succ hv s (by rw [q0, toNat_small (by omega)]) rfl
      (by rw [show poolAt k + 1 + voteQwords * (qwordAt B (poolAt k)).toNat =
        poolAt k + (1 + 3 * (qwordAt B (poolAt k)).toNat) by omega]; exact q1)
      (by rw [show poolAt k + 1 + voteQwords * (qwordAt B (poolAt k)).toNat + 1 =
        poolAt k + (2 + 3 * (qwordAt B (poolAt k)).toNat) by omega]; exact q2)
      (by rw [show poolAt k + 1 + voteQwords * (qwordAt B (poolAt k)).toNat + 2 =
        poolAt k + (3 + 3 * (qwordAt B (poolAt k)).toNat) by omega]; exact q3)
      fun j h1 h2 => qr j (by omega) (by omega)
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · rw [hsucc, poolVotes_same (k := 1) (by omega)
      fun j h1 h2 => qr j (by omega) (by omega)]
    rfl
  · rw [hsucc, poolVotes_same (k := 0) (by omega)
      fun j h1 h2 => qr j (by omega) (by omega)]
    rfl

/-- **The representation invariant after a vote enters a pool.** -/
theorem InvNode_admitted (hI : InvNode n B) (hB : B.length = 6310912) (hk : k < 2)
    (hN : (qwordAt B (poolAt k)).toNat < 16) (hv : v.toNat < n) :
    InvNode n (admittedBytes B (poolAt k) v hd t) := by
  have hp : poolAt k = 788680 + 49 * k := rfl
  have hcap : voteCapacity = 16 := rfl
  obtain ⟨q0, q1, q2, q3, qr⟩ := admitted_qwords hB (a := poolAt k) (by omega) hN v hd t
  refine InvNode_pools hI (fun j hj => qr j (by omega) (by omega)) fun k' hk' => ?_
  have hp' : poolAt k' = 788680 + 49 * k' := rfl
  obtain ⟨c1, c2⟩ := hI.pools k' hk'
  by_cases e : k' = k
  · subst e
    rw [q0, toNat_small (by omega)]
    refine ⟨by omega, fun i hi => ?_⟩
    have hq : voteQwords * i = 3 * i := rfl
    by_cases ei : i = (qwordAt B (poolAt k')).toNat
    · rw [show poolAt k' + 1 + voteQwords * i =
        poolAt k' + (1 + 3 * (qwordAt B (poolAt k')).toNat) by omega, q1]
      exact hv
    · rw [qr _ (by omega) (by omega)]
      exact c2 i (by omega)
  · rw [qr _ (by omega) (by omega)]
    refine ⟨c1, fun i hi => ?_⟩
    have hq : voteQwords * i = 3 * i := rfl
    rw [qr _ (by omega) (by omega)]
    exact c2 i hi

end

end GoldilocksAsm
