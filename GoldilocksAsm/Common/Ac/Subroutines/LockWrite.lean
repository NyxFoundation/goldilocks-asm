module

public import GoldilocksAsm.Common.Ac.Subroutines.Locks
public import GoldilocksAsm.Common.Ac.Subroutines.SlotReadBack

/-! # The subroutines that write the locks

The execution of `.LlockAdd` and `.LlockStore` (`Common/Ac/Program.lean`) in kraken's semantics, in
any program that has them. The first puts one more lock after those of the lock table. The second
keeps each lock of the lock table once, at the place of the last of the locks equal to it: the list
`List.dedup` gives. `LocksStored` says which quadwords of the concrete state it leaves when the
locks fit; `absNodeValue_locksStored` reads them as the abstract value with these locks, and
`InvNode_locksStored` says that the representation invariant is kept. Nothing in this file defines
how an instruction executes. -/

public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks
open Kraken (WellFormedLayout)
open Std.ExtHashMap

/-! ## What the subroutine leaves -/

/-- The concrete state `B'` is `B` with the locks `K` in place of its own. -/
structure LocksStored (B B' : List UInt8) (K : List AC.Lock) : Prop where
  length : B'.length = B.length
  count : (qwordAt B' 788794).toNat = K.length
  block : ∀ i (h : i < K.length), (qwordAt B' (788795 + 4 * i)).toNat = K[i].block
  slot : ∀ i (h : i < K.length), (qwordAt B' (788796 + 4 * i)).toNat = K[i].slot
  fast : ∀ i (h : i < K.length), qwordAt B' (788797 + 4 * i) = if K[i].fast then 1#64 else 0#64
  expiry : ∀ i (h : i < K.length), (qwordAt B' (788798 + 4 * i)).toNat = K[i].expiry
  rest : ∀ j, j < 788794 ∨ 788795 + 4 * K.length ≤ j → qwordAt B' j = qwordAt B j

section
variable {n : Nat} {B B' : List UInt8} {K : List AC.Lock}

/-- The locks of the concrete state are the locks stored. -/
theorem LocksStored.lockItems (h : LocksStored B B' K) : lockItems B' = K := by
  refine List.ext_getElem ((length_lockItems B').trans h.count) fun i h1 h2 => ?_
  rw [getElem_lockItems B' h1, h.block i h2, h.slot i h2, h.fast i h2, h.expiry i h2]
  generalize K[i] = l
  obtain ⟨b, s, f, e⟩ := l
  cases f <;> rfl

/-- The votes of a pool depend on the quadwords before the locks alone. -/
private theorem poolVotes_of_before (hI : InvNode n B)
    (h : ∀ j, j < 788794 → qwordAt B' j = qwordAt B j) {k : Nat} (hk : k < 2) (s : Nat) :
    poolVotes n B' k s = poolVotes n B k s := by
  have h1 : voteCapacity = 16 := rfl
  have hp : poolAt k = 788680 + 49 * k := rfl
  have hc := (hI.pools k hk).1
  unfold poolVotes
  rw [h (poolAt k) (by omega)]
  refine List.filterMap_congr fun i hi => ?_
  have hi' := List.mem_range.1 hi
  have hq : voteQwords * i = 3 * i := rfl
  simp only [h (poolAt k + 1 + voteQwords * i) (by omega),
    h (poolAt k + 1 + voteQwords * i + 1) (by omega),
    h (poolAt k + 1 + voteQwords * i + 2) (by omega)]

/-- **The value after the locks are stored**: the locks alone have changed. -/
theorem absNodeValue_locksStored (hn : n ≤ validatorLimit) (hI : InvNode n B)
    (hK : K.length ≤ lockCapacity) (h : LocksStored B B' K) :
    absNodeValue n B' = { absNodeValue n B with locks := K } := by
  have hcap : lockCapacity = 16 := rfl
  have hb : ∀ j, j < 788794 → qwordAt B' j = qwordAt B j := fun j hj => h.rest j (.inl hj)
  have ha : ∀ j, 788859 ≤ j → qwordAt B' j = qwordAt B j := fun j hj => h.rest j (.inr (by omega))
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
  have e5 := poolVotes_of_before hI hb (k := 0) (by omega) (currentSlot B - 1)
  have e6 := poolVotes_of_before hI hb (k := 1) (by omega) (currentSlot B)
  have e7 : savedRoots B' = savedRoots B := by
    have hs : savedAt = 788778 := rfl
    unfold savedRoots optionAt
    refine List.map_congr_left fun i hi => ?_
    have hi' : i < 8 := List.mem_range.1 hi
    rw [hb (savedAt + 2 * i) (by omega), hb (savedAt + 2 * i + 1) (by omega)]
  have e8 := h.lockItems
  show AbsNodeValue.mk _ _ _ _ _ _ _ _ _ _ _ = _
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  simp only [optionAt, ha latestConfirmedAt (by decide), ha votedSlotAt (by decide),
    ha (votedSlotAt + 1) (by decide), ha restartTimeAt (by decide),
    ha (restartTimeAt + 1) (by decide)]
  rfl

/-- **The representation invariant after the locks are stored.** -/
theorem InvNode_locksStored (hI : InvNode n B) (hK : K.length ≤ lockCapacity)
    (h : LocksStored B B' K) : InvNode n B' := by
  have hb : ∀ j, j < 788794 → qwordAt B' j = qwordAt B j := fun j hj => h.rest j (.inl hj)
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
  refine ⟨hI.sigma.of_sigma hσ, ?_, fun i hi => ?_, fun i hi => ?_, ?_, fun i hi => ?_,
    fun k hk => ?_, ?_⟩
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
  · have hv : voteCapacity = 16 := rfl
    have hp : poolAt k = 788680 + 49 * k := rfl
    obtain ⟨c1, c2⟩ := hI.pools k hk
    rw [hb _ (by omega)]
    refine ⟨c1, fun i hi => ?_⟩
    have hq : voteQwords * i = 3 * i := rfl
    rw [hb _ (by omega)]
    exact c2 i hi
  · show (qwordAt B' 788794).toNat ≤ lockCapacity
    rw [h.count]; exact hK

end

/-! ## The locks of a lock table, one by one -/

/-- One more lock after those of a lock table: its four quadwords, and the number of locks. -/
private theorem LockTable.push {T : List UInt8} {L : List AC.Lock} (hL : LockTable T L)
    (hLl : L.length < 18) (l : AC.Lock) {v1 v2 v3 v4 : BitVec 64} (e1 : v1.toNat = l.block)
    (e2 : v2.toNat = l.slot) (e3 : v3 = if l.fast then 1#64 else 0#64)
    (e4 : v4.toNat = l.expiry) {T' : List UInt8}
    (hT' : T' = setQword (setQword (setQword (setQword (setQword T (1111 + 4 * L.length) v1)
      (1112 + 4 * L.length) v2) (1113 + 4 * L.length) v3) (1114 + 4 * L.length) v4) 1110
      (BitVec.ofNat 64 (L.length + 1))) :
    LockTable T' (L ++ [l]) ∧ T'.length = T.length ∧
      ∀ j, j < 1110 → qwordAt T' j = qwordAt T j := by
  subst hT'
  have hTl : 9464 ≤ T.length := hL.length
  have hlast : ∀ a (ha : a < (L ++ [l]).length), ¬ a < L.length → (L ++ [l])[a] = l := by
    intro a ha hn
    have ea : a = L.length := by
      simp at ha
      omega
    subst ea
    simp
  have hle : ∀ a, a < (L ++ [l]).length → a ≤ L.length := by
    intro a ha
    simp at ha
    omega
  have hlen : (setQword (setQword (setQword (setQword (setQword T (1111 + 4 * L.length) v1)
      (1112 + 4 * L.length) v2) (1113 + 4 * L.length) v3) (1114 + 4 * L.length) v4) 1110
      (BitVec.ofNat 64 (L.length + 1))).length = T.length := by
    repeat rw [length_setQword _ (by qword_bound)]
  refine ⟨⟨by rw [hlen]; exact hTl, ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_,
    fun a ha => ?_⟩, hlen, fun j hj => ?_⟩
  · rw [qwordAt_setQword_self _ (by qword_bound), toNat_small (by omega)]
    simp
  · have hal := hle a ha
    by_cases e : a < L.length
    · rw [List.getElem_append_left e]
      repeat rw [qwordAt_setQword_ne _ (by qword_bound) (by omega)]
      exact hL.block a e
    · rw [hlast a ha e, show a = L.length by omega]
      rw [qwordAt_setQword_ne _ (by qword_bound) (by omega),
        qwordAt_setQword_ne _ (by qword_bound) (by omega),
        qwordAt_setQword_ne _ (by qword_bound) (by omega),
        qwordAt_setQword_ne _ (by qword_bound) (by omega),
        qwordAt_setQword_self _ (by qword_bound)]
      exact e1
  · have hal := hle a ha
    by_cases e : a < L.length
    · rw [List.getElem_append_left e]
      repeat rw [qwordAt_setQword_ne _ (by qword_bound) (by omega)]
      exact hL.slot a e
    · rw [hlast a ha e, show a = L.length by omega]
      rw [qwordAt_setQword_ne _ (by qword_bound) (by omega),
        qwordAt_setQword_ne _ (by qword_bound) (by omega),
        qwordAt_setQword_ne _ (by qword_bound) (by omega),
        qwordAt_setQword_self _ (by qword_bound)]
      exact e2
  · have hal := hle a ha
    by_cases e : a < L.length
    · rw [List.getElem_append_left e]
      repeat rw [qwordAt_setQword_ne _ (by qword_bound) (by omega)]
      exact hL.fast a e
    · rw [hlast a ha e, show a = L.length by omega]
      rw [qwordAt_setQword_ne _ (by qword_bound) (by omega),
        qwordAt_setQword_ne _ (by qword_bound) (by omega),
        qwordAt_setQword_self _ (by qword_bound)]
      exact e3
  · have hal := hle a ha
    by_cases e : a < L.length
    · rw [List.getElem_append_left e]
      repeat rw [qwordAt_setQword_ne _ (by qword_bound) (by omega)]
      exact hL.expiry a e
    · rw [hlast a ha e, show a = L.length by omega]
      rw [qwordAt_setQword_ne _ (by qword_bound) (by omega),
        qwordAt_setQword_self _ (by qword_bound)]
      exact e4
  · repeat rw [qwordAt_setQword_ne _ (by qword_bound) (by omega)]

/-- Two locks of a lock table are equal when their four quadwords are. -/
private theorem lock_eq_iff {T : List UInt8} {L : List AC.Lock} (hL : LockTable T L) {i j : Nat}
    (hi : i < L.length) (hj : j < L.length) :
    L[i] = L[j] ↔ qwordAt T (1111 + 4 * i) = qwordAt T (1111 + 4 * j) ∧
      qwordAt T (1112 + 4 * i) = qwordAt T (1112 + 4 * j) ∧
      qwordAt T (1113 + 4 * i) = qwordAt T (1113 + 4 * j) ∧
      qwordAt T (1114 + 4 * i) = qwordAt T (1114 + 4 * j) := by
  have b1 := hL.block i hi
  have b2 := hL.block j hj
  have s1 := hL.slot i hi
  have s2 := hL.slot j hj
  have f1 := hL.fast i hi
  have f2 := hL.fast j hj
  have x1 := hL.expiry i hi
  have x2 := hL.expiry j hj
  constructor
  · intro e
    exact ⟨BitVec.eq_of_toNat_eq (by rw [b1, b2, e]), BitVec.eq_of_toNat_eq (by rw [s1, s2, e]),
      by rw [f1, f2, e], BitVec.eq_of_toNat_eq (by rw [x1, x2, e])⟩
  · rintro ⟨e1, e2, e3, e4⟩
    rw [e1] at b1
    rw [e2] at s1
    rw [e3] at f1
    rw [e4] at x1
    have hb : L[i].block = L[j].block := b1.symm.trans b2
    have hs : L[i].slot = L[j].slot := s1.symm.trans s2
    have hx : L[i].expiry = L[j].expiry := x1.symm.trans x2
    have hf : L[i].fast = L[j].fast := by
      have hff := f1.symm.trans f2
      cases c1 : L[i].fast <;> cases c2 : L[j].fast <;> rw [c1, c2] at hff <;>
        exact absurd hff (by decide)
    have key : ∀ a c : AC.Lock, a.block = c.block → a.slot = c.slot → a.fast = c.fast →
        a.expiry = c.expiry → a = c := by
      rintro ⟨⟩ ⟨⟩ h1 h2 h3 h4
      simp only [AC.Lock.mk.injEq]
      exact ⟨h1, h2, h3, h4⟩
    exact key _ _ hb hs hf hx

/-- What the lock table `T'` holds while the locks of `T` are gone over: the locks `K` that stay so
far, at its start, and the quadwords of `T` before the locks and from the lock `i` on. -/
private structure Storing (T T' : List UInt8) (K : List AC.Lock) (i : Nat) : Prop where
  length : T'.length = T.length
  block : ∀ a (h : a < K.length), (qwordAt T' (1111 + 4 * a)).toNat = K[a].block
  slot : ∀ a (h : a < K.length), (qwordAt T' (1112 + 4 * a)).toNat = K[a].slot
  fast : ∀ a (h : a < K.length), qwordAt T' (1113 + 4 * a) = if K[a].fast then 1#64 else 0#64
  expiry : ∀ a (h : a < K.length), (qwordAt T' (1114 + 4 * a)).toNat = K[a].expiry
  rest : ∀ j, j < 1111 ∨ 1111 + 4 * i ≤ j → qwordAt T' j = qwordAt T j

/-- The lock `i` stays: its four quadwords go after the locks that stay so far. -/
private theorem Storing.push {T T' : List UInt8} {K L : List AC.Lock} {i : Nat}
    (hL : LockTable T L) (hLl : L.length ≤ 18) (h : Storing T T' K i) (hi : i < L.length)
    (hK : K.length ≤ i) :
    Storing T (setQword (setQword (setQword (setQword T' (1111 + 4 * K.length)
      (qwordAt T' (1111 + 4 * i))) (1112 + 4 * K.length) (qwordAt T' (1112 + 4 * i)))
      (1113 + 4 * K.length) (qwordAt T' (1113 + 4 * i))) (1114 + 4 * K.length)
      (qwordAt T' (1114 + 4 * i))) (K ++ [L[i]]) (i + 1) := by
  have hTl : 9464 ≤ T'.length := by rw [h.length]; exact hL.length
  have r : ∀ x, 1111 + 4 * i ≤ x → qwordAt T' x = qwordAt T x := fun x hx => h.rest x (.inr hx)
  have hlast : ∀ a (ha : a < (K ++ [L[i]]).length), ¬ a < K.length → (K ++ [L[i]])[a] = L[i] := by
    intro a ha hn
    have ea : a = K.length := by
      simp at ha
      omega
    subst ea
    simp
  have hle : ∀ a, a < (K ++ [L[i]]).length → a ≤ K.length := by
    intro a ha
    simp at ha
    omega
  refine ⟨?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun j hj => ?_⟩
  · repeat rw [length_setQword _ (by qword_bound)]
    exact h.length
  · have hal := hle a ha
    by_cases e : a < K.length
    · rw [List.getElem_append_left e]
      repeat rw [qwordAt_setQword_ne _ (by qword_bound) (by omega)]
      exact h.block a e
    · rw [hlast a ha e, show a = K.length by omega]
      rw [qwordAt_setQword_ne _ (by qword_bound) (by omega),
        qwordAt_setQword_ne _ (by qword_bound) (by omega),
        qwordAt_setQword_ne _ (by qword_bound) (by omega),
        qwordAt_setQword_self _ (by qword_bound)]
      rw [r _ (by omega)]
      exact hL.block i hi
  · have hal := hle a ha
    by_cases e : a < K.length
    · rw [List.getElem_append_left e]
      repeat rw [qwordAt_setQword_ne _ (by qword_bound) (by omega)]
      exact h.slot a e
    · rw [hlast a ha e, show a = K.length by omega]
      rw [qwordAt_setQword_ne _ (by qword_bound) (by omega),
        qwordAt_setQword_ne _ (by qword_bound) (by omega),
        qwordAt_setQword_self _ (by qword_bound)]
      rw [r _ (by omega)]
      exact hL.slot i hi
  · have hal := hle a ha
    by_cases e : a < K.length
    · rw [List.getElem_append_left e]
      repeat rw [qwordAt_setQword_ne _ (by qword_bound) (by omega)]
      exact h.fast a e
    · rw [hlast a ha e, show a = K.length by omega]
      rw [qwordAt_setQword_ne _ (by qword_bound) (by omega),
        qwordAt_setQword_self _ (by qword_bound)]
      rw [r _ (by omega)]
      exact hL.fast i hi
  · have hal := hle a ha
    by_cases e : a < K.length
    · rw [List.getElem_append_left e]
      repeat rw [qwordAt_setQword_ne _ (by qword_bound) (by omega)]
      exact h.expiry a e
    · rw [hlast a ha e, show a = K.length by omega]
      rw [qwordAt_setQword_self _ (by qword_bound)]
      rw [r _ (by omega)]
      exact hL.expiry i hi
  · repeat rw [qwordAt_setQword_ne _ (by qword_bound) (by omega)]
    exact h.rest j (by omega)

/-- A lock that is there again later does not stay. -/
private theorem dedup_drop_of_mem {L : List AC.Lock} {i j : Nat} (hi : i < L.length)
    (hj : j < L.length) (hij : i < j) (e : L[i] = L[j]) :
    (L.drop i).dedup = (L.drop (i + 1)).dedup := by
  rw [List.drop_eq_getElem_cons hi]
  refine List.dedup_cons_of_mem ?_
  rw [List.mem_iff_getElem?]
  refine ⟨j - (i + 1), ?_⟩
  rw [List.getElem?_drop, show i + 1 + (j - (i + 1)) = j by omega, List.getElem?_eq_getElem hj, e]

/-- A lock that is not there again later stays. -/
private theorem dedup_drop_of_notMem {L : List AC.Lock} {i : Nat} (hi : i < L.length)
    (h : ∀ a (ha : a < L.length), i < a → L[a] ≠ L[i]) :
    (L.drop i).dedup = L[i] :: (L.drop (i + 1)).dedup := by
  rw [List.drop_eq_getElem_cons hi]
  refine List.dedup_cons_of_notMem fun hm => ?_
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hm
  rw [List.getElem?_drop] at ha
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 ha
  exact h _ h1 (by omega) h2

/-! ## The execution -/

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {b : Nat}
  {s : MachineData} {f : StatusFlags} {p q w : BitVec 64} {R : Mem 64 → Prop} {g : Reg64s}
  {m : Mem 64} {B T S : List UInt8} {k bv : Nat} {ra : Int64}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post
local notation "addRegs" =>
  ([Reg64.rax, Reg64.rcx, Reg64.rdx, Reg64.r8, Reg64.r10, Reg64.r11] : List Reg64)
local notation "storeRegs" =>
  ([Reg64.rax, Reg64.rcx, Reg64.rdx, Reg64.r8, Reg64.r9, Reg64.r10] : List Reg64)

/-- **`.LlockAdd`**: the lock table gets one more lock, on the viable ancestor of a block. `d` is
the index of that block, as `.LviableAncestor` gives it. -/
theorem lockAdd_exec (hQ : HasAt P lockAdd b) (hV : HasAt P viableAncestor bv)
    (h : Setup p q w R g m B T S (k + 2)) (hT : IsTable B T) (hc : blockCount B ≤ 16)
    {L : List AC.Lock} (hL : LockTable T L) (hLl : L.length < 18) {a : Nat} (ha : a ≤ 16)
    (hr : g.get64 .rdx = BitVec.ofNat 64 a) {σ x : BitVec 64} {fb : Bool}
    (hσ : g.get64 .rcx = σ) (hf : g.get64 .r8 = if fb then 1#64 else 0#64)
    (hx : g.get64 .r9 = x) (hk : 8 * (k + 3) ≤ S.length) (hra : qwordAt S (k + 2) = ra.toBitVec)
    (done : ∀ g' f' m' T' S' d, Keeps (.rsp :: addRegs) g g' →
      Setup p q w R g' m' B T' S' (k + 3) → SameAbove (k + 2) S S' →
      IsNewestTo (fun y => a < blockCount B ∧ AncOf B y a ∧ CandidateAt B y) (blockCount B) d →
      LockTable T' (L ++
        [{ block := blockRoot B d, slot := σ.toNat, fast := fb, expiry := x.toNat }]) →
      T'.length = T.length → (∀ j, j < 1110 → qwordAt T' j = qwordAt T j) →
      Runs ⟨stateOf s g' f' m', ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have hBl := h.stateLength
  have hTl := hL.length
  refine label_step (hQ.code 0 _ rfl) (mov_step (hQ.code 1 _ rfl) (reads_reg hσ) ?_)
  refine push_sub (hQ.code 2 _ rfl) (h.keeps (l := [.r10]) (by keeps_set) (by decide)) (by omega)
    ((get64_set64_ne _ _ (by decide)).trans hf) fun g2 m2 S2 hg2 h2 hS2 hs2 => ?_
  have hS2l : S2.length = S.length := hS2.1
  refine call_viableAncestor (hQ.code 3 _ rfl) hV h2 hT ha
    ((hg2 .rdx (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hr)) hc (by omega)
    fun g3 f3 m3 S3 d hg3 h3 hS3 hax3 hd => ?_
  have hS3l : S3.length = S2.length := hS3.1
  have hd16 : d ≤ 16 := by rcases hd with ⟨e, -⟩ | ⟨e, -⟩ <;> omega
  have hg03 : Keeps (.rsp :: addRegs) g g3 :=
    (((Keeps.refl _ g).set (by decide) _).trans (hg2.mono (by decide))).trans
      (hg3.mono (by decide))
  have h103 : g3.get64 .r10 = σ :=
    (hg3 .r10 (by decide)).trans ((hg2 .r10 (by decide)).trans (get64_set64_self _ _ _))
  have h93 : g3.get64 .r9 = x :=
    (hg3 .r9 (by decide)).trans ((hg2 .r9 (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans hx))
  generalize hrt : qwordAt B (102 + 49167 * d) = rt
  have hroot : rt.toNat = blockRoot B d := by
    rw [← hrt]; unfold blockRoot; rw [blockAt_eq]
  refine mov_step (hQ.code 4 _ rfl) (reads_reg hax3) (const_step (hQ.code 5 _ rfl)
    (c := BitVec.ofNat 64 49167) rfl (mulx_step (hQ.code 6 _ rfl) (x := BitVec.ofNat 64 d)
      (y := BitVec.ofNat 64 49167) (w := BitVec.ofNat 64 (49167 * d)) rfl rfl
      (by rw [toNat_small (by omega), toNat_small (by omega), toNat_small (by omega)])
      fun u => ?_))
  refine regs_named fun g4 e4 => ?_
  have hg04 : Keeps (.rsp :: addRegs) g g4 := by
    rw [e4]
    repeat (refine Keeps.set ?_ (by decide) _)
    exact hg03
  have h4 : Setup p q w R g4 m3 B T S3 (k + 1) := by
    rw [e4]; exact h3.keeps (l := [.rdx, .rcx, .r8]) (by keeps_set) (by decide)
  have hcx4 : g4.get64 .rcx = BitVec.ofNat 64 (49167 * d) := by rw [e4]; reg_read
  have h104 : g4.get64 .r10 = σ := by rw [e4]; reg_read; exact h103
  have h94 : g4.get64 .r9 = x := by rw [e4]; reg_read; exact h93
  clear e4
  refine mov_step (hQ.code 7 _ rfl) (reads_index (102 + 49167 * d) h4.mem (by omega) h4.stateLe
    (addr_index (b := 102) (i := 49167 * d) h4.rdi hcx4 rfl) hrt) ?_
  refine mov_step (hQ.code 8 _ rfl) (v := BitVec.ofNat 64 L.length)
    (reads_mem 1110 h4.table (by omega) h4.tableLe
      (addr_of ((get64_set64_ne _ _ (by decide)).trans h4.rsi) rfl)
      (by rw [← hL.count]; simp)) ?_
  refine mov_step (hQ.code 9 _ rfl) (reads_reg (v := BitVec.ofNat 64 L.length)
    (get64_set64_self _ _ _)) (add_step (hQ.code 10 _ rfl)
    (v := BitVec.ofNat 64 (2 * L.length)) (ofNat_double _) fun f => add_step (hQ.code 11 _ rfl)
    (v := BitVec.ofNat 64 (2 * (2 * L.length))) (ofNat_double _) fun f => ?_)
  refine regs_named fun g5 e5 => ?_
  have hg05 : Keeps (.rsp :: addRegs) g g5 := by
    rw [e5]
    repeat (refine Keeps.set ?_ (by decide) _)
    exact hg04
  have h5 : Setup p q w R g5 m3 B T S3 (k + 1) := by
    rw [e5]; exact h4.keeps (l := [.rax, .rcx, .r8]) (by keeps_set) (by decide)
  have hax5 : g5.get64 .rax = rt := by rw [e5]; reg_read
  have hcx5 : g5.get64 .rcx = BitVec.ofNat 64 L.length := by rw [e5]; reg_read
  have h85 : g5.get64 .r8 = BitVec.ofNat 64 (4 * L.length) := by
    rw [e5]; reg_read; congr 1; omega
  have h105 : g5.get64 .r10 = σ := by rw [e5]; reg_read; exact h104
  have h95 : g5.get64 .r9 = x := by rw [e5]; reg_read; exact h94
  clear e5
  refine store_index_step (1111 + 4 * L.length) (hQ.code 12 _ rfl) h5.table (by omega) h5.tableLe
    (addr_index (b := 1111) (i := 4 * L.length) h5.rsi h85 rfl) hax5 fun m6 hm6 => ?_
  have hl6 : (setQword T (1111 + 4 * L.length) rt).length = T.length :=
    length_setQword _ (by omega)
  have h6 := h5.setTable hm6 hl6
  refine store_index_step (1112 + 4 * L.length) (hQ.code 13 _ rfl) h6.table (by omega) h6.tableLe
    (addr_index (b := 1112) (i := 4 * L.length) h6.rsi h85 rfl) h105 fun m7 hm7 => ?_
  have hl7 : (setQword (setQword T (1111 + 4 * L.length) rt) (1112 + 4 * L.length) σ).length =
      T.length := (length_setQword _ (by omega)).trans hl6
  have h7 := h6.setTable hm7 ((length_setQword _ (by omega)))
  refine pop_step (hQ.code 14 _ rfl) h7.stack (k := k + 1) (by omega) h7.stackLength h7.rsp
    ((hS3.2 _ (Nat.le_refl _)).trans hs2) ?_
  have h8 := h7.pop .rax (by decide) (if fb then 1#64 else 0#64)
  refine store_index_step (1113 + 4 * L.length) (hQ.code 15 _ rfl) h8.table (by omega) h8.tableLe
    (addr_index (b := 1113) (i := 4 * L.length) h8.rsi
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h85)) rfl)
    (get64_set64_self _ _ _) fun m9 hm9 => ?_
  have hl9 : (setQword (setQword (setQword T (1111 + 4 * L.length) rt) (1112 + 4 * L.length) σ)
      (1113 + 4 * L.length) (if fb then 1#64 else 0#64)).length = T.length :=
    (length_setQword _ (by omega)).trans hl7
  have h9 := h8.setTable hm9 (length_setQword _ (by omega))
  refine store_index_step (1114 + 4 * L.length) (hQ.code 16 _ rfl) h9.table (by omega) h9.tableLe
    (addr_index (b := 1114) (i := 4 * L.length) h9.rsi
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h85)) rfl)
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h95))
    fun m10 hm10 => ?_
  have hl10 : (setQword (setQword (setQword (setQword T (1111 + 4 * L.length) rt)
      (1112 + 4 * L.length) σ) (1113 + 4 * L.length) (if fb then 1#64 else 0#64))
      (1114 + 4 * L.length) x).length = T.length := (length_setQword _ (by omega)).trans hl9
  have h10 := h9.setTable hm10 (length_setQword _ (by omega))
  refine inc_step (hQ.code 17 _ rfl) (v := BitVec.ofNat 64 (L.length + 1))
    (by rw [(get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hcx5)]
        exact ofNat_succ _) fun f => ?_
  have h11 := h10.keeps (l := [.rcx]) (g' := ((g5.set64 .rsp (w + BitVec.ofNat 64
    (8 * (k + 1 + 1)))).set64 .rax (if fb then 1#64 else 0#64)).set64 .rcx
    (BitVec.ofNat 64 (L.length + 1))) (by keeps_set) (by decide)
  refine store_step 1110 (hQ.code 18 _ rfl) h11.table (by omega) h11.tableLe
    (addr_of h11.rsi rfl) (get64_set64_self _ _ _) fun m12 hm12 => ?_
  obtain ⟨hLT, hlT, hbef⟩ := hL.push hLl
    { block := blockRoot B d, slot := σ.toNat, fast := fb, expiry := x.toNat } hroot rfl rfl rfl
    rfl
  have h12 := h11.setTable hm12 (length_setQword _ (by omega))
  refine return_sub (hQ.code 19 _ rfl) h12 (by omega)
    ((hS3.2 _ (by omega)).trans ((hS2.2 _ (Nat.le_refl _)).trans hra)) fun h13 => ?_
  exact done _ _ _ _ S3 d ((((hg05.set (by decide) _).set (by decide) _).set (by decide) _).set
    (by decide) _) h13 (hS2.trans (hS3.mono (by omega))) hd hLT hlT hbef

/-- A call of `.LlockAdd`. -/
theorem call_lockAdd {i : Nat} (hd : P[i]? = some (callTo ".LlockAdd"))
    (hQ : HasAt P lockAdd b) (hV : HasAt P viableAncestor bv)
    (h : Setup p q w R g m B T S (k + 3)) (hT : IsTable B T) (hc : blockCount B ≤ 16)
    {L : List AC.Lock} (hL : LockTable T L) (hLl : L.length < 18) {a : Nat} (ha : a ≤ 16)
    (hr : g.get64 .rdx = BitVec.ofNat 64 a) {σ x : BitVec 64} {fb : Bool}
    (hσ : g.get64 .rcx = σ) (hf : g.get64 .r8 = if fb then 1#64 else 0#64)
    (hx : g.get64 .r9 = x) (hk : 8 * (k + 3) ≤ S.length)
    (done : ∀ g' f' m' T' S' d, Keeps addRegs g g' → Setup p q w R g' m' B T' S' (k + 3) →
      SameAbove (k + 3) S S' →
      IsNewestTo (fun y => a < blockCount B ∧ AncOf B y a ∧ CandidateAt B y) (blockCount B) d →
      LockTable T' (L ++
        [{ block := blockRoot B d, slot := σ.toNat, fast := fb, expiry := x.toNat }]) →
      T'.length = T.length → (∀ j, j < 1110 → qwordAt T' j = qwordAt T j) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  call_sub _ hd (hQ.label _ 0 rfl) h hk fun m' S' h' hS hra =>
    lockAdd_exec hQ hV h' hT hc hL hLl ha ((get64_set64_ne _ _ (by decide)).trans hr)
      ((get64_set64_ne _ _ (by decide)).trans hσ) ((get64_set64_ne _ _ (by decide)).trans hf)
      ((get64_set64_ne _ _ (by decide)).trans hx) (by rw [hS.1]; exact hk) hra
      fun g2 f2 m2 T2 S2 d hg2 h2 hS2 hd2 hLT hl hb =>
      done _ _ _ T2 S2 d ((((Keeps.refl (.rsp :: addRegs) g).set (by decide) _).trans
        hg2).restore (h2.rsp.trans h.rsp.symm)) h2 (hS.trans (hS2.mono (Nat.le_succ _))) hd2 hLT
        hl hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- **`.LlockStore`**: each lock of the lock table stays once, and the locks go to the concrete
state when they fit. -/
theorem lockStore_exec (hQ : HasAt P lockStore b) (h : Setup p q w R g m B T S k)
    {L : List AC.Lock} (hL : LockTable T L) (hLl : L.length ≤ 18) (hk : 8 * (k + 1) ≤ S.length)
    (hra : qwordAt S k = ra.toBitVec)
    (done : ∀ g' f' m' T' B', Keeps (.rsp :: storeRegs) g g' →
      Setup p q w R g' m' B' T' S (k + 1) → LockTable T' L.dedup → T'.length = T.length →
      (∀ j, j < 1110 → qwordAt T' j = qwordAt T j) →
      ((L.dedup.length ≤ 16 ∧ g'.get64 .rax = 1#64 ∧ LocksStored B B' L.dedup) ∨
        (16 < L.dedup.length ∧ g'.get64 .rax = 0#64 ∧ B' = B)) →
      Runs ⟨stateOf s g' f' m', ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have hBl := h.stateLength
  have hTl := hL.length
  have hdl : L.dedup.length ≤ L.length := (List.dedup_sublist L).length_le
  -- From the count of the locks that stay on.
  have fin : ∀ g1 f1 m1 T1 i, Keeps storeRegs g g1 → Setup p q w R g1 m1 B T1 S k →
      Storing T T1 L.dedup i → g1.get64 .rdx = BitVec.ofNat 64 (4 * L.dedup.length) →
      g1.get64 .r10 = BitVec.ofNat 64 L.dedup.length →
      Runs ⟨stateOf s g1 f1 m1, (exe).addrOf (b + 43)⟩ := by
    intro g1 f1 m1 T1 i hg1 h1 hst hdx h10
    generalize hKd : L.dedup = K at hst hdx h10 hdl done
    have hT1l : T1.length = T.length := hst.length
    refine label_step (hQ.code 43 _ rfl) (store_step 1110 (hQ.code 44 _ rfl) h1.table (by omega)
      h1.tableLe (addr_of h1.rsi rfl) h10 fun m2 hm2 => ?_)
    have hT2l : (setQword T1 1110 (BitVec.ofNat 64 K.length)).length = T1.length :=
      length_setQword _ (by omega)
    have h2 := h1.setTable hm2 hT2l
    have hLT : LockTable (setQword T1 1110 (BitVec.ofNat 64 K.length)) K := by
      refine ⟨by omega, ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
      · rw [qwordAt_setQword_self _ (by omega), toNat_small (by omega)]
      · rw [qwordAt_setQword_ne _ (by omega) (by omega)]; exact hst.block a ha
      · rw [qwordAt_setQword_ne _ (by omega) (by omega)]; exact hst.slot a ha
      · rw [qwordAt_setQword_ne _ (by omega) (by omega)]; exact hst.fast a ha
      · rw [qwordAt_setQword_ne _ (by omega) (by omega)]; exact hst.expiry a ha
    have hbef : ∀ j, j < 1110 →
        qwordAt (setQword T1 1110 (BitVec.ofNat 64 K.length)) j = qwordAt T j := fun j hj => by
      rw [qwordAt_setQword_ne _ (by omega) (by omega)]; exact hst.rest j (.inl (by omega))
    generalize setQword T1 1110 (BitVec.ofNat 64 K.length) = T2 at hT2l h2 hLT hbef
    have hT2 : 9464 ≤ T2.length := hLT.length
    refine clear_step (hQ.code 45 _ rfl) fun f => const_step (hQ.code 46 _ rfl)
      (c := BitVec.ofNat 64 16) rfl ?_
    refine regs_named fun g2 e2 => ?_
    have hg2 : Keeps storeRegs g g2 := by
      rw [e2]; exact (hg1.set (by decide) _).set (by decide) _
    have h2' : Setup p q w R g2 m2 B T2 S k := by
      rw [e2]; exact h2.keeps (l := [.rax, .rcx]) (by keeps_set) (by decide)
    have hax2 : g2.get64 .rax = 0#64 := by rw [e2]; reg_read
    have hcx2 : g2.get64 .rcx = BitVec.ofNat 64 16 := by rw [e2]; reg_read
    have hdx2 : g2.get64 .rdx = BitVec.ofNat 64 (4 * K.length) := by rw [e2]; reg_read; exact hdx
    have h102 : g2.get64 .r10 = BitVec.ofNat 64 K.length := by rw [e2]; reg_read; exact h10
    clear e2
    refine compare_step (hQ.code 47 _ rfl) (reads_reg hcx2) (reads_reg h102) fun f _ hcf =>
      jb_step _ (hQ.code 48 _ rfl) (hQ.label _ 60 rfl) hcf (fun hlt => ?_) fun hge => ?_
    · rw [toNat_small (by omega), toNat_small (by omega)] at hlt
      refine label_step (hQ.code 60 _ rfl) (return_sub (hQ.code 61 _ rfl) h2' hk hra fun h3 => ?_)
      exact done _ _ _ T2 B ((hg2.mono (by decide)).set (by decide) _) h3 hLT
        (hT2l.trans hT1l) hbef (.inr ⟨hlt, (get64_set64_ne _ _ (by decide)).trans hax2, rfl⟩)
    rw [toNat_small (by omega), toNat_small (by omega)] at hge
    have hK16 : K.length ≤ 16 := by omega
    -- The quadwords of the locks go to the concrete state.
    have copy : ∀ e x g' f' m' B', x + e = 4 * K.length → Keeps storeRegs g g' →
        Setup p q w R g' m' B' T2 S k → g'.get64 .rcx = BitVec.ofNat 64 x →
        g'.get64 .rdx = BitVec.ofNat 64 (4 * K.length) → B'.length = B.length →
        qwordAt B' 788794 = BitVec.ofNat 64 K.length →
        (∀ a, a < x → qwordAt B' (788795 + a) = qwordAt T2 (1111 + a)) →
        (∀ j, j < 788794 ∨ 788795 + x ≤ j → qwordAt B' j = qwordAt B j) →
        Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 51)⟩ := by
      intro e
      induction e with
      | zero =>
        intro x g' f' m' B' hx hg' h' hcx hdx' hl hcnt hcp hrest
        refine label_step (hQ.code 51 _ rfl) (compare_step (hQ.code 52 _ rfl) (reads_reg hcx)
          (reads_reg hdx') fun f _ hcf => jae_step _ (hQ.code 53 _ rfl) (hQ.label _ 58 rfl) hcf
          (fun _ => ?_) fun hlt => ?_)
        · refine label_step (hQ.code 58 _ rfl) (const_step (hQ.code 59 _ rfl) (c := 1#64) rfl
            (label_step (hQ.code 60 _ rfl) (return_sub (hQ.code 61 _ rfl)
              (h'.keeps (l := [.rax]) (by keeps_set) (by decide)) hk hra fun h3 => ?_)))
          refine done _ _ _ T2 B' (((hg'.mono (by decide)).set (by decide) _).set (by decide) _) h3
            hLT (hT2l.trans hT1l) hbef (.inl ⟨hK16, by reg_read, hl, ?_, fun a ha => ?_,
              fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun j hj => hrest j (by omega)⟩)
          · rw [hcnt, toNat_small (by omega)]
          · rw [show 788795 + 4 * a = 788795 + (4 * a) by omega, hcp _ (by omega)]
            exact hLT.block a ha
          · rw [show 788796 + 4 * a = 788795 + (4 * a + 1) by omega, hcp _ (by omega),
              show 1111 + (4 * a + 1) = 1112 + 4 * a by omega]
            exact hLT.slot a ha
          · rw [show 788797 + 4 * a = 788795 + (4 * a + 2) by omega, hcp _ (by omega),
              show 1111 + (4 * a + 2) = 1113 + 4 * a by omega]
            exact hLT.fast a ha
          · rw [show 788798 + 4 * a = 788795 + (4 * a + 3) by omega, hcp _ (by omega),
              show 1111 + (4 * a + 3) = 1114 + 4 * a by omega]
            exact hLT.expiry a ha
        · rw [toNat_small (by omega), toNat_small (by omega)] at hlt; omega
      | succ e ih =>
        intro x g' f' m' B' hx hg' h' hcx hdx' hl hcnt hcp hrest
        have hB'l := h'.stateLength
        refine label_step (hQ.code 51 _ rfl) (compare_step (hQ.code 52 _ rfl) (reads_reg hcx)
          (reads_reg hdx') fun f _ hcf => jae_step _ (hQ.code 53 _ rfl) (hQ.label _ 58 rfl) hcf
          (fun hge => ?_) fun _ => ?_)
        · rw [toNat_small (by omega), toNat_small (by omega)] at hge; omega
        refine mov_step (hQ.code 54 _ rfl) (reads_index (1111 + x) h'.table (by omega) h'.tableLe
          (addr_index (b := 1111) (i := x) h'.rsi hcx rfl) rfl) ?_
        refine store_index_step (788795 + x) (hQ.code 55 _ rfl) h'.mem (by omega) h'.stateLe
          (addr_index (b := 788795) (i := x) ((get64_set64_ne _ _ (by decide)).trans h'.rdi)
            ((get64_set64_ne _ _ (by decide)).trans hcx) rfl) (get64_set64_self _ _ _)
          fun m4 hm4 => ?_
        refine inc_step (hQ.code 56 _ rfl) (v := BitVec.ofNat 64 (x + 1))
          (by rw [(get64_set64_ne _ _ (by decide)).trans hcx]; exact ofNat_succ x) fun f =>
          jump_step _ (hQ.code 57 _ rfl) (hQ.label _ 51 rfl) ?_
        have hl4 : (setQword B' (788795 + x) (qwordAt T2 (1111 + x))).length = B'.length :=
          length_setQword _ (by omega)
        refine ih (x + 1) _ _ _ _ (by omega) ((hg'.set (by decide) _).set (by decide) _)
          (((h'.keeps (l := [.rax]) (g' := g'.set64 .rax (qwordAt T2 (1111 + x))) (by keeps_set)
            (by decide)).setState hm4 hl4).keeps (l := [.rcx]) (by keeps_set) (by decide))
          (get64_set64_self _ _ _)
          ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hdx'))
          (hl4.trans hl) ?_ (fun a ha => ?_) fun j hj => ?_
        · rw [qwordAt_setQword_ne _ (by omega) (by omega)]; exact hcnt
        · by_cases ea : a = x
          · rw [ea]; exact qwordAt_setQword_self _ (by omega)
          · rw [qwordAt_setQword_ne _ (by omega) (by omega)]; exact hcp a (by omega)
        · rw [qwordAt_setQword_ne _ (by omega) (by omega)]; exact hrest j (by omega)
    refine store_step 788794 (hQ.code 49 _ rfl) h2'.mem (by omega) h2'.stateLe
      (addr_of h2'.rdi rfl) h102 fun m3 hm3 => clear_step (hQ.code 50 _ rfl) fun f => ?_
    have hl3 : (setQword B 788794 (BitVec.ofNat 64 K.length)).length = B.length :=
      length_setQword _ (by omega)
    refine copy (4 * K.length) 0 _ _ _ _ (Nat.zero_add _) (hg2.set (by decide) _)
      ((h2'.setState hm3 hl3).keeps (l := [.rcx]) (by keeps_set) (by decide))
      (get64_set64_self _ _ _) ((get64_set64_ne _ _ (by decide)).trans hdx2) hl3
      (qwordAt_setQword_self _ (by omega)) (fun a ha => absurd ha (Nat.not_lt_zero a))
      fun j hj => qwordAt_setQword_ne _ (by omega) (by omega)
  -- The loop over the locks of the lock table.
  have loop : ∀ e i g' f' m' T' K, i + e = L.length → Keeps storeRegs g g' →
      Setup p q w R g' m' B T' S k → Storing T T' K i → K.length ≤ i →
      K ++ (L.drop i).dedup = L.dedup → g'.get64 .rcx = BitVec.ofNat 64 (4 * i) →
      g'.get64 .rdx = BitVec.ofNat 64 (4 * K.length) →
      g'.get64 .r9 = BitVec.ofNat 64 (4 * L.length) → g'.get64 .r10 = BitVec.ofNat 64 K.length →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 7)⟩ := by
    intro e
    induction e with
    | zero =>
      intro i g' f' m' T' K hi hg h' hst hKi hK hcx hdx h9 h10
      refine label_step (hQ.code 7 _ rfl) (compare_step (hQ.code 8 _ rfl) (reads_reg hcx)
        (reads_reg h9) fun f _ hcf => jae_step _ (hQ.code 9 _ rfl) (hQ.label _ 43 rfl) hcf
        (fun _ => ?_) fun hlt => ?_)
      · have hiL : i = L.length := by omega
        rw [hiL, List.drop_length, List.dedup_nil, List.append_nil] at hK
        subst hK
        exact fin _ _ _ _ i hg h' hst hdx h10
      · rw [toNat_small (by omega), toNat_small (by omega)] at hlt; omega
    | succ e ih =>
      intro i g' f' m' T' K hi hg h' hst hKi hK hcx hdx h9 h10
      have hiL : i < L.length := by omega
      have hT'l : T'.length = T.length := hst.length
      have r : ∀ x, 1111 + 4 * i ≤ x → qwordAt T' x = qwordAt T x := fun x hx =>
        hst.rest x (.inr hx)
      refine label_step (hQ.code 7 _ rfl) (compare_step (hQ.code 8 _ rfl) (reads_reg hcx)
        (reads_reg h9) fun f _ hcf => jae_step _ (hQ.code 9 _ rfl) (hQ.label _ 43 rfl) hcf
        (fun hge => ?_) fun _ => ?_)
      · rw [toNat_small (by omega), toNat_small (by omega)] at hge; omega
      -- The next lock.
      have next : ∀ g2 f2 m2 T2 K2, Keeps storeRegs g' g2 → Setup p q w R g2 m2 B T2 S k →
          Storing T T2 K2 (i + 1) → K2.length ≤ i + 1 →
          K2 ++ (L.drop (i + 1)).dedup = L.dedup → g2.get64 .rcx = BitVec.ofNat 64 (4 * i) →
          g2.get64 .rdx = BitVec.ofNat 64 (4 * K2.length) →
          g2.get64 .r9 = BitVec.ofNat 64 (4 * L.length) →
          g2.get64 .r10 = BitVec.ofNat 64 K2.length →
          Runs ⟨stateOf s g2 f2 m2, (exe).addrOf (b + 40)⟩ := by
        intro g2 f2 m2 T2 K2 hg2 h2 hst2 hK2i hK2 hcx2 hdx2 h92 h102
        refine label_step (hQ.code 40 _ rfl) (add_const_step (hQ.code 41 _ rfl)
          (w := BitVec.ofNat 64 (4 * (i + 1)))
          (by rw [hcx2]; exact (BitVec.ofNat_add (4 * i) 4).symm) fun f =>
          jump_step _ (hQ.code 42 _ rfl) (hQ.label _ 7 rfl) ?_)
        exact ih (i + 1) _ _ _ T2 K2 (by omega) ((hg.trans hg2).set (by decide) _)
          (h2.keeps (l := [.rcx]) (by keeps_set) (by decide)) hst2 hK2i hK2
          (get64_set64_self _ _ _) ((get64_set64_ne _ _ (by decide)).trans hdx2)
          ((get64_set64_ne _ _ (by decide)).trans h92)
          ((get64_set64_ne _ _ (by decide)).trans h102)
      -- The lock stays.
      have keep : ∀ g2 f2, Keeps [.rax, .r8] g' g2 →
          (∀ a (ha : a < L.length), i < a → L[a] ≠ L[i]) →
          Runs ⟨stateOf s g2 f2 m', (exe).addrOf (b + 29)⟩ := by
        intro g2 f2 hg2 hno
        have hsi : g2.get64 .rsi = q := (hg2 .rsi (by decide)).trans h'.rsi
        have hcx2 := (hg2 .rcx (by decide)).trans hcx
        have hdx2 := (hg2 .rdx (by decide)).trans hdx
        have h102 := (hg2 .r10 (by decide)).trans h10
        have h2 := h'.keeps hg2 (by decide)
        generalize hv1 : qwordAt T' (1111 + 4 * i) = v1
        generalize hv2 : qwordAt T' (1112 + 4 * i) = v2
        generalize hv3 : qwordAt T' (1113 + 4 * i) = v3
        generalize hv4 : qwordAt T' (1114 + 4 * i) = v4
        have hpush := hst.push hL hLl hiL hKi
        rw [hv1, hv2, hv3, hv4] at hpush
        refine label_step (hQ.code 29 _ rfl) (mov_step (hQ.code 30 _ rfl)
          (reads_index (1111 + 4 * i) h'.table (by omega) h'.tableLe
            (addr_index (b := 1111) (i := 4 * i) hsi hcx2 rfl) hv1) ?_)
        refine store_index_step (1111 + 4 * K.length) (hQ.code 31 _ rfl) h'.table (by omega)
          h'.tableLe (addr_index (b := 1111) (i := 4 * K.length)
            ((get64_set64_ne _ _ (by decide)).trans hsi)
            ((get64_set64_ne _ _ (by decide)).trans hdx2) rfl) (get64_set64_self _ _ _)
          fun m1 hm1 => ?_
        have hl1 : (setQword T' (1111 + 4 * K.length) v1).length = T'.length :=
          length_setQword _ (by omega)
        refine mov_step (hQ.code 32 _ rfl) (v := v2)
          (reads_index (1112 + 4 * i) hm1 (by omega) (by rw [hl1]; exact h'.tableLe)
            (addr_index (b := 1112) (i := 4 * i) ((get64_set64_ne _ _ (by decide)).trans hsi)
              ((get64_set64_ne _ _ (by decide)).trans hcx2) rfl)
            ((qwordAt_setQword_ne _ (by omega) (by omega)).trans hv2)) ?_
        refine store_index_step (1112 + 4 * K.length) (hQ.code 33 _ rfl) hm1 (by omega)
          (by rw [hl1]; exact h'.tableLe) (addr_index (b := 1112) (i := 4 * K.length)
            (by reg_read; exact hsi) (by reg_read; exact hdx2) rfl) (get64_set64_self _ _ _)
          fun m2 hm2 => ?_
        have hl2 : (setQword (setQword T' (1111 + 4 * K.length) v1) (1112 + 4 * K.length)
            v2).length = T'.length := (length_setQword _ (by omega)).trans hl1
        refine mov_step (hQ.code 34 _ rfl) (v := v3)
          (reads_index (1113 + 4 * i) hm2 (by omega) (by rw [hl2]; exact h'.tableLe)
            (addr_index (b := 1113) (i := 4 * i) (by reg_read; exact hsi)
              (by reg_read; exact hcx2) rfl)
            ((qwordAt_setQword_ne _ (by omega) (by omega)).trans
              ((qwordAt_setQword_ne _ (by omega) (by omega)).trans hv3))) ?_
        refine store_index_step (1113 + 4 * K.length) (hQ.code 35 _ rfl) hm2 (by omega)
          (by rw [hl2]; exact h'.tableLe) (addr_index (b := 1113) (i := 4 * K.length)
            (by reg_read; exact hsi) (by reg_read; exact hdx2) rfl) (get64_set64_self _ _ _)
          fun m3 hm3 => ?_
        have hl3 : (setQword (setQword (setQword T' (1111 + 4 * K.length) v1)
            (1112 + 4 * K.length) v2) (1113 + 4 * K.length) v3).length = T'.length :=
          (length_setQword _ (by omega)).trans hl2
        refine mov_step (hQ.code 36 _ rfl) (v := v4)
          (reads_index (1114 + 4 * i) hm3 (by omega) (by rw [hl3]; exact h'.tableLe)
            (addr_index (b := 1114) (i := 4 * i) (by reg_read; exact hsi)
              (by reg_read; exact hcx2) rfl)
            ((qwordAt_setQword_ne _ (by omega) (by omega)).trans
              ((qwordAt_setQword_ne _ (by omega) (by omega)).trans
                ((qwordAt_setQword_ne _ (by omega) (by omega)).trans hv4)))) ?_
        refine store_index_step (1114 + 4 * K.length) (hQ.code 37 _ rfl) hm3 (by omega)
          (by rw [hl3]; exact h'.tableLe) (addr_index (b := 1114) (i := 4 * K.length)
            (by reg_read; exact hsi) (by reg_read; exact hdx2) rfl) (get64_set64_self _ _ _)
          fun m4 hm4 => ?_
        have hl4 : (setQword (setQword (setQword (setQword T' (1111 + 4 * K.length) v1)
            (1112 + 4 * K.length) v2) (1113 + 4 * K.length) v3) (1114 + 4 * K.length) v4).length =
            T'.length := (length_setQword _ (by omega)).trans hl3
        have h4 := h2.setTable hm4 hl4
        generalize setQword (setQword (setQword (setQword T' (1111 + 4 * K.length) v1)
          (1112 + 4 * K.length) v2) (1113 + 4 * K.length) v3) (1114 + 4 * K.length) v4 = T4
          at hpush h4
        refine regs_named fun g3 e3 => ?_
        have hg3 : Keeps storeRegs g' g3 := by
          rw [e3]
          exact ((((hg2.mono (by decide)).set (by decide) _).set (by decide) _).set (by decide)
            _).set (by decide) _
        have h4' : Setup p q w R g3 m4 B T4 S k := by
          rw [e3]; exact h4.keeps (l := [.rax]) (by keeps_set) (by decide)
        have hcx3 : g3.get64 .rcx = BitVec.ofNat 64 (4 * i) := by rw [e3]; reg_read; exact hcx2
        have hdx3 : g3.get64 .rdx = BitVec.ofNat 64 (4 * K.length) := by
          rw [e3]; reg_read; exact hdx2
        have h103 : g3.get64 .r10 = BitVec.ofNat 64 K.length := by rw [e3]; reg_read; exact h102
        have h93 : g3.get64 .r9 = BitVec.ofNat 64 (4 * L.length) := by
          rw [e3]; reg_read; exact (hg2 .r9 (by decide)).trans h9
        clear e3
        refine add_const_step (hQ.code 38 _ rfl) (w := BitVec.ofNat 64 (4 * (K.length + 1)))
          (by rw [hdx3]; exact (BitVec.ofNat_add (4 * K.length) 4).symm) fun f =>
          inc_step (hQ.code 39 _ rfl) (v := BitVec.ofNat 64 (K.length + 1))
            (by rw [(get64_set64_ne _ _ (by decide)).trans h103]; exact ofNat_succ _) fun f => ?_
        have hlen : (K ++ [L[i]]).length = K.length + 1 := by simp
        refine next _ _ _ T4 (K ++ [L[i]]) ((hg3.set (by decide) _).set (by decide) _)
          (h4'.keeps (l := [.rdx, .r10]) (by keeps_set) (by decide)) hpush (by omega) ?_
          ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hcx3))
          (by rw [hlen]; exact (get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
          ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h93))
          (by rw [hlen]; exact get64_set64_self _ _ _)
        rw [List.append_assoc, List.singleton_append, ← dedup_drop_of_notMem hiL hno]
        exact hK
      -- The locks after it, one by one.
      have later : ∀ e2 j g2 f2, j + e2 = L.length → i < j → Keeps [.rax, .r8] g' g2 →
          g2.get64 .r8 = BitVec.ofNat 64 (4 * j) →
          (∀ a (ha : a < L.length), i < a → a < j → L[a] ≠ L[i]) →
          Runs ⟨stateOf s g2 f2 m', (exe).addrOf (b + 11)⟩ := by
        intro e2
        induction e2 with
        | zero =>
          intro j g2 f2 hj hij hg2 h8 hno
          have h92 := (hg2 .r9 (by decide)).trans h9
          refine label_step (hQ.code 11 _ rfl) (compare_step (hQ.code 12 _ rfl) (reads_reg h8)
            (reads_reg h92) fun f _ hcf => jae_step _ (hQ.code 13 _ rfl) (hQ.label _ 29 rfl) hcf
            (fun _ => ?_) fun hlt => ?_)
          · exact keep _ _ hg2 fun a ha hia => hno a ha hia (by omega)
          · rw [toNat_small (by omega), toNat_small (by omega)] at hlt; omega
        | succ e2 ih2 =>
          intro j g2 f2 hj hij hg2 h8 hno
          have hjL : j < L.length := by omega
          have h92 := (hg2 .r9 (by decide)).trans h9
          have hsi : g2.get64 .rsi = q := (hg2 .rsi (by decide)).trans h'.rsi
          have hcx2 := (hg2 .rcx (by decide)).trans hcx
          refine label_step (hQ.code 11 _ rfl) (compare_step (hQ.code 12 _ rfl) (reads_reg h8)
            (reads_reg h92) fun f _ hcf => jae_step _ (hQ.code 13 _ rfl) (hQ.label _ 29 rfl) hcf
            (fun hge => ?_) fun _ => ?_)
          · rw [toNat_small (by omega), toNat_small (by omega)] at hge; omega
          have hiff := lock_eq_iff hL hiL hjL
          rw [← r _ (show 1111 + 4 * i ≤ 1111 + 4 * i by omega),
            ← r _ (show 1111 + 4 * i ≤ 1111 + 4 * j by omega),
            ← r _ (show 1111 + 4 * i ≤ 1112 + 4 * i by omega),
            ← r _ (show 1111 + 4 * i ≤ 1112 + 4 * j by omega),
            ← r _ (show 1111 + 4 * i ≤ 1113 + 4 * i by omega),
            ← r _ (show 1111 + 4 * i ≤ 1113 + 4 * j by omega),
            ← r _ (show 1111 + 4 * i ≤ 1114 + 4 * i by omega),
            ← r _ (show 1111 + 4 * i ≤ 1114 + 4 * j by omega)] at hiff
          -- Another lock: the one after it.
          have other : ∀ g3 f3, Keeps [.rax] g2 g3 → L[i] ≠ L[j] →
              Runs ⟨stateOf s g3 f3 m', (exe).addrOf (b + 26)⟩ := by
            intro g3 f3 hg3 hne
            refine label_step (hQ.code 26 _ rfl) (add_const_step (hQ.code 27 _ rfl)
              (w := BitVec.ofNat 64 (4 * (j + 1)))
              (by rw [(hg3 .r8 (by decide)).trans h8]; exact (BitVec.ofNat_add (4 * j) 4).symm)
              fun f => jump_step _ (hQ.code 28 _ rfl) (hQ.label _ 11 rfl) ?_)
            refine ih2 (j + 1) _ _ (by omega) (by omega)
              ((hg2.trans (hg3.mono (by decide))).set (by decide) _) (get64_set64_self _ _ _)
              fun a ha hia haj => ?_
            by_cases ea : a = j
            · subst ea; exact fun e => hne e.symm
            · exact hno a ha hia (by omega)
          -- One quadword of the two locks.
          have reads : ∀ (g3 : Reg64s) (c : Nat), Keeps [.rax] g2 g3 → c < 4 →
              Reads g3 m' (.regOrMem (.mem ⟨some (.reg .rsi), some ⟨.rcx, .W64⟩,
                .int64 (Int64.ofNat (8 * (1111 + c)))⟩)) (qwordAt T' (1111 + c + 4 * i)) ∧
              Reads g3 m' (.regOrMem (.mem ⟨some (.reg .rsi), some ⟨.r8, .W64⟩,
                .int64 (Int64.ofNat (8 * (1111 + c)))⟩)) (qwordAt T' (1111 + c + 4 * j)) := by
            intro g3 c hg3 hc
            have hd : (Int64.ofNat (8 * (1111 + c))).toBitVec =
                BitVec.ofNat 64 (8 * (1111 + c)) := Int64.toBitVec_ofNat'
            exact ⟨reads_index (1111 + c + 4 * i) h'.table (by omega) h'.tableLe
              (addr_index (b := 1111 + c) (i := 4 * i) ((hg3 .rsi (by decide)).trans hsi)
                ((hg3 .rcx (by decide)).trans hcx2) hd) rfl,
              reads_index (1111 + c + 4 * j) h'.table (by omega) h'.tableLe
              (addr_index (b := 1111 + c) (i := 4 * j) ((hg3 .rsi (by decide)).trans hsi)
                ((hg3 .r8 (by decide)).trans h8) hd) rfl⟩
          have k0 : Keeps [.rax] g2 g2 := Keeps.refl _ _
          refine mov_step (hQ.code 14 _ rfl) (reads g2 0 k0 (by omega)).1 ?_
          have k1 : Keeps [.rax] g2 (g2.set64 .rax (qwordAt T' (1111 + 0 + 4 * i))) := by keeps_set
          refine compare_step (hQ.code 15 _ rfl) (reads_reg (get64_set64_self _ _ _))
            (reads _ 0 k1 (by omega)).2 fun f hz _ => jnz_step _ (hQ.code 16 _ rfl)
            (hQ.label _ 26 rfl) hz (fun hne => ?_) fun q1 => ?_
          · exact other _ _ k1 fun e => hne (hiff.1 e).1
          refine mov_step (hQ.code 17 _ rfl) (reads _ 1 k1 (by omega)).1 ?_
          have k2 : Keeps [.rax] g2 ((g2.set64 .rax (qwordAt T' (1111 + 0 + 4 * i))).set64 .rax
              (qwordAt T' (1111 + 1 + 4 * i))) := by keeps_set
          refine compare_step (hQ.code 18 _ rfl) (reads_reg (get64_set64_self _ _ _))
            (reads _ 1 k2 (by omega)).2 fun f hz _ => jnz_step _ (hQ.code 19 _ rfl)
            (hQ.label _ 26 rfl) hz (fun hne => ?_) fun q2 => ?_
          · exact other _ _ k2 fun e => hne (hiff.1 e).2.1
          refine mov_step (hQ.code 20 _ rfl) (reads _ 2 k2 (by omega)).1 ?_
          have k3 : Keeps [.rax] g2 (((g2.set64 .rax (qwordAt T' (1111 + 0 + 4 * i))).set64 .rax
              (qwordAt T' (1111 + 1 + 4 * i))).set64 .rax (qwordAt T' (1111 + 2 + 4 * i))) := by
            keeps_set
          refine compare_step (hQ.code 21 _ rfl) (reads_reg (get64_set64_self _ _ _))
            (reads _ 2 k3 (by omega)).2 fun f hz _ => jnz_step _ (hQ.code 22 _ rfl)
            (hQ.label _ 26 rfl) hz (fun hne => ?_) fun q3 => ?_
          · exact other _ _ k3 fun e => hne (hiff.1 e).2.2.1
          refine mov_step (hQ.code 23 _ rfl) (reads _ 3 k3 (by omega)).1 ?_
          have k4 : Keeps [.rax] g2 ((((g2.set64 .rax (qwordAt T' (1111 + 0 + 4 * i))).set64 .rax
              (qwordAt T' (1111 + 1 + 4 * i))).set64 .rax (qwordAt T' (1111 + 2 + 4 * i))).set64
              .rax (qwordAt T' (1111 + 3 + 4 * i))) := by keeps_set
          refine compare_step (hQ.code 24 _ rfl) (reads_reg (get64_set64_self _ _ _))
            (reads _ 3 k4 (by omega)).2 fun f hz _ => jz_step _ (hQ.code 25 _ rfl)
            (hQ.label _ 40 rfl) hz (fun q4 => ?_) fun hne => ?_
          · -- The lock is there again: it does not stay.
            have e : L[i] = L[j] := hiff.2 ⟨q1, q2, q3, q4⟩
            refine next _ _ _ T' K ((hg2.trans (k4.mono (by decide))).mono (by decide)) ?_ ?_
              (by omega) ?_ ((k4 .rcx (by decide)).trans hcx2)
              ((k4 .rdx (by decide)).trans ((hg2 .rdx (by decide)).trans hdx))
              ((k4 .r9 (by decide)).trans h92)
              ((k4 .r10 (by decide)).trans ((hg2 .r10 (by decide)).trans h10))
            · exact (h'.keeps hg2 (by decide)).keeps k4 (by decide)
            · exact { hst with rest := fun x hx => hst.rest x (by omega) }
            · rw [← dedup_drop_of_mem hiL hjL hij e]; exact hK
          · exact other _ _ k4 fun e => hne (hiff.1 e).2.2.2
      refine lea_step (hQ.code 10 _ rfl) (v := BitVec.ofNat 64 (4 * (i + 1)))
        (by rw [hcx]; exact (BitVec.ofNat_add (4 * i) 4).symm) ?_
      exact later e (i + 1) _ _ (by omega) (by omega) (by keeps_set) (get64_set64_self _ _ _)
        fun a ha hia haj => absurd haj (by omega)
  refine label_step (hQ.code 0 _ rfl) (mov_step (hQ.code 1 _ rfl)
    (v := BitVec.ofNat 64 L.length)
    (reads_mem 1110 h.table (by omega) h.tableLe (addr_of h.rsi rfl) (by rw [← hL.count]; simp))
    (add_step (hQ.code 2 _ rfl) (v := BitVec.ofNat 64 (2 * L.length)) (ofNat_double _) fun f =>
      add_step (hQ.code 3 _ rfl) (v := BitVec.ofNat 64 (2 * (2 * L.length))) (ofNat_double _)
        fun f => clear_step (hQ.code 4 _ rfl) fun f => clear_step (hQ.code 5 _ rfl) fun f =>
        clear_step (hQ.code 6 _ rfl) fun f => ?_))
  refine loop L.length 0 _ _ _ T [] (Nat.zero_add _) (by keeps_set)
    (h.keeps (l := [.r9, .rcx, .rdx, .r10]) (by keeps_set) (by decide))
    ⟨rfl, fun a ha => absurd ha (Nat.not_lt_zero a), fun a ha => absurd ha (Nat.not_lt_zero a),
      fun a ha => absurd ha (Nat.not_lt_zero a), fun a ha => absurd ha (Nat.not_lt_zero a),
      fun _ _ => rfl⟩ (Nat.le_refl 0) (by rw [List.drop_zero, List.nil_append]) ?_ ?_ ?_ ?_
  · reg_read
  · reg_read; rfl
  · reg_read; congr 1; omega
  · reg_read; rfl

/-- A call of `.LlockStore`. -/
theorem call_lockStore {i : Nat} (hd : P[i]? = some (callTo ".LlockStore"))
    (hQ : HasAt P lockStore b) (h : Setup p q w R g m B T S (k + 1)) {L : List AC.Lock}
    (hL : LockTable T L) (hLl : L.length ≤ 18) (hk : 8 * (k + 1) ≤ S.length)
    (done : ∀ g' f' m' T' B' S', Keeps storeRegs g g' → Setup p q w R g' m' B' T' S' (k + 1) →
      SameAbove (k + 1) S S' → LockTable T' L.dedup → T'.length = T.length →
      (∀ j, j < 1110 → qwordAt T' j = qwordAt T j) →
      ((L.dedup.length ≤ 16 ∧ g'.get64 .rax = 1#64 ∧ LocksStored B B' L.dedup) ∨
        (16 < L.dedup.length ∧ g'.get64 .rax = 0#64 ∧ B' = B)) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  call_sub _ hd (hQ.label _ 0 rfl) h hk fun m' S' h' hS hra =>
    lockStore_exec hQ h' hL hLl (by rw [hS.1]; exact hk) hra
      fun g2 f2 m2 T2 B2 hg2 h2 hLT hlen hbef hres =>
      done _ _ _ T2 B2 S' ((((Keeps.refl (.rsp :: storeRegs) g).set (by decide) _).trans
        hg2).restore (h2.rsp.trans h.rsp.symm)) h2 hS hLT hlen hbef hres

end

end GoldilocksAsm
