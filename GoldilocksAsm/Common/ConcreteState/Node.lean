module

public import GoldilocksAsm.Common.ConcreteState.Initial
public import GoldilocksAsm.Common.ConcreteState.AbstractValue
public import ConsensusLean.Instances.Goldilocks.Spec.AC.State

/-! # The parts of a concrete state after the part of `Σ`

After the part of `Σ`, a concrete state holds the metadata of its blocks, the part of `Λ` and the
part of `𝒜` (the layout is in `Common/Layout.lean`). This file reads their quadwords as values of
the abstract specification, one part at a time, puts them together with the value of the part of `Σ`
as one value (`AbsNodeValue`, `absNodeValue`), reads the initial concrete state that way
(`absNodeValue_init`), and states the representation invariant with all the parts of a concrete
state (`InvNode`, `InvNode_init`). The procedure of the attestation duty of the FG reads and writes
the part of `Λ`, the procedures of the calls of the AC write the part of `𝒜` and, in the metadata,
the time each block was received, and the node handler of a block writes the metadata of the block
it adds. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-! ## Reading quadwords -/

/-- A value that may be absent: none when the quadword at `j` is zero, else the quadword after
it. -/
def optionAt (B : List UInt8) (j : Nat) : Option Nat :=
  if qwordAt B j = 0#64 then none else some (qwordAt B (j + 1)).toNat

/-- A time on the extended time line: the kind at `j` is 0 for −∞ and 1 for the finite time in the
quadword after it; any other kind is +∞. -/
def stampAt (B : List UInt8) (j : Nat) : AC.ETime :=
  if qwordAt B j = 0#64 then ⊥
  else if qwordAt B j = 1#64 then AC.ETime.of ((qwordAt B (j + 1)).toNat : Int)
  else ((⊤ : WithTop Time) : WithBot (WithTop Time))

/-! ## The metadata of the blocks -/

/-- The metadata of one block: its `slot`, the attestations it carried, its declared head votes,
each with whether it is also in the support, and the time the block was received. -/
structure BlockMetadata (n : Nat) where
  /-- The `slot` of the block. -/
  slot : Nat
  /-- The attestations the block carried, in the order of the items. -/
  atts : List (FG.Att n)
  /-- The declared head votes, each with whether it is also in the support. -/
  declared : List (AC.Vote n × Bool)
  /-- The time the block was received (`blockStamp`). -/
  stamp : AC.ETime

/-- The declared head vote that the four quadwords from `j` on stand for, with whether it is also
in the support. There is none when `val` is not below `n`. -/
def declAt (n : Nat) (B : List UInt8) (j : Nat) : Option (AC.Vote n × Bool) :=
  if h : (qwordAt B j).toNat < n then
    some (⟨⟨(qwordAt B j).toNat, h⟩, (qwordAt B (j + 1)).toNat, (qwordAt B (j + 2)).toNat⟩,
      decide (qwordAt B (j + 3) ≠ 0#64))
  else none

/-- The metadata of the block at index `i` of a concrete state. -/
def blockMetadata (n : Nat) (B : List UInt8) (i : Nat) : BlockMetadata n where
  slot := (qwordAt B (metaAt i)).toNat
  atts := (List.range (qwordAt B (metaAt i + 1)).toNat).filterMap fun k =>
    absItem? n (itemAt B (metaAt i + 2 + itemQwords * k))
  declared := (List.range (qwordAt B (metaAt i + metaDeclAt)).toNat).filterMap fun k =>
    declAt n B (metaAt i + metaDeclAt + 1 + declQwords * k)
  stamp := stampAt B (metaAt i + metaStampAt)

/-! ## The part of `Λ` -/

/-- One height of the record: the height, its `target`, its `lock`, and the roots of its
timeouts. -/
structure RecordItem where
  /-- The height. -/
  height : Nat
  /-- The `target` at the height. -/
  target : Option Nat
  /-- The `lock` at the height. -/
  lock : Option Nat
  /-- The roots that the timeouts at the height name, in the order of the quadwords. -/
  timeouts : List Nat

/-- The item at index `i` of the part of `Λ` of a concrete state. -/
def recordItem (B : List UInt8) (i : Nat) : RecordItem where
  height := (qwordAt B (recordItemAt i)).toNat
  target := optionAt B (recordItemAt i + 1)
  lock := optionAt B (recordItemAt i + 3)
  timeouts := (List.range (qwordAt B (recordItemAt i + 5)).toNat).map fun k =>
    (qwordAt B (recordItemAt i + 6 + k)).toNat

/-- The heights of the record of a concrete state, in the order of the items. -/
def recordItems (B : List UInt8) : List RecordItem :=
  (List.range (qwordAt B recordAt).toNat).map (recordItem B)

/-! ## The part of `𝒜` -/

/-- `m` in a concrete state: the current slot. -/
def currentSlot (B : List UInt8) : Nat := (qwordAt B acAt).toNat

/-- The votes of the pool `k` of a concrete state (0 for the slot `m − 1`, 1 for the slot `m`), read
as votes of the slot `s`, each with the time it was accepted, in the order of acceptance. A vote
whose `val` is not below `n` stands for none. -/
def poolVotes (n : Nat) (B : List UInt8) (k s : Nat) : List (AC.Vote n × Time) :=
  (List.range (qwordAt B (poolAt k)).toNat).filterMap fun i =>
    if h : (qwordAt B (poolAt k + 1 + voteQwords * i)).toNat < n then
      some (⟨⟨(qwordAt B (poolAt k + 1 + voteQwords * i)).toNat, h⟩, s,
          (qwordAt B (poolAt k + 1 + voteQwords * i + 1)).toNat⟩,
        ((qwordAt B (poolAt k + 1 + voteQwords * i + 2)).toNat : Int))
    else none

/-- `saved` in a concrete state: for each of the slots `m − lockWindowLimit` … `m − 1`, the oldest
first, the root if there is one. -/
def savedRoots (B : List UInt8) : List (Option Nat) :=
  (List.range lockWindowLimit).map fun i => optionAt B (savedAt + 2 * i)

/-- The locks of a concrete state, in the order of the items. -/
def lockItems (B : List UInt8) : List AC.Lock :=
  (List.range (qwordAt B locksAt).toNat).map fun i =>
    { block := (qwordAt B (locksAt + 1 + lockQwords * i)).toNat
      slot := (qwordAt B (locksAt + 1 + lockQwords * i + 1)).toNat
      fast := decide (qwordAt B (locksAt + 1 + lockQwords * i + 2) ≠ 0#64)
      expiry := (qwordAt B (locksAt + 1 + lockQwords * i + 3)).toNat }

/-! ## The abstract value of a concrete state, with all its parts -/

/-- The abstract value of a concrete state, with all its parts: the value of the part of `Σ`, the
metadata of the blocks (the oldest first), the heights of the record, and the part of `𝒜`. -/
structure AbsNodeValue (n : Nat) where
  /-- The value of the part of `Σ`. -/
  sigma : AbsValue n
  /-- The metadata of the blocks, the oldest first. -/
  metadata : List (BlockMetadata n)
  /-- The heights of the record. -/
  record : List RecordItem
  /-- `m`: the current slot. -/
  m : Nat
  /-- The pool of votes of the slot `m − 1`. -/
  poolBefore : List (AC.Vote n × Time)
  /-- The pool of votes of the slot `m`. -/
  pool : List (AC.Vote n × Time)
  /-- `saved` of the slots `m − lockWindowLimit` … `m − 1`, the oldest first. -/
  saved : List (Option Nat)
  /-- The locks. -/
  locks : List AC.Lock
  /-- `latest_confirmed`. -/
  latestConfirmed : Nat
  /-- `voted_slot`, if there is one. -/
  votedSlot : Option Nat
  /-- `restart_time`, if there is one. -/
  restartTime : Option Nat

/-- The abstraction function of a concrete state with all its parts. -/
def absNodeValue (n : Nat) (B : List UInt8) : AbsNodeValue n where
  sigma := absValue n B
  metadata := (List.range (blockCount B)).map (blockMetadata n B)
  record := recordItems B
  m := currentSlot B
  poolBefore := poolVotes n B 0 (currentSlot B - 1)
  pool := poolVotes n B 1 (currentSlot B)
  saved := savedRoots B
  locks := lockItems B
  latestConfirmed := (qwordAt B latestConfirmedAt).toNat
  votedSlot := optionAt B votedSlotAt
  restartTime := optionAt B restartTimeAt

/-! ## The initial concrete state -/

/-- **The abstract value of the initial concrete state**, when the genesis root `g` fits in 64 bits:
the metadata of genesis alone (the slot 0, no attestations, no declared head votes, received at −∞),
no heights of the record, `m` 0, empty pools, no `saved`, no locks, `latest_confirmed` `g`, and
neither a `voted_slot` nor a `restart_time`. -/
theorem absNodeValue_init (n g : Nat) (hg : g < 2 ^ 64) :
    absNodeValue n (initBytes g) =
      { sigma := absValue n (initBytes g)
        metadata := [{ slot := 0, atts := [], declared := [], stamp := ⊥ }]
        record := []
        m := 0
        poolBefore := []
        pool := []
        saved := List.replicate lockWindowLimit none
        locks := []
        latestConfirmed := g
        votedSlot := none
        restartTime := none } := by
  have hG : (BitVec.ofNat 64 g).toNat = g := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hg
  have q : ∀ i v, ((initQwords (BitVec.ofNat 64 g)).lookup i).getD 0#64 = v →
      qwordAt (initBytes g) i = v := fun i v h => by rw [qwordAt_initBytes]; exact h
  have z : ∀ i, blockAt 0 + 3 + 9 ≤ i → i ≠ latestConfirmedAt →
      qwordAt (initBytes g) i = 0#64 := fun i h1 h2 => qwordAt_initBytes_zero g h1 h2
  have hsaved : savedRoots (initBytes g) = List.replicate lockWindowLimit none := by
    unfold savedRoots optionAt
    rw [List.eq_replicate_iff]
    refine ⟨by rw [List.length_map, List.length_range], fun b hb => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
    have hi' := List.mem_range.1 hi
    have h1 : savedAt = 788778 := rfl
    have h2 : latestConfirmedAt = 788859 := rfl
    have h3 : lockWindowLimit = 8 := rfl
    have h4 : blockAt 0 = 102 := rfl
    rw [z _ (by omega) (by omega), ite_eq_left rfl]
  unfold absNodeValue
  rw [hsaved, blockCount_initBytes]
  simp only [recordItems, currentSlot, poolVotes, lockItems, optionAt, blockMetadata, stampAt,
    q recordAt 0#64 rfl, q acAt 0#64 rfl, q (poolAt 0) 0#64 rfl, q (poolAt 1) 0#64 rfl,
    q locksAt 0#64 rfl, q latestConfirmedAt (.ofNat 64 g) rfl, q votedSlotAt 0#64 rfl,
    q restartTimeAt 0#64 rfl, q (metaAt 0) 0#64 rfl, q (metaAt 0 + 1) 0#64 rfl,
    q (metaAt 0 + metaDeclAt) 0#64 rfl, q (metaAt 0 + metaStampAt) 0#64 rfl, hG,
    BitVec.toNat_ofNat, Nat.zero_mod, List.range_zero, List.range_one, List.map_nil,
    List.filterMap_nil, List.map_cons, ↓reduceIte]

/-! ## The representation invariant with all the parts of a concrete state -/

/-- Each declared head vote of each block is of the slot before that of the block. -/
def DeclSlots {n : Nat} (v : AbsNodeValue n) : Prop :=
  ∀ f ∈ v.metadata, ∀ x ∈ f.declared, x.1.slot + 1 = f.slot

/-- **The representation invariant with all the parts of a concrete state**: the representation
invariant of the part of `Σ` (`Inv`); each declared head vote of each block is of the slot before
that of the block; every number of items in the metadata of the blocks, in the part of `Λ` and in
the part of `𝒜` is at most its capacity; and the `val` of each of those items that has one is below
`n`. The calls of the AC count a declared head vote of a block by the pool of the slot of the vote,
and a concrete state holds the pools of the slots `m − 1` and `m` alone. The procedures go over the
items by these numbers, and the items past a capacity would be quadwords of something else. -/
structure InvNode (n : Nat) (B : List UInt8) : Prop where
  /-- The representation invariant of the part of `Σ`. -/
  sigma : Inv n B
  /-- Each declared head vote of each block is of the slot before that of the block. -/
  declSlots : DeclSlots (absNodeValue n B)
  /-- The number of attestations each block carried is at most the capacity of one block for
  attestations, and each of them has its `val` below `n`. -/
  carried : ∀ i, i < blockCount B →
    (qwordAt B (metaAt i + 1)).toNat ≤ blockAttCapacity ∧
      ∀ k, k < (qwordAt B (metaAt i + 1)).toNat →
        (itemAt B (metaAt i + 2 + itemQwords * k)).val.toNat < n
  /-- The number of declared head votes of each block is at most the capacity of one block for
  them, and each of them has its `val` below `n`. -/
  declared : ∀ i, i < blockCount B →
    (qwordAt B (metaAt i + metaDeclAt)).toNat ≤ declCapacity ∧
      ∀ k, k < (qwordAt B (metaAt i + metaDeclAt)).toNat →
        (qwordAt B (metaAt i + metaDeclAt + 1 + declQwords * k)).toNat < n
  /-- The number of heights of the record is at most the capacity for them. -/
  recordCount_le : (qwordAt B recordAt).toNat ≤ recordCapacity
  /-- At each height of the record, the number of roots of the timeouts is at most the capacity for
  them. -/
  timeoutCount_le : ∀ i, i < (qwordAt B recordAt).toNat →
    (qwordAt B (recordItemAt i + 5)).toNat ≤ timeoutCapacity
  /-- The number of votes in each of the two pools (0 for the slot `m − 1`, 1 for the slot `m`) is
  at most the capacity of a pool, and each vote has its `val` below `n`. -/
  pools : ∀ k, k < 2 →
    (qwordAt B (poolAt k)).toNat ≤ voteCapacity ∧
      ∀ i, i < (qwordAt B (poolAt k)).toNat →
        (qwordAt B (poolAt k + 1 + voteQwords * i)).toNat < n
  /-- The number of locks is at most the capacity for them. -/
  lockCount_le : (qwordAt B locksAt).toNat ≤ lockCapacity

/-- **The initial concrete state satisfies the representation invariant with all the parts of a
concrete state.** -/
theorem InvNode_init (n g : Nat) : InvNode n (initBytes g) := by
  have z : ∀ i, ((initQwords (BitVec.ofNat 64 g)).lookup i).getD 0#64 = 0#64 →
      (qwordAt (initBytes g) i).toNat = 0 := fun i h => by rw [qwordAt_initBytes, h]; rfl
  have hb : ∀ i, i < blockCount (initBytes g) → i = 0 := fun i hi => by
    rw [blockCount_initBytes] at hi
    omega
  have hc : (qwordAt (initBytes g) (metaAt 0 + 1)).toNat = 0 := z _ rfl
  have h0 : (qwordAt (initBytes g) (metaAt 0 + metaDeclAt)).toNat = 0 := z _ rfl
  have hr : (qwordAt (initBytes g) recordAt).toNat = 0 := z _ rfl
  have hp : ∀ k, k < 2 → (qwordAt (initBytes g) (poolAt k)).toNat = 0 := fun k hk => by
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> exact z _ rfl
  have hl : (qwordAt (initBytes g) locksAt).toNat = 0 := z _ rfl
  have hd : (blockMetadata n (initBytes g) 0).declared = [] := by
    unfold blockMetadata
    simp only [h0, List.range_zero, List.filterMap_nil]
  have hi : (absNodeValue n (initBytes g)).metadata = [blockMetadata n (initBytes g) 0] := by
    unfold absNodeValue
    simp only [blockCount_initBytes, List.range_one, List.map_cons, List.map_nil]
  refine ⟨Inv_init n g, ?_, fun i h => ?_, fun i h => ?_, ?_, fun i h => ?_, fun k hk => ?_, ?_⟩
  · unfold DeclSlots
    rw [hi]
    intro f hf x hx
    rw [List.mem_singleton.1 hf, hd] at hx
    exact absurd hx List.not_mem_nil
  · rw [hb i h, hc]
    exact ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  · rw [hb i h, h0]
    exact ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  · rw [hr]; exact Nat.zero_le _
  · rw [hr] at h
    exact absurd h (Nat.not_lt_zero i)
  · rw [hp k hk]
    exact ⟨Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  · rw [hl]; exact Nat.zero_le _

end GoldilocksAsm
