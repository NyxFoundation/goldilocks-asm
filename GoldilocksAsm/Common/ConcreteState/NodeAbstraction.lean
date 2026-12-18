module

public import GoldilocksAsm.Common.ConcreteState.Node
public import ConsensusLean.Instances.Goldilocks.Spec.Node.State
public import ConsensusLean.Instances.Goldilocks.Spec.AC.Instance

/-! # The abstraction relation with the node state

`Common/ConcreteState/Abstraction.lean` relates the part of `Σ` of a concrete state to a store of
the abstract specification (`Abs`). This file relates the other parts: the part of `𝒜`, with the
times the blocks were received, to an AC state (`AbsAC`), the rest of the metadata of the blocks to
the blocks of the store (`AbsMeta`), and the part of `Λ` to a record (`AbsRecord`). These are stated
on the abstract value of a concrete state with all its parts (`absNodeValue`), so that they also say
when a value a function returns stands for a state. Together with `Abs` they are the abstraction
relation between a concrete state and a node state (`AbsNode`). Nothing here depends on the
machine. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-- **The abstraction relation of the AC state**, between the abstract value of a concrete state
with all its parts and an AC state of the abstract specification.

The other parts of the AC state are not constrained: `entries` of the slots before `m − 1`, `saved`
of the slots before `m − lockWindowLimit`, `blockStamp` at the roots that have no block in the
concrete state, and `mayVote`. -/
structure AbsAC {n : Nat} (v : AbsNodeValue n) (A : AC.ACState n) : Prop where
  /-- `entries` of the slot `m` is the pool of the slot `m`, with the order and the times. -/
  pool : A.entries v.m = v.pool
  /-- `entries` of the slot `m − 1` is the pool of the slot `m − 1`, with the order and the
  times. -/
  poolBefore : 0 < v.m → A.entries (v.m - 1) = v.poolBefore
  /-- `entries` of the slots after `m` are empty. -/
  entriesAfter : ∀ s, v.m < s → A.entries s = []
  /-- `saved` of the slots `m − lockWindowLimit` … `m − 1` is that of the value, the oldest
  first. -/
  saved : v.saved = (List.range lockWindowLimit).map fun i =>
    A.saved ((v.m : Int) - (lockWindowLimit : Int) + (i : Int))
  /-- `saved` of the slot `m` and of the slots after it is none. -/
  savedAfter : ∀ j : Int, (v.m : Int) ≤ j → A.saved j = none
  /-- `locks` is the set of the locks of the value. -/
  locks : A.locks = {l | l ∈ v.locks}
  /-- `latest_confirmed` is that of the value. -/
  latestConfirmed : A.latestConfirmed = v.latestConfirmed
  /-- `voted_slot` is that of the value, −1 when the value has none. -/
  votedSlot : A.votedSlot = v.votedSlot.elim (-1) fun s => (s : Int)
  /-- `restart_time` is that of the value, −∞ when the value has none. -/
  restartTime : A.restartTime = v.restartTime.elim ⊥ fun t => (((t : Int) : Time) : WithBot Time)
  /-- `blockStamp` at the root of each block of the value is the time of its metadata. -/
  stamps : List.Forall₂ (fun e f => A.blockStamp e.1 = f.stamp) v.sigma.blocks v.metadata

/-- **The abstraction relation of the metadata of the blocks**, between the abstract value of a
concrete state with all its parts and a store of the abstract specification: for each block of the
value, the block the store holds at its root has the `slot` and the FG payload of the metadata, its
declared head votes are those of the metadata, and the votes of its support that are also declared
are those with the support flag in the metadata.

The order and the repeats of the two lists of the AC payload are not constrained. -/
def AbsMeta {P : Params} (v : AbsNodeValue P.n) (st : Store P (AC.Payload P.n)) : Prop :=
  List.Forall₂ (fun e f => ∀ blk, st.blocks e.1 = some blk →
    blk.slot = f.slot ∧ blk.fgPayload = f.atts ∧
    (∀ x, x ∈ blk.acPayload.1 ↔ ∃ b, (x, b) ∈ f.declared) ∧
    ∀ x, x ∈ blk.acPayload.2 ∧ x ∈ blk.acPayload.1 ↔ (x, true) ∈ f.declared)
    v.sigma.blocks v.metadata

/-- **The abstraction relation of the record**, between the heights of the record of a concrete
state and a record of the abstract specification. -/
structure AbsRecord (l : List RecordItem) (Λ : FG.Record) : Prop where
  /-- At a height the concrete state holds, `target`, `lock` and the roots of the timeouts are those
  of the concrete state. -/
  held : ∀ it ∈ l, Λ.target it.height = it.target ∧ Λ.lock it.height = it.lock ∧
    Λ.timeout it.height = it.timeouts.toFinset
  /-- At a height the concrete state does not hold, there is no `target`, no `lock` and no
  timeout. -/
  absent : ∀ j, (∀ it ∈ l, it.height ≠ j) →
    Λ.target j = none ∧ Λ.lock j = none ∧ Λ.timeout j = ∅

/-- **The abstraction relation with the node state**, between a concrete state and a node state `(Σ,
𝒜, Λ)` of the abstract specification with the Goldilocks AC: `Abs` for `Σ`, and the three relations
of this file for the metadata of the blocks, `Λ` and `𝒜`. -/
structure AbsNode (sp : AC.ACParams) (B : List UInt8)
    (st : NodeState (AC.goldilocksAC sp (List (FG.Att sp.n)))) : Prop where
  /-- The part of `Σ` and the store. -/
  store : Abs B st.fg
  /-- The metadata of the blocks and the blocks of the store. -/
  metadata : AbsMeta (absNodeValue sp.n B) st.fg
  /-- The part of `Λ` and the record. -/
  record : AbsRecord (absNodeValue sp.n B).record st.record
  /-- The part of `𝒜` and the AC state. -/
  ac : AbsAC (absNodeValue sp.n B) st.ac

/-- **The initial concrete state is in the abstraction relation with the initial node state**: the
initial store, whose only block is genesis with the genesis payload of the AC, the initial AC state
and the empty record. -/
theorem AbsNode_init (sp : AC.ACParams) (hn : sp.n ≤ validatorLimit)
    (hg : sp.genesisRoot < 2 ^ 64) :
    AbsNode sp (initBytes sp.genesisRoot)
      (Node.init (AC.goldilocksAC sp (List (FG.Att sp.n)))) := by
  have hS := Abs_init sp.toParams hn hg (AC.goldilocksAC sp (List (FG.Att sp.n))).genesisPayload
  have hv := absNodeValue_init sp.n sp.genesisRoot hg
  have hb : (absValue sp.n (initBytes sp.genesisRoot)).blocks =
      [(blockRoot (initBytes sp.genesisRoot) 0, blockParent (initBytes sp.genesisRoot) 0,
        blockChain sp.n (initBytes sp.genesisRoot) 0)] := by
    have e : ∀ X, (absValue sp.n X).blocks = (List.range (blockCount X)).map fun i =>
      (blockRoot X i, blockParent X i, blockChain sp.n X i) := fun _ => rfl
    rw [e, blockCount_initBytes, List.range_one, List.map_singleton]
  have hblocks : ∀ r blk,
      (Store.init (P := sp.toParams)
        (AC.goldilocksAC sp (List (FG.Att sp.n))).genesisPayload).blocks r = some blk →
      r = sp.genesisRoot ∧ blk = sp.toParams.genesisBlock
        (AC.goldilocksAC sp (List (FG.Att sp.n))).genesisPayload :=
    fun r blk h => by
      have h' : (if r = sp.toParams.genesisRoot then
          some (sp.toParams.genesisBlock
            (AC.goldilocksAC sp (List (FG.Att sp.n))).genesisPayload) else none) = some blk := h
      by_cases hr : r = sp.toParams.genesisRoot
      · rw [ite_eq_left hr] at h'; exact ⟨hr, (Option.some.inj h').symm⟩
      · rw [ite_eq_right hr] at h'; exact absurd h' (by simp)
  have hstamp : ∀ r, r = sp.genesisRoot →
      (AC.ACState.initial (n := sp.n) sp.genesisRoot).blockStamp r = ⊥ := fun r hr => by
    show (if r = sp.genesisRoot then (⊥ : AC.ETime) else ⊤) = ⊥
    rw [ite_eq_left hr]
  have hr : blockRoot (initBytes sp.genesisRoot) 0 = sp.genesisRoot := by
    obtain ⟨blk, h⟩ := Option.isSome_iff_exists.1
      ((hS.roots (blockRoot (initBytes sp.genesisRoot) 0)).2
        ⟨0, by rw [blockCount_initBytes]; exact Nat.zero_lt_one, rfl⟩)
    exact (hblocks _ _ h).1
  refine ⟨hS, ?_, ?_, ?_⟩
  · unfold AbsMeta
    rw [hv]
    dsimp only
    rw [hb]
    refine .cons (fun blk hblk => ?_) .nil
    obtain rfl := (hblocks _ _ hblk).2
    exact ⟨rfl, rfl, fun x => by simp [Params.genesisBlock], fun x => by simp [Params.genesisBlock]⟩
  · rw [hv]
    exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
  · rw [hv]
    refine ⟨rfl, fun h => absurd h (Nat.lt_irrefl 0), fun _ _ => rfl, ?_, fun _ _ => rfl, ?_, rfl,
      rfl, rfl, ?_⟩
    · exact (List.eq_replicate_iff.2 ⟨by simp, fun b hb => by
        obtain ⟨_, -, rfl⟩ := List.mem_map.1 hb; rfl⟩).symm
    · exact Set.ext fun l => ⟨fun h => absurd h id, fun h => absurd h List.not_mem_nil⟩
    · dsimp only
      rw [hb]
      refine .cons ?_ .nil
      dsimp only
      exact hstamp _ hr

end GoldilocksAsm
