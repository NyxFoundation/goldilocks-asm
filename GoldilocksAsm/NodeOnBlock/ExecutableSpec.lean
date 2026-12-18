module

public import GoldilocksAsm.NodeOnBlock.Executable
public import GoldilocksAsm.OnBlock.ExecutableSpec
public import GoldilocksAsm.AcOnBlock.ExecutableSpec
public import ConsensusLean.Instances.Goldilocks.Spec.Node.Handlers

/-! # The node handler of a block on abstract values agrees with the abstract specification

`nodeOnBlockExecutable` (`NodeOnBlock/Executable.lean`) computes the node handler of a block on the
abstract value of a concrete state with all its parts. This file proves
`nodeOnBlockExecutable_spec`: for a concrete state that satisfies the representation invariant and
every node state the concrete state is in the abstraction relation with, the function rejects
exactly in the cases it names, every concrete state whose abstract value is the value it returns is
in the abstraction relation with the node state `Node.onBlock` returns, and the vote it returns is
the message of the cut of `ac_on_block`.

`Node.onBlock` is `fg_on_block` and then `ac_on_block` with the frame of the store after the
acceptance. The value after the block handler of the FG, with the metadata of the new block, is not
the value of a concrete state at hand, so the proof uses the theorems of the two handlers on
abstract values (`onBlockExecutable_absValue`, `acOnBlockExecutable_absValue`). The time the new
block was received is not known before `ac_on_block` stamps it; the stamp makes the value
independent of it (`acOnBlockExecutable_last`). Nothing here depends on the machine. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

variable {P : Params} {ACP : Type}

/-! ## Lists in a relation -/

private theorem forall₂_snoc {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ {a : α} {b : β}, R a b →
      List.Forall₂ R (l₁ ++ [a]) (l₂ ++ [b])
  | _, _, .nil, _, _, h => .cons h .nil
  | _, _, .cons h t, _, _, h' => .cons h (forall₂_snoc t h')

private theorem forall₂_of_mem {α β : Type} {R Q : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → (∀ a ∈ l₁, ∀ b, R a b → Q a b) →
      List.Forall₂ Q l₁ l₂
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, hq =>
    .cons (hq _ List.mem_cons_self _ h)
      (forall₂_of_mem t fun a ha => hq a (List.mem_cons_of_mem _ ha))

private theorem forall₂_comp {α β : Type} {R : α → β → Prop} {K : β → β → Prop}
    (hK : ∀ a b c, R a b → K b c → R a c) :
    ∀ {l₁ : List α} {l₂ l₃ : List β}, List.Forall₂ R l₁ l₂ → List.Forall₂ K l₂ l₃ →
      List.Forall₂ R l₁ l₃
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h t, .cons h' t' => .cons (hK _ _ _ h h') (forall₂_comp hK t t')

/-! ## The blocks after the block handler -/

/-- When the block handler on abstract values accepts, the blocks of the value are those before and
the new block, whose root is new. -/
theorem onBlockExecutable_blocks {v v' : AbsValue P.n} {a : BlockArg P.n}
    (h : onBlockExecutable P v (some a) = some v') :
    ∃ pr σ, v'.blocks = v.blocks ++ [(a.root, some pr, σ)] ∧ a.root ∉ v.tree.map Prod.fst := by
  unfold onBlockExecutable at h
  split at h
  · exact nomatch h
  · rename_i x a' heq
    cases heq
    split at h
    · exact nomatch h
    · split at h
      · exact nomatch h
      · split at h
        · exact nomatch h
        · rename_i hnot
          split at h
          · exact nomatch h
          · split at h
            · split at h
              · exact nomatch h
              · cases h
                exact ⟨_, _, rfl, hnot⟩
            · exact nomatch h

private theorem upJ_blocks (s : Store P ACP) (σ : FG.ChainState P.n) :
    (upJ s σ).blocks = s.blocks := by
  unfold upJ
  dsimp only
  split
  · split <;> rfl
  · rfl

private theorem upF_blocks (s : Store P ACP) (σ : FG.ChainState P.n) :
    (upF s σ).blocks = s.blocks := by
  unfold upF
  split
  · split <;> rfl
  · rfl

/-- When `Store.onBlock` accepts, the blocks of the store are those before and the block, at its
root. -/
theorem onBlock_blocks {st st' : Store P ACP} {blk : NodeBlock P ACP}
    (h : Store.onBlock st blk = some st') :
    st'.blocks = Function.update st.blocks blk.root (some blk) := by
  unfold Store.onBlock at h
  split at h
  · exact nomatch h
  · split at h
    · exact nomatch h
    · split at h
      · exact nomatch h
      · have key : ∀ (s : Store P ACP) (σ : FG.ChainState P.n),
            (Store.updateFinality s σ).blocks = s.blocks := fun s σ => by
          rw [updateFinality_eq, upF_blocks, upJ_blocks]
        rw [← Option.some.inj h, addAtts_eq]
        exact key _ _

/-! ## The stamp of the new block -/

/-- `ac_on_block` at the root of the newest block of a value does not depend on the time the
metadata of that block has: it stamps the block. -/
theorem acOnBlockExecutable_last (sp : AC.ACParams) (v : AbsNodeValue sp.n) (σ : AbsValue sp.n)
    (f : BlockMetadata sp.n) (τ : AC.ETime) (self : Fin sp.n)
    (mv : Bool) (t s r : Nat) {bl : List (Nat × Option Nat × FG.ChainState sp.n)}
    {e : Nat × Option Nat × FG.ChainState sp.n} (hb : σ.blocks = bl ++ [e])
    (hl : bl.length = v.metadata.length) (hr : e.1 = r) :
    acOnBlockExecutable sp (blockAdded v σ { f with stamp := τ }) self mv t s r =
      acOnBlockExecutable sp (blockAdded v σ f) self mv t s r := by
  have hz : blockReceiptValue (advanceSlot (blockAdded v σ { f with stamp := τ }) s) r t =
      blockReceiptValue (advanceSlot (blockAdded v σ f) s) r t := by
    unfold blockReceiptValue advanceSlot blockAdded
    dsimp only
    rw [hb, List.zipWith_append hl, List.zipWith_append hl]
    simp only [List.zipWith_cons_cons, List.zipWith_nil_right, hr, ↓reduceIte]
  unfold acOnBlockExecutable acOnBlockStep
  rw [hz]
  rfl

/-! ## `Node.onBlock` -/

/-- `Node.onBlock` for a block that is not of a later slot and that the FG accepts: the store
after the acceptance, and `ac_on_block` with its frame. -/
private theorem node_onBlock_eq (sp : AC.ACParams)
    (st : NodeState (AC.goldilocksAC sp (List (FG.Att sp.n)))) (self : Fin sp.n) (t : Time)
    (blk : NodeBlock sp.toParams (AC.Payload sp.n)) {st' : Store sp.toParams (AC.Payload sp.n)}
    (hs : ¬ sp.toParams.slotOf t < blk.slot) (ho : Store.onBlock st.fg blk = some st') :
    Node.onBlock self st t blk =
      ({ st with fg := st', ac := (AC.acOnBlock sp self st.ac (Store.toFrame st') t blk).1 },
        [.fg (.block blk true),
          .ac ⟨.block blk, Store.toFrame st',
            (AC.acOnBlock sp self st.ac (Store.toFrame st') t blk).2⟩]) := by
  unfold Node.onBlock
  rw [ite_eq_right hs]
  simp only [ho]
  rfl

/-- The function at two arguments that have an abstract value. -/
theorem nodeOnBlockExecutable_some (sp : AC.ACParams) (v : AbsNodeValue sp.n)
    (self : Fin sp.n) (mv : Bool) (t s : Nat) (a : BlockArg sp.n)
    (d : List (AC.Vote sp.n × Bool)) :
    nodeOnBlockExecutable sp v self mv t s (some a) (some d) =
      if a.slot ≤ s ∧ d.length ≤ declCapacity ∧ ∀ x ∈ d, x.1.slot + 1 = a.slot then
        match onBlockExecutable sp.toParams v.sigma (some a) with
        | none => none
        | some σ =>
          acOnBlockExecutable sp (blockAdded v σ ⟨a.slot, a.atts, d, ⊥⟩) self mv t s a.root
      else none := rfl

/-! ## The abstraction relation on abstract values -/

/-- **The abstraction relation with the node state, on abstract values**: what `AbsNode` and the
representation invariant say of the abstract value of a concrete state with all its parts, for a
value that need not be the abstract value of a concrete state. The part of `Σ` is in the relation
with the store (`AbsD`), the tree has each `parent` at an older block, each declared head vote of
each block is of the slot before that of the block, and the metadata of the blocks, the record and
the part of `𝒜` are in their relations with the store, the record and the AC state. The node
handlers call one function on the value another returns, and that value is not that of a concrete
state at hand. -/
def AbsNodeD (sp : AC.ACParams) (v : AbsNodeValue sp.n)
    (st : NodeState (AC.goldilocksAC sp (List (FG.Att sp.n)))) : Prop :=
  AbsD v.sigma st.fg ∧ ParentsFirst v.sigma.tree ∧ DeclSlots v ∧ AbsMeta v st.fg ∧
    AbsRecord v.record st.record ∧ AbsAC v st.ac

/-- The abstract value of a concrete state is in the relation on abstract values with every node
state the concrete state is in the abstraction relation with, when the concrete state satisfies the
representation invariant. -/
theorem AbsNodeD.of_state {sp : AC.ACParams} {B : List UInt8}
    {st : NodeState (AC.goldilocksAC sp (List (FG.Att sp.n)))} (hI : InvNode sp.n B)
    (hA : AbsNode sp B st) : AbsNodeD sp (absNodeValue sp.n B) st := by
  refine ⟨Abs_iff.1 hA.store, ?_, hI.2, hA.metadata, hA.record, hA.ac⟩
  show ParentsFirst (absValue sp.n B).tree
  rw [tree_absValue]
  exact hI.1.parentsFirst

/-- A concrete state is in the abstraction relation with every node state its abstract value is in
the relation on abstract values with. -/
theorem AbsNodeD.absNode {sp : AC.ACParams} {B : List UInt8}
    {st : NodeState (AC.goldilocksAC sp (List (FG.Att sp.n)))}
    (h : AbsNodeD sp (absNodeValue sp.n B) st) : AbsNode sp B st :=
  ⟨Abs_iff.2 h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-! ## The function agrees with `Node.onBlock` -/

/-- The node handler of a block on abstract values agrees with `Node.onBlock`, for a value that need
not be the abstract value of a concrete state: a value `v` in the relation on abstract values with
the node state `st`, whose pool of the slot before holds votes of that slot once the current slot is
moved. The node handler of a tick calls the node handler of a block, for the block of its proposal,
on the value the calls before it return. -/
theorem nodeOnBlockExecutable_absValue (sp : AC.ACParams) (v : AbsNodeValue sp.n)
    (st : NodeState (AC.goldilocksAC sp (List (FG.Att sp.n)))) (self : Fin sp.n) (mv : Bool)
    (t s : Nat) (hV : AbsNodeD sp v st)
    (hsl : ∀ x ∈ (advanceSlot v s).poolBefore, x.1.slot = s - 1) (hmv : st.ac.mayVote s = mv)
    (a : BlockArg sp.n) (d : List (AC.Vote sp.n × Bool))
    (blk : NodeBlock sp.toParams (AC.Payload sp.n)) (hb : a.Of blk)
    (hp1 : ∀ x, x ∈ blk.acPayload.1 ↔ ∃ b, (x, b) ∈ d)
    (hp2 : ∀ x, x ∈ blk.acPayload.2 ∧ x ∈ blk.acPayload.1 ↔ (x, true) ∈ d) :
    (nodeOnBlockExecutable sp v self mv t s (some a) (some d) = none ↔
      ¬ (4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1)) ∨
        s < v.m ∨ timeLimit ≤ t ∨
        (timeLimit : Int) ≤ 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2) ∨
        s < blk.slot ∨ declCapacity < d.length ∨ (∃ x ∈ d, x.1.slot + 1 ≠ blk.slot) ∨
        Store.onBlock st.fg blk = none ∨ blockCapacity ≤ v.sigma.blocks.length ∨
        blockAttCapacity < blk.fgPayload.length ∨
        attCapacity < (st.fg.addAtts blk.fgPayload).atts.length ∨
        lockCapacity < (Node.onBlock self st (t : Int) blk).1.ac.locks.ncard ∨
        voteCapacity < ((Node.onBlock self st (t : Int) blk).1.ac.entries s).length) ∧
    ∀ v' r, nodeOnBlockExecutable sp v self mv t s (some a) (some d) = some (v', r) →
      AbsNodeD sp v' (Node.onBlock self st (t : Int) blk).1 ∧
      v'.m = s ∧ v'.poolBefore = (advanceSlot v s).poolBefore ∧ v'.record = v.record ∧
      ∃ st' es, Store.onBlock st.fg blk = some st' ∧
        (Node.onBlock self st (t : Int) blk).2 =
          [.fg (.block blk true), .ac ⟨.block blk, Store.toFrame st', es⟩] ∧
        es.map (fun e => e.msg) = r.toList := by
  obtain ⟨hv, hw, hD, hN, hR, hC⟩ := hV
  have hroot : blk.root = a.root := hb.1
  have hslot : blk.slot = a.slot := hb.2.2.1
  have hatts : blk.fgPayload = a.atts := hb.2.2.2.2
  -- The tests on the two arguments.
  by_cases hg : a.slot ≤ s ∧ d.length ≤ declCapacity ∧ ∀ x ∈ d, x.1.slot + 1 = a.slot
  swap
  · have hn : nodeOnBlockExecutable sp v self mv t s (some a) (some d) = none := by
      rw [nodeOnBlockExecutable_some, ite_eq_right hg]
    refine ⟨⟨fun _ => ?_, fun _ => hn⟩, fun v' r h => by rw [hn] at h; exact nomatch h⟩
    rw [hslot]
    by_cases g1 : a.slot ≤ s
    · by_cases g2 : d.length ≤ declCapacity
      · have g3 : ∃ x ∈ d, x.1.slot + 1 ≠ a.slot :=
          Classical.byContradiction fun hne => hg ⟨g1, g2, fun x hx =>
            Decidable.byContradiction fun h => hne ⟨x, hx, h⟩⟩
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inl g3))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl (by omega))))))
    · exact .inr (.inr (.inr (.inr (.inl (by omega)))))
  -- The block handler of the FG.
  rcases onBlockExecutable_absValue hv hw hb with ⟨hn0, hd⟩ | ⟨σ', st', hs0, ho, hc, hv', hw', -, -⟩
  · have hn : nodeOnBlockExecutable sp v self mv t s (some a) (some d) = none := by
      rw [nodeOnBlockExecutable_some, ite_eq_left hg, hn0]
    refine ⟨⟨fun _ => ?_, fun _ => hn⟩, fun v' r h => by rw [hn] at h; exact nomatch h⟩
    rcases hd with h | h | h
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (h.elim .inl
        fun h => .inr (.inl h))))))))))
  -- The value after the block handler of the FG, with the time the AC state has for the block.
  obtain ⟨pr, σc, hbl, hnew⟩ := onBlockExecutable_blocks hs0
  have hblocks := onBlock_blocks ho
  have hlen : v.sigma.blocks.length = v.metadata.length := hN.length_eq
  have hne : ∀ e ∈ v.sigma.blocks, e.1 ≠ blk.root := fun e he h =>
    hnew (by rw [← hroot, ← h]; exact (mem_tree v.sigma e.1).2 ⟨e, he, rfl⟩)
  have hD1 : DeclSlots (blockAdded v σ' ⟨a.slot, a.atts, d, st.ac.blockStamp a.root⟩) := by
    intro f hf x hx
    rcases List.mem_append.1 hf with hf | hf
    · exact hD f hf x hx
    · rw [List.mem_singleton.1 hf] at hx ⊢
      exact hg.2.2 x hx
  have hN1 : AbsMeta (blockAdded v σ' ⟨a.slot, a.atts, d, st.ac.blockStamp a.root⟩) st' := by
    show List.Forall₂ _ σ'.blocks (v.metadata ++ [_])
    rw [hbl]
    refine forall₂_snoc (forall₂_of_mem hN fun e he f h X hX => ?_) fun X hX => ?_
    · rw [hblocks, Function.update_of_ne (hne e he)] at hX
      exact h X hX
    · rw [hblocks] at hX
      dsimp only at hX
      rw [← hroot, Function.update_self] at hX
      rw [← Option.some.inj hX]
      exact ⟨hslot, hatts, hp1, hp2⟩
  have hA1 : AbsAC (blockAdded v σ' ⟨a.slot, a.atts, d, st.ac.blockStamp a.root⟩) st.ac :=
    { pool := hC.pool
      poolBefore := hC.poolBefore
      entriesAfter := hC.entriesAfter
      saved := hC.saved
      savedAfter := hC.savedAfter
      locks := hC.locks
      latestConfirmed := hC.latestConfirmed
      votedSlot := hC.votedSlot
      restartTime := hC.restartTime
      stamps := by
        show List.Forall₂ _ σ'.blocks (v.metadata ++ [_])
        rw [hbl]
        exact forall₂_snoc hC.stamps rfl }
  obtain ⟨krej, kacc⟩ := acOnBlockExecutable_absValue sp _ st' st.ac self mv blk t s hv' hw' hD1 hsl
    hN1 hA1 hmv
  have hfun : nodeOnBlockExecutable sp v self mv t s (some a) (some d) =
      acOnBlockExecutable sp (blockAdded v σ' ⟨a.slot, a.atts, d, st.ac.blockStamp a.root⟩) self mv
        t s blk.root := by
    rw [nodeOnBlockExecutable_some, ite_eq_left hg, hs0, hroot]
    exact (acOnBlockExecutable_last sp v σ' ⟨a.slot, a.atts, d, ⊥⟩ (st.ac.blockStamp a.root)
      self mv t s a.root hbl hlen rfl).symm
  rw [hfun]
  by_cases htime : 4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1)
  swap
  · have hn := krej.2 (.inl htime)
    exact ⟨⟨fun _ => .inl htime, fun _ => hn⟩, fun v' r h => by rw [hn] at h; exact nomatch h⟩
  have hsl : sp.toParams.slotOf (t : Int) = s := slot_of_range sp htime.1 htime.2
  rw [node_onBlock_eq sp st self (t : Int) blk (by rw [hsl, hslot]; omega) ho]
  constructor
  · rw [krej]
    constructor
    · rintro (h | h | h | h | h | h)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))))))
    · rintro (h | h | h | h | h | h | h | h | h | h | h | h | h)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
      · rw [hslot] at h
        exact absurd hg.1 (by omega)
      · exact absurd hg.2.1 (by omega)
      · obtain ⟨x, hx, hxs⟩ := h
        rw [hslot] at hxs
        exact absurd (hg.2.2 x hx) hxs
      · rw [ho] at h
        exact nomatch h
      · exact absurd (.inl h) hc
      · exact absurd (.inr (.inl h)) hc
      · exact absurd (.inr (.inr h)) hc
      · exact .inr (.inr (.inr (.inr (.inl h))))
      · exact .inr (.inr (.inr (.inr (.inr h))))
  · intro v' r hr
    obtain ⟨g1, g2, g3, g4, g5, g6, gm, gpb⟩ := kacc v' r hr
    refine ⟨⟨?_, ?_, g4, ?_, ?_, g5⟩, gm, gpb, g2, st', _, ho, rfl, g6⟩
    · show AbsD v'.sigma st'
      rw [g1]
      exact hv'
    · rw [g1]
      exact hw'
    · show List.Forall₂ _ v'.sigma.blocks v'.metadata
      rw [g1]
      exact forall₂_comp (fun e f f' h k X hX => by
        rw [k.1, k.2.1, k.2.2]
        exact h X hX) hN1 g3
    · show AbsRecord v'.record st.record
      rw [g2]
      exact hR

/-- **The node handler of a block on abstract values agrees with `Node.onBlock`.** For parameters
`sp` of the abstract specification, a concrete state `B` that satisfies the representation invariant
with all its parts, every node state `st` with the Goldilocks AC that `B` is in the abstraction
relation with, every validator `self`, every time `t` and slot `s`, and the vote permission `mv` of
the AC state of `st` for the slot `s`:

- a call in which one of the two arguments does not have an abstract value is rejected;
- for every abstract value `a` of a block argument, every abstract value `d` of an AC payload
  argument, and every block `blk` with those fields (`a.Of blk`) whose declared head votes are those
  of `d` and whose votes of the support that are also declared are those `d` flags as support,
  `nodeOnBlockExecutable` rejects exactly when `t` is not a time of the slot `s`, `s` is before `m`,
  `t` or `4Δ·(s + k + 2)` reaches the upper bound on times, the block is of a slot after `s`, the
  declared head votes are more than `declCapacity`, one of them is not of the slot before that of
  the block, `Store.onBlock` is none, the concrete state is full of blocks, the block carries more
  attestations than `blockAttCapacity`, the attestations of the store with those of the block added
  are more than `attCapacity`, or the AC state of the node state `Node.onBlock` returns has more
  locks than the capacity of the locks or more votes of the slot `s` than the capacity of a pool;
- and when it returns a value and a vote, the declared head votes of the value are still each of the
  slot before that of their block, every concrete state whose abstract value is the value is in the
  abstraction relation with the node state `Node.onBlock` returns, `Store.onBlock` is some store,
  and the cuts of `Node.onBlock` are the accepted call of `fg_on_block` and the call of
  `ac_on_block` with the block and the frame of that store, whose emissions carry the vote as their
  message, none when there is none.

The only hypotheses are the representation invariant, the abstraction relation, and that `mv` is the
vote permission of the slot. -/
theorem nodeOnBlockExecutable_spec (sp : AC.ACParams) (B : ConcreteState)
    (st : NodeState (AC.goldilocksAC sp (List (FG.Att sp.n)))) (self : Fin sp.n) (mv : Bool)
    (t s : Nat)
    (hI : InvNode sp.n B.bytes) (hA : AbsNode sp B.bytes st) (hmv : st.ac.mayVote s = mv) :
    (∀ d?, nodeOnBlockExecutable sp (absNodeValue sp.n B.bytes) self mv t s none d? = none) ∧
    (∀ a?, nodeOnBlockExecutable sp (absNodeValue sp.n B.bytes) self mv t s a? none = none) ∧
    ∀ (a : BlockArg sp.n) (d : List (AC.Vote sp.n × Bool))
      (blk : NodeBlock sp.toParams (AC.Payload sp.n)), a.Of blk →
      (∀ x, x ∈ blk.acPayload.1 ↔ ∃ b, (x, b) ∈ d) →
      (∀ x, x ∈ blk.acPayload.2 ∧ x ∈ blk.acPayload.1 ↔ (x, true) ∈ d) →
      (nodeOnBlockExecutable sp (absNodeValue sp.n B.bytes) self mv t s (some a) (some d) = none ↔
        ¬ (4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1)) ∨
          s < (absNodeValue sp.n B.bytes).m ∨ timeLimit ≤ t ∨
          (timeLimit : Int) ≤ 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2) ∨
          s < blk.slot ∨ declCapacity < d.length ∨ (∃ x ∈ d, x.1.slot + 1 ≠ blk.slot) ∨
          Store.onBlock st.fg blk = none ∨ blockCount B.bytes = blockCapacity ∨
          blockAttCapacity < blk.fgPayload.length ∨
          attCapacity < (st.fg.addAtts blk.fgPayload).atts.length ∨
          lockCapacity < (Node.onBlock self st (t : Int) blk).1.ac.locks.ncard ∨
          voteCapacity < ((Node.onBlock self st (t : Int) blk).1.ac.entries s).length) ∧
      ∀ v' r,
        nodeOnBlockExecutable sp (absNodeValue sp.n B.bytes) self mv t s (some a) (some d) =
          some (v', r) →
        DeclSlots v' ∧
        (∀ B' : ConcreteState, absNodeValue sp.n B'.bytes = v' →
          AbsNode sp B'.bytes (Node.onBlock self st (t : Int) blk).1) ∧
        ∃ st' es, Store.onBlock st.fg blk = some st' ∧
          (Node.onBlock self st (t : Int) blk).2 =
            [.fg (.block blk true), .ac ⟨.block blk, Store.toFrame st', es⟩] ∧
          es.map (fun e => e.msg) = r.toList := by
  refine ⟨fun _ => rfl, fun a? => by cases a? <;> rfl, fun a d blk hb hp1 hp2 => ?_⟩
  have hsl : ∀ x ∈ (advanceSlot (absNodeValue sp.n B.bytes) s).poolBefore, x.1.slot = s - 1 :=
    advanceSlot_slots s (fun x hx => poolVotes_slot hx) (fun x hx => poolVotes_slot hx)
  have hfull : blockCapacity ≤ (absNodeValue sp.n B.bytes).sigma.blocks.length ↔
      blockCount B.bytes = blockCapacity := by
    show blockCapacity ≤ (absValue sp.n B.bytes).blocks.length ↔ _
    rw [length_absValue]
    exact ⟨fun h => Nat.le_antisymm hI.1.blockCount_le h, fun h => Nat.le_of_eq h.symm⟩
  obtain ⟨krej, kacc⟩ := nodeOnBlockExecutable_absValue sp _ st self mv t s (.of_state hI hA) hsl
    hmv a d blk hb hp1 hp2
  refine ⟨?_, fun v' r hr => ?_⟩
  · rw [krej, hfull]
  · obtain ⟨g, -, -, -, h3⟩ := kacc v' r hr
    refine ⟨g.2.2.1, fun B' hB' => ?_, h3⟩
    subst hB'
    exact g.absNode

end GoldilocksAsm
