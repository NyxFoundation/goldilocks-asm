module

public import GoldilocksAsm.AcProposal.Executable
public import GoldilocksAsm.Common.Ac.HeadSpec

/-! # `ac_proposal` on abstract values agrees with the abstract specification

`acProposalExecutable` (`AcProposal/Executable.lean`) computes `ac_proposal` on the abstract value
of a concrete state with all its parts. This file proves `acProposalExecutable_spec`: for a concrete
state that satisfies the representation invariant, every store and every AC state the concrete state
is in the abstraction relation with, the function rejects exactly in the cases it names, the value
it returns is in the abstraction relation of the AC state with the state `AC.acProposal` returns for
the frame of the store, and the root of the parent and the payload it returns are those
`AC.acProposal` returns.

The parent `AC.acProposal` returns is the head of a walk through sets of blocks, from the anchor of
locks unlocked against a view; each is what its form on abstract values computes
(`Common/Ac/HeadSpec.lean`). Nothing here depends on the machine. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-- Each vote of a pool of a concrete state is of the slot the pool is read at. -/
theorem poolVotes_slot {n : Nat} {B : List UInt8} {k s : Nat} {x : AC.Vote n × Time}
    (hx : x ∈ poolVotes n B k s) : x.1.slot = s := by
  unfold poolVotes at hx
  obtain ⟨i, -, h⟩ := List.mem_filterMap.1 hx
  split at h
  · cases h; rfl
  · exact nomatch h

/-- **The parent and the payload of a proposal.** At a time of the slot `s` at which the node has
joined, for a value whose current slot is `s` and whose pool of the slot `s − 1` holds votes of that
slot: the root of the parent and the payload `AC.acProposal` returns for the frame of the store are
what `proposalValue` computes. -/
theorem proposal_root (sp : AC.ACParams) {v : AbsNodeValue sp.n}
    {st : Store sp.toParams (AC.Payload sp.n)} {A : AC.ACState sp.n} (hv : AbsD v.sigma st)
    (hw : ParentsFirst v.sigma.tree) (hI : AbsMeta v st) (hA : AbsAC v A) {t : Time} {s : Nat}
    (hs : sp.slot t = s) (hm : v.m = s) (hsl : ∀ x ∈ v.poolBefore, x.1.slot = s - 1)
    (hj : AC.joined sp A t) :
    (AC.acProposal sp A (Store.toFrame st) t).2.map (fun x => (x.1.head.root, x.2)) =
      some (proposalValue sp v s) := by
  have hp : A.poolAt ((s : Int) - 1) = (if s = 0 then [] else v.poolBefore).map Prod.fst := by
    unfold AC.ACState.poolAt
    by_cases h0 : s = 0
    · rw [ite_eq_left h0, ite_eq_left (by omega)]
      rfl
    · rw [ite_eq_right h0, ite_eq_right (by omega)]
      show (A.entries ((s : Int) - 1).toNat).map Prod.fst = _
      rw [show ((s : Int) - 1).toNat = v.m - 1 by omega, hA.poolBefore (by omega)]
  have hst : ∀ x ∈ (if s = 0 then [] else v.poolBefore).map Prod.fst,
      A.voteStamp x = voteStampValue (if s = 0 then [] else v.poolBefore) x := by
    intro x hx
    by_cases h0 : s = 0
    · rw [ite_eq_left h0] at hx
      exact nomatch hx
    · rw [ite_eq_right h0] at hx ⊢
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      unfold AC.ACState.voteStamp voteStampValue
      rw [hsl y hy, show s - 1 = v.m - 1 by omega, hA.poolBefore (by omega)]
  have hview := voteView_eq hv hw hI hA (cutoff := ⊤) hp hst
  unfold AC.acProposal proposalValue
  rw [ite_eq_right (not_not.2 hj)]
  dsimp only
  rw [hs, hview]
  have hgen : ∀ A' : AC.ACState sp.n,
      A'.locks = AC.unlock sp A.locks (Store.toFrame st) t ((s : Int) - 1)
        (AC.View.ofLists (voteViewValue v (if s = 0 then [] else v.poolBefore) ⊤)) →
      (AC.getHead sp A' (Store.toFrame st) t
        ((Store.toFrame st).viableTree (Store.toFrame st).tree)
        (AC.View.ofLists (voteViewValue v (if s = 0 then [] else v.poolBefore) ⊤))
        ((s : Int) - 1)).root =
      headValue v (unlockValue sp v v.locks s ((s : Int) - 1)
        (voteViewValue v (if s = 0 then [] else v.poolBefore) ⊤))
        (voteViewValue v (if s = 0 then [] else v.poolBefore) ⊤) ((s : Int) - 1) s := by
    intro A' hA'
    have hL : A'.locks = {l | l ∈ unlockValue sp v v.locks s ((s : Int) - 1)
        (voteViewValue v (if s = 0 then [] else v.poolBefore) ⊤)} := by
      rw [hA', hA.locks]
      ext l
      exact unlock_iff hv hw hs _ _ l
    have hanc := anchor_root hv hw hs hL
    have hg := ghost_root hv hw hI hA (voteViewValue v (if s = 0 then [] else v.poolBefore) ⊤)
      ((s : Int) - 1) hs (Store.toFrame st).tree.ncard _ hanc.1
    unfold AC.getHead headValue
    rw [hg.2, hanc.2, frame_ncard hv hw]
  exact congrArg some (Prod.ext (hgen _ rfl) rfl)

/-- **The parent of a proposal is a block of the tree of the frame.** At a time of the slot `s`,
the head of the walk `AC.acProposal` returns for the frame of the store, when it returns one, is a
block of the tree of that frame. -/
theorem proposal_head_mem (sp : AC.ACParams) {v : AbsNodeValue sp.n}
    {st : Store sp.toParams (AC.Payload sp.n)} {A : AC.ACState sp.n} (hv : AbsD v.sigma st)
    (hw : ParentsFirst v.sigma.tree) (hI : AbsMeta v st) (hA : AbsAC v A) {t : Time} {s : Nat}
    (hs : sp.slot t = s)
    {dh : DutyHead sp.n (List (FG.Att sp.n)) (AC.Payload sp.n)} {p : AC.Payload sp.n}
    (h : (AC.acProposal sp A (Store.toFrame st) t).2 = some (dh, p)) :
    dh.head ∈ (Store.toFrame st).tree := by
  unfold AC.acProposal at h
  split at h
  · exact nomatch h
  · dsimp only at h
    rw [hs] at h
    have hL : ∀ V : List (AC.Vote sp.n) × List (AC.Vote sp.n),
        AC.unlock sp A.locks (Store.toFrame st) t ((s : Int) - 1) (AC.View.ofLists V) =
          {l | l ∈ unlockValue sp v v.locks s ((s : Int) - 1) V} := by
      intro V
      rw [hA.locks]
      ext l
      exact unlock_iff hv hw hs _ _ l
    have key : ∀ A' : AC.ACState sp.n,
        A'.locks = AC.unlock sp A.locks (Store.toFrame st) t ((s : Int) - 1)
          (AC.View.ofLists (AC.voteViewList A (Store.toFrame st) ((s : Int) - 1) ⊤)) →
        AC.getHead sp A' (Store.toFrame st) t
          ((Store.toFrame st).viableTree (Store.toFrame st).tree)
          (AC.View.ofLists (AC.voteViewList A (Store.toFrame st) ((s : Int) - 1) ⊤))
          ((s : Int) - 1) ∈ (Store.toFrame st).tree := by
      intro A' hA'
      have hanc := anchor_root hv hw hs (hA'.trans (hL _))
      unfold AC.getHead
      exact (ghost_root hv hw hI hA _ ((s : Int) - 1) hs (Store.toFrame st).tree.ncard _
        hanc.1).1
    cases h
    exact key _ rfl

/-- `ac_proposal` on abstract values agrees with `AC.acProposal`, for a value that need not be the
abstract value of a concrete state (as `acOnTickExecutable_absValue`): the node handler of a tick
calls `ac_proposal` on the value `ac_on_tick` returns. -/
theorem acProposalExecutable_absValue (sp : AC.ACParams) (v : AbsNodeValue sp.n)
    (st : Store sp.toParams (AC.Payload sp.n)) (A : AC.ACState sp.n) (t s : Nat)
    (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree)
    (hsl : ∀ x ∈ (advanceSlot v s).poolBefore, x.1.slot = s - 1)
    (hN : AbsMeta v st) (hA : AbsAC v A) :
    (acProposalExecutable sp v t s = none ↔
      ¬ (4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1)) ∨
        s < v.m ∨ timeLimit ≤ t ∨
        (timeLimit : Int) ≤ 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2)) ∧
      ∀ v' r, acProposalExecutable sp v t s = some (v', r) →
        v'.sigma = v.sigma ∧
        v'.record = v.record ∧
        v'.metadata = v.metadata ∧
        v'.m = s ∧ v'.poolBefore = (advanceSlot v s).poolBefore ∧
        AbsAC v' (AC.acProposal sp A (Store.toFrame st) (t : Int)).1 ∧
        r = (AC.acProposal sp A (Store.toFrame st) (t : Int)).2.map
          fun x => (x.1.head.root, x.2) := by
  unfold acProposalExecutable
  constructor
  · by_cases hc : 4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1) ∧
        v.m ≤ s ∧ t < timeLimit ∧ 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2) < (timeLimit : Int)
    · rw [ite_eq_left hc]
      refine ⟨fun h => (Option.some_ne_none _ h).elim, fun h => ?_⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := hc
      rcases h with h | h | h | h
      · exact absurd ⟨h1, h2⟩ h
      · omega
      · omega
      · exact absurd h5 (Int.not_lt.2 h)
    · rw [ite_eq_right hc]
      refine ⟨fun _ => ?_, fun _ => rfl⟩
      by_cases h1 : 4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1)
      · by_cases h3 : v.m ≤ s
        · by_cases h4 : t < timeLimit
          · exact .inr (.inr (.inr (Int.not_lt.1 fun h5 => hc ⟨h1.1, h1.2, h3, h4, h5⟩)))
          · exact .inr (.inr (.inl (by omega)))
        · exact .inr (.inl (by omega))
      · exact .inl h1
  · intro v' r hr
    split at hr
    case isFalse => exact nomatch hr
    case isTrue hc =>
      have hs : sp.slot (t : Int) = s := slot_of_range sp hc.1 hc.2.1
      have hA' : AbsAC (advanceSlot v s) A := hA.advanceSlot hc.2.2.1
      cases hr
      refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · have h1 : (AC.acProposal sp A (Store.toFrame st) (t : Int)).1 = A := by
          unfold AC.acProposal
          split <;> rfl
        rw [h1]
        exact hA'
      · by_cases hj : AC.joined sp A (t : Int)
        · rw [ite_eq_left ((joined_iff hA hs).1 hj)]
          exact (proposal_root sp (v := advanceSlot v s) hv hw hN hA' hs rfl hsl hj).symm
        · rw [ite_eq_right (fun h => hj ((joined_iff hA hs).2 h))]
          unfold AC.acProposal
          rw [ite_eq_left hj]
          rfl

/-- **`ac_proposal` on abstract values agrees with `AC.acProposal`.** For parameters `sp` of the
abstract specification, a concrete state `B` that satisfies the representation invariant, every
store `st` and every AC state `A` that `B` is in the abstraction relation with, every time `t` and
slot `s`: `acProposalExecutable` rejects exactly when `t` is not a time of the slot `s`, `s` is
before `m`, or `t` or `4Δ·(s + k + 2)` reaches the upper bound on times; and when it returns a value
and a result, the part of `Σ`, the record and the metadata of the blocks stay, the value is in the
abstraction relation of the AC state with the state `AC.acProposal` returns for the frame of `st`,
and the result is the root of the parent and the payload `AC.acProposal` returns, none when it
returns none.

The only hypotheses are the representation invariant and the abstraction relation. -/
theorem acProposalExecutable_spec (sp : AC.ACParams) (B : ConcreteState)
    (st : Store sp.toParams (AC.Payload sp.n)) (A : AC.ACState sp.n) (t s : Nat)
    (hI : Inv sp.n B.bytes) (hS : Abs B.bytes st) (hN : AbsMeta (absNodeValue sp.n B.bytes) st)
    (hA : AbsAC (absNodeValue sp.n B.bytes) A) :
    (acProposalExecutable sp (absNodeValue sp.n B.bytes) t s = none ↔
      ¬ (4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1)) ∨
        s < (absNodeValue sp.n B.bytes).m ∨ timeLimit ≤ t ∨
        (timeLimit : Int) ≤ 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2)) ∧
      ∀ v' r, acProposalExecutable sp (absNodeValue sp.n B.bytes) t s = some (v', r) →
        v'.sigma = (absNodeValue sp.n B.bytes).sigma ∧
        v'.record = (absNodeValue sp.n B.bytes).record ∧
        v'.metadata = (absNodeValue sp.n B.bytes).metadata ∧
        AbsAC v' (AC.acProposal sp A (Store.toFrame st) (t : Int)).1 ∧
        r = (AC.acProposal sp A (Store.toFrame st) (t : Int)).2.map
          fun x => (x.1.head.root, x.2) := by
  have hw : ParentsFirst (absNodeValue sp.n B.bytes).sigma.tree := by
    show ParentsFirst (absValue sp.n B.bytes).tree
    rw [tree_absValue]; exact hI.parentsFirst
  have hv : AbsD (absNodeValue sp.n B.bytes).sigma st := Abs_iff.1 hS
  have hpb : ∀ x ∈ (absNodeValue sp.n B.bytes).poolBefore,
      x.1.slot = (absNodeValue sp.n B.bytes).m - 1 := fun x hx => poolVotes_slot hx
  have hpl : ∀ x ∈ (absNodeValue sp.n B.bytes).pool, x.1.slot = (absNodeValue sp.n B.bytes).m :=
    fun x hx => poolVotes_slot hx
  have h := acProposalExecutable_absValue sp _ st A t s hv hw (advanceSlot_slots s hpb hpl) hN hA
  exact ⟨h.1, fun v' r hr => by
    obtain ⟨g1, g2, g3, -, -, g4, g5⟩ := h.2 v' r hr
    exact ⟨g1, g2, g3, g4, g5⟩⟩

end GoldilocksAsm
