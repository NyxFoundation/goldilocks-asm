module

public import GoldilocksAsm.Common.Ac.Head
public import ConsensusLean.Instances.Goldilocks.Spec.AC.Actions

/-! # The voting transition and the optimistic confirmation, on abstract values

The calls of the AC that receive something (`ac_on_block`, `ac_on_message`) run the optimistic
confirmation and then the voting transition `try_vote`, and the tick runs the voting transition. The
abstract specification states them on sets of votes, of locks and of blocks; none of them can be
run. This file gives each a form that runs on the abstract value of a concrete state with all its
parts: the merged view of the votes (`mergedViewValue`), the voter block tree and the vote domain
(`voterTreeValue`, `voteDomainValue`), the walk of the viable tree of a domain (`headValueIn`), the
veto of the highest live lock and the expiry of a new fast lock (`conflictsValue`,
`fastExpiryValue`), the optimistic confirmation (`optimisticValue`), the admission of the own vote
(`admitOwnValue`), and the voting transition (`castVoteValue`, `tryVoteValue`). That each agrees
with the abstract specification is in `Common/Ac/VoteSpec.lean`.

The merged view counts a declared head vote of a block by the pool of the slot of the vote. A
concrete state holds the pools of the slots `m − 1` and `m` alone, so the representation invariant
says that a declared head vote of a block is of the slot before that of the block (`DeclSlots`,
`Common/ConcreteState/Node.lean`): the declared head votes of the blocks of the slot `s` are then
counted by the pool of the slot `s − 1`. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-! ## The merged view -/

/-- The roots of the blocks of the tree of the frame that are of the slot `s`. -/
def slotRoots {n : Nat} (v : AbsNodeValue n) (s : Nat) : List Nat :=
  (v.sigma.tree.map Prod.fst).filter fun r => ((metaOf v r).map fun f => f.slot) == some s

/-- Whether a declared head vote should be counted (`AC.ShouldCountDeclaredVote`), with the pool
`entries` of its slot: the pool holds the vote, or two votes of its validator. -/
def countedValue {n : Nat} (entries : List (AC.Vote n × Time)) (x : AC.Vote n) : Bool :=
  decide (x ∈ entries.map Prod.fst) ||
    decide (x.val ∈ equivocatorsValue (entries.map Prod.fst))

/-- The vote freeze of the votes of the slot `s − 1` (`AC.freeze`), on the extended time line. -/
def freezeValue (sp : AC.ACParams) (s : Nat) : AC.ETime :=
  AC.ETime.of (4 * sp.Δ * ((s : Int) - 1) + 3 * sp.Δ)

/-- The merged view (`AC.mergedVoteView`) at the slot `s`, from a value whose current slot is `s`:
the votes of the slot `s − 1` accepted before the vote freeze, with those resolved before it as
support; and the declared head votes of the blocks of the slot `s` of the tree of the frame that
should be counted, with, as support, those of them that the block flags as support and whose head is
a block of the tree of a slot before `s`. -/
def mergedViewValue (sp : AC.ACParams) (v : AbsNodeValue sp.n) (s : Nat) :
    List (AC.Vote sp.n) × List (AC.Vote sp.n) :=
  let entries := if s = 0 then [] else v.poolBefore
  let base := voteViewValue v entries (freezeValue sp s)
  let decl := (slotRoots v s).flatMap fun r => ((metaOf v r).map fun f => f.declared).getD []
  (base.1 ++ (decl.filter fun x => countedValue entries x.1).map Prod.fst,
    base.2 ++ (decl.filter fun x => x.2 && countedValue entries x.1 &&
      ((metaOf v x.1.head).any fun f => decide (f.slot + 1 ≤ s))).map Prod.fst)

/-! ## The vote domain -/

/-- The roots of the voter block tree (`AC.voterBlockTree`) at the slot `s`: the blocks of the
tree of the frame received before the vote freeze, and the ancestors of the blocks of the slot
`s`. -/
def voterTreeValue (sp : AC.ACParams) (v : AbsNodeValue sp.n) (s : Nat) : List Nat :=
  (v.sigma.tree.map Prod.fst).filter fun r =>
    ((metaOf v r).any fun f => decide (f.stamp < freezeValue sp s)) ||
      (inFrame v.sigma r && (slotRoots v s).any fun p => anc v.sigma.tree r p)

/-- Whether the block with root `r` is in the viable tree (`Frame.viableTree`) of the blocks of
the tree of the frame with the roots `R`: it is one of them and is an ancestor of a viable head
that is one of them. -/
def viableIn {n : Nat} (v : AbsValue n) (R : List Nat) (r : Nat) : Bool :=
  decide (r ∈ R) && inFrame v r &&
    (toFrameExecutable v).viableHeads.any fun w => decide (w ∈ R) && anc v.tree r w

/-- The roots of the vote domain (`AC.voteDomain`) at the slot `s`: the voter block tree, or the
whole tree of the frame when the voter block tree has no viable block. -/
def voteDomainValue (sp : AC.ACParams) (v : AbsNodeValue sp.n) (s : Nat) : List Nat :=
  if (voterTreeValue sp v s).any (viableIn v.sigma (voterTreeValue sp v s)) = true then
    voterTreeValue sp v s
  else (v.sigma.tree.map Prod.fst).filter (inFrame v.sigma)

/-- The root of the head (`AC.getHead`) of the walk at the slot `s` of the tree of the blocks
`inT` accepts, from the anchor of the locks `locks`, with the head score and the eligibility of
the view `V` at the slot `j`. -/
def headValueIn {n : Nat} (v : AbsNodeValue n) (inT : Nat → Bool) (locks : List AC.Lock)
    (V : List (AC.Vote n) × List (AC.Vote n)) (j : Int) (s : Nat) : Nat :=
  ghostValue
    (fun h => (v.sigma.tree.filter fun e =>
      inT e.1 && e.2 == some h && headEligibleValue v V j s e).map Prod.fst)
    (headScoreValue v V j) (toFrameExecutable v.sigma).tree.length (anchorValue v.sigma locks s)

/-! ## The optimistic confirmation -/

/-- Whether the highest live lock vetoes the block with root `r` (`AC.conflictsWithLock`) at the
slot `s`: there is a highest live lock, and neither block is an ancestor of the other. -/
def conflictsValue {n : Nat} (v : AbsValue n) (locks : List AC.Lock) (s r : Nat) : Bool :=
  match deepestValue v ((liveLocksValue v locks s).map fun l => l.block) with
  | none => false
  | some h => !(anc v.tree r h || anc v.tree h r)

/-- The expiry of a new fast lock of the slot `s` (`AC.fastExpiry`): the latest expiry of the
live fast locks of earlier slots plus `c`, or `s + c` when there is none, and at most `s + k`. -/
def fastExpiryValue (sp : AC.ACParams) (v : AbsValue sp.n) (locks : List AC.Lock) (s : Nat) :
    Nat :=
  let es := ((liveLocksValue v locks s).filter fun l => l.fast && decide (l.slot < s)).map
    fun l => l.expiry
  min (s + sp.k) (if es = [] then s + sp.c else es.foldr max 0 + sp.c)

/-- The validators that vote for the block with root `r` in the optimistic test
(`AC.optimisticVoters`): those with a vote in the pool of the slot `m` whose head is in the tree
of the frame and extends the block. A validator can be listed more than once. -/
def optimisticVotersValue {n : Nat} (v : AbsNodeValue n) (r : Nat) : List (Fin n) :=
  (v.pool.filter fun x => inFrame v.sigma x.1.head && anc v.sigma.tree r x.1.head).map
    fun x => x.1.val

/-- The root of the block the optimistic check locks (`AC.optimisticSelect`) at the time `t` of the
slot `s`, from a value whose current slot is `s`, if there is one: for a node that has joined, in a
slot after 0, before `4Δ·s + 2Δ` and with the switch on, the deepest block of the tree of the frame
with three quarters of the committee as voters that the highest live lock does not veto. -/
def optimisticSelectValue (sp : AC.ACParams) (v : AbsNodeValue sp.n) (t s : Nat) : Option Nat :=
  if joinedValue sp v s = true ∧ s ≠ 0 ∧ (t : Int) < 4 * sp.Δ * (s : Int) + 2 * sp.Δ ∧
      sp.optimistic = true then
    deepestValue v.sigma ((v.sigma.tree.map Prod.fst).filter fun r =>
      inFrame v.sigma r &&
        decide (3 * sp.committeeSize ≤ 4 * (optimisticVotersValue v r).dedup.length) &&
        !conflictsValue v.sigma v.locks s r)
  else none

/-- The value with the record `latest_confirmed` moved to the block with root `c`
(`AC.updateLatestConfirmed`): it stays when it is in the tree of the frame and the block is an
ancestor of it. -/
def updateLatestValue {n : Nat} (v : AbsNodeValue n) (c : Nat) : AbsNodeValue n :=
  if (inFrame v.sigma v.latestConfirmed && anc v.sigma.tree c v.latestConfirmed) = true then v
  else { v with latestConfirmed := c }

/-- The value after the optimistic confirmation (`AC.optimisticConfirmation`) at the time `t` of the
slot `s`, from a value whose current slot is `s`: when `optimisticSelectValue` finds a block, the
live locks with a new fast lock of the slot `s` on it, and the record moved to it; else nothing
changes. -/
def optimisticValue (sp : AC.ACParams) (v : AbsNodeValue sp.n) (t s : Nat) : AbsNodeValue sp.n :=
  match optimisticSelectValue sp v t s with
  | none => v
  | some b =>
    let l : AC.Lock := ⟨b, s, true, fastExpiryValue sp v.sigma v.locks s⟩
    updateLatestValue { v with locks := liveLocksValue v.sigma (v.locks ++ [l]) s } b

/-! ## The voting transition -/

/-- The value after the admission (`AC.admitVote`) of the own vote `x` of the slot `m` at the
time `t`: the vote enters the pool of the slot `m` with the time `t`, unless the pool holds it or
holds two votes of its validator. -/
def admitOwnValue {n : Nat} (v : AbsNodeValue n) (x : AC.Vote n) (t : Nat) : AbsNodeValue n :=
  if x ∈ v.pool.map Prod.fst ∨
      2 ≤ ((v.pool.map Prod.fst).filter fun y => decide (y.val = x.val)).dedup.length then v
  else { v with pool := v.pool ++ [(x, (t : Int))] }

/-- The vote of the voting transition, once the node is known to be due: at the validator `self`
with the vote permission `mv` of the slot, at the time `t` of the slot `s`, with the locks
`locks` after the unlocking and the merged view `V`. It walks the viable tree of the vote domain
to a head. Before `4Δ·s + Δ` nothing happens unless the slot is after 0 and the head is a block
of the slot. Else the locks are `locks`, `voted_slot` is `s`, and, with the permission, the own
vote for the head is emitted and admitted, and the optimistic confirmation runs. -/
def castVoteValue (sp : AC.ACParams) (v : AbsNodeValue sp.n) (locks : List AC.Lock)
    (V : List (AC.Vote sp.n) × List (AC.Vote sp.n)) (self : Fin sp.n) (mv : Bool) (t s : Nat) :
    AbsNodeValue sp.n × Option (AC.Vote sp.n) :=
  let h := headValueIn v (viableIn v.sigma (voteDomainValue sp v s)) locks V ((s : Int) - 1) s
  if (t : Int) < 4 * sp.Δ * (s : Int) + sp.Δ ∧
      (s = 0 ∨ ((metaOf v h).map fun f => f.slot) ≠ some s) then (v, none)
  else if mv = true then
    (optimisticValue sp
      (admitOwnValue { v with locks := locks, votedSlot := some s } ⟨self, s, h⟩ t) t s,
      some ⟨self, s, h⟩)
  else ({ v with locks := locks, votedSlot := some s }, none)

/-- **The voting transition on abstract values** (`AC.tryVote`) at the validator `self` with the
vote permission `mv` of the slot, at the time `t` of the slot `s`, from a value whose current slot
is `s`: the value after it and the vote it emits, if it emits one.

Nothing happens when the node has not joined, has voted in the slot, or `t` is after `4Δ·s + Δ`.
Else it unlocks against the merged view (in a slot after 0) and votes as `castVoteValue` says. -/
def tryVoteValue (sp : AC.ACParams) (v : AbsNodeValue sp.n) (self : Fin sp.n) (mv : Bool)
    (t s : Nat) : AbsNodeValue sp.n × Option (AC.Vote sp.n) :=
  if joinedValue sp v s = false ∨ v.votedSlot = some s ∨
      4 * sp.Δ * (s : Int) + sp.Δ < (t : Int) then (v, none)
  else
    castVoteValue sp v
      (if 0 < s then unlockValue sp v v.locks s ((s : Int) - 1) (mergedViewValue sp v s)
        else v.locks)
      (mergedViewValue sp v s) self mv t s

end GoldilocksAsm
