module

public import GoldilocksAsm.Common.Ac.Basic
public import ConsensusLean.Instances.Goldilocks.Spec.AC.ForkChoice

/-! # The views, the unlocking and the fork choice, on abstract values

The calls of the AC that walk to a head read the votes of a slot as a view, move the locks back
against it, and walk the viable tree from the anchor. The abstract specification states these on
sets of votes, of validators and of blocks, and counts with the cardinality of a set; none of them
can be run. This file gives each a form that runs on the abstract value of a concrete state with all
its parts, with the blocks named by their roots and the sets as lists; that each agrees with the
abstract specification is in `Common/Ac/HeadSpec.lean`. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-! ## The views -/

/-- The metadata of the block with root `r`, when that block is in the tree of the frame. -/
def metaOf {n : Nat} (v : AbsNodeValue n) (r : Nat) : Option (BlockMetadata n) :=
  if inFrame v.sigma r = true then
    ((v.sigma.blocks.zip v.metadata).find? fun x => x.1.1 == r).map fun x => x.2
  else none

/-- The time a vote was accepted (`ACState.voteStamp`), read in the pool `entries` of its slot:
+∞ for a vote the pool does not hold. -/
def voteStampValue {n : Nat} (entries : List (AC.Vote n × Time)) (x : AC.Vote n) : AC.ETime :=
  (entries.lookup x).elim ⊤ AC.ETime.of

/-- The resolution time of a vote (`AC.resolutionTime`), with the pool `entries` of its slot: +∞
when its head is not in the tree of the frame or is of a later slot than the vote, else the later
of the time the vote was accepted and the time its head was received. -/
def resolutionValue {n : Nat} (v : AbsNodeValue n) (entries : List (AC.Vote n × Time))
    (x : AC.Vote n) : AC.ETime :=
  match metaOf v x.head with
  | none => ⊤
  | some f => if x.slot < f.slot then ⊤ else max (voteStampValue entries x) f.stamp

/-- The view of the votes of a slot (`AC.voteViewList`), from the pool `entries` of that slot: the
votes accepted before the cutoff, and those of them resolved before it, both in the order of the
pool. -/
def voteViewValue {n : Nat} (v : AbsNodeValue n) (entries : List (AC.Vote n × Time))
    (cutoff : AC.ETime) : List (AC.Vote n) × List (AC.Vote n) :=
  let votes := (entries.map Prod.fst).filter fun x => decide (voteStampValue entries x < cutoff)
  (votes, votes.filter fun x => decide (resolutionValue v entries x < cutoff))

/-- The equivocators (`AC.equivocators`) of a list of votes: the validator of each vote for which
the list holds another vote of the same validator. A validator can be listed more than once. -/
def equivocatorsValue {n : Nat} (votes : List (AC.Vote n)) : List (Fin n) :=
  (votes.filter fun x => votes.any fun y => decide (y ≠ x) && decide (y.val = x.val)).map
    fun x => x.val

/-! ## The unlocking -/

/-- The opponents (`AC.opponents`) of the block with root `r` in the view `V` against the votes of
the slot `j`: the equivocators, and the validators with a vote of the slot `j` in the support
whose head is in the tree of the frame and conflicts with the block. A validator can be listed
more than once. -/
def opponentsValue {n : Nat} (v : AbsNodeValue n) (V : List (AC.Vote n) × List (AC.Vote n))
    (j : Int) (r : Nat) : List (Fin n) :=
  equivocatorsValue V.1 ++
    (V.2.filter fun x => decide ((x.slot : Int) = j) && inFrame v.sigma x.head &&
      !(anc v.sigma.tree x.head r || anc v.sigma.tree r x.head)).map fun x => x.val

/-- The root of the block the unlocking moves a lock on the block with root `b` to
(`AC.unlockTarget`): the deepest ancestor of the block in the tree of the frame with fewer than
half of the committee as opponents, or `F`. -/
def unlockTargetValue (sp : AC.ACParams) (v : AbsNodeValue sp.n)
    (V : List (AC.Vote sp.n) × List (AC.Vote sp.n)) (j : Int) (b : Nat) : Nat :=
  (deepestValue v.sigma ((v.sigma.tree.map Prod.fst).filter fun r =>
    inFrame v.sigma r && anc v.sigma.tree r b &&
      decide (2 * (opponentsValue v V j r).dedup.length < sp.committeeSize))).getD v.sigma.F

/-- The locks after the unlocking (`AC.unlock`) at the slot `s` against the votes of the slot `j`
of the view `V`: the live locks, each of a slot below `j` moved to where `unlockTargetValue`
says. -/
def unlockValue (sp : AC.ACParams) (v : AbsNodeValue sp.n) (locks : List AC.Lock) (s : Nat)
    (j : Int) (V : List (AC.Vote sp.n) × List (AC.Vote sp.n)) : List AC.Lock :=
  (liveLocksValue v.sigma locks s).map fun l =>
    if (l.slot : Int) < j then { l with block := unlockTargetValue sp v V j l.block } else l

/-! ## The fork choice -/

/-- The supporters (`AC.supporters`) of the block with root `r` in the view `V` at the slot `j`:
the validators that are not equivocators and have a vote of the slot `j` in the support whose head
is in the tree of the frame and extends the block. A validator can be listed more than once. -/
def supportersValue {n : Nat} (v : AbsNodeValue n) (V : List (AC.Vote n) × List (AC.Vote n))
    (j : Int) (r : Nat) : List (Fin n) :=
  (V.2.filter fun x => decide (x.val ∉ equivocatorsValue V.1) && decide ((x.slot : Int) = j) &&
    inFrame v.sigma x.head && anc v.sigma.tree r x.head).map fun x => x.val

/-- The head score (`AC.headScore`) of the block with root `r`: the sum of the number of
equivocators and the number of its supporters. -/
def headScoreValue {n : Nat} (v : AbsNodeValue n) (V : List (AC.Vote n) × List (AC.Vote n))
    (j : Int) (r : Nat) : Nat :=
  (equivocatorsValue V.1).dedup.length + (supportersValue v V j r).dedup.length

/-- Whether a walk at the slot `s` may go to the block with the root and the parent `e`
(`AC.headEligible`): its parent is not a viable head, or it is of the slot `s`, or its head score
is a strict majority of the voters. -/
def headEligibleValue {n : Nat} (v : AbsNodeValue n) (V : List (AC.Vote n) × List (AC.Vote n))
    (j : Int) (s : Nat) (e : Nat × Option Nat) : Bool :=
  !((toFrameExecutable v.sigma).viableHeads.any fun w => e.2 == some w) ||
    ((metaOf v e.1).map fun f => f.slot) == some s ||
    decide ((V.1.map fun x => x.val).dedup.length < 2 * headScoreValue v V j e.1)

/-- The best (`AC.IsBest`) of the blocks with the roots `R` by a score: the one with a greater
score than every other, the smaller root for two of the same score. There is none when `R` is
empty. -/
def bestValue (score : Nat → Nat) (R : List Nat) : Option Nat :=
  R.find? fun b => R.all fun c =>
    c == b || decide (score c < score b) || (score c == score b && decide (b < c))

/-- The walk (`AC.ghost`) from the block with root `h`, of at most `fuel` steps: each step goes to
the best of the children `children` gives, and the walk stops when there is none. -/
def ghostValue (children : Nat → List Nat) (score : Nat → Nat) : Nat → Nat → Nat
  | 0, h => h
  | fuel + 1, h =>
    match bestValue score (children h) with
    | some c => ghostValue children score fuel c
    | none => h

/-- The root of the head (`AC.getHead`) of the walk of the viable tree of the whole tree of the
frame at the slot `s`, from the anchor of the locks `locks`, with the head score and the
eligibility of the view `V` at the slot `j`. -/
def headValue {n : Nat} (v : AbsNodeValue n) (locks : List AC.Lock)
    (V : List (AC.Vote n) × List (AC.Vote n)) (j : Int) (s : Nat) : Nat :=
  ghostValue
    (fun h => (v.sigma.tree.filter fun e =>
      inViableTree v.sigma e.1 && e.2 == some h && headEligibleValue v V j s e).map Prod.fst)
    (headScoreValue v V j) (toFrameExecutable v.sigma).tree.length (anchorValue v.sigma locks s)

end GoldilocksAsm
