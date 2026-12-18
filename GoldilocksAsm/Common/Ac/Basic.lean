module

public import GoldilocksAsm.ToFrame.Executable
public import GoldilocksAsm.Common.ConcreteState.NodeAbstraction
public import ConsensusLean.Instances.Goldilocks.Spec.AC.Locks

/-! # The functions the calls of the AC share, on abstract values

The calls of the AC read the frame of the store and the locks through definitions the abstract
specification states on sets of blocks: ancestry in the tree of the frame, the viable tree, the
viable ancestor of a block, the depth of a block, the deepest block of a set, and the live locks.
None of them can be run. This file gives each a form that runs on the abstract value of a concrete
state, with the blocks named by their roots; that each agrees with the abstract specification is in
`Common/Ac/BasicSpec.lean`.

It also holds what every call that takes a time does first: the test that the node has joined
(`joinedValue`), and the move of the current slot `m` to the slot of the call (`advanceSlot`). -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-! ## The tree of the frame -/

/-- Whether the block with root `r` is in the tree of the frame: `F` is its ancestor. -/
def inFrame {n : Nat} (v : AbsValue n) (r : Nat) : Bool := anc v.tree v.F r

/-- Whether the block with root `r` is in the viable tree of the whole tree of the frame
(`Frame.viableTree`): it is in the tree of the frame and is an ancestor of a viable head. -/
def inViableTree {n : Nat} (v : AbsValue n) (r : Nat) : Bool :=
  inFrame v r && (toFrameExecutable v).viableHeads.any fun w => anc v.tree r w

/-- Whether the block with root `r` is a candidate of the viable ancestor
(`Frame.AncestorCandidate`): it is an ancestor of `F`, or it is in the viable tree. -/
def ancestorCandidate {n : Nat} (v : AbsValue n) (r : Nat) : Bool :=
  anc v.tree r v.F || inViableTree v r

/-- The first block that satisfies `c` on the way from the block with root `b` to the oldest
block of a tree, the newest block first: `b` itself, else its parent, and so on. There is none
when no block on the way satisfies `c`. -/
def firstAncestor (c : Nat → Bool) : List (Nat × Option Nat) → Nat → Option Nat
  | [], _ => none
  | (r, p) :: l, b =>
    if b = r then
      if c r = true then some r else (match p with | some q => firstAncestor c l q | none => none)
    else firstAncestor c l b

/-- `firstAncestor` at the newest block of a tree. -/
theorem firstAncestor_cons (c : Nat → Bool) (r : Nat) (p : Option Nat)
    (l : List (Nat × Option Nat)) (b : Nat) :
    firstAncestor c ((r, p) :: l) b =
      if b = r then
        if c r = true then some r else (match p with | some q => firstAncestor c l q | none => none)
      else firstAncestor c l b := by
  cases p <;> rfl

/-- The root of the viable ancestor (`Frame.viableAncestor`) of the block with root `r`: the
deepest of its ancestors that is a candidate. -/
def viableAncestorValue {n : Nat} (v : AbsValue n) (r : Nat) : Option Nat :=
  firstAncestor (ancestorCandidate v) v.tree r

/-- The depth (`AC.depth`) of the block with root `r` in the tree of the frame: the number of
its ancestors in that tree. -/
def depthValue {n : Nat} (v : AbsValue n) (r : Nat) : Nat :=
  (v.tree.filter fun e => inFrame v e.1 && anc v.tree e.1 r).length

/-- The root of the deepest (`AC.deepest`) of the blocks with the roots `R`: the one deeper than
every other, the smaller root for two of the same depth. There is none when `R` is empty. -/
def deepestValue {n : Nat} (v : AbsValue n) (R : List Nat) : Option Nat :=
  R.find? fun b => R.all fun c =>
    c == b || decide (depthValue v c < depthValue v b) ||
      (depthValue v c == depthValue v b && decide (b < c))

/-! ## The locks -/

/-- The live locks (`AC.liveLocks`) at the slot `s`: each lock that has not expired and whose
block is in the tree of the frame, moved back to the viable ancestor of its block. -/
def liveLocksValue {n : Nat} (v : AbsValue n) (locks : List AC.Lock) (s : Nat) : List AC.Lock :=
  locks.filterMap fun l =>
    if inFrame v l.block = true ∧ s ≤ l.expiry then
      (viableAncestorValue v l.block).map fun x => { l with block := x }
    else none

/-- The root of the anchor (`AC.getAnchor`) at the slot `s`: the block of the highest live lock,
or `F` when no lock is live. -/
def anchorValue {n : Nat} (v : AbsValue n) (locks : List AC.Lock) (s : Nat) : Nat :=
  (deepestValue v ((liveLocksValue v locks s).map fun l => l.block)).getD v.F

/-! ## What every call that takes a time does first -/

/-- Whether the node has joined (`AC.joined`) at a time of the slot `s`: there was no restart
after the start of the slot `s − 1`. -/
def joinedValue (sp : AC.ACParams) {n : Nat} (v : AbsNodeValue n) (s : Nat) : Bool :=
  match v.restartTime with
  | none => true
  | some r => decide ((r : Int) ≤ 4 * sp.Δ * ((s : Int) - 1))

/-- The value with the current slot moved from `m` to the slot `s` of a call, for `m ≤ s`: the pool
of the slot `m` becomes that of the slot before when `s` is `m + 1` and is dropped when `s` is
later, the pool of a new slot is empty, and `saved` is moved by `s − m` slots, with none for the new
slots. Nothing changes when `s` is `m`. -/
def advanceSlot {n : Nat} (v : AbsNodeValue n) (s : Nat) : AbsNodeValue n :=
  { v with
    m := s
    poolBefore := if s = v.m then v.poolBefore else if s = v.m + 1 then v.pool else []
    pool := if s = v.m then v.pool else []
    saved := (List.range lockWindowLimit).map fun i => v.saved[i + (s - v.m)]?.join }

end GoldilocksAsm
