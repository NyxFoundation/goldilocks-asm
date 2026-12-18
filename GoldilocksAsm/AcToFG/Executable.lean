module

public import GoldilocksAsm.Common.Ac.Basic
public import ConsensusLean.Instances.Goldilocks.Spec.AC.Actions

/-! # `ac_to_fg` on abstract values

The function `acToFGExecutable`: from the abstract value of a concrete state with all its parts, the
time `t` of the call and its slot `s`, it computes the value after `ac_to_fg` and the root of the
block `ac_to_fg` returns, if there is one, or rejects.

`AC.acToFG` of the abstract specification cannot be run: it picks the deepest block of a set of
blocks, stated with the live locks and the viable tree of the frame. `acToFGExecutable` runs: it
computes the same on the list of blocks of the concrete state (`Common/Ac/Basic.lean`). That the two
agree is `acToFGExecutable_spec` (`AcToFG/ExecutableSpec.lean`). -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-- The root of the block `ac_to_fg` considers (`AC.fgSource`) at a time of the slot `s`, if
there is one. There is none when the viable tree is empty. Else it is the deepest block under a
live fast lock of the slot `s − 2` or later; and when there is none and deep sources are on at
the depth `D`, the deepest block at or below the anchor, other than genesis, received by the
start of the slot `s − D`. -/
def fgSourceValue (sp : AC.ACParams) (v : AbsNodeValue sp.n) (s : Nat) : Option Nat :=
  if v.sigma.tree.any (fun e => inViableTree v.sigma e.1) = true then
    let live := liveLocksValue v.sigma v.locks s
    let fast := deepestValue v.sigma
      ((live.filter fun l => l.fast && decide (s ≤ l.slot + 2)).map fun l => l.block)
    match sp.deepDepth with
    | none => fast
    | some D => fast.orElse fun _ =>
      deepestValue v.sigma
        (((v.sigma.blocks.zip v.metadata).filter fun x =>
          inFrame v.sigma x.1.1 && anc v.sigma.tree x.1.1 (anchorValue v.sigma v.locks s) &&
            decide (x.1.1 ≠ sp.genesisRoot) &&
            decide (x.2.stamp ≤ AC.ETime.of (4 * sp.Δ * ((s : Int) - (D : Int))))).map
          fun x => x.1.1)
  else none

/-- **`ac_to_fg` on abstract values.** From the abstract value `v` of a concrete state with all its
parts, the time `t` and its slot `s`: none when it rejects, else the value after the call and the
root of the block `ac_to_fg` returns, if there is one.

It rejects when `t` is not a time of the slot `s`, when `s` is before `m`, and when `t` or `4Δ·(s +
k + 2)` reaches the upper bound on times. Else the value is that of `advanceSlot`: the current slot
is moved to `s`, the pools and `saved` with it, and nothing else changes. The root is that of
`fgSourceValue` when the node has joined, and there is none when it has not. -/
def acToFGExecutable (sp : AC.ACParams) (v : AbsNodeValue sp.n) (t s : Nat) :
    Option (AbsNodeValue sp.n × Option Nat) :=
  if 4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1) ∧ v.m ≤ s ∧
      t < timeLimit ∧ 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2) < (timeLimit : Int) then
    some (advanceSlot v s, if joinedValue sp v s = true then fgSourceValue sp v s else none)
  else none

end GoldilocksAsm
