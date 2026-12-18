module

public import GoldilocksAsm.Common.Ac.Head
public import ConsensusLean.Instances.Goldilocks.Spec.AC.Actions

/-! # `ac_proposal` on abstract values

The function `acProposalExecutable`: from the abstract value of a concrete state with all its parts,
the time `t` of the call and its slot `s`, it computes the value after `ac_proposal`, and the root
of the parent and the payload `ac_proposal` returns, if it returns them, or rejects.

`AC.acProposal` of the abstract specification cannot be run: it unlocks against a view stated on
sets of votes, and walks to the head through sets of blocks. `acProposalExecutable` runs: it
computes the same on the lists of the concrete state (`Common/Ac/Head.lean`). That the two agree is
`acProposalExecutable_spec` (`AcProposal/ExecutableSpec.lean`). -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-- The root of the parent and the payload of a proposal (`AC.acProposal` for a node that has
joined) at a time of the slot `s`, from a value whose current slot is `s`. The payload is the view
of the whole pool of the slot `s − 1`: its votes, and those of them that are resolved, both in the
order of the pool. The parent is the head of the walk of the viable tree from the anchor of the
locks unlocked against that view. -/
def proposalValue (sp : AC.ACParams) (v : AbsNodeValue sp.n) (s : Nat) :
    Nat × AC.Payload sp.n :=
  let p := voteViewValue v (if s = 0 then [] else v.poolBefore) ⊤
  let j : Int := (s : Int) - 1
  (headValue v (unlockValue sp v v.locks s j p) p j s, p)

/-- **`ac_proposal` on abstract values.** From the abstract value `v` of a concrete state with all
its parts, the time `t` and its slot `s`: none when it rejects, else the value after the call, and
the root of the parent and the payload `ac_proposal` returns, if it returns them.

It rejects when `t` is not a time of the slot `s`, when `s` is before `m`, and when `t` or `4Δ·(s +
k + 2)` reaches the upper bound on times. Else the value is that of `advanceSlot`: the current slot
is moved to `s`, the pools and `saved` with it, and nothing else changes; the unlocking works on a
copy of the locks. The parent and the payload are those of `proposalValue` when the node has joined,
and there are none when it has not. -/
def acProposalExecutable (sp : AC.ACParams) (v : AbsNodeValue sp.n) (t s : Nat) :
    Option (AbsNodeValue sp.n × Option (Nat × AC.Payload sp.n)) :=
  if 4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1) ∧ v.m ≤ s ∧
      t < timeLimit ∧ 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2) < (timeLimit : Int) then
    some (advanceSlot v s,
      if joinedValue sp v s = true then some (proposalValue sp (advanceSlot v s) s) else none)
  else none

end GoldilocksAsm
