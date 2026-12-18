module

public import GoldilocksAsm.Common.Ac.Basic
public import GoldilocksAsm.Common.BlockArgument

/-! # The block of a proposal on abstract values

The function `mkBlockExecutable`: from the abstract value of a concrete state with all its parts,
the proposer, the time `t` of the call and its slot `s`, the root of the parent and the digest the
caller computed, it computes the value after the call and the block of a proposal, or rejects.

`Node.mkBlock` of the abstract specification cannot be run: the attestations of the block are those
of the pool that no block of the chain of the parent carried (`Store.proposalAttestations`), which
is stated on the set of the blocks of the store. `mkBlockExecutable` runs: it reads the attestations
each block carried in the metadata of the blocks. That the two agree is `mkBlockExecutable_spec`
(`MkBlock/ExecutableSpec.lean`). -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-- Whether an attestation is on the chain of the block with root `h` (`Store.OnChain`): that
block or one of its ancestors carried it. -/
def onChainValue {n : Nat} (v : AbsNodeValue n) (h : Nat) (a : FG.Att n) : Bool :=
  (v.sigma.blocks.zip v.metadata).any fun x => anc v.sigma.tree x.1.1 h && decide (a ∈ x.2.atts)

/-- The attestations of a proposal on the block with root `h` (`Store.proposalAttestations`): the
attestations of the concrete state that are valid against the chain state of that block and are not
on its chain, in the order of the concrete state. There are none to give when the value has no block
with that root. -/
def proposalAttsValue {n : Nat} (v : AbsNodeValue n) (h : Nat) : Option (List (FG.Att n)) :=
  (v.sigma.blocks.find? fun e => e.1 == h).map fun e =>
    v.sigma.atts.filter fun a => decide (e.2.2.validAtt a) && !onChainValue v h a

/-- **The block of a proposal on abstract values.** From the abstract value `v` of a concrete state
with all its parts, the proposer `self`, the time `t` and its slot `s`, the root `h` of the parent
and the digest `d` the caller computed: none when it rejects, else the value after the call and the
block, as a block argument holds one.

It rejects when `t` is not a time of the slot `s`, when `s` is before `m`, when `t` or `4Δ·(s + k +
2)` reaches the upper bound on times, when the value has no block with the root `h`, and when the
attestations of the proposal are more than one block can carry. Else the value is that of
`advanceSlot`: the current slot is moved to `s`, and nothing else changes. The block has the root
`d`, the parent `h`, the slot `s`, the proposer `self` and the attestations of
`proposalAttsValue`. -/
def mkBlockExecutable (sp : AC.ACParams) (v : AbsNodeValue sp.n) (self : Fin sp.n) (t s h d : Nat) :
    Option (AbsNodeValue sp.n × BlockArg sp.n) :=
  if 4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1) ∧ v.m ≤ s ∧
      t < timeLimit ∧ 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2) < (timeLimit : Int) then
    (proposalAttsValue v h).bind fun l =>
      if l.length ≤ blockAttCapacity then
        some (advanceSlot v s, ⟨d, some h, s, self, l⟩)
      else none
  else none

end GoldilocksAsm
