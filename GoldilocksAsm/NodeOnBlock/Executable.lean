module

public import GoldilocksAsm.OnBlock.Executable
public import GoldilocksAsm.AcOnBlock.Executable

/-! # The node handler of a block on abstract values

The function `nodeOnBlockExecutable`: from the abstract value of a concrete state with all its
parts, the validator `self`, its vote permission `mv` of the slot, the time `t` of the call, its
slot `s`, the abstract value of a block argument and the abstract value of an AC payload argument,
it computes the value after the node handler of a block and the vote the handler emits, if it emits
one, or rejects.

`Node.onBlock` of the abstract specification drops a block of a later slot, else calls `fg_on_block`
and, when the FG accepts, `ac_on_block` with the frame of the store after the acceptance. So the
function is `onBlockExecutable` (`OnBlock/Executable.lean`), the metadata of the new block, and
`acOnBlockExecutable` (`AcOnBlock/Executable.lean`). Where `Node.onBlock` keeps the node state (a
block of a later slot, a block the FG refuses), the function rejects, and a procedure that rejects
leaves its concrete state as it was. That the two agree is `nodeOnBlockExecutable_spec`
(`NodeOnBlock/ExecutableSpec.lean`). -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-- The value with the part of `Σ` after a block was added, and the metadata `f` of that block after
that of the blocks before. -/
def blockAdded {n : Nat} (v : AbsNodeValue n) (σ : AbsValue n) (f : BlockMetadata n) :
    AbsNodeValue n :=
  { v with sigma := σ, metadata := v.metadata ++ [f] }

/-- **The node handler of a block on abstract values.** From the abstract value `v` of a concrete
state with all its parts, the validator `self`, its vote permission `mv` of the slot, the time `t`,
its slot `s`, the abstract value of a block argument and the abstract value of an AC payload
argument (the declared head votes, each with whether it is also in the support; none for an argument
that does not have an abstract value): none when it rejects, else the value after the call and the
vote the handler emits, if it emits one.

It rejects when one of the two arguments does not have an abstract value; when the block is of a
slot after `s`; when the declared head votes are more than `declCapacity`, or one of them is not of
the slot before that of the block; when the block handler of the FG rejects (`onBlockExecutable`);
and when `ac_on_block` rejects (`acOnBlockExecutable`). Else the block handler of the FG adds the
block, the metadata of the block is added (its `slot`, the attestations it carries, its declared
head votes), and `ac_on_block` runs at the root of the block: it stamps the block as received at
`t`. -/
def nodeOnBlockExecutable (sp : AC.ACParams) (v : AbsNodeValue sp.n) (self : Fin sp.n) (mv : Bool)
    (t s : Nat) : Option (BlockArg sp.n) → Option (List (AC.Vote sp.n × Bool)) →
    Option (AbsNodeValue sp.n × Option (AC.Vote sp.n))
  | some a, some d =>
    if a.slot ≤ s ∧ d.length ≤ declCapacity ∧ ∀ x ∈ d, x.1.slot + 1 = a.slot then
      match onBlockExecutable sp.toParams v.sigma (some a) with
      | none => none
      | some σ => acOnBlockExecutable sp (blockAdded v σ ⟨a.slot, a.atts, d, ⊥⟩) self mv t s a.root
    else none
  | _, _ => none

end GoldilocksAsm
