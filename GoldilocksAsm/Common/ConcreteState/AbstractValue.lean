module

public import GoldilocksAsm.Common.ConcreteState.Abstraction

/-! # The abstract value of a concrete state

`Common/ConcreteState/Basic.lean` and `Common/ConcreteState/Abstraction.lean` read the quadwords of
a concrete state as values of the abstract specification, one part at a time. This file puts the
parts together as one value (`AbsValue`, `absValue`): what a concrete state says, with the quadwords
gone. The check on real hardware compares concrete states through this value. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus.Goldilocks

/-! ## The abstract value of a concrete state -/

/-- The abstract value of a concrete state: the list of its attestations, the list of its blocks
(for each its `root`, its `parent` and its chain state, the oldest first), the roots of `F` and `J`,
`hj` and `hmax`. -/
structure AbsValue (n : Nat) where
  /-- The attestations, in the order of the items. -/
  atts : List (FG.Att n)
  /-- The blocks, the oldest first: `root`, `parent` and chain state. -/
  blocks : List (Nat × Option Nat × FG.ChainState n)
  /-- The root of `F`. -/
  F : Nat
  /-- The root of `J`. -/
  J : Nat
  /-- `hj`: the height of `J`. -/
  hj : Nat
  /-- `hmax`: the greatest height of the chain states of the blocks. -/
  hmax : Nat

/-- The abstraction function of a concrete state. -/
def absValue (n : Nat) (B : List UInt8) : AbsValue n where
  atts := atts n B
  blocks := (List.range (blockCount B)).map fun i =>
    (blockRoot B i, blockParent B i, blockChain n B i)
  F := rootF B
  J := rootJ B
  hj := heightJ B
  hmax := heightMax B

/-- The tree of an abstract value: the `root` and the `parent` of each block, the newest first. -/
def AbsValue.tree {n : Nat} (v : AbsValue n) : List (Nat × Option Nat) :=
  (v.blocks.map fun e => (e.1, e.2.1)).reverse

end GoldilocksAsm
