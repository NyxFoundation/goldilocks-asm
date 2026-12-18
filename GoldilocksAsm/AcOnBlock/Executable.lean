module

public import GoldilocksAsm.Common.Ac.Vote

/-! # `ac_on_block` on abstract values

The function `acOnBlockExecutable`: from the abstract value of a concrete state with all its parts,
the validator `self`, its vote permission `mv` of the slot, the time `t` of the call, its slot `s`
and the root `r` of the block, it computes the value after `ac_on_block` and the vote `ac_on_block`
emits, if it emits one, or rejects.

`AC.acOnBlock` of the abstract specification cannot be run: after the stamp of the block it runs the
optimistic confirmation and the voting transition, stated on sets of votes, of locks and of blocks.
`acOnBlockExecutable` runs: it computes the same on the lists of the concrete state
(`Common/Ac/Vote.lean`). That the two agree is `acOnBlockExecutable_spec`
(`AcOnBlock/ExecutableSpec.lean`). -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-- The value with the block with root `r`, if the value has it, stamped as received at the time
`t` (`AC.blockReceipt`). -/
def blockReceiptValue {n : Nat} (v : AbsNodeValue n) (r t : Nat) : AbsNodeValue n :=
  { v with
    metadata := List.zipWith (fun e f =>
      if e.1 = r then { f with stamp := AC.ETime.of ((t : Int) : Time) } else f)
      v.sigma.blocks v.metadata }

/-- The value after `ac_on_block` and the vote it emits, before the test of the capacities: the
current slot is moved to `s`, the block with root `r` is stamped, the optimistic confirmation runs,
and then the voting transition. -/
def acOnBlockStep (sp : AC.ACParams) (v : AbsNodeValue sp.n) (self : Fin sp.n) (mv : Bool)
    (t s r : Nat) : AbsNodeValue sp.n × Option (AC.Vote sp.n) :=
  tryVoteValue sp (optimisticValue sp (blockReceiptValue (advanceSlot v s) r t) t s) self mv t s

/-- **`ac_on_block` on abstract values.** From the abstract value `v` of a concrete state with all
its parts, the validator `self`, its vote permission `mv` of the slot, the time `t`, its slot `s`
and the root `r` of the block: none when it rejects, else the value after the call and the vote
`ac_on_block` emits, if it emits one.

It rejects when `t` is not a time of the slot `s`, when `s` is before `m`, when `t` or
`4Δ·(s + k + 2)` reaches the upper bound on times, and when, after the call, the locks are more
than the capacity of the locks or the votes of the slot `s` are more than the capacity of a pool.
Else the value is that of `acOnBlockStep`, with each lock listed once. -/
def acOnBlockExecutable (sp : AC.ACParams) (v : AbsNodeValue sp.n) (self : Fin sp.n) (mv : Bool)
    (t s r : Nat) : Option (AbsNodeValue sp.n × Option (AC.Vote sp.n)) :=
  if 4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1) ∧ v.m ≤ s ∧
      t < timeLimit ∧ 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2) < (timeLimit : Int) then
    let w := acOnBlockStep sp v self mv t s r
    if w.1.locks.dedup.length ≤ lockCapacity ∧ w.1.pool.length ≤ voteCapacity then
      some ({ w.1 with locks := w.1.locks.dedup }, w.2)
    else none
  else none

end GoldilocksAsm
