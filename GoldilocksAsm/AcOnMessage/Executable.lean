module

public import GoldilocksAsm.Common.Ac.Vote

/-! # `ac_on_message` on abstract values

The function `acOnMessageExecutable`: from the abstract value of a concrete state with all its
parts, the validator `self`, its vote permission `mv` of the slot, the time `t` of the call, its
slot `s` and the vote `x` of the message, it computes the value after `ac_on_message` and the vote
`ac_on_message` emits, if it emits one, or rejects.

`AC.acOnMessage` of the abstract specification cannot be run: after the admission of the vote it
runs the optimistic confirmation and the voting transition, stated on sets of votes, of locks and of
blocks. `acOnMessageExecutable` runs: it computes the same on the lists of the concrete state
(`Common/Ac/Vote.lean`). That the two agree is `acOnMessageExecutable_spec`
(`AcOnMessage/ExecutableSpec.lean`). -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-- The value after the admission (`AC.admitVote`) of the vote `x` at the time `t`: a vote of the
slot `m` or `m − 1` enters the pool of its slot with the time `t`, unless the pool holds it or
holds two votes of its validator; a vote of another slot changes nothing. -/
def admitValue {n : Nat} (v : AbsNodeValue n) (x : AC.Vote n) (t : Nat) : AbsNodeValue n :=
  if x.slot = v.m then admitOwnValue v x t
  else if x.slot + 1 = v.m then
    if x ∈ v.poolBefore.map Prod.fst ∨
        2 ≤ ((v.poolBefore.map Prod.fst).filter fun y => decide (y.val = x.val)).dedup.length then v
    else { v with poolBefore := v.poolBefore ++ [(x, (t : Int))] }
  else v

/-- The value after `ac_on_message` and the vote it emits, before the test of the capacities: the
current slot is moved to `s`, the vote `x` is admitted, the optimistic confirmation runs, and then
the voting transition. -/
def acOnMessageStep (sp : AC.ACParams) (v : AbsNodeValue sp.n) (self : Fin sp.n) (mv : Bool)
    (t s : Nat) (x : AC.Vote sp.n) : AbsNodeValue sp.n × Option (AC.Vote sp.n) :=
  tryVoteValue sp (optimisticValue sp (admitValue (advanceSlot v s) x t) t s) self mv t s

/-- **`ac_on_message` on abstract values.** From the abstract value `v` of a concrete state with all
its parts, the validator `self`, its vote permission `mv` of the slot, the time `t`, its slot `s`
and the vote `x` of the message: none when it rejects, else the value after the call and the vote
`ac_on_message` emits, if it emits one.

It rejects when `t` is not a time of the slot `s`, when `s` is before `m`, when `t` or
`4Δ·(s + k + 2)` reaches the upper bound on times, and when, after the call, the locks are more
than the capacity of the locks, or the votes of the slot `s` or, in a slot after 0, those of the
slot `s − 1` are more than the capacity of a pool. Else the value is that of `acOnMessageStep`,
with each lock listed once. -/
def acOnMessageExecutable (sp : AC.ACParams) (v : AbsNodeValue sp.n) (self : Fin sp.n) (mv : Bool)
    (t s : Nat) (x : AC.Vote sp.n) : Option (AbsNodeValue sp.n × Option (AC.Vote sp.n)) :=
  if 4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1) ∧ v.m ≤ s ∧
      t < timeLimit ∧ 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2) < (timeLimit : Int) then
    let w := acOnMessageStep sp v self mv t s x
    if w.1.locks.dedup.length ≤ lockCapacity ∧ w.1.pool.length ≤ voteCapacity ∧
        (s = 0 ∨ w.1.poolBefore.length ≤ voteCapacity) then
      some ({ w.1 with locks := w.1.locks.dedup }, w.2)
    else none
  else none

end GoldilocksAsm
