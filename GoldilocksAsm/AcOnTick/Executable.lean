module

public import GoldilocksAsm.Common.Ac.Vote

/-! # `ac_on_tick` on abstract values

The function `acOnTickExecutable`: from the abstract value of a concrete state with all its parts,
the validator `self`, its vote permission `mv` of the slot, the time `t` of the call and its slot
`s`, it computes the value after `ac_on_tick` and the vote `ac_on_tick` emits, if it emits one, or
rejects.

`AC.acOnTick` of the abstract specification cannot be run: at `4Δ·s + Δ` it runs the voting
transition, and at `4Δ·s + 2Δ`, in a slot after 0, the confirmation update of the slot `s − 1`, both
stated on sets of votes, of locks and of blocks. `acOnTickExecutable` runs: the voting transition is
`tryVoteValue` (`Common/Ac/Vote.lean`), and this file gives the confirmation update a form on the
lists of the concrete state (`updateConfirmationValue`). That the two agree is
`acOnTickExecutable_spec` (`AcOnTick/ExecutableSpec.lean`).

The update of the slot `u` reads `saved` of the slots `u − k + 1` … `u − 1` and writes that of the
slot `u`. A concrete state whose current slot is `u + 1` holds `saved` of the slots `u + 1 −
lockWindowLimit` … `u`, so the update finds all it reads when `k` is at most `lockWindowLimit`. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-! ## The confirmation update -/

/-- The view the confirmation update of the slot `u` counts with (`AC.confirmationScore`), from a
value whose current slot is `u + 1`: all the votes of the pool of the slot `u`, with those resolved
before `4Δ·u + 2Δ` as support. -/
def confirmationViewValue (sp : AC.ACParams) (v : AbsNodeValue sp.n) (u : Nat) :
    List (AC.Vote sp.n) × List (AC.Vote sp.n) :=
  (v.poolBefore.map Prod.fst, (v.poolBefore.map Prod.fst).filter fun x =>
    decide (resolutionValue v v.poolBefore x < AC.ETime.of (4 * sp.Δ * (u : Int) + 2 * sp.Δ)))

/-- The confirmation score (`AC.confirmationScore`) of the block with root `r` at the slot `u`:
the number of its supporters in the view of the update. -/
def confirmationScoreValue (sp : AC.ACParams) (v : AbsNodeValue sp.n) (u r : Nat) : Nat :=
  (supportersValue v (confirmationViewValue sp v u) (u : Int) r).dedup.length

/-- The root of the result of the confirmation update of the slot `u` (`AC.getConfirmation`), if
there is one: the deepest block of the tree of the frame whose confirmation score is a strict
majority of the voters of the slot. -/
def confirmationValue (sp : AC.ACParams) (v : AbsNodeValue sp.n) (u : Nat) : Option Nat :=
  deepestValue v.sigma ((v.sigma.tree.map Prod.fst).filter fun r =>
    inFrame v.sigma r &&
      decide (((confirmationViewValue sp v u).1.map fun x => x.val).dedup.length <
        2 * confirmationScoreValue sp v u r))

/-- The expiry of a new fast lock of the slot `u` written at the slot `s` (`AC.fastExpiry`): the
latest expiry of the fast locks of the slots before `u` that are live at the slot `s`, plus `c`,
or `u + c` when there is none, and at most `u + k`. -/
def fastExpiryAtValue (sp : AC.ACParams) (v : AbsValue sp.n) (locks : List AC.Lock) (s u : Nat) :
    Nat :=
  let es := ((liveLocksValue v locks s).filter fun l => l.fast && decide (l.slot < u)).map
    fun l => l.expiry
  min (u + sp.k) (if es = [] then u + sp.c else es.foldr max 0 + sp.c)

/-- The slow test of the confirmation update of the slot `m − 1` for the block with root `r`: the
saved result of each of the slots `m − k` … `m − 2` is a block of the tree of the frame that
extends the block. The slot of the place `i` of `saved` is `m − lockWindowLimit + i`. -/
def slowValue (sp : AC.ACParams) (v : AbsNodeValue sp.n) (r : Nat) : Bool :=
  (List.range lockWindowLimit).all fun i =>
    decide (i + sp.k < lockWindowLimit) || decide (lockWindowLimit ≤ i + 1) ||
      (match v.saved[i]?.join with
        | some x => inFrame v.sigma x && anc v.sigma.tree r x
        | none => false)

/-- The value after the confirmation update of the slot `u` (`AC.updateConfirmation`), from a value
whose current slot is `u + 1`. The result of `confirmationValue` is saved for the slot `u`, also
when there is none. When there is one: the record `latest_confirmed` moves to it unless the highest
live lock vetoes it; and over the blocks of its chain other than genesis that the highest live lock
does not veto, a fast lock of the slot `u` is written on the deepest one with half of the committee
or more as its confirmation score, and a slow lock on the deepest one that passes the slow test,
each when there is one. The locks after it are the live locks. -/
def updateConfirmationValue (sp : AC.ACParams) (v : AbsNodeValue sp.n) (u : Nat) :
    AbsNodeValue sp.n :=
  let v1 : AbsNodeValue sp.n :=
    { v with
      saved := (List.range lockWindowLimit).map fun i =>
        if i + 1 = lockWindowLimit then confirmationValue sp v u else v.saved[i]?.join }
  match confirmationValue sp v u with
  | none => v1
  | some c =>
    let v2 := if conflictsValue v.sigma v.locks (u + 1) c = true then v1 else updateLatestValue v1 c
    let path := (v.sigma.tree.map Prod.fst).filter fun r =>
      inFrame v.sigma r && decide (r ≠ sp.genesisRoot) && anc v.sigma.tree r c &&
        !conflictsValue v.sigma v.locks (u + 1) r
    let d := deepestValue v.sigma (path.filter fun r =>
      decide (sp.committeeSize ≤ 2 * confirmationScoreValue sp v u r))
    let x := deepestValue v.sigma (path.filter (slowValue sp v))
    let new : List AC.Lock :=
      (d.map fun b => ⟨b, u, true, fastExpiryAtValue sp v.sigma v.locks (u + 1) u⟩).toList ++
        (x.map fun b => ⟨b, u, false, u + sp.k⟩).toList
    { v2 with locks := liveLocksValue v.sigma (v.locks ++ new) (u + 1) }

/-! ## The tick -/

/-- The value after `ac_on_tick` and the vote it emits, before the test of the capacities: the
current slot is moved to `s`; nothing more happens when the node has not joined; else the voting
transition runs at `4Δ·s + Δ`, and the confirmation update of the slot `s − 1` at `4Δ·s + 2Δ` in a
slot after 0. -/
def acOnTickStep (sp : AC.ACParams) (v : AbsNodeValue sp.n) (self : Fin sp.n) (mv : Bool)
    (t s : Nat) : AbsNodeValue sp.n × Option (AC.Vote sp.n) :=
  if joinedValue sp (advanceSlot v s) s = false then (advanceSlot v s, none)
  else
    let r := if (t : Int) = 4 * sp.Δ * (s : Int) + sp.Δ then
      tryVoteValue sp (advanceSlot v s) self mv t s else (advanceSlot v s, none)
    (if (t : Int) = 4 * sp.Δ * (s : Int) + 2 * sp.Δ ∧ 0 < s then
      updateConfirmationValue sp r.1 (s - 1) else r.1, r.2)

/-- **`ac_on_tick` on abstract values.** From the abstract value `v` of a concrete state with all
its parts, the validator `self`, its vote permission `mv` of the slot, the time `t` and its slot
`s`: none when it rejects, else the value after the call and the vote `ac_on_tick` emits, if it
emits one.

It rejects when `t` is not a time of the slot `s`, when `s` is before `m`, when `t` or
`4Δ·(s + k + 2)` reaches the upper bound on times, and when, after the call, the locks are more
than the capacity of the locks or the votes of the slot `s` are more than the capacity of a pool.
Else the value is that of `acOnTickStep`, with each lock listed once. -/
def acOnTickExecutable (sp : AC.ACParams) (v : AbsNodeValue sp.n) (self : Fin sp.n) (mv : Bool)
    (t s : Nat) : Option (AbsNodeValue sp.n × Option (AC.Vote sp.n)) :=
  if 4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1) ∧ v.m ≤ s ∧
      t < timeLimit ∧ 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2) < (timeLimit : Int) then
    let w := acOnTickStep sp v self mv t s
    if w.1.locks.dedup.length ≤ lockCapacity ∧ w.1.pool.length ≤ voteCapacity then
      some ({ w.1 with locks := w.1.locks.dedup }, w.2)
    else none
  else none

end GoldilocksAsm
