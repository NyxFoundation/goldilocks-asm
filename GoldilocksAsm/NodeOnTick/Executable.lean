module

public import GoldilocksAsm.AcOnTick.Executable
public import GoldilocksAsm.AcProposal.Executable
public import GoldilocksAsm.AcToFG.Executable
public import GoldilocksAsm.MkBlock.Executable
public import GoldilocksAsm.NodeOnBlock.Executable
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Client

/-! # The node handler of a tick on abstract values

The function `nodeOnTickExecutable`: from the abstract value of a concrete state with all its parts,
the validator `self`, the proposer `pr` of the slot, the vote permission `mv` of the slot, whether
the FG update is due (`fd`), the time `t` of the call, its slot `s` and the digest `d` the caller
computed for the block of a proposal, it computes the value after the node handler of a tick, the
votes the handler emits, the block it proposes with its AC payload, if it proposes one, the root of
the block `ac_to_fg` returns, if it returns one, and the attestation it signs, if it signs one, or
rejects.

`Node.onTick` of the abstract specification runs the steps of a tick in order: `ac_on_tick`; at
the start of a slot after 0, for the proposer of the slot, `ac_proposal` and, when it returns a
parent and a payload, the block of the proposal and the node handler of a block for it; and, when
the FG update is due, `ac_to_fg` and, when it returns a block, the attestation duty of the FG for
that block. So the function is `acOnTickExecutable`, then `acProposalExecutable`,
`mkBlockExecutable` and `nodeOnBlockExecutable` (`tickProposalValue`), then `acToFGExecutable` and
`attestValue` (`tickFgValue`).

The attestation duty of the FG (`Store.attest`) reads the record through `FG.Record.createAtt`,
which runs. This file reads the heights of the record of a concrete state as a record
(`recordOfItems`), writes an attestation into those heights as `FG.Record.recordAtt` writes it into
a record (`recordAttValue`), and puts the two together with the test of the capacities
(`attestValue`). That the function agrees with `Node.onTick` is `nodeOnTickExecutable_spec`
(`NodeOnTick/ExecutableSpec.lean`). -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-! ## The attestation duty of the FG -/

/-- The record the heights `l` of a concrete state stand for: at a height the concrete state holds,
its `target`, its `lock` and the roots of its timeouts; at the others nothing. -/
def recordOfItems (l : List RecordItem) : FG.Record where
  target j := (l.find? fun it => decide (it.height = j)).bind fun it => it.target
  timeout j := ((l.find? fun it => decide (it.height = j)).map fun it =>
    it.timeouts.toFinset).getD ∅
  lock j := (l.find? fun it => decide (it.height = j)).bind fun it => it.lock

/-- The heights `l` with `f` applied to the item of the height `j`: to a new item with nothing at
the height, after the others, when `l` has no item of the height. -/
def recordUpdate (l : List RecordItem) (j : Nat) (f : RecordItem → RecordItem) :
    List RecordItem :=
  if l.any (fun it => decide (it.height = j)) = true then
    l.map fun it => if it.height = j then f it else it
  else l ++ [f ⟨j, none, none, []⟩]

/-- The heights `l` with the attestation `a` recorded (`FG.Record.recordAtt`): at its height, its
root is one more root of a timeout when it is a timeout, and else the `target` when the height
has none; and at the height of its finality pair, if it has one, the root of the pair is the
`lock`. -/
def recordAttValue {n : Nat} (l : List RecordItem) (a : FG.Att n) : List RecordItem :=
  let l1 := recordUpdate l a.h fun it =>
    if a.timeout = true then { it with timeouts := it.timeouts ++ [a.T] }
    else if it.target = none then { it with target := some a.T } else it
  match a.fin with
  | some p => recordUpdate l1 p.1 fun it => { it with lock := some p.2 }
  | none => l1

/-- **The attestation duty of the FG on abstract values** (`Store.attest`) for the validator `self`
and the source with the root `src`: none when it rejects, else the value after the call and the
attestation signed, if one is signed.

It rejects when the value has no block with the root `src`, or no block whose root is `Th` of the
chain state of that block (the entry). Else the attestation is that of `FG.Record.createAtt` for
the record the heights of the value stand for and the chain state of the entry. When there is
none, the value stays. When there is one, it is recorded in the heights, and the call is rejected
when the heights are then more than `recordCapacity`, or the attestation is a timeout and its
height then has more roots of timeouts than `timeoutCapacity`. -/
def attestValue {n : Nat} (v : AbsNodeValue n) (self : Fin n) (src : Nat) :
    Option (AbsNodeValue n × Option (FG.Att n)) :=
  match v.sigma.blocks.find? fun e => e.1 == src with
  | none => none
  | some e =>
    match v.sigma.blocks.find? fun e' => e'.1 == e.2.2.Th with
    | none => none
    | some en =>
      match (recordOfItems v.record).createAtt self en.2.2 with
      | none => some (v, none)
      | some (a, _) =>
        if (recordAttValue v.record a).length ≤ recordCapacity ∧
            (a.timeout = true → ∀ it ∈ recordAttValue v.record a, it.height = a.h →
              it.timeouts.length ≤ timeoutCapacity) then
          some ({ v with record := recordAttValue v.record a }, some a)
        else none

/-! ## The steps of a tick -/

/-- The declared head votes of an AC payload, each with whether it is also in the support, as an
AC payload argument holds them. -/
def declaredOf {n : Nat} (p : AC.Payload n) : List (AC.Vote n × Bool) :=
  p.1.map fun x => (x, decide (x ∈ p.2))

/-- **The proposal step of a tick on abstract values**, for the proposer `self` with the vote
permission `mv` of the slot, at the time `t` of the slot `s`, with the digest `d` of the block: none
when it rejects, else the value after the step, the vote it emits, if it emits one, and the block
proposed with its AC payload, if one is proposed.

`ac_proposal` runs. When it returns no parent, that is all. Else the block of the proposal is made
on the parent (`mkBlockExecutable`), and the node handler of a block runs for it, with the payload
of the proposal as its AC payload (`nodeOnBlockExecutable`). The step rejects when one of the three
rejects. -/
def tickProposalValue (sp : AC.ACParams) (v : AbsNodeValue sp.n) (self : Fin sp.n) (mv : Bool)
    (t s d : Nat) :
    Option (AbsNodeValue sp.n × Option (AC.Vote sp.n) ×
      Option (BlockArg sp.n × AC.Payload sp.n)) :=
  match acProposalExecutable sp v t s with
  | none => none
  | some (v1, none) => some (v1, none, none)
  | some (v1, some (h, p)) =>
    match mkBlockExecutable sp v1 self t s h d with
    | none => none
    | some (v2, a) =>
      match nodeOnBlockExecutable sp v2 self mv t s (some a) (some (declaredOf p)) with
      | none => none
      | some (v3, x) => some (v3, x, some (a, p))

/-- **The FG update of a tick on abstract values**, for the validator `self` at the time `t` of the
slot `s`: none when it rejects, else the value after the step, the root of the block `ac_to_fg`
returns, if it returns one, and the attestation signed, if one is signed.

`ac_to_fg` runs. When it returns no block, that is all. Else the attestation duty of the FG runs
for the block as the source (`attestValue`). The step rejects when one of the two rejects. -/
def tickFgValue (sp : AC.ACParams) (v : AbsNodeValue sp.n) (self : Fin sp.n) (t s : Nat) :
    Option (AbsNodeValue sp.n × Option Nat × Option (FG.Att sp.n)) :=
  match acToFGExecutable sp v t s with
  | none => none
  | some (v1, none) => some (v1, none, none)
  | some (v1, some r) =>
    match attestValue v1 self r with
    | none => none
    | some (v2, a) => some (v2, some r, a)

/-! ## The tick -/

/-- **The node handler of a tick on abstract values.** From the abstract value `v` of a concrete
state with all its parts, the validator `self`, the proposer `pr` of the slot, the vote permission
`mv` of the slot, whether the FG update is due (`fd`), the time `t`, its slot `s` and the digest `d`
of the block of a proposal: none when it rejects, else the value after the call, the votes the
handler emits, in order, the block it proposes with its AC payload, if it proposes one, the root of
the block `ac_to_fg` returns, if it returns one, and the attestation it signs, if it signs one.

`ac_on_tick` runs (`acOnTickExecutable`). Then, at the start of a slot after 0 whose proposer is
`self`, the proposal step (`tickProposalValue`). Then, when the FG update is due, the FG update
(`tickFgValue`). It rejects when one of the three rejects. -/
def nodeOnTickExecutable (sp : AC.ACParams) (v : AbsNodeValue sp.n) (self pr : Fin sp.n)
    (mv fd : Bool) (t s d : Nat) :
    Option (AbsNodeValue sp.n × List (AC.Vote sp.n) ×
      Option (BlockArg sp.n × AC.Payload sp.n) × Option Nat × Option (FG.Att sp.n)) :=
  match acOnTickExecutable sp v self mv t s with
  | none => none
  | some (v1, x1) =>
    match (if 0 < s ∧ (t : Int) = 4 * sp.Δ * (s : Int) ∧ pr = self then
        tickProposalValue sp v1 self mv t s d else some (v1, none, none)) with
    | none => none
    | some (v2, x2, b) =>
      match (if fd = true then tickFgValue sp v2 self t s else some (v2, none, none)) with
      | none => none
      | some (v3, c, a) => some (v3, x1.toList ++ x2.toList, b, c, a)

end GoldilocksAsm
