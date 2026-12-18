module

public import GoldilocksAsm.Refinement.Execution
public import GoldilocksAsm.NodeOnAttestation.Correctness
public import GoldilocksAsm.NodeOnBlock.Correctness
public import GoldilocksAsm.NodeOnMessage.Correctness
public import GoldilocksAsm.NodeRestart.Correctness
public import GoldilocksAsm.NodeOnTick.Correctness
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Node.Reachable
import Kraken.X64.Sep

/-! # The refinement: the whole node

The abstract specification moves a configuration of a node — its state `(Σ, 𝒜, Λ)`, its clock and
its phase — by one event (`Node.Step`): an attestation, a block or an AC message received, a
restart, or a tick. The handler of the event runs the calls of the FG and of the AC inside it, as
the procedures of the five node handlers call the other procedures. The concrete side moves a
concrete state by a call of one of the five procedures. This file defines that move as a relation
(`NodeTransition`), from the execution `step1` of kraken's semantics alone, and proves the forward
simulation (`nodeTransition_refines`) and, for the finite sequences of such moves from the initial
concrete state, the trace inclusion (`nodeRun_refines`).

The abstraction relation is the one with the node state (`AbsNode`), on the state of the
configuration (`AbsConfig`); the clock and the phase have no counterpart in a concrete state. They
move only with a step, so a rejected call, which relates the concrete state to the configuration as
it was, leaves them as they were.

A step asks more than a call can check: that the time does not go back, that the event is allowed
in the phase (`EventOK`), that what is received passes the wire checks (`WireOK`), and that the
values the caller passes — the validator, its vote permission, the proposer of the slot, the digest
— are those of the abstract specification. The forward simulation takes these as what the caller
keeps (`NodeLawful`).

The forward simulation follows from the specifications of the five procedures
(`nodeOnAttestation_spec`, `nodeOnBlock_spec`, `nodeOnMessage_spec`, `nodeRestart_spec`,
`nodeOnTick_spec`), and the trace inclusion from the forward simulation, by induction on the
sequence: an accepted call is one step, a rejected call is none. Its last configuration is reachable
in the abstract specification (`Node.Reachable`). -/

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks
open Kraken (WellFormedLayout Layout Labels)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

local notation "attestationProg " sp:max =>
  nodeOnAttestationProg (Params.n (AC.ACParams.toParams sp))

local notation "blockProg " sp:max =>
  nodeOnBlockProg (Int.toNat (Params.Δ (AC.ACParams.toParams sp))) (AC.ACParams.k sp)
    (AC.ACParams.c sp) (Params.n (AC.ACParams.toParams sp))
    (Params.δt (AC.ACParams.toParams sp)) (AC.ACParams.committeeSize sp)
    (AC.ACParams.optimistic sp)

local notation "messageProg " sp:max =>
  nodeOnMessageProg (Int.toNat (Params.Δ (AC.ACParams.toParams sp))) (AC.ACParams.k sp)
    (AC.ACParams.c sp) (Params.n (AC.ACParams.toParams sp)) (AC.ACParams.committeeSize sp)
    (AC.ACParams.optimistic sp)

local notation "restartProg " sp:max =>
  nodeRestartProg (Int.toNat (Params.Δ (AC.ACParams.toParams sp))) (AC.ACParams.k sp)
    (Params.genesisRoot (AC.ACParams.toParams sp))

local notation "tickProg " sp:max =>
  nodeOnTickProg (Int.toNat (Params.Δ (AC.ACParams.toParams sp))) (AC.ACParams.k sp)
    (AC.ACParams.c sp) (Params.n (AC.ACParams.toParams sp))
    (Params.δt (AC.ACParams.toParams sp)) (Params.genesisRoot (AC.ACParams.toParams sp))
    (AC.ACParams.committeeSize sp) (AC.ACParams.optimistic sp) (AC.ACParams.deepDepth sp)

/-! ## The concrete transition relation -/

/-- A call of the procedure of the node handler of an attestation.
`NodeOnAttestationCall sp B w B' r`: a call of the procedure on a concrete state with contents `B`,
with the six quadwords `w` as the argument, can return with the concrete state holding `B'` and the
value `r` in `rax`.

That is: there is a machine state `d` at the label `nodeOnAttestation` that satisfies the System V
AMD64 convention for a call (`SysV.Call`, with the return address `ra` on top of the stack), holds
`B` at the pointer `p` and passes `p` and `w`; the return address is outside the code of the
procedure, as the caller's code is; and some number of steps of kraken's semantics leads from `d`
to a state at `ra` in which the memory at `p` reads as `B'` and `rax` is `r`. -/
@[expose] public def NodeOnAttestationCall (sp : AC.ACParams) [Layout (attestationProg sp)]
    (B : ConcreteState) (w : Item) (B' : ConcreteState) (r : BitVec 64) : Prop :=
  ∃ (p : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) (d d' : MachineData) (k : Nat),
    ¬ Kraken.Program.ContainsAddr (attestationProg sp) ra ∧
    SysV.Call 0 (StackArg w.f2 d.regs.rsp.toBitVec ⋆ (Eq (B.bytes.At p) ⋆ R)) ra d ∧
    Args p w d ∧
    Reaches (attestationProg sp).toExecutable k
      ⟨d, @Labels.label! (attestationProg sp).toExecutable.labels "nodeOnAttestation"⟩ ⟨d', ra⟩ ∧
    d'.dmem.loadBytes p stateBytes = some B'.bytes ∧ d'.regs.rax.toBitVec = r

/-- A call of the procedure of the node handler of a block, with the time `t`, its slot `s`, the
validator `v`, its vote permission `pm`, a block argument with contents `A` and an AC payload
argument with contents `D`. It reads as `NodeOnAttestationCall`, at the label `nodeOnBlock`: the
state `d` has the stack the procedure uses below the return address, holds `A` and `D`, of the
sizes of the two arguments, at the pointers `a` and `q`, apart from the concrete state and from each
other, and passes `a` in a register and `q` in the quadword above the return address; `h` is what
`rdx` holds when the call returns. -/
@[expose] public def NodeOnBlockCall (sp : AC.ACParams) [Layout (blockProg sp)]
    (B : ConcreteState) (t s v pm : BitVec 64) (A D : List UInt8) (B' : ConcreteState)
    (r h : BitVec 64) : Prop :=
  ∃ (p a q : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) (d d' : MachineData) (k : Nat),
    ¬ Kraken.Program.ContainsAddr (blockProg sp) ra ∧
    SysV.Call 407296 (Eq (B.bytes.At p) ⋆ (Eq (A.At a) ⋆ (Eq (D.At q) ⋆
      (StackArg q d.regs.rsp.toBitVec ⋆ R)))) ra d ∧
    NodeOnBlockArgs p t s v pm a d ∧ A.length = argBytes ∧ D.length = 8 * payloadQwords ∧
    Reaches (blockProg sp).toExecutable k
      ⟨d, @Labels.label! (blockProg sp).toExecutable.labels "nodeOnBlock"⟩ ⟨d', ra⟩ ∧
    d'.dmem.loadBytes p stateBytes = some B'.bytes ∧ d'.regs.rax.toBitVec = r ∧
    d'.regs.rdx.toBitVec = h

/-- A call of the procedure of the node handler of an AC message, with the time `t`, its slot `s`,
the validator `v`, its vote permission `pm` and the `val` `y`, the `slot` `ψ` and the `head` `η` of
the vote. It reads as `NodeOnBlockCall`, at the label `nodeOnMessage`: the state `d` holds `ψ` and
`η` in the two quadwords above the return address. -/
@[expose] public def NodeOnMessageCall (sp : AC.ACParams) [Layout (messageProg sp)]
    (B : ConcreteState) (t s v pm y ψ η : BitVec 64) (B' : ConcreteState) (r h : BitVec 64) :
    Prop :=
  ∃ (p : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) (d d' : MachineData) (k : Nat),
    ¬ Kraken.Program.ContainsAddr (messageProg sp) ra ∧
    SysV.Call 12144 (Eq (B.bytes.At p) ⋆ (StackArg ψ d.regs.rsp.toBitVec ⋆
      (StackArg η (d.regs.rsp.toBitVec + 8#64) ⋆ R))) ra d ∧
    AcOnMessageArgs p t s v pm y d ∧
    Reaches (messageProg sp).toExecutable k
      ⟨d, @Labels.label! (messageProg sp).toExecutable.labels "nodeOnMessage"⟩ ⟨d', ra⟩ ∧
    d'.dmem.loadBytes p stateBytes = some B'.bytes ∧ d'.regs.rax.toBitVec = r ∧
    d'.regs.rdx.toBitVec = h

/-- A call of the procedure of the node handler of a restart, with the time `t` and its slot `s`. It
reads as `NodeOnAttestationCall`, at the label `nodeRestart`. -/
@[expose] public def NodeRestartCall (sp : AC.ACParams) [Layout (restartProg sp)]
    (B : ConcreteState) (t s : BitVec 64) (B' : ConcreteState) (r : BitVec 64) : Prop :=
  ∃ (p : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) (d d' : MachineData) (k : Nat),
    ¬ Kraken.Program.ContainsAddr (restartProg sp) ra ∧
    SysV.Call 0 (Eq (B.bytes.At p) ⋆ R) ra d ∧ TimeArgs p t s d ∧
    Reaches (restartProg sp).toExecutable k
      ⟨d, @Labels.label! (restartProg sp).toExecutable.labels "nodeRestart"⟩ ⟨d', ra⟩ ∧
    d'.dmem.loadBytes p stateBytes = some B'.bytes ∧ d'.regs.rax.toBitVec = r

/-- A call of the procedure of the node handler of a tick, with the time `t`, its slot `s`, the
validator `v`, the proposer `π` of the slot, the vote permission `pm`, the quadword `fd` that says
whether the FG update is due, and the digest `dg`. It reads as `NodeOnBlockCall`, at the label
`nodeOnTick`: the state `d` also holds some contents `W` of the size of a tick output at the pointer
`o`, apart from the concrete state, and passes `fd`, `dg` and `o` in the three quadwords above the
return address; `W'` is what the memory at `o` reads as when the call returns. -/
@[expose] public def NodeOnTickCall (sp : AC.ACParams) [Layout (tickProg sp)]
    (B : ConcreteState) (t s v π pm fd dg : BitVec 64) (B' : ConcreteState) (r : BitVec 64)
    (W' : List UInt8) : Prop :=
  ∃ (p o : BitVec 64) (W : List UInt8) (ra : Int64) (R : Mem 64 → Prop) (d d' : MachineData)
    (k : Nat),
    ¬ Kraken.Program.ContainsAddr (tickProg sp) ra ∧
    SysV.Call 804200 (Eq (B.bytes.At p) ⋆ (Eq (W.At o) ⋆
      (StackArg fd d.regs.rsp.toBitVec ⋆ (StackArg dg (d.regs.rsp.toBitVec + 8#64) ⋆
        (StackArg o (d.regs.rsp.toBitVec + 16#64) ⋆ R))))) ra d ∧
    NodeOnTickArgs p t s v π pm d ∧ W.length = 8 * tickQwords ∧
    Reaches (tickProg sp).toExecutable k
      ⟨d, @Labels.label! (tickProg sp).toExecutable.labels "nodeOnTick"⟩ ⟨d', ra⟩ ∧
    d'.dmem.loadBytes p stateBytes = some B'.bytes ∧ d'.regs.rax.toBitVec = r ∧
    d'.dmem.loadBytes o (8 * tickQwords) = some W'

/-- The Goldilocks AC of the abstract specification, as the AC of the node. -/
public noncomputable abbrev nodeAC (sp : AC.ACParams) : NodeAC sp.toParams :=
  AC.goldilocksAC sp (List (FG.Att sp.n))

/-- **The abstraction relation of the whole node**, between a concrete state and a configuration of
the node: the concrete state is in the abstraction relation with the node state of the
configuration (`AbsNode`). The clock and the phase of the configuration are not constrained. -/
@[expose] public def AbsConfig (sp : AC.ACParams) (B : List UInt8)
    (cfg : Node.Config (nodeAC sp)) : Prop :=
  AbsNode sp B cfg.st

/-- The arguments of a call of one of the five procedures of the node handlers, in the order
`on_attestation`, `on_block`, `on_ac_message`, restart, `on_tick`: the six quadwords of the
attestation; the time `t`, its slot `s`, the validator `v`, its vote permission `pm` and the
contents of the block argument and of the AC payload argument; `t`, `s`, `v`, `pm` and the `val`,
the `slot` and the `head` of the vote; `t` and `s`; and `t`, `s`, `v`, the proposer of the slot,
`pm`, whether the FG update is due, and the digest. -/
public abbrev NodeCall : Type :=
  Item ⊕
  (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × List UInt8 × List UInt8) ⊕
  (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) ⊕
  (BitVec 64 × BitVec 64) ⊕
  (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64)

/-- **The transition relation of the concrete side.** `NodeTransition sp B c B' r h W`: the call `c`
on a concrete state with contents `B` can return with the concrete state holding `B'`, the value `r`
in `rax`, `h` in `rdx` and `W` in its output. Only the handlers of a block and of an AC message
return something in `rdx`, and `h` is 0 for the others; only the handler of a tick has an output,
and `W` is empty for the others. -/
@[expose] public def NodeTransition (sp : AC.ACParams) [Layout (attestationProg sp)]
    [Layout (blockProg sp)] [Layout (messageProg sp)] [Layout (restartProg sp)]
    [Layout (tickProg sp)] (B : ConcreteState) :
    NodeCall → ConcreteState → BitVec 64 → BitVec 64 → List UInt8 → Prop
  | .inl w, B', r, h, W => NodeOnAttestationCall sp B w B' r ∧ h = 0#64 ∧ W = []
  | .inr (.inl (t, s, v, pm, A, D)), B', r, h, W =>
      NodeOnBlockCall sp B t s v pm A D B' r h ∧ W = []
  | .inr (.inr (.inl (t, s, v, pm, y, ψ, η))), B', r, h, W =>
      NodeOnMessageCall sp B t s v pm y ψ η B' r h ∧ W = []
  | .inr (.inr (.inr (.inl (t, s)))), B', r, h, W =>
      NodeRestartCall sp B t s B' r ∧ h = 0#64 ∧ W = []
  | .inr (.inr (.inr (.inr (t, s, v, π, pm, fd, dg)))), B', r, h, W =>
      NodeOnTickCall sp B t s v π pm fd dg B' r W ∧ h = 0#64

/-! ## Events of the abstract specification -/

/-- An event of the abstract specification with its time. -/
public abbrev NodeInput (sp : AC.ACParams) : Type :=
  Node.Event (nodeAC sp) × Time

/-- The arguments of a call have an abstract value: the six quadwords stand for an attestation; the
validator is below `n`, and so is the `val` of the vote of `on_ac_message`; the block argument and
the AC payload argument of `on_block` stand for a block and for declared head votes. -/
@[expose] public def NodeHasValue (n : Nat) : NodeCall → Prop
  | .inl w => ∃ a, absItem? n w = some a
  | .inr (.inl (_, _, v, _, A, D)) =>
      v.toNat < n ∧ (∃ x, absArg n A = some x) ∧ ∃ y, absPayloadArg n D = some y
  | .inr (.inr (.inl (_, _, v, _, y, _, _))) => v.toNat < n ∧ y.toNat < n
  | .inr (.inr (.inr (.inl _))) => True
  | .inr (.inr (.inr (.inr (_, _, v, _, _, _, _)))) => v.toNat < n

/-- `x` fits the abstract value of the arguments of a call: it is the event of the same handler,
with the attestation the six quadwords stand for; at the time `t`, with a block that has the fields
the block argument stands for, whose declared head votes are those of the AC payload argument and
whose votes of the support that are also declared are those it flags as support; at `t`, with the
vote the three quadwords stand for; the restart at `t`; or a tick at `t`, with any input, whose FG
update is due exactly when the quadword passed is not 0. The call of `on_attestation` passes no
time, and its event may be at any time (that the time does not go back is in `NodeLawful`). -/
@[expose] public def NodeInputOf {sp : AC.ACParams} : NodeCall → NodeInput sp → Prop
  | .inl w, (.attestation a, _) => absItem? sp.n w = some a
  | .inr (.inl (t, _, _, _, A, D)), (.block blk, t') =>
      t' = (t.toNat : Int) ∧ ∃ x y, absArg sp.n A = some x ∧ absPayloadArg sp.n D = some y ∧
        x.Of blk ∧ (∀ z, z ∈ blk.acPayload.1 ↔ ∃ b, (z, b) ∈ y) ∧
        ∀ z, z ∈ blk.acPayload.2 ∧ z ∈ blk.acPayload.1 ↔ (z, true) ∈ y
  | .inr (.inr (.inl (t, _, _, _, y, ψ, η))), (.message m, t') =>
      t' = (t.toNat : Int) ∧ m.val.val = y.toNat ∧ m.slot = ψ.toNat ∧ m.head = η.toNat
  | .inr (.inr (.inr (.inl (t, _)))), (.restart, t') => t' = (t.toNat : Int)
  | .inr (.inr (.inr (.inr (t, _, _, _, _, fd, _)))), (.tick _ due, t') =>
      t' = (t.toNat : Int) ∧ due = decide (fd ≠ 0#64)
  | _, _ => False

/-- The values the caller passes in the call `c`, read as the event `e` from the node state `st`,
are those of the abstract specification: the validator passed is `self`, and the permission passed
is the vote permission of the slot; and for a tick, the proposer passed is the proposer of the slot,
and the digest passed is the digest of the content of the block of the proposal, if `ac_proposal`
returns one after the tick of the AC. -/
@[expose] public def NodePassed {sp : AC.ACParams} (proposer : Nat → Fin sp.n)
    (dgf : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)) (self : Fin sp.n)
    (st : NodeState (nodeAC sp)) : NodeCall → Node.Event (nodeAC sp) → Prop
  | .inr (.inl (_, σ, v, pm, _, _)), _ =>
      v.toNat = self.val ∧ st.ac.mayVote σ.toNat = decide (pm ≠ 0#64)
  | .inr (.inr (.inl (_, σ, v, pm, _, _, _))), _ =>
      v.toNat = self.val ∧ st.ac.mayVote σ.toNat = decide (pm ≠ 0#64)
  | .inr (.inr (.inr (.inr (t, σ, v, π, pm, _, dg)))), .tick x _ =>
      v.toNat = self.val ∧ st.ac.mayVote σ.toNat = decide (pm ≠ 0#64) ∧
      (proposer σ.toNat).val = π.toNat ∧
      ∀ H pl,
        (Node.acProposal (Node.tickStep proposer dgf self st (t.toNat : Int) x .acTick).1
          (t.toNat : Int)).2.2 = some (H, pl) →
        dg.toNat = dgf (some H.head.root) σ.toNat x
          ((Node.tickStep proposer dgf self st (t.toNat : Int) x .acTick).1.fg.proposalAttestations
            H.head) pl
  | _, _ => True

/-- **What the caller keeps**, for the call `c` of the validator `self`, read as the event `x` of
the abstract specification from the configuration `cfg`, with the proposers `proposer` and the
digest `dgf`: the time is not before the clock, the event is allowed in the phase at its time
(`EventOK`), what is received passes the wire checks (`WireOK`), and the values passed are those of
the abstract specification (`NodePassed`). -/
@[expose] public def NodeLawful {sp : AC.ACParams} (proposer : Nat → Fin sp.n)
    (dgf : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)) (self : Fin sp.n)
    (cfg : Node.Config (nodeAC sp)) (c : NodeCall) (x : NodeInput sp) : Prop :=
  cfg.time ≤ x.2 ∧ Node.EventOK x.2 (Node.Phase.at cfg.time x.2 cfg.phase) x.1 ∧
  Node.WireOK dgf x.1 ∧ NodePassed proposer dgf self cfg.st c x.1

/-- The messages the cuts `cs` of a handler emit are what a procedure that can vote returned: none
(`r` is 1), or the vote of `self` in the slot `σ` for the root `h` (`r` is 2). -/
@[expose] public def NodeVotes {sp : AC.ACParams} (self : Fin sp.n) (σ r h : BitVec 64)
    (cs : List (Cut (nodeAC sp))) : Prop :=
  (r = 1#64 ∧ cs.flatMap cutVotes = []) ∨
  (r = 2#64 ∧ cs.flatMap cutVotes = [⟨self, σ.toNat, h.toNat⟩])

/-- The result of the event `e` of the abstract specification at `self` from the node state `st` is
what the procedure of the call `c` returned in `rax` (`r`), in `rdx` (`h`) and in its output (`W`).
`on_attestation` returns 1, and its cut emits nothing. `on_block` and `on_ac_message` return the
vote their cuts emit (`NodeVotes`). The restart returns 1, and its cuts emit nothing. `on_tick`
returns 1, and its output stands for (`absTickOutput`) the rest of what `Node.onTick` returns: the
messages its cuts emit are, in order, the vote of `self` in the slot for the head the output holds
for `ac_on_tick`, if it holds one, and the one for the head it holds for the proposed block, if it
holds one; the block it holds has the fields of the block `Node.mkBlock` makes on the parent
`ac_proposal` returns, and comes with the payload `ac_proposal` returns (none when `self` does not
propose or `ac_proposal` returns none); the root is that of the block `ac_to_fg` returns, and the
attestation is the one `Store.attest` returns for that block (both none when the FG update is not
due or there is none). -/
@[expose] public def NodeResultOf {sp : AC.ACParams} (proposer : Nat → Fin sp.n)
    (dgf : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)) (self : Fin sp.n)
    (st : NodeState (nodeAC sp)) (r h : BitVec 64) (W : List UInt8) :
    NodeCall → Node.Event (nodeAC sp) → Prop
  | .inl _, .attestation a =>
      r = 1#64 ∧ (Node.onAttestation st a).2.flatMap cutVotes = []
  | .inr (.inl (t, σ, _, _, _, _)), .block blk =>
      NodeVotes self σ r h (Node.onBlock self st (t.toNat : Int) blk).2
  | .inr (.inr (.inl (t, σ, _, _, _, _, _))), .message m =>
      NodeVotes self σ r h (Node.onMessage self st (t.toNat : Int) m).2
  | .inr (.inr (.inr (.inl (t, _)))), .restart =>
      r = 1#64 ∧ (Node.restart self st (t.toNat : Int)).2.flatMap cutVotes = []
  | .inr (.inr (.inr (.inr (t, σ, _, _, _, _, _)))), .tick x due =>
      r = 1#64 ∧
      ∃ (x₁ x₂ : Option Nat) (b : Option (BlockArg sp.n × AC.Payload sp.n)) (c : Option Nat)
        (a : Option (FG.Att sp.n)),
        absTickOutput sp.n W = (x₁, x₂, b, c, a) ∧
        (Node.onTick proposer dgf self st (t.toNat : Int) x due).2.flatMap cutVotes =
          (x₁.map fun r => (⟨self, σ.toNat, r⟩ : AC.Vote sp.n)).toList ++
            (x₂.map fun r => (⟨self, σ.toNat, r⟩ : AC.Vote sp.n)).toList ∧
        (∀ H pl, Node.Proposes (P := sp.toParams) proposer self (t.toNat : Int) →
          (Node.acProposal (Node.tickStep proposer dgf self st (t.toNat : Int) x .acTick).1
            (t.toNat : Int)).2.2 = some (H, pl) →
          ∃ a', b = some (a', pl) ∧
            a'.Of (Node.mkBlock (A := nodeAC sp) dgf self
              (Node.tickStep proposer dgf self st (t.toNat : Int) x .acTick).1.fg (t.toNat : Int)
              x H.head pl)) ∧
        ((¬ Node.Proposes (P := sp.toParams) proposer self (t.toNat : Int) ∨
          (Node.acProposal (Node.tickStep proposer dgf self st (t.toNat : Int) x .acTick).1
            (t.toNat : Int)).2.2 = none) → b = none) ∧
        (c = if due = true then
          (Node.acToFG (Node.tickStep proposer dgf self
            (Node.tickStep proposer dgf self st (t.toNat : Int) x .acTick).1 (t.toNat : Int) x
            .proposal).1 (t.toNat : Int)).2.2.map fun C => C.root else none) ∧
        a = if due = true then
          ((Node.acToFG (Node.tickStep proposer dgf self
            (Node.tickStep proposer dgf self st (t.toNat : Int) x .acTick).1 (t.toNat : Int) x
            .proposal).1 (t.toNat : Int)).2.2.bind fun C =>
              (Node.tickStep proposer dgf self
                (Node.tickStep proposer dgf self st (t.toNat : Int) x .acTick).1 (t.toNat : Int) x
                .proposal).1.fg.attest
                (Node.tickStep proposer dgf self
                  (Node.tickStep proposer dgf self st (t.toNat : Int) x .acTick).1 (t.toNat : Int)
                  x .proposal).1.record self C).map Prod.fst
          else none
  | _, _ => False

/-! ## Forward simulation -/

/-- The abstraction relation with a node state does not constrain the vote permission: a concrete
state in the relation with a node state is in the relation with the same state with any
permission. -/
private theorem absNode_mayVote {sp : AC.ACParams} {B : List UInt8}
    {st : NodeState (nodeAC sp)} (h : AbsNode sp B st) (f : Nat → Bool) :
    ∃ st' : NodeState (nodeAC sp), AbsNode sp B st' ∧ ∀ s, st'.ac.mayVote s = f s :=
  ⟨⟨st.fg, ({ (st.ac : AC.ACState sp.n) with mayVote := f } : AC.ACState sp.n), st.record⟩,
    ⟨h.store, h.metadata, h.record, ⟨h.ac.pool, h.ac.poolBefore, h.ac.entriesAfter, h.ac.saved,
      h.ac.savedAfter, h.ac.locks, h.ac.latestConfirmed, h.ac.votedSlot, h.ac.restartTime,
      h.ac.stamps⟩⟩, fun _ => rfl⟩

/-- Two concrete states with the same bytes are the same. -/
private theorem state_ext {X Y : ConcreteState} (h : X.bytes = Y.bytes) : X = Y := by
  obtain ⟨_, _⟩ := X
  obtain ⟨_, _⟩ := Y
  cases h
  rfl

/-- The messages the cuts of one call of the AC emit. -/
private theorem votes_ac {sp : AC.ACParams} (ℓ : ACLabel (nodeAC sp)) :
    ([.ac ℓ] : List (Cut (nodeAC sp))).flatMap cutVotes = ℓ.emits.map fun e => e.msg := by
  simp [cutVotes]

/-- The messages the cuts of an accepted call of `fg_on_block` and one call of the AC emit. -/
private theorem votes_fg_ac {sp : AC.ACParams} (f : FGLabel sp.toParams (nodeAC sp).Payload)
    (ℓ : ACLabel (nodeAC sp)) :
    ([.fg f, .ac ℓ] : List (Cut (nodeAC sp))).flatMap cutVotes = ℓ.emits.map fun e => e.msg := by
  simp [cutVotes]

/-- **Forward simulation, for the whole node.** For parameters `sp` of the abstract specification
whose number of validators `n` is at most `validatorLimit`, whose `k` is at most `lockWindowLimit`
and whose `Δ`, `c`, `committeeSize`, genesis root, `δt` and `deepDepth` fit in 64 bits, a concrete
state `B` that satisfies the representation invariant, and every configuration `cfg` of the node of
the abstract specification (a node state `(Σ, 𝒜, Λ)` with a clock and a phase) that `B` is in the
abstraction relation with (`AbsConfig`): every transition of the concrete side from `B`, to a
concrete state `B'` with the values `r` and `h` and the output `W`, keeps the representation
invariant, and

- either it is accepted (`r` is not 0), and then the arguments have an abstract value, and for all
  proposers `proposer`, every digest `dgf`, every validator `self` and every event `x` of the
  abstract specification, with its time, that fits the arguments (`NodeInputOf`) and for which the
  caller keeps what it must (`NodeLawful`), there is a configuration `cfg'` such that the event is a
  step `Node.Step` of `self` from `cfg` to `cfg'`, its result is what the procedure returned
  (`NodeResultOf`), and `B'` is in the abstraction relation with `cfg'`;
- or it is rejected (`r` is 0), and `B'` is in the abstraction relation with `cfg`, whose clock and
  phase are as they were.

The hypotheses are among those of the specifications of the five procedures and what the caller
keeps: the bounds on the parameters, kraken's assumption on the placement of the five programs
(`WellFormedLayout`), the representation invariant, the abstraction relation, and, for each event
of the abstract specification, `NodeLawful`. -/
public theorem nodeTransition_refines (sp : AC.ACParams) (hn : sp.n ≤ validatorLimit)
    (hΔ : sp.Δ < 2 ^ 64) (hk : sp.k ≤ lockWindowLimit) (hcm : sp.committeeSize < 2 ^ 64)
    (hcc : sp.c < 2 ^ 64) (hg : sp.genesisRoot < 2 ^ 64) (hδ : sp.toParams.δt < 2 ^ 64)
    (hD : ∀ D, sp.deepDepth = some D → D < 2 ^ 64)
    [WellFormedLayout (attestationProg sp)] [WellFormedLayout (blockProg sp)]
    [WellFormedLayout (messageProg sp)] [WellFormedLayout (restartProg sp)]
    [WellFormedLayout (tickProg sp)]
    (B B' : ConcreteState) (c : NodeCall) (r h : BitVec 64) (W : List UInt8)
    (cfg : Node.Config (nodeAC sp))
    (hI : InvNode sp.n B.bytes) (hA : AbsConfig sp B.bytes cfg)
    (ht : NodeTransition sp B c B' r h W) :
    InvNode sp.n B'.bytes ∧
    ((r ≠ 0#64 ∧ NodeHasValue sp.n c ∧
        ∀ (proposer : Nat → Fin sp.n) (dgf : Digest (List (FG.Att sp.n)) (AC.Payload sp.n))
          (self : Fin sp.n) (x : NodeInput sp),
          NodeInputOf c x → NodeLawful proposer dgf self cfg c x →
          ∃ cfg' : Node.Config (nodeAC sp), Node.Step proposer dgf self cfg x.1 x.2 cfg' ∧
            NodeResultOf proposer dgf self cfg.st r h W c x.1 ∧ AbsConfig sp B'.bytes cfg') ∨
     (r = 0#64 ∧ AbsConfig sp B'.bytes cfg)) := by
  have h10 : (1#64 : BitVec 64) ≠ 0#64 := by decide
  have h20 : (2#64 : BitVec 64) ≠ 0#64 := by decide
  obtain ⟨st, time, phase⟩ := cfg
  have hA' : AbsNode sp B.bytes st := hA
  rcases c with w | ⟨t, σ, v, pm, A, D⟩ | ⟨t, σ, v, pm, y, ψ, η⟩ | ⟨t, σ⟩ |
    ⟨t, σ, v, π, pm, fd, dg⟩
  · -- `on_attestation`
    obtain ⟨⟨p, ra, R, d, d', k, hout, hcall, hargs, hrun, hload, hr⟩, rfl, rfl⟩ := ht
    obtain ⟨B₁, hret, -, hI', hcase, -⟩ := post_of_run hout hrun
      (nodeOnAttestation_spec sp (Nat.lt_of_le_of_lt hn (by decide)) B st w p ra R)
      ⟨hcall, hargs, hI.sigma, hA'⟩
    have hB : B₁ = B' := by
      obtain ⟨-, -, -, hmem⟩ := hret
      rw [sep_comm_l (StackArg _ _), sep_comm_l (Reserve _ _), sep_comm_l (Owned _ _)] at hmem
      exact state_ext (Option.some.inj
        ((Mem.loadBytes_sep _ _ stateBytes _ _ hmem B₁.size (by decide)).symm.trans hload))
    rw [hB, hr] at hcase
    rw [hB] at hI'
    refine ⟨hI' hI, ?_⟩
    rcases hcase with ⟨hax, hBB⟩ | ⟨hax, a, ha, habs⟩
    · refine .inr ⟨hax, ?_⟩
      rw [hBB]; exact hA
    refine .inl ⟨by rw [hax]; exact h10, ⟨a, ha⟩, fun proposer dgf self x hx hlaw => ?_⟩
    obtain ⟨e, t'⟩ := x
    obtain ⟨hle, hev, hwire, -⟩ := hlaw
    cases e <;> try exact absurd hx id
    rename_i a'
    obtain rfl : a = a' := Option.some.inj (ha.symm.trans hx)
    exact ⟨⟨_, _, _⟩, ⟨hle, hev, hwire, rfl, rfl, rfl⟩, ⟨hax, rfl⟩, habs⟩
  · -- `on_block`
    obtain ⟨⟨p, a, q, ra, R, d, d', k, hout, hcall, hargs, hlenA, hlenD, hrun, hload, hr, hh⟩,
      rfl⟩ := ht
    have hF : ∃ i, i < blockCount B.bytes ∧ blockRoot B.bytes i = rootF B.bytes :=
      (hA'.store.roots (rootF B.bytes)).1
        (by rw [hA'.store.finalized.1, hA'.store.finalized.2]; rfl)
    obtain ⟨B₁, hret, hI', hval⟩ := post_of_run hout hrun
      (nodeOnBlock_value sp hn hΔ hk hcm hcc hδ B A D p t σ v pm a q ra R hF)
      ⟨hcall, hargs, hlenA, hlenD, hI⟩
    have hB := state_ext (bytes_of_ret hret B₁.size hload)
    rw [hB, hr] at hval
    rw [hB] at hI'
    refine ⟨hI', ?_⟩
    by_cases hr0 : r = 0#64
    · refine .inr ⟨hr0, ?_⟩
      rcases hval with ⟨-, hBB, -⟩ | ⟨_, e, -, -, (hx | hx)⟩
      · rw [hBB]; exact hA
      · rw [hx.1] at hr0; exact absurd hr0 h10
      · rw [hx.1] at hr0; exact absurd hr0 h20
    obtain ⟨st₀, hA₀, hmv₀⟩ := absNode_mayVote hA' fun _ => decide (pm ≠ 0#64)
    obtain ⟨B₀, hret₀, -, -, hnone, -⟩ := post_of_run hout hrun
      (nodeOnBlock_spec sp hn hΔ hk hcm hcc hδ B A D st₀ p t σ v pm a q ra R)
      ⟨hcall, hargs, hlenA, hlenD, hI, hA₀, hmv₀ _⟩
    rw [hr] at hnone
    have hv : v.toNat < sp.n :=
      Nat.lt_of_not_le fun hge => hr0 (hnone (.inl hge))
    have hxa : ∃ x, absArg sp.n A = some x :=
      Option.ne_none_iff_exists'.1 fun hno => hr0 (hnone (.inr (.inl hno)))
    have hya : ∃ y, absPayloadArg sp.n D = some y :=
      Option.ne_none_iff_exists'.1 fun hno => hr0 (hnone (.inr (.inr hno)))
    refine .inl ⟨hr0, ⟨hv, hxa, hya⟩, fun proposer dgf self x hx hlaw => ?_⟩
    obtain ⟨e, t'⟩ := x
    obtain ⟨hle, hev, hwire, hself, hmv⟩ := hlaw
    cases e <;> try exact absurd hx id
    rename_i blk
    obtain ⟨rfl, xa, ya, hxa', hya', hof, hp1, hp2⟩ := hx
    obtain rfl : (⟨v.toNat, hv⟩ : Fin sp.n) = self := Fin.ext hself
    obtain ⟨B₂, hret₂, -, hcase, -⟩ := post_of_run hout hrun
      (nodeOnBlock_spec sp hn hΔ hk hcm hcc hδ B A D st p t σ v pm a q ra R)
      ⟨hcall, hargs, hlenA, hlenD, hI, hA', hmv⟩
    have hB₂ := state_ext (bytes_of_ret hret₂ B₂.size hload)
    rw [hB₂, hr, hh] at hcase
    rcases hcase with ⟨hax, -⟩ | ⟨_, xb, yb, hxb, hyb, hall⟩
    · exact absurd hax hr0
    obtain rfl : xb = xa := Option.some.inj (hxb.symm.trans hxa')
    obtain rfl : yb = ya := Option.some.inj (hyb.symm.trans hya')
    obtain ⟨habs, st', es, -, hcuts, hres⟩ := hall blk hof hp1 hp2
    refine ⟨⟨_, _, _⟩, ⟨hle, hev, hwire, rfl, rfl, rfl⟩, ?_, habs⟩
    show NodeVotes _ σ r h (Node.onBlock _ st (t.toNat : Int) blk).2
    unfold NodeVotes
    rw [hcuts, votes_fg_ac]
    exact hres
  · -- `on_ac_message`
    obtain ⟨⟨p, ra, R, d, d', k, hout, hcall, hargs, hrun, hload, hr, hh⟩, rfl⟩ := ht
    obtain ⟨st₀, hA₀, hmv₀⟩ := absNode_mayVote hA' fun _ => decide (pm ≠ 0#64)
    obtain ⟨B₁, hret, hI', hcase, -⟩ := post_of_run hout hrun
      (nodeOnMessage_spec sp hn hΔ hk hcm hcc B st₀ p t σ v pm y ψ η ra R)
      ⟨hcall, hargs, hI, hA₀, hmv₀ _⟩
    have hB := state_ext (bytes_of_ret hret B₁.size hload)
    rw [hB, hr] at hcase
    rw [hB] at hI'
    refine ⟨hI', ?_⟩
    by_cases hr0 : r = 0#64
    · refine .inr ⟨hr0, ?_⟩
      rcases hcase with ⟨-, hBB⟩ | ⟨_, _, -, es, -, (hx | hx)⟩
      · rw [hBB]; exact hA
      · rw [hx.1] at hr0; exact absurd hr0 h10
      · rw [hx.1] at hr0; exact absurd hr0 h20
    have hvy : v.toNat < sp.n ∧ y.toNat < sp.n := by
      rcases hcase with ⟨hax, -⟩ | ⟨hv, hy, -⟩
      · exact absurd hax hr0
      · exact ⟨hv, hy⟩
    refine .inl ⟨hr0, hvy, fun proposer dgf self x hx hlaw => ?_⟩
    obtain ⟨e, t'⟩ := x
    obtain ⟨hle, hev, hwire, hself, hmv⟩ := hlaw
    cases e <;> try exact absurd hx id
    rename_i m
    obtain ⟨rfl, hm1, hm2, hm3⟩ := hx
    obtain rfl : (⟨v.toNat, hvy.1⟩ : Fin sp.n) = self := Fin.ext hself
    obtain rfl : (⟨⟨y.toNat, hvy.2⟩, ψ.toNat, η.toNat⟩ : AC.Vote sp.n) = m := by
      obtain ⟨⟨mv, hmv⟩, ms, mh⟩ := m
      dsimp only at hm1 hm2 hm3
      subst hm1 hm2 hm3
      rfl
    obtain ⟨B₂, hret₂, -, hcase₂, -⟩ := post_of_run hout hrun
      (nodeOnMessage_spec sp hn hΔ hk hcm hcc B st p t σ v pm y ψ η ra R)
      ⟨hcall, hargs, hI, hA', hmv⟩
    have hB₂ := state_ext (bytes_of_ret hret₂ B₂.size hload)
    rw [hB₂, hr, hh] at hcase₂
    rcases hcase₂ with ⟨hax, -⟩ | ⟨_, _, habs, es, hcuts, hres⟩
    · exact absurd hax hr0
    refine ⟨⟨_, _, _⟩, ⟨hle, hev, hwire, rfl, rfl, rfl⟩, ?_, habs⟩
    show NodeVotes _ σ r h (Node.onMessage _ st (t.toNat : Int) _).2
    unfold NodeVotes
    rw [hcuts, votes_ac]
    exact hres
  · -- the restart
    obtain ⟨⟨p, ra, R, d, d', k, hout, hcall, hargs, hrun, hload, hr⟩, rfl, rfl⟩ := ht
    have spec := fun self : Fin sp.n => post_of_run hout hrun
      (nodeRestart_spec sp hn hΔ hk hg B st self p t σ ra R) ⟨hcall, hargs, hI, hA'⟩
    obtain ⟨B₁, hret, hI', hcase, -⟩ := spec ⟨0, sp.toParams.hn⟩
    have hB := state_ext (bytes_of_ret hret B₁.size hload)
    rw [hB, hr] at hcase
    rw [hB] at hI'
    refine ⟨hI', ?_⟩
    rcases hcase with ⟨hax, hBB⟩ | ⟨hax, -⟩
    · refine .inr ⟨hax, ?_⟩
      rw [hBB]; exact hA
    refine .inl ⟨by rw [hax]; exact h10, trivial, fun proposer dgf self x hx hlaw => ?_⟩
    obtain ⟨e, t'⟩ := x
    obtain ⟨hle, hev, hwire, -⟩ := hlaw
    cases e <;> try exact absurd hx id
    obtain rfl : t' = (t.toNat : Int) := hx
    obtain ⟨B₂, hret₂, -, hcase₂, -⟩ := spec self
    have hB₂ := state_ext (bytes_of_ret hret₂ B₂.size hload)
    rw [hB₂, hr] at hcase₂
    rcases hcase₂ with ⟨hax₂, -⟩ | ⟨hax₂, habs, hcuts⟩
    · rw [hax] at hax₂; exact absurd hax₂ h10
    refine ⟨⟨_, _, _⟩, ⟨hle, hev, hwire, rfl, rfl, rfl⟩, ⟨hax₂, ?_⟩, habs⟩
    rw [hcuts, votes_ac]
    rfl
  · -- `on_tick`
    obtain ⟨⟨p, o, W₀, ra, R, d, d', k, hout, hcall, hargs, hlen, hrun, hload, hr, hloadW⟩,
      rfl⟩ := ht
    have hF : ∃ i, i < blockCount B.bytes ∧ blockRoot B.bytes i = rootF B.bytes :=
      (hA'.store.roots (rootF B.bytes)).1
        (by rw [hA'.store.finalized.1, hA'.store.finalized.2]; rfl)
    have hsame : ∀ it ∈ recordItems B.bytes, ∀ it' ∈ recordItems B.bytes,
        it.height = it'.height → it.target = it'.target := fun it hit it' hit' e => by
      rw [← (hA'.record.held it hit).1, ← (hA'.record.held it' hit').1, e]
    obtain ⟨B₁, W₁, -, hret, hI', hval⟩ := post_of_run hout hrun
      (nodeOnTick_value sp hn hΔ hk hcm hcc hg hδ hD B W₀ p t σ v π pm fd dg o ra R hF hsame)
      ⟨hcall, hargs, hlen, hI⟩
    have hB := state_ext (bytes_of_ret hret B₁.size hload)
    rw [hB, hr] at hval
    rw [hB] at hI'
    refine ⟨hI', ?_⟩
    rcases hval with ⟨hax, hBB, -⟩ | ⟨hax, hv, -⟩
    · refine .inr ⟨hax, ?_⟩
      rw [hBB]; exact hA
    have hr0 : r ≠ 0#64 := by rw [hax]; exact h10
    refine .inl ⟨hr0, hv, fun proposer dgf self x hx hlaw => ?_⟩
    obtain ⟨e, t'⟩ := x
    obtain ⟨hle, hev, hwire, hpass⟩ := hlaw
    cases e <;> try exact absurd hx id
    rename_i xin due
    obtain ⟨rfl, hdue⟩ := hx
    obtain ⟨hself, hmv, hpr, hdg⟩ := hpass
    obtain ⟨B₂, W₂, hW₂, hret₂, -, -, -, hres⟩ := post_of_run hout hrun
      (nodeOnTick_spec sp hn hΔ hk hcm hcc hg hδ hD B W₀ st _ _ self due xin proposer dgf p t σ v
        π pm fd dg o ra R rfl rfl)
      ⟨hcall, hargs, hlen, hI, hA', hmv, hpr, hdue, hdg⟩
    have hB₂ := state_ext (bytes_of_ret hret₂ B₂.size hload)
    have hWW : W₂ = W := by
      obtain ⟨-, -, -, hmem⟩ := hret₂
      rw [sep_comm_l (Reserve _ _), sep_comm_l (Owned _ _), sep_comm_l (Reserve _ _),
        sep_comm_l (Owned _ _), sep_comm_l (Eq (B₂.bytes.At p))] at hmem
      exact Option.some.inj
        ((Mem.loadBytes_sep _ _ (8 * tickQwords) _ _ hmem hW₂ (by decide)).symm.trans hloadW)
    rw [hB₂, hWW, hr] at hres
    obtain ⟨habs, hout'⟩ := (hres hself).1 hax
    exact ⟨⟨_, _, _⟩, ⟨hle, hev, hwire, rfl, rfl, rfl⟩, ⟨hax, hout'⟩, habs⟩

/-! ## Trace inclusion -/

/-- A finite sequence of transitions of the concrete side. `NodeRun sp B l B'`: the calls `l`, each
given by its arguments, the values it returned in `rax` and `rdx` and its output, lead in order from
a concrete state with contents `B` to one with contents `B'`, each call starting from the concrete
state the one before left. -/
@[expose] public def NodeRun (sp : AC.ACParams) [Layout (attestationProg sp)]
    [Layout (blockProg sp)] [Layout (messageProg sp)] [Layout (restartProg sp)]
    [Layout (tickProg sp)] (B : ConcreteState) :
    List (NodeCall × BitVec 64 × BitVec 64 × List UInt8) → ConcreteState → Prop
  | [], B' => B = B'
  | (c, r, h, W) :: l, B' => ∃ M, NodeTransition sp B c M r h W ∧ NodeRun sp M l B'

/-- The accepted calls of a sequence of calls of the node handlers: those that returned a value
other than 0 in `rax`, in order. -/
@[expose] public def nodeAccepted (l : List (NodeCall × BitVec 64 × BitVec 64 × List UInt8)) :
    List (NodeCall × BitVec 64 × BitVec 64 × List UInt8) :=
  l.filter fun e => e.2.1 ≠ 0#64

/-- The configuration after the event `x` of `self` from the configuration `cfg`: the node state the
handler of the event returns, with the time of the event as the clock and the phase the event
leaves. -/
@[expose] public noncomputable def nodeAfter {sp : AC.ACParams} (proposer : Nat → Fin sp.n)
    (dgf : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)) (self : Fin sp.n)
    (cfg : Node.Config (nodeAC sp)) (x : NodeInput sp) : Node.Config (nodeAC sp) :=
  ⟨(Node.exec proposer dgf self cfg.st x.2 x.1).1, x.2, x.1.phaseAfter⟩

/-- **What the caller keeps along a sequence.** `NodeKept proposer dgf self cfg l xs`: for each of
the calls `l` in order, read as the event of the abstract specification `xs` gives for it, the
caller keeps what it must (`NodeLawful`) at the configuration the events before lead to from
`cfg`. -/
@[expose] public def NodeKept {sp : AC.ACParams} (proposer : Nat → Fin sp.n)
    (dgf : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)) (self : Fin sp.n) :
    Node.Config (nodeAC sp) → List (NodeCall × BitVec 64 × BitVec 64 × List UInt8) →
      List (NodeInput sp) → Prop
  | _, [], [] => True
  | cfg, (c, _) :: l, x :: xs =>
      NodeLawful proposer dgf self cfg c x ∧
        NodeKept proposer dgf self (nodeAfter proposer dgf self cfg x) l xs
  | _, _, _ => False

/-- `NodeSteps proposer dgf self cfg l xs cfg'`: steps `Node.Step` of the validator `self` lead from
the configuration `cfg` to the configuration `cfg'`, one for each of the calls `l` in order, by the
event of the abstract specification `xs` gives for it, at its time and with the result the procedure
returned (`NodeResultOf`). -/
@[expose] public def NodeSteps {sp : AC.ACParams} (proposer : Nat → Fin sp.n)
    (dgf : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)) (self : Fin sp.n) :
    Node.Config (nodeAC sp) → List (NodeCall × BitVec 64 × BitVec 64 × List UInt8) →
      List (NodeInput sp) → Node.Config (nodeAC sp) → Prop
  | cfg, [], [], cfg' => cfg = cfg'
  | cfg, (c, r, h, W) :: l, x :: xs, cfg' =>
      ∃ q, Node.Step proposer dgf self cfg x.1 x.2 q ∧
        NodeResultOf proposer dgf self cfg.st r h W c x.1 ∧ NodeSteps proposer dgf self q l xs cfg'
  | _, _, _, _ => False

/-- The trace inclusion, from any concrete state that satisfies the representation invariant and any
configuration it is in the abstraction relation with. -/
private theorem nodeRun_from (sp : AC.ACParams) (hn : sp.n ≤ validatorLimit)
    (hΔ : sp.Δ < 2 ^ 64) (hk : sp.k ≤ lockWindowLimit) (hcm : sp.committeeSize < 2 ^ 64)
    (hcc : sp.c < 2 ^ 64) (hg : sp.genesisRoot < 2 ^ 64) (hδ : sp.toParams.δt < 2 ^ 64)
    (hD : ∀ D, sp.deepDepth = some D → D < 2 ^ 64)
    [WellFormedLayout (attestationProg sp)] [WellFormedLayout (blockProg sp)]
    [WellFormedLayout (messageProg sp)] [WellFormedLayout (restartProg sp)]
    [WellFormedLayout (tickProg sp)]
    (proposer : Nat → Fin sp.n) (dgf : Digest (List (FG.Att sp.n)) (AC.Payload sp.n))
    (self : Fin sp.n) :
    ∀ (l : List (NodeCall × BitVec 64 × BitVec 64 × List UInt8)) (B B' : ConcreteState)
      (cfg : Node.Config (nodeAC sp)) (xs : List (NodeInput sp)),
      InvNode sp.n B.bytes → AbsConfig sp B.bytes cfg → NodeRun sp B l B' →
      List.Forall₂ (fun e x => NodeInputOf e.1 x) (nodeAccepted l) xs →
      NodeKept proposer dgf self cfg (nodeAccepted l) xs →
      (∀ e ∈ nodeAccepted l, NodeHasValue sp.n e.1) ∧
      ∃ cfg', NodeSteps proposer dgf self cfg (nodeAccepted l) xs cfg' ∧
        AbsConfig sp B'.bytes cfg'
  | [], B, B', cfg, xs, _, hA, h, hx, _ => by
    obtain rfl : B = B' := h
    cases hx
    exact ⟨fun _ h => absurd h List.not_mem_nil, cfg, rfl, hA⟩
  | (c, r, h, W) :: l, B, B', cfg, xs, hI, hA, ⟨M, ht, hrun⟩, hx, hkept => by
    obtain ⟨hM, ⟨hr, hval, hstep⟩ | ⟨hr, hsame⟩⟩ :=
      nodeTransition_refines sp hn hΔ hk hcm hcc hg hδ hD B M c r h W cfg hI hA ht
    · -- an accepted call: one step
      have e : nodeAccepted ((c, r, h, W) :: l) = (c, r, h, W) :: nodeAccepted l :=
        List.filter_cons_of_pos (decide_eq_true hr)
      rw [e] at hx hkept ⊢
      obtain _ | @⟨_, x, _, xs, hx, hxs⟩ := hx
      obtain ⟨hlaw, hkept⟩ := hkept
      obtain ⟨q, hq, hres, hA₁⟩ := hstep proposer dgf self x hx hlaw
      have e₁ : q = nodeAfter proposer dgf self cfg x := by
        obtain ⟨-, -, -, h₁, h₂, h₃⟩ := hq
        obtain ⟨_, _, _⟩ := q
        dsimp only at h₁ h₂ h₃
        subst h₁ h₂ h₃
        rfl
      rw [e₁] at hq hA₁
      obtain ⟨hvals, cfg', hsteps, hA'⟩ :=
        nodeRun_from sp hn hΔ hk hcm hcc hg hδ hD proposer dgf self l M B'
          (nodeAfter proposer dgf self cfg x) xs hM hA₁ hrun hxs hkept
      exact ⟨List.forall_mem_cons.2 ⟨hval, hvals⟩, cfg', ⟨_, hq, hres, hsteps⟩, hA'⟩
    · -- a rejected call: no step
      have e : nodeAccepted ((c, r, h, W) :: l) = nodeAccepted l :=
        List.filter_cons_of_neg (by simp [hr])
      rw [e] at hx hkept ⊢
      exact nodeRun_from sp hn hΔ hk hcm hcc hg hδ hD proposer dgf self l M B' cfg xs hM hsame
        hrun hx hkept

/-- Steps of the abstract side keep a configuration reached from a given one. -/
private theorem reaches_of_steps {sp : AC.ACParams} (proposer : Nat → Fin sp.n)
    (dgf : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)) (self : Fin sp.n)
    (cfg₀ : Node.Config (nodeAC sp)) :
    ∀ (l : List (NodeCall × BitVec 64 × BitVec 64 × List UInt8)) (xs : List (NodeInput sp))
      (cfg cfg' : Node.Config (nodeAC sp)), NodeSteps proposer dgf self cfg l xs cfg' →
      Node.Reaches proposer dgf self cfg₀ cfg → Node.Reaches proposer dgf self cfg₀ cfg'
  | [], [], cfg, cfg', h, hs => by
    obtain rfl : cfg = cfg' := h
    exact hs
  | [], _ :: _, _, _, h, _ => absurd h id
  | _ :: _, [], _, _, h, _ => absurd h id
  | (_, _, _, _) :: l, x :: xs, _, cfg', ⟨q, hq, _, hsteps⟩, hs =>
    reaches_of_steps proposer dgf self cfg₀ l xs q cfg' hsteps
      (Relation.ReflTransGen.tail hs ⟨x.1, x.2, hq⟩)

/-- **Trace inclusion, for the whole node.** For parameters `sp` of the abstract specification
within the bounds of `nodeTransition_refines`, proposers `proposer`, a digest `dgf` and a validator
`self`: for every finite sequence `l` of transitions of the concrete side — calls of the five
procedures in any order — that starts from the initial concrete state and ends in a concrete state
`B`, and for every list `xs` that chooses, for each accepted call in order, an event of the abstract
specification with its time that fits its arguments (`NodeInputOf`), such that the caller keeps what
it must in every accepted call (`NodeKept`): every accepted call has arguments with an abstract
value, and there is a sequence of steps `Node.Step` of `self` from the initial configuration
`Node.Config.init`, one for each accepted call in order, by the event chosen and with the result the
procedure returned (`NodeSteps`); `B` is in the abstraction relation with the last configuration,
and the last configuration is reachable (`Node.Reachable`).

The hypotheses are those of `nodeTransition_refines` that do not concern one call, and what the
caller keeps (`NodeKept`), which includes that the same validator is passed in every call. The
accepted calls are known to have an abstract value only along a sequence in which the caller keeps
what it must: the forward simulation needs the abstraction relation before each call. -/
public theorem nodeRun_refines (sp : AC.ACParams) (hn : sp.n ≤ validatorLimit)
    (hΔ : sp.Δ < 2 ^ 64) (hk : sp.k ≤ lockWindowLimit) (hcm : sp.committeeSize < 2 ^ 64)
    (hcc : sp.c < 2 ^ 64) (hg : sp.genesisRoot < 2 ^ 64) (hδ : sp.toParams.δt < 2 ^ 64)
    (hD : ∀ D, sp.deepDepth = some D → D < 2 ^ 64)
    [WellFormedLayout (attestationProg sp)] [WellFormedLayout (blockProg sp)]
    [WellFormedLayout (messageProg sp)] [WellFormedLayout (restartProg sp)]
    [WellFormedLayout (tickProg sp)]
    (proposer : Nat → Fin sp.n) (dgf : Digest (List (FG.Att sp.n)) (AC.Payload sp.n))
    (self : Fin sp.n) (B : ConcreteState)
    (l : List (NodeCall × BitVec 64 × BitVec 64 × List UInt8))
    (h : NodeRun sp (initState sp.genesisRoot) l B) (xs : List (NodeInput sp))
    (hx : List.Forall₂ (fun e x => NodeInputOf e.1 x) (nodeAccepted l) xs)
    (hkept : NodeKept proposer dgf self (Node.Config.init (nodeAC sp)) (nodeAccepted l) xs) :
    (∀ e ∈ nodeAccepted l, NodeHasValue sp.n e.1) ∧
    ∃ cfg, NodeSteps proposer dgf self (Node.Config.init (nodeAC sp)) (nodeAccepted l) xs cfg ∧
      AbsConfig sp B.bytes cfg ∧ Node.Reachable proposer dgf self cfg := by
  obtain ⟨hvals, cfg, hsteps, hA⟩ :=
    nodeRun_from sp hn hΔ hk hcm hcc hg hδ hD proposer dgf self l (initState sp.genesisRoot) B
      (Node.Config.init (nodeAC sp)) xs (InvNode_init _ _) (AbsNode_init sp hn hg) h hx hkept
  exact ⟨hvals, cfg, hsteps, hA,
    reaches_of_steps proposer dgf self _ _ xs _ cfg hsteps Relation.ReflTransGen.refl⟩

end GoldilocksAsm
