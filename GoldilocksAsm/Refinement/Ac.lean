module

public import GoldilocksAsm.Refinement.Execution
public import GoldilocksAsm.AcOnTick.Correctness
public import GoldilocksAsm.AcProposal.Correctness
public import GoldilocksAsm.AcToFG.Correctness
public import GoldilocksAsm.AcOnMessage.Correctness
public import GoldilocksAsm.AcOnBlock.Correctness
public import GoldilocksAsm.AcRestart.Correctness
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.Interface
import Kraken.X64.Sep

/-! # The refinement: the AC alone

The abstract specification moves the AC of a validator by one lawful call
(`ACInterface.CallStep`): `ac_on_tick`, `ac_proposal`, `ac_to_fg`, `ac_on_message`, `ac_on_block` or
`ac_restart`, from an AC state with the frame and the time of the call before, to the AC state the
call returns with its own frame and time. The concrete side moves a concrete state by a call of one
of the six procedures. This file defines that move as a relation (`ACTransition`), from the
execution `step1` of kraken's semantics alone, and proves the forward simulation
(`acTransition_refines`) and the trace inclusion (`acRun_refines`).

The frame of the abstract side is the frame of a store that the concrete state is in the abstraction
relation with (`AbsACFrame`). The AC does not write the part of `Σ`: between two calls of the AC the
FG accepts a block, and `ac_on_block` is called with the frame after that. So a transition by
`ac_on_block` first replaces the part of `Σ` and the metadata of the blocks by any contents that
satisfy the representation invariant and the abstraction relation, and when the procedure rejects,
the concrete state is the one before the replacement. The forward simulation takes, as what the
caller keeps (`ACLawful`), that the frame after the replacement is the frame of the call.

The forward simulation follows from the specifications of the six procedures (`acOnTick_spec`,
`acProposal_spec`, `acToFG_spec`, `acOnMessage_spec`, `acOnBlock_spec`, `acRestart_spec`), and the
trace inclusion from the forward simulation by induction on the sequence: from the initial concrete
state, the accepted calls are steps of the abstract specification from the initial AC state with the
frame of the initial store, and the state they lead to is reachable (`ACInterface.ReachableAt`). -/

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks
open Kraken (WellFormedLayout Layout Labels)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

local notation "tickProg " sp:max =>
  acOnTickProg (Int.toNat (Params.Δ (AC.ACParams.toParams sp))) (AC.ACParams.k sp)
    (AC.ACParams.c sp) (Params.n (AC.ACParams.toParams sp))
    (Params.genesisRoot (AC.ACParams.toParams sp)) (AC.ACParams.committeeSize sp)
    (AC.ACParams.optimistic sp)

local notation "proposalProg " sp:max =>
  acProposalProg (Int.toNat (Params.Δ (AC.ACParams.toParams sp))) (AC.ACParams.k sp)
    (Params.n (AC.ACParams.toParams sp)) (AC.ACParams.committeeSize sp)

local notation "toFGProg " sp:max =>
  acToFGProg (Int.toNat (Params.Δ (AC.ACParams.toParams sp))) (AC.ACParams.k sp)
    (Params.genesisRoot (AC.ACParams.toParams sp)) (AC.ACParams.deepDepth sp)

local notation "messageProg " sp:max =>
  acOnMessageProg (Int.toNat (Params.Δ (AC.ACParams.toParams sp))) (AC.ACParams.k sp)
    (AC.ACParams.c sp) (Params.n (AC.ACParams.toParams sp)) (AC.ACParams.committeeSize sp)
    (AC.ACParams.optimistic sp)

local notation "blockProg " sp:max =>
  acOnBlockProg (Int.toNat (Params.Δ (AC.ACParams.toParams sp))) (AC.ACParams.k sp)
    (AC.ACParams.c sp) (Params.n (AC.ACParams.toParams sp)) (AC.ACParams.committeeSize sp)
    (AC.ACParams.optimistic sp)

local notation "restartProg " sp:max =>
  acRestartProg (Int.toNat (Params.Δ (AC.ACParams.toParams sp))) (AC.ACParams.k sp)
    (Params.genesisRoot (AC.ACParams.toParams sp))

/-! ## The concrete transition relation -/

/-- A call of the procedure of `ac_on_tick`. `AcOnTickCall sp B t s v pm B' r h`: a call of the
procedure on a concrete state with contents `B`, with the time `t`, its slot `s`, the validator `v`
and its vote permission `pm` as the arguments, can return with the concrete state holding `B'`, the
value `r` in `rax` and `h` in `rdx`.

That is: there is a machine state `d` at the label `acOnTick` that satisfies the System V AMD64
convention for a call (`SysV.Call`, with the return address `ra` on top of the stack and the stack
the procedure uses below it), holds `B` at the pointer `p` and passes `p` and the arguments; the
return address is outside the code of the procedure, as the caller's code is; and some number of
steps of kraken's semantics leads from `d` to a state at `ra` in which the memory at `p` reads as
`B'`, `rax` is `r` and `rdx` is `h`. -/
@[expose] public def AcOnTickCall (sp : AC.ACParams) [Layout (tickProg sp)] (B : ConcreteState)
    (t s v pm : BitVec 64) (B' : ConcreteState) (r h : BitVec 64) : Prop :=
  ∃ (p : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) (d d' : MachineData) (k : Nat),
    ¬ Kraken.Program.ContainsAddr (tickProg sp) ra ∧
    SysV.Call 12144 (Eq (B.bytes.At p) ⋆ R) ra d ∧ AcOnTickArgs p t s v pm d ∧
    Reaches (tickProg sp).toExecutable k
      ⟨d, @Labels.label! (tickProg sp).toExecutable.labels "acOnTick"⟩ ⟨d', ra⟩ ∧
    d'.dmem.loadBytes p stateBytes = some B'.bytes ∧ d'.regs.rax.toBitVec = r ∧
    d'.regs.rdx.toBitVec = h

/-- A call of the procedure of `ac_proposal`, with the time `t` and its slot `s` as the arguments.
It reads as `AcOnTickCall`, at the label `acProposal`: the state `d` also holds some contents `W` of
the size of an AC payload at the pointer `o`, apart from the concrete state, and passes `o`; `W'` is
what the memory at `o` reads as when the call returns. -/
@[expose] public def AcProposalCall (sp : AC.ACParams) [Layout (proposalProg sp)]
    (B : ConcreteState) (t s : BitVec 64) (B' : ConcreteState) (r h : BitVec 64)
    (W' : List UInt8) : Prop :=
  ∃ (p o : BitVec 64) (W : List UInt8) (ra : Int64) (R : Mem 64 → Prop) (d d' : MachineData)
    (k : Nat),
    ¬ Kraken.Program.ContainsAddr (proposalProg sp) ra ∧
    SysV.Call 9592 (Eq (B.bytes.At p) ⋆ (Eq (W.At o) ⋆ R)) ra d ∧ ProposalArgs p t s o d ∧
    W.length = payloadBytes ∧
    Reaches (proposalProg sp).toExecutable k
      ⟨d, @Labels.label! (proposalProg sp).toExecutable.labels "acProposal"⟩ ⟨d', ra⟩ ∧
    d'.dmem.loadBytes p stateBytes = some B'.bytes ∧ d'.regs.rax.toBitVec = r ∧
    d'.regs.rdx.toBitVec = h ∧ d'.dmem.loadBytes o payloadBytes = some W'

/-- A call of the procedure of `ac_to_fg`, with the time `t` and its slot `s` as the arguments. It
reads as `AcOnTickCall`, at the label `acToFG`. -/
@[expose] public def AcToFGCall (sp : AC.ACParams) [Layout (toFGProg sp)] (B : ConcreteState)
    (t s : BitVec 64) (B' : ConcreteState) (r h : BitVec 64) : Prop :=
  ∃ (p : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) (d d' : MachineData) (k : Nat),
    ¬ Kraken.Program.ContainsAddr (toFGProg sp) ra ∧
    SysV.Call 9528 (Eq (B.bytes.At p) ⋆ R) ra d ∧ TimeArgs p t s d ∧
    Reaches (toFGProg sp).toExecutable k
      ⟨d, @Labels.label! (toFGProg sp).toExecutable.labels "acToFG"⟩ ⟨d', ra⟩ ∧
    d'.dmem.loadBytes p stateBytes = some B'.bytes ∧ d'.regs.rax.toBitVec = r ∧
    d'.regs.rdx.toBitVec = h

/-- A call of the procedure of `ac_on_message`, with the time `t`, its slot `s`, the validator `v`,
its vote permission `pm` and the `val` `y`, the `slot` `ψ` and the `head` `η` of the vote as the
arguments. It reads as `AcOnTickCall`, at the label `acOnMessage`: the state `d` also holds `ψ` and
`η` in the two quadwords above the return address. -/
@[expose] public def AcOnMessageCall (sp : AC.ACParams) [Layout (messageProg sp)]
    (B : ConcreteState) (t s v pm y ψ η : BitVec 64) (B' : ConcreteState) (r h : BitVec 64) :
    Prop :=
  ∃ (p : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) (d d' : MachineData) (k : Nat),
    ¬ Kraken.Program.ContainsAddr (messageProg sp) ra ∧
    SysV.Call 12144 (Eq (B.bytes.At p) ⋆ (StackArg ψ d.regs.rsp.toBitVec ⋆
      (StackArg η (d.regs.rsp.toBitVec + 8#64) ⋆ R))) ra d ∧
    AcOnMessageArgs p t s v pm y d ∧
    Reaches (messageProg sp).toExecutable k
      ⟨d, @Labels.label! (messageProg sp).toExecutable.labels "acOnMessage"⟩ ⟨d', ra⟩ ∧
    d'.dmem.loadBytes p stateBytes = some B'.bytes ∧ d'.regs.rax.toBitVec = r ∧
    d'.regs.rdx.toBitVec = h

/-- A call of the procedure of `ac_on_block`, with the time `t`, its slot `s`, the validator `v`,
its vote permission `pm` and the root `b` of the block as the arguments. It reads as `AcOnTickCall`,
at the label `acOnBlock`. -/
@[expose] public def AcOnBlockCall (sp : AC.ACParams) [Layout (blockProg sp)] (B : ConcreteState)
    (t s v pm b : BitVec 64) (B' : ConcreteState) (r h : BitVec 64) : Prop :=
  ∃ (p : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) (d d' : MachineData) (k : Nat),
    ¬ Kraken.Program.ContainsAddr (blockProg sp) ra ∧
    SysV.Call 12144 (Eq (B.bytes.At p) ⋆ R) ra d ∧ AcOnBlockArgs p t s v pm b d ∧
    Reaches (blockProg sp).toExecutable k
      ⟨d, @Labels.label! (blockProg sp).toExecutable.labels "acOnBlock"⟩ ⟨d', ra⟩ ∧
    d'.dmem.loadBytes p stateBytes = some B'.bytes ∧ d'.regs.rax.toBitVec = r ∧
    d'.regs.rdx.toBitVec = h

/-- A call of the procedure of `ac_restart`, with the time `t` and its slot `s` as the arguments. It
reads as `AcOnTickCall`, at the label `acRestart`; the procedure returns nothing in `rdx`. -/
@[expose] public def AcRestartCall (sp : AC.ACParams) [Layout (restartProg sp)]
    (B : ConcreteState) (t s : BitVec 64) (B' : ConcreteState) (r : BitVec 64) : Prop :=
  ∃ (p : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) (d d' : MachineData) (k : Nat),
    ¬ Kraken.Program.ContainsAddr (restartProg sp) ra ∧
    SysV.Call 0 (Eq (B.bytes.At p) ⋆ R) ra d ∧ TimeArgs p t s d ∧
    Reaches (restartProg sp).toExecutable k
      ⟨d, @Labels.label! (restartProg sp).toExecutable.labels "acRestart"⟩ ⟨d', ra⟩ ∧
    d'.dmem.loadBytes p stateBytes = some B'.bytes ∧ d'.regs.rax.toBitVec = r

/-- The Goldilocks AC of the abstract specification, with the FG payload of the node. -/
public noncomputable abbrev acOf (sp : AC.ACParams) :
    ACInterface sp.toParams (List (FG.Att sp.n)) :=
  AC.goldilocksAC sp (List (FG.Att sp.n))

/-- The state of the abstract side: an AC state, with the frame and the time of the call before. -/
public abbrev ACFrameState (sp : AC.ACParams) : Type :=
  (acOf sp).State × (acOf sp).Frm × Time

/-- **The abstraction relation of the AC alone**, between a concrete state and an AC state with a
frame: the concrete state is in the abstraction relation with a store whose frame is that frame (the
part of `Σ` with the store, the metadata of the blocks with its blocks) and with the AC state. The
time of the call before is not constrained. -/
@[expose] public def AbsACFrame (sp : AC.ACParams) (B : List UInt8) (s : ACFrameState sp) : Prop :=
  ∃ st : Store sp.toParams (AC.Payload sp.n),
    Abs B st ∧ AbsMeta (absNodeValue sp.n B) st ∧ AbsAC (absNodeValue sp.n B) s.1 ∧
    s.2.1 = Store.toFrame st

/-- The arguments of a call of one of the six procedures of the AC, in the order `ac_on_tick`,
`ac_proposal`, `ac_to_fg`, `ac_on_message`, `ac_on_block`, `ac_restart`. Every call has the time `t`
and its slot `s`. `ac_on_tick` adds the validator `v` and its vote permission `pm`; `ac_on_message`
adds `v`, `pm` and the `val`, the `slot` and the `head` of the vote; `ac_on_block` adds `v`, `pm`,
the root of the block, and the concrete state `X` whose part of `Σ` and metadata of the blocks
replace those of the concrete state before the call. -/
public abbrev ACCall : Type :=
  (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) ⊕
  (BitVec 64 × BitVec 64) ⊕
  (BitVec 64 × BitVec 64) ⊕
  (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) ⊕
  (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × ConcreteState) ⊕
  (BitVec 64 × BitVec 64)

/-- **The transition relation of the concrete side.** `ACTransition sp B c B' r h W`: the call `c`
on a concrete state with contents `B` can return with the concrete state holding `B'`, the value `r`
in `rax`, `h` in `rdx` and `W` in its output. Only `ac_proposal` has an output, and `W` is empty for
the other procedures; `ac_restart` returns nothing in `rdx`, and `h` is 0 for it.

A transition by `ac_on_block` first replaces the part of `Σ` and the metadata of the blocks: the
procedure runs on a concrete state `X` that agrees with `B` from the part of `Λ` on, satisfies the
representation invariant and is in the abstraction relation with some AC state and frame. When the
procedure rejects (`r` is 0), the concrete state is `B`, the one before the replacement. That the
frame of `X` is the frame of the previous call advanced by the block, as the call law asks, and that
`X` is in the abstraction relation with the AC state as it is, is what the caller keeps
(`ACLawful`). -/
@[expose] public def ACTransition (sp : AC.ACParams) [Layout (tickProg sp)]
    [Layout (proposalProg sp)] [Layout (toFGProg sp)] [Layout (messageProg sp)]
    [Layout (blockProg sp)] [Layout (restartProg sp)] (B : ConcreteState) :
    ACCall → ConcreteState → BitVec 64 → BitVec 64 → List UInt8 → Prop
  | .inl (t, s, v, pm), B', r, h, W => AcOnTickCall sp B t s v pm B' r h ∧ W = []
  | .inr (.inl (t, s)), B', r, h, W => AcProposalCall sp B t s B' r h W
  | .inr (.inr (.inl (t, s))), B', r, h, W => AcToFGCall sp B t s B' r h ∧ W = []
  | .inr (.inr (.inr (.inl (t, s, v, pm, y, ψ, η)))), B', r, h, W =>
      AcOnMessageCall sp B t s v pm y ψ η B' r h ∧ W = []
  | .inr (.inr (.inr (.inr (.inl (t, s, v, pm, b, X))))), B', r, h, W =>
      X.bytes.drop (8 * recordAt) = B.bytes.drop (8 * recordAt) ∧ InvNode sp.n X.bytes ∧
      (∃ s₁, AbsACFrame sp X.bytes s₁) ∧
      ∃ M, AcOnBlockCall sp X t s v pm b M r h ∧ B' = (if r = 0#64 then B else M) ∧ W = []
  | .inr (.inr (.inr (.inr (.inr (t, s))))), B', r, h, W =>
      AcRestartCall sp B t s B' r ∧ h = 0#64 ∧ W = []

/-! ## Calls of the abstract specification -/

/-- A call of the abstract specification with its frame and its time. -/
public abbrev ACInput (sp : AC.ACParams) : Type :=
  (acOf sp).Call × (acOf sp).Frm × Time

/-- The arguments of a call have an abstract value: the validator, and the `val` of the vote of
`ac_on_message`, are below `n`. -/
@[expose] public def ACHasValue (n : Nat) : ACCall → Prop
  | .inl (_, _, v, _) => v.toNat < n
  | .inr (.inr (.inr (.inl (_, _, v, _, y, _, _)))) => v.toNat < n ∧ y.toNat < n
  | .inr (.inr (.inr (.inr (.inl (_, _, v, _, _, _))))) => v.toNat < n
  | _ => True

/-- `x` fits the abstract value of the arguments of a call: it is the same call of the AC at the
time `t`, with the vote the three quadwords stand for (`ac_on_message`) or a block with the root
passed (`ac_on_block`). -/
@[expose] public def ACInputOf {sp : AC.ACParams} : ACCall → ACInput sp → Prop
  | .inl (t, _, _, _), (.tick, _, t') => t' = (t.toNat : Int)
  | .inr (.inl (t, _)), (.proposal, _, t') => t' = (t.toNat : Int)
  | .inr (.inr (.inl (t, _))), (.toFG, _, t') => t' = (t.toNat : Int)
  | .inr (.inr (.inr (.inl (t, _, _, _, y, ψ, η)))), (.message m, _, t') =>
      t' = (t.toNat : Int) ∧ m.val.val = y.toNat ∧ m.slot = ψ.toNat ∧ m.head = η.toNat
  | .inr (.inr (.inr (.inr (.inl (t, _, _, _, b, _))))), (.block blk, _, t') =>
      t' = (t.toNat : Int) ∧ blk.root = b.toNat
  | .inr (.inr (.inr (.inr (.inr (t, _))))), (.restart, _, t') => t' = (t.toNat : Int)
  | _, _ => False

/-- **What the caller keeps**, for the call `c` of the validator `self` inside `U`, read as the call
`x` of the abstract specification from the state `s`: the time is not before that of the call
before, and the call obeys the call law of the abstract specification (`CallOK`); the validator
passed is `self`, and the permission passed is the vote permission of the slot; and for
`ac_on_block`, the concrete state that replaces the part of `Σ` and the metadata of the blocks is in
the abstraction relation with the AC state as it is and the frame of the call. -/
@[expose] public def ACLawful {sp : AC.ACParams} (self : Fin sp.n) (U : Set (acOf sp).Blk)
    (s : ACFrameState sp) (c : ACCall) (x : ACInput sp) : Prop :=
  s.2.2 ≤ x.2.2 ∧ (acOf sp).CallOK U s.2.1 x.2.2 x.1 x.2.1 ∧
  match c with
  | .inl (_, σ, v, pm) =>
      v.toNat = self.val ∧ s.1.mayVote σ.toNat = decide (pm ≠ 0#64)
  | .inr (.inr (.inr (.inl (_, σ, v, pm, _, _, _)))) =>
      v.toNat = self.val ∧ s.1.mayVote σ.toNat = decide (pm ≠ 0#64)
  | .inr (.inr (.inr (.inr (.inl (_, σ, v, pm, _, X))))) =>
      v.toNat = self.val ∧ s.1.mayVote σ.toNat = decide (pm ≠ 0#64) ∧
      AbsACFrame sp X.bytes (s.1, x.2.1, x.2.2)
  | _ => True

/-- The messages a call of the abstract specification emits are what a procedure that can vote
returned: none (`r` is 1), or the vote of `self` in the slot `σ` for the root `h` (`r` is 2). -/
@[expose] public def VoteResult {sp : AC.ACParams} (self : Fin sp.n) (σ r h : BitVec 64)
    (em : List (acOf sp).Em) : Prop :=
  (r = 1#64 ∧ em.map (fun e => e.msg) = []) ∨
  (r = 2#64 ∧ em.map (fun e => e.msg) = [⟨self, σ.toNat, h.toNat⟩])

/-- The result of the call `x` of the abstract specification by `self` from the state `s` is what
the procedure of the call `c` returned in `rax` (`r`), in `rdx` (`h`) and in its output (`W`). The
calls that can vote return the vote they emit (`VoteResult`); `ac_proposal` returns no proposal
(`r` is 1), or the root of the parent and the payload (`r` is 2); `ac_to_fg` returns no block (`r`
is 1), or the root of the block (`r` is 2); `ac_restart` returns 1 and emits nothing. -/
@[expose] public def ACResultOf {sp : AC.ACParams} (self : Fin sp.n) (s : ACFrameState sp)
    (c : ACCall) (x : ACInput sp) (r h : BitVec 64) (W : List UInt8) : Prop :=
  match c with
  | .inl (_, σ, _, _) => VoteResult self σ r h ((acOf sp).step self s.1 x.2.1 x.2.2 x.1).2
  | .inr (.inl _) =>
      (r = 1#64 ∧ (AC.acProposal sp s.1 x.2.1 x.2.2).2 = none) ∨
      (r = 2#64 ∧ ∃ dh pl, (AC.acProposal sp s.1 x.2.1 x.2.2).2 = some (dh, pl) ∧
        dh.head.root = h.toNat ∧ absPayloadOutput sp.n W = pl)
  | .inr (.inr (.inl _)) =>
      (r = 1#64 ∧ (AC.acToFG sp s.1 x.2.1 x.2.2).2 = none) ∨
      (r = 2#64 ∧ ∃ blk, (AC.acToFG sp s.1 x.2.1 x.2.2).2 = some blk ∧ blk.root = h.toNat)
  | .inr (.inr (.inr (.inl (_, σ, _, _, _, _, _)))) =>
      VoteResult self σ r h ((acOf sp).step self s.1 x.2.1 x.2.2 x.1).2
  | .inr (.inr (.inr (.inr (.inl (_, σ, _, _, _, _))))) =>
      VoteResult self σ r h ((acOf sp).step self s.1 x.2.1 x.2.2 x.1).2
  | .inr (.inr (.inr (.inr (.inr _)))) =>
      r = 1#64 ∧ ((acOf sp).step self s.1 x.2.1 x.2.2 x.1).2 = []

/-! ## Forward simulation -/

/-- A concrete state that is in the abstraction relation with a store has a block with the root of
`F`. -/
private theorem hasF {P : Params} {ACP : Type} {B : List UInt8} {st : Store P ACP}
    (hS : Abs B st) : ∃ i, i < blockCount B ∧ blockRoot B i = rootF B :=
  (hS.roots (rootF B)).1 (by rw [hS.finalized.1, hS.finalized.2]; rfl)

/-- **Forward simulation, for the AC alone.** For parameters `sp` of the abstract specification
whose number of validators `n` is at most `validatorLimit`, whose `k` is at most `lockWindowLimit`
and whose `Δ`, `c`, `committeeSize`, genesis root and `deepDepth` fit in 64 bits, a concrete state
`B` that satisfies the representation invariant, and every state `s` of the abstract side (an AC
state with the frame and the time of the call before) that `B` is in the abstraction relation with
(`AbsACFrame`): every transition of the concrete side from `B`, to a concrete state `B'` with the
values `r` and `h` and the output `W`, keeps the representation invariant, and

- either it is accepted (`r` is not 0), and then the arguments have an abstract value, and for every
  validator `self`, every set `U` of blocks and every call `x` of the abstract specification, with
  its frame and its time, that fits the arguments (`ACInputOf`) and for which the caller keeps what
  it must (`ACLawful`), there is a state `q` with the frame and the time of `x` such that the call
  is a step `ACInterface.CallStep` of `self` inside `U` from `s` to `q`, its result is what the
  procedure returned (`ACResultOf`), and `B'` is in the abstraction relation with `q`;
- or it is rejected (`r` is 0), and `B'` is in the abstraction relation with `s`.

The hypotheses are among those of the specifications of the six procedures and what the caller
keeps: the bounds on the parameters, kraken's assumption on the placement of the six programs
(`WellFormedLayout`), the representation invariant, the abstraction relation, and, for each call of
the abstract specification, `ACLawful`. -/
public theorem acTransition_refines (sp : AC.ACParams) (hn : sp.n ≤ validatorLimit)
    (hΔ : sp.Δ < 2 ^ 64) (hk : sp.k ≤ lockWindowLimit) (hcm : sp.committeeSize < 2 ^ 64)
    (hcc : sp.c < 2 ^ 64) (hg : sp.genesisRoot < 2 ^ 64)
    (hD : ∀ D, sp.deepDepth = some D → D < 2 ^ 64)
    [WellFormedLayout (tickProg sp)] [WellFormedLayout (proposalProg sp)]
    [WellFormedLayout (toFGProg sp)] [WellFormedLayout (messageProg sp)]
    [WellFormedLayout (blockProg sp)] [WellFormedLayout (restartProg sp)]
    (B B' : ConcreteState) (c : ACCall) (r h : BitVec 64) (W : List UInt8) (s : ACFrameState sp)
    (hI : InvNode sp.n B.bytes) (hA : AbsACFrame sp B.bytes s)
    (ht : ACTransition sp B c B' r h W) :
    InvNode sp.n B'.bytes ∧
    ((r ≠ 0#64 ∧ ACHasValue sp.n c ∧
        ∀ (self : Fin sp.n) (U : Set (acOf sp).Blk) (x : ACInput sp),
          ACInputOf c x → ACLawful self U s c x →
          ∃ q : ACFrameState sp, q.2 = x.2 ∧ (acOf sp).CallStep self U s x.1 q ∧
            ACResultOf self s c x r h W ∧ AbsACFrame sp B'.bytes q) ∨
     (r = 0#64 ∧ AbsACFrame sp B'.bytes s)) := by
  have h10 : (1#64 : BitVec 64) ≠ 0#64 := by decide
  have h20 : (2#64 : BitVec 64) ≠ 0#64 := by decide
  obtain ⟨A, Φ, t₀⟩ := s
  obtain ⟨st, hS, hM, hAC, hΦ⟩ := hA
  dsimp only at hAC hΦ
  subst hΦ
  rcases c with ⟨t, σ, v, pm⟩ | ⟨t, σ⟩ | ⟨t, σ⟩ | ⟨t, σ, v, pm, y, ψ, η⟩ | ⟨t, σ, v, pm, b, X⟩ |
    ⟨t, σ⟩
  · -- `ac_on_tick`
    obtain ⟨⟨p, ra, R, d, d', k, hout, hcall, hargs, hrun, hload, hr, hh⟩, rfl⟩ := ht
    obtain ⟨B₁, hret, hI', hval⟩ := post_of_run hout hrun
      (acOnTick_value sp hn hΔ hk hcm hcc hg B p t σ v pm ra R (hasF hS)) ⟨hcall, hargs, hI⟩
    have hB := bytes_of_ret hret B₁.size hload
    rw [hB] at hI'
    refine ⟨hI', ?_⟩
    by_cases hr0 : r = 0#64
    · refine .inr ⟨hr0, ?_⟩
      rcases hval with ⟨-, hBB, -⟩ | ⟨_, e, -, (hx | hx)⟩
      · rw [← hB, hBB]; exact ⟨st, hS, hM, hAC, rfl⟩
      · rw [← hr, hx.1] at hr0; exact absurd hr0 h10
      · rw [← hr, hx.1] at hr0; exact absurd hr0 h20
    have hv : v.toNat < sp.n := by
      rcases hval with ⟨hax, -⟩ | ⟨hv, -⟩
      · exact absurd (hr.symm.trans hax) hr0
      · exact hv
    refine .inl ⟨hr0, hv, fun self U x hx hlaw => ?_⟩
    obtain ⟨call, Φ', t'⟩ := x
    obtain ⟨hle, hok, hself, hmv⟩ := hlaw
    cases call <;> try exact absurd hx id
    obtain rfl : t' = (t.toNat : Int) := hx
    obtain rfl : Φ' = Store.toFrame st := hok.2
    obtain rfl : (⟨v.toNat, hv⟩ : Fin sp.n) = self := Fin.ext hself
    obtain ⟨B₂, hret₂, -, hcase, -⟩ := post_of_run hout hrun
      (acOnTick_spec sp hn hΔ hk hcm hcc hg B st A p t σ v pm ra R)
      ⟨hcall, hargs, hI, hS, hM, hAC, hmv⟩
    have hB₂ := bytes_of_ret hret₂ B₂.size hload
    rw [hB₂, hr, hh] at hcase
    rcases hcase with ⟨hax, -⟩ | ⟨_, hS', hM', -, hAC', hres⟩
    · exact absurd hax hr0
    · exact ⟨(_, _, _), rfl, ⟨hle, hok, rfl⟩, hres, st, hS', hM', hAC', rfl⟩
  · -- `ac_proposal`
    obtain ⟨p, o, W₀, ra, R, d, d', k, hout, hcall, hargs, hlen, hrun, hload, hr, hh, hloadW⟩ :=
      ht
    obtain ⟨B₁, W₁, hW₁, hret, hI', hcase, -⟩ := post_of_run hout hrun
      (acProposal_spec sp hn hΔ hk hcm B W₀ st A p o t σ ra R)
      ⟨hcall, hargs, hlen, hI, hS, hM, hAC⟩
    have hB := bytes_of_ret hret B₁.size hload
    have hWW : W₁ = W := by
      obtain ⟨-, -, -, hmem⟩ := hret
      rw [sep_comm_l (Reserve _ _), sep_comm_l (Owned _ _), sep_comm_l (Reserve _ _),
        sep_comm_l (Owned _ _), sep_comm_l (Eq (B₁.bytes.At p))] at hmem
      exact Option.some.inj
        ((Mem.loadBytes_sep _ _ payloadBytes _ _ hmem hW₁ (by decide)).symm.trans hloadW)
    rw [hB, hr, hh, hWW] at hcase
    rw [hB] at hI'
    refine ⟨hI', ?_⟩
    rcases hcase with ⟨hax, hBB, -⟩ | ⟨hS', hM', -, hAC', hres⟩
    · refine .inr ⟨hax, ?_⟩
      rw [← hB, hBB]; exact ⟨st, hS, hM, hAC, rfl⟩
    have hr0 : r ≠ 0#64 := by
      rcases hres with ⟨hx, -⟩ | ⟨hx, -⟩ <;> rw [hx]
      · exact h10
      · exact h20
    refine .inl ⟨hr0, trivial, fun self U x hx hlaw => ?_⟩
    obtain ⟨call, Φ', t'⟩ := x
    obtain ⟨hle, hok, -⟩ := hlaw
    cases call <;> try exact absurd hx id
    obtain rfl : t' = (t.toNat : Int) := hx
    obtain rfl : Φ' = Store.toFrame st := hok.2
    refine ⟨(_, _, _), rfl, ⟨hle, hok, rfl⟩, ?_, st, hS', hM', hAC', rfl⟩
    rcases hres with ⟨hx, -, hnone⟩ | ⟨hx, hsome⟩
    · exact .inl ⟨hx, hnone⟩
    · exact .inr ⟨hx, hsome⟩
  · -- `ac_to_fg`
    obtain ⟨⟨p, ra, R, d, d', k, hout, hcall, hargs, hrun, hload, hr, hh⟩, rfl⟩ := ht
    obtain ⟨B₁, hret, hI', hcase, -⟩ := post_of_run hout hrun
      (acToFG_spec sp hn hΔ hk hg hD B st A p t σ ra R) ⟨hcall, hargs, hI, hS, hM, hAC⟩
    have hB := bytes_of_ret hret B₁.size hload
    rw [hB, hr, hh] at hcase
    rw [hB] at hI'
    refine ⟨hI', ?_⟩
    rcases hcase with ⟨hax, hBB⟩ | ⟨hS', hM', -, hAC', hres⟩
    · refine .inr ⟨hax, ?_⟩
      rw [← hB, hBB]; exact ⟨st, hS, hM, hAC, rfl⟩
    have hr0 : r ≠ 0#64 := by
      rcases hres with ⟨hx, -⟩ | ⟨hx, -⟩ <;> rw [hx]
      · exact h10
      · exact h20
    refine .inl ⟨hr0, trivial, fun self U x hx hlaw => ?_⟩
    obtain ⟨call, Φ', t'⟩ := x
    obtain ⟨hle, hok, -⟩ := hlaw
    cases call <;> try exact absurd hx id
    obtain rfl : t' = (t.toNat : Int) := hx
    obtain rfl : Φ' = Store.toFrame st := hok.2
    exact ⟨(_, _, _), rfl, ⟨hle, hok, rfl⟩, hres, st, hS', hM', hAC', rfl⟩
  · -- `ac_on_message`
    obtain ⟨⟨p, ra, R, d, d', k, hout, hcall, hargs, hrun, hload, hr, hh⟩, rfl⟩ := ht
    obtain ⟨B₁, hret, hI', hval⟩ := post_of_run hout hrun
      (acOnMessage_value sp hn hΔ hk hcm hcc B p t σ v pm y ψ η ra R (hasF hS))
      ⟨hcall, hargs, hI⟩
    have hB := bytes_of_ret hret B₁.size hload
    rw [hB] at hI'
    refine ⟨hI', ?_⟩
    by_cases hr0 : r = 0#64
    · refine .inr ⟨hr0, ?_⟩
      rcases hval with ⟨-, hBB, -⟩ | ⟨_, _, e, -, (hx | hx)⟩
      · rw [← hB, hBB]; exact ⟨st, hS, hM, hAC, rfl⟩
      · rw [← hr, hx.1] at hr0; exact absurd hr0 h10
      · rw [← hr, hx.1] at hr0; exact absurd hr0 h20
    have hvy : v.toNat < sp.n ∧ y.toNat < sp.n := by
      rcases hval with ⟨hax, -⟩ | ⟨hv, hy, -⟩
      · exact absurd (hr.symm.trans hax) hr0
      · exact ⟨hv, hy⟩
    refine .inl ⟨hr0, hvy, fun self U x hx hlaw => ?_⟩
    obtain ⟨call, Φ', t'⟩ := x
    obtain ⟨hle, hok, hself, hmv⟩ := hlaw
    cases call <;> try exact absurd hx id
    rename_i m
    obtain ⟨rfl, hm1, hm2, hm3⟩ : t' = (t.toNat : Int) ∧ m.val.val = y.toNat ∧
      m.slot = ψ.toNat ∧ m.head = η.toNat := hx
    obtain rfl : Φ' = Store.toFrame st := hok.2.1
    obtain rfl : (⟨v.toNat, hvy.1⟩ : Fin sp.n) = self := Fin.ext hself
    obtain rfl : (⟨⟨y.toNat, hvy.2⟩, ψ.toNat, η.toNat⟩ : AC.Vote sp.n) = m := by
      obtain ⟨⟨mv, hmv⟩, ms, mh⟩ := m
      dsimp only at hm1 hm2 hm3
      subst hm1 hm2 hm3
      rfl
    obtain ⟨B₂, hret₂, -, hcase, -⟩ := post_of_run hout hrun
      (acOnMessage_spec sp hn hΔ hk hcm hcc B st A p t σ v pm y ψ η ra R)
      ⟨hcall, hargs, hI, hS, hM, hAC, hmv⟩
    have hB₂ := bytes_of_ret hret₂ B₂.size hload
    rw [hB₂, hr, hh] at hcase
    rcases hcase with ⟨hax, -⟩ | ⟨_, _, hS', hM', -, hAC', hres⟩
    · exact absurd hax hr0
    · exact ⟨(_, _, _), rfl, ⟨hle, hok, rfl⟩, hres, st, hS', hM', hAC', rfl⟩
  · -- `ac_on_block`
    obtain ⟨-, hIX, ⟨s₁, st₁, hS₁, -⟩, M, ⟨p, ra, R, d, d', k, hout, hcall, hargs, hrun, hload,
      hr, hh⟩, rfl, rfl⟩ := ht
    obtain ⟨B₁, hret, hI', hval⟩ := post_of_run hout hrun
      (acOnBlock_value sp hn hΔ hk hcm hcc X p t σ v pm b ra R (hasF hS₁)) ⟨hcall, hargs, hIX⟩
    have hB := bytes_of_ret hret B₁.size hload
    rw [hB] at hI'
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]
      exact ⟨hI, .inr ⟨hr0, st, hS, hM, hAC, rfl⟩⟩
    rw [ite_eq_right hr0]
    have hv : v.toNat < sp.n := by
      rcases hval with ⟨hax, -⟩ | ⟨hv, -⟩
      · exact absurd (hr.symm.trans hax) hr0
      · exact hv
    refine ⟨hI', .inl ⟨hr0, hv, fun self U x hx hlaw => ?_⟩⟩
    obtain ⟨call, Φ', t'⟩ := x
    obtain ⟨hle, hok, hself, hmv, st₂, hS₂, hM₂, hAC₂, hΦ₂⟩ := hlaw
    cases call <;> try exact absurd hx id
    rename_i blk
    obtain ⟨rfl, hroot⟩ : t' = (t.toNat : Int) ∧ blk.root = b.toNat := hx
    dsimp only at hAC₂ hΦ₂
    subst hΦ₂
    obtain rfl : (⟨v.toNat, hv⟩ : Fin sp.n) = self := Fin.ext hself
    obtain ⟨B₂, hret₂, -, hcase, -⟩ := post_of_run hout hrun
      (acOnBlock_spec sp hn hΔ hk hcm hcc X st₂ A p t σ v pm b ra R)
      ⟨hcall, hargs, hIX, hS₂, hM₂, hAC₂, hmv⟩
    have hB₂ := bytes_of_ret hret₂ B₂.size hload
    rw [hB₂, hr, hh] at hcase
    rcases hcase with ⟨hax, -⟩ | ⟨_, hall⟩
    · exact absurd hax hr0
    · obtain ⟨hS', hM', -, hAC', hres⟩ := hall blk hroot
      exact ⟨(_, _, _), rfl, ⟨hle, hok, rfl⟩, hres, st₂, hS', hM', hAC', rfl⟩
  · -- `ac_restart`
    obtain ⟨⟨p, ra, R, d, d', k, hout, hcall, hargs, hrun, hload, hr⟩, rfl, rfl⟩ := ht
    have spec := fun self : Fin sp.n => post_of_run hout hrun
      (acRestart_spec sp hn hΔ hk hg B st A self p t σ ra R) ⟨hcall, hargs, hI, hS, hM, hAC⟩
    obtain ⟨B₁, hret, hI', hcase, -⟩ := spec ⟨0, sp.toParams.hn⟩
    have hB := bytes_of_ret hret B₁.size hload
    rw [hB, hr] at hcase
    rw [hB] at hI'
    refine ⟨hI', ?_⟩
    rcases hcase with ⟨hax, hBB⟩ | ⟨hax, -⟩
    · refine .inr ⟨hax, ?_⟩
      rw [← hB, hBB]; exact ⟨st, hS, hM, hAC, rfl⟩
    refine .inl ⟨by rw [hax]; exact h10, trivial, fun self U x hx hlaw => ?_⟩
    obtain ⟨call, Φ', t'⟩ := x
    obtain ⟨hle, hok, -⟩ := hlaw
    cases call <;> try exact absurd hx id
    obtain rfl : t' = (t.toNat : Int) := hx
    obtain rfl : Φ' = Store.toFrame st := hok.2
    obtain ⟨B₂, hret₂, -, hcase₂, -⟩ := spec self
    have hB₂ := bytes_of_ret hret₂ B₂.size hload
    rw [hB₂, hr] at hcase₂
    rcases hcase₂ with ⟨hax₂, -⟩ | ⟨hax₂, hS', hM', -, hAC', hem⟩
    · rw [hax] at hax₂; exact absurd hax₂ h10
    · exact ⟨(_, _, _), rfl, ⟨hle, hok, rfl⟩, ⟨hax₂, hem⟩, st, hS', hM', hAC', rfl⟩

/-! ## Trace inclusion -/

/-- A finite sequence of transitions of the concrete side. `ACRun sp B l B'`: the calls `l`, each
given by its arguments, the values it returned in `rax` and `rdx` and its output, lead in order from
a concrete state with contents `B` to one with contents `B'`, each call starting from the concrete
state the one before left. -/
@[expose] public def ACRun (sp : AC.ACParams) [Layout (tickProg sp)] [Layout (proposalProg sp)]
    [Layout (toFGProg sp)] [Layout (messageProg sp)] [Layout (blockProg sp)]
    [Layout (restartProg sp)] (B : ConcreteState) :
    List (ACCall × BitVec 64 × BitVec 64 × List UInt8) → ConcreteState → Prop
  | [], B' => B = B'
  | (c, r, h, W) :: l, B' => ∃ M, ACTransition sp B c M r h W ∧ ACRun sp M l B'

/-- The accepted calls of a sequence of calls of the AC: those that returned a value other than 0 in
`rax`, in order. -/
@[expose] public def acAccepted (l : List (ACCall × BitVec 64 × BitVec 64 × List UInt8)) :
    List (ACCall × BitVec 64 × BitVec 64 × List UInt8) :=
  l.filter fun e => e.2.1 ≠ 0#64

/-- The initial state of the abstract side: the initial AC state, with the frame of the initial
store, whose only block is genesis with the genesis payload of the AC, and the time 0. -/
@[expose] public noncomputable def acInitial (sp : AC.ACParams) : ACFrameState sp :=
  ((acOf sp).initial, Store.toFrame (Store.init (acOf sp).genesisPayload), 0)

/-- The state of the abstract side after the call `x` of `self` from the state `s`: the AC state the
call returns, with the frame and the time of the call. -/
@[expose] public noncomputable def acAfter {sp : AC.ACParams} (self : Fin sp.n)
    (s : ACFrameState sp) (x : ACInput sp) : ACFrameState sp :=
  (((acOf sp).step self s.1 x.2.1 x.2.2 x.1).1, x.2.1, x.2.2)

/-- **What the caller keeps along a sequence.** `ACKept self U s l xs`: for each of the calls `l` in
order, read as the call of the abstract specification `xs` gives for it, the caller keeps what it
must (`ACLawful`) at the state of the abstract side the calls before lead to from `s`. -/
@[expose] public def ACKept {sp : AC.ACParams} (self : Fin sp.n) (U : Set (acOf sp).Blk) :
    ACFrameState sp → List (ACCall × BitVec 64 × BitVec 64 × List UInt8) → List (ACInput sp) →
      Prop
  | _, [], [] => True
  | s, (c, _) :: l, x :: xs => ACLawful self U s c x ∧ ACKept self U (acAfter self s x) l xs
  | _, _, _ => False

/-- `ACSteps self U s l xs s'`: steps `ACInterface.CallStep` of the validator `self` inside `U` lead
from the state `s` to the state `s'`, one for each of the calls `l` in order, by the call of the
abstract specification `xs` gives for it, with its frame and its time and with the result the
procedure returned (`ACResultOf`). -/
@[expose] public def ACSteps {sp : AC.ACParams} (self : Fin sp.n) (U : Set (acOf sp).Blk) :
    ACFrameState sp → List (ACCall × BitVec 64 × BitVec 64 × List UInt8) → List (ACInput sp) →
      ACFrameState sp → Prop
  | s, [], [], s' => s = s'
  | s, (c, r, h, W) :: l, x :: xs, s' =>
      ∃ q, q.2 = x.2 ∧ (acOf sp).CallStep self U s x.1 q ∧ ACResultOf self s c x r h W ∧
        ACSteps self U q l xs s'
  | _, _, _, _ => False

/-- The trace inclusion, from any concrete state that satisfies the representation invariant and any
state of the abstract side it is in the abstraction relation with. -/
private theorem acRun_from (sp : AC.ACParams) (hn : sp.n ≤ validatorLimit)
    (hΔ : sp.Δ < 2 ^ 64) (hk : sp.k ≤ lockWindowLimit) (hcm : sp.committeeSize < 2 ^ 64)
    (hcc : sp.c < 2 ^ 64) (hg : sp.genesisRoot < 2 ^ 64)
    (hD : ∀ D, sp.deepDepth = some D → D < 2 ^ 64)
    [WellFormedLayout (tickProg sp)] [WellFormedLayout (proposalProg sp)]
    [WellFormedLayout (toFGProg sp)] [WellFormedLayout (messageProg sp)]
    [WellFormedLayout (blockProg sp)] [WellFormedLayout (restartProg sp)]
    (self : Fin sp.n) (U : Set (acOf sp).Blk) :
    ∀ (l : List (ACCall × BitVec 64 × BitVec 64 × List UInt8)) (B B' : ConcreteState)
      (s : ACFrameState sp) (xs : List (ACInput sp)),
      InvNode sp.n B.bytes → AbsACFrame sp B.bytes s → ACRun sp B l B' →
      List.Forall₂ (fun e x => ACInputOf e.1 x) (acAccepted l) xs →
      ACKept self U s (acAccepted l) xs →
      (∀ e ∈ acAccepted l, ACHasValue sp.n e.1) ∧
      ∃ s', ACSteps self U s (acAccepted l) xs s' ∧ AbsACFrame sp B'.bytes s'
  | [], B, B', s, xs, _, hA, h, hx, _ => by
    obtain rfl : B = B' := h
    cases hx
    exact ⟨fun _ h => absurd h List.not_mem_nil, s, rfl, hA⟩
  | (c, r, h, W) :: l, B, B', s, xs, hI, hA, ⟨M, ht, hrun⟩, hx, hkept => by
    obtain ⟨hM, ⟨hr, hval, hstep⟩ | ⟨hr, hsame⟩⟩ :=
      acTransition_refines sp hn hΔ hk hcm hcc hg hD B M c r h W s hI hA ht
    · -- an accepted call: one step
      have e : acAccepted ((c, r, h, W) :: l) = (c, r, h, W) :: acAccepted l :=
        List.filter_cons_of_pos (decide_eq_true hr)
      rw [e] at hx hkept ⊢
      obtain _ | @⟨_, x, _, xs, hx, hxs⟩ := hx
      obtain ⟨hlaw, hkept⟩ := hkept
      obtain ⟨⟨q₁, q₂⟩, hq₂, hcall, hres, hA₁⟩ := hstep self U x hx hlaw
      obtain rfl : q₂ = x.2 := hq₂
      obtain rfl : q₁ = ((acOf sp).step self s.1 x.2.1 x.2.2 x.1).1 := hcall.2.2
      obtain ⟨hvals, s', hsteps, hA'⟩ :=
        acRun_from sp hn hΔ hk hcm hcc hg hD self U l M B' (acAfter self s x) xs hM hA₁ hrun hxs
          hkept
      exact ⟨List.forall_mem_cons.2 ⟨hval, hvals⟩, s', ⟨_, rfl, hcall, hres, hsteps⟩, hA'⟩
    · -- a rejected call: no step
      have e : acAccepted ((c, r, h, W) :: l) = acAccepted l :=
        List.filter_cons_of_neg (by simp [hr])
      rw [e] at hx hkept ⊢
      exact acRun_from sp hn hΔ hk hcm hcc hg hD self U l M B' s xs hM hsame hrun hx hkept

/-- Steps of the abstract side keep a state reachable. -/
private theorem reachable_of_steps {sp : AC.ACParams} (self : Fin sp.n) (U : Set (acOf sp).Blk) :
    ∀ (l : List (ACCall × BitVec 64 × BitVec 64 × List UInt8)) (xs : List (ACInput sp))
      (s s' : ACFrameState sp), ACSteps self U s l xs s' →
      (acOf sp).ReachableAt self U s.1 s.2.1 s.2.2 →
      (acOf sp).ReachableAt self U s'.1 s'.2.1 s'.2.2
  | [], [], s, s', h, hs => by
    obtain rfl : s = s' := h
    exact hs
  | [], _ :: _, _, _, h, _ => absurd h id
  | _ :: _, [], _, _, h, _ => absurd h id
  | (c, r, h, W) :: l, x :: xs, s, s', ⟨q, _, ⟨hle, hok, hq⟩, _, hsteps⟩, hs => by
    have hq' := ACInterface.ReachableAtFrom.step x.1 hs hle hok
    rw [← hq] at hq'
    exact reachable_of_steps self U l xs q s' hsteps hq'

/-- The frame of the initial state of the abstract side is an initial frame of the AC
(`ACInterface.InitialFrame`), and it is well formed. -/
public theorem acInitial_frame (sp : AC.ACParams) :
    (acOf sp).InitialFrame (acInitial sp).2.1 ∧ FrameOK (acInitial sp).2.1 := by
  let G : (acOf sp).Blk := sp.toParams.genesisBlock (acOf sp).genesisPayload
  have hmem : ∀ X : (acOf sp).Blk, X ∈ (acInitial sp).2.1.tree ↔ X = G := fun X => by
    constructor
    · rintro ⟨hX, -⟩
      have hX' : (if X.root = sp.toParams.genesisRoot then some G else none) = some X := hX
      by_cases hr : X.root = sp.toParams.genesisRoot
      · rw [ite_eq_left hr] at hX'; exact (Option.some.inj hX').symm
      · rw [ite_eq_right hr] at hX'; exact absurd hX' (by simp)
    · rintro rfl
      refine ⟨?_, Relation.ReflTransGen.refl⟩
      show (if sp.toParams.genesisRoot = sp.toParams.genesisRoot then some G else none) = some G
      rw [ite_eq_left rfl]
  have htree : (acInitial sp).2.1.tree = {G} := Set.ext fun X => (hmem X).trans Iff.rfl
  refine ⟨⟨htree, rfl, rfl, rfl, rfl⟩, ?_, ?_, ⟨(hmem G).2 rfl, fun C hC => ?_⟩, fun X hX => ?_⟩
  · rw [htree]; exact Set.finite_singleton _
  · rw [htree]
    refine ⟨Set.injOn_singleton _ _, fun X hX C hC hp => ?_⟩
    obtain rfl : C = G := hC
    exact absurd hp (by simp [G, Params.genesisBlock])
  · obtain rfl : C = G := (hmem C).1 hC
    exact Relation.ReflTransGen.refl
  · exact ⟨hX.1, hX.2.1⟩

/-- **The initial concrete state is in the abstraction relation** with the initial AC state and the
frame of the initial store. -/
private theorem AbsACFrame_init (sp : AC.ACParams) (hn : sp.n ≤ validatorLimit)
    (hg : sp.genesisRoot < 2 ^ 64) :
    AbsACFrame sp (initBytes sp.genesisRoot) (acInitial sp) :=
  have h := AbsNode_init sp hn hg
  ⟨_, h.store, h.metadata, h.ac, rfl⟩

/-- **Trace inclusion, for the AC alone.** For parameters `sp` of the abstract specification within
the bounds of `acTransition_refines`, a validator `self` and a set `U` of blocks that has the
genesis block: for every finite sequence `l` of transitions of the concrete side — calls of the six
procedures in any order — that starts from the initial concrete state and ends in a concrete state
`B`, and for every list `xs` that chooses, for each accepted call in order, a call of the abstract
specification with its frame and its time that fits its arguments (`ACInputOf`), such that the
caller keeps what it must in every accepted call (`ACKept`): every accepted call has arguments with
an abstract value, and there is a sequence of steps `ACInterface.CallStep` of `self` inside `U` from
the initial AC state with the initial frame (`acInitial`), one for each accepted call in order, by
the call chosen and with the result the procedure returned (`ACSteps`); `B` is in the abstraction
relation with the last state, and the last state is reachable (`ACInterface.ReachableAt`).

The hypotheses are those of `acTransition_refines` that do not concern one call, that `U` has the
genesis block, which `ACInterface.ReachableAt` asks of the initial frame, and what the caller keeps
(`ACKept`), which includes that the same validator is passed in every call. The accepted calls are
known to have an abstract value only along a sequence in which the caller keeps what it must: the
forward simulation needs the abstraction relation before each call. -/
public theorem acRun_refines (sp : AC.ACParams) (hn : sp.n ≤ validatorLimit)
    (hΔ : sp.Δ < 2 ^ 64) (hk : sp.k ≤ lockWindowLimit) (hcm : sp.committeeSize < 2 ^ 64)
    (hcc : sp.c < 2 ^ 64) (hg : sp.genesisRoot < 2 ^ 64)
    (hD : ∀ D, sp.deepDepth = some D → D < 2 ^ 64)
    [WellFormedLayout (tickProg sp)] [WellFormedLayout (proposalProg sp)]
    [WellFormedLayout (toFGProg sp)] [WellFormedLayout (messageProg sp)]
    [WellFormedLayout (blockProg sp)] [WellFormedLayout (restartProg sp)]
    (self : Fin sp.n) (U : Set (acOf sp).Blk) (B : ConcreteState)
    (l : List (ACCall × BitVec 64 × BitVec 64 × List UInt8))
    (h : ACRun sp (initState sp.genesisRoot) l B) (hU : (acInitial sp).2.1.tree ⊆ U)
    (xs : List (ACInput sp))
    (hx : List.Forall₂ (fun e x => ACInputOf e.1 x) (acAccepted l) xs)
    (hkept : ACKept self U (acInitial sp) (acAccepted l) xs) :
    (∀ e ∈ acAccepted l, ACHasValue sp.n e.1) ∧
    ∃ s, ACSteps self U (acInitial sp) (acAccepted l) xs s ∧ AbsACFrame sp B.bytes s ∧
      (acOf sp).ReachableAt self U s.1 s.2.1 s.2.2 := by
  obtain ⟨hvals, s, hsteps, hA⟩ :=
    acRun_from sp hn hΔ hk hcm hcc hg hD self U l (initState sp.genesisRoot) B (acInitial sp) xs
      (InvNode_init _ _) (AbsACFrame_init sp hn hg) h hx hkept
  exact ⟨hvals, s, hsteps, hA, reachable_of_steps self U _ xs _ s hsteps
    (.init _ (acInitial_frame sp).1 ⟨(acInitial_frame sp).2, hU⟩)⟩

end GoldilocksAsm
