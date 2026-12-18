module

-- The layout of the memory, and the assembly.
public import GoldilocksAsm.Common.Layout
public import GoldilocksAsm.Common.Program
public import GoldilocksAsm.Common.Ac.Program
public import GoldilocksAsm.OnAttestation.Program
public import GoldilocksAsm.OnBlock.Program
public import GoldilocksAsm.ToFrame.Program
public import GoldilocksAsm.NodeOnAttestation.Program
public import GoldilocksAsm.Attest.Program
public import GoldilocksAsm.AcRestart.Program
public import GoldilocksAsm.NodeRestart.Program
public import GoldilocksAsm.Common.Ac.Call
public import GoldilocksAsm.AcOnTick.Program
public import GoldilocksAsm.AcProposal.Program
public import GoldilocksAsm.AcToFG.Program
public import GoldilocksAsm.AcOnMessage.Program
public import GoldilocksAsm.AcOnBlock.Program
public import GoldilocksAsm.MkBlock.Program
public import GoldilocksAsm.NodeOnBlock.Program
public import GoldilocksAsm.NodeOnMessage.Program
public import GoldilocksAsm.NodeOnTick.Program

-- Memory as quadwords, and the x86-64 flags: what the proofs need of the machine.
public import GoldilocksAsm.Common.Machine.Qwords
public import GoldilocksAsm.Common.Machine.Items
public import GoldilocksAsm.Common.Machine.StatusFlags
public import GoldilocksAsm.Common.Machine.TailCall
public import GoldilocksAsm.Common.Machine.Append
public import GoldilocksAsm.Common.Machine.Stores
public import GoldilocksAsm.Common.Machine.KernelDecide

-- A concrete state read as values of the abstract specification.
public import GoldilocksAsm.Common.ConcreteState.Basic
public import GoldilocksAsm.Common.ConcreteState.Abstraction
public import GoldilocksAsm.Common.ConcreteState.Initial
public import GoldilocksAsm.Common.ConcreteState.AbstractValue
public import GoldilocksAsm.Common.ConcreteState.Node
public import GoldilocksAsm.Common.ConcreteState.NodeAbstraction
public import GoldilocksAsm.Common.ConcreteState.NodeRest
public import GoldilocksAsm.Common.ConcreteState.RecordPart
public import GoldilocksAsm.Common.ConcreteState.SigmaPart
public import GoldilocksAsm.Common.ConcreteState.Tree

-- The walk up the tree of a concrete state, which several procedures share.
public import GoldilocksAsm.Common.Machine.Walk

-- The attestation handler.
public import GoldilocksAsm.OnAttestation.Correctness.Symbolic
public import GoldilocksAsm.OnAttestation.Correctness

-- The node handler of an attestation.
public import GoldilocksAsm.NodeOnAttestation.Correctness

-- The block handler: on abstract values, …
public import GoldilocksAsm.Common.BlockArgument
public import GoldilocksAsm.Common.PayloadArgument
public import GoldilocksAsm.OnBlock.Executable
public import GoldilocksAsm.OnBlock.ExecutableSpec
-- … step by step on quadwords, …
public import GoldilocksAsm.OnBlock.Correctness.Model.Checks
public import GoldilocksAsm.OnBlock.Correctness.Model.Start
public import GoldilocksAsm.OnBlock.Correctness.Model.Votes
public import GoldilocksAsm.OnBlock.Correctness.Model.Events
public import GoldilocksAsm.OnBlock.Correctness.Model.Caches
public import GoldilocksAsm.OnBlock.Correctness.Model.Adds
public import GoldilocksAsm.OnBlock.Correctness.Model.Accepted
-- … as the assembly executes it, …
public import GoldilocksAsm.OnBlock.Correctness.Symbolic.Checks
public import GoldilocksAsm.OnBlock.Correctness.Symbolic.Count
public import GoldilocksAsm.OnBlock.Correctness.Symbolic.Start
public import GoldilocksAsm.OnBlock.Correctness.Symbolic.Votes
public import GoldilocksAsm.OnBlock.Correctness.Symbolic.Tally
public import GoldilocksAsm.OnBlock.Correctness.Symbolic.Events
public import GoldilocksAsm.OnBlock.Correctness.Symbolic.Caches
public import GoldilocksAsm.OnBlock.Correctness.Symbolic.Moves
public import GoldilocksAsm.OnBlock.Correctness.Symbolic.Adds
public import GoldilocksAsm.OnBlock.Correctness.Symbolic.Run
-- … read back as an abstract value, and put together.
public import GoldilocksAsm.OnBlock.Correctness.ReadBack.ConcreteState
public import GoldilocksAsm.OnBlock.Correctness.ReadBack.AfterSigma
public import GoldilocksAsm.OnBlock.Correctness.ReadBack.ChainSteps
public import GoldilocksAsm.OnBlock.Correctness.ReadBack.Chain
public import GoldilocksAsm.OnBlock.Correctness.ReadBack.Value
public import GoldilocksAsm.OnBlock.Correctness

-- The FG frame on abstract values.
public import GoldilocksAsm.ToFrame.Executable
public import GoldilocksAsm.ToFrame.ExecutableSpec
public import GoldilocksAsm.ToFrame.Correctness.Model
public import GoldilocksAsm.ToFrame.Correctness.Symbolic
public import GoldilocksAsm.ToFrame.Correctness

-- The restart of the AC on abstract values.
public import GoldilocksAsm.AcRestart.Executable
public import GoldilocksAsm.AcRestart.ExecutableSpec

-- The node handler of a restart on abstract values.
public import GoldilocksAsm.NodeRestart.Executable
public import GoldilocksAsm.NodeRestart.ExecutableSpec

-- The procedures of the two restarts: the checks on the time and the slot, the steps on quadwords,
-- the execution of the assembly, the concrete state read back, and the specifications.
public import GoldilocksAsm.Common.Ac.SlotCheck
public import GoldilocksAsm.AcRestart.Correctness.Model
public import GoldilocksAsm.AcRestart.Correctness.Symbolic
public import GoldilocksAsm.AcRestart.Correctness.ReadBack
public import GoldilocksAsm.AcRestart.Correctness
public import GoldilocksAsm.NodeRestart.Correctness

-- The functions the calls of the AC share, on abstract values.
public import GoldilocksAsm.Common.Ac.Basic
public import GoldilocksAsm.Common.Ac.BasicSpec

-- `ac_to_fg` on abstract values.
public import GoldilocksAsm.AcToFG.Executable
public import GoldilocksAsm.AcToFG.ExecutableSpec

-- The views, the unlocking and the fork choice, on abstract values.
public import GoldilocksAsm.Common.Ac.Head
public import GoldilocksAsm.Common.Ac.HeadSpec

-- `ac_proposal` on abstract values.
public import GoldilocksAsm.AcProposal.Executable
public import GoldilocksAsm.AcProposal.ExecutableSpec

-- The block of a proposal on abstract values.
public import GoldilocksAsm.MkBlock.Executable
public import GoldilocksAsm.MkBlock.ExecutableSpec

-- The voting transition and the optimistic confirmation, on abstract values.
public import GoldilocksAsm.Common.Ac.Vote
public import GoldilocksAsm.Common.Ac.VoteSpec

-- `ac_on_block` on abstract values.
public import GoldilocksAsm.AcOnBlock.Executable
public import GoldilocksAsm.AcOnBlock.ExecutableSpec

-- `ac_on_message` on abstract values.
public import GoldilocksAsm.AcOnMessage.Executable
public import GoldilocksAsm.AcOnMessage.ExecutableSpec

-- `ac_on_tick` on abstract values.
public import GoldilocksAsm.AcOnTick.Executable
public import GoldilocksAsm.AcOnTick.ExecutableSpec

-- The node handler of an AC message on abstract values.
public import GoldilocksAsm.NodeOnMessage.Executable
public import GoldilocksAsm.NodeOnMessage.ExecutableSpec

-- The node handler of a block on abstract values.
public import GoldilocksAsm.NodeOnBlock.Executable
public import GoldilocksAsm.NodeOnBlock.ExecutableSpec

-- The node handler of a tick on abstract values.
public import GoldilocksAsm.NodeOnTick.Executable
public import GoldilocksAsm.NodeOnTick.AttestSpec
public import GoldilocksAsm.NodeOnTick.ExecutableSpec

-- The attestation duty of the FG: one rule for each instruction and the search for the first item,
-- what the record decides and how it reads back, the execution, and the specification.
public import GoldilocksAsm.Common.Machine.Steps
public import GoldilocksAsm.Common.Machine.Scan
public import GoldilocksAsm.Attest.Correctness.Model
public import GoldilocksAsm.Attest.Correctness.ReadBack
public import GoldilocksAsm.Attest.Correctness.Symbolic
public import GoldilocksAsm.Attest.Correctness

-- The subroutines the calls of the AC share: the rules they are proved with, the memory they work
-- with, what they compute, and their execution.
public import GoldilocksAsm.Common.Machine.Operands
public import GoldilocksAsm.Common.Machine.Subroutine
public import GoldilocksAsm.Common.Machine.StackFrame
public import GoldilocksAsm.Common.Machine.Window
public import GoldilocksAsm.Common.Machine.SavedRegisters
public import GoldilocksAsm.Common.Ac.Subroutines.Memory
public import GoldilocksAsm.Common.Ac.Subroutines.Parts
public import GoldilocksAsm.Common.Ac.Subroutines.Table
public import GoldilocksAsm.Common.Ac.Subroutines.Blocks
public import GoldilocksAsm.Common.Ac.Subroutines.BlockTable
public import GoldilocksAsm.Common.Ac.Subroutines.Slot
public import GoldilocksAsm.Common.Ac.Subroutines.SlotReadBack
public import GoldilocksAsm.Common.Ac.Subroutines.SlotStart
public import GoldilocksAsm.Common.Ac.Subroutines.Locks
public import GoldilocksAsm.Common.Ac.Subroutines.LockWrite
public import GoldilocksAsm.Common.Ac.Subroutines.Admit
public import GoldilocksAsm.Common.Ac.Subroutines.AdmitReadBack
public import GoldilocksAsm.Common.Ac.Subroutines.AcCopy
public import GoldilocksAsm.Common.Ac.Subroutines.BlockCopy
public import GoldilocksAsm.Common.Ac.Subroutines.Receipt
public import GoldilocksAsm.Common.Ac.Subroutines.Latest
public import GoldilocksAsm.Common.Ac.Subroutines.StampReadBack
public import GoldilocksAsm.Common.Ac.Subroutines.Unvetoed
public import GoldilocksAsm.Common.Ac.Subroutines.FastLock
public import GoldilocksAsm.Common.Ac.Subroutines.VoteDomain
public import GoldilocksAsm.Common.Ac.Subroutines.FgSource
public import GoldilocksAsm.Common.Ac.Subroutines.Copy
public import GoldilocksAsm.Common.Ac.Subroutines.ViewTable
public import GoldilocksAsm.Common.Ac.Subroutines.Views
public import GoldilocksAsm.Common.Ac.Subroutines.ViewFill
public import GoldilocksAsm.Common.Ac.Subroutines.PoolView
public import GoldilocksAsm.Common.Ac.Subroutines.ViewDeclared
public import GoldilocksAsm.Common.Ac.Subroutines.Unlock
public import GoldilocksAsm.Common.Ac.Subroutines.HeadWalk
public import GoldilocksAsm.Common.Ac.Subroutines.ViewSpec
public import GoldilocksAsm.Common.Ac.Subroutines.VoteDomainSpec
public import GoldilocksAsm.Common.Ac.Subroutines.ViewDeclaredSpec
public import GoldilocksAsm.Common.Ac.Subroutines.Optimistic
public import GoldilocksAsm.Common.Ac.Subroutines.OptimisticSpec
public import GoldilocksAsm.Common.Ac.Subroutines.TryVote
public import GoldilocksAsm.Common.Ac.Subroutines.TryVoteSpec
public import GoldilocksAsm.Common.Ac.Subroutines.Confirmation
public import GoldilocksAsm.Common.Ac.Subroutines.ConfirmationSpec
public import GoldilocksAsm.Common.Ac.Subroutines.CallFrame
public import GoldilocksAsm.Common.Ac.Subroutines.VoteParts

-- The procedure of `ac_to_fg`: its execution and its specification.
public import GoldilocksAsm.AcToFG.Correctness.Symbolic
public import GoldilocksAsm.AcToFG.Correctness

-- The procedure of `ac_proposal`: the payload it writes, its execution and its specification.
public import GoldilocksAsm.AcProposal.Correctness.Model
public import GoldilocksAsm.AcProposal.Correctness.Symbolic
public import GoldilocksAsm.AcProposal.Correctness

-- The procedure of the block of a proposal: what it computes, its execution and its specification.
public import GoldilocksAsm.MkBlock.Correctness.Model
public import GoldilocksAsm.MkBlock.Correctness.Carried
public import GoldilocksAsm.MkBlock.Correctness.Parts
public import GoldilocksAsm.MkBlock.Correctness.Symbolic
public import GoldilocksAsm.MkBlock.Correctness

-- The procedure of `ac_on_block`: its execution and its specification.
public import GoldilocksAsm.AcOnBlock.Correctness.Symbolic
public import GoldilocksAsm.AcOnBlock.Correctness

-- The procedure of `ac_on_message`: its execution and its specification.
public import GoldilocksAsm.AcOnMessage.Correctness.Symbolic
public import GoldilocksAsm.AcOnMessage.Correctness

-- The procedure of the node handler of an AC message: its specification.
public import GoldilocksAsm.NodeOnMessage.Correctness

-- The procedure of `ac_on_tick`: its execution, and its specification.
public import GoldilocksAsm.AcOnTick.Correctness.Symbolic
public import GoldilocksAsm.AcOnTick.Correctness

-- The procedure of the node handler of a block: the parts of its execution, the concrete state
-- after it added a block, read back, its execution, and its specification.
public import GoldilocksAsm.NodeOnBlock.Correctness.Symbolic
public import GoldilocksAsm.NodeOnBlock.Correctness.ReadBack
public import GoldilocksAsm.NodeOnBlock.Correctness.Run
public import GoldilocksAsm.NodeOnBlock.Correctness

-- The procedure of the node handler of a tick: its execution.
public import GoldilocksAsm.NodeOnTick.Correctness.Symbolic
public import GoldilocksAsm.NodeOnTick.Correctness.Run
public import GoldilocksAsm.NodeOnTick.Correctness.Value
public import GoldilocksAsm.NodeOnTick.Correctness.Parts
public import GoldilocksAsm.NodeOnTick.Correctness

-- The refinement, by part of the state: the forward simulation and the trace inclusion.
public import GoldilocksAsm.Refinement.Execution
public import GoldilocksAsm.Refinement.Store
public import GoldilocksAsm.Refinement.StoreRecord
public import GoldilocksAsm.Refinement.Ac
public import GoldilocksAsm.Refinement.Node

/-! # goldilocks-asm

An implementation of the sixteen procedures of one validator of Goldilocks as x86-64 assembly inside
Lean, proved on kraken's semantics to refine the abstract specification. Each procedure has its
total correctness proved; where the definition of the abstract specification cannot be run, the
executable specification of the procedure is proved to agree with it. The refinement is proved in
four stages, each as a forward simulation (one call at a time) and a trace inclusion (along any
finite sequence of calls from the initial concrete state): the FG store alone, the FG store and the
record, the AC alone, and the whole node.

| path | what it holds |
|---|---|
| `Common/` | the layout of the memory (`Layout`), the shorthands of the assembly (`Program`) |
| `Common/` | block arguments and their abstraction function (`BlockArgument`) |
| `Common/` | AC payload arguments and their abstraction function (`PayloadArgument`) |
| `Common/Machine/` | memory as quadwords and items, and the x86-64 flags |
| `Common/Machine/` | runs of stores (`Stores`) and of a part of a program (`Append`, `TailCall`) |
| `Common/Machine/` | the execution of the walk up the tree (`Walk`) |
| `Common/Machine/` | one rule for each instruction (`Steps`), the search for an item (`Scan`) |
| `Common/Machine/` | the rules for any operand, and for the stack (`Operands`) |
| `Common/Machine/` | subroutines inside a program (`Subroutine`), the stack cut (`StackFrame`) |
| `Common/Machine/` | a window of bytes inside other bytes (`Window`) |
| `Common/Machine/` | a decision the kernel alone evaluates, for the labels (`KernelDecide`) |
| `Common/ConcreteState/` | the abstraction function; the representation invariant |
| `Common/ConcreteState/` | the abstraction relation; the initial concrete state |
| `Common/ConcreteState/` | the parts after `Σ`; the abstraction relation with the node state |
| `Common/ConcreteState/` | changes that leave a part (`NodeRest`, `SigmaPart`); the tree (`Tree`) |
| `Common/ConcreteState/` | the invariant and the relation of `Σ` and `Λ` alone (`RecordPart`) |
| `Common/Ac/` | the functions the calls of the AC share (`Basic`, `BasicSpec`) |
| `Common/Ac/` | the views, the unlocking and the fork choice (`Head`, `HeadSpec`) |
| `Common/Ac/` | the voting transition and the optimistic confirmation (`Vote`, `VoteSpec`) |
| `Common/Ac/` | the subroutines the procedures of the calls of the AC share (`Program`) |
| `Common/Ac/` | how a call that can vote starts and ends, and its copies (`Call`) |
| `Common/Ac/` | the execution of the checks on the time and the slot (`SlotCheck`) |
| `Common/Ac/Subroutines/` | the memory of a subroutine (`Memory`), where each one is (`Parts`) |
| `Common/Ac/Subroutines/` | the block table: what it holds (`Table`), filling it (`BlockTable`) |
| `Common/Ac/Subroutines/` | the subroutines that read the blocks (`Blocks`), the locks (`Locks`) |
| `Common/Ac/Subroutines/` | the subroutines that write the locks (`LockWrite`) |
| `Common/Ac/Subroutines/` | the admission of a vote to a pool (`Admit`, `AdmitReadBack`) |
| `Common/Ac/Subroutines/` | the copy of the part of `𝒜` and the way back (`AcCopy`) |
| `Common/Ac/Subroutines/` | the copy of what a block changes and the way back (`BlockCopy`) |
| `Common/Ac/Subroutines/` | the receipt of a block (`Receipt`) |
| `Common/Ac/Subroutines/` | the move of `latest_confirmed` (`Latest`) |
| `Common/Ac/Subroutines/` | the two read on the abstract value (`StampReadBack`) |
| `Common/Ac/Subroutines/` | the blocks no lock vetoes (`Unvetoed`) |
| `Common/Ac/Subroutines/` | a new fast lock (`FastLock`) |
| `Common/Ac/Subroutines/` | the viable tree of the vote domain (`VoteDomain`, `VoteDomainSpec`) |
| `Common/Ac/Subroutines/` | the current slot (`Slot`, `SlotReadBack`) |
| `Common/Ac/Subroutines/` | the block `ac_to_fg` considers (`FgSource`) |
| `Common/Ac/Subroutines/` | the view table: what it holds (`ViewTable`), counting (`Views`) |
| `Common/Ac/Subroutines/` | the view table: writing it (`ViewFill`), from a pool (`PoolView`) |
| `Common/Ac/Subroutines/` | the declared head votes (`ViewDeclared`, `ViewDeclaredSpec`) |
| `Common/Ac/Subroutines/` | the unlocking of the locks against a view (`Unlock`) |
| `Common/Ac/Subroutines/` | the walk to a head through the votes of a view (`HeadWalk`) |
| `Common/Ac/Subroutines/` | the counts of a view table as those of a view (`ViewSpec`) |
| `Common/Ac/Subroutines/` | the optimistic confirmation (`Optimistic`, `OptimisticSpec`) |
| `Common/Ac/Subroutines/` | the voting transition (`TryVote`, `TryVoteSpec`) |
| `Common/Ac/Subroutines/` | the confirmation update (`Confirmation`, `ConfirmationSpec`) |
| `Common/Ac/Subroutines/` | the start and the end of a call that can vote (`CallFrame`) |
| `Common/Ac/Subroutines/` | where the subroutines of such a call are (`VoteParts`) |
| each procedure | the executable specification (`Executable`), that it agrees (`ExecutableSpec`) |
| each procedure | the assembly (`Program`), the total correctness (`Correctness`) |
| `OnAttestation/` | the attestation handler: `Program`, `Correctness` |
| `OnAttestation/` | the execution of the procedure (`Correctness/Symbolic`) |
| `OnBlock/` | the block handler: `Executable`, `ExecutableSpec`, `Program`, `Correctness` |
| `OnBlock/Correctness/Model/` | the block handler step by step on quadwords |
| `OnBlock/Correctness/Symbolic/` | the block handler as the assembly executes it |
| `OnBlock/Correctness/ReadBack/` | the concrete state after an accepted block, read back |
| `Attest/` | the attestation duty of the FG: `Program`, `Correctness` |
| `Attest/Correctness/` | its decisions (`Model`), its execution (`Symbolic`), `ReadBack` |
| `NodeOnAttestation/` | the node handler of an attestation: `Program`, `Correctness` |
| `ToFrame/` | the FG frame: `Executable`, `ExecutableSpec`, `Program`, `Correctness` |
| `ToFrame/Correctness/` | its steps (`Model`), its execution (`Symbolic`) |
| `AcRestart/` | the restart of the AC: `Executable`, `ExecutableSpec`, `Program`, `Correctness` |
| `AcRestart/Correctness/` | its steps (`Model`), its execution (`Symbolic`), `ReadBack` |
| `NodeRestart/` | the node handler of a restart: `Executable`, `ExecutableSpec`, `Program` |
| `NodeRestart/` | its total correctness (`Correctness`) |
| `AcToFG/` | `ac_to_fg`: `Executable`, `ExecutableSpec`, `Program`, `Correctness` |
| `AcToFG/Correctness/` | the execution of the procedure (`Symbolic`) |
| `AcProposal/` | `ac_proposal`: `Executable`, `ExecutableSpec`, `Program`, `Correctness` |
| `AcProposal/Correctness/` | the payload it writes (`Model`), its execution (`Symbolic`) |
| `MkBlock/` | the block of a proposal: `Executable`, `ExecutableSpec`, `Program`, `Correctness` |
| `AcOnBlock/` | `ac_on_block`: `Executable`, `ExecutableSpec`, `Program`, `Correctness` |
| `AcOnBlock/Correctness/` | the execution of the procedure (`Symbolic`) |
| `AcOnMessage/` | `ac_on_message`: `Executable`, `ExecutableSpec`, `Program`, `Correctness` |
| `AcOnMessage/Correctness/` | the execution of the procedure (`Symbolic`) |
| `AcOnTick/` | `ac_on_tick`: `Executable`, `ExecutableSpec`, `Program`, `Correctness` |
| `AcOnTick/` | the confirmation update on abstract values (`Executable`, `ExecutableSpec`) |
| `AcOnTick/Correctness/` | the execution of the procedure (`Symbolic`) |
| `NodeOnMessage/` | the node handler of an AC message: `Executable`, `ExecutableSpec`, `Program` |
| `NodeOnMessage/` | its total correctness (`Correctness`) |
| `NodeOnBlock/` | the node handler of a block: `Executable`, `ExecutableSpec`, `Program` |
| `NodeOnBlock/` | its total correctness (`Correctness`) |
| `NodeOnBlock/Correctness/` | the parts of the execution of the procedure (`Symbolic`) |
| `NodeOnBlock/Correctness/` | the concrete state after the block is added (`ReadBack`) |
| `NodeOnBlock/Correctness/` | the execution of the procedure, from the parts (`Run`) |
| `NodeOnTick/` | the node handler of a tick: `Executable`, `ExecutableSpec`, `Program` |
| `NodeOnTick/` | the attestation duty of the FG on the heights of the record (`AttestSpec`) |
| `NodeOnTick/Correctness/` | the parts of the execution of the procedure (`Symbolic`) |
| `NodeOnTick/Correctness/` | the execution of the procedure, from the parts (`Run`) |
| `NodeOnTick/Correctness/` | what the execution leaves, as the value of the function (`Value`) |
| `NodeOnTick/Correctness/` | where the parts of the program are, and their labels (`Parts`) |
| `NodeOnTick/` | its total correctness (`Correctness`) |
| `Refinement/` | the execution of a call as a relation (`Execution`) |
| `Refinement/` | the FG store: the forward simulation, the trace inclusion (`Store`) |
| `Refinement/` | the same for the FG store and the record (`StoreRecord`) |
| `Refinement/` | the same for the AC alone (`Ac`) |
| `Refinement/` | the same for the whole node (`Node`) |

The thirty-seven theorems: `onAttestation_spec`, `onBlock_spec`, `nodeOnAttestation_spec`,
`acRestart_spec`, `nodeRestart_spec`, `toFrame_spec`, `attest_spec`, `acToFG_spec`,
`acProposal_spec`, `mkBlock_spec`, `acOnBlock_spec`, `acOnMessage_spec`, `nodeOnMessage_spec`,
`acOnTick_spec`, `nodeOnBlock_spec`, `nodeOnTick_spec`,
`onBlockExecutable_spec`, `toFrameExecutable_spec`, `acRestartExecutable_spec`,
`nodeRestartExecutable_spec`,
`acToFGExecutable_spec`, `acProposalExecutable_spec`, `mkBlockExecutable_spec`,
`acOnBlockExecutable_spec`, `acOnMessageExecutable_spec`, `acOnTickExecutable_spec`,
`nodeOnMessageExecutable_spec`, `nodeOnBlockExecutable_spec`, `nodeOnTickExecutable_spec`,
`transition_refines`, `run_refines`, `fgTransition_refines`, `fgRun_refines`,
`acTransition_refines`, `acRun_refines`, `nodeTransition_refines` and `nodeRun_refines`. -/
