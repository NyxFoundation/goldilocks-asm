module

public import GoldilocksAsm.OnAttestation.Correctness
public import GoldilocksAsm.NodeOnAttestation.Program
public import GoldilocksAsm.Common.ConcreteState.NodeAbstraction
public import ConsensusLean.Instances.Goldilocks.Spec.Node.Handlers
import GoldilocksAsm.Common.ConcreteState.NodeRest
import GoldilocksAsm.Common.Machine.TailCall
import Kraken.X64.Sep

/-! # The node handler of an attestation: the specification of the procedure

`nodeOnAttestation_spec` states what the program `nodeOnAttestationProg n`
(`NodeOnAttestation/Program.lean`) does, as a kraken procedure specification
(`Kraken.Executable.ProcSpec`), in terms of the node handler `Node.onAttestation` of the abstract
specification and the abstraction relation with the node state (`AbsNode`).

The procedure is a tail call of the attestation procedure, so its execution is that of
`onAttestation_spec` (`OnAttestation/Correctness.lean`), carried over by `procSpec_tailCall`
(`Common/Machine/TailCall.lean`). The handler changes only the attestations of the store, and the
procedure only those of the concrete state: the other parts are related as before
(`Common/ConcreteState/NodeRest.lean`). -/

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks
open Kraken (WellFormedLayout Labels)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

/-- **The specification of the procedure of the node handler of an attestation**, as a kraken
procedure specification (`Kraken.Executable.ProcSpec`).

For parameters `sp` of the abstract specification whose number of validators `n` fits in 64 bits,
for every contents `B` of a concrete state that satisfy the representation invariant, every node
state `st` with the Goldilocks AC that `B` is in the abstraction relation with, and every six
quadwords `w`: entered at the label `nodeOnAttestation` under the System V AMD64 convention
(`SysV.Call`: the return address `ra` on top of the stack) with the pointer `p` to the concrete
state and the quadwords `w` as arguments, in memory that holds the concrete state at `p`, every
execution in kraken's semantics reaches the return address `ra`, and at that point, for some
contents `B'` of the concrete state:

- the convention's guarantees hold (`SysV.Ret`: the stack pointer is past the return address, and
  the callee-saved registers, the argument on the stack and the rest of the memory `R` are
  unchanged), and the memory holds `B'` at `p`;
- `B'` satisfies the representation invariant, and, if `B` satisfies the one with all the parts of a
  concrete state (`InvNode`), so does `B'`;
- either `rax` is 0 (rejected) and `B' = B`, or `rax` is 1 (accepted), the abstract value of `w` is
  an attestation `a`, and `B'` is in the abstraction relation with the node state
  `Node.onAttestation st a` returns;
- it is rejected exactly when `val ≥ n`, or the concrete state is full and the abstract value of `w`
  is not among the attestations of the store of `st`.

The only hypotheses are the calling convention, the ownership of the concrete state, the
representation invariant, the abstraction relation, that `n` fits in 64 bits, and kraken's
assumption on the placement of the program (`WellFormedLayout`). -/
public theorem nodeOnAttestation_spec (sp : AC.ACParams) (hn : sp.n < 2 ^ 64)
    [WellFormedLayout (nodeOnAttestationProg sp.n)]
    (B : ConcreteState) (st : NodeState (AC.goldilocksAC sp (List (FG.Att sp.n)))) (w : Item)
    (p : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) :
    (nodeOnAttestationProg sp.n).toExecutable.ProcSpec
      (@Labels.label! (nodeOnAttestationProg sp.n).toExecutable.labels "nodeOnAttestation") ra
      (fun s =>
        SysV.Call 0 (StackArg w.f2 s.regs.rsp.toBitVec ⋆ (Eq (B.bytes.At p) ⋆ R)) ra s ∧
        Args p w s ∧ Inv sp.n B.bytes ∧ AbsNode sp B.bytes st)
      (fun s s' => ∃ B' : ConcreteState,
        SysV.Ret 0 (StackArg w.f2 s.regs.rsp.toBitVec ⋆ (Eq (B'.bytes.At p) ⋆ R)) ra s s' ∧
        Inv sp.n B'.bytes ∧ (InvNode sp.n B.bytes → InvNode sp.n B'.bytes) ∧
        ((s'.regs.rax.toBitVec = 0#64 ∧ B' = B) ∨
         (s'.regs.rax.toBitVec = 1#64 ∧
           ∃ a, absItem? sp.n w = some a ∧ AbsNode sp B'.bytes (Node.onAttestation st a).1)) ∧
        (s'.regs.rax.toBitVec = 0#64 ↔
          (sp.n ≤ w.val.toNat ∨
           (attCount B.bytes = attCapacity ∧ ∀ a, absItem? sp.n w = some a →
             a ∉ st.fg.atts)))) := by
  refine procSpec_tailCall (entry := "nodeOnAttestation") (target := "onAttestation")
    (p := onAttestationProg sp.n) (layout := ‹WellFormedLayout (nodeOnAttestationProg sp.n)›)
    (List.mem_cons_self) (of_decide_eq_true rfl) fun _ => ?_
  rintro t ⟨hcall, hargs, hI, hA⟩
  refine eventually_weaken _ _ _ _ ?_
    (onAttestation_spec sp.toParams hn st.fg.F.acPayload B w p ra R t ⟨hcall, hargs, hI⟩)
  rintro s' ⟨hpc, B', hret, hI', hcase, hrej⟩
  have hat : atts sp.n B.bytes = st.fg.atts := hA.store.atts_eq
  rw [hat] at hrej
  refine ⟨hpc, B', hret, hI', ?_, ?_, hrej⟩
  · intro hN
    rcases hcase with ⟨-, rfl⟩ | ⟨-, hrest, -⟩
    · exact hN
    · exact hN.of_rest hrest hI'
  · rcases hcase with h | ⟨hax, hrest, a, ha, h⟩
    · exact .inl h
    · exact .inr ⟨hax, a, ha, hA.onAttestation hrest (hA.store.onAttestation _ hrest h)⟩

end GoldilocksAsm
