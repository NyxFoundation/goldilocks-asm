module

public import GoldilocksAsm.NodeRestart.Program
public import GoldilocksAsm.AcRestart.Correctness
public import ConsensusLean.Instances.Goldilocks.Spec.Node.Handlers
import GoldilocksAsm.NodeRestart.ExecutableSpec
import GoldilocksAsm.Common.Machine.TailCall
import Kraken.X64.Sep

/-! # The node handler of a restart: the specification of the procedure

`nodeRestart_spec` states what the program `nodeRestartProg Δ k g` (`NodeRestart/Program.lean`)
does, as a kraken procedure specification (`Kraken.Executable.ProcSpec`), in terms of the node
handler `Node.restart` of the abstract specification and the abstraction relation with the node
state (`AbsNode`).

The procedure is a tail call of the procedure of the restart of the AC, so its execution is that of
`acRestart_value` (`AcRestart/Correctness.lean`), carried over by `procSpec_tailCall`
(`Common/Machine/TailCall.lean`). The value it computes stands for the node state the handler
returns by `nodeRestartExecutable_spec` (`NodeRestart/ExecutableSpec.lean`). -/

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks
open Kraken (WellFormedLayout Labels)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

/-- **The specification of the procedure of the node handler of a restart**, as a kraken procedure
specification (`Kraken.Executable.ProcSpec`).

For parameters `sp` of the abstract specification whose number of validators `n` is at most
`validatorLimit`, whose `k` is at most `lockWindowLimit`, and whose `Δ` and genesis root fit in 64
bits, for every contents `B` of a concrete state that satisfy the representation invariant, every
node state `st` with the Goldilocks AC that `B` is in the abstraction relation with, every validator
`self`, and every two quadwords `t` and `s`: entered at the label `nodeRestart` under the System V
AMD64 convention (`SysV.Call`: the return address `ra` on top of the stack) with the pointer `p` to
the concrete state, the time `t` and the slot `s` as arguments, in memory that holds the concrete
state at `p`, every execution in kraken's semantics reaches the return address `ra`, and at that
point, for some contents `B'` of the concrete state:

- the convention's guarantees hold (`SysV.Ret`: the stack pointer is past the return address, and
  the callee-saved registers and the rest of the memory `R` are unchanged), and the memory holds
  `B'` at `p`;
- `B'` satisfies the representation invariant;
- either `rax` is 0 (rejected) and `B' = B`, or `rax` is 1 (restarted), `B'` is in the abstraction
  relation with the node state `Node.restart` returns at the time `t`, and the one cut of
  `Node.restart` is the call of `ac_restart` with the frame of the store, which emits nothing;
- it is rejected exactly when `t` is not a time of the slot `s`, `s` is before `m`, or `t` or
  `4Δ·(s + k + 2)` reaches the upper bound on times.

The only hypotheses are the calling convention, the ownership of the concrete state, the
representation invariant, the abstraction relation, the bounds on the parameters, and kraken's
assumption on the placement of the program (`WellFormedLayout`). -/
public theorem nodeRestart_spec (sp : AC.ACParams) (hn : sp.n ≤ validatorLimit)
    (hΔ : sp.Δ < 2 ^ 64) (hk : sp.k ≤ lockWindowLimit) (hg : sp.genesisRoot < 2 ^ 64)
    [WellFormedLayout (nodeRestartProg sp.Δ.toNat sp.k sp.genesisRoot)]
    (B : ConcreteState) (st : NodeState (AC.goldilocksAC sp (List (FG.Att sp.n))))
    (self : Fin sp.n) (p t s : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) :
    (nodeRestartProg sp.Δ.toNat sp.k sp.genesisRoot).toExecutable.ProcSpec
      (@Labels.label! (nodeRestartProg sp.Δ.toNat sp.k sp.genesisRoot).toExecutable.labels
        "nodeRestart") ra
      (fun d =>
        SysV.Call 0 (Eq (B.bytes.At p) ⋆ R) ra d ∧ TimeArgs p t s d ∧ InvNode sp.n B.bytes ∧
        AbsNode sp B.bytes st)
      (fun d d' => ∃ B' : ConcreteState,
        SysV.Ret 0 (Eq (B'.bytes.At p) ⋆ R) ra d d' ∧ InvNode sp.n B'.bytes ∧
        ((d'.regs.rax.toBitVec = 0#64 ∧ B' = B) ∨
         (d'.regs.rax.toBitVec = 1#64 ∧
            AbsNode sp B'.bytes (Node.restart self st (t.toNat : Int)).1 ∧
            (Node.restart self st (t.toNat : Int)).2 =
              [.ac ⟨.restart, Store.toFrame st.fg, []⟩])) ∧
        (d'.regs.rax.toBitVec = 0#64 ↔
          (¬ (4 * sp.Δ * (s.toNat : Int) ≤ (t.toNat : Int) ∧
              (t.toNat : Int) < 4 * sp.Δ * ((s.toNat : Int) + 1)) ∨
            s.toNat < (absNodeValue sp.n B.bytes).m ∨ timeLimit ≤ t.toNat ∨
            (timeLimit : Int) ≤ 4 * sp.Δ * ((s.toNat : Int) + (sp.k : Int) + 2)))) := by
  refine procSpec_tailCall (entry := "nodeRestart") (target := "acRestart")
    (p := acRestartProg sp.Δ.toNat sp.k sp.genesisRoot)
    (layout := ‹WellFormedLayout (nodeRestartProg sp.Δ.toNat sp.k sp.genesisRoot)›)
    (List.mem_cons_self) (of_decide_eq_true rfl) fun _ => ?_
  rintro d ⟨hcall, hargs, hI, hA⟩
  have h10 : (1#64 : BitVec 64) ≠ 0#64 := by decide
  obtain ⟨hrej, hacc⟩ := nodeRestartExecutable_spec sp B st self t.toNat s.toNat hI.sigma hA
  refine eventually_weaken _ _ _ _ ?_
    (acRestart_value sp hn hΔ hk hg B p t s ra R d ⟨hcall, hargs, hI⟩)
  rintro d' ⟨hpc, B', hret, hI', (⟨hax, hB, hv⟩ | ⟨hax, hv⟩)⟩
  · exact ⟨hpc, B', hret, hI', .inl ⟨hax, hB⟩, fun _ => hrej.1 hv, fun _ => hax⟩
  · obtain ⟨hst, hcut⟩ := hacc _ hv
    exact ⟨hpc, B', hret, hI', .inr ⟨hax, hst B' rfl, hcut⟩,
      fun h => absurd (hax.symm.trans h) h10,
      fun h => absurd ((hrej.2 h).symm.trans hv) (Option.some_ne_none _).symm⟩

end GoldilocksAsm
