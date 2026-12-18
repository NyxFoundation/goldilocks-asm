module

public import GoldilocksAsm.NodeOnMessage.Program
public import GoldilocksAsm.AcOnMessage.Correctness
public import ConsensusLean.Instances.Goldilocks.Spec.Node.Handlers
import GoldilocksAsm.NodeOnMessage.ExecutableSpec
import GoldilocksAsm.Common.Machine.TailCall
import GoldilocksAsm.Common.Machine.KernelDecide
import Kraken.X64.Sep

/-! # The node handler of an AC message: the specification of the procedure

`nodeOnMessage_spec` states what the program `nodeOnMessageProg Δ k c n committee on`
(`NodeOnMessage/Program.lean`) does, as a kraken procedure specification
(`Kraken.Executable.ProcSpec`), in terms of the node handler `Node.onMessage` of the abstract
specification and the abstraction relation with the node state (`AbsNode`).

The procedure is a tail call of the procedure of `ac_on_message`, so its execution is that of
`acOnMessage_value` (`AcOnMessage/Correctness.lean`), carried over by `procSpec_tailCall`
(`Common/Machine/TailCall.lean`). The value it computes stands for the node state the handler
returns by `nodeOnMessageExecutable_spec` (`NodeOnMessage/ExecutableSpec.lean`). -/

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks
open Kraken (WellFormedLayout Labels)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

-- The labels of the program are compared directive by directive.
set_option maxRecDepth 100000

/-- The program of `ac_on_message` defines its entry and the labels it uses. -/
private theorem labels_defined (Δ k c n cm : Nat) (on : Bool) :
    "acOnMessage" ∈ Kraken.Program.labels (acOnMessageProg Δ k c n cm on) ∧
    (acOnMessageProg Δ k c n cm on).usedLabels ⊆
      Kraken.Program.labels (acOnMessageProg Δ k c n cm on) := by
  cases on <;> exact ⟨by kernel_decide, by kernel_decide⟩

/-- **The specification of the procedure of the node handler of an AC message**, as a kraken
procedure specification (`Kraken.Executable.ProcSpec`).

For parameters `sp` of the abstract specification whose number of validators `n` is at most
`validatorLimit`, whose `k` is at most `lockWindowLimit`, and whose `Δ`, `c` and `committeeSize` fit
in 64 bits, for every contents `B` of a concrete state that satisfy the representation invariant,
every node state `st` with the Goldilocks AC that `B` is in the abstraction relation with, and every
quadwords `t`, `s`, `v`, `pm`, `y`, `ψ` and `η`, where `pm` is not 0 exactly when the AC state of
`st` may vote in the slot `s`: entered at the label `nodeOnMessage` under the System V AMD64
convention (`SysV.Call`: the return address `ra` on top of the stack, and 12144 bytes of free stack
below it) with the pointer `p` to the concrete state, the time `t`, the slot `s`, the validator `v`,
the vote permission `pm` and the `val` `y` of the vote of the message as arguments in registers, and
the slot `ψ` and the head `η` of the vote in the two stack slots above the return address, in memory
that holds the concrete state at `p`, every execution in kraken's semantics reaches the return
address `ra`, and at that point, for some contents `B'` of the concrete state:

- the convention's guarantees hold (`SysV.Ret`: the stack pointer is past the return address, and
  the callee-saved registers, the two stack slots and the rest of the memory `R` are unchanged), and
  the memory holds `B'` at `p`;
- `B'` satisfies the representation invariant;
- either `rax` is 0 (rejected) and `B' = B`, or `v` is a validator, the vote has an abstract value
  (`y` is a validator; the vote is that of `y` in the slot `ψ` for the head `η`), `B'` is in the
  abstraction relation with the node state `Node.onMessage` returns for the validator, the time `t`
  and the vote, the one cut of `Node.onMessage` is the call of `ac_on_message` with the vote and the
  frame of the store, and `rax` is 1 when that call emits no vote, and 2 when it emits one: the vote
  of the validator in the slot `s` for the root in `rdx`;
- it is rejected when `v` or `y` is not below `n`, an argument without an abstract value; and when
  both are validators, it is rejected exactly when `t` is not a time of the slot `s`, `s` is before
  `m`, `t` or `4Δ·(s + k + 2)` reaches the upper bound on times, or the AC state of the node state
  `Node.onMessage` returns has more locks than the capacity of the locks, more votes of the slot `s`
  than the capacity of a pool or, in a slot after 0, more votes of the slot `s − 1` than the
  capacity of a pool.

The only hypotheses are the calling convention with the stack the procedure uses, the ownership of
the concrete state and of the two stack slots of the arguments, the representation invariant, the
abstraction relation, that the permission passed is the vote permission of the slot, the bounds on
the parameters, and kraken's assumption on the placement of the program (`WellFormedLayout`). -/
public theorem nodeOnMessage_spec (sp : AC.ACParams) (hn : sp.n ≤ validatorLimit)
    (hΔ : sp.Δ < 2 ^ 64) (hk : sp.k ≤ lockWindowLimit) (hcm : sp.committeeSize < 2 ^ 64)
    (hcc : sp.c < 2 ^ 64)
    [WellFormedLayout
      (nodeOnMessageProg sp.Δ.toNat sp.k sp.c sp.n sp.committeeSize sp.optimistic)]
    (B : ConcreteState) (st : NodeState (AC.goldilocksAC sp (List (FG.Att sp.n))))
    (p t s v pm y ψ η : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) :
    (nodeOnMessageProg sp.Δ.toNat sp.k sp.c sp.n sp.committeeSize
        sp.optimistic).toExecutable.ProcSpec
      (@Labels.label! (nodeOnMessageProg sp.Δ.toNat sp.k sp.c sp.n sp.committeeSize
        sp.optimistic).toExecutable.labels "nodeOnMessage") ra
      (fun d =>
        SysV.Call 12144 (Eq (B.bytes.At p) ⋆ (StackArg ψ d.regs.rsp.toBitVec ⋆
          (StackArg η (d.regs.rsp.toBitVec + 8#64) ⋆ R))) ra d ∧
        AcOnMessageArgs p t s v pm y d ∧
        InvNode sp.n B.bytes ∧ AbsNode sp B.bytes st ∧
        st.ac.mayVote s.toNat = decide (pm ≠ 0#64))
      (fun d d' => ∃ B' : ConcreteState,
        SysV.Ret 12144 (Eq (B'.bytes.At p) ⋆ (StackArg ψ d.regs.rsp.toBitVec ⋆
          (StackArg η (d.regs.rsp.toBitVec + 8#64) ⋆ R))) ra d d' ∧ InvNode sp.n B'.bytes ∧
        ((d'.regs.rax.toBitVec = 0#64 ∧ B' = B) ∨
         ∃ (hv : v.toNat < sp.n) (hy : y.toNat < sp.n),
            AbsNode sp B'.bytes (Node.onMessage ⟨v.toNat, hv⟩ st (t.toNat : Int)
              ⟨⟨y.toNat, hy⟩, ψ.toNat, η.toNat⟩).1 ∧
            ∃ es, (Node.onMessage ⟨v.toNat, hv⟩ st (t.toNat : Int)
                ⟨⟨y.toNat, hy⟩, ψ.toNat, η.toNat⟩).2 =
                [.ac ⟨.message ⟨⟨y.toNat, hy⟩, ψ.toNat, η.toNat⟩, Store.toFrame st.fg, es⟩] ∧
              ((d'.regs.rax.toBitVec = 1#64 ∧ es.map (fun e => e.msg) = []) ∨
               (d'.regs.rax.toBitVec = 2#64 ∧ es.map (fun e => e.msg) =
                  [⟨⟨v.toNat, hv⟩, s.toNat, d'.regs.rdx.toBitVec.toNat⟩]))) ∧
        (sp.n ≤ v.toNat ∨ sp.n ≤ y.toNat → d'.regs.rax.toBitVec = 0#64) ∧
        ∀ (hv : v.toNat < sp.n) (hy : y.toNat < sp.n),
          (d'.regs.rax.toBitVec = 0#64 ↔
            (¬ (4 * sp.Δ * (s.toNat : Int) ≤ (t.toNat : Int) ∧
                (t.toNat : Int) < 4 * sp.Δ * ((s.toNat : Int) + 1)) ∨
              s.toNat < (absNodeValue sp.n B.bytes).m ∨ timeLimit ≤ t.toNat ∨
              (timeLimit : Int) ≤ 4 * sp.Δ * ((s.toNat : Int) + (sp.k : Int) + 2) ∨
              lockCapacity < (Node.onMessage ⟨v.toNat, hv⟩ st (t.toNat : Int)
                ⟨⟨y.toNat, hy⟩, ψ.toNat, η.toNat⟩).1.ac.locks.ncard ∨
              voteCapacity < ((Node.onMessage ⟨v.toNat, hv⟩ st (t.toNat : Int)
                ⟨⟨y.toNat, hy⟩, ψ.toNat, η.toNat⟩).1.ac.entries s.toNat).length ∨
              0 < s.toNat ∧ voteCapacity < ((Node.onMessage ⟨v.toNat, hv⟩ st (t.toNat : Int)
                ⟨⟨y.toNat, hy⟩, ψ.toNat, η.toNat⟩).1.ac.entries (s.toNat - 1)).length))) := by
  have hlab := labels_defined sp.Δ.toNat sp.k sp.c sp.n sp.committeeSize sp.optimistic
  refine procSpec_tailCall (entry := "nodeOnMessage") (target := "acOnMessage")
    (p := acOnMessageProg sp.Δ.toNat sp.k sp.c sp.n sp.committeeSize sp.optimistic)
    (layout := ‹WellFormedLayout
      (nodeOnMessageProg sp.Δ.toNat sp.k sp.c sp.n sp.committeeSize sp.optimistic)›)
    hlab.1 hlab.2 fun _ => ?_
  rintro d ⟨hcall, hargs, hI, hA, hmv⟩
  have h10 : (1#64 : BitVec 64) ≠ 0#64 := by decide
  have h20 : (2#64 : BitVec 64) ≠ 0#64 := by decide
  have hF : ∃ i, i < blockCount B.bytes ∧ blockRoot B.bytes i = rootF B.bytes :=
    (hA.store.roots (rootF B.bytes)).1
      (by rw [hA.store.finalized.1, hA.store.finalized.2]; rfl)
  refine eventually_weaken _ _ _ _ ?_
    (acOnMessage_value sp hn hΔ hk hcm hcc B p t s v pm y ψ η ra R hF d ⟨hcall, hargs, hI⟩)
  rintro d' ⟨hpc, B', hret, hI', (⟨hax, hB, hv⟩ | ⟨hv, hy, e, hval, hr⟩)⟩
  · -- Rejected.
    refine ⟨hpc, B', hret, hI', .inl ⟨hax, hB⟩, fun _ => hax, fun hv' hy' => ?_⟩
    rcases hv with hv | hv | ⟨_, _, hv⟩
    · exact absurd hv' (Nat.not_lt.2 hv)
    · exact absurd hy' (Nat.not_lt.2 hv)
    · exact ⟨fun _ => (nodeOnMessageExecutable_spec sp B st ⟨v.toNat, hv'⟩ _
        ⟨⟨y.toNat, hy'⟩, ψ.toNat, η.toNat⟩ t.toNat s.toNat hI hA hmv).1.1 hv, fun _ => hax⟩
  -- The call ran.
  have hne : d'.data.regs.rax.toBitVec ≠ 0#64 := by
    rcases hr with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact h10
    · exact h20
  refine ⟨hpc, B', hret, hI', .inr ⟨hv, hy, ?_⟩, fun hge => ?_,
    fun hv' hy' => ⟨fun h => absurd h hne, fun h => ?_⟩⟩
  · obtain ⟨-, hst, es, hcut, hmsg⟩ := (nodeOnMessageExecutable_spec sp B st ⟨v.toNat, hv⟩ _
      ⟨⟨y.toNat, hy⟩, ψ.toNat, η.toNat⟩ t.toNat s.toNat hI hA hmv).2 _ _ hval
    refine ⟨hst B' rfl, es, hcut, ?_⟩
    rcases hr with ⟨hax, he⟩ | ⟨hax, he⟩
    · rw [he] at hmsg
      exact .inl ⟨hax, hmsg⟩
    · rw [he] at hmsg
      exact .inr ⟨hax, hmsg⟩
  · rcases hge with hge | hge
    · exact absurd hv (Nat.not_lt.2 hge)
    · exact absurd hy (Nat.not_lt.2 hge)
  · exact absurd (((nodeOnMessageExecutable_spec sp B st ⟨v.toNat, hv⟩ _
      ⟨⟨y.toNat, hy⟩, ψ.toNat, η.toNat⟩ t.toNat s.toNat hI hA hmv).1.2 h).symm.trans hval)
      (Option.some_ne_none _).symm

end GoldilocksAsm
