module

public import GoldilocksAsm.NodeOnTick.Program
public import GoldilocksAsm.NodeOnTick.Executable
public import GoldilocksAsm.NodeOnTick.Correctness.Value
import GoldilocksAsm.NodeOnTick.Correctness.Parts
public import GoldilocksAsm.NodeOnTick.ExecutableSpec
public import GoldilocksAsm.Common.Ac.SlotCheck
public import GoldilocksAsm.Common.ConcreteState.NodeAbstraction
public import GoldilocksAsm.Common.Machine.StackFrame
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Node.Handlers
import Kraken.X64.Sep

/-! # The node handler of a tick: the specification of the procedure

`nodeOnTick_spec` states what the program `nodeOnTickProg Δ k c n δt g committee on deep`
(`NodeOnTick/Program.lean`) does, as a kraken procedure specification
(`Kraken.Executable.ProcSpec`), in terms of the node handler `Node.onTick` of the abstract
specification and the abstraction relation with the node state (`AbsNode`).

The execution in kraken's semantics is `nodeOnTick_exec` (`NodeOnTick/Correctness/Run.lean`), which
joins the parts of the procedure and the executions of the six procedures it calls. It takes where
each of them is in the program, which `NodeOnTick/Correctness/Parts.lean` gives for
`nodeOnTickProg`.
`nodeOnTick_left_value` (`NodeOnTick/Correctness/Value.lean`) reads what the call leaves as
`nodeOnTickExecutable`. `nodeOnTick_value` is the two together, and `nodeOnTickExecutable_spec`
(`NodeOnTick/ExecutableSpec.lean`) turns the value into what the abstract specification returns. -/

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks
open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

-- The labels of the program are compared directive by directive.
set_option maxRecDepth 100000

/-- The arguments of the procedure of the node handler of a tick that the System V AMD64 convention
passes in registers: the pointer `p` to the concrete state, the time `t`, its slot `s`, the
validator `v`, the proposer `π` of the slot, and the vote permission `pm` of `v` of the slot. The
other three, whether the FG update is due, the digest and the pointer to the tick output, are on
the stack (`StackArg`). -/
@[expose] public def NodeOnTickArgs (p t s v π pm : BitVec 64) (m : MachineData) : Prop :=
  TimeArgs p t s m ∧ m.regs.rcx.toBitVec = v ∧ m.regs.r8.toBitVec = π ∧ m.regs.r9.toBitVec = pm

/-- The label `nodeOnTick` is the address of the first directive of the program. -/
private theorem lbl_nodeOnTick (Δ k c n δt g cm : Nat) (on : Bool) (deep : Option Nat)
    [WellFormedLayout (nodeOnTickProg Δ k c n δt g cm on deep)] :
    @Labels.label! (nodeOnTickProg Δ k c n δt g cm on deep).toExecutable.labels "nodeOnTick" =
      (nodeOnTickProg Δ k c n δt g cm on deep).toExecutable.addrOf 0 :=
  Labels.label!_of_label? (label?_eq_some_addrOf rfl)

/-! ## The procedure computes `nodeOnTickExecutable` -/

/-- **The procedure of the node handler of a tick computes `nodeOnTickExecutable`.** Called on a
concrete state `B` that satisfies the representation invariant, has a block with the root of `F`
and has one target for the heights of its record that are equal, with the time `t`, the slot `s`,
the validator `v`, the proposer `π` of the slot, the vote permission `pm` and, on the stack, the
quadword `fd` that says whether the FG update is due, the digest `dg` and the pointer to the tick
output `W`, it returns, and either `rax` is 0, the concrete state is as it was, the tick output is
wiped, and `v` or `π` is not below `n` or `nodeOnTickExecutable` rejects; or `rax` is 1, the
abstract value of the concrete state is the one `nodeOnTickExecutable` returns, and what the tick
output stands for (`absTickOutput`) is the rest of what it returns: the heads of the votes it
emits, which are votes of `v` in the slot `s`, the block it proposes with its AC payload, the root
of the block `ac_to_fg` returns, and the attestation it signs. -/
public theorem nodeOnTick_value (sp : AC.ACParams) (hn : sp.n ≤ validatorLimit)
    (hΔ : sp.Δ < 2 ^ 64) (hk : sp.k ≤ lockWindowLimit) (hcm : sp.committeeSize < 2 ^ 64)
    (hcc : sp.c < 2 ^ 64) (hgr : sp.genesisRoot < 2 ^ 64) (hδ : sp.toParams.δt < 2 ^ 64)
    (hDd : ∀ D, sp.deepDepth = some D → D < 2 ^ 64)
    [WellFormedLayout (nodeOnTickProg sp.Δ.toNat sp.k sp.c sp.n sp.toParams.δt sp.genesisRoot
      sp.committeeSize sp.optimistic sp.deepDepth)]
    (B : ConcreteState) (W : List UInt8) (p t s v π pm fd dg o : BitVec 64) (ra : Int64)
    (R : Mem 64 → Prop)
    (hF : ∃ i, i < blockCount B.bytes ∧ blockRoot B.bytes i = rootF B.bytes)
    (hsame : ∀ it ∈ recordItems B.bytes, ∀ it' ∈ recordItems B.bytes, it.height = it'.height →
      it.target = it'.target) :
    (nodeOnTickProg sp.Δ.toNat sp.k sp.c sp.n sp.toParams.δt sp.genesisRoot sp.committeeSize
        sp.optimistic sp.deepDepth).toExecutable.ProcSpec
      (@Labels.label! (nodeOnTickProg sp.Δ.toNat sp.k sp.c sp.n sp.toParams.δt sp.genesisRoot
        sp.committeeSize sp.optimistic sp.deepDepth).toExecutable.labels "nodeOnTick") ra
      (fun m => SysV.Call 804200 (Eq (B.bytes.At p) ⋆ (Eq (W.At o) ⋆
          (StackArg fd m.regs.rsp.toBitVec ⋆ (StackArg dg (m.regs.rsp.toBitVec + 8#64) ⋆
            (StackArg o (m.regs.rsp.toBitVec + 16#64) ⋆ R))))) ra m ∧
        NodeOnTickArgs p t s v π pm m ∧ W.length = 8 * tickQwords ∧ InvNode sp.n B.bytes)
      (fun m m' => ∃ (B' : ConcreteState) (W' : List UInt8), W'.length = 8 * tickQwords ∧
        SysV.Ret 804200 (Eq (B'.bytes.At p) ⋆ (Eq (W'.At o) ⋆
          (StackArg fd m.regs.rsp.toBitVec ⋆ (StackArg dg (m.regs.rsp.toBitVec + 8#64) ⋆
            (StackArg o (m.regs.rsp.toBitVec + 16#64) ⋆ R))))) ra m m' ∧
        InvNode sp.n B'.bytes ∧
        ((m'.regs.rax.toBitVec = 0#64 ∧ B' = B ∧ Wiped W' ∧
            (sp.n ≤ v.toNat ∨ sp.n ≤ π.toNat ∨
              ∃ (hv : v.toNat < sp.n) (hπ : π.toNat < sp.n),
                nodeOnTickExecutable sp (absNodeValue sp.n B.bytes) ⟨v.toNat, hv⟩
                  ⟨π.toNat, hπ⟩ (decide (pm ≠ 0#64)) (decide (fd ≠ 0#64)) t.toNat s.toNat
                  dg.toNat = none)) ∨
         (m'.regs.rax.toBitVec = 1#64 ∧
            ∃ (hv : v.toNat < sp.n) (hπ : π.toNat < sp.n) (x₁ x₂ : Option Nat)
              (b : Option (BlockArg sp.n × AC.Payload sp.n)) (c : Option Nat)
              (a : Option (FG.Att sp.n)),
              nodeOnTickExecutable sp (absNodeValue sp.n B.bytes) ⟨v.toNat, hv⟩ ⟨π.toNat, hπ⟩
                  (decide (pm ≠ 0#64)) (decide (fd ≠ 0#64)) t.toNat s.toNat dg.toNat =
                some (absNodeValue sp.n B'.bytes,
                  (x₁.map fun r => (⟨⟨v.toNat, hv⟩, s.toNat, r⟩ : AC.Vote sp.n)).toList ++
                    (x₂.map fun r => (⟨⟨v.toNat, hv⟩, s.toNat, r⟩ : AC.Vote sp.n)).toList,
                  b, c, a) ∧
              absTickOutput sp.n W' = (x₁, x₂, b, c, a)))) := by
  rintro m ⟨⟨-, hdf, hmem⟩, ⟨⟨hdi, hsi, hdx⟩, hcx, h8, h9⟩, hW, hI⟩
  have hpos : (0 : Int) ≤ sp.Δ := Int.le_of_lt sp.toParams.hΔ
  have hDl : sp.Δ = ((sp.Δ.toNat : Nat) : Int) := (Int.toNat_of_nonneg hpos).symm
  have hΔl : sp.Δ.toNat < 2 ^ 64 := (Int.toNat_lt hpos).2 hΔ
  rw [lbl_nodeOnTick]
  have hvp := tickProg_vote sp.Δ.toNat sp.k sp.c sp.n sp.toParams.δt sp.genesisRoot
    sp.committeeSize sp.optimistic sp.deepDepth
  obtain ⟨bcs, hBCopy⟩ := hvp.copy
  obtain ⟨⟨bcp, hCP⟩, ⟨bas, hAS⟩, ⟨bar, hAR⟩⟩ := hBCopy.acCopy
  obtain ⟨⟨bs, hBS⟩, ⟨br, hBR⟩⟩ :=
    (tickProg_blockCopy sp.Δ.toNat sp.k sp.c sp.n sp.toParams.δt sp.genesisRoot sp.committeeSize
      sp.optimistic sp.deepDepth).choose_spec.blockCopy
  obtain ⟨bcf, hCf⟩ := tickProg_confirmation sp.Δ.toNat sp.k sp.c sp.n sp.toParams.δt sp.genesisRoot
    sp.committeeSize sp.optimistic sp.deepDepth
  obtain ⟨bn, hNB⟩ := tickProg_nodeOnBlock sp.Δ.toNat sp.k sp.c sp.n sp.toParams.δt sp.genesisRoot
    sp.committeeSize sp.optimistic sp.deepDepth
  have l₁ := tickProg_labels₁ sp.Δ.toNat sp.k sp.c sp.n sp.toParams.δt sp.genesisRoot
    sp.committeeSize sp.optimistic sp.deepDepth
  have l₂ := tickProg_labels₂ sp.Δ.toNat sp.k sp.c sp.n sp.toParams.δt sp.genesisRoot
    sp.committeeSize sp.optimistic sp.deepDepth
  have l₃ := tickProg_labels₃ sp.Δ.toNat sp.k sp.c sp.n sp.toParams.δt sp.genesisRoot
    sp.committeeSize sp.optimistic sp.deepDepth
  have l₄ := tickProg_labels₄ sp.Δ.toNat sp.k sp.c sp.n sp.toParams.δt sp.genesisRoot
    sp.committeeSize sp.optimistic sp.deepDepth
  have l₅ := tickProg_labels₅ sp.Δ.toNat sp.k sp.c sp.n sp.genesisRoot sp.committeeSize
    sp.optimistic sp.deepDepth
  have l₆ := tickProg_labels₆ sp.Δ.toNat sp.k sp.c sp.n sp.genesisRoot sp.committeeSize
    sp.optimistic sp.deepDepth
  have l₇ := tickProg_labels₇ sp.Δ.toNat sp.k sp.c sp.n sp.genesisRoot sp.committeeSize
    sp.optimistic sp.deepDepth
  have hl₄ := (tickProg_onBlock sp.Δ.toNat sp.k sp.c sp.n sp.toParams.δt sp.genesisRoot
    sp.committeeSize sp.optimistic sp.deepDepth).label "onBlock" 0 rfl
  have hl₇ := (tickProg_attest sp.Δ.toNat sp.k sp.c sp.n sp.toParams.δt sp.genesisRoot
    sp.committeeSize sp.optimistic sp.deepDepth).label "attest" 0 rfl
  rw [Nat.add_zero] at hl₄ hl₇
  have e₁ : ((acOnTickCode sp.Δ.toNat sp.k sp.n).take 10).length = 10 := rfl
  have e₂ : ((acProposalCode sp.Δ.toNat sp.k sp.n).take 5).length = 5 := rfl
  have e₃ : ((mkBlockCode sp.Δ.toNat sp.k sp.n).take 10).length = 10 := rfl
  have e₅ : ((acOnBlockCode sp.Δ.toNat sp.k sp.n).take 10).length = 10 := rfl
  have e₆ : ((acToFGCode sp.Δ.toNat sp.k).take 2).length = 2 := rfl
  refine nodeOnTick_exec sp hDl hΔl hn hk hcm hcc hgr hδ hDd (tickProg_code _ _ _ _ _ _ _ _ _)
    hAS hAR hBS hBR hCP hvp
    (tickProg_acOnTick _ _ _ _ _ _ _ _ _) hCf
    (pre₁ := nodeOnTickCode sp.Δ.toNat sp.n ++ (acOnTickCode sp.Δ.toNat sp.k sp.n).take 10)
    (by rw [List.length_append, e₁]) (tickProg_cut₁ _ _ _ _ _ _ _ _ _) l₁.1 l₁.2
    (tickProg_acProposal _ _ _ _ _ _ _ _ _)
    (pre₂ := nodeOnTickCode sp.Δ.toNat sp.n ++ acOnTickCode sp.Δ.toNat sp.k sp.n ++
      (acProposalCode sp.Δ.toNat sp.k sp.n).take 5)
    (by rw [List.length_append, e₂]) (tickProg_cut₂ _ _ _ _ _ _ _ _ _) l₂.1 l₂.2
    (tickProg_mkBlock _ _ _ _ _ _ _ _ _) (tickProg_carried _ _ _ _ _ _ _ _ _)
    (pre₃ := nodeOnTickCode sp.Δ.toNat sp.n ++ acOnTickCode sp.Δ.toNat sp.k sp.n ++
      acProposalCode sp.Δ.toNat sp.k sp.n ++ (mkBlockCode sp.Δ.toNat sp.k sp.n).take 10)
    (by rw [List.length_append, e₃]) (tickProg_cut₃ _ _ _ _ _ _ _ _ _) l₃.1 l₃.2
    hNB (tickProg_acOnBlock _ _ _ _ _ _ _ _ _)
    (pre₄ := tickHead₄ sp.Δ.toNat sp.k sp.n) (tickProg_block _ _ _ _ _ _ _ _ _) l₄.1 l₄.2
    hl₄
    (pre₅ := tickHead₄ sp.Δ.toNat sp.k sp.n ++ onBlockProg sp.n sp.toParams.δt ++
      (acOnBlockCode sp.Δ.toNat sp.k sp.n).take 10)
    (by rw [List.length_append, e₅]) (tickProg_cut₅ _ _ _ _ _ _ _ _ _) l₅.1 l₅.2
    (tickProg_acToFG _ _ _ _ _ _ _ _ _) (tickProg_fgSource _ _ _ _ _ _ _ _ _)
    (pre₆ := tickHead₄ sp.Δ.toNat sp.k sp.n ++ onBlockProg sp.n sp.toParams.δt ++
      acOnBlockCode sp.Δ.toNat sp.k sp.n ++ (acToFGCode sp.Δ.toNat sp.k).take 2)
    (by rw [List.length_append, e₆]) (tickProg_cut₆ _ _ _ _ _ _ _ _ _) l₆.1 l₆.2
    (pre₇ := tickHead₇ sp.Δ.toNat sp.k sp.n sp.toParams.δt) (tickProg_attestCut _ _ _ _ _ _ _ _ _)
    l₇.1 l₇.2 hl₇
    m ra B.bytes W p o s t v π pm fd dg R B.size hW hI hF hsame hdi hsi hdx hcx h8 h9 hmem
    fun m' B' W' hdf' hkeep hsp hB' hW' hm' hout => ?_
  refine ⟨rfl, ⟨B', hB'⟩, W', hW', ⟨hsp, hdf'.trans hdf, ?_, hm'⟩, ?_⟩
  · have e : ∀ x : Reg64, x ∉ .rsp :: nodeBlockRegs → m'.regs.get64 x = m.regs.get64 x := hkeep
    have u : ∀ x y : UInt64, x.toBitVec = y.toBitVec → x = y := fun _ _ h => UInt64.toBitVec_inj.1 h
    exact ⟨u _ _ (e .rbx (by decide)), u _ _ (e .rbp (by decide)), u _ _ (e .r12 (by decide)),
      u _ _ (e .r13 (by decide)), u _ _ (e .r14 (by decide)), u _ _ (e .r15 (by decide))⟩
  obtain ⟨hI', hres⟩ := nodeOnTick_left_value sp hn hDl B.size hI hF hout
  rcases hres with ⟨hax, rfl, hw, hno⟩ | hres
  · exact ⟨hI', .inl ⟨hax, rfl, hw, hno⟩⟩
  · exact ⟨hI', .inr hres⟩

/-- **The specification of the procedure of the node handler of a tick**, as a kraken procedure
specification (`Kraken.Executable.ProcSpec`).

For parameters `sp` of the abstract specification whose number of validators `n` is at most
`validatorLimit`, whose `k` is at most `lockWindowLimit`, and whose `Δ`, `c`, `committeeSize`,
`δt`, genesis root and `deepDepth` fit in 64 bits, for every contents `B` of a concrete state that
satisfy the representation invariant, every contents `W` of a tick output, every node state `st`
with the Goldilocks AC that `B` is in the abstraction relation with, every validator `self`, every
input `x` of the tick, and every quadwords `t`, `s`, `v`, `π`, `pm`, `fd` and `dg`, where the
values the caller passes are those of the abstract specification: `pm` is not 0 exactly when the AC
state of `st` may vote in the slot `s`, `π` is the proposer of the slot `s`, `fd` is not 0 exactly
when the FG update is due (`due`), and `dg` is the digest of the content of the block of the
proposal, if `ac_proposal` returns one. `st1` is the node state after the tick of the AC, and `st2`
the one after the proposal step.

Entered at the label `nodeOnTick` under the System V AMD64 convention (`SysV.Call`: the return
address `ra` on top of the stack, and 804200 bytes of free stack below it) with the pointer `p` to
the concrete state, the time `t`, the slot `s`, the validator `v`, the proposer `π` and the vote
permission `pm` as arguments in registers, and `fd`, `dg` and the pointer `o` to the tick output in
the three stack slots above the return address, in memory that holds the concrete state at `p` and
the tick output at `o`, every execution in kraken's semantics reaches the return address `ra`, and
at that point, for some contents `B'` of the concrete state and `W'` of the tick output:

- the convention's guarantees hold (`SysV.Ret`: the stack pointer is past the return address, and
  the callee-saved registers, the three stack slots and the rest of the memory `R` are unchanged),
  and the memory holds `B'` at `p` and `W'` at `o`;
- `B'` satisfies the representation invariant;
- either `rax` is 0 (rejected), `B' = B` and `W'` is all zeros, or `rax` is 1;
- it is rejected when `v` is not below `n`;
- when `v` is the validator `self` and `rax` is 1: `B'` is in the abstraction relation with the
  node state `Node.onTick` returns for `self`, the time `t`, the input `x` and `due`, and the tick
  output stands for (`absTickOutput`) the rest of what `Node.onTick` returns: the messages of the
  emissions of its cuts are, in order, the vote of `self` in the slot `s` for the head the tick
  output holds for `ac_on_tick`, if it holds one, and the one for the head it holds for the
  proposed block, if it holds one; the block it holds has the fields of the block `Node.mkBlock`
  makes on the parent `ac_proposal` returns, and comes with the payload `ac_proposal` returns
  (none when `self` does not propose or `ac_proposal` returns none); the root is that of the block
  `ac_to_fg` returns, and the attestation is the one `Store.attest` returns for that block (both
  none when the FG update is not due or there is none);
- when `v` is the validator `self`, it is rejected exactly when `t` is not a time of the slot `s`,
  `s` is before `m`, `t` or `4Δ·(s + k + 2)` reaches the upper bound on times, or the AC state of
  `st1` has more locks than the capacity of the locks or more votes of the slot `s` than the
  capacity of a pool; or `self` proposes, `ac_proposal` returns a parent and a payload, and the
  payload declares more head votes than `declCapacity`, one of them is not of the slot before `s`,
  `Store.onBlock` is none for the block of the proposal, the concrete state is full of blocks, the
  block carries more attestations than `blockAttCapacity`, the attestations of the store with
  those of the block added are more than `attCapacity`, or the AC state of `st2` has more locks
  than the capacity of the locks or more votes of the slot `s` than the capacity of a pool; or the
  FG update is due, `ac_to_fg` returns a block, and the store of `st2` has no block at its root or
  none at `Th` of its chain state there, or `Store.attest` returns an attestation and, with it
  recorded, the heights of the record of the concrete state are more than `recordCapacity`, or the
  attestation is a timeout and its height has more roots of timeouts than `timeoutCapacity`.

The only hypotheses are the calling convention with the stack the procedure uses, the ownership of
the concrete state, of the tick output and of the three stack slots, the representation invariant,
the abstraction relation, that the values the caller passes are those of the abstract
specification, the bounds on the parameters, and kraken's assumption on the placement of the
program (`WellFormedLayout`). -/
public theorem nodeOnTick_spec (sp : AC.ACParams) (hn : sp.n ≤ validatorLimit)
    (hΔ : sp.Δ < 2 ^ 64) (hk : sp.k ≤ lockWindowLimit) (hcm : sp.committeeSize < 2 ^ 64)
    (hcc : sp.c < 2 ^ 64) (hgr : sp.genesisRoot < 2 ^ 64) (hδ : sp.toParams.δt < 2 ^ 64)
    (hDd : ∀ D, sp.deepDepth = some D → D < 2 ^ 64)
    [WellFormedLayout (nodeOnTickProg sp.Δ.toNat sp.k sp.c sp.n sp.toParams.δt sp.genesisRoot
      sp.committeeSize sp.optimistic sp.deepDepth)]
    (B : ConcreteState) (W : List UInt8)
    (st st1 st2 : NodeState (AC.goldilocksAC sp (List (FG.Att sp.n)))) (self : Fin sp.n)
    (due : Bool) (x : Nat) (proposer : Nat → Fin sp.n)
    (dgf : Digest (List (FG.Att sp.n)) (AC.Payload sp.n))
    (p t s v π pm fd dg o : BitVec 64) (ra : Int64) (R : Mem 64 → Prop)
    (h1 : st1 = (Node.tickStep proposer dgf self st (t.toNat : Int) x .acTick).1)
    (h2 : st2 = (Node.tickStep proposer dgf self st1 (t.toNat : Int) x .proposal).1) :
    (nodeOnTickProg sp.Δ.toNat sp.k sp.c sp.n sp.toParams.δt sp.genesisRoot sp.committeeSize
        sp.optimistic sp.deepDepth).toExecutable.ProcSpec
      (@Labels.label! (nodeOnTickProg sp.Δ.toNat sp.k sp.c sp.n sp.toParams.δt sp.genesisRoot
        sp.committeeSize sp.optimistic sp.deepDepth).toExecutable.labels "nodeOnTick") ra
      (fun m =>
        SysV.Call 804200 (Eq (B.bytes.At p) ⋆ (Eq (W.At o) ⋆
          (StackArg fd m.regs.rsp.toBitVec ⋆ (StackArg dg (m.regs.rsp.toBitVec + 8#64) ⋆
            (StackArg o (m.regs.rsp.toBitVec + 16#64) ⋆ R))))) ra m ∧
        NodeOnTickArgs p t s v π pm m ∧ W.length = 8 * tickQwords ∧ InvNode sp.n B.bytes ∧
        AbsNode sp B.bytes st ∧ st.ac.mayVote s.toNat = decide (pm ≠ 0#64) ∧
        (proposer s.toNat).val = π.toNat ∧ due = decide (fd ≠ 0#64) ∧
        ∀ H pl, (Node.acProposal st1 (t.toNat : Int)).2.2 = some (H, pl) →
          dg.toNat = dgf (some H.head.root) s.toNat x (st1.fg.proposalAttestations H.head) pl)
      (fun m m' => ∃ (B' : ConcreteState) (W' : List UInt8), W'.length = 8 * tickQwords ∧
        SysV.Ret 804200 (Eq (B'.bytes.At p) ⋆ (Eq (W'.At o) ⋆
          (StackArg fd m.regs.rsp.toBitVec ⋆ (StackArg dg (m.regs.rsp.toBitVec + 8#64) ⋆
            (StackArg o (m.regs.rsp.toBitVec + 16#64) ⋆ R))))) ra m m' ∧
        InvNode sp.n B'.bytes ∧
        ((m'.regs.rax.toBitVec = 0#64 ∧ B' = B ∧ Wiped W') ∨ m'.regs.rax.toBitVec = 1#64) ∧
        (sp.n ≤ v.toNat → m'.regs.rax.toBitVec = 0#64) ∧
        (v.toNat = self.val →
          (m'.regs.rax.toBitVec = 1#64 →
            AbsNode sp B'.bytes (Node.onTick proposer dgf self st (t.toNat : Int) x due).1 ∧
            ∃ (x₁ x₂ : Option Nat) (b : Option (BlockArg sp.n × AC.Payload sp.n))
              (c : Option Nat) (a : Option (FG.Att sp.n)),
              absTickOutput sp.n W' = (x₁, x₂, b, c, a) ∧
              (Node.onTick proposer dgf self st (t.toNat : Int) x due).2.flatMap cutVotes =
                (x₁.map fun r => (⟨self, s.toNat, r⟩ : AC.Vote sp.n)).toList ++
                  (x₂.map fun r => (⟨self, s.toNat, r⟩ : AC.Vote sp.n)).toList ∧
              (∀ H pl, Node.Proposes (P := sp.toParams) proposer self (t.toNat : Int) →
                (Node.acProposal st1 (t.toNat : Int)).2.2 = some (H, pl) →
                ∃ a', b = some (a', pl) ∧
                  a'.Of (Node.mkBlock (A := AC.goldilocksAC sp (List (FG.Att sp.n))) dgf self
                    st1.fg (t.toNat : Int) x H.head pl)) ∧
              ((¬ Node.Proposes (P := sp.toParams) proposer self (t.toNat : Int) ∨
                (Node.acProposal st1 (t.toNat : Int)).2.2 = none) → b = none) ∧
              (c = if due = true then
                (Node.acToFG st2 (t.toNat : Int)).2.2.map fun C => C.root else none) ∧
              a = if due = true then
                ((Node.acToFG st2 (t.toNat : Int)).2.2.bind fun C =>
                  st2.fg.attest st2.record self C).map Prod.fst
                else none) ∧
          (m'.regs.rax.toBitVec = 0#64 ↔
            ¬ (4 * sp.Δ * (s.toNat : Int) ≤ (t.toNat : Int) ∧
                (t.toNat : Int) < 4 * sp.Δ * ((s.toNat : Int) + 1)) ∨
              s.toNat < (absNodeValue sp.n B.bytes).m ∨ timeLimit ≤ t.toNat ∨
              (timeLimit : Int) ≤ 4 * sp.Δ * ((s.toNat : Int) + (sp.k : Int) + 2) ∨
              lockCapacity < st1.ac.locks.ncard ∨
              voteCapacity < (st1.ac.entries s.toNat).length ∨
              (Node.Proposes (P := sp.toParams) proposer self (t.toNat : Int) ∧ ∃ H pl blk,
                (Node.acProposal st1 (t.toNat : Int)).2.2 = some (H, pl) ∧
                blk = Node.mkBlock (A := AC.goldilocksAC sp (List (FG.Att sp.n))) dgf self st1.fg
                  (t.toNat : Int) x H.head pl ∧
                (declCapacity < pl.1.length ∨ (∃ y ∈ pl.1, y.slot + 1 ≠ s.toNat) ∨
                  Store.onBlock st1.fg blk = none ∨ blockCount B.bytes = blockCapacity ∨
                  blockAttCapacity < blk.fgPayload.length ∨
                  attCapacity < (st1.fg.addAtts blk.fgPayload).atts.length ∨
                  lockCapacity < st2.ac.locks.ncard ∨
                  voteCapacity < (st2.ac.entries s.toNat).length)) ∨
              (due = true ∧ ∃ C, (Node.acToFG st2 (t.toNat : Int)).2.2 = some C ∧
                (st2.fg.blocks C.root = none ∨ st2.fg.blocks (st2.fg.σ C.root).Th = none ∨
                  ∃ a Λ', st2.fg.attest st2.record self C = some (a, Λ') ∧
                    (recordCapacity <
                        (recordAttValue (absNodeValue sp.n B.bytes).record a).length ∨
                      (a.timeout = true ∧
                        ∃ it ∈ recordAttValue (absNodeValue sp.n B.bytes).record a,
                          it.height = a.h ∧ timeoutCapacity < it.timeouts.length))))))) := by
  rintro m ⟨hcall, hargs, hW, hI, hS, hmv, hpr, hdue, hd⟩
  subst hdue
  have hF : ∃ i, i < blockCount B.bytes ∧ blockRoot B.bytes i = rootF B.bytes :=
    (hS.store.roots (rootF B.bytes)).1
      (by rw [hS.store.finalized.1, hS.store.finalized.2]; rfl)
  have hsame : ∀ it ∈ recordItems B.bytes, ∀ it' ∈ recordItems B.bytes,
      it.height = it'.height → it.target = it'.target := fun it hit it' hit' h => by
    rw [← (hS.record.held it hit).1, ← (hS.record.held it' hit').1, h]
  have hπ : π.toNat < sp.n := by
    rw [← hpr]
    exact (proposer s.toNat).isLt
  have hpr' : proposer s.toNat = ⟨π.toNat, hπ⟩ := Fin.ext hpr
  have key := nodeOnTickExecutable_spec sp B st st1 st2 self ⟨π.toNat, hπ⟩ (decide (pm ≠ 0#64))
    (decide (fd ≠ 0#64)) t.toNat s.toNat dg.toNat x proposer dgf hI hS hk hmv hpr' h1 h2 hd
  refine eventually_weaken _ _ _ _ ?_
    (nodeOnTick_value sp hn hΔ hk hcm hcc hgr hδ hDd B W p t s v π pm fd dg o ra R hF hsame m
      ⟨hcall, hargs, hW, hI⟩)
  rintro m' ⟨hpc, B', W', hW', hret, hI', (⟨hax, hB, hw, hno⟩ |
    ⟨hax, hv, hπ', x₁, x₂, b, c, a, hval, hout⟩)⟩
  · -- Rejected.
    refine ⟨hpc, B', W', hW', hret, hI', .inl ⟨hax, hB, hw⟩, fun _ => hax, fun hvs =>
      ⟨fun h => absurd (hax.symm.trans h) (by decide), fun _ => ?_, fun _ => hax⟩⟩
    rcases hno with hge | hge | ⟨hv, _, hnone⟩
    · rw [hvs] at hge
      exact absurd self.isLt (Nat.not_lt.2 hge)
    · exact absurd hπ (Nat.not_lt.2 hge)
    · have es : (⟨v.toNat, hv⟩ : Fin sp.n) = self := Fin.ext hvs
      rw [es] at hnone
      exact key.1.1 hnone
  · -- The tick ran.
    refine ⟨hpc, B', W', hW', hret, hI', .inr hax,
      fun hge => absurd hv (Nat.not_lt.2 hge), fun hvs => ?_⟩
    have es : (⟨v.toNat, hv⟩ : Fin sp.n) = self := Fin.ext hvs
    rw [es] at hval
    obtain ⟨-, hst, hvotes, hb1, hb2, hc, ha⟩ := key.2 _ _ _ _ _ hval
    exact ⟨fun _ => ⟨hst B' rfl, x₁, x₂, b, c, a, hout, hvotes, hb1, hb2, hc, ha⟩,
      fun h => absurd (hax.symm.trans h) (by decide),
      fun h => absurd ((key.1.2 h).symm.trans hval) (Option.some_ne_none _).symm⟩

end GoldilocksAsm
