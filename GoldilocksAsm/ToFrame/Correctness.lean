module

public import GoldilocksAsm.ToFrame.Program
public import GoldilocksAsm.ToFrame.Executable
public import GoldilocksAsm.Common.ConcreteState.Abstraction
import GoldilocksAsm.ToFrame.ExecutableSpec
import GoldilocksAsm.ToFrame.Correctness.Model
import GoldilocksAsm.ToFrame.Correctness.Symbolic
public import Kraken.X64.ProcSpec
public import Kraken.X64.SysV
import Kraken.X64.Sep

/-! # The FG frame: the specification of the procedure

`toFrame_spec` states what the program `toFrameProg` (`ToFrame/Program.lean`) does, as a kraken
procedure specification (`Kraken.Executable.ProcSpec`), in terms of `Store.toFrame` of the abstract
specification and the abstraction relations.

The execution in kraken's semantics is `toFrame_exec` (`ToFrame/Correctness/Symbolic.lean`), and the
frame output it leaves stands for the frame `toFrameExecutable` returns
(`ToFrame/Correctness/Model.lean`). `toFrame_value` puts the two together, and
`toFrameExecutable_spec` (`ToFrame/ExecutableSpec.lean`) turns the value into the frame of the
abstract specification. -/

namespace GoldilocksAsm

open Consensus.Goldilocks
open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

/-- The arguments of the procedure of the FG frame, as the System V AMD64 convention passes them:
the pointer `p` to the concrete state and the pointer `q` to the frame output. -/
@[expose] public def FrameArgs (p q : BitVec 64) (d : MachineData) : Prop :=
  d.regs.rdi.toBitVec = p ∧ d.regs.rsi.toBitVec = q

/-- The label `toFrame` is the address of the first directive of the program. -/
private theorem lbl_toFrame [WellFormedLayout toFrameProg] :
    @Labels.label! toFrameProg.toExecutable.labels "toFrame" = toFrameProg.toExecutable.addrOf 0 :=
  Labels.label!_of_label? (label?_eq_some_addrOf rfl)

/-- **The procedure of the FG frame computes `toFrameExecutable`.** Called on a concrete state `B`
that satisfies the representation invariant, it returns 1, leaves the concrete state as it was, and
the frame output stands for the frame `toFrameExecutable` returns. -/
public theorem toFrame_value (n : Nat) [WellFormedLayout toFrameProg]
    (B : ConcreteState) (W : List UInt8) (p q : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) :
    toFrameProg.toExecutable.ProcSpec
      (@Labels.label! toFrameProg.toExecutable.labels "toFrame") ra
      (fun s =>
        SysV.Call 0 (Eq (B.bytes.At p) ⋆ (Eq (W.At q) ⋆ R)) ra s ∧ FrameArgs p q s ∧
        W.length = frameBytes ∧ Inv n B.bytes)
      (fun s s' => ∃ W' : List UInt8, W'.length = frameBytes ∧
        SysV.Ret 0 (Eq (B.bytes.At p) ⋆ (Eq (W'.At q) ⋆ R)) ra s s' ∧
        s'.regs.rax.toBitVec = 1#64 ∧
        absFrameOutput W' = toFrameExecutable (absValue n B.bytes)) := by
  rintro t ⟨⟨-, hdf, hmem⟩, ⟨hdi, hsi⟩, hW, hI⟩
  simp only [Owned.zero, emp_sep] at hmem
  rw [lbl_toFrame]
  refine eventually_weaken _ _ _ _ ?_
    (toFrame_exec t ra B.bytes W p q R B.size hW hI.blockCount_le hdi hsi hmem)
  rintro ⟨s', pc⟩ ⟨hpc, hsp, hdf', hsv, hax, W', hH, hm⟩
  dsimp only at hpc hsp hdf' hsv hax hm ⊢
  refine ⟨hpc, W', hH.size, ⟨hsp, hdf'.trans hdf, hsv, ?_⟩, hax, absFrameOutput_eq hI hH⟩
  simp only [Owned.zero, emp_sep]
  exact Owned.intro hm (Int.toBytes_length _ _)

/-- **The specification of the procedure of the FG frame**, as a kraken procedure specification
(`Kraken.Executable.ProcSpec`).

For parameters `P` of the abstract specification, for every contents `B` of a concrete state that
satisfy the representation invariant, every store `st` that `B` is in the abstraction relation
with, and every contents `W` of a frame output: entered at the label `toFrame` under the System V
AMD64 convention (`SysV.Call`: the return address `ra` on top of the stack) with the pointer `p` to
the concrete state and the pointer `q` to the frame output as arguments, in memory that holds the
concrete state at `p` and the frame output at `q`, every execution in kraken's semantics reaches the
return address `ra`, and at that point, for some contents `W'` of the frame output:

- the convention's guarantees hold (`SysV.Ret`: the stack pointer is past the return address, and
  the callee-saved registers and the rest of the memory `R` are unchanged), and the memory holds
  `W'` at `q`;
- the concrete state is as it was: the memory holds `B` at `p`, which satisfies the representation
  invariant and is in the abstraction relation with `st`;
- `rax` is 1: the procedure never rejects;
- the frame that `W'` stands for (`absFrameOutput`) is in the abstraction relation of frames with
  `Store.toFrame st`.

The only hypotheses are the calling convention, the ownership of the concrete state and of the frame
output, the representation invariant, the abstraction relation, and kraken's assumption on the
placement of the program (`WellFormedLayout`). -/
public theorem toFrame_spec (P : Params) {ACP : Type} [WellFormedLayout toFrameProg]
    (B : ConcreteState) (W : List UInt8) (st : Store P ACP) (p q : BitVec 64) (ra : Int64)
    (R : Mem 64 → Prop) :
    toFrameProg.toExecutable.ProcSpec
      (@Labels.label! toFrameProg.toExecutable.labels "toFrame") ra
      (fun s =>
        SysV.Call 0 (Eq (B.bytes.At p) ⋆ (Eq (W.At q) ⋆ R)) ra s ∧ FrameArgs p q s ∧
        W.length = frameBytes ∧ Inv P.n B.bytes ∧ Abs B.bytes st)
      (fun s s' => ∃ W' : List UInt8, W'.length = frameBytes ∧
        SysV.Ret 0 (Eq (B.bytes.At p) ⋆ (Eq (W'.At q) ⋆ R)) ra s s' ∧
        Inv P.n B.bytes ∧ Abs B.bytes st ∧
        s'.regs.rax.toBitVec = 1#64 ∧
        AbsFrame (absFrameOutput W') (Store.toFrame st)) := by
  rintro t ⟨hcall, hargs, hW, hI, hA⟩
  refine eventually_weaken _ _ _ _ ?_ (toFrame_value P.n B W p q ra R t ⟨hcall, hargs, hW, hI⟩)
  rintro s' ⟨hpc, W', hl, hret, hax, hv⟩
  exact ⟨hpc, W', hl, hret, hI, hA, hax, by rw [hv]; exact toFrameExecutable_spec P B st hI hA⟩

end GoldilocksAsm
