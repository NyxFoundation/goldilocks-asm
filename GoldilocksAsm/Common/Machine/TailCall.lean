module

public import GoldilocksAsm.Common.Program
public import Kraken.X64.ProcSpec
public import Kraken.X64.LabelSet
import Kraken.X64.Sep

/-! # A procedure that is a tail call

Some node handlers are one call of another procedure: the program is an entry label and a jump,
followed by the program of that procedure. `procSpec_tailCall` carries the specification of the
procedure over to such a program. The jump changes nothing but the instruction pointer, and an
execution of a program is also an execution of every longer program that ends with it
(`Eventually.append_right` of kraken). -/

namespace GoldilocksAsm

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf label?_isSome_of_mem)

/-- The entry of a procedure that is a tail call: the label `entry`, and a jump to `target`. -/
@[expose] public def tailCall (entry target : Kraken.Label) : Program :=
  [ .label entry, ins (.jmp (.rel (.sub (.label target) .after_current_instruction))) ]

/-- **The specification of a tail call.** If the procedure at the label `target` of the program `p`
satisfies a specification wherever `p` is placed, then the procedure at the label `entry` of the
program made of the tail call and `p` satisfies the same specification. The program `p` must define
`target` and every label it uses. -/
public theorem procSpec_tailCall {entry target : Kraken.Label} {p : Program}
    [layout : WellFormedLayout (tailCall entry target ++ p)]
    (htarget : target ∈ Kraken.Program.labels p)
    (hbound : p.usedLabels ⊆ Kraken.Program.labels p) {ra : Int64}
    {Pre : MachineData → Prop} {Post : MachineData → MachineData → Prop}
    (h : ∀ _ : WellFormedLayout p,
      p.toExecutable.ProcSpec (@Labels.label! p.toExecutable.labels target) ra Pre Post) :
    (tailCall entry target ++ p).toExecutable.ProcSpec
      (@Labels.label! (tailCall entry target ++ p).toExecutable.labels entry) ra Pre Post := by
  intro t ht
  have hentry : @Labels.label! (tailCall entry target ++ p).toExecutable.labels entry =
      (tailCall entry target ++ p).toExecutable.addrOf 0 :=
    Labels.label!_of_label? (label?_eq_some_addrOf (by
      simp [tailCall, List.findIdx?_cons, Kraken.Directive.isLabel]))
  letI := layout.drop (tailCall entry target)
  have hlabel : @Labels.label! p.toExecutable.labels target =
      @Labels.label! (tailCall entry target ++ p).toExecutable.labels target :=
    Labels.label!_mono (Kraken.labels_append_right_subset _ p) (label?_isSome_of_mem htarget)
  have hrun := Eventually.append_right (tailCall entry target) p hbound _ _
    (h (layout.drop (tailCall entry target)) t ht)
  rw [hlabel] at hrun
  rw [hentry]
  refine step_at (d := .label entry) rfl ?_
  simp only [Directive.interp, Effects.All]
  refine step_at (k := 1)
    (d := ins (.jmp (.rel (.sub (.label target) .after_current_instruction)))) rfl ?_
  simp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp,
    ConstExpr.interp!, Effects.All, Int64.add_sub_cancel_left, Int64.ofBitVec_toBitVec]
  exact hrun

end GoldilocksAsm
