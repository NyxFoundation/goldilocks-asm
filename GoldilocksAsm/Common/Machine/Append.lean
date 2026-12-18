module

public import Kraken.X64.ProcSpec
public import Kraken.X64.LabelSet
import Kraken.X64.Sep

/-! # A run of the end of a program

The proofs run a part of a procedure as a program of its own. `run_append` carries a run of the
program `p` over to every longer program that ends with `p`, with the addresses of the longer
program (`addrOf_append`): an execution of `p` is also an execution of the longer one
(`Eventually.append_right` of kraken). -/

namespace GoldilocksAsm

open Kraken (WellFormedLayout Labels label?_isSome_of_mem)

/-- The address of the directive at index `j` of the end `p` of a program is that of the directive
at index `pre.length + j` of the whole program. -/
public theorem addrOf_append (pre p : Program) [layout : WellFormedLayout (pre ++ p)] (j : Nat) :
    (letI := layout.drop pre; p.toExecutable.addrOf j) =
      (pre ++ p).toExecutable.addrOf (pre.length + j) := by
  have hs : ∀ (q : Program) (l : Kraken.Layout q) (n : Nat),
      (q.toExecutable (l := l)).sizeBefore n = ((q.mapIdx fun i _ => l.size i).take n).sum := by
    intro q l n
    simp only [Kraken.Executable.sizeBefore, Kraken.Layout.apply, List.map_take]
    congr 2
    refine List.ext_getElem? fun k => ?_
    simp only [List.getElem?_map, List.getElem?_mapIdx, Option.map_map]
    rfl
  unfold Kraken.Executable.addrOf
  rw [hs, hs]
  have h1 : (pre ++ p).mapIdx (fun i _ => layout.size i) =
      pre.mapIdx (fun i _ => layout.size i) ++
        p.mapIdx (fun i _ => (layout.toLayout.drop pre).size i) := by
    simp only [List.mapIdx_append, Kraken.Layout.size_drop]
  have h2 : pre.length = (pre.mapIdx fun i _ => layout.size i).length := by
    rw [List.length_mapIdx]
  rw [h1]
  conv => rhs; rw [h2]
  rw [List.take_length_add_append, List.sum_append, Int64.ofNat_add, ← Int64.add_assoc]
  rfl

/-- **A run of the end of a program.** An execution of the program `p`, from its directive at index
`i`, is also one of `pre ++ p`, from the directive at index `pre.length + i`. The program `p` must
define every label it uses. -/
public theorem run_append (pre p : Program) [layout : WellFormedLayout (pre ++ p)]
    (hbound : p.usedLabels ⊆ Kraken.Program.labels p) (i : Nat) (s : MachineData)
    {post : MachineState → Prop}
    (h : letI := layout.drop pre
      Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf i⟩) :
    Eventually (step1 (pre ++ p).toExecutable) post
      ⟨s, (pre ++ p).toExecutable.addrOf (pre.length + i)⟩ := by
  have hrun := Eventually.append_right pre p hbound _ _ h
  rw [addrOf_append] at hrun
  exact hrun

/-- A label of the end `p` of a program has the same address in the whole program. -/
public theorem label_append (pre p : Program) [layout : WellFormedLayout (pre ++ p)]
    {l : Kraken.Label} (hl : l ∈ Kraken.Program.labels p) :
    (letI := layout.drop pre; @Labels.label! p.toExecutable.labels l) =
      @Labels.label! (pre ++ p).toExecutable.labels l := by
  letI := layout.drop pre
  exact Labels.label!_mono (Kraken.labels_append_right_subset pre p) (label?_isSome_of_mem hl)

end GoldilocksAsm
