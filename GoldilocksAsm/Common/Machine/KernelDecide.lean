module

public meta import Lean.Elab.Tactic

/-! # A decision the kernel alone evaluates

The labels a program defines and the labels it uses are lists of strings, and that the second are
among the first is decidable. For a large program the elaborator takes too long to evaluate the
decision, while the kernel does it in seconds. `kernel_decide` closes a decidable goal with the term
`of_decide_eq_true (Eq.refl true)` and leaves its check to the kernel, as `decide +kernel` does; it
also accepts a goal with free variables (the parameters of a program), which `decide +kernel` does
not. It adds no axiom: the kernel checks the term when the theorem is added. -/

public section

namespace GoldilocksAsm

open Lean Elab Tactic Meta in
/-- Closes a decidable goal `p` with `of_decide_eq_true (Eq.refl true)`; the kernel checks that
`decide p` evaluates to `true` when the theorem is added. -/
elab "kernel_decide" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let p ← instantiateMVars (← g.getType)
    let inst ← synthInstance (mkApp (mkConst ``Decidable) p)
    g.assign (mkApp3 (mkConst ``of_decide_eq_true) p inst
      (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)))

end GoldilocksAsm
