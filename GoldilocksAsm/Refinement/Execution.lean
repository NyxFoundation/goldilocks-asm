module

public import Kraken.X64.ProcSpec
public import Kraken.X64.SysV
public import GoldilocksAsm.Common.ConcreteState.Basic
import Kraken.X64.Sep

/-! # The execution of a call as a relation

The concrete side of the refinement is a relation between the machine state a call starts from and
the machine states it can return in, defined from the execution `step1` of kraken's semantics alone
(`Moves`, `Reaches`). A procedure specification of kraken says that every execution reaches the
return address in a state that satisfies a postcondition; `post_of_reaches` turns that into a fact
about each state the relation gives at the return address, and `post_of_run` states it for a
procedure specification. `bytes_of_ret` reads the contents of the concrete state there. -/

namespace GoldilocksAsm

open Kraken (Layout)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

/-- One step of kraken's semantics, as a relation between machine states: `y` is a state that
`step1` allows after `x`. (`step1 e x post` says that every state the step from `x` can produce
satisfies `post`, so `y` is such a state when it satisfies every such `post`.) -/
@[expose] public def Moves (e : Executable) (x y : MachineState) : Prop :=
  ∀ post : MachineState → Prop, step1 e x post → post y

/-- `k` steps of kraken's semantics lead from `x` to `y`. -/
@[expose] public def Reaches (e : Executable) : Nat → MachineState → MachineState → Prop
  | 0, x, y => x = y
  | k + 1, x, y => ∃ m, Moves e x m ∧ Reaches e k m y

/-! ## From "every execution" to "this execution" -/

/-- At an address outside the code of the program, a step of kraken's semantics leaves the machine
state as it is. -/
public theorem step1_outside {p : Program} [Layout p] {pc : Int64}
    (hpc : ¬ Kraken.Program.ContainsAddr p pc) (d : MachineData) (post : MachineState → Prop) :
    step1 p.toExecutable ⟨d, pc⟩ post ↔ post ⟨d, pc⟩ := by
  have h0 : Kraken.ZeroSizePrefix (p.toExecutable.directivesAtAddress pc) [] :=
    ⟨p.toExecutable.directivesAtAddress pc, by simp,
      fun c hc => Classical.byContradiction fun hz =>
        hpc (Kraken.Program.containsAddr_of_mem_directivesAtAddress p hc (Nat.pos_of_ne_zero hz))⟩
  dsimp only [step1, Executable.step]
  let := p.toExecutable.labels
  rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix h0, Directives.interp, Effects.All]

/-- From a state that a step leaves as it is, every run stays there. -/
private theorem reaches_fixed {e : Executable} {x : MachineState}
    (hx : ∀ post, step1 e x post ↔ post x) : ∀ k y, Reaches e k x y → y = x
  | 0, _, h => h.symm
  | k + 1, y, ⟨m, hm, h⟩ => by
    have : m = x := hm (· = x) ((hx _).2 rfl)
    subst this
    exact reaches_fixed hx k y h

/-- If every execution from `x` reaches the address `ra` in a state satisfying `post` (kraken's
`Eventually`), and the machine does not move at `ra`, then every run from `x` that is at `ra`
satisfies `post` there. -/
public theorem post_of_reaches {e : Executable} {ra : Int64} {post : MachineState → Prop}
    (hra : ∀ d post, step1 e ⟨d, ra⟩ post ↔ post ⟨d, ra⟩) (hpc : ∀ x, post x → x.pc = ra)
    {x : MachineState} (hev : Eventually (step1 e) post x) :
    ∀ k y, Reaches e k x y → y.pc = ra → post y := by
  induction hev with
  | done x hp =>
    intro k y hr _
    have hx := hpc x hp
    obtain ⟨d, pc⟩ := x
    dsimp only at hx; subst hx
    rw [reaches_fixed (hra d) k y hr]; exact hp
  | step x mid ht _ ih =>
    intro k y hr hy
    cases k with
    | zero =>
      have : x = y := hr
      subst this
      obtain ⟨d, pc⟩ := x
      dsimp only at hy; subst hy
      exact ih _ ((hra d mid).1 ht) 0 _ rfl rfl
    | succ k =>
      obtain ⟨m, hm, hr⟩ := hr
      exact ih m (hm mid ht) k y hr hy

/-- What a procedure specification says of a run of the procedure that reached the return address,
outside the code. -/
public theorem post_of_run {P : Program} [Layout P] {entry ra : Int64}
    {Pre : MachineData → Prop} {Post : MachineData → MachineData → Prop} {d d' : MachineData}
    {k : Nat} (hout : ¬ Kraken.Program.ContainsAddr P ra)
    (hrun : Reaches P.toExecutable k ⟨d, entry⟩ ⟨d', ra⟩)
    (hspec : P.toExecutable.ProcSpec entry ra Pre Post) (hpre : Pre d) : Post d d' :=
  (post_of_reaches (fun d post => step1_outside hout d post) (fun _ h => h.1) (hspec d hpre) k _
    hrun rfl).2

/-- The contents the memory holds at `p` when a call returns are what a load reads there. -/
public theorem bytes_of_ret {N : Nat} {X Y : List UInt8} {p : BitVec 64} {R : Mem 64 → Prop}
    {ra : Int64} {d d' : MachineData} (h : SysV.Ret N (Eq (X.At p) ⋆ R) ra d d')
    (hX : X.length = stateBytes) (hl : d'.dmem.loadBytes p stateBytes = some Y) : X = Y := by
  obtain ⟨-, -, -, hmem⟩ := h
  rw [sep_comm_l (Reserve _ _), sep_comm_l (Owned _ _)] at hmem
  exact Option.some.inj
    ((Mem.loadBytes_sep _ _ stateBytes _ _ hmem hX (by decide)).symm.trans hl)

end GoldilocksAsm
