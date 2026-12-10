module

public import GoldilocksAsm.OnAttestation
import Kraken.X64.Sep

/-! # The attestation branch: the refinement

The formal specification moves a store by `Store.onAttestation`. The concrete side moves a region by
a call of the procedure `onAttestationProg n`. This file defines that move as a relation
(`Transition`), from the execution `step1` of kraken's semantics alone, and proves the one-step
correspondence (`transition_refines`): through the abstraction function `absStore` (`Region.lean`),
an accepted transition is the step `Store.onAttestation` of the formal specification, and a
rejected one leaves the store as it was. From that it proves the inclusion of behaviours
(`run_refines`): every finite sequence of transitions (`Run`) from a region with no items ends in a
region that stands for a store the formal specification allows.

The correspondence follows from the specification of the procedure, `onAttestation_spec`
(`OnAttestation.lean`), and the inclusion from the correspondence by induction on the sequence. -/

namespace GoldilocksAsm

open Consensus.Goldilocks
open Kraken (WellFormedLayout Layout Labels)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

/-! ## The concrete transition relation -/

/-- One step of kraken's semantics, as a relation between machine states: `y` is a state that
`step1` allows after `x`. (`step1 e x post` says that every state the step from `x` can produce
satisfies `post`, so `y` is such a state when it satisfies every such `post`.) -/
@[expose] public def Moves (e : Executable) (x y : MachineState) : Prop :=
  ∀ post : MachineState → Prop, step1 e x post → post y

/-- `k` steps of kraken's semantics lead from `x` to `y`. -/
@[expose] public def Reaches (e : Executable) : Nat → MachineState → MachineState → Prop
  | 0, x, y => x = y
  | k + 1, x, y => ∃ m, Moves e x m ∧ Reaches e k m y

/-- **The transition relation of the concrete side.** `Transition n B w B' r`: a call of the
procedure `onAttestationProg n` on a region with contents `B`, with the six words `w` as the
argument, can return with the region holding `B'` and the value `r`.

That is: there is a machine state `t` at the label `onAttestation` that satisfies the System V
AMD64 convention for a call (`SysV.Call`, with the return address `ra` on top of the stack), holds
`B` at the pointer `p` and passes `p` and `w` as the arguments; the return address is outside the
code of the procedure, as the caller's code is; and some number of steps of kraken's semantics
leads from `t` to a state at `ra` in which the memory at `p` reads as `B'` and `rax` is `r`. -/
@[expose] public def Transition (n : Nat) [Layout (onAttestationProg n)]
    (B : Region) (w : Item) (B' : Region) (r : BitVec 64) : Prop :=
  ∃ (p : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) (t s' : MachineData) (k : Nat),
    ¬ Kraken.Program.ContainsAddr (onAttestationProg n) ra ∧
    SysV.Call 0 (StackArg w.f2 t.regs.rsp.toBitVec ⋆ (Eq (B.bytes.At p) ⋆ R)) ra t ∧ Args p w t ∧
    Reaches (onAttestationProg n).toExecutable k
      ⟨t, @Labels.label! (onAttestationProg n).toExecutable.labels "onAttestation"⟩ ⟨s', ra⟩ ∧
    s'.dmem.loadBytes p regionBytes = some B'.bytes ∧ s'.regs.rax.toBitVec = r

/-! ## From "every execution" to "this execution" -/

/-- At an address outside the code of the program, a step of kraken's semantics leaves the machine
state as it is. -/
private theorem step1_outside {p : Program} [Layout p] {pc : Int64}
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
private theorem post_of_reaches {e : Executable} {ra : Int64} {post : MachineState → Prop}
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

/-! ## The one-step correspondence -/

/-- **The one-step correspondence.** For parameters `P` of the formal specification whose number of
validators `n` fits in 64 bits: every transition of the concrete side, from a region `B` that
satisfies the invariant of the concrete side to a region `B'` with the value `r`, keeps the
invariant, and

- either it is accepted (`r` is 1), the six words `w` decode to an attestation `a`, and the store
  `B'` stands for is `Store.onAttestation` applied to `a` and the store `B` stands for;
- or it is rejected (`r` is 0), and `B'` stands for the same store as `B`.

The hypotheses are among those of `onAttestation_spec`: that `n` fits in 64 bits, kraken's
assumption on the placement of the program (`WellFormedLayout`), and the invariant. -/
public theorem transition_refines (P : Params) (hn : P.n < 2 ^ 64) {ACP : Type} (acp₀ : ACP)
    [WellFormedLayout (onAttestationProg P.n)] (B B' : Region) (w : Item) (r : BitVec 64)
    (hI : Inv P.n B.bytes) (h : Transition P.n B w B' r) :
    Inv P.n B'.bytes ∧
    ((r = 1#64 ∧ ∃ a, decode? P.n w = some a ∧
        absStore (P := P) acp₀ B'.bytes = Store.onAttestation (absStore acp₀ B.bytes) a) ∨
     (r = 0#64 ∧ absStore (P := P) acp₀ B'.bytes = absStore acp₀ B.bytes)) := by
  obtain ⟨p, ra, R, t, s', k, hout, hcall, hargs, hrun, hload, hr⟩ := h
  have hspec := onAttestation_spec P hn acp₀ B w p ra R t ⟨hcall, hargs, hI⟩
  obtain ⟨-, B'', ⟨-, -, -, hmem⟩, hI', hcase, -⟩ :=
    post_of_reaches (fun d post => step1_outside hout d post) (fun _ h => h.1) hspec k _ hrun rfl
  dsimp only at hmem hcase
  rw [sep_comm_l (StackArg _ _), sep_comm_l (Reserve _ _), sep_comm_l (Owned _ _)] at hmem
  have hl := Mem.loadBytes_sep _ _ regionBytes _ _ hmem B''.size (by decide)
  have hB : B''.bytes = B'.bytes := Option.some.inj (hl.symm.trans hload)
  rw [hB] at hI' hcase
  refine ⟨hI', ?_⟩
  rcases hcase with ⟨hax, hBB⟩ | ⟨hax, a, ha, hat⟩
  · refine .inr ⟨hr.symm.trans hax, ?_⟩
    rw [← hB, hBB]
  · exact .inl ⟨hr.symm.trans hax, a, ha, absStore_onAttestation acp₀ hat⟩

/-! ## The inclusion of behaviours -/

/-- A finite sequence of transitions of the concrete side. `Run n B l B'`: the calls `l`, each given
by its six words and the value it returned, lead in order from a region with contents `B` to one
with contents `B'`, each call starting from the region the one before left. -/
@[expose] public def Run (n : Nat) [Layout (onAttestationProg n)] (B : Region) :
    List (Item × BitVec 64) → Region → Prop
  | [], B' => B = B'
  | (w, r) :: l, B' => ∃ M, Transition n B w M r ∧ Run n M l B'

/-- The accepted inputs of a sequence of calls, decoded: the attestations that the six words of the
calls that returned 1 stand for, in order. -/
@[expose] public def accepted (n : Nat) (l : List (Item × BitVec 64)) : List (FG.Att n) :=
  l.filterMap fun c => if c.2 = 1#64 then decode? n c.1 else none

/-- A region with no items satisfies the invariant of the concrete side. -/
private theorem Inv_of_count {n : Nat} {B : List UInt8} (h : count B = 0) : Inv n B :=
  ⟨by rw [h]; exact Nat.zero_le _, fun i hi => by rw [h] at hi; exact absurd hi (Nat.not_lt_zero i)⟩

/-- A region with no items stands for the initial store. -/
private theorem absStore_of_count {P : Params} {ACP : Type} (acp₀ : ACP) {B : List UInt8}
    (h : count B = 0) : absStore (P := P) acp₀ B = Store.init acp₀ := by
  unfold absStore atts; rw [h]; rfl

/-- The inclusion, from any region that satisfies the invariant: the steps of the formal
specification lead from the store the first region stands for to the one the last stands for,
which is `Store.addAtts` of the accepted inputs. -/
private theorem run_from (P : Params) (hn : P.n < 2 ^ 64) {ACP : Type} (acp₀ : ACP)
    [WellFormedLayout (onAttestationProg P.n)] :
    ∀ (l : List (Item × BitVec 64)) (B B' : Region), Inv P.n B.bytes → Run P.n B l B' →
      Relation.ReflTransGen Store.Step (absStore (P := P) acp₀ B.bytes) (absStore acp₀ B'.bytes) ∧
      absStore (P := P) acp₀ B'.bytes = (absStore acp₀ B.bytes).addAtts (accepted P.n l)
  | [], B, B', _, h => by
    have : B = B' := h
    subst this
    exact ⟨.refl, rfl⟩
  | (w, r) :: l, B, B', hI, ⟨M, ht, hr⟩ => by
    obtain ⟨hM, hc⟩ := transition_refines P hn acp₀ B M w r hI ht
    obtain ⟨hreach, heq⟩ := run_from P hn acp₀ l M B' hM hr
    rcases hc with ⟨h1, a, ha, hstep⟩ | ⟨h0, hsame⟩
    · have hacc : accepted P.n ((w, r) :: l) = a :: accepted P.n l := by
        unfold accepted
        rw [List.filterMap_cons]
        dsimp only
        rw [ite_eq_left h1, ha]
      refine ⟨.head (.inr ⟨a, hstep⟩) hreach, ?_⟩
      rw [heq, hacc, hstep]; rfl
    · have hne : ¬ r = 1#64 := by rw [h0]; decide
      have hacc : accepted P.n ((w, r) :: l) = accepted P.n l := by
        unfold accepted
        rw [List.filterMap_cons]
        dsimp only
        rw [ite_eq_right hne]
      rw [hsame] at hreach heq
      exact ⟨hreach, by rw [heq, hacc]⟩

/-- **The inclusion of behaviours.** For parameters `P` of the formal specification whose number of
validators `n` fits in 64 bits: every finite sequence `l` of transitions of the concrete side that
starts from a region `B₀` with no items ends in a region `B` that stands for a store the formal
specification allows. That store is reachable (`Store.Reachable acp₀`), and it is
`Store.addAtts` applied to the initial store and the accepted inputs of `l`, decoded.

The hypotheses are among those of `onAttestation_spec`: that `n` fits in 64 bits, and kraken's
assumption on the placement of the program (`WellFormedLayout`). -/
public theorem run_refines (P : Params) (hn : P.n < 2 ^ 64) {ACP : Type} (acp₀ : ACP)
    [WellFormedLayout (onAttestationProg P.n)] (B₀ B : Region) (l : List (Item × BitVec 64))
    (h0 : count B₀.bytes = 0) (h : Run P.n B₀ l B) :
    Store.Reachable acp₀ (absStore (P := P) acp₀ B.bytes) ∧
    absStore (P := P) acp₀ B.bytes = (Store.init acp₀).addAtts (accepted P.n l) := by
  have hr := run_from P hn acp₀ l B₀ B (Inv_of_count h0) h
  rw [absStore_of_count acp₀ h0] at hr
  exact hr

end GoldilocksAsm
