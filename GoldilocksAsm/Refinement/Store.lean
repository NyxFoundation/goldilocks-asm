module

public import GoldilocksAsm.OnAttestation.Correctness
public import GoldilocksAsm.OnBlock.Correctness
public import GoldilocksAsm.Common.ConcreteState.RecordPart
public import GoldilocksAsm.Refinement.Execution
public import GoldilocksAsm.Common.ConcreteState.Initial
import Kraken.X64.Sep

/-! # The refinement: the FG store

The abstract specification moves a store by `Store.onAttestation` and by `Store.onBlock`. The
concrete side moves a concrete state by a call of the procedure `onAttestationProg n` or of the
procedure `onBlockProg n δt`. This file defines that move as a relation (`Transition`), from the
execution `step1` of kraken's semantics alone (`Refinement/Execution.lean`), and proves the forward
simulation (`transition_refines`): under the abstraction relation `Abs`
(`Common/ConcreteState/Abstraction.lean`), an accepted transition is a step of the abstract
specification (`Store.onAttestation` for the first procedure; `Store.onBlock`, for every block with
the fields of the abstract value of the argument, for the second), and a rejected one leaves the
store as it was. From that it proves the trace inclusion (`run_refines`): for every finite sequence
of transitions (`Run`) from the initial concrete state, with the calls of the two procedures in any
order, and whatever block is chosen for each accepted block call, applying the accepted calls in
order to the initial store gives a store the abstract specification allows, and the last concrete
state is related to it.

The forward simulation follows from the specifications of the procedures, `onAttestation_spec`
(`OnAttestation/Correctness.lean`) and `onBlock_sigma` (`OnBlock/Correctness.lean`: `onBlock_spec`
with the parts after the part of `Σ`), and the trace inclusion from the forward simulation by
induction on the sequence. -/

namespace GoldilocksAsm

open Consensus.Goldilocks
open Kraken (WellFormedLayout Layout Labels)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

/-! ## The concrete transition relation -/

/-- A call of the procedure of the attestation handler. `AttestationCall n B w B' r`: a call of the
procedure `onAttestationProg n` on a concrete state with contents `B`, with the six quadwords `w` as
the argument, can return with the concrete state holding `B'` and the value `r`.

That is: there is a machine state `t` at the label `onAttestation` that satisfies the System V
AMD64 convention for a call (`SysV.Call`, with the return address `ra` on top of the stack), holds
`B` at the pointer `p` and passes `p` and `w` as the arguments; the return address is outside the
code of the procedure, as the caller's code is; and some number of steps of kraken's semantics
leads from `t` to a state at `ra` in which the memory at `p` reads as `B'` and `rax` is `r`. -/
@[expose] public def AttestationCall (n : Nat) [Layout (onAttestationProg n)]
    (B : ConcreteState) (w : Item) (B' : ConcreteState) (r : BitVec 64) : Prop :=
  ∃ (p : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) (t s' : MachineData) (k : Nat),
    ¬ Kraken.Program.ContainsAddr (onAttestationProg n) ra ∧
    SysV.Call 0 (StackArg w.f2 t.regs.rsp.toBitVec ⋆ (Eq (B.bytes.At p) ⋆ R)) ra t ∧ Args p w t ∧
    Reaches (onAttestationProg n).toExecutable k
      ⟨t, @Labels.label! (onAttestationProg n).toExecutable.labels "onAttestation"⟩ ⟨s', ra⟩ ∧
    s'.dmem.loadBytes p stateBytes = some B'.bytes ∧ s'.regs.rax.toBitVec = r

/-- A call of the procedure of the block handler. `BlockCall n δt B A B' r`: a call of the procedure
`onBlockProg n δt` on a concrete state with contents `B`, with a block argument with contents `A`,
can return with the concrete state holding `B'` and the value `r`.

It reads as `AttestationCall`, at the label `onBlock`: the state `t` holds `B` at the pointer `p`
and `A` (of the size of a block argument) at the pointer `q`, apart from each other, and passes `p`
and `q` as the arguments. -/
@[expose] public def BlockCall (n δt : Nat) [Layout (onBlockProg n δt)]
    (B : ConcreteState) (A : List UInt8) (B' : ConcreteState) (r : BitVec 64) : Prop :=
  ∃ (p q : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) (t s' : MachineData) (k : Nat),
    ¬ Kraken.Program.ContainsAddr (onBlockProg n δt) ra ∧
    SysV.Call 0 (Eq (B.bytes.At p) ⋆ (Eq (A.At q) ⋆ R)) ra t ∧ BlockArgs p q t ∧
    A.length = argBytes ∧
    Reaches (onBlockProg n δt).toExecutable k
      ⟨t, @Labels.label! (onBlockProg n δt).toExecutable.labels "onBlock"⟩ ⟨s', ra⟩ ∧
    s'.dmem.loadBytes p stateBytes = some B'.bytes ∧ s'.regs.rax.toBitVec = r

/-- **The transition relation of the concrete side.** `Transition n δt B c B' r`: the call `c` — of
the procedure of the attestation handler with six quadwords (`.inl w`), or of the procedure of the
block handler with the contents of a block argument (`.inr A`) — on a concrete state with contents
`B` can return with the concrete state holding `B'` and the value `r`. -/
@[expose] public def Transition (n δt : Nat) [Layout (onAttestationProg n)]
    [Layout (onBlockProg n δt)] (B : ConcreteState) :
    Item ⊕ List UInt8 → ConcreteState → BitVec 64 → Prop
  | .inl w, B', r => AttestationCall n B w B' r
  | .inr A, B', r => BlockCall n δt B A B' r

/-! ## Forward simulation -/

/-- What the specifications of the two procedures say of one transition: what `transition_refines`
says, and that the quadwords after the part of `Σ` are as they were. -/
public theorem transition_spec (P : Params) (hN : P.n ≤ validatorLimit) (hδ : P.δt < 2 ^ 64)
    {ACP : Type} [WellFormedLayout (onAttestationProg P.n)]
    [WellFormedLayout (onBlockProg P.n P.δt)] (B B' : ConcreteState) (c : Item ⊕ List UInt8)
    (r : BitVec 64) (st : Store P ACP) (hI : Inv P.n B.bytes) (hA : Abs B.bytes st)
    (h : Transition P.n P.δt B c B' r) :
    Inv P.n B'.bytes ∧ (∀ j, sigmaQwords ≤ j → qwordAt B'.bytes j = qwordAt B.bytes j) ∧
    ((r = 1#64 ∧
        match c with
        | .inl w => ∃ a, absItem? P.n w = some a ∧ Abs B'.bytes (Store.onAttestation st a)
        | .inr A => ∃ a, absArg P.n A = some a ∧ ∀ blk : NodeBlock P ACP, a.Of blk →
            ∃ st', Store.onBlock st blk = some st' ∧ Abs B'.bytes st') ∨
     (r = 0#64 ∧ Abs B'.bytes st)) := by
  cases c with
  | inl w =>
    have hn : P.n < 2 ^ 64 := Nat.lt_of_le_of_lt hN (by decide)
    have acp₀ : ACP := st.F.acPayload
    obtain ⟨p, ra, R, t, s', k, hout, hcall, hargs, hrun, hload, hr⟩ := h
    have hspec := onAttestation_spec P hn acp₀ B w p ra R t ⟨hcall, hargs, hI⟩
    obtain ⟨-, B'', ⟨-, -, -, hmem⟩, hI', hcase, -⟩ :=
      post_of_reaches (fun d post => step1_outside hout d post) (fun _ h => h.1) hspec k _ hrun rfl
    dsimp only at hmem hcase
    rw [sep_comm_l (StackArg _ _), sep_comm_l (Reserve _ _), sep_comm_l (Owned _ _)] at hmem
    have hl := Mem.loadBytes_sep _ _ stateBytes _ _ hmem B''.size (by decide)
    have hB : B''.bytes = B'.bytes := Option.some.inj (hl.symm.trans hload)
    rw [hB] at hI' hcase
    rcases hcase with ⟨hax, hBB⟩ | ⟨hax, hrest, a, ha, hat⟩
    · refine ⟨hI', fun j _ => by rw [← hB, hBB], .inr ?_⟩
      refine ⟨hr.symm.trans hax, ?_⟩
      rw [← hB, hBB]; exact hA
    · exact ⟨hI', after_of_rest hrest,
        .inl ⟨hr.symm.trans hax, a, ha, hA.onAttestation acp₀ hrest hat⟩⟩
  | inr A =>
    obtain ⟨p, q, ra, R, t, s', k, hout, hcall, hargs, hlen, hrun, hload, hr⟩ := h
    have hspec := onBlock_sigma P hN hδ B A st p q ra R t ⟨hcall, hargs, hlen, hI, hA⟩
    obtain ⟨-, B'', ⟨-, -, -, hmem⟩, hI', hafter, hcase, -⟩ :=
      post_of_reaches (fun d post => step1_outside hout d post) (fun _ h => h.1) hspec k _ hrun rfl
    dsimp only at hmem hcase
    rw [sep_comm_l (Reserve _ _), sep_comm_l (Owned _ _)] at hmem
    have hl := Mem.loadBytes_sep _ _ stateBytes _ _ hmem B''.size (by decide)
    have hB : B''.bytes = B'.bytes := Option.some.inj (hl.symm.trans hload)
    rw [hB] at hI' hafter hcase
    refine ⟨hI', hafter, ?_⟩
    rcases hcase with ⟨hax, hBB⟩ | ⟨hax, a, hd, hall⟩
    · refine .inr ⟨hr.symm.trans hax, ?_⟩
      rw [← hB, hBB]; exact hA
    · exact .inl ⟨hr.symm.trans hax, a, hd, hall⟩

/-- **Forward simulation.** For parameters `P` of the abstract specification whose number of
validators `n` is at most `validatorLimit` and whose `δt` fits in 64 bits, a concrete state `B` that
satisfies the representation invariant, and every store `st` that `B` is in the abstraction relation
with: every transition of the concrete side from `B`, to a concrete state `B'` with the value `r`,
keeps the representation invariant, and

- either it is accepted (`r` is 1), and then: for a call of the procedure of the attestation
  handler, the abstract value of the six quadwords `w` is an attestation `a`, and `B'` is in the
  abstraction relation with `Store.onAttestation st a`; for a call of the procedure of the block
  handler, the argument has an abstract value `a`, and for every block `blk` with the fields of `a`
  (`a.Of blk`), `Store.onBlock st blk` is some store `st'` and `B'` is in the abstraction relation
  with `st'`;
- or it is rejected (`r` is 0), and `B'` is in the abstraction relation with `st`.

The hypotheses are among those of `onAttestation_spec` and `onBlock_spec`: that `n` is at most
`validatorLimit` (so it fits in 64 bits), that `δt` fits in 64 bits, kraken's assumption on the
placement of the two programs (`WellFormedLayout`), the representation invariant, and the
abstraction relation. -/
public theorem transition_refines (P : Params) (hN : P.n ≤ validatorLimit) (hδ : P.δt < 2 ^ 64)
    {ACP : Type} [WellFormedLayout (onAttestationProg P.n)]
    [WellFormedLayout (onBlockProg P.n P.δt)] (B B' : ConcreteState) (c : Item ⊕ List UInt8)
    (r : BitVec 64) (st : Store P ACP) (hI : Inv P.n B.bytes) (hA : Abs B.bytes st)
    (h : Transition P.n P.δt B c B' r) :
    Inv P.n B'.bytes ∧
    ((r = 1#64 ∧
        match c with
        | .inl w => ∃ a, absItem? P.n w = some a ∧ Abs B'.bytes (Store.onAttestation st a)
        | .inr A => ∃ a, absArg P.n A = some a ∧ ∀ blk : NodeBlock P ACP, a.Of blk →
            ∃ st', Store.onBlock st blk = some st' ∧ Abs B'.bytes st') ∨
     (r = 0#64 ∧ Abs B'.bytes st)) :=
  let ⟨h1, _, h2⟩ := transition_spec P hN hδ B B' c r st hI hA h
  ⟨h1, h2⟩

/-! ## Trace inclusion -/

/-- A finite sequence of transitions of the concrete side. `Run n δt B l B'`: the calls `l`, each
given by its argument (the six quadwords of a call of the procedure of the attestation handler, or
the contents of the block argument of a call of the procedure of the block handler) and the value it
returned, lead in order from a concrete state with contents `B` to one with contents `B'`, each call
starting from the concrete state the one before left. -/
@[expose] public def Run (n δt : Nat) [Layout (onAttestationProg n)] [Layout (onBlockProg n δt)]
    (B : ConcreteState) : List ((Item ⊕ List UInt8) × BitVec 64) → ConcreteState → Prop
  | [], B' => B = B'
  | (c, r) :: l, B' => ∃ M, Transition n δt B c M r ∧ Run n δt M l B'

/-- The abstract values of the accepted inputs of a sequence of calls: for the calls that returned
1, in order, the attestation the six quadwords stand for, or the abstract value of the block
argument. -/
@[expose] public def accepted (n : Nat) (l : List ((Item ⊕ List UInt8) × BitVec 64)) :
    List (FG.Att n ⊕ BlockArg n) :=
  l.filterMap fun c =>
    if c.2 = 1#64 then
      match c.1 with
      | .inl w => (absItem? n w).map .inl
      | .inr A => (absArg n A).map .inr
    else none

/-- A step of the abstract specification chosen for an accepted input: the attestation itself, or a
block with the fields of the abstract value of the block argument. -/
@[expose] public def Chosen {P : Params} {ACP : Type} :
    FG.Att P.n ⊕ BlockArg P.n → FG.Att P.n ⊕ NodeBlock P ACP → Prop
  | .inl a, .inl a' => a = a'
  | .inr a, .inr blk => a.Of blk
  | _, _ => False

/-- The steps `e` applied in order from the store `st`: `Store.onAttestation` for an attestation,
`Store.onBlock` for a block. It is none when some `Store.onBlock` is none. -/
@[expose] public noncomputable def applyAll {P : Params} {ACP : Type} (st : Store P ACP) :
    List (FG.Att P.n ⊕ NodeBlock P ACP) → Option (Store P ACP)
  | [] => some st
  | .inl a :: e => applyAll (Store.onAttestation st a) e
  | .inr blk :: e => (Store.onBlock st blk).bind fun st' => applyAll st' e

/-- An accepted call of the procedure of the attestation handler is the next accepted input. -/
private theorem accepted_cons_att {n : Nat} {w : Item} {r : BitVec 64} {a : FG.Att n}
    (l : List ((Item ⊕ List UInt8) × BitVec 64)) (hr : r = 1#64) (ha : absItem? n w = some a) :
    accepted n ((.inl w, r) :: l) = .inl a :: accepted n l := by
  simp only [accepted, List.filterMap_cons, hr, ↓reduceIte, ha, Option.map_some]

/-- An accepted call of the procedure of the block handler is the next accepted input. -/
private theorem accepted_cons_block {n : Nat} {A : List UInt8} {r : BitVec 64} {a : BlockArg n}
    (l : List ((Item ⊕ List UInt8) × BitVec 64)) (hr : r = 1#64) (ha : absArg n A = some a) :
    accepted n ((.inr A, r) :: l) = .inr a :: accepted n l := by
  simp only [accepted, List.filterMap_cons, hr, ↓reduceIte, ha, Option.map_some]

/-- A rejected call is not among the accepted inputs. -/
private theorem accepted_cons_rejected {n : Nat} {c : Item ⊕ List UInt8} {r : BitVec 64}
    (l : List ((Item ⊕ List UInt8) × BitVec 64)) (hr : r = 0#64) :
    accepted n ((c, r) :: l) = accepted n l := by
  have hne : ¬ r = 1#64 := by rw [hr]; decide
  simp only [accepted, List.filterMap_cons, hne, ↓reduceIte]

/-- The trace inclusion, from any concrete state that satisfies the representation invariant and any
store it is in the abstraction relation with: whatever steps are chosen for the accepted inputs,
they apply, the steps of the abstract specification lead from that store to the result, and the last
concrete state is related to it. -/
private theorem run_from (P : Params) (hN : P.n ≤ validatorLimit) (hδ : P.δt < 2 ^ 64) {ACP : Type}
    [WellFormedLayout (onAttestationProg P.n)] [WellFormedLayout (onBlockProg P.n P.δt)] :
    ∀ (l : List ((Item ⊕ List UInt8) × BitVec 64)) (B B' : ConcreteState) (st : Store P ACP),
      Inv P.n B.bytes → Abs B.bytes st → Run P.n P.δt B l B' →
      ∀ e : List (FG.Att P.n ⊕ NodeBlock P ACP), List.Forall₂ Chosen (accepted P.n l) e →
        ∃ st', applyAll st e = some st' ∧ Relation.ReflTransGen Store.Step st st' ∧
          Abs B'.bytes st'
  | [], B, B', st, _, hA, h, e, he => by
    obtain rfl : B = B' := h
    cases he
    exact ⟨st, rfl, .refl, hA⟩
  | (c, r) :: l, B, B', st, hI, hA, ⟨M, ht, hr⟩, e, he => by
    obtain ⟨hM, hc⟩ := transition_refines P hN hδ B M c r st hI hA ht
    rcases hc with ⟨h1, hstep⟩ | ⟨h0, hsame⟩
    · cases c with
      | inl w =>
        -- an accepted attestation: the step `Store.onAttestation`
        obtain ⟨a, ha, hstep⟩ := hstep
        rw [accepted_cons_att l h1 ha] at he
        obtain _ | @⟨_, x, _, e, hx, he⟩ := he
        obtain a' | blk := x
        · obtain rfl : a = a' := hx
          obtain ⟨st', hap, hreach, hrel⟩ := run_from P hN hδ l M B' _ hM hstep hr e he
          exact ⟨st', hap, .head (.inr ⟨a, rfl⟩) hreach, hrel⟩
        · exact absurd hx id
      | inr A =>
        -- an accepted block: the step `Store.onBlock`, for the block chosen
        obtain ⟨a, hd, hall⟩ := hstep
        rw [accepted_cons_block l h1 hd] at he
        obtain _ | @⟨_, x, _, e, hx, he⟩ := he
        obtain a' | blk := x
        · exact absurd hx id
        · obtain ⟨st₁, hon, hrel₁⟩ := hall blk hx
          obtain ⟨st', hap, hreach, hrel⟩ := run_from P hN hδ l M B' st₁ hM hrel₁ hr e he
          refine ⟨st', ?_, .head (.inl ⟨blk, hon⟩) hreach, hrel⟩
          show (Store.onBlock st blk).bind (fun st' => applyAll st' e) = some st'
          rw [hon]; exact hap
    · -- a rejected call: no step
      rw [accepted_cons_rejected l h0] at he
      exact run_from P hN hδ l M B' st hM hsame hr e he

/-- **Trace inclusion.** For parameters `P` of the abstract specification whose number of validators
`n` is at most `validatorLimit` and whose `δt` and genesis root fit in 64 bits: for every finite
sequence `l` of transitions of the concrete side — calls of the two procedures in any order — that
starts from the initial concrete state and ends in a concrete state `B`, and for every list `e` that
chooses, for each accepted input of `l` in order, the attestation itself or a block with the fields
of the abstract value of the block argument (`Chosen`): applying `e` in order from the initial store
(`Store.onAttestation` for an attestation, `Store.onBlock` for a block) gives a store — every
`Store.onBlock` is some — that the abstract specification allows (`Store.Reachable acp₀`), and `B`
is in the abstraction relation with it.

The hypotheses are those of `onAttestation_spec` and `onBlock_spec` that do not concern one call
(that `n` is at most `validatorLimit`, that `δt` fits in 64 bits, and kraken's assumption on the
placement of the two programs, `WellFormedLayout`), and that the genesis root fits in 64 bits. -/
public theorem run_refines (P : Params) (hN : P.n ≤ validatorLimit) (hδ : P.δt < 2 ^ 64)
    (hg : P.genesisRoot < 2 ^ 64) {ACP : Type} (acp₀ : ACP)
    [WellFormedLayout (onAttestationProg P.n)] [WellFormedLayout (onBlockProg P.n P.δt)]
    (B : ConcreteState) (l : List ((Item ⊕ List UInt8) × BitVec 64))
    (h : Run P.n P.δt (initState P.genesisRoot) l B)
    (e : List (FG.Att P.n ⊕ NodeBlock P ACP)) (he : List.Forall₂ Chosen (accepted P.n l) e) :
    ∃ st, applyAll (Store.init acp₀) e = some st ∧ Store.Reachable acp₀ st ∧ Abs B.bytes st :=
  run_from P hN hδ l (initState P.genesisRoot) B (Store.init acp₀)
    (Inv_init _ _) (Abs_init P hN hg acp₀) h e he

end GoldilocksAsm
