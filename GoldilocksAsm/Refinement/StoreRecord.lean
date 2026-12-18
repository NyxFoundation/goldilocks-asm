module

public import GoldilocksAsm.Refinement.Store
public import GoldilocksAsm.Attest.Correctness
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Trace
import GoldilocksAsm.NodeOnTick.AttestSpec
import Kraken.X64.Sep

/-! # The refinement: the FG store and the record

The state of the FG of a validator in the abstract specification is a store and a record
(`FGState`), and one step of it is a call of the FG (`FGLabel.Step`): `fg_on_attestation`,
`fg_on_block` or `fg_attest`. The concrete side moves the parts of `Σ` and `Λ` of a concrete state
by a call of the procedures `onAttestationProg n`, `onBlockProg n δt` and `attestProg n`. This file
defines that move as a relation (`FGTransition`), from the execution `step1` of kraken's semantics
alone, and proves the forward simulation (`fgTransition_refines`) and, by induction on the sequence
of calls, the trace inclusion (`fgRun_refines`).

The forward simulation follows from that of the FG store (`Refinement/Store.lean`), whose two
procedures leave the part of `Λ` as it was, and from the procedure of the attestation duty on the
two parts (`attest_parts`, `Attest/Correctness.lean`). -/

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks
open Kraken (WellFormedLayout Layout Labels)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

/-! ## The concrete transition relation -/

/-- A call of the procedure of the attestation duty. `AttestCall n B v src B' r W'`: a call of the
procedure `attestProg n` on a concrete state with contents `B`, with the validator `v` and the root
`src` of the source as the arguments, can return with the concrete state holding `B'`, the value `r`
and `W'` in the attestation output.

It reads as `BlockCall`, at the label `attest`: the state `t` holds `B` at the pointer `p` and some
contents `W` of the size of an attestation output at the pointer `q`, apart from each other, and
passes `p`, `v`, `src` and `q` as the arguments. -/
@[expose] public def AttestCall (n : Nat) [Layout (attestProg n)] (B : ConcreteState)
    (v src : BitVec 64) (B' : ConcreteState) (r : BitVec 64) (W' : List UInt8) : Prop :=
  ∃ (p q : BitVec 64) (W : List UInt8) (ra : Int64) (R : Mem 64 → Prop) (t s' : MachineData)
    (k : Nat),
    ¬ Kraken.Program.ContainsAddr (attestProg n) ra ∧
    SysV.Call 0 (Eq (B.bytes.At p) ⋆ (Eq (W.At q) ⋆ R)) ra t ∧ AttestArgs p v src q t ∧
    W.length = attBytes ∧
    Reaches (attestProg n).toExecutable k
      ⟨t, @Labels.label! (attestProg n).toExecutable.labels "attest"⟩ ⟨s', ra⟩ ∧
    s'.dmem.loadBytes p stateBytes = some B'.bytes ∧ s'.regs.rax.toBitVec = r ∧
    s'.dmem.loadBytes q attBytes = some W'

/-- The argument of a call of one of the three procedures of the FG: the six quadwords of an
attestation, the contents of a block argument, or the validator and the root of the source of the
attestation duty. -/
public abbrev FGCall : Type := (Item ⊕ List UInt8) ⊕ (BitVec 64 × BitVec 64)

/-- **The transition relation of the concrete side.** `FGTransition n δt B c B' r W`: the call `c`
on a concrete state with contents `B` can return with the concrete state holding `B'`, the value `r`
and `W` in its output. The procedures of the two handlers have no output, and `W` is empty for
them. -/
@[expose] public def FGTransition (n δt : Nat) [Layout (onAttestationProg n)]
    [Layout (onBlockProg n δt)] [Layout (attestProg n)] (B : ConcreteState) :
    FGCall → ConcreteState → BitVec 64 → List UInt8 → Prop
  | .inl c, B', r, W => Transition n δt B c B' r ∧ W = []
  | .inr (v, src), B', r, W => AttestCall n B v src B' r W

/-! ## Calls of the abstract specification -/

/-- The argument of a call of the FG in the abstract specification: an attestation, a block, or the
block that is the source of the attestation duty. -/
public abbrev FGInput (P : Params) (ACP : Type) : Type :=
  (FG.Att P.n ⊕ NodeBlock P ACP) ⊕ NodeBlock P ACP

/-- The argument of a call has an abstract value. -/
@[expose] public def HasValue (n : Nat) : FGCall → Prop
  | .inl (.inl w) => ∃ a, absItem? n w = some a
  | .inl (.inr A) => ∃ a, absArg n A = some a
  | .inr (v, _) => v.toNat < n

/-- `x` fits the abstract value of the argument of a call: it is the attestation the six quadwords
stand for, a block with the fields of the abstract value of the block argument, or a block with the
root of the source. -/
@[expose] public def InputOf {P : Params} {ACP : Type} : FGCall → FGInput P ACP → Prop
  | .inl (.inl w), .inl (.inl a) => absItem? P.n w = some a
  | .inl (.inr A), .inl (.inr blk) => ∃ a, absArg P.n A = some a ∧ a.Of blk
  | .inr (_, src), .inr C => C.root = src.toNat
  | _, _ => False

/-- The validator a call passes, if it passes one, is `self`. -/
@[expose] public def PassesValidator {n : Nat} (self : Fin n) : FGCall → Prop
  | .inl _ => True
  | .inr (v, _) => v.toNat = self.val

/-- `ℓ` is the call of the abstract specification with the argument `x` and with the result that the
returned value `r` and the output `W` stand for: an attestation or a block is accepted (`r` is 1);
the attestation duty returns no attestation (`r` is 1), or the attestation that the six quadwords of
`W` stand for (`r` is 2). -/
@[expose] public def LabelOf {P : Params} {ACP : Type} (r : BitVec 64) (W : List UInt8) :
    FGInput P ACP → FGLabel P ACP → Prop
  | .inl (.inl a), .attestation a' => a' = a ∧ r = 1#64
  | .inl (.inr blk), .block blk' accepted => blk' = blk ∧ accepted = true ∧ r = 1#64
  | .inr C, .attest C' signed => C' = C ∧
      ((r = 1#64 ∧ signed = none) ∨
        (r = 2#64 ∧ ∃ a, signed = some a ∧ absItem? P.n (itemAt W 0) = some a))
  | _, _ => False

/-! ## Forward simulation -/

/-- A change of the part of `Λ` alone keeps the abstraction relation of the part of `Σ`. -/
private theorem Abs.of_record {P : Params} {ACP : Type} {B X : List UInt8} {st : Store P ACP}
    (hn : P.n ≤ validatorLimit) (hI : Inv P.n B) (hA : Abs B st) (h : RecordOnly B X) :
    Abs X st := by
  have h1 : recordAt = 788646 := rfl
  have h2 : sigmaQwords = 786774 := rfl
  rw [Abs_iff, absValue_of_sigma hn hI fun j hj => h.2 j (by omega)]
  exact Abs_iff.1 hA

/-- **Forward simulation, for the FG store and the record.** For parameters `P` of the abstract
specification whose number of validators `n` is at most `validatorLimit` and whose `δt` fits in 64
bits, a concrete state `B` that satisfies the representation invariant of the parts of `Σ` and `Λ`
(`InvFG`), and every state `s` of the FG (a store and a record) that `B` is in the abstraction
relation of these parts with (`AbsFG`): every transition of the concrete side from `B`, to a
concrete state `B'` with the value `r` and the output `W`, keeps the representation invariant, and

- either it is accepted (`r` is not 0), and then the argument has an abstract value, and for every
  argument `x` of the abstract specification that fits it (`InputOf`) and the validator `self` the
  call passes (any validator, when it passes none), there is a call `ℓ` of the abstract
  specification with the argument `x` and the result the procedure returned (`LabelOf`), and a step
  `FGLabel.Step` of `self` by `ℓ` from `s` to a state that `B'` is in the abstraction relation with;
- or it is rejected (`r` is 0), and `B'` is in the abstraction relation with `s`.

The hypotheses are among those of `onAttestation_spec`, `onBlock_spec` and `attest_spec`: the bounds
on `n` and `δt`, kraken's assumption on the placement of the three programs (`WellFormedLayout`),
the representation invariant, and the abstraction relation. -/
public theorem fgTransition_refines (P : Params) (hN : P.n ≤ validatorLimit) (hδ : P.δt < 2 ^ 64)
    {ACP : Type} [WellFormedLayout (onAttestationProg P.n)]
    [WellFormedLayout (onBlockProg P.n P.δt)] [WellFormedLayout (attestProg P.n)]
    (B B' : ConcreteState) (c : FGCall) (r : BitVec 64) (W : List UInt8) (s : FGState P ACP)
    (hI : InvFG P.n B.bytes) (hA : AbsFG B.bytes s) (h : FGTransition P.n P.δt B c B' r W) :
    InvFG P.n B'.bytes ∧
    ((r ≠ 0#64 ∧ HasValue P.n c ∧
        ∀ (self : Fin P.n) (x : FGInput P ACP), PassesValidator self c → InputOf c x →
          ∃ ℓ s', LabelOf r W x ℓ ∧ FGLabel.Step self s ℓ s' ∧ AbsFG B'.bytes s') ∨
     (r = 0#64 ∧ AbsFG B'.bytes s)) := by
  have h10 : (1#64 : BitVec 64) ≠ 0#64 := by decide
  have h20 : (2#64 : BitVec 64) ≠ 0#64 := by decide
  obtain ⟨st, Λ⟩ := s
  obtain ⟨hS, hΛ⟩ := hA
  dsimp only at hS hΛ
  rcases c with c | ⟨v, src⟩
  · -- a handler: the part of `Λ` is as it was
    obtain ⟨ht, rfl⟩ := h
    obtain ⟨hI', hafter, hcase⟩ := transition_spec P hN hδ B B' c r st hI.1 hS ht
    have hΛ' : AbsRecord (recordItems B'.bytes) Λ := by rw [recordItems_of_after hafter]; exact hΛ
    refine ⟨⟨hI', hI.2.of_after hafter⟩, ?_⟩
    rcases hcase with ⟨hr, hstep⟩ | ⟨hr, hS'⟩
    · refine .inl ⟨by rw [hr]; exact h10, ?_⟩
      rcases c with w | A
      · obtain ⟨a, ha, hS'⟩ := hstep
        refine ⟨⟨a, ha⟩, fun self x _ hx => ?_⟩
        rcases x with (a' | blk) | C
        · obtain rfl : a = a' := Option.some.inj (ha.symm.trans hx)
          exact ⟨.attestation a, (Store.onAttestation st a, Λ), ⟨rfl, hr⟩, rfl, hS', hΛ'⟩
        · exact absurd hx id
        · exact absurd hx id
      · obtain ⟨a, ha, hall⟩ := hstep
        refine ⟨⟨a, ha⟩, fun self x _ hx => ?_⟩
        rcases x with (a' | blk) | C
        · exact absurd hx id
        · obtain ⟨a', ha', hb⟩ := hx
          obtain rfl : a = a' := Option.some.inj (ha.symm.trans ha')
          obtain ⟨st', ho, hS'⟩ := hall blk hb
          exact ⟨.block blk true, (st', Λ), ⟨rfl, rfl, hr⟩, .inl ⟨rfl, ho, rfl⟩, hS', hΛ'⟩
        · exact absurd hx id
    · exact .inr ⟨hr, hS', hΛ'⟩
  · -- the attestation duty
    obtain ⟨p, q, W₀, ra, R, t, s', k, hout, hcall, hargs, hlen, hrun, hload, hr, hloadW⟩ := h
    have hspec := attest_parts P.n hN B W₀ Λ p v src q ra R t ⟨hcall, hargs, hlen, hI, hΛ⟩
    obtain ⟨-, B'', W'', hW'', ⟨-, -, -, hmem⟩, hI', hcase⟩ :=
      post_of_reaches (fun d post => step1_outside hout d post) (fun _ h => h.1) hspec k _ hrun rfl
    dsimp only at hmem hcase
    rw [sep_comm_l (Reserve _ _), sep_comm_l (Owned _ _)] at hmem
    have hl := Mem.loadBytes_sep _ _ stateBytes _ _ hmem B''.size (by decide)
    have hB : B''.bytes = B'.bytes := Option.some.inj (hl.symm.trans hload)
    rw [sep_comm_l (Reserve _ _), sep_comm_l (Owned _ _), sep_comm_l (Eq (B''.bytes.At p))] at hmem
    have hlW := Mem.loadBytes_sep _ _ attBytes _ _ hmem hW'' (by decide)
    obtain rfl : W'' = W := Option.some.inj (hlW.symm.trans hloadW)
    rw [hB] at hI' hcase
    have spec := fun hv : v.toNat < P.n => fun C : NodeBlock P ACP =>
      attestValue_absValue (absNodeValue P.n B.bytes) st Λ ⟨v.toNat, hv⟩ C (Abs_iff.1 hS) hΛ
    refine ⟨hI', ?_⟩
    rcases hcase with ⟨hax, hBB, -⟩ | ⟨hax, hBB, hv, hval⟩ | ⟨hax, ho, -, -, hv, a, hval, hit⟩
    · refine .inr ⟨hr.symm.trans hax, ?_⟩
      rw [← hB, hBB]; exact ⟨hS, hΛ⟩
    · refine .inl ⟨by rw [← hr, hax]; exact h10, hv, fun self x hself hx => ?_⟩
      rcases x with x | C
      · exact absurd hx id
      obtain rfl : (⟨v.toNat, hv⟩ : Fin P.n) = self := Fin.ext hself
      have hC : C.root = src.toNat := hx
      rw [← hC] at hval
      obtain ⟨_, -, -, hn⟩ := (spec hv C).2 _ _ hval
      have hatt : st.attest Λ ⟨v.toNat, hv⟩ C = none := Option.map_eq_none_iff.1 hn.symm
      refine ⟨.attest C none, (st, Λ), ⟨rfl, .inl ⟨hr.symm.trans hax, rfl⟩⟩, ⟨rfl, ?_⟩, ?_⟩
      · simp only [hatt, and_self]
      · rw [← hB, hBB]; exact ⟨hS, hΛ⟩
    · refine .inl ⟨by rw [← hr, hax]; exact h20, hv, fun self x hself hx => ?_⟩
      rcases x with x | C
      · exact absurd hx id
      obtain rfl : (⟨v.toNat, hv⟩ : Fin P.n) = self := Fin.ext hself
      have hC : C.root = src.toNat := hx
      rw [← hC] at hval
      obtain ⟨l', hl', hR', hs⟩ := (spec hv C).2 _ _ hval
      obtain ⟨⟨a', Λ'⟩, hatt, ha⟩ := Option.map_eq_some_iff.1 hs.symm
      obtain rfl : a' = a := ha
      rw [hatt] at hR'
      have hrec : recordItems B'.bytes = l' := congrArg AbsNodeValue.record hl'
      refine ⟨.attest C (some a'), (st, Λ'), ⟨rfl, .inr ⟨hr.symm.trans hax, a', rfl, hit⟩⟩,
        ⟨rfl, ?_⟩, Abs.of_record hN hI.1 hS ho, ?_⟩
      · simp only [hatt, and_self]
      · rw [hrec]; exact hR'

/-! ## Trace inclusion -/

/-- A finite sequence of transitions of the concrete side. `FGRun n δt B l B'`: the calls `l`, each
given by its argument, the value it returned and its output, lead in order from a concrete state
with contents `B` to one with contents `B'`, each call starting from the concrete state the one
before left. -/
@[expose] public def FGRun (n δt : Nat) [Layout (onAttestationProg n)] [Layout (onBlockProg n δt)]
    [Layout (attestProg n)] (B : ConcreteState) :
    List (FGCall × BitVec 64 × List UInt8) → ConcreteState → Prop
  | [], B' => B = B'
  | (c, r, W) :: l, B' => ∃ M, FGTransition n δt B c M r W ∧ FGRun n δt M l B'

/-- The accepted calls of a sequence: those that returned a value other than 0, in order. -/
@[expose] public def acceptedCalls (l : List (FGCall × BitVec 64 × List UInt8)) :
    List (FGCall × BitVec 64 × List UInt8) :=
  l.filter fun e => e.2.1 ≠ 0#64

/-- `FGSteps self s l xs s'`: steps `FGLabel.Step` of the validator `self` lead from the state `s`
to the state `s'`, one for each of the calls `l` in order, by a call of the abstract specification
with the argument `xs` gives for it and the result the procedure returned (`LabelOf`). -/
@[expose] public def FGSteps {P : Params} {ACP : Type} (self : Fin P.n) (s : FGState P ACP) :
    List (FGCall × BitVec 64 × List UInt8) → List (FGInput P ACP) → FGState P ACP → Prop
  | [], [], s' => s = s'
  | (_, r, W) :: l, x :: xs, s' =>
      ∃ ℓ s₁, LabelOf r W x ℓ ∧ FGLabel.Step self s ℓ s₁ ∧ FGSteps self s₁ l xs s'
  | _, _, _ => False

/-- Some argument of the abstract specification fits an argument that has an abstract value. -/
private theorem exists_input {P : Params} {ACP : Type} (blk : NodeBlock P ACP) :
    ∀ {c : FGCall}, HasValue P.n c → ∃ x : FGInput P ACP, InputOf c x
  | .inl (.inl _), ⟨a, ha⟩ => ⟨.inl (.inl a), ha⟩
  | .inl (.inr _), ⟨a, ha⟩ =>
    ⟨.inl (.inr { blk with
        root := a.root, parent := a.parent, slot := a.slot, proposer := a.proposer,
        fgPayload := a.atts }), a, ha, rfl, rfl, rfl, rfl, rfl⟩
  | .inr (_, src), _ => ⟨.inr { blk with root := src.toNat }, rfl⟩

/-- The trace inclusion, from any concrete state that satisfies the representation invariant and any
state of the FG it is in the abstraction relation with. -/
private theorem fgRun_from (P : Params) (hN : P.n ≤ validatorLimit) (hδ : P.δt < 2 ^ 64)
    {ACP : Type} [WellFormedLayout (onAttestationProg P.n)]
    [WellFormedLayout (onBlockProg P.n P.δt)] [WellFormedLayout (attestProg P.n)]
    (self : Fin P.n) :
    ∀ (l : List (FGCall × BitVec 64 × List UInt8)) (B B' : ConcreteState) (s : FGState P ACP),
      InvFG P.n B.bytes → AbsFG B.bytes s → FGRun P.n P.δt B l B' →
      (∀ e ∈ l, PassesValidator self e.1) →
      (∀ e ∈ acceptedCalls l, HasValue P.n e.1) ∧
      ∀ xs : List (FGInput P ACP), List.Forall₂ (fun e x => InputOf e.1 x) (acceptedCalls l) xs →
        ∃ s', FGSteps self s (acceptedCalls l) xs s' ∧ AbsFG B'.bytes s'
  | [], B, B', s, _, hA, h, _ => by
    obtain rfl : B = B' := h
    refine ⟨fun _ h => absurd h List.not_mem_nil, fun xs hx => ?_⟩
    cases hx
    exact ⟨s, rfl, hA⟩
  | (c, r, W) :: l, B, B', s, hI, hA, ⟨M, ht, hrun⟩, hself => by
    have hself' := fun e he => hself e (List.mem_cons_of_mem _ he)
    obtain ⟨hM, ⟨hr, hval, hstep⟩ | ⟨hr, hsame⟩⟩ :=
      fgTransition_refines P hN hδ B M c r W s hI hA ht
    · -- an accepted call: one step
      have e : acceptedCalls ((c, r, W) :: l) = (c, r, W) :: acceptedCalls l :=
        List.filter_cons_of_pos (decide_eq_true hr)
      rw [e]
      have hv := hself _ List.mem_cons_self
      constructor
      · obtain ⟨x, hx⟩ := exists_input s.1.F hval
        obtain ⟨_, s₁, -, -, hA₁⟩ := hstep self x hv hx
        exact List.forall_mem_cons.2
          ⟨hval, (fgRun_from P hN hδ self l M B' s₁ hM hA₁ hrun hself').1⟩
      · intro xs hx
        obtain _ | @⟨_, x, _, xs, hx, hxs⟩ := hx
        obtain ⟨ℓ, s₁, hℓ, hs, hA₁⟩ := hstep self x hv hx
        obtain ⟨s', h1, h2⟩ := (fgRun_from P hN hδ self l M B' s₁ hM hA₁ hrun hself').2 xs hxs
        exact ⟨s', ⟨ℓ, s₁, hℓ, hs, h1⟩, h2⟩
    · -- a rejected call: no step
      have e : acceptedCalls ((c, r, W) :: l) = acceptedCalls l :=
        List.filter_cons_of_neg (by simp [hr])
      rw [e]
      exact fgRun_from P hN hδ self l M B' s hM hsame hrun hself'

/-- **Trace inclusion, for the FG store and the record.** For parameters `P` of the abstract
specification whose number of validators `n` is at most `validatorLimit` and whose `δt` and genesis
root fit in 64 bits, and a validator `self`: for every finite sequence `l` of transitions of the
concrete side — calls of the three procedures in any order — that starts from the initial concrete
state, ends in a concrete state `B` and passes `self` in every call of the attestation duty, every
accepted call has an argument with an abstract value, and for every list `xs` that chooses, for each
accepted call in order, an argument of the abstract specification that fits it (`InputOf`): there is
a sequence of steps `FGLabel.Step` of `self` from the initial store and the empty record, one for
each accepted call in order, by the call of the abstract specification with the argument chosen and
the result the procedure returned (`FGSteps`), and `B` is in the abstraction relation with the last
state.

The hypotheses are those of `fgTransition_refines` that do not concern one call, that the genesis
root fits in 64 bits, and that the same validator is passed in every call. -/
public theorem fgRun_refines (P : Params) (hN : P.n ≤ validatorLimit) (hδ : P.δt < 2 ^ 64)
    (hg : P.genesisRoot < 2 ^ 64) {ACP : Type} (acp₀ : ACP)
    [WellFormedLayout (onAttestationProg P.n)] [WellFormedLayout (onBlockProg P.n P.δt)]
    [WellFormedLayout (attestProg P.n)] (self : Fin P.n) (B : ConcreteState)
    (l : List (FGCall × BitVec 64 × List UInt8))
    (h : FGRun P.n P.δt (initState P.genesisRoot) l B)
    (hself : ∀ e ∈ l, PassesValidator self e.1) :
    (∀ e ∈ acceptedCalls l, HasValue P.n e.1) ∧
    ∀ xs : List (FGInput P ACP), List.Forall₂ (fun e x => InputOf e.1 x) (acceptedCalls l) xs →
      ∃ s, FGSteps self (Store.init acp₀, FG.Record.empty) (acceptedCalls l) xs s ∧
        AbsFG B.bytes s :=
  fgRun_from P hN hδ self l (initState P.genesisRoot) B _ (InvFG_init _ _)
    (AbsFG_init P hN hg acp₀) h hself

end GoldilocksAsm
