module

public import GoldilocksAsm.AcProposal.Program
public import GoldilocksAsm.AcProposal.Executable
public import GoldilocksAsm.AcProposal.Correctness.Model
public import GoldilocksAsm.Common.Ac.SlotCheck
public import GoldilocksAsm.AcProposal.Correctness.Symbolic
import GoldilocksAsm.AcProposal.ExecutableSpec
import Kraken.X64.Sep

/-! # `ac_proposal`: the specification of the procedure

`acProposal_spec` states what the program `acProposalProg Δ k n committee`
(`AcProposal/Program.lean`) does, as a kraken procedure specification
(`Kraken.Executable.ProcSpec`), in terms of `AC.acProposal` of the abstract specification and the
abstraction relation.

The execution in kraken's semantics is `acProposal_exec` (`AcProposal/Correctness/Symbolic.lean`),
which puts together those of the subroutines (`Common/Ac/Subroutines/`). `acProposal_left_value`
reads what it leaves as `acProposalExecutable` (`AcProposal/Correctness/Model.lean`),
`acProposal_value` is the two together, and `acProposalExecutable_spec`
(`AcProposal/ExecutableSpec.lean`) turns the value into what the abstract specification returns. -/

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks
open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

-- The labels of the program are compared directive by directive.
set_option maxRecDepth 100000

/-- The arguments of the procedure of `ac_proposal`, as the System V AMD64 convention passes them:
the pointer `p` to the concrete state, the time `t`, its slot `s`, and the pointer `o` to the
payload to write. -/
@[expose] public def ProposalArgs (p t s o : BitVec 64) (d : MachineData) : Prop :=
  TimeArgs p t s d ∧ d.regs.rcx.toBitVec = o

/-- The label `acProposal` is the address of the first directive of the program. -/
private theorem lbl_acProposal (Δ k n c : Nat) [WellFormedLayout (acProposalProg Δ k n c)] :
    @Labels.label! (acProposalProg Δ k n c).toExecutable.labels "acProposal" =
      (acProposalProg Δ k n c).toExecutable.addrOf 0 :=
  Labels.label!_of_label? (label?_eq_some_addrOf rfl)

/-- The parts of the program, one after the other. -/
private theorem parts_eq (Δ k n c : Nat) :
    acProposalProg Δ k n c = acProposalCode Δ k n ++ (acSubroutines ++ (joined Δ ++
      (poolView n ++ (unlock c ++ head)))) := by
  simp only [acProposalProg, List.append_assoc]

private theorem has_code (Δ k n c : Nat) :
    HasAt (acProposalProg Δ k n c) (acProposalCode Δ k n) 0 := by
  have h : HasAt (acProposalProg Δ k n c) ([] ++ (acProposalCode Δ k n ++ (acSubroutines ++
      (joined Δ ++ (poolView n ++ (unlock c ++ head)))))) 0 := by
    rw [List.nil_append, ← parts_eq]; exact HasAt.refl _
  exact h.part rfl

private theorem has_parts (Δ k n c : Nat) : AcParts (acProposalProg Δ k n c) := by
  have h : HasAt (acProposalProg Δ k n c) (acProposalCode Δ k n ++ (acSubroutines ++
      (joined Δ ++ (poolView n ++ (unlock c ++ head))))) 0 := by
    rw [← parts_eq]; exact HasAt.refl _
  exact (h.part rfl).acParts

private theorem has_joined (Δ k n c : Nat) : ∃ b, HasAt (acProposalProg Δ k n c) (joined Δ) b := by
  have h : HasAt (acProposalProg Δ k n c) ((acProposalCode Δ k n ++ acSubroutines) ++
      (joined Δ ++ (poolView n ++ (unlock c ++ head)))) 0 := by
    rw [List.append_assoc, ← parts_eq]; exact HasAt.refl _
  exact ⟨_, h.part rfl⟩

private theorem has_poolView (Δ k n c : Nat) :
    ∃ b, HasAt (acProposalProg Δ k n c) (poolView n) b := by
  have h : HasAt (acProposalProg Δ k n c) (((acProposalCode Δ k n ++ acSubroutines) ++ joined Δ) ++
      (poolView n ++ (unlock c ++ head))) 0 := by
    rw [List.append_assoc, List.append_assoc, ← parts_eq]; exact HasAt.refl _
  exact ⟨_, h.part rfl⟩

private theorem has_unlock (Δ k n c : Nat) : ∃ b, HasAt (acProposalProg Δ k n c) (unlock c) b := by
  have h : HasAt (acProposalProg Δ k n c) ((((acProposalCode Δ k n ++ acSubroutines) ++
      joined Δ) ++ poolView n) ++ (unlock c ++ head)) 0 := by
    rw [List.append_assoc, List.append_assoc, List.append_assoc, ← parts_eq]; exact HasAt.refl _
  exact ⟨_, h.part rfl⟩

private theorem has_head (Δ k n c : Nat) : ∃ b, HasAt (acProposalProg Δ k n c) head b := by
  have h : HasAt (acProposalProg Δ k n c) (((((acProposalCode Δ k n ++ acSubroutines) ++
      joined Δ) ++ poolView n) ++ unlock c) ++ (head ++ [])) 0 := by
    rw [List.append_nil]; exact HasAt.refl _
  exact ⟨_, h.part rfl⟩

set_option maxHeartbeats 40000000 in
/-- The program from the checks on defines the labels it uses. -/
private theorem labels_defined (Δ k n c : Nat) :
    ".LacProposalRefuse" ∈ Kraken.Program.labels (slotCheck Δ k ".LacProposalRefuse" ++
      (acProposalProg Δ k n c).drop 32 : Program) ∧
    (slotCheck Δ k ".LacProposalRefuse" ++ (acProposalProg Δ k n c).drop 32 : Program).usedLabels ⊆
      Kraken.Program.labels (slotCheck Δ k ".LacProposalRefuse" ++
        (acProposalProg Δ k n c).drop 32 : Program) :=
  ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩

/-- **What a call of `ac_proposal` leaves, read as `acProposalExecutable`.** For a concrete state
`B` that satisfies the representation invariant and has a block with the root of `F`, the concrete
state `B'`, the payload `W'` and the two quadwords `rax` and `rdx` that `acProposal_exec` says the
procedure leaves (`ProposalOutcome`), for the time `τ`, the slot `σ` and the payload `W`: `B'`
satisfies the representation invariant, and either `rax` is 0, `B'` is `B`, `W'` is `W` and
`acProposalExecutable` rejects, or the abstract value of `B'` is the one `acProposalExecutable`
returns, and `rax` is 1, with `W'` being `W`, when it returns no proposal, and 2 when it returns
one: the root of the parent is in `rdx`, and the payload is the abstract value of `W'`. The node
handler of a tick, which calls the procedure, reads what it leaves with this. -/
public theorem acProposal_left_value (sp : AC.ACParams) (hn : sp.n ≤ validatorLimit) {Δ : Nat}
    (hDl : sp.Δ = (Δ : Int)) {B B' W W' : List UInt8} {σ τ rax rdx : BitVec 64}
    (hI : InvNode sp.n B) (hF : ∃ i, i < blockCount B ∧ blockRoot B i = rootF B)
    (hout : ProposalOutcome Δ sp.k sp.n sp.committeeSize B B' W W' τ σ rax rdx) :
    InvNode sp.n B' ∧
    ((rax = 0#64 ∧ B' = B ∧ W' = W ∧
        acProposalExecutable sp (absNodeValue sp.n B) τ.toNat σ.toNat = none) ∨
     ∃ r, acProposalExecutable sp (absNodeValue sp.n B) τ.toNat σ.toNat =
          some (absNodeValue sp.n B', r) ∧
        ((rax = 1#64 ∧ W' = W ∧ r = none) ∨
         (rax = 2#64 ∧ r = some (rdx.toNat, absPayloadOutput sp.n W')))) := by
  have hpass := slotPasses_iff hDl sp.k (absNodeValue sp.n B).m τ.toNat σ.toNat
  rcases hout with ⟨hax, rfl, rfl, hno⟩ | ⟨hp, hmv, hret⟩
  · refine ⟨hI, .inl ⟨hax, rfl, rfl, ?_⟩⟩
    unfold acProposalExecutable
    rw [ite_eq_right fun h => hno (hpass.2 h)]
  have hle : (qwordAt B 788679).toNat ≤ σ.toNat := hp.2.2.1
  have hval := hmv.value hn hI hle
  have hσ : ∀ j, j < sigmaQwords → qwordAt B' j = qwordAt B j := fun j hj =>
    hmv.before j (Nat.lt_trans hj (by decide))
  have hF' : ∃ i, i < blockCount B' ∧ blockRoot B' i = rootF B' := by
    obtain ⟨i, hi, e⟩ := hF
    refine ⟨i, by rw [blockCount_of_sigma hσ]; exact hi, ?_⟩
    rw [blockRoot_of_sigma hσ (Nat.lt_of_lt_of_le hi hI.sigma.blockCount_le), e]
    unfold rootF
    rw [hσ _ (by decide)]
  have hcur : σ.toNat = currentSlot B' := by
    have e : qwordAt B' 788679 = σ := by
      rcases hmv with ⟨e, rfl⟩ | ⟨-, h⟩
      · exact e.symm
      · exact h.slot
    show σ.toNat = (qwordAt B' 788679).toNat
    rw [e]
  refine ⟨hval.2, .inr ?_⟩
  unfold acProposalExecutable
  rw [ite_eq_left (hpass.1 hp)]
  have hj : joinedValue sp (absNodeValue sp.n B) σ.toNat = true ↔
      JoinedAt Δ B' σ.toNat := by
    rw [← joined_value sp hDl (B := B') (n := sp.n), hval.1]; exact Iff.rfl
  refine ⟨_, by rw [hval.1], ?_⟩
  rcases hret with ⟨hax, hWW, hno⟩ | ⟨hax, hjoin, c, a, hcv, hanc, hrdx, hwr⟩
  · exact .inl ⟨hax, hWW, ite_eq_right fun h => hno (hj.1 h)⟩
  · refine .inr ⟨hax, ?_⟩
    rw [ite_eq_left (hj.2 hjoin), ← hval.1]
    exact congrArg some (proposal_value sp hval.2 hcur hF' hcv hanc hrdx hwr)

/-- **The procedure of `ac_proposal` computes `acProposalExecutable`.** Called on a concrete state
`B` that satisfies the representation invariant and has a block with the root of `F`, with the time
`t`, the slot `s` and the pointer to a payload `W`, it returns, and either `rax` is 0, the concrete
state and the payload are as they were and `acProposalExecutable` rejects, or the abstract value of
the concrete state is the one `acProposalExecutable` returns, and `rax` is 1, with the payload as it
was, when it returns no proposal, and 2 when it returns one: the root of the parent is in `rdx`, and
the payload is the abstract value of the payload written. -/
public theorem acProposal_value (sp : AC.ACParams) (hn : sp.n ≤ validatorLimit)
    (hΔ : sp.Δ < 2 ^ 64) (hk : sp.k ≤ lockWindowLimit) (hcm : sp.committeeSize < 2 ^ 64)
    [WellFormedLayout (acProposalProg sp.Δ.toNat sp.k sp.n sp.committeeSize)]
    (B : ConcreteState) (W : List UInt8) (p o t s : BitVec 64) (ra : Int64) (R : Mem 64 → Prop)
    (hF : ∃ i, i < blockCount B.bytes ∧ blockRoot B.bytes i = rootF B.bytes) :
    (acProposalProg sp.Δ.toNat sp.k sp.n sp.committeeSize).toExecutable.ProcSpec
      (@Labels.label! (acProposalProg sp.Δ.toNat sp.k sp.n sp.committeeSize).toExecutable.labels
        "acProposal") ra
      (fun d => SysV.Call 9592 (Eq (B.bytes.At p) ⋆ (Eq (W.At o) ⋆ R)) ra d ∧
        ProposalArgs p t s o d ∧ W.length = payloadBytes ∧ InvNode sp.n B.bytes)
      (fun d d' => ∃ (B' : ConcreteState) (W' : List UInt8), W'.length = payloadBytes ∧
        SysV.Ret 9592 (Eq (B'.bytes.At p) ⋆ (Eq (W'.At o) ⋆ R)) ra d d' ∧
        InvNode sp.n B'.bytes ∧
        ((d'.regs.rax.toBitVec = 0#64 ∧ B' = B ∧ W' = W ∧
            acProposalExecutable sp (absNodeValue sp.n B.bytes) t.toNat s.toNat = none) ∨
         ∃ r, acProposalExecutable sp (absNodeValue sp.n B.bytes) t.toNat s.toNat =
              some (absNodeValue sp.n B'.bytes, r) ∧
            ((d'.regs.rax.toBitVec = 1#64 ∧ W' = W ∧ r = none) ∨
             (d'.regs.rax.toBitVec = 2#64 ∧
                r = some (d'.regs.rdx.toBitVec.toNat, absPayloadOutput sp.n W'))))) := by
  rintro d ⟨⟨-, hdf, hmem⟩, ⟨⟨hdi, hsi, hdx⟩, hcx⟩, hW, hI⟩
  have hpos : (0 : Int) ≤ sp.Δ := Int.le_of_lt sp.toParams.hΔ
  have hDl : sp.Δ = ((sp.Δ.toNat : Nat) : Int) := (Int.toNat_of_nonneg hpos).symm
  have hΔl : sp.Δ.toNat < 2 ^ 64 := (Int.toNat_lt hpos).2 hΔ
  rw [lbl_acProposal]
  have hlab := labels_defined sp.Δ.toNat sp.k sp.n sp.committeeSize
  refine acProposal_exec hΔl hk (Nat.lt_of_le_of_lt hn (by decide)) hcm (has_code _ _ _ _)
    (has_parts _ _ _ _) (has_joined _ _ _ _) (has_poolView _ _ _ _) (has_unlock _ _ _ _)
    (has_head _ _ _ _)
    (pre := (acProposalProg sp.Δ.toNat sp.k sp.n sp.committeeSize).take 5)
    (rest := (acProposalProg sp.Δ.toNat sp.k sp.n sp.committeeSize).drop 32) rfl rfl
    hlab.1 hlab.2 d ra B.bytes W p o R B.size hW hI hdi hcx hmem
    fun d' B' W' hdf' hkeep hsp hB' hW' hm' hout => ?_
  rw [hsi, hdx] at hout
  refine ⟨rfl, ⟨B', hB'⟩, W', hW', ⟨hsp, hdf'.trans hdf, ?_, hm'⟩, ?_⟩
  · have e : ∀ a : Reg64, a ∉ .rsp :: .rsi :: lockRegs → d'.regs.get64 a = d.regs.get64 a := hkeep
    have u : ∀ x y : UInt64, x.toBitVec = y.toBitVec → x = y := fun _ _ h => UInt64.toBitVec_inj.1 h
    exact ⟨u _ _ (e .rbx (by decide)), u _ _ (e .rbp (by decide)), u _ _ (e .r12 (by decide)),
      u _ _ (e .r13 (by decide)), u _ _ (e .r14 (by decide)), u _ _ (e .r15 (by decide))⟩
  obtain ⟨hI', hres⟩ := acProposal_left_value sp hn hDl hI hF hout
  rcases hres with ⟨hax, rfl, rfl, hno⟩ | hres
  · exact ⟨hI', .inl ⟨hax, rfl, rfl, hno⟩⟩
  · exact ⟨hI', .inr hres⟩

/-- **The specification of the procedure of `ac_proposal`**, as a kraken procedure specification
(`Kraken.Executable.ProcSpec`).

For parameters `sp` of the abstract specification whose number of validators `n` is at most
`validatorLimit`, whose `k` is at most `lockWindowLimit`, and whose `Δ` and `committeeSize` fit in
64 bits, for every contents `B` of a concrete state that satisfy the representation invariant,
every store `st` and every AC state `A` that `B` is in the abstraction relation with, every contents
`W` of the memory for the payload, and every two quadwords `t` and `s`: entered at the label
`acProposal` under the System V AMD64 convention (`SysV.Call`: the return address `ra` on top of the
stack, and 9592 bytes of free stack below it) with the pointer `p` to the concrete state, the time
`t`, the slot `s` and the pointer `o` to the memory for the payload as arguments, in memory that
holds the concrete state at `p` and `W` at `o`, every execution in kraken's semantics reaches the
return address `ra`, and at that point, for some contents `B'` of the concrete state and `W'` of the
memory for the payload:

- the convention's guarantees hold (`SysV.Ret`: the stack pointer is past the return address, and
  the callee-saved registers and the rest of the memory `R` are unchanged), and the memory holds
  `B'` at `p` and `W'` at `o`;
- `B'` satisfies the representation invariant;
- either `rax` is 0 (rejected), `B' = B` and `W' = W`, or `B'` is in the abstraction relation with
  the same store `st` and with the state `AC.acProposal` returns for the frame of `st` at the time
  `t`, the record is as it was, and `rax` is 1, with `W' = W`, when `AC.acProposal` returns no
  proposal, and 2 when it returns one: the root of the parent, the head it returns, is in `rdx`,
  and the payload it returns is the abstract value of `W'` (`absPayloadOutput`: the declared head
  votes, and those of them with the support flag);
- it is rejected exactly when `t` is not a time of the slot `s`, `s` is before `m`, or `t` or
  `4Δ·(s + k + 2)` reaches the upper bound on times.

The only hypotheses are the calling convention with the stack the procedure uses, the ownership of
the concrete state and of the memory for the payload, the representation invariant, the abstraction
relation, the bounds on the parameters, and kraken's assumption on the placement of the program
(`WellFormedLayout`). -/
public theorem acProposal_spec (sp : AC.ACParams) (hn : sp.n ≤ validatorLimit)
    (hΔ : sp.Δ < 2 ^ 64) (hk : sp.k ≤ lockWindowLimit) (hcm : sp.committeeSize < 2 ^ 64)
    [WellFormedLayout (acProposalProg sp.Δ.toNat sp.k sp.n sp.committeeSize)]
    (B : ConcreteState) (W : List UInt8) (st : Store sp.toParams (AC.Payload sp.n))
    (A : AC.ACState sp.n) (p o t s : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) :
    (acProposalProg sp.Δ.toNat sp.k sp.n sp.committeeSize).toExecutable.ProcSpec
      (@Labels.label! (acProposalProg sp.Δ.toNat sp.k sp.n sp.committeeSize).toExecutable.labels
        "acProposal") ra
      (fun d =>
        SysV.Call 9592 (Eq (B.bytes.At p) ⋆ (Eq (W.At o) ⋆ R)) ra d ∧ ProposalArgs p t s o d ∧
        W.length = payloadBytes ∧ InvNode sp.n B.bytes ∧ Abs B.bytes st ∧
        AbsMeta (absNodeValue sp.n B.bytes) st ∧ AbsAC (absNodeValue sp.n B.bytes) A)
      (fun d d' => ∃ (B' : ConcreteState) (W' : List UInt8), W'.length = payloadBytes ∧
        SysV.Ret 9592 (Eq (B'.bytes.At p) ⋆ (Eq (W'.At o) ⋆ R)) ra d d' ∧
        InvNode sp.n B'.bytes ∧
        ((d'.regs.rax.toBitVec = 0#64 ∧ B' = B ∧ W' = W) ∨
         (Abs B'.bytes st ∧ AbsMeta (absNodeValue sp.n B'.bytes) st ∧
            (absNodeValue sp.n B'.bytes).record = (absNodeValue sp.n B.bytes).record ∧
            AbsAC (absNodeValue sp.n B'.bytes)
              (AC.acProposal sp A (Store.toFrame st) (t.toNat : Int)).1 ∧
            ((d'.regs.rax.toBitVec = 1#64 ∧ W' = W ∧
                (AC.acProposal sp A (Store.toFrame st) (t.toNat : Int)).2 = none) ∨
             (d'.regs.rax.toBitVec = 2#64 ∧
                ∃ dh pl, (AC.acProposal sp A (Store.toFrame st) (t.toNat : Int)).2 =
                    some (dh, pl) ∧
                  dh.head.root = d'.regs.rdx.toBitVec.toNat ∧ absPayloadOutput sp.n W' = pl)))) ∧
        (d'.regs.rax.toBitVec = 0#64 ↔
          (¬ (4 * sp.Δ * (s.toNat : Int) ≤ (t.toNat : Int) ∧
              (t.toNat : Int) < 4 * sp.Δ * ((s.toNat : Int) + 1)) ∨
            s.toNat < (absNodeValue sp.n B.bytes).m ∨ timeLimit ≤ t.toNat ∨
            (timeLimit : Int) ≤ 4 * sp.Δ * ((s.toNat : Int) + (sp.k : Int) + 2)))) := by
  rintro d ⟨hcall, hargs, hW, hI, hS, hM, hA⟩
  have h10 : (1#64 : BitVec 64) ≠ 0#64 := by decide
  have h20 : (2#64 : BitVec 64) ≠ 0#64 := by decide
  have hF : ∃ i, i < blockCount B.bytes ∧ blockRoot B.bytes i = rootF B.bytes :=
    (hS.roots (rootF B.bytes)).1 (by rw [hS.finalized.1, hS.finalized.2]; rfl)
  obtain ⟨hrej, hacc⟩ := acProposalExecutable_spec sp B st A t.toNat s.toNat hI.sigma hS hM hA
  refine eventually_weaken _ _ _ _ ?_
    (acProposal_value sp hn hΔ hk hcm B W p o t s ra R hF d ⟨hcall, hargs, hW, hI⟩)
  rintro d' ⟨hpc, B', W', hW', hret, hI', (⟨hax, hB, hWW, hv⟩ | ⟨r, hv, hr⟩)⟩
  · exact ⟨hpc, B', W', hW', hret, hI', .inl ⟨hax, hB, hWW⟩, fun _ => hrej.1 hv, fun _ => hax⟩
  obtain ⟨hσ, hrec, hmeta, hac, hres⟩ := hacc _ _ hv
  have hσ' : absValue sp.n B'.bytes = absValue sp.n B.bytes := hσ
  have hne : d'.data.regs.rax.toBitVec ≠ 0#64 := by
    rcases hr with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact h10
    · exact h20
  refine ⟨hpc, B', W', hW', hret, hI', .inr ⟨Abs_iff.2 (by rw [hσ']; exact Abs_iff.1 hS), ?_, hrec,
    hac, ?_⟩, fun h => absurd h hne, fun h => ?_⟩
  · unfold AbsMeta at hM ⊢
    rw [hσ, hmeta]; exact hM
  · rcases hr with ⟨hax, hWW, hr⟩ | ⟨hax, hr⟩
    · rw [hr] at hres
      exact .inl ⟨hax, hWW, Option.map_eq_none_iff.1 hres.symm⟩
    · rw [hr] at hres
      obtain ⟨X, hX, hXr⟩ := Option.map_eq_some_iff.1 hres.symm
      refine .inr ⟨hax, X.1, X.2, hX, ?_, ?_⟩
      · exact congrArg Prod.fst hXr
      · exact (congrArg Prod.snd hXr).symm
  · exact absurd ((hrej.2 h).symm.trans hv) (Option.some_ne_none _).symm

end GoldilocksAsm
