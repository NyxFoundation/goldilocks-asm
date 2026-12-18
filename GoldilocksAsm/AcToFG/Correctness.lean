module

public import GoldilocksAsm.AcToFG.Program
public import GoldilocksAsm.AcToFG.Executable
public import GoldilocksAsm.Common.Ac.SlotCheck
public import GoldilocksAsm.AcToFG.Correctness.Symbolic
import GoldilocksAsm.AcToFG.ExecutableSpec
import Kraken.X64.Sep

/-! # `ac_to_fg`: the specification of the procedure

`acToFG_spec` states what the program `acToFGProg Δ k g deep` (`AcToFG/Program.lean`) does, as a
kraken procedure specification (`Kraken.Executable.ProcSpec`), in terms of `AC.acToFG` of the
abstract specification and the abstraction relation.

The execution in kraken's semantics is `acToFG_exec` (`AcToFG/Correctness/Symbolic.lean`), which
puts together those of the subroutines (`Common/Ac/Subroutines/`). `acToFG_left_value` reads what
it leaves as `acToFGExecutable`, `acToFG_value` is the two together, and `acToFGExecutable_spec`
(`AcToFG/ExecutableSpec.lean`) turns the value into what the abstract specification returns. -/

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks
open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

-- The labels of the program are compared directive by directive.
set_option maxRecDepth 100000

/-- The label `acToFG` is the address of the first directive of the program. -/
private theorem lbl_acToFG (Δ k g : Nat) (deep : Option Nat)
    [WellFormedLayout (acToFGProg Δ k g deep)] :
    @Labels.label! (acToFGProg Δ k g deep).toExecutable.labels "acToFG" =
      (acToFGProg Δ k g deep).toExecutable.addrOf 0 :=
  Labels.label!_of_label? (label?_eq_some_addrOf rfl)

private theorem has_code (Δ k g : Nat) (deep : Option Nat) :
    HasAt (acToFGProg Δ k g deep) (acToFGCode Δ k) 0 := by
  have h : HasAt (acToFGProg Δ k g deep) ([] ++ (acToFGCode Δ k ++
      (acSubroutines ++ (joined Δ ++ fgSource Δ g deep)))) 0 := by
    rw [List.nil_append, ← List.append_assoc, ← List.append_assoc]; exact HasAt.refl _
  exact h.part rfl

private theorem has_parts (Δ k g : Nat) (deep : Option Nat) : AcParts (acToFGProg Δ k g deep) := by
  have h : HasAt (acToFGProg Δ k g deep) (acToFGCode Δ k ++ (acSubroutines ++
      (joined Δ ++ fgSource Δ g deep))) 0 := by
    rw [← List.append_assoc, ← List.append_assoc]; exact HasAt.refl _
  exact (h.part rfl).acParts

private theorem has_joined (Δ k g : Nat) (deep : Option Nat) :
    ∃ b, HasAt (acToFGProg Δ k g deep) (joined Δ) b := by
  have h : HasAt (acToFGProg Δ k g deep) ((acToFGCode Δ k ++ acSubroutines) ++
      (joined Δ ++ fgSource Δ g deep)) 0 := by
    rw [← List.append_assoc]; exact HasAt.refl _
  exact ⟨_, h.part rfl⟩

private theorem has_fgSource (Δ k g : Nat) (deep : Option Nat) :
    ∃ b, HasAt (acToFGProg Δ k g deep) (fgSource Δ g deep) b := by
  have h : HasAt (acToFGProg Δ k g deep) (((acToFGCode Δ k ++ acSubroutines) ++ joined Δ) ++
      (fgSource Δ g deep ++ [])) 0 := by
    rw [List.append_nil]; exact HasAt.refl _
  cases deep with
  | none => exact ⟨_, h.part rfl⟩
  | some D => exact ⟨_, h.part rfl⟩

set_option maxHeartbeats 4000000 in
/-- The program from the checks on defines the labels it uses. -/
private theorem labels_defined (Δ k g : Nat) (deep : Option Nat) :
    ".LacToFGRefuse" ∈ Kraken.Program.labels (slotCheck Δ k ".LacToFGRefuse" ++
      (acToFGProg Δ k g deep).drop 29 : Program) ∧
    (slotCheck Δ k ".LacToFGRefuse" ++ (acToFGProg Δ k g deep).drop 29 : Program).usedLabels ⊆
      Kraken.Program.labels (slotCheck Δ k ".LacToFGRefuse" ++
        (acToFGProg Δ k g deep).drop 29 : Program) := by
  cases deep with
  | none => exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩
  | some D => exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩

/-- **What a call of `ac_to_fg` leaves, read as `acToFGExecutable`.** For a concrete state `B` that
satisfies the representation invariant, the concrete state `B'` and the two quadwords `rax` and
`rdx` that `acToFG_exec` says the procedure leaves, for the time `τ` and the slot `σ`: `B'`
satisfies the representation invariant, and either `rax` is 0, `B'` is `B` and `acToFGExecutable`
rejects, or the abstract value of `B'` is the one `acToFGExecutable` returns, and `rax` is 1 when it
returns no root and 2, with the root in `rdx`, when it returns one. The node handler of a tick,
which calls the procedure, reads what it leaves with this. -/
public theorem acToFG_left_value (sp : AC.ACParams) (hn : sp.n ≤ validatorLimit) {Δ : Nat}
    (hDl : sp.Δ = (Δ : Int)) {B B' : List UInt8} {σ τ rax rdx : BitVec 64} (hI : InvNode sp.n B)
    (hout : (rax = 0#64 ∧ B' = B ∧ ¬ SlotPasses Δ sp.k (qwordAt B acAt).toNat τ.toNat σ.toNat) ∨
      (SlotPasses Δ sp.k (qwordAt B acAt).toNat τ.toNat σ.toNat ∧ MovedTo B B' σ ∧
        Returns sp Δ B' σ.toNat rax rdx)) :
    InvNode sp.n B' ∧
    ((rax = 0#64 ∧ B' = B ∧ acToFGExecutable sp (absNodeValue sp.n B) τ.toNat σ.toNat = none) ∨
     ∃ r : Option Nat, acToFGExecutable sp (absNodeValue sp.n B) τ.toNat σ.toNat =
          some (absNodeValue sp.n B', r) ∧
        ((rax = 1#64 ∧ r = none) ∨ (rax = 2#64 ∧ r = some rdx.toNat))) := by
  have hpass := slotPasses_iff hDl sp.k (absNodeValue sp.n B).m τ.toNat σ.toNat
  rcases hout with ⟨hax, rfl, hno⟩ | ⟨hp, hmv, hret⟩
  · refine ⟨hI, .inl ⟨hax, rfl, ?_⟩⟩
    unfold acToFGExecutable
    rw [ite_eq_right fun h => hno (hpass.2 h)]
  have hle : (qwordAt B 788679).toNat ≤ σ.toNat := hp.2.2.1
  have hval := hmv.value hn hI hle
  refine ⟨hval.2, .inr ?_⟩
  unfold acToFGExecutable
  rw [ite_eq_left (hpass.1 hp)]
  have hj : joinedValue sp (absNodeValue sp.n B) σ.toNat = true ↔
      JoinedAt Δ B' σ.toNat := by
    rw [← joined_value sp hDl (B := B') (n := sp.n), hval.1]; exact Iff.rfl
  have hf : fgSourceValue sp (absNodeValue sp.n B) σ.toNat =
      fgSourceValue sp (absNodeValue sp.n B') σ.toNat := by rw [hval.1]; rfl
  refine ⟨_, by rw [hval.1], ?_⟩
  rcases hret with ⟨hax, hno⟩ | ⟨hax, hjoin, hr⟩
  · refine .inl ⟨hax, ?_⟩
    by_cases h : joinedValue sp (absNodeValue sp.n B) σ.toNat = true
    · rw [ite_eq_left h, hf]
      exact Classical.not_not.1 fun h' => hno ⟨hj.1 h, h'⟩
    · rw [ite_eq_right h]
  · exact .inr ⟨hax, by rw [ite_eq_left (hj.2 hjoin), hf]; exact hr⟩

/-- **The procedure of `ac_to_fg` computes `acToFGExecutable`.** Called on a concrete state `B` that
satisfies the representation invariant, with the time `t` and the slot `s`, it returns, and either
`rax` is 0, the concrete state is as it was and `acToFGExecutable` rejects, or the abstract value of
the concrete state is the one `acToFGExecutable` returns, and `rax` is 1 when it returns no root and
2, with the root in `rdx`, when it returns one. -/
public theorem acToFG_value (sp : AC.ACParams) (hn : sp.n ≤ validatorLimit)
    (hΔ : sp.Δ < 2 ^ 64) (hk : sp.k ≤ lockWindowLimit) (hg : sp.genesisRoot < 2 ^ 64)
    (hD : ∀ D, sp.deepDepth = some D → D < 2 ^ 64)
    [WellFormedLayout (acToFGProg sp.Δ.toNat sp.k sp.genesisRoot sp.deepDepth)]
    (B : ConcreteState) (p t s : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) :
    (acToFGProg sp.Δ.toNat sp.k sp.genesisRoot sp.deepDepth).toExecutable.ProcSpec
      (@Labels.label! (acToFGProg sp.Δ.toNat sp.k sp.genesisRoot sp.deepDepth).toExecutable.labels
        "acToFG") ra
      (fun d => SysV.Call 9528 (Eq (B.bytes.At p) ⋆ R) ra d ∧ TimeArgs p t s d ∧
        InvNode sp.n B.bytes)
      (fun d d' => ∃ B' : ConcreteState,
        SysV.Ret 9528 (Eq (B'.bytes.At p) ⋆ R) ra d d' ∧ InvNode sp.n B'.bytes ∧
        ((d'.regs.rax.toBitVec = 0#64 ∧ B' = B ∧
            acToFGExecutable sp (absNodeValue sp.n B.bytes) t.toNat s.toNat = none) ∨
         ∃ r : Option Nat, acToFGExecutable sp (absNodeValue sp.n B.bytes) t.toNat s.toNat =
              some (absNodeValue sp.n B'.bytes, r) ∧
            ((d'.regs.rax.toBitVec = 1#64 ∧ r = none) ∨
             (d'.regs.rax.toBitVec = 2#64 ∧ r = some d'.regs.rdx.toBitVec.toNat)))) := by
  rintro d ⟨⟨-, hdf, hmem⟩, ⟨hdi, hsi, hdx⟩, hI⟩
  have hpos : (0 : Int) ≤ sp.Δ := Int.le_of_lt sp.toParams.hΔ
  have hDl : sp.Δ = ((sp.Δ.toNat : Nat) : Int) := (Int.toNat_of_nonneg hpos).symm
  have hΔl : sp.Δ.toNat < 2 ^ 64 := (Int.toNat_lt hpos).2 hΔ
  rw [lbl_acToFG]
  have hlab := labels_defined sp.Δ.toNat sp.k sp.genesisRoot sp.deepDepth
  refine acToFG_exec sp hDl hΔl hg hD hk (has_code _ _ _ _) (has_parts _ _ _ _)
    (has_joined _ _ _ _) (has_fgSource _ _ _ _)
    (pre := (acToFGProg sp.Δ.toNat sp.k sp.genesisRoot sp.deepDepth).take 2)
    (rest := (acToFGProg sp.Δ.toNat sp.k sp.genesisRoot sp.deepDepth).drop 29) rfl rfl
    hlab.1 hlab.2 d ra B.bytes p R B.size hI hdi hmem
    fun d' B' hdf' hkeep hsp hB' hm' hcase => ?_
  rw [hsi, hdx] at hcase
  refine ⟨rfl, ⟨B', hB'⟩, ⟨hsp, hdf'.trans hdf, ?_, hm'⟩, ?_⟩
  · have e : ∀ a : Reg64, a ∉ .rsp :: .rsi :: lockRegs → d'.regs.get64 a = d.regs.get64 a := hkeep
    have u : ∀ x y : UInt64, x.toBitVec = y.toBitVec → x = y := fun _ _ h => UInt64.toBitVec_inj.1 h
    exact ⟨u _ _ (e .rbx (by decide)), u _ _ (e .rbp (by decide)), u _ _ (e .r12 (by decide)),
      u _ _ (e .r13 (by decide)), u _ _ (e .r14 (by decide)), u _ _ (e .r15 (by decide))⟩
  obtain ⟨hI', hres⟩ := acToFG_left_value sp hn hDl hI hcase
  rcases hres with ⟨hax, rfl, hno⟩ | hres
  · exact ⟨hI', .inl ⟨hax, rfl, hno⟩⟩
  · exact ⟨hI', .inr hres⟩

/-- **The specification of the procedure of `ac_to_fg`**, as a kraken procedure specification
(`Kraken.Executable.ProcSpec`).

For parameters `sp` of the abstract specification whose number of validators `n` is at most
`validatorLimit`, whose `k` is at most `lockWindowLimit`, and whose `Δ`, genesis root and depth of
deep sources fit in 64 bits, for every contents `B` of a concrete state that satisfy the
representation invariant, every store `st` and every AC state `A` that `B` is in the abstraction
relation with, and every two quadwords `t` and `s`: entered at the label `acToFG` under the System V
AMD64 convention (`SysV.Call`: the return address `ra` on top of the stack, and 9528 bytes of free
stack below it) with the pointer `p` to the concrete state, the time `t` and the slot `s` as
arguments, in memory that holds the concrete state at `p`, every execution in kraken's semantics
reaches the return address `ra`, and at that point, for some contents `B'` of the concrete state:

- the convention's guarantees hold (`SysV.Ret`: the stack pointer is past the return address, and
  the callee-saved registers and the rest of the memory `R` are unchanged), and the memory holds
  `B'` at `p`;
- `B'` satisfies the representation invariant;
- either `rax` is 0 (rejected) and `B' = B`, or `B'` is in the abstraction relation with the same
  store `st` and with the state `AC.acToFG` returns for the frame of `st` at the time `t`, the
  record is as it was, and `rax` is 1 when `AC.acToFG` returns no block, and 2, with the root of the
  block in `rdx`, when it returns one;
- it is rejected exactly when `t` is not a time of the slot `s`, `s` is before `m`, or `t` or
  `4Δ·(s + k + 2)` reaches the upper bound on times.

The only hypotheses are the calling convention with the stack the procedure uses, the ownership of
the concrete state, the representation invariant, the abstraction relation, the bounds on the
parameters, and kraken's assumption on the placement of the program (`WellFormedLayout`). -/
public theorem acToFG_spec (sp : AC.ACParams) (hn : sp.n ≤ validatorLimit)
    (hΔ : sp.Δ < 2 ^ 64) (hk : sp.k ≤ lockWindowLimit) (hg : sp.genesisRoot < 2 ^ 64)
    (hD : ∀ D, sp.deepDepth = some D → D < 2 ^ 64)
    [WellFormedLayout (acToFGProg sp.Δ.toNat sp.k sp.genesisRoot sp.deepDepth)]
    (B : ConcreteState) (st : Store sp.toParams (AC.Payload sp.n)) (A : AC.ACState sp.n)
    (p t s : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) :
    (acToFGProg sp.Δ.toNat sp.k sp.genesisRoot sp.deepDepth).toExecutable.ProcSpec
      (@Labels.label! (acToFGProg sp.Δ.toNat sp.k sp.genesisRoot sp.deepDepth).toExecutable.labels
        "acToFG") ra
      (fun d =>
        SysV.Call 9528 (Eq (B.bytes.At p) ⋆ R) ra d ∧ TimeArgs p t s d ∧ InvNode sp.n B.bytes ∧
        Abs B.bytes st ∧ AbsMeta (absNodeValue sp.n B.bytes) st ∧
        AbsAC (absNodeValue sp.n B.bytes) A)
      (fun d d' => ∃ B' : ConcreteState,
        SysV.Ret 9528 (Eq (B'.bytes.At p) ⋆ R) ra d d' ∧ InvNode sp.n B'.bytes ∧
        ((d'.regs.rax.toBitVec = 0#64 ∧ B' = B) ∨
         (Abs B'.bytes st ∧ AbsMeta (absNodeValue sp.n B'.bytes) st ∧
            (absNodeValue sp.n B'.bytes).record = (absNodeValue sp.n B.bytes).record ∧
            AbsAC (absNodeValue sp.n B'.bytes)
              (AC.acToFG sp A (Store.toFrame st) (t.toNat : Int)).1 ∧
            ((d'.regs.rax.toBitVec = 1#64 ∧
                (AC.acToFG sp A (Store.toFrame st) (t.toNat : Int)).2 = none) ∨
             (d'.regs.rax.toBitVec = 2#64 ∧
                ∃ X, (AC.acToFG sp A (Store.toFrame st) (t.toNat : Int)).2 = some X ∧
                  X.root = d'.regs.rdx.toBitVec.toNat)))) ∧
        (d'.regs.rax.toBitVec = 0#64 ↔
          (¬ (4 * sp.Δ * (s.toNat : Int) ≤ (t.toNat : Int) ∧
              (t.toNat : Int) < 4 * sp.Δ * ((s.toNat : Int) + 1)) ∨
            s.toNat < (absNodeValue sp.n B.bytes).m ∨ timeLimit ≤ t.toNat ∨
            (timeLimit : Int) ≤ 4 * sp.Δ * ((s.toNat : Int) + (sp.k : Int) + 2)))) := by
  rintro d ⟨hcall, hargs, hI, hS, hM, hA⟩
  have h10 : (1#64 : BitVec 64) ≠ 0#64 := by decide
  have h20 : (2#64 : BitVec 64) ≠ 0#64 := by decide
  obtain ⟨hrej, hacc⟩ := acToFGExecutable_spec sp B st A t.toNat s.toNat hI.sigma hS hA
  refine eventually_weaken _ _ _ _ ?_
    (acToFG_value sp hn hΔ hk hg hD B p t s ra R d ⟨hcall, hargs, hI⟩)
  rintro d' ⟨hpc, B', hret, hI', (⟨hax, hB, hv⟩ | ⟨r, hv, hr⟩)⟩
  · exact ⟨hpc, B', hret, hI', .inl ⟨hax, hB⟩, fun _ => hrej.1 hv, fun _ => hax⟩
  obtain ⟨hσ, hrec, hmeta, hac, hroot⟩ := hacc _ _ hv
  have hσ' : absValue sp.n B'.bytes = absValue sp.n B.bytes := hσ
  have hne : d'.data.regs.rax.toBitVec ≠ 0#64 := by
    rcases hr with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact h10
    · exact h20
  refine ⟨hpc, B', hret, hI', .inr ⟨Abs_iff.2 (by rw [hσ']; exact Abs_iff.1 hS), ?_, hrec, hac, ?_⟩,
    fun h => absurd h hne, fun h => ?_⟩
  · unfold AbsMeta at hM ⊢
    rw [hσ, hmeta]; exact hM
  · rcases hr with ⟨hax, hr⟩ | ⟨hax, hr⟩
    · rw [hr] at hroot
      exact .inl ⟨hax, Option.map_eq_none_iff.1 hroot.symm⟩
    · rw [hr] at hroot
      obtain ⟨X, hX, hXr⟩ := Option.map_eq_some_iff.1 hroot.symm
      exact .inr ⟨hax, X, hX, hXr⟩
  · exact absurd ((hrej.2 h).symm.trans hv) (Option.some_ne_none _).symm

end GoldilocksAsm
