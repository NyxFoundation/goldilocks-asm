module

public import GoldilocksAsm.AcRestart.Program
public import GoldilocksAsm.AcRestart.Executable
public import GoldilocksAsm.Common.Ac.SlotCheck
import GoldilocksAsm.AcRestart.ExecutableSpec
import GoldilocksAsm.AcRestart.Correctness.Symbolic
import GoldilocksAsm.AcRestart.Correctness.ReadBack
import Kraken.X64.Sep

/-! # The restart of the AC: the specification of the procedure

`acRestart_spec` states what the program `acRestartProg Δ k g` (`AcRestart/Program.lean`) does, as a
kraken procedure specification (`Kraken.Executable.ProcSpec`), in terms of `AC.acRestart` of the
abstract specification and the abstraction relation.

The execution in kraken's semantics is `acRestart_exec` (`AcRestart/Correctness/Symbolic.lean`), and
the abstract value of the concrete state it leaves is the one `acRestartExecutable` returns
(`AcRestart/Correctness/ReadBack.lean`). `acRestart_value` puts the two together, and
`acRestartExecutable_spec` (`AcRestart/ExecutableSpec.lean`) turns the value into the state the
abstract specification returns. The proof for the node handler of a restart uses `acRestart_value`
too. -/

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks
open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

/-- The label `acRestart` is the address of the first directive of the program. -/
private theorem lbl_acRestart (Δ k g : Nat) [WellFormedLayout (acRestartProg Δ k g)] :
    @Labels.label! (acRestartProg Δ k g).toExecutable.labels "acRestart" =
      (acRestartProg Δ k g).toExecutable.addrOf 0 :=
  Labels.label!_of_label? (label?_eq_some_addrOf rfl)

/-- **The procedure of the restart computes `acRestartExecutable`.** Called on a concrete state `B`
that satisfies the representation invariant, with the time `t` and the slot `s`, it returns, and
either `rax` is 0, the concrete state is as it was and `acRestartExecutable` rejects, or `rax` is 1
and the abstract value of the concrete state is the one `acRestartExecutable` returns. -/
public theorem acRestart_value (sp : AC.ACParams) (hn : sp.n ≤ validatorLimit)
    (hΔ : sp.Δ < 2 ^ 64) (hk : sp.k ≤ lockWindowLimit) (hg : sp.genesisRoot < 2 ^ 64)
    [WellFormedLayout (acRestartProg sp.Δ.toNat sp.k sp.genesisRoot)]
    (B : ConcreteState) (p t s : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) :
    (acRestartProg sp.Δ.toNat sp.k sp.genesisRoot).toExecutable.ProcSpec
      (@Labels.label! (acRestartProg sp.Δ.toNat sp.k sp.genesisRoot).toExecutable.labels
        "acRestart") ra
      (fun d => SysV.Call 0 (Eq (B.bytes.At p) ⋆ R) ra d ∧ TimeArgs p t s d ∧ InvNode sp.n B.bytes)
      (fun d d' => ∃ B' : ConcreteState,
        SysV.Ret 0 (Eq (B'.bytes.At p) ⋆ R) ra d d' ∧ InvNode sp.n B'.bytes ∧
        ((d'.regs.rax.toBitVec = 0#64 ∧ B' = B ∧
            acRestartExecutable sp (absNodeValue sp.n B.bytes) t.toNat s.toNat = none) ∨
         (d'.regs.rax.toBitVec = 1#64 ∧
            acRestartExecutable sp (absNodeValue sp.n B.bytes) t.toNat s.toNat =
              some (absNodeValue sp.n B'.bytes)))) := by
  rintro d ⟨⟨-, hdf, hmem⟩, ⟨hdi, hsi, hdx⟩, hI⟩
  simp only [Owned.zero, emp_sep] at hmem
  have hpos : (0 : Int) ≤ sp.Δ := Int.le_of_lt sp.toParams.hΔ
  have hD : sp.Δ = ((sp.Δ.toNat : Nat) : Int) := (Int.toNat_of_nonneg hpos).symm
  have hDlt : sp.Δ.toNat < 2 ^ 64 := (Int.toNat_lt hpos).2 hΔ
  have hc := hI.sigma.blockCount_le
  have hret : ∀ (d' : MachineData) (X : List UInt8),
      (d'.dmem =⋆ RetCell ra d.regs.rsp.toBitVec ⋆ (Eq (X.At p) ⋆ R)) →
      (d'.dmem =⋆ Owned 8 d.regs.rsp.toBitVec ⋆ (Reserve 0 d.regs.rsp.toBitVec ⋆
        (Eq (X.At p) ⋆ R))) := by
    intro d' X h
    simp only [Owned.zero, emp_sep]
    exact Owned.intro h (Int.toBytes_length _ _)
  have hpass := slotPasses_iff hD sp.k (absNodeValue sp.n B.bytes).m t.toNat s.toNat
  rw [lbl_acRestart]
  refine eventually_weaken _ _ _ _ ?_ (acRestart_exec sp.Δ.toNat sp.k sp.genesisRoot hDlt hk d ra
    B.bytes p R B.size hc hdi hmem)
  rintro ⟨d', pc⟩ ⟨hpc, hsp, hdf', hsv, hout⟩
  dsimp only at hpc hsp hdf' hsv hout ⊢
  rw [hsi, hdx] at hout
  rcases hout with ⟨hax, hp, hm⟩ | ⟨hax, hp, hm⟩
  · refine ⟨hpc, ⟨restartedState (BitVec.ofNat 64 sp.genesisRoot) t s B.bytes,
      length_restartedState B.size hc⟩, ⟨hsp, hdf'.trans hdf, hsv, hret d' _ hm⟩,
      InvNode_restartedState B.size hI _ t s, .inr ⟨hax, ?_⟩⟩
    rw [absNodeValue_restartedState hn B.size hI sp.genesisRoot hg t s]
    unfold acRestartExecutable
    rw [ite_eq_left (hpass.1 hp)]
  · refine ⟨hpc, B, ⟨hsp, hdf'.trans hdf, hsv, hret d' _ (by rw [hm]; exact hmem)⟩, hI,
      .inl ⟨hax, rfl, ?_⟩⟩
    unfold acRestartExecutable
    rw [ite_eq_right fun h => hp (hpass.2 h)]

/-- **The specification of the procedure of the restart of the AC**, as a kraken procedure
specification (`Kraken.Executable.ProcSpec`).

For parameters `sp` of the abstract specification whose number of validators `n` is at most
`validatorLimit`, whose `k` is at most `lockWindowLimit`, and whose `Δ` and genesis root fit in 64
bits, for every contents `B` of a concrete state that satisfy the representation invariant, every
store `st` and every AC state `A` that `B` is in the abstraction relation with, every validator
`self`, and every two quadwords `t` and `s`: entered at the label `acRestart` under the System V
AMD64 convention (`SysV.Call`: the return address `ra` on top of the stack) with the pointer `p` to
the concrete state, the time `t` and the slot `s` as arguments, in memory that holds the concrete
state at `p`, every execution in kraken's semantics reaches the return address `ra`, and at that
point, for some contents `B'` of the concrete state:

- the convention's guarantees hold (`SysV.Ret`: the stack pointer is past the return address, and
  the callee-saved registers and the rest of the memory `R` are unchanged), and the memory holds
  `B'` at `p`;
- `B'` satisfies the representation invariant;
- either `rax` is 0 (rejected) and `B' = B`, or `rax` is 1 (restarted), `B'` is in the abstraction
  relation with the same store `st` and with the state `AC.acRestart` returns for the frame of `st`
  at the time `t`, the record is as it was, and `AC.acRestart` emits nothing;
- it is rejected exactly when `t` is not a time of the slot `s`, `s` is before `m`, or `t` or
  `4Δ·(s + k + 2)` reaches the upper bound on times.

The only hypotheses are the calling convention, the ownership of the concrete state, the
representation invariant, the abstraction relation, the bounds on the parameters, and kraken's
assumption on the placement of the program (`WellFormedLayout`). -/
public theorem acRestart_spec (sp : AC.ACParams) (hn : sp.n ≤ validatorLimit)
    (hΔ : sp.Δ < 2 ^ 64) (hk : sp.k ≤ lockWindowLimit) (hg : sp.genesisRoot < 2 ^ 64)
    [WellFormedLayout (acRestartProg sp.Δ.toNat sp.k sp.genesisRoot)]
    (B : ConcreteState) (st : Store sp.toParams (AC.Payload sp.n)) (A : AC.ACState sp.n)
    (self : Fin sp.n) (p t s : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) :
    (acRestartProg sp.Δ.toNat sp.k sp.genesisRoot).toExecutable.ProcSpec
      (@Labels.label! (acRestartProg sp.Δ.toNat sp.k sp.genesisRoot).toExecutable.labels
        "acRestart") ra
      (fun d =>
        SysV.Call 0 (Eq (B.bytes.At p) ⋆ R) ra d ∧ TimeArgs p t s d ∧ InvNode sp.n B.bytes ∧
        Abs B.bytes st ∧ AbsMeta (absNodeValue sp.n B.bytes) st ∧
        AbsAC (absNodeValue sp.n B.bytes) A)
      (fun d d' => ∃ B' : ConcreteState,
        SysV.Ret 0 (Eq (B'.bytes.At p) ⋆ R) ra d d' ∧ InvNode sp.n B'.bytes ∧
        ((d'.regs.rax.toBitVec = 0#64 ∧ B' = B) ∨
         (d'.regs.rax.toBitVec = 1#64 ∧ Abs B'.bytes st ∧
            AbsMeta (absNodeValue sp.n B'.bytes) st ∧
            (absNodeValue sp.n B'.bytes).record = (absNodeValue sp.n B.bytes).record ∧
            AbsAC (absNodeValue sp.n B'.bytes)
              (AC.acRestart sp self A (Store.toFrame st) (t.toNat : Int)).1 ∧
            (AC.acRestart sp self A (Store.toFrame st) (t.toNat : Int)).2 = [])) ∧
        (d'.regs.rax.toBitVec = 0#64 ↔
          (¬ (4 * sp.Δ * (s.toNat : Int) ≤ (t.toNat : Int) ∧
              (t.toNat : Int) < 4 * sp.Δ * ((s.toNat : Int) + 1)) ∨
            s.toNat < (absNodeValue sp.n B.bytes).m ∨ timeLimit ≤ t.toNat ∨
            (timeLimit : Int) ≤ 4 * sp.Δ * ((s.toNat : Int) + (sp.k : Int) + 2)))) := by
  rintro d ⟨hcall, hargs, hI, hS, hM, hA⟩
  have h10 : (1#64 : BitVec 64) ≠ 0#64 := by decide
  obtain ⟨hrej, hacc⟩ := acRestartExecutable_spec sp B st A self t.toNat s.toNat hI.sigma hS hA
  refine eventually_weaken _ _ _ _ ?_
    (acRestart_value sp hn hΔ hk hg B p t s ra R d ⟨hcall, hargs, hI⟩)
  rintro d' ⟨hpc, B', hret, hI', (⟨hax, hB, hv⟩ | ⟨hax, hv⟩)⟩
  · exact ⟨hpc, B', hret, hI', .inl ⟨hax, hB⟩, fun _ => hrej.1 hv, fun _ => hax⟩
  · obtain ⟨hσ, hrec, hinf, hac, hem⟩ := hacc _ hv
    have hσ' : absValue sp.n B'.bytes = absValue sp.n B.bytes := hσ
    refine ⟨hpc, B', hret, hI', .inr ⟨hax, Abs_iff.2 (by rw [hσ']; exact Abs_iff.1 hS), ?_, hrec,
      hac, hem⟩, fun h => absurd (hax.symm.trans h) h10, fun h => ?_⟩
    · show List.Forall₂ _ (absNodeValue sp.n B'.bytes).sigma.blocks _
      rw [hσ]
      exact forall₂_comp (fun e f f' h₁ h₂ blk hb => by
        rw [h₂.1, h₂.2.1, h₂.2.2]; exact h₁ blk hb) hM hinf
    · exact absurd ((hrej.2 h).symm.trans hv) (Option.some_ne_none _).symm

end GoldilocksAsm
