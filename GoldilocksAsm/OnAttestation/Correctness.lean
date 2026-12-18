module

public import GoldilocksAsm.Common.ConcreteState.Basic
public import GoldilocksAsm.Common.Machine.StackFrame
public import GoldilocksAsm.OnAttestation.Correctness.Symbolic
import Kraken.X64.Sep

/-! # The attestation handler: the specification of the procedure

`onAttestation_spec` states what the program `onAttestationProg n` (`OnAttestation/Program.lean`)
does, as a kraken procedure specification (`Kraken.Executable.ProcSpec`), in terms of the abstract
specification: called on a concrete state that satisfies the representation invariant, with any six
quadwords as the argument, it returns, and either it rejects and leaves the concrete state as it
was, or it accepts, leaves the rest of the concrete state (all but the number of attestations and
their items) as it was, and the abstract value of its attestations is then the `atts` of the store
after `Store.onAttestation`.

The execution in kraken's semantics is `onAttestation_exec`
(`OnAttestation/Correctness/Symbolic.lean`); the reading of quadwords as attestations is in
`Common/ConcreteState/Basic.lean`. This file puts the two together. -/

namespace GoldilocksAsm

open Consensus.Goldilocks
open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

/-- The arguments of a call, as the System V AMD64 convention passes them in registers: the pointer
`p` to the concrete state, and the first five of the six quadwords `w` (the sixth is on the stack,
`StackArg`). -/
@[expose] public def Args (p : BitVec 64) (w : Item) (s : MachineData) : Prop :=
  s.regs.rdi.toBitVec = p ∧ s.regs.rsi.toBitVec = w.val ∧ s.regs.rdx.toBitVec = w.h ∧
  s.regs.rcx.toBitVec = w.T ∧ s.regs.r8.toBitVec = w.flags ∧ s.regs.r9.toBitVec = w.f1

/-- The label `onAttestation` is the address of the first directive of the program. -/
private theorem lbl_onAttestation (n : Nat) [WellFormedLayout (onAttestationProg n)] :
    @Labels.label! (onAttestationProg n).toExecutable.labels "onAttestation" =
      (onAttestationProg n).toExecutable.addrOf 0 :=
  Labels.label!_of_label? (label?_eq_some_addrOf rfl)

/-- **The specification of the procedure of the attestation handler**, as a kraken procedure
specification (`Kraken.Executable.ProcSpec`).

For parameters `P` of the abstract specification whose number of validators `n` fits in 64 bits, for
every contents `B` of a concrete state that satisfy the representation invariant, and for every six
quadwords `w`: entered at the label `onAttestation` under the System V AMD64 convention
(`SysV.Call`: the return address `ra` on top of the stack) with the pointer `p` to the concrete
state and the quadwords `w` as arguments, in memory that holds the concrete state at `p`, every
execution in kraken's semantics reaches the return address `ra`, and at that point, for some
contents `B'` of the concrete state:

- the convention's guarantees hold (`SysV.Ret`: the stack pointer is past the return address, and
  the callee-saved registers, the argument on the stack and the rest of the memory `R` are
  unchanged), and the memory holds `B'` at `p`;
- `B'` satisfies the representation invariant;
- either `rax` is 0 (rejected) and `B' = B`, or `rax` is 1 (accepted), the rest of the concrete
  state (all but the number of attestations and their items) is unchanged, the abstract value of `w`
  is an attestation `a`, and the abstract value of the attestations of `B'` is the `atts` of
  `Store.onAttestation` applied to `a` and the store whose `atts` is the abstract value of the
  attestations of `B`;
- it is rejected exactly when `val ≥ n`, or the concrete state is full and the abstract value of `w`
  is not in the abstract value of the attestations of `B`.

The only hypotheses are the calling convention, the ownership of the concrete state, the
representation invariant, that `n` fits in 64 bits, and kraken's assumption on the placement of the
program (`WellFormedLayout`). -/
public theorem onAttestation_spec (P : Params) (hn : P.n < 2 ^ 64) {ACP : Type} (acp₀ : ACP)
    [WellFormedLayout (onAttestationProg P.n)]
    (B : ConcreteState) (w : Item) (p : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) :
    (onAttestationProg P.n).toExecutable.ProcSpec
      (@Labels.label! (onAttestationProg P.n).toExecutable.labels "onAttestation") ra
      (fun s =>
        SysV.Call 0 (StackArg w.f2 s.regs.rsp.toBitVec ⋆ (Eq (B.bytes.At p) ⋆ R)) ra s ∧
        Args p w s ∧ Inv P.n B.bytes)
      (fun s s' => ∃ B' : ConcreteState,
        SysV.Ret 0 (StackArg w.f2 s.regs.rsp.toBitVec ⋆ (Eq (B'.bytes.At p) ⋆ R)) ra s s' ∧
        Inv P.n B'.bytes ∧
        ((s'.regs.rax.toBitVec = 0#64 ∧ B' = B) ∨
         (s'.regs.rax.toBitVec = 1#64 ∧ rest B'.bytes = rest B.bytes ∧
           ∃ a, absItem? P.n w = some a ∧
            atts P.n B'.bytes = (Store.onAttestation (absStore (P := P) acp₀ B.bytes) a).atts)) ∧
        (s'.regs.rax.toBitVec = 0#64 ↔
          (P.n ≤ w.val.toNat ∨
           (attCount B.bytes = attCapacity ∧ ∀ a, absItem? P.n w = some a →
             a ∉ atts P.n B.bytes)))) := by
  rintro t ⟨⟨-, hdf, hmem⟩, ⟨hdi, hsi, hdx, hcx, h8, h9⟩, hI⟩
  simp only [Owned.zero, emp_sep] at hmem
  obtain ⟨Bb, hsize⟩ := B
  dsimp only at hmem hI ⊢
  have h10 : (1#64 : BitVec 64) ≠ 0#64 := by decide
  rw [lbl_onAttestation]
  refine eventually_weaken _ _ _ _ ?_
    (onAttestation_exec P.n hn t ra Bb p w.f2 R (attCount Bb) rfl hI.attCount_le
      (by rw [hsize]; decide)
      (by rw [hsize]; decide) hdi hmem)
  rintro ⟨s', pc⟩ ⟨hpc, hsp, hdf', hsv, B', hmem', hout⟩
  dsimp only at hpc hsp hdf' hsv hmem' hout ⊢
  rw [hsi, hdx, hcx, h8, h9] at hout
  have hwn : (Item.norm ⟨w.val, w.h, w.T, w.flags, w.f1, w.f2⟩) = w.norm := rfl
  rw [hwn] at hout
  have hval : w.norm.val = w.val := rfl
  have hret : ∀ B'' : List UInt8, B' = B'' →
      (s'.dmem =⋆ Owned 8 t.regs.rsp.toBitVec ⋆ (Reserve 0 t.regs.rsp.toBitVec ⋆
        (StackArg w.f2 t.regs.rsp.toBitVec ⋆ (Eq (B''.At p) ⋆ R)))) := by
    intro B'' h
    simp only [Owned.zero, emp_sep]
    rw [← h]
    exact Owned.intro hmem' (Int.toBytes_length _ _)
  rcases hout with ⟨hge, hax, hB'⟩ | ⟨hlt, hex, hax, hB'⟩ | ⟨hlt, hno, hfull, hax, hB'⟩ |
    ⟨hlt, hno, hfull, hax, hB'⟩
  · -- `val ≥ n`: rejected
    rw [hval] at hge
    exact ⟨hpc, ⟨Bb, hsize⟩, ⟨hsp, hdf'.trans hdf, hsv, hret Bb hB'⟩, hI, .inl ⟨hax, rfl⟩,
      fun _ => .inl hge, fun _ => hax⟩
  · -- already there: accepted, unchanged
    rw [hval] at hlt
    obtain ⟨a, ha⟩ := absItem?_of_lt (n := P.n) hlt
    have ha' : absItem? P.n w.norm = some a := by rw [absItem?_norm]; exact ha
    have hmem_a : a ∈ atts P.n Bb := (mem_atts_iff w.norm hI (norm_norm w) ha').2 hex
    refine ⟨hpc, ⟨Bb, hsize⟩, ⟨hsp, hdf'.trans hdf, hsv, hret Bb hB'⟩, hI,
      .inr ⟨hax, rfl, a, ha, ?_⟩, fun h => absurd (hax.symm.trans h) h10, ?_⟩
    · rw [atts_onAttestation, ite_eq_left hmem_a]
    · rintro (h | ⟨-, h⟩)
      · omega
      · exact absurd hmem_a (h a ha)
  · -- not there and full: rejected
    rw [hval] at hlt
    refine ⟨hpc, ⟨Bb, hsize⟩, ⟨hsp, hdf'.trans hdf, hsv, hret Bb hB'⟩, hI, .inl ⟨hax, rfl⟩,
      fun _ => .inr ⟨hfull, fun a ha hin => ?_⟩, fun _ => hax⟩
    have ha' : absItem? P.n w.norm = some a := by rw [absItem?_norm]; exact ha
    obtain ⟨i, hi, he⟩ := (mem_atts_iff w.norm hI (norm_norm w) ha').1 hin
    exact hno i hi he
  · -- not there and not full: appended, accepted
    rw [hval] at hlt
    have hc : attCount Bb < attCapacity := Nat.lt_of_le_of_ne hI.attCount_le hfull
    obtain ⟨a, ha⟩ := absItem?_of_lt (n := P.n) hlt
    have ha' : absItem? P.n w.norm = some a := by rw [absItem?_norm]; exact ha
    have hnot : a ∉ atts P.n Bb := fun hin => by
      obtain ⟨i, hi, he⟩ := (mem_atts_iff w.norm hI (norm_norm w) ha').1 hin
      exact hno i hi he
    have hB'' : B' = appendAtt Bb w.norm := hB'
    refine ⟨hpc, ⟨appendAtt Bb w.norm, by rw [length_appendAtt _ hsize hc]; exact hsize⟩,
      ⟨hsp, hdf'.trans hdf, hsv, hret _ hB''⟩, Inv_appendAtt w.norm hsize hc hI hlt (norm_norm w),
      .inr ⟨hax, rest_appendAtt w.norm hsize hc, a, ha, ?_⟩, fun h =>
        absurd (hax.symm.trans h) h10, ?_⟩
    · show atts P.n (appendAtt Bb w.norm) = _
      rw [atts_onAttestation, ite_eq_right hnot, atts_appendAtt w.norm hsize hc ha']
    · rintro (h | ⟨h, -⟩)
      · omega
      · exact absurd h hfull

end GoldilocksAsm
