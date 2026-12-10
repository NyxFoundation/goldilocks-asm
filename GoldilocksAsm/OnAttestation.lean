module

public import GoldilocksAsm.Region
public import GoldilocksAsm.OnAttestationExec
import Kraken.X64.Sep

/-! # The attestation branch: the specification of the procedure

`onAttestation_spec` states what the program `onAttestationProg n` (`Code.lean`) does, as a kraken
procedure specification (`Kraken.Executable.ProcSpec`), in terms of the formal specification: called
on a region that satisfies the invariant of the concrete side, with any six words as the argument,
it returns, and either it rejects and leaves the region as it was, or it accepts and the region then
decodes to the attestations of the store after `Store.onAttestation`.

The execution in kraken's semantics is `onAttestation_exec` (`OnAttestationExec.lean`); the reading
of words as attestations is in `Region.lean`. This file puts the two together. -/

namespace GoldilocksAsm

open Consensus.Goldilocks
open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

/-- The stack slot above the return address holds the word `v`: the seventh integer argument of the
System V AMD64 convention, for the stack pointer `rsp` at the entry. -/
@[expose] public def StackArg (v rsp : BitVec 64) : Mem 64 → Prop :=
  Eq ((Int.toBytes 8 v.toInt).At (rsp + 8#64))

/-- The arguments of a call, as the System V AMD64 convention passes them in registers: the pointer
`p` to the region, and the first five of the six words `w` (the sixth is on the stack, `StackArg`). -/
@[expose] public def Args (p : BitVec 64) (w : Item) (s : MachineData) : Prop :=
  s.regs.rdi.toBitVec = p ∧ s.regs.rsi.toBitVec = w.val ∧ s.regs.rdx.toBitVec = w.h ∧
  s.regs.rcx.toBitVec = w.T ∧ s.regs.r8.toBitVec = w.flags ∧ s.regs.r9.toBitVec = w.f1

/-- The label `onAttestation` is the address of the first directive of the program. -/
private theorem lbl_onAttestation (n : Nat) [WellFormedLayout (onAttestationProg n)] :
    @Labels.label! (onAttestationProg n).toExecutable.labels "onAttestation" =
      (onAttestationProg n).toExecutable.addrOf 0 :=
  Labels.label!_of_label? (label?_eq_some_addrOf rfl)

/-- **The specification of the procedure of the attestation branch**, as a kraken procedure
specification (`Kraken.Executable.ProcSpec`).

For parameters `P` of the formal specification whose number of validators `n` fits in 64 bits, for
every contents `B` of a region that satisfy the invariant of the concrete side, and for every six
words `w`: entered at the label `onAttestation` under the System V AMD64 convention (`SysV.Call`:
the return address `ra` on top of the stack) with the pointer `p` to the region and the words `w` as
arguments, in memory that holds the region at `p`, every execution in kraken's semantics reaches the
return address `ra`, and at that point, for some contents `B'` of the region:

- the convention's guarantees hold (`SysV.Ret`: the stack pointer is past the return address, and
  the callee-saved registers, the argument on the stack and the rest of the memory `R` are
  unchanged), and the memory holds `B'` at `p`;
- `B'` satisfies the invariant of the concrete side;
- either `rax` is 0 (rejected) and `B' = B`, or `rax` is 1 (accepted), `w` decodes to an attestation
  `a`, and the list `B'` decodes to is the `atts` of `Store.onAttestation` applied to `a` and the
  store whose `atts` is the list `B` decodes to;
- it is rejected exactly when `val ≥ n`, or the region is full and no attestation `w` decodes to is
  in the list `B` decodes to.

The only hypotheses are the calling convention, the ownership of the region, the invariant of the
concrete side, that `n` fits in 64 bits, and kraken's assumption on the placement of the program
(`WellFormedLayout`). -/
public theorem onAttestation_spec (P : Params) (hn : P.n < 2 ^ 64) {ACP : Type} (acp₀ : ACP)
    [WellFormedLayout (onAttestationProg P.n)]
    (B : Region) (w : Item) (p : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) :
    (onAttestationProg P.n).toExecutable.ProcSpec
      (@Labels.label! (onAttestationProg P.n).toExecutable.labels "onAttestation") ra
      (fun s =>
        SysV.Call 0 (StackArg w.f2 s.regs.rsp.toBitVec ⋆ (Eq (B.bytes.At p) ⋆ R)) ra s ∧
        Args p w s ∧ Inv P.n B.bytes)
      (fun s s' => ∃ B' : Region,
        SysV.Ret 0 (StackArg w.f2 s.regs.rsp.toBitVec ⋆ (Eq (B'.bytes.At p) ⋆ R)) ra s s' ∧
        Inv P.n B'.bytes ∧
        ((s'.regs.rax.toBitVec = 0#64 ∧ B' = B) ∨
         (s'.regs.rax.toBitVec = 1#64 ∧ ∃ a, decode? P.n w = some a ∧
            atts P.n B'.bytes = (Store.onAttestation (absStore (P := P) acp₀ B.bytes) a).atts)) ∧
        (s'.regs.rax.toBitVec = 0#64 ↔
          (P.n ≤ w.val.toNat ∨
           (count B.bytes = capacity ∧ ∀ a, decode? P.n w = some a → a ∉ atts P.n B.bytes)))) := by
  rintro t ⟨⟨-, hdf, hmem⟩, ⟨hdi, hsi, hdx, hcx, h8, h9⟩, hI⟩
  simp only [Owned.zero, emp_sep] at hmem
  obtain ⟨Bb, hsize⟩ := B
  dsimp only at hmem hI ⊢
  have h10 : (1#64 : BitVec 64) ≠ 0#64 := by decide
  rw [lbl_onAttestation]
  refine eventually_weaken _ _ _ _ ?_
    (onAttestation_exec P.n hn t ra Bb p w.f2 R (count Bb) rfl hI.1 hsize hdi hmem)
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
    obtain ⟨a, ha⟩ := decode?_of_lt (n := P.n) hlt
    have ha' : decode? P.n w.norm = some a := by rw [decode?_norm]; exact ha
    have hmem_a : a ∈ atts P.n Bb := (mem_atts_iff w.norm hI (norm_norm w) ha').2 hex
    refine ⟨hpc, ⟨Bb, hsize⟩, ⟨hsp, hdf'.trans hdf, hsv, hret Bb hB'⟩, hI,
      .inr ⟨hax, a, ha, ?_⟩, fun h => absurd (hax.symm.trans h) h10, ?_⟩
    · rw [atts_onAttestation, ite_eq_left hmem_a]
    · rintro (h | ⟨-, h⟩)
      · omega
      · exact absurd hmem_a (h a ha)
  · -- not there and full: rejected
    rw [hval] at hlt
    refine ⟨hpc, ⟨Bb, hsize⟩, ⟨hsp, hdf'.trans hdf, hsv, hret Bb hB'⟩, hI, .inl ⟨hax, rfl⟩,
      fun _ => .inr ⟨hfull, fun a ha hin => ?_⟩, fun _ => hax⟩
    have ha' : decode? P.n w.norm = some a := by rw [decode?_norm]; exact ha
    obtain ⟨i, hi, he⟩ := (mem_atts_iff w.norm hI (norm_norm w) ha').1 hin
    exact hno i hi he
  · -- not there and not full: appended, accepted
    rw [hval] at hlt
    have hc : count Bb < capacity := Nat.lt_of_le_of_ne hI.1 hfull
    obtain ⟨a, ha⟩ := decode?_of_lt (n := P.n) hlt
    have ha' : decode? P.n w.norm = some a := by rw [decode?_norm]; exact ha
    have hnot : a ∉ atts P.n Bb := fun hin => by
      obtain ⟨i, hi, he⟩ := (mem_atts_iff w.norm hI (norm_norm w) ha').1 hin
      exact hno i hi he
    have hB'' : B' = append Bb w.norm := hB'
    refine ⟨hpc, ⟨append Bb w.norm, by rw [length_append _ hsize hc]; exact hsize⟩,
      ⟨hsp, hdf'.trans hdf, hsv, hret _ hB''⟩, Inv_append w.norm hsize hc hI hlt (norm_norm w),
      .inr ⟨hax, a, ha, ?_⟩, fun h => absurd (hax.symm.trans h) h10, ?_⟩
    · show atts P.n (append Bb w.norm) = _
      rw [atts_onAttestation, ite_eq_right hnot, atts_append w.norm hsize hc ha']
    · rintro (h | ⟨h, -⟩)
      · omega
      · exact absurd h hfull

end GoldilocksAsm
