module

public import GoldilocksAsm.Attest.Program
public import GoldilocksAsm.Common.ConcreteState.RecordPart
public import GoldilocksAsm.NodeOnTick.Executable
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.Duties
import GoldilocksAsm.NodeOnTick.AttestSpec
public import GoldilocksAsm.Attest.Correctness.ReadBack
import GoldilocksAsm.Attest.Correctness.Symbolic
public import Kraken.X64.ProcSpec
public import Kraken.X64.SysV
import Kraken.X64.Sep

/-! # The attestation duty of the FG: the specification of the procedure

`attest_spec` states what the program `attestProg n` (`Attest/Program.lean`) does, as a kraken
procedure specification (`Kraken.Executable.ProcSpec`), in terms of `Store.attest` of the abstract
specification and the abstraction relations.

The execution in kraken's semantics is `attest_exec` (`Attest/Correctness/Symbolic.lean`).
`attest_parts` states it as a procedure that computes `attestValue` (`NodeOnTick/Executable.lean`),
from the parts of `Σ` and `Λ` alone, `attest_value` with all the parts of a concrete state,
and `attestValue_absValue` (`NodeOnTick/AttestSpec.lean`) turns the value into what the abstract
specification returns. -/

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks
open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

/-- The size of an attestation output in bytes: the six quadwords of an item. -/
@[expose] public def attBytes : Nat := 8 * itemQwords

/-- The arguments of the procedure of the attestation duty, as the System V AMD64 convention passes
them: the pointer `p` to the concrete state, the validator `v`, the root `src` of the source, and
the pointer `q` to the attestation output. -/
@[expose] public def AttestArgs (p v src q : BitVec 64) (d : MachineData) : Prop :=
  d.regs.rdi.toBitVec = p ∧ d.regs.rsi.toBitVec = v ∧ d.regs.rdx.toBitVec = src ∧
    d.regs.rcx.toBitVec = q

/-- The label `attest` is the address of the first directive of the program. -/
private theorem lbl_attest (n : Nat) [WellFormedLayout (attestProg n)] :
    @Labels.label! (attestProg n).toExecutable.labels "attest" =
      (attestProg n).toExecutable.addrOf 0 :=
  Labels.label!_of_label? (label?_eq_some_addrOf rfl)

/-- **The procedure of the attestation duty computes `attestValue`**, on the parts of `Σ` and `Λ`.
Called on a concrete state `B` that satisfies the representation invariant of these two parts and
whose heights of the record are in the abstraction relation with a record, with the validator `v`
and the root `src` of the source, it returns, the representation invariant of the two parts is kept,
and either `rax` is 0, the concrete state is as it was and `v` is not below `n` or `attestValue`
rejects; or `rax` is 1, the concrete state is as it was and `attestValue` returns no attestation; or
`rax` is 2, only the part of `Λ` of the concrete state has changed, within the capacities, its
heights are those of the value `attestValue` returns, and the attestation output stands for the
attestation it returns. -/
public theorem attest_parts (n : Nat) (hn : n ≤ validatorLimit) [WellFormedLayout (attestProg n)]
    (B : ConcreteState) (W : List UInt8) (Λ : FG.Record) (p v src q : BitVec 64) (ra : Int64)
    (R : Mem 64 → Prop) :
    (attestProg n).toExecutable.ProcSpec
      (@Labels.label! (attestProg n).toExecutable.labels "attest") ra
      (fun d =>
        SysV.Call 0 (Eq (B.bytes.At p) ⋆ (Eq (W.At q) ⋆ R)) ra d ∧ AttestArgs p v src q d ∧
        W.length = attBytes ∧ InvFG n B.bytes ∧ AbsRecord (recordItems B.bytes) Λ)
      (fun d d' => ∃ (B' : ConcreteState) (W' : List UInt8), W'.length = attBytes ∧
        SysV.Ret 0 (Eq (B'.bytes.At p) ⋆ (Eq (W'.At q) ⋆ R)) ra d d' ∧ InvFG n B'.bytes ∧
        ((d'.regs.rax.toBitVec = 0#64 ∧ B' = B ∧ ∀ hv : v.toNat < n,
            attestValue (absNodeValue n B.bytes) ⟨v.toNat, hv⟩ src.toNat = none) ∨
         (d'.regs.rax.toBitVec = 1#64 ∧ B' = B ∧ ∃ hv : v.toNat < n,
            attestValue (absNodeValue n B.bytes) ⟨v.toNat, hv⟩ src.toNat =
              some (absNodeValue n B.bytes, none)) ∨
         (d'.regs.rax.toBitVec = 2#64 ∧ RecordOnly B.bytes B'.bytes ∧
            (recordItems B'.bytes).length ≤ recordCapacity ∧
            (∀ it ∈ recordItems B'.bytes, it.timeouts.length ≤ timeoutCapacity) ∧
            ∃ (hv : v.toNat < n) (a : FG.Att n),
              attestValue (absNodeValue n B.bytes) ⟨v.toNat, hv⟩ src.toNat =
                some ({ absNodeValue n B.bytes with record := recordItems B'.bytes }, some a) ∧
              absItem? n (itemAt W' 0) = some a))) := by
  rintro d ⟨⟨-, hdf, hmem⟩, ⟨hdi, hsi, hdx, hcx⟩, hW, hI, hR⟩
  simp only [Owned.zero, emp_sep] at hmem
  have hlen : ∀ X, (recordItems X).length = (qwordAt X recordAt).toNat := fun X => by
    simp only [recordItems, List.length_map, List.length_range]
  have hb : ∀ it ∈ recordItems B.bytes, it.timeouts.length ≤ timeoutCapacity := by
    intro it hit
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hit
    rw [length_timeouts]
    exact hI.2.2 i (List.mem_range.1 hi)
  have hsame : ∀ it ∈ recordItems B.bytes, ∀ it' ∈ recordItems B.bytes, it.height = it'.height →
      it.target = it'.target := fun it hit it' hit' h => by
    rw [← (hR.held it hit).1, ← (hR.held it' hit').1, h]
  have hret : ∀ (d' : MachineData) (X W' : List UInt8),
      (d'.dmem =⋆ RetCell ra d.regs.rsp.toBitVec ⋆ (Eq (X.At p) ⋆ (Eq (W'.At q) ⋆ R))) →
      (d'.dmem =⋆ Owned 8 d.regs.rsp.toBitVec ⋆ (Reserve 0 d.regs.rsp.toBitVec ⋆
        (Eq (X.At p) ⋆ (Eq (W'.At q) ⋆ R)))) := by
    intro d' X W' h
    simp only [Owned.zero, emp_sep]
    exact Owned.intro h (Int.toBytes_length _ _)
  rw [lbl_attest]
  refine eventually_weaken _ _ _ _ ?_
    (attest_exec (Nat.lt_of_le_of_lt hn (by decide)) B.bytes W B.size hW hI.1.blockCount_le
      (by rw [hlen]; exact hI.2.1) hb hsame hdi hsi hdx hcx hmem)
  rintro ⟨d', pc⟩ ⟨hpc, hsp, hdf', hsv, X, W', ⟨hW', hout⟩, hm⟩
  dsimp only at hpc hsp hdf' hsv hout hm ⊢
  rcases hout with ⟨hax, rfl, hv⟩ | ⟨hax, rfl, hv⟩ | ⟨hax, ho, hc, ht, hv, a, hval, hout⟩
  · exact ⟨hpc, B, W', hW', ⟨hsp, hdf'.trans hdf, hsv, hret d' _ _ hm⟩, hI,
      .inl ⟨hax, rfl, hv⟩⟩
  · exact ⟨hpc, B, W', hW', ⟨hsp, hdf'.trans hdf, hsv, hret d' _ _ hm⟩, hI,
      .inr (.inl ⟨hax, rfl, hv⟩)⟩
  · exact ⟨hpc, ⟨X, ho.1⟩, W', hW', ⟨hsp, hdf'.trans hdf, hsv, hret d' _ _ hm⟩,
      hI.of_record ho hc ht, .inr (.inr ⟨hax, ho, hc, ht, hv, a, hval, hout⟩)⟩

/-- **The procedure of the attestation duty of the FG computes `attestValue`**, with all the parts
of a concrete state. Called on a concrete state `B` that satisfies the representation invariant and
whose heights of the record are in the abstraction relation with a record, with the validator `v`
and the root `src` of the source, it returns, and either `rax` is 0, the concrete state is as it was
and `v` is not below `n` or `attestValue` rejects; or `rax` is 1, the concrete state is as it was
and `attestValue` returns no attestation; or `rax` is 2, the abstract value of the concrete state is
the one `attestValue` returns, and the attestation output stands for the attestation it returns. -/
public theorem attest_value (n : Nat) (hn : n ≤ validatorLimit) [WellFormedLayout (attestProg n)]
    (B : ConcreteState) (W : List UInt8) (Λ : FG.Record) (p v src q : BitVec 64) (ra : Int64)
    (R : Mem 64 → Prop) :
    (attestProg n).toExecutable.ProcSpec
      (@Labels.label! (attestProg n).toExecutable.labels "attest") ra
      (fun d =>
        SysV.Call 0 (Eq (B.bytes.At p) ⋆ (Eq (W.At q) ⋆ R)) ra d ∧ AttestArgs p v src q d ∧
        W.length = attBytes ∧ InvNode n B.bytes ∧ AbsRecord (absNodeValue n B.bytes).record Λ)
      (fun d d' => ∃ (B' : ConcreteState) (W' : List UInt8), W'.length = attBytes ∧
        SysV.Ret 0 (Eq (B'.bytes.At p) ⋆ (Eq (W'.At q) ⋆ R)) ra d d' ∧ InvNode n B'.bytes ∧
        ((d'.regs.rax.toBitVec = 0#64 ∧ B' = B ∧ ∀ hv : v.toNat < n,
            attestValue (absNodeValue n B.bytes) ⟨v.toNat, hv⟩ src.toNat = none) ∨
         (d'.regs.rax.toBitVec = 1#64 ∧ B' = B ∧ ∃ hv : v.toNat < n,
            attestValue (absNodeValue n B.bytes) ⟨v.toNat, hv⟩ src.toNat =
              some (absNodeValue n B.bytes, none)) ∨
         (d'.regs.rax.toBitVec = 2#64 ∧ ∃ (hv : v.toNat < n) (a : FG.Att n),
            attestValue (absNodeValue n B.bytes) ⟨v.toNat, hv⟩ src.toNat =
              some (absNodeValue n B'.bytes, some a) ∧
            absItem? n (itemAt W' 0) = some a))) := by
  rintro d ⟨hcall, hargs, hW, hI, hR⟩
  refine eventually_weaken _ _ _ _ ?_
    (attest_parts n hn B W Λ p v src q ra R d ⟨hcall, hargs, hW, hI.fg, hR⟩)
  rintro d' ⟨hpc, B', W', hW', hret, -, hout⟩
  rcases hout with ⟨hax, rfl, hv⟩ | ⟨hax, rfl, hv⟩ | ⟨hax, ho, hc, ht, hv, a, hval, hout⟩
  · exact ⟨hpc, _, W', hW', hret, hI, .inl ⟨hax, rfl, hv⟩⟩
  · exact ⟨hpc, _, W', hW', hret, hI, .inr (.inl ⟨hax, rfl, hv⟩)⟩
  · refine ⟨hpc, B', W', hW', hret, hI.of_record hn ho hc ht, .inr (.inr ⟨hax, hv, a, ?_, hout⟩)⟩
    rw [hval]
    exact congrArg (fun x => some (x, some a)) (absNodeValue_of_record hn hI ho).symm

/-- **The specification of the procedure of the attestation duty of the FG**, as a kraken procedure
specification (`Kraken.Executable.ProcSpec`).

For parameters `P` of the abstract specification whose number of validators `n` is at most
`validatorLimit`, for every contents `B` of a concrete state that satisfy the representation
invariant, every store `st` and every record `Λ` that `B` is in the abstraction relation with, every
two quadwords `v` and `src`, every block `C` with the root `src`, and every contents `W` of an
attestation output: entered at the label `attest` under the System V AMD64 convention (`SysV.Call`:
the return address `ra` on top of the stack) with the pointer `p` to the concrete state, the
validator `v`, the root `src` of the source and the pointer `q` to the attestation output as
arguments, in memory that holds the concrete state at `p` and the attestation output at `q`, every
execution in kraken's semantics reaches the return address `ra`, and at that point, for some
contents `B'` of the concrete state and `W'` of the attestation output:

- the convention's guarantees hold (`SysV.Ret`: the stack pointer is past the return address, and
  the callee-saved registers and the rest of the memory `R` are unchanged), and the memory holds
  `B'` at `p` and `W'` at `q`;
- `B'` satisfies the representation invariant;
- one of three holds: `rax` is 0 (rejected) and `B' = B`; `rax` is 1, `B' = B`, and `Store.attest`
  returns none for the validator `v`; or `rax` is 2, `Store.attest` returns an attestation and a
  record, the six quadwords of `W'` stand for the attestation, and `B'` is in the abstraction
  relation with the same store `st` and with that record, and reads as `B` but for the heights of
  the record;
- it is rejected exactly when `v` is not below `n`, the store has no block at the root `src`, it has
  none at `Th` of the chain state there, or `Store.attest` returns an attestation and, with it
  recorded, the heights are more than `recordCapacity`, or it is a timeout and its height has more
  roots of timeouts than `timeoutCapacity`.

The only hypotheses are the calling convention, the ownership of the concrete state and of the
attestation output, the representation invariant, the abstraction relation, the bound on `n`, and
kraken's assumption on the placement of the program (`WellFormedLayout`). -/
public theorem attest_spec (P : Params) (hn : P.n ≤ validatorLimit) {ACP : Type}
    [WellFormedLayout (attestProg P.n)]
    (B : ConcreteState) (W : List UInt8) (st : Store P ACP) (Λ : FG.Record)
    (p v src q : BitVec 64) (C : NodeBlock P ACP) (hC : C.root = src.toNat) (ra : Int64)
    (R : Mem 64 → Prop) :
    (attestProg P.n).toExecutable.ProcSpec
      (@Labels.label! (attestProg P.n).toExecutable.labels "attest") ra
      (fun d =>
        SysV.Call 0 (Eq (B.bytes.At p) ⋆ (Eq (W.At q) ⋆ R)) ra d ∧ AttestArgs p v src q d ∧
        W.length = attBytes ∧ InvNode P.n B.bytes ∧ Abs B.bytes st ∧
        AbsRecord (absNodeValue P.n B.bytes).record Λ)
      (fun d d' => ∃ (B' : ConcreteState) (W' : List UInt8), W'.length = attBytes ∧
        SysV.Ret 0 (Eq (B'.bytes.At p) ⋆ (Eq (W'.At q) ⋆ R)) ra d d' ∧ InvNode P.n B'.bytes ∧
        ((d'.regs.rax.toBitVec = 0#64 ∧ B' = B) ∨
         (d'.regs.rax.toBitVec = 1#64 ∧ B' = B ∧
            ∃ hv : v.toNat < P.n, st.attest Λ ⟨v.toNat, hv⟩ C = none) ∨
         (d'.regs.rax.toBitVec = 2#64 ∧ ∃ (hv : v.toNat < P.n) (a : FG.Att P.n) (Λ' : FG.Record),
            st.attest Λ ⟨v.toNat, hv⟩ C = some (a, Λ') ∧ absItem? P.n (itemAt W' 0) = some a ∧
            Abs B'.bytes st ∧ AbsRecord (absNodeValue P.n B'.bytes).record Λ' ∧
            absNodeValue P.n B'.bytes = { absNodeValue P.n B.bytes with
              record := (absNodeValue P.n B'.bytes).record })) ∧
        (d'.regs.rax.toBitVec = 0#64 ↔
          (P.n ≤ v.toNat ∨ ∃ hv : v.toNat < P.n,
            (st.blocks C.root = none ∨ st.blocks (st.σ C.root).Th = none ∨
              ∃ a Λ', st.attest Λ ⟨v.toNat, hv⟩ C = some (a, Λ') ∧
                (recordCapacity <
                    (recordAttValue (absNodeValue P.n B.bytes).record a).length ∨
                  (a.timeout = true ∧
                    ∃ it ∈ recordAttValue (absNodeValue P.n B.bytes).record a,
                      it.height = a.h ∧ timeoutCapacity < it.timeouts.length)))))) := by
  rintro d ⟨hcall, hargs, hW, hI, hS, hR⟩
  have h10 : (1#64 : BitVec 64) ≠ 0#64 := by decide
  have h20 : (2#64 : BitVec 64) ≠ 0#64 := by decide
  have spec := fun hv : v.toNat < P.n =>
    attestValue_absValue (absNodeValue P.n B.bytes) st Λ ⟨v.toNat, hv⟩ C (Abs_iff.1 hS) hR
  rw [hC] at spec
  refine eventually_weaken _ _ _ _ ?_
    (attest_value P.n hn B W Λ p v src q ra R d ⟨hcall, hargs, hW, hI, hR⟩)
  rintro d' ⟨hpc, B', W', hW', hret, hI', hout⟩
  refine ⟨hpc, B', W', hW', hret, hI', ?_⟩
  rcases hout with ⟨hax, hB, hv⟩ | ⟨hax, hB, hv, hval⟩ | ⟨hax, hv, a, hval, hit⟩
  · refine ⟨.inl ⟨hax, hB⟩, fun _ => ?_, fun _ => hax⟩
    by_cases h : v.toNat < P.n
    · exact .inr ⟨h, by rw [hC]; exact (spec h).1.1 (hv h)⟩
    · exact .inl (Nat.not_lt.1 h)
  · obtain ⟨hrej, hacc⟩ := spec hv
    obtain ⟨_, -, -, hr⟩ := hacc _ _ hval
    refine ⟨.inr (.inl ⟨hax, hB, hv, ?_⟩), fun h => absurd (hax.symm.trans h) h10, ?_⟩
    · exact Option.map_eq_none_iff.1 hr.symm
    · rintro (h | ⟨_, h⟩)
      · exact absurd hv (Nat.not_lt.2 h)
      · rw [hC] at h
        exact absurd ((hrej.2 h).symm.trans hval) (Option.some_ne_none _).symm
  · obtain ⟨hrej, hacc⟩ := spec hv
    obtain ⟨l', hl, hR', hr⟩ := hacc _ _ hval
    obtain ⟨⟨a', Λ'⟩, hatt, ha⟩ := Option.map_eq_some_iff.1 hr.symm
    have ha' : a' = a := ha
    subst ha'
    rw [hatt] at hR'
    have hrec : (absNodeValue P.n B'.bytes).record = l' := by rw [hl]
    refine ⟨.inr (.inr ⟨hax, hv, a', Λ', hatt, hit, ?_, by rw [hrec]; exact hR',
      by rw [hrec]; exact hl⟩), fun h => absurd (hax.symm.trans h) h20, ?_⟩
    · have hσ : absValue P.n B'.bytes = absValue P.n B.bytes := congrArg AbsNodeValue.sigma hl
      exact Abs_iff.2 (by rw [hσ]; exact Abs_iff.1 hS)
    · rintro (h | ⟨_, h⟩)
      · exact absurd hv (Nat.not_lt.2 h)
      · rw [hC] at h
        exact absurd ((hrej.2 h).symm.trans hval) (Option.some_ne_none _).symm

end GoldilocksAsm
