module

public import GoldilocksAsm.Code
public import GoldilocksAsm.Words
import Kraken.Tactics
import Kraken.X64.Sep
public import Kraken.X64.ProcSpec
public import Kraken.X64.SysV

/-! # The execution of the attestation procedure, in terms of words

`onAttestation_exec` runs the program `onAttestationProg n` (`Code.lean`) in kraken's x86-64
semantics (`step1`), from its entry to the return address, and says what it does to the words of the
block of memory it is given (`Outcome`). Nothing in this file defines how an instruction executes,
and nothing here mentions attestations: reading the words as attestations is done in
`OnAttestation.lean`.

The proof follows the program. Each stretch of straight-line code is run symbolically (`kstep`) in a
lemma of its own: the prologue, the entry of the scan, one item of the scan, the step to the next
item, the append, and the three return sequences. The scan is kraken's loop rule `tailrec_loop`
around the lemma for one item. Memory is read and written through `Holds` and `word_sep`
(`Words.lean`). -/

namespace GoldilocksAsm

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

-- `kstep` unfolds kraken's interpreter by definitional reduction, which nests deeply.
set_option maxRecDepth 100000
-- The same list of rewriting rules is used for every memory access, whichever of them apply.
set_option linter.unusedSimpArgs false

private theorem sub_beq_zero (a b : BitVec 64) : (a - b == BitVec.zero 64) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro h0; apply h
    have e : a - b + b = BitVec.zero 64 + b := by rw [h0]
    rw [BitVec.sub_add_cancel] at e
    simpa using e

private theorem cf_sub (a b : BitVec 64) :
    ((a - b).unsigned != a.unsigned - b.unsigned) = decide (a.toNat < b.toNat) := by
  simp only [BitVec.unsigned, bne, BitVec.toNat_sub]
  by_cases h : a.toNat < b.toNat
  · simp only [h, decide_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]; omega
  · simp only [h, decide_false, Bool.not_eq_false', beq_iff_eq]; omega

private def Keep (s st : MachineData) : Prop :=
  st.regs.rsp = s.regs.rsp ∧ SavedRegs s st ∧ st.df = s.df ∧ st.dmem = s.dmem ∧
  st.regs.rdi = s.regs.rdi ∧ st.regs.rsi = s.regs.rsi ∧ st.regs.rdx = s.regs.rdx ∧
  st.regs.rcx = s.regs.rcx ∧ st.regs.r8 = s.regs.r8 ∧ st.regs.r9 = s.regs.r9 ∧
  st.regs.r10 = s.regs.r10

private theorem Keep.refl (s : MachineData) : Keep s s :=
  ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem Keep.trans {a b c : MachineData} (h1 : Keep a b) (h2 : Keep b c) : Keep a c := by
  obtain ⟨a1, ⟨a2, a3, a4, a5, a6, a7⟩, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := h1
  obtain ⟨b1, ⟨b2, b3, b4, b5, b6, b7⟩, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := h2
  exact ⟨b1.trans a1, ⟨b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7⟩,
    b8.trans a8, b9.trans a9, b10.trans a10, b11.trans a11, b12.trans a12, b13.trans a13,
    b14.trans a14, b15.trans a15, b16.trans a16⟩

/-- The six argument words, in the registers that hold them from the prologue on. -/
private def regsOf (s : MachineData) : Item :=
  ⟨s.regs.rsi.toBitVec, s.regs.rdx.toBitVec, s.regs.rcx.toBitVec, s.regs.r8.toBitVec,
    s.regs.r9.toBitVec, s.regs.r10.toBitVec⟩

private theorem Keep.args {s st : MachineData} (h : Keep s st) : regsOf st = regsOf s := by
  obtain ⟨-, -, -, -, -, a11, a12, a13, a14, a15, a16⟩ := h
  simp only [regsOf, a11, a12, a13, a14, a15, a16]

private theorem offs (p : BitVec 64) (j : Nat) :
    (p + BitVec.ofNat 64 (8 * j) + 8#64 = p + BitVec.ofNat 64 (8 * (j + 1))) ∧
    (p + BitVec.ofNat 64 (8 * j) + 16#64 = p + BitVec.ofNat 64 (8 * (j + 2))) ∧
    (p + BitVec.ofNat 64 (8 * j) + 24#64 = p + BitVec.ofNat 64 (8 * (j + 3))) ∧
    (p + BitVec.ofNat 64 (8 * j) + 32#64 = p + BitVec.ofNat 64 (8 * (j + 4))) ∧
    (p + BitVec.ofNat 64 (8 * j) + 40#64 = p + BitVec.ofNat 64 (8 * (j + 5))) := by
  have hoff : ∀ k : Nat, p + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 (8 * k) = p + BitVec.ofNat 64 (8 * (j + k)) := by
    intro k; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
  exact ⟨hoff 1, hoff 2, hoff 3, hoff 4, hoff 5⟩

section
variable (n : Nat) [WellFormedLayout (onAttestationProg n)]

private theorem scan_body (s : MachineData) (B : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (j : Nat) (hj : 8 * (j + 5) + 8 ≤ B.length) (hl : B.length ≤ 2 ^ 64)
    (hax : s.regs.rax.toBitVec = p + BitVec.ofNat 64 (8 * j))
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 (onAttestationProg n).toExecutable)
      (fun st => Keep s st.data ∧ st.data.regs.rax = s.regs.rax ∧ st.data.regs.r11 = s.regs.r11 ∧
        ((st.pc = (onAttestationProg n).toExecutable.addrOf 27 ∧ itemAt B j = regsOf s) ∨
         (st.pc = (onAttestationProg n).toExecutable.addrOf 29 ∧ ¬ itemAt B j = regsOf s)))
      ⟨s, (onAttestationProg n).toExecutable.addrOf 14⟩ := by
  have keep : ∀ st : StatusFlags, Keep s { s with status := st } :=
    fun _ => ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
    rw [hax]
    exact word_sep (j + 0) hm (by omega) hl
  case h_len => exact length_word (j + 0) (by omega)
  kstep 1
  tactic =>
  rename_i v0 st0
  have hv0 : (v0 == BitVec.zero 64) = decide (wordAt B (j + 0) = s.regs.rsi.toBitVec) := by
    rw [← sub_beq_zero]; rfl
  by_cases e0 : wordAt B (j + 0) = s.regs.rsi.toBitVec
  · simp only [hv0, e0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
        show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl, BitVec.add_zero]
      rw [hax, show p + BitVec.ofNat 64 (8 * j) + 8#64 = p + BitVec.ofNat 64 (8 * (j + 1)) by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]]
      exact word_sep (j + 1) hm (by omega) hl
    case h_len => exact length_word (j + 1) (by omega)
    kstep 1
    tactic =>
    rename_i v1 st1
    have hv1 : (v1 == BitVec.zero 64) = decide (wordAt B (j + 1) = s.regs.rdx.toBitVec) := by
      rw [← sub_beq_zero]; rfl
    by_cases e1 : wordAt B (j + 1) = s.regs.rdx.toBitVec
    · simp only [hv1, e1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      sym =>
      kstep 1
      case h_mem => tactic =>
        simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
          show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl, BitVec.add_zero]
        rw [hax, show p + BitVec.ofNat 64 (8 * j) + 16#64 = p + BitVec.ofNat 64 (8 * (j + 2)) by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]]
        exact word_sep (j + 2) hm (by omega) hl
      case h_len => exact length_word (j + 2) (by omega)
      kstep 1
      tactic =>
      rename_i v2 st2
      have hv2 : (v2 == BitVec.zero 64) = decide (wordAt B (j + 2) = s.regs.rcx.toBitVec) := by
        rw [← sub_beq_zero]; rfl
      by_cases e2 : wordAt B (j + 2) = s.regs.rcx.toBitVec
      · simp only [hv2, e2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        sym =>
        kstep 1
        case h_mem => tactic =>
          simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
            show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl, BitVec.add_zero]
          rw [hax, show p + BitVec.ofNat 64 (8 * j) + 24#64 = p + BitVec.ofNat 64 (8 * (j + 3)) by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]]
          exact word_sep (j + 3) hm (by omega) hl
        case h_len => exact length_word (j + 3) (by omega)
        kstep 1
        tactic =>
        rename_i v3 st3
        have hv3 : (v3 == BitVec.zero 64) = decide (wordAt B (j + 3) = s.regs.r8.toBitVec) := by
          rw [← sub_beq_zero]; rfl
        by_cases e3 : wordAt B (j + 3) = s.regs.r8.toBitVec
        · simp only [hv3, e3, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          sym =>
          kstep 1
          case h_mem => tactic =>
            simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
              show BitVec.ofInt 64 (Int64.toInt 32) = 32#64 from rfl, BitVec.add_zero]
            rw [hax, show p + BitVec.ofNat 64 (8 * j) + 32#64 = p + BitVec.ofNat 64 (8 * (j + 4)) by
                rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]]
            exact word_sep (j + 4) hm (by omega) hl
          case h_len => exact length_word (j + 4) (by omega)
          kstep 1
          tactic =>
          rename_i v4 st4
          have hv4 : (v4 == BitVec.zero 64) = decide (wordAt B (j + 4) = s.regs.r9.toBitVec) := by
            rw [← sub_beq_zero]; rfl
          by_cases e4 : wordAt B (j + 4) = s.regs.r9.toBitVec
          · simp only [hv4, e4, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            sym =>
            kstep 1
            case h_mem => tactic =>
              simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
                show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl, BitVec.add_zero]
              rw [hax, show p + BitVec.ofNat 64 (8 * j) + 40#64 = p + BitVec.ofNat 64 (8 * (j + 5)) by
                  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]]
              exact word_sep (j + 5) hm (by omega) hl
            case h_len => exact length_word (j + 5) (by omega)
            kstep 1
            tactic =>
            rename_i v5 st5
            have hv5 : (v5 == BitVec.zero 64) = decide (wordAt B (j + 5) = s.regs.r10.toBitVec) := by
              rw [← sub_beq_zero]; rfl
            by_cases e5 : wordAt B (j + 5) = s.regs.r10.toBitVec
            · simp only [hv5, e5, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              exact Eventually.done _ ⟨keep _, rfl, rfl, .inl ⟨rfl, by
                    have e0' := e0
                    simp only [Nat.add_zero] at e0'
                    simp only [itemAt, regsOf, e0', e1, e2, e3, e4, e5]⟩⟩
            · simp only [hv5, e5, decide_false, Bool.not_false, ↓reduceIte]
              exact Eventually.done _ ⟨keep _, rfl, rfl, .inr ⟨rfl, fun h => e5 (congrArg Item.f2 h)⟩⟩
          · simp only [hv4, e4, decide_false, Bool.not_false, ↓reduceIte]
            exact Eventually.done _ ⟨keep _, rfl, rfl, .inr ⟨rfl, fun h => e4 (congrArg Item.f1 h)⟩⟩
        · simp only [hv3, e3, decide_false, Bool.not_false, ↓reduceIte]
          exact Eventually.done _ ⟨keep _, rfl, rfl, .inr ⟨rfl, fun h => e3 (congrArg Item.flags h)⟩⟩
      · simp only [hv2, e2, decide_false, Bool.not_false, ↓reduceIte]
        exact Eventually.done _ ⟨keep _, rfl, rfl, .inr ⟨rfl, fun h => e2 (congrArg Item.T h)⟩⟩
    · simp only [hv1, e1, decide_false, Bool.not_false, ↓reduceIte]
      exact Eventually.done _ ⟨keep _, rfl, rfl, .inr ⟨rfl, fun h => e1 (congrArg Item.h h)⟩⟩
  · simp only [hv0, e0, decide_false, Bool.not_false, ↓reduceIte]
    exact Eventually.done _ ⟨keep _, rfl, rfl, .inr ⟨rfl, fun h => e0 (congrArg Item.val h)⟩⟩

private theorem next_step (s : MachineData) :
    Eventually (step1 (onAttestationProg n).toExecutable)
      (fun st => Keep s st.data ∧ st.data.regs.rax.toBitVec = s.regs.rax.toBitVec + 48#64 ∧
        st.data.regs.r11.toBitVec = s.regs.r11.toBitVec - 1#64 ∧
        st.pc = (if s.regs.r11.toBitVec - 1#64 = 0#64 then (onAttestationProg n).toExecutable.addrOf 33
          else (onAttestationProg n).toExecutable.addrOf 14))
      ⟨s, (onAttestationProg n).toExecutable.addrOf 29⟩ := by
  sym => kstep 3; tactic =>
  rename_i k' st1 a' st0
  have hk : k' = s.regs.rax.toBitVec + 48#64 := by
    simp only [k', Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact BitVec.add_comm _ _
  have ha : a' = s.regs.r11.toBitVec - 1#64 := by
    simp only [a', Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  by_cases h : s.regs.r11.toBitVec - 1#64 = 0#64
  · have hz : (!a' == BitVec.zero 64) = false := by rw [ha, h]; rfl
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact Eventually.done _ ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      hk, ha, by simp only [h, ↓reduceIte]⟩
  · have hz : (!a' == BitVec.zero 64) = true := by
      rw [ha]; simpa using h
    simp only [hz, ↓reduceIte]
    exact Eventually.done _ ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      hk, ha, by simp only [h, ↓reduceIte]⟩

private theorem prologue (hn : n < 2 ^ 64) (s : MachineData) (f2 : BitVec 64) (R : Mem 64 → Prop)
    (hstk : s.dmem =⋆ Eq ((Int.toBytes 8 f2.toInt).At (s.regs.rsp.toBitVec + 8#64)) ⋆ R) :
    Eventually (step1 (onAttestationProg n).toExecutable)
      (fun st => st.data.regs.rsp = s.regs.rsp ∧ SavedRegs s st.data ∧ st.data.df = s.df ∧
        st.data.dmem = s.dmem ∧ st.data.regs.rdi = s.regs.rdi ∧ st.data.regs.rsi = s.regs.rsi ∧
        st.data.regs.rdx = s.regs.rdx ∧ st.data.regs.rcx = s.regs.rcx ∧
        st.data.regs.r8.toBitVec = s.regs.r8.toBitVec &&& 3#64 ∧
        st.data.regs.r9.toBitVec = npair s.regs.r8.toBitVec s.regs.r9.toBitVec ∧
        st.data.regs.r10.toBitVec = npair s.regs.r8.toBitVec f2 ∧
        st.pc = (if s.regs.rsi.toBitVec.toNat < n then (onAttestationProg n).toExecutable.addrOf 10
          else (onAttestationProg n).toExecutable.addrOf 47))
      ⟨s, (onAttestationProg n).toExecutable.addrOf 0⟩ := by
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
        show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl, BitVec.add_zero]
    exact hstk
  case h_len => exact Int.toBytes_length 8 _
  kstep 8
  tactic =>
  rename_i v8 _ v6 _ v4 _ v2 v1 v st
  have h8 : v8 = s.regs.r8.toBitVec &&& 3#64 := by
    simp only [v8, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h2 : v2 = npair s.regs.r8.toBitVec s.regs.r9.toBitVec := by
    simp only [v2, v4, v6, v8, npair, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.xor_self, beq_iff_eq]
    rfl
  have h1 : v1 = npair s.regs.r8.toBitVec f2 := by
    simp only [v1, v4, v6, v8, npair, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.xor_self, beq_iff_eq, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
    rfl
  have hN : (Int64.ofNat n).toBitVec = BitVec.ofNat 64 n := Int64.toBitVec_ofNat' 
  have hc : (v.unsigned != s.regs.rsi.toBitVec.unsigned -
      (BitVec.ofNat 64 (BitVec.ofNat 64 (Int64.ofNat n).toBitVec.toNat).toNat).unsigned)
      = decide (s.regs.rsi.toBitVec.toNat < n) := by
    simp only [v, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, cf_sub, hN,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  by_cases h : s.regs.rsi.toBitVec.toNat < n
  · simp only [hc, h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact Eventually.done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, h8, h2, h1, (ite_eq_left h).symm⟩
  · simp only [hc, h, decide_false, Bool.not_false, ↓reduceIte]
    exact Eventually.done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, h8, h2, h1, (ite_eq_right h).symm⟩

private theorem ret_found (s : MachineData) (ra : Int64) (X : Mem 64 → Prop)
    (hmem : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ X) :
    Eventually (step1 (onAttestationProg n).toExecutable)
      (fun st => st.pc = ra ∧ st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8 ∧ st.data.df = s.df ∧
        SavedRegs s st.data ∧ st.data.dmem = s.dmem ∧ st.data.regs.rax.toBitVec = 1#64)
      ⟨s, (onAttestationProg n).toExecutable.addrOf 27⟩ := by
  sym => kstep 2; tactic =>
  refine Eventually.done _ ⟨?_, ?_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · simp (config := { zetaDelta := true })

private theorem ret_added (s : MachineData) (ra : Int64) (X : Mem 64 → Prop)
    (hmem : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ X) :
    Eventually (step1 (onAttestationProg n).toExecutable)
      (fun st => st.pc = ra ∧ st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8 ∧ st.data.df = s.df ∧
        SavedRegs s st.data ∧ st.data.dmem = s.dmem ∧ st.data.regs.rax.toBitVec = 1#64)
      ⟨s, (onAttestationProg n).toExecutable.addrOf 45⟩ := by
  sym => kstep 2; tactic =>
  refine Eventually.done _ ⟨?_, ?_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · simp (config := { zetaDelta := true })

private theorem ret_reject (s : MachineData) (ra : Int64) (X : Mem 64 → Prop)
    (hmem : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ X) :
    Eventually (step1 (onAttestationProg n).toExecutable)
      (fun st => st.pc = ra ∧ st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8 ∧ st.data.df = s.df ∧
        SavedRegs s st.data ∧ st.data.dmem = s.dmem ∧ st.data.regs.rax.toBitVec = 0#64)
      ⟨s, (onAttestationProg n).toExecutable.addrOf 47⟩ := by
  sym => kstep 2; tactic =>
  refine Eventually.done _ ⟨?_, ?_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · simp (config := { zetaDelta := true })

private theorem scan_entry (s : MachineData) (B : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (hB : 8 ≤ B.length) (hl : B.length ≤ 2 ^ 64) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 (onAttestationProg n).toExecutable)
      (fun st => Keep s st.data ∧ st.data.regs.r11.toBitVec = wordAt B 0 ∧
        st.data.regs.rax.toBitVec = p + 8#64 ∧
        st.pc = (if wordAt B 0 = 0#64 then (onAttestationProg n).toExecutable.addrOf 33
          else (onAttestationProg n).toExecutable.addrOf 14))
      ⟨s, (onAttestationProg n).toExecutable.addrOf 10⟩ := by
  have hw := word_sep 0 hm (by omega) hl
  rw [Nat.mul_zero, show p + BitVec.ofNat 64 0 = p from BitVec.add_zero p] at hw
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
        show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
    rw [hdi]
    exact hw
  case h_len => exact length_word 0 (by omega)
  kstep 3
  tactic =>
  rename_i v _
  have hv : v = wordAt B 0 := by
    simp only [v, wordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.and_self,
      Nat.mul_zero]
  have keep : ∀ (a b : UInt64) (st : StatusFlags),
      Keep s { s with regs := { s.regs with rax := a, r11 := b }, status := st } :=
    fun _ _ _ => ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hax : BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 s.regs.rdi.toNat).toInt +
      BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 8)) = p + 8#64 := by
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl, BitVec.add_zero]
    rw [hdi]
  by_cases h : wordAt B 0 = 0#64
  · have hz : (v == BitVec.zero 64) = true := by rw [hv, h]; rfl
    simp only [hz, ↓reduceIte]
    exact Eventually.done _ ⟨keep _ _ _, rfl, hax, (ite_eq_left h).symm⟩
  · have hz : (v == BitVec.zero 64) = false := by rw [hv]; simpa using h
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact Eventually.done _ ⟨keep _ _ _, rfl, hax, (ite_eq_right h).symm⟩

set_option maxHeartbeats 1600000 in
private theorem absent (s : MachineData) (B : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (j : Nat) (hdi : s.regs.rdi.toBitVec = p)
    (hax : s.regs.rax.toBitVec = p + BitVec.ofNat 64 (8 * j))
    (hm1 : Holds s.dmem B p R 1) (hroom : wordAt B 0 ≠ 16#64 → 8 * (j + 6) ≤ B.length) :
    Eventually (step1 (onAttestationProg n).toExecutable)
      (fun st => st.data.regs.rsp = s.regs.rsp ∧ SavedRegs s st.data ∧ st.data.df = s.df ∧
        if wordAt B 0 = 16#64 then
          st.pc = (onAttestationProg n).toExecutable.addrOf 47 ∧ st.data.dmem = s.dmem
        else
          st.pc = (onAttestationProg n).toExecutable.addrOf 45 ∧
          Holds st.data.dmem (setWord (putItem B j (regsOf s)) 0 (wordAt B 0 + 1#64)) p R (j + 6))
      ⟨s, (onAttestationProg n).toExecutable.addrOf 33⟩ := by
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
        show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
    rw [hdi]
    exact hm1.word0 (by omega)
  case h_len => exact hm1.len 0 (by omega)
  kstep 2
  tactic =>
  rename_i v st0
  have hv : (v == BitVec.zero 64) = decide (wordAt B 0 = 16#64) := by
    rw [← sub_beq_zero]
    simp only [v, wordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.mul_zero,
      show (Int64.ofNat capacity).toBitVec = 16#64 from rfl]
  by_cases e : wordAt B 0 = 16#64
  · simp only [hv, e, decide_true, ↓reduceIte]
    exact Eventually.done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  · simp only [hv, e, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hm : Holds s.dmem B p R (j + 6) := ⟨hm1.1, hroom e, hm1.2.2⟩
    clear hv
    clear_value st0 v
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
        Nat.shiftRight_zero, BitVec.ofNat_toNat,
        show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl,
        show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl, show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl,
        show BitVec.ofInt 64 (Int64.toInt 32) = 32#64 from rfl, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl,
        BitVec.add_zero]
      rw [hax]
      try simp only [offs p j]
      exact Holds.word (hm) j (by omega)
    case h_len => exact Holds.len (hm) j (by omega)
    tactic =>
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
        Nat.shiftRight_zero, BitVec.ofNat_toNat,
        show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl,
        show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl, show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl,
        show BitVec.ofInt 64 (Int64.toInt 32) = 32#64 from rfl, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl,
        BitVec.add_zero]
      rw [hax]
      try simp only [offs p j]
      exact Holds.word (Holds.store (hm) j s.regs.rsi.toBitVec (by omega)) (j + 1) (by omega)
    case h_len => exact Holds.len (Holds.store (hm) j s.regs.rsi.toBitVec (by omega)) (j + 1) (by omega)
    tactic =>
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
        Nat.shiftRight_zero, BitVec.ofNat_toNat,
        show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl,
        show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl, show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl,
        show BitVec.ofInt 64 (Int64.toInt 32) = 32#64 from rfl, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl,
        BitVec.add_zero]
      rw [hax]
      try simp only [offs p j]
      exact Holds.word (Holds.store (Holds.store (hm) j s.regs.rsi.toBitVec (by omega)) (j + 1) s.regs.rdx.toBitVec (by omega)) (j + 2) (by omega)
    case h_len => exact Holds.len (Holds.store (Holds.store (hm) j s.regs.rsi.toBitVec (by omega)) (j + 1) s.regs.rdx.toBitVec (by omega)) (j + 2) (by omega)
    tactic =>
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
        Nat.shiftRight_zero, BitVec.ofNat_toNat,
        show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl,
        show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl, show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl,
        show BitVec.ofInt 64 (Int64.toInt 32) = 32#64 from rfl, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl,
        BitVec.add_zero]
      rw [hax]
      try simp only [offs p j]
      exact Holds.word (Holds.store (Holds.store (Holds.store (hm) j s.regs.rsi.toBitVec (by omega)) (j + 1) s.regs.rdx.toBitVec (by omega)) (j + 2) s.regs.rcx.toBitVec (by omega)) (j + 3) (by omega)
    case h_len => exact Holds.len (Holds.store (Holds.store (Holds.store (hm) j s.regs.rsi.toBitVec (by omega)) (j + 1) s.regs.rdx.toBitVec (by omega)) (j + 2) s.regs.rcx.toBitVec (by omega)) (j + 3) (by omega)
    tactic =>
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
        Nat.shiftRight_zero, BitVec.ofNat_toNat,
        show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl,
        show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl, show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl,
        show BitVec.ofInt 64 (Int64.toInt 32) = 32#64 from rfl, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl,
        BitVec.add_zero]
      rw [hax]
      try simp only [offs p j]
      exact Holds.word (Holds.store (Holds.store (Holds.store (Holds.store (hm) j s.regs.rsi.toBitVec (by omega)) (j + 1) s.regs.rdx.toBitVec (by omega)) (j + 2) s.regs.rcx.toBitVec (by omega)) (j + 3) s.regs.r8.toBitVec (by omega)) (j + 4) (by omega)
    case h_len => exact Holds.len (Holds.store (Holds.store (Holds.store (Holds.store (hm) j s.regs.rsi.toBitVec (by omega)) (j + 1) s.regs.rdx.toBitVec (by omega)) (j + 2) s.regs.rcx.toBitVec (by omega)) (j + 3) s.regs.r8.toBitVec (by omega)) (j + 4) (by omega)
    tactic =>
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
        Nat.shiftRight_zero, BitVec.ofNat_toNat,
        show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl,
        show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl, show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl,
        show BitVec.ofInt 64 (Int64.toInt 32) = 32#64 from rfl, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl,
        BitVec.add_zero]
      rw [hax]
      try simp only [offs p j]
      exact Holds.word (Holds.store (Holds.store (Holds.store (Holds.store (Holds.store (hm) j s.regs.rsi.toBitVec (by omega)) (j + 1) s.regs.rdx.toBitVec (by omega)) (j + 2) s.regs.rcx.toBitVec (by omega)) (j + 3) s.regs.r8.toBitVec (by omega)) (j + 4) s.regs.r9.toBitVec (by omega)) (j + 5) (by omega)
    case h_len => exact Holds.len (Holds.store (Holds.store (Holds.store (Holds.store (Holds.store (hm) j s.regs.rsi.toBitVec (by omega)) (j + 1) s.regs.rdx.toBitVec (by omega)) (j + 2) s.regs.rcx.toBitVec (by omega)) (j + 3) s.regs.r8.toBitVec (by omega)) (j + 4) s.regs.r9.toBitVec (by omega)) (j + 5) (by omega)
    tactic =>
    sym =>
    kstep 2
    case h_mem => tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
        Nat.shiftRight_zero, BitVec.ofNat_toNat,
        show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl,
        show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl, show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl,
        show BitVec.ofInt 64 (Int64.toInt 32) = 32#64 from rfl, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl,
        BitVec.add_zero]
      rw [hax]
      try simp only [offs p j]
      rw [hdi]
      exact Holds.word0 (Holds.store (Holds.store (Holds.store (Holds.store (Holds.store (Holds.store (hm) j s.regs.rsi.toBitVec (by omega)) (j + 1) s.regs.rdx.toBitVec (by omega)) (j + 2) s.regs.rcx.toBitVec (by omega)) (j + 3) s.regs.r8.toBitVec (by omega)) (j + 4) s.regs.r9.toBitVec (by omega)) (j + 5) s.regs.r10.toBitVec (by omega)) (by omega)
    case h_len => exact Holds.len (Holds.store (Holds.store (Holds.store (Holds.store (Holds.store (Holds.store (hm) j s.regs.rsi.toBitVec (by omega)) (j + 1) s.regs.rdx.toBitVec (by omega)) (j + 2) s.regs.rcx.toBitVec (by omega)) (j + 3) s.regs.r8.toBitVec (by omega)) (j + 4) s.regs.r9.toBitVec (by omega)) (j + 5) s.regs.r10.toBitVec (by omega)) 0 (by omega)
    kstep 0
    tactic =>
    rename_i c1 st1
    have hc1 : c1 = wordAt B 0 + 1#64 := by
      simp only [c1, wordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.mul_zero]
      rfl
    refine Eventually.done _ ?_
    refine ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
    refine ⟨rfl, ?_⟩
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      Nat.shiftRight_zero, BitVec.ofNat_toNat,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl, show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 32) = 32#64 from rfl, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl,
      BitVec.add_zero]
    rw [hax]
    try simp only [offs p j]
    rw [hdi]
    rw [hc1]
    exact Holds.store0 (Holds.store (Holds.store (Holds.store (Holds.store (Holds.store (Holds.store (hm) j s.regs.rsi.toBitVec (by omega)) (j + 1) s.regs.rdx.toBitVec (by omega)) (j + 2) s.regs.rcx.toBitVec (by omega)) (j + 3) s.regs.r8.toBitVec (by omega)) (j + 4) s.regs.r9.toBitVec (by omega)) (j + 5) s.regs.r10.toBitVec (by omega)) (wordAt B 0 + 1#64) (by omega)

/-- The scan: from the first item, with at least one item to look at, to either the instruction
after an equal item was found, or the label `.Labsent` with `rax` past the last item. -/
private theorem scan_loop (s : MachineData) (B : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop) (c : Nat)
    (hc : (wordAt B 0).toNat = c) (hc1 : 1 ≤ c) (hB : 8 * (1 + 6 * c) ≤ B.length)
    (hl : B.length ≤ 2 ^ 64) (hr11 : s.regs.r11.toBitVec = wordAt B 0)
    (hax : s.regs.rax.toBitVec = p + 8#64) (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 (onAttestationProg n).toExecutable)
      (fun st => Keep s st.data ∧
        ((st.pc = (onAttestationProg n).toExecutable.addrOf 27 ∧
            ∃ i, i < c ∧ itemAt B (1 + 6 * i) = regsOf s) ∨
         (st.pc = (onAttestationProg n).toExecutable.addrOf 33 ∧
            st.data.regs.rax.toBitVec = p + BitVec.ofNat 64 (8 * (1 + 6 * c)) ∧
            ∀ i, i < c → itemAt B (1 + 6 * i) ≠ regsOf s)))
      ⟨s, (onAttestationProg n).toExecutable.addrOf 14⟩ := by
  refine tailrec_loop
    (onLoop := fun (k : Nat) st => st.pc = (onAttestationProg n).toExecutable.addrOf 14 ∧
      Keep s st.data ∧ st.data.regs.r11.toBitVec.toNat = k ∧ 1 ≤ k ∧ k ≤ c ∧
      st.data.regs.rax.toBitVec = p + BitVec.ofNat 64 (8 * (1 + 6 * (c - k))) ∧
      ∀ i, i < c - k → itemAt B (1 + 6 * i) ≠ regsOf s)
    (onExit := fun _ st => Keep s st.data ∧
        ((st.pc = (onAttestationProg n).toExecutable.addrOf 27 ∧
            ∃ i, i < c ∧ itemAt B (1 + 6 * i) = regsOf s) ∨
         (st.pc = (onAttestationProg n).toExecutable.addrOf 33 ∧
            st.data.regs.rax.toBitVec = p + BitVec.ofNat 64 (8 * (1 + 6 * c)) ∧
            ∀ i, i < c → itemAt B (1 + 6 * i) ≠ regsOf s)))
    (· < ·) Nat.lt_wfRel.wf c ?_ ?_ (fun _ h => h)
  · exact ⟨rfl, Keep.refl s, by rw [hr11, hc], hc1, Nat.le_refl c,
      by rw [hax, Nat.sub_self], fun i hi => absurd hi (by omega)⟩
  · rintro k ⟨st, pc⟩ ⟨hpc, hk, h11, hk1, hkc, hax', hsc⟩
    dsimp only at hpc hk h11 hax'
    subst hpc
    have hm' : st.dmem =⋆ Eq (B.At p) ⋆ R := by rw [hk.2.2.2.1]; exact hm
    refine eventually_trans _ _ _ _
      (scan_body n st B p R (1 + 6 * (c - k)) (by omega) hl hax' hm') ?_
    rintro ⟨st1, pc1⟩ ⟨hk1', hax1, h111, (⟨hpc1, heq⟩ | ⟨hpc1, hne⟩)⟩
    · exact Eventually.done _ (.break ⟨hk.trans hk1',
        .inl ⟨hpc1, c - k, by omega, by rw [heq, hk.args]⟩⟩)
    · dsimp only at hpc1 hax1 h111
      subst hpc1
      refine eventually_weaken _ _ _ _ ?_ (next_step n st1)
      rintro ⟨st2, pc2⟩ ⟨hk2, hax2, h112, hpc2⟩
      dsimp only at hax2 h112 hpc2
      have hkk := (hk.trans hk1').trans hk2
      have hsc' : ∀ i, i < c - k + 1 → itemAt B (1 + 6 * i) ≠ regsOf s := by
        intro i hi
        by_cases h : i < c - k
        · exact hsc i h
        · have : i = c - k := by omega
          subst this
          rw [← hk.args]; exact hne
      have hax3 : st2.regs.rax.toBitVec = p + BitVec.ofNat 64 (8 * (1 + 6 * (c - k + 1))) := by
        rw [hax2, hax1, hax', BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
      have h113 : st2.regs.r11.toBitVec.toNat = k - 1 := by
        rw [h112, h111, BitVec.toNat_sub, h11]
        have := st.regs.r11.toBitVec.isLt
        simp only [show (1#64).toNat = 1 from rfl]
        omega
      by_cases hz : k = 1
      · have h0 : st1.regs.r11.toBitVec - 1#64 = 0#64 := by
          apply BitVec.eq_of_toNat_eq
          rw [← h112, h113, hz]; rfl
        rw [ite_eq_left h0] at hpc2
        refine .break ⟨hkk, .inr ⟨hpc2, ?_, ?_⟩⟩
        · rw [hax3]; congr 3; omega
        · intro i hi; exact hsc' i (by omega)
      · have h0 : ¬ st1.regs.r11.toBitVec - 1#64 = 0#64 := by
          intro h
          have := congrArg BitVec.toNat h
          rw [← h112, h113] at this
          simp at this; omega
        rw [ite_eq_right h0] at hpc2
        refine .loop (k - 1) ⟨hpc2, hkk, h113, by omega, by omega, ?_, ?_⟩ (by omega) (fun _ h => h)
        · rw [hax3]; congr 3; omega
        · intro i hi; exact hsc' i (by omega)

private theorem saved_trans {a b c : MachineData} (h1 : SavedRegs a b) (h2 : SavedRegs b c) : SavedRegs a c := by
  obtain ⟨a2, a3, a4, a5, a6, a7⟩ := h1
  obtain ⟨b2, b3, b4, b5, b6, b7⟩ := h2
  exact ⟨b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7⟩

/-- From a state `s` about to run one of the three return sequences, back to the caller. -/
private theorem wrap (t s : MachineData) (ra a : Int64) (X : Mem 64 → Prop) (v : BitVec 64)
    (hsp : s.regs.rsp = t.regs.rsp) (hsv : SavedRegs t s) (hdf : s.df = t.df)
    (hX : s.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ X)
    (hret : (s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ X) →
      Eventually (step1 (onAttestationProg n).toExecutable)
        (fun st => st.pc = ra ∧ st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8 ∧ st.data.df = s.df ∧
          SavedRegs s st.data ∧ st.data.dmem = s.dmem ∧ st.data.regs.rax.toBitVec = v) ⟨s, a⟩) :
    Eventually (step1 (onAttestationProg n).toExecutable)
      (fun st => st.pc = ra ∧ st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8 ∧ st.data.df = t.df ∧
        SavedRegs t st.data ∧ (st.data.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ X) ∧
        st.data.regs.rax.toBitVec = v) ⟨s, a⟩ := by
  refine eventually_weaken _ _ _ _ ?_ (hret (by rw [hsp]; exact hX))
  rintro st ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨h1, by rw [h2, hsp], h3.trans hdf, saved_trans hsv h4, by rw [h5]; exact hX, h6⟩

private theorem view (A S G R : Mem 64 → Prop) : A ⋆ (S ⋆ (G ⋆ R)) = G ⋆ (A ⋆ (S ⋆ R)) := by
  rw [sep_comm_l S G R, sep_comm_l A G]

/-- What a call does to the block `B` holding `c` items, for the stored form `w` of the argument:
the value returned in `rax` and the block `B'` afterwards. -/
@[expose] public def Outcome (B : List UInt8) (c : Nat) (w : Item) (rax : BitVec 64) (B' : List UInt8) : Prop :=
  (n ≤ w.val.toNat ∧ rax = 0#64 ∧ B' = B) ∨
  (w.val.toNat < n ∧ (∃ i, i < c ∧ itemAt B (1 + 6 * i) = w) ∧ rax = 1#64 ∧ B' = B) ∨
  (w.val.toNat < n ∧ (∀ i, i < c → itemAt B (1 + 6 * i) ≠ w) ∧ c = capacity ∧ rax = 0#64 ∧ B' = B) ∨
  (w.val.toNat < n ∧ (∀ i, i < c → itemAt B (1 + 6 * i) ≠ w) ∧ c ≠ capacity ∧ rax = 1#64 ∧
    B' = setWord (putItem B (1 + 6 * c) w) 0 (wordAt B 0 + 1#64))

/-- The execution of the whole procedure, in terms of the words of the block. -/
public theorem onAttestation_exec (hn : n < 2 ^ 64) (t : MachineData) (ra : Int64) (B : List UInt8) (p f2 : BitVec 64)
    (R : Mem 64 → Prop) (c : Nat) (hc : (wordAt B 0).toNat = c) (hcap : c ≤ capacity)
    (hB : B.length = 8 * (1 + 6 * capacity)) (hdi : t.regs.rdi.toBitVec = p)
    (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
      (Eq ((Int.toBytes 8 f2.toInt).At (t.regs.rsp.toBitVec + 8#64)) ⋆ (Eq (B.At p) ⋆ R))) :
    Eventually (step1 (onAttestationProg n).toExecutable)
      (fun st => st.pc = ra ∧ st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8 ∧ st.data.df = t.df ∧
        SavedRegs t st.data ∧ ∃ B',
          (st.data.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
            (Eq ((Int.toBytes 8 f2.toInt).At (t.regs.rsp.toBitVec + 8#64)) ⋆ (Eq (B'.At p) ⋆ R))) ∧
          Outcome n B c (Item.norm ⟨t.regs.rsi.toBitVec, t.regs.rdx.toBitVec, t.regs.rcx.toBitVec,
            t.regs.r8.toBitVec, t.regs.r9.toBitVec, f2⟩) st.data.regs.rax.toBitVec B')
      ⟨t, (onAttestationProg n).toExecutable.addrOf 0⟩ := by
  have hcapv : capacity = 16 := rfl
  have hl : B.length ≤ 2 ^ 64 := by rw [hB, hcapv]; omega
  have hstk := hmem
  rw [sep_comm_l] at hstk
  refine eventually_trans _ _ _ _ (prologue n hn t f2 _ hstk) ?_
  rintro ⟨s1, pc1⟩ ⟨hsp1, hsv1, hdf1, hmem1, hdi1, hsi1, hdx1, hcx1, h81, h91, h101, hpc1⟩
  dsimp only at hsp1 hsv1 hdf1 hmem1 hdi1 hsi1 hdx1 hcx1 h81 h91 h101 hpc1
  subst hpc1
  have hw : regsOf s1 = Item.norm ⟨t.regs.rsi.toBitVec, t.regs.rdx.toBitVec, t.regs.rcx.toBitVec,
      t.regs.r8.toBitVec, t.regs.r9.toBitVec, f2⟩ := by
    simp only [regsOf, Item.norm, hsi1, hdx1, hcx1, h81, h91, h101]
  generalize Item.norm ⟨t.regs.rsi.toBitVec, t.regs.rdx.toBitVec, t.regs.rcx.toBitVec,
      t.regs.r8.toBitVec, t.regs.r9.toBitVec, f2⟩ = w at hw
  have hval : w.val = t.regs.rsi.toBitVec := by rw [← hw]; simp only [regsOf, hsi1]
  have hmemS : ∀ (s : MachineData), s.dmem = t.dmem → ∀ B' : List UInt8, B' = B →
      (s.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
        (Eq ((Int.toBytes 8 f2.toInt).At (t.regs.rsp.toBitVec + 8#64)) ⋆ (Eq (B'.At p) ⋆ R))) := by
    intro s h B' hB'; rw [h, hB']; exact hmem
  by_cases hv : t.regs.rsi.toBitVec.toNat < n
  · rw [ite_eq_left hv]
    have hreg : s1.dmem =⋆ Eq (B.At p) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆
        (Eq ((Int.toBytes 8 f2.toInt).At (t.regs.rsp.toBitVec + 8#64)) ⋆ R)) := by
      rw [hmem1, ← view]; exact hmem
    have hdi1' : s1.regs.rdi.toBitVec = p := by rw [hdi1]; exact hdi
    -- the part from `.Labsent` on
    have fromAbsent : ∀ s3 : MachineData, Keep s1 s3 →
        s3.regs.rax.toBitVec = p + BitVec.ofNat 64 (8 * (1 + 6 * c)) →
        (∀ i, i < c → itemAt B (1 + 6 * i) ≠ w) →
        Eventually (step1 (onAttestationProg n).toExecutable)
          (fun st => st.pc = ra ∧ st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8 ∧ st.data.df = t.df ∧
            SavedRegs t st.data ∧ ∃ B',
              (st.data.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
                (Eq ((Int.toBytes 8 f2.toInt).At (t.regs.rsp.toBitVec + 8#64)) ⋆ (Eq (B'.At p) ⋆ R))) ∧
              Outcome n B c w st.data.regs.rax.toBitVec B')
          ⟨s3, (onAttestationProg n).toExecutable.addrOf 33⟩ := by
      intro s3 hk3 hax3 hno
      have hk3' := hk3
      obtain ⟨k1, k2, k3, k4, k5, -⟩ := hk3'
      have hfull : wordAt B 0 = 16#64 ↔ c = capacity := by
        constructor
        · intro h; rw [← hc, h]; rfl
        · intro h; apply BitVec.eq_of_toNat_eq; rw [hc, h]; rfl
      refine eventually_trans _ _ _ _ (absent n s3 B p _ (1 + 6 * c) (by rw [k5]; exact hdi1') hax3
        ⟨by rw [k4]; exact hreg, by rw [hB, hcapv]; omega, hl⟩
        (fun h => by
          have : c ≠ capacity := fun h' => h (hfull.2 h')
          rw [hB]; rw [hcapv] at this hcap ⊢; omega)) ?_
      rintro ⟨s4, pc4⟩ ⟨hsp4, hsv4, hdf4, hif⟩
      dsimp only at hsp4 hsv4 hdf4 hif
      by_cases hf : wordAt B 0 = 16#64
      · rw [ite_eq_left hf] at hif
        obtain ⟨hpc4, hmem4⟩ := hif
        subst hpc4
        refine eventually_weaken _ _ _ _ ?_ (wrap n t s4 ra _ _ 0#64 (hsp4.trans (k1.trans hsp1))
          (saved_trans hsv1 (saved_trans k2 hsv4)) (hdf4.trans (k3.trans hdf1))
          (hmemS s4 (hmem4.trans (k4.trans hmem1)) B rfl) (ret_reject n s4 ra _))
        rintro st ⟨h1, h2, h3, h4, h5, h6⟩
        exact ⟨h1, h2, h3, h4, B, h5, .inr (.inr (.inl ⟨by rw [hval]; exact hv, hno, hfull.1 hf, h6, rfl⟩))⟩
      · rw [ite_eq_right hf] at hif
        obtain ⟨hpc4, hmem4⟩ := hif
        subst hpc4
        rw [hk3.args, hw] at hmem4
        have hmem4' := hmem4.1
        rw [← view] at hmem4'
        refine eventually_weaken _ _ _ _ ?_ (wrap n t s4 ra _ _ 1#64 (hsp4.trans (k1.trans hsp1))
          (saved_trans hsv1 (saved_trans k2 hsv4)) (hdf4.trans (k3.trans hdf1))
          hmem4' (ret_added n s4 ra _))
        rintro st ⟨h1, h2, h3, h4, h5, h6⟩
        exact ⟨h1, h2, h3, h4, _, h5, .inr (.inr (.inr ⟨by rw [hval]; exact hv, hno,
          fun h => hf (hfull.2 h), h6, rfl⟩))⟩
    refine eventually_trans _ _ _ _ (scan_entry n s1 B p _ (by rw [hB]; omega) hl hdi1' hreg) ?_
    rintro ⟨s2, pc2⟩ ⟨hk2, h112, hax2, hpc2⟩
    dsimp only at hk2 h112 hax2 hpc2
    subst hpc2
    by_cases h0 : wordAt B 0 = 0#64
    · rw [ite_eq_left h0]
      have hc0 : c = 0 := by rw [← hc, h0]; rfl
      subst hc0
      exact fromAbsent s2 hk2 hax2 (fun i hi => absurd hi (by omega))
    · rw [ite_eq_right h0]
      have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h | h
        · exact absurd (BitVec.eq_of_toNat_eq (by rw [hc, h]; rfl)) h0
        · exact h
      refine eventually_trans _ _ _ _ (scan_loop n s2 B p _ c hc hc1 (by rw [hB, hcapv]; omega) hl h112 hax2
        (by rw [hk2.2.2.2.1]; exact hreg)) ?_
      rintro ⟨s3, pc3⟩ ⟨hk3, (⟨hpc3, hex⟩ | ⟨hpc3, hax3, hno⟩)⟩
      · dsimp only at hk3 hpc3
        subst hpc3
        have hk13 := hk2.trans hk3
        obtain ⟨k1, k2, k3, k4, -⟩ := hk13
        rw [hk2.args, hw] at hex
        refine eventually_weaken _ _ _ _ ?_ (wrap n t s3 ra _ _ 1#64 (k1.trans hsp1)
          (saved_trans hsv1 k2) (k3.trans hdf1) (hmemS s3 (k4.trans hmem1) B rfl) (ret_found n s3 ra _))
        rintro st ⟨h1, h2, h3, h4, h5, h6⟩
        exact ⟨h1, h2, h3, h4, B, h5, .inr (.inl ⟨by rw [hval]; exact hv, hex, h6, rfl⟩)⟩
      · dsimp only at hk3 hpc3 hax3
        subst hpc3
        rw [hk2.args, hw] at hno
        exact fromAbsent s3 (hk2.trans hk3) hax3 hno
  · rw [ite_eq_right hv]
    refine eventually_weaken _ _ _ _ ?_ (wrap n t s1 ra _ _ 0#64 hsp1 hsv1 hdf1 (hmemS s1 hmem1 B rfl)
      (ret_reject n s1 ra _))
    rintro st ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, h3, h4, B, h5, .inl ⟨by rw [hval]; omega, h6, rfl⟩⟩

end
end GoldilocksAsm
