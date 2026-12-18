module

public import GoldilocksAsm.Common.Ac.Program
import GoldilocksAsm.Common.Machine.Append
import GoldilocksAsm.Common.Machine.StatusFlags
public import GoldilocksAsm.Common.Machine.Qwords
import Kraken.Tactics
import Kraken.X64.Sep
public import Kraken.X64.ProcSpec
public import Kraken.X64.SysV

/-! # The execution of the checks on the time and the slot

The procedures of the calls of the AC that take a time run the same checks on the time `t` and its
slot `s` (`slotCheck`, `Common/Ac/Program.lean`). This file runs them once, in kraken's x86-64
semantics (`step1`), as the start of a program whose other instructions are left open: `SlotPasses`
says what the checks ask, `slotCheck_exec` that an execution goes on after them exactly when `t` and
`s` pass and goes to the label of the rejection otherwise, and `slotCheck_exec_at` the same with
other instructions of the procedure before the checks. Nothing in this file defines how an
instruction executes.

The proof follows the program, one lemma for each of the comparisons. The product `mulx` takes is
read by `mulx_low` and `mulx_high`. -/

namespace GoldilocksAsm

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

-- `kstep` unfolds kraken's interpreter by definitional reduction, which nests deeply.
set_option maxRecDepth 100000
-- The same list of rewriting rules is used for every memory access, whichever of them apply.
set_option linter.unusedSimpArgs false

/-- What the checks ask of the time `t` and the slot `s`, for the parameters `Δ` and `k` of the AC
and the current slot `m`: `t` is a time of the slot `s`, `s` is not before `m`, and `4Δ·(s + k + 2)`
is below the upper bound on times. The time `t` is then below that bound too
(`SlotPasses.time_lt`). -/
@[expose] public def SlotPasses (Δ k m t s : Nat) : Prop :=
  4 * (Δ * s) ≤ t ∧ t < 4 * (Δ * (s + 1)) ∧ m ≤ s ∧ 4 * (Δ * (s + k + 2)) < timeLimit

public theorem SlotPasses.time_lt {Δ k m t s : Nat} (h : SlotPasses Δ k m t s) : t < timeLimit := by
  obtain ⟨-, h2, -, h4⟩ := h
  have : Δ * (s + 1) ≤ Δ * (s + k + 2) := Nat.mul_le_mul_left Δ (by omega)
  omega

/-- `SlotPasses` as the abstract specification writes it, with `Δ` an integer. -/
public theorem slotPasses_iff {Δ : Int} {D : Nat} (hD : Δ = (D : Int)) (k m t s : Nat) :
    SlotPasses D k m t s ↔
      4 * Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * Δ * ((s : Int) + 1) ∧ m ≤ s ∧
        t < timeLimit ∧ 4 * Δ * ((s : Int) + (k : Int) + 2) < (timeLimit : Int) := by
  have c : ∀ x : Nat, 4 * Δ * (x : Int) = ((4 * (D * x) : Nat) : Int) := fun x => by
    rw [hD, Int.mul_assoc, Int.natCast_mul, Int.natCast_mul]; rfl
  have c1 := c s
  have c2 := c (s + 1)
  have c3 := c (s + k + 2)
  simp only [Int.natCast_add, Int.cast_ofNat_Int] at c2 c3
  rw [c1, c2, c3, Int.ofNat_le, Int.ofNat_lt, Int.ofNat_lt]
  constructor
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.1, h.time_lt, h.2.2.2⟩
  · rintro ⟨h1, h2, h3, -, h5⟩
    exact ⟨h1, h2, h3, h5⟩

/-- The first arguments of a call of the AC that takes a time, as the System V AMD64 convention
passes them: the pointer `p` to the concrete state, the time `t` and its slot `s`. -/
@[expose] public def TimeArgs (p t s : BitVec 64) (d : MachineData) : Prop :=
  d.regs.rdi.toBitVec = p ∧ d.regs.rsi.toBitVec = t ∧ d.regs.rdx.toBitVec = s

/-- What the checks leave as it was, from the state `s` to the state `st`: everything but `rax`,
`rcx`, `rdx`, `r8` and the x86-64 flags. -/
@[expose] public def SlotKept (s st : MachineData) : Prop :=
  st.regs.rsp = s.regs.rsp ∧ SavedRegs s st ∧ st.df = s.df ∧ st.dmem = s.dmem ∧
  st.regs.rdi = s.regs.rdi ∧ st.regs.rsi = s.regs.rsi ∧ st.regs.r9 = s.regs.r9 ∧
  st.regs.r10 = s.regs.r10 ∧ st.regs.r11 = s.regs.r11

private theorem SlotKept.trans {a b c : MachineData} (h1 : SlotKept a b) (h2 : SlotKept b c) :
    SlotKept a c := by
  obtain ⟨a1, ⟨a2, a3, a4, a5, a6, a7⟩, a8, a9, a10, a11, a12, a13, a14⟩ := h1
  obtain ⟨b1, ⟨b2, b3, b4, b5, b6, b7⟩, b8, b9, b10, b11, b12, b13, b14⟩ := h2
  exact ⟨b1.trans a1, ⟨b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5,
    b6.trans a6, b7.trans a7⟩, b8.trans a8, b9.trans a9, b10.trans a10, b11.trans a11,
    b12.trans a12, b13.trans a13, b14.trans a14⟩

private theorem kept (s : MachineData) (a c d e : UInt64) (f : StatusFlags) :
    SlotKept s
      { s with regs := { s.regs with rax := a, rcx := c, rdx := d, r8 := e }, status := f } :=
  ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The product in 128 bits -/

/-- The lower half of the product `mulx` takes. -/
private theorem mulx_low (a b : BitVec 64) :
    (BitVec.ofInt 64 (a.unsigned * b.unsigned)).toNat = a.toNat * b.toNat % 2 ^ 64 := by
  simp only [BitVec.unsigned]
  rw [← Int.natCast_mul, BitVec.ofInt_natCast, BitVec.toNat_ofNat]

/-- The upper half of the product `mulx` takes is zero exactly when the product fits in a
quadword. -/
private theorem mulx_high (a b : BitVec 64) :
    BitVec.ofInt 64 ((a.unsigned * b.unsigned) >>> 64) = 0#64 ↔ a.toNat * b.toNat < 2 ^ 64 := by
  have hlt : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' a.isLt b.isLt
  have e : (a.unsigned * b.unsigned) >>> 64 = ((a.toNat * b.toNat / 2 ^ 64 : Nat) : Int) := by
    simp only [BitVec.unsigned]
    rw [← Int.natCast_mul, Int.shiftRight_eq_div_pow]
    rfl
  rw [e, BitVec.ofInt_natCast, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
  have hz : (0#64).toNat = 0 := rfl
  rw [hz]
  omega

section
variable (Δ k : Nat) (reject : String) (rest : Program)
  [WellFormedLayout (slotCheck Δ k reject ++ rest : Program)]

local notation "exe" => Kraken.Program.toExecutable (slotCheck Δ k reject ++ rest : Program)
local notation "rejectAt" => @Labels.label! (Kraken.Executable.labels exe) reject

/-- The slot is compared with `2 ^ 62`. -/
private theorem slot_bound (s : MachineData) :
    Eventually (step1 exe)
      (fun st => SlotKept s st.data ∧ st.data.regs.r8 = s.regs.rdx ∧
        ((st.pc = rejectAt ∧ 2 ^ 62 ≤ s.regs.rdx.toBitVec.toNat) ∨
         (st.pc = (exe).addrOf 4 ∧ s.regs.rdx.toBitVec.toNat < 2 ^ 62)))
      ⟨s, (exe).addrOf 0⟩ := by
  sym =>
  kstep 4
  tactic =>
  rename_i v st
  have hc : (v.unsigned != s.regs.rdx.toBitVec.unsigned - (4611686018427387904#64).unsigned) =
      decide (s.regs.rdx.toBitVec.toNat < 2 ^ 62) := by
    simp only [v, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact cf_sub _ _
  by_cases h : s.regs.rdx.toBitVec.toNat < 2 ^ 62
  · simp only [hc, decide_eq_true h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact Eventually.done _ ⟨kept _ _ _ _ _ _, rfl, .inr ⟨rfl, h⟩⟩
  · simp only [hc, decide_eq_false h, Bool.not_false, ↓reduceIte]
    exact Eventually.done _ ⟨kept _ _ _ _ _ _, rfl, .inl ⟨rfl, Nat.le_of_not_lt h⟩⟩

/-- The product `Δ·(s + k + 2)`, for the slot `s` in `r8`: it must fit in a quadword. -/
private theorem slot_product (hΔ : Δ < 2 ^ 64) (hk : k ≤ lockWindowLimit) (s : MachineData)
    (hs : s.regs.r8.toBitVec.toNat < 2 ^ 62) :
    Eventually (step1 exe)
      (fun st => SlotKept s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧
        ((st.pc = rejectAt ∧ 2 ^ 64 ≤ Δ * (s.regs.r8.toBitVec.toNat + k + 2)) ∨
         (st.pc = (exe).addrOf 9 ∧
          st.data.regs.rax.toBitVec.toNat = Δ * (s.regs.r8.toBitVec.toNat + k + 2))))
      ⟨s, (exe).addrOf 4⟩ := by
  have hk8 : lockWindowLimit = 8 := rfl
  have hN : (Int64.ofNat Δ).toBitVec = BitVec.ofNat 64 Δ := Int64.toBitVec_ofNat'
  have hK : BitVec.ofInt 64 (Int64.ofNat (k + 2)).toInt = BitVec.ofNat 64 (k + 2) := by
    rw [← Int64.toBitVec_ofNat', ← Int64.toInt_toBitVec, BitVec.ofInt_toInt]
  have hx : (s.regs.r8.toBitVec + BitVec.ofNat 64 (k + 2)).toNat =
      s.regs.r8.toBitVec.toNat + k + 2 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hd : (BitVec.ofNat 64 Δ).toNat = Δ := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hΔ
  sym =>
  kstep 5
  tactic =>
  rename_i b v s1 s2 c d
  have hb : b = s.regs.r8.toBitVec + BitVec.ofNat 64 (k + 2) := by
    simp only [b, BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
      BitVec.ofInt_ofNat, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.add_zero, hK]
  have hv : v = (BitVec.ofNat 64 Δ).unsigned *
      (s.regs.r8.toBitVec + BitVec.ofNat 64 (k + 2)).unsigned := by
    simp only [v, hb, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, hN]
  have hc : c = BitVec.ofInt 64 (v >>> 64) := by
    simp only [c, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.and_self]
  have hhi := mulx_high (BitVec.ofNat 64 Δ) (s.regs.r8.toBitVec + BitVec.ofNat 64 (k + 2))
  have hlo := mulx_low (BitVec.ofNat 64 Δ) (s.regs.r8.toBitVec + BitVec.ofNat 64 (k + 2))
  rw [← hv, ← hc, hx, hd] at hhi
  rw [← hv, hx, hd] at hlo
  by_cases h : Δ * (s.regs.r8.toBitVec.toNat + k + 2) < 2 ^ 64
  · have hz : (!c == BitVec.zero 64) = false := by rw [hhi.2 h]; rfl
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact Eventually.done _ ⟨kept _ _ _ _ _ _, rfl, .inr ⟨rfl, hlo.trans (Nat.mod_eq_of_lt h)⟩⟩
  · have hz : (!c == BitVec.zero 64) = true := by
      have : c ≠ 0#64 := fun e => h (hhi.1 e)
      simpa using this
    simp only [hz, ↓reduceIte]
    exact Eventually.done _ ⟨kept _ _ _ _ _ _, rfl, .inl ⟨rfl, Nat.le_of_not_lt h⟩⟩

/-- The product in `rax` is compared with `2 ^ 60`. -/
private theorem slot_limit (s : MachineData) :
    Eventually (step1 exe)
      (fun st => SlotKept s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧
        ((st.pc = rejectAt ∧ 2 ^ 60 ≤ s.regs.rax.toBitVec.toNat) ∨
         (st.pc = (exe).addrOf 12 ∧ s.regs.rax.toBitVec.toNat < 2 ^ 60)))
      ⟨s, (exe).addrOf 9⟩ := by
  sym =>
  kstep 3
  tactic =>
  rename_i v st
  have hc : (v.unsigned != s.regs.rax.toBitVec.unsigned - (1152921504606846976#64).unsigned) =
      decide (s.regs.rax.toBitVec.toNat < 2 ^ 60) := by
    simp only [v, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact cf_sub _ _
  by_cases h : s.regs.rax.toBitVec.toNat < 2 ^ 60
  · simp only [hc, decide_eq_true h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact Eventually.done _ ⟨kept _ _ _ _ _ _, rfl, .inr ⟨rfl, h⟩⟩
  · simp only [hc, decide_eq_false h, Bool.not_false, ↓reduceIte]
    exact Eventually.done _ ⟨kept _ _ _ _ _ _, rfl, .inl ⟨rfl, Nat.le_of_not_lt h⟩⟩

/-- The time in `rsi` is compared with `4Δ·s`, for the slot `s` in `r8`. -/
private theorem slot_start (hΔ : Δ < 2 ^ 64) (s : MachineData)
    (hs : Δ * s.regs.r8.toBitVec.toNat < 2 ^ 60) :
    Eventually (step1 exe)
      (fun st => SlotKept s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.rdx = s.regs.r8 ∧
        st.data.regs.rax.toBitVec.toNat = 4 * (Δ * s.regs.r8.toBitVec.toNat) ∧
        ((st.pc = rejectAt ∧ s.regs.rsi.toBitVec.toNat < 4 * (Δ * s.regs.r8.toBitVec.toNat)) ∨
         (st.pc = (exe).addrOf 19 ∧
          4 * (Δ * s.regs.r8.toBitVec.toNat) ≤ s.regs.rsi.toBitVec.toNat)))
      ⟨s, (exe).addrOf 12⟩ := by
  have hN : (Int64.ofNat Δ).toBitVec = BitVec.ofNat 64 Δ := Int64.toBitVec_ofNat'
  have hd : (BitVec.ofNat 64 Δ).toNat = Δ := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hΔ
  sym =>
  kstep 7
  tactic =>
  rename_i b v s1 s2 a1 f1 a2 f2 w f3
  have hv : v = (BitVec.ofNat 64 Δ).unsigned * s.regs.r8.toBitVec.unsigned := by
    simp only [v, b, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, hN]
  have hlo := mulx_low (BitVec.ofNat 64 Δ) s.regs.r8.toBitVec
  rw [← hv, hd, Nat.mod_eq_of_lt (by omega)] at hlo
  have h1 : a1 = BitVec.ofInt 64 v + BitVec.ofInt 64 v := by
    simp only [a1, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h2 : a2 = a1 + a1 := by
    simp only [a2, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h3 : a2.toNat = 4 * (Δ * s.regs.r8.toBitVec.toNat) := by
    rw [h2, h1, BitVec.toNat_add, BitVec.toNat_add, hlo]; omega
  have hc : (w.unsigned != s.regs.rsi.toBitVec.unsigned -
      (BitVec.ofNat 64 (BitVec.ofNat 64 a2.toNat).toNat).unsigned) =
      decide (s.regs.rsi.toBitVec.toNat < 4 * (Δ * s.regs.r8.toBitVec.toNat)) := by
    simp only [w, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, cf_sub]
    rw [h3]
  by_cases h : s.regs.rsi.toBitVec.toNat < 4 * (Δ * s.regs.r8.toBitVec.toNat)
  · simp only [hc, decide_eq_true h, ↓reduceIte]
    exact Eventually.done _ ⟨kept _ _ _ _ _ _, rfl, rfl, h3, .inl ⟨rfl, h⟩⟩
  · simp only [hc, decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
    exact Eventually.done _ ⟨kept _ _ _ _ _ _, rfl, rfl, h3, .inr ⟨rfl, Nat.le_of_not_lt h⟩⟩

/-- The time in `rsi` is compared with `4Δ·(s + 1)`, from `4Δ·s` in `rax`. -/
private theorem slot_end (hΔ : 4 * Δ < 2 ^ 62) (s : MachineData) (x : Nat) (hx : x < 2 ^ 62)
    (hax : s.regs.rax.toBitVec.toNat = x) :
    Eventually (step1 exe)
      (fun st => SlotKept s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.rdx = s.regs.rdx ∧
        ((st.pc = rejectAt ∧ x + 4 * Δ ≤ s.regs.rsi.toBitVec.toNat) ∨
         (st.pc = (exe).addrOf 25 ∧ s.regs.rsi.toBitVec.toNat < x + 4 * Δ)))
      ⟨s, (exe).addrOf 19⟩ := by
  have hN : (Int64.ofNat Δ).toBitVec = BitVec.ofNat 64 Δ := Int64.toBitVec_ofNat'
  have hd : (BitVec.ofNat 64 Δ).toNat = Δ := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  sym =>
  kstep 6
  tactic =>
  rename_i a1 f1 a2 f2 a3 f3 w f4
  have h1 : a1 = BitVec.ofNat 64 Δ + BitVec.ofNat 64 Δ := by
    simp only [a1, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, hN]
  have h2 : a2 = a1 + a1 := by
    simp only [a2, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h3 : a3 = a2 + s.regs.rax.toBitVec := by
    simp only [a3, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h4 : a3.toNat = x + 4 * Δ := by
    rw [h3, h2, h1, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, hd, hax]; omega
  have hc : (w.unsigned != s.regs.rsi.toBitVec.unsigned -
      (BitVec.ofNat 64 (BitVec.ofNat 64 a3.toNat).toNat).unsigned) =
      decide (s.regs.rsi.toBitVec.toNat < x + 4 * Δ) := by
    simp only [w, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, cf_sub]
    rw [h4]
  by_cases h : s.regs.rsi.toBitVec.toNat < x + 4 * Δ
  · simp only [hc, decide_eq_true h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact Eventually.done _ ⟨kept _ _ _ _ _ _, rfl, rfl, .inr ⟨rfl, h⟩⟩
  · simp only [hc, decide_eq_false h, Bool.not_false, ↓reduceIte]
    exact Eventually.done _ ⟨kept _ _ _ _ _ _, rfl, rfl, .inl ⟨rfl, Nat.le_of_not_lt h⟩⟩

/-- The slot in `r8` is compared with `m` of the concrete state `B` at `p`. -/
private theorem slot_current (s : MachineData) (B : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (hB : 8 * acAt + 8 ≤ B.length) (hBl : B.length ≤ 2 ^ 64) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 exe)
      (fun st => SlotKept s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.rdx = s.regs.rdx ∧
        ((st.pc = rejectAt ∧ s.regs.r8.toBitVec.toNat < (qwordAt B acAt).toNat) ∨
         (st.pc = (exe).addrOf 27 ∧ (qwordAt B acAt).toNat ≤ s.regs.r8.toBitVec.toNat)))
      ⟨s, (exe).addrOf 25⟩ := by
  have ha : acAt = 788679 := rfl
  rw [ha] at hB ⊢
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      show BitVec.ofInt 64 (Int64.toInt 6309432) = 6309432#64 from rfl, BitVec.add_zero]
    rw [hdi]
    exact qword_sep 788679 hm hB hBl
  case h_len => exact length_qword 788679 hB
  kstep 1
  tactic =>
  rename_i v st
  have hc : (v.unsigned != s.regs.r8.toBitVec.unsigned -
      (BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop 6309432 B)))).unsigned) =
      decide (s.regs.r8.toBitVec.toNat < (qwordAt B 788679).toNat) := cf_sub _ _
  by_cases h : s.regs.r8.toBitVec.toNat < (qwordAt B 788679).toNat
  · simp only [hc, decide_eq_true h, ↓reduceIte]
    exact Eventually.done _ ⟨kept _ _ _ _ _ _, rfl, rfl, .inl ⟨rfl, h⟩⟩
  · simp only [hc, decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
    exact Eventually.done _ ⟨kept _ _ _ _ _ _, rfl, rfl, .inr ⟨rfl, Nat.le_of_not_lt h⟩⟩

/-- **The checks on the time and the slot.** Run before any instructions `rest`, with the pointer
`p` to the concrete state `B` in `rdi`, the time `t` in `rsi` and the slot `s` in `rdx`, every
execution in kraken's semantics reaches the first instruction of `rest` when `t` and `s` pass
(`SlotPasses`), with `s` in `rdx` and in `r8`, and the label `reject` when they do not. It changes
only `rax`, `rcx`, `rdx`, `r8` and the x86-64 flags (`SlotKept`). -/
public theorem slotCheck_exec (hΔ : Δ < 2 ^ 64) (hk : k ≤ lockWindowLimit) (s : MachineData)
    (B : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop) (hB : 8 * acAt + 8 ≤ B.length)
    (hBl : B.length ≤ 2 ^ 64) (hdi : s.regs.rdi.toBitVec = p) (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 exe)
      (fun st => SlotKept s st.data ∧
        ((st.pc = (exe).addrOf 27 ∧ st.data.regs.rdx = s.regs.rdx ∧ st.data.regs.r8 = s.regs.rdx ∧
            SlotPasses Δ k (qwordAt B acAt).toNat s.regs.rsi.toBitVec.toNat
              s.regs.rdx.toBitVec.toNat) ∨
         (st.pc = rejectAt ∧ ¬ SlotPasses Δ k (qwordAt B acAt).toNat s.regs.rsi.toBitVec.toNat
              s.regs.rdx.toBitVec.toNat)))
      ⟨s, (exe).addrOf 0⟩ := by
  have hT : timeLimit = 2 ^ 62 := rfl
  generalize hS : s.regs.rdx.toBitVec.toNat = S
  generalize ht : s.regs.rsi.toBitVec.toNat = t
  have e1 : Δ * (S + 1) = Δ * S + Δ := Nat.mul_succ Δ S
  have e2 : Δ * (S + k + 2) = Δ * S + Δ * (k + 2) := by rw [Nat.add_assoc, Nat.mul_add]
  have e3 : Δ * 2 ≤ Δ * (k + 2) := Nat.mul_le_mul_left Δ (by omega)
  refine eventually_trans _ _ _ _ (slot_bound Δ k reject rest s) ?_
  rintro ⟨s1, pc1⟩ ⟨k1, h81, (⟨hpc, h⟩ | ⟨hpc, h⟩)⟩
  · refine .done _ ⟨k1, .inr ⟨hpc, ?_⟩⟩
    rintro ⟨-, h2, -, h4⟩
    rw [hS] at h
    rcases Nat.eq_zero_or_pos Δ with h0 | h0
    · rw [h0] at h2; omega
    · have : 1 * S ≤ Δ * S := Nat.mul_le_mul_right S h0
      omega
  dsimp only at k1 h81 hpc
  subst hpc
  have hs1 : s1.regs.r8.toBitVec.toNat = S := by rw [h81]; exact hS
  refine eventually_trans _ _ _ _ (slot_product Δ k reject rest hΔ hk s1 (by rw [h81]; exact h)) ?_
  rintro ⟨s2, pc2⟩ ⟨k2, h82, (⟨hpc, h'⟩ | ⟨hpc, hax⟩)⟩
  · refine .done _ ⟨k1.trans k2, .inr ⟨hpc, fun hp => ?_⟩⟩
    have := hp.2.2.2
    rw [hs1] at h'
    omega
  dsimp only at k2 h82 hpc hax
  subst hpc
  rw [hs1] at hax
  refine eventually_trans _ _ _ _ (slot_limit Δ k reject rest s2) ?_
  rintro ⟨s3, pc3⟩ ⟨k3, h83, (⟨hpc, h'⟩ | ⟨hpc, h'⟩)⟩
  · refine .done _ ⟨(k1.trans k2).trans k3, .inr ⟨hpc, fun hp => ?_⟩⟩
    have := hp.2.2.2
    rw [hax] at h'
    omega
  dsimp only at k3 h83 hpc
  subst hpc
  rw [hax] at h'
  have k13 := (k1.trans k2).trans k3
  have hs3 : s3.regs.r8.toBitVec.toNat = S := by rw [h83, h82]; exact hs1
  have ht3 : s3.regs.rsi.toBitVec.toNat = t := by rw [k13.2.2.2.2.2.1]; exact ht
  refine eventually_trans _ _ _ _ (slot_start Δ k reject rest hΔ s3 (by rw [hs3]; omega)) ?_
  rintro ⟨s4, pc4⟩ ⟨k4, h84, hd4, hax4, hcase⟩
  rw [hs3, ht3] at hcase
  rw [hs3] at hax4
  rcases hcase with ⟨hpc, hlt⟩ | ⟨hpc, hle⟩
  · exact .done _ ⟨k13.trans k4, .inr ⟨hpc, fun hp => absurd hp.1 (Nat.not_le.2 hlt)⟩⟩
  dsimp only at k4 h84 hd4 hax4 hpc
  subst hpc
  have k14 := k13.trans k4
  have ht4 : s4.regs.rsi.toBitVec.toNat = t := by rw [k14.2.2.2.2.2.1]; exact ht
  refine eventually_trans _ _ _ _
    (slot_end Δ k reject rest (by omega) s4 (4 * (Δ * S)) (by omega) hax4) ?_
  rintro ⟨s5, pc5⟩ ⟨k5, h85, hd5, hcase⟩
  rw [ht4] at hcase
  rcases hcase with ⟨hpc, hge⟩ | ⟨hpc, hlt⟩
  · refine .done _ ⟨k14.trans k5, .inr ⟨hpc, fun hp => ?_⟩⟩
    have := hp.2.1
    omega
  dsimp only at k5 h85 hd5 hpc
  subst hpc
  have k15 := k14.trans k5
  refine eventually_weaken _ _ _ _ ?_ (slot_current Δ k reject rest s5 B p R hB hBl
    (by rw [k15.2.2.2.2.1]; exact hdi) (by rw [k15.2.2.2.1]; exact hm))
  have h8 : s5.regs.r8 = s.regs.rdx := by rw [h85, h84, h83, h82, h81]
  rintro ⟨s6, pc6⟩ ⟨k6, h86, hd6, hcase⟩
  rw [h8, hS] at hcase
  rcases hcase with ⟨hpc, hlt'⟩ | ⟨hpc, hle'⟩
  · exact ⟨k15.trans k6, .inr ⟨hpc, fun hp => absurd hp.2.2.1 (Nat.not_le.2 hlt')⟩⟩
  · exact ⟨k15.trans k6, .inl ⟨hpc, by rw [hd6, hd5, hd4, h83, h82, h81], h86.trans h8,
      hle, by omega, hle', by omega⟩⟩

end

/-- **The checks on the time and the slot, inside a procedure.** As `slotCheck_exec`, for a program
with the instructions `pre` before the checks and `rest` after them, with the addresses of the whole
program. The program from the checks on must define `reject` and every label it uses. -/
public theorem slotCheck_exec_at (Δ k : Nat) (reject : String) (pre rest : Program)
    [layout : WellFormedLayout (pre ++ (slotCheck Δ k reject ++ rest) : Program)]
    (hreject : reject ∈ Kraken.Program.labels (slotCheck Δ k reject ++ rest : Program))
    (hbound : (slotCheck Δ k reject ++ rest : Program).usedLabels ⊆
      Kraken.Program.labels (slotCheck Δ k reject ++ rest : Program))
    (hΔ : Δ < 2 ^ 64) (hk : k ≤ lockWindowLimit) (s : MachineData)
    (B : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop) (hB : 8 * acAt + 8 ≤ B.length)
    (hBl : B.length ≤ 2 ^ 64) (hdi : s.regs.rdi.toBitVec = p) (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 (pre ++ (slotCheck Δ k reject ++ rest) : Program).toExecutable)
      (fun st => SlotKept s st.data ∧
        ((st.pc = (pre ++ (slotCheck Δ k reject ++ rest) : Program).toExecutable.addrOf
              (pre.length + 27) ∧
            st.data.regs.rdx = s.regs.rdx ∧ st.data.regs.r8 = s.regs.rdx ∧
            SlotPasses Δ k (qwordAt B acAt).toNat s.regs.rsi.toBitVec.toNat
              s.regs.rdx.toBitVec.toNat) ∨
         (st.pc = @Labels.label!
              (pre ++ (slotCheck Δ k reject ++ rest) : Program).toExecutable.labels reject ∧
            ¬ SlotPasses Δ k (qwordAt B acAt).toNat s.regs.rsi.toBitVec.toNat
              s.regs.rdx.toBitVec.toNat)))
      ⟨s, (pre ++ (slotCheck Δ k reject ++ rest) : Program).toExecutable.addrOf
        (pre.length + 0)⟩ := by
  refine run_append pre _ hbound 0 s ?_
  letI := layout.drop pre
  have h := slotCheck_exec Δ k reject rest hΔ hk s B p R hB hBl hdi hm
  rw [addrOf_append pre, label_append pre _ hreject] at h
  exact h

end GoldilocksAsm
