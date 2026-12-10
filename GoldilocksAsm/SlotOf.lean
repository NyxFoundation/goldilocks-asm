module

public import GoldilocksAsm.Code
public import GoldilocksAsm.Spec
import Kraken.Tactics
import Kraken.X64.Sep
public import Kraken.X64.ProcSpec
public import Kraken.X64.SysV

/-! # An x86-64 assembly implementation of `TimeGrid.slotOf`, and its correctness

The program is `slotOfProg` (`Code.lean`), a value of kraken's `Program` type. Its meaning is given
by kraken's x86-64 semantics (`step1`); nothing in this file defines how an instruction executes.

The calling convention is System V AMD64: the first argument `t` is in `rdi`, the second argument
`slotLen` is in `rsi`, and the return value is in `rax`. `rcx`, `rdx`, `rdi`, `r8` and the flags are
clobbered. The top of the stack holds the return address, and `ret` returns to it.

Under `slotLen > 0`, `slotOf t = (t / slotLen).toNat` equals 0 when `t < 0`, and otherwise the
quotient of the two non-negative numbers. kraken has no division instruction, so the program first
replaces a negative `t` by 0 (`cmovs`) and then divides by 64 rounds of shift-and-subtract. Each
round moves the top bit of `rdi` into the remainder `rdx`, doubles the quotient `rax`, and, if the
remainder has reached `slotLen`, subtracts `slotLen` from it and adds 1 to the quotient.

The proof runs the five instructions before the rounds symbolically (`kstep`), applies kraken's loop
rule `tailrec_loop` with the invariant `Round`, and finally runs `ret`. -/

namespace GoldilocksAsm

open Consensus.Blocks
open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

-- `kstep` unfolds kraken's interpreter by definitional reduction, which nests deeply.
set_option maxRecDepth 100000

/-! ## The flags and results of one round, as natural numbers -/

/-- `add x, x` sets the carry flag exactly when the top bit of `x` is set. -/
private theorem cf_add_self (x : BitVec 64) :
    ((x + x).unsigned != x.unsigned + x.unsigned) = decide (2 ^ 63 ≤ x.toNat) := by
  simp only [BitVec.unsigned, bne, BitVec.toNat_add]
  by_cases h : 2 ^ 63 ≤ x.toNat
  · simp only [h, decide_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]; omega
  · simp only [h, decide_false, Bool.not_eq_false', beq_iff_eq]; omega

/-- `sub b, a` sets the carry flag exactly when `a < b` as unsigned numbers. -/
private theorem cf_sub (a b : BitVec 64) :
    ((a - b).unsigned != a.unsigned - b.unsigned) = decide (a.toNat < b.toNat) := by
  simp only [BitVec.unsigned, bne, BitVec.toNat_sub]
  by_cases h : a.toNat < b.toNat
  · simp only [h, decide_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]; omega
  · simp only [h, decide_false, Bool.not_eq_false', beq_iff_eq]; omega

/-- `adc r, r` computes `2 * r + CF` when `r` is below `2 ^ 63`. -/
private theorem toNat_adc_self (r : BitVec 64) (c : Bool) (h : r.toNat < 2 ^ 63) :
    (r + r + BitVec.ofNat 64 c.toNat).toNat = 2 * r.toNat + c.toNat := by
  cases c <;> simp [BitVec.toNat_add] <;> omega

/-- After `add q, q`, `sbb $-1, q` computes `2 * q + 1 - CF` modulo `2 ^ 64`. -/
private theorem toNat_sbb_neg_one (q : BitVec 64) (c : Bool) :
    (q + q - 18446744073709551615#64 - BitVec.ofNat 64 c.toNat).toNat
      = (2 * q.toNat + (if c then 0 else 1)) % 2 ^ 64 := by
  cases c <;> simp [BitVec.toNat_sub, BitVec.toNat_add] <;> omega

/-! ## The rounds -/

section
variable [WellFormedLayout slotOfProg]

/-- What the rounds leave alone: the stack pointer, the callee-saved registers, the direction flag,
the memory, and `rsi` (`slotLen`). -/
private def Frame (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ SavedRegs t s ∧ s.df = t.df ∧ s.dmem = t.dmem ∧ s.regs.rsi = t.regs.rsi

/-- The invariant at the label `.Lround` with `k` rounds left (`1 ≤ k ≤ 64`), for a dividend `n`
and the divisor in `rsi`.

`rdi` holds the bits of `n` not yet consumed, shifted to the top: `n * 2 ^ (64 - k)` splits into
the consumed part `m` (above bit 64) and `rdi`. The consumed part satisfies `m = slotLen * q + r`
with `r < slotLen`, where `r` is in `rdx` and `q` (modulo `2 ^ 64`) is in `rax`. -/
private def Round (t0 : MachineData) (n : Nat) (k : Nat) (st : MachineState) : Prop :=
  st.pc = slotOfProg.toExecutable.addrOf 6 ∧ Frame t0 st.data ∧
  st.data.regs.rcx.toBitVec.toNat = k ∧ 1 ≤ k ∧ k ≤ 64 ∧
  ∃ e m q r, e = 2 ^ (64 - k) ∧ n * e = m * 2 ^ 64 + st.data.regs.rdi.toBitVec.toNat ∧
    m = t0.regs.rsi.toBitVec.toNat * q + r ∧ r < t0.regs.rsi.toBitVec.toNat ∧
    st.data.regs.rdx.toBitVec.toNat = r ∧ st.data.regs.rax.toBitVec.toNat = q % 2 ^ 64

/-- From the entry to the `ret`: the rounds leave in `rax` the quotient of `rdi` (a negative value
counted as 0) by `rsi`, for `0 < rsi < 2 ^ 63`. -/
private theorem slotOf_loop (t0 : MachineData) (hd : 0 < t0.regs.rsi.toBitVec.toNat)
    (hd' : t0.regs.rsi.toBitVec.toNat < 2 ^ 63) :
    Eventually (step1 slotOfProg.toExecutable)
      (fun st => st.pc = slotOfProg.toExecutable.addrOf 16 ∧ Frame t0 st.data ∧
        st.data.regs.rax.toBitVec.toNat =
          (if t0.regs.rdi.toBitVec.msb then 0 else t0.regs.rdi.toBitVec.toNat) / t0.regs.rsi.toBitVec.toNat)
      ⟨t0, slotOfProg.toExecutable.addrOf 0⟩ := by
  generalize hn : (if t0.regs.rdi.toBitVec.msb then 0 else t0.regs.rdi.toBitVec.toNat) = n
  sym => kstep 5; tactic =>
  refine tailrec_loop (onLoop := Round t0 n)
    (onExit := fun _ st => st.pc = slotOfProg.toExecutable.addrOf 16 ∧ Frame t0 st.data ∧
        st.data.regs.rax.toBitVec.toNat = n / t0.regs.rsi.toBitVec.toNat)
    (· < ·) Nat.lt_wfRel.wf 64 ?_ ?_ (fun _ h => h)
  · refine ⟨rfl, ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, by omega, by omega,
      1, 0, 0, 0, rfl, ?_, by simp, hd, ?_, ?_⟩
    · simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.and_self, BitVec.xor_self]
      rw [← hn]; split <;> simp
    · simp (config := { zetaDelta := true })
    · simp (config := { zetaDelta := true })
  · rintro k ⟨s, pc⟩ ⟨hpc, ⟨hsp, hsaved, hdf, hmem, hsi⟩, hcx, hk1, hk64, e, m, q, r, he, hne, hm, hr, hdx, hax⟩
    dsimp only at hpc hsp hsaved hdf hmem hsi hcx hne hdx hax
    subst hpc
    sym => kstep 9; tactic =>
    rename_i x' st5 c1 r1 st4 q1 st3 r8 st2 r' c2 q' st1 k' st0
    have hx' : x'.toNat = 2 * s.regs.rdi.toBitVec.toNat % 2 ^ 64 := by
      simp (config := { zetaDelta := true }) [BitVec.toNat_add]; omega
    have hc1 : c1 = decide (2 ^ 63 ≤ s.regs.rdi.toBitVec.toNat) := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, cf_add_self]
    have hr1 : r1.toNat = 2 * r + c1.toNat := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
      rw [toNat_adc_self _ _ (by omega), hdx]
    have hc2 : c2 = decide (r1.toNat < s.regs.rsi.toBitVec.toNat) := by
      simp only [c2, r8, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, cf_sub]
    have hr' : r'.toNat = if r1.toNat < s.regs.rsi.toBitVec.toNat then r1.toNat
        else r1.toNat - s.regs.rsi.toBitVec.toNat := by
      simp only [r', r8, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, cf_sub]
      by_cases h : r1.toNat < s.regs.rsi.toBitVec.toNat
      · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      · have := r1.isLt
        have := s.regs.rsi.toBitVec.isLt
        simp only [h, decide_false, Bool.not_false, ↓reduceIte, BitVec.toNat_sub]; omega
    have hq' : q'.toNat = (2 * q + (if r1.toNat < s.regs.rsi.toBitVec.toNat then 0 else 1)) % 2 ^ 64 := by
      simp only [q', q1, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [toNat_sbb_neg_one, hax, hc2]
      by_cases h : r1.toNat < s.regs.rsi.toBitVec.toNat <;>
        simp only [h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> omega
    have hk' : k'.toNat = k - 1 := by
      simp only [k', Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.toNat_sub,
        show (1 : BitVec 64).toNat = 1 from rfl]
      omega
    have hsi' : s.regs.rsi.toBitVec.toNat = t0.regs.rsi.toBitVec.toNat := by rw [hsi]
    rw [hsi'] at hr' hq'
    have hb : c1.toNat = s.regs.rdi.toBitVec.toNat / 2 ^ 63 := by
      have := s.regs.rdi.toBitVec.isLt
      rw [hc1]
      by_cases h : 2 ^ 63 ≤ s.regs.rdi.toBitVec.toNat <;> simp only [h, decide_true, decide_false,
        Bool.toNat_true, Bool.toNat_false] <;> omega
    -- The witnesses of the invariant for the next round.
    have he' : 2 * e = 2 ^ (64 - (k - 1)) := by
      rw [he, show 64 - (k - 1) = (64 - k) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hne' : n * (2 * e) = (2 * m + c1.toNat) * 2 ^ 64 + x'.toNat := by
      have : n * (2 * e) = 2 * (n * e) := Nat.mul_left_comm n 2 e
      have := s.regs.rdi.toBitVec.isLt
      omega
    have hdiv : ∃ q2 r2, 2 * m + c1.toNat = t0.regs.rsi.toBitVec.toNat * q2 + r2 ∧
        r2 < t0.regs.rsi.toBitVec.toNat ∧ r'.toNat = r2 ∧ q'.toNat = q2 % 2 ^ 64 := by
      by_cases h : r1.toNat < t0.regs.rsi.toBitVec.toNat
      · refine ⟨2 * q, 2 * r + c1.toNat, ?_, by omega, ?_, ?_⟩
        · have : t0.regs.rsi.toBitVec.toNat * (2 * q) = 2 * (t0.regs.rsi.toBitVec.toNat * q) :=
            Nat.mul_left_comm _ 2 q
          omega
        · rw [hr', ite_eq_left h, hr1]
        · rw [hq', ite_eq_left h]; rfl
      · refine ⟨2 * q + 1, 2 * r + c1.toNat - t0.regs.rsi.toBitVec.toNat, ?_, by omega, ?_, ?_⟩
        · have : t0.regs.rsi.toBitVec.toNat * (2 * q + 1) =
              2 * (t0.regs.rsi.toBitVec.toNat * q) + t0.regs.rsi.toBitVec.toNat := by
            rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
          omega
        · rw [hr', ite_eq_right h, hr1]
        · rw [hq', ite_eq_right h]
    obtain ⟨q2, r2, hm2, hr2, hdx2, hax2⟩ := hdiv
    by_cases hk : k = 1
    · have hz : (!k' == BitVec.zero 64) = false := by
        have : k' = 0#64 := BitVec.eq_of_toNat_eq (by rw [hk']; subst hk; rfl)
        simp [this]
      simp only [hz, Bool.false_eq_true, ↓reduceIte]
      refine Eventually.done _ (.break ⟨rfl, ⟨hsp, hsaved, hdf, hmem, hsi⟩, ?_⟩)
      subst hk
      have he2 : 2 * e = 2 ^ 64 := he'
      rw [he2] at hne'
      have hx := x'.isLt
      have hnm : n = t0.regs.rsi.toBitVec.toNat * q2 + r2 := by omega
      have hq2 : n / t0.regs.rsi.toBitVec.toNat = q2 := by
        rw [hnm, Nat.add_comm, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hr2, Nat.zero_add]
      have hle : q2 ≤ t0.regs.rsi.toBitVec.toNat * q2 := Nat.le_mul_of_pos_left q2 hd
      have hn64 : n < 2 ^ 64 := by
        have := t0.regs.rdi.toBitVec.isLt
        rw [← hn]; split <;> omega
      show q'.toNat = n / t0.regs.rsi.toBitVec.toNat
      rw [hax2, hq2]; omega
    · have hz : (!k' == BitVec.zero 64) = true := by
        have : k' ≠ 0#64 := fun h => by
          have := congrArg BitVec.toNat h
          rw [hk'] at this
          simp at this; omega
        simp [this]
      simp only [hz, ↓reduceIte]
      refine Eventually.done _ (.loop (k - 1) ⟨rfl, ⟨hsp, hsaved, hdf, hmem, hsi⟩, hk', by omega, by omega,
        2 * e, 2 * m + c1.toNat, q2, r2, he', hne', hm2, hr2, hdx2, hax2⟩ (by omega) (fun _ h => h))

end

/-! ## From the quotient of natural numbers to `slotOf` -/

/-- `(t / d).toNat` fits in 64 bits. -/
private theorem ediv_toNat_lt (t d : Int) (ht' : t < 2 ^ 63) (hpos : 0 < d) :
    (t / d).toNat < 2 ^ 64 := by
  by_cases h : t < 0
  · have : t / d < 0 := Int.ediv_neg_of_neg_of_pos h hpos
    rw [Int.toNat_of_nonpos (Int.le_of_lt this)]
    exact Nat.two_pow_pos 64
  · have h0 : 0 ≤ t := by omega
    have h1 : t / d ≤ t := Int.ediv_le_self _ h0
    omega

/-- A positive signed 64-bit `slotLen`, read as an unsigned number, is positive and below `2 ^ 63`. -/
private theorem toNat_ofInt_bounds (d : Int) (hd : 0 < d) (hd' : d < 2 ^ 63) :
    0 < (BitVec.ofInt 64 d).toNat ∧ (BitVec.ofInt 64 d).toNat < 2 ^ 63 := by
  rw [BitVec.toNat_ofInt]; omega

/-- The quotient the rounds compute (a negative `t` counted as 0) is `(t / d).toNat`. -/
private theorem quotient_eq (t d : Int) (ht : -2 ^ 63 ≤ t) (ht' : t < 2 ^ 63) (hd : 0 < d) (hd' : d < 2 ^ 63) :
    (if (BitVec.ofInt 64 t).msb then 0 else (BitVec.ofInt 64 t).toNat) / (BitVec.ofInt 64 d).toNat
      = (t / d).toNat := by
  have et : (BitVec.ofInt 64 t).toInt = t :=
    BitVec.toInt_ofInt_eq_self (by decide) (by simpa using ht) (by simpa using ht')
  rw [BitVec.msb_eq_toInt, et]
  by_cases h : t < 0
  · have : t / d < 0 := Int.ediv_neg_of_neg_of_pos h hd
    simp only [h, decide_true, ↓reduceIte, Nat.zero_div, Int.toNat_of_nonpos (Int.le_of_lt this)]
  · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ t by omega)
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt hd)
    have ea : (BitVec.ofInt 64 (a : Int)).toNat = a := by
      rw [BitVec.toNat_ofInt]; omega
    have eb : (BitVec.ofInt 64 (b : Int)).toNat = b := by
      rw [BitVec.toNat_ofInt]; omega
    simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, ea, eb]
    rw [← Int.natCast_ediv, Int.toNat_natCast]

/-! ## Main theorem -/

variable [WellFormedLayout slotOfProg]

/-- The label `slotOf` is the address of the first directive of the program. -/
private theorem lbl_slotOf :
    @Labels.label! slotOfProg.toExecutable.labels "slotOf" = slotOfProg.toExecutable.addrOf 0 :=
  Labels.label!_of_label? (label?_eq_some_addrOf rfl)

/-- **Correctness of the implementation of `slotOf`**, as a kraken procedure specification
(`Kraken.Executable.ProcSpec`: a condition on the machine state before execution, and a condition
relating the machine states before and after it).

For `G : TimeGrid` (whose `slotLen` is positive) and a time `t`, if both `t` and `slotLen` fit in
a signed 64-bit integer, then:

- the value of `slotOf` fits in 64 bits, and
- entered at the label `slotOf` under the System V AMD64 convention (`SysV.Call`: the return address
  `ra` on top of the stack) with `t` in `rdi` and `slotLen` in `rsi`, every execution in kraken's
  semantics reaches the return address `ra`, and at that point the value of `rax` is `G.slotOf t`
  and the convention's guarantees hold (`SysV.Ret`: the stack pointer is past the return address,
  and the callee-saved registers and the rest of the memory `R` are unchanged).

The only hypotheses are the range of the inputs and kraken's assumption on the placement of the
program (`WellFormedLayout`). -/
public theorem slotOf_spec (G : TimeGrid) (t : Consensus.Time)
    (ht : -2 ^ 63 ≤ t ∧ t < 2 ^ 63) (hlen : G.slotLen < 2 ^ 63)
    (ra : Int64) (R : Mem 64 → Prop) :
    G.slotOf t < 2 ^ 64 ∧
    slotOfProg.toExecutable.ProcSpec (@Labels.label! slotOfProg.toExecutable.labels "slotOf") ra
      (fun s => SysV.Call 0 R ra s ∧
        s.regs.rdi.toBitVec = BitVec.ofInt 64 t ∧ s.regs.rsi.toBitVec = BitVec.ofInt 64 G.slotLen)
      (fun s s' => SysV.Ret 0 R ra s s' ∧ s'.regs.rax.toBitVec = BitVec.ofNat 64 (G.slotOf t)) := by
  have hpos : (0 : Int) < G.slotLen := G.slotLen_pos
  have hlt := ediv_toNat_lt t G.slotLen ht.2 hpos
  refine ⟨hlt, ?_⟩
  rintro t0 ⟨⟨-, hdf, hmem⟩, hdi, hsi⟩
  have hq := quotient_eq t G.slotLen ht.1 ht.2 hpos hlen
  rw [← hdi, ← hsi] at hq
  obtain ⟨hd, hd'⟩ := toNat_ofInt_bounds G.slotLen hpos hlen
  rw [← hsi] at hd hd'
  rw [lbl_slotOf]
  refine eventually_trans _ _ _ _ (slotOf_loop t0 hd hd') ?_
  rintro ⟨s, pc⟩ ⟨hpc, ⟨hsp, hsaved, hdf', hmem', hsi'⟩, hax⟩
  dsimp only at hpc hsp hdf' hmem' hax
  subst hpc
  rw [← hmem', ← hsp] at hmem
  sym => kstep 1; tactic =>
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  refine Eventually.done _ ⟨?_, ⟨⟨?_, ?_, ⟨hbx, hbp, h12, h13, h14, h15⟩, ?_⟩, ?_⟩⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) [← hsp]
  · exact hdf'.trans hdf
  · rw [← hsp]
    exact Owned.intro hmem (Int.toBytes_length _ _)
  · apply BitVec.eq_of_toNat_eq
    show s.regs.rax.toBitVec.toNat = _
    rw [hax, hq, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt hlt).symm

end GoldilocksAsm
