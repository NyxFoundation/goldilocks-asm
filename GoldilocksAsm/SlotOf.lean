import GoldilocksAsm.SepLogic
import GoldilocksAsm.Code
import GoldilocksAsm.Spec

/-! # An x86-64 assembly implementation of `TimeGrid.slotOf`, and its correctness

The calling convention is System V AMD64: the first argument `t` is in `rdi`, the second argument
`slotLen` is in `rsi`, and the return value is in `rax`. `rdx` and the flags are clobbered.
The top of the stack holds the return address, and `ret` returns to it.

Under `slotLen > 0`, `slotOf t = (t / slotLen).toNat` equals 0 when `t < 0`, and otherwise the
quotient truncated toward zero (the quotient of `idiv`). The code is branch-free: it computes the
quotient and then replaces it by 0 with `cmovs`. If `t` fits in a signed 64-bit integer and
`slotLen ≥ 1`, the quotient of `idiv` always fits in a signed 64-bit integer, so no divide error
occurs. -/

namespace GoldilocksAsm

open Consensus.Blocks

-- The instruction list `slotOfCode` lives in `Code.lean` (the `.s` output uses the same definition).

/-! ## Arithmetic lemmas -/

/-- The `rdx:rax` produced by `cqo` represents the same integer as `rax`. -/
theorem toInt_cqo (x : Word) :
    ((if x.msb then BitVec.allOnes 64 else 0) ++ x : BitVec 128).toInt = x.toInt := by
  have h := BitVec.signExtend_eq_append_of_le (x := x) (show 64 ≤ 128 by decide)
  have h2 := BitVec.toInt_signExtend_of_le (x := x) (show 64 ≤ 128 by decide)
  rw [h] at h2
  simpa using h2

/-- If the dividend is a signed 64-bit integer and the divisor is positive, the quotient truncated
toward zero fits in a signed 64-bit integer. -/
theorem tdiv_bounds {n d : Int} (hn : -2 ^ 63 ≤ n) (hn' : n < 2 ^ 63) (hd : 0 < d) :
    -2 ^ 63 ≤ n.tdiv d ∧ n.tdiv d < 2 ^ 63 := by
  by_cases h : 0 ≤ n
  · rw [Int.tdiv_eq_ediv_of_nonneg h]
    have h1 : n / d ≤ n := Int.ediv_le_self d h
    have h2 : 0 ≤ n / d := Int.ediv_nonneg h (Int.le_of_lt hd)
    omega
  · have hm : 0 ≤ -n := by omega
    have e : n.tdiv d = -((-n) / d) := by
      rw [← Int.tdiv_eq_ediv_of_nonneg hm, Int.neg_tdiv, Int.neg_neg]
    have h1 : (-n) / d ≤ -n := Int.ediv_le_self d hm
    have h2 : 0 ≤ (-n) / d := Int.ediv_nonneg hm (Int.le_of_lt hd)
    omega

/-- After `cqo`, `idiv` with a positive divisor raises no divide error and returns the quotient
truncated toward zero and the remainder. -/
theorem idiv128_cqo (x d : Word) (hd : 0 < d.toInt) :
    idiv128 (if x.msb then BitVec.allOnes 64 else 0) x d =
      some (BitVec.ofInt 64 (x.toInt.tdiv d.toInt), BitVec.ofInt 64 (x.toInt.tmod d.toInt)) := by
  have hx := BitVec.toInt_lt (x := x)
  have hx' := BitVec.le_toInt (x := x)
  have hb := tdiv_bounds (n := x.toInt) (d := d.toInt) (by simpa using hx') (by simpa using hx) hd
  unfold idiv128
  simp only [toInt_cqo]
  split
  · omega
  · split
    · omega
    · rfl

/-- `idiv128_cqo` with the constants written as numerals (the `simp` normal form). -/
theorem idiv128_cqo' (x d : Word) (hd : 0 < d.toInt) :
    idiv128 (if x.msb = true then 18446744073709551615#64 else 0#64) x d =
      some (BitVec.ofInt 64 (x.toInt.tdiv d.toInt), BitVec.ofInt 64 (x.toInt.tmod d.toInt)) := by
  rw [← idiv128_cqo x d hd]
  rfl

/-- The word the implementation leaves in `rax`. -/
def slotOfWord (tw dw : Word) : Word :=
  if tw.msb then 0 else BitVec.ofInt 64 (tw.toInt.tdiv dw.toInt)

/-- Integer level: the word the implementation leaves in `rax` is `(t / d).toNat` as a 64-bit word. -/
theorem slotOfWord_ofInt (t d : Int) (ht : -2 ^ 63 ≤ t) (ht' : t < 2 ^ 63)
    (hpos : 0 < d) (hlen : d < 2 ^ 63) :
    slotOfWord (BitVec.ofInt 64 t) (BitVec.ofInt 64 d) = BitVec.ofNat 64 (t / d).toNat := by
  have et : (BitVec.ofInt 64 t).toInt = t :=
    BitVec.toInt_ofInt_eq_self (by decide) (by simpa using ht) (by simpa using ht')
  have ed : (BitVec.ofInt 64 d).toInt = d :=
    BitVec.toInt_ofInt_eq_self (by decide) (by simp; omega) (by simpa using hlen)
  unfold slotOfWord
  rw [BitVec.msb_eq_toInt, et, ed]
  by_cases h : t < 0
  · have : t / d < 0 := Int.ediv_neg_of_neg_of_pos h hpos
    simp [h, Int.toNat_of_nonpos (Int.le_of_lt this)]
  · have h0 : 0 ≤ t := by omega
    have hq : 0 ≤ t / d := Int.ediv_nonneg h0 (Int.le_of_lt hpos)
    simp only [h, decide_false, Bool.false_eq_true, ite_false]
    rw [Int.tdiv_eq_ediv_of_nonneg h0]
    conv => lhs; rw [← Int.toNat_of_nonneg hq]
    rfl

/-- Integer level: `(t / d).toNat` fits in 64 bits. -/
theorem ediv_toNat_lt (t d : Int) (ht' : t < 2 ^ 63) (hpos : 0 < d) :
    (t / d).toNat < 2 ^ 64 := by
  by_cases h : t < 0
  · have : t / d < 0 := Int.ediv_neg_of_neg_of_pos h hpos
    rw [Int.toNat_of_nonpos (Int.le_of_lt this)]
    exact Nat.two_pow_pos 64
  · have h0 : 0 ≤ t := by omega
    have h1 : t / d ≤ t := Int.ediv_le_self _ h0
    omega

/-! ## The specification at the word level -/

/-- Word-level specification: if `rsi` (the divisor) is positive as a signed integer, execution
reaches the return address `ra` within 7 instructions,
and `rax` holds the value of `slotOfWord`. -/
theorem slotOf_triple_word (base sp ra a0 d0 tw dw : Word) (f0 : Option Bool)
    (hd : 0 < dw.toInt) :
    triple 7 base ra (codeAt base slotOfCode)
      ((.rax ↦ᵣ a0) ** (.rdx ↦ᵣ d0) ** sfIs f0 ** (.rsp ↦ᵣ sp) **
        (.rdi ↦ᵣ tw) ** (.rsi ↦ᵣ dw) ** (sp ↦q ra))
      ((.rax ↦ᵣ slotOfWord tw dw) ** (.rdx ↦ᵣ 0) ** sfIs (some tw.msb) ** (.rsp ↦ᵣ sp + 8) **
        (.rdi ↦ᵣ tw) ** (.rsi ↦ᵣ dw) ** (sp ↦q ra)) := by
  intro R hR s hcode hPR hpc
  simp only [sepConj_assoc] at hPR ⊢
  -- Values read from the state before execution
  have hT := holdsFor_sepConj_right (holdsFor_sepConj_right (holdsFor_sepConj_right
    (holdsFor_sepConj_right hPR)))
  have hrsp : s.regs .rsp = sp := holdsFor_regIs (holdsFor_sepConj_left
    (holdsFor_sepConj_right (holdsFor_sepConj_right (holdsFor_sepConj_right hPR))))
  have hrdi : s.regs .rdi = tw := holdsFor_regIs (holdsFor_sepConj_left hT)
  have hrsi : s.regs .rsi = dw :=
    holdsFor_regIs (holdsFor_sepConj_left (holdsFor_sepConj_right hT))
  have hmem : read64 s.mem sp = ra :=
    holdsFor_memQ (holdsFor_sepConj_left (holdsFor_sepConj_right (holdsFor_sepConj_right hT)))
  -- The code
  have c0 : s.code base = some (.movRR .rax .rdi) :=
    hcode _ _ (by simp [codeAt, slotOfCode])
  have c1 : s.code (base + 3#64) = some .cqo :=
    hcode _ _ (by simp [codeAt, slotOfCode, Instr.size])
  have c2 : s.code (base + 5#64) = some (.idivR .rsi) :=
    hcode _ _ (by simp [codeAt, slotOfCode, Instr.size, BitVec.add_assoc])
  have c3 : s.code (base + 8#64) = some (.xorRR .rdx .rdx) :=
    hcode _ _ (by simp [codeAt, slotOfCode, Instr.size, BitVec.add_assoc])
  have c4 : s.code (base + 11#64) = some (.testRR .rdi .rdi) :=
    hcode _ _ (by simp [codeAt, slotOfCode, Instr.size, BitVec.add_assoc])
  have c5 : s.code (base + 14#64) = some (.cmovsRR .rax .rdx) :=
    hcode _ _ (by simp [codeAt, slotOfCode, Instr.size, BitVec.add_assoc])
  have c6 : s.code (base + 18#64) = some .ret :=
    hcode _ _ (by simp [codeAt, slotOfCode, Instr.size, BitVec.add_assoc])
  -- Execution of the 7 instructions
  have hrun : ∃ s', stepN 7 s = some s' ∧ s'.pc = ra ∧
      s'.regs = (fun r => if r = .rax then slotOfWord tw dw else if r = .rdx then 0
        else if r = .rsp then sp + 8 else s.regs r) ∧
      s'.sf = some tw.msb ∧ s'.mem = s.mem := by
    simp [stepN, step, hpc, c0, c1, c2, c3, c4, c5, c6, Instr.size, BitVec.add_assoc,
      hrdi, hrsi, hrsp, hmem, idiv128_cqo' _ _ hd, slotOfWord]
    funext r
    cases r <;> simp
  obtain ⟨s', hs', hpc', hregs, hsf, hmem'⟩ := hrun
  refine ⟨7, Nat.le_refl _, s', hs', hpc', ?_⟩
  have hR' : ((.rdi ↦ᵣ tw) ** (.rsi ↦ᵣ dw) ** (sp ↦q ra) ** R).pcFree :=
    pcFree_sepConj (pcFree_regIs _ _) (pcFree_sepConj (pcFree_regIs _ _)
      (pcFree_sepConj (pcFree_memQ _ _) hR))
  refine holdsFor_update4 (l1 := .reg .rax) (l2 := .reg .rdx) (l3 := .sf) (l4 := .reg .rsp)
    hR' (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) hPR ?_ ?_ ?_ ?_ ?_
  · simp [State.read, hregs]
  · simp [State.read, hregs]
  · simp [State.read, hsf]
  · simp [State.read, hregs]
  · intro l h1 h2 h3 h4 h5
    cases l with
    | reg r =>
      have e1 : r ≠ .rax := fun e => h1 (by rw [e])
      have e2 : r ≠ .rdx := fun e => h2 (by rw [e])
      have e4 : r ≠ .rsp := fun e => h4 (by rw [e])
      simp [State.read, hregs, e1, e2, e4]
    | sf => exact absurd rfl h3
    | mem a => simp [State.read, hmem']
    | pc => exact absurd rfl h5

/-! ## Main theorem -/

/-- **Correctness of the implementation of `slotOf`** (in separation-logic form: a pair of a
condition on the machine state before execution and a condition on the machine state after it).

For `G : TimeGrid` (whose `slotLen` is positive) and a time `t`, if both `t` and `slotLen` fit in
a signed 64-bit integer, then:

- the value of `slotOf` fits in 64 bits, and
- starting at the head of `slotOfCode` with `t` in `rdi`, `slotLen` in `rsi` and the return address
  `ra` on top of the stack, execution finishes within 7 instructions (without a divide error or
  the like) at the return address `ra`, and at that point the value of `rax` is `G.slotOf t`.

`a0`, `d0` and `f0` are arbitrary values of `rax`, `rdx` and SF before execution. The quantification
over the frame `R` is inside the definition of `triple` (resources not mentioned here are unchanged). -/
theorem slotOf_spec (G : TimeGrid) (t : Consensus.Time)
    (ht : -2 ^ 63 ≤ t ∧ t < 2 ^ 63) (hlen : G.slotLen < 2 ^ 63)
    (base sp ra a0 d0 : Word) (f0 : Option Bool) :
    G.slotOf t < 2 ^ 64 ∧
    triple 7 base ra (codeAt base slotOfCode)
      ((.rax ↦ᵣ a0) ** (.rdx ↦ᵣ d0) ** sfIs f0 ** (.rsp ↦ᵣ sp) **
        (.rdi ↦ᵣ BitVec.ofInt 64 t) ** (.rsi ↦ᵣ BitVec.ofInt 64 G.slotLen) ** (sp ↦q ra))
      ((.rax ↦ᵣ BitVec.ofNat 64 (G.slotOf t)) ** (.rdx ↦ᵣ 0) ** sfIs (some (decide (t < 0))) **
        (.rsp ↦ᵣ sp + 8) **
        (.rdi ↦ᵣ BitVec.ofInt 64 t) ** (.rsi ↦ᵣ BitVec.ofInt 64 G.slotLen) ** (sp ↦q ra)) := by
  have hpos : (0 : Int) < G.slotLen := G.slotLen_pos
  refine ⟨ediv_toNat_lt t G.slotLen ht.2 hpos, ?_⟩
  have ed : (BitVec.ofInt 64 G.slotLen).toInt = G.slotLen :=
    BitVec.toInt_ofInt_eq_self (by decide) (by simp; omega) (by simpa using hlen)
  have et : (BitVec.ofInt 64 t).toInt = t :=
    BitVec.toInt_ofInt_eq_self (by decide) (by simpa using ht.1) (by simpa using ht.2)
  have h := slotOf_triple_word base sp ra a0 d0 (BitVec.ofInt 64 t) (BitVec.ofInt 64 G.slotLen) f0
    (by rw [ed]; exact hpos)
  rw [slotOfWord_ofInt t G.slotLen ht.1 ht.2 hpos hlen, BitVec.msb_eq_toInt, et] at h
  exact h

end GoldilocksAsm
