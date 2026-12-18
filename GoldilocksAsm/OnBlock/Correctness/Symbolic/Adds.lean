module

public import GoldilocksAsm.OnBlock.Correctness.Symbolic.Moves
public import GoldilocksAsm.OnBlock.Correctness.Symbolic.Count
public import GoldilocksAsm.OnBlock.Correctness.Model.Adds
import GoldilocksAsm.Common.Machine.StatusFlags
import Kraken.Tactics
import Kraken.X64.Sep

/-! # The execution of the last part of the block procedure

This file runs the last part of the block procedure, in the program `onBlockProg n δt`
(`OnBlock/Program.lean`), in kraken's x86-64 semantics (`step1`). Nothing in it defines how an
instruction executes.

`onBlock_adds` runs the program from the label `.LblockMoved`, with the pointer to the concrete
state in `rdi` and the pointer to the block argument in `rsi`, and says that the execution reaches
the label `.LblockAdded` with the attestations of the argument added to those of the concrete state
as `addItems` (`OnBlock/Correctness/Model/Adds.lean`) says, when the concrete state has room for
each item at the time it is appended (`Fits`). `onBlock_accepts` runs the program from
`.LblockAdded` back to the caller: the number of blocks is one more (`raiseBlocks`), and `rax` holds
1. Both leave the stack pointer and the callee-saved registers as they were, and of the memory they
change the concrete state only.

The proofs follow the program: the scan of the items of the concrete state for the same attestation
(`has_head`, `has_next`, `has_loop`, `has_item`, with the comparison `same_item_has` of
`OnBlock/Correctness/Symbolic/Count.lean`), the append of an item in the form in which items are
stored (`append_put`), one item of the argument (`add_next`, `add_turn`), and the loop over the
items of the argument (`add_head`, `add_loop`). -/

namespace GoldilocksAsm

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

-- `kstep` unfolds kraken's interpreter by definitional reduction, which nests deeply.
set_option maxRecDepth 100000
-- The same list of rewriting rules is used for every memory access, whichever of them apply.
set_option linter.unusedSimpArgs false

/-- The rewriting rules that bring the address of a memory operand to the form
`register + displacement`. -/
local macro "addrs" : tactic => `(tactic|
  simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
    Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.add_zero,
    show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 32) = 32#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 48) = 48#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 776) = BitVec.ofNat 64 (8 * 97) from rfl])

/-- What the scan of the items of the concrete state leaves as it was, from the state `s` to the
state `st`: what `Preserved` says, and `rcx` and `rdx`. -/
private def Still (s st : MachineData) : Prop :=
  Preserved s st ∧ st.regs.rcx = s.regs.rcx ∧ st.regs.rdx = s.regs.rdx

private theorem Still.refl (s : MachineData) : Still s s := ⟨Preserved.refl s, rfl, rfl⟩

private theorem Still.trans {a b c : MachineData} (h1 : Still a b) (h2 : Still b c) : Still a c :=
  ⟨h1.1.trans h2.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-- What the append of an item leaves as it was: what `Saved` says, and `rcx` and `rdx`. -/
private def Fixed (s st : MachineData) : Prop :=
  Saved s st ∧ st.regs.rcx = s.regs.rcx ∧ st.regs.rdx = s.regs.rdx

private theorem Fixed.trans {a b c : MachineData} (h1 : Fixed a b) (h2 : Fixed b c) : Fixed a c :=
  ⟨h1.1.trans h2.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

private theorem Still.fixed {a b : MachineData} (h : Still a b) : Fixed a b :=
  ⟨h.1.saved, h.2.1, h.2.2⟩

section
variable (n : Nat) {δt : Nat} [WellFormedLayout (onBlockProg n δt)]

/-- Before the loop over the items of the argument: their number goes to `rcx` and the pointer to
the first item to `rdx`. The loop starts there (at `.LblockAdded` when there are none). -/
private theorem add_head (s : MachineData) (A : List UInt8) (q : BitVec 64) (RA : Mem 64 → Prop)
    (hA : 8 * 54 ≤ A.length) (hAl : A.length ≤ 2 ^ 64) (hsi : s.regs.rsi.toBitVec = q)
    (hmA : s.dmem =⋆ Eq (A.At q) ⋆ RA) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧ st.data.regs.rcx.toBitVec = qwordAt A 5 ∧
        st.data.regs.rdx.toBitVec = q + 48#64 ∧
        st.pc = (if qwordAt A 5 = 0#64 then (onBlockProg n δt).toExecutable.addrOf 522
          else (onBlockProg n δt).toExecutable.addrOf 465))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 460⟩ := by
  have same : ∀ (c d : UInt64) (st : StatusFlags),
      Preserved s { s with regs := { s.regs with rcx := c, rdx := d }, status := st } :=
    fun _ _ _ => ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hsi]
    exact qword_sep 5 hmA (by omega) hAl
  case h_len => exact length_qword 5 (by omega)
  kstep 3
  tactic =>
  rename_i v4 st4
  have hv4 : v4 = qwordAt A 5 := by
    simp only [v4, qwordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.and_self]
  have hdx : BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 s.regs.rsi.toNat).toInt +
      BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 48)) = q + 48#64 := by
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      show BitVec.ofInt 64 (Int64.toInt 48) = 48#64 from rfl, BitVec.add_zero]
    rw [hsi]
  by_cases h4 : qwordAt A 5 = 0#64
  · have hz : (v4 == BitVec.zero 64) = true := by rw [hv4, h4]; rfl
    simp only [hz, ↓reduceIte]
    exact Eventually.done _ ⟨same _ _ _, rfl, hdx, (ite_eq_left h4).symm⟩
  · have hz : (v4 == BitVec.zero 64) = false := by rw [hv4]; simpa using h4
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact Eventually.done _ ⟨same _ _ _, rfl, hdx, (ite_eq_right h4).symm⟩

/-- Before the scan of the items of the concrete state: their number goes to `r11`, and the scan
starts at the first item (at `.LblockAppend` when there are none). -/
private theorem has_head (s : MachineData) (X : List UInt8) (p : BitVec 64) (RX : Mem 64 → Prop)
    (hX : 8 ≤ X.length) (hXl : X.length ≤ 2 ^ 64) (hdi : s.regs.rdi.toBitVec = p)
    (hmX : s.dmem =⋆ Eq (X.At p) ⋆ RX) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Still s st.data ∧ st.data.regs.r11.toBitVec = qwordAt X 0 ∧
        st.data.regs.r9.toBitVec = p + 8#64 ∧
        st.pc = (if qwordAt X 0 = 0#64 then (onBlockProg n δt).toExecutable.addrOf 497
          else (onBlockProg n δt).toExecutable.addrOf 470))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 465⟩ := by
  have still : ∀ (r9 r11 : UInt64) (st : StatusFlags),
      Still s { s with regs := { s.regs with r9 := r9, r11 := r11 }, status := st } :=
    fun _ _ _ => ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdi]
    have h := qword_sep 0 hmX (by omega) hXl
    rw [show p + BitVec.ofNat 64 (8 * 0) = p from BitVec.add_zero p] at h
    exact h
  case h_len => exact length_qword 0 (by omega)
  kstep 3
  tactic =>
  rename_i v4 st4
  have hv4 : v4 = qwordAt X 0 := by
    simp only [v4, qwordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.and_self]
  have h9 : BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 s.regs.rdi.toNat).toInt +
      BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 8)) = p + 8#64 := by
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl, BitVec.add_zero]
    rw [hdi]
  by_cases h4 : qwordAt X 0 = 0#64
  · have hz : (v4 == BitVec.zero 64) = true := by rw [hv4, h4]; rfl
    simp only [hz, ↓reduceIte]
    exact Eventually.done _ ⟨still _ _ _, rfl, h9, (ite_eq_left h4).symm⟩
  · have hz : (v4 == BitVec.zero 64) = false := by rw [hv4]; simpa using h4
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact Eventually.done _ ⟨still _ _ _, rfl, h9, (ite_eq_right h4).symm⟩

/-- The end of one turn of the scan of the items of the concrete state: the next item, one fewer
left. -/
private theorem has_next (s : MachineData) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Still s st.data ∧
        st.data.regs.r9.toBitVec = s.regs.r9.toBitVec + 48#64 ∧
        st.data.regs.r11.toBitVec = s.regs.r11.toBitVec - 1#64 ∧
        st.pc = (if s.regs.r11.toBitVec - 1#64 = 0#64
          then (onBlockProg n δt).toExecutable.addrOf 497
          else (onBlockProg n δt).toExecutable.addrOf 470))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 493⟩ := by
  have still : ∀ (r9 r11 : UInt64) (st : StatusFlags),
      Still s { s with regs := { s.regs with r9 := r9, r11 := r11 }, status := st } :=
    fun _ _ _ => ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  sym =>
  kstep 3
  tactic =>
  rename_i k' st1 a' st2
  have hk : k' = s.regs.r9.toBitVec + 48#64 := by
    simp only [k', Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact BitVec.add_comm _ _
  have ha : a' = s.regs.r11.toBitVec - 1#64 := by
    simp only [a', Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  by_cases h0 : s.regs.r11.toBitVec - 1#64 = 0#64
  · have hz : (!a' == BitVec.zero 64) = false := by rw [ha, h0]; rfl
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact Eventually.done _ ⟨still _ _ _, hk, ha, (ite_eq_left h0).symm⟩
  · have hz : (!a' == BitVec.zero 64) = true := by rw [ha]; simpa using h0
    simp only [hz, ↓reduceIte]
    exact Eventually.done _ ⟨still _ _ _, hk, ha, (ite_eq_right h0).symm⟩

/-- The scan of the items of the concrete state, with at least one to look at: it reaches
`.LblockAddNext` when one of the `c` items is the same attestation as the item of the argument at
the quadword `m`, and `.LblockAppend` otherwise, with `r9` past the last item. -/
private theorem has_loop (s : MachineData) (A X : List UInt8) (p q : BitVec 64)
    (RA RX : Mem 64 → Prop) (m c : Nat) (hc : attCount X = c) (hc1 : 1 ≤ c)
    (hA : 8 * (m + 5) + 8 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hX : 8 * (1 + 6 * c) ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (h11 : s.regs.r11.toBitVec = qwordAt X 0) (h9 : s.regs.r9.toBitVec = p + 8#64)
    (hdx : s.regs.rdx.toBitVec = q + BitVec.ofNat 64 (8 * m))
    (hmA : s.dmem =⋆ Eq (A.At q) ⋆ RA) (hmX : s.dmem =⋆ Eq (X.At p) ⋆ RX) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Still s st.data ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 518 ∧
            ∃ i, i < c ∧ SameItem (itemAt A m) (attItem X i)) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 497 ∧
            st.data.regs.r9.toBitVec = p + BitVec.ofNat 64 (8 * (1 + 6 * c)) ∧
            ∀ i, i < c → ¬ SameItem (itemAt A m) (attItem X i))))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 470⟩ := by
  refine tailrec_loop
    (onLoop := fun (k : Nat) st => st.pc = (onBlockProg n δt).toExecutable.addrOf 470 ∧
      Still s st.data ∧ st.data.regs.r11.toBitVec.toNat = k ∧ 1 ≤ k ∧ k ≤ c ∧
      st.data.regs.r9.toBitVec = p + BitVec.ofNat 64 (8 * (1 + 6 * (c - k))) ∧
      ∀ i, i < c - k → ¬ SameItem (itemAt A m) (attItem X i))
    (onExit := fun _ st => Still s st.data ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 518 ∧
            ∃ i, i < c ∧ SameItem (itemAt A m) (attItem X i)) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 497 ∧
            st.data.regs.r9.toBitVec = p + BitVec.ofNat 64 (8 * (1 + 6 * c)) ∧
            ∀ i, i < c → ¬ SameItem (itemAt A m) (attItem X i))))
    (· < ·) Nat.lt_wfRel.wf c ?_ ?_ (fun _ h => h)
  · exact ⟨rfl, Still.refl s, by rw [h11]; exact hc, hc1, Nat.le_refl c,
      by rw [h9, Nat.sub_self], fun i hi => absurd hi (by omega)⟩
  · rintro k ⟨st, pc⟩ ⟨hpc, hk, h11', hk1, hkc, h9', hsc⟩
    dsimp only at hpc hk h11' h9'
    subst hpc
    have hmA0 : st.dmem =⋆ Eq (A.At q) ⋆ RA := by rw [hk.1.2.2.2.1]; exact hmA
    have hmX0 : st.dmem =⋆ Eq (X.At p) ⋆ RX := by rw [hk.1.2.2.2.1]; exact hmX
    have hdx0 : st.regs.rdx.toBitVec = q + BitVec.ofNat 64 (8 * m) := by rw [hk.2.2]; exact hdx
    refine eventually_trans _ _ _ _
      (same_item_has n st A X q p RA RX m (1 + 6 * (c - k)) hA hAl (by omega) hXl
        hdx0 h9' hmA0 hmX0) ?_
    rintro ⟨st1, pc1⟩ ⟨hk1', h91, h111, (⟨hpc1, hsame⟩ | ⟨hpc1, hno⟩)⟩
    · exact .done _ (.break ⟨hk.trans ⟨hk1'.1, hk1'.2.1, hk1'.2.2.1⟩,
        .inl ⟨hpc1, c - k, by omega, hsame⟩⟩)
    · dsimp only at h91 h111 hpc1
      subst hpc1
      refine eventually_weaken _ _ _ _ ?_ (has_next n st1)
      rintro ⟨st2, pc2⟩ ⟨hk2, h92, h112, hpc2⟩
      dsimp only at hk2 h92 h112 hpc2
      rw [h111] at h112 hpc2
      rw [h91] at h92
      have hsc' : ∀ i, i < c - k + 1 → ¬ SameItem (itemAt A m) (attItem X i) := by
        intro i hi
        by_cases h : i < c - k
        · exact hsc i h
        · have : i = c - k := by omega
          subst this
          exact hno
      have h93 : st2.regs.r9.toBitVec = p + BitVec.ofNat 64 (8 * (1 + 6 * (c - k + 1))) := by
        rw [h92, h9', BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
      have h113 : st2.regs.r11.toBitVec.toNat = k - 1 := by
        rw [h112, BitVec.toNat_sub, h11']
        have := st.regs.r11.toBitVec.isLt
        simp only [show (1#64).toNat = 1 from rfl]
        omega
      have hkk := (hk.trans ⟨hk1'.1, hk1'.2.1, hk1'.2.2.1⟩).trans hk2
      by_cases hz : k = 1
      · have h0 : st.regs.r11.toBitVec - 1#64 = 0#64 := by
          apply BitVec.eq_of_toNat_eq
          rw [← h112, h113, hz]; rfl
        rw [ite_eq_left h0] at hpc2
        refine .break ⟨hkk, .inr ⟨hpc2, ?_, fun i hi => hsc' i (by omega)⟩⟩
        rw [h93]; congr 3; omega
      · have h0 : ¬ st.regs.r11.toBitVec - 1#64 = 0#64 := by
          intro h
          have := congrArg BitVec.toNat h
          rw [← h112, h113] at this
          simp at this; omega
        rw [ite_eq_right h0] at hpc2
        refine .loop (k - 1) ⟨hpc2, hkk, h113, by omega, by omega, ?_, ?_⟩
          (by omega) (fun _ h => h)
        · rw [h93]; congr 3; omega
        · intro i hi; exact hsc' i (by omega)

/-- The scan for one item of the argument, at its quadword `m`: the execution reaches
`.LblockAddNext` when the concrete state has the same attestation (`HasItem`), and `.LblockAppend`
otherwise, with `r9` past the last item of the concrete state. -/
private theorem has_item (s : MachineData) (A X : List UInt8) (p q : BitVec 64)
    (RA RX : Mem 64 → Prop) (m : Nat) (hA : 8 * (m + 5) + 8 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hX : 8 * 97 ≤ X.length) (hXl : X.length ≤ 2 ^ 64) (hcX : attCount X ≤ attCapacity)
    (hdi : s.regs.rdi.toBitVec = p) (hdx : s.regs.rdx.toBitVec = q + BitVec.ofNat 64 (8 * m))
    (hmA : s.dmem =⋆ Eq (A.At q) ⋆ RA) (hmX : s.dmem =⋆ Eq (X.At p) ⋆ RX) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Still s st.data ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 518 ∧ HasItem X (itemAt A m)) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 497 ∧
            st.data.regs.r9.toBitVec = p + BitVec.ofNat 64 (8 * (1 + 6 * attCount X)) ∧
            ¬ HasItem X (itemAt A m))))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 465⟩ := by
  have hcap : attCapacity = 16 := rfl
  refine eventually_trans _ _ _ _ (has_head n s X p RX (by omega) hXl hdi hmX) ?_
  rintro ⟨s1, pc1⟩ ⟨hk1, h111, h91, hpc1⟩
  dsimp only at hk1 h111 h91 hpc1
  subst hpc1
  by_cases h0 : qwordAt X 0 = 0#64
  · rw [ite_eq_left h0]
    have hz : attCount X = 0 := by unfold attCount; rw [h0]; rfl
    refine .done _ ⟨hk1, .inr ⟨rfl, by rw [h91, hz], ?_⟩⟩
    rintro ⟨i, hi, -⟩
    omega
  · rw [ite_eq_right h0]
    have hc1 : 1 ≤ attCount X := by
      rcases Nat.eq_zero_or_pos (qwordAt X 0).toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [h]; rfl)) h0
      · exact h
    refine eventually_weaken _ _ _ _ ?_
      (has_loop n s1 A X p q RA RX m (attCount X) rfl hc1 hA hAl (by omega) hXl h111 h91
        (by rw [hk1.2.2]; exact hdx) (by rw [hk1.1.2.2.2.1]; exact hmA)
        (by rw [hk1.1.2.2.2.1]; exact hmX))
    rintro ⟨s2, pc2⟩ ⟨hk2, (⟨hpc2, i, hi, hsame⟩ | ⟨hpc2, h92, hno⟩)⟩
    · exact ⟨hk1.trans hk2, .inl ⟨hpc2, i, hi, hsame⟩⟩
    · exact ⟨hk1.trans hk2, .inr ⟨hpc2, h92, fun ⟨i, hi, h⟩ => hno i hi h⟩⟩

/-- The end of one turn of the loop over the items of the argument: the next item, one fewer
left. -/
private theorem add_next (s : MachineData) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧
        st.data.regs.rdx.toBitVec = s.regs.rdx.toBitVec + 48#64 ∧
        st.data.regs.rcx.toBitVec = s.regs.rcx.toBitVec - 1#64 ∧
        st.pc = (if s.regs.rcx.toBitVec - 1#64 = 0#64
          then (onBlockProg n δt).toExecutable.addrOf 522
          else (onBlockProg n δt).toExecutable.addrOf 465))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 518⟩ := by
  have same : ∀ (c d : UInt64) (st : StatusFlags),
      Preserved s { s with regs := { s.regs with rcx := c, rdx := d }, status := st } :=
    fun _ _ _ => ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  sym =>
  kstep 3
  tactic =>
  rename_i k' st1 a' st2
  have hk : k' = s.regs.rdx.toBitVec + 48#64 := by
    simp only [k', Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact BitVec.add_comm _ _
  have ha : a' = s.regs.rcx.toBitVec - 1#64 := by
    simp only [a', Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  by_cases h0 : s.regs.rcx.toBitVec - 1#64 = 0#64
  · have hz : (!a' == BitVec.zero 64) = false := by rw [ha, h0]; rfl
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact Eventually.done _ ⟨same _ _ _, hk, ha, (ite_eq_left h0).symm⟩
  · have hz : (!a' == BitVec.zero 64) = true := by rw [ha]; simpa using h0
    simp only [hz, ↓reduceIte]
    exact Eventually.done _ ⟨same _ _ _, hk, ha, (ite_eq_right h0).symm⟩

set_option maxHeartbeats 1600000 in
/-- The first four quadwords of the append of an item: `val`, `h`, `T` and the two low bits of the
flags of the item of the argument `A` that `rdx` points to, at the quadword `m`, are written at the
quadword `j` of the concrete state `X`, which `r9` points to. The two low bits of the flags stay in
`rax`. -/
private theorem append_val (s : MachineData) (A X : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (m j : Nat) (hA : 8 * (m + 5) + 8 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hX : 8 * (j + 6) ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (hdx : s.regs.rdx.toBitVec = q + BitVec.ofNat 64 (8 * m))
    (h9 : s.regs.r9.toBitVec = p + BitVec.ofNat 64 (8 * j))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ (Eq (A.At q) ⋆ R)) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Fixed s st.data ∧ st.data.regs.r9 = s.regs.r9 ∧
        st.data.regs.rax.toBitVec = qwordAt A (m + 3) &&& 3#64 ∧
        (st.data.dmem =⋆ Eq ((setQword (setQword (setQword (setQword X j (qwordAt A m)) (j + 1)
          (qwordAt A (m + 1))) (j + 2) (qwordAt A (m + 2))) (j + 3)
          (qwordAt A (m + 3) &&& 3#64)).At p) ⋆ (Eq (A.At q) ⋆ R)) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 507)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 497⟩ := by
  have hmX : Holds s.dmem X p (Eq (A.At q) ⋆ R) (j + 6) := ⟨hm, hX, hXl⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    try simp only [hdx, h9]
    exact qword_sep m (swap hmX.1) (by omega) hAl
  case h_len => exact length_qword m (by omega)
  kstep 1
  case h_mem => tactic =>
    addrs
    try simp only [hdx, h9]
    exact Holds.qword hmX j (by omega)
  case h_len => exact Holds.len hmX j (by omega)
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    try simp only [hdx, h9]
    try simp only [item_addrs p j, item_addrs q m]
    exact qword_sep (m + 1) (swap (Holds.store hmX j (qwordAt A m) (by omega)).1) (by omega) hAl
  case h_len => exact length_qword (m + 1) (by omega)
  kstep 1
  case h_mem => tactic =>
    addrs
    try simp only [hdx, h9]
    try simp only [item_addrs p j, item_addrs q m]
    exact Holds.qword (Holds.store hmX j (qwordAt A m) (by omega)) (j + 1) (by omega)
  case h_len => exact Holds.len (Holds.store hmX j (qwordAt A m) (by omega)) (j + 1) (by omega)
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    try simp only [hdx, h9]
    try simp only [item_addrs p j, item_addrs q m]
    exact qword_sep (m + 2) (swap (Holds.store (Holds.store hmX j (qwordAt A m) (by omega)) (j + 1)
      (qwordAt A (m + 1)) (by omega)).1) (by omega) hAl
  case h_len => exact length_qword (m + 2) (by omega)
  kstep 1
  case h_mem => tactic =>
    addrs
    try simp only [hdx, h9]
    try simp only [item_addrs p j, item_addrs q m]
    exact Holds.qword (Holds.store (Holds.store hmX j (qwordAt A m) (by omega)) (j + 1)
      (qwordAt A (m + 1)) (by omega)) (j + 2) (by omega)
  case h_len =>
    exact Holds.len (Holds.store (Holds.store hmX j (qwordAt A m) (by omega)) (j + 1)
      (qwordAt A (m + 1)) (by omega)) (j + 2) (by omega)
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    try simp only [hdx, h9]
    try simp only [item_addrs p j, item_addrs q m]
    exact qword_sep (m + 3) (swap (Holds.store (Holds.store (Holds.store hmX j (qwordAt A m)
      (by omega)) (j + 1) (qwordAt A (m + 1)) (by omega)) (j + 2) (qwordAt A (m + 2))
      (by omega)).1) (by omega) hAl
  case h_len => exact length_qword (m + 3) (by omega)
  kstep 1
  tactic =>
  rename_i t af
  have ht : t = qwordAt A (m + 3) &&& 3#64 := by
    simp only [t, qwordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value t
  subst ht
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    try simp only [hdx, h9]
    try simp only [item_addrs p j, item_addrs q m]
    exact Holds.qword (Holds.store (Holds.store (Holds.store hmX j (qwordAt A m) (by omega)) (j + 1)
      (qwordAt A (m + 1)) (by omega)) (j + 2) (qwordAt A (m + 2)) (by omega)) (j + 3) (by omega)
  case h_len =>
    exact Holds.len (Holds.store (Holds.store (Holds.store hmX j (qwordAt A m) (by omega)) (j + 1)
      (qwordAt A (m + 1)) (by omega)) (j + 2) (qwordAt A (m + 2)) (by omega)) (j + 3) (by omega)
  tactic =>
  sym =>
  kstep 0
  tactic =>
  refine Eventually.done _ ⟨⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl⟩,
    rfl, rfl, ?_, rfl⟩
  addrs
  try simp only [hdx, h9]
  try simp only [item_addrs p j, item_addrs q m]
  exact (Holds.store (Holds.store (Holds.store (Holds.store hmX j (qwordAt A m) (by omega)) (j + 1)
    (qwordAt A (m + 1)) (by omega)) (j + 2) (qwordAt A (m + 2)) (by omega)) (j + 3)
    (qwordAt A (m + 3) &&& 3#64) (by omega)).1

set_option maxHeartbeats 1600000 in
/-- The rest of the append of an item, in memory that holds the bytes `Y`: the finality pair of the
item of the argument `A` that `rdx` points to, at the quadword `m`, is written at the quadwords `j +
4` and `j + 5`, as two zeros when the flags `f`, whose two low bits are in `rax`, say there is no
pair (`npair`), and the number of attestations goes up by one. -/
private theorem append_pair (s : MachineData) (A Y : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (m j : Nat) (f : BitVec 64) (hA : 8 * (m + 5) + 8 ≤ A.length)
    (hAl : A.length ≤ 2 ^ 64) (hY : 8 * (j + 6) ≤ Y.length) (hYl : Y.length ≤ 2 ^ 64)
    (hdi : s.regs.rdi.toBitVec = p) (hdx : s.regs.rdx.toBitVec = q + BitVec.ofNat 64 (8 * m))
    (h9 : s.regs.r9.toBitVec = p + BitVec.ofNat 64 (8 * j))
    (hax : s.regs.rax.toBitVec = f &&& 3#64)
    (hm : s.dmem =⋆ Eq (Y.At p) ⋆ (Eq (A.At q) ⋆ R)) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Fixed s st.data ∧
        (st.data.dmem =⋆ Eq ((setQword (setQword (setQword Y (j + 4) (npair f (qwordAt A (m + 4))))
          (j + 5) (npair f (qwordAt A (m + 5)))) 0
          (qwordAt (setQword (setQword Y (j + 4) (npair f (qwordAt A (m + 4))))
            (j + 5) (npair f (qwordAt A (m + 5)))) 0 + 1#64)).At p) ⋆ (Eq (A.At q) ⋆ R)) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 518)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 507⟩ := by
  have hmY : Holds s.dmem Y p (Eq (A.At q) ⋆ R) (j + 6) := ⟨hm, hY, hYl⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    try simp only [hdx, h9, hdi]
    try simp only [item_addrs p j, item_addrs q m]
    exact qword_sep (m + 4) (swap hmY.1) (by omega) hAl
  case h_len => exact length_qword (m + 4) (by omega)
  kstep 1
  case h_mem => tactic =>
    addrs
    try simp only [hdx, h9, hdi]
    try simp only [item_addrs p j, item_addrs q m]
    exact qword_sep (m + 5) (swap hmY.1) (by omega) hAl
  case h_len => exact length_qword (m + 5) (by omega)
  kstep 4
  tactic =>
  rename_i x af1 tt af2 v10 v8
  have h10 : v10 = npair f (qwordAt A (m + 4)) := by
    simp only [v10, tt, x, npair, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.xor_self, beq_iff_eq, BitVec.ofNat_uInt64ToNat, hax]
    rfl
  have h8 : v8 = npair f (qwordAt A (m + 5)) := by
    simp only [v8, tt, x, npair, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.xor_self, beq_iff_eq, BitVec.ofNat_uInt64ToNat, hax]
    rfl
  clear_value v10 v8
  clear_value x tt
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    try simp only [hdx, h9, hdi]
    try simp only [item_addrs p j, item_addrs q m]
    exact Holds.qword hmY (j + 4) (by omega)
  case h_len => exact Holds.len hmY (j + 4) (by omega)
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    try simp only [hdx, h9, hdi]
    try simp only [item_addrs p j, item_addrs q m]
    exact Holds.qword (Holds.store hmY (j + 4) v10 (by omega)) (j + 5) (by omega)
  case h_len => exact Holds.len (Holds.store hmY (j + 4) v10 (by omega)) (j + 5) (by omega)
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    try simp only [hdx, h9, hdi]
    try simp only [item_addrs p j, item_addrs q m]
    exact Holds.qword0 (Holds.store (Holds.store hmY (j + 4) v10 (by omega)) (j + 5) v8
      (by omega)) (by omega)
  case h_len =>
    exact Holds.len (Holds.store (Holds.store hmY (j + 4) v10 (by omega)) (j + 5) v8
      (by omega)) 0 (by omega)
  kstep 2
  case h_mem => tactic =>
    addrs
    try simp only [hdx, h9, hdi]
    try simp only [item_addrs p j, item_addrs q m]
    exact Holds.qword0 (Holds.store (Holds.store hmY (j + 4) v10 (by omega)) (j + 5) v8
      (by omega)) (by omega)
  case h_len =>
    exact Holds.len (Holds.store (Holds.store hmY (j + 4) v10 (by omega)) (j + 5) v8
      (by omega)) 0 (by omega)
  kstep 0
  tactic =>
  rename_i c1 st1
  have hc1 : c1 = qwordAt (setQword (setQword Y (j + 4) v10) (j + 5) v8) 0 + 1#64 := by
    simp only [c1, qwordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, Nat.mul_zero]
    rfl
  refine Eventually.done _ ⟨⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
    rfl, rfl⟩, ?_, rfl⟩
  addrs
  try simp only [hdx, h9, hdi]
  try simp only [item_addrs p j, item_addrs q m]
  rw [hc1]
  subst h10 h8
  exact (Holds.store0 (Holds.store
    (Holds.store hmY (j + 4) (npair f (qwordAt A (m + 4))) (by omega)) (j + 5)
    (npair f (qwordAt A (m + 5))) (by omega)) _ (by omega)).1

/-- The append of an item: the item of the argument `A` that `rdx` points to, at the quadword `m`,
is written in the form in which items are stored (`Item.norm`) at the quadword `j` of the concrete
state `X`, which `r9` points to, and the number of attestations goes up by one. -/
private theorem append_put (s : MachineData) (A X : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (m j : Nat) (hA : 8 * (m + 5) + 8 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hX : 8 * (j + 6) ≤ X.length) (hXl : X.length ≤ 2 ^ 64) (hj : 1 ≤ j)
    (hdi : s.regs.rdi.toBitVec = p) (hdx : s.regs.rdx.toBitVec = q + BitVec.ofNat 64 (8 * m))
    (h9 : s.regs.r9.toBitVec = p + BitVec.ofNat 64 (8 * j))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ (Eq (A.At q) ⋆ R)) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Fixed s st.data ∧
        (st.data.dmem =⋆ Eq ((setQword (putItem X j (itemAt A m).norm) 0
          (qwordAt X 0 + 1#64)).At p) ⋆ (Eq (A.At q) ⋆ R)) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 518)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 497⟩ := by
  have e0 : qwordAt (putItem X j (itemAt A m).norm) 0 = qwordAt X 0 :=
    qwordAt_putItem_ne _ (by omega) (Or.inl (by omega))
  have L1 : (setQword X j (qwordAt A m)).length = X.length := length_setQword _ (by omega)
  have L2 : (setQword (setQword X j (qwordAt A m)) (j + 1)
    (qwordAt A (m + 1))).length = X.length := by
    rw [length_setQword _ (by omega), L1]
  have L3 : (setQword (setQword (setQword X j (qwordAt A m)) (j + 1) (qwordAt A (m + 1))) (j + 2)
      (qwordAt A (m + 2))).length = X.length := by
    rw [length_setQword _ (by omega), L2]
  have L4 : (setQword (setQword (setQword (setQword X j (qwordAt A m)) (j + 1) (qwordAt A (m + 1)))
      (j + 2) (qwordAt A (m + 2))) (j + 3) (qwordAt A (m + 3) &&& 3#64)).length = X.length := by
    rw [length_setQword _ (by omega), L3]
  refine eventually_trans _ _ _ _ (append_val n s A X p q R m j hA hAl hX hXl hdx h9 hm) ?_
  rintro ⟨s1, pc1⟩ ⟨hf1, h91, hax1, hm1, hpc1⟩
  dsimp only at hf1 h91 hax1 hm1 hpc1
  subst hpc1
  refine eventually_weaken _ _ _ _ ?_
    (append_pair n s1 A _ p q R m j (qwordAt A (m + 3)) hA hAl (by omega) (by omega)
      (by rw [hf1.1.2.2.2.1]; exact hdi) (by rw [hf1.2.2]; exact hdx) (by rw [h91]; exact h9)
      hax1 hm1)
  rintro ⟨s2, pc2⟩ ⟨hf2, hm2, hpc2⟩
  refine ⟨hf1.trans hf2, ?_, hpc2⟩
  have e : setQword (putItem X j (itemAt A m).norm) 0 (qwordAt X 0 + 1#64) =
      setQword (putItem X j (itemAt A m).norm) 0
        (qwordAt (putItem X j (itemAt A m).norm) 0 + 1#64) := by rw [e0]
  rw [e]
  exact hm2

/-- One turn of the loop over the items of the argument: the item at index `k` is added to the
concrete state `X` (`addItem`). -/
private theorem add_turn (s : MachineData) (A X : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (k : Nat) (hk8 : k < 8) (hA : 8 * 54 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hX : X.length = stateBytes) (hroom : ¬ HasItem X (argItem A k) → attCount X < attCapacity)
    (hcX : attCount X ≤ attCapacity) (hdi : s.regs.rdi.toBitVec = p)
    (hdx : s.regs.rdx.toBitVec = q + BitVec.ofNat 64 (8 * (6 + 6 * k)))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ (Eq (A.At q) ⋆ R)) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Saved s st.data ∧
        st.data.regs.rdx.toBitVec = q + BitVec.ofNat 64 (8 * (6 + 6 * (k + 1))) ∧
        st.data.regs.rcx.toBitVec = s.regs.rcx.toBitVec - 1#64 ∧
        (st.data.dmem =⋆ Eq ((addItem X (argItem A k)).At p) ⋆ (Eq (A.At q) ⋆ R)) ∧
        st.pc = (if s.regs.rcx.toBitVec - 1#64 = 0#64
          then (onBlockProg n δt).toExecutable.addrOf 522
          else (onBlockProg n δt).toExecutable.addrOf 465))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 465⟩ := by
  have hrb : stateBytes = 6310912 := rfl
  have hcap : attCapacity = 16 := rfl
  -- from `.LblockAddNext`, with the item added
  have next : ∀ s1 : MachineData, Fixed s s1 →
      (s1.dmem =⋆ Eq ((addItem X (argItem A k)).At p) ⋆ (Eq (A.At q) ⋆ R)) →
      Eventually (step1 (onBlockProg n δt).toExecutable)
        (fun st => Saved s st.data ∧
          st.data.regs.rdx.toBitVec = q + BitVec.ofNat 64 (8 * (6 + 6 * (k + 1))) ∧
          st.data.regs.rcx.toBitVec = s.regs.rcx.toBitVec - 1#64 ∧
          (st.data.dmem =⋆ Eq ((addItem X (argItem A k)).At p) ⋆ (Eq (A.At q) ⋆ R)) ∧
          st.pc = (if s.regs.rcx.toBitVec - 1#64 = 0#64
            then (onBlockProg n δt).toExecutable.addrOf 522
            else (onBlockProg n δt).toExecutable.addrOf 465))
        ⟨s1, (onBlockProg n δt).toExecutable.addrOf 518⟩ := by
    intro s1 hf1 hm1
    refine eventually_weaken _ _ _ _ ?_ (add_next n s1)
    rintro ⟨s2, pc2⟩ ⟨hp2, hdx2, hcx2, hpc2⟩
    dsimp only at hp2 hdx2 hcx2 hpc2
    rw [hf1.2.1] at hcx2 hpc2
    refine ⟨hf1.1.trans hp2.saved, ?_, hcx2, by rw [hp2.2.2.2.1]; exact hm1, hpc2⟩
    rw [hdx2, hf1.2.2, hdx, add_qwords q _ 6]
    congr 3
  refine eventually_trans _ _ _ _
    (has_item n s A X p q _ _ (6 + 6 * k) (by omega) hAl (by omega) (by omega) hcX hdi hdx
      (swap hm) hm) ?_
  rintro ⟨s1, pc1⟩ ⟨hs1, (⟨hpc1, hheld⟩ | ⟨hpc1, h91, hno⟩)⟩
  · dsimp only at hpc1
    subst hpc1
    have e : addItem X (argItem A k) = X := ite_eq_left hheld
    refine next s1 hs1.fixed ?_
    rw [hs1.1.2.2.2.1, e]; exact hm
  · dsimp only at hpc1 h91
    subst hpc1
    have hc := hroom hno
    have e : addItem X (argItem A k) = appendAtt X (argItem A k).norm := ite_eq_right hno
    refine eventually_trans _ _ _ _
      (append_put n s1 A X p q R (6 + 6 * k) (1 + 6 * attCount X) (by omega) hAl (by omega)
        (by omega) (by omega) (by rw [hs1.1.2.2.2.2.1]; exact hdi) (by rw [hs1.2.2]; exact hdx) h91
        (by rw [hs1.1.2.2.2.1]; exact hm)) ?_
    rintro ⟨s2, pc2⟩ ⟨hf2, hm2, hpc2⟩
    dsimp only at hf2 hm2 hpc2
    subst hpc2
    refine next s2 (hs1.fixed.trans hf2) ?_
    rw [e]; exact hm2

/-- The loop over the items of the argument, with at least one to add: at `.LblockAdded` the
concrete state holds the attestations of the argument too. -/
private theorem add_loop (s : MachineData) (A X : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (c : Nat) (hc : argCount A = c) (hc1 : 1 ≤ c) (hc8 : c ≤ 8)
    (hA : 8 * 54 ≤ A.length) (hAl : A.length ≤ 2 ^ 64) (hX : X.length = stateBytes)
    (hcX : attCount X ≤ attCapacity) (hf : Fits A X) (hdi : s.regs.rdi.toBitVec = p)
    (hcx : s.regs.rcx.toBitVec = qwordAt A 5) (hdx : s.regs.rdx.toBitVec = q + 48#64)
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ (Eq (A.At q) ⋆ R)) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Saved s st.data ∧
        (st.data.dmem =⋆ Eq ((addItems A X c).At p) ⋆ (Eq (A.At q) ⋆ R)) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 522)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 465⟩ := by
  refine tailrec_loop
    (onLoop := fun (k : Nat) st => st.pc = (onBlockProg n δt).toExecutable.addrOf 465 ∧
      Saved s st.data ∧ st.data.regs.rcx.toBitVec.toNat = k ∧ 1 ≤ k ∧ k ≤ c ∧
      st.data.regs.rdx.toBitVec = q + BitVec.ofNat 64 (8 * (6 + 6 * (c - k))) ∧
      (st.data.dmem =⋆ Eq ((addItems A X (c - k)).At p) ⋆ (Eq (A.At q) ⋆ R)))
    (onExit := fun _ st => Saved s st.data ∧
        (st.data.dmem =⋆ Eq ((addItems A X c).At p) ⋆ (Eq (A.At q) ⋆ R)) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 522)
    (· < ·) Nat.lt_wfRel.wf c ?_ ?_ (fun _ h => h)
  · exact ⟨rfl, Saved.refl s, by rw [hcx]; exact hc, hc1, Nat.le_refl c,
      by rw [hdx, Nat.sub_self], by rw [Nat.sub_self]; exact hm⟩
  · rintro k ⟨st, pc⟩ ⟨hpc, hk, hcx', hk1, hkc, hdx', hm'⟩
    dsimp only at hpc hk hcx' hdx' hm'
    subst hpc
    refine eventually_weaken _ _ _ _ ?_
      (add_turn n st A (addItems A X (c - k)) p q R (c - k) (by omega) hA hAl
        (length_addItems hX hf (c - k) (by omega)) (hf (c - k) (by omega))
        (attCount_addItems_le hX hcX hf (c - k) (by omega))
        (by rw [hk.2.2.2.1]; exact hdi) hdx' hm')
    rintro ⟨st2, pc2⟩ ⟨hk2, hdx2, hcx2, hm2, hpc2⟩
    dsimp only at hk2 hdx2 hcx2 hm2 hpc2
    have hcx3 : st2.regs.rcx.toBitVec.toNat = k - 1 := by
      rw [hcx2, BitVec.toNat_sub, hcx']
      have := st.regs.rcx.toBitVec.isLt
      simp only [show (1#64).toNat = 1 from rfl]
      omega
    have hkk := hk.trans hk2
    have hm3 : st2.dmem =⋆ Eq ((addItems A X (c - k + 1)).At p) ⋆ (Eq (A.At q) ⋆ R) := hm2
    by_cases hz : k = 1
    · have h0 : st.regs.rcx.toBitVec - 1#64 = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [← hcx2, hcx3, hz]; rfl
      rw [ite_eq_left h0] at hpc2
      have e : c - k + 1 = c := by omega
      rw [e] at hm3
      exact .break ⟨hkk, hm3, hpc2⟩
    · have h0 : ¬ st.regs.rcx.toBitVec - 1#64 = 0#64 := by
        intro h
        have := congrArg BitVec.toNat h
        rw [← hcx2, hcx3] at this
        simp at this; omega
      rw [ite_eq_right h0] at hpc2
      have e : c - k + 1 = c - (k - 1) := by omega
      rw [e] at hm3
      refine .loop (k - 1) ⟨hpc2, hkk, hcx3, by omega, by omega, ?_, hm3⟩
        (by omega) (fun _ h => h)
      rw [hdx2]; congr 3; omega

/-- **The attestations of the block, added by the block procedure.** From the label `.LblockMoved`,
with the pointer `p` to the concrete state `X` in `rdi` and the pointer `q` to the block argument
`A` in `rsi`, when the concrete state has room for each item at the time it is appended (`Fits`),
every execution in kraken's semantics reaches the label `.LblockAdded` with the concrete state
holding the attestations of the argument too (`addItems`, `OnBlock/Correctness/Model/Adds.lean`).
The stack pointer, the callee-saved registers and the two pointers (`Saved`) are then as they were,
and of the memory only the concrete state is changed. -/
public theorem onBlock_adds (s : MachineData) (A X : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (hA : 8 * 54 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hX : X.length = stateBytes) (hcX : attCount X ≤ attCapacity)
    (hcA : argCount A ≤ blockAttCapacity) (hf : Fits A X)
    (hdi : s.regs.rdi.toBitVec = p) (hsi : s.regs.rsi.toBitVec = q)
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ (Eq (A.At q) ⋆ R)) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Saved s st.data ∧
        (st.data.dmem =⋆ Eq ((addItems A X (argCount A)).At p) ⋆ (Eq (A.At q) ⋆ R)) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 522)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 460⟩ := by
  have hcap : blockAttCapacity = 8 := rfl
  have hcnt : argCount A = (qwordAt A 5).toNat := rfl
  refine eventually_trans _ _ _ _ (add_head n s A q _ hA hAl hsi (swap hm)) ?_
  rintro ⟨s1, pc1⟩ ⟨hp1, hcx1, hdx1, hpc1⟩
  dsimp only at hp1 hcx1 hdx1 hpc1
  subst hpc1
  have hm1 : s1.dmem =⋆ Eq (X.At p) ⋆ (Eq (A.At q) ⋆ R) := by rw [hp1.2.2.2.1]; exact hm
  by_cases h0 : qwordAt A 5 = 0#64
  · rw [ite_eq_left h0]
    have hz : argCount A = 0 := by rw [hcnt, h0]; rfl
    refine .done _ ⟨hp1.saved, ?_, rfl⟩
    rw [hz]; exact hm1
  · rw [ite_eq_right h0]
    have hc1 : 1 ≤ argCount A := by
      rcases Nat.eq_zero_or_pos (qwordAt A 5).toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [h]; rfl)) h0
      · exact h
    refine eventually_weaken _ _ _ _ ?_
      (add_loop n s1 A X p q R (argCount A) rfl hc1 (by omega) hA hAl hX hcX hf
        (by rw [hp1.2.2.2.2.1]; exact hdi) hcx1 hdx1 hm1)
    rintro ⟨s2, pc2⟩ ⟨hs2, hm2, hpc2⟩
    exact ⟨hp1.saved.trans hs2, hm2, hpc2⟩

/-- The number of blocks goes up by one, and 1 goes to `rax`. -/
private theorem accept_put (s : MachineData) (X : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (hX : 8 * 98 ≤ X.length) (hXl : X.length ≤ 2 ^ 64) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Saved s st.data ∧ st.data.regs.rax.toBitVec = 1#64 ∧
        (st.data.dmem =⋆ Eq ((raiseBlocks X).At p) ⋆ R) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 527)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 522⟩ := by
  have hmX : Holds s.dmem X p R 98 := ⟨hm, hX, hXl⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdi]
    exact Holds.qword hmX 97 (by omega)
  case h_len => exact Holds.len hmX 97 (by omega)
  kstep 2
  case h_mem => tactic =>
    addrs
    rw [hdi]
    exact Holds.qword hmX 97 (by omega)
  case h_len => exact Holds.len hmX 97 (by omega)
  tactic =>
  sym =>
  kstep 1
  kstep 0
  tactic =>
  rename_i c1 st1
  have hc1 : c1 = qwordAt X 97 + 1#64 := by
    simp only [c1, qwordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  refine Eventually.done _ ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, ?_, rfl⟩
  addrs
  rw [hdi, hc1]
  exact (Holds.store hmX 97 (qwordAt X 97 + 1#64) (by omega)).1

/-- The return: from the `ret` of the accepted block back to the caller. -/
private theorem ret_accept (s : MachineData) (ra : Int64) (Y : Mem 64 → Prop)
    (hmem : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ Y) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => st.pc = ra ∧ st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8 ∧
        st.data.df = s.df ∧
        SavedRegs s st.data ∧ st.data.dmem = s.dmem ∧ st.data.regs.rax = s.regs.rax)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 527⟩ := by
  sym => kstep 1; tactic =>
  refine Eventually.done _ ⟨?_, ?_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })

/-- **The acceptance of the block procedure.** From the label `.LblockAdded`, with the pointer `p`
to the concrete state `X` in `rdi`, every execution in kraken's semantics returns to the caller with
the number of blocks of the concrete state one more (`raiseBlocks`,
`OnBlock/Correctness/Model/Adds.lean`) and 1 in `rax`. The callee-saved registers are as they were,
and of the memory only the concrete state is changed.
-/
public theorem onBlock_accepts (s : MachineData) (ra : Int64) (X : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hX : X.length = stateBytes) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ R)) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => st.pc = ra ∧ st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8 ∧
        st.data.df = s.df ∧
        SavedRegs s st.data ∧
        (st.data.dmem =⋆ Eq ((raiseBlocks X).At p) ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ R)) ∧
        st.data.regs.rax.toBitVec = 1#64)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 522⟩ := by
  have hrb : stateBytes = 6310912 := rfl
  refine eventually_trans _ _ _ _ (accept_put n s X p _ (by omega) (by omega) hdi hm) ?_
  rintro ⟨s1, pc1⟩ ⟨hs1, hax1, hm1, hpc1⟩
  dsimp only at hs1 hax1 hm1 hpc1
  subst hpc1
  refine eventually_weaken _ _ _ _ ?_
    (ret_accept n s1 ra _ (by rw [hs1.1]; exact swap hm1))
  rintro ⟨s2, pc2⟩ ⟨hpc2, hsp2, hdf2, hsv2, hd2, hax2⟩
  dsimp only at hpc2 hsp2 hdf2 hsv2 hd2 hax2
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hs1.2.1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hsv2
  refine ⟨hpc2, by rw [hsp2, hs1.1], hdf2.trans hs1.2.2.1,
    ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩, ?_, ?_⟩
  · rw [hd2]; exact hm1
  · rw [hax2]; exact hax1

end
end GoldilocksAsm
