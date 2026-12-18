module

public import GoldilocksAsm.OnBlock.Correctness.Symbolic.Checks
import GoldilocksAsm.Common.Machine.StatusFlags
import Kraken.Tactics
import Kraken.X64.Sep

/-! # The execution of the count of the block procedure

This file runs the count of the attestations in the program `onBlockProg n δt`
(`OnBlock/Program.lean`) in kraken's x86-64 semantics (`step1`). Nothing in it defines how an
instruction executes.

`onBlock_counts` runs the count from the label `.LblockAsserted`, and says that the execution
reaches the label `.LblockRoom` exactly when the attestations of the concrete state and the new
attestations of the argument are at most `attCapacity` (`Room`,
`OnBlock/Correctness/Model/Checks.lean`), and the label `.LblockReject` otherwise. It leaves the
memory, the stack pointer, the callee-saved registers, the two pointers and `r8` as they were.

The proofs follow the program: the comparison of two items (`same_item`, for both places where the
program has it), the loop over the items of the concrete state (`held_head`, `held_next`,
`held_loop`), the loop over the earlier items of the argument (`own_head`, `own_next`, `own_loop`),
one item of the argument (`item_new`, `new_step`, `seen_step`, `count_turn`), and the loop over the
items of the argument (`count_head`, `count_loop`, `count_tail`). -/

namespace GoldilocksAsm

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

-- `kstep` unfolds kraken's interpreter by definitional reduction, which nests deeply.
set_option maxRecDepth 100000
-- The same list of rewriting rules is used for every memory access, whichever of them apply.
set_option linter.unusedSimpArgs false

/-- What the count leaves as it was while it looks at one item of the argument, from the state `s`
to the state `st`: what `Preserved` says, and `rcx`, `rdx`, `r8` and `r10`. -/
private def Kept (s st : MachineData) : Prop :=
  Preserved s st ∧ st.regs.rcx = s.regs.rcx ∧ st.regs.rdx = s.regs.rdx ∧ st.regs.r8 = s.regs.r8 ∧
  st.regs.r10 = s.regs.r10

private theorem Kept.refl (s : MachineData) : Kept s s := ⟨Preserved.refl s, rfl, rfl, rfl, rfl⟩

private theorem Kept.trans {a b c : MachineData} (h1 : Kept a b) (h2 : Kept b c) : Kept a c :=
  ⟨h1.1.trans h2.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.trans h1.2.2.2.2⟩

/-- Two pointers into a block are equal exactly when their offsets are. -/
private theorem add_ofNat_inj (q : BitVec 64) {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    q + BitVec.ofNat 64 a = q + BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have h1 : BitVec.ofNat 64 a = BitVec.ofNat 64 b := by
      have := congrArg (fun x => x - q) h
      simpa using this
    have h2 := congrArg BitVec.toNat h1
    simp only [BitVec.toNat_ofNat] at h2
    omega
  · rintro rfl; rfl

section
variable (n : Nat) {δt : Nat} [WellFormedLayout (onBlockProg n δt)]

-- The same proof runs at the three places of the program, which takes more than the default budget.
set_option maxHeartbeats 1600000 in
/-- The comparison of two items: the item of the argument `A` that `rdx` points to, at the quadword
`m`, and the item of the bytes `C` that `r9` points to, at the quadword `j`. The execution reaches
the label `seen` exactly when they are the same (`SameItem`), and the label after the comparison
otherwise. The program has the comparison three times: in the count against the items of the
concrete state (from `.LblockHeld`) and against the earlier items of the argument (from
`.LblockOwn`), both with `.LblockSeen`, and where the attestations are added (from `.LblockHas`,
with `.LblockAddNext`). -/
private theorem same_item (a0 nxt seen : Nat)
    (hloc : (a0 = 107 ∧ nxt = 130 ∧ seen = 167) ∨ (a0 = 138 ∧ nxt = 161 ∧ seen = 167) ∨
      (a0 = 470 ∧ nxt = 493 ∧ seen = 518))
    (s : MachineData) (A C : List UInt8) (q c : BitVec 64)
    (RA RC : Mem 64 → Prop) (m j : Nat) (hA : 8 * (m + 5) + 8 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hC : 8 * (j + 5) + 8 ≤ C.length) (hCl : C.length ≤ 2 ^ 64)
    (hdx : s.regs.rdx.toBitVec = q + BitVec.ofNat 64 (8 * m))
    (h9 : s.regs.r9.toBitVec = c + BitVec.ofNat 64 (8 * j))
    (hmA : s.dmem =⋆ Eq (A.At q) ⋆ RA) (hmC : s.dmem =⋆ Eq (C.At c) ⋆ RC) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Kept s st.data ∧ st.data.regs.r9 = s.regs.r9 ∧ st.data.regs.r11 = s.regs.r11 ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf seen ∧
          SameItem (itemAt A m) (itemAt C j)) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf nxt ∧
           ¬ SameItem (itemAt A m) (itemAt C j))))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf a0⟩ := by
  have kept : ∀ (a : UInt64) (st : StatusFlags),
      Kept s { s with regs := { s.regs with rax := a }, status := st } :=
    fun _ _ => ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  rcases hloc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
        BitVec.ofInt_ofNat,
        show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
      rw [hdx]
      exact qword_sep m hmA (by omega) hAl
    case h_len => exact length_qword m (by omega)
    kstep 1
    case h_mem => tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
        BitVec.ofInt_ofNat,
        show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
      rw [h9]
      exact qword_sep j hmC (by omega) hCl
    case h_len => exact length_qword j (by omega)
    kstep 1
    tactic =>
    rename_i v0 st0
    have hv0 : (v0 == BitVec.zero 64) = decide (qwordAt C j = qwordAt A m) := by
      rw [← sub_beq_zero]; rfl
    by_cases e0 : qwordAt C j = qwordAt A m
    case neg =>
      have hz : (!v0 == BitVec.zero 64) = true := by rw [hv0, decide_eq_false e0]; rfl
      simp only [hz, ↓reduceIte]
      exact Eventually.done _ ⟨kept _ _, rfl, rfl, .inr ⟨rfl, fun h => e0 h.1.symm⟩⟩
    have hz : (!v0 == BitVec.zero 64) = false := by rw [hv0, decide_eq_true e0]; rfl
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    clear hv0 hz
    clear_value v0 st0
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
        BitVec.ofInt_ofNat,
        show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl, BitVec.add_zero]
      rw [hdx, add_qwords q m 1]
      exact qword_sep (m + 1) hmA (by omega) hAl
    case h_len => exact length_qword (m + 1) (by omega)
    kstep 1
    case h_mem => tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
        BitVec.ofInt_ofNat,
        show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl, BitVec.add_zero]
      rw [h9, add_qwords c j 1]
      exact qword_sep (j + 1) hmC (by omega) hCl
    case h_len => exact length_qword (j + 1) (by omega)
    kstep 1
    tactic =>
    rename_i v1 st1
    have hv1 : (v1 == BitVec.zero 64) = decide (qwordAt C (j + 1) = qwordAt A (m + 1)) := by
      rw [← sub_beq_zero]; rfl
    by_cases e1 : qwordAt C (j + 1) = qwordAt A (m + 1)
    case neg =>
      have hz : (!v1 == BitVec.zero 64) = true := by rw [hv1, decide_eq_false e1]; rfl
      simp only [hz, ↓reduceIte]
      exact Eventually.done _ ⟨kept _ _, rfl, rfl, .inr ⟨rfl, fun h => e1 h.2.1.symm⟩⟩
    have hz : (!v1 == BitVec.zero 64) = false := by rw [hv1, decide_eq_true e1]; rfl
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    clear hv1 hz
    clear_value v1 st1
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
        BitVec.ofInt_ofNat,
        show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl, BitVec.add_zero]
      rw [hdx, add_qwords q m 2]
      exact qword_sep (m + 2) hmA (by omega) hAl
    case h_len => exact length_qword (m + 2) (by omega)
    kstep 1
    case h_mem => tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
        BitVec.ofInt_ofNat,
        show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl, BitVec.add_zero]
      rw [h9, add_qwords c j 2]
      exact qword_sep (j + 2) hmC (by omega) hCl
    case h_len => exact length_qword (j + 2) (by omega)
    kstep 1
    tactic =>
    rename_i v2 st2
    have hv2 : (v2 == BitVec.zero 64) = decide (qwordAt C (j + 2) = qwordAt A (m + 2)) := by
      rw [← sub_beq_zero]; rfl
    by_cases e2 : qwordAt C (j + 2) = qwordAt A (m + 2)
    case neg =>
      have hz : (!v2 == BitVec.zero 64) = true := by rw [hv2, decide_eq_false e2]; rfl
      simp only [hz, ↓reduceIte]
      exact Eventually.done _ ⟨kept _ _, rfl, rfl, .inr ⟨rfl, fun h => e2 h.2.2.1.symm⟩⟩
    have hz : (!v2 == BitVec.zero 64) = false := by rw [hv2, decide_eq_true e2]; rfl
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    clear hv2 hz
    clear_value v2 st2
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
        BitVec.ofInt_ofNat,
        show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl, BitVec.add_zero]
      rw [hdx, add_qwords q m 3]
      exact qword_sep (m + 3) hmA (by omega) hAl
    case h_len => exact length_qword (m + 3) (by omega)
    kstep 1
    case h_mem => tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
        BitVec.ofInt_ofNat,
        show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl, BitVec.add_zero]
      rw [h9, add_qwords c j 3]
      exact qword_sep (j + 3) hmC (by omega) hCl
    case h_len => exact length_qword (j + 3) (by omega)
    kstep 2
    tactic =>
    rename_i x3 u3 t3 w3
    have ht3 : t3 = (qwordAt A (m + 3) ^^^ qwordAt C (j + 3)) &&& 3#64 := by
      simp only [t3, x3, qwordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    by_cases e3 : (qwordAt A (m + 3) ^^^ qwordAt C (j + 3)) &&& 3#64 = 0#64
    case neg =>
      have hz : (!t3 == BitVec.zero 64) = true := by rw [ht3]; simpa using e3
      simp only [hz, ↓reduceIte]
      exact Eventually.done _ ⟨kept _ _, rfl, rfl, .inr ⟨rfl, fun h => e3 h.2.2.2.1⟩⟩
    have hz : (!t3 == BitVec.zero 64) = false := by rw [ht3, e3]; rfl
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    clear ht3 hz
    clear_value x3 t3
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
        BitVec.ofInt_ofNat,
        show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl, BitVec.add_zero]
      rw [hdx, add_qwords q m 3]
      exact qword_sep (m + 3) hmA (by omega) hAl
    case h_len => exact length_qword (m + 3) (by omega)
    kstep 2
    tactic =>
    rename_i v4 w4
    have hv4 : v4 = qwordAt A (m + 3) &&& 2#64 := by
      simp only [v4, qwordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    by_cases hp : (qwordAt A (m + 3)).toNat / 2 % 2 = 1
    case neg =>
      have hz : (v4 == BitVec.zero 64) = true := by
        rw [hv4, beq_iff_eq]
        exact (and_two_eq_zero_iff _).2 hp
      simp only [hz, ↓reduceIte]
      exact Eventually.done _ ⟨kept _ _, rfl, rfl,
        .inl ⟨rfl, e0.symm, e1.symm, e2.symm, e3, fun h => absurd h hp⟩⟩
    have hz : (v4 == BitVec.zero 64) = false := by
      rw [hv4, beq_eq_false_iff_ne]
      exact fun h => (and_two_eq_zero_iff _).1 h hp
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    clear hv4 hz
    clear_value v4
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
        BitVec.ofInt_ofNat,
        show BitVec.ofInt 64 (Int64.toInt 32) = 32#64 from rfl, BitVec.add_zero]
      rw [hdx, add_qwords q m 4]
      exact qword_sep (m + 4) hmA (by omega) hAl
    case h_len => exact length_qword (m + 4) (by omega)
    kstep 1
    case h_mem => tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
        BitVec.ofInt_ofNat,
        show BitVec.ofInt 64 (Int64.toInt 32) = 32#64 from rfl, BitVec.add_zero]
      rw [h9, add_qwords c j 4]
      exact qword_sep (j + 4) hmC (by omega) hCl
    case h_len => exact length_qword (j + 4) (by omega)
    kstep 1
    tactic =>
    rename_i v5 st5
    have hv5 : (v5 == BitVec.zero 64) = decide (qwordAt C (j + 4) = qwordAt A (m + 4)) := by
      rw [← sub_beq_zero]; rfl
    by_cases e4 : qwordAt C (j + 4) = qwordAt A (m + 4)
    case neg =>
      have hz : (!v5 == BitVec.zero 64) = true := by rw [hv5, decide_eq_false e4]; rfl
      simp only [hz, ↓reduceIte]
      exact Eventually.done _ ⟨kept _ _, rfl, rfl, .inr ⟨rfl, fun h => e4 (h.2.2.2.2 hp).1.symm⟩⟩
    have hz : (!v5 == BitVec.zero 64) = false := by rw [hv5, decide_eq_true e4]; rfl
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    clear hv5 hz
    clear_value v5 st5
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
        BitVec.ofInt_ofNat,
        show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl, BitVec.add_zero]
      rw [hdx, add_qwords q m 5]
      exact qword_sep (m + 5) hmA (by omega) hAl
    case h_len => exact length_qword (m + 5) (by omega)
    kstep 1
    case h_mem => tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
        BitVec.ofInt_ofNat,
        show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl, BitVec.add_zero]
      rw [h9, add_qwords c j 5]
      exact qword_sep (j + 5) hmC (by omega) hCl
    case h_len => exact length_qword (j + 5) (by omega)
    kstep 1
    tactic =>
    rename_i v6 st6
    have hv6 : (v6 == BitVec.zero 64) = decide (qwordAt C (j + 5) = qwordAt A (m + 5)) := by
      rw [← sub_beq_zero]; rfl
    by_cases e5 : qwordAt C (j + 5) = qwordAt A (m + 5)
    · have hz : (v6 == BitVec.zero 64) = true := by rw [hv6]; exact decide_eq_true e5
      simp only [hz, ↓reduceIte]
      exact Eventually.done _ ⟨kept _ _, rfl, rfl,
        .inl ⟨rfl, e0.symm, e1.symm, e2.symm, e3, fun _ => ⟨e4.symm, e5.symm⟩⟩⟩
    · have hz : (v6 == BitVec.zero 64) = false := by rw [hv6]; exact decide_eq_false e5
      simp only [hz, Bool.false_eq_true, ↓reduceIte]
      exact Eventually.done _ ⟨kept _ _, rfl, rfl, .inr ⟨rfl, fun h => e5 (h.2.2.2.2 hp).2.symm⟩⟩

/-- The comparison of two items where the attestations are added, from `.LblockHas`: the item of the
argument `A` that `rdx` points to, at the quadword `m`, and the item of the bytes `C` that `r9`
points to, at the quadword `j`. The execution reaches `.LblockAddNext` exactly when they are the
same (`SameItem`), and `.LblockHasNext` otherwise, and leaves the memory and every register but
`rax` as they were. -/
public theorem same_item_has (s : MachineData) (A C : List UInt8) (q c : BitVec 64)
    (RA RC : Mem 64 → Prop) (m j : Nat) (hA : 8 * (m + 5) + 8 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hC : 8 * (j + 5) + 8 ≤ C.length) (hCl : C.length ≤ 2 ^ 64)
    (hdx : s.regs.rdx.toBitVec = q + BitVec.ofNat 64 (8 * m))
    (h9 : s.regs.r9.toBitVec = c + BitVec.ofNat 64 (8 * j))
    (hmA : s.dmem =⋆ Eq (A.At q) ⋆ RA) (hmC : s.dmem =⋆ Eq (C.At c) ⋆ RC) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => (Preserved s st.data ∧ st.data.regs.rcx = s.regs.rcx ∧
        st.data.regs.rdx = s.regs.rdx ∧
          st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.r10 = s.regs.r10) ∧
        st.data.regs.r9 = s.regs.r9 ∧ st.data.regs.r11 = s.regs.r11 ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 518 ∧ SameItem (itemAt A m) (itemAt C j)) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 493 ∧
           ¬ SameItem (itemAt A m) (itemAt C j))))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 470⟩ :=
  same_item n 470 493 518 (.inr (.inr ⟨rfl, rfl, rfl⟩)) s A C q c RA RC m j hA hAl hC
    hCl hdx h9 hmA hmC

/-- The end of one turn of the loop over the items of the concrete state: the next item, one fewer
left. -/
private theorem held_next (s : MachineData) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Kept s st.data ∧
        st.data.regs.r9.toBitVec = s.regs.r9.toBitVec + 48#64 ∧
        st.data.regs.r11.toBitVec = s.regs.r11.toBitVec - 1#64 ∧
        st.pc = (if s.regs.r11.toBitVec - 1#64 = 0#64
          then (onBlockProg n δt).toExecutable.addrOf 134
          else (onBlockProg n δt).toExecutable.addrOf 107))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 130⟩ := by
  have kept : ∀ (r9 r11 : UInt64) (st : StatusFlags),
      Kept s { s with regs := { s.regs with r9 := r9, r11 := r11 }, status := st } :=
    fun _ _ _ => ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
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
    exact Eventually.done _ ⟨kept _ _ _, hk, ha, (ite_eq_left h0).symm⟩
  · have hz : (!a' == BitVec.zero 64) = true := by rw [ha]; simpa using h0
    simp only [hz, ↓reduceIte]
    exact Eventually.done _ ⟨kept _ _ _, hk, ha, (ite_eq_right h0).symm⟩

/-- Before the loop over the items of the concrete state: their number goes to `r11`, and the loop
starts at the first item (at `.LblockEarlier` when there are none). -/
private theorem held_head (s : MachineData) (B : List UInt8) (p : BitVec 64) (RB : Mem 64 → Prop)
    (hB : 8 ≤ B.length) (hBl : B.length ≤ 2 ^ 64) (hdi : s.regs.rdi.toBitVec = p)
    (hmB : s.dmem =⋆ Eq (B.At p) ⋆ RB) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Kept s st.data ∧ st.data.regs.r11.toBitVec = qwordAt B 0 ∧
        st.data.regs.r9.toBitVec = p + 8#64 ∧
        st.pc = (if qwordAt B 0 = 0#64 then (onBlockProg n δt).toExecutable.addrOf 134
          else (onBlockProg n δt).toExecutable.addrOf 107))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 102⟩ := by
  have kept : ∀ (r9 r11 : UInt64) (st : StatusFlags),
      Kept s { s with regs := { s.regs with r9 := r9, r11 := r11 }, status := st } :=
    fun _ _ _ => ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
    rw [hdi]
    have h := qword_sep 0 hmB (by omega) hBl
    rw [show p + BitVec.ofNat 64 (8 * 0) = p from BitVec.add_zero p] at h
    exact h
  case h_len => exact length_qword 0 (by omega)
  kstep 3
  tactic =>
  rename_i v4 st4
  have hv4 : v4 = qwordAt B 0 := by
    simp only [v4, qwordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.and_self]
  have h9 : BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 s.regs.rdi.toNat).toInt +
      BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 8)) = p + 8#64 := by
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl, BitVec.add_zero]
    rw [hdi]
  by_cases h4 : qwordAt B 0 = 0#64
  · have hz : (v4 == BitVec.zero 64) = true := by rw [hv4, h4]; rfl
    simp only [hz, ↓reduceIte]
    exact Eventually.done _ ⟨kept _ _ _, rfl, h9, (ite_eq_left h4).symm⟩
  · have hz : (v4 == BitVec.zero 64) = false := by rw [hv4]; simpa using h4
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact Eventually.done _ ⟨kept _ _ _, rfl, h9, (ite_eq_right h4).symm⟩

/-- The loop over the items of the concrete state, with at least one to look at. -/
private theorem held_loop (s : MachineData) (A B : List UInt8) (p q : BitVec 64)
    (RA RB : Mem 64 → Prop) (m c : Nat) (hc : attCount B = c) (hc1 : 1 ≤ c)
    (hA : 8 * (m + 5) + 8 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hB : 8 * (1 + 6 * c) ≤ B.length) (hBl : B.length ≤ 2 ^ 64)
    (h11 : s.regs.r11.toBitVec = qwordAt B 0) (h9 : s.regs.r9.toBitVec = p + 8#64)
    (hdx : s.regs.rdx.toBitVec = q + BitVec.ofNat 64 (8 * m))
    (hmA : s.dmem =⋆ Eq (A.At q) ⋆ RA) (hmB : s.dmem =⋆ Eq (B.At p) ⋆ RB) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Kept s st.data ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 167 ∧
            ∃ i, i < c ∧ SameItem (itemAt A m) (attItem B i)) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 134 ∧
            ∀ i, i < c → ¬ SameItem (itemAt A m) (attItem B i))))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 107⟩ := by
  refine tailrec_loop
    (onLoop := fun (k : Nat) st => st.pc = (onBlockProg n δt).toExecutable.addrOf 107 ∧
      Kept s st.data ∧ st.data.regs.r11.toBitVec.toNat = k ∧ 1 ≤ k ∧ k ≤ c ∧
      st.data.regs.r9.toBitVec = p + BitVec.ofNat 64 (8 * (1 + 6 * (c - k))) ∧
      ∀ i, i < c - k → ¬ SameItem (itemAt A m) (attItem B i))
    (onExit := fun _ st => Kept s st.data ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 167 ∧
            ∃ i, i < c ∧ SameItem (itemAt A m) (attItem B i)) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 134 ∧
            ∀ i, i < c → ¬ SameItem (itemAt A m) (attItem B i))))
    (· < ·) Nat.lt_wfRel.wf c ?_ ?_ (fun _ h => h)
  · exact ⟨rfl, Kept.refl s, by rw [h11]; exact hc, hc1, Nat.le_refl c,
      by rw [h9, Nat.sub_self], fun i hi => absurd hi (by omega)⟩
  · rintro k ⟨st, pc⟩ ⟨hpc, hk, h11', hk1, hkc, h9', hsc⟩
    dsimp only at hpc hk h11' h9'
    subst hpc
    have hmA0 : st.dmem =⋆ Eq (A.At q) ⋆ RA := by rw [hk.1.2.2.2.1]; exact hmA
    have hmB0 : st.dmem =⋆ Eq (B.At p) ⋆ RB := by rw [hk.1.2.2.2.1]; exact hmB
    have hdx0 : st.regs.rdx.toBitVec = q + BitVec.ofNat 64 (8 * m) := by rw [hk.2.2.1]; exact hdx
    refine eventually_trans _ _ _ _
      (same_item n 107 130 167 (.inl ⟨rfl, rfl, rfl⟩) st A B q p RA RB m (1 + 6 * (c - k)) hA
        hAl (by omega) hBl
        hdx0 h9' hmA0 hmB0) ?_
    rintro ⟨st1, pc1⟩ ⟨hk1', h91, h111, (⟨hpc1, hsame⟩ | ⟨hpc1, hno⟩)⟩
    · exact .done _ (.break ⟨hk.trans hk1', .inl ⟨hpc1, c - k, by omega, hsame⟩⟩)
    · dsimp only at h91 h111 hpc1
      subst hpc1
      refine eventually_weaken _ _ _ _ ?_ (held_next n st1)
      rintro ⟨st2, pc2⟩ ⟨hk2, h92, h112, hpc2⟩
      dsimp only at hk2 h92 h112 hpc2
      rw [h111] at h112 hpc2
      rw [h91] at h92
      have hsc' : ∀ i, i < c - k + 1 → ¬ SameItem (itemAt A m) (attItem B i) := by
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
      have hkk := (hk.trans hk1').trans hk2
      by_cases hz : k = 1
      · have h0 : st.regs.r11.toBitVec - 1#64 = 0#64 := by
          apply BitVec.eq_of_toNat_eq
          rw [← h112, h113, hz]; rfl
        rw [ite_eq_left h0] at hpc2
        exact .break ⟨hkk, .inr ⟨hpc2, fun i hi => hsc' i (by omega)⟩⟩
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

/-- Before the loop over the earlier items of the argument: the loop starts at the first item (at
`.LblockNew` when the item that `rdx` points to is the first). -/
private theorem own_head (s : MachineData) (q : BitVec 64) (hsi : s.regs.rsi.toBitVec = q) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Kept s st.data ∧ st.data.regs.r9.toBitVec = q + 48#64 ∧
        st.pc = (if q + 48#64 = s.regs.rdx.toBitVec then (onBlockProg n δt).toExecutable.addrOf 165
          else (onBlockProg n δt).toExecutable.addrOf 138))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 134⟩ := by
  have kept : ∀ (r9 : UInt64) (st : StatusFlags),
      Kept s { s with regs := { s.regs with r9 := r9 }, status := st } :=
    fun _ _ => ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  sym =>
  kstep 3
  tactic =>
  rename_i v0 st0
  have h9 : BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 s.regs.rsi.toNat).toInt +
      BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 48)) = q + 48#64 := by
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      show BitVec.ofInt 64 (Int64.toInt 48) = 48#64 from rfl, BitVec.add_zero]
    rw [hsi]
  have hv : v0 = q + 48#64 - s.regs.rdx.toBitVec := by
    rw [← h9]
    simp only [v0, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hv0 : (v0 == BitVec.zero 64) = decide (q + 48#64 = s.regs.rdx.toBitVec) := by
    rw [hv, sub_beq_zero]
  by_cases e : q + 48#64 = s.regs.rdx.toBitVec
  · have hz : (v0 == BitVec.zero 64) = true := by rw [hv0]; exact decide_eq_true e
    simp only [hz, ↓reduceIte]
    exact Eventually.done _ ⟨kept _ _, h9, (ite_eq_left e).symm⟩
  · have hz : (v0 == BitVec.zero 64) = false := by rw [hv0]; exact decide_eq_false e
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact Eventually.done _ ⟨kept _ _, h9, (ite_eq_right e).symm⟩

/-- The end of one turn of the loop over the earlier items of the argument: the next item, until
it is the item that `rdx` points to. -/
private theorem own_next (s : MachineData) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Kept s st.data ∧ st.data.regs.r9.toBitVec = s.regs.r9.toBitVec + 48#64 ∧
        st.pc = (if s.regs.r9.toBitVec + 48#64 = s.regs.rdx.toBitVec
          then (onBlockProg n δt).toExecutable.addrOf 165
          else (onBlockProg n δt).toExecutable.addrOf 138))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 161⟩ := by
  have kept : ∀ (r9 : UInt64) (st : StatusFlags),
      Kept s { s with regs := { s.regs with r9 := r9 }, status := st } :=
    fun _ _ => ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  sym =>
  kstep 3
  tactic =>
  rename_i k' st1 v0 st0
  have hk : k' = s.regs.r9.toBitVec + 48#64 := by
    simp only [k', Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact BitVec.add_comm _ _
  have hv : v0 = k' - s.regs.rdx.toBitVec := by
    simp only [v0, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hv0 : (v0 == BitVec.zero 64) = decide
    (s.regs.r9.toBitVec + 48#64 = s.regs.rdx.toBitVec) := by
    rw [hv, hk, sub_beq_zero]
  by_cases e : s.regs.r9.toBitVec + 48#64 = s.regs.rdx.toBitVec
  · have hz : (!v0 == BitVec.zero 64) = false := by rw [hv0, decide_eq_true e]; rfl
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact Eventually.done _ ⟨kept _ _, hk, (ite_eq_left e).symm⟩
  · have hz : (!v0 == BitVec.zero 64) = true := by rw [hv0, decide_eq_false e]; rfl
    simp only [hz, ↓reduceIte]
    exact Eventually.done _ ⟨kept _ _, hk, (ite_eq_right e).symm⟩

/-- One more new attestation. -/
private theorem new_step (s : MachineData) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧ st.data.regs.rcx = s.regs.rcx ∧
        st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.r10.toBitVec = s.regs.r10.toBitVec + 1#64 ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 167)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 165⟩ := by
  sym =>
  kstep 1
  tactic =>
  rename_i v st0
  refine Eventually.done _ ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, rfl,
    rfl, rfl, ?_, rfl⟩
  simp only [v, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

/-- After the count: the attestations of the concrete state and the new ones are compared with
`attCapacity`. -/
private theorem count_tail (s : MachineData) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 175 ∧
          s.regs.r10.toBitVec.toNat ≤ attCapacity) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 528 ∧
           attCapacity < s.regs.r10.toBitVec.toNat)))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 171⟩ := by
  sym =>
  kstep 3
  tactic =>
  rename_i v st0
  have h16 : (BitVec.ofNat 64 (BitVec.ofNat 64
    (Int64.ofNat attCapacity).toBitVec.toNat).toNat).toNat =
      attCapacity := rfl
  refine ite_elim (Effects.All _) _ _ _ (fun hc => ?_) (fun hc => ?_)
  · simp only [v, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, cf_sub,
      decide_eq_true_eq] at hc
    exact Eventually.done _ ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩,
      rfl, .inr ⟨rfl, hc⟩⟩
  · simp only [v, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, cf_sub,
      decide_eq_true_eq, Nat.not_lt] at hc
    exact Eventually.done _ ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩,
      rfl, .inl ⟨rfl, hc⟩⟩

/-- The loop over the earlier items of the argument, with at least one to look at. -/
private theorem own_loop (s : MachineData) (A : List UInt8) (q : BitVec 64) (RA : Mem 64 → Prop)
    (k : Nat) (hk1 : 1 ≤ k) (hk8 : k < 8) (hA : 8 * 54 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (h9 : s.regs.r9.toBitVec = q + 48#64)
    (hdx : s.regs.rdx.toBitVec = q + BitVec.ofNat 64 (8 * (6 + 6 * k)))
    (hmA : s.dmem =⋆ Eq (A.At q) ⋆ RA) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Kept s st.data ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 167 ∧
            ∃ j, j < k ∧ SameItem (argItem A k) (argItem A j)) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 165 ∧
            ∀ j, j < k → ¬ SameItem (argItem A k) (argItem A j))))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 138⟩ := by
  refine tailrec_loop
    (onLoop := fun (d : Nat) st => st.pc = (onBlockProg n δt).toExecutable.addrOf 138 ∧
      Kept s st.data ∧ 1 ≤ d ∧ d ≤ k ∧
      st.data.regs.r9.toBitVec = q + BitVec.ofNat 64 (8 * (6 + 6 * (k - d))) ∧
      ∀ j, j < k - d → ¬ SameItem (argItem A k) (argItem A j))
    (onExit := fun _ st => Kept s st.data ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 167 ∧
            ∃ j, j < k ∧ SameItem (argItem A k) (argItem A j)) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 165 ∧
            ∀ j, j < k → ¬ SameItem (argItem A k) (argItem A j))))
    (· < ·) Nat.lt_wfRel.wf k ?_ ?_ (fun _ h => h)
  · exact ⟨rfl, Kept.refl s, hk1, Nat.le_refl k, by rw [h9, Nat.sub_self],
      fun j hj => absurd hj (by omega)⟩
  · rintro d ⟨st, pc⟩ ⟨hpc, hk, hd1, hdk, h9', hsc⟩
    dsimp only at hpc hk h9'
    subst hpc
    have hmA0 : st.dmem =⋆ Eq (A.At q) ⋆ RA := by rw [hk.1.2.2.2.1]; exact hmA
    have hdx0 : st.regs.rdx.toBitVec = q + BitVec.ofNat 64 (8 * (6 + 6 * k)) := by
      rw [hk.2.2.1]; exact hdx
    refine eventually_trans _ _ _ _
      (same_item n 138 161 167 (.inr (.inl ⟨rfl, rfl, rfl⟩)) st A A q q RA RA (6 + 6 * k)
        (6 + 6 * (k - d))
        (by omega) hAl (by omega) hAl hdx0 h9' hmA0 hmA0) ?_
    rintro ⟨st1, pc1⟩ ⟨hk1', h91, -, (⟨hpc1, hsame⟩ | ⟨hpc1, hno⟩)⟩
    · exact .done _ (.break ⟨hk.trans hk1', .inl ⟨hpc1, k - d, by omega, hsame⟩⟩)
    · dsimp only at h91 hpc1
      subst hpc1
      refine eventually_weaken _ _ _ _ ?_ (own_next n st1)
      rintro ⟨st2, pc2⟩ ⟨hk2, h92, hpc2⟩
      dsimp only at hk2 h92 hpc2
      have hdx1 : st1.regs.rdx.toBitVec = q + BitVec.ofNat 64 (8 * (6 + 6 * k)) := by
        rw [hk1'.2.2.1]; exact hdx0
      rw [h91, h9', add_qwords q _ 6] at h92 hpc2
      rw [hdx1] at hpc2
      have hinj := add_ofNat_inj q (a := 8 * (6 + 6 * (k - d) + 6)) (b := 8 * (6 + 6 * k))
        (by omega) (by omega)
      have hsc' : ∀ j, j < k - d + 1 → ¬ SameItem (argItem A k) (argItem A j) := by
        intro j hj
        by_cases h : j < k - d
        · exact hsc j h
        · have : j = k - d := by omega
          subst this
          exact hno
      have hkk := (hk.trans hk1').trans hk2
      by_cases hz : d = 1
      · rw [ite_eq_left (hinj.2 (by omega))] at hpc2
        exact .break ⟨hkk, .inr ⟨hpc2, fun j hj => hsc' j (by omega)⟩⟩
      · rw [ite_eq_right fun h => hz (by have := hinj.1 h; omega)] at hpc2
        refine .loop (d - 1) ⟨hpc2, hkk, by omega, by omega, ?_, ?_⟩ (by omega) (fun _ h => h)
        · rw [h92]; congr 3; omega
        · intro j hj; exact hsc' j (by omega)

/-- One item of the argument: the execution reaches `.LblockNew` exactly when the attestation at
index `k` is new (`NewAt`), and `.LblockSeen` otherwise. -/
private theorem item_new (s : MachineData) (A B : List UInt8) (p q : BitVec 64)
    (RA RB : Mem 64 → Prop) (k : Nat) (hk8 : k < 8) (hA : 8 * 54 ≤ A.length)
    (hAl : A.length ≤ 2 ^ 64)
    (hB : 8 * 97 ≤ B.length) (hBl : B.length ≤ 2 ^ 64) (hcB : attCount B ≤ attCapacity)
    (hdi : s.regs.rdi.toBitVec = p) (hsi : s.regs.rsi.toBitVec = q)
    (hdx : s.regs.rdx.toBitVec = q + BitVec.ofNat 64 (8 * (6 + 6 * k)))
    (hmA : s.dmem =⋆ Eq (A.At q) ⋆ RA) (hmB : s.dmem =⋆ Eq (B.At p) ⋆ RB) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Kept s st.data ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 167 ∧ ¬ NewAt A B k) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 165 ∧ NewAt A B k)))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 102⟩ := by
  have hcap : attCapacity = 16 := rfl
  -- the earlier items of the argument, once no item of the concrete state is the same
  have earlier : ∀ s1 : MachineData, Kept s s1 →
      (∀ i, i < attCount B → ¬ SameItem (argItem A k) (attItem B i)) →
      Eventually (step1 (onBlockProg n δt).toExecutable)
        (fun st => Kept s st.data ∧
          ((st.pc = (onBlockProg n δt).toExecutable.addrOf 167 ∧ ¬ NewAt A B k) ∨
           (st.pc = (onBlockProg n δt).toExecutable.addrOf 165 ∧ NewAt A B k)))
        ⟨s1, (onBlockProg n δt).toExecutable.addrOf 134⟩ := by
    intro s1 hk1 hreg
    have hsi1 : s1.regs.rsi.toBitVec = q := by rw [hk1.1.2.2.2.2.2]; exact hsi
    have hdx1 : s1.regs.rdx.toBitVec = q + BitVec.ofNat 64 (8 * (6 + 6 * k)) := by
      rw [hk1.2.2.1]; exact hdx
    refine eventually_trans _ _ _ _ (own_head n s1 q hsi1) ?_
    rintro ⟨s2, pc2⟩ ⟨hk2, h92, hpc2⟩
    dsimp only at hk2 h92 hpc2
    subst hpc2
    rw [hdx1, show q + 48#64 = q + BitVec.ofNat 64 (8 * (6 + 6 * 0)) from rfl]
    have hinj := add_ofNat_inj q (a := 8 * (6 + 6 * 0)) (b := 8 * (6 + 6 * k)) (by omega) (by omega)
    by_cases h0 : k = 0
    · rw [ite_eq_left (hinj.2 (by omega))]
      exact .done _ ⟨hk1.trans hk2, .inr ⟨rfl, hreg, fun j hj => absurd hj (by omega)⟩⟩
    · rw [ite_eq_right fun h => h0 (by have := hinj.1 h; omega)]
      refine eventually_weaken _ _ _ _ ?_
        (own_loop n s2 A q RA k (by omega) hk8 hA hAl h92 (by rw [hk2.2.2.1]; exact hdx1)
          (by rw [hk2.1.2.2.2.1, hk1.1.2.2.2.1]; exact hmA))
      rintro ⟨s3, pc3⟩ ⟨hk3, (⟨hpc3, j, hj, hsame⟩ | ⟨hpc3, hno⟩)⟩
      · exact ⟨(hk1.trans hk2).trans hk3, .inl ⟨hpc3, fun h => h.2 j hj hsame⟩⟩
      · exact ⟨(hk1.trans hk2).trans hk3, .inr ⟨hpc3, hreg, hno⟩⟩
  refine eventually_trans _ _ _ _ (held_head n s B p RB (by omega) hBl hdi hmB) ?_
  rintro ⟨s1, pc1⟩ ⟨hk1, h111, h91, hpc1⟩
  dsimp only at hk1 h111 h91 hpc1
  subst hpc1
  by_cases h0 : qwordAt B 0 = 0#64
  · rw [ite_eq_left h0]
    refine eventually_weaken _ _ _ _ (fun _ h => h) (earlier s1 hk1 fun i hi => ?_)
    have : attCount B = 0 := by unfold attCount; rw [h0]; rfl
    omega
  · rw [ite_eq_right h0]
    have hc1 : 1 ≤ attCount B := by
      rcases Nat.eq_zero_or_pos (qwordAt B 0).toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [h]; rfl)) h0
      · exact h
    refine eventually_trans _ _ _ _
      (held_loop n s1 A B p q RA RB (6 + 6 * k) (attCount B) rfl hc1 (by omega) hAl
        (by omega) hBl h111 h91
        (by rw [hk1.2.2.1]; exact hdx) (by rw [hk1.1.2.2.2.1]; exact hmA)
        (by rw [hk1.1.2.2.2.1]; exact hmB)) ?_
    rintro ⟨s2, pc2⟩ ⟨hk2, (⟨hpc2, i, hi, hsame⟩ | ⟨hpc2, hno⟩)⟩
    · exact .done _ ⟨hk1.trans hk2, .inl ⟨hpc2, fun h => h.1 i hi hsame⟩⟩
    · dsimp only at hpc2
      subst hpc2
      exact earlier s2 (hk1.trans hk2) hno

/-- The end of one turn of the loop over the items of the argument: the next item, one fewer
left. -/
private theorem seen_step (s : MachineData) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.r10 = s.regs.r10 ∧
        st.data.regs.rdx.toBitVec = s.regs.rdx.toBitVec + 48#64 ∧
        st.data.regs.rcx.toBitVec = s.regs.rcx.toBitVec - 1#64 ∧
        st.pc = (if s.regs.rcx.toBitVec - 1#64 = 0#64
          then (onBlockProg n δt).toExecutable.addrOf 171
          else (onBlockProg n δt).toExecutable.addrOf 102))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 167⟩ := by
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
    exact Eventually.done _ ⟨same _ _ _, rfl, rfl, hk, ha, (ite_eq_left h0).symm⟩
  · have hz : (!a' == BitVec.zero 64) = true := by rw [ha]; simpa using h0
    simp only [hz, ↓reduceIte]
    exact Eventually.done _ ⟨same _ _ _, rfl, rfl, hk, ha, (ite_eq_right h0).symm⟩

/-- One turn of the loop over the items of the argument: the count in `r10` goes up by one exactly
when the attestation at index `k` is new. -/
private theorem count_turn (s : MachineData) (A B : List UInt8) (p q : BitVec 64)
    (RA RB : Mem 64 → Prop) (k : Nat) (hk8 : k < 8) (hA : 8 * 54 ≤ A.length)
    (hAl : A.length ≤ 2 ^ 64)
    (hB : 8 * 97 ≤ B.length) (hBl : B.length ≤ 2 ^ 64) (hcB : attCount B ≤ attCapacity)
    (hdi : s.regs.rdi.toBitVec = p) (hsi : s.regs.rsi.toBitVec = q)
    (hdx : s.regs.rdx.toBitVec = q + BitVec.ofNat 64 (8 * (6 + 6 * k)))
    (h10 : s.regs.r10.toBitVec = BitVec.ofNat 64 (attCount B + newCount A B k))
    (hmA : s.dmem =⋆ Eq (A.At q) ⋆ RA) (hmB : s.dmem =⋆ Eq (B.At p) ⋆ RB) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.r10.toBitVec = BitVec.ofNat 64 (attCount B + newCount A B (k + 1)) ∧
        st.data.regs.rdx.toBitVec = q + BitVec.ofNat 64 (8 * (6 + 6 * (k + 1))) ∧
        st.data.regs.rcx.toBitVec = s.regs.rcx.toBitVec - 1#64 ∧
        st.pc = (if s.regs.rcx.toBitVec - 1#64 = 0#64
          then (onBlockProg n δt).toExecutable.addrOf 171
          else (onBlockProg n δt).toExecutable.addrOf 102))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 102⟩ := by
  -- from `.LblockSeen`, with the count as it must be after this turn
  have seen : ∀ s1 : MachineData, Preserved s s1 → s1.regs.r8 = s.regs.r8 →
    s1.regs.rcx = s.regs.rcx →
      s1.regs.rdx = s.regs.rdx →
      s1.regs.r10.toBitVec = BitVec.ofNat 64 (attCount B + newCount A B (k + 1)) →
      Eventually (step1 (onBlockProg n δt).toExecutable)
        (fun st => Preserved s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧
          st.data.regs.r10.toBitVec = BitVec.ofNat 64 (attCount B + newCount A B (k + 1)) ∧
          st.data.regs.rdx.toBitVec = q + BitVec.ofNat 64 (8 * (6 + 6 * (k + 1))) ∧
          st.data.regs.rcx.toBitVec = s.regs.rcx.toBitVec - 1#64 ∧
          st.pc = (if s.regs.rcx.toBitVec - 1#64 = 0#64
            then (onBlockProg n δt).toExecutable.addrOf 171
            else (onBlockProg n δt).toExecutable.addrOf 102))
        ⟨s1, (onBlockProg n δt).toExecutable.addrOf 167⟩ := by
    intro s1 hp1 h81 hcx1 hdx1 h101
    refine eventually_weaken _ _ _ _ ?_ (seen_step n s1)
    rintro ⟨s2, pc2⟩ ⟨hp2, h82, h102, hdx2, hcx2, hpc2⟩
    dsimp only at hp2 h82 h102 hdx2 hcx2 hpc2
    rw [hcx1] at hcx2 hpc2
    refine ⟨hp1.trans hp2, h82.trans h81, by rw [h102]; exact h101, ?_, hcx2, hpc2⟩
    rw [hdx2, hdx1, hdx, add_qwords q _ 6]
    congr 3
  refine eventually_trans _ _ _ _
    (item_new n s A B p q RA RB k hk8 hA hAl hB hBl hcB hdi hsi hdx hmA hmB) ?_
  rintro ⟨s1, pc1⟩ ⟨hk1, (⟨hpc1, hold⟩ | ⟨hpc1, hnew⟩)⟩
  · dsimp only at hpc1
    subst hpc1
    refine seen s1 hk1.1 hk1.2.2.2.1 hk1.2.1 hk1.2.2.1 ?_
    rw [hk1.2.2.2.2, h10]
    simp only [newCount, hold, ↓reduceIte, Nat.add_zero]
  · dsimp only at hpc1
    subst hpc1
    refine eventually_trans _ _ _ _ (new_step n s1) ?_
    rintro ⟨s2, pc2⟩ ⟨hp2, hcx2, hdx2, h82, h102, hpc2⟩
    dsimp only at hp2 hcx2 hdx2 h82 h102 hpc2
    subst hpc2
    refine seen s2 (hk1.1.trans hp2) (h82.trans hk1.2.2.2.1) (hcx2.trans hk1.2.1)
      (hdx2.trans hk1.2.2.1) ?_
    rw [h102, hk1.2.2.2.2, h10, ← BitVec.ofNat_add]
    simp only [newCount, hnew, ↓reduceIte, Nat.add_assoc]

/-- Before the loop over the items of the argument: the count of the concrete state goes to `r10`,
and the loop starts at the first item (at `.LblockCounted` when there are none). -/
private theorem count_head (s : MachineData) (A B : List UInt8) (p q : BitVec 64)
    (RA RB : Mem 64 → Prop) (hA : 8 * 54 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hB : 8 ≤ B.length) (hBl : B.length ≤ 2 ^ 64)
    (hdi : s.regs.rdi.toBitVec = p) (hsi : s.regs.rsi.toBitVec = q)
    (hmA : s.dmem =⋆ Eq (A.At q) ⋆ RA) (hmB : s.dmem =⋆ Eq (B.At p) ⋆ RB) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.r10.toBitVec = qwordAt B 0 ∧ st.data.regs.rcx.toBitVec = qwordAt A 5 ∧
        st.data.regs.rdx.toBitVec = q + 48#64 ∧
        st.pc = (if qwordAt A 5 = 0#64 then (onBlockProg n δt).toExecutable.addrOf 171
          else (onBlockProg n δt).toExecutable.addrOf 102))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 96⟩ := by
  have same : ∀ (c d r10 : UInt64) (st : StatusFlags),
      Preserved s { s with regs := { s.regs with rcx := c, rdx := d, r10 := r10 }, status := st } :=
    fun _ _ _ _ => ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
    rw [hdi]
    have h := qword_sep 0 hmB (by omega) hBl
    rw [show p + BitVec.ofNat 64 (8 * 0) = p from BitVec.add_zero p] at h
    exact h
  case h_len => exact length_qword 0 (by omega)
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl, BitVec.add_zero]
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
    exact Eventually.done _ ⟨same _ _ _ _, rfl, rfl, rfl, hdx, (ite_eq_left h4).symm⟩
  · have hz : (v4 == BitVec.zero 64) = false := by rw [hv4]; simpa using h4
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact Eventually.done _ ⟨same _ _ _ _, rfl, rfl, rfl, hdx, (ite_eq_right h4).symm⟩

/-- The loop over the items of the argument, with at least one to look at: at `.LblockCounted`,
`r10` holds the count of the concrete state and the new attestations of the argument. -/
private theorem count_loop (s : MachineData) (A B : List UInt8) (p q : BitVec 64)
    (RA RB : Mem 64 → Prop) (c : Nat) (hc : argCount A = c) (hc1 : 1 ≤ c) (hc8 : c ≤ 8)
    (hA : 8 * 54 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hB : 8 * 97 ≤ B.length) (hBl : B.length ≤ 2 ^ 64) (hcB : attCount B ≤ attCapacity)
    (hdi : s.regs.rdi.toBitVec = p) (hsi : s.regs.rsi.toBitVec = q)
    (hcx : s.regs.rcx.toBitVec = qwordAt A 5) (hdx : s.regs.rdx.toBitVec = q + 48#64)
    (h10 : s.regs.r10.toBitVec = qwordAt B 0)
    (hmA : s.dmem =⋆ Eq (A.At q) ⋆ RA) (hmB : s.dmem =⋆ Eq (B.At p) ⋆ RB) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.r10.toBitVec = BitVec.ofNat 64 (attCount B + newCount A B c) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 171)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 102⟩ := by
  refine tailrec_loop
    (onLoop := fun (k : Nat) st => st.pc = (onBlockProg n δt).toExecutable.addrOf 102 ∧
      Preserved s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.rcx.toBitVec.toNat = k ∧
      1 ≤ k ∧ k ≤ c ∧ st.data.regs.rdx.toBitVec = q + BitVec.ofNat 64 (8 * (6 + 6 * (c - k))) ∧
      st.data.regs.r10.toBitVec = BitVec.ofNat 64 (attCount B + newCount A B (c - k)))
    (onExit := fun _ st => Preserved s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.r10.toBitVec = BitVec.ofNat 64 (attCount B + newCount A B c) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 171)
    (· < ·) Nat.lt_wfRel.wf c ?_ ?_ (fun _ h => h)
  · refine ⟨rfl, Preserved.refl s, rfl, by rw [hcx]; exact hc, hc1, Nat.le_refl c,
      by rw [hdx, Nat.sub_self], ?_⟩
    rw [h10, Nat.sub_self]
    show qwordAt B 0 = BitVec.ofNat 64 ((qwordAt B 0).toNat + 0)
    rw [Nat.add_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rintro k ⟨st, pc⟩ ⟨hpc, hk, h8', hcx', hk1, hkc, hdx', h10'⟩
    dsimp only at hpc hk h8' hcx' hdx' h10'
    subst hpc
    refine eventually_weaken _ _ _ _ ?_
      (count_turn n st A B p q RA RB (c - k) (by omega) hA hAl hB hBl hcB
        (by rw [hk.2.2.2.2.1]; exact hdi) (by rw [hk.2.2.2.2.2]; exact hsi) hdx' h10'
        (by rw [hk.2.2.2.1]; exact hmA) (by rw [hk.2.2.2.1]; exact hmB))
    rintro ⟨st2, pc2⟩ ⟨hk2, h82, h102, hdx2, hcx2, hpc2⟩
    dsimp only at hk2 h82 h102 hdx2 hcx2 hpc2
    have hcx3 : st2.regs.rcx.toBitVec.toNat = k - 1 := by
      rw [hcx2, BitVec.toNat_sub, hcx']
      have := st.regs.rcx.toBitVec.isLt
      simp only [show (1#64).toNat = 1 from rfl]
      omega
    have hkk := hk.trans hk2
    have h8k := h82.trans h8'
    by_cases hz : k = 1
    · have h0 : st.regs.rcx.toBitVec - 1#64 = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [← hcx2, hcx3, hz]; rfl
      rw [ite_eq_left h0] at hpc2
      refine .break ⟨hkk, h8k, ?_, hpc2⟩
      rw [h102]; congr 3; omega
    · have h0 : ¬ st.regs.rcx.toBitVec - 1#64 = 0#64 := by
        intro h
        have := congrArg BitVec.toNat h
        rw [← hcx2, hcx3] at this
        simp at this; omega
      rw [ite_eq_right h0] at hpc2
      refine .loop (k - 1) ⟨hpc2, hkk, h8k, hcx3, by omega, by omega, ?_, ?_⟩
        (by omega) (fun _ h => h)
      · rw [hdx2]; congr 3; omega
      · rw [h102]; congr 3; omega

/-- **The count of the block procedure.** From the label `.LblockAsserted`, with the pointer `p` to
the concrete state `B` in `rdi` and the pointer `q` to the block argument `A` in `rsi`, every
execution in kraken's semantics reaches the label `.LblockRoom` when the attestations of the
concrete state and the new attestations of the argument are at most `attCapacity` (`Room`,
`OnBlock/Correctness/Model/Checks.lean`), and the label `.LblockReject` otherwise. The memory, the
stack pointer, the callee-saved registers, the two pointers (`Preserved`) and `r8` are then as they
were. -/
public theorem onBlock_counts (s : MachineData) (A B : List UInt8) (p q : BitVec 64)
    (RA RB : Mem 64 → Prop) (hA : 8 * 54 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hB : 8 * stateQwords ≤ B.length) (hBl : B.length ≤ 2 ^ 64) (hcB : attCount B ≤ attCapacity)
    (hcA : argCount A ≤ blockAttCapacity)
    (hdi : s.regs.rdi.toBitVec = p) (hsi : s.regs.rsi.toBitVec = q)
    (hmA : s.dmem =⋆ Eq (A.At q) ⋆ RA) (hmB : s.dmem =⋆ Eq (B.At p) ⋆ RB) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 175 ∧ Room A B) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 528 ∧ ¬ Room A B)))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 96⟩ := by
  have hrq : stateQwords = 788864 := rfl
  have hcap : blockAttCapacity = 8 := rfl
  have hac : attCapacity = 16 := rfl
  have hcnt : argCount A = (qwordAt A 5).toNat := rfl
  have hnc := newCount_le A B (argCount A)
  -- from `.LblockCounted`, with the count in `r10`
  have tail : ∀ s1 : MachineData, Preserved s s1 → s1.regs.r8 = s.regs.r8 →
      s1.regs.r10.toBitVec = BitVec.ofNat 64 (attCount B + newCount A B (argCount A)) →
      Eventually (step1 (onBlockProg n δt).toExecutable)
        (fun st => Preserved s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧
          ((st.pc = (onBlockProg n δt).toExecutable.addrOf 175 ∧ Room A B) ∨
           (st.pc = (onBlockProg n δt).toExecutable.addrOf 528 ∧ ¬ Room A B)))
        ⟨s1, (onBlockProg n δt).toExecutable.addrOf 171⟩ := by
    intro s1 hp1 h81 h101
    have hval : s1.regs.r10.toBitVec.toNat = attCount B + newCount A B (argCount A) := by
      rw [h101, BitVec.toNat_ofNat]; omega
    refine eventually_weaken _ _ _ _ ?_ (count_tail n s1)
    rintro ⟨s2, pc2⟩ ⟨hp2, h82, (⟨hpc2, hle⟩ | ⟨hpc2, hgt⟩)⟩
    · exact ⟨hp1.trans hp2, h82.trans h81, .inl ⟨hpc2, by unfold Room; omega⟩⟩
    · exact ⟨hp1.trans hp2, h82.trans h81, .inr ⟨hpc2, by unfold Room; omega⟩⟩
  refine eventually_trans _ _ _ _
    (count_head n s A B p q RA RB hA hAl (by omega) hBl hdi hsi hmA hmB) ?_
  rintro ⟨s1, pc1⟩ ⟨hp1, h81, h101, hcx1, hdx1, hpc1⟩
  dsimp only at hp1 h81 h101 hcx1 hdx1 hpc1
  subst hpc1
  by_cases h0 : qwordAt A 5 = 0#64
  · rw [ite_eq_left h0]
    refine tail s1 hp1 h81 ?_
    have hz : argCount A = 0 := by rw [hcnt, h0]; rfl
    rw [h101, hz]
    show qwordAt B 0 = BitVec.ofNat 64 ((qwordAt B 0).toNat + 0)
    rw [Nat.add_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [ite_eq_right h0]
    have hc1 : 1 ≤ argCount A := by
      rcases Nat.eq_zero_or_pos (qwordAt A 5).toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [h]; rfl)) h0
      · exact h
    refine eventually_trans _ _ _ _
      (count_loop n s1 A B p q RA RB (argCount A) rfl hc1 (by omega) hA hAl (by omega) hBl hcB
        (by rw [hp1.2.2.2.2.1]; exact hdi) (by rw [hp1.2.2.2.2.2]; exact hsi) hcx1 hdx1 h101
        (by rw [hp1.2.2.2.1]; exact hmA) (by rw [hp1.2.2.2.1]; exact hmB)) ?_
    rintro ⟨s2, pc2⟩ ⟨hp2, h82, h102, hpc2⟩
    dsimp only at hpc2
    subst hpc2
    exact tail s2 (hp1.trans hp2) (h82.trans h81) h102

end
end GoldilocksAsm
