module

public import GoldilocksAsm.OnBlock.Correctness.Symbolic.Tally
import GoldilocksAsm.Common.Machine.StatusFlags
import Kraken.Tactics
import Kraken.X64.Sep

/-! # The execution of the justification step and of the timeout step of the new block

This file runs the fourth part of the block procedure that writes, in the program
`onBlockProg n δt` (`OnBlock/Program.lean`), in kraken's x86-64 semantics (`step1`). Nothing in it
defines how an instruction executes.

`onBlock_events` runs the program from the label `.LblockPruned`, with the pointer to the item of
the new block in `rdx` and the numbers of validators in its sets `target` and `prog` in `r9` and
`r10`, and says that the execution reaches the label `.LblockEvents` with the chain state of that
item changed as `eventState` (`OnBlock/Correctness/Model/Events.lean`) says. When `target` has a
quorum and, at a height whose previous height is justified, `hF` is `hj`, the entry of the chain
state is justified and becomes its one pending pair, the chain state goes to the next height, and
its three sets are emptied. Otherwise, when `prog` has a quorum and the entry is at least `δt` slots
old, the chain state goes to the next height, and its sets `target` and `prog` are emptied. It
leaves the stack pointer, the callee-saved registers, the two pointers (`Saved`) and `rdx` as they
were, and of the memory it changes the concrete state only.

The proofs follow the program: the justification test (`just_test`), the timeout test
(`time_test`), the writes of the justification (`just_put`), the writes of the next height
(`adv_put`), one turn of the loop that empties the sets (`wipe_turn`), and kraken's loop rule
`tailrec_loop` around it (`wipe_loop`). `events` puts them together. -/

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
    show BitVec.ofInt 64 (Int64.toInt 24) = BitVec.ofNat 64 (8 * 3) from rfl,
    show BitVec.ofInt 64 (Int64.toInt 32) = BitVec.ofNat 64 (8 * 4) from rfl,
    show BitVec.ofInt 64 (Int64.toInt 40) = BitVec.ofNat 64 (8 * 5) from rfl,
    show BitVec.ofInt 64 (Int64.toInt 48) = BitVec.ofNat 64 (8 * 6) from rfl,
    show BitVec.ofInt 64 (Int64.toInt 56) = BitVec.ofNat 64 (8 * 7) from rfl,
    show BitVec.ofInt 64 (Int64.toInt 64) = BitVec.ofNat 64 (8 * 8) from rfl,
    show BitVec.ofInt 64 (Int64.toInt 72) = BitVec.ofNat 64 (8 * 9) from rfl,
    show BitVec.ofInt 64 (Int64.toInt 88) = BitVec.ofNat 64 (8 * 11) from rfl,
    show BitVec.ofInt 64 (Int64.toInt 96) = BitVec.ofNat 64 (8 * 12) from rfl,
    show BitVec.ofInt 64 (Int64.toInt 104) = BitVec.ofNat 64 (8 * 13) from rfl,
    show BitVec.ofInt 64 (Int64.toInt 112) = BitVec.ofNat 64 (8 * 14) from rfl,
    show BitVec.ofInt 64 (Int64.toInt 120) = BitVec.ofNat 64 (8 * 15) from rfl])

/-- What the justification test leaves as it was: what `Saved` says, `rdx`, `r10` and the
memory. -/
private def Same (s st : MachineData) : Prop :=
  Saved s st ∧ st.regs.rdx = s.regs.rdx ∧ st.regs.r10 = s.regs.r10 ∧ st.dmem = s.dmem

private theorem pos_of_ne (x : BitVec 64) (h : ¬ x = 0#64) : 0 < x.toNat := by bv_omega

private theorem succ_of_eq (x y : BitVec 64) (hy : ¬ y = 0#64) (e : x = y - 1#64) :
    x.toNat + 1 = y.toNat := by bv_omega

private theorem eq_of_succ (x y : BitVec 64) (h : x.toNat + 1 = y.toNat) : x = y - 1#64 := by
  bv_omega

section
variable (n : Nat) {δt : Nat} [WellFormedLayout (onBlockProg n δt)]

set_option maxHeartbeats 1600000 in
/-- The justification test in the chain state of the item at the quadword `J` of `X`, with the
cardinality of its set `target` in `r9`. -/
private theorem just_test (hn : n < 2 ^ 64) (s : MachineData) (X : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (J : Nat) (hX : 8 * (J + 3 + chainQwords) ≤ X.length)
    (hXl : X.length ≤ 2 ^ 64) (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * J))
    (h9 : s.regs.r9.toBitVec = BitVec.ofNat 64 (bitCount X (J + 3 + 12) setQwords))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Same s st.data ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 288 ∧
          Justifies ((2 * n + 2) / 3) X (J + 3)) ∨
          (st.pc = (onBlockProg n δt).toExecutable.addrOf 299 ∧
            ¬ Justifies ((2 * n + 2) / 3) X (J + 3))))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 273⟩ := by
  have hsq : setQwords = 16384 := rfl
  have hcq : chainQwords = 49164 := rfl
  have hcount : (BitVec.ofNat 64 (bitCount X (J + 3 + 12) setQwords)).toNat =
      bitCount X (J + 3 + 12) setQwords := by
    have := bitCount_le X (J + 3 + 12) setQwords
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hq : (Int64.ofNat ((2 * n + 2) / 3)).toBitVec.toNat = (2 * n + 2) / 3 := by
    rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have same : ∀ (a b : UInt64) (st : StatusFlags),
      Same s { s with regs := { s.regs with rax := a, r11 := b }, status := st } :=
    fun _ _ _ => ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  have jy : Justifies ((2 * n + 2) / 3) X (J + 3) ↔
      ((2 * n + 2) / 3 ≤ bitCount X (J + 3 + 12) setQwords ∧
        (¬ (0 < (qwordAt X (J + 9)).toNat ∧
            (qwordAt X (J + 9)).toNat + 1 = (qwordAt X (J + 5)).toNat) ∨
          qwordAt X (J + 11) = qwordAt X (J + 9))) := by
    rw [Justifies, show J + 3 + 6 = J + 9 by omega, show J + 3 + 2 = J + 5 by omega,
      show J + 3 + 8 = J + 11 by omega]
  sym =>
  kstep 3
  tactic =>
  rename_i v st0
  refine ite_elim (Effects.All _) _ _ _ (fun hc => ?_) (fun hc => ?_)
  · simp only [v, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, cf_sub,
      decide_eq_true_eq] at hc
    rw [h9, hcount, hq] at hc
    exact Eventually.done _ ⟨⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
      .inr ⟨rfl, fun h => by have := (jy.1 h).1; omega⟩⟩
  · simp only [v, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, cf_sub,
      decide_eq_true_eq, Nat.not_lt] at hc
    rw [h9, hcount, hq] at hc
    clear_value v st0
    sym =>
    kstep 1
    case h_mem => tactic =>
      addrs
      rw [hdx, add_qwords p J 9]
      exact qword_sep (J + 9) hm (by omega) hXl
    case h_len => exact length_qword (J + 9) (by omega)
    kstep 2
    tactic =>
    rename_i v4 st4
    have hv4 : v4 = qwordAt X (J + 9) := by
      simp only [v4, qwordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
        BitVec.and_self]
    by_cases h4 : qwordAt X (J + 9) = 0#64
    · have hz : (v4 == BitVec.zero 64) = true := by rw [hv4, h4]; rfl
      simp only [hz, ↓reduceIte]
      exact Eventually.done _ ⟨⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
        rfl⟩, rfl, rfl, rfl⟩,
        .inl ⟨rfl, jy.2 ⟨hc, .inl fun h => by rw [h4] at h; exact absurd h.1 (by decide)⟩⟩⟩
    · have hz : (v4 == BitVec.zero 64) = false := by rw [hv4]; simpa using h4
      simp only [hz, Bool.false_eq_true, ↓reduceIte]
      clear hz hv4
      clear_value v4
      sym =>
      kstep 1
      case h_mem => tactic =>
        addrs
        rw [hdx, add_qwords p J 5]
        exact qword_sep (J + 5) hm (by omega) hXl
      case h_len => exact length_qword (J + 5) (by omega)
      kstep 2
      tactic =>
      rename_i v5 st5
      have hv5 : v5 = qwordAt X (J + 5) := by
        simp only [v5, qwordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
          BitVec.and_self]
      by_cases h5 : qwordAt X (J + 5) = 0#64
      · have hz : (v5 == BitVec.zero 64) = true := by rw [hv5, h5]; rfl
        simp only [hz, ↓reduceIte]
        exact Eventually.done _ ⟨⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
          rfl⟩, rfl, rfl, rfl⟩,
          .inl ⟨rfl, jy.2 ⟨hc, .inl fun h => by
            rw [h5] at h; exact absurd h.2 (Nat.succ_ne_zero _)⟩⟩⟩
      · have hz : (v5 == BitVec.zero 64) = false := by rw [hv5]; simpa using h5
        simp only [hz, Bool.false_eq_true, ↓reduceIte]
        clear hz hv5
        clear_value v5
        sym =>
        kstep 3
        tactic =>
        rename_i a sa b sb
        have hb : (b == BitVec.zero 64) = decide
          (qwordAt X (J + 9) = qwordAt X (J + 5) - 1#64) := by
          rw [← sub_beq_zero]
          simp only [b, a, qwordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        by_cases he : qwordAt X (J + 9) = qwordAt X (J + 5) - 1#64
        · have hz : (!b == BitVec.zero 64) = false := by rw [hb]; simpa using he
          simp only [hz, Bool.false_eq_true, ↓reduceIte]
          clear hz hb
          clear_value a sa b sb
          sym =>
          kstep 1
          case h_mem => tactic =>
            addrs
            rw [hdx, add_qwords p J 11]
            exact qword_sep (J + 11) hm (by omega) hXl
          case h_len => exact length_qword (J + 11) (by omega)
          kstep 1
          tactic =>
          rename_i v6 st6
          have hv6 : (v6 == BitVec.zero 64) = decide (qwordAt X (J + 11) = qwordAt X (J + 9)) := by
            rw [← sub_beq_zero]
            simp only [v6, qwordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
          by_cases h6 : qwordAt X (J + 11) = qwordAt X (J + 9)
          · have hz : (!v6 == BitVec.zero 64) = false := by rw [hv6]; simpa using h6
            simp only [hz, Bool.false_eq_true, ↓reduceIte]
            exact Eventually.done _ ⟨⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
              rfl, rfl⟩, rfl, rfl,
              rfl⟩, .inl ⟨rfl, jy.2 ⟨hc, .inr h6⟩⟩⟩
          · have hz : (!v6 == BitVec.zero 64) = true := by rw [hv6]; simpa using h6
            simp only [hz, ↓reduceIte]
            refine Eventually.done _ ⟨⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
              rfl, rfl⟩, rfl, rfl,
              rfl⟩, .inr ⟨rfl, fun h => ?_⟩⟩
            rcases (jy.1 h).2 with hp | hp
            · exact hp ⟨pos_of_ne _ h4, succ_of_eq _ _ h5 he⟩
            · exact h6 hp
        · have hz : (!b == BitVec.zero 64) = true := by rw [hb]; simpa using he
          simp only [hz, ↓reduceIte]
          exact Eventually.done _ ⟨⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl,
            rfl⟩, .inl ⟨rfl, jy.2 ⟨hc, .inl fun h => he (eq_of_succ _ _ h.2)⟩⟩⟩

set_option maxHeartbeats 1600000 in
/-- The timeout test in the chain state of the item at the quadword `J` of `X`, with the
cardinality of its set `prog` in `r10`. When it holds, the number of quadwords of `target` and
`prog` is in `rcx`. -/
private theorem time_test (hn : n < 2 ^ 64) (hδ : δt < 2 ^ 64) (s : MachineData) (X : List UInt8)
    (p : BitVec 64) (R : Mem 64 → Prop) (J : Nat) (hX : 8 * (J + 3 + chainQwords) ≤ X.length)
    (hXl : X.length ≤ 2 ^ 64) (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * J))
    (h10 : s.regs.r10.toBitVec =
      BitVec.ofNat 64 (bitCount X (J + 3 + 12 + setQwords) setQwords))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Saved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧ st.data.dmem = s.dmem ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 310 ∧
            st.data.regs.rcx.toBitVec = BitVec.ofNat 64 (2 * setQwords) ∧
            TimesOut ((2 * n + 2) / 3) δt X (J + 3)) ∨
          (st.pc = (onBlockProg n δt).toExecutable.addrOf 325 ∧
            ¬ TimesOut ((2 * n + 2) / 3) δt X (J + 3))))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 299⟩ := by
  have hsq : setQwords = 16384 := rfl
  have hcq : chainQwords = 49164 := rfl
  have hcount : (BitVec.ofNat 64 (bitCount X (J + 3 + 12 + setQwords) setQwords)).toNat =
      bitCount X (J + 3 + 12 + setQwords) setQwords := by
    have := bitCount_le X (J + 3 + 12 + setQwords) setQwords
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hq : (Int64.ofNat ((2 * n + 2) / 3)).toBitVec.toNat = (2 * n + 2) / 3 := by
    rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hd : (Int64.ofNat δt).toBitVec.toNat = δt := by
    rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hδ]
  have ty : TimesOut ((2 * n + 2) / 3) δt X (J + 3) ↔
      ((2 * n + 2) / 3 ≤ bitCount X (J + 3 + 12 + setQwords) setQwords ∧
        (qwordAt X (J + 7)).toNat + δt ≤ (qwordAt X (J + 4)).toNat) := by
    rw [TimesOut, show J + 3 + 4 = J + 7 by omega, show J + 3 + 1 = J + 4 by omega]
  sym =>
  kstep 3
  tactic =>
  rename_i v st0
  refine ite_elim (Effects.All _) _ _ _ (fun hc => ?_) (fun hc => ?_)
  · simp only [v, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, cf_sub,
      decide_eq_true_eq] at hc
    rw [h10, hcount, hq] at hc
    exact Eventually.done _ ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl,
      .inr ⟨rfl, fun h => by have := (ty.1 h).1; omega⟩⟩
  · simp only [v, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, cf_sub,
      decide_eq_true_eq, Nat.not_lt] at hc
    rw [h10, hcount, hq] at hc
    clear_value v st0
    sym =>
    kstep 1
    case h_mem => tactic =>
      addrs
      rw [hdx, add_qwords p J 7]
      exact qword_sep (J + 7) hm (by omega) hXl
    case h_len => exact length_qword (J + 7) (by omega)
    kstep 3
    tactic =>
    rename_i w sw
    have e7 : BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop (8 * (J + 7)) X))) =
        qwordAt X (J + 7) := rfl
    refine ite_elim (Effects.All _) _ _ _ (fun hc2 => ?_) (fun hc2 => ?_)
    · simp only [w, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, cf_add,
        decide_eq_true_eq] at hc2
      rw [e7, hd] at hc2
      exact Eventually.done _ ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl,
        .inr ⟨rfl, fun h => by
          have := (ty.1 h).2
          have := (qwordAt X (J + 4)).isLt
          omega⟩⟩
    · simp only [w, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, cf_add,
        decide_eq_true_eq, Nat.not_le] at hc2
      rw [e7, hd] at hc2
      have hw : w.toNat = δt + (qwordAt X (J + 7)).toNat := by
        simp only [w, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
          BitVec.toNat_add]
        rw [e7, hd]
        exact Nat.mod_eq_of_lt hc2
      clear_value w sw
      sym =>
      kstep 1
      case h_mem => tactic =>
        addrs
        rw [hdx, add_qwords p J 4]
        exact qword_sep (J + 4) hm (by omega) hXl
      case h_len => exact length_qword (J + 4) (by omega)
      kstep 1
      tactic =>
      rename_i v3 st3
      have e4 : BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop (8 * (J + 4)) X))) =
          qwordAt X (J + 4) := rfl
      refine ite_elim (Effects.All _) _ _ _ (fun hc3 => ?_) (fun hc3 => ?_)
      · simp only [v3, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, cf_sub,
          decide_eq_true_eq] at hc3
        rw [e4, hw] at hc3
        exact Eventually.done _ ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl,
          .inr ⟨rfl, fun h => by have := (ty.1 h).2; omega⟩⟩
      · simp only [v3, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, cf_sub,
          decide_eq_true_eq, Nat.not_lt] at hc3
        rw [e4, hw] at hc3
        clear_value v3 st3
        sym =>
        kstep 1
        tactic =>
        exact Eventually.done _ ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl,
          .inl ⟨rfl, rfl, ty.2 ⟨hc, by omega⟩⟩⟩

set_option maxHeartbeats 3200000 in
/-- The justification in the chain state of the item at the quadword `J` of `X`: the writes of
`justifyChain`, and the number of quadwords of the three sets in `rcx`. -/
private theorem just_put (s : MachineData) (X : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (J : Nat) (hX : 8 * (J + 3 + chainQwords) ≤ X.length)
    (hXl : X.length ≤ 2 ^ 64) (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * J))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Saved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.rcx.toBitVec = BitVec.ofNat 64 (3 * setQwords) ∧
        (st.data.dmem =⋆ Eq ((justifyChain X (J + 3)).At p) ⋆ R) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 310)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 288⟩ := by
  have hcq : chainQwords = 49164 := rfl
  have hmX : Holds s.dmem X p R (J + 3 + chainQwords) := ⟨hm, hX, hXl⟩
  have l1 := length_setQword (B := X) (j := J + 8) (qwordAt X (J + 6)) (by omega)
  have l2 := length_setQword (B := setQword X (J + 8) (qwordAt X (J + 6))) (j := J + 14)
    (qwordAt X (J + 6)) (by omega)
  have e5 : (qwordAt (setQword (setQword X (J + 8) (qwordAt X (J + 6))) (J + 14)
    (qwordAt X (J + 6))) (J + 5)) = qwordAt X (J + 5) := by
    rw [qwordAt_setQword_ne _ (by omega) (by omega), qwordAt_setQword_ne _ (by omega) (by omega)]
  have e : justifyChain X (J + 3) =
    (setQword (setQword (setQword (setQword (setQword X (J + 8) (qwordAt X (J + 6))) (J + 14)
    (qwordAt X (J + 6))) (J + 9) (qwordAt (setQword (setQword X (J + 8) (qwordAt X (J + 6)))
    (J + 14) (qwordAt X (J + 6))) (J + 5))) (J + 13) (qwordAt (setQword (setQword X (J + 8)
    (qwordAt X (J + 6))) (J + 14) (qwordAt X (J + 6))) (J + 5))) (J + 12) 1#64) := by
    rw [e5, justifyChain, show J + 3 + 5 = J + 8 by omega, show J + 3 + 3 = J + 6 by omega,
      show J + 3 + 11 = J + 14 by omega, show J + 3 + 6 = J + 9 by omega,
      show J + 3 + 2 = J + 5 by omega, show J + 3 + 10 = J + 13 by omega,
      show J + 3 + 9 = J + 12 by omega]
  rw [e]
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdx, add_qwords p J 6]
    exact Holds.qword hmX (J + 6) (by omega)
  case h_len => exact Holds.len hmX (J + 6) (by omega)
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdx, add_qwords p J 8]
    exact Holds.qword hmX (J + 8) (by omega)
  case h_len => exact Holds.len hmX (J + 8) (by omega)
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdx, add_qwords p J 8, add_qwords p J 14]
    exact Holds.qword (Holds.store hmX (J + 8) (qwordAt X (J + 6)) (by omega)) (J + 14) (by omega)
  case h_len =>
    exact Holds.len (Holds.store hmX (J + 8) (qwordAt X (J + 6)) (by omega)) (J + 14) (by omega)
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdx, add_qwords p J 8, add_qwords p J 14, add_qwords p J 5]
    exact Holds.qword (Holds.store (Holds.store hmX (J + 8) (qwordAt X (J + 6)) (by omega)) (J + 14)
      (qwordAt X (J + 6)) (by omega)) (J + 5) (by omega)
  case h_len =>
    exact Holds.len (Holds.store (Holds.store hmX (J + 8) (qwordAt X (J + 6)) (by omega)) (J + 14)
      (qwordAt X (J + 6)) (by omega)) (J + 5) (by omega)
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdx, add_qwords p J 8, add_qwords p J 14, add_qwords p J 9]
    exact Holds.qword (Holds.store (Holds.store hmX (J + 8) (qwordAt X (J + 6)) (by omega)) (J + 14)
      (qwordAt X (J + 6)) (by omega)) (J + 9) (by omega)
  case h_len =>
    exact Holds.len (Holds.store (Holds.store hmX (J + 8) (qwordAt X (J + 6)) (by omega)) (J + 14)
      (qwordAt X (J + 6)) (by omega)) (J + 9) (by omega)
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdx, add_qwords p J 8, add_qwords p J 14, add_qwords p J 9, add_qwords p J 13]
    exact Holds.qword (Holds.store (Holds.store (Holds.store hmX (J + 8) (qwordAt X (J + 6))
      (by omega)) (J + 14) (qwordAt X (J + 6)) (by omega)) (J + 9)
      (qwordAt (setQword (setQword X (J + 8) (qwordAt X (J + 6))) (J + 14) (qwordAt X (J + 6)))
      (J + 5)) (by omega)) (J + 13) (by omega)
  case h_len =>
    exact Holds.len (Holds.store (Holds.store (Holds.store hmX (J + 8) (qwordAt X (J + 6))
      (by omega)) (J + 14) (qwordAt X (J + 6)) (by omega)) (J + 9)
      (qwordAt (setQword (setQword X (J + 8) (qwordAt X (J + 6))) (J + 14) (qwordAt X (J + 6)))
      (J + 5)) (by omega)) (J + 13) (by omega)
  tactic =>
  sym =>
  kstep 2
  case h_mem => tactic =>
    addrs
    rw [hdx, add_qwords p J 8, add_qwords p J 14, add_qwords p J 9, add_qwords p J 13,
      add_qwords p J 12]
    exact Holds.qword (Holds.store (Holds.store (Holds.store (Holds.store hmX (J + 8)
      (qwordAt X (J + 6)) (by omega)) (J + 14) (qwordAt X (J + 6)) (by omega)) (J + 9)
      (qwordAt (setQword (setQword X (J + 8) (qwordAt X (J + 6))) (J + 14) (qwordAt X (J + 6)))
      (J + 5)) (by omega)) (J + 13) (qwordAt (setQword (setQword X (J + 8) (qwordAt X (J + 6)))
      (J + 14) (qwordAt X (J + 6))) (J + 5)) (by omega)) (J + 12) (by omega)
  case h_len =>
    exact Holds.len (Holds.store (Holds.store (Holds.store (Holds.store hmX (J + 8)
      (qwordAt X (J + 6)) (by omega)) (J + 14) (qwordAt X (J + 6)) (by omega)) (J + 9)
      (qwordAt (setQword (setQword X (J + 8) (qwordAt X (J + 6))) (J + 14) (qwordAt X (J + 6)))
      (J + 5)) (by omega)) (J + 13) (qwordAt (setQword (setQword X (J + 8) (qwordAt X (J + 6)))
      (J + 14) (qwordAt X (J + 6))) (J + 5)) (by omega)) (J + 12) (by omega)
  tactic =>
  sym =>
  kstep 2
  tactic =>
  refine Eventually.done _ ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl, ?_, rfl⟩
  have hs := (Holds.store (Holds.store (Holds.store (Holds.store (Holds.store hmX (J + 8)
    (qwordAt X (J + 6)) (by omega)) (J + 14) (qwordAt X (J + 6)) (by omega)) (J + 9)
    (qwordAt (setQword (setQword X (J + 8) (qwordAt X (J + 6))) (J + 14) (qwordAt X (J + 6)))
    (J + 5)) (by omega)) (J + 13) (qwordAt (setQword (setQword X (J + 8) (qwordAt X (J + 6)))
    (J + 14) (qwordAt X (J + 6))) (J + 5)) (by omega)) (J + 12) 1#64 (by omega)).1
  addrs
  rw [hdx, add_qwords p J 8, add_qwords p J 14, add_qwords p J 9, add_qwords p J 13,
    add_qwords p J 12]
  exact hs

set_option maxHeartbeats 3200000 in
/-- The next height in the chain state of the item at the quadword `J` of `X`: the writes of
`advanceChain`, the pointer to its sets in `r8`, and zero in `rax`. -/
private theorem adv_put (s : MachineData) (X : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (J : Nat) (hX : 8 * (J + 3 + chainQwords) ≤ X.length)
    (hXl : X.length ≤ 2 ^ 64) (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * J))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Saved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.rcx = s.regs.rcx ∧
        st.data.regs.r8.toBitVec = p + BitVec.ofNat 64 (8 * (J + 15)) ∧
        st.data.regs.rax.toBitVec = 0#64 ∧
        (st.data.dmem =⋆ Eq ((advanceChain X (J + 3) 0).At p) ⋆ R) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 320)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 310⟩ := by
  have hcq : chainQwords = 49164 := rfl
  have hmX : Holds s.dmem X p R (J + 3 + chainQwords) := ⟨hm, hX, hXl⟩
  have l1 := length_setQword (B := X) (j := J + 5) (qwordAt X (J + 5) + 1#64) (by omega)
  have l2 := length_setQword (B := setQword X (J + 5) (qwordAt X (J + 5) + 1#64)) (j := J + 6)
    (qwordAt (setQword X (J + 5) (qwordAt X (J + 5) + 1#64)) (J + 3)) (by omega)
  have e3 : qwordAt (setQword X (J + 5) (qwordAt X (J + 5) + 1#64)) (J + 3) = qwordAt X (J + 3) :=
    qwordAt_setQword_ne _ (by omega) (by omega)
  have e4 : qwordAt (setQword (setQword X (J + 5) (qwordAt X (J + 5) + 1#64)) (J + 6)
      (qwordAt (setQword X (J + 5) (qwordAt X (J + 5) + 1#64)) (J + 3))) (J + 4) =
      qwordAt X (J + 4) := by
    rw [qwordAt_setQword_ne _ (by omega) (by omega), qwordAt_setQword_ne _ (by omega) (by omega)]
  have e : advanceChain X (J + 3) 0 =
      setQword (setQword (setQword X (J + 5) (qwordAt X (J + 5) + 1#64)) (J + 6)
        (qwordAt (setQword X (J + 5) (qwordAt X (J + 5) + 1#64)) (J + 3))) (J + 7)
        (qwordAt (setQword (setQword X (J + 5) (qwordAt X (J + 5) + 1#64)) (J + 6)
          (qwordAt (setQword X (J + 5) (qwordAt X (J + 5) + 1#64)) (J + 3))) (J + 4)) := by
    rw [e4, e3, advanceChain, wipe, show J + 3 + 2 = J + 5 by omega,
      show J + 3 + 3 = J + 6 by omega, show J + 3 + 4 = J + 7 by omega,
      show J + 3 + 1 = J + 4 by omega]
  rw [e]
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdx, add_qwords p J 5]
    exact Holds.qword hmX (J + 5) (by omega)
  case h_len => exact Holds.len hmX (J + 5) (by omega)
  kstep 2
  case h_mem => tactic =>
    addrs
    rw [hdx, add_qwords p J 5]
    exact Holds.qword hmX (J + 5) (by omega)
  case h_len => exact Holds.len hmX (J + 5) (by omega)
  tactic =>
  rename_i k sk
  have hk : k = qwordAt X (J + 5) + 1#64 := by
    simp only [k, qwordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact BitVec.add_comm _ _
  clear_value k sk
  subst hk
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdx, add_qwords p J 5, add_qwords p J 3]
    exact Holds.qword (Holds.store hmX (J + 5) (qwordAt X (J + 5) + 1#64) (by omega))
      (J + 3) (by omega)
  case h_len =>
    exact Holds.len (Holds.store hmX (J + 5) (qwordAt X (J + 5) + 1#64) (by omega))
      (J + 3) (by omega)
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdx, add_qwords p J 5, add_qwords p J 6]
    exact Holds.qword (Holds.store hmX (J + 5) (qwordAt X (J + 5) + 1#64) (by omega))
      (J + 6) (by omega)
  case h_len =>
    exact Holds.len (Holds.store hmX (J + 5) (qwordAt X (J + 5) + 1#64) (by omega))
      (J + 6) (by omega)
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdx, add_qwords p J 5, add_qwords p J 6, add_qwords p J 4]
    exact Holds.qword (Holds.store (Holds.store hmX (J + 5) (qwordAt X (J + 5) + 1#64) (by omega))
      (J + 6) (qwordAt (setQword X (J + 5) (qwordAt X (J + 5) + 1#64)) (J + 3)) (by omega))
      (J + 4) (by omega)
  case h_len =>
    exact Holds.len (Holds.store (Holds.store hmX (J + 5) (qwordAt X (J + 5) + 1#64) (by omega))
      (J + 6) (qwordAt (setQword X (J + 5) (qwordAt X (J + 5) + 1#64)) (J + 3)) (by omega))
      (J + 4) (by omega)
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdx, add_qwords p J 5, add_qwords p J 6, add_qwords p J 7]
    exact Holds.qword (Holds.store (Holds.store hmX (J + 5) (qwordAt X (J + 5) + 1#64) (by omega))
      (J + 6) (qwordAt (setQword X (J + 5) (qwordAt X (J + 5) + 1#64)) (J + 3)) (by omega))
      (J + 7) (by omega)
  case h_len =>
    exact Holds.len (Holds.store (Holds.store hmX (J + 5) (qwordAt X (J + 5) + 1#64) (by omega))
      (J + 6) (qwordAt (setQword X (J + 5) (qwordAt X (J + 5) + 1#64)) (J + 3)) (by omega))
      (J + 7) (by omega)
  tactic =>
  sym =>
  kstep 2
  tactic =>
  rename_i z sz
  refine Eventually.done _ ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl,
    rfl, ?_, ?_, ?_,
    rfl⟩
  · addrs
    rw [hdx, add_qwords p J 15]
  · simp only [z, BitVec.xor_self]
  · have hs := (Holds.store (Holds.store (Holds.store hmX (J + 5) (qwordAt X (J + 5) + 1#64)
    (by omega)) (J + 6) (qwordAt (setQword X (J + 5) (qwordAt X (J + 5) + 1#64)) (J + 3))
    (by omega)) (J + 7) (qwordAt (setQword (setQword X (J + 5) (qwordAt X (J + 5) + 1#64)) (J + 6)
    (qwordAt (setQword X (J + 5) (qwordAt X (J + 5) + 1#64)) (J + 3))) (J + 4)) (by omega)).1
    addrs
    rw [hdx, add_qwords p J 5, add_qwords p J 6, add_qwords p J 7]
    exact hs

/-- One turn of the loop that empties the sets, in memory that holds the bytes `X`: the quadword `m`
that `r8` points to becomes zero, and the pointer goes on. -/
private theorem wipe_turn (s : MachineData) (X : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (m : Nat) (hX : 8 * m + 8 ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (h8 : s.regs.r8.toBitVec = p + BitVec.ofNat 64 (8 * m))
    (hax : s.regs.rax.toBitVec = 0#64) (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Saved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.rax = s.regs.rax ∧
        st.data.regs.r8.toBitVec = s.regs.r8.toBitVec + 8#64 ∧
        st.data.regs.rcx.toBitVec = s.regs.rcx.toBitVec - 1#64 ∧
        (st.data.dmem =⋆ Eq ((setQword X m 0#64).At p) ⋆ R) ∧
        st.pc = (if s.regs.rcx.toBitVec - 1#64 = 0#64
          then (onBlockProg n δt).toExecutable.addrOf 325
          else (onBlockProg n δt).toExecutable.addrOf 320))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 320⟩ := by
  have hmX : Holds s.dmem X p R (m + 1) := ⟨hm, by omega, hXl⟩
  have hs : (Mem.storeInt s.dmem (p + BitVec.ofNat 64 (8 * m)) 8 s.regs.rax.toBitVec.toInt) =⋆
      Eq ((setQword X m 0#64).At p) ⋆ R := by
    rw [← hax]; exact (Holds.store hmX m s.regs.rax.toBitVec (by omega)).1
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [h8]
    exact Holds.qword hmX m (by omega)
  case h_len => exact Holds.len hmX m (by omega)
  tactic =>
  sym =>
  kstep 3
  tactic =>
  rename_i k8 st1 a' st3
  have hk8 : k8 = s.regs.r8.toBitVec + 8#64 := by
    simp only [k8, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact BitVec.add_comm _ _
  have ha' : a' = s.regs.rcx.toBitVec - 1#64 := by
    simp only [a', Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  by_cases h0 : s.regs.rcx.toBitVec - 1#64 = 0#64
  · have hz : (!a' == BitVec.zero 64) = false := by rw [ha', h0]; rfl
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    refine Eventually.done _ ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl,
      rfl, hk8, ha', ?_,
      (ite_eq_left h0).symm⟩
    addrs
    rw [h8]
    exact hs
  · have hz : (!a' == BitVec.zero 64) = true := by rw [ha']; simpa using h0
    simp only [hz, ↓reduceIte]
    refine Eventually.done _ ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl,
      rfl, hk8, ha', ?_,
      (ite_eq_right h0).symm⟩
    addrs
    rw [h8]
    exact hs

/-- The loop that empties the sets, in memory that holds the bytes `X`: `K` quadwords, at least one,
from the quadword `c` on. -/
private theorem wipe_loop (s : MachineData) (X : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (c K : Nat) (hK1 : 1 ≤ K) (hX : 8 * (c + K) ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (h8 : s.regs.r8.toBitVec = p + BitVec.ofNat 64 (8 * c))
    (hax : s.regs.rax.toBitVec = 0#64) (hcx : s.regs.rcx.toBitVec.toNat = K)
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Saved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧
        (st.data.dmem =⋆ Eq ((wipe X c K).At p) ⋆ R) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 325)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 320⟩ := by
  refine tailrec_loop
    (onLoop := fun (k : Nat) st => st.pc = (onBlockProg n δt).toExecutable.addrOf 320 ∧
      Saved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧ st.data.regs.rax = s.regs.rax ∧
      st.data.regs.rcx.toBitVec.toNat = k ∧ 1 ≤ k ∧ k ≤ K ∧
      st.data.regs.r8.toBitVec = p + BitVec.ofNat 64 (8 * (c + (K - k))) ∧
      (st.data.dmem =⋆ Eq ((wipe X c (K - k)).At p) ⋆ R))
    (onExit := fun _ st => Saved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧
        (st.data.dmem =⋆ Eq ((wipe X c K).At p) ⋆ R) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 325)
    (· < ·) Nat.lt_wfRel.wf K ?_ ?_ (fun _ h => h)
  · refine ⟨rfl, Saved.refl s, rfl, rfl, hcx, hK1, Nat.le_refl K, ?_, ?_⟩
    · rw [h8, Nat.sub_self, Nat.add_zero]
    · rw [Nat.sub_self]; exact hm
  · rintro k ⟨st, pc⟩ ⟨hpc, hk, hdx', hax', hcx', hk1, hkK, h8', hm'⟩
    dsimp only at hpc hk hdx' hax' hcx' h8' hm'
    subst hpc
    have hlen : (wipe X c (K - k)).length = X.length := length_wipe (by omega)
    refine eventually_weaken _ _ _ _ ?_
      (wipe_turn n st (wipe X c (K - k)) p R (c + (K - k)) (by rw [hlen]; omega)
        (by rw [hlen]; exact hXl) h8' (by rw [hax']; exact hax) hm')
    rintro ⟨st2, pc2⟩ ⟨hk2, hdx2, hax2, h82, hcx2, hm2, hpc2⟩
    dsimp only at hk2 hdx2 hax2 h82 hcx2 hm2 hpc2
    have hm3 : st2.dmem =⋆ Eq ((wipe X c (K - k + 1)).At p) ⋆ R := hm2
    have h83 : st2.regs.r8.toBitVec = p + BitVec.ofNat 64 (8 * (c + (K - k + 1))) := by
      rw [h82, h8', show (8#64 : BitVec 64) = BitVec.ofNat 64 (8 * 1) from rfl, add_qwords,
        Nat.add_assoc]
    have hcx3 : st2.regs.rcx.toBitVec.toNat = k - 1 := by
      rw [hcx2, BitVec.toNat_sub, hcx']
      have := st.regs.rcx.toBitVec.isLt
      simp only [show (1#64).toNat = 1 from rfl]
      omega
    have hkk := hk.trans hk2
    have hdd := hdx2.trans hdx'
    by_cases hz : k = 1
    · have h0 : st.regs.rcx.toBitVec - 1#64 = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [← hcx2, hcx3, hz]; rfl
      rw [ite_eq_left h0] at hpc2
      refine .break ⟨hkk, hdd, ?_, hpc2⟩
      rw [show K - k + 1 = K by omega] at hm3
      exact hm3
    · have h0 : ¬ st.regs.rcx.toBitVec - 1#64 = 0#64 := by
        intro h
        have := congrArg BitVec.toNat h
        rw [← hcx2, hcx3] at this
        simp at this; omega
      rw [ite_eq_right h0] at hpc2
      have e : K - k + 1 = K - (k - 1) := by omega
      refine .loop (k - 1) ⟨hpc2, hkk, hdd, hax2.trans hax', hcx3, by omega, by omega, ?_, ?_⟩
        (by omega) (fun _ h => h)
      · rw [h83, e]
      · rw [← e]; exact hm3

/-- The justification step and the timeout step in the chain state of the item at the quadword `J`
of `X`, with the cardinalities of its sets `target` and `prog` in `r9` and `r10`: from the label
`.LblockPruned` to the label `.LblockEvents`. -/
private theorem events (hn : n < 2 ^ 64) (hδ : δt < 2 ^ 64) (s : MachineData) (X : List UInt8)
    (p : BitVec 64) (R : Mem 64 → Prop) (J : Nat) (hX : 8 * (J + 3 + chainQwords) ≤ X.length)
    (hXl : X.length ≤ 2 ^ 64) (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * J))
    (h9 : s.regs.r9.toBitVec = BitVec.ofNat 64 (bitCount X (J + 3 + 12) setQwords))
    (h10 : s.regs.r10.toBitVec =
      BitVec.ofNat 64 (bitCount X (J + 3 + 12 + setQwords) setQwords))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Saved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧
        (st.data.dmem =⋆ Eq ((eventChain ((2 * n + 2) / 3) δt X (J + 3)).At p) ⋆ R) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 325)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 273⟩ := by
  have hsq : setQwords = 16384 := rfl
  have hcq : chainQwords = 49164 := rfl
  refine eventually_trans _ _ _ _ (just_test n hn s X p R J hX hXl hdx h9 hm) ?_
  rintro ⟨s1, pc1⟩ ⟨hS, hpc1⟩
  dsimp only at hS hpc1
  have hs1 : Saved s s1 := hS.1
  have hd1 : s1.regs.rdx = s.regs.rdx := hS.2.1
  have hm1 : s1.dmem = s.dmem := hS.2.2.2
  rcases hpc1 with ⟨hpc1, hj⟩ | ⟨hpc1, hj⟩
  · subst hpc1
    have e : eventChain ((2 * n + 2) / 3) δt X (J + 3) =
        advanceChain (justifyChain X (J + 3)) (J + 3) (3 * setQwords) := ite_eq_left hj
    have e2 : advanceChain (justifyChain X (J + 3)) (J + 3) (3 * setQwords) =
        wipe (advanceChain (justifyChain X (J + 3)) (J + 3) 0) (J + 15) (3 * setQwords) := by
      rw [advanceChain, advanceChain, wipe, show J + 3 + 12 = J + 15 by omega]
    rw [e, e2]
    have hl : (justifyChain X (J + 3)).length = X.length := length_justifyChain (by omega)
    have hl3 : (advanceChain (justifyChain X (J + 3)) (J + 3) 0).length = X.length := by
      rw [length_advanceChain (by rw [hl]; omega), hl]
    refine eventually_trans _ _ _ _
      (just_put n s1 X p R J hX hXl (by rw [hd1]; exact hdx) (by rw [hm1]; exact hm)) ?_
    rintro ⟨s2, pc2⟩ ⟨hs2, hd2, hc2, hm2, hpc2⟩
    dsimp only at hs2 hd2 hc2 hm2 hpc2
    subst hpc2
    refine eventually_trans _ _ _ _
      (adv_put n s2 (justifyChain X (J + 3)) p R J (by rw [hl]; exact hX) (by rw [hl]; exact hXl)
        (by rw [hd2, hd1]; exact hdx) hm2) ?_
    rintro ⟨s3, pc3⟩ ⟨hs3, hd3, hc3, h83, hax3, hm3, hpc3⟩
    dsimp only at hs3 hd3 hc3 h83 hax3 hm3 hpc3
    subst hpc3
    refine eventually_weaken _ _ _ _ ?_
      (wipe_loop n s3 (advanceChain (justifyChain X (J + 3)) (J + 3) 0) p R (J + 15)
        (3 * setQwords) (by omega) (by rw [hl3]; omega) (by rw [hl3]; exact hXl) h83 hax3
        (by rw [hc3, hc2]; rfl) hm3)
    rintro ⟨s4, pc4⟩ ⟨hs4, hd4, hm4, hpc4⟩
    dsimp only at hs4 hd4 hm4 hpc4
    exact ⟨((hs1.trans hs2).trans hs3).trans hs4, ((hd4.trans hd3).trans hd2).trans hd1, hm4,
      hpc4⟩
  · subst hpc1
    refine eventually_trans _ _ _ _
      (time_test n hn hδ s1 X p R J hX hXl (by rw [hd1]; exact hdx)
        (by rw [hS.2.2.1]; exact h10) (by rw [hm1]; exact hm)) ?_
    rintro ⟨s2, pc2⟩ ⟨hs2, hd2, hm2, hpc2⟩
    dsimp only at hs2 hd2 hm2 hpc2
    rcases hpc2 with ⟨hpc2, hc2, ht⟩ | ⟨hpc2, ht⟩
    · subst hpc2
      have e : eventChain ((2 * n + 2) / 3) δt X (J + 3) =
          advanceChain X (J + 3) (2 * setQwords) := (ite_eq_right hj).trans (ite_eq_left ht)
      have e2 : advanceChain X (J + 3) (2 * setQwords) =
          wipe (advanceChain X (J + 3) 0) (J + 15) (2 * setQwords) := by
        rw [advanceChain, advanceChain, wipe, show J + 3 + 12 = J + 15 by omega]
      rw [e, e2]
      have hl3 : (advanceChain X (J + 3) 0).length = X.length := length_advanceChain (by omega)
      refine eventually_trans _ _ _ _
        (adv_put n s2 X p R J hX hXl (by rw [hd2, hd1]; exact hdx)
          (by rw [hm2, hm1]; exact hm)) ?_
      rintro ⟨s3, pc3⟩ ⟨hs3, hd3, hc3, h83, hax3, hm3, hpc3⟩
      dsimp only at hs3 hd3 hc3 h83 hax3 hm3 hpc3
      subst hpc3
      refine eventually_weaken _ _ _ _ ?_
        (wipe_loop n s3 (advanceChain X (J + 3) 0) p R (J + 15) (2 * setQwords) (by omega)
          (by rw [hl3]; omega) (by rw [hl3]; exact hXl) h83 hax3 (by rw [hc3, hc2]; rfl) hm3)
      rintro ⟨s4, pc4⟩ ⟨hs4, hd4, hm4, hpc4⟩
      dsimp only at hs4 hd4 hm4 hpc4
      exact ⟨((hs1.trans hs2).trans hs3).trans hs4, ((hd4.trans hd3).trans hd2).trans hd1, hm4,
        hpc4⟩
    · have e : eventChain ((2 * n + 2) / 3) δt X (J + 3) = X :=
        (ite_eq_right hj).trans (ite_eq_right ht)
      rw [e]
      exact Eventually.done _ ⟨hs1.trans hs2, hd2.trans hd1, by rw [hm2, hm1]; exact hm, hpc2⟩

/-- **The justification step and the timeout step of the new block.** From the label
`.LblockPruned`, with the pointer `p` to the concrete state in `rdi`, in `rdx` the pointer to the
item of the new block, whose chain state has gone through the finality step (`finalState`), and in
`r9` and `r10` the numbers of validators in its sets `target` and `prog`, every execution in
kraken's semantics reaches the label `.LblockEvents` with that chain state changed as `eventState`
(`OnBlock/Correctness/Model/Events.lean`) says. When `target` has a quorum and, at a height whose
previous height is justified, `hF` is `hj`, the entry of the chain state becomes its `J` and `hj`
and its one pending pair, the chain state goes to the next height, and its three sets are emptied.
Otherwise, when `prog` has a quorum and the entry is at least `δt` slots old, the chain state goes
to the next height, and its sets `target` and `prog` are emptied. The stack pointer, the
callee-saved registers, the two pointers (`Saved`) and `rdx` are as they were, and so is the memory
outside the concrete state. -/
public theorem onBlock_events (hn : n < 2 ^ 64) (hδ : δt < 2 ^ 64) (s : MachineData)
    (A B : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop) (i : Nat)
    (hB : 8 * stateQwords ≤ B.length) (hBl : B.length ≤ 2 ^ 64)
    (hc : blockCount B < blockCapacity)
    (hv : ∀ k < (qwordAt A 5).toNat, (qwordAt A (6 + 6 * k)).toNat < validatorLimit)
    (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * blockAt (blockCount B)))
    (h9 : s.regs.r9.toBitVec = BitVec.ofNat 64
      (bitCount (finalState n A B i) (blockAt (blockCount B) + 3 + 12) setQwords))
    (h10 : s.regs.r10.toBitVec = BitVec.ofNat 64
      (bitCount (finalState n A B i) (blockAt (blockCount B) + 3 + 12 + setQwords) setQwords))
    (hm : s.dmem =⋆ Eq ((finalState n A B i).At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Saved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧
        (st.data.dmem =⋆ Eq ((eventState n δt A B i).At p) ⋆ R) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 325)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 273⟩ := by
  have e : blockAt (blockCount B) = 102 + 49167 * blockCount B := rfl
  have h1 : chainQwords = 49164 := rfl
  have h2 : stateQwords = 788864 := rfl
  have h3 : blockCapacity = 16 := rfl
  exact events n hn hδ s (finalState n A B i) p R (blockAt (blockCount B))
    (by rw [length_finalState hB hc hv]; omega) (by rw [length_finalState hB hc hv]; exact hBl)
    hdx h9 h10 hm

end
end GoldilocksAsm
