module

public import GoldilocksAsm.ToFrame.Program
public import GoldilocksAsm.ToFrame.Correctness.Model
import GoldilocksAsm.Common.Machine.StatusFlags
import GoldilocksAsm.Common.Machine.Walk
import Kraken.Tactics
import Kraken.X64.Sep
public import Kraken.X64.ProcSpec
public import Kraken.X64.SysV

/-! # The execution of the FG frame, in terms of quadwords

`toFrame_exec` runs the program `toFrameProg` (`ToFrame/Program.lean`) in kraken's x86-64 semantics
(`step1`), from its entry to the return address, and says what the frame output holds afterwards
(`FrameHolds`, `ToFrame/Correctness/Model.lean`). Nothing in this file defines how an instruction
executes.

The proof follows the program: the start (`start`), the loop that takes the pointer past the last
block (`end_loop`), the loop over the blocks for the tree (`tree_loop`) and the one for the viable
heads (`head_loop`). Each of the two loops walks up the tree (`Common/Machine/Walk.lean`) once for
each block, to decide whether `F` is an ancestor of it; the second one walks once more, for `J`,
when the heights alone do not decide whether the block is viable. Each loop is kraken's loop rule
`tailrec_loop` around the lemma for one turn. -/

namespace GoldilocksAsm

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

-- `kstep` unfolds kraken's interpreter by definitional reduction, which nests deeply.
set_option maxRecDepth 100000
-- The same list of rewriting rules is used for every memory access, whichever of them apply.
set_option linter.unusedSimpArgs false

/-- What the parts of the procedure change, from the state `s` to the state `st`: the registers
`rax`, `rcx`, `rdx`, `r8` to `r11`, the x86-64 flags and the memory, and nothing else. -/
private def Fixed (s st : MachineData) : Prop :=
  ∃ (a c d r8 r9 r10 r11 : UInt64) (f : StatusFlags) (m : Mem 64),
    st = { s with
      regs := { s.regs with
        rax := a, rcx := c, rdx := d, r8 := r8, r9 := r9, r10 := r10, r11 := r11 },
      status := f, dmem := m }

private theorem Fixed.refl (s : MachineData) : Fixed s s := ⟨_, _, _, _, _, _, _, _, _, rfl⟩

private theorem Fixed.trans {a b c : MachineData} (h1 : Fixed a b) (h2 : Fixed b c) :
    Fixed a c := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := h1
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := h2
  exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩

private theorem Fixed.rdi {s st : MachineData} (h : Fixed s st) : st.regs.rdi = s.regs.rdi := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := h; rfl

private theorem Fixed.rsi {s st : MachineData} (h : Fixed s st) : st.regs.rsi = s.regs.rsi := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := h; rfl

/-- The memory `m` holds the concrete state `B` at `p` and the frame output `W` at `q`. -/
private def Both (m : Mem 64) (B W : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop) : Prop :=
  m =⋆ Eq (B.At p) ⋆ (Eq (W.At q) ⋆ R)

section
variable [WellFormedLayout toFrameProg]

local notation "exe" => Kraken.Program.toExecutable toFrameProg

/-! ## Copying a quadword, and raising a number by one -/

omit [WellFormedLayout toFrameProg] in
private theorem offset (k : Nat) :
    BitVec.ofInt 64 (Int64.ofNat (8 * k)).toInt = BitVec.ofNat 64 (8 * k) := by
  rw [← Int64.toBitVec_ofNat', ← Int64.toInt_toBitVec, BitVec.ofInt_toInt]

/-- A quadword of the concrete state goes through `rcx` to the frame output. -/
private theorem copy_qword {i a b : Nat}
    (h1 : toFrameProg[i]? = some (ins (.mov (.reg .rcx) (.mem (at_ .rdx (.ofNat (8 * a)))))))
    (h2 : toFrameProg[i + 1]? = some (ins (.mov (.mem (at_ .r11 (.ofNat (8 * b)))) (.reg .rcx))))
    (s : MachineData) (B W : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop) (x y : Nat)
    (hB : 8 * (x + a) + 8 ≤ B.length) (hBl : B.length ≤ 2 ^ 64)
    (hW : 8 * (y + b) + 8 ≤ W.length) (hWl : W.length ≤ 2 ^ 64)
    (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * x))
    (h11 : s.regs.r11.toBitVec = q + BitVec.ofNat 64 (8 * y)) (hm : Both s.dmem B W p q R) :
    Eventually (step1 exe)
      (fun st => ∃ (c : UInt64) (m : Mem 64),
        st = ⟨{ s with regs := { s.regs with rcx := c }, dmem := m }, (exe).addrOf (i + 2)⟩ ∧
        Both m B (setQword W (y + b) (qwordAt B (x + a))) p q R)
      ⟨s, (exe).addrOf i⟩ := by
  refine step_at h1 ?_
  sym =>
  kstep 0
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
      BitVec.ofInt_ofNat, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.add_zero, offset]
    rw [hdx, add_qwords]
    exact qword_sep (x + a) hm hB hBl
  case h_len => exact length_qword (x + a) hB
  kstep 0
  tactic =>
  refine step_at h2 ?_
  sym =>
  kstep 0
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
      BitVec.ofInt_ofNat, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.add_zero, offset]
    rw [h11, add_qwords]
    exact qword_sep (y + b) (swap hm) hW hWl
  case h_len => exact length_qword (y + b) hW
  kstep 0
  tactic =>
  refine Eventually.done _ ⟨_, _, rfl, ?_⟩
  simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
    BitVec.ofInt_ofNat, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.add_zero, offset]
  rw [h11, add_qwords]
  exact swap (store_qword (y + b) (qwordAt B (x + a)) (swap hm) hW hWl)

/-- A number of the frame output goes up by one. -/
private theorem count_up {i b : Nat}
    (h1 : toFrameProg[i]? = some (ins (.mov (.reg .rcx) (.mem (at_ .rsi (.ofNat (8 * b)))))))
    (h2 : toFrameProg[i + 1]? = some (ins (.inc (.reg .rcx))))
    (h3 : toFrameProg[i + 2]? = some (ins (.mov (.mem (at_ .rsi (.ofNat (8 * b)))) (.reg .rcx))))
    (s : MachineData) (B W : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop)
    (hW : 8 * b + 8 ≤ W.length) (hWl : W.length ≤ 2 ^ 64)
    (hsi : s.regs.rsi.toBitVec = q) (hm : Both s.dmem B W p q R) :
    Eventually (step1 exe)
      (fun st => ∃ (c : UInt64) (f : StatusFlags) (m : Mem 64),
        st = ⟨{ s with regs := { s.regs with rcx := c }, status := f, dmem := m },
          (exe).addrOf (i + 3)⟩ ∧
        Both m B (setQword W b (qwordAt W b + 1#64)) p q R)
      ⟨s, (exe).addrOf i⟩ := by
  refine step_at h1 ?_
  sym =>
  kstep 0
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
      BitVec.ofInt_ofNat, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.add_zero, offset]
    rw [hsi]
    exact qword_sep b (swap hm) hW hWl
  case h_len => exact length_qword b hW
  kstep 0
  tactic =>
  refine step_at h2 ?_
  sym =>
  kstep 0
  tactic =>
  rename_i v f
  have hv : v = qwordAt W b + 1#64 := by
    simp only [v, qwordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  clear_value v f
  refine step_at h3 ?_
  sym =>
  kstep 0
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
      BitVec.ofInt_ofNat, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.add_zero, offset]
    rw [hsi]
    exact qword_sep b (swap hm) hW hWl
  case h_len => exact length_qword b hW
  kstep 0
  tactic =>
  refine Eventually.done _ ⟨_, _, _, rfl, ?_⟩
  simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
    BitVec.ofInt_ofNat, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.add_zero, offset]
  rw [hsi, hv]
  exact swap (store_qword b _ (swap hm) hW hWl)

/-! ## The start -/

/-- The root of `F` is copied, and the two numbers are set to 0. -/
private theorem start (s : MachineData) (B W : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop)
    (hB : B.length = stateBytes) (hW : W.length = frameBytes) (hdi : s.regs.rdi.toBitVec = p)
    (hsi : s.regs.rsi.toBitVec = q) (hm : Both s.dmem B W p q R) :
    Eventually (step1 exe)
      (fun st => Fixed s st.data ∧ st.pc = (exe).addrOf 6 ∧
        Both st.data.dmem B (frameStart B W) p q R)
      ⟨s, (exe).addrOf 1⟩ := by
  have hb : stateBytes = 6310912 := rfl
  have hw : frameBytes = 536 := rfl
  have hH : Holds s.dmem W q (Eq (B.At p) ⋆ R) 3 := ⟨swap hm, by omega, by omega⟩
  have h1 := hH.store 1 (qwordAt B 98) (by omega)
  have h2 := h1.store0 0#64 (by omega)
  have h3 := h2.store 2 0#64 (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      Nat.shiftRight_zero, BitVec.ofNat_toNat,
      show BitVec.ofInt 64 (Int64.toInt 784) = 784#64 from rfl, BitVec.add_zero]
    rw [hdi]
    exact qword_sep 98 hm (by omega) (by omega)
  case h_len => exact length_qword 98 (by omega)
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      Nat.shiftRight_zero, BitVec.ofNat_toNat,
      show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl, BitVec.add_zero]
    rw [hsi]
    exact hH.qword 1 (by omega)
  case h_len => exact hH.len 1 (by omega)
  kstep 2
  case h_mem => tactic =>
    simp (config := { zetaDelta := true }) only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat,
      BitVec.ofInt_toInt, BitVec.ofInt_ofNat, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl, BitVec.add_zero]
    rw [hsi]
    exact h1.qword0 (by omega)
  case h_len => exact h1.len 0 (by omega)
  kstep 1
  case h_mem => tactic =>
    simp (config := { zetaDelta := true }) only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat,
      BitVec.ofInt_toInt, BitVec.ofInt_ofNat, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.xor_self,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl, BitVec.add_zero]
    rw [hsi]
    exact h2.qword 2 (by omega)
  case h_len => exact h2.len 2 (by omega)
  kstep 0
  tactic =>
  refine Eventually.done _ ⟨⟨_, _, _, _, _, _, _, _, _, rfl⟩, rfl, ?_⟩
  simp (config := { zetaDelta := true }) only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat,
    BitVec.ofInt_toInt, BitVec.ofInt_ofNat, Nat.shiftRight_zero, BitVec.ofNat_toNat,
    BitVec.xor_self,
    show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl, BitVec.add_zero]
  rw [hsi]
  exact swap h3.1

/-- The number of blocks goes to `rax` and `rcx`, and the pointer to the first block to `rdx`. -/
private theorem end_head (s : MachineData) (B : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (hB : B.length = stateBytes) (hdi : s.regs.rdi.toBitVec = p) (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 exe)
      (fun st => Fixed s st.data ∧ st.data.dmem = s.dmem ∧
        ((qwordAt B 97 = 0#64 ∧ st.pc = (exe).addrOf 111) ∨
         (qwordAt B 97 ≠ 0#64 ∧ st.pc = (exe).addrOf 11 ∧
          st.data.regs.rax.toBitVec = qwordAt B 97 ∧ st.data.regs.rcx.toBitVec = qwordAt B 97 ∧
          st.data.regs.rdx.toBitVec = blockAddr p 0)))
      ⟨s, (exe).addrOf 6⟩ := by
  have hb : stateBytes = 6310912 := rfl
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      Nat.shiftRight_zero, BitVec.ofNat_toNat,
      show BitVec.ofInt 64 (Int64.toInt 776) = 776#64 from rfl, BitVec.add_zero]
    rw [hdi]
    exact qword_sep 97 hm (by omega) (by omega)
  case h_len => exact length_qword 97 (by omega)
  kstep 2
  tactic =>
  rename_i v a
  have hv : v = qwordAt B 97 := by
    simp only [v, qwordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.and_self]
  by_cases h : qwordAt B 97 = 0#64
  · have hz : (v == BitVec.zero 64) = true := by rw [hv, h]; rfl
    simp only [hz, ↓reduceIte]
    exact Eventually.done _ ⟨⟨_, _, _, _, _, _, _, _, _, rfl⟩, rfl, .inl ⟨h, rfl⟩⟩
  · have hz : (v == BitVec.zero 64) = false := by rw [hv]; simpa using h
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    clear hz
    clear_value v
    sym =>
    kstep 2
    tactic =>
    refine Eventually.done _ ⟨⟨_, _, _, _, _, _, _, _, _, rfl⟩, rfl, .inr ⟨h, rfl, rfl, ?_, ?_⟩⟩
    · simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, qwordAt]
    · simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
        BitVec.ofInt_ofNat,
        show BitVec.ofInt 64 (Int64.toInt 816) = 816#64 from rfl, BitVec.add_zero]
      rw [hdi]; rfl

/-! ## The loop past the last block -/

/-- One turn of the loop: the next block, one fewer left. -/
private theorem end_turn (s : MachineData) :
    Eventually (step1 exe)
      (fun st => Fixed s st.data ∧ st.data.dmem = s.dmem ∧ st.data.regs.rax = s.regs.rax ∧
        st.data.regs.rdx.toBitVec = s.regs.rdx.toBitVec + 393336#64 ∧
        st.data.regs.rcx.toBitVec = s.regs.rcx.toBitVec - 1#64 ∧
        st.pc = (if s.regs.rcx.toBitVec - 1#64 = 0#64 then (exe).addrOf 15
          else (exe).addrOf 11))
      ⟨s, (exe).addrOf 11⟩ := by
  sym =>
  kstep 3
  tactic =>
  rename_i d f1 a f3
  have hd : d = s.regs.rdx.toBitVec + 393336#64 := by
    simp only [d, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact BitVec.add_comm _ _
  have ha : a = s.regs.rcx.toBitVec - 1#64 := by
    simp only [a, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  by_cases h0 : s.regs.rcx.toBitVec - 1#64 = 0#64
  · have hz : (!a == BitVec.zero 64) = false := by rw [ha, h0]; rfl
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact Eventually.done _
      ⟨⟨_, _, _, _, _, _, _, _, _, rfl⟩, rfl, rfl, hd, ha, (ite_eq_left h0).symm⟩
  · have hz : (!a == BitVec.zero 64) = true := by rw [ha]; simpa using h0
    simp only [hz, ↓reduceIte]
    exact Eventually.done _
      ⟨⟨_, _, _, _, _, _, _, _, _, rfl⟩, rfl, rfl, hd, ha, (ite_eq_right h0).symm⟩

omit [WellFormedLayout toFrameProg] in
/-- A counter `x` that stands at `j + 1` stands at `j` after `dec`, and is 0 exactly when `j`
is. -/
private theorem count_down {x : BitVec 64} {j : Nat} (h : x.toNat = j + 1) :
    (x - 1#64).toNat = j ∧ (x - 1#64 = 0#64 ↔ j = 0) := by
  have hj : (x - 1#64).toNat = j := by
    have := x.isLt
    rw [BitVec.toNat_sub, h]
    simp only [show (1#64).toNat = 1 from rfl]
    omega
  refine ⟨hj, fun e => by rw [← hj, e]; rfl, fun e => BitVec.eq_of_toNat_eq (by rw [hj, e]; rfl)⟩

/-- The loop takes `rdx` past the last of the `c` blocks, and `r11` goes to the first item of the
frame output. -/
private theorem end_loop (s : MachineData) (p q : BitVec 64) (c : Nat) (hc1 : 1 ≤ c)
    (hcx : s.regs.rcx.toBitVec.toNat = c) (hdx : s.regs.rdx.toBitVec = blockAddr p 0)
    (hsi : s.regs.rsi.toBitVec = q) :
    Eventually (step1 exe)
      (fun st => Fixed s st.data ∧ st.data.dmem = s.dmem ∧ st.data.regs.rax = s.regs.rax ∧
        st.data.regs.rdx.toBitVec = blockAddr p c ∧ st.data.regs.r11.toBitVec = q + 24#64 ∧
        st.pc = (exe).addrOf 16)
      ⟨s, (exe).addrOf 11⟩ := by
  refine eventually_trans _ _ _ _ (tailrec_loop
    (onLoop := fun (j : Nat) st => st.pc = (exe).addrOf 11 ∧
      (Fixed s st.data ∧ st.data.dmem = s.dmem ∧ st.data.regs.rax = s.regs.rax) ∧
      st.data.regs.rcx.toBitVec.toNat = j ∧ 1 ≤ j ∧ j ≤ c ∧
      st.data.regs.rdx.toBitVec = blockAddr p (c - j))
    (onExit := fun _ st => st.pc = (exe).addrOf 15 ∧
      (Fixed s st.data ∧ st.data.dmem = s.dmem ∧ st.data.regs.rax = s.regs.rax) ∧
      st.data.regs.rdx.toBitVec = blockAddr p c)
    (· < ·) Nat.lt_wfRel.wf c ?_ ?_ (fun _ h => h)) ?_
  · exact ⟨rfl, ⟨Fixed.refl s, rfl, rfl⟩, hcx, hc1, Nat.le_refl c, by rw [hdx, Nat.sub_self]⟩
  · rintro j ⟨st, pc⟩ ⟨hpc, ⟨hk, hd, ha⟩, hcx', hj1, hjc, hdx'⟩
    dsimp only at hpc hk hd ha hcx' hdx'
    subst hpc
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    obtain ⟨hi, hz⟩ := count_down hcx'
    refine eventually_weaken _ _ _ _ ?_ (end_turn st)
    rintro ⟨st2, pc2⟩ ⟨hk2, hd2, ha2, hdx2, hcx2, hpc2⟩
    dsimp only at hk2 hd2 ha2 hdx2 hcx2 hpc2
    rw [hdx', blockAddr_succ, show c - (i + 1) + 1 = c - i by omega] at hdx2
    by_cases h0 : i = 0
    · rw [ite_eq_left (hz.2 h0)] at hpc2
      rw [h0, Nat.sub_zero] at hdx2
      exact .break ⟨hpc2, ⟨hk.trans hk2, hd2.trans hd, ha2.trans ha⟩, hdx2⟩
    · rw [ite_eq_right fun e => h0 (hz.1 e)] at hpc2
      exact .loop i ⟨hpc2, ⟨hk.trans hk2, hd2.trans hd, ha2.trans ha⟩, by rw [hcx2]; exact hi,
        by omega, by omega, hdx2⟩ (by omega) (fun _ h => h)
  · rintro ⟨st, pc⟩ ⟨hpc, ⟨hk, hd, ha⟩, hdx'⟩
    dsimp only at hpc hk hd ha hdx'
    subst hpc
    have hsi' : st.regs.rsi.toBitVec = q := by rw [hk.rsi]; exact hsi
    sym =>
    kstep 1
    tactic =>
    refine Eventually.done _
      ⟨hk.trans ⟨_, _, _, _, _, _, _, _, _, rfl⟩, hd, ha, hdx', ?_, rfl⟩
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl, BitVec.add_zero]
    rw [hsi']

/-! ## The walks -/

omit [WellFormedLayout toFrameProg] in
private theorem Fixed.walked {s st : MachineData} (h : Walked s st) : Fixed s st := by
  obtain ⟨_, _, _, _, rfl⟩ := h
  exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩

omit [WellFormedLayout toFrameProg] in
/-- The program has the part `l` from index `k` on. -/
private theorem part {k : Nat} {l : List Directive}
    (h : (toFrameProg.drop k).take l.length = l) (j : Nat) (hj : j < l.length) :
    toFrameProg[k + j]? = l[j]? := by
  rw [← List.getElem?_drop, ← List.getElem?_take_of_lt hj, h]

/-- A jump over the rest of a part. -/
private theorem jump {i : Nat} {l : String} (hd : toFrameProg[i]? =
      some (ins (.jmp (.rel (.sub (.label l) .after_current_instruction)))))
    (s : MachineData) {a : Int64} (ha : @Labels.label! (Kraken.Executable.labels exe) l = a) :
    Eventually (step1 exe) (fun st => st = ⟨s, a⟩) ⟨s, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  sym =>
  kstep 0
  tactic =>
  refine Eventually.done _ ?_
  subst ha
  simp

/-- Where the walk for the tree starts: the pointer goes to the block before, at the index `i`, and
the walk looks for `F` from its root. -/
private theorem tree_head (s : MachineData) (B : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (i : Nat) (hi : i < blockCapacity) (hB : B.length = stateBytes) (hdi : s.regs.rdi.toBitVec = p)
    (hdx : s.regs.rdx.toBitVec = blockAddr p (i + 1)) (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 exe)
      (fun st => Fixed s st.data ∧ st.data.dmem = s.dmem ∧ st.data.regs.rax = s.regs.rax ∧
        st.data.regs.r11 = s.regs.r11 ∧ st.data.regs.rdx.toBitVec = blockAddr p i ∧
        st.data.regs.r9.toBitVec = qwordAt B 98 ∧
        st.data.regs.r10.toBitVec = qwordAt B (blockAt i) ∧ st.data.regs.rcx = s.regs.rax ∧
        st.data.regs.r8.toBitVec = blockAddr p (i + 1) ∧ st.pc = (exe).addrOf 22)
      ⟨s, (exe).addrOf 16⟩ := by
  have hb : stateBytes = 6310912 := rfl
  have hcap : blockCapacity = 16 := rfl
  have hat := blockAt_eq i
  sym =>
  kstep 1
  tactic =>
  rename_i d f1
  have hd : d = blockAddr p i := by
    simp only [d, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [hdx, ← blockAddr_succ]
    exact BitVec.add_sub_cancel _ _
  clear_value d f1
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      Nat.shiftRight_zero, BitVec.ofNat_toNat,
      show BitVec.ofInt 64 (Int64.toInt 784) = 784#64 from rfl, BitVec.add_zero]
    rw [hdi]
    exact qword_sep 98 hm (by omega) (by omega)
  case h_len => exact length_qword 98 (by omega)
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      Nat.shiftRight_zero, BitVec.ofNat_toNat,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
    rw [hd]
    exact qword_sep (blockAt i) hm (by omega) (by omega)
  case h_len => exact length_qword (blockAt i) (by omega)
  kstep 2
  tactic =>
  refine Eventually.done _ ⟨⟨_, _, _, _, _, _, _, _, _, rfl⟩, rfl, rfl, rfl, hd, rfl, rfl, rfl, ?_,
    rfl⟩
  simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
    Nat.shiftRight_zero, BitVec.ofNat_toNat,
    show BitVec.ofInt 64 (Int64.toInt 393336) = 393336#64 from rfl, BitVec.add_zero]
  rw [hd, blockAddr_succ]

/-- The walk for the tree decides whether the block at index `i` is a block of the tree. -/
private theorem tree_walk (s : MachineData) (B : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (i : Nat) (hi : i < blockCapacity) (hB : B.length = stateBytes) (hdi : s.regs.rdi.toBitVec = p)
    (hax : s.regs.rax.toBitVec.toNat = i + 1)
    (hdx : s.regs.rdx.toBitVec = blockAddr p (i + 1)) (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 exe)
      (fun st => Fixed s st.data ∧ st.data.dmem = s.dmem ∧ st.data.regs.rax = s.regs.rax ∧
        st.data.regs.r11 = s.regs.r11 ∧ st.data.regs.rdx.toBitVec = blockAddr p i ∧
        st.pc = (if inTree B i then (exe).addrOf 35 else (exe).addrOf 46))
      ⟨s, (exe).addrOf 16⟩ := by
  have hb : stateBytes = 6310912 := rfl
  have hcap : blockCapacity = 16 := rfl
  have hat := blockAt_eq (i + 1)
  have hskip : @Labels.label! (Kraken.Executable.labels exe) ".LframeTreeSkip" =
      (exe).addrOf 46 := Labels.label!_of_label? (label?_eq_some_addrOf rfl)
  refine eventually_trans _ _ _ _ (tree_head s B p R i hi hB hdi hdx hm) ?_
  rintro ⟨s1, pc1⟩ ⟨k1, hm1, ha1, h1, hd1, h9, h10, hcx, h8, hpc⟩
  dsimp only at k1 hm1 ha1 h1 hd1 h9 h10 hcx h8 hpc
  subst hpc
  refine eventually_trans _ _ _ _ (walk_exec (again := ".LframeTreeAnc")
    (next := ".LframeTreeNext") (found := ".LframeTreeKeep") (missed := ".LframeTreeSkip")
    (part (k := 22) (l := walkCode _ _ _ _) rfl)
    (Labels.label!_of_label? (label?_eq_some_addrOf rfl))
    (Labels.label!_of_label? (label?_eq_some_addrOf rfl))
    s1 B p R (i + 1) (by omega) (by omega) (by omega) (by rw [hcx]; exact hax) h8
    (by rw [hm1]; exact hm)) ?_
  rintro ⟨s2, pc2⟩ ⟨k2, hcase⟩
  rw [h9, h10] at hcase
  dsimp only at k2 hcase
  have k12 := k1.trans (Fixed.walked k2)
  obtain ⟨_, _, _, _, rfl⟩ := k2
  rcases hcase with ⟨hpc, ht⟩ | ⟨hpc, hf⟩
  · refine .done _ ⟨k12, hm1, ha1, h1, hd1, ?_⟩
    rw [ite_eq_left (show inTree B i = true from ht)]
    exact hpc.trans (Labels.label!_of_label? (label?_eq_some_addrOf rfl))
  · have hno : ¬ inTree B i = true := by
      rw [show inTree B i = false from hf]; exact Bool.false_ne_true
    rw [ite_eq_right hno]
    rcases hpc with hpc | hpc
    · exact .done _ ⟨k12, hm1, ha1, h1, hd1, hpc.trans hskip⟩
    · subst hpc
      refine eventually_weaken _ _ _ _ ?_ (jump (i := 34) rfl _ hskip)
      rintro _ rfl
      exact ⟨k12, hm1, ha1, h1, hd1, rfl⟩

/-- A block of the tree is written to the frame output. -/
private theorem tree_keep (s : MachineData) (B W : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (ts hs : List Nat) (i : Nat) (hi : i < blockCapacity)
    (hc : ts.length < blockCapacity) (hB : B.length = stateBytes) (hW : FrameHolds B W ts hs)
    (hsi : s.regs.rsi.toBitVec = q) (hdx : s.regs.rdx.toBitVec = blockAddr p i)
    (h11 : s.regs.r11.toBitVec = q + BitVec.ofNat 64 (8 * (3 + 3 * ts.length)))
    (hm : Both s.dmem B W p q R) :
    Eventually (step1 exe)
      (fun st => Fixed s st.data ∧ st.data.regs.rax = s.regs.rax ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.r11.toBitVec = q + BitVec.ofNat 64 (8 * (3 + 3 * (ts.length + 1))) ∧
        Both st.data.dmem B (putTree B W ts.length i) p q R ∧ st.pc = (exe).addrOf 46)
      ⟨s, (exe).addrOf 35⟩ := by
  have hb : stateBytes = 6310912 := rfl
  have hw : frameBytes = 536 := rfl
  have hcap : blockCapacity = 16 := rfl
  have hat := blockAt_eq i
  have hWl := hW.size
  have h0 := hW.treeCount
  generalize ts.length = c at *
  have l1 := length_setQword (B := W) (j := 3 + 3 * c + 0) (qwordAt B (blockAt i + 0)) (by omega)
  have l2 := length_setQword (B := setQword W (3 + 3 * c + 0) (qwordAt B (blockAt i + 0)))
    (j := 3 + 3 * c + 1) (qwordAt B (blockAt i + 1)) (by omega)
  have l3 := length_setQword (B := setQword (setQword W (3 + 3 * c + 0)
    (qwordAt B (blockAt i + 0))) (3 + 3 * c + 1) (qwordAt B (blockAt i + 1)))
    (j := 3 + 3 * c + 2) (qwordAt B (blockAt i + 2)) (by omega)
  refine step_at (d := .label ".LframeTreeKeep") rfl ?_
  simp only [Directive.interp, Effects.All]
  refine eventually_trans _ _ _ _ (copy_qword (i := 36) (a := 0) (b := 0) rfl rfl s B W p q R
    (blockAt i) (3 + 3 * c) (by omega) (by omega) (by omega) (by omega) hdx h11 hm) ?_
  rintro _ ⟨_, m1, rfl, hm1⟩
  refine eventually_trans _ _ _ _ (copy_qword (i := 38) (a := 1) (b := 1) rfl rfl _ B _ p q R
    (blockAt i) (3 + 3 * c) (by omega) (by omega) (by omega) (by omega) hdx h11 hm1) ?_
  rintro _ ⟨_, m2, rfl, hm2⟩
  refine eventually_trans _ _ _ _ (copy_qword (i := 40) (a := 2) (b := 2) rfl rfl _ B _ p q R
    (blockAt i) (3 + 3 * c) (by omega) (by omega) (by omega) (by omega) hdx h11 hm2) ?_
  rintro _ ⟨_, m3, rfl, hm3⟩
  sym =>
  kstep 1
  tactic =>
  rename_i d f1
  have hd : d = q + BitVec.ofNat 64 (8 * (3 + 3 * (c + 1))) := by
    simp only [d, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [h11]
    refine (BitVec.add_comm _ _).trans ?_
    exact (add_qwords q (3 + 3 * c) 3).trans (by rw [show 3 + 3 * c + 3 = 3 + 3 * (c + 1) by omega])
  clear_value d f1
  refine eventually_weaken _ _ _ _ ?_ (count_up (i := 43) (b := 0) rfl rfl rfl _ B _ p q R
    (by omega) (by omega) hsi hm3)
  rintro _ ⟨_, _, m4, rfl, hm4⟩
  refine ⟨⟨_, _, _, _, _, _, _, _, _, rfl⟩, rfl, rfl, hd, ?_, rfl⟩
  rw [qwordAt_setQword_ne _ (by omega) (by omega), qwordAt_setQword_ne _ (by omega) (by omega),
    qwordAt_setQword_ne _ (by omega) (by omega), h0] at hm4
  exact hm4

/-- The end of a turn of the loop for the tree: one block fewer is left. -/
private theorem tree_next (s : MachineData) (j : Nat) (hax : s.regs.rax.toBitVec.toNat = j + 1) :
    Eventually (step1 exe)
      (fun st => Fixed s st.data ∧ st.data.dmem = s.dmem ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.r11 = s.regs.r11 ∧ st.data.regs.rax.toBitVec.toNat = j ∧
        st.pc = (if j = 0 then (exe).addrOf 49 else (exe).addrOf 16))
      ⟨s, (exe).addrOf 46⟩ := by
  obtain ⟨hj, hz0⟩ := count_down hax
  sym =>
  kstep 2
  tactic =>
  rename_i a f
  have ha : a = s.regs.rax.toBitVec - 1#64 := by
    simp only [a, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  have haj : a.toNat = j := by rw [ha]; exact hj
  by_cases h0 : j = 0
  · have hz : (!a == BitVec.zero 64) = false := by rw [ha, hz0.2 h0]; rfl
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact Eventually.done _
      ⟨⟨_, _, _, _, _, _, _, _, _, rfl⟩, rfl, rfl, rfl, haj, (ite_eq_left h0).symm⟩
  · have hz : (!a == BitVec.zero 64) = true := by
      rw [ha]; simpa using fun e => h0 (hz0.1 e)
    simp only [hz, ↓reduceIte]
    exact Eventually.done _
      ⟨⟨_, _, _, _, _, _, _, _, _, rfl⟩, rfl, rfl, rfl, haj, (ite_eq_right h0).symm⟩

/-- One turn of the loop for the tree: the block at index `i` is written if it is in the tree. -/
private theorem tree_turn (s : MachineData) (B W : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (ts : List Nat) (i : Nat) (hc : ts.length + i < blockCapacity)
    (hB : B.length = stateBytes) (hW : FrameHolds B W ts [])
    (hdi : s.regs.rdi.toBitVec = p) (hsi : s.regs.rsi.toBitVec = q)
    (hax : s.regs.rax.toBitVec.toNat = i + 1) (hdx : s.regs.rdx.toBitVec = blockAddr p (i + 1))
    (h11 : s.regs.r11.toBitVec = q + BitVec.ofNat 64 (8 * (3 + 3 * ts.length)))
    (hm : Both s.dmem B W p q R) :
    Eventually (step1 exe)
      (fun st => Fixed s st.data ∧ st.data.regs.rax.toBitVec.toNat = i ∧
        st.data.regs.rdx.toBitVec = blockAddr p i ∧
        (∃ W', FrameHolds B W' (ts ++ if inTree B i then [i] else []) [] ∧
          Both st.data.dmem B W' p q R) ∧
        st.data.regs.r11.toBitVec = q + BitVec.ofNat 64
          (8 * (3 + 3 * (ts ++ if inTree B i then [i] else []).length)) ∧
        st.pc = (if i = 0 then (exe).addrOf 49 else (exe).addrOf 16))
      ⟨s, (exe).addrOf 16⟩ := by
  refine eventually_trans _ _ _ _ (tree_walk s B p _ i (by omega) hB hdi hax hdx hm) ?_
  rintro ⟨s1, pc1⟩ ⟨k1, hm1, ha1, h1, hd1, hpc⟩
  dsimp only at k1 hm1 ha1 h1 hd1 hpc
  subst hpc
  have hm1' : Both s1.dmem B W p q R := by rw [hm1]; exact hm
  by_cases ht : inTree B i = true
  · simp only [ht, ↓reduceIte]
    refine eventually_trans _ _ _ _ (tree_keep s1 B W p q R ts [] i (by omega) (by omega) hB hW
      (by rw [k1.rsi]; exact hsi) hd1 (by rw [h1]; exact h11) hm1') ?_
    rintro ⟨s2, pc2⟩ ⟨k2, ha2, hd2, h2, hm2, hpc⟩
    dsimp only at k2 ha2 hd2 h2 hm2 hpc
    subst hpc
    refine eventually_weaken _ _ _ _ ?_ (tree_next s2 i (by rw [ha2, ha1]; exact hax))
    rintro ⟨s3, pc3⟩ ⟨k3, hm3, hd3, h3, ha3, hpc⟩
    dsimp only at k3 hm3 hd3 h3 ha3 hpc
    exact ⟨(k1.trans k2).trans k3, ha3, by rw [hd3, hd2]; exact hd1,
      ⟨_, hW.putTree (by omega) i, by rw [hm3]; exact hm2⟩,
      by rw [h3, List.length_append]; exact h2, hpc⟩
  · simp only [ht, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    refine eventually_weaken _ _ _ _ ?_ (tree_next s1 i (by rw [ha1]; exact hax))
    rintro ⟨s3, pc3⟩ ⟨k3, hm3, hd3, h3, ha3, hpc⟩
    dsimp only at k3 hm3 hd3 h3 ha3 hpc
    exact ⟨k1.trans k3, ha3, by rw [hd3]; exact hd1, ⟨W, hW, by rw [hm3]; exact hm1'⟩,
      by rw [h3, h1]; exact h11, hpc⟩

/-- **The loop for the tree**, over the `c` blocks: the frame output holds the blocks of the
tree. -/
private theorem tree_loop (s : MachineData) (B W : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (c : Nat) (hc1 : 1 ≤ c) (hc : c ≤ blockCapacity)
    (hB : B.length = stateBytes) (hW : FrameHolds B W [] [])
    (hdi : s.regs.rdi.toBitVec = p) (hsi : s.regs.rsi.toBitVec = q)
    (hax : s.regs.rax.toBitVec.toNat = c) (hdx : s.regs.rdx.toBitVec = blockAddr p c)
    (h11 : s.regs.r11.toBitVec = q + 24#64) (hm : Both s.dmem B W p q R) :
    Eventually (step1 exe)
      (fun st => Fixed s st.data ∧ st.data.regs.rdx.toBitVec = blockAddr p 0 ∧
        (∃ W', FrameHolds B W' (treeIndices B c) [] ∧ Both st.data.dmem B W' p q R) ∧
        st.pc = (exe).addrOf 49)
      ⟨s, (exe).addrOf 16⟩ := by
  refine tailrec_loop
    (onLoop := fun (j : Nat) st => st.pc = (exe).addrOf 16 ∧ Fixed s st.data ∧
      st.data.regs.rax.toBitVec.toNat = j ∧ 1 ≤ j ∧ st.data.regs.rdx.toBitVec = blockAddr p j ∧
      ∃ ts W', ts ++ treeIndices B j = treeIndices B c ∧ ts.length + j ≤ c ∧
        FrameHolds B W' ts [] ∧ Both st.data.dmem B W' p q R ∧
        st.data.regs.r11.toBitVec = q + BitVec.ofNat 64 (8 * (3 + 3 * ts.length)))
    (onExit := fun _ st => Fixed s st.data ∧ st.data.regs.rdx.toBitVec = blockAddr p 0 ∧
        (∃ W', FrameHolds B W' (treeIndices B c) [] ∧ Both st.data.dmem B W' p q R) ∧
        st.pc = (exe).addrOf 49)
    (· < ·) Nat.lt_wfRel.wf c ?_ ?_ (fun _ h => h)
  · exact ⟨rfl, Fixed.refl s, hax, hc1, hdx, [], W, rfl, by simp, hW, hm, h11⟩
  · rintro j ⟨st, pc⟩ ⟨hpc, hk, ha, hj1, hd, ts, W1, hts, hl, hW1, hm1, h1⟩
    dsimp only at hpc hk ha hd hm1 h1
    subst hpc
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    refine eventually_weaken _ _ _ _ ?_ (tree_turn st B W1 p q R ts i (by omega) hB hW1
      (by rw [hk.rdi]; exact hdi) (by rw [hk.rsi]; exact hsi) ha hd h1 hm1)
    rintro ⟨s2, pc2⟩ ⟨k2, ha2, hd2, ⟨W2, hW2, hm2⟩, h2, hpc2⟩
    dsimp only at k2 ha2 hd2 hm2 h2 hpc2
    rw [treeIndices_succ, ← List.append_assoc] at hts
    have hl2 : (ts ++ if inTree B i then [i] else []).length ≤ ts.length + 1 := by
      rw [List.length_append]
      cases inTree B i <;> simp
    by_cases h0 : i = 0
    · rw [ite_eq_left h0] at hpc2
      subst h0
      have e0 : treeIndices B 0 = [] := rfl
      rw [e0, List.append_nil] at hts
      rw [hts] at hW2
      exact .break ⟨hk.trans k2, hd2, ⟨W2, hW2, hm2⟩, hpc2⟩
    · rw [ite_eq_right h0] at hpc2
      exact .loop i ⟨hpc2, hk.trans k2, ha2, by omega, hd2, _, W2, hts, by omega, hW2, hm2, h2⟩
        (by omega) (fun _ h => h)

/-! ## The loop for the viable heads -/

/-- Between the two loops: the number of blocks goes to `rax`, and the pointer to the first viable
head to `r11`. -/
private theorem heads_start (s : MachineData) (B : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (hB : B.length = stateBytes) (hdi : s.regs.rdi.toBitVec = p)
    (hsi : s.regs.rsi.toBitVec = q) (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 exe)
      (fun st => Fixed s st.data ∧ st.data.dmem = s.dmem ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.rax.toBitVec = qwordAt B 97 ∧ st.data.regs.r11.toBitVec = q + 408#64 ∧
        st.pc = (exe).addrOf 51)
      ⟨s, (exe).addrOf 49⟩ := by
  have hb : stateBytes = 6310912 := rfl
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      Nat.shiftRight_zero, BitVec.ofNat_toNat,
      show BitVec.ofInt 64 (Int64.toInt 776) = 776#64 from rfl, BitVec.add_zero]
    rw [hdi]
    exact qword_sep 97 hm (by omega) (by omega)
  case h_len => exact length_qword 97 (by omega)
  kstep 1
  tactic =>
  refine Eventually.done _ ⟨⟨_, _, _, _, _, _, _, _, _, rfl⟩, rfl, rfl, rfl, ?_, rfl⟩
  simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
    show BitVec.ofInt 64 (Int64.toInt 408) = 408#64 from rfl, BitVec.add_zero]
  rw [hsi]

/-- What the loop for the viable heads has before each of its two walks, with the byte offset `o` of
the root to look for: the registers are set for a walk from the block `rdx` points to. -/
private def walkStart (o : Int64) : List Directive :=
  [ ins (.mov (.reg .r9) (.mem (at_ .rdi o)))
  , ins (.mov (.reg .r10) (.mem (at_ .rdx 0)))
  , ins (.mov (.reg .rcx) (.mem (at_ .rdi 776)))
  , ins (.sub (.reg .rcx) (.reg .rax))
  , ins (.inc (.reg .rcx))
  , ins (.lea .r8 (at_ .rdx 393336)) ]

/-- The registers are set for a walk from the block at index `i` that looks for the root in the
quadword `b` of the concrete state. -/
private theorem walk_start {k b : Nat}
    (hP : ∀ j, j < 6 → toFrameProg[k + j]? = (walkStart (.ofNat (8 * b)))[j]?)
    (s : MachineData) (B : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (i : Nat) (hi : i < blockCapacity) (hb : b < 102) (hB : B.length = stateBytes)
    (hdi : s.regs.rdi.toBitVec = p) (hax : (qwordAt B 97 - s.regs.rax.toBitVec).toNat = i)
    (hdx : s.regs.rdx.toBitVec = blockAddr p i) (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 exe)
      (fun st => Fixed s st.data ∧ st.data.dmem = s.dmem ∧ st.data.regs.rax = s.regs.rax ∧
        st.data.regs.r11 = s.regs.r11 ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.r9.toBitVec = qwordAt B b ∧
        st.data.regs.r10.toBitVec = qwordAt B (blockAt i) ∧
        st.data.regs.rcx.toBitVec.toNat = i + 1 ∧
        st.data.regs.r8.toBitVec = blockAddr p (i + 1) ∧ st.pc = (exe).addrOf (k + 6))
      ⟨s, (exe).addrOf k⟩ := by
  have hsb : stateBytes = 6310912 := rfl
  have hcap : blockCapacity = 16 := rfl
  have hat := blockAt_eq i
  refine step_at (hP 0 (by decide)) ?_
  sym =>
  kstep 0
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.add_zero, offset]
    rw [hdi]
    exact qword_sep b hm (by omega) (by omega)
  case h_len => exact length_qword b (by omega)
  kstep 0
  tactic =>
  refine step_at (hP 1 (by decide)) ?_
  sym =>
  kstep 0
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      Nat.shiftRight_zero, BitVec.ofNat_toNat,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
    rw [hdx]
    exact qword_sep (blockAt i) hm (by omega) (by omega)
  case h_len => exact length_qword (blockAt i) (by omega)
  kstep 0
  tactic =>
  refine step_at (hP 2 (by decide)) ?_
  sym =>
  kstep 0
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      Nat.shiftRight_zero, BitVec.ofNat_toNat,
      show BitVec.ofInt 64 (Int64.toInt 776) = 776#64 from rfl, BitVec.add_zero]
    rw [hdi]
    exact qword_sep 97 hm (by omega) (by omega)
  case h_len => exact length_qword 97 (by omega)
  kstep 0
  tactic =>
  refine step_at (hP 3 (by decide)) ?_
  sym =>
  kstep 0
  tactic =>
  rename_i v f1
  have hv : v = qwordAt B 97 - s.regs.rax.toBitVec := by
    simp only [v, qwordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value v f1
  refine step_at (hP 4 (by decide)) ?_
  sym =>
  kstep 0
  tactic =>
  rename_i w f2
  have hw : w = v + 1#64 := by
    simp only [w, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  have hwi : w.toNat = i + 1 := by
    rw [hw, hv, BitVec.toNat_add, hax]
    simp only [show (1#64).toNat = 1 from rfl]
    omega
  clear_value w f2
  refine step_at (hP 5 (by decide)) ?_
  sym =>
  kstep 0
  tactic =>
  refine Eventually.done _ ⟨⟨_, _, _, _, _, _, _, _, _, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, hwi, ?_,
    rfl⟩
  simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
    Nat.shiftRight_zero, BitVec.ofNat_toNat,
    show BitVec.ofInt 64 (Int64.toInt 393336) = 393336#64 from rfl, BitVec.add_zero]
  rw [hdx, blockAddr_succ]

/-- **A walk of the loop for the viable heads**: it decides whether the root in the quadword `b` of
the concrete state is that of an ancestor of the block at index `i`. If so the run goes on at the
label `found`, and otherwise at the end of the turn. -/
private theorem head_walk {k b fi : Nat} {again next found : String}
    (hS : ∀ j, j < 6 → toFrameProg[k + j]? = (walkStart (.ofNat (8 * b)))[j]?)
    (hP : ∀ j, j < 12 →
      toFrameProg[k + 6 + j]? = (walkCode again next found ".LframeHeadSkip")[j]?)
    (hJ : toFrameProg[k + 6 + 12]? =
      some (ins (.jmp (.rel (.sub (.label ".LframeHeadSkip") .after_current_instruction)))))
    (hagain : @Labels.label! (Kraken.Executable.labels exe) again = (exe).addrOf (k + 6))
    (hnext : @Labels.label! (Kraken.Executable.labels exe) next = (exe).addrOf (k + 6 + 9))
    (hfound : @Labels.label! (Kraken.Executable.labels exe) found = (exe).addrOf fi)
    (s : MachineData) (B : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (i : Nat) (hi : i < blockCapacity) (hb : b < 102) (hB : B.length = stateBytes)
    (hdi : s.regs.rdi.toBitVec = p) (hax : (qwordAt B 97 - s.regs.rax.toBitVec).toNat = i)
    (hdx : s.regs.rdx.toBitVec = blockAddr p i) (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 exe)
      (fun st => Fixed s st.data ∧ st.data.dmem = s.dmem ∧ st.data.regs.rax = s.regs.rax ∧
        st.data.regs.r11 = s.regs.r11 ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.pc = (if anc (treeTo B (i + 1)) (qwordAt B b).toNat (qwordAt B (blockAt i)).toNat = true
          then (exe).addrOf fi else (exe).addrOf 107))
      ⟨s, (exe).addrOf k⟩ := by
  have hsb : stateBytes = 6310912 := rfl
  have hcap : blockCapacity = 16 := rfl
  have hat := blockAt_eq (i + 1)
  have hskip : @Labels.label! (Kraken.Executable.labels exe) ".LframeHeadSkip" =
      (exe).addrOf 107 := Labels.label!_of_label? (label?_eq_some_addrOf rfl)
  refine eventually_trans _ _ _ _ (walk_start hS s B p R i hi hb hB hdi hax hdx hm) ?_
  rintro ⟨s1, pc1⟩ ⟨k1, hm1, ha1, h1, hd1, h9, h10, hcx, h8, hpc⟩
  dsimp only at k1 hm1 ha1 h1 hd1 h9 h10 hcx h8 hpc
  subst hpc
  refine eventually_trans _ _ _ _ (walk_exec hP hagain hnext
    s1 B p R (i + 1) (by omega) (by omega) (by omega) hcx h8 (by rw [hm1]; exact hm)) ?_
  rintro ⟨s2, pc2⟩ ⟨k2, hcase⟩
  rw [h9, h10] at hcase
  dsimp only at k2 hcase
  have k12 := k1.trans (Fixed.walked k2)
  obtain ⟨_, _, _, _, rfl⟩ := k2
  rcases hcase with ⟨hpc, ht⟩ | ⟨hpc, hf⟩
  · refine .done _ ⟨k12, hm1, ha1, h1, hd1, ?_⟩
    rw [ite_eq_left ht]
    exact hpc.trans hfound
  · rw [ite_eq_right (by rw [hf]; exact Bool.false_ne_true)]
    rcases hpc with hpc | hpc
    · exact .done _ ⟨k12, hm1, ha1, h1, hd1, hpc.trans hskip⟩
    · subst hpc
      refine eventually_weaken _ _ _ _ ?_ (jump hJ _ hskip)
      rintro _ rfl
      exact ⟨k12, hm1, ha1, h1, hd1, rfl⟩

/-- The tests on the height `h` of the block at index `i`: it is viable when `h` is at least `hmax`,
or is one below `hmax` and `hj + 1` is below `hmax`; and only when `h` is one below `hmax` is the
walk for `J` left to do. -/
private theorem height (s : MachineData) (B : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (i : Nat) (hi : i < blockCapacity) (hB : B.length = stateBytes) (hdi : s.regs.rdi.toBitVec = p)
    (hdx : s.regs.rdx.toBitVec = blockAddr p i) (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 exe)
      (fun st => Fixed s st.data ∧ st.data.dmem = s.dmem ∧ st.data.regs.rax = s.regs.rax ∧
        st.data.regs.r11 = s.regs.r11 ∧ st.data.regs.rdx = s.regs.rdx ∧
        ((st.pc = (exe).addrOf 100 ∧
            ((qwordAt B 101).toNat ≤ (qwordAt B (blockAt i + 5)).toNat ∨
             ((qwordAt B (blockAt i + 5)).toNat + 1 = (qwordAt B 101).toNat ∧
              (qwordAt B 100).toNat + 1 < (qwordAt B 101).toNat))) ∨
         (st.pc = (exe).addrOf 107 ∧ (qwordAt B (blockAt i + 5)).toNat < (qwordAt B 101).toNat ∧
            (qwordAt B (blockAt i + 5)).toNat + 1 ≠ (qwordAt B 101).toNat) ∨
         (st.pc = (exe).addrOf 81 ∧
            (qwordAt B (blockAt i + 5)).toNat + 1 = (qwordAt B 101).toNat ∧
            ¬ (qwordAt B 100).toNat + 1 < (qwordAt B 101).toNat)))
      ⟨s, (exe).addrOf 71⟩ := by
  have hb : stateBytes = 6310912 := rfl
  have hcap : blockCapacity = 16 := rfl
  have hat := blockAt_eq i
  have hadd : blockAddr p i + 40#64 = p + BitVec.ofNat 64 (8 * (blockAt i + 5)) :=
    add_qwords p (blockAt i) 5
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      Nat.shiftRight_zero, BitVec.ofNat_toNat,
      show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl, BitVec.add_zero]
    rw [hdx, hadd]
    exact qword_sep (blockAt i + 5) hm (by omega) (by omega)
  case h_len => exact length_qword (blockAt i + 5) (by omega)
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      Nat.shiftRight_zero, BitVec.ofNat_toNat,
      show BitVec.ofInt 64 (Int64.toInt 808) = 808#64 from rfl, BitVec.add_zero]
    rw [hdi]
    exact qword_sep 101 hm (by omega) (by omega)
  case h_len => exact length_qword 101 (by omega)
  kstep 1
  tactic =>
  rename_i v f1
  have hc : (v.unsigned != (BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofInt 64 (Int.ofBytes
      (List.take 8 (List.drop (8 * (blockAt i + 5)) B)))).toNat).toNat).unsigned -
      (BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop 808 B)))).unsigned) =
      decide ((qwordAt B (blockAt i + 5)).toNat < (qwordAt B 101).toNat) := by
    simp only [v, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact cf_sub _ _
  by_cases h : (qwordAt B (blockAt i + 5)).toNat < (qwordAt B 101).toNat
  case neg =>
    simp only [hc, decide_eq_false h, Bool.not_false, ↓reduceIte]
    exact Eventually.done _ ⟨⟨_, _, _, _, _, _, _, _, _, rfl⟩, rfl, rfl, rfl, rfl,
      .inl ⟨rfl, .inl (Nat.le_of_not_lt h)⟩⟩
  simp only [hc, decide_eq_true h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  clear hc
  clear_value v f1
  sym =>
  kstep 1
  tactic =>
  rename_i w f2
  have hw : w = qwordAt B (blockAt i + 5) + 1#64 := by
    simp only [w, qwordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  have hwn : w.toNat = (qwordAt B (blockAt i + 5)).toNat + 1 := by
    have := (qwordAt B 101).isLt
    rw [hw, BitVec.toNat_add]
    simp only [show (1#64).toNat = 1 from rfl]
    omega
  clear_value w f2
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      Nat.shiftRight_zero, BitVec.ofNat_toNat,
      show BitVec.ofInt 64 (Int64.toInt 808) = 808#64 from rfl, BitVec.add_zero]
    rw [hdi]
    exact qword_sep 101 hm (by omega) (by omega)
  case h_len => exact length_qword 101 (by omega)
  kstep 1
  tactic =>
  rename_i v2 f3
  have hv2 : (v2 == BitVec.zero 64) = decide (w = qwordAt B 101) := by
    rw [← sub_beq_zero]
    simp only [v2, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  by_cases e : w = qwordAt B 101
  case neg =>
    have hz : (!v2 == BitVec.zero 64) = true := by rw [hv2, decide_eq_false e]; rfl
    simp only [hz, ↓reduceIte]
    exact Eventually.done _ ⟨⟨_, _, _, _, _, _, _, _, _, rfl⟩, rfl, rfl, rfl, rfl,
      .inr (.inl ⟨rfl, h, fun x => e (BitVec.eq_of_toNat_eq (hwn.trans x))⟩)⟩
  have en : (qwordAt B (blockAt i + 5)).toNat + 1 = (qwordAt B 101).toNat := by rw [← hwn, e]
  have hz : (!v2 == BitVec.zero 64) = false := by rw [hv2, decide_eq_true e]; rfl
  simp only [hz, Bool.false_eq_true, ↓reduceIte]
  clear hv2 hz
  clear_value v2 f3
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      Nat.shiftRight_zero, BitVec.ofNat_toNat,
      show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl, BitVec.add_zero]
    rw [hdx, hadd]
    exact qword_sep (blockAt i + 5) hm (by omega) (by omega)
  case h_len => exact length_qword (blockAt i + 5) (by omega)
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      Nat.shiftRight_zero, BitVec.ofNat_toNat,
      show BitVec.ofInt 64 (Int64.toInt 800) = 800#64 from rfl, BitVec.add_zero]
    rw [hdi]
    exact qword_sep 100 hm (by omega) (by omega)
  case h_len => exact length_qword 100 (by omega)
  kstep 1
  tactic =>
  rename_i v3 f4
  have hc : (v3.unsigned != (BitVec.ofInt 64 (Int.ofBytes
      (List.take 8 (List.drop 800 B)))).unsigned -
      (BitVec.ofInt 64 (Int.ofBytes
      (List.take 8 (List.drop (8 * (blockAt i + 5)) B)))).unsigned) =
      decide ((qwordAt B 100).toNat < (qwordAt B (blockAt i + 5)).toNat) := cf_sub _ _
  by_cases h' : (qwordAt B 100).toNat < (qwordAt B (blockAt i + 5)).toNat
  · simp only [hc, decide_eq_true h', ↓reduceIte]
    exact Eventually.done _ ⟨⟨_, _, _, _, _, _, _, _, _, rfl⟩, rfl, rfl, rfl, rfl,
      .inl ⟨rfl, .inr ⟨en, by omega⟩⟩⟩
  · simp only [hc, decide_eq_false h', Bool.false_eq_true, ↓reduceIte]
    exact Eventually.done _ ⟨⟨_, _, _, _, _, _, _, _, _, rfl⟩, rfl, rfl, rfl, rfl,
      .inr (.inr ⟨rfl, en, by omega⟩)⟩

/-- The walk and the tests decide whether the block at index `i` is a viable head. -/
private theorem head_test (s : MachineData) (B : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (i : Nat) (hi : i < blockCapacity) (hB : B.length = stateBytes) (hdi : s.regs.rdi.toBitVec = p)
    (hax : (qwordAt B 97 - s.regs.rax.toBitVec).toNat = i)
    (hdx : s.regs.rdx.toBitVec = blockAddr p i) (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 exe)
      (fun st => Fixed s st.data ∧ st.data.dmem = s.dmem ∧ st.data.regs.rax = s.regs.rax ∧
        st.data.regs.r11 = s.regs.r11 ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.pc = (if isHead B i then (exe).addrOf 100 else (exe).addrOf 107))
      ⟨s, (exe).addrOf 51⟩ := by
  refine step_at (d := .label ".LframeHead") rfl ?_
  simp only [Directive.interp, Effects.All]
  refine eventually_trans _ _ _ _ (head_walk (k := 52) (b := 98) (fi := 71)
    (again := ".LframeHeadAnc") (next := ".LframeHeadNext") (found := ".LframeHeight")
    (part (l := walkStart _) rfl) (part (l := walkCode _ _ _ _) rfl) rfl
    (Labels.label!_of_label? (label?_eq_some_addrOf rfl))
    (Labels.label!_of_label? (label?_eq_some_addrOf rfl))
    (Labels.label!_of_label? (label?_eq_some_addrOf rfl))
    s B p R i hi (by decide) hB hdi hax hdx hm) ?_
  rintro ⟨s1, pc1⟩ ⟨k1, hm1, ha1, h1, hd1, hpc⟩
  dsimp only at k1 hm1 ha1 h1 hd1 hpc
  subst hpc
  by_cases ht : inTree B i = true
  case neg =>
    rw [ite_eq_right (show ¬ anc (treeTo B (i + 1)) (qwordAt B 98).toNat
      (qwordAt B (blockAt i)).toNat = true from ht)]
    refine .done _ ⟨k1, hm1, ha1, h1, hd1, ?_⟩
    have : isHead B i = false := by unfold isHead; rw [Bool.eq_false_iff.2 ht, Bool.false_and]
    rw [ite_eq_right (by rw [this]; exact Bool.false_ne_true)]
  rw [ite_eq_left (show anc (treeTo B (i + 1)) (qwordAt B 98).toNat
    (qwordAt B (blockAt i)).toNat = true from ht)]
  have hhead : isHead B i = viableAt B i := by unfold isHead; rw [ht, Bool.true_and]
  rw [hhead]
  have hm1' : s1.dmem =⋆ Eq (B.At p) ⋆ R := by rw [hm1]; exact hm
  refine eventually_trans _ _ _ _ (height s1 B p R i hi hB (by rw [k1.rdi]; exact hdi)
    (by rw [hd1]; exact hdx) hm1') ?_
  rintro ⟨s2, pc2⟩ ⟨k2, hm2, ha2, h2, hd2, (⟨hpc, hv⟩ | ⟨hpc, hlt, hne⟩ | ⟨hpc, he, hj⟩)⟩
  · dsimp only at k2 hm2 ha2 h2 hd2 hpc
    refine .done _ ⟨k1.trans k2, hm2.trans hm1, ha2.trans ha1, h2.trans h1, hd2.trans hd1, ?_⟩
    have : viableAt B i = true := by
      unfold viableAt viable
      exact decide_eq_true (hv.imp_right fun x => ⟨x.1, .inl x.2⟩)
    rw [ite_eq_left this]; exact hpc
  · dsimp only at k2 hm2 ha2 h2 hd2 hpc
    refine .done _ ⟨k1.trans k2, hm2.trans hm1, ha2.trans ha1, h2.trans h1, hd2.trans hd1, ?_⟩
    have : viableAt B i = false := by
      unfold viableAt viable
      exact decide_eq_false fun x => x.elim (fun x => absurd hlt (Nat.not_lt.2 x)) fun x => hne x.1
    rw [ite_eq_right (by rw [this]; exact Bool.false_ne_true)]; exact hpc
  · dsimp only at k2 hm2 ha2 h2 hd2 hpc
    subst hpc
    have k12 := k1.trans k2
    refine eventually_weaken _ _ _ _ ?_ (head_walk (k := 81) (b := 99) (fi := 100)
      (again := ".LframeTipAnc") (next := ".LframeTipNext") (found := ".LframeHeadKeep")
      (part (l := walkStart _) rfl) (part (l := walkCode _ _ _ _) rfl) rfl
      (Labels.label!_of_label? (label?_eq_some_addrOf rfl))
      (Labels.label!_of_label? (label?_eq_some_addrOf rfl))
      (Labels.label!_of_label? (label?_eq_some_addrOf rfl))
      s2 B p R i hi (by decide) hB (by rw [k12.rdi]; exact hdi)
      (by rw [ha2, ha1]; exact hax) (by rw [hd2, hd1]; exact hdx) (by rw [hm2]; exact hm1'))
    rintro ⟨s3, pc3⟩ ⟨k3, hm3, ha3, h3, hd3, hpc⟩
    dsimp only at k3 hm3 ha3 h3 hd3 hpc
    have hv : viableAt B i = anc (treeTo B (i + 1)) (qwordAt B 99).toNat
        (qwordAt B (blockAt i)).toNat := by
      unfold viableAt viable
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      constructor
      · rintro (x | ⟨-, x | x⟩)
        · omega
        · exact absurd x hj
        · exact x
      · exact fun x => .inr ⟨he, .inr x⟩
    rw [hv]
    exact ⟨k12.trans k3, hm3.trans (hm2.trans hm1), ha3.trans (ha2.trans ha1),
      h3.trans (h2.trans h1), hd3.trans (hd2.trans hd1), hpc⟩

/-- The root of a viable head is written to the frame output. -/
private theorem head_keep (s : MachineData) (B W : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (ts hs : List Nat) (i : Nat) (hi : i < blockCapacity)
    (hc : hs.length < blockCapacity) (hB : B.length = stateBytes) (hW : FrameHolds B W ts hs)
    (hsi : s.regs.rsi.toBitVec = q) (hdx : s.regs.rdx.toBitVec = blockAddr p i)
    (h11 : s.regs.r11.toBitVec = q + BitVec.ofNat 64 (8 * (51 + hs.length)))
    (hm : Both s.dmem B W p q R) :
    Eventually (step1 exe)
      (fun st => Fixed s st.data ∧ st.data.regs.rax = s.regs.rax ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.r11.toBitVec = q + BitVec.ofNat 64 (8 * (51 + (hs.length + 1))) ∧
        Both st.data.dmem B (putHead B W hs.length i) p q R ∧ st.pc = (exe).addrOf 107)
      ⟨s, (exe).addrOf 100⟩ := by
  have hb : stateBytes = 6310912 := rfl
  have hw : frameBytes = 536 := rfl
  have hcap : blockCapacity = 16 := rfl
  have hat := blockAt_eq i
  have hWl := hW.size
  have h0 := hW.headCount
  generalize hs.length = c at *
  have l1 := length_setQword (B := W) (j := 51 + c + 0) (qwordAt B (blockAt i + 0)) (by omega)
  refine step_at (d := .label ".LframeHeadKeep") rfl ?_
  simp only [Directive.interp, Effects.All]
  refine eventually_trans _ _ _ _ (copy_qword (i := 101) (a := 0) (b := 0) rfl rfl s B W p q R
    (blockAt i) (51 + c) (by omega) (by omega) (by omega) (by omega) hdx h11 hm) ?_
  rintro _ ⟨_, m1, rfl, hm1⟩
  sym =>
  kstep 1
  tactic =>
  rename_i d f1
  have hd : d = q + BitVec.ofNat 64 (8 * (51 + (c + 1))) := by
    simp only [d, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [h11]
    exact (BitVec.add_comm _ _).trans (add_qwords q (51 + c) 1)
  clear_value d f1
  refine eventually_weaken _ _ _ _ ?_ (count_up (i := 104) (b := 2) rfl rfl rfl _ B _ p q R
    (by omega) (by omega) hsi hm1)
  rintro _ ⟨_, _, m4, rfl, hm4⟩
  refine ⟨⟨_, _, _, _, _, _, _, _, _, rfl⟩, rfl, rfl, hd, ?_, rfl⟩
  rw [qwordAt_setQword_ne _ (by omega) (by omega), h0] at hm4
  exact hm4

/-- The end of a turn of the loop for the viable heads: the next block, one fewer left. -/
private theorem head_next (s : MachineData) (j : Nat) (hax : s.regs.rax.toBitVec.toNat = j + 1) :
    Eventually (step1 exe)
      (fun st => Fixed s st.data ∧ st.data.dmem = s.dmem ∧
        st.data.regs.rdx.toBitVec = s.regs.rdx.toBitVec + 393336#64 ∧
        st.data.regs.r11 = s.regs.r11 ∧ st.data.regs.rax.toBitVec.toNat = j ∧
        st.pc = (if j = 0 then (exe).addrOf 111 else (exe).addrOf 51))
      ⟨s, (exe).addrOf 107⟩ := by
  obtain ⟨hj, hz0⟩ := count_down hax
  sym =>
  kstep 3
  tactic =>
  rename_i d f0 a f
  have hd : d = s.regs.rdx.toBitVec + 393336#64 := by
    simp only [d, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact BitVec.add_comm _ _
  have ha : a = s.regs.rax.toBitVec - 1#64 := by
    simp only [a, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  have haj : a.toNat = j := by rw [ha]; exact hj
  by_cases h0 : j = 0
  · have hz : (!a == BitVec.zero 64) = false := by rw [ha, hz0.2 h0]; rfl
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact Eventually.done _
      ⟨⟨_, _, _, _, _, _, _, _, _, rfl⟩, rfl, hd, rfl, haj, (ite_eq_left h0).symm⟩
  · have hz : (!a == BitVec.zero 64) = true := by
      rw [ha]; simpa using fun e => h0 (hz0.1 e)
    simp only [hz, ↓reduceIte]
    exact Eventually.done _
      ⟨⟨_, _, _, _, _, _, _, _, _, rfl⟩, rfl, hd, rfl, haj, (ite_eq_right h0).symm⟩

/-- One turn of the loop for the viable heads, with `j + 1` of the blocks left: the block at index
`i` is written if it is a viable head. -/
private theorem head_turn (s : MachineData) (B W : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (ts hs : List Nat) (i j : Nat) (hc : blockCount B = i + (j + 1))
    (hcc : blockCount B ≤ blockCapacity) (hts : ts.length ≤ blockCapacity) (hhs : hs.length ≤ i)
    (hB : B.length = stateBytes) (hW : FrameHolds B W ts hs)
    (hdi : s.regs.rdi.toBitVec = p) (hsi : s.regs.rsi.toBitVec = q)
    (hax : s.regs.rax.toBitVec.toNat = j + 1) (hdx : s.regs.rdx.toBitVec = blockAddr p i)
    (h11 : s.regs.r11.toBitVec = q + BitVec.ofNat 64 (8 * (51 + hs.length)))
    (hm : Both s.dmem B W p q R) :
    Eventually (step1 exe)
      (fun st => Fixed s st.data ∧ st.data.regs.rax.toBitVec.toNat = j ∧
        st.data.regs.rdx.toBitVec = blockAddr p (i + 1) ∧
        (∃ W', FrameHolds B W' ts (hs ++ if isHead B i then [i] else []) ∧
          Both st.data.dmem B W' p q R) ∧
        st.data.regs.r11.toBitVec = q + BitVec.ofNat 64
          (8 * (51 + (hs ++ if isHead B i then [i] else []).length)) ∧
        st.pc = (if j = 0 then (exe).addrOf 111 else (exe).addrOf 51))
      ⟨s, (exe).addrOf 51⟩ := by
  have hsub : (qwordAt B 97 - s.regs.rax.toBitVec).toNat = i := by
    have h97 : (qwordAt B 97).toNat = i + (j + 1) := hc
    have := (qwordAt B 97).isLt
    rw [BitVec.toNat_sub, hax, h97]; omega
  refine eventually_trans _ _ _ _ (head_test s B p _ i (by omega) hB hdi hsub hdx hm) ?_
  rintro ⟨s1, pc1⟩ ⟨k1, hm1, ha1, h1, hd1, hpc⟩
  dsimp only at k1 hm1 ha1 h1 hd1 hpc
  subst hpc
  have hm1' : Both s1.dmem B W p q R := by rw [hm1]; exact hm
  by_cases ht : isHead B i = true
  · simp only [ht, ↓reduceIte]
    refine eventually_trans _ _ _ _ (head_keep s1 B W p q R ts hs i (by omega) (by omega) hB hW
      (by rw [k1.rsi]; exact hsi) (by rw [hd1]; exact hdx) (by rw [h1]; exact h11) hm1') ?_
    rintro ⟨s2, pc2⟩ ⟨k2, ha2, hd2, h2, hm2, hpc⟩
    dsimp only at k2 ha2 hd2 h2 hm2 hpc
    subst hpc
    refine eventually_weaken _ _ _ _ ?_ (head_next s2 j (by rw [ha2, ha1]; exact hax))
    rintro ⟨s3, pc3⟩ ⟨k3, hm3, hd3, h3, ha3, hpc⟩
    dsimp only at k3 hm3 hd3 h3 ha3 hpc
    exact ⟨(k1.trans k2).trans k3, ha3, by rw [hd3, hd2, hd1, hdx]; exact blockAddr_succ p i,
      ⟨_, hW.putHead hts (by omega) i, by rw [hm3]; exact hm2⟩,
      by rw [h3, List.length_append]; exact h2, hpc⟩
  · simp only [ht, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    refine eventually_weaken _ _ _ _ ?_ (head_next s1 j (by rw [ha1]; exact hax))
    rintro ⟨s3, pc3⟩ ⟨k3, hm3, hd3, h3, ha3, hpc⟩
    dsimp only at k3 hm3 hd3 h3 ha3 hpc
    exact ⟨k1.trans k3, ha3, by rw [hd3, hd1, hdx]; exact blockAddr_succ p i,
      ⟨W, hW, by rw [hm3]; exact hm1'⟩, by rw [h3, h1]; exact h11, hpc⟩

/-- **The loop for the viable heads**, over the blocks: the frame output holds the blocks of the
tree and the viable heads. -/
private theorem head_loop (s : MachineData) (B W : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (ts : List Nat) (hc1 : 1 ≤ blockCount B)
    (hc : blockCount B ≤ blockCapacity) (hts : ts.length ≤ blockCapacity)
    (hB : B.length = stateBytes) (hW : FrameHolds B W ts [])
    (hdi : s.regs.rdi.toBitVec = p) (hsi : s.regs.rsi.toBitVec = q)
    (hax : s.regs.rax.toBitVec = qwordAt B 97) (hdx : s.regs.rdx.toBitVec = blockAddr p 0)
    (h11 : s.regs.r11.toBitVec = q + 408#64) (hm : Both s.dmem B W p q R) :
    Eventually (step1 exe)
      (fun st => Fixed s st.data ∧
        (∃ W', FrameHolds B W' ts (headIndices B (blockCount B)) ∧
          Both st.data.dmem B W' p q R) ∧
        st.pc = (exe).addrOf 111)
      ⟨s, (exe).addrOf 51⟩ := by
  refine tailrec_loop
    (onLoop := fun (j : Nat) st => st.pc = (exe).addrOf 51 ∧ Fixed s st.data ∧
      st.data.regs.rax.toBitVec.toNat = j ∧ 1 ≤ j ∧ ∃ i, blockCount B = i + j ∧
        st.data.regs.rdx.toBitVec = blockAddr p i ∧
        (∃ W', FrameHolds B W' ts (headIndices B i) ∧ Both st.data.dmem B W' p q R) ∧
        st.data.regs.r11.toBitVec = q + BitVec.ofNat 64 (8 * (51 + (headIndices B i).length)))
    (onExit := fun _ st => Fixed s st.data ∧
        (∃ W', FrameHolds B W' ts (headIndices B (blockCount B)) ∧
          Both st.data.dmem B W' p q R) ∧
        st.pc = (exe).addrOf 111)
    (· < ·) Nat.lt_wfRel.wf (blockCount B) ?_ ?_ (fun _ h => h)
  · exact ⟨rfl, Fixed.refl s, by rw [hax]; rfl, hc1, 0, (Nat.zero_add _).symm, hdx,
      ⟨W, hW, hm⟩, h11⟩
  · rintro j ⟨st, pc⟩ ⟨hpc, hk, ha, hj1, i, hij, hd, ⟨W1, hW1, hm1⟩, h1⟩
    dsimp only at hpc hk ha hd hm1 h1
    subst hpc
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    refine eventually_weaken _ _ _ _ ?_ (head_turn st B W1 p q R ts _ i j hij hc hts
      (length_headIndices_le B i) hB hW1 (by rw [hk.rdi]; exact hdi)
      (by rw [hk.rsi]; exact hsi) ha hd h1 hm1)
    rintro ⟨s2, pc2⟩ ⟨k2, ha2, hd2, ⟨W2, hW2, hm2⟩, h2, hpc2⟩
    dsimp only at k2 ha2 hd2 hm2 h2 hpc2
    rw [← headIndices_succ] at hW2 h2
    by_cases h0 : j = 0
    · rw [ite_eq_left h0] at hpc2
      rw [show i + 1 = blockCount B by omega] at hW2
      exact .break ⟨hk.trans k2, ⟨W2, hW2, hm2⟩, hpc2⟩
    · rw [ite_eq_right h0] at hpc2
      exact .loop j ⟨hpc2, hk.trans k2, ha2, by omega, i + 1, by omega, hd2, ⟨W2, hW2, hm2⟩, h2⟩
        (by omega) (fun _ h => h)

/-! ## The whole procedure -/

private theorem ret_done (s : MachineData) (ra : Int64) (X : Mem 64 → Prop)
    (hmem : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ X) :
    Eventually (step1 exe)
      (fun st => st.pc = ra ∧ st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8 ∧
        st.data.df = s.df ∧
        SavedRegs s st.data ∧ st.data.dmem = s.dmem ∧ st.data.regs.rax.toBitVec = 1#64)
      ⟨s, (exe).addrOf 111⟩ := by
  sym => kstep 2; tactic =>
  refine Eventually.done _ ⟨?_, ?_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · simp (config := { zetaDelta := true })

omit [WellFormedLayout toFrameProg] in
/-- Memory that holds three things and the rest holds them with the first one third. -/
private theorem third {m : Mem 64} {S X Y R : Mem 64 → Prop} (h : m =⋆ S ⋆ (X ⋆ (Y ⋆ R))) :
    m =⋆ X ⋆ (Y ⋆ (S ⋆ R)) := by
  rw [sep_comm_l Y S R, sep_comm_l X S _]; exact h

omit [WellFormedLayout toFrameProg] in
/-- And with the third one first. -/
private theorem first {m : Mem 64} {S X Y R : Mem 64 → Prop} (h : m =⋆ X ⋆ (Y ⋆ (S ⋆ R))) :
    m =⋆ S ⋆ (X ⋆ (Y ⋆ R)) := by
  rw [sep_comm_l Y S R, sep_comm_l X S _] at h; exact h

/-- **The execution of the procedure of the FG frame**, in terms of the quadwords of the concrete
state `B` at `p` and of the frame output `W` at `q`: it returns 1, the frame output holds the blocks
of the tree and the viable heads of `B` (`FrameHolds`), and the concrete state is as it was. -/
public theorem toFrame_exec (t : MachineData) (ra : Int64) (B W : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (hB : B.length = stateBytes) (hW : W.length = frameBytes)
    (hc : blockCount B ≤ blockCapacity) (hdi : t.regs.rdi.toBitVec = p)
    (hsi : t.regs.rsi.toBitVec = q)
    (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Eq (B.At p) ⋆ (Eq (W.At q) ⋆ R))) :
    Eventually (step1 exe)
      (fun st => st.pc = ra ∧ st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8 ∧
        st.data.df = t.df ∧ SavedRegs t st.data ∧ st.data.regs.rax.toBitVec = 1#64 ∧
        ∃ W', FrameHolds B W' (treeIndices B (blockCount B)) (headIndices B (blockCount B)) ∧
          (st.data.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
            (Eq (B.At p) ⋆ (Eq (W'.At q) ⋆ R))))
      ⟨t, (exe).addrOf 0⟩ := by
  have hm : Both t.dmem B W p q (RetCell ra t.regs.rsp.toBitVec ⋆ R) := third hmem
  -- from the return on
  have finish : ∀ (s : MachineData) (W' : List UInt8), Fixed t s →
      FrameHolds B W' (treeIndices B (blockCount B)) (headIndices B (blockCount B)) →
      Both s.dmem B W' p q (RetCell ra t.regs.rsp.toBitVec ⋆ R) →
      Eventually (step1 exe)
        (fun st => st.pc = ra ∧ st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8 ∧
          st.data.df = t.df ∧ SavedRegs t st.data ∧ st.data.regs.rax.toBitVec = 1#64 ∧
          ∃ W', FrameHolds B W' (treeIndices B (blockCount B)) (headIndices B (blockCount B)) ∧
            (st.data.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
              (Eq (B.At p) ⋆ (Eq (W'.At q) ⋆ R))))
        ⟨s, (exe).addrOf 111⟩ := by
    intro s W' k hW' hm'
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := k
    refine eventually_weaken _ _ _ _ ?_ (ret_done _ ra _ (first hm'))
    rintro ⟨s3, pc3⟩ ⟨h1, h2, h3, h4, h5, h6⟩
    dsimp only at h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h6, W', hW', by rw [h5]; exact first hm'⟩
  refine step_at (d := .label "toFrame") rfl ?_
  simp only [Directive.interp, Effects.All]
  refine eventually_trans _ _ _ _ (start t B W p q _ hB hW hdi hsi hm) ?_
  rintro ⟨s1, pc1⟩ ⟨k1, hpc, hm1⟩
  dsimp only at k1 hpc hm1
  subst hpc
  have hW1 := frameStart_holds B hW
  refine eventually_trans _ _ _ _ (end_head s1 B p _ hB (by rw [k1.rdi]; exact hdi) hm1) ?_
  rintro ⟨s2, pc2⟩ ⟨k2, hd2, (⟨h0, hpc⟩ | ⟨h0, hpc, hax2, hcx2, hdx2⟩)⟩
  · dsimp only at k2 hd2 hpc
    subst hpc
    have hz : blockCount B = 0 := by
      show (qwordAt B 97).toNat = 0
      rw [h0]; rfl
    refine finish s2 _ (k1.trans k2) ?_ (by rw [hd2]; exact hm1)
    rw [hz]; exact hW1
  dsimp only at k2 hd2 hpc hax2 hcx2 hdx2
  subst hpc
  have k12 := k1.trans k2
  have hc1 : 1 ≤ blockCount B := by
    rcases Nat.eq_zero_or_pos (qwordAt B 97).toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by rw [h]; rfl)) h0
    · exact h
  refine eventually_trans _ _ _ _ (end_loop s2 p q (blockCount B) hc1 (by rw [hcx2]; rfl) hdx2
    (by rw [k12.rsi]; exact hsi)) ?_
  rintro ⟨s3, pc3⟩ ⟨k3, hd3, hax3, hdx3, h113, hpc⟩
  dsimp only at k3 hd3 hax3 hdx3 h113 hpc
  subst hpc
  have k13 := k12.trans k3
  refine eventually_trans _ _ _ _ (tree_loop s3 B _ p q _ (blockCount B) hc1 hc hB hW1
    (by rw [k13.rdi]; exact hdi) (by rw [k13.rsi]; exact hsi) (by rw [hax3, hax2]; rfl) hdx3 h113
    (by rw [hd3, hd2]; exact hm1)) ?_
  rintro ⟨s4, pc4⟩ ⟨k4, hdx4, ⟨W4, hW4, hm4⟩, hpc⟩
  dsimp only at k4 hdx4 hm4 hpc
  subst hpc
  have k14 := k13.trans k4
  refine eventually_trans _ _ _ _ (heads_start s4 B p q _ hB (by rw [k14.rdi]; exact hdi)
    (by rw [k14.rsi]; exact hsi) hm4) ?_
  rintro ⟨s5, pc5⟩ ⟨k5, hd5, hdx5, hax5, h115, hpc⟩
  dsimp only at k5 hd5 hdx5 hax5 h115 hpc
  subst hpc
  have k15 := k14.trans k5
  refine eventually_trans _ _ _ _ (head_loop s5 B W4 p q _ _ hc1 hc
    (Nat.le_trans (length_treeIndices_le B _) hc) hB hW4 (by rw [k15.rdi]; exact hdi)
    (by rw [k15.rsi]; exact hsi) hax5 (by rw [hdx5]; exact hdx4) h115
    (by rw [hd5]; exact hm4)) ?_
  rintro ⟨s6, pc6⟩ ⟨k6, ⟨W6, hW6, hm6⟩, hpc⟩
  dsimp only at k6 hm6 hpc
  subst hpc
  exact finish s6 W6 (k15.trans k6) hW6 hm6

end
end GoldilocksAsm
