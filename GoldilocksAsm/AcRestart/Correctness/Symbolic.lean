module

public import GoldilocksAsm.AcRestart.Program
public import GoldilocksAsm.AcRestart.Correctness.Model
public import GoldilocksAsm.Common.Ac.SlotCheck
import GoldilocksAsm.Common.Machine.Append
import GoldilocksAsm.Common.Machine.StatusFlags
import GoldilocksAsm.Common.Machine.Stores
import GoldilocksAsm.Common.Machine.Walk
import Kraken.Tactics
import Kraken.X64.Sep
public import Kraken.X64.ProcSpec
public import Kraken.X64.SysV

/-! # The execution of the restart of the AC, in terms of quadwords

`acRestart_exec` runs the program `acRestartProg Δ k g` (`AcRestart/Program.lean`) in kraken's
x86-64 semantics (`step1`), from its entry to the return address, and says which bytes it leaves
(`restartedState`, `AcRestart/Correctness/Model.lean`). Nothing in this file defines how an
instruction executes.

The proof follows the program: the checks on the time and the slot (`checks`, from
`Common/Ac/SlotCheck.lean`), the writes of the part of `𝒜` (`ac_part`, with the runs of stores of
`Common/Machine/Stores.lean`), the loop that takes the pointers past the last block (`end_loop`),
and the loop over the blocks (`block_loop`). One turn of that loop (`block_turn`) compares the root
with the genesis root (`block_head`), walks up the tree (`anc_loop`, from
`Common/Machine/Walk.lean`) and writes the time (`put_genesis`, `put_tree`, `put_outside`). Each
loop is kraken's loop rule `tailrec_loop` around the lemma for one turn. -/

namespace GoldilocksAsm

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

-- `kstep` unfolds kraken's interpreter by definitional reduction, which nests deeply.
set_option maxRecDepth 100000
-- The same list of rewriting rules is used for every memory access, whichever of them apply.
set_option linter.unusedSimpArgs false

/-- What every part of the procedure leaves as it was, from the state `s` to the state `st`: the
stack pointer, the callee-saved registers, `df`, the pointer in `rdi` and the time in `rsi`. -/
private def Fixed (s st : MachineData) : Prop :=
  st.regs.rsp = s.regs.rsp ∧ SavedRegs s st ∧ st.df = s.df ∧ st.regs.rdi = s.regs.rdi ∧
  st.regs.rsi = s.regs.rsi

private theorem Fixed.refl (s : MachineData) : Fixed s s :=
  ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

private theorem Fixed.trans {a b c : MachineData} (h1 : Fixed a b) (h2 : Fixed b c) :
    Fixed a c := by
  obtain ⟨a1, ⟨a2, a3, a4, a5, a6, a7⟩, a8, a9, a10⟩ := h1
  obtain ⟨b1, ⟨b2, b3, b4, b5, b6, b7⟩, b8, b9, b10⟩ := h2
  exact ⟨b1.trans a1, ⟨b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5,
    b6.trans a6, b7.trans a7⟩, b8.trans a8, b9.trans a9, b10.trans a10⟩

/-- Changing the other registers, the x86-64 flags and the memory leaves the rest fixed. -/
private theorem fixed (s : MachineData) (a c d r8 r9 r10 r11 : UInt64) (f : StatusFlags)
    (m : Mem 64) :
    Fixed s { s with
      regs := { s.regs with
        rax := a, rcx := c, rdx := d, r8 := r8, r9 := r9, r10 := r10, r11 := r11 },
      status := f, dmem := m } :=
  ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

section
variable (Δ k g : Nat) [WellFormedLayout (acRestartProg Δ k g)]

local notation "exe" => Kraken.Program.toExecutable (acRestartProg Δ k g)

/-! ## The two returns -/

private theorem ret_done (s : MachineData) (ra : Int64) (X : Mem 64 → Prop)
    (hmem : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ X) :
    Eventually (step1 exe)
      (fun st => st.pc = ra ∧ st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8 ∧
        st.data.df = s.df ∧
        SavedRegs s st.data ∧ st.data.dmem = s.dmem ∧ st.data.regs.rax.toBitVec = 1#64)
      ⟨s, (exe).addrOf 104⟩ := by
  sym => kstep 2; tactic =>
  refine Eventually.done _ ⟨?_, ?_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · simp (config := { zetaDelta := true })

private theorem ret_reject (s : MachineData) (ra : Int64) (X : Mem 64 → Prop)
    (hmem : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ X) :
    Eventually (step1 exe)
      (fun st => st.pc = ra ∧ st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8 ∧
        st.data.df = s.df ∧
        SavedRegs s st.data ∧ st.data.dmem = s.dmem ∧ st.data.regs.rax.toBitVec = 0#64)
      ⟨s, (exe).addrOf 107⟩ := by
  sym => kstep 2; tactic =>
  refine Eventually.done _ ⟨?_, ?_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · simp (config := { zetaDelta := true })

/-! ## The part of `𝒜` -/

private theorem zero_rax (s : MachineData) :
    Eventually (step1 exe)
      (fun st => Fixed s st.data ∧ st.data.dmem = s.dmem ∧ st.data.regs.rax.toBitVec = 0#64 ∧
        st.pc = (exe).addrOf 30)
      ⟨s, (exe).addrOf 29⟩ := by
  sym => kstep 1; tactic =>
  refine Eventually.done _ ⟨fixed _ _ _ _ _ _ _ _ _ _, rfl, ?_, rfl⟩
  simp (config := { zetaDelta := true })

private theorem one_rcx (s : MachineData) :
    Eventually (step1 exe)
      (fun st => Fixed s st.data ∧ st.data.dmem = s.dmem ∧ st.data.regs.rcx.toBitVec = 1#64 ∧
        st.pc = (exe).addrOf 51)
      ⟨s, (exe).addrOf 50⟩ := by
  sym => kstep 1; tactic =>
  exact Eventually.done _ ⟨fixed _ _ _ _ _ _ _ _ _ _, rfl, rfl, rfl⟩

/-- The writes of the part of `𝒜`, for the slot in `r8` and the time in `rsi`. -/
private theorem ac_part (s : MachineData) (B : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (hB : B.length = stateBytes) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 exe)
      (fun st => Fixed s st.data ∧ st.pc = (exe).addrOf 53 ∧
        (st.data.dmem =⋆ Eq ((restartAc s.regs.rsi.toBitVec s.regs.r8.toBitVec B).At p) ⋆ R))
      ⟨s, (exe).addrOf 28⟩ := by
  have hb : stateBytes = 6310912 := rfl
  have hcl : ∀ j ∈ clearedAt, j < 788862 := by decide
  have fm : ∀ (s : MachineData) (m : Mem 64), Fixed s { s with dmem := m } :=
    fun _ _ => ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  have l1 := length_setQword (B := B) (j := acAt) s.regs.r8.toBitVec
    (by rw [hB, hb, show acAt = 788679 from rfl]; omega)
  refine eventually_trans _ _ _ _ (stores_exec (r := .r8) [acAt] 28 s B
    (fun k hk => by
      match k, hk with
      | 0, _ => rfl) (fun j hj => by
        rw [List.mem_singleton.1 hj, hB, hb, show acAt = 788679 from rfl]; omega)
    (by rw [hB, hb]; omega) hdi hm) ?_
  rintro _ ⟨m1, rfl, hm1⟩
  refine eventually_trans _ _ _ _ (zero_rax Δ k g { s with dmem := m1 }) ?_
  rintro ⟨s2, pc2⟩ ⟨k2, hd2, hax, hpc⟩
  dsimp only at k2 hd2 hax hpc
  subst hpc
  have l2 := length_fillQwords 0#64 clearedAt (B := setQword B acAt s.regs.r8.toBitVec)
    (fun j hj => by have := hcl j hj; rw [l1, hB, hb]; omega)
  refine eventually_trans _ _ _ _ (stores_exec (r := .rax) (p := p) (R := R) clearedAt 30 s2
    (setQword B acAt s.regs.r8.toBitVec)
    (fun k hk => by
      have hk' : k < 20 := hk
      match k, hk' with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _
      | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ => rfl
      | n + 20, h => exact absurd h (by omega))
    (fun j hj => by have := hcl j hj; rw [l1, hB, hb]; omega)
    (by rw [l1, hB, hb]; omega) (by rw [k2.2.2.2.1]; exact hdi) (by rw [hd2]; exact hm1)) ?_
  rintro _ ⟨m3, rfl, hm3⟩
  have hax' : s2.regs.get64 .rax = 0#64 := hax
  rw [hax'] at hm3
  refine eventually_trans _ _ _ _ (one_rcx Δ k g { s2 with dmem := m3 }) ?_
  rintro ⟨s4, pc4⟩ ⟨k4, hd4, hcx, hpc⟩
  dsimp only at k4 hd4 hcx hpc
  subst hpc
  have k24 : Fixed s s4 := ((fm s m1).trans k2).trans ((fm s2 m3).trans k4)
  have hcx' : s4.regs.get64 .rcx = 1#64 := hcx
  have l3 := length_setQword
    (B := fillQwords (setQword B acAt s.regs.r8.toBitVec) clearedAt 0#64) (j := restartTimeAt) 1#64
    (by rw [l2, l1, hB, hb, show restartTimeAt = 788862 from rfl]; omega)
  refine eventually_trans _ _ _ _ (stores_exec (r := .rcx) (p := p) (R := R) [restartTimeAt] 51 s4
    (fillQwords (setQword B acAt s.regs.r8.toBitVec) clearedAt 0#64)
    (fun k hk => by
      match k, hk with
      | 0, _ => rfl) (fun j hj => by
        rw [List.mem_singleton.1 hj, l2, l1, hB, hb, show restartTimeAt = 788862 from rfl]; omega)
    (by rw [l2, l1, hB, hb]; omega) (by rw [k24.2.2.2.1]; exact hdi) (by rw [hd4]; exact hm3)) ?_
  rintro _ ⟨m5, rfl, hm5⟩
  rw [hcx'] at hm5
  refine eventually_weaken _ _ _ _ ?_ (stores_exec (r := .rsi) (p := p) (R := R)
    [restartTimeAt + 1] 52 { s4 with dmem := m5 }
    (setQword (fillQwords (setQword B acAt s.regs.r8.toBitVec) clearedAt 0#64) restartTimeAt 1#64)
    (fun k hk => by
      match k, hk with
      | 0, _ => rfl) (fun j hj => by
        rw [List.mem_singleton.1 hj, l3, l2, l1, hB, hb, show restartTimeAt = 788862 from rfl])
    (by rw [l3, l2, l1, hB, hb]; omega) (by rw [← hdi, ← k24.2.2.2.1]) hm5)
  rintro _ ⟨m6, rfl, hm6⟩
  have hsi : s4.regs.get64 .rsi = s.regs.rsi.toBitVec := by
    show s4.regs.rsi.toBitVec = _
    rw [k24.2.2.2.2]
  have hm6' : m6 =⋆ Eq ((setQword (setQword (fillQwords (setQword B acAt s.regs.r8.toBitVec)
      clearedAt 0#64) restartTimeAt 1#64) (restartTimeAt + 1) (s4.regs.get64 .rsi)).At p) ⋆ R := hm6
  rw [hsi] at hm6'
  exact ⟨k24.trans ((fm s4 m5).trans (fm _ m6)), rfl, hm6'⟩

/-! ## The loop past the last block -/

/-- Before the loop: the number of blocks goes to `rax` and `rcx`, and the pointers to the first
block and to its time to `rdx` and `r11`. -/
private theorem end_head (s : MachineData) (B : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (hB : 8 * 98 ≤ B.length) (hBl : B.length ≤ 2 ^ 64) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 exe)
      (fun st => Fixed s st.data ∧ st.data.dmem = s.dmem ∧
        st.data.regs.rax.toBitVec = qwordAt B 97 ∧
        ((qwordAt B 97 = 0#64 ∧ st.pc = (exe).addrOf 104) ∨
         (qwordAt B 97 ≠ 0#64 ∧ st.pc = (exe).addrOf 59 ∧
          st.data.regs.rcx.toBitVec = qwordAt B 97 ∧ st.data.regs.rdx.toBitVec = p + 816#64 ∧
          st.data.regs.r11.toBitVec = p + 6295112#64)))
      ⟨s, (exe).addrOf 53⟩ := by
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      Nat.shiftRight_zero, BitVec.ofNat_toNat,
      show BitVec.ofInt 64 (Int64.toInt 776) = 776#64 from rfl, BitVec.add_zero]
    rw [hdi]
    exact qword_sep 97 hm (by omega) hBl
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
    exact Eventually.done _ ⟨fixed _ _ _ _ _ _ _ _ _ _, rfl, rfl, .inl ⟨h, rfl⟩⟩
  · have hz : (v == BitVec.zero 64) = false := by rw [hv]; simpa using h
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    clear hz
    clear_value v
    sym =>
    kstep 3
    tactic =>
    refine Eventually.done _ ⟨fixed _ _ _ _ _ _ _ _ _ _, rfl, rfl, .inr ⟨h, rfl, ?_, ?_, ?_⟩⟩
    · simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, qwordAt]
    · simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
        BitVec.ofInt_ofNat,
        show BitVec.ofInt 64 (Int64.toInt 816) = 816#64 from rfl, BitVec.add_zero]
      rw [hdi]
    · simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
        BitVec.ofInt_ofNat,
        show BitVec.ofInt 64 (Int64.toInt 6295112) = 6295112#64 from rfl, BitVec.add_zero]
      rw [hdi]

/-- One turn of the loop: the next block and the next time, one fewer left. -/
private theorem end_turn (s : MachineData) :
    Eventually (step1 exe)
      (fun st => Fixed s st.data ∧ st.data.dmem = s.dmem ∧ st.data.regs.rax = s.regs.rax ∧
        st.data.regs.rdx.toBitVec = s.regs.rdx.toBitVec + 393336#64 ∧
        st.data.regs.r11.toBitVec = s.regs.r11.toBitVec + 936#64 ∧
        st.data.regs.rcx.toBitVec = s.regs.rcx.toBitVec - 1#64 ∧
        st.pc = (if s.regs.rcx.toBitVec - 1#64 = 0#64 then (exe).addrOf 64
          else (exe).addrOf 59))
      ⟨s, (exe).addrOf 59⟩ := by
  sym =>
  kstep 4
  tactic =>
  rename_i d f1 e f2 a f3
  have hd : d = s.regs.rdx.toBitVec + 393336#64 := by
    simp only [d, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact BitVec.add_comm _ _
  have he : e = s.regs.r11.toBitVec + 936#64 := by
    simp only [e, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact BitVec.add_comm _ _
  have ha : a = s.regs.rcx.toBitVec - 1#64 := by
    simp only [a, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  by_cases h0 : s.regs.rcx.toBitVec - 1#64 = 0#64
  · have hz : (!a == BitVec.zero 64) = false := by rw [ha, h0]; rfl
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact Eventually.done _
      ⟨fixed _ _ _ _ _ _ _ _ _ _, rfl, rfl, hd, he, ha, (ite_eq_left h0).symm⟩
  · have hz : (!a == BitVec.zero 64) = true := by rw [ha]; simpa using h0
    simp only [hz, ↓reduceIte]
    exact Eventually.done _
      ⟨fixed _ _ _ _ _ _ _ _ _ _, rfl, rfl, hd, he, ha, (ite_eq_right h0).symm⟩

/-- The address of the kind of the time of the block at index `i` of the concrete state at `p`. -/
private def stampAddr (p : BitVec 64) (i : Nat) : BitVec 64 :=
  p + BitVec.ofNat 64 (8 * (metaAt i + metaStampAt))

omit [WellFormedLayout (acRestartProg Δ k g)] in
private theorem stampAddr_succ (p : BitVec 64) (i : Nat) :
    stampAddr p i + 936#64 = stampAddr p (i + 1) := by
  unfold stampAddr
  rw [show (936#64 : BitVec 64) = BitVec.ofNat 64 (8 * 117) from rfl, add_qwords,
    show metaAt i + metaStampAt + 117 = metaAt (i + 1) + metaStampAt by
      rw [metaAt_eq, metaAt_eq]; omega]

/-- The loop takes `rdx` past the last of the `c` blocks and `r11` past the time of the last. -/
private theorem end_loop (s : MachineData) (p : BitVec 64) (c : Nat) (hc1 : 1 ≤ c)
    (hcx : s.regs.rcx.toBitVec.toNat = c) (hdx : s.regs.rdx.toBitVec = blockAddr p 0)
    (h11 : s.regs.r11.toBitVec = stampAddr p 0) :
    Eventually (step1 exe)
      (fun st => Fixed s st.data ∧ st.data.dmem = s.dmem ∧ st.data.regs.rax = s.regs.rax ∧
        st.data.regs.rdx.toBitVec = blockAddr p c ∧ st.data.regs.r11.toBitVec = stampAddr p c ∧
        st.pc = (exe).addrOf 64)
      ⟨s, (exe).addrOf 59⟩ := by
  refine tailrec_loop
    (onLoop := fun (j : Nat) st => st.pc = (exe).addrOf 59 ∧
      (Fixed s st.data ∧ st.data.dmem = s.dmem ∧ st.data.regs.rax = s.regs.rax) ∧
      st.data.regs.rcx.toBitVec.toNat = j ∧ 1 ≤ j ∧ j ≤ c ∧
      st.data.regs.rdx.toBitVec = blockAddr p (c - j) ∧
      st.data.regs.r11.toBitVec = stampAddr p (c - j))
    (onExit := fun _ st => Fixed s st.data ∧ st.data.dmem = s.dmem ∧
        st.data.regs.rax = s.regs.rax ∧
        st.data.regs.rdx.toBitVec = blockAddr p c ∧ st.data.regs.r11.toBitVec = stampAddr p c ∧
        st.pc = (exe).addrOf 64)
    (· < ·) Nat.lt_wfRel.wf c ?_ ?_ (fun _ h => h)
  · exact ⟨rfl, ⟨Fixed.refl s, rfl, rfl⟩, hcx, hc1, Nat.le_refl c, by rw [hdx, Nat.sub_self],
      by rw [h11, Nat.sub_self]⟩
  · rintro j ⟨st, pc⟩ ⟨hpc, ⟨hk, hd, ha⟩, hcx', hj1, hjc, hdx', h11'⟩
    dsimp only at hpc hk hd ha hcx' hdx' h11'
    subst hpc
    refine eventually_weaken _ _ _ _ ?_ (end_turn Δ k g st)
    rintro ⟨st2, pc2⟩ ⟨hk2, hd2, ha2, hdx2, h112, hcx2, hpc2⟩
    dsimp only at hk2 hd2 ha2 hdx2 h112 hcx2 hpc2
    rw [hdx', blockAddr_succ] at hdx2
    rw [h11', stampAddr_succ] at h112
    have hcx3 : st2.regs.rcx.toBitVec.toNat = j - 1 := by
      rw [hcx2, BitVec.toNat_sub, hcx']
      have := st.regs.rcx.toBitVec.isLt
      simp only [show (1#64).toNat = 1 from rfl]
      omega
    by_cases hz : j = 1
    · have h0 : st.regs.rcx.toBitVec - 1#64 = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [← hcx2, hcx3, hz]; rfl
      rw [ite_eq_left h0] at hpc2
      rw [show c - j + 1 = c by omega] at hdx2 h112
      exact .break ⟨hk.trans hk2, hd2.trans hd, ha2.trans ha, hdx2, h112, hpc2⟩
    · have h0 : ¬ st.regs.rcx.toBitVec - 1#64 = 0#64 := by
        intro h
        have := congrArg BitVec.toNat h
        rw [← hcx2, hcx3] at this
        simp at this; omega
      rw [ite_eq_right h0] at hpc2
      rw [show c - j + 1 = c - (j - 1) by omega] at hdx2 h112
      exact .loop (j - 1) ⟨hpc2, ⟨hk.trans hk2, hd2.trans hd, ha2.trans ha⟩, hcx3, by omega,
        by omega, hdx2, h112⟩ (by omega) (fun _ h => h)

/-! ## The time of one block -/

/-- What the parts that decide the time of a block leave as it was. -/
private def Walk (s st : MachineData) : Prop :=
  Fixed s st ∧ st.dmem = s.dmem ∧ st.regs.rax = s.regs.rax ∧ st.regs.rdx = s.regs.rdx ∧
  st.regs.r11 = s.regs.r11

private theorem Walk.refl (s : MachineData) : Walk s s := ⟨Fixed.refl s, rfl, rfl, rfl, rfl⟩

private theorem Walk.trans {a b c : MachineData} (h1 : Walk a b) (h2 : Walk b c) : Walk a c :=
  ⟨h1.1.trans h2.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.trans h1.2.2.2.2⟩

/-- The start of a turn: the pointers go to the block before, and its root is compared with the
genesis root. When it is another root, the walk starts at the block. -/
private theorem block_head (s : MachineData) (X : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (i : Nat) (hX : 8 * blockAt (i + 1) ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (hdi : s.regs.rdi.toBitVec = p) (hdx : s.regs.rdx.toBitVec = blockAddr p (i + 1))
    (h11 : s.regs.r11.toBitVec = stampAddr p (i + 1)) (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 exe)
      (fun st => Fixed s st.data ∧ st.data.dmem = s.dmem ∧ st.data.regs.rax = s.regs.rax ∧
        st.data.regs.rdx.toBitVec = blockAddr p i ∧ st.data.regs.r11.toBitVec = stampAddr p i ∧
        ((st.pc = (exe).addrOf 97 ∧ qwordAt X (blockAt i) = BitVec.ofNat 64 g) ∨
         (st.pc = (exe).addrOf 74 ∧ qwordAt X (blockAt i) ≠ BitVec.ofNat 64 g ∧
          st.data.regs.r9.toBitVec = qwordAt X 98 ∧
          st.data.regs.r10.toBitVec = qwordAt X (blockAt i) ∧
          st.data.regs.rcx = s.regs.rax ∧ st.data.regs.r8.toBitVec = blockAddr p (i + 1))))
      ⟨s, (exe).addrOf 64⟩ := by
  have hat := blockAt_eq i
  have hat' := blockAt_eq (i + 1)
  have hN : (Int64.ofNat g).toBitVec = BitVec.ofNat 64 g := Int64.toBitVec_ofNat'
  sym =>
  kstep 2
  tactic =>
  rename_i d f1 e f2
  have hd : d = blockAddr p i := by
    simp only [d, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [hdx, ← blockAddr_succ]
    exact BitVec.add_sub_cancel _ _
  have he : e = stampAddr p i := by
    simp only [e, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [h11, ← stampAddr_succ]
    exact BitVec.add_sub_cancel _ _
  clear_value d f1 e f2
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      Nat.shiftRight_zero, BitVec.ofNat_toNat,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
    rw [hd]
    exact qword_sep (blockAt i) hm (by omega) hXl
  case h_len => exact length_qword (blockAt i) (by omega)
  kstep 3
  tactic =>
  rename_i v f3
  have hv : (v == BitVec.zero 64) = decide (qwordAt X (blockAt i) = BitVec.ofNat 64 g) := by
    rw [← sub_beq_zero]
    simp only [v, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, hN, qwordAt]
  by_cases h : qwordAt X (blockAt i) = BitVec.ofNat 64 g
  · have hz : (v == BitVec.zero 64) = true := by rw [hv]; exact decide_eq_true h
    simp only [hz, ↓reduceIte]
    exact Eventually.done _ ⟨fixed _ _ _ _ _ _ _ _ _ _, rfl, rfl, hd, he, .inl ⟨rfl, h⟩⟩
  · have hz : (v == BitVec.zero 64) = false := by rw [hv]; exact decide_eq_false h
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    clear hv hz
    clear_value v f3
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
        BitVec.ofInt_ofNat, Nat.shiftRight_zero, BitVec.ofNat_toNat,
        show BitVec.ofInt 64 (Int64.toInt 784) = 784#64 from rfl, BitVec.add_zero]
      rw [hdi]
      exact qword_sep 98 hm (by omega) hXl
    case h_len => exact length_qword 98 (by omega)
    kstep 2
    tactic =>
    refine Eventually.done _ ⟨fixed _ _ _ _ _ _ _ _ _ _, rfl, rfl, hd, he, .inr ⟨rfl, h, rfl,
      rfl, rfl, ?_⟩⟩
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      Nat.shiftRight_zero, BitVec.ofNat_toNat,
      show BitVec.ofInt 64 (Int64.toInt 393336) = 393336#64 from rfl, BitVec.add_zero]
    rw [hd, blockAddr_succ]

/-- **The walk up the tree**, over the first `c` blocks: ancestry of the root in `r9` for the root
in `r10`. -/
private theorem anc_loop (s : MachineData) (X : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (c : Nat) (hc1 : 1 ≤ c) (hX : 8 * blockAt c ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (hcx : s.regs.rcx.toBitVec.toNat = c) (h8 : s.regs.r8.toBitVec = blockAddr p c)
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 exe)
      (fun st => Walk s st.data ∧
        ((st.pc = (exe).addrOf 92 ∧
            anc (treeTo X c) s.regs.r9.toBitVec.toNat s.regs.r10.toBitVec.toNat = true) ∨
         (st.pc = (exe).addrOf 86 ∧
            anc (treeTo X c) s.regs.r9.toBitVec.toNat s.regs.r10.toBitVec.toNat = false)))
      ⟨s, (exe).addrOf 74⟩ := by
  refine eventually_weaken _ _ _ _ ?_ (walk_exec (P := acRestartProg Δ k g) (i := 74)
    (again := ".LrestartAnc") (next := ".LrestartNext") (found := ".LrestartTree")
    (missed := ".LrestartOutside")
    (fun k hk => by
      match k, hk with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => rfl
      | n + 12, h => exact absurd h (by omega))
    (Labels.label!_of_label? (label?_eq_some_addrOf rfl))
    (Labels.label!_of_label? (label?_eq_some_addrOf rfl)) s X p R c hc1 hX hXl hcx h8 hm)
  have hfound : @Labels.label! (Kraken.Executable.labels exe) ".LrestartTree" =
      (exe).addrOf 92 := Labels.label!_of_label? (label?_eq_some_addrOf rfl)
  have hmissed : @Labels.label! (Kraken.Executable.labels exe) ".LrestartOutside" =
      (exe).addrOf 86 := Labels.label!_of_label? (label?_eq_some_addrOf rfl)
  rintro ⟨st, pc⟩ ⟨⟨_, _, _, _, rfl⟩, hcase⟩
  refine ⟨⟨fixed _ _ _ _ _ _ _ _ _ _, rfl, rfl, rfl, rfl⟩, ?_⟩
  rcases hcase with ⟨hpc, h⟩ | ⟨hpc, h⟩
  · exact .inl ⟨hpc.trans hfound, h⟩
  · exact .inr ⟨hpc.elim (fun e => e.trans hmissed) id, h⟩

/-- What writing the time of the block at index `i` does: the two quadwords `w` go to the metadata
of the block, and the run reaches the end of the turn. -/
private def Put (X : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop) (i : Nat)
    (w : BitVec 64 × BitVec 64) (s : MachineData) (st : MachineState) : Prop :=
  Fixed s st.data ∧ st.data.regs.rax = s.regs.rax ∧ st.data.regs.rdx = s.regs.rdx ∧
  st.data.regs.r11 = s.regs.r11 ∧ st.pc = (exe).addrOf 101 ∧
  (st.data.dmem =⋆ Eq ((setQword (setQword X (metaAt i + metaStampAt) w.1)
    (metaAt i + metaStampAt + 1) w.2).At p) ⋆ R)

/-- The time +∞, for a block outside the tree. -/
private theorem put_outside (s : MachineData) (X : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (i : Nat) (hX : 8 * (metaAt i + metaStampAt + 2) ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (h11 : s.regs.r11.toBitVec = stampAddr p i) (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 exe) (Put Δ k g X p R i (2#64, 0#64) s) ⟨s, (exe).addrOf 86⟩ := by
  have hH : Holds s.dmem X p R (metaAt i + metaStampAt + 2) := ⟨hm, hX, hXl⟩
  have hadd : stampAddr p i + 8#64 = p + BitVec.ofNat 64 (8 * (metaAt i + metaStampAt + 1)) :=
    add_qwords p (metaAt i + metaStampAt) 1
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
      BitVec.ofInt_ofNat, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
    rw [h11]
    exact hH.qword (metaAt i + metaStampAt) (by omega)
  case h_len => exact hH.len (metaAt i + metaStampAt) (by omega)
  tactic =>
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp (config := { zetaDelta := true }) only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat,
      BitVec.ofInt_toInt, BitVec.ofInt_ofNat, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.xor_self,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl, BitVec.add_zero]
    rw [h11, hadd]
    rw [show stampAddr p i = p + BitVec.ofNat 64 (8 * (metaAt i + metaStampAt)) from rfl]
    exact (hH.store (metaAt i + metaStampAt) 2#64 (by omega)).qword (metaAt i + metaStampAt + 1)
      (by omega)
  case h_len =>
    exact (hH.store (metaAt i + metaStampAt) 2#64 (by omega)).len (metaAt i + metaStampAt + 1)
      (by omega)
  kstep 1
  tactic =>
  refine Eventually.done _ ⟨fixed _ _ _ _ _ _ _ _ _ _, rfl, rfl, rfl, rfl, ?_⟩
  simp (config := { zetaDelta := true }) only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat,
    BitVec.ofInt_toInt, BitVec.ofInt_ofNat, Nat.shiftRight_zero, BitVec.ofNat_toNat,
    BitVec.xor_self,
    show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl, BitVec.add_zero]
  rw [h11, hadd]
  exact ((hH.store (metaAt i + metaStampAt) 2#64 (by omega)).store (metaAt i + metaStampAt + 1)
    0#64 (by omega)).1

/-- The time in `rsi`, for a block of the tree. -/
private theorem put_tree (s : MachineData) (X : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (i : Nat) (hX : 8 * (metaAt i + metaStampAt + 2) ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (h11 : s.regs.r11.toBitVec = stampAddr p i) (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 exe) (Put Δ k g X p R i (1#64, s.regs.rsi.toBitVec) s)
      ⟨s, (exe).addrOf 92⟩ := by
  have hH : Holds s.dmem X p R (metaAt i + metaStampAt + 2) := ⟨hm, hX, hXl⟩
  have hadd : stampAddr p i + 8#64 = p + BitVec.ofNat 64 (8 * (metaAt i + metaStampAt + 1)) :=
    add_qwords p (metaAt i + metaStampAt) 1
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
      BitVec.ofInt_ofNat, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
    rw [h11]
    exact hH.qword (metaAt i + metaStampAt) (by omega)
  case h_len => exact hH.len (metaAt i + metaStampAt) (by omega)
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp (config := { zetaDelta := true }) only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat,
      BitVec.ofInt_toInt, BitVec.ofInt_ofNat, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.xor_self,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl, BitVec.add_zero]
    rw [h11, hadd]
    rw [show stampAddr p i = p + BitVec.ofNat 64 (8 * (metaAt i + metaStampAt)) from rfl]
    exact (hH.store (metaAt i + metaStampAt) 1#64 (by omega)).qword (metaAt i + metaStampAt + 1)
      (by omega)
  case h_len =>
    exact (hH.store (metaAt i + metaStampAt) 1#64 (by omega)).len (metaAt i + metaStampAt + 1)
      (by omega)
  kstep 1
  tactic =>
  refine Eventually.done _ ⟨fixed _ _ _ _ _ _ _ _ _ _, rfl, rfl, rfl, rfl, ?_⟩
  simp (config := { zetaDelta := true }) only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat,
    BitVec.ofInt_toInt, BitVec.ofInt_ofNat, Nat.shiftRight_zero, BitVec.ofNat_toNat,
    BitVec.xor_self,
    show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl, BitVec.add_zero]
  rw [h11, hadd]
  exact ((hH.store (metaAt i + metaStampAt) 1#64 (by omega)).store (metaAt i + metaStampAt + 1)
    s.regs.rsi.toBitVec (by omega)).1

/-- The time −∞, for genesis. -/
private theorem put_genesis (s : MachineData) (X : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (i : Nat) (hX : 8 * (metaAt i + metaStampAt + 2) ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (h11 : s.regs.r11.toBitVec = stampAddr p i) (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 exe) (Put Δ k g X p R i (0#64, 0#64) s) ⟨s, (exe).addrOf 97⟩ := by
  have hH : Holds s.dmem X p R (metaAt i + metaStampAt + 2) := ⟨hm, hX, hXl⟩
  have hadd : stampAddr p i + 8#64 = p + BitVec.ofNat 64 (8 * (metaAt i + metaStampAt + 1)) :=
    add_qwords p (metaAt i + metaStampAt) 1
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
      BitVec.ofInt_ofNat, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
    rw [h11]
    exact hH.qword (metaAt i + metaStampAt) (by omega)
  case h_len => exact hH.len (metaAt i + metaStampAt) (by omega)
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp (config := { zetaDelta := true }) only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat,
      BitVec.ofInt_toInt, BitVec.ofInt_ofNat, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.xor_self,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl, BitVec.add_zero]
    rw [h11, hadd]
    rw [show stampAddr p i = p + BitVec.ofNat 64 (8 * (metaAt i + metaStampAt)) from rfl]
    exact (hH.store (metaAt i + metaStampAt) 0#64 (by omega)).qword (metaAt i + metaStampAt + 1)
      (by omega)
  case h_len =>
    exact (hH.store (metaAt i + metaStampAt) 0#64 (by omega)).len (metaAt i + metaStampAt + 1)
      (by omega)
  kstep 0
  tactic =>
  refine Eventually.done _ ⟨fixed _ _ _ _ _ _ _ _ _ _, rfl, rfl, rfl, rfl, ?_⟩
  simp (config := { zetaDelta := true }) only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat,
    BitVec.ofInt_toInt, BitVec.ofInt_ofNat, Nat.shiftRight_zero, BitVec.ofNat_toNat,
    BitVec.xor_self,
    show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl, BitVec.add_zero]
  rw [h11, hadd]
  exact ((hH.store (metaAt i + metaStampAt) 0#64 (by omega)).store (metaAt i + metaStampAt + 1)
    0#64 (by omega)).1

/-- The end of a turn: one block fewer is left. -/
private theorem block_next (s : MachineData) :
    Eventually (step1 exe)
      (fun st => Fixed s st.data ∧ st.data.dmem = s.dmem ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.r11 = s.regs.r11 ∧
        st.data.regs.rax.toBitVec = s.regs.rax.toBitVec - 1#64 ∧
        st.pc = (if s.regs.rax.toBitVec - 1#64 = 0#64 then (exe).addrOf 104
          else (exe).addrOf 64))
      ⟨s, (exe).addrOf 101⟩ := by
  sym =>
  kstep 2
  tactic =>
  rename_i a f
  have ha : a = s.regs.rax.toBitVec - 1#64 := by
    simp only [a, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  by_cases h0 : s.regs.rax.toBitVec - 1#64 = 0#64
  · have hz : (!a == BitVec.zero 64) = false := by rw [ha, h0]; rfl
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact Eventually.done _
      ⟨fixed _ _ _ _ _ _ _ _ _ _, rfl, rfl, rfl, ha, (ite_eq_left h0).symm⟩
  · have hz : (!a == BitVec.zero 64) = true := by rw [ha]; simpa using h0
    simp only [hz, ↓reduceIte]
    exact Eventually.done _
      ⟨fixed _ _ _ _ _ _ _ _ _ _, rfl, rfl, rfl, ha, (ite_eq_right h0).symm⟩

/-- One turn of the loop over the blocks: the time of the block at index `i` is written. -/
private theorem block_turn (s : MachineData) (X : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (i : Nat) (hi : i < blockCapacity) (hX : X.length = stateBytes)
    (hdi : s.regs.rdi.toBitVec = p) (hax : s.regs.rax.toBitVec.toNat = i + 1)
    (hdx : s.regs.rdx.toBitVec = blockAddr p (i + 1))
    (h11 : s.regs.r11.toBitVec = stampAddr p (i + 1)) (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 exe)
      (fun st => Fixed s st.data ∧ st.data.regs.rax.toBitVec.toNat = i ∧
        st.data.regs.rdx.toBitVec = blockAddr p i ∧ st.data.regs.r11.toBitVec = stampAddr p i ∧
        (st.data.dmem =⋆
          Eq ((stampBlock (BitVec.ofNat 64 g) s.regs.rsi.toBitVec X i).At p) ⋆ R) ∧
        st.pc = (if i = 0 then (exe).addrOf 104 else (exe).addrOf 64))
      ⟨s, (exe).addrOf 64⟩ := by
  have hb : stateBytes = 6310912 := rfl
  have hcap : blockCapacity = 16 := rfl
  have hat := blockAt_eq (i + 1)
  have hmt := metaAt_eq i
  have hms : metaStampAt = 115 := rfl
  -- from the end of the stores on
  have finish : ∀ (w : BitVec 64 × BitVec 64) (s1 : MachineData), Fixed s s1 →
      s1.regs.rax = s.regs.rax → s1.regs.rdx.toBitVec = blockAddr p i →
      s1.regs.r11.toBitVec = stampAddr p i →
      stampOf (BitVec.ofNat 64 g) s.regs.rsi.toBitVec X i = w →
      ∀ st : MachineState, Put Δ k g X p R i w s1 st →
      Eventually (step1 exe)
        (fun st => Fixed s st.data ∧ st.data.regs.rax.toBitVec.toNat = i ∧
          st.data.regs.rdx.toBitVec = blockAddr p i ∧ st.data.regs.r11.toBitVec = stampAddr p i ∧
          (st.data.dmem =⋆
            Eq ((stampBlock (BitVec.ofNat 64 g) s.regs.rsi.toBitVec X i).At p) ⋆ R) ∧
          st.pc = (if i = 0 then (exe).addrOf 104 else (exe).addrOf 64)) st := by
    rintro w s1 k1 ha1 hd1 h1 hw ⟨s2, pc2⟩ ⟨k2, ha2, hd2, h2, hpc2, hm2⟩
    dsimp only at k2 ha2 hd2 h2 hpc2 hm2
    subst hpc2
    refine eventually_weaken _ _ _ _ ?_ (block_next Δ k g s2)
    rintro ⟨s3, pc3⟩ ⟨k3, hm3, hd3, h3, ha3, hpc3⟩
    dsimp only at k3 hm3 hd3 h3 ha3 hpc3
    rw [ha2, ha1] at ha3 hpc3
    have hn : (s.regs.rax.toBitVec - 1#64).toNat = i := by
      rw [BitVec.toNat_sub, hax]
      simp only [show (1#64).toNat = 1 from rfl]
      omega
    refine ⟨(k1.trans k2).trans k3, by rw [ha3]; exact hn, by rw [hd3, hd2]; exact hd1,
      by rw [h3, h2]; exact h1, ?_, ?_⟩
    · dsimp only
      rw [hm3]
      unfold stampBlock
      rw [hw]; exact hm2
    · show pc3 = _
      rw [hpc3]
      by_cases h0 : i = 0
      · rw [ite_eq_left h0, ite_eq_left (BitVec.eq_of_toNat_eq (by rw [hn, h0]; rfl))]
      · rw [ite_eq_right h0, ite_eq_right (fun e => h0 (by rw [← hn, e]; rfl))]
  refine eventually_trans _ _ _ _
    (block_head Δ k g s X p R i (by omega) (by omega) hdi hdx h11 hm) ?_
  rintro ⟨s1, pc1⟩ ⟨k1, hm1, ha1, hd1, h1, (⟨hpc, e⟩ | ⟨hpc, e, h9, h10, hcx, h8⟩)⟩
  · dsimp only at k1 hm1 ha1 hd1 h1 hpc
    subst hpc
    exact eventually_trans _ _ _ _
      (put_genesis Δ k g s1 X p R i (by omega) (by omega) h1 (by rw [hm1]; exact hm))
      (finish _ s1 k1 ha1 hd1 h1 (by unfold stampOf; rw [ite_eq_left e]))
  · dsimp only at k1 hm1 ha1 hd1 h1 hpc h9 h10 hcx h8
    subst hpc
    refine eventually_trans _ _ _ _
      (anc_loop Δ k g s1 X p R (i + 1) (by omega) (by omega) (by omega) (by rw [hcx]; exact hax) h8
        (by rw [hm1]; exact hm)) ?_
    rintro ⟨s2, pc2⟩ ⟨⟨k2, hm2, ha2, hd2, h2⟩, hcase⟩
    rw [h9, h10] at hcase
    have hm2' : s2.dmem =⋆ Eq (X.At p) ⋆ R := by
      dsimp only at hm2
      rw [hm2, hm1]; exact hm
    dsimp only at k2 ha2 hd2 h2
    rcases hcase with ⟨hpc, ht⟩ | ⟨hpc, hf⟩
    · dsimp only at hpc
      subst hpc
      have hsi : s2.regs.rsi.toBitVec = s.regs.rsi.toBitVec := by
        rw [k2.2.2.2.2, k1.2.2.2.2]
      refine eventually_trans _ _ _ _
        (put_tree Δ k g s2 X p R i (by omega) (by omega) (by rw [h2]; exact h1) hm2')
        (finish _ s2 (k1.trans k2) (ha2.trans ha1) (by rw [hd2]; exact hd1) (by rw [h2]; exact h1)
          ?_)
      unfold stampOf
      rw [ite_eq_right e, ite_eq_left ht, hsi]
    · dsimp only at hpc
      subst hpc
      refine eventually_trans _ _ _ _
        (put_outside Δ k g s2 X p R i (by omega) (by omega) (by rw [h2]; exact h1) hm2')
        (finish _ s2 (k1.trans k2) (ha2.trans ha1) (by rw [hd2]; exact hd1) (by rw [h2]; exact h1)
          ?_)
      unfold stampOf
      rw [ite_eq_right e, ite_eq_right (by rw [hf]; exact Bool.false_ne_true)]

/-- The loop over the blocks, with at least one block: the times of the first `c` blocks are
written. -/
private theorem block_loop (s : MachineData) (X : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (c : Nat) (hc1 : 1 ≤ c) (hc : c ≤ blockCapacity) (hX : X.length = stateBytes)
    (hdi : s.regs.rdi.toBitVec = p) (hax : s.regs.rax.toBitVec.toNat = c)
    (hdx : s.regs.rdx.toBitVec = blockAddr p c) (h11 : s.regs.r11.toBitVec = stampAddr p c)
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 exe)
      (fun st => Fixed s st.data ∧ st.pc = (exe).addrOf 104 ∧
        (st.data.dmem =⋆
          Eq ((stampBlocks (BitVec.ofNat 64 g) s.regs.rsi.toBitVec X c).At p) ⋆ R))
      ⟨s, (exe).addrOf 64⟩ := by
  refine tailrec_loop
    (onLoop := fun (j : Nat) st => st.pc = (exe).addrOf 64 ∧ Fixed s st.data ∧
      st.data.regs.rax.toBitVec.toNat = j ∧ 1 ≤ j ∧ j ≤ c ∧
      st.data.regs.rdx.toBitVec = blockAddr p j ∧ st.data.regs.r11.toBitVec = stampAddr p j ∧
      ∃ Y : List UInt8, Y.length = stateBytes ∧ (st.data.dmem =⋆ Eq (Y.At p) ⋆ R) ∧
        stampBlocks (BitVec.ofNat 64 g) s.regs.rsi.toBitVec Y j =
          stampBlocks (BitVec.ofNat 64 g) s.regs.rsi.toBitVec X c)
    (onExit := fun _ st => Fixed s st.data ∧ st.pc = (exe).addrOf 104 ∧
        (st.data.dmem =⋆
          Eq ((stampBlocks (BitVec.ofNat 64 g) s.regs.rsi.toBitVec X c).At p) ⋆ R))
    (· < ·) Nat.lt_wfRel.wf c ?_ ?_ (fun _ h => h)
  · exact ⟨rfl, Fixed.refl s, hax, hc1, Nat.le_refl c, hdx, h11, X, hX, hm, rfl⟩
  · rintro j ⟨st, pc⟩ ⟨hpc, hk, ha, hj1, hjc, hd, h1, Y, hY, hmY, hS⟩
    dsimp only at hpc hk ha hd h1 hmY
    subst hpc
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hsi : st.regs.rsi.toBitVec = s.regs.rsi.toBitVec := by rw [hk.2.2.2.2]
    refine eventually_weaken _ _ _ _ ?_
      (block_turn Δ k g st Y p R i (by omega) hY (by rw [hk.2.2.2.1]; exact hdi) ha hd h1 hmY)
    rintro ⟨s2, pc2⟩ ⟨k2, ha2, hd2, h2, hm2, hpc2⟩
    dsimp only at k2 ha2 hd2 h2 hm2 hpc2
    rw [hsi] at hm2
    by_cases h0 : i = 0
    · rw [ite_eq_left h0] at hpc2
      subst h0
      refine .break ⟨hk.trans k2, hpc2, ?_⟩
      rw [← hS]; exact hm2
    · rw [ite_eq_right h0] at hpc2
      exact .loop i ⟨hpc2, hk.trans k2, ha2, by omega, by omega, hd2, h2, _,
        by rw [length_stampBlock _ _ hY (by omega)]; exact hY, hm2, hS⟩ (by omega) (fun _ h => h)

/-! ## The whole procedure -/

/-- The label of the entry. -/
private theorem entry_label (s : MachineData) {post : MachineState → Prop}
    (h : Eventually (step1 exe) post ⟨s, (exe).addrOf 1⟩) :
    Eventually (step1 exe) post ⟨s, (exe).addrOf 0⟩ := by
  refine step_at (d := .label "acRestart") rfl ?_
  simp only [Directive.interp, Effects.All]
  exact h

/-- The checks on the time and the slot, in the procedure of the restart. -/
private theorem checks (hΔ : Δ < 2 ^ 64) (hk : k ≤ lockWindowLimit) (s : MachineData)
    (B : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop) (hB : B.length = stateBytes)
    (hdi : s.regs.rdi.toBitVec = p) (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 exe)
      (fun st => SlotKept s st.data ∧
        ((st.pc = (exe).addrOf 28 ∧ st.data.regs.rdx = s.regs.rdx ∧ st.data.regs.r8 = s.regs.rdx ∧
            SlotPasses Δ k (qwordAt B acAt).toNat s.regs.rsi.toBitVec.toNat
              s.regs.rdx.toBitVec.toNat) ∨
         (st.pc = (exe).addrOf 107 ∧ ¬ SlotPasses Δ k (qwordAt B acAt).toNat
              s.regs.rsi.toBitVec.toNat s.regs.rdx.toBitVec.toNat)))
      ⟨s, (exe).addrOf 1⟩ := by
  have hb : stateBytes = 6310912 := rfl
  have ha : acAt = 788679 := rfl
  have hrej : @Labels.label! (Kraken.Executable.labels exe) ".LrestartReject" =
      (exe).addrOf 107 := Labels.label!_of_label? (label?_eq_some_addrOf rfl)
  have h := slotCheck_exec_at Δ k ".LrestartReject" [.label "acRestart"]
    ((acRestartProg Δ k g).drop 28) (layout := ‹WellFormedLayout (acRestartProg Δ k g)›)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) hΔ hk s B p R (by omega) (by omega) hdi hm
  rw [← hrej]
  exact h

/-- **The execution of the procedure of the restart**, in terms of the quadwords of the concrete
state `B` at `p`: entered with the time `t` in `rsi` and the slot `s` in `rdx`, it returns 1 and
leaves `restartedState` when `t` and `s` pass the checks (`SlotPasses`), and it returns 0 and leaves
the memory as it was when they do not. -/
public theorem acRestart_exec (hΔ : Δ < 2 ^ 64) (hk : k ≤ lockWindowLimit) (t : MachineData)
    (ra : Int64) (B : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop) (hB : B.length = stateBytes)
    (hc : blockCount B ≤ blockCapacity) (hdi : t.regs.rdi.toBitVec = p)
    (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Eq (B.At p) ⋆ R)) :
    Eventually (step1 exe)
      (fun st => st.pc = ra ∧ st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8 ∧
        st.data.df = t.df ∧ SavedRegs t st.data ∧
        ((st.data.regs.rax.toBitVec = 1#64 ∧
            SlotPasses Δ k (qwordAt B acAt).toNat t.regs.rsi.toBitVec.toNat
              t.regs.rdx.toBitVec.toNat ∧
            (st.data.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
              (Eq ((restartedState (BitVec.ofNat 64 g) t.regs.rsi.toBitVec t.regs.rdx.toBitVec
                B).At p) ⋆ R))) ∨
         (st.data.regs.rax.toBitVec = 0#64 ∧
            ¬ SlotPasses Δ k (qwordAt B acAt).toNat t.regs.rsi.toBitVec.toNat
              t.regs.rdx.toBitVec.toNat ∧
            st.data.dmem = t.dmem)))
      ⟨t, (exe).addrOf 0⟩ := by
  have hb : stateBytes = 6310912 := rfl
  have hcap : blockCapacity = 16 := rfl
  have hm : t.dmem =⋆ Eq (B.At p) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R) := swap hmem
  refine entry_label Δ k g t (eventually_trans _ _ _ _ (checks Δ k g hΔ hk t B p _ hB hdi hm) ?_)
  rintro ⟨s1, pc1⟩ ⟨⟨k1, k2, k3, k4, k5, k6, -⟩, (⟨hpc, hd1, h81, hpass⟩ | ⟨hpc, hno⟩)⟩
  · dsimp only at k1 k2 k3 k4 k5 k6 hpc hd1 h81
    subst hpc
    have f1 : Fixed t s1 := ⟨k1, k2, k3, k5, k6⟩
    -- from the return on
    have finish : ∀ s2 : MachineData, Fixed t s2 →
        (s2.dmem =⋆ Eq ((restartedState (BitVec.ofNat 64 g) t.regs.rsi.toBitVec
          t.regs.rdx.toBitVec B).At p) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R)) →
        Eventually (step1 exe)
          (fun st => st.pc = ra ∧ st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8 ∧
            st.data.df = t.df ∧ SavedRegs t st.data ∧
            ((st.data.regs.rax.toBitVec = 1#64 ∧
                SlotPasses Δ k (qwordAt B acAt).toNat t.regs.rsi.toBitVec.toNat
                  t.regs.rdx.toBitVec.toNat ∧
                (st.data.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
                  (Eq ((restartedState (BitVec.ofNat 64 g) t.regs.rsi.toBitVec
                    t.regs.rdx.toBitVec B).At p) ⋆ R))) ∨
             (st.data.regs.rax.toBitVec = 0#64 ∧
                ¬ SlotPasses Δ k (qwordAt B acAt).toNat t.regs.rsi.toBitVec.toNat
                  t.regs.rdx.toBitVec.toNat ∧
                st.data.dmem = t.dmem)))
          ⟨s2, (exe).addrOf 104⟩ := by
      intro s2 f2 hm2
      refine eventually_weaken _ _ _ _ ?_
        (ret_done Δ k g s2 ra _ (by rw [f2.1]; exact swap hm2))
      rintro ⟨s3, pc3⟩ ⟨h1, h2, h3, h4, h5, h6⟩
      dsimp only at h1 h2 h3 h4 h5 h6
      have f3 : SavedRegs t s3 := by
        obtain ⟨a2, a3, a4, a5, a6, a7⟩ := f2.2.1
        obtain ⟨b2, b3, b4, b5, b6, b7⟩ := h4
        exact ⟨b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7⟩
      exact ⟨h1, by rw [h2, f2.1], h3.trans f2.2.2.1, f3,
        .inl ⟨h6, hpass, by rw [h5]; exact swap hm2⟩⟩
    refine eventually_trans _ _ _ _ (ac_part Δ k g s1 B p _ hB (by rw [k5]; exact hdi)
      (by rw [k4]; exact hm)) ?_
    rintro ⟨s2, pc2⟩ ⟨f2, hpc, hm2⟩
    dsimp only at f2 hpc hm2
    subst hpc
    rw [k6, h81] at hm2
    have f12 := f1.trans f2
    have hl := length_restartAc t.regs.rsi.toBitVec t.regs.rdx.toBitVec hB
    have h97 : qwordAt (restartAc t.regs.rsi.toBitVec t.regs.rdx.toBitVec B) 97 = qwordAt B 97 :=
      qwordAt_restartAc_of_lt _ _ hB (by decide)
    refine eventually_trans _ _ _ _ (end_head Δ k g s2 _ p _ (by rw [hl]; omega)
      (by rw [hl]; omega) (by rw [f12.2.2.2.1]; exact hdi) hm2) ?_
    rintro ⟨s3, pc3⟩ ⟨f3, hd3, hax3, (⟨h0, hpc⟩ | ⟨h0, hpc, hcx3, hdx3, h113⟩)⟩
    · dsimp only at f3 hd3 hpc
      subst hpc
      have hz : blockCount B = 0 := by
        show (qwordAt B 97).toNat = 0
        rw [← h97, h0]; rfl
      refine finish s3 (f12.trans f3) ?_
      unfold restartedState
      rw [hz, hd3]; exact hm2
    · dsimp only at f3 hd3 hax3 hpc hcx3 hdx3 h113
      subst hpc
      rw [h97] at h0 hax3 hcx3
      have hc1 : 1 ≤ blockCount B := by
        rcases Nat.eq_zero_or_pos (qwordAt B 97).toNat with h | h
        · exact absurd (BitVec.eq_of_toNat_eq (by rw [h]; rfl)) h0
        · exact h
      refine eventually_trans _ _ _ _ (end_loop Δ k g s3 p (blockCount B) hc1 (by rw [hcx3]; rfl)
        hdx3 h113) ?_
      rintro ⟨s4, pc4⟩ ⟨f4, hd4, hax4, hdx4, h114, hpc⟩
      dsimp only at f4 hd4 hax4 hdx4 h114 hpc
      subst hpc
      have f14 := (f12.trans f3).trans f4
      refine eventually_trans _ _ _ _ (block_loop Δ k g s4 _ p _ (blockCount B) hc1 hc hl
        (by rw [f14.2.2.2.1]; exact hdi) (by rw [hax4, hax3]; rfl) hdx4 h114
        (by rw [hd4, hd3]; exact hm2)) ?_
      rintro ⟨s5, pc5⟩ ⟨f5, hpc, hm5⟩
      dsimp only at f5 hpc hm5
      subst hpc
      rw [f14.2.2.2.2] at hm5
      exact finish s5 (f14.trans f5) hm5
  · dsimp only at k1 k2 k3 k4 hpc
    subst hpc
    refine eventually_weaken _ _ _ _ ?_
      (ret_reject Δ k g s1 ra _ (by rw [k1, k4]; exact hmem))
    rintro ⟨s3, pc3⟩ ⟨h1, h2, h3, h4, h5, h6⟩
    dsimp only at h1 h2 h3 h4 h5 h6
    have f3 : SavedRegs t s3 := by
      obtain ⟨a2, a3, a4, a5, a6, a7⟩ := k2
      obtain ⟨b2, b3, b4, b5, b6, b7⟩ := h4
      exact ⟨b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7⟩
    exact ⟨h1, by rw [h2, k1], h3.trans k3, f3, .inr ⟨h6, hno, h5.trans k4⟩⟩

end
end GoldilocksAsm
