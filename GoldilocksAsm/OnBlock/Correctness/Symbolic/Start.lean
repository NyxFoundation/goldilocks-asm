module

public import GoldilocksAsm.OnBlock.Correctness.Symbolic.Checks
import Kraken.Tactics
import Kraken.X64.Sep

/-! # The execution of the start of the new block

This file runs the first part of the block procedure that writes, in the program `onBlockProg n δt`
(`OnBlock/Program.lean`), in kraken's x86-64 semantics (`step1`). Nothing in it defines how an
instruction executes.

`onBlock_starts` runs the program from the label `.LblockRoom`, with the pointer to the block that
has the root `parent` in `r8`, and says that the execution reaches the label `.LblockCopied` with
the concrete state holding the item of the new block after its blocks (`startState`,
`OnBlock/Correctness/Model/Start.lean`): the `root` and the `parent` of the argument, and a copy of
the chain state of that block. The pointer to the new item is in `rdx`. It leaves the stack pointer,
the callee-saved registers and the two pointers as they were (`Saved`), and of the memory it changes
the concrete state only.

The proofs follow the program: the instructions before the loop that finds the item (`slot_head`),
that loop (`slot_next`, `slot_loop`), the three quadwords before the chain state (`slot_put`), and
the loop that copies the chain state (`copy_turn`, `copy_loop`). Memory is read through `qword_sep`
and written through `Holds.store` (`Common/Machine/Qwords.lean`). -/

namespace GoldilocksAsm

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

-- `kstep` unfolds kraken's interpreter by definitional reduction, which nests deeply.
set_option maxRecDepth 100000
-- The same list of rewriting rules is used for every memory access, whichever of them apply.
set_option linter.unusedSimpArgs false

/-- What the part of the procedure that writes leaves as it was, from the state `s` to the state
`st`: the stack pointer, the callee-saved registers, `df`, and the two pointers in `rdi` and
`rsi`. -/
@[expose] public def Saved (s st : MachineData) : Prop :=
  st.regs.rsp = s.regs.rsp ∧ SavedRegs s st ∧ st.df = s.df ∧
  st.regs.rdi = s.regs.rdi ∧ st.regs.rsi = s.regs.rsi

public theorem Saved.refl (s : MachineData) : Saved s s :=
  ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

public theorem Saved.trans {a b c : MachineData} (h1 : Saved a b) (h2 : Saved b c) : Saved a c := by
  obtain ⟨a1, ⟨a2, a3, a4, a5, a6, a7⟩, a8, a9, a10⟩ := h1
  obtain ⟨b1, ⟨b2, b3, b4, b5, b6, b7⟩, b8, b9, b10⟩ := h2
  exact ⟨b1.trans a1, ⟨b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5,
    b6.trans a6, b7.trans a7⟩,
    b8.trans a8, b9.trans a9, b10.trans a10⟩

/-- What the parts of the procedure that do not write leave as it was: what `Saved` says, `rdx`
and the memory. -/
@[expose] public def Unwritten (s st : MachineData) : Prop :=
  Saved s st ∧ st.regs.rdx = s.regs.rdx ∧ st.dmem = s.dmem

public theorem Unwritten.refl (s : MachineData) : Unwritten s s := ⟨Saved.refl s, rfl, rfl⟩

public theorem Unwritten.trans {a b c : MachineData} (h1 : Unwritten a b) (h2 : Unwritten b c) :
    Unwritten a c :=
  ⟨h1.1.trans h2.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

public theorem Preserved.saved {s st : MachineData} (h : Preserved s st) : Saved s st :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- What the loop that finds the item of the new block leaves as it was: what `Preserved` says, and
`r8`, `r9` and `r10`. -/
private def Kept (s st : MachineData) : Prop :=
  Preserved s st ∧ st.regs.r8 = s.regs.r8 ∧ st.regs.r9 = s.regs.r9 ∧ st.regs.r10 = s.regs.r10

private theorem Kept.refl (s : MachineData) : Kept s s := ⟨Preserved.refl s, rfl, rfl, rfl⟩

private theorem Kept.trans {a b c : MachineData} (h1 : Kept a b) (h2 : Kept b c) : Kept a c :=
  ⟨h1.1.trans h2.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

section
variable (n : Nat) {δt : Nat} [WellFormedLayout (onBlockProg n δt)]

/-- Before the loop that finds the item of the new block: the `root` and the `parent` of the
argument go to `r9` and `r10`, the number of blocks to `rcx`, and the pointer to the first block to
`rdx`. -/
private theorem slot_head (s : MachineData) (A B : List UInt8) (p q : BitVec 64)
    (RA RB : Mem 64 → Prop) (hA : 8 * 54 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hB : 8 * 98 ≤ B.length) (hBl : B.length ≤ 2 ^ 64)
    (hdi : s.regs.rdi.toBitVec = p) (hsi : s.regs.rsi.toBitVec = q)
    (hmA : s.dmem =⋆ Eq (A.At q) ⋆ RA) (hmB : s.dmem =⋆ Eq (B.At p) ⋆ RB) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.r9.toBitVec = qwordAt A 0 ∧ st.data.regs.r10.toBitVec = qwordAt A 2 ∧
        st.data.regs.rcx.toBitVec = qwordAt B 97 ∧ st.data.regs.rdx.toBitVec = p + 816#64 ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 180)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 175⟩ := by
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
    rw [hsi]
    have h := qword_sep 0 hmA (by omega) hAl
    rw [show q + BitVec.ofNat 64 (8 * 0) = q from BitVec.add_zero q] at h
    exact h
  case h_len => exact length_qword 0 (by omega)
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl, BitVec.add_zero]
    rw [hsi]
    exact qword_sep 2 hmA (by omega) hAl
  case h_len => exact length_qword 2 (by omega)
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      show BitVec.ofInt 64 (Int64.toInt 776) = 776#64 from rfl, BitVec.add_zero]
    rw [hdi]
    exact qword_sep 97 hmB (by omega) hBl
  case h_len => exact length_qword 97 (by omega)
  kstep 1
  tactic =>
  have hdx : BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 s.regs.rdi.toNat).toInt +
      BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 816)) = p + 816#64 := by
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      show BitVec.ofInt 64 (Int64.toInt 816) = 816#64 from rfl, BitVec.add_zero]
    rw [hdi]
  exact Eventually.done _ ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl,
    rfl, hdx, rfl⟩

/-- One turn of the loop that finds the item of the new block: the next block, one fewer left. -/
private theorem slot_next (s : MachineData) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Kept s st.data ∧
        st.data.regs.rdx.toBitVec = s.regs.rdx.toBitVec + 393336#64 ∧
        st.data.regs.rcx.toBitVec = s.regs.rcx.toBitVec - 1#64 ∧
        st.pc = (if s.regs.rcx.toBitVec - 1#64 = 0#64
          then (onBlockProg n δt).toExecutable.addrOf 184
          else (onBlockProg n δt).toExecutable.addrOf 180))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 180⟩ := by
  have kept : ∀ (c d : UInt64) (st : StatusFlags),
      Kept s { s with regs := { s.regs with rcx := c, rdx := d }, status := st } :=
    fun _ _ _ => ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  sym =>
  kstep 3
  tactic =>
  rename_i k' st1 a' st2
  have hk : k' = s.regs.rdx.toBitVec + 393336#64 := by
    simp only [k', Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact BitVec.add_comm _ _
  have ha : a' = s.regs.rcx.toBitVec - 1#64 := by
    simp only [a', Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  by_cases h0 : s.regs.rcx.toBitVec - 1#64 = 0#64
  · have hz : (!a' == BitVec.zero 64) = false := by rw [ha, h0]; rfl
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact Eventually.done _ ⟨kept _ _ _, hk, ha, (ite_eq_left h0).symm⟩
  · have hz : (!a' == BitVec.zero 64) = true := by rw [ha]; simpa using h0
    simp only [hz, ↓reduceIte]
    exact Eventually.done _ ⟨kept _ _ _, hk, ha, (ite_eq_right h0).symm⟩

/-- The loop that finds the item of the new block: `rdx` goes over the `c` blocks of the concrete
state, of which there is at least one, to the quadwords after them. -/
private theorem slot_loop (s : MachineData) (p : BitVec 64) (c : Nat) (hc1 : 1 ≤ c)
    (hcx : s.regs.rcx.toBitVec.toNat = c) (hdx : s.regs.rdx.toBitVec = p + 816#64) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Kept s st.data ∧
        st.data.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * blockAt c) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 184)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 180⟩ := by
  refine tailrec_loop
    (onLoop := fun (k : Nat) st => st.pc = (onBlockProg n δt).toExecutable.addrOf 180 ∧
      Kept s st.data ∧ st.data.regs.rcx.toBitVec.toNat = k ∧ 1 ≤ k ∧ k ≤ c ∧
      st.data.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * blockAt (c - k)))
    (onExit := fun _ st => Kept s st.data ∧
        st.data.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * blockAt c) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 184)
    (· < ·) Nat.lt_wfRel.wf c ?_ ?_ (fun _ h => h)
  · exact ⟨rfl, Kept.refl s, hcx, hc1, Nat.le_refl c, by
      rw [hdx, Nat.sub_self, show (816#64 : BitVec 64) = BitVec.ofNat 64 (8 * 102) from rfl,
        show blockAt 0 = 102 from rfl]⟩
  · rintro k ⟨st, pc⟩ ⟨hpc, hk, hcx', hk1, hkc, hdx'⟩
    dsimp only at hpc hk hcx' hdx'
    subst hpc
    refine eventually_weaken _ _ _ _ ?_ (slot_next n st)
    rintro ⟨st2, pc2⟩ ⟨hk2, hdx2, hcx2, hpc2⟩
    dsimp only at hk2 hdx2 hcx2 hpc2
    have hdx3 : st2.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * blockAt (c - k + 1)) := by
      rw [hdx2, hdx', show (393336#64 : BitVec 64) = BitVec.ofNat 64 (8 * 49167) from rfl,
        add_qwords, show blockAt (c - k) + 49167 = blockAt (c - k + 1) by
          rw [blockAt_eq, blockAt_eq]; omega]
    have hcx3 : st2.regs.rcx.toBitVec.toNat = k - 1 := by
      rw [hcx2, BitVec.toNat_sub, hcx']
      have := st.regs.rcx.toBitVec.isLt
      simp only [show (1#64).toNat = 1 from rfl]
      omega
    have hkk := hk.trans hk2
    by_cases hz : k = 1
    · have h0 : st.regs.rcx.toBitVec - 1#64 = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [← hcx2, hcx3, hz]; rfl
      rw [ite_eq_left h0] at hpc2
      refine .break ⟨hkk, ?_, hpc2⟩
      rw [hdx3, show c - k + 1 = c by omega]
    · have h0 : ¬ st.regs.rcx.toBitVec - 1#64 = 0#64 := by
        intro h
        have := congrArg BitVec.toNat h
        rw [← hcx2, hcx3] at this
        simp at this; omega
      rw [ite_eq_right h0] at hpc2
      refine .loop (k - 1) ⟨hpc2, hkk, hcx3, by omega, by omega, ?_⟩ (by omega) (fun _ h => h)
      rw [hdx3, show c - k + 1 = c - (k - 1) by omega]

omit [WellFormedLayout (onBlockProg n δt)] in
private theorem offs (p : BitVec 64) (j : Nat) :
    (p + BitVec.ofNat 64 (8 * j) + 8#64 = p + BitVec.ofNat 64 (8 * (j + 1))) ∧
    (p + BitVec.ofNat 64 (8 * j) + 16#64 = p + BitVec.ofNat 64 (8 * (j + 2))) ∧
    (p + BitVec.ofNat 64 (8 * j) + 24#64 = p + BitVec.ofNat 64 (8 * (j + 3))) :=
  ⟨add_qwords p j 1, add_qwords p j 2, add_qwords p j 3⟩

/-- The three quadwords before the chain state of the new block, at the quadword `j` of the concrete
state: the `root` in `r9`, 1, and the `parent` in `r10`. Then `r9` and `r10` go to the chain state
of the block at the quadword `i` and to that of the new block, and the number of quadwords of a
chain state to `rcx`. -/
private theorem slot_put (s : MachineData) (B : List UInt8) (p : BitVec 64) (RB : Mem 64 → Prop)
    (j i : Nat) (hj : 8 * (j + 3) ≤ B.length) (hBl : B.length ≤ 2 ^ 64)
    (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * j))
    (h8 : s.regs.r8.toBitVec = p + BitVec.ofNat 64 (8 * i))
    (hmB : s.dmem =⋆ Eq (B.At p) ⋆ RB) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Saved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.r9.toBitVec = p + BitVec.ofNat 64 (8 * (i + 3)) ∧
        st.data.regs.r10.toBitVec = p + BitVec.ofNat 64 (8 * (j + 3)) ∧
        st.data.regs.rcx.toBitVec = BitVec.ofNat 64 chainQwords ∧
        (st.data.dmem =⋆ Eq ((setQword (setQword (setQword B j s.regs.r9.toBitVec) (j + 1) 1#64)
          (j + 2) s.regs.r10.toBitVec).At p) ⋆ RB) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 191)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 184⟩ := by
  have hm : Holds s.dmem B p RB (j + 3) := ⟨hmB, hj, hBl⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      Nat.shiftRight_zero, BitVec.ofNat_toNat,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl,
        show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl,
        show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl,
      BitVec.add_zero]
    rw [hdx]
    exact Holds.qword hm j (by omega)
  case h_len => exact Holds.len hm j (by omega)
  tactic =>
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      Nat.shiftRight_zero, BitVec.ofNat_toNat,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl,
        show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl,
        show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl,
      BitVec.add_zero]
    rw [hdx]
    try simp only [offs p j]
    exact Holds.qword (Holds.store hm j s.regs.r9.toBitVec (by omega)) (j + 1) (by omega)
  case h_len => exact Holds.len (Holds.store hm j s.regs.r9.toBitVec (by omega)) (j + 1) (by omega)
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      Nat.shiftRight_zero, BitVec.ofNat_toNat,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl,
        show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl,
        show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl,
      BitVec.add_zero]
    rw [hdx]
    try simp only [offs p j]
    exact Holds.qword (Holds.store (Holds.store hm j s.regs.r9.toBitVec (by omega)) (j + 1) 1#64
      (by omega)) (j + 2) (by omega)
  case h_len =>
    exact Holds.len (Holds.store (Holds.store hm j s.regs.r9.toBitVec (by omega)) (j + 1) 1#64
      (by omega)) (j + 2) (by omega)
  tactic =>
  sym =>
  kstep 3
  kstep 0
  tactic =>
  refine Eventually.done _ ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, ?_,
    ?_, rfl, ?_, rfl⟩
  · simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      Nat.shiftRight_zero, BitVec.ofNat_toNat,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl,
        show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl,
        show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl,
      BitVec.add_zero]
    rw [h8]
    exact (offs p i).2.2
  · simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      Nat.shiftRight_zero, BitVec.ofNat_toNat,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl,
        show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl,
        show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl,
      BitVec.add_zero]
    rw [hdx]
    exact (offs p j).2.2
  · simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      Nat.shiftRight_zero, BitVec.ofNat_toNat,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl,
        show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl,
        show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl,
      BitVec.add_zero]
    rw [hdx]
    try simp only [offs p j]
    exact (Holds.store (Holds.store (Holds.store hm j s.regs.r9.toBitVec (by omega)) (j + 1) 1#64
      (by omega)) (j + 2) s.regs.r10.toBitVec (by omega)).1

/-- One turn of the loop that copies the chain state, in memory that holds the bytes `X`: the
quadword `a` that `r9` points to goes to the quadword `b` that `r10` points to, and both pointers go
on. -/
private theorem copy_turn (s : MachineData) (X : List UInt8) (p : BitVec 64) (RB : Mem 64 → Prop)
    (a b : Nat) (ha : 8 * a + 8 ≤ X.length) (hb : 8 * b + 8 ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (h9 : s.regs.r9.toBitVec = p + BitVec.ofNat 64 (8 * a))
    (h10 : s.regs.r10.toBitVec = p + BitVec.ofNat 64 (8 * b))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ RB) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Saved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.r9.toBitVec = s.regs.r9.toBitVec + 8#64 ∧
        st.data.regs.r10.toBitVec = s.regs.r10.toBitVec + 8#64 ∧
        st.data.regs.rcx.toBitVec = s.regs.rcx.toBitVec - 1#64 ∧
        (st.data.dmem =⋆ Eq ((setQword X b (qwordAt X a)).At p) ⋆ RB) ∧
        st.pc = (if s.regs.rcx.toBitVec - 1#64 = 0#64
          then (onBlockProg n δt).toExecutable.addrOf 198
          else (onBlockProg n δt).toExecutable.addrOf 191))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 191⟩ := by
  have hmX : Holds s.dmem X p RB (b + 1) := ⟨hm, by omega, hXl⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      Nat.shiftRight_zero, BitVec.ofNat_toNat,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
    rw [h9]
    exact qword_sep a hm ha hXl
  case h_len => exact length_qword a ha
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      Nat.shiftRight_zero, BitVec.ofNat_toNat,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
    rw [h10]
    exact Holds.qword hmX b (by omega)
  case h_len => exact Holds.len hmX b (by omega)
  tactic =>
  sym =>
  kstep 4
  tactic =>
  rename_i k9 st1 k10 st2 a' st3
  have hk9 : k9 = s.regs.r9.toBitVec + 8#64 := by
    simp only [k9, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact BitVec.add_comm _ _
  have hk10 : k10 = s.regs.r10.toBitVec + 8#64 := by
    simp only [k10, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact BitVec.add_comm _ _
  have ha' : a' = s.regs.rcx.toBitVec - 1#64 := by
    simp only [a', Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  by_cases h0 : s.regs.rcx.toBitVec - 1#64 = 0#64
  · have hz : (!a' == BitVec.zero 64) = false := by rw [ha', h0]; rfl
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    refine Eventually.done _ ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl,
      hk9, hk10, ha', ?_,
      (ite_eq_left h0).symm⟩
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      Nat.shiftRight_zero, BitVec.ofNat_toNat,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
    rw [h10]
    exact (Holds.store hmX b (qwordAt X a) (by omega)).1
  · have hz : (!a' == BitVec.zero 64) = true := by rw [ha']; simpa using h0
    simp only [hz, ↓reduceIte]
    refine Eventually.done _ ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl,
      hk9, hk10, ha', ?_,
      (ite_eq_right h0).symm⟩
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      Nat.shiftRight_zero, BitVec.ofNat_toNat,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
    rw [h10]
    exact (Holds.store hmX b (qwordAt X a) (by omega)).1

/-- The loop that copies the chain state, in memory that holds the bytes `X`: `K` quadwords, at
least one, from the quadword `src` to the quadword `dst`, which is after them. -/
private theorem copy_loop (s : MachineData) (X : List UInt8) (p : BitVec 64) (RB : Mem 64 → Prop)
    (src dst K : Nat) (hK1 : 1 ≤ K) (hsd : src + K ≤ dst) (hX : 8 * (dst + K) ≤ X.length)
    (hXl : X.length ≤ 2 ^ 64)
    (h9 : s.regs.r9.toBitVec = p + BitVec.ofNat 64 (8 * src))
    (h10 : s.regs.r10.toBitVec = p + BitVec.ofNat 64 (8 * dst))
    (hcx : s.regs.rcx.toBitVec.toNat = K)
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ RB) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Saved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧
        (st.data.dmem =⋆ Eq ((copyQwords X src dst K).At p) ⋆ RB) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 198)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 191⟩ := by
  refine tailrec_loop
    (onLoop := fun (k : Nat) st => st.pc = (onBlockProg n δt).toExecutable.addrOf 191 ∧
      Saved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧ st.data.regs.rcx.toBitVec.toNat = k ∧
      1 ≤ k ∧ k ≤ K ∧
      st.data.regs.r9.toBitVec = p + BitVec.ofNat 64 (8 * (src + (K - k))) ∧
      st.data.regs.r10.toBitVec = p + BitVec.ofNat 64 (8 * (dst + (K - k))) ∧
      (st.data.dmem =⋆ Eq ((copyQwords X src dst (K - k)).At p) ⋆ RB))
    (onExit := fun _ st => Saved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧
        (st.data.dmem =⋆ Eq ((copyQwords X src dst K).At p) ⋆ RB) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 198)
    (· < ·) Nat.lt_wfRel.wf K ?_ ?_ (fun _ h => h)
  · refine ⟨rfl, Saved.refl s, rfl, hcx, hK1, Nat.le_refl K, ?_, ?_, ?_⟩
    · rw [h9, Nat.sub_self, Nat.add_zero]
    · rw [h10, Nat.sub_self, Nat.add_zero]
    · rw [Nat.sub_self]; exact hm
  · rintro k ⟨st, pc⟩ ⟨hpc, hk, hdx', hcx', hk1, hkK, h9', h10', hm'⟩
    dsimp only at hpc hk hdx' hcx' h9' h10' hm'
    subst hpc
    have hlen : (copyQwords X src dst (K - k)).length = X.length := length_copyQwords (by omega)
    refine eventually_weaken _ _ _ _ ?_
      (copy_turn n st (copyQwords X src dst (K - k)) p RB (src + (K - k)) (dst + (K - k))
        (by rw [hlen]; omega) (by rw [hlen]; omega) (by rw [hlen]; exact hXl) h9' h10' hm')
    rintro ⟨st2, pc2⟩ ⟨hk2, hdx2, h92, h102, hcx2, hm2, hpc2⟩
    dsimp only at hk2 hdx2 h92 h102 hcx2 hm2 hpc2
    have hm3 : st2.dmem =⋆ Eq ((copyQwords X src dst (K - k + 1)).At p) ⋆ RB := by
      rw [qwordAt_copyQwords_of_lt (by omega) (by omega)] at hm2
      exact hm2
    have h93 : st2.regs.r9.toBitVec = p + BitVec.ofNat 64 (8 * (src + (K - k + 1))) := by
      rw [h92, h9', show (8#64 : BitVec 64) = BitVec.ofNat 64 (8 * 1) from rfl, add_qwords,
        Nat.add_assoc]
    have h103 : st2.regs.r10.toBitVec = p + BitVec.ofNat 64 (8 * (dst + (K - k + 1))) := by
      rw [h102, h10', show (8#64 : BitVec 64) = BitVec.ofNat 64 (8 * 1) from rfl, add_qwords,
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
      refine .loop (k - 1) ⟨hpc2, hkk, hdd, hcx3, by omega, by omega, ?_, ?_, ?_⟩
        (by omega) (fun _ h => h)
      · rw [h93, e]
      · rw [h103, e]
      · rw [← e]; exact hm3

/-- **The start of the new block.** From the label `.LblockRoom`, with the pointer `p` to the
concrete state `B` in `rdi`, the pointer `q` to the block argument `A` in `rsi`, and in `r8` the
pointer to the block at index `i` of the concrete state, when the concrete state has room for one
more block, every execution in kraken's semantics reaches the label `.LblockCopied` with the
concrete state holding the item of the new block after its blocks (`startState`,
`OnBlock/Correctness/Model/Start.lean`), and the pointer to that item in `rdx`. The stack pointer,
the callee-saved registers and the two pointers (`Saved`) are then as they were, and so is the
memory outside the concrete state. -/
public theorem onBlock_starts (s : MachineData) (A B : List UInt8) (p q : BitVec 64)
    (RA RB : Mem 64 → Prop) (i : Nat) (hA : 8 * 54 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hB : 8 * stateQwords ≤ B.length) (hBl : B.length ≤ 2 ^ 64)
    (hi : i < blockCount B) (hc : blockCount B < blockCapacity)
    (hdi : s.regs.rdi.toBitVec = p) (hsi : s.regs.rsi.toBitVec = q)
    (h8 : s.regs.r8.toBitVec = p + BitVec.ofNat 64 (8 * blockAt i))
    (hmA : s.dmem =⋆ Eq (A.At q) ⋆ RA) (hmB : s.dmem =⋆ Eq (B.At p) ⋆ RB) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Saved s st.data ∧
        st.data.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * blockAt (blockCount B)) ∧
        (st.data.dmem =⋆ Eq ((startState A B i).At p) ⋆ RB) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 198)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 175⟩ := by
  have hrq : stateQwords = 788864 := rfl
  have hcap : blockCapacity = 16 := rfl
  have hcq : chainQwords = 49164 := rfl
  have ei := blockAt_eq i
  have ec := blockAt_eq (blockCount B)
  refine eventually_trans _ _ _ _
    (slot_head n s A B p q RA RB hA hAl (by omega) hBl hdi hsi hmA hmB) ?_
  rintro ⟨s1, pc1⟩ ⟨hp1, h81, h91, h101, hcx1, hdx1, hpc1⟩
  dsimp only at hp1 h81 h91 h101 hcx1 hdx1 hpc1
  subst hpc1
  refine eventually_trans _ _ _ _
    (slot_loop n s1 p (blockCount B) (by omega) (by rw [hcx1]; rfl) hdx1) ?_
  rintro ⟨s2, pc2⟩ ⟨hk2, hdx2, hpc2⟩
  dsimp only at hk2 hdx2 hpc2
  subst hpc2
  have hmB2 : s2.dmem =⋆ Eq (B.At p) ⋆ RB := by rw [hk2.1.2.2.2.1, hp1.2.2.2.1]; exact hmB
  have h82 : s2.regs.r8.toBitVec = p + BitVec.ofNat 64 (8 * blockAt i) := by
    rw [hk2.2.1, h81]; exact h8
  refine eventually_trans _ _ _ _
    (slot_put n s2 B p RB (blockAt (blockCount B)) (blockAt i) (by omega) hBl hdx2 h82 hmB2) ?_
  rintro ⟨s3, pc3⟩ ⟨hs3, hdx3, h93, h103, hcx3, hm3, hpc3⟩
  dsimp only at hs3 hdx3 h93 h103 hcx3 hm3 hpc3
  subst hpc3
  rw [hk2.2.2.1, hk2.2.2.2, h91, h101] at hm3
  have hlen : (setQword (setQword (setQword B (blockAt (blockCount B)) (qwordAt A 0))
      (blockAt (blockCount B) + 1) 1#64) (blockAt (blockCount B) + 2) (qwordAt A 2)).length =
      B.length := by
    rw [length_setQword _ (by rw [length_setQword _ (by rw [length_setQword _ (by omega)]; omega),
        length_setQword _ (by omega)]; omega),
      length_setQword _ (by rw [length_setQword _ (by omega)]; omega), length_setQword _ (by omega)]
  refine eventually_weaken _ _ _ _ ?_
    (copy_loop n s3 _ p RB (blockAt i + 3) (blockAt (blockCount B) + 3) chainQwords (by omega)
      (by omega) (by rw [hlen]; omega) (by rw [hlen]; exact hBl) h93 h103
      (by rw [hcx3]; rfl) hm3)
  rintro ⟨s4, pc4⟩ ⟨hs4, hdx4, hm4, hpc4⟩
  dsimp only at hs4 hdx4 hm4 hpc4
  refine ⟨((hp1.saved.trans hk2.1.saved).trans hs3).trans hs4, ?_, hm4, hpc4⟩
  rw [hdx4, hdx3]; exact hdx2

end
end GoldilocksAsm
