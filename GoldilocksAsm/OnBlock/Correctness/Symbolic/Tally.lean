module

public import GoldilocksAsm.OnBlock.Correctness.Symbolic.Votes
import GoldilocksAsm.Common.Machine.StatusFlags
import Kraken.Tactics
import Kraken.X64.Sep

/-! # The execution of the finality step of the new block

This file runs the third part of the block procedure that writes, in the program `onBlockProg n δt`
(`OnBlock/Program.lean`), in kraken's x86-64 semantics (`step1`). Nothing in it defines how an
instruction executes.

`onBlock_finalizes` runs the program from the label `.LblockVoted`, with the pointer to the item of
the new block in `rdx`, and says that the execution reaches the label `.LblockPruned` with the chain
state of that item changed as `finalState` (`OnBlock/Correctness/Model/Events.lean`) says: when it
has a pending pair and the set `fin` of its height has a quorum, the pair is its `F` and `hF`, and
the pair is dropped unless its height is above `hF`. The numbers of validators in the sets `target`
and `prog` are then in `r9` and `r10`. It leaves the stack pointer, the callee-saved registers, the
two pointers (`Saved`) and `rdx` as they were, and of the memory it changes the concrete state only.

The proofs follow the program: the instructions before the loop that counts (`tally_head`), one
turn of that loop (`tally_turn`), kraken's loop rule `tailrec_loop` around it (`tally_loop`,
`tally`), the finality step (`final_step`) and the prune (`prune_step`). `finalizes` puts them
together. -/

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
    show BitVec.ofInt 64 (Int64.toInt 80) = 80#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 88) = 88#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 96) = 96#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 104) = 104#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 112) = 112#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 120) = 120#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 131072) = 131072#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 262144) = 262144#64 from rfl])

section
variable (n : Nat) {δt : Nat} [WellFormedLayout (onBlockProg n δt)]

/-- Before the loop that counts: `r8` points to the set `target`, `rcx` holds the number of
quadwords of a set, and the three counts are zero. -/
private theorem tally_head (s : MachineData) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.r8.toBitVec = s.regs.rdx.toBitVec + 120#64 ∧
        st.data.regs.rcx.toBitVec = BitVec.ofNat 64 setQwords ∧
        st.data.regs.rax.toBitVec = 0#64 ∧ st.data.regs.r9.toBitVec = 0#64 ∧
        st.data.regs.r10.toBitVec = 0#64 ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 248)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 242⟩ := by
  sym =>
  kstep 5
  tactic =>
  rename_i a fa b fb c fc
  refine Eventually.done _ ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, rfl, ?_, rfl,
    ?_, ?_, ?_, rfl⟩
  · addrs
  · simp only [a, BitVec.xor_self]
  · simp only [b, BitVec.xor_self]
  · simp only [c, BitVec.xor_self]

/-- One turn of the loop: the bits of the quadword `m` of each of the three sets are added to the
three counts, and `r8` goes on to the next quadword. -/
private theorem tally_turn (s : MachineData) (X : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (m : Nat) (hX : 8 * (m + 2 * setQwords) + 8 ≤ X.length)
    (hXl : X.length ≤ 2 ^ 64) (h8 : s.regs.r8.toBitVec = p + BitVec.ofNat 64 (8 * m))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.r8.toBitVec = s.regs.r8.toBitVec + 8#64 ∧
        st.data.regs.rcx.toBitVec = s.regs.rcx.toBitVec - 1#64 ∧
        st.data.regs.r9.toBitVec = s.regs.r9.toBitVec + (qwordAt X m).cpop ∧
        st.data.regs.r10.toBitVec = s.regs.r10.toBitVec + (qwordAt X (m + setQwords)).cpop ∧
        st.data.regs.rax.toBitVec = s.regs.rax.toBitVec + (qwordAt X (m + 2 * setQwords)).cpop ∧
        st.pc = (if s.regs.rcx.toBitVec - 1#64 = 0#64
          then (onBlockProg n δt).toExecutable.addrOf 258
          else (onBlockProg n δt).toExecutable.addrOf 248))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 248⟩ := by
  have hsq : setQwords = 16384 := rfl
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [h8]
    exact qword_sep m hm (by omega) hXl
  case h_len => exact length_qword m (by omega)
  kstep 2
  case h_mem => tactic =>
    addrs
    rw [h8, show (131072#64 : BitVec 64) = BitVec.ofNat 64 (8 * 16384) from rfl,
      add_qwords p m 16384]
    exact qword_sep (m + 16384) hm (by omega) hXl
  case h_len => exact length_qword (m + 16384) (by omega)
  kstep 2
  case h_mem => tactic =>
    addrs
    rw [h8, show (262144#64 : BitVec 64) = BitVec.ofNat 64 (8 * 32768) from rfl,
      add_qwords p m 32768]
    exact qword_sep (m + 32768) hm (by omega) hXl
  case h_len => exact length_qword (m + 32768) (by omega)
  kstep 4
  tactic =>
  rename_i c1 z1 a1 s1 c2 z2 a2 s2 c3 z3 a3 s3 k' s4 d' s5
  have h1 : a1 = s.regs.r9.toBitVec + (qwordAt X m).cpop := by
    simp only [a1, c1, qwordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact BitVec.add_comm _ _
  have h2 : a2 = s.regs.r10.toBitVec + (qwordAt X (m + setQwords)).cpop := by
    simp only [a2, c2, qwordAt, hsq, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact BitVec.add_comm _ _
  have h3 : a3 = s.regs.rax.toBitVec + (qwordAt X (m + 2 * setQwords)).cpop := by
    simp only [a3, c3, qwordAt, hsq, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact BitVec.add_comm _ _
  have hk : k' = s.regs.r8.toBitVec + 8#64 := by
    simp only [k', Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact BitVec.add_comm _ _
  have hd : d' = s.regs.rcx.toBitVec - 1#64 := by
    simp only [d', Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  by_cases h0 : s.regs.rcx.toBitVec - 1#64 = 0#64
  · have hz : (!d' == BitVec.zero 64) = false := by rw [hd, h0]; rfl
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact Eventually.done _ ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, rfl, hk, hd,
      h1, h2, h3, (ite_eq_left h0).symm⟩
  · have hz : (!d' == BitVec.zero 64) = true := by rw [hd]; simpa using h0
    simp only [hz, ↓reduceIte]
    exact Eventually.done _ ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, rfl, hk, hd,
      h1, h2, h3, (ite_eq_right h0).symm⟩

omit [WellFormedLayout (onBlockProg n δt)] in
/-- Adding a quadword to a count kept in a register. -/
private theorem ofNat_add_toNat (a : Nat) (x : BitVec 64) :
    BitVec.ofNat 64 a + x = BitVec.ofNat 64 (a + x.toNat) := by
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The loop over the quadwords of the three sets, which start at the quadwords `c`,
`c + setQwords` and `c + 2 * setQwords` of `X`. -/
private theorem tally_loop (s : MachineData) (X : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (c : Nat) (hX : 8 * (c + 3 * setQwords) ≤ X.length)
    (hXl : X.length ≤ 2 ^ 64) (hcx : s.regs.rcx.toBitVec.toNat = setQwords)
    (h8 : s.regs.r8.toBitVec = p + BitVec.ofNat 64 (8 * c))
    (hax : s.regs.rax.toBitVec = 0#64) (h9 : s.regs.r9.toBitVec = 0#64)
    (h10 : s.regs.r10.toBitVec = 0#64) (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.r9.toBitVec = BitVec.ofNat 64 (bitCount X c setQwords) ∧
        st.data.regs.r10.toBitVec = BitVec.ofNat 64 (bitCount X (c + setQwords) setQwords) ∧
        st.data.regs.rax.toBitVec = BitVec.ofNat 64 (bitCount X (c + 2 * setQwords) setQwords) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 258)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 248⟩ := by
  have hsq : setQwords = 16384 := rfl
  refine tailrec_loop
    (onLoop := fun (k : Nat) st => st.pc = (onBlockProg n δt).toExecutable.addrOf 248 ∧
      Preserved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧ st.data.regs.rcx.toBitVec.toNat = k ∧
      1 ≤ k ∧ k ≤ setQwords ∧
      st.data.regs.r8.toBitVec = p + BitVec.ofNat 64 (8 * (c + (setQwords - k))) ∧
      st.data.regs.r9.toBitVec = BitVec.ofNat 64 (bitCount X c (setQwords - k)) ∧
      st.data.regs.r10.toBitVec = BitVec.ofNat 64 (bitCount X (c + setQwords) (setQwords - k)) ∧
      st.data.regs.rax.toBitVec =
        BitVec.ofNat 64 (bitCount X (c + 2 * setQwords) (setQwords - k)))
    (onExit := fun _ st => Preserved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.r9.toBitVec = BitVec.ofNat 64 (bitCount X c setQwords) ∧
        st.data.regs.r10.toBitVec = BitVec.ofNat 64 (bitCount X (c + setQwords) setQwords) ∧
        st.data.regs.rax.toBitVec = BitVec.ofNat 64 (bitCount X (c + 2 * setQwords) setQwords) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 258)
    (· < ·) Nat.lt_wfRel.wf setQwords ?_ ?_ (fun _ h => h)
  · refine ⟨rfl, Preserved.refl s, rfl, hcx, by omega, Nat.le_refl _, ?_, ?_, ?_, ?_⟩
    · rw [h8, Nat.sub_self, Nat.add_zero]
    · rw [h9, Nat.sub_self]; rfl
    · rw [h10, Nat.sub_self]; rfl
    · rw [hax, Nat.sub_self]; rfl
  · rintro k ⟨st, pc⟩ ⟨hpc, hk, hdx', hcx', hk1, hkN, h8', h9', h10', hax'⟩
    dsimp only at hpc hk hdx' hcx' h8' h9' h10' hax'
    subst hpc
    refine eventually_weaken _ _ _ _ ?_
      (tally_turn n st X p R (c + (setQwords - k)) (by omega) hXl h8'
        (by rw [hk.2.2.2.1]; exact hm))
    rintro ⟨st2, pc2⟩ ⟨hk2, hdx2, h82, hcx2, h92, h102, hax2, hpc2⟩
    dsimp only at hk2 hdx2 h82 hcx2 h92 h102 hax2 hpc2
    have h83 : st2.regs.r8.toBitVec = p + BitVec.ofNat 64 (8 * (c + (setQwords - k + 1))) := by
      rw [h82, h8', show (8#64 : BitVec 64) = BitVec.ofNat 64 (8 * 1) from rfl, add_qwords,
        Nat.add_assoc]
    have h93 : st2.regs.r9.toBitVec = BitVec.ofNat 64 (bitCount X c (setQwords - k + 1)) := by
      rw [h92, h9', ofNat_add_toNat, bitCount]
    have h103 : st2.regs.r10.toBitVec =
        BitVec.ofNat 64 (bitCount X (c + setQwords) (setQwords - k + 1)) := by
      rw [h102, h10', ofNat_add_toNat, bitCount,
        show c + (setQwords - k) + setQwords = c + setQwords + (setQwords - k) by omega]
    have hax3 : st2.regs.rax.toBitVec =
        BitVec.ofNat 64 (bitCount X (c + 2 * setQwords) (setQwords - k + 1)) := by
      rw [hax2, hax', ofNat_add_toNat, bitCount,
        show c + (setQwords - k) + 2 * setQwords = c + 2 * setQwords + (setQwords - k) by omega]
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
      rw [show setQwords - k + 1 = setQwords by omega] at h93 h103 hax3
      exact .break ⟨hkk, hdd, h93, h103, hax3, hpc2⟩
    · have h0 : ¬ st.regs.rcx.toBitVec - 1#64 = 0#64 := by
        intro h
        have := congrArg BitVec.toNat h
        rw [← hcx2, hcx3] at this
        simp at this; omega
      rw [ite_eq_right h0] at hpc2
      have e : setQwords - k + 1 = setQwords - (k - 1) := by omega
      rw [e] at h83 h93 h103 hax3
      exact .loop (k - 1) ⟨hpc2, hkk, hdd, hcx3, by omega, by omega, h83, h93, h103, hax3⟩
        (by omega) (fun _ h => h)

/-- The count of the three sets of the chain state of the item at the quadword `J` of `X`: from
the label `.LblockVoted` to the label `.LblockTallied`. -/
private theorem tally (s : MachineData) (X : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (J : Nat) (hX : 8 * (J + 3 + chainQwords) ≤ X.length)
    (hXl : X.length ≤ 2 ^ 64) (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * J))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.r9.toBitVec = BitVec.ofNat 64 (bitCount X (J + 3 + 12) setQwords) ∧
        st.data.regs.r10.toBitVec =
          BitVec.ofNat 64 (bitCount X (J + 3 + 12 + setQwords) setQwords) ∧
        st.data.regs.rax.toBitVec =
          BitVec.ofNat 64 (bitCount X (J + 3 + 12 + 2 * setQwords) setQwords) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 258)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 242⟩ := by
  have hsq : setQwords = 16384 := rfl
  have hcq : chainQwords = 49164 := rfl
  refine eventually_trans _ _ _ _ (tally_head n s) ?_
  rintro ⟨s1, pc1⟩ ⟨hp1, hdx1, h81, hcx1, hax1, h91, h101, hpc1⟩
  dsimp only at hp1 hdx1 h81 hcx1 hax1 h91 h101 hpc1
  subst hpc1
  refine eventually_weaken _ _ _ _ ?_
    (tally_loop n s1 X p R (J + 3 + 12) (by omega) hXl (by rw [hcx1]; rfl)
      (by rw [h81, hdx, show (120#64 : BitVec 64) = BitVec.ofNat 64 (8 * 15) from rfl, add_qwords])
      hax1 h91 h101 (by rw [hp1.2.2.2.1]; exact hm))
  rintro ⟨s2, pc2⟩ ⟨hp2, hdx2, h92, h102, hax2, hpc2⟩
  dsimp only at hp2 hdx2 h92 h102 hax2 hpc2
  exact ⟨hp1.trans hp2, hdx2.trans hdx1, h92, h102, hax2, hpc2⟩

/-- What the finality step leaves as it was: what `Saved` says, and `rdx`, `r9` and `r10`. -/
private def Held (s st : MachineData) : Prop :=
  Saved s st ∧ st.regs.rdx = s.regs.rdx ∧ st.regs.r9 = s.regs.r9 ∧ st.regs.r10 = s.regs.r10

private theorem Held.trans {a b c : MachineData} (h1 : Held a b) (h2 : Held b c) : Held a c :=
  ⟨h1.1.trans h2.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

-- The proof goes through two tests and two writes, which takes more than the default budget.
set_option maxHeartbeats 1600000 in
/-- The finality step in the chain state of the item at the quadword `J` of `X`, with the
cardinality of its set `fin` in `rax`. Without a pending pair the prune is skipped. -/
private theorem final_step (hn : n < 2 ^ 64) (s : MachineData) (X : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (J : Nat) (hX : 8 * (J + 3 + chainQwords) ≤ X.length)
    (hXl : X.length ≤ 2 ^ 64) (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * J))
    (hax : s.regs.rax.toBitVec =
      BitVec.ofNat 64 (bitCount X (J + 3 + 12 + 2 * setQwords) setQwords))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Held s st.data ∧
        (st.data.dmem =⋆ Eq ((finalizeChain ((2 * n + 2) / 3) X (J + 3)).At p) ⋆ R) ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 268 ∧ ¬ qwordAt X (J + 12) = 0#64) ∨
          (st.pc = (onBlockProg n δt).toExecutable.addrOf 273 ∧ qwordAt X (J + 12) = 0#64)))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 258⟩ := by
  have hsq : setQwords = 16384 := rfl
  have hcq : chainQwords = 49164 := rfl
  have hmX : Holds s.dmem X p R (J + 3 + chainQwords) := ⟨hm, hX, hXl⟩
  have hcount : (BitVec.ofNat 64 (bitCount X (J + 3 + 12 + 2 * setQwords) setQwords)).toNat =
      bitCount X (J + 3 + 12 + 2 * setQwords) setQwords := by
    have := bitCount_le X (J + 3 + 12 + 2 * setQwords) setQwords
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hq : (Int64.ofNat ((2 * n + 2) / 3)).toBitVec.toNat = (2 * n + 2) / 3 := by
    rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have same : ∀ (a : UInt64) (st : StatusFlags),
      Held s { s with regs := { s.regs with r11 := a }, status := st } :=
    fun _ _ => ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  have no : ¬ (¬ qwordAt X (J + 3 + 9) = 0#64 ∧
      (2 * n + 2) / 3 ≤ bitCount X (J + 3 + 12 + 2 * setQwords) setQwords) →
      (s.dmem =⋆ Eq ((finalizeChain ((2 * n + 2) / 3) X (J + 3)).At p) ⋆ R) := by
    intro h
    have e : finalizeChain ((2 * n + 2) / 3) X (J + 3) = X := ite_eq_right h
    rw [e]; exact hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdx, add_qwords p J 12]
    exact qword_sep (J + 12) hm (by omega) hXl
  case h_len => exact length_qword (J + 12) (by omega)
  kstep 1
  tactic =>
  rename_i v4 st4
  have hv4 : (v4 == BitVec.zero 64) = decide (qwordAt X (J + 12) = 0#64) := by
    rw [← sub_beq_zero]; rfl
  by_cases hpz : qwordAt X (J + 12) = 0#64
  · have hz : (v4 == BitVec.zero 64) = true := by rw [hv4]; exact decide_eq_true hpz
    simp only [hz, ↓reduceIte]
    exact Eventually.done _ ⟨⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
      no fun h => h.1 hpz, .inr ⟨rfl, hpz⟩⟩
  · have hz : (v4 == BitVec.zero 64) = false := by rw [hv4]; exact decide_eq_false hpz
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    clear hv4 hz
    clear_value v4 st4
    sym =>
    kstep 3
    tactic =>
    rename_i v st0
    refine ite_elim (Effects.All _) _ _ _ (fun hc => ?_) (fun hc => ?_)
    · simp only [v, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, cf_sub,
        decide_eq_true_eq] at hc
      rw [hax, hcount, hq] at hc
      exact Eventually.done _ ⟨same _ _, no fun h => by omega, .inl ⟨rfl, hpz⟩⟩
    · simp only [v, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, cf_sub,
        decide_eq_true_eq, Nat.not_lt] at hc
      rw [hax, hcount, hq] at hc
      clear_value v st0
      sym =>
      kstep 1
      case h_mem => tactic =>
        addrs
        rw [hdx, add_qwords p J 14]
        exact Holds.qword hmX (J + 14) (by omega)
      case h_len => exact Holds.len hmX (J + 14) (by omega)
      kstep 1
      case h_mem => tactic =>
        addrs
        rw [hdx, add_qwords p J 10]
        exact Holds.qword hmX (J + 10) (by omega)
      case h_len => exact Holds.len hmX (J + 10) (by omega)
      tactic =>
      sym =>
      kstep 1
      case h_mem => tactic =>
        addrs
        rw [hdx, add_qwords p J 10, add_qwords p J 13]
        exact Holds.qword (Holds.store hmX (J + 10) (qwordAt X (J + 14)) (by omega))
          (J + 13) (by omega)
      case h_len =>
        exact Holds.len (Holds.store hmX (J + 10) (qwordAt X (J + 14)) (by omega))
          (J + 13) (by omega)
      kstep 1
      case h_mem => tactic =>
        addrs
        rw [hdx, add_qwords p J 10, add_qwords p J 11]
        exact Holds.qword (Holds.store hmX (J + 10) (qwordAt X (J + 14)) (by omega))
          (J + 11) (by omega)
      case h_len =>
        exact Holds.len (Holds.store hmX (J + 10) (qwordAt X (J + 14)) (by omega))
          (J + 11) (by omega)
      tactic =>
      sym =>
      kstep 0
      tactic =>
      refine Eventually.done _ ⟨⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
        rfl⟩, rfl, rfl, rfl⟩,
        ?_, .inl ⟨rfl, hpz⟩⟩
      have hp' : ¬ qwordAt X (J + 3 + 9) = 0#64 := by
        rw [show J + 3 + 9 = J + 12 by omega]; exact hpz
      have e : finalizeChain ((2 * n + 2) / 3) X (J + 3) =
          setQword (setQword X (J + 3 + 7) (qwordAt X (J + 3 + 11))) (J + 3 + 8)
            (qwordAt X (J + 3 + 10)) := ite_eq_left ⟨hp', hc⟩
      rw [e, show J + 3 + 7 = J + 10 by omega, show J + 3 + 11 = J + 14 by omega,
        show J + 3 + 8 = J + 11 by omega, show J + 3 + 10 = J + 13 by omega,
        ← qwordAt_setQword_ne (B := X) (i := J + 13) (j := J + 10) (qwordAt X (J + 14)) (by omega)
          (by omega)]
      have hs := (Holds.store (Holds.store hmX (J + 10) (qwordAt X (J + 14)) (by omega)) (J + 11)
        (qwordAt (setQword X (J + 10) (qwordAt X (J + 14))) (J + 13)) (by omega)).1
      addrs
      rw [hdx, add_qwords p J 10, add_qwords p J 11]
      exact hs

/-- The prune in the chain state of the item at the quadword `J` of `X`, which has a pending
pair. -/
private theorem prune_step (s : MachineData) (X : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (J : Nat) (hX : 8 * (J + 3 + chainQwords) ≤ X.length)
    (hXl : X.length ≤ 2 ^ 64) (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * J))
    (hp : ¬ qwordAt X (J + 12) = 0#64) (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Held s st.data ∧ (st.data.dmem =⋆ Eq ((pruneChain X (J + 3)).At p) ⋆ R) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 273)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 268⟩ := by
  have hcq : chainQwords = 49164 := rfl
  have hmX : Holds s.dmem X p R (J + 3 + chainQwords) := ⟨hm, hX, hXl⟩
  have hp' : ¬ qwordAt X (J + 3 + 9) = 0#64 := by
    rw [show J + 3 + 9 = J + 12 by omega]; exact hp
  have e8 : J + 3 + 8 = J + 11 := by omega
  have e10 : J + 3 + 10 = J + 13 := by omega
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdx, add_qwords p J 11]
    exact qword_sep (J + 11) hm (by omega) hXl
  case h_len => exact length_qword (J + 11) (by omega)
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdx, add_qwords p J 13]
    exact qword_sep (J + 13) hm (by omega) hXl
  case h_len => exact length_qword (J + 13) (by omega)
  kstep 1
  tactic =>
  rename_i v st0
  refine ite_elim (Effects.All _) _ _ _ (fun hc => ?_) (fun hc => ?_)
  · simp only [v, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, cf_sub,
      decide_eq_true_eq] at hc
    have hlt : (qwordAt X (J + 3 + 8)).toNat < (qwordAt X (J + 3 + 10)).toNat := by
      rw [e8, e10]; exact hc
    refine Eventually.done _ ⟨⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
      ?_, rfl⟩
    have e : pruneChain X (J + 3) = X := ite_eq_right fun h => h.2 hlt
    rw [e]; exact hm
  · simp only [v, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, cf_sub,
      decide_eq_true_eq] at hc
    have hge : ¬ (qwordAt X (J + 3 + 8)).toNat < (qwordAt X (J + 3 + 10)).toNat := by
      rw [e8, e10]; exact hc
    clear hc
    clear_value v st0
    sym =>
    kstep 1
    case h_mem => tactic =>
      addrs
      rw [hdx, add_qwords p J 12]
      exact Holds.qword hmX (J + 12) (by omega)
    case h_len => exact Holds.len hmX (J + 12) (by omega)
    tactic =>
    sym =>
    kstep 0
    tactic =>
    refine Eventually.done _ ⟨⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
      ?_, rfl⟩
    have e : pruneChain X (J + 3) = setQword X (J + 3 + 9) 0#64 := ite_eq_left ⟨hp', hge⟩
    rw [e, show J + 3 + 9 = J + 12 by omega]
    have hs := (Holds.store hmX (J + 12) 0#64 (by omega)).1
    addrs
    rw [hdx, add_qwords p J 12]
    exact hs

/-- The count of the sets, the finality step and the prune, in the chain state of the item at the
quadword `J` of `X`: from the label `.LblockVoted` to the label `.LblockPruned`. -/
private theorem finalizes (hn : n < 2 ^ 64) (s : MachineData) (X : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (J : Nat) (hX : 8 * (J + 3 + chainQwords) ≤ X.length)
    (hXl : X.length ≤ 2 ^ 64) (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * J))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Saved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.r9.toBitVec = BitVec.ofNat 64
          (bitCount (finalChain ((2 * n + 2) / 3) X (J + 3)) (J + 3 + 12) setQwords) ∧
        st.data.regs.r10.toBitVec = BitVec.ofNat 64
          (bitCount (finalChain ((2 * n + 2) / 3) X (J + 3)) (J + 3 + 12 + setQwords) setQwords) ∧
        (st.data.dmem =⋆ Eq ((finalChain ((2 * n + 2) / 3) X (J + 3)).At p) ⋆ R) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 273)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 242⟩ := by
  have hcq : chainQwords = 49164 := rfl
  have hX' : 8 * (J + 3 + 12) ≤ X.length := by omega
  have hl : (finalizeChain ((2 * n + 2) / 3) X (J + 3)).length = X.length :=
    length_finalizeChain hX'
  have h12 : qwordAt (finalizeChain ((2 * n + 2) / 3) X (J + 3)) (J + 12) = qwordAt X (J + 12) :=
    qwordAt_finalizeChain_of_ne hX' (by omega) (by omega)
  rw [bitCount_finalChain hX' (Nat.le_refl _), bitCount_finalChain hX' (by omega)]
  refine eventually_trans _ _ _ _ (tally n s X p R J hX hXl hdx hm) ?_
  rintro ⟨s1, pc1⟩ ⟨hp1, hdx1, h91, h101, hax1, hpc1⟩
  dsimp only at hp1 hdx1 h91 h101 hax1 hpc1
  subst hpc1
  refine eventually_trans _ _ _ _
    (final_step n hn s1 X p R J hX hXl (by rw [hdx1]; exact hdx) hax1
      (by rw [hp1.2.2.2.1]; exact hm)) ?_
  rintro ⟨s2, pc2⟩ ⟨hh2, hm2, hpc2⟩
  dsimp only at hh2 hm2 hpc2
  have hs2 := hp1.saved.trans hh2.1
  have hd2 := hh2.2.1.trans hdx1
  rcases hpc2 with ⟨hpc2, hp⟩ | ⟨hpc2, hp⟩
  · subst hpc2
    refine eventually_weaken _ _ _ _ ?_
      (prune_step n s2 _ p R J (by rw [hl]; exact hX) (by rw [hl]; exact hXl)
        (by rw [hd2]; exact hdx) (by rw [h12]; exact hp) hm2)
    rintro ⟨s3, pc3⟩ ⟨hh3, hm3, hpc3⟩
    dsimp only at hh3 hm3 hpc3
    exact ⟨hs2.trans hh3.1, hh3.2.1.trans hd2, by rw [hh3.2.2.1, hh2.2.2.1]; exact h91,
      by rw [hh3.2.2.2, hh2.2.2.2]; exact h101, hm3, hpc3⟩
  · have e : finalChain ((2 * n + 2) / 3) X (J + 3) = finalizeChain ((2 * n + 2) / 3) X (J + 3) :=
      ite_eq_right fun h => h.1 (by rw [show J + 3 + 9 = J + 12 by omega, h12]; exact hp)
    rw [e]
    exact Eventually.done _ ⟨hs2, hd2, by rw [hh2.2.2.1]; exact h91,
      by rw [hh2.2.2.2]; exact h101, hm2, hpc2⟩

/-- **The finality step of the new block.** From the label `.LblockVoted`, with the pointer `p` to
the concrete state in `rdi` and in `rdx` the pointer to the item of the new block, in whose chain
state the attestations of the block argument `A` have voted (`voteState`), every execution in
kraken's semantics reaches the label `.LblockPruned` with that chain state changed as `finalState`
(`OnBlock/Correctness/Model/Events.lean`) says: when it has a pending pair and the set `fin` of its
height has a quorum, the pair is its `F` and `hF`, and the pair is dropped unless its height is
above `hF`. The numbers of validators in the sets `target` and `prog` of the chain state are then in
`r9` and `r10`. The stack pointer, the callee-saved registers, the two pointers (`Saved`) and `rdx`
are as they were, and so is the memory outside the concrete state. -/
public theorem onBlock_finalizes (hn : n < 2 ^ 64) (s : MachineData) (A B : List UInt8)
    (p : BitVec 64) (R : Mem 64 → Prop) (i : Nat)
    (hB : 8 * stateQwords ≤ B.length) (hBl : B.length ≤ 2 ^ 64)
    (hc : blockCount B < blockCapacity)
    (hv : ∀ k < (qwordAt A 5).toNat, (qwordAt A (6 + 6 * k)).toNat < validatorLimit)
    (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * blockAt (blockCount B)))
    (hm : s.dmem =⋆ Eq ((voteState A B i).At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Saved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.r9.toBitVec = BitVec.ofNat 64
          (bitCount (finalState n A B i) (blockAt (blockCount B) + 3 + 12) setQwords) ∧
        st.data.regs.r10.toBitVec = BitVec.ofNat 64
          (bitCount (finalState n A B i) (blockAt (blockCount B) + 3 + 12 + setQwords) setQwords) ∧
        (st.data.dmem =⋆ Eq ((finalState n A B i).At p) ⋆ R) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 273)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 242⟩ := by
  have e : blockAt (blockCount B) = 102 + 49167 * blockCount B := rfl
  have h1 : chainQwords = 49164 := rfl
  have h2 : stateQwords = 788864 := rfl
  have h3 : blockCapacity = 16 := rfl
  exact finalizes n hn s (voteState A B i) p R (blockAt (blockCount B))
    (by rw [length_voteState hB hc hv]; omega) (by rw [length_voteState hB hc hv]; exact hBl)
    hdx hm

end
end GoldilocksAsm
