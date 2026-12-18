module

public import GoldilocksAsm.OnBlock.Program
import GoldilocksAsm.Common.Machine.StatusFlags
public import GoldilocksAsm.OnBlock.Correctness.Model.Caches
import Kraken.Tactics
import Kraken.X64.Sep
public import Kraken.X64.ProcSpec
public import Kraken.X64.SysV

/-! # The execution of the block procedure, in terms of quadwords

This file runs the program `onBlockProg n δt` (`OnBlock/Program.lean`) in kraken's x86-64 semantics
(`step1`). Nothing in it defines how an instruction executes.

This file runs the checks of the argument, the scan of the blocks of the concrete state, the walk up
the tree and the assertions of the state transition. The count of the attestations, which follows
them in the program, is run in `OnBlock/Correctness/Symbolic/Count.lean`, the start of the item of
the new block in `OnBlock/Correctness/Symbolic/Start.lean`, the votes in its chain state in
`OnBlock/Correctness/Symbolic/Votes.lean`, the finality step of its height events in
`OnBlock/Correctness/Symbolic/Tally.lean`, their justification step and timeout step in
`OnBlock/Correctness/Symbolic/Events.lean`, the update of `hmax`, `J` and `hj` of the concrete state
in `OnBlock/Correctness/Symbolic/Caches.lean`, and the update of `F` of the concrete state in
`OnBlock/Correctness/Symbolic/Moves.lean`. `onBlock_checks` runs the checks from the entry, and says
that the execution reaches the label `.LblockChecked` exactly when the checks hold (`ArgChecked`,
`OnBlock/Correctness/Model/Checks.lean`) and the label `.LblockReject` otherwise. `onBlock_scan`
runs the scan from `.LblockChecked`, and says that the execution reaches the label `.LblockFound`
exactly when no block of the concrete state has the `root` of the argument (`RootFresh`) and one has
the root `parent` (`ParentFound`), with the pointer to that block in `r8`, and the label
`.LblockReject` otherwise. `onBlock_anc` runs the walk from `.LblockFound`, and says that the
execution reaches the label `.LblockAncestor` exactly when `F` is the block with the root `parent`
or one of its ancestors (`anc`, `OnBlock/Executable.lean`), and the label `.LblockReject` otherwise.
`onBlock_asserts` runs the assertions from `.LblockAncestor`, and says that the execution reaches
the label `.LblockAsserted` exactly when the `slot` of the argument is after the slot of the chain
state that `r8` points to and each attestation of the argument passes the check against it
(`Asserted`), and the label `.LblockReject` otherwise. All four leave the memory, the stack pointer,
the callee-saved registers and the two pointers as they were. `onBlock_rejects` runs the return from
`.LblockReject`, with 0 in `rax`. `OnBlock/Correctness/Symbolic/Run.lean` puts the parts together.

The proofs follow the program: the instructions before a loop (`head`, `scan_head`, `anc_head`,
`assert_head`), one turn of the loop (`val_body`, `scan_body`, `anc_look` and `anc_next`,
`att_check` and `att_next`), and the loop itself, which is kraken's loop rule `tailrec_loop` around
the lemma for one turn (`val_loop`, `scan_loop`, `anc_loop`, `assert_loop`). Memory is read through
`qword_sep` (`Common/Machine/Qwords.lean`). -/

namespace GoldilocksAsm

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

-- `kstep` unfolds kraken's interpreter by definitional reduction, which nests deeply.
set_option maxRecDepth 100000
-- The same list of rewriting rules is used for every memory access, whichever of them apply.
set_option linter.unusedSimpArgs false

/-- What the checks leave as it was, from the state `s` to the state `st`: the stack pointer, the
callee-saved registers, `df`, the memory, and the two pointers in `rdi` and `rsi`. -/
@[expose] public def Preserved (s st : MachineData) : Prop :=
  st.regs.rsp = s.regs.rsp ∧ SavedRegs s st ∧ st.df = s.df ∧ st.dmem = s.dmem ∧
  st.regs.rdi = s.regs.rdi ∧ st.regs.rsi = s.regs.rsi


section
variable (n : Nat) {δt : Nat} [WellFormedLayout (onBlockProg n δt)]

/-- One of the checks before the loop fails. -/
private def HeadFails (A B : List UInt8) : Prop :=
  blockAttCapacity < (qwordAt A 5).toNat ∨ n ≤ (qwordAt A 4).toNat ∨ qwordAt A 1 = 0#64 ∨
    blockCapacity ≤ (qwordAt B 97).toNat

/-- The checks before the loop: from the entry to `.LblockReject`, or to the loop over the items
(to `.LblockChecked` when there are none). -/
private theorem head (hn : n < 2 ^ 64) (s : MachineData) (A B : List UInt8) (p q : BitVec 64)
    (RA RB : Mem 64 → Prop) (hA : 8 * 54 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hB : 8 * 98 ≤ B.length) (hBl : B.length ≤ 2 ^ 64)
    (hdi : s.regs.rdi.toBitVec = p) (hsi : s.regs.rsi.toBitVec = q)
    (hmA : s.dmem =⋆ Eq (A.At q) ⋆ RA) (hmB : s.dmem =⋆ Eq (B.At p) ⋆ RB) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 528 ∧ HeadFails n A B) ∨
         (¬ HeadFails n A B ∧
          st.data.regs.rax.toBitVec = BitVec.ofNat 64 n ∧ st.data.regs.rcx.toBitVec = qwordAt A 5 ∧
          st.data.regs.rdx.toBitVec = q + 48#64 ∧
          st.pc = (if qwordAt A 5 = 0#64 then (onBlockProg n δt).toExecutable.addrOf 22
            else (onBlockProg n δt).toExecutable.addrOf 16))))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 0⟩ := by
  have same : ∀ (a c d : UInt64) (st : StatusFlags),
      Preserved s { s with regs := { s.regs with rax := a, rcx := c, rdx := d }, status := st } :=
    fun _ _ _ _ => ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  have hN : (Int64.ofNat n).toBitVec = BitVec.ofNat 64 n := Int64.toBitVec_ofNat'
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl, BitVec.add_zero]
    rw [hsi]
    exact qword_sep 5 hmA (by omega) hAl
  case h_len => exact length_qword 5 (by omega)
  kstep 3
  tactic =>
  rename_i v0 st0
  have hc0 : (v0.unsigned !=
      (BitVec.ofNat 64 (BitVec.ofNat 64
        (Int64.ofNat blockAttCapacity).toBitVec.toNat).toNat).unsigned -
        (BitVec.ofNat 64 (BitVec.ofNat 64
          (BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop 40 A)))).toNat).toNat).unsigned)
      = decide (blockAttCapacity < (qwordAt A 5).toNat) := by
    simp only [v0, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, cf_sub, qwordAt]
    rfl
  by_cases h0 : blockAttCapacity < (qwordAt A 5).toNat
  · simp only [hc0, h0, decide_true, ↓reduceIte]
    exact Eventually.done _ ⟨same _ _ _ _, .inl ⟨rfl, .inl h0⟩⟩
  · simp only [hc0, h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    clear hc0
    clear_value v0 st0
    sym =>
    kstep 1
    kstep 1
    case h_mem => tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
        BitVec.ofInt_ofNat,
        show BitVec.ofInt 64 (Int64.toInt 32) = 32#64 from rfl, BitVec.add_zero]
      rw [hsi]
      exact qword_sep 4 hmA (by omega) hAl
    case h_len => exact length_qword 4 (by omega)
    kstep 1
    tactic =>
    rename_i v1 st1
    have hc1 : (v1.unsigned != (BitVec.ofInt 64
      (Int.ofBytes (List.take 8 (List.drop 32 A)))).unsigned -
        (Int64.ofNat n).toBitVec.unsigned) = decide ((qwordAt A 4).toNat < n) := by
      simp only [v1, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, cf_sub, hN,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, qwordAt]
      rfl
    by_cases h1 : (qwordAt A 4).toNat < n
    · simp only [hc1, h1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      clear hc1
      clear_value v1 st1
      sym =>
      kstep 1
      case h_mem => tactic =>
        simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
          BitVec.ofInt_ofNat,
          show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl, BitVec.add_zero]
        rw [hsi]
        exact qword_sep 1 hmA (by omega) hAl
      case h_len => exact length_qword 1 (by omega)
      kstep 1
      tactic =>
      rename_i v2 st2
      have hc2 : (v2 == BitVec.zero 64) = decide (qwordAt A 1 = 0#64) := by
        rw [← sub_beq_zero]; rfl
      by_cases h2 : qwordAt A 1 = 0#64
      · simp only [hc2, h2, decide_true, ↓reduceIte]
        exact Eventually.done _ ⟨same _ _ _ _, .inl ⟨rfl, .inr (.inr (.inl h2))⟩⟩
      · simp only [hc2, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
        clear hc2
        clear_value v2 st2
        sym =>
        kstep 1
        case h_mem => tactic =>
          simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
            BitVec.ofInt_ofNat,
            show BitVec.ofInt 64 (Int64.toInt 776) = 776#64 from rfl, BitVec.add_zero]
          rw [hdi]
          exact qword_sep 97 hmB (by omega) hBl
        case h_len => exact length_qword 97 (by omega)
        kstep 2
        tactic =>
        rename_i v3 st3
        have hc3 : (v3.unsigned != (BitVec.ofNat 64 (BitVec.ofNat 64
            (BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop 776 B)))).toNat).toNat).unsigned -
              (Int64.ofNat blockCapacity).toBitVec.unsigned)
            = decide ((qwordAt B 97).toNat < blockCapacity) := by
          simp only [v3, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
            cf_sub, qwordAt]
          rfl
        by_cases h3 : (qwordAt B 97).toNat < blockCapacity
        · simp only [hc3, h3, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          clear hc3
          clear_value v3 st3
          sym =>
          kstep 3
          tactic =>
          rename_i v4 st4
          have hv4 : v4 = qwordAt A 5 := by
            simp only [v4, qwordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
              BitVec.and_self]
          have hnf : ¬ HeadFails n A B := by
            rintro (h | h | h | h)
            · exact h0 h
            · omega
            · exact h2 h
            · omega
          have hdx : BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 s.regs.rsi.toNat).toInt +
              BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 48)) = q + 48#64 := by
            simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
              BitVec.ofInt_ofNat,
              show BitVec.ofInt 64 (Int64.toInt 48) = 48#64 from rfl, BitVec.add_zero]
            rw [hsi]
          by_cases h4 : qwordAt A 5 = 0#64
          · have hz : (v4 == BitVec.zero 64) = true := by rw [hv4, h4]; rfl
            simp only [hz, ↓reduceIte]
            exact Eventually.done _ ⟨same _ _ _ _, .inr ⟨hnf, hN, rfl, hdx, (ite_eq_left h4).symm⟩⟩
          · have hz : (v4 == BitVec.zero 64) = false := by rw [hv4]; simpa using h4
            simp only [hz, Bool.false_eq_true, ↓reduceIte]
            exact Eventually.done _ ⟨same _ _ _ _, .inr ⟨hnf, hN, rfl, hdx, (ite_eq_right h4).symm⟩⟩
        · simp only [hc3, h3, decide_false, Bool.not_false, ↓reduceIte]
          exact Eventually.done _ ⟨same _ _ _ _, .inl ⟨rfl, .inr (.inr (.inr (by omega)))⟩⟩
    · simp only [hc1, h1, decide_false, Bool.not_false, ↓reduceIte]
      exact Eventually.done _ ⟨same _ _ _ _, .inl ⟨rfl, .inr (.inl (by omega))⟩⟩

/-- One item of the loop: its `val` is compared with `n`. -/
private theorem val_body (hn : n < 2 ^ 64) (s : MachineData) (A : List UInt8) (q : BitVec 64)
    (RA : Mem 64 → Prop)
    (j : Nat) (hj : 8 * j + 8 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hax : s.regs.rax.toBitVec = BitVec.ofNat 64 n)
    (hdx : s.regs.rdx.toBitVec = q + BitVec.ofNat 64 (8 * j))
    (hmA : s.dmem =⋆ Eq (A.At q) ⋆ RA) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧ st.data.regs.rax = s.regs.rax ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 528 ∧ n ≤ (qwordAt A j).toNat) ∨
         (¬ n ≤ (qwordAt A j).toNat ∧ st.data.regs.rdx.toBitVec = s.regs.rdx.toBitVec + 48#64 ∧
          st.data.regs.rcx.toBitVec = s.regs.rcx.toBitVec - 1#64 ∧
          st.pc = (if s.regs.rcx.toBitVec - 1#64 = 0#64
            then (onBlockProg n δt).toExecutable.addrOf 22
            else (onBlockProg n δt).toExecutable.addrOf 16))))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 16⟩ := by
  have same : ∀ (c d : UInt64) (st : StatusFlags),
      Preserved s { s with regs := { s.regs with rcx := c, rdx := d }, status := st } :=
    fun _ _ _ => ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
    rw [hdx]
    exact qword_sep j hmA hj hAl
  case h_len => exact length_qword j hj
  kstep 1
  tactic =>
  rename_i v st0
  have hc : (v.unsigned != (BitVec.ofInt 64
    (Int.ofBytes (List.take 8 (List.drop (8 * j) A)))).unsigned -
      s.regs.rax.toBitVec.unsigned) = decide ((qwordAt A j).toNat < n) := by
    simp only [v, cf_sub, hax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    rfl
  by_cases h : (qwordAt A j).toNat < n
  · simp only [hc, h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    clear hc
    clear_value v st0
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
      exact Eventually.done _ ⟨same _ _ _, rfl, .inr ⟨by omega, hk, ha, (ite_eq_left h0).symm⟩⟩
    · have hz : (!a' == BitVec.zero 64) = true := by rw [ha]; simpa using h0
      simp only [hz, ↓reduceIte]
      exact Eventually.done _ ⟨same _ _ _, rfl, .inr ⟨by omega, hk, ha, (ite_eq_right h0).symm⟩⟩
  · simp only [hc, h, decide_false, Bool.not_false, ↓reduceIte]
    exact Eventually.done _ ⟨same _ _ _, rfl, .inl ⟨rfl, by omega⟩⟩

public theorem Preserved.refl (s : MachineData) : Preserved s s :=
  ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

public theorem Preserved.trans {a b c : MachineData} (h1 : Preserved a b) (h2 : Preserved b c) :
    Preserved a c := by
  obtain ⟨a1, ⟨a2, a3, a4, a5, a6, a7⟩, a8, a9, a10, a11⟩ := h1
  obtain ⟨b1, ⟨b2, b3, b4, b5, b6, b7⟩, b8, b9, b10, b11⟩ := h2
  exact ⟨b1.trans a1, ⟨b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5,
    b6.trans a6, b7.trans a7⟩,
    b8.trans a8, b9.trans a9, b10.trans a10, b11.trans a11⟩

/-- The loop over the items, with at least one item to look at. -/
private theorem val_loop (hn : n < 2 ^ 64) (s : MachineData) (A : List UInt8) (q : BitVec 64)
    (RA : Mem 64 → Prop)
    (c : Nat) (hc : (qwordAt A 5).toNat = c) (hc1 : 1 ≤ c) (hA : 8 * (6 + 6 * c) ≤ A.length)
    (hAl : A.length ≤ 2 ^ 64) (hax : s.regs.rax.toBitVec = BitVec.ofNat 64 n)
    (hcx : s.regs.rcx.toBitVec = qwordAt A 5) (hdx : s.regs.rdx.toBitVec = q + 48#64)
    (hmA : s.dmem =⋆ Eq (A.At q) ⋆ RA) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 528 ∧ ∃ i, i < c ∧
          n ≤ (qwordAt A (6 + 6 * i)).toNat) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 22 ∧ ∀ i, i < c →
           (qwordAt A (6 + 6 * i)).toNat < n)))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 16⟩ := by
  refine tailrec_loop
    (onLoop := fun (k : Nat) st => st.pc = (onBlockProg n δt).toExecutable.addrOf 16 ∧
      Preserved s st.data ∧ st.data.regs.rax = s.regs.rax ∧
      st.data.regs.rcx.toBitVec.toNat = k ∧ 1 ≤ k ∧ k ≤ c ∧
      st.data.regs.rdx.toBitVec = q + BitVec.ofNat 64 (8 * (6 + 6 * (c - k))) ∧
      ∀ i, i < c - k → (qwordAt A (6 + 6 * i)).toNat < n)
    (onExit := fun _ st => Preserved s st.data ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 528 ∧ ∃ i, i < c ∧
          n ≤ (qwordAt A (6 + 6 * i)).toNat) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 22 ∧ ∀ i, i < c →
           (qwordAt A (6 + 6 * i)).toNat < n)))
    (· < ·) Nat.lt_wfRel.wf c ?_ ?_ (fun _ h => h)
  · exact ⟨rfl, Preserved.refl s, rfl, by rw [hcx, hc], hc1, Nat.le_refl c,
      by rw [hdx, Nat.sub_self], fun i hi => absurd hi (by omega)⟩
  · rintro k ⟨st, pc⟩ ⟨hpc, hk, hax', hcx', hk1, hkc, hdx', hsc⟩
    dsimp only at hpc hk hax' hcx' hdx'
    subst hpc
    refine eventually_weaken _ _ _ _ ?_
      (val_body n hn st A q RA (6 + 6 * (c - k)) (by omega) hAl (by rw [hax']; exact hax) hdx'
        (by rw [hk.2.2.2.1]; exact hmA))
    rintro ⟨st1, pc1⟩ ⟨hk1', hax1, (⟨hpc1, hge⟩ | ⟨hlt, hdx1, hcx1, hpc1⟩)⟩
    · exact .break ⟨hk.trans hk1', .inl ⟨hpc1, c - k, by omega, hge⟩⟩
    · dsimp only at hax1 hdx1 hcx1 hpc1
      have hsc' : ∀ i, i < c - k + 1 → (qwordAt A (6 + 6 * i)).toNat < n := by
        intro i hi
        by_cases h : i < c - k
        · exact hsc i h
        · have : i = c - k := by omega
          subst this
          omega
      have hdx3 : st1.regs.rdx.toBitVec = q + BitVec.ofNat 64 (8 * (6 + 6 * (c - k + 1))) := by
        rw [hdx1, hdx', BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
      have hcx3 : st1.regs.rcx.toBitVec.toNat = k - 1 := by
        rw [hcx1, BitVec.toNat_sub, hcx']
        have := st.regs.rcx.toBitVec.isLt
        simp only [show (1#64).toNat = 1 from rfl]
        omega
      by_cases hz : k = 1
      · have h0 : st.regs.rcx.toBitVec - 1#64 = 0#64 := by
          apply BitVec.eq_of_toNat_eq
          rw [← hcx1, hcx3, hz]; rfl
        rw [ite_eq_left h0] at hpc1
        exact .break ⟨hk.trans hk1', .inr ⟨hpc1, fun i hi => hsc' i (by omega)⟩⟩
      · have h0 : ¬ st.regs.rcx.toBitVec - 1#64 = 0#64 := by
          intro h
          have := congrArg BitVec.toNat h
          rw [← hcx1, hcx3] at this
          simp at this; omega
        rw [ite_eq_right h0] at hpc1
        refine .loop (k - 1) ⟨hpc1, hk.trans hk1', hax1.trans hax', hcx3, by omega,
          by omega, ?_, ?_⟩
          (by omega) (fun _ h => h)
        · rw [hdx3]; congr 3; omega
        · intro i hi; exact hsc' i (by omega)

omit [WellFormedLayout (onBlockProg n δt)] in
/-- The checks, as the quadwords the program compares. -/
private theorem argChecked_iff (A B : List UInt8) :
    ArgChecked n A B ↔
      (¬ HeadFails n A B ∧ ∀ i, i < (qwordAt A 5).toNat → (qwordAt A (6 + 6 * i)).toNat < n) := by
  have hcap : blockAttCapacity = 8 := rfl
  have hbc : blockCapacity = 16 := rfl
  constructor
  · rintro ⟨c1, c2, c3, c4, c5⟩
    refine ⟨?_, c5⟩
    rintro (h | h | h | h)
    · exact absurd c1 (Nat.not_le.2 h)
    · exact absurd c2 (Nat.not_lt.2 h)
    · exact c3 h
    · exact absurd c4 (Nat.not_lt.2 h)
  · rintro ⟨h, c5⟩
    exact ⟨Nat.le_of_not_lt fun h' => h (.inl h'), Nat.lt_of_not_le fun h' => h (.inr (.inl h')),
      fun h' => h (.inr (.inr (.inl h'))), Nat.lt_of_not_le fun h' => h (.inr (.inr (.inr h'))), c5⟩

/-- **The checks of the block procedure.** From the entry, with the pointer `p` to the concrete
state `B` in `rdi` and the pointer `q` to the block argument `A` in `rsi`, every execution in
kraken's semantics reaches the label `.LblockChecked` when the checks hold, and the label
`.LblockReject` when they do not. The memory, the stack pointer, the callee-saved registers and the
two pointers are then as they were at the entry (`Preserved`). -/
public theorem onBlock_checks (hn : n < 2 ^ 64) (s : MachineData) (A B : List UInt8)
    (p q : BitVec 64)
    (RA RB : Mem 64 → Prop) (hA : 8 * 54 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hB : 8 * 98 ≤ B.length) (hBl : B.length ≤ 2 ^ 64)
    (hdi : s.regs.rdi.toBitVec = p) (hsi : s.regs.rsi.toBitVec = q)
    (hmA : s.dmem =⋆ Eq (A.At q) ⋆ RA) (hmB : s.dmem =⋆ Eq (B.At p) ⋆ RB) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 22 ∧ ArgChecked n A B) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 528 ∧ ¬ ArgChecked n A B)))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 0⟩ := by
  simp only [argChecked_iff n A B]
  refine eventually_trans _ _ _ _ (head n hn s A B p q RA RB hA hAl hB hBl hdi hsi hmA hmB) ?_
  rintro ⟨s1, pc1⟩ ⟨hk1, (⟨hpc1, hf⟩ | ⟨hnf, hax1, hcx1, hdx1, hpc1⟩)⟩
  · exact .done _ ⟨hk1, .inr ⟨hpc1, fun h => h.1 hf⟩⟩
  · dsimp only at hk1 hax1 hcx1 hdx1 hpc1
    subst hpc1
    by_cases h0 : qwordAt A 5 = 0#64
    · rw [ite_eq_left h0]
      exact .done _ ⟨hk1, .inl ⟨rfl, hnf, fun i hi => by rw [h0] at hi; exact absurd hi (by simp)⟩⟩
    · rw [ite_eq_right h0]
      have hc8 : (qwordAt A 5).toNat ≤ 8 := by
        have : ¬ blockAttCapacity < (qwordAt A 5).toNat := fun h => hnf (.inl h)
        simp only [blockAttCapacity] at this; omega
      have hc1 : 1 ≤ (qwordAt A 5).toNat := by
        rcases Nat.eq_zero_or_pos (qwordAt A 5).toNat with h | h
        · exact absurd (BitVec.eq_of_toNat_eq (by rw [h]; rfl)) h0
        · exact h
      refine eventually_weaken _ _ _ _ ?_
        (val_loop n hn s1 A q RA _ rfl hc1 (by omega) hAl hax1 hcx1 hdx1
        (by rw [hk1.2.2.2.1]; exact hmA))
      rintro ⟨s2, pc2⟩ ⟨hk2, (⟨hpc2, i, hi, hge⟩ | ⟨hpc2, hall⟩)⟩
      · exact ⟨hk1.trans hk2, .inr ⟨hpc2, fun h => absurd (h.2 i hi) (by omega)⟩⟩
      · exact ⟨hk1.trans hk2, .inl ⟨hpc2, hnf, hall⟩⟩

/-- **The rejection of the block procedure.** From the label `.LblockReject`, every execution in
kraken's semantics returns to the caller with 0 in `rax`. The memory, the callee-saved registers
and `df` are as they were. -/
public theorem onBlock_rejects (s : MachineData) (ra : Int64) (X : Mem 64 → Prop)
    (hmem : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ X) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => st.pc = ra ∧ st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8 ∧
        st.data.df = s.df ∧
        SavedRegs s st.data ∧ st.data.dmem = s.dmem ∧ st.data.regs.rax.toBitVec = 0#64)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 528⟩ := by
  sym => kstep 2; tactic =>
  refine Eventually.done _ ⟨?_, ?_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · simp (config := { zetaDelta := true })

/-- Before the scan: the `root` and the `parent` of the argument go to `r9` and `r10`, and the scan
starts at the first block of the concrete state (to `.LblockScanned` when there are none). -/
private theorem scan_head (s : MachineData) (A B : List UInt8) (p q : BitVec 64)
    (RA RB : Mem 64 → Prop) (hA : 8 * 54 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hB : 8 * 98 ≤ B.length) (hBl : B.length ≤ 2 ^ 64)
    (hdi : s.regs.rdi.toBitVec = p) (hsi : s.regs.rsi.toBitVec = q)
    (hmA : s.dmem =⋆ Eq (A.At q) ⋆ RA) (hmB : s.dmem =⋆ Eq (B.At p) ⋆ RB) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧
        st.data.regs.r9.toBitVec = qwordAt A 0 ∧ st.data.regs.r10.toBitVec = qwordAt A 2 ∧
        st.data.regs.r11.toBitVec = 0#64 ∧ st.data.regs.rcx.toBitVec = qwordAt B 97 ∧
        st.data.regs.rdx.toBitVec = p + 816#64 ∧
        st.pc = (if qwordAt B 97 = 0#64 then (onBlockProg n δt).toExecutable.addrOf 39
          else (onBlockProg n δt).toExecutable.addrOf 30))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 22⟩ := by
  have same : ∀ (c d r9 r10 r11 : UInt64) (st : StatusFlags),
      Preserved s { s with
        regs := { s.regs with rcx := c, rdx := d, r9 := r9, r10 := r10, r11 := r11 },
          status := st } :=
    fun _ _ _ _ _ _ => ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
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
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      show BitVec.ofInt 64 (Int64.toInt 776) = 776#64 from rfl, BitVec.add_zero]
    rw [hdi]
    exact qword_sep 97 hmB (by omega) hBl
  case h_len => exact length_qword 97 (by omega)
  kstep 3
  tactic =>
  rename_i v0 a0 v1 a1
  have hv0 : v0 = 0#64 := by
    simp only [v0, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.xor_self]
  have hv1 : v1 = qwordAt B 97 := by
    simp only [v1, qwordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.and_self]
  have hdx : BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 s.regs.rdi.toNat).toInt +
      BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 816)) = p + 816#64 := by
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      show BitVec.ofInt 64 (Int64.toInt 816) = 816#64 from rfl, BitVec.add_zero]
    rw [hdi]
  by_cases h4 : qwordAt B 97 = 0#64
  · have hz : (v1 == BitVec.zero 64) = true := by rw [hv1, h4]; rfl
    simp only [hz, ↓reduceIte]
    exact Eventually.done _ ⟨same _ _ _ _ _ _, rfl, rfl, hv0, rfl, hdx, (ite_eq_left h4).symm⟩
  · have hz : (v1 == BitVec.zero 64) = false := by rw [hv1]; simpa using h4
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact Eventually.done _ ⟨same _ _ _ _ _ _, rfl, rfl, hv0, rfl, hdx, (ite_eq_right h4).symm⟩

/-- One block of the scan: its root is compared with the `root` and with the `parent` of the
argument. -/
private theorem scan_body (s : MachineData) (B : List UInt8) (p : BitVec 64) (RB : Mem 64 → Prop)
    (j : Nat) (hj : 8 * j + 8 ≤ B.length) (hBl : B.length ≤ 2 ^ 64)
    (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * j))
    (hmB : s.dmem =⋆ Eq (B.At p) ⋆ RB) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧ st.data.regs.r9 = s.regs.r9 ∧ st.data.regs.r10 = s.regs.r10 ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 528 ∧ qwordAt B j = s.regs.r9.toBitVec) ∨
         (¬ qwordAt B j = s.regs.r9.toBitVec ∧
          st.data.regs.rdx.toBitVec = s.regs.rdx.toBitVec + 393336#64 ∧
          st.data.regs.rcx.toBitVec = s.regs.rcx.toBitVec - 1#64 ∧
          st.data.regs.r8.toBitVec = (if qwordAt B j = s.regs.r10.toBitVec then s.regs.rdx.toBitVec
            else s.regs.r8.toBitVec) ∧
          st.data.regs.r11.toBitVec = (if qwordAt B j = s.regs.r10.toBitVec then s.regs.rcx.toBitVec
            else s.regs.r11.toBitVec) ∧
          st.pc = (if s.regs.rcx.toBitVec - 1#64 = 0#64
            then (onBlockProg n δt).toExecutable.addrOf 39
            else (onBlockProg n δt).toExecutable.addrOf 30))))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 30⟩ := by
  have same : ∀ (c d r8 r11 : UInt64) (st : StatusFlags),
      Preserved s { s with
        regs := { s.regs with rcx := c, rdx := d, r8 := r8, r11 := r11 }, status := st } :=
    fun _ _ _ _ _ => ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
    rw [hdx]
    exact qword_sep j hmB hj hBl
  case h_len => exact length_qword j hj
  kstep 1
  tactic =>
  rename_i v0 st0
  have hv0 : (v0 == BitVec.zero 64) = decide (qwordAt B j = s.regs.r9.toBitVec) := by
    rw [← sub_beq_zero]; rfl
  by_cases e0 : qwordAt B j = s.regs.r9.toBitVec
  · have hz : (v0 == BitVec.zero 64) = true := by rw [hv0]; exact decide_eq_true e0
    simp only [hz, ↓reduceIte]
    exact Eventually.done _ ⟨same _ _ _ _ _, rfl, rfl, .inl ⟨rfl, e0⟩⟩
  · have hz : (v0 == BitVec.zero 64) = false := by rw [hv0]; exact decide_eq_false e0
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    clear hv0 hz
    clear_value v0 st0
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
        BitVec.ofInt_ofNat,
        show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
      rw [hdx]
      exact qword_sep j hmB hj hBl
    case h_len => exact length_qword j hj
    kstep 2
    tactic =>
    rename_i v1 st1 w8 w11
    have hv1 : (v1 == BitVec.zero 64) = decide (qwordAt B j = s.regs.r10.toBitVec) := by
      rw [← sub_beq_zero]; rfl
    have hw8 : w8 = if qwordAt B j = s.regs.r10.toBitVec then s.regs.rdx.toBitVec
        else s.regs.r8.toBitVec := by
      simp only [w8, hv1, decide_eq_true_eq, Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
    have hw11 : w11 = if qwordAt B j = s.regs.r10.toBitVec then s.regs.rcx.toBitVec
        else s.regs.r11.toBitVec := by
      simp only [w11, hv1, decide_eq_true_eq, Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
    clear hv1
    clear_value w8 w11 st1 v1
    sym =>
    kstep 3
    tactic =>
    rename_i k' st2 a' st3
    have hk : k' = s.regs.rdx.toBitVec + 393336#64 := by
      simp only [k', Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact BitVec.add_comm _ _
    have ha : a' = s.regs.rcx.toBitVec - 1#64 := by
      simp only [a', Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
    by_cases h0 : s.regs.rcx.toBitVec - 1#64 = 0#64
    · have hz : (!a' == BitVec.zero 64) = false := by rw [ha, h0]; rfl
      simp only [hz, Bool.false_eq_true, ↓reduceIte]
      exact Eventually.done _ ⟨same _ _ _ _ _, rfl, rfl,
        .inr ⟨e0, hk, ha, hw8, hw11, (ite_eq_left h0).symm⟩⟩
    · have hz : (!a' == BitVec.zero 64) = true := by rw [ha]; simpa using h0
      simp only [hz, ↓reduceIte]
      exact Eventually.done _ ⟨same _ _ _ _ _, rfl, rfl,
        .inr ⟨e0, hk, ha, hw8, hw11, (ite_eq_right h0).symm⟩⟩

/-- What the scan has found among the first `m` blocks of the concrete state `B` at `p`, for the
parent `x`: either no block with the root `x`, and `r11` is 0; or one, with the pointer to it in
`r8`, and `r11` is not 0. -/
private def Found (B : List UInt8) (p x : BitVec 64) (m : Nat) (st : MachineData) : Prop :=
  (st.regs.r11.toBitVec = 0#64 ∧ ∀ i, i < m → qwordAt B (blockAt i) ≠ x) ∨
  (st.regs.r11.toBitVec ≠ 0#64 ∧ ∃ i, i < m ∧ qwordAt B (blockAt i) = x ∧
    st.regs.r8.toBitVec = p + BitVec.ofNat 64 (8 * blockAt i))

/-- The scan of the blocks, with at least one block to look at. -/
private theorem scan_loop (s : MachineData) (B : List UInt8) (p : BitVec 64) (RB : Mem 64 → Prop)
    (c : Nat) (hc : (qwordAt B 97).toNat = c) (hc1 : 1 ≤ c) (hB : 8 * (102 + 49167 * c) ≤ B.length)
    (hBl : B.length ≤ 2 ^ 64) (h11 : s.regs.r11.toBitVec = 0#64)
    (hcx : s.regs.rcx.toBitVec = qwordAt B 97) (hdx : s.regs.rdx.toBitVec = p + 816#64)
    (hmB : s.dmem =⋆ Eq (B.At p) ⋆ RB) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 528 ∧
            ∃ i, i < c ∧ qwordAt B (blockAt i) = s.regs.r9.toBitVec) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 39 ∧
            (∀ i, i < c → qwordAt B (blockAt i) ≠ s.regs.r9.toBitVec) ∧
            Found B p s.regs.r10.toBitVec c st.data ∧
            st.data.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * blockAt c))))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 30⟩ := by
  refine tailrec_loop
    (onLoop := fun (k : Nat) st => st.pc = (onBlockProg n δt).toExecutable.addrOf 30 ∧
      Preserved s st.data ∧ st.data.regs.r9 = s.regs.r9 ∧ st.data.regs.r10 = s.regs.r10 ∧
      st.data.regs.rcx.toBitVec.toNat = k ∧ 1 ≤ k ∧ k ≤ c ∧
      st.data.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * blockAt (c - k)) ∧
      (∀ i, i < c - k → qwordAt B (blockAt i) ≠ s.regs.r9.toBitVec) ∧
      Found B p s.regs.r10.toBitVec (c - k) st.data)
    (onExit := fun _ st => Preserved s st.data ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 528 ∧
            ∃ i, i < c ∧ qwordAt B (blockAt i) = s.regs.r9.toBitVec) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 39 ∧
            (∀ i, i < c → qwordAt B (blockAt i) ≠ s.regs.r9.toBitVec) ∧
            Found B p s.regs.r10.toBitVec c st.data ∧
            st.data.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * blockAt c))))
    (· < ·) Nat.lt_wfRel.wf c ?_ ?_ (fun _ h => h)
  · exact ⟨rfl, Preserved.refl s, rfl, rfl, by rw [hcx, hc], hc1, Nat.le_refl c,
      by rw [hdx, Nat.sub_self]; rfl, fun i hi => absurd hi (by omega),
      .inl ⟨h11, fun i hi => absurd hi (by omega)⟩⟩
  · rintro k ⟨st, pc⟩ ⟨hpc, hk, h9, h10, hcx', hk1, hkc, hdx', hsc, hf⟩
    dsimp only at hpc hk h9 h10 hcx' hdx' hf
    subst hpc
    have hat := blockAt_eq (c - k)
    refine eventually_weaken _ _ _ _ ?_
      (scan_body n st B p RB (blockAt (c - k)) (by omega) hBl hdx' (by rw [hk.2.2.2.1]; exact hmB))
    rintro ⟨st1, pc1⟩ ⟨hk1', h91, h101, (⟨hpc1, heq⟩ | ⟨hne, hdx1, hcx1, h81, h111, hpc1⟩)⟩
    · exact .break ⟨hk.trans hk1', .inl ⟨hpc1, c - k, by omega, by rw [heq, h9]⟩⟩
    · dsimp only at h91 h101 hdx1 hcx1 h81 h111 hpc1
      rw [h9] at hne
      rw [h10] at h81 h111
      have hsc' : ∀ i, i < c - k + 1 → qwordAt B (blockAt i) ≠ s.regs.r9.toBitVec := by
        intro i hi
        by_cases h : i < c - k
        · exact hsc i h
        · have : i = c - k := by omega
          subst this
          exact hne
      have hf' : Found B p s.regs.r10.toBitVec (c - k + 1) st1 := by
        by_cases e : qwordAt B (blockAt (c - k)) = s.regs.r10.toBitVec
        · rw [ite_eq_left e] at h81 h111
          refine .inr ⟨?_, c - k, by omega, e, by rw [h81, hdx']⟩
          rw [h111]
          intro h
          have := congrArg BitVec.toNat h
          rw [hcx'] at this
          simp at this; omega
        · rw [ite_eq_right e] at h81 h111
          rcases hf with ⟨hz, hall⟩ | ⟨hnz, i, hi, hx, h8⟩
          · refine .inl ⟨by rw [h111]; exact hz, fun i hi => ?_⟩
            by_cases h : i < c - k
            · exact hall i h
            · have : i = c - k := by omega
              subst this
              exact e
          · exact .inr ⟨by rw [h111]; exact hnz, i, by omega, hx, by rw [h81]; exact h8⟩
      have hdx3 : st1.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * blockAt (c - k + 1)) := by
        rw [hdx1, hdx', BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
      have hcx3 : st1.regs.rcx.toBitVec.toNat = k - 1 := by
        rw [hcx1, BitVec.toNat_sub, hcx']
        have := st.regs.rcx.toBitVec.isLt
        simp only [show (1#64).toNat = 1 from rfl]
        omega
      by_cases hz : k = 1
      · have h0 : st.regs.rcx.toBitVec - 1#64 = 0#64 := by
          apply BitVec.eq_of_toNat_eq
          rw [← hcx1, hcx3, hz]; rfl
        rw [ite_eq_left h0] at hpc1
        have hck : c - k + 1 = c := by omega
        rw [hck] at hsc' hf' hdx3
        exact .break ⟨hk.trans hk1', .inr ⟨hpc1, hsc', hf', hdx3⟩⟩
      · have h0 : ¬ st.regs.rcx.toBitVec - 1#64 = 0#64 := by
          intro h
          have := congrArg BitVec.toNat h
          rw [← hcx1, hcx3] at this
          simp at this; omega
        rw [ite_eq_right h0] at hpc1
        have hck : c - (k - 1) = c - k + 1 := by omega
        refine .loop (k - 1) ⟨hpc1, hk.trans hk1', h91.trans h9, h101.trans h10, hcx3, by omega,
          by omega, ?_, ?_, ?_⟩
          (by omega) (fun _ h => h)
        · rw [hdx3, hck]
        · rw [hck]; exact hsc'
        · rw [hck]; exact hf'

/-- After the scan: the argument is rejected when no block with the root `parent` was found. -/
private theorem scan_tail (s : MachineData) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.pc = (if s.regs.r11.toBitVec = 0#64 then (onBlockProg n δt).toExecutable.addrOf 528
          else (onBlockProg n δt).toExecutable.addrOf 42))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 39⟩ := by
  have same : ∀ st : StatusFlags, Preserved s { s with status := st } :=
    fun _ => ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  sym =>
  kstep 2
  tactic =>
  rename_i v a
  have hv : v = s.regs.r11.toBitVec := by
    simp only [v, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.and_self]
  by_cases h : s.regs.r11.toBitVec = 0#64
  · have hz : (v == BitVec.zero 64) = true := by rw [hv, h]; rfl
    simp only [hz, ↓reduceIte]
    exact Eventually.done _ ⟨same _, rfl, rfl, (ite_eq_left h).symm⟩
  · have hz : (v == BitVec.zero 64) = false := by rw [hv]; simpa using h
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact Eventually.done _ ⟨same _, rfl, rfl, (ite_eq_right h).symm⟩

/-- **The scan of the block procedure.** From the label `.LblockChecked`, with the pointer `p` to
the concrete state `B` in `rdi` and the pointer `q` to the block argument `A` in `rsi`, every
execution in kraken's semantics reaches the label `.LblockFound` when no block of the concrete state
has the `root` of the argument and one has the root `parent`, with the pointer to that block in
`r8`; and the label `.LblockReject` otherwise. The memory, the stack pointer, the callee-saved
registers and the two pointers are then as they were (`Preserved`). -/
public theorem onBlock_scan (s : MachineData) (A B : List UInt8) (p q : BitVec 64)
    (RA RB : Mem 64 → Prop) (hA : 8 * 54 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hB : 8 * stateQwords ≤ B.length) (hBl : B.length ≤ 2 ^ 64) (hc : blockCount B ≤ blockCapacity)
    (hdi : s.regs.rdi.toBitVec = p) (hsi : s.regs.rsi.toBitVec = q)
    (hmA : s.dmem =⋆ Eq (A.At q) ⋆ RA) (hmB : s.dmem =⋆ Eq (B.At p) ⋆ RB) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 42 ∧ RootFresh A B ∧
            (∃ i, ParentFound A B i ∧ st.data.regs.r8.toBitVec = p + BitVec.ofNat 64
              (8 * blockAt i)) ∧
            st.data.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * blockAt (blockCount B))) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 528 ∧
           ¬ (RootFresh A B ∧ ∃ i, ParentFound A B i))))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 22⟩ := by
  have hrq : stateQwords = 788864 := rfl
  have hbc : blockCapacity = 16 := rfl
  have hcnt : blockCount B = (qwordAt B 97).toNat := rfl
  refine eventually_trans _ _ _ _
    (scan_head n s A B p q RA RB hA hAl (by omega) hBl hdi hsi hmA hmB) ?_
  rintro ⟨s1, pc1⟩ ⟨hk1, h9, h10, h11, hcx, hdx, hpc1⟩
  dsimp only at hk1 h9 h10 h11 hcx hdx hpc1
  subst hpc1
  have hmB1 : s1.dmem =⋆ Eq (B.At p) ⋆ RB := by rw [hk1.2.2.2.1]; exact hmB
  -- what the scan leaves at `.LblockScanned`, then the last test
  have tail : ∀ s2 : MachineData, Preserved s1 s2 →
      (∀ i, i < blockCount B → qwordAt B (blockAt i) ≠ qwordAt A 0) →
      Found B p (qwordAt A 2) (blockCount B) s2 →
      s2.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * blockAt (blockCount B)) →
      Eventually (step1 (onBlockProg n δt).toExecutable)
        (fun st => Preserved s st.data ∧
          ((st.pc = (onBlockProg n δt).toExecutable.addrOf 42 ∧ RootFresh A B ∧
              (∃ i, ParentFound A B i ∧ st.data.regs.r8.toBitVec = p + BitVec.ofNat 64
                (8 * blockAt i)) ∧
              st.data.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * blockAt (blockCount B))) ∨
           (st.pc = (onBlockProg n δt).toExecutable.addrOf 528 ∧
             ¬ (RootFresh A B ∧ ∃ i, ParentFound A B i))))
        ⟨s2, (onBlockProg n δt).toExecutable.addrOf 39⟩ := by
    intro s2 hk2 hfresh hf hdx2
    refine eventually_weaken _ _ _ _ ?_ (scan_tail n s2)
    rintro ⟨s3, pc3⟩ ⟨hk3, h8, hdx3, hpc3⟩
    dsimp only at hk3 h8 hdx3 hpc3
    refine ⟨(hk1.trans hk2).trans hk3, ?_⟩
    rcases hf with ⟨hz, hall⟩ | ⟨hnz, i, hi, hx, hr8⟩
    · rw [ite_eq_left hz] at hpc3
      exact .inr ⟨hpc3, fun ⟨_, i, hi, hx⟩ => hall i hi hx⟩
    · rw [ite_eq_right hnz] at hpc3
      exact .inl ⟨hpc3, hfresh, ⟨i, ⟨hi, hx⟩, by rw [h8]; exact hr8⟩, by rw [hdx3]; exact hdx2⟩
  by_cases h0 : qwordAt B 97 = 0#64
  · rw [ite_eq_left h0]
    have hz : blockCount B = 0 := by rw [hcnt, h0]; rfl
    refine tail s1 (Preserved.refl s1) (fun i hi => absurd hi (by omega))
      (.inl ⟨h11, fun i hi => absurd hi (by omega)⟩) (by rw [hdx, hz]; rfl)
  · rw [ite_eq_right h0]
    have hc1 : 1 ≤ (qwordAt B 97).toNat := by
      rcases Nat.eq_zero_or_pos (qwordAt B 97).toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [h]; rfl)) h0
      · exact h
    refine eventually_trans _ _ _ _
      (scan_loop n s1 B p RB _ rfl hc1 (by omega) hBl h11 hcx hdx hmB1) ?_
    rintro ⟨s2, pc2⟩ ⟨hk2, (⟨hpc2, i, hi, hx⟩ | ⟨hpc2, hfresh, hf, hdx2⟩)⟩
    · dsimp only at hpc2
      subst hpc2
      rw [h9] at hx
      exact .done _ ⟨hk1.trans hk2, .inr ⟨rfl, fun ⟨hfr, _⟩ => hfr i hi hx⟩⟩
    · dsimp only at hpc2
      subst hpc2
      rw [h9] at hfresh
      rw [h10] at hf
      exact tail s2 hk2 hfresh hf hdx2

/-- Before the walk: the root of `F` goes to `r9`, the `parent` of the argument to `r10`, and the
number of blocks to `rcx`. -/
private theorem anc_head (s : MachineData) (A B : List UInt8) (p q : BitVec 64)
    (RA RB : Mem 64 → Prop) (hA : 8 * 54 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hB : 8 * 99 ≤ B.length) (hBl : B.length ≤ 2 ^ 64)
    (hdi : s.regs.rdi.toBitVec = p) (hsi : s.regs.rsi.toBitVec = q)
    (hmA : s.dmem =⋆ Eq (A.At q) ⋆ RA) (hmB : s.dmem =⋆ Eq (B.At p) ⋆ RB) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.r9.toBitVec = qwordAt B 98 ∧ st.data.regs.r10.toBitVec = qwordAt A 2 ∧
        st.data.regs.rcx.toBitVec = qwordAt B 97 ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 46)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 42⟩ := by
  have same : ∀ (c r9 r10 : UInt64),
      Preserved s { s with regs := { s.regs with rcx := c, r9 := r9, r10 := r10 } } :=
    fun _ _ _ => ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      show BitVec.ofInt 64 (Int64.toInt 784) = 784#64 from rfl, BitVec.add_zero]
    rw [hdi]
    exact qword_sep 98 hmB (by omega) hBl
  case h_len => exact length_qword 98 (by omega)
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
  kstep 0
  tactic =>
  exact Eventually.done _ ⟨same _ _ _, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- One block of the walk, up to the count: the block before, at the quadword `j` of the concrete
state, is compared with the root looked for. -/
private theorem anc_look (s : MachineData) (B : List UInt8) (p : BitVec 64) (RB : Mem 64 → Prop)
    (j : Nat) (hj : 8 * (j + 2) + 8 ≤ B.length) (hBl : B.length ≤ 2 ^ 64)
    (hdx : s.regs.rdx.toBitVec - 393336#64 = p + BitVec.ofNat 64 (8 * j))
    (hmB : s.dmem =⋆ Eq (B.At p) ⋆ RB) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.r9 = s.regs.r9 ∧
        st.data.regs.rcx = s.regs.rcx ∧
        st.data.regs.rdx.toBitVec = s.regs.rdx.toBitVec - 393336#64 ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 59 ∧ qwordAt B j = s.regs.r10.toBitVec ∧
            s.regs.r10.toBitVec = s.regs.r9.toBitVec) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 528 ∧ qwordAt B j = s.regs.r10.toBitVec ∧
            s.regs.r10.toBitVec ≠ s.regs.r9.toBitVec ∧ qwordAt B (j + 1) = 0#64) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 55 ∧
            ((qwordAt B j ≠ s.regs.r10.toBitVec ∧ st.data.regs.r10 = s.regs.r10) ∨
             (qwordAt B j = s.regs.r10.toBitVec ∧ s.regs.r10.toBitVec ≠ s.regs.r9.toBitVec ∧
              qwordAt B (j + 1) ≠ 0#64 ∧ st.data.regs.r10.toBitVec = qwordAt B (j + 2))))))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 46⟩ := by
  have same : ∀ (d r10 : UInt64) (st : StatusFlags),
      Preserved s { s with regs := { s.regs with rdx := d, r10 := r10 }, status := st } :=
    fun _ _ _ => ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  sym =>
  kstep 1
  tactic =>
  rename_i k' st0
  have hk0 : k' = s.regs.rdx.toBitVec - 393336#64 := by
    simp only [k', Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hk : k' = p + BitVec.ofNat 64 (8 * j) := hk0.trans hdx
  clear_value k' st0
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hk]
    exact qword_sep j hmB (by omega) hBl
  case h_len => exact length_qword j (by omega)
  kstep 1
  tactic =>
  rename_i v0 st1
  have hv0 : (v0 == BitVec.zero 64) = decide (qwordAt B j = s.regs.r10.toBitVec) := by
    rw [← sub_beq_zero]; rfl
  by_cases e0 : qwordAt B j = s.regs.r10.toBitVec
  · have hz : (!v0 == BitVec.zero 64) = false := by rw [hv0, decide_eq_true e0]; rfl
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    clear hv0 hz
    clear_value v0 st1
    sym =>
    kstep 2
    tactic =>
    rename_i v1 st2
    have hv1 : (v1 == BitVec.zero 64) = decide (s.regs.r10.toBitVec = s.regs.r9.toBitVec) := by
      rw [← sub_beq_zero]
      simp only [v1, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    by_cases e1 : s.regs.r10.toBitVec = s.regs.r9.toBitVec
    · have hz : (v1 == BitVec.zero 64) = true := by rw [hv1]; exact decide_eq_true e1
      simp only [hz, ↓reduceIte]
      exact Eventually.done _ ⟨same _ _ _, rfl, rfl, rfl, hk0, .inl ⟨rfl, e0, e1⟩⟩
    · have hz : (v1 == BitVec.zero 64) = false := by rw [hv1]; exact decide_eq_false e1
      simp only [hz, Bool.false_eq_true, ↓reduceIte]
      clear hv1 hz
      clear_value v1 st2
      have hadd1 : p + BitVec.ofNat 64 (8 * j) + 8#64 = p + BitVec.ofNat 64 (8 * (j + 1)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]
      have hadd2 : p + BitVec.ofNat 64 (8 * j) + 16#64 = p + BitVec.ofNat 64 (8 * (j + 2)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
      sym =>
      kstep 1
      case h_mem => tactic =>
        simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
          BitVec.ofInt_ofNat,
          show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl, BitVec.add_zero]
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hk, hadd1]
        exact qword_sep (j + 1) hmB (by omega) hBl
      case h_len => exact length_qword (j + 1) (by omega)
      kstep 1
      tactic =>
      rename_i v2 st3
      have hv2 : (v2 == BitVec.zero 64) = decide (qwordAt B (j + 1) = 0#64) := by
        rw [← sub_beq_zero]; rfl
      by_cases z : qwordAt B (j + 1) = 0#64
      · have hz : (v2 == BitVec.zero 64) = true := by rw [hv2]; exact decide_eq_true z
        simp only [hz, ↓reduceIte]
        exact Eventually.done _ ⟨same _ _ _, rfl, rfl, rfl, hk0, .inr (.inl ⟨rfl, e0, e1, z⟩)⟩
      · have hz : (v2 == BitVec.zero 64) = false := by rw [hv2]; exact decide_eq_false z
        simp only [hz, Bool.false_eq_true, ↓reduceIte]
        clear hv2 hz
        clear_value v2 st3
        sym =>
        kstep 1
        case h_mem => tactic =>
          simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
            BitVec.ofInt_ofNat,
            show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl, BitVec.add_zero]
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hk, hadd2]
          exact qword_sep (j + 2) hmB (by omega) hBl
        case h_len => exact length_qword (j + 2) (by omega)
        kstep 0
        tactic =>
        exact Eventually.done _ ⟨same _ _ _, rfl, rfl, rfl, hk0,
          .inr (.inr ⟨rfl, .inr ⟨e0, e1, z, rfl⟩⟩)⟩
  · have hz : (!v0 == BitVec.zero 64) = true := by rw [hv0, decide_eq_false e0]; rfl
    simp only [hz, ↓reduceIte]
    exact Eventually.done _ ⟨same _ _ _, rfl, rfl, rfl, hk0, .inr (.inr ⟨rfl, .inl ⟨e0, rfl⟩⟩)⟩

/-- The end of one turn of the walk: one block fewer is left, and the walk goes on while that is
not 0. -/
private theorem anc_next (s : MachineData) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.r9 = s.regs.r9 ∧
        st.data.regs.r10 = s.regs.r10 ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.rcx.toBitVec = s.regs.rcx.toBitVec - 1#64 ∧
        st.pc = (if s.regs.rcx.toBitVec - 1#64 = 0#64 then (onBlockProg n δt).toExecutable.addrOf 58
          else (onBlockProg n δt).toExecutable.addrOf 46))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 55⟩ := by
  have same : ∀ (c : UInt64) (st : StatusFlags),
      Preserved s { s with regs := { s.regs with rcx := c }, status := st } :=
    fun _ _ => ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  sym =>
  kstep 2
  tactic =>
  rename_i a' st1
  have ha : a' = s.regs.rcx.toBitVec - 1#64 := by
    simp only [a', Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  by_cases h0 : s.regs.rcx.toBitVec - 1#64 = 0#64
  · have hz : (!a' == BitVec.zero 64) = false := by rw [ha, h0]; rfl
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact Eventually.done _ ⟨same _ _, rfl, rfl, rfl, rfl, ha, (ite_eq_left h0).symm⟩
  · have hz : (!a' == BitVec.zero 64) = true := by rw [ha]; simpa using h0
    simp only [hz, ↓reduceIte]
    exact Eventually.done _ ⟨same _ _, rfl, rfl, rfl, rfl, ha, (ite_eq_right h0).symm⟩

/-- After the walk has gone over every block: the jump to the rejection. -/
private theorem anc_jmp (s : MachineData) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 528)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 58⟩ := by
  sym =>
  kstep 1
  tactic =>
  exact Eventually.done _ ⟨Preserved.refl s, rfl, rfl⟩

/-- The walk up the tree, with at least one block to look at: ancestry in the tree of the first
`c` blocks, of the root in `r9` for the root in `r10`. -/
private theorem anc_loop (s : MachineData) (B : List UInt8) (p : BitVec 64) (RB : Mem 64 → Prop)
    (c : Nat) (hc1 : 1 ≤ c) (hB : 8 * (102 + 49167 * c) ≤ B.length) (hBl : B.length ≤ 2 ^ 64)
    (hcx : s.regs.rcx.toBitVec.toNat = c)
    (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * blockAt c))
    (hmB : s.dmem =⋆ Eq (B.At p) ⋆ RB) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 59 ∧
            anc (treeTo B c) s.regs.r9.toBitVec.toNat s.regs.r10.toBitVec.toNat = true) ∨
         ((st.pc = (onBlockProg n δt).toExecutable.addrOf 528 ∨
             st.pc = (onBlockProg n δt).toExecutable.addrOf 58) ∧
            anc (treeTo B c) s.regs.r9.toBitVec.toNat s.regs.r10.toBitVec.toNat = false)))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 46⟩ := by
  refine tailrec_loop
    (onLoop := fun (k : Nat) st => st.pc = (onBlockProg n δt).toExecutable.addrOf 46 ∧
      Preserved s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.r9 = s.regs.r9 ∧
      st.data.regs.rcx.toBitVec.toNat = k ∧ 1 ≤ k ∧ k ≤ c ∧
      st.data.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * blockAt k) ∧
      anc (treeTo B k) s.regs.r9.toBitVec.toNat st.data.regs.r10.toBitVec.toNat =
        anc (treeTo B c) s.regs.r9.toBitVec.toNat s.regs.r10.toBitVec.toNat)
    (onExit := fun _ st => Preserved s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 59 ∧
            anc (treeTo B c) s.regs.r9.toBitVec.toNat s.regs.r10.toBitVec.toNat = true) ∨
         ((st.pc = (onBlockProg n δt).toExecutable.addrOf 528 ∨
             st.pc = (onBlockProg n δt).toExecutable.addrOf 58) ∧
            anc (treeTo B c) s.regs.r9.toBitVec.toNat s.regs.r10.toBitVec.toNat = false)))
    (· < ·) Nat.lt_wfRel.wf c ?_ ?_ (fun _ h => h)
  · exact ⟨rfl, Preserved.refl s, rfl, rfl, hcx, hc1, Nat.le_refl c, hdx, rfl⟩
  · rintro k ⟨st, pc⟩ ⟨hpc, hk, h8, h9, hcx', hk1, hkc, hdx', hR⟩
    dsimp only at hpc hk h8 h9 hcx' hdx' hR
    subst hpc
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hat : blockAt (m + 1) = blockAt m + 49167 := by rw [blockAt_eq, blockAt_eq]; omega
    have hatm := blockAt_eq m
    have hsub : st.regs.rdx.toBitVec - 393336#64 = p + BitVec.ofNat 64 (8 * blockAt m) := by
      rw [hdx', hat, Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc]
      exact BitVec.add_sub_cancel _ _
    rw [anc_treeTo_succ] at hR
    refine eventually_trans _ _ _ _
      (anc_look n st B p RB (blockAt m) (by omega) hBl hsub (by rw [hk.2.2.2.1]; exact hmB)) ?_
    rintro ⟨st1, pc1⟩ ⟨hk1', h81, h91, hcx1, hdx1,
      (⟨hpc1, e0, e1⟩ | ⟨hpc1, e0, e1, z⟩ | ⟨hpc1, hcase⟩)⟩
    · rw [h9] at e1
      rw [ite_eq_left e0, ite_eq_left e1] at hR
      exact .done _ (.break ⟨hk.trans hk1', h81.trans h8, .inl ⟨hpc1, hR.symm⟩⟩)
    · rw [h9] at e1
      rw [ite_eq_left e0, ite_eq_right e1, ite_eq_left z] at hR
      exact .done _ (.break ⟨hk.trans hk1', h81.trans h8, .inr ⟨.inl hpc1, hR.symm⟩⟩)
    · dsimp only at h81 h91 hcx1 hdx1 hpc1 hcase
      subst hpc1
      have hR1 : anc (treeTo B m) s.regs.r9.toBitVec.toNat st1.regs.r10.toBitVec.toNat =
          anc (treeTo B c) s.regs.r9.toBitVec.toNat s.regs.r10.toBitVec.toNat := by
        rcases hcase with ⟨e0, h10⟩ | ⟨e0, e1, z, h10⟩
        · rw [ite_eq_right e0] at hR
          rw [h10]; exact hR
        · rw [h9] at e1
          rw [ite_eq_left e0, ite_eq_right e1, ite_eq_right z] at hR
          rw [h10]; exact hR
      refine eventually_weaken _ _ _ _ ?_ (anc_next n st1)
      rintro ⟨st2, pc2⟩ ⟨hk2, h82, h92, h102, hdx2, hcx2, hpc2⟩
      dsimp only at hk2 h82 h92 h102 hdx2 hcx2 hpc2
      have hlt := st.regs.rcx.toBitVec.isLt
      rw [hcx'] at hlt
      have hcx3 : st2.regs.rcx.toBitVec.toNat = m := by
        rw [hcx2, hcx1, BitVec.toNat_sub, hcx']
        simp only [show (1#64).toNat = 1 from rfl]
        omega
      by_cases hz : m = 0
      · have h0 : st1.regs.rcx.toBitVec - 1#64 = 0#64 := by
          apply BitVec.eq_of_toNat_eq
          rw [← hcx2, hcx3, hz]; rfl
        rw [ite_eq_left h0] at hpc2
        subst hz
        exact .break ⟨(hk.trans hk1').trans hk2, (h82.trans h81).trans h8,
          .inr ⟨.inr hpc2, hR1.symm.trans rfl⟩⟩
      · have h0 : ¬ st1.regs.rcx.toBitVec - 1#64 = 0#64 := by
          intro h
          have := congrArg BitVec.toNat h
          rw [← hcx2, hcx3] at this
          simp at this; omega
        rw [ite_eq_right h0] at hpc2
        refine .loop m ⟨hpc2, (hk.trans hk1').trans hk2, (h82.trans h81).trans h8,
          (h92.trans h91).trans h9,
          hcx3, by omega, by omega, ?_, ?_⟩ (by omega) (fun _ h => h)
        · rw [hdx2, hdx1, hsub]
        · rw [h102]; exact hR1

/-- **The walk of the block procedure.** From the label `.LblockFound`, with the pointer `p` to the
concrete state `B` in `rdi`, the pointer `q` to the block argument `A` in `rsi`, and the pointer
past the last block of the concrete state in `rdx`, every execution in kraken's semantics reaches
the label `.LblockAncestor` when the block with the root of `F` is the block with the root `parent`
of the argument or one of its ancestors in the tree of the concrete state, and the label
`.LblockReject` when it is not. The memory, the stack pointer, the callee-saved registers, the two
pointers (`Preserved`) and `r8` are then as they were. -/
public theorem onBlock_anc (s : MachineData) (A B : List UInt8) (p q : BitVec 64)
    (RA RB : Mem 64 → Prop) (hA : 8 * 54 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hB : 8 * stateQwords ≤ B.length) (hBl : B.length ≤ 2 ^ 64) (hc : blockCount B ≤ blockCapacity)
    (hc1 : 1 ≤ blockCount B) (hdi : s.regs.rdi.toBitVec = p) (hsi : s.regs.rsi.toBitVec = q)
    (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * blockAt (blockCount B)))
    (hmA : s.dmem =⋆ Eq (A.At q) ⋆ RA) (hmB : s.dmem =⋆ Eq (B.At p) ⋆ RB) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 59 ∧
            anc (tree B) (rootF B) (qwordAt A 2).toNat = true) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 528 ∧
            anc (tree B) (rootF B) (qwordAt A 2).toNat = false)))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 42⟩ := by
  have hrq : stateQwords = 788864 := rfl
  have hbc : blockCapacity = 16 := rfl
  refine eventually_trans _ _ _ _
    (anc_head n s A B p q RA RB hA hAl (by omega) hBl hdi hsi hmA hmB) ?_
  rintro ⟨s1, pc1⟩ ⟨hk1, h8, hdx1, h9, h10, hcx, hpc1⟩
  dsimp only at hk1 h8 hdx1 h9 h10 hcx hpc1
  subst hpc1
  refine eventually_trans _ _ _ _
    (anc_loop n s1 B p RB (blockCount B) hc1 (by omega) hBl (by rw [hcx]; rfl)
      (by rw [hdx1]; exact hdx)
      (by rw [hk1.2.2.2.1]; exact hmB)) ?_
  rintro ⟨s2, pc2⟩ ⟨hk2, h82, hres⟩
  dsimp only at hk2 h82 hres
  rw [h9, h10, treeTo_blockCount] at hres
  rcases hres with ⟨hpc2, ht⟩ | ⟨hpc2 | hpc2, hf⟩
  · exact .done _ ⟨hk1.trans hk2, h82.trans h8, .inl ⟨hpc2, ht⟩⟩
  · exact .done _ ⟨hk1.trans hk2, h82.trans h8, .inr ⟨hpc2, hf⟩⟩
  · subst hpc2
    refine eventually_weaken _ _ _ _ ?_ (anc_jmp n s2)
    rintro ⟨s3, pc3⟩ ⟨hk3, h83, hpc3⟩
    exact ⟨(hk1.trans hk2).trans hk3, (h83.trans h82).trans h8, .inr ⟨hpc3, hf⟩⟩

/-- Before the loop over the attestations: the `slot` of the argument is compared with the slot of
the chain state of the parent, at the quadword `j + 4` of the concrete state, and the loop starts at
the first item (at `.LblockAsserted` when there are none). -/
private theorem assert_head (s : MachineData) (A B : List UInt8) (p q : BitVec 64)
    (RA RB : Mem 64 → Prop) (j : Nat) (hA : 8 * 54 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hB : 8 * (j + 4) + 8 ≤ B.length) (hBl : B.length ≤ 2 ^ 64)
    (hsi : s.regs.rsi.toBitVec = q) (h8 : s.regs.r8.toBitVec = p + BitVec.ofNat 64 (8 * j))
    (hmA : s.dmem =⋆ Eq (A.At q) ⋆ RA) (hmB : s.dmem =⋆ Eq (B.At p) ⋆ RB) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 528 ∧
            ¬ (qwordAt B (j + 4)).toNat < (qwordAt A 3).toNat) ∨
         ((qwordAt B (j + 4)).toNat < (qwordAt A 3).toNat ∧
          st.data.regs.rcx.toBitVec = qwordAt A 5 ∧ st.data.regs.rdx.toBitVec = q + 48#64 ∧
          st.pc = (if qwordAt A 5 = 0#64 then (onBlockProg n δt).toExecutable.addrOf 96
            else (onBlockProg n δt).toExecutable.addrOf 67))))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 59⟩ := by
  have same : ∀ (a c d : UInt64) (st : StatusFlags),
      Preserved s { s with regs := { s.regs with rax := a, rcx := c, rdx := d }, status := st } :=
    fun _ _ _ _ => ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl, BitVec.add_zero]
    rw [hsi]
    exact qword_sep 3 hmA (by omega) hAl
  case h_len => exact length_qword 3 (by omega)
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      show BitVec.ofInt 64 (Int64.toInt 32) = 32#64 from rfl, BitVec.add_zero]
    rw [h8, add_qwords p j 4]
    exact qword_sep (j + 4) hmB (by omega) hBl
  case h_len => exact length_qword (j + 4) (by omega)
  kstep 1
  tactic =>
  rename_i v0 st0
  have hc0 : (v0.unsigned !=
      (BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop (8 * (j + 4)) B)))).unsigned -
        (BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop 24 A)))).unsigned)
      = decide ((qwordAt B (j + 4)).toNat < (qwordAt A 3).toNat) := cf_sub _ _
  by_cases h0 : (qwordAt B (j + 4)).toNat < (qwordAt A 3).toNat
  · have hz : (!(v0.unsigned !=
      (BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop (8 * (j + 4)) B)))).unsigned -
        (BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop 24 A)))).unsigned)) = false := by
      rw [hc0, decide_eq_true h0]; rfl
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    clear hc0 hz
    clear_value v0 st0
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
        BitVec.ofInt_ofNat,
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
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
        BitVec.ofInt_ofNat,
        show BitVec.ofInt 64 (Int64.toInt 48) = 48#64 from rfl, BitVec.add_zero]
      rw [hsi]
    by_cases h4 : qwordAt A 5 = 0#64
    · have hz : (v4 == BitVec.zero 64) = true := by rw [hv4, h4]; rfl
      simp only [hz, ↓reduceIte]
      exact Eventually.done _ ⟨same _ _ _ _, rfl, .inr ⟨h0, rfl, hdx, (ite_eq_left h4).symm⟩⟩
    · have hz : (v4 == BitVec.zero 64) = false := by rw [hv4]; simpa using h4
      simp only [hz, Bool.false_eq_true, ↓reduceIte]
      exact Eventually.done _ ⟨same _ _ _ _, rfl, .inr ⟨h0, rfl, hdx, (ite_eq_right h4).symm⟩⟩
  · have hz : (!(v0.unsigned !=
      (BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop (8 * (j + 4)) B)))).unsigned -
        (BitVec.ofInt 64 (Int.ofBytes (List.take 8 (List.drop 24 A)))).unsigned)) = true := by
      rw [hc0, decide_eq_false h0]; rfl
    simp only [hz, ↓reduceIte]
    exact Eventually.done _ ⟨same _ _ _ _, rfl, .inl ⟨rfl, h0⟩⟩

omit [WellFormedLayout (onBlockProg n δt)] in
/-- The check on one attestation, when it is not a vote for the pending pair: it must name the
entry of the chain state. -/
private theorem attAsserted_own (A B : List UInt8) (j m : Nat) (z : qwordAt A (m + 1) ≠ 0#64)
    (hwf : (qwordAt A (m + 3)).toNat / 2 % 2 = 1 →
      (qwordAt A (m + 4)).toNat < (qwordAt A (m + 1)).toNat)
    (hno : ¬ ((qwordAt A (m + 3)).toNat / 2 % 2 = 1 ∧
      (qwordAt A (m + 1)).toNat < (qwordAt B (j + 5)).toNat ∧ qwordAt B (j + 12) ≠ 0#64 ∧
      qwordAt A (m + 4) = qwordAt B (j + 13) ∧ qwordAt A (m + 5) = qwordAt B (j + 14))) :
    AttAsserted A B (j + 3) m ↔
      (qwordAt A (m + 1) = qwordAt B (j + 5) ∧ qwordAt A (m + 2) = qwordAt B (j + 6)) := by
  constructor
  · rintro ⟨-, -, h | h⟩
    · exact h
    · exact absurd h hno
  · exact fun h => ⟨z, hwf, .inl h⟩

/-- One attestation, up to its own arm: `h` is not 0 and a finality pair is below it, or the
argument is rejected; a vote for the pending pair goes on to the next item. -/
private theorem att_look (s : MachineData) (A B : List UInt8) (p q : BitVec 64)
    (RA RB : Mem 64 → Prop) (j m : Nat) (hA : 8 * (m + 5) + 8 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hB : 8 * (j + 14) + 8 ≤ B.length) (hBl : B.length ≤ 2 ^ 64)
    (hdx : s.regs.rdx.toBitVec = q + BitVec.ofNat 64 (8 * m))
    (h8 : s.regs.r8.toBitVec = p + BitVec.ofNat 64 (8 * j))
    (hmA : s.dmem =⋆ Eq (A.At q) ⋆ RA) (hmB : s.dmem =⋆ Eq (B.At p) ⋆ RB) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.rcx = s.regs.rcx ∧
        st.data.regs.rdx = s.regs.rdx ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 528 ∧ ¬ AttAsserted A B (j + 3) m) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 92 ∧ AttAsserted A B (j + 3) m) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 86 ∧
          st.data.regs.rax.toBitVec = qwordAt A (m + 1) ∧
          (AttAsserted A B (j + 3) m ↔
            (qwordAt A (m + 1) = qwordAt B (j + 5) ∧ qwordAt A (m + 2) = qwordAt B (j + 6))))))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 67⟩ := by
  have same : ∀ (a r9 r10 : UInt64) (st : StatusFlags),
      Preserved s { s with regs := { s.regs with rax := a, r9 := r9, r10 := r10 }, status := st } :=
    fun _ _ _ _ => ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl, BitVec.add_zero]
    rw [hdx, add_qwords q m 1]
    exact qword_sep (m + 1) hmA (by omega) hAl
  case h_len => exact length_qword (m + 1) (by omega)
  kstep 2
  tactic =>
  rename_i v0 st0
  have hv0 : v0 = qwordAt A (m + 1) := by
    simp only [v0, qwordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.and_self]
  by_cases z : qwordAt A (m + 1) = 0#64
  · have hz : (v0 == BitVec.zero 64) = true := by rw [hv0, z]; rfl
    simp only [hz, ↓reduceIte]
    exact Eventually.done _ ⟨same _ _ _ _, rfl, rfl, rfl, .inl ⟨rfl, fun h => h.1 z⟩⟩
  · have hz : (v0 == BitVec.zero 64) = false := by rw [hv0]; simpa using z
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    clear hz hv0
    clear_value v0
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
    rename_i v1 st1
    have hv1 : v1 = qwordAt A (m + 3) &&& 2#64 := by
      simp only [v1, qwordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    by_cases hp : (qwordAt A (m + 3)).toNat / 2 % 2 = 1
    · have hz : (v1 == BitVec.zero 64) = false := by
        rw [hv1, beq_eq_false_iff_ne]
        exact fun h => (and_two_eq_zero_iff _).1 h hp
      simp only [hz, Bool.false_eq_true, ↓reduceIte]
      clear hz hv1
      clear_value v1
      sym =>
      kstep 1
      case h_mem => tactic =>
        simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
          BitVec.ofInt_ofNat,
          show BitVec.ofInt 64 (Int64.toInt 32) = 32#64 from rfl, BitVec.add_zero]
        rw [hdx, add_qwords q m 4]
        exact qword_sep (m + 4) hmA (by omega) hAl
      case h_len => exact length_qword (m + 4) (by omega)
      kstep 2
      tactic =>
      rename_i v2 st2
      refine ite_elim (Effects.All _) _ _ _ (fun hc => ?_) (fun hc => ?_)
      · simp only [v2, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, cf_sub,
          Bool.not_eq_true', decide_eq_false_iff_not] at hc
        exact Eventually.done _ ⟨same _ _ _ _, rfl, rfl, rfl, .inl ⟨rfl, fun h => hc (h.2.1 hp)⟩⟩
      · simp only [v2, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, cf_sub,
          Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not] at hc
        have hlt : (qwordAt A (m + 4)).toNat < (qwordAt A (m + 1)).toNat := hc
        clear hc
        clear_value v2 st2
        sym =>
        kstep 1
        case h_mem => tactic =>
          simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
            BitVec.ofInt_ofNat,
            show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl, BitVec.add_zero]
          rw [h8, add_qwords p j 5]
          exact qword_sep (j + 5) hmB (by omega) hBl
        case h_len => exact length_qword (j + 5) (by omega)
        kstep 1
        tactic =>
        rename_i v3 st3
        refine ite_elim (Effects.All _) _ _ _ (fun hc => ?_) (fun hc => ?_)
        · simp only [v3, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, cf_sub,
            Bool.not_eq_true', decide_eq_false_iff_not] at hc
          exact Eventually.done _ ⟨same _ _ _ _, rfl, rfl, rfl, .inr (.inr ⟨rfl, rfl,
            attAsserted_own A B j m z (fun _ => hlt) (fun h => hc h.2.1)⟩)⟩
        · simp only [v3, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, cf_sub,
            Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not] at hc
          have hold : (qwordAt A (m + 1)).toNat < (qwordAt B (j + 5)).toNat := hc
          clear hc
          clear_value v3 st3
          sym =>
          kstep 1
          case h_mem => tactic =>
            simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
              BitVec.ofInt_ofNat,
            show BitVec.ofInt 64 (Int64.toInt 96) = 96#64 from rfl, BitVec.add_zero]
            rw [h8, add_qwords p j 12]
            exact qword_sep (j + 12) hmB (by omega) hBl
          case h_len => exact length_qword (j + 12) (by omega)
          kstep 1
          tactic =>
          rename_i v4 st4
          have hv4 : (v4 == BitVec.zero 64) = decide (qwordAt B (j + 12) = 0#64) := by
            rw [← sub_beq_zero]; rfl
          by_cases hpz : qwordAt B (j + 12) = 0#64
          · have hz : (v4 == BitVec.zero 64) = true := by rw [hv4]; exact decide_eq_true hpz
            simp only [hz, ↓reduceIte]
            exact Eventually.done _ ⟨same _ _ _ _, rfl, rfl, rfl, .inr (.inr ⟨rfl, rfl,
              attAsserted_own A B j m z (fun _ => hlt) (fun h => h.2.2.1 hpz)⟩)⟩
          · have hz : (v4 == BitVec.zero 64) = false := by rw [hv4]; exact decide_eq_false hpz
            simp only [hz, Bool.false_eq_true, ↓reduceIte]
            clear hv4 hz
            clear_value v4 st4
            sym =>
            kstep 1
            case h_mem => tactic =>
              simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
                BitVec.ofInt_ofNat,
            show BitVec.ofInt 64 (Int64.toInt 104) = 104#64 from rfl, BitVec.add_zero]
              rw [h8, add_qwords p j 13]
              exact qword_sep (j + 13) hmB (by omega) hBl
            case h_len => exact length_qword (j + 13) (by omega)
            kstep 1
            tactic =>
            rename_i v5 st5
            have hv5 : (v5 == BitVec.zero 64) = decide
              (qwordAt B (j + 13) = qwordAt A (m + 4)) := by
              rw [← sub_beq_zero]
              simp only [v5, qwordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
            by_cases e1 : qwordAt B (j + 13) = qwordAt A (m + 4)
            · have hz : (!v5 == BitVec.zero 64) = false := by rw [hv5, decide_eq_true e1]; rfl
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
            show BitVec.ofInt 64 (Int64.toInt 112) = 112#64 from rfl, BitVec.add_zero]
                rw [h8, add_qwords p j 14]
                exact qword_sep (j + 14) hmB (by omega) hBl
              case h_len => exact length_qword (j + 14) (by omega)
              kstep 1
              tactic =>
              rename_i v6 st6
              have hv6 : (v6 == BitVec.zero 64) = decide
                (qwordAt B (j + 14) = qwordAt A (m + 5)) := by
                rw [← sub_beq_zero]; rfl
              by_cases e2 : qwordAt B (j + 14) = qwordAt A (m + 5)
              · have hz : (v6 == BitVec.zero 64) = true := by rw [hv6]; exact decide_eq_true e2
                simp only [hz, ↓reduceIte]
                exact Eventually.done _ ⟨same _ _ _ _, rfl, rfl, rfl,
                  .inr (.inl ⟨rfl, z, fun _ => hlt,
                  .inr ⟨hp, hold, hpz, e1.symm, e2.symm⟩⟩)⟩
              · have hz : (v6 == BitVec.zero 64) = false := by rw [hv6]; exact decide_eq_false e2
                simp only [hz, Bool.false_eq_true, ↓reduceIte]
                exact Eventually.done _ ⟨same _ _ _ _, rfl, rfl, rfl, .inr (.inr ⟨rfl, rfl,
                  attAsserted_own A B j m z (fun _ => hlt) (fun h => e2 h.2.2.2.2.symm)⟩)⟩
            · have hz : (!v5 == BitVec.zero 64) = true := by rw [hv5, decide_eq_false e1]; rfl
              simp only [hz, ↓reduceIte]
              exact Eventually.done _ ⟨same _ _ _ _, rfl, rfl, rfl, .inr (.inr ⟨rfl, rfl,
                attAsserted_own A B j m z (fun _ => hlt) (fun h => e1 h.2.2.2.1.symm)⟩)⟩
    · have hz : (v1 == BitVec.zero 64) = true := by
        rw [hv1, beq_iff_eq]
        exact (and_two_eq_zero_iff _).2 hp
      simp only [hz, ↓reduceIte]
      exact Eventually.done _ ⟨same _ _ _ _, rfl, rfl, rfl, .inr (.inr ⟨rfl, rfl,
        attAsserted_own A B j m z (fun h => absurd h hp) (fun h => hp h.1)⟩)⟩

/-- The own arm of one attestation: its `h` and `T` are compared with `h` and `Th` of the chain
state of the parent. -/
private theorem att_own (s : MachineData) (A B : List UInt8) (p q : BitVec 64)
    (RA RB : Mem 64 → Prop) (j m : Nat) (hA : 8 * (m + 2) + 8 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hB : 8 * (j + 6) + 8 ≤ B.length) (hBl : B.length ≤ 2 ^ 64)
    (hax : s.regs.rax.toBitVec = qwordAt A (m + 1))
    (hdx : s.regs.rdx.toBitVec = q + BitVec.ofNat 64 (8 * m))
    (h8 : s.regs.r8.toBitVec = p + BitVec.ofNat 64 (8 * j))
    (hmA : s.dmem =⋆ Eq (A.At q) ⋆ RA) (hmB : s.dmem =⋆ Eq (B.At p) ⋆ RB) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.rcx = s.regs.rcx ∧
        st.data.regs.rdx = s.regs.rdx ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 528 ∧
            ¬ (qwordAt A (m + 1) = qwordAt B (j + 5) ∧ qwordAt A (m + 2) = qwordAt B (j + 6))) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 92 ∧
            qwordAt A (m + 1) = qwordAt B (j + 5) ∧ qwordAt A (m + 2) = qwordAt B (j + 6))))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 86⟩ := by
  have same : ∀ (a : UInt64) (st : StatusFlags),
      Preserved s { s with regs := { s.regs with rax := a }, status := st } :=
    fun _ _ => ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl, BitVec.add_zero]
    rw [h8, add_qwords p j 5]
    exact qword_sep (j + 5) hmB (by omega) hBl
  case h_len => exact length_qword (j + 5) (by omega)
  kstep 1
  tactic =>
  rename_i v0 st0
  have hv0 : (v0 == BitVec.zero 64) = decide (qwordAt B (j + 5) = s.regs.rax.toBitVec) := by
    rw [← sub_beq_zero]; rfl
  rw [hax] at hv0
  by_cases e0 : qwordAt B (j + 5) = qwordAt A (m + 1)
  · have hz : (!v0 == BitVec.zero 64) = false := by rw [hv0, decide_eq_true e0]; rfl
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    clear hv0 hz
    clear_value v0 st0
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
      show BitVec.ofInt 64 (Int64.toInt 48) = 48#64 from rfl, BitVec.add_zero]
      rw [h8, add_qwords p j 6]
      exact qword_sep (j + 6) hmB (by omega) hBl
    case h_len => exact length_qword (j + 6) (by omega)
    kstep 1
    tactic =>
    rename_i v1 st1
    have hv1 : (v1 == BitVec.zero 64) = decide (qwordAt B (j + 6) = qwordAt A (m + 2)) := by
      rw [← sub_beq_zero]; rfl
    by_cases e1 : qwordAt B (j + 6) = qwordAt A (m + 2)
    · have hz : (!v1 == BitVec.zero 64) = false := by rw [hv1, decide_eq_true e1]; rfl
      simp only [hz, Bool.false_eq_true, ↓reduceIte]
      exact Eventually.done _ ⟨same _ _, rfl, rfl, rfl, .inr ⟨rfl, e0.symm, e1.symm⟩⟩
    · have hz : (!v1 == BitVec.zero 64) = true := by rw [hv1, decide_eq_false e1]; rfl
      simp only [hz, ↓reduceIte]
      exact Eventually.done _ ⟨same _ _, rfl, rfl, rfl, .inl ⟨rfl, fun h => e1 h.2.symm⟩⟩
  · have hz : (!v0 == BitVec.zero 64) = true := by rw [hv0, decide_eq_false e0]; rfl
    simp only [hz, ↓reduceIte]
    exact Eventually.done _ ⟨same _ _, rfl, rfl, rfl, .inl ⟨rfl, fun h => e0 h.1.symm⟩⟩

/-- The check on one attestation: the argument is rejected, or the loop goes on to the end of the
turn, exactly when the attestation passes. -/
private theorem att_check (s : MachineData) (A B : List UInt8) (p q : BitVec 64)
    (RA RB : Mem 64 → Prop) (j m : Nat) (hA : 8 * (m + 5) + 8 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hB : 8 * (j + 14) + 8 ≤ B.length) (hBl : B.length ≤ 2 ^ 64)
    (hdx : s.regs.rdx.toBitVec = q + BitVec.ofNat 64 (8 * m))
    (h8 : s.regs.r8.toBitVec = p + BitVec.ofNat 64 (8 * j))
    (hmA : s.dmem =⋆ Eq (A.At q) ⋆ RA) (hmB : s.dmem =⋆ Eq (B.At p) ⋆ RB) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.rcx = s.regs.rcx ∧
        st.data.regs.rdx = s.regs.rdx ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 528 ∧ ¬ AttAsserted A B (j + 3) m) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 92 ∧ AttAsserted A B (j + 3) m)))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 67⟩ := by
  refine eventually_trans _ _ _ _ (att_look n s A B p q RA RB j m hA hAl hB hBl hdx h8 hmA hmB) ?_
  rintro ⟨st1, pc1⟩ ⟨hk1, h81, hcx1, hdx1, (⟨hpc1, hno⟩ | ⟨hpc1, hok⟩ | ⟨hpc1, hax1, hiff⟩)⟩
  · exact .done _ ⟨hk1, h81, hcx1, hdx1, .inl ⟨hpc1, hno⟩⟩
  · exact .done _ ⟨hk1, h81, hcx1, hdx1, .inr ⟨hpc1, hok⟩⟩
  · dsimp only at h81 hcx1 hdx1 hpc1 hax1
    subst hpc1
    refine eventually_weaken _ _ _ _ ?_
      (att_own n st1 A B p q RA RB j m (by omega) hAl (by omega) hBl hax1
        (by rw [hdx1]; exact hdx) (by rw [h81]; exact h8) (by rw [hk1.2.2.2.1]; exact hmA)
        (by rw [hk1.2.2.2.1]; exact hmB))
    rintro ⟨st2, pc2⟩ ⟨hk2, h82, hcx2, hdx2, (⟨hpc2, hno⟩ | ⟨hpc2, hok⟩)⟩
    · exact ⟨hk1.trans hk2, h82.trans h81, hcx2.trans hcx1, hdx2.trans hdx1,
        .inl ⟨hpc2, fun h => hno (hiff.1 h)⟩⟩
    · exact ⟨hk1.trans hk2, h82.trans h81, hcx2.trans hcx1, hdx2.trans hdx1,
      .inr ⟨hpc2, hiff.2 hok⟩⟩

/-- The end of one turn of the loop over the attestations: the next item, one fewer left. -/
private theorem att_next (s : MachineData) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.rdx.toBitVec = s.regs.rdx.toBitVec + 48#64 ∧
        st.data.regs.rcx.toBitVec = s.regs.rcx.toBitVec - 1#64 ∧
        st.pc = (if s.regs.rcx.toBitVec - 1#64 = 0#64 then (onBlockProg n δt).toExecutable.addrOf 96
          else (onBlockProg n δt).toExecutable.addrOf 67))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 92⟩ := by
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
    exact Eventually.done _ ⟨same _ _ _, rfl, hk, ha, (ite_eq_left h0).symm⟩
  · have hz : (!a' == BitVec.zero 64) = true := by rw [ha]; simpa using h0
    simp only [hz, ↓reduceIte]
    exact Eventually.done _ ⟨same _ _ _, rfl, hk, ha, (ite_eq_right h0).symm⟩

/-- The loop over the attestations, with at least one to look at. -/
private theorem assert_loop (s : MachineData) (A B : List UInt8) (p q : BitVec 64)
    (RA RB : Mem 64 → Prop) (j c : Nat) (hc : (qwordAt A 5).toNat = c) (hc1 : 1 ≤ c)
    (hA : 8 * (6 + 6 * c) ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hB : 8 * (j + 14) + 8 ≤ B.length) (hBl : B.length ≤ 2 ^ 64)
    (hcx : s.regs.rcx.toBitVec = qwordAt A 5) (hdx : s.regs.rdx.toBitVec = q + 48#64)
    (h8 : s.regs.r8.toBitVec = p + BitVec.ofNat 64 (8 * j))
    (hmA : s.dmem =⋆ Eq (A.At q) ⋆ RA) (hmB : s.dmem =⋆ Eq (B.At p) ⋆ RB) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 528 ∧
            ∃ i, i < c ∧ ¬ AttAsserted A B (j + 3) (6 + 6 * i)) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 96 ∧
            ∀ i, i < c → AttAsserted A B (j + 3) (6 + 6 * i))))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 67⟩ := by
  refine tailrec_loop
    (onLoop := fun (k : Nat) st => st.pc = (onBlockProg n δt).toExecutable.addrOf 67 ∧
      Preserved s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.rcx.toBitVec.toNat = k ∧
      1 ≤ k ∧ k ≤ c ∧ st.data.regs.rdx.toBitVec = q + BitVec.ofNat 64 (8 * (6 + 6 * (c - k))) ∧
      ∀ i, i < c - k → AttAsserted A B (j + 3) (6 + 6 * i))
    (onExit := fun _ st => Preserved s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 528 ∧
            ∃ i, i < c ∧ ¬ AttAsserted A B (j + 3) (6 + 6 * i)) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 96 ∧
            ∀ i, i < c → AttAsserted A B (j + 3) (6 + 6 * i))))
    (· < ·) Nat.lt_wfRel.wf c ?_ ?_ (fun _ h => h)
  · exact ⟨rfl, Preserved.refl s, rfl, by rw [hcx, hc], hc1, Nat.le_refl c,
      by rw [hdx, Nat.sub_self], fun i hi => absurd hi (by omega)⟩
  · rintro k ⟨st, pc⟩ ⟨hpc, hk, h8', hcx', hk1, hkc, hdx', hsc⟩
    dsimp only at hpc hk h8' hcx' hdx'
    subst hpc
    have hmA0 : st.dmem =⋆ Eq (A.At q) ⋆ RA := by rw [hk.2.2.2.1]; exact hmA
    have hmB0 : st.dmem =⋆ Eq (B.At p) ⋆ RB := by rw [hk.2.2.2.1]; exact hmB
    have h80 : st.regs.r8.toBitVec = p + BitVec.ofNat 64 (8 * j) := by rw [h8']; exact h8
    refine eventually_trans _ _ _ _
      (att_check n st A B p q RA RB j (6 + 6 * (c - k)) (by omega) hAl hB hBl hdx' h80 hmA0 hmB0) ?_
    rintro ⟨st1, pc1⟩ ⟨hk1', h81, hcx1, hdx1, (⟨hpc1, hno⟩ | ⟨hpc1, hok⟩)⟩
    · exact .done _ (.break ⟨hk.trans hk1', h81.trans h8', .inl ⟨hpc1, c - k, by omega, hno⟩⟩)
    · dsimp only at h81 hcx1 hdx1 hpc1
      subst hpc1
      refine eventually_weaken _ _ _ _ ?_ (att_next n st1)
      rintro ⟨st2, pc2⟩ ⟨hk2, h82, hdx2, hcx2, hpc2⟩
      dsimp only at hk2 h82 hdx2 hcx2 hpc2
      rw [hcx1] at hcx2 hpc2
      rw [hdx1] at hdx2
      have hsc' : ∀ i, i < c - k + 1 → AttAsserted A B (j + 3) (6 + 6 * i) := by
        intro i hi
        by_cases h : i < c - k
        · exact hsc i h
        · have : i = c - k := by omega
          subst this
          exact hok
      have hdx3 : st2.regs.rdx.toBitVec = q + BitVec.ofNat 64 (8 * (6 + 6 * (c - k + 1))) := by
        rw [hdx2, hdx', BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
      have hcx3 : st2.regs.rcx.toBitVec.toNat = k - 1 := by
        rw [hcx2, BitVec.toNat_sub, hcx']
        have := st.regs.rcx.toBitVec.isLt
        simp only [show (1#64).toNat = 1 from rfl]
        omega
      have hkk := (hk.trans hk1').trans hk2
      have h8k := (h82.trans h81).trans h8'
      by_cases hz : k = 1
      · have h0 : st.regs.rcx.toBitVec - 1#64 = 0#64 := by
          apply BitVec.eq_of_toNat_eq
          rw [← hcx2, hcx3, hz]; rfl
        rw [ite_eq_left h0] at hpc2
        exact .break ⟨hkk, h8k, .inr ⟨hpc2, fun i hi => hsc' i (by omega)⟩⟩
      · have h0 : ¬ st.regs.rcx.toBitVec - 1#64 = 0#64 := by
          intro h
          have := congrArg BitVec.toNat h
          rw [← hcx2, hcx3] at this
          simp at this; omega
        rw [ite_eq_right h0] at hpc2
        refine .loop (k - 1) ⟨hpc2, hkk, h8k, hcx3, by omega, by omega, ?_, ?_⟩
          (by omega) (fun _ h => h)
        · rw [hdx3]; congr 3; omega
        · intro i hi; exact hsc' i (by omega)

/-- **The assertions of the block procedure.** From the label `.LblockAncestor`, with the pointer
`p` to the concrete state `B` in `rdi`, the pointer `q` to the block argument `A` in `rsi`, and the
pointer to the block at index `i` of the concrete state in `r8`, every execution in kraken's
semantics reaches the label `.LblockAsserted` when the `slot` of the argument is after the slot of
the chain state of that block and each attestation the argument carries passes the check against
that chain state (`Asserted`, `OnBlock/Correctness/Model/Checks.lean`), and the label
`.LblockReject` otherwise. The memory, the stack pointer, the callee-saved registers, the two
pointers (`Preserved`) and `r8` are then as they were. -/
public theorem onBlock_asserts (s : MachineData) (A B : List UInt8) (p q : BitVec 64)
    (RA RB : Mem 64 → Prop) (i : Nat) (hA : 8 * 54 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hB : 8 * stateQwords ≤ B.length) (hBl : B.length ≤ 2 ^ 64) (hi : i < blockCapacity)
    (hcA : argCount A ≤ blockAttCapacity) (hsi : s.regs.rsi.toBitVec = q)
    (h8 : s.regs.r8.toBitVec = p + BitVec.ofNat 64 (8 * blockAt i))
    (hmA : s.dmem =⋆ Eq (A.At q) ⋆ RA) (hmB : s.dmem =⋆ Eq (B.At p) ⋆ RB) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 96 ∧ Asserted A B i) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 528 ∧ ¬ Asserted A B i)))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 59⟩ := by
  have hrq : stateQwords = 788864 := rfl
  have hbc : blockCapacity = 16 := rfl
  have hcap : blockAttCapacity = 8 := rfl
  have hat := blockAt_eq i
  have hcnt : argCount A = (qwordAt A 5).toNat := rfl
  refine eventually_trans _ _ _ _
    (assert_head n s A B p q RA RB (blockAt i) hA hAl (by omega) hBl hsi h8 hmA hmB) ?_
  rintro ⟨s1, pc1⟩ ⟨hk1, h81, (⟨hpc1, hns⟩ | ⟨hs, hcx, hdx, hpc1⟩)⟩
  · exact .done _ ⟨hk1, h81, .inr ⟨hpc1, fun h => hns h.1⟩⟩
  · dsimp only at hk1 h81 hcx hdx hpc1
    subst hpc1
    by_cases h0 : qwordAt A 5 = 0#64
    · rw [ite_eq_left h0]
      exact .done _ ⟨hk1, h81, .inl ⟨rfl, hs, fun k hk => by
        rw [hcnt, h0] at hk; exact absurd hk (by simp)⟩⟩
    · rw [ite_eq_right h0]
      have hc1 : 1 ≤ (qwordAt A 5).toNat := by
        rcases Nat.eq_zero_or_pos (qwordAt A 5).toNat with h | h
        · exact absurd (BitVec.eq_of_toNat_eq (by rw [h]; rfl)) h0
        · exact h
      refine eventually_weaken _ _ _ _ ?_
        (assert_loop n s1 A B p q RA RB (blockAt i) _ rfl hc1 (by omega) hAl (by omega) hBl hcx hdx
          (by rw [h81]; exact h8) (by rw [hk1.2.2.2.1]; exact hmA) (by rw [hk1.2.2.2.1]; exact hmB))
      rintro ⟨s2, pc2⟩ ⟨hk2, h82, (⟨hpc2, k, hk, hno⟩ | ⟨hpc2, hall⟩)⟩
      · exact ⟨hk1.trans hk2, h82.trans h81, .inr ⟨hpc2, fun h => hno (h.2 k hk)⟩⟩
      · exact ⟨hk1.trans hk2, h82.trans h81, .inl ⟨hpc2, hs, hall⟩⟩

end
end GoldilocksAsm
