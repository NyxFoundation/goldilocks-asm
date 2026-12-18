module

public import GoldilocksAsm.OnBlock.Correctness.Symbolic.Caches
import GoldilocksAsm.Common.Machine.StatusFlags
import Kraken.Tactics
import Kraken.X64.Sep

/-! # The execution of the update of `F` of the concrete state

This file runs the sixth part of the block procedure that writes, in the program
`onBlockProg n δt` (`OnBlock/Program.lean`), in kraken's x86-64 semantics (`step1`). Nothing in it
defines how an instruction executes.

`onBlock_moves` runs the program from the label `.LblockTaken`, with the pointer to the concrete
state in `rdi` and the pointer to the item of the new block in `rdx`, and says that the execution
reaches the label `.LblockMoved` with `F` of the concrete state changed as `cachedState`
(`OnBlock/Correctness/Model/Caches.lean`) says. The finalization `F` of the new chain state becomes
`F` of the concrete state when it is another block than `F` with `F` among its ancestors, it is the
block with the root `J` of the concrete state or one of its ancestors, and one of the blocks is
viable below it (`Viable`), in the tree of the blocks of the concrete state and the new block. It
leaves the stack pointer, the callee-saved registers, the two pointers (`Saved`) and `rdx` as they
were, and of the memory it changes the concrete state only.

The procedure walks up the tree four times with the same instructions at four places. The
commands `walk_lemmas` and `jmp_lemma` state and prove the same lemmas for each place: one block
of a walk, the end of one turn, and kraken's loop rule `tailrec_loop` around them. The rest
follows the program: the instructions before each walk (`down_head`, `mid_head`, `via_head`,
`tip_head`), the comparison of the two roots (`down_test`), the comparisons of the heights
(`height_test`), one block of the loop over the blocks (`viable_turn`) and that loop
(`viable_loop`), and the write of `F` (`move_put`). `moves` puts them together. -/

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
    show BitVec.ofInt 64 (Int64.toInt 40) = BitVec.ofNat 64 (8 * 5) from rfl,
    show BitVec.ofInt 64 (Int64.toInt 80) = BitVec.ofNat 64 (8 * 10) from rfl,
    show BitVec.ofInt 64 (Int64.toInt 776) = BitVec.ofNat 64 (8 * 97) from rfl,
    show BitVec.ofInt 64 (Int64.toInt 784) = BitVec.ofNat 64 (8 * 98) from rfl,
    show BitVec.ofInt 64 (Int64.toInt 792) = BitVec.ofNat 64 (8 * 99) from rfl,
    show BitVec.ofInt 64 (Int64.toInt 800) = BitVec.ofNat 64 (8 * 100) from rfl,
    show BitVec.ofInt 64 (Int64.toInt 808) = BitVec.ofNat 64 (8 * 101) from rfl])

/-- What a walk leaves as it was: what `Unwritten` says and the two registers of the loop over the
blocks, `rax` and `r11`. -/
private def Idle (s st : MachineData) : Prop :=
  Saved s st ∧ st.regs.rdx = s.regs.rdx ∧ st.regs.rax = s.regs.rax ∧
    st.regs.r11 = s.regs.r11 ∧ st.dmem = s.dmem

private theorem Idle.refl (s : MachineData) : Idle s s := ⟨Saved.refl s, rfl, rfl, rfl, rfl⟩

private theorem Idle.trans {a b c : MachineData} (h1 : Idle a b) (h2 : Idle b c) : Idle a c :=
  ⟨h1.1.trans h2.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.trans h1.2.2.2.2⟩

private theorem Idle.kept {a b : MachineData} (h : Idle a b) : Unwritten a b :=
  ⟨h.1, h.2.1, h.2.2.2.2⟩

/-- `Idle` between a state and the same state with other caller-saved registers and x86-64 flags. -/
local macro "idle" : term =>
  `(⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩)

/-- `Unwritten` between a state and the same state with other caller-saved registers and x86-64
flags. -/
local macro "kept" : term => `(⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, rfl⟩)

private theorem blockAt_def (i : Nat) : blockAt i = 102 + 49167 * i := rfl

section
variable (n : Nat) {δt : Nat} [WellFormedLayout (onBlockProg n δt)]

set_option hygiene false in
/-- The lemmas of one walk up the tree, whose loop starts at the directive `L`, goes to `F` when
the ancestor is reached and to `N` when a block has no parent, ends a turn at `X`, and reaches
`E` after the last block.

The first lemma is one block of the walk, up to the count: the block before, at the quadword `j` of
the concrete state, is compared with the root looked for. The second is the end of one turn: one
block fewer is left, and the walk goes on while that is not 0. The third is the walk, with at least
one block to look at: ancestry in the tree of the first `c` blocks, of the root in `r9` for the root
in `r10`. -/
local macro "walk_lemmas" look:ident next:ident loop:ident L:num F:num N:num X:num E:num :
    command => `(
private theorem $look (s : MachineData) (X : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (j : Nat) (hj : 8 * (j + 2) + 8 ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (h8 : s.regs.r8.toBitVec - 393336#64 = p + BitVec.ofNat 64 (8 * j))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Idle s st.data ∧ st.data.regs.r9 = s.regs.r9 ∧
        st.data.regs.rcx = s.regs.rcx ∧ st.data.regs.r8.toBitVec = s.regs.r8.toBitVec - 393336#64 ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf $F ∧ qwordAt X j = s.regs.r10.toBitVec ∧
            s.regs.r10.toBitVec = s.regs.r9.toBitVec) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf $N ∧ qwordAt X j = s.regs.r10.toBitVec ∧
            s.regs.r10.toBitVec ≠ s.regs.r9.toBitVec ∧ qwordAt X (j + 1) = 0#64) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf $X ∧
            ((qwordAt X j ≠ s.regs.r10.toBitVec ∧ st.data.regs.r10 = s.regs.r10) ∨
             (qwordAt X j = s.regs.r10.toBitVec ∧ s.regs.r10.toBitVec ≠ s.regs.r9.toBitVec ∧
              qwordAt X (j + 1) ≠ 0#64 ∧ st.data.regs.r10.toBitVec = qwordAt X (j + 2))))))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf $L⟩ := by
  have same : ∀ (d r10 : UInt64) (st : StatusFlags),
      Idle s { s with regs := { s.regs with r8 := d, r10 := r10 }, status := st } :=
    fun _ _ _ => idle
  sym =>
  kstep 1
  tactic =>
  rename_i k' st0
  have hk0 : k' = s.regs.r8.toBitVec - 393336#64 := by
    simp only [k', Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hk : k' = p + BitVec.ofNat 64 (8 * j) := hk0.trans h8
  clear_value k' st0
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hk]
    exact qword_sep j hm (by omega) hXl
  case h_len => exact length_qword j (by omega)
  kstep 1
  tactic =>
  rename_i v0 st1
  have hv0 : (v0 == BitVec.zero 64) = decide (qwordAt X j = s.regs.r10.toBitVec) := by
    rw [← sub_beq_zero]; rfl
  by_cases e0 : qwordAt X j = s.regs.r10.toBitVec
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
      exact Eventually.done _ ⟨same _ _ _, rfl, rfl, hk0, .inl ⟨rfl, e0, e1⟩⟩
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
        exact qword_sep (j + 1) hm (by omega) hXl
      case h_len => exact length_qword (j + 1) (by omega)
      kstep 1
      tactic =>
      rename_i v2 st3
      have hv2 : (v2 == BitVec.zero 64) = decide (qwordAt X (j + 1) = 0#64) := by
        rw [← sub_beq_zero]; rfl
      by_cases z : qwordAt X (j + 1) = 0#64
      · have hz : (v2 == BitVec.zero 64) = true := by rw [hv2]; exact decide_eq_true z
        simp only [hz, ↓reduceIte]
        exact Eventually.done _ ⟨same _ _ _, rfl, rfl, hk0, .inr (.inl ⟨rfl, e0, e1, z⟩)⟩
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
          exact qword_sep (j + 2) hm (by omega) hXl
        case h_len => exact length_qword (j + 2) (by omega)
        kstep 0
        tactic =>
        exact Eventually.done _ ⟨same _ _ _, rfl, rfl, hk0,
          .inr (.inr ⟨rfl, .inr ⟨e0, e1, z, rfl⟩⟩)⟩
  · have hz : (!v0 == BitVec.zero 64) = true := by rw [hv0, decide_eq_false e0]; rfl
    simp only [hz, ↓reduceIte]
    exact Eventually.done _ ⟨same _ _ _, rfl, rfl, hk0, .inr (.inr ⟨rfl, .inl ⟨e0, rfl⟩⟩)⟩

private theorem $next (s : MachineData) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Idle s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.r9 = s.regs.r9 ∧
        st.data.regs.r10 = s.regs.r10 ∧
        st.data.regs.rcx.toBitVec = s.regs.rcx.toBitVec - 1#64 ∧
        st.pc = (if s.regs.rcx.toBitVec - 1#64 = 0#64 then (onBlockProg n δt).toExecutable.addrOf $E
          else (onBlockProg n δt).toExecutable.addrOf $L))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf $X⟩ := by
  have same : ∀ (c : UInt64) (st : StatusFlags),
      Idle s { s with regs := { s.regs with rcx := c }, status := st } :=
    fun _ _ => idle
  sym =>
  kstep 2
  tactic =>
  rename_i a' st1
  have ha : a' = s.regs.rcx.toBitVec - 1#64 := by
    simp only [a', Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  by_cases h0 : s.regs.rcx.toBitVec - 1#64 = 0#64
  · have hz : (!a' == BitVec.zero 64) = false := by rw [ha, h0]; rfl
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact Eventually.done _ ⟨same _ _, rfl, rfl, rfl, ha, (ite_eq_left h0).symm⟩
  · have hz : (!a' == BitVec.zero 64) = true := by rw [ha]; simpa using h0
    simp only [hz, ↓reduceIte]
    exact Eventually.done _ ⟨same _ _, rfl, rfl, rfl, ha, (ite_eq_right h0).symm⟩

private theorem $loop (s : MachineData) (X : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (c : Nat) (hc1 : 1 ≤ c) (hX : 8 * (102 + 49167 * c) ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (hcx : s.regs.rcx.toBitVec.toNat = c)
    (h8 : s.regs.r8.toBitVec = p + BitVec.ofNat 64 (8 * blockAt c))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Idle s st.data ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf $F ∧
            anc (treeTo X c) s.regs.r9.toBitVec.toNat s.regs.r10.toBitVec.toNat = true) ∨
         ((st.pc = (onBlockProg n δt).toExecutable.addrOf $N ∨
             st.pc = (onBlockProg n δt).toExecutable.addrOf $E) ∧
            anc (treeTo X c) s.regs.r9.toBitVec.toNat s.regs.r10.toBitVec.toNat = false)))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf $L⟩ := by
  refine tailrec_loop
    (onLoop := fun (k : Nat) st => st.pc = (onBlockProg n δt).toExecutable.addrOf $L ∧
      Idle s st.data ∧ st.data.regs.r9 = s.regs.r9 ∧
      st.data.regs.rcx.toBitVec.toNat = k ∧ 1 ≤ k ∧ k ≤ c ∧
      st.data.regs.r8.toBitVec = p + BitVec.ofNat 64 (8 * blockAt k) ∧
      anc (treeTo X k) s.regs.r9.toBitVec.toNat st.data.regs.r10.toBitVec.toNat =
        anc (treeTo X c) s.regs.r9.toBitVec.toNat s.regs.r10.toBitVec.toNat)
    (onExit := fun _ st => Idle s st.data ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf $F ∧
            anc (treeTo X c) s.regs.r9.toBitVec.toNat s.regs.r10.toBitVec.toNat = true) ∨
         ((st.pc = (onBlockProg n δt).toExecutable.addrOf $N ∨
             st.pc = (onBlockProg n δt).toExecutable.addrOf $E) ∧
            anc (treeTo X c) s.regs.r9.toBitVec.toNat s.regs.r10.toBitVec.toNat = false)))
    (· < ·) Nat.lt_wfRel.wf c ?_ ?_ (fun _ h => h)
  · exact ⟨rfl, Idle.refl s, rfl, hcx, hc1, Nat.le_refl c, h8, rfl⟩
  · rintro k ⟨st, pc⟩ ⟨hpc, hk, h9, hcx', hk1, hkc, h8', hR⟩
    dsimp only at hpc hk h9 hcx' h8' hR
    subst hpc
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hat : blockAt (m + 1) = blockAt m + 49167 := by rw [blockAt_def, blockAt_def]; omega
    have hatm := blockAt_def m
    have hsub : st.regs.r8.toBitVec - 393336#64 = p + BitVec.ofNat 64 (8 * blockAt m) := by
      rw [h8', hat, Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc]
      exact BitVec.add_sub_cancel _ _
    rw [anc_treeTo_succ] at hR
    refine eventually_trans _ _ _ _
      ($look n st X p R (blockAt m) (by omega) hXl hsub (by rw [hk.2.2.2.2]; exact hm)) ?_
    rintro ⟨st1, pc1⟩ ⟨hk1', h91, hcx1, h81, (⟨hpc1, e0, e1⟩ | ⟨hpc1, e0, e1, z⟩ | ⟨hpc1, hcase⟩)⟩
    · rw [h9] at e1
      rw [ite_eq_left e0, ite_eq_left e1] at hR
      exact .done _ (.break ⟨hk.trans hk1', .inl ⟨hpc1, hR.symm⟩⟩)
    · rw [h9] at e1
      rw [ite_eq_left e0, ite_eq_right e1, ite_eq_left z] at hR
      exact .done _ (.break ⟨hk.trans hk1', .inr ⟨.inl hpc1, hR.symm⟩⟩)
    · dsimp only at h91 hcx1 h81 hpc1 hcase
      subst hpc1
      have hR1 : anc (treeTo X m) s.regs.r9.toBitVec.toNat st1.regs.r10.toBitVec.toNat =
          anc (treeTo X c) s.regs.r9.toBitVec.toNat s.regs.r10.toBitVec.toNat := by
        rcases hcase with ⟨e0, h10⟩ | ⟨e0, e1, z, h10⟩
        · rw [ite_eq_right e0] at hR
          rw [h10]; exact hR
        · rw [h9] at e1
          rw [ite_eq_left e0, ite_eq_right e1, ite_eq_right z] at hR
          rw [h10]; exact hR
      refine eventually_weaken _ _ _ _ ?_ ($next n st1)
      rintro ⟨st2, pc2⟩ ⟨hk2, h82, h92, h102, hcx2, hpc2⟩
      dsimp only at hk2 h82 h92 h102 hcx2 hpc2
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
        exact .break ⟨(hk.trans hk1').trans hk2, .inr ⟨.inr hpc2, hR1.symm.trans rfl⟩⟩
      · have h0 : ¬ st1.regs.rcx.toBitVec - 1#64 = 0#64 := by
          intro h
          have := congrArg BitVec.toNat h
          rw [← hcx2, hcx3] at this
          simp at this; omega
        rw [ite_eq_right h0] at hpc2
        refine .loop m ⟨hpc2, (hk.trans hk1').trans hk2, (h92.trans h91).trans h9,
          hcx3, by omega, by omega, ?_, ?_⟩ (by omega) (fun _ h => h)
        · rw [congrArg UInt64.toBitVec h82, h81, hsub]
        · rw [h102]; exact hR1)

set_option hygiene false in
/-- The lemma of the jump at the directive `a` to the directive `b`. -/
local macro "jmp_lemma" name:ident a:num b:num : command => `(
private theorem $name (s : MachineData) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Idle s st.data ∧ st.pc = (onBlockProg n δt).toExecutable.addrOf $b)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf $a⟩ := by
  sym =>
  kstep 1
  tactic =>
  exact Eventually.done _ ⟨Idle.refl s, rfl⟩)

/-! The walk for `F` of the concrete state as an ancestor of `F` of the new chain state. -/
walk_lemmas down_look down_next down_loop 370 383 460 379 382
jmp_lemma down_jmp 382 460

/-! The walk for `F` of the new chain state as an ancestor of `J` of the concrete state. -/
walk_lemmas mid_look mid_next mid_loop 389 402 460 398 401
jmp_lemma mid_jmp 401 460

/-! The walk for `F` of the new chain state as an ancestor of a block. -/
walk_lemmas via_look via_next via_loop 413 426 453 422 425
jmp_lemma via_jmp 425 453

/-! The walk for `J` of the concrete state as an ancestor of a block. It ends before
`.LblockNotViable`. -/
walk_lemmas tip_look tip_next tip_loop 441 457 453 450 453

/-! The jump after the loop over the blocks. -/
jmp_lemma last_jmp 456 460

/-- Before the first walk: the root of `F` goes to `r9`, the `F` of the chain state of the item at
the quadword `I` to `r10`, the number of blocks and one to `rcx`, and the pointer past the item to
`r8`. -/
private theorem down_head (s : MachineData) (X : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (I : Nat) (hI : 102 ≤ I) (hX : 8 * (I + 12) ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (hdi : s.regs.rdi.toBitVec = p) (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * I))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Idle s st.data ∧
        st.data.regs.r9.toBitVec = qwordAt X 98 ∧ st.data.regs.r10.toBitVec = qwordAt X (I + 10) ∧
        st.data.regs.rcx.toBitVec = qwordAt X 97 + 1#64 ∧
        st.data.regs.r8.toBitVec = p + BitVec.ofNat 64 (8 * (I + 49167)) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 368)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 362⟩ := by
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdi]
    exact qword_sep 98 hm (by omega) hXl
  case h_len => exact length_qword 98 (by omega)
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdx, add_qwords p I 10]
    exact qword_sep (I + 10) hm (by omega) hXl
  case h_len => exact length_qword (I + 10) (by omega)
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdi]
    exact qword_sep 97 hm (by omega) hXl
  case h_len => exact length_qword 97 (by omega)
  kstep 2
  tactic =>
  rename_i k sk
  refine Eventually.done _ ⟨idle, rfl, rfl, ?_, ?_, rfl⟩
  · simp only [k, qwordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  · addrs
    rw [hdx, show BitVec.ofInt 64 (Int64.toInt 393336) = BitVec.ofNat 64 (8 * 49167) from rfl,
      add_qwords]

/-- The comparison of the two roots: the walk starts when they differ. -/
private theorem down_test (s : MachineData) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Idle s st.data ∧ st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.r9 = s.regs.r9 ∧
        st.data.regs.r10 = s.regs.r10 ∧ st.data.regs.rcx = s.regs.rcx ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 460 ∧
            s.regs.r10.toBitVec = s.regs.r9.toBitVec) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 370 ∧
            s.regs.r10.toBitVec ≠ s.regs.r9.toBitVec)))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 368⟩ := by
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
    exact Eventually.done _ ⟨idle, rfl, rfl, rfl, rfl, .inl ⟨rfl, e1⟩⟩
  · have hz : (v1 == BitVec.zero 64) = false := by rw [hv1]; exact decide_eq_false e1
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact Eventually.done _ ⟨idle, rfl, rfl, rfl, rfl, .inr ⟨rfl, e1⟩⟩

/-- Before the second walk: the `F` of the chain state of the item at the quadword `I` goes to
`r9` and the root of `J` to `r10`. -/
private theorem mid_head (s : MachineData) (X : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (I : Nat) (hI : 102 ≤ I) (hX : 8 * (I + 12) ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (hdi : s.regs.rdi.toBitVec = p) (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * I))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Idle s st.data ∧
        st.data.regs.r9.toBitVec = qwordAt X (I + 10) ∧ st.data.regs.r10.toBitVec = qwordAt X 99 ∧
        st.data.regs.rcx.toBitVec = qwordAt X 97 + 1#64 ∧
        st.data.regs.r8.toBitVec = p + BitVec.ofNat 64 (8 * (I + 49167)) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 389)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 383⟩ := by
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdx, add_qwords p I 10]
    exact qword_sep (I + 10) hm (by omega) hXl
  case h_len => exact length_qword (I + 10) (by omega)
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdi]
    exact qword_sep 99 hm (by omega) hXl
  case h_len => exact length_qword 99 (by omega)
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdi]
    exact qword_sep 97 hm (by omega) hXl
  case h_len => exact length_qword 97 (by omega)
  kstep 2
  tactic =>
  rename_i k sk
  refine Eventually.done _ ⟨idle, rfl, rfl, ?_, ?_, rfl⟩
  · simp only [k, qwordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  · addrs
    rw [hdx, show BitVec.ofInt 64 (Int64.toInt 393336) = BitVec.ofNat 64 (8 * 49167) from rfl,
      add_qwords]

/-- Before the loop over the blocks: the number of blocks and one goes to `rax`, and the pointer
past the item at the quadword `I` to `r11`. -/
private theorem viable_init (s : MachineData) (X : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (I : Nat) (hX : 8 * 102 ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (hdi : s.regs.rdi.toBitVec = p) (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * I))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Unwritten s st.data ∧
        st.data.regs.rax.toBitVec = qwordAt X 97 + 1#64 ∧
        st.data.regs.r11.toBitVec = p + BitVec.ofNat 64 (8 * (I + 49167)) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 406)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 402⟩ := by
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdi]
    exact qword_sep 97 hm (by omega) hXl
  case h_len => exact length_qword 97 (by omega)
  kstep 2
  tactic =>
  rename_i k sk
  refine Eventually.done _ ⟨kept, ?_, ?_, rfl⟩
  · simp only [k, qwordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  · addrs
    rw [hdx, show BitVec.ofInt 64 (Int64.toInt 393336) = BitVec.ofNat 64 (8 * 49167) from rfl,
      add_qwords]

/-- Before the third walk: `r11` goes to the block before, at the quadword `j` of the concrete
state, the `F` of the chain state of the item at the quadword `I` goes to `r9` and the root of the
block to `r10`. -/
private theorem via_head (s : MachineData) (X : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (I j : Nat) (hI : 102 ≤ I) (hX : 8 * (I + 12) ≤ X.length) (hj : 8 * j + 8 ≤ X.length)
    (hXl : X.length ≤ 2 ^ 64)
    (hdi : s.regs.rdi.toBitVec = p) (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * I))
    (h11 : s.regs.r11.toBitVec - 393336#64 = p + BitVec.ofNat 64 (8 * j))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Unwritten s st.data ∧ st.data.regs.rax = s.regs.rax ∧
        st.data.regs.r11.toBitVec = s.regs.r11.toBitVec - 393336#64 ∧
        st.data.regs.r9.toBitVec = qwordAt X (I + 10) ∧ st.data.regs.r10.toBitVec = qwordAt X j ∧
        st.data.regs.rcx.toBitVec = qwordAt X 97 + 1#64 ∧
        st.data.regs.r8.toBitVec = p + BitVec.ofNat 64 (8 * (I + 49167)) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 413)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 406⟩ := by
  sym =>
  kstep 1
  tactic =>
  rename_i k' st0
  have hk0 : k' = s.regs.r11.toBitVec - 393336#64 := by
    simp only [k', Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hk : k' = p + BitVec.ofNat 64 (8 * j) := hk0.trans h11
  clear_value k' st0
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdx, add_qwords p I 10]
    exact qword_sep (I + 10) hm (by omega) hXl
  case h_len => exact length_qword (I + 10) (by omega)
  kstep 1
  case h_mem => tactic =>
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, BitVec.ofInt_ofNat,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hk]
    exact qword_sep j hm hj hXl
  case h_len => exact length_qword j hj
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdi]
    exact qword_sep 97 hm (by omega) hXl
  case h_len => exact length_qword 97 (by omega)
  kstep 2
  tactic =>
  rename_i c sc
  refine Eventually.done _ ⟨kept, rfl, hk0, rfl, rfl, ?_, ?_, rfl⟩
  · simp only [c, qwordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  · addrs
    rw [hdx, show BitVec.ofInt 64 (Int64.toInt 393336) = BitVec.ofNat 64 (8 * 49167) from rfl,
      add_qwords]

set_option maxHeartbeats 1600000 in
/-- The comparisons of the heights, for the block at the quadword `j` of the concrete state `X`: its
`h` against `hmax`, and, when it is one below `hmax`, against `hj`. -/
private theorem height_test (s : MachineData) (X : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (j : Nat) (hj : 102 ≤ j) (hX : 8 * (j + 6) ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (hdi : s.regs.rdi.toBitVec = p) (h11 : s.regs.r11.toBitVec = p + BitVec.ofNat 64 (8 * j))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Idle s st.data ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 457 ∧
            ((qwordAt X 101).toNat ≤ (qwordAt X (j + 5)).toNat ∨
              ((qwordAt X (j + 5)).toNat + 1 = (qwordAt X 101).toNat ∧
                (qwordAt X 100).toNat + 1 < (qwordAt X 101).toNat))) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 453 ∧
            (qwordAt X (j + 5)).toNat + 1 < (qwordAt X 101).toNat) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 436 ∧
            (qwordAt X (j + 5)).toNat + 1 = (qwordAt X 101).toNat ∧
            ¬ (qwordAt X 100).toNat + 1 < (qwordAt X 101).toNat)))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 426⟩ := by
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [h11, add_qwords p j 5]
    exact qword_sep (j + 5) hm (by omega) hXl
  case h_len => exact length_qword (j + 5) (by omega)
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdi]
    exact qword_sep 101 hm (by omega) hXl
  case h_len => exact length_qword 101 (by omega)
  kstep 1
  tactic =>
  rename_i v st0
  refine ite_elim (Effects.All _) _ _ _ (fun hc => ?_) (fun hc => ?_)
  · simp only [v, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, cf_sub,
      Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Nat.not_lt] at hc
    have hc' : (qwordAt X 101).toNat ≤ (qwordAt X (j + 5)).toNat := hc
    exact Eventually.done _ ⟨idle, .inl ⟨rfl, .inl hc'⟩⟩
  · simp only [v, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, cf_sub,
      Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Nat.not_lt, Nat.not_le] at hc
    have hc' : (qwordAt X (j + 5)).toNat < (qwordAt X 101).toNat := hc
    clear_value v st0
    sym =>
    kstep 1
    tactic =>
    rename_i k sk
    have hk : k = qwordAt X (j + 5) + 1#64 := by
      simp only [k, qwordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rfl
    have hkn : k.toNat = (qwordAt X (j + 5)).toNat + 1 := by
      have := (qwordAt X 101).isLt
      rw [hk, BitVec.toNat_add]
      simp only [show (1#64).toNat = 1 from rfl]
      omega
    clear_value k sk
    sym =>
    kstep 1
    case h_mem => tactic =>
      addrs
      rw [hdi]
      exact qword_sep 101 hm (by omega) hXl
    case h_len => exact length_qword 101 (by omega)
    kstep 1
    tactic =>
    rename_i v2 st2
    have hv2 : (v2 == BitVec.zero 64) = decide (k = qwordAt X 101) := by
      rw [← sub_beq_zero]
      simp only [v2, qwordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    by_cases e : k = qwordAt X 101
    · have hz : (!v2 == BitVec.zero 64) = false := by rw [hv2, decide_eq_true e]; rfl
      simp only [hz, Bool.false_eq_true, ↓reduceIte]
      have he : (qwordAt X (j + 5)).toNat + 1 = (qwordAt X 101).toNat := by rw [← hkn, e]
      clear hv2 hz
      clear_value v2 st2
      sym =>
      kstep 1
      case h_mem => tactic =>
        addrs
        rw [h11, add_qwords p j 5]
        exact qword_sep (j + 5) hm (by omega) hXl
      case h_len => exact length_qword (j + 5) (by omega)
      kstep 1
      case h_mem => tactic =>
        addrs
        rw [hdi]
        exact qword_sep 100 hm (by omega) hXl
      case h_len => exact length_qword 100 (by omega)
      kstep 1
      tactic =>
      rename_i v3 st3
      refine ite_elim (Effects.All _) _ _ _ (fun hd => ?_) (fun hd => ?_)
      · simp only [v3, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, cf_sub,
          decide_eq_true_eq] at hd
        have hd' : (qwordAt X 100).toNat < (qwordAt X (j + 5)).toNat := hd
        exact Eventually.done _ ⟨idle, .inl ⟨rfl, .inr ⟨he, by omega⟩⟩⟩
      · simp only [v3, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, cf_sub,
          decide_eq_true_eq, Nat.not_lt] at hd
        have hd' : (qwordAt X (j + 5)).toNat ≤ (qwordAt X 100).toNat := hd
        exact Eventually.done _ ⟨idle, .inr (.inr ⟨rfl, he, by omega⟩)⟩
    · have hz : (!v2 == BitVec.zero 64) = true := by rw [hv2, decide_eq_false e]; rfl
      simp only [hz, ↓reduceIte]
      have hne : (qwordAt X (j + 5)).toNat + 1 ≠ (qwordAt X 101).toNat :=
        fun h => e (BitVec.eq_of_toNat_eq (hkn.trans h))
      exact Eventually.done _ ⟨idle, .inr (.inl ⟨rfl, by omega⟩)⟩

/-- Before the fourth walk: the root of `J` goes to `r9` and the root of the block at the quadword
`j` of the concrete state to `r10`. -/
private theorem tip_head (s : MachineData) (X : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (I j : Nat) (hX : 8 * 102 ≤ X.length) (hj : 8 * j + 8 ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (hdi : s.regs.rdi.toBitVec = p) (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * I))
    (h11 : s.regs.r11.toBitVec = p + BitVec.ofNat 64 (8 * j))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Idle s st.data ∧
        st.data.regs.r9.toBitVec = qwordAt X 99 ∧ st.data.regs.r10.toBitVec = qwordAt X j ∧
        st.data.regs.rcx.toBitVec = qwordAt X 97 + 1#64 ∧
        st.data.regs.r8.toBitVec = p + BitVec.ofNat 64 (8 * (I + 49167)) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 441)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 436⟩ := by
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdi]
    exact qword_sep 99 hm (by omega) hXl
  case h_len => exact length_qword 99 (by omega)
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [h11]
    exact qword_sep j hm hj hXl
  case h_len => exact length_qword j hj
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdi]
    exact qword_sep 97 hm (by omega) hXl
  case h_len => exact length_qword 97 (by omega)
  kstep 2
  tactic =>
  rename_i k sk
  refine Eventually.done _ ⟨idle, rfl, rfl, ?_, ?_, rfl⟩
  · simp only [k, qwordAt, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  · addrs
    rw [hdx, show BitVec.ofInt 64 (Int64.toInt 393336) = BitVec.ofNat 64 (8 * 49167) from rfl,
      add_qwords]

/-- The end of one turn of the loop over the blocks: one block fewer is left, and the loop goes on
while that is not 0. -/
private theorem viable_next (s : MachineData) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Unwritten s st.data ∧ st.data.regs.r11 = s.regs.r11 ∧
        st.data.regs.rax.toBitVec = s.regs.rax.toBitVec - 1#64 ∧
        st.pc = (if s.regs.rax.toBitVec - 1#64 = 0#64
          then (onBlockProg n δt).toExecutable.addrOf 456
          else (onBlockProg n δt).toExecutable.addrOf 406))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 453⟩ := by
  have same : ∀ (c : UInt64) (st : StatusFlags),
      Unwritten s { s with regs := { s.regs with rax := c }, status := st } :=
    fun _ _ => kept
  sym =>
  kstep 2
  tactic =>
  rename_i a' st1
  have ha : a' = s.regs.rax.toBitVec - 1#64 := by
    simp only [a', Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  by_cases h0 : s.regs.rax.toBitVec - 1#64 = 0#64
  · have hz : (!a' == BitVec.zero 64) = false := by rw [ha, h0]; rfl
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact Eventually.done _ ⟨same _ _, rfl, ha, (ite_eq_left h0).symm⟩
  · have hz : (!a' == BitVec.zero 64) = true := by rw [ha]; simpa using h0
    simp only [hz, ↓reduceIte]
    exact Eventually.done _ ⟨same _ _, rfl, ha, (ite_eq_right h0).symm⟩

/-- One block of the loop over the blocks of the concrete state `X`, which counts `K` blocks and has
the item of a new block after them: the block at index `m` is viable or not. -/
private theorem viable_turn (s : MachineData) (X : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (K m : Nat) (hK : (qwordAt X 97).toNat = K) (hK16 : K < blockCapacity) (hmK : m ≤ K)
    (hX : 8 * stateQwords ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (hdi : s.regs.rdi.toBitVec = p)
    (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * blockAt K))
    (h11 : s.regs.r11.toBitVec = p + BitVec.ofNat 64 (8 * blockAt (m + 1)))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Unwritten s st.data ∧ st.data.regs.rax = s.regs.rax ∧
        st.data.regs.r11.toBitVec = p + BitVec.ofNat 64 (8 * blockAt m) ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 457 ∧ Viable X (K + 1) (blockAt K) m) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 453 ∧
            ¬ Viable X (K + 1) (blockAt K) m)))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 406⟩ := by
  have hrq : stateQwords = 788864 := rfl
  have hbc : blockCapacity = 16 := rfl
  have hat := blockAt_def K
  have hatm := blockAt_def m
  have hI : 102 ≤ blockAt K := by omega
  have hXI : 8 * (blockAt K + 12) ≤ X.length := by omega
  have hnext : blockAt K + 49167 = blockAt (K + 1) := by rw [blockAt_def, blockAt_def]; omega
  have hXc : 8 * (102 + 49167 * (K + 1)) ≤ X.length := by omega
  have hcount : ∀ c : BitVec 64, c = qwordAt X 97 + 1#64 → c.toNat = K + 1 := by
    intro c hc
    rw [hc, BitVec.toNat_add, hK]
    simp only [show (1#64).toNat = 1 from rfl]
    omega
  have hsub : s.regs.r11.toBitVec - 393336#64 = p + BitVec.ofNat 64 (8 * blockAt m) := by
    have e : blockAt (m + 1) = blockAt m + 49167 := by rw [blockAt_def, blockAt_def]; omega
    rw [h11, e, Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact BitVec.add_sub_cancel _ _
  refine eventually_trans _ _ _ _
    (via_head n s X p R (blockAt K) (blockAt m) hI hXI (by omega) hXl hdi hdx hsub hm) ?_
  rintro ⟨s1, pc1⟩ ⟨hs1, hax1, h111, h9, h10, hcx, h8, hpc1⟩
  dsimp only at hs1 hax1 h111 h9 h10 hcx h8 hpc1
  subst hpc1
  have h11a : s1.regs.r11.toBitVec = p + BitVec.ofNat 64 (8 * blockAt m) := h111.trans hsub
  have hm1 : s1.dmem =⋆ Eq (X.At p) ⋆ R := by rw [hs1.2.2]; exact hm
  refine eventually_trans _ _ _ _
    (via_loop n s1 X p R (K + 1) (by omega) hXc hXl (hcount _ hcx) (by rw [h8, hnext]) hm1) ?_
  rintro ⟨s2, pc2⟩ ⟨hs2, hres⟩
  dsimp only at hs2 hres
  rw [h9, h10] at hres
  have hk2 : Unwritten s s2 := hs1.trans hs2.kept
  have hax2 : s2.regs.rax = s.regs.rax := hs2.2.2.1.trans hax1
  have h112 : s2.regs.r11.toBitVec = p + BitVec.ofNat 64 (8 * blockAt m) := by
    rw [hs2.2.2.2.1]; exact h11a
  rcases hres with ⟨hpc2, ht⟩ | ⟨hpc2 | hpc2, hf⟩
  rotate_left
  · exact Eventually.done _ ⟨hk2, hax2, h112, .inr ⟨hpc2, fun h => by
      rw [h.1] at hf; exact Bool.noConfusion hf⟩⟩
  · subst hpc2
    refine eventually_weaken _ _ _ _ ?_ (via_jmp n s2)
    rintro ⟨s3, pc3⟩ ⟨hs3, hpc3⟩
    exact ⟨hk2.trans hs3.kept, hs3.2.2.1.trans hax2, by rw [hs3.2.2.2.1]; exact h112,
      .inr ⟨hpc3, fun h => by rw [h.1] at hf; exact Bool.noConfusion hf⟩⟩
  subst hpc2
  have hdi2 : s2.regs.rdi.toBitVec = p := by rw [hk2.1.2.2.2.1]; exact hdi
  have hdx2 : s2.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * blockAt K) := by
    rw [hk2.2.1]; exact hdx
  have hm2 : s2.dmem =⋆ Eq (X.At p) ⋆ R := by rw [hk2.2.2]; exact hm
  refine eventually_trans _ _ _ _
    (height_test n s2 X p R (blockAt m) (by omega) (by omega) hXl hdi2 h112 hm2) ?_
  rintro ⟨s3, pc3⟩ ⟨hs3, hres⟩
  dsimp only at hs3 hres
  have hk3 : Unwritten s s3 := hk2.trans hs3.kept
  have hax3 : s3.regs.rax = s.regs.rax := hs3.2.2.1.trans hax2
  have h113 : s3.regs.r11.toBitVec = p + BitVec.ofNat 64 (8 * blockAt m) := by
    rw [hs3.2.2.2.1]; exact h112
  rcases hres with ⟨hpc3, hh⟩ | ⟨hpc3, hh⟩ | ⟨hpc3, he, hh⟩
  · exact Eventually.done _ ⟨hk3, hax3, h113, .inl ⟨hpc3, ht, by
      rcases hh with hh | ⟨h1, h2⟩
      · exact .inl hh
      · exact .inr ⟨h1, .inl h2⟩⟩⟩
  · exact Eventually.done _ ⟨hk3, hax3, h113, .inr ⟨hpc3, fun h => by
      rcases h.2 with h1 | ⟨h1, _⟩
      · omega
      · omega⟩⟩
  subst hpc3
  have hdi3 : s3.regs.rdi.toBitVec = p := by rw [hk3.1.2.2.2.1]; exact hdi
  have hdx3 : s3.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * blockAt K) := by
    rw [hk3.2.1]; exact hdx
  have hm3 : s3.dmem =⋆ Eq (X.At p) ⋆ R := by rw [hk3.2.2]; exact hm
  refine eventually_trans _ _ _ _
    (tip_head n s3 X p R (blockAt K) (blockAt m) (by omega) (by omega) hXl hdi3 hdx3 h113 hm3) ?_
  rintro ⟨s4, pc4⟩ ⟨hs4, h94, h104, hcx4, h84, hpc4⟩
  dsimp only at hs4 h94 h104 hcx4 h84 hpc4
  subst hpc4
  have hk4 : Unwritten s s4 := hk3.trans hs4.kept
  have hm4 : s4.dmem =⋆ Eq (X.At p) ⋆ R := by rw [hk4.2.2]; exact hm
  refine eventually_weaken _ _ _ _ ?_
    (tip_loop n s4 X p R (K + 1) (by omega) hXc hXl (hcount _ hcx4) (by rw [h84, hnext]) hm4)
  rintro ⟨s5, pc5⟩ ⟨hs5, hres⟩
  dsimp only at hs5 hres
  rw [h94, h104] at hres
  refine ⟨hk4.trans hs5.kept, (hs5.2.2.1.trans hs4.2.2.1).trans hax3, ?_, ?_⟩
  · show s5.regs.r11.toBitVec = _
    rw [hs5.2.2.2.1, hs4.2.2.2.1]; exact h113
  · rcases hres with ⟨hpc5, ht5⟩ | ⟨hpc5, hf⟩
    · exact .inl ⟨hpc5, ht, .inr ⟨he, .inr ht5⟩⟩
    · refine .inr ⟨hpc5.elim id id, fun h => ?_⟩
      rcases h.2 with h1 | ⟨_, h2 | h2⟩
      · omega
      · exact hh h2
      · rw [h2] at hf; exact Bool.noConfusion hf

/-- The loop over the blocks of the concrete state `X`, which counts `K` blocks and has the item of
a new block after them: whether one of them is viable. -/
private theorem viable_loop (s : MachineData) (X : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (K : Nat) (hK : (qwordAt X 97).toNat = K) (hK16 : K < blockCapacity)
    (hX : 8 * stateQwords ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (hdi : s.regs.rdi.toBitVec = p)
    (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * blockAt K))
    (hax : s.regs.rax.toBitVec.toNat = K + 1)
    (h11 : s.regs.r11.toBitVec = p + BitVec.ofNat 64 (8 * blockAt (K + 1)))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Unwritten s st.data ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 457 ∧
            ∃ e, e < K + 1 ∧ Viable X (K + 1) (blockAt K) e) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 456 ∧
            ¬ ∃ e, e < K + 1 ∧ Viable X (K + 1) (blockAt K) e)))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 406⟩ := by
  refine tailrec_loop
    (onLoop := fun (k : Nat) st => st.pc = (onBlockProg n δt).toExecutable.addrOf 406 ∧
      Unwritten s st.data ∧ st.data.regs.rax.toBitVec.toNat = k ∧ 1 ≤ k ∧ k ≤ K + 1 ∧
      st.data.regs.r11.toBitVec = p + BitVec.ofNat 64 (8 * blockAt k) ∧
      ∀ e, k ≤ e → e < K + 1 → ¬ Viable X (K + 1) (blockAt K) e)
    (onExit := fun _ st => Unwritten s st.data ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 457 ∧
            ∃ e, e < K + 1 ∧ Viable X (K + 1) (blockAt K) e) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 456 ∧
            ¬ ∃ e, e < K + 1 ∧ Viable X (K + 1) (blockAt K) e)))
    (· < ·) Nat.lt_wfRel.wf (K + 1) ?_ ?_ (fun _ h => h)
  · exact ⟨rfl, Unwritten.refl s, hax, by omega, Nat.le_refl _, h11, fun e h1 h2 => by omega⟩
  · rintro k ⟨st, pc⟩ ⟨hpc, hk, hax', hk1, hkc, h11', hno⟩
    dsimp only at hpc hk hax' h11' hno
    subst hpc
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    refine eventually_trans _ _ _ _
      (viable_turn n st X p R K m hK hK16 (by omega) hX hXl (by rw [hk.1.2.2.2.1]; exact hdi)
        (by rw [hk.2.1]; exact hdx) h11' (by rw [hk.2.2]; exact hm)) ?_
    rintro ⟨st1, pc1⟩ ⟨hk1', hax1, h111, (⟨hpc1, hv⟩ | ⟨hpc1, hv⟩)⟩
    · exact .done _ (.break ⟨hk.trans hk1', .inl ⟨hpc1, m, by omega, hv⟩⟩)
    · dsimp only at hk1' hax1 h111 hpc1
      subst hpc1
      refine eventually_weaken _ _ _ _ ?_ (viable_next n st1)
      rintro ⟨st2, pc2⟩ ⟨hk2, h112, hax2, hpc2⟩
      dsimp only at hk2 h112 hax2 hpc2
      have hlt := st.regs.rax.toBitVec.isLt
      rw [hax'] at hlt
      have hax3 : st2.regs.rax.toBitVec.toNat = m := by
        rw [hax2, hax1, BitVec.toNat_sub, hax']
        simp only [show (1#64).toNat = 1 from rfl]
        omega
      have hno' : ∀ e, m ≤ e → e < K + 1 → ¬ Viable X (K + 1) (blockAt K) e := by
        intro e h1 h2
        by_cases he : e = m
        · rw [he]; exact hv
        · exact hno e (by omega) h2
      by_cases hz : m = 0
      · have h0 : st1.regs.rax.toBitVec - 1#64 = 0#64 := by
          apply BitVec.eq_of_toNat_eq
          rw [← hax2, hax3, hz]; rfl
        rw [ite_eq_left h0] at hpc2
        exact .break ⟨(hk.trans hk1').trans hk2, .inr ⟨hpc2, fun ⟨e, he, hve⟩ =>
          hno' e (by omega) he hve⟩⟩
      · have h0 : ¬ st1.regs.rax.toBitVec - 1#64 = 0#64 := by
          intro h
          have := congrArg BitVec.toNat h
          rw [← hax2, hax3] at this
          simp at this; omega
        rw [ite_eq_right h0] at hpc2
        refine .loop m ⟨hpc2, (hk.trans hk1').trans hk2, hax3, by omega, by omega, ?_, hno'⟩
          (by omega) (fun _ h => h)
        rw [congrArg UInt64.toBitVec h112]; exact h111

set_option maxHeartbeats 1600000 in
/-- The write of `F` of the concrete state `X`: that of the chain state of the item at the quadword
`I`. -/
private theorem move_put (s : MachineData) (X : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (I : Nat) (hI : 102 ≤ I) (hX : 8 * (I + 12) ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (hdi : s.regs.rdi.toBitVec = p) (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * I))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Saved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧
        (st.data.dmem =⋆ Eq ((setQword X 98 (qwordAt X (I + 10))).At p) ⋆ R) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 460)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 457⟩ := by
  have hmX : Holds s.dmem X p R (I + 12) := ⟨hm, hX, hXl⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdx, add_qwords p I 10]
    exact Holds.qword hmX (I + 10) (by omega)
  case h_len => exact Holds.len hmX (I + 10) (by omega)
  kstep 1
  case h_mem => tactic =>
    addrs
    rw [hdi]
    exact Holds.qword hmX 98 (by omega)
  case h_len => exact Holds.len hmX 98 (by omega)
  tactic =>
  sym =>
  kstep 0
  tactic =>
  refine Eventually.done _ ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl, ?_, rfl⟩
  have hs := (Holds.store hmX 98 (qwordAt X (I + 10)) (by omega)).1
  addrs
  rw [hdi]
  exact hs

/-- The update of `F` of the concrete state `X`, which counts `K` blocks and has the item of a new
block after them: from the label `.LblockTaken` to the label `.LblockMoved`. -/
private theorem moves (s : MachineData) (X : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (K : Nat) (hK : (qwordAt X 97).toNat = K) (hK16 : K < blockCapacity)
    (hX : 8 * stateQwords ≤ X.length) (hXl : X.length ≤ 2 ^ 64)
    (hdi : s.regs.rdi.toBitVec = p)
    (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * blockAt K))
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Saved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧
        (st.data.dmem =⋆ Eq ((moveF X (K + 1) (blockAt K)).At p) ⋆ R) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 460)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 362⟩ := by
  have hrq : stateQwords = 788864 := rfl
  have hbc : blockCapacity = 16 := rfl
  have hat := blockAt_def K
  have hI : 102 ≤ blockAt K := by omega
  have hXI : 8 * (blockAt K + 12) ≤ X.length := by omega
  have hnext : blockAt K + 49167 = blockAt (K + 1) := by rw [blockAt_def, blockAt_def]; omega
  have hXc : 8 * (102 + 49167 * (K + 1)) ≤ X.length := by omega
  have hcount : ∀ c : BitVec 64, c = qwordAt X 97 + 1#64 → c.toNat = K + 1 := by
    intro c hc
    rw [hc, BitVec.toNat_add, hK]
    simp only [show (1#64).toNat = 1 from rfl]
    omega
  -- Where `F` stays: the concrete state is as it was.
  have stay : ∀ (st : MachineData) (pc : Int64), Unwritten s st → ¬ MovesF X (K + 1) (blockAt K) →
      pc = (onBlockProg n δt).toExecutable.addrOf 460 →
      Saved s st ∧ st.regs.rdx = s.regs.rdx ∧
        (st.dmem =⋆ Eq ((moveF X (K + 1) (blockAt K)).At p) ⋆ R) ∧
        pc = (onBlockProg n δt).toExecutable.addrOf 460 := by
    intro st pc hk hno hpc
    have e : moveF X (K + 1) (blockAt K) = X := ite_eq_right hno
    rw [e, hk.2.2]
    exact ⟨hk.1, hk.2.1, hm, hpc⟩
  refine eventually_trans _ _ _ _ (down_head n s X p R (blockAt K) hI hXI hXl hdi hdx hm) ?_
  rintro ⟨s1, pc1⟩ ⟨hs1, h9, h10, hcx, h8, hpc1⟩
  dsimp only at hs1 h9 h10 hcx h8 hpc1
  subst hpc1
  refine eventually_trans _ _ _ _ (down_test n s1) ?_
  rintro ⟨s2, pc2⟩ ⟨hs2, h82, h92, h102, hcx2, hres⟩
  dsimp only at hs2 h82 h92 h102 hcx2 hres
  have hk2 : Unwritten s s2 := hs1.kept.trans hs2.kept
  rw [h9, h10] at hres
  rcases hres with ⟨hpc2, e⟩ | ⟨hpc2, e⟩
  · exact Eventually.done _ (stay s2 pc2 hk2 (fun h => h.1 e.symm) hpc2)
  subst hpc2
  have hne : qwordAt X 98 ≠ qwordAt X (blockAt K + 10) := fun h => e h.symm
  have hm2 : s2.dmem =⋆ Eq (X.At p) ⋆ R := by rw [hk2.2.2]; exact hm
  refine eventually_trans _ _ _ _
    (down_loop n s2 X p R (K + 1) (by omega) hXc hXl (by rw [hcx2]; exact hcount _ hcx)
      (by rw [h82, h8, hnext]) hm2) ?_
  rintro ⟨s3, pc3⟩ ⟨hs3, hres⟩
  dsimp only at hs3 hres
  rw [h92, h102, h9, h10] at hres
  have hk3 : Unwritten s s3 := hk2.trans hs3.kept
  rcases hres with ⟨hpc3, ht1⟩ | ⟨hpc3 | hpc3, hf⟩
  rotate_left
  · exact Eventually.done _ (stay s3 pc3 hk3 (fun h => by
      rw [h.2.1] at hf; exact Bool.noConfusion hf) hpc3)
  · subst hpc3
    refine eventually_weaken _ _ _ _ ?_ (down_jmp n s3)
    rintro ⟨s4, pc4⟩ ⟨hs4, hpc4⟩
    exact stay s4 pc4 (hk3.trans hs4.kept) (fun h => by
      rw [h.2.1] at hf; exact Bool.noConfusion hf) hpc4
  subst hpc3
  have hdi3 : s3.regs.rdi.toBitVec = p := by rw [hk3.1.2.2.2.1]; exact hdi
  have hdx3 : s3.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * blockAt K) := by
    rw [hk3.2.1]; exact hdx
  have hm3 : s3.dmem =⋆ Eq (X.At p) ⋆ R := by rw [hk3.2.2]; exact hm
  refine eventually_trans _ _ _ _ (mid_head n s3 X p R (blockAt K) hI hXI hXl hdi3 hdx3 hm3) ?_
  rintro ⟨s4, pc4⟩ ⟨hs4, h94, h104, hcx4, h84, hpc4⟩
  dsimp only at hs4 h94 h104 hcx4 h84 hpc4
  subst hpc4
  have hk4 : Unwritten s s4 := hk3.trans hs4.kept
  have hm4 : s4.dmem =⋆ Eq (X.At p) ⋆ R := by rw [hk4.2.2]; exact hm
  refine eventually_trans _ _ _ _
    (mid_loop n s4 X p R (K + 1) (by omega) hXc hXl (hcount _ hcx4) (by rw [h84, hnext]) hm4) ?_
  rintro ⟨s5, pc5⟩ ⟨hs5, hres⟩
  dsimp only at hs5 hres
  rw [h94, h104] at hres
  have hk5 : Unwritten s s5 := hk4.trans hs5.kept
  rcases hres with ⟨hpc5, ht2⟩ | ⟨hpc5 | hpc5, hf⟩
  rotate_left
  · exact Eventually.done _ (stay s5 pc5 hk5 (fun h => by
      rw [h.2.2.1] at hf; exact Bool.noConfusion hf) hpc5)
  · subst hpc5
    refine eventually_weaken _ _ _ _ ?_ (mid_jmp n s5)
    rintro ⟨s6, pc6⟩ ⟨hs6, hpc6⟩
    exact stay s6 pc6 (hk5.trans hs6.kept) (fun h => by
      rw [h.2.2.1] at hf; exact Bool.noConfusion hf) hpc6
  subst hpc5
  have hdi5 : s5.regs.rdi.toBitVec = p := by rw [hk5.1.2.2.2.1]; exact hdi
  have hdx5 : s5.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * blockAt K) := by
    rw [hk5.2.1]; exact hdx
  have hm5 : s5.dmem =⋆ Eq (X.At p) ⋆ R := by rw [hk5.2.2]; exact hm
  refine eventually_trans _ _ _ _
    (viable_init n s5 X p R (blockAt K) (by omega) hXl hdi5 hdx5 hm5) ?_
  rintro ⟨s6, pc6⟩ ⟨hs6, hax6, h116, hpc6⟩
  dsimp only at hs6 hax6 h116 hpc6
  subst hpc6
  have hk6 : Unwritten s s6 := hk5.trans hs6
  have hdi6 : s6.regs.rdi.toBitVec = p := by rw [hk6.1.2.2.2.1]; exact hdi
  have hdx6 : s6.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * blockAt K) := by
    rw [hk6.2.1]; exact hdx
  have hm6 : s6.dmem =⋆ Eq (X.At p) ⋆ R := by rw [hk6.2.2]; exact hm
  refine eventually_trans _ _ _ _
    (viable_loop n s6 X p R K hK hK16 hX hXl hdi6 hdx6 (hcount _ hax6) (by rw [h116, hnext])
      hm6) ?_
  rintro ⟨s7, pc7⟩ ⟨hs7, hres⟩
  dsimp only at hs7 hres
  have hk7 : Unwritten s s7 := hk6.trans hs7
  rcases hres with ⟨hpc7, hex⟩ | ⟨hpc7, hno⟩
  · subst hpc7
    have e : moveF X (K + 1) (blockAt K) = setQword X 98 (qwordAt X (blockAt K + 10)) :=
      ite_eq_left (⟨hne, ht1, ht2, hex⟩ : MovesF X (K + 1) (blockAt K))
    rw [e]
    refine eventually_weaken _ _ _ _ ?_
      (move_put n s7 X p R (blockAt K) hI hXI hXl (by rw [hk7.1.2.2.2.1]; exact hdi)
        (by rw [hk7.2.1]; exact hdx) (by rw [hk7.2.2]; exact hm))
    rintro ⟨s8, pc8⟩ ⟨hs8, hd8, hm8, hpc8⟩
    exact ⟨hk7.1.trans hs8, hd8.trans hk7.2.1, hm8, hpc8⟩
  · subst hpc7
    refine eventually_weaken _ _ _ _ ?_ (last_jmp n s7)
    rintro ⟨s8, pc8⟩ ⟨hs8, hpc8⟩
    exact stay s8 pc8 (hk7.trans hs8.kept) (fun h => hno h.2.2.2) hpc8

/-- **The update of `F` of the concrete state.** From the label `.LblockTaken`, with the pointer `p`
to the concrete state in `rdi` and in `rdx` the pointer to the item of the new block, after the
update of `hmax`, `J` and `hj` of the concrete state (`justState`), every execution in kraken's
semantics reaches the label `.LblockMoved` with the concrete state changed as `cachedState`
(`OnBlock/Correctness/Model/Caches.lean`) says. `F` is the finalization `F` of the new chain state
when that is another block than `F` with `F` among its ancestors, it is the block with the root `J`
of the concrete state or one of its ancestors, and one of the blocks is viable below it (`Viable`),
in the tree of the blocks of the concrete state and the new block. The stack pointer, the
callee-saved registers, the two pointers (`Saved`) and `rdx` are as they were, and so is the memory
outside the concrete state. -/
public theorem onBlock_moves (s : MachineData) (A B : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (i : Nat)
    (hB : 8 * stateQwords ≤ B.length) (hBl : B.length ≤ 2 ^ 64)
    (hc : blockCount B < blockCapacity)
    (hv : ∀ k < (qwordAt A 5).toNat, (qwordAt A (6 + 6 * k)).toNat < validatorLimit)
    (hdi : s.regs.rdi.toBitVec = p)
    (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (8 * blockAt (blockCount B)))
    (hm : s.dmem =⋆ Eq ((justState n δt A B i).At p) ⋆ R) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Saved s st.data ∧ st.data.regs.rdx = s.regs.rdx ∧
        (st.data.dmem =⋆ Eq ((cachedState n δt A B i).At p) ⋆ R) ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 460)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 362⟩ := by
  have hl := length_justState (n := n) (δt := δt) (i := i) hB hc hv
  have e : blockAt (blockCount B) = 102 + 49167 * blockCount B := rfl
  have h97 : (qwordAt (justState n δt A B i) 97).toNat = blockCount B := by
    rw [qwordAt_justState_of_ne hB hc hv (by omega) (by omega) (by omega),
      qwordAt_eventState_of_lt hB hc hv (by omega)]
    rfl
  exact moves n s (justState n δt A B i) p R (blockCount B) h97 hc (by rw [hl]; exact hB)
    (by rw [hl]; exact hBl) hdi hdx hm

end
end GoldilocksAsm
