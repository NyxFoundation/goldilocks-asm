module

public import GoldilocksAsm.Common.Ac.Subroutines.Blocks

/-! # The subroutine that fills the block table

The execution of `.LblockTable` (`Common/Ac/Program.lean`) in kraken's semantics, in any program
that has it (`blockTable_exec`): it leaves a filled block table (`IsTable`,
`Common/Ac/Subroutines/Table.lean`). The proof follows the program: the zeros (`table_zero`), the
ancestors of each block (`table_parent`, `table_blocks`), the bits of the blocks with the roots `F`
and `J` (`table_masks`), and the tree of the frame with its viable heads (`table_heads`,
`table_end`). Nothing in this file defines how an instruction executes. -/

public section

namespace GoldilocksAsm

open Kraken (WellFormedLayout)
open Std.ExtHashMap

-- The unifier is not to multiply out the place of a block.
attribute [local irreducible] blockAt

/-- The registers the subroutine writes. -/
@[expose] def tableRegs : List Reg64 := [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11]

/-- The place of an entry of the table, as an index register reaches it. -/
theorem entry_addr {x y q : BitVec 64} {i : Nat} (h : x = q) (hy : y = BitVec.ofNat 64 i) :
    x + y * 8#64 + (0 : Int64).toBitVec = q + BitVec.ofNat 64 (8 * i) :=
  (addr_index (b := 0) h hy rfl).trans (by rw [Nat.zero_add])

/-- The displacement `8 * b` into the block at index `i`. -/
theorem block_addr {x p : BitVec 64} {d : Int64} {i b : Nat}
    (h : x = p + BitVec.ofNat 64 (8 * blockAt i)) (hd : d.toBitVec = BitVec.ofNat 64 (8 * b)) :
    x + d.toBitVec = p + BitVec.ofNat 64 (8 * (blockAt i + b)) := addr_add h hd

/-- The pointer to the block before. -/
theorem block_before {x p : BitVec 64} {i : Nat}
    (h : x = p + BitVec.ofNat 64 (8 * blockAt (i + 1))) :
    x - (393336 : Int64).toBitVec = p + BitVec.ofNat 64 (8 * blockAt i) := by
  rw [h, ← next_block (x := p + BitVec.ofNat 64 (8 * blockAt i)) rfl]
  exact BitVec.add_sub_cancel _ _

/-- What the table holds while the ancestors are filled in, with `i` blocks done. -/
structure Filled (B T T' : List UInt8) (i : Nat) : Prop where
  done : ∀ a, a < i → BlockSet B (qwordAt T' a) fun x => AncOf B x a
  zero : ∀ a, i ≤ a → a < 21 → qwordAt T' a = 0#64
  same : SameAbove 21 T T'

/-- What the table holds while the tree of the frame is filled in, with `i` blocks done. -/
structure Marked (B T T' : List UInt8) (i : Nat) : Prop where
  frame : Bits (qwordAt T' 17) fun a => a < i ∧ FrameAt B a
  heads : Bits (qwordAt T' 18) fun a => a < i ∧ HeadAt B a
  viable : BlockSet B (qwordAt T' 19) fun a => ∃ j, j < i ∧ HeadAt B j ∧ AncOf B a j
  keep : ∀ a, a ≠ 17 → a ≠ 18 → a ≠ 19 → qwordAt T' a = qwordAt T a
  length : T'.length = T.length

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {b b' : Nat}
  {s : MachineData} {f : StatusFlags} {p q w : BitVec 64} {R : Mem 64 → Prop} {g : Reg64s}
  {m : Mem 64} {B T S : List UInt8} {k : Nat} {ra : Int64}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

/-- The zeros. -/
private theorem table_zero (hQ : HasAt P blockTable b) (h : Setup p q w R g m B T S k)
    (done : ∀ g' f' m' T', Keeps tableRegs g g' → Setup p q w R g' m' B T' S k →
      g'.get64 .rax = 0#64 → g'.get64 .rdx = p + BitVec.ofNat 64 (8 * blockAt 0) →
      Filled B T T' 0 → Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 9)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have loop : ∀ e j g' f' m' T', j + e = 20 → Keeps tableRegs g g' →
      Setup p q w R g' m' B T' S k → g'.get64 .rax = 0#64 → g'.get64 .rcx = BitVec.ofNat 64 j →
      (∀ a, a < j → qwordAt T' a = 0#64) → SameAbove 21 T T' →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 3)⟩ := by
    intro e
    induction e with
    | zero =>
      intro j g' f' m' T' he hg h' hax hcx hz hs
      have hTl := h'.tableLength
      refine label_step (hQ.code 3 _ rfl) (store_index_step j (hQ.code 4 _ rfl) h'.table (by omega)
        h'.tableLe (entry_addr h'.rsi hcx) hax fun m2 hm2 => inc_step (hQ.code 5 _ rfl)
        (v := BitVec.ofNat 64 (j + 1)) (by rw [hcx]; exact ofNat_succ j) fun f =>
        compare_step (hQ.code 6 _ rfl) (reads_reg (v := BitVec.ofNat 64 (j + 1)) rfl)
        (reads_const (v := BitVec.ofNat 64 21) rfl) fun f _ hcf =>
        jb_step _ (hQ.code 7 _ rfl) (hQ.label _ 3 rfl) hcf (fun hlt => ?_) fun _ =>
        lea_step (hQ.code 8 _ rfl) (addr_of (j := 102) h'.rdi rfl) ?_)
      · rw [toNat_small (by omega), toNat_small (by decide)] at hlt; omega
      · refine done _ _ _ _ ((hg.set (by decide) _).set (by decide) _)
          ((h'.setTable hm2 (length_setQword _ (by omega))).regs rfl rfl rfl) hax
          (by rw [blockAt_eq]; rfl) ⟨fun a ha => absurd ha (Nat.not_lt_zero a), fun a _ ha => ?_,
          hs.trans (SameAbove.set _ (by omega) (by omega))⟩
        by_cases e : a = j
        · rw [e, qwordAt_setQword_self _ (by omega)]
        · rw [qwordAt_setQword_ne _ (by omega) e]; exact hz a (by omega)
    | succ e ih =>
      intro j g' f' m' T' he hg h' hax hcx hz hs
      have hTl := h'.tableLength
      refine label_step (hQ.code 3 _ rfl) (store_index_step j (hQ.code 4 _ rfl) h'.table (by omega)
        h'.tableLe (entry_addr h'.rsi hcx) hax fun m2 hm2 => inc_step (hQ.code 5 _ rfl)
        (v := BitVec.ofNat 64 (j + 1)) (by rw [hcx]; exact ofNat_succ j) fun f =>
        compare_step (hQ.code 6 _ rfl) (reads_reg (v := BitVec.ofNat 64 (j + 1)) rfl)
        (reads_const (v := BitVec.ofNat 64 21) rfl) fun f _ hcf =>
        jb_step _ (hQ.code 7 _ rfl) (hQ.label _ 3 rfl) hcf (fun _ => ?_) fun hge => ?_)
      · refine ih (j + 1) _ _ _ _ (by omega) (hg.set (by decide) _)
          ((h'.setTable hm2 (length_setQword _ (by omega))).regs rfl rfl rfl) hax rfl
          (fun a ha => ?_) (hs.trans (SameAbove.set _ (by omega) (by omega)))
        by_cases e : a = j
        · rw [e, qwordAt_setQword_self _ (by omega)]
        · rw [qwordAt_setQword_ne _ (by omega) e]; exact hz a (by omega)
      · rw [toNat_small (by omega), toNat_small (by decide)] at hge; omega
  refine label_step (hQ.code 0 _ rfl) (clear_step (hQ.code 1 _ rfl) fun f =>
    clear_step (hQ.code 2 _ rfl) fun f => ?_)
  exact loop 20 0 _ _ _ _ rfl (((Keeps.refl _ g).set (by decide) _).set (by decide) _)
    (h.regs rfl rfl rfl) rfl rfl (fun a ha => absurd ha (Nat.not_lt_zero a)) (SameAbove.refl 21 T)

/-- The search for the parent of the block at index `i`, whose bit is in `r8`: the set of the block
goes to `r8`. -/
private theorem table_parent (hQ : HasAt P blockTable b) (h : Setup p q w R g m B T S k)
    (hw : ParentsFirst (tree B)) (hc : blockCount B ≤ 16) {i : Nat} (hi : i < blockCount B)
    (hT : ∀ a, a < i → BlockSet B (qwordAt T a) fun x => AncOf B x a)
    (hax : g.get64 .rax = BitVec.ofNat 64 i)
    (hdx : g.get64 .rdx = p + BitVec.ofNat 64 (8 * blockAt i)) (h8 : g.get64 .r8 = 1#64 <<< i)
    (done : ∀ g' f', Keeps [.r8, .r9, .r10, .r11] g g' →
      (BlockSet B (g'.get64 .r8) fun x => AncOf B x i) →
      Runs ⟨stateOf s g' f' m, (exe).addrOf (b + 27)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf (b + 14)⟩ := by
  have hBl := h.stateLength
  have hTl := h.tableLength
  have hat := blockAt_eq i
  refine compare_step (hQ.code 14 _ rfl) (reads_mem (blockAt i + 1) h.mem (by omega) h.stateLe
    (block_addr hdx rfl) rfl) (reads_const (v := 0#64) rfl) fun f hz _ =>
    jz_step _ (hQ.code 15 _ rfl) (hQ.label _ 27 rfl) hz (fun h0 => ?_) fun h0 => ?_
  · refine done _ _ (Keeps.refl _ g) ?_
    rw [h8]
    exact (Bits.one (by omega)).congr fun a _ =>
      ⟨fun e => ⟨by omega, (anc_root hw (by omega) hi h0).2 e⟩,
        fun h => (anc_root hw h.1 hi h0).1 h.2⟩
  obtain ⟨j, hj, hroot, habove⟩ := anc_parent hw hi h0
  have loop : ∀ l g' f', l ≤ i → Keeps [.r8, .r9, .r10, .r11] g g' → g'.get64 .r8 = 1#64 <<< i →
      g'.get64 .r9 = qwordAt B (blockAt i + 2) → g'.get64 .r10 = BitVec.ofNat 64 l →
      g'.get64 .r11 = p + BitVec.ofNat 64 (8 * blockAt l) → j < l →
      Runs ⟨stateOf s g' f' m, (exe).addrOf (b + 19)⟩ := by
    intro l
    induction l with
    | zero => intro _ _ _ _ _ _ _ _ hjl; exact absurd hjl (Nat.not_lt_zero j)
    | succ l ih =>
      intro g' f' hl hg h8' h9 h10 h11 hjl
      have h' := h.keeps hg (by decide)
      have hatl := blockAt_eq l
      refine label_step (hQ.code 19 _ rfl) (test_step (hQ.code 20 _ rfl) h10 fun f hz =>
        jz_step _ (hQ.code 21 _ rfl) (hQ.label _ 27 rfl) hz (fun e => ?_) fun _ => ?_)
      · have := congrArg BitVec.toNat e
        rw [toNat_small (by omega)] at this
        exact absurd this (Nat.succ_ne_zero l)
      refine dec_step (hQ.code 22 _ rfl) (v := BitVec.ofNat 64 l)
        (by rw [h10, ← ofNat_succ l]; exact BitVec.add_sub_cancel _ _) fun f _ =>
        sub_step (hQ.code 23 _ rfl) (reads_const rfl) rfl (block_before h11) fun f _ _ =>
        compare_step (hQ.code 24 _ rfl) (reads_mem (blockAt l) h'.mem (by omega) h.stateLe
          (BitVec.add_zero _) rfl) (reads_reg h9) fun f hz _ =>
        jnz_step _ (hQ.code 25 _ rfl) (hQ.label _ 19 rfl) hz (fun hne => ?_) fun he => ?_
      · refine ih _ _ (by omega) ((hg.set (by decide) _).set (by decide) _) h8' h9 rfl rfl ?_
        have : j ≠ l := fun e => hne (by rw [← e]; exact hroot)
        omega
      · have hjl' : l = j := blockRoot_inj' hw (by omega) (by omega)
          (congrArg BitVec.toNat (he.trans hroot.symm))
        refine or_step (hQ.code 26 _ rfl) (reads_index l h'.table (by omega) h.tableLe
          (entry_addr h'.rsi rfl) rfl) h8' fun f => ?_
        refine done _ _ (((hg.set (by decide) _).set (by decide) _).set (by decide) _) ?_
        rw [get64_set64_self]
        refine ((Bits.one (i := i) (by omega)).or (hT l (by omega))).congr fun a _ => ?_
        rw [hjl']
        constructor
        · rintro (e | ⟨h1, h2⟩)
          · exact ⟨by omega, (habove a (by omega)).2 (.inl e)⟩
          · exact ⟨h1, (habove a h1).2 (.inr h2)⟩
        · rintro ⟨h1, h2⟩
          exact ((habove a h1).1 h2).imp id fun h => ⟨h1, h⟩
  refine mov_step (hQ.code 16 _ rfl) (reads_mem (blockAt i + 2) h.mem (by omega) h.stateLe
    (block_addr hdx rfl) rfl) (mov_step (hQ.code 17 _ rfl) (reads_reg hax)
    (mov_step (hQ.code 18 _ rfl) (reads_reg hdx) ?_))
  exact loop i _ _ (Nat.le_refl i) (((Keeps.refl _ g).set (by decide) _).set (by decide) _ |>.set
    (by decide) _) h8 rfl rfl rfl hj

/-- The loop over the blocks that fills in their ancestors. -/
private theorem table_blocks (hQ : HasAt P blockTable b) (hw : ParentsFirst (tree B))
    (hc : blockCount B ≤ 16)
    (done : ∀ g' f' m' T', Keeps tableRegs g g' → Setup p q w R g' m' B T' S k →
      Filled B T T' (blockCount B) → Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 32)⟩) :
    ∀ d i g' f' m' T', i + d = blockCount B → Keeps tableRegs g g' →
      Setup p q w R g' m' B T' S k → g'.get64 .rax = BitVec.ofNat 64 i →
      g'.get64 .rdx = p + BitVec.ofNat 64 (8 * blockAt i) → Filled B T T' i →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 9)⟩ := by
  have hbc : blockCount B = (qwordAt B 97).toNat := rfl
  intro d
  induction d with
  | zero =>
    intro i g' f' m' T' hi hg h' hax _ hF
    have hBl := h'.stateLength
    refine label_step (hQ.code 9 _ rfl) (compare_step (hQ.code 10 _ rfl) (reads_reg hax)
      (reads_mem 97 h'.mem (by omega) h'.stateLe (addr_of h'.rdi rfl) rfl) fun f _ hcf =>
      jae_step _ (hQ.code 11 _ rfl) (hQ.label _ 32 rfl) hcf (fun _ => ?_) fun hlt => ?_)
    · exact done _ _ _ _ hg h' (by rw [show blockCount B = i by omega]; exact hF)
    · rw [toNat_small (by omega)] at hlt; omega
  | succ d ih =>
    intro i g' f' m' T' hi hg h' hax hdx hF
    have hBl := h'.stateLength
    have hTl := h'.tableLength
    refine label_step (hQ.code 9 _ rfl) (compare_step (hQ.code 10 _ rfl) (reads_reg hax)
      (reads_mem 97 h'.mem (by omega) h'.stateLe (addr_of h'.rdi rfl) rfl) fun f _ hcf =>
      jae_step _ (hQ.code 11 _ rfl) (hQ.label _ 32 rfl) hcf (fun hge => ?_) fun _ => ?_)
    · rw [toNat_small (by omega)] at hge; omega
    refine const_step (hQ.code 12 _ rfl) (c := 1#64) rfl (shlx_step (hQ.code 13 _ rfl) (x := 1#64)
      (k := i) rfl ((congrArg BitVec.toNat hax).trans (toNat_small (by omega))) (by omega) ?_)
    refine table_parent hQ (h'.regs rfl rfl rfl) hw hc (show i < blockCount B by omega) hF.done hax
      hdx rfl fun g2 f2 hg2 h8 => ?_
    have h2 := (h'.regs (g' := (g'.set64 .r8 1#64).set64 .r8 (1#64 <<< i)) rfl rfl rfl).keeps hg2
      (by decide)
    have hax2 : g2.get64 .rax = BitVec.ofNat 64 i := (hg2 .rax (by decide)).trans hax
    have hdx2 : g2.get64 .rdx = p + BitVec.ofNat 64 (8 * blockAt i) :=
      (hg2 .rdx (by decide)).trans hdx
    have hg02 : Keeps tableRegs g g2 := ((hg.set (by decide) _).set (by decide) _).trans
      (hg2.mono (by decide))
    refine label_step (hQ.code 27 _ rfl) (store_index_step i (hQ.code 28 _ rfl) h2.table (by omega)
      h2.tableLe (entry_addr h2.rsi hax2) rfl fun m3 hm3 => inc_step (hQ.code 29 _ rfl)
      (v := BitVec.ofNat 64 (i + 1)) (by rw [hax2]; exact ofNat_succ i) fun f =>
      add_const_step (hQ.code 30 _ rfl) (next_block hdx2) fun f =>
      jump_step _ (hQ.code 31 _ rfl) (hQ.label _ 9 rfl) ?_)
    refine ih (i + 1) _ _ _ _ (by omega) ((hg02.set (by decide) _).set (by decide) _)
      ((h2.setTable hm3 (length_setQword _ (by omega))).regs rfl rfl rfl) rfl rfl
      ⟨fun a ha => ?_, fun a h1 h2 => ?_, hF.same.trans (SameAbove.set _ (by omega) (by omega))⟩
    · by_cases e : a = i
      · rw [e, qwordAt_setQword_self _ (by omega)]; exact h8
      · rw [qwordAt_setQword_ne _ (by omega) e]; exact hF.done a (by omega)
    · rw [qwordAt_setQword_ne _ (by omega) (by omega)]; exact hF.zero a (by omega) h2

/-- The bits of the blocks with the roots `F` and `J`, and the ancestors of `F` as the first
ancestor candidates. -/
private theorem table_masks (hQ : HasAt P blockTable b) (hI : HasAt P blockIndex b')
    (h : Setup p q w R g m B T S (k + 1)) (hc : blockCount B ≤ 16) (hk : 8 * (k + 1) ≤ S.length)
    (done : ∀ g' f' m' T' S', Keeps tableRegs g g' → Setup p q w R g' m' B T' S' (k + 1) →
      SameAbove (k + 1) S S' → g'.get64 .rax = 0#64 →
      g'.get64 .rdx = p + BitVec.ofNat 64 (8 * blockAt 0) →
      g'.get64 .r9 = 1#64 <<< indexOf B (qwordAt B 98) →
      g'.get64 .r11 = 1#64 <<< indexOf B (qwordAt B 99) →
      T' = setQword T 20 (qwordAt T (indexOf B (qwordAt B 98))) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 45)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf (b + 32)⟩ := by
  have hBl := h.stateLength
  have hTl := h.tableLength
  have hl1 := indexOf_le hc (qwordAt B 98)
  have hl2 := indexOf_le hc (qwordAt B 99)
  refine label_step (hQ.code 32 _ rfl) (mov_step (hQ.code 33 _ rfl) (reads_mem 98 h.mem (by omega)
    h.stateLe (addr_of h.rdi rfl) rfl) (call_sub _ (hQ.code 34 _ rfl) (hI.label _ 0 rfl)
    (h.regs rfl rfl rfl) hk fun m1 S1 h1 hS1 hra1 => ?_))
  refine blockIndex_exec hI h1 (r := qwordAt B 98) rfl hc (by rw [hS1.1]; exact hk) hra1
    fun g2 f2 hg2 h2 hax2 => ?_
  have hg02 : Keeps tableRegs g g2 :=
    ((((Keeps.refl (.rsp :: tableRegs) g).set (by decide) _).set (by decide) _).trans
      (hg2.mono (by decide))).restore (h2.rsp.trans h.rsp.symm)
  refine const_step (hQ.code 35 _ rfl) (c := 1#64) rfl (shlx_step (hQ.code 36 _ rfl) (x := 1#64)
    (k := indexOf B (qwordAt B 98)) rfl
    ((congrArg BitVec.toNat hax2).trans (toNat_small (by omega))) (by omega)
    (mov_step (hQ.code 37 _ rfl) (reads_index (indexOf B (qwordAt B 98)) h2.table
      (by omega) h2.tableLe (entry_addr h2.rsi hax2) rfl) (store_step 20 (hQ.code 38 _ rfl) h2.table
      (by omega) h2.tableLe (addr_of h2.rsi rfl) rfl fun m3 hm3 => ?_)))
  have h3 := h2.setTable hm3 (length_setQword _ (by omega))
  have hS1k : 8 * (k + 1) ≤ S1.length := by rw [hS1.1]; exact hk
  refine mov_step (hQ.code 39 _ rfl) (reads_mem 99 h3.mem (by omega)
    h.stateLe (addr_of h3.rdi rfl) rfl) (call_sub _ (hQ.code 40 _ rfl) (hI.label _ 0 rfl)
    (h3.regs rfl rfl rfl) hS1k fun m4 S4 h4 hS4 hra4 => ?_)
  refine blockIndex_exec hI h4 (r := qwordAt B 99) rfl hc (by rw [hS4.1]; exact hS1k) hra4
    fun g5 f5 hg5 h5 hax5 => ?_
  have hg25 : Keeps (.rsp :: tableRegs) g2 g5 :=
    ((((((Keeps.refl (.rsp :: tableRegs) g2).set (by decide) _).set (by decide) _).set
      (by decide) _).set (by decide) _).set (by decide) _).trans (hg5.mono (by decide))
  have h95 : g5.get64 .r9 = 1#64 <<< indexOf B (qwordAt B 98) := (hg5 .r9 (by decide)).trans rfl
  refine const_step (hQ.code 41 _ rfl) (c := 1#64) rfl (shlx_step (hQ.code 42 _ rfl) (x := 1#64)
    (k := indexOf B (qwordAt B 99)) rfl
    ((congrArg BitVec.toNat hax5).trans (toNat_small (by omega))) (by omega)
    (clear_step (hQ.code 43 _ rfl) fun f => lea_step (hQ.code 44 _ rfl)
      (addr_of (j := 102) h5.rdi rfl) ?_))
  exact done _ _ _ _ _ ((((((hg02.mono (by decide)).trans hg25).restore
      (h5.rsp.trans h.rsp.symm)).set (by decide) _).set (by decide) _ |>.set (by decide) _).set
      (by decide) _) (h5.regs rfl rfl rfl) (hS1.trans hS4) rfl (by rw [blockAt_eq]; rfl) h95 rfl rfl

/-- The set of the block at index `i`, when the block is taken into account. -/
theorem range_succ {φ : Nat → Prop} {x y : BitVec 64} {i : Nat} (hi : i < 64)
    (h : Bits x fun a => a < i ∧ φ a) (hp : φ i) (e : y = x ||| 1#64 <<< i) :
    Bits y fun a => a < i + 1 ∧ φ a := by
  rw [e]
  refine (h.or (Bits.one hi)).congr fun a _ => ⟨?_, fun h => ?_⟩
  · rintro (h | rfl)
    · exact ⟨by omega, h.2⟩
    · exact ⟨by omega, hp⟩
  · by_cases e : a = i
    · exact .inr e
    · exact .inl ⟨by omega, h.2⟩

/-- The set of the block at index `i`, when the block is left out. -/
theorem range_skip {φ : Nat → Prop} {x : BitVec 64} {i : Nat}
    (h : Bits x fun a => a < i ∧ φ a) (hp : ¬ φ i) : Bits x fun a => a < i + 1 ∧ φ a :=
  h.congr fun a _ => ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨by
    by_cases e : a = i
    · exact absurd (e ▸ h.2) hp
    · omega, h.2⟩⟩

/-- The loop over the blocks that fills in the tree of the frame, the viable heads and their
ancestors. -/
private theorem table_heads (hQ : HasAt P blockTable b) (hc : blockCount B ≤ 16)
    (hT : ∀ a, a < blockCount B → BlockSet B (qwordAt T a) fun x => AncOf B x a)
    (done : ∀ g' f' m' T', Keeps tableRegs g g' → Setup p q w R g' m' B T' S k →
      Marked B T T' (blockCount B) → Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 72)⟩) :
    ∀ d i g' f' m' T', i + d = blockCount B → Keeps tableRegs g g' →
      Setup p q w R g' m' B T' S k → g'.get64 .rax = BitVec.ofNat 64 i →
      g'.get64 .rdx = p + BitVec.ofNat 64 (8 * blockAt i) →
      g'.get64 .r9 = 1#64 <<< indexOf B (qwordAt B 98) →
      g'.get64 .r11 = 1#64 <<< indexOf B (qwordAt B 99) → Marked B T T' i →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 45)⟩ := by
  have hbc : blockCount B = (qwordAt B 97).toNat := rfl
  have hl1 := indexOf_le hc (qwordAt B 98)
  have hl2 := indexOf_le hc (qwordAt B 99)
  intro d
  induction d with
  | zero =>
    intro i g' f' m' T' hi hg h' hax _ _ _ hM
    have hBl := h'.stateLength
    refine label_step (hQ.code 45 _ rfl) (compare_step (hQ.code 46 _ rfl) (reads_reg hax)
      (reads_mem 97 h'.mem (by omega) h'.stateLe (addr_of h'.rdi rfl) rfl) fun f _ hcf =>
      jae_step _ (hQ.code 47 _ rfl) (hQ.label _ 72 rfl) hcf (fun _ => ?_) fun hlt => ?_)
    · exact done _ _ _ _ hg h' (by rw [show blockCount B = i by omega]; exact hM)
    · rw [toNat_small (by omega)] at hlt; omega
  | succ d ih =>
    intro i g' f' m' T' hi hg h' hax hdx h9 h11 hM
    have hBl := h'.stateLength
    have hTl := h'.tableLength
    have hat := blockAt_eq i
    have hic : i < blockCount B := by omega
    refine label_step (hQ.code 45 _ rfl) (compare_step (hQ.code 46 _ rfl) (reads_reg hax)
      (reads_mem 97 h'.mem (by omega) h'.stateLe (addr_of h'.rdi rfl) rfl) fun f _ hcf =>
      jae_step _ (hQ.code 47 _ rfl) (hQ.label _ 72 rfl) hcf (fun hge => ?_) fun _ => ?_)
    · rw [toNat_small (by omega)] at hge; omega
    -- The end of the turn.
    have next : ∀ g2 f2 m2 T2, Keeps [.rcx, .r8, .r10] g' g2 → Setup p q w R g2 m2 B T2 S k →
        Marked B T T2 (i + 1) → Runs ⟨stateOf s g2 f2 m2, (exe).addrOf (b + 68)⟩ := by
      intro g2 f2 m2 T2 hg2 h2 hM2
      refine label_step (hQ.code 68 _ rfl) (inc_step (hQ.code 69 _ rfl)
        (v := BitVec.ofNat 64 (i + 1))
        (by rw [hg2 .rax (by decide), hax]; exact ofNat_succ i) fun f =>
        add_const_step (hQ.code 70 _ rfl) (next_block ((hg2 .rdx (by decide)).trans hdx)) fun f =>
        jump_step _ (hQ.code 71 _ rfl) (hQ.label _ 45 rfl) ?_)
      exact ih (i + 1) _ _ _ _ (by omega)
        (((hg.trans (hg2.mono (by decide))).set (by decide) _).set (by decide) _)
        (h2.regs rfl rfl rfl) rfl rfl ((hg2 .r9 (by decide)).trans h9)
        ((hg2 .r11 (by decide)).trans h11) hM2
    have hTi : qwordAt T' i = qwordAt T i := hM.keep i (by omega) (by omega) (by omega)
    have hset := hT i hic
    -- Ancestry of `F` and of `J`, as a bit of the set of the block.
    have htest : ∀ r : BitVec 64, indexOf B r ≤ 16 →
        (qwordAt T i &&& 1#64 <<< indexOf B r = 0#64 ↔
          ¬ anc (tree B) r.toNat (blockRoot B i) = true) := fun r hr => by
      rw [hset.test (by omega), anc_index hc r]; exact Iff.rfl
    refine mov_step (hQ.code 48 _ rfl) (v := qwordAt T i) (reads_index i h'.table (by omega)
      h'.tableLe (entry_addr h'.rsi hax) hTi) (test_bits_step (hQ.code 49 _ rfl)
      (reads_reg (v := qwordAt T i) rfl) (reads_reg h9) fun f hz => jz_step _ (hQ.code 50 _ rfl)
      (hQ.label _ 68 rfl) hz (fun h0 => ?_) fun h0 => ?_)
    · have hnF : ¬ FrameAt B i := (htest _ hl1).1 h0
      have hnH : ¬ HeadAt B i := fun h => hnF h.1
      refine next _ _ _ _ ((Keeps.refl _ g').set (by decide) _) (h'.regs rfl rfl rfl)
        ⟨range_skip hM.frame hnF, range_skip hM.heads hnH, hM.viable.congr fun a _ => ?_,
          hM.keep, hM.length⟩
      refine and_congr_right fun _ => exists_congr fun j => ⟨fun h => ⟨by omega, h.2⟩,
        fun h => ⟨?_, h.2⟩⟩
      by_cases e : j = i
      · exact absurd (e ▸ h.2.1) hnH
      · omega
    have hFi : FrameAt B i := Classical.not_not.1 (mt (htest _ hl1).2 h0)
    refine const_step (hQ.code 51 _ rfl) (c := 1#64) rfl (shlx_step (hQ.code 52 _ rfl) (x := 1#64)
      (k := i) rfl ((congrArg BitVec.toNat hax).trans (toNat_small (by omega))) (by omega)
      (or_mem_step 17 (hQ.code 53 _ rfl) h'.table (by omega) h'.tableLe (addr_of h'.rsi rfl)
        (v := 1#64 <<< i) rfl fun f m2 hm2 => ?_))
    have h2 := h'.setTable hm2 (length_setQword _ (by omega))
    generalize hT2 : setQword T' 17 (qwordAt T' 17 ||| 1#64 <<< i) = T2 at h2
    have hT2l := h2.tableLength
    have q17 : qwordAt T2 17 = qwordAt T' 17 ||| 1#64 <<< i := by
      rw [← hT2]; exact qwordAt_setQword_self _ (by omega)
    have qne : ∀ a, a ≠ 17 → qwordAt T2 a = qwordAt T' a := fun a ha => by
      rw [← hT2]; exact qwordAt_setQword_ne _ (by omega) ha
    have hframe := range_succ (by omega) hM.frame hFi q17
    have hg2 : Keeps [.rcx, .r8, .r10] g' (((g'.set64 .r8 (qwordAt T i)).set64 .r10 1#64).set64 .r10
        (1#64 <<< i)) :=
      ((((Keeps.refl _ g').set (by decide) _).set (by decide) _).set (by decide) _)
    generalize hgg : ((g'.set64 .r8 (qwordAt T i)).set64 .r10 1#64).set64 .r10 (1#64 <<< i) = g2
      at hg2
    have h82 : g2.get64 .r8 = qwordAt T i := by rw [← hgg]; rfl
    have h102 : g2.get64 .r10 = 1#64 <<< i := by rw [← hgg]; rfl
    have h2 := h2.keeps hg2 (by decide)
    have hdx2 := (hg2 .rdx (by decide)).trans hdx
    -- The block is no viable head.
    have skip : ∀ g3 f3, Keeps [.rcx] g2 g3 → ¬ HeadAt B i →
        Runs ⟨stateOf s g3 f3 m2, (exe).addrOf (b + 68)⟩ := by
      intro g3 f3 hg3 hnH
      refine next _ _ _ _ (hg2.trans (hg3.mono (by decide))) (h2.keeps hg3 (by decide))
        ⟨hframe, by rw [qne 18 (by omega)]; exact range_skip hM.heads hnH,
          by
            rw [qne 19 (by omega)]
            refine hM.viable.congr fun a _ => and_congr_right fun _ => exists_congr fun j =>
              ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨?_, h.2⟩⟩
            by_cases e : j = i
            · exact absurd (e ▸ h.2.1) hnH
            · omega,
          fun a h1 h2 h3 => (qne a h1).trans (hM.keep a h1 h2 h3), by
            rw [← hM.length, ← hT2]; exact length_setQword _ (by omega)⟩
    -- The block is a viable head.
    have keep : ∀ g3 f3, Keeps [.rcx] g2 g3 → HeadAt B i →
        Runs ⟨stateOf s g3 f3 m2, (exe).addrOf (b + 65)⟩ := by
      intro g3 f3 hg3 hH
      have h3 := h2.keeps hg3 (by decide)
      refine label_step (hQ.code 65 _ rfl) (or_mem_step 18 (hQ.code 66 _ rfl) h3.table (by omega)
        h3.tableLe (addr_of h3.rsi rfl) ((hg3 .r10 (by decide)).trans h102) fun f m4 hm4 => ?_)
      have h4 := h3.setTable hm4 (length_setQword _ (by omega))
      have hl4 := h4.tableLength
      refine or_mem_step 19 (hQ.code 67 _ rfl) h4.table (by omega)
        h4.tableLe (addr_of h4.rsi rfl) ((hg3 .r8 (by decide)).trans h82) fun f m5 hm5 => ?_
      have h5 := h4.setTable hm5 (length_setQword _ (by omega))
      refine next _ _ _ _ (hg2.trans (hg3.mono (by decide))) h5
        ⟨?_, ?_, ?_, fun a h1 h2 h3 => ?_, by
          rw [length_setQword _ (by omega), length_setQword _ (by omega), ← hT2,
            length_setQword _ (by omega)]
          exact hM.length⟩
      · rw [qwordAt_setQword_ne _ (by omega) (by omega),
          qwordAt_setQword_ne _ (by omega) (by omega)]
        exact hframe
      · rw [qwordAt_setQword_ne _ (by omega) (by omega), qwordAt_setQword_self _ (by omega),
          qne 18 (by omega)]
        exact range_succ (by omega) hM.heads hH rfl
      · rw [qwordAt_setQword_self _ (by omega), qwordAt_setQword_ne _ (by omega) (by omega),
          qne 19 (by omega)]
        refine (hM.viable.or hset).congr fun a _ => ⟨?_, ?_⟩
        · rintro (⟨h1, j, h2, h3⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, j, by omega, h3⟩
          · exact ⟨h1, i, by omega, hH, h2⟩
        · rintro ⟨h1, j, h2, h3, h4⟩
          by_cases e : j = i
          · exact .inr ⟨h1, e ▸ h4⟩
          · exact .inl ⟨h1, j, by omega, h3, h4⟩
      · rw [qwordAt_setQword_ne _ (by omega) h3, qwordAt_setQword_ne _ (by omega) h2, qne a h1]
        exact hM.keep a h1 h2 h3
    have hviable : HeadAt B i ↔ (heightMax B ≤ (qwordAt B (blockAt i + 5)).toNat ∨
        ((qwordAt B (blockAt i + 5)).toNat + 1 = heightMax B ∧ (heightJ B + 1 < heightMax B ∨
          anc (tree B) (rootJ B) (blockRoot B i) = true))) := by
      unfold HeadAt viable
      rw [decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hFi, h⟩⟩
    have hmx : heightMax B = (qwordAt B 101).toNat := rfl
    have hhj : heightJ B = (qwordAt B 100).toNat := rfl
    have hlt := (qwordAt B 101).isLt
    refine mov_step (hQ.code 54 _ rfl) (v := qwordAt B (blockAt i + 5)) (reads_mem (blockAt i + 5)
      h2.mem (by omega) h2.stateLe (block_addr hdx2 rfl) rfl) (compare_step (hQ.code 55 _ rfl)
      (reads_reg (v := qwordAt B (blockAt i + 5)) (get64_set64_self _ _ _))
      (reads_mem 101 h2.mem (by omega) h2.stateLe
      (addr_of h2.rdi rfl) rfl) fun f _ hcf => jae_step _ (hQ.code 56 _ rfl) (hQ.label _ 65 rfl) hcf
      (fun hge => keep _ _ ((Keeps.refl _ g2).set (by decide) _) (hviable.2 (.inl (by omega))))
      fun hlt1 => ?_)
    have hsucc : (qwordAt B (blockAt i + 5) + 1#64).toNat =
        (qwordAt B (blockAt i + 5)).toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl]; omega
    refine inc_step (hQ.code 57 _ rfl) (v := qwordAt B (blockAt i + 5) + 1#64)
      (by rw [get64_set64_self]) fun f => compare_step (hQ.code 58 _ rfl)
      (reads_reg (get64_set64_self _ _ _)) (reads_mem 101 h2.mem (by omega) h2.stateLe
      (addr_of h2.rdi rfl) rfl) fun f hz _ => jnz_step _ (hQ.code 59 _ rfl) (hQ.label _ 68 rfl) hz
      (fun hne => skip _ _ (((Keeps.refl _ g2).set (by decide) _).set (by decide) _) fun hH => ?_)
      fun he => ?_
    · rcases hviable.1 hH with h | ⟨h, -⟩
      · omega
      · exact hne (BitVec.eq_of_toNat_eq (by rw [hsucc, h, hmx]))
    have he' := congrArg BitVec.toNat he
    rw [hsucc] at he'
    have hg3 : ∀ v : BitVec 64, Keeps [.rcx] g2 (((g2.set64 .rcx (qwordAt B (blockAt i + 5))).set64
        .rcx (qwordAt B (blockAt i + 5) + 1#64)).set64 .rcx v) := fun v =>
      ((((Keeps.refl _ g2).set (by decide) _).set (by decide) _).set (by decide) _)
    refine mov_step (hQ.code 60 _ rfl) (v := qwordAt B (blockAt i + 5)) (reads_mem (blockAt i + 5)
      h2.mem (by omega) h2.stateLe (block_addr hdx2 rfl) rfl) (compare_step (hQ.code 61 _ rfl)
      (reads_mem 100 h2.mem (by omega) h2.stateLe (addr_of h2.rdi rfl) rfl)
      (reads_reg (get64_set64_self _ _ _)) fun f _ hcf => jb_step _ (hQ.code 62 _ rfl)
      (hQ.label _ 65 rfl) hcf
      (fun hj => keep _ _ (hg3 _) (hviable.2 (.inr ⟨by omega, .inl (by omega)⟩)))
      fun hj => test_bits_step (hQ.code 63 _ rfl)
        (reads_reg ((hg3 _ .r8 (by decide)).trans h82))
        (reads_reg ((hg3 _ .r11 (by decide)).trans ((hg2 .r11 (by decide)).trans h11))) fun f hz =>
        jz_step _ (hQ.code 64 _ rfl) (hQ.label _ 68 rfl) hz
        (fun h0 => skip _ _ (hg3 _) fun hH => ?_)
        fun h0 => keep _ _ (hg3 _) (hviable.2 (.inr ⟨by omega, .inr ?_⟩)))
    · rcases hviable.1 hH with h | ⟨-, h | h⟩
      · omega
      · omega
      · exact (htest _ hl2).1 h0 h
    · exact Classical.not_not.1 (mt (htest _ hl2).2 h0)

/-- **`.LblockTable`**: the table is filled. -/
theorem blockTable_exec (hQ : HasAt P blockTable b) (hI : HasAt P blockIndex b')
    (h : Setup p q w R g m B T S (k + 1)) (hw : ParentsFirst (tree B)) (hc : blockCount B ≤ 16)
    (hk : 8 * (k + 2) ≤ S.length) (hra : qwordAt S (k + 1) = ra.toBitVec)
    (done : ∀ g' f' m' T' S', Keeps (.rsp :: tableRegs) g g' →
      Setup p q w R g' m' B T' S' (k + 2) → SameAbove (k + 1) S S' → IsTable B T' →
      SameAbove 21 T T' → Runs ⟨stateOf s g' f' m', ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  refine table_zero hQ h fun g1 f1 m1 T1 hg1 h1 hax1 hdx1 hF1 => ?_
  refine table_blocks (g := g) (S := S) (k := k + 1) (T := T) hQ hw hc
    (fun g2 f2 m2 T2 hg2 h2 hF2 => ?_) (blockCount B) 0 _ _ _ _ (Nat.zero_add _) hg1 h1 hax1
    hdx1 hF1
  refine table_masks hQ hI h2 hc (by omega)
    fun g3 f3 m3 T3 S3 hg3 h3 hS3 hax3 hdx3 h93 h113 hT3 => ?_
  have hl2 := h2.tableLength
  have hl1 := indexOf_le hc (qwordAt B 98)
  have q3 : ∀ a, a ≠ 20 → qwordAt T3 a = qwordAt T2 a := fun a ha => by
    rw [hT3]; exact qwordAt_setQword_ne _ (by omega) ha
  have q20 : qwordAt T3 20 = qwordAt T2 (indexOf B (qwordAt B 98)) := by
    rw [hT3]; exact qwordAt_setQword_self _ (by omega)
  have hz : ∀ a, 17 ≤ a → a < 20 → qwordAt T3 a = 0#64 := fun a h1 h2 => by
    rw [q3 a (by omega)]; exact hF2.zero a (by omega) (by omega)
  refine table_heads (g := g) (S := S3) (k := k + 1) (T := T3) hQ hc
    (fun a ha => by rw [q3 a (by omega)]; exact hF2.done a ha) (fun g4 f4 m4 T4 hg4 h4 hM => ?_)
    (blockCount B) 0 _ _ _ _ (Nat.zero_add _) (hg2.trans hg3) h3 hax3 hdx3 h93 h113
    ⟨by rw [hz 17 (by omega) (by omega)]; exact Bits.zero.congr fun a _ =>
      ⟨False.elim, fun h => absurd h.1 (Nat.not_lt_zero a)⟩,
      by rw [hz 18 (by omega) (by omega)]; exact Bits.zero.congr fun a _ =>
      ⟨False.elim, fun h => absurd h.1 (Nat.not_lt_zero a)⟩,
      by
        rw [hz 19 (by omega) (by omega)]
        exact Bits.zero.congr fun a _ => ⟨False.elim, fun ⟨_, j, hj, _⟩ =>
          absurd hj (Nat.not_lt_zero j)⟩,
      fun _ _ _ _ => rfl, rfl⟩
  have hl4 := h4.tableLength
  -- The viable tree is cut down to the tree of the frame, and added to the candidates.
  refine label_step (hQ.code 72 _ rfl) (mov_step (hQ.code 73 _ rfl) (reads_mem 17 h4.table
    (by omega) h4.tableLe (addr_of h4.rsi rfl) rfl) (and_mem_step 19 (hQ.code 74 _ rfl) h4.table
    (by omega) h4.tableLe (addr_of h4.rsi rfl) (v := qwordAt T4 17) (get64_set64_self _ _ _)
    fun f m5 hm5 => ?_))
  have h5 := h4.setTable hm5 (length_setQword _ (by omega))
  generalize hT5 : setQword T4 19 (qwordAt T4 19 &&& qwordAt T4 17) = T5 at h5
  have hl5 := h5.tableLength
  have q519 : qwordAt T5 19 = qwordAt T4 19 &&& qwordAt T4 17 := by
    rw [← hT5]; exact qwordAt_setQword_self _ (by omega)
  have q5 : ∀ a, a ≠ 19 → qwordAt T5 a = qwordAt T4 a := fun a ha => by
    rw [← hT5]; exact qwordAt_setQword_ne _ (by omega) ha
  refine mov_step (hQ.code 75 _ rfl) (reads_mem 19 h5.table (by omega) h5.tableLe
    (addr_of h5.rsi rfl) rfl) (or_mem_step 20 (hQ.code 76 _ rfl) h5.table (by omega) h5.tableLe
    (addr_of h5.rsi rfl) (v := qwordAt T5 19) (get64_set64_self _ _ _) fun f m6 hm6 => ?_)
  have h6 := h5.setTable hm6 (length_setQword _ (by omega))
  generalize hT6 : setQword T5 20 (qwordAt T5 20 ||| qwordAt T5 19) = T6 at h6
  have q620 : qwordAt T6 20 = qwordAt T5 20 ||| qwordAt T5 19 := by
    rw [← hT6]; exact qwordAt_setQword_self _ (by omega)
  have q6 : ∀ a, a ≠ 20 → qwordAt T6 a = qwordAt T5 a := fun a ha => by
    rw [← hT6]; exact qwordAt_setQword_ne _ (by omega) ha
  have hS3l : 8 * (k + 1 + 1) ≤ S3.length := by rw [hS3.1]; exact hk
  refine return_sub (hQ.code 77 _ rfl) (h6.regs rfl rfl rfl) hS3l
    (by rw [hS3.2 _ (Nat.le_refl _)]; exact hra) fun h7 => ?_
  have hviable : BlockSet B (qwordAt T5 19) (ViableAt B) := by
    rw [q519]
    refine (hM.viable.and hM.frame).congr fun a _ => ⟨?_, ?_⟩
    · rintro ⟨⟨h1, j, h2, h3, h4⟩, -, h5⟩
      exact ⟨h1, h5, j, h2, h3, h4⟩
    · rintro ⟨h1, h2, j, h3, h4, h5⟩
      exact ⟨⟨h1, j, h3, h4, h5⟩, h1, h2⟩
  refine done _ _ _ _ _ ((((hg4.mono (by decide)).set (by decide) _).set (by decide) _).set
    (by decide) _) h7 hS3 ⟨fun i hi => ?_, ?_, ?_, ?_, ?_⟩ ⟨?_, fun a ha => ?_⟩
  · rw [q6 i (by omega), q5 i (by omega), hM.keep i (by omega) (by omega) (by omega),
      q3 i (by omega)]
    by_cases e : i < blockCount B
    · exact (hF2.done i e).congr fun a _ => ⟨fun h => ⟨h.1, e, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    · rw [hF2.zero i (by omega) (by omega)]
      exact Bits.zero.congr fun a _ => ⟨False.elim, fun h => e h.2.1⟩
  · rw [q6 17 (by omega), q5 17 (by omega)]; exact hM.frame
  · rw [q6 18 (by omega), q5 18 (by omega)]; exact hM.heads
  · rw [q6 19 (by omega)]; exact hviable
  · rw [q620, q5 20 (by omega), hM.keep 20 (by omega) (by omega) (by omega), q20]
    have hset : BlockSet B (qwordAt T2 (indexOf B (qwordAt B 98))) fun a =>
        anc (tree B) (blockRoot B a) (rootF B) = true := by
      by_cases e : indexOf B (qwordAt B 98) < blockCount B
      · refine (hF2.done _ e).congr fun a _ => and_congr_right fun _ => ?_
        exact ⟨fun h => (anc_index_right hc _).2 ⟨e, h⟩, fun h => ((anc_index_right hc _).1 h).2⟩
      · rw [hF2.zero _ (by omega) (by omega)]
        exact Bits.zero.congr fun a _ => ⟨False.elim, fun h =>
          e ((anc_index_right hc (qwordAt B 98)).1 h.2).1⟩
    refine (hset.or hviable).congr fun a _ => ⟨?_, ?_⟩
    · rintro (h | h)
      · exact ⟨h.1, .inl h.2⟩
      · exact ⟨h.1, .inr h.2⟩
    · rintro ⟨h1, h | h⟩
      · exact .inl ⟨h1, h⟩
      · exact .inr ⟨h1, h⟩
  · rw [← hT6, length_setQword _ (by omega), ← hT5, length_setQword _ (by omega), hM.length, hT3,
      length_setQword _ (by omega)]
    exact hF2.same.1
  · rw [q6 a (by omega), q5 a (by omega), hM.keep a (by omega) (by omega) (by omega),
      q3 a (by omega)]
    exact hF2.same.2 a ha

/-- A call of `.LblockTable`. -/
theorem call_blockTable {i : Nat}
    (hd : P[i]? = some (callTo ".LblockTable"))
    (hQ : HasAt P blockTable b) (hI : HasAt P blockIndex b') (h : Setup p q w R g m B T S (k + 2))
    (hw : ParentsFirst (tree B)) (hc : blockCount B ≤ 16) (hk : 8 * (k + 2) ≤ S.length)
    (done : ∀ g' f' m' T' S', Keeps tableRegs g g' → Setup p q w R g' m' B T' S' (k + 2) →
      SameAbove (k + 2) S S' → IsTable B T' → SameAbove 21 T T' →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  call_sub _ hd (hQ.label _ 0 rfl) h hk fun m' S' h' hS hra =>
    blockTable_exec hQ hI h' hw hc (by rw [hS.1]; exact hk) hra
      fun g2 f2 m2 T2 S2 hg2 h2 hS2 hT hT' =>
      done _ _ _ _ _ ((((Keeps.refl (.rsp :: tableRegs) g).set (by decide) _).trans hg2).restore
        (h2.rsp.trans h.rsp.symm)) h2 (hS.trans (hS2.mono (Nat.le_succ _))) hT hT'

end

end GoldilocksAsm
