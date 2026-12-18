module

public import GoldilocksAsm.Common.Ac.Subroutines.Blocks
import GoldilocksAsm.Common.Ac.Subroutines.BlockTable

/-! # The viable tree of the vote domain

The execution of `.LvoteDomain` (`Common/Ac/Program.lean`) in kraken's semantics, in any program
that has it: it runs from its first directive to the return address on the stack, writes no memory,
and returns the set of the blocks a walk to the head of a vote goes through, by the indices of the
blocks (`VoteDomainAt`). Nothing in this file defines how an instruction executes. -/

public section

namespace GoldilocksAsm

open Kraken (WellFormedLayout)
open Std.ExtHashMap

-- The unifier is not to multiply out the place of a block.
attribute [local irreducible] blockAt

/-! ## What the subroutine computes -/

/-- The vote freeze `4Δ·σ − Δ` of the slot `σ` as the subroutine holds it: 0 in the slot 0, where
it is before every time a block was received at. -/
@[expose] def freezeAt (Δ σ : Nat) : Nat := if σ = 0 then 0 else 4 * (Δ * σ) - Δ

/-- The block at index `a` was received at −∞, or at a time before `c`. -/
@[expose] def ReceivedBefore (B : List UInt8) (c a : Nat) : Prop :=
  qwordAt B (786889 + 117 * a) = 0#64 ∨
    (qwordAt B (786889 + 117 * a) = 1#64 ∧ (qwordAt B (786890 + 117 * a)).toNat < c)

/-- The block at index `a` was received before the vote freeze of the slot `σ`, or is an ancestor of
a block of the slot `σ`. With the tree of the frame, these are the blocks of the voter block
tree. -/
@[expose] def VoterAt (B : List UInt8) (Δ σ a : Nat) : Prop :=
  ReceivedBefore B (freezeAt Δ σ) a ∨
    ∃ i, i < blockCount B ∧ (qwordAt B (786774 + 117 * i)).toNat = σ ∧ AncOf B a i

/-- The block at index `a` is in the vote domain of the slot `σ`: the voter block tree when it has a
viable head, and the tree of the frame when it has none. -/
@[expose] def DomainAt (B : List UInt8) (Δ σ a : Nat) : Prop :=
  FrameAt B a ∧ ((∃ v, v < blockCount B ∧ VoterAt B Δ σ v ∧ HeadAt B v) → VoterAt B Δ σ a)

/-- The block at index `a` is in the viable tree of the vote domain of the slot `σ`: a block of the
vote domain that is an ancestor of a viable head of the vote domain. -/
@[expose] def VoteDomainAt (B : List UInt8) (Δ σ a : Nat) : Prop :=
  DomainAt B Δ σ a ∧ ∃ v, v < blockCount B ∧ (DomainAt B Δ σ v ∧ HeadAt B v) ∧ AncOf B a v

-- The places of the `slot` of a block and of the time it was received at.
example (i : Nat) : metaAt i = 786774 + 117 * i ∧ metaAt i + metaStampAt = 786889 + 117 * i :=
  ⟨rfl, by show 786774 + 117 * i + 115 = _; omega⟩

/-! ## The execution -/

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {b : Nat}
  {s : MachineData} {f : StatusFlags} {p q w : BitVec 64} {R : Mem 64 → Prop} {g : Reg64s}
  {m : Mem 64} {B T S : List UInt8} {k : Nat} {ra : Int64}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post
local notation "ownRegs" =>
  ([Reg64.rax, Reg64.rcx, Reg64.rdx, Reg64.r8, Reg64.r9, Reg64.r11] : List Reg64)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- **`.LvoteDomain`**: for the slot in `rdx`, `rax` gets the set of the blocks of the viable tree
of the vote domain. The product `4Δ·σ` fits in a quadword, as the checks of `slotCheck` say of the
slot of a call. -/
theorem voteDomain_exec (Δ : Nat) (hQ : HasAt P (voteDomain Δ) b)
    (h : Setup p q w R g m B T S k) (hT : IsTable B T) (hc : blockCount B ≤ 16) {σ : BitVec 64}
    (hr : g.get64 .rdx = σ) (hΔ : Δ < 2 ^ 64) (hσ : 4 * (Δ * σ.toNat) < 2 ^ 64)
    (hk : 8 * (k + 1) ≤ S.length) (hra : qwordAt S k = ra.toBitVec)
    (done : ∀ g' f' x, Keeps (.rsp :: ownRegs) g g' → Setup p q w R g' m B T S (k + 1) →
      g'.get64 .rax = x → BlockSet B x (VoteDomainAt B Δ σ.toNat) →
      Runs ⟨stateOf s g' f' m, ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have hTl := h.tableLength
  have hBl := h.stateLength
  have hbc : blockCount B = (qwordAt B 97).toNat := rfl
  -- The return: the ancestors of the viable heads, cut down to the vote domain.
  have fin : ∀ g' f' x y, Keeps ownRegs g g' → g'.get64 .rax = x → g'.get64 .r11 = y →
      Bits x (fun a => a < blockCount B ∧
        ∃ v, v < blockCount B ∧ (DomainAt B Δ σ.toNat v ∧ HeadAt B v) ∧ AncOf B a v) →
      Bits y (fun a => a < blockCount B ∧ DomainAt B Δ σ.toNat a) →
      Runs ⟨stateOf s g' f' m, (exe).addrOf (b + 56)⟩ := by
    intro g' f' x y hg hax h11 hx hy
    refine label_step (hQ.code 56 _ rfl) (and_step (hQ.code 57 _ rfl) (reads_reg h11) hax
      fun f1 => ?_)
    refine return_sub (hQ.code 58 _ rfl) (h.keeps (hg.set (by decide) _) (by decide)) hk hra
      fun h' => ?_
    refine done _ _ (x &&& y) (((hg.set (by decide) _).mono (by decide)).set (by decide) _) h'
      ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
      ((hx.and hy).congr fun a _ => ?_)
    constructor
    · rintro ⟨⟨a1, v, v1, v2, v3⟩, -, a2⟩
      exact ⟨a1, a2, v, v1, v2, v3⟩
    · rintro ⟨a1, a2, v, v1, v2, v3⟩
      exact ⟨⟨a1, v, v1, v2, v3⟩, a1, a2⟩
  -- The viable heads of the vote domain, one index at a time.
  have heads : ∀ e j g' f' x y z, j + e = 17 → j ≤ blockCount B → Keeps ownRegs g g' →
      g'.get64 .rax = x → g'.get64 .rcx = BitVec.ofNat 64 j → g'.get64 .r9 = z →
      g'.get64 .r11 = y →
      Bits z (fun a => a < blockCount B ∧ (DomainAt B Δ σ.toNat a ∧ HeadAt B a)) →
      Bits y (fun a => a < blockCount B ∧ DomainAt B Δ σ.toNat a) →
      Bits x (fun a => a < blockCount B ∧ ∃ v, v < j ∧ v < blockCount B ∧
        (DomainAt B Δ σ.toNat v ∧ HeadAt B v) ∧ AncOf B a v) →
      Runs ⟨stateOf s g' f' m, (exe).addrOf (b + 45)⟩ := by
    intro e
    induction e with
    | zero => intro j g' f' x y z he hj; omega
    | succ e ih =>
      intro j g' f' x y z he hj hg hax hcx h9 h11 hz hy hx
      refine label_step (hQ.code 45 _ rfl) (const_step (hQ.code 46 _ rfl) (c := 1#64) rfl
        (shlx_step (hQ.code 47 _ rfl) (x := 1#64) (k := j) (get64_set64_self _ _ _)
          ((congrArg BitVec.toNat ((get64_set64_ne _ _ (by decide)).trans hcx)).trans
            (toNat_small (by omega))) (by omega) ?_))
      refine regs_named fun g1 e1 => ?_
      have hg1 : Keeps ownRegs g g1 := by
        rw [e1]; exact (hg.set (by decide) _).set (by decide) _
      have hax1 : g1.get64 .rax = x := by rw [e1]; reg_read; exact hax
      have hcx1 : g1.get64 .rcx = BitVec.ofNat 64 j := by rw [e1]; reg_read; exact hcx
      have h91 : g1.get64 .r9 = z := by rw [e1]; reg_read; exact h9
      have h111 : g1.get64 .r11 = y := by rw [e1]; reg_read; exact h11
      have hdx1 : g1.get64 .rdx = 1#64 <<< j := by rw [e1]; reg_read
      clear e1
      have hs1 := h.keeps hg1 (by decide)
      refine compare_step (hQ.code 48 _ rfl) (reads_reg h91) (reads_reg hdx1) fun f1 _ hcf =>
        jb_step _ (hQ.code 49 _ rfl) (hQ.label _ 56 rfl) hcf (fun hlt => ?_) fun hge => ?_
      · -- No viable head is left.
        have hn := hz.none_from (by omega) hlt
        refine fin _ _ x y hg1 hax1 h111 (hx.congr fun a _ => ?_) hy
        constructor
        · rintro ⟨a1, v, -, v2⟩
          exact ⟨a1, v, v2⟩
        · rintro ⟨a1, v, v1, v2, v3⟩
          exact ⟨a1, v, Nat.lt_of_not_le fun hjv => hn v (by omega) hjv ⟨v1, v2⟩, v1, v2, v3⟩
      have hjc : j < blockCount B := hz.lt_of_ge (fun a ha => ha.1) (by omega) hge
      have next : ∀ g2 f2 x', Keeps ownRegs g g2 → g2.get64 .rax = x' →
          g2.get64 .rcx = BitVec.ofNat 64 j → g2.get64 .r9 = z → g2.get64 .r11 = y →
          Bits x' (fun a => a < blockCount B ∧ ∃ v, v < j + 1 ∧ v < blockCount B ∧
            (DomainAt B Δ σ.toNat v ∧ HeadAt B v) ∧ AncOf B a v) →
          Runs ⟨stateOf s g2 f2 m, (exe).addrOf (b + 53)⟩ := by
        intro g2 f2 x' hg2 hax2 hcx2 h92 h112 hx'
        refine label_step (hQ.code 53 _ rfl) (inc_step (hQ.code 54 _ rfl)
          (v := BitVec.ofNat 64 (j + 1)) (by rw [hcx2]; exact ofNat_succ j) fun f3 =>
          jump_step _ (hQ.code 55 _ rfl) (hQ.label _ 45 rfl) ?_)
        exact ih (j + 1) _ _ x' y z (by omega) (by omega) (hg2.set (by decide) _)
          ((get64_set64_ne _ _ (by decide)).trans hax2) (get64_set64_self _ _ _)
          ((get64_set64_ne _ _ (by decide)).trans h92)
          ((get64_set64_ne _ _ (by decide)).trans h112) hz hy hx'
      refine test_bits_step (hQ.code 50 _ rfl) (reads_reg h91) (reads_reg hdx1) fun f2 hzf =>
        jz_step _ (hQ.code 51 _ rfl) (hQ.label _ 53 rfl) hzf (fun h0 => ?_) fun h0 => ?_
      · -- Not a viable head of the vote domain.
        have hno := (hz.test (by omega)).1 h0
        refine next _ _ x hg1 hax1 hcx1 h91 h111 (hx.congr fun a _ => ?_)
        constructor
        · rintro ⟨a1, v, v1, v2⟩
          exact ⟨a1, v, by omega, v2⟩
        · rintro ⟨a1, v, v1, v2, v3, v4⟩
          refine ⟨a1, v, ?_, v2, v3, v4⟩
          by_cases e : v = j
          · rw [e] at v2 v3
            exact absurd ⟨v2, v3⟩ hno
          · omega
      · have hyes := Classical.not_not.1 (mt (hz.test (by omega)).2 h0)
        refine or_step (hQ.code 52 _ rfl) (reads_index j h.table (by omega) h.tableLe
          (entry_addr hs1.rsi hcx1) rfl) hax1 fun f3 => ?_
        refine next _ _ _ (hg1.set (by decide) _) (get64_set64_self _ _ _)
          ((get64_set64_ne _ _ (by decide)).trans hcx1)
          ((get64_set64_ne _ _ (by decide)).trans h91)
          ((get64_set64_ne _ _ (by decide)).trans h111)
          ((hx.or (hT.entry j (by omega))).congr fun a _ => ?_)
        constructor
        · rintro (⟨a1, v, v1, v2⟩ | ⟨a1, -, a2⟩)
          · exact ⟨a1, v, by omega, v2⟩
          · exact ⟨a1, j, by omega, hjc, hyes.2, a2⟩
        · rintro ⟨a1, v, v1, v2, v3, v4⟩
          by_cases e : v = j
          · rw [e] at v4
            exact .inr ⟨a1, hjc, v4⟩
          · exact .inl ⟨a1, v, by omega, v2, v3, v4⟩
  -- The vote domain is in `r11`.
  have domain : ∀ g' f' y, Keeps ownRegs g g' → g'.get64 .r11 = y →
      Bits y (fun a => a < blockCount B ∧ DomainAt B Δ σ.toNat a) →
      Runs ⟨stateOf s g' f' m, (exe).addrOf (b + 40)⟩ := by
    intro g' f' y hg h11 hy
    have h' := h.keeps hg (by decide)
    refine label_step (hQ.code 40 _ rfl) (move_step (hQ.code 41 _ rfl) h11 ?_)
    refine and_step (hQ.code 42 _ rfl) (reads_mem 18 h.table (by omega) h.tableLe
      (addr_of ((get64_set64_ne _ _ (by decide)).trans h'.rsi) rfl) rfl)
      (get64_set64_self _ _ _) fun f1 => ?_
    refine clear_step (hQ.code 43 _ rfl) fun f2 => clear_step (hQ.code 44 _ rfl) fun f3 => ?_
    refine regs_named fun g1 e1 => ?_
    have hg1 : Keeps ownRegs g g1 := by
      rw [e1]
      exact (((hg.set (by decide) _).set (by decide) _).set (by decide) _).set (by decide) _
    have hax1 : g1.get64 .rax = 0#64 := by rw [e1]; reg_read
    have hcx1 : g1.get64 .rcx = BitVec.ofNat 64 0 := by rw [e1]; reg_read
    have h91 : g1.get64 .r9 = y &&& qwordAt T 18 := by rw [e1]; reg_read
    have h111 : g1.get64 .r11 = y := by rw [e1]; reg_read; exact h11
    clear e1
    refine heads 17 0 _ _ 0#64 y (y &&& qwordAt T 18) rfl (Nat.zero_le _) hg1 hax1 hcx1 h91 h111
      ((hy.and hT.heads).congr fun a _ =>
        ⟨fun c => ⟨c.1.1, c.1.2, c.2.2⟩, fun c => ⟨⟨c.1, c.2.1⟩, c.1, c.2.2⟩⟩) hy
      (Bits.zero.congr fun a _ => ⟨False.elim, fun c => ?_⟩)
    obtain ⟨-, v, v1, -⟩ := c
    omega
  -- The voter block tree, but for the cut to the tree of the frame, is in `r11`.
  have voters : ∀ g' f' y, Keeps ownRegs g g' → g'.get64 .r11 = y →
      Bits y (fun a => a < blockCount B ∧ VoterAt B Δ σ.toNat a) →
      Runs ⟨stateOf s g' f' m, (exe).addrOf (b + 35)⟩ := by
    intro g' f' y hg h11 hy
    have h' := h.keeps hg (by decide)
    refine label_step (hQ.code 35 _ rfl) (and_step (hQ.code 36 _ rfl) (reads_mem 17 h.table
      (by omega) h.tableLe (addr_of h'.rsi rfl) rfl) h11 fun f1 => ?_)
    have hy1 : Bits (y &&& qwordAt T 17)
        (fun a => a < blockCount B ∧ (FrameAt B a ∧ VoterAt B Δ σ.toNat a)) :=
      (hy.and hT.frame).congr fun a _ =>
        ⟨fun c => ⟨c.1.1, c.2.2, c.1.2⟩, fun c => ⟨⟨c.1, c.2.2⟩, c.1, c.2.1⟩⟩
    have hyh := hy1.and hT.heads
    refine test_bits_step (hQ.code 37 _ rfl)
      (reads_reg (v := y &&& qwordAt T 17) (get64_set64_self _ _ _))
      (reads_mem 18 h.table (by omega) h.tableLe
        (addr_of ((get64_set64_ne _ _ (by decide)).trans h'.rsi) rfl) rfl) fun f2 hz =>
      jnz_step _ (hQ.code 38 _ rfl) (hQ.label _ 40 rfl) hz (fun hne => ?_) fun h0 => ?_
    · -- The voter block tree has a viable head.
      have hex : ∃ v, v < blockCount B ∧ VoterAt B Δ σ.toNat v ∧ HeadAt B v :=
        Classical.byContradiction fun hno =>
          hne (hyh.eq_zero.2 fun a _ c => hno ⟨a, c.1.1, c.1.2.2, c.2.2⟩)
      exact domain _ _ _ (hg.set (by decide) _) (get64_set64_self _ _ _)
        (hy1.congr fun a _ =>
          ⟨fun c => ⟨c.1, c.2.1, fun _ => c.2.2⟩, fun c => ⟨c.1, c.2.1, c.2.2 hex⟩⟩)
    · have hno : ¬ ∃ v, v < blockCount B ∧ VoterAt B Δ σ.toNat v ∧ HeadAt B v := by
        rintro ⟨v, v1, v2, v3⟩
        exact hyh.eq_zero.1 h0 v (by omega) ⟨⟨v1, v3.1, v2⟩, v1, v3⟩
      refine mov_step (hQ.code 39 _ rfl) (reads_mem 17 h.table (by omega) h.tableLe
        (addr_of ((get64_set64_ne _ _ (by decide)).trans h'.rsi) rfl) rfl) ?_
      exact domain _ _ _ ((hg.set (by decide) _).set (by decide) _) (get64_set64_self _ _ _)
        (hT.frame.congr fun a _ =>
          ⟨fun c => ⟨c.1, c.2, fun e => absurd e hno⟩, fun c => ⟨c.1, c.2.1⟩⟩)
  -- The blocks, one by one: `c` is the vote freeze.
  have blocks : ∀ (c : BitVec 64), c.toNat = freezeAt Δ σ.toNat → ∀ e i g' f' y,
      i + e = blockCount B → Keeps ownRegs g g' → g'.get64 .rcx = BitVec.ofNat 64 i →
      g'.get64 .rdx = BitVec.ofNat 64 (117 * i) → g'.get64 .r8 = σ → g'.get64 .r9 = c →
      g'.get64 .r11 = y →
      Bits y (fun a => a < blockCount B ∧
        ((a < i ∧ ReceivedBefore B (freezeAt Δ σ.toNat) a) ∨
          ∃ j, j < i ∧ (qwordAt B (786774 + 117 * j)).toNat = σ.toNat ∧ AncOf B a j)) →
      Runs ⟨stateOf s g' f' m, (exe).addrOf (b + 14)⟩ := by
    intro c hcv e
    induction e with
    | zero =>
      intro i g' f' y hi hg hcx hdx h8 h9 h11 hy
      refine label_step (hQ.code 14 _ rfl) (compare_step (hQ.code 15 _ rfl) (reads_reg hcx)
        (reads_mem 97 h.mem (by omega) h.stateLe (addr_of (h.keeps hg (by decide)).rdi rfl) rfl)
        fun f1 _ hcf => ?_)
      rw [toNat_small (by omega)] at hcf
      refine jae_step _ (hQ.code 16 _ rfl) (hQ.label _ 35 rfl) hcf (fun _ => ?_)
        fun hlt => absurd hlt (by omega)
      refine voters _ _ y hg h11 (hy.congr fun a _ => ?_)
      constructor
      · rintro ⟨a1, ⟨-, a2⟩ | ⟨j, j1, j2, j3⟩⟩
        · exact ⟨a1, .inl a2⟩
        · exact ⟨a1, .inr ⟨j, by omega, j2, j3⟩⟩
      · rintro ⟨a1, a2 | ⟨j, j1, j2, j3⟩⟩
        · exact ⟨a1, .inl ⟨by omega, a2⟩⟩
        · exact ⟨a1, .inr ⟨j, by omega, j2, j3⟩⟩
    | succ e ih =>
      intro i g' f' y hi hg hcx hdx h8 h9 h11 hy
      have hib : i < blockCount B := by omega
      have h' := h.keeps hg (by decide)
      refine label_step (hQ.code 14 _ rfl) (compare_step (hQ.code 15 _ rfl) (reads_reg hcx)
        (reads_mem 97 h.mem (by omega) h.stateLe (addr_of h'.rdi rfl) rfl) fun f1 _ hcf => ?_)
      rw [toNat_small (by omega)] at hcf
      refine jae_step _ (hQ.code 16 _ rfl) (hQ.label _ 35 rfl) hcf
        (fun hge => absurd (show i < (qwordAt B 97).toNat by omega) hge) fun _ => ?_
      refine const_step (hQ.code 17 _ rfl) (c := 1#64) rfl (shlx_step (hQ.code 18 _ rfl)
        (x := 1#64) (k := i) (get64_set64_self _ _ _)
        ((congrArg BitVec.toNat ((get64_set64_ne _ _ (by decide)).trans hcx)).trans
          (toNat_small (by omega))) (by omega) ?_)
      refine regs_named fun g1 e1 => ?_
      have hg1 : Keeps ownRegs g g1 := by
        rw [e1]; exact (hg.set (by decide) _).set (by decide) _
      have hax1 : g1.get64 .rax = 1#64 <<< i := by rw [e1]; reg_read
      have hcx1 : g1.get64 .rcx = BitVec.ofNat 64 i := by rw [e1]; reg_read; exact hcx
      have hdx1 : g1.get64 .rdx = BitVec.ofNat 64 (117 * i) := by rw [e1]; reg_read; exact hdx
      have h81 : g1.get64 .r8 = σ := by rw [e1]; reg_read; exact h8
      have h91 : g1.get64 .r9 = c := by rw [e1]; reg_read; exact h9
      have h111 : g1.get64 .r11 = y := by rw [e1]; reg_read; exact h11
      clear e1
      have hs1 := h.keeps hg1 (by decide)
      -- The next block.
      have next : ∀ g2 f2 y', Keeps ownRegs g g2 → g2.get64 .rcx = BitVec.ofNat 64 i →
          g2.get64 .rdx = BitVec.ofNat 64 (117 * i) → g2.get64 .r8 = σ → g2.get64 .r9 = c →
          g2.get64 .r11 = y' →
          Bits y' (fun a => a < blockCount B ∧
            ((a < i + 1 ∧ ReceivedBefore B (freezeAt Δ σ.toNat) a) ∨
              ∃ j, j < i + 1 ∧ (qwordAt B (786774 + 117 * j)).toNat = σ.toNat ∧ AncOf B a j)) →
          Runs ⟨stateOf s g2 f2 m, (exe).addrOf (b + 31)⟩ := by
        intro g2 f2 y' hg2 hcx2 hdx2 h82 h92 h112 hy'
        refine label_step (hQ.code 31 _ rfl) (inc_step (hQ.code 32 _ rfl)
          (v := BitVec.ofNat 64 (i + 1)) (by rw [hcx2]; exact ofNat_succ i) fun f3 =>
          add_const_step (hQ.code 33 _ rfl) (w := BitVec.ofNat 64 (117 * (i + 1))) ?_ fun f4 =>
          jump_step _ (hQ.code 34 _ rfl) (hQ.label _ 14 rfl) ?_)
        · rw [get64_set64_ne _ _ (by decide), hdx2]
          show BitVec.ofNat 64 (117 * i) + BitVec.ofNat 64 117 = _
          rw [← BitVec.ofNat_add]
          congr 1
        · exact ih (i + 1) _ _ y' (by omega) ((hg2.set (by decide) _).set (by decide) _)
            ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
            (get64_set64_self _ _ _)
            ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h82))
            ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h92))
            ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h112))
            hy'
      -- The time the block was received at.
      have stamp : ∀ g2 f2 y1, Keeps [.r11] g1 g2 → g2.get64 .r11 = y1 →
          Bits y1 (fun a => a < blockCount B ∧
            ((a < i ∧ ReceivedBefore B (freezeAt Δ σ.toNat) a) ∨
              ∃ j, j < i + 1 ∧ (qwordAt B (786774 + 117 * j)).toNat = σ.toNat ∧ AncOf B a j)) →
          Runs ⟨stateOf s g2 f2 m, (exe).addrOf (b + 22)⟩ := by
        intro g2 f2 y1 hg2 h112 hy1
        have hg02 : Keeps ownRegs g g2 := hg1.trans (hg2.mono (by decide))
        have hs2 := h.keeps hg02 (by decide)
        have hax2 := (hg2 .rax (by decide)).trans hax1
        have hcx2 := (hg2 .rcx (by decide)).trans hcx1
        have hdx2 := (hg2 .rdx (by decide)).trans hdx1
        have h82 := (hg2 .r8 (by decide)).trans h81
        have h92 := (hg2 .r9 (by decide)).trans h91
        have take : ∀ f3, ReceivedBefore B (freezeAt Δ σ.toNat) i →
            Runs ⟨stateOf s g2 f3 m, (exe).addrOf (b + 29)⟩ := by
          intro f3 hrec
          refine label_step (hQ.code 29 _ rfl) (or_step (hQ.code 30 _ rfl) (reads_reg hax2) h112
            fun f4 => ?_)
          refine next _ _ _ (hg02.set (by decide) _) ((get64_set64_ne _ _ (by decide)).trans hcx2)
            ((get64_set64_ne _ _ (by decide)).trans hdx2)
            ((get64_set64_ne _ _ (by decide)).trans h82)
            ((get64_set64_ne _ _ (by decide)).trans h92) (get64_set64_self _ _ _)
            ((hy1.or (Bits.one (i := i) (by omega))).congr fun a _ => ?_)
          constructor
          · rintro (⟨a1, ⟨a2, a3⟩ | a2⟩ | e)
            · exact ⟨a1, .inl ⟨by omega, a3⟩⟩
            · exact ⟨a1, .inr a2⟩
            · rw [e]
              exact ⟨hib, .inl ⟨by omega, hrec⟩⟩
          · rintro ⟨a1, ⟨a2, a3⟩ | a2⟩
            · by_cases e : a = i
              · exact .inr e
              · exact .inl ⟨a1, .inl ⟨by omega, a3⟩⟩
            · exact .inl ⟨a1, .inr a2⟩
        have skip : ∀ f3, ¬ ReceivedBefore B (freezeAt Δ σ.toNat) i →
            Runs ⟨stateOf s g2 f3 m, (exe).addrOf (b + 31)⟩ := by
          intro f3 hno
          refine next _ _ y1 hg02 hcx2 hdx2 h82 h92 h112 (hy1.congr fun a _ => ?_)
          constructor
          · rintro ⟨a1, ⟨a2, a3⟩ | a2⟩
            · exact ⟨a1, .inl ⟨by omega, a3⟩⟩
            · exact ⟨a1, .inr a2⟩
          · rintro ⟨a1, ⟨a2, a3⟩ | a2⟩
            · refine ⟨a1, .inl ⟨?_, a3⟩⟩
              by_cases e : a = i
              · rw [e] at a3
                exact absurd a3 hno
              · omega
            · exact ⟨a1, .inr a2⟩
        refine label_step (hQ.code 22 _ rfl) (compare_step (hQ.code 23 _ rfl)
          (reads_index (786889 + 117 * i) h.mem (by omega) h.stateLe
            (addr_index (b := 786889) (i := 117 * i) hs2.rdi hdx2 rfl) rfl)
          (reads_const (v := 0#64) rfl) fun f3 hz _ =>
          jz_step _ (hQ.code 24 _ rfl) (hQ.label _ 29 rfl) hz (fun h0 => take _ (.inl h0))
            fun h0 => ?_)
        refine compare_step (hQ.code 25 _ rfl)
          (reads_index (786889 + 117 * i) h.mem (by omega) h.stateLe
            (addr_index (b := 786889) (i := 117 * i) hs2.rdi hdx2 rfl) rfl)
          (reads_const (v := 1#64) rfl) fun f4 hz _ =>
          jnz_step _ (hQ.code 26 _ rfl) (hQ.label _ 31 rfl) hz
            (fun h1 => skip _ fun hrec => hrec.elim h0 fun hrec => h1 hrec.1) fun h1 => ?_
        refine compare_step (hQ.code 27 _ rfl)
          (reads_index (786890 + 117 * i) h.mem (by omega) h.stateLe
            (addr_index (b := 786890) (i := 117 * i) hs2.rdi hdx2 rfl) rfl)
          (reads_reg h92) fun f5 _ hcf =>
          jae_step _ (hQ.code 28 _ rfl) (hQ.label _ 31 rfl) hcf
            (fun hge => skip _ fun hrec => hrec.elim h0 fun hrec =>
              hge (by rw [hcv]; exact hrec.2))
            fun hlt => take _ (.inr ⟨h1, by rw [← hcv]; exact hlt⟩)
      -- The slot of the block.
      refine compare_step (hQ.code 19 _ rfl)
        (reads_index (786774 + 117 * i) h.mem (by omega) h.stateLe
          (addr_index (b := 786774) (i := 117 * i) hs1.rdi hdx1 rfl) rfl)
        (reads_reg h81) fun f2 hz _ =>
        jnz_step _ (hQ.code 20 _ rfl) (hQ.label _ 22 rfl) hz (fun hne => ?_) fun heq => ?_
      · refine stamp _ _ y (Keeps.refl _ _) h111 (hy.congr fun a _ => ?_)
        constructor
        · rintro ⟨a1, a2 | ⟨j, j1, j2, j3⟩⟩
          · exact ⟨a1, .inl a2⟩
          · exact ⟨a1, .inr ⟨j, by omega, j2, j3⟩⟩
        · rintro ⟨a1, a2 | ⟨j, j1, j2, j3⟩⟩
          · exact ⟨a1, .inl a2⟩
          · refine ⟨a1, .inr ⟨j, ?_, j2, j3⟩⟩
            by_cases e : j = i
            · rw [e] at j2
              exact absurd (BitVec.eq_of_toNat_eq j2) hne
            · omega
      · refine or_step (hQ.code 21 _ rfl) (reads_index i h.table (by omega) h.tableLe
          (entry_addr hs1.rsi hcx1) rfl) h111 fun f3 => ?_
        refine stamp _ _ _ ((Keeps.refl _ _).set (by decide) _) (get64_set64_self _ _ _)
          ((hy.or (hT.entry i (by omega))).congr fun a _ => ?_)
        constructor
        · rintro (⟨a1, a2 | ⟨j, j1, j2, j3⟩⟩ | ⟨a1, -, a2⟩)
          · exact ⟨a1, .inl a2⟩
          · exact ⟨a1, .inr ⟨j, by omega, j2, j3⟩⟩
          · exact ⟨a1, .inr ⟨i, by omega, congrArg BitVec.toNat heq, a2⟩⟩
        · rintro ⟨a1, a2 | ⟨j, j1, j2, j3⟩⟩
          · exact .inl ⟨a1, .inl a2⟩
          · by_cases e : j = i
            · rw [e] at j3
              exact .inr ⟨a1, hib, j3⟩
            · exact .inl ⟨a1, .inr ⟨j, by omega, j2, j3⟩⟩
  -- The loop over the blocks starts with the empty set.
  have start : ∀ g' f' (c : BitVec 64), Keeps ownRegs g g' → g'.get64 .r8 = σ →
      g'.get64 .r9 = c → c.toNat = freezeAt Δ σ.toNat →
      Runs ⟨stateOf s g' f' m, (exe).addrOf (b + 10)⟩ := by
    intro g' f' c hg h8 h9 hcv
    refine label_step (hQ.code 10 _ rfl) (clear_step (hQ.code 11 _ rfl) fun f1 =>
      clear_step (hQ.code 12 _ rfl) fun f2 => clear_step (hQ.code 13 _ rfl) fun f3 => ?_)
    refine regs_named fun g1 e1 => ?_
    have hg1 : Keeps ownRegs g g1 := by
      rw [e1]; exact ((hg.set (by decide) _).set (by decide) _).set (by decide) _
    have hcx1 : g1.get64 .rcx = BitVec.ofNat 64 0 := by rw [e1]; reg_read
    have hdx1 : g1.get64 .rdx = 0#64 := by rw [e1]; reg_read
    have h81 : g1.get64 .r8 = σ := by rw [e1]; reg_read; exact h8
    have h91 : g1.get64 .r9 = c := by rw [e1]; reg_read; exact h9
    have h111 : g1.get64 .r11 = 0#64 := by rw [e1]; reg_read
    clear e1
    refine blocks c hcv (blockCount B) 0 _ _ 0#64 (Nat.zero_add _) hg1 hcx1 hdx1 h81 h91 h111
      (Bits.zero.congr fun a _ => ⟨False.elim, fun x => ?_⟩)
    rcases x with ⟨-, ⟨a2, -⟩ | ⟨j, j1, -⟩⟩ <;> omega
  refine label_step (hQ.code 0 _ rfl) (move_step (hQ.code 1 _ rfl) hr
    (clear_step (hQ.code 2 _ rfl) fun f1 => ?_))
  refine test_step (hQ.code 3 _ rfl) (v := σ)
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hr))
    fun f2 hz => jz_step _ (hQ.code 4 _ rfl) (hQ.label _ 10 rfl) hz (fun h0 => ?_) fun hne => ?_
  · -- The slot 0.
    exact start _ _ 0#64 (((Keeps.refl _ _).set (by decide) _).set (by decide) _)
      ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (get64_set64_self _ _ _)
      (ite_eq_left (show σ.toNat = 0 by rw [h0]; rfl)).symm
  · have hσ0 : σ.toNat ≠ 0 := fun e => hne (BitVec.eq_of_toNat_eq e)
    have hσl := σ.isLt
    have hΔσ : Δ * σ.toNat < 2 ^ 64 := by omega
    have hle : Δ ≤ Δ * σ.toNat := Nat.le_mul_of_pos_right _ (by omega)
    refine const_step (hQ.code 5 _ rfl) (c := BitVec.ofNat 64 Δ) Int64.toBitVec_ofNat' ?_
    refine mulx_step (hQ.code 6 _ rfl) (x := σ) (y := BitVec.ofNat 64 Δ)
      (w := BitVec.ofNat 64 (Δ * σ.toNat))
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
        ((get64_set64_ne _ _ (by decide)).trans hr))) (get64_set64_self _ _ _)
      (by rw [toNat_small hΔσ, toNat_small hΔ]) fun u => ?_
    refine add_step (hQ.code 7 _ rfl) (v := BitVec.ofNat 64 (2 * (Δ * σ.toNat))) (ofNat_double _)
      fun f3 => add_step (hQ.code 8 _ rfl) (v := BitVec.ofNat 64 (2 * (2 * (Δ * σ.toNat))))
      (ofNat_double _) fun f4 => ?_
    refine sub_step (hQ.code 9 _ rfl) (reads_reg (v := BitVec.ofNat 64 Δ)
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
        ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
          (get64_set64_self _ _ _))))))
      (x := BitVec.ofNat 64 (2 * (2 * (Δ * σ.toNat)))) (get64_set64_self _ _ _) rfl
      fun f5 _ _ => ?_
    refine regs_named fun g1 e1 => ?_
    have hg1 : Keeps ownRegs g g1 := by
      rw [e1]
      repeat (refine Keeps.set ?_ (by decide) _)
      exact Keeps.refl _ _
    have h81 : g1.get64 .r8 = σ := by rw [e1]; reg_read
    have h91 : g1.get64 .r9 =
        BitVec.ofNat 64 (2 * (2 * (Δ * σ.toNat))) - BitVec.ofNat 64 Δ := by rw [e1]; reg_read
    clear e1
    refine start _ _ _ hg1 h81 h91 ?_
    rw [BitVec.toNat_sub, toNat_small hΔ, toNat_small (by omega)]
    unfold freezeAt
    rw [ite_eq_right hσ0]
    omega

/-- A call of `.LvoteDomain`. -/
theorem call_voteDomain (Δ : Nat) {i : Nat} (hd : P[i]? = some (callTo ".LvoteDomain"))
    (hQ : HasAt P (voteDomain Δ) b) (h : Setup p q w R g m B T S (k + 1)) (hT : IsTable B T)
    (hc : blockCount B ≤ 16) {σ : BitVec 64} (hr : g.get64 .rdx = σ) (hΔ : Δ < 2 ^ 64)
    (hσ : 4 * (Δ * σ.toNat) < 2 ^ 64) (hk : 8 * (k + 1) ≤ S.length)
    (done : ∀ g' f' m' S' x, Keeps ownRegs g g' → Setup p q w R g' m' B T S' (k + 1) →
      SameAbove (k + 1) S S' → g'.get64 .rax = x → BlockSet B x (VoteDomainAt B Δ σ.toNat) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  call_sub _ hd (hQ.label _ 0 rfl) h hk fun m' S' h' hS hra =>
    voteDomain_exec Δ hQ h' hT hc ((get64_set64_ne _ _ (by decide)).trans hr) hΔ hσ
      (by rw [hS.1]; exact hk) hra fun g2 f2 x hg2 h2 hax hx =>
      done _ _ _ _ x ((((Keeps.refl (.rsp :: ownRegs) g).set (by decide) _).trans hg2).restore
        (h2.rsp.trans h.rsp.symm)) h2 hS hax hx

end

end GoldilocksAsm
