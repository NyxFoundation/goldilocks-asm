module

public import GoldilocksAsm.Common.Ac.Program
public import GoldilocksAsm.Common.Ac.Subroutines.Memory
public import GoldilocksAsm.Common.Ac.Subroutines.Table

/-! # The subroutines that read the blocks

The execution of `.LblockIndex`, `.Ldeepest` and `.LviableAncestor` (`Common/Ac/Program.lean`) in
kraken's semantics, in any program that has them: each runs from its first directive to the return
address on the stack, writes no memory, and returns the index `Common/Ac/Subroutines/Table.lean`
names. Nothing in this file defines how an instruction executes. -/

public section

namespace GoldilocksAsm

open Kraken (WellFormedLayout)
open Std.ExtHashMap

-- The unifier is not to multiply out the place of a block.
attribute [local irreducible] blockAt

theorem toNat_small {i : Nat} (h : i < 2 ^ 64) : (BitVec.ofNat 64 i).toNat = i := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem ofNat_succ (i : Nat) : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) :=
  (BitVec.ofNat_add i 1).symm

theorem ofNat_double (x : Nat) :
    BitVec.ofNat 64 x + BitVec.ofNat 64 x = BitVec.ofNat 64 (2 * x) := by
  rw [← BitVec.ofNat_add]; congr 1; omega

/-- The next block: a pointer to the quadword `x` of a block goes to that of the next one. -/
theorem next_block {x : BitVec 64} {p : BitVec 64} {i : Nat}
    (h : x = p + BitVec.ofNat 64 (8 * blockAt i)) :
    x + (393336 : Int64).toBitVec = p + BitVec.ofNat 64 (8 * blockAt (i + 1)) := by
  rw [h, show (393336 : Int64).toBitVec = BitVec.ofNat 64 (8 * 49167) from rfl, add_qwords,
    show blockAt i + 49167 = blockAt (i + 1) by rw [blockAt_eq, blockAt_eq]; omega]

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {b : Nat}
  {s : MachineData} {f : StatusFlags} {p q w : BitVec 64} {R : Mem 64 → Prop} {g : Reg64s}
  {m : Mem 64} {B T S : List UInt8} {k : Nat} {ra : Int64}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

/-- **`.LblockIndex`**: the index of the block with the root in `rdx`. -/
theorem blockIndex_exec (hQ : HasAt P blockIndex b) (h : Setup p q w R g m B T S k) {r : BitVec 64}
    (hr : g.get64 .rdx = r) (hc : blockCount B ≤ 16) (hk : 8 * (k + 1) ≤ S.length)
    (hra : qwordAt S k = ra.toBitVec)
    (done : ∀ g' f', Keeps [.rax, .rcx, .r8, .rsp] g g' → Setup p q w R g' m B T S (k + 1) →
      g'.get64 .rax = BitVec.ofNat 64 (indexOf B r) → Runs ⟨stateOf s g' f' m, ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have hB := h.stateLength
  have loop : ∀ d i g' f', i + d = blockCount B → Keeps [.rax, .rcx, .r8, .rsp] g g' →
      Setup p q w R g' m B T S k → g'.get64 .rax = BitVec.ofNat 64 (indexTo B r i) →
      g'.get64 .r8 = BitVec.ofNat 64 i → g'.get64 .rcx = p + BitVec.ofNat 64 (8 * blockAt i) →
      Runs ⟨stateOf s g' f' m, (exe).addrOf (b + 4)⟩ := by
    intro d
    induction d with
    | zero =>
      intro i g' f' hi hg h' hax h8 hcx
      refine label_step (hQ.code 4 _ rfl) (compare_step (hQ.code 5 _ rfl) (reads_reg h8)
        (reads_mem 97 h'.mem (by omega) h.stateLe (addr_of h'.rdi rfl) rfl) fun f hz hcf => ?_)
      rw [toNat_small (by omega)] at hcf
      refine jae_step _ (hQ.code 6 _ rfl) (hQ.label _ 14 rfl) hcf (fun _ => ?_)
        fun hlt => absurd hlt (by have : blockCount B = (qwordAt B 97).toNat := rfl; omega)
      refine label_step (hQ.code 14 _ rfl) (return_sub (hQ.code 15 _ rfl) h' hk hra fun h'' => ?_)
      exact done _ _ (hg.set (by decide) _) h'' (by
        rw [indexOf, show blockCount B = i by omega]; exact hax)
    | succ d ih =>
      intro i g' f' hi hg h' hax h8 hcx
      have hat := blockAt_eq i
      refine label_step (hQ.code 4 _ rfl) (compare_step (hQ.code 5 _ rfl) (reads_reg h8)
        (reads_mem 97 h'.mem (by omega) h.stateLe (addr_of h'.rdi rfl) rfl) fun f hz hcf => ?_)
      rw [toNat_small (by omega)] at hcf
      refine jae_step _ (hQ.code 6 _ rfl) (hQ.label _ 14 rfl) hcf
        (fun hge => absurd (show i < (qwordAt B 97).toNat from by
          have : blockCount B = (qwordAt B 97).toNat := rfl
          omega) hge) fun _ => ?_
      refine compare_step (hQ.code 7 _ rfl) (reads_mem (blockAt i) h'.mem (by omega) h.stateLe
        ((BitVec.add_zero _).trans hcx) rfl)
        (reads_reg ((hg .rdx (by decide)).trans hr)) fun f hz _ => ?_
      have next : ∀ g'' f'', Keeps [.rax, .rcx, .r8, .rsp] g g'' → Setup p q w R g'' m B T S k →
          g''.get64 .rax = BitVec.ofNat 64 (indexTo B r (i + 1)) →
          g''.get64 .r8 = BitVec.ofNat 64 i → g''.get64 .rcx = p + BitVec.ofNat 64 (8 * blockAt i) →
          Runs ⟨stateOf s g'' f'' m, (exe).addrOf (b + 10)⟩ := by
        intro g'' f'' hg'' h'' hax'' h8'' hcx''
        refine label_step (hQ.code 10 _ rfl) (inc_step (hQ.code 11 _ rfl)
          (v := BitVec.ofNat 64 (i + 1)) (by rw [h8'']; exact ofNat_succ i) fun f =>
          add_const_step (hQ.code 12 _ rfl) (next_block hcx'') fun f =>
          jump_step _ (hQ.code 13 _ rfl) (hQ.label _ 4 rfl) ?_)
        exact ih (i + 1) _ f (by omega) ((hg''.set (by decide) _).set (by decide) _)
          (h''.regs rfl rfl rfl) hax'' rfl rfl
      refine jnz_step _ (hQ.code 8 _ rfl) (hQ.label _ 10 rfl) hz (fun hne => ?_) fun he => ?_
      · exact next _ _ hg h' (by rw [indexTo, ite_eq_right hne]; exact hax) h8 hcx
      · refine mov_step (hQ.code 9 _ rfl) (reads_reg h8) ?_
        exact next _ _ (hg.set (by decide) _) (h'.regs rfl rfl rfl)
          (by rw [indexTo, ite_eq_left he]; rfl) h8 hcx
  refine label_step (hQ.code 0 _ rfl) (const_step (hQ.code 1 _ rfl) rfl
    (clear_step (hQ.code 2 _ rfl) fun f => lea_step (hQ.code 3 _ rfl)
      (addr_of (j := 102) h.rdi rfl) ?_))
  exact loop (blockCount B) 0 _ _ (by omega)
    ((((Keeps.refl _ g).set (by decide) _).set (by decide) _).set (by decide) _)
    (h.regs rfl rfl rfl) rfl rfl (by rw [blockAt_eq]; rfl)

/-- **`.LviableAncestor`**: the index of the newest ancestor candidate among the ancestors of the
block at the index in `rdx`, or 16 when there is none. -/
theorem viableAncestor_exec (hQ : HasAt P viableAncestor b) (h : Setup p q w R g m B T S k)
    (hT : IsTable B T) {i : Nat} (hi : i ≤ 16) (hr : g.get64 .rdx = BitVec.ofNat 64 i)
    (hc : blockCount B ≤ 16) (hk : 8 * (k + 1) ≤ S.length) (hra : qwordAt S k = ra.toBitVec)
    (done : ∀ g' f' d, Keeps [.rax, .rcx, .r8, .r11, .rsp] g g' →
      Setup p q w R g' m B T S (k + 1) → g'.get64 .rax = BitVec.ofNat 64 d →
      IsNewestTo (fun a => i < blockCount B ∧ AncOf B a i ∧ CandidateAt B a) (blockCount B) d →
      Runs ⟨stateOf s g' f' m, ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have hTl := h.tableLength
  have hbits : Bits (qwordAt T i &&& qwordAt T 20) fun a => a < blockCount B ∧
      (i < blockCount B ∧ AncOf B a i ∧ CandidateAt B a) :=
    ((hT.entry i hi).and hT.candidates).congr fun a _ =>
      ⟨fun h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.2⟩, fun h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.1, h.2.2.2⟩⟩
  have loop : ∀ e j g' f' d, j + e = 17 → Keeps [.rax, .rcx, .r8, .r11, .rsp] g g' →
      Setup p q w R g' m B T S k → g'.get64 .rax = BitVec.ofNat 64 d →
      g'.get64 .rcx = BitVec.ofNat 64 j → g'.get64 .r8 = qwordAt T i &&& qwordAt T 20 →
      j ≤ blockCount B →
      IsNewestTo (fun a => i < blockCount B ∧ AncOf B a i ∧ CandidateAt B a) j d →
      Runs ⟨stateOf s g' f' m, (exe).addrOf (b + 5)⟩ := by
    intro e
    induction e with
    | zero => intro j g' f' d he _ _ _ _ _ hj; omega
    | succ e ih =>
      intro j g' f' d he hg h' hax hcx h8 hj hd
      refine label_step (hQ.code 5 _ rfl) (const_step (hQ.code 6 _ rfl) (c := 1#64) rfl
        (shlx_step (hQ.code 7 _ rfl) (x := 1#64) (k := j) rfl
          ((congrArg BitVec.toNat hcx).trans (toNat_small (by omega))) (by omega)
          (compare_step (hQ.code 8 _ rfl) (reads_reg h8) (reads_reg rfl) fun f _ hcf =>
            jb_step _ (hQ.code 9 _ rfl) (hQ.label _ 16 rfl) hcf (fun hlt => ?_) fun hge => ?_)))
      · refine label_step (hQ.code 16 _ rfl) (return_sub (hQ.code 17 _ rfl)
          (h'.regs rfl rfl rfl) hk hra fun h'' => ?_)
        refine done _ _ d ((hg.set (by decide) _).set (by decide) _ |>.set (by decide) _) h'' hax ?_
        have hn := hbits.none_from (by omega) hlt
        have hn' : ∀ a, a < blockCount B →
            (i < blockCount B ∧ AncOf B a i ∧ CandidateAt B a) → a < j := fun a ha hp =>
          Nat.lt_of_not_le fun hja => hn a (by omega) hja ⟨ha, hp⟩
        rcases hd with ⟨hd, hno⟩ | ⟨hd, hp, hmax⟩
        · exact .inl ⟨hd, fun a ha hp => hno a (hn' a ha hp) hp⟩
        · exact .inr ⟨by omega, hp, fun a ha hp => hmax a (hn' a ha hp) hp⟩
      · have hjc : j < blockCount B := hbits.lt_of_ge (fun a ha => ha.1) (by omega) hge
        refine test_bits_step (hQ.code 10 _ rfl) (reads_reg h8) (reads_reg rfl) fun f hz => ?_
        have next : ∀ g'' f'' d', Keeps [.rax, .rcx, .r8, .r11, .rsp] g g'' →
            Setup p q w R g'' m B T S k → g''.get64 .rax = BitVec.ofNat 64 d' →
            g''.get64 .rcx = BitVec.ofNat 64 j →
            g''.get64 .r8 = qwordAt T i &&& qwordAt T 20 →
            IsNewestTo (fun a => i < blockCount B ∧ AncOf B a i ∧ CandidateAt B a) (j + 1) d' →
            Runs ⟨stateOf s g'' f'' m, (exe).addrOf (b + 13)⟩ := by
          intro g'' f'' d' hg'' h'' hax'' hcx'' h8'' hd''
          refine label_step (hQ.code 13 _ rfl) (inc_step (hQ.code 14 _ rfl)
            (v := BitVec.ofNat 64 (j + 1)) (by rw [hcx'']; exact ofNat_succ j) fun f =>
            jump_step _ (hQ.code 15 _ rfl) (hQ.label _ 5 rfl) ?_)
          exact ih (j + 1) _ f d' (by omega) (hg''.set (by decide) _) (h''.regs rfl rfl rfl) hax''
            rfl h8'' hjc hd''
        have hg1 := (hg.set (r := .r11) (by decide) 1#64).set (r := .r11) (by decide) (1#64 <<< j)
        refine jz_step _ (hQ.code 11 _ rfl) (hQ.label _ 13 rfl) hz (fun h0 => ?_) fun h0 => ?_
        · have hno := (hbits.test (by omega)).1 h0
          refine next _ _ d hg1 (h'.regs rfl rfl rfl) hax hcx h8 ?_
          rcases hd with ⟨hd, hn⟩ | ⟨hd, hp, hmax⟩
          · refine .inl ⟨hd, fun a ha hp => ?_⟩
            by_cases e : a = j
            · exact hno ⟨hjc, e ▸ hp⟩
            · exact hn a (by omega) hp
          · refine .inr ⟨by omega, hp, fun a ha hpa => ?_⟩
            by_cases e : a = j
            · exact absurd ⟨hjc, e ▸ hpa⟩ hno
            · exact hmax a (by omega) hpa
        · have hyes := Classical.not_not.1 (mt (hbits.test (by omega)).2 h0)
          refine mov_step (hQ.code 12 _ rfl) (reads_reg hcx) ?_
          exact next _ _ j (hg1.set (by decide) _) (h'.regs rfl rfl rfl) rfl hcx h8
            (.inr ⟨by omega, hyes.2, fun a ha _ => by omega⟩)
  refine label_step (hQ.code 0 _ rfl) (mov_step (hQ.code 1 _ rfl) (reads_index i h.table
    (by omega) h.tableLe (by
      rw [h.rsi, hr, ← Nat.zero_add (8 * i)]
      have := addr_index (d := 0) (b := 0) (i := i) (x := q) rfl rfl rfl
      rw [this, Nat.zero_add, Nat.zero_add]) rfl)
    (and_step (hQ.code 2 _ rfl) (reads_mem 20 h.table (by omega) h.tableLe (addr_of h.rsi rfl) rfl)
      rfl fun f => const_step (hQ.code 3 _ rfl) (c := BitVec.ofNat 64 16) rfl
      (clear_step (hQ.code 4 _ rfl) fun f => ?_)))
  exact loop 17 0 _ f 16 rfl ((((Keeps.refl _ g).set (by decide) _).set (by decide) _).set
    (by decide) _ |>.set (by decide) _) (h.regs rfl rfl rfl) rfl rfl rfl (Nat.zero_le _)
    (.inl ⟨rfl, fun a ha => absurd ha (Nat.not_lt_zero a)⟩)

set_option maxHeartbeats 1000000 in
/-- **`.Ldeepest`**: the index of the deepest block of the set in `rdx`, or 16 when the set is
empty. -/
theorem deepest_exec (n : Nat) (hQ : HasAt P deepest b) (h : Setup p q w R g m B T S k)
    (hT : IsTable B T) (hw : ParentsFirst (tree B)) {x : BitVec 64} {φ : Nat → Prop}
    (hx : BlockSet B x φ) (hr : g.get64 .rdx = x)
    (hc : blockCount B ≤ 16) (hk : 8 * (k + 1) ≤ S.length) (hra : qwordAt S k = ra.toBitVec)
    (done : ∀ g' f' d, Keeps [.rax, .rcx, .r8, .r9, .r10, .r11, .rsp] g g' →
      Setup p q w R g' m B T S (k + 1) → g'.get64 .rax = BitVec.ofNat 64 d →
      IsDeepest n B φ d → Runs ⟨stateOf s g' f' m, ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have hTl := h.tableLength
  have hBl := h.stateLength
  have loop : ∀ e j g' f' d, j + e = 17 → Keeps [.rax, .rcx, .r8, .r9, .r10, .r11, .rsp] g g' →
      Setup p q w R g' m B T S k → g'.get64 .rax = BitVec.ofNat 64 d →
      g'.get64 .rcx = BitVec.ofNat 64 j → g'.get64 .r8 = p + BitVec.ofNat 64 (8 * blockAt j) →
      (d < 16 → (g'.get64 .r9).toNat = depthAt n B d ∧ g'.get64 .r10 = qwordAt B (blockAt d)) →
      j ≤ blockCount B → IsDeepestTo n B φ j d →
      Runs ⟨stateOf s g' f' m, (exe).addrOf (b + 4)⟩ := by
    intro e
    induction e with
    | zero => intro j g' f' d he _ _ _ _ _ _ hj; omega
    | succ e ih =>
      intro j g' f' d he hg h' hax hcx h8 h910 hj hd
      have hdx : g'.get64 .rdx = x := (hg .rdx (by decide)).trans hr
      refine label_step (hQ.code 4 _ rfl) (const_step (hQ.code 5 _ rfl) (c := 1#64) rfl
        (shlx_step (hQ.code 6 _ rfl) (x := 1#64) (k := j) rfl
          ((congrArg BitVec.toNat hcx).trans (toNat_small (by omega))) (by omega)
          (compare_step (hQ.code 7 _ rfl) (reads_reg hdx) (reads_reg rfl) fun f _ hcf =>
            jb_step _ (hQ.code 8 _ rfl) (hQ.label _ 29 rfl) hcf (fun hlt => ?_) fun hge => ?_)))
      · refine label_step (hQ.code 29 _ rfl) (return_sub (hQ.code 30 _ rfl)
          (h'.regs rfl rfl rfl) hk hra fun h'' => ?_)
        refine done _ _ d ((hg.set (by decide) _).set (by decide) _ |>.set (by decide) _) h'' hax ?_
        have hn := hx.none_from (by omega) hlt
        have hn' : ∀ a, a < blockCount B → φ a → a < j := fun a ha hp =>
          Nat.lt_of_not_le fun hja => hn a (by omega) hja ⟨ha, hp⟩
        rcases hd with ⟨hd, hno⟩ | ⟨hd, hp, hmax⟩
        · exact .inl ⟨hd, fun a ha hp => hno a (hn' a ha hp) hp⟩
        · exact .inr ⟨by omega, hp, fun a ha hp => hmax a (hn' a ha hp) hp⟩
      · have hjc : j < blockCount B := hx.lt_of_ge (fun a ha => ha.1) (by omega) hge
        have hat := blockAt_eq j
        refine test_bits_step (hQ.code 9 _ rfl) (reads_reg hdx) (reads_reg rfl) fun f hz => ?_
        have next : ∀ g'' f'' d', Keeps [.rax, .rcx, .r8, .r9, .r10, .r11, .rsp] g g'' →
            Setup p q w R g'' m B T S k → g''.get64 .rax = BitVec.ofNat 64 d' →
            g''.get64 .rcx = BitVec.ofNat 64 j →
            g''.get64 .r8 = p + BitVec.ofNat 64 (8 * blockAt j) →
            (d' < 16 → (g''.get64 .r9).toNat = depthAt n B d' ∧
              g''.get64 .r10 = qwordAt B (blockAt d')) →
            IsDeepestTo n B φ (j + 1) d' →
            Runs ⟨stateOf s g'' f'' m, (exe).addrOf (b + 25)⟩ := by
          intro g'' f'' d' hg'' h'' hax'' hcx'' h8'' h910'' hd''
          refine label_step (hQ.code 25 _ rfl) (inc_step (hQ.code 26 _ rfl)
            (v := BitVec.ofNat 64 (j + 1)) (by rw [hcx'']; exact ofNat_succ j) fun f =>
            add_const_step (hQ.code 27 _ rfl) (next_block h8'') fun f =>
            jump_step _ (hQ.code 28 _ rfl) (hQ.label _ 4 rfl) ?_)
          exact ih (j + 1) _ f d' (by omega) ((hg''.set (by decide) _).set (by decide) _)
            (h''.regs rfl rfl rfl) hax'' rfl rfl h910'' hjc hd''
        have hg1 := (hg.set (r := .r11) (by decide) 1#64).set (r := .r11) (by decide) (1#64 <<< j)
        -- The block does not become the one to return.
        have keep : ∀ g'' f'', Keeps [.rax, .rcx, .r8, .r9, .r10, .r11, .rsp] g g'' →
            Setup p q w R g'' m B T S k → g''.get64 .rax = g'.get64 .rax →
            g''.get64 .rcx = g'.get64 .rcx → g''.get64 .r8 = g'.get64 .r8 →
            g''.get64 .r9 = g'.get64 .r9 → g''.get64 .r10 = g'.get64 .r10 →
            (φ j → d < j ∧ Deeper n B d j) →
            Runs ⟨stateOf s g'' f'' m, (exe).addrOf (b + 25)⟩ := by
          intro g'' f'' hg'' h'' e1 e2 e3 e4 e5 hw'
          refine next _ _ d hg'' h'' (e1.trans hax) (e2.trans hcx) (e3.trans h8)
            (fun hlt => by rw [e4, e5]; exact h910 hlt) ?_
          rcases hd with ⟨hd, hn⟩ | ⟨hd, hp, hmax⟩
          · refine .inl ⟨hd, fun a ha hp => ?_⟩
            by_cases e : a = j
            · have := hw' (e ▸ hp); omega
            · exact hn a (by omega) hp
          · refine .inr ⟨by omega, hp, fun a ha hpa => ?_⟩
            by_cases e : a = j
            · rw [e]; exact .inr (hw' (e ▸ hpa)).2
            · exact hmax a (by omega) hpa
        refine jz_step _ (hQ.code 10 _ rfl) (hQ.label _ 25 rfl) hz (fun h0 => ?_) fun h0 => ?_
        · have hno := (hx.test (by omega)).1 h0
          exact keep _ _ hg1 (h'.regs rfl rfl rfl) rfl rfl rfl rfl rfl
            fun hp => absurd ⟨hjc, hp⟩ hno
        · have hyes := (Classical.not_not.1 (mt (hx.test (by omega)).2 h0)).2
          have hdep : (qwordAt T j &&& qwordAt T 17).cpop.toNat = depthAt n B j :=
            depth_cpop hT hc hjc
          -- From the comparison of the depths on.
          have compare : ∀ g2 f2, Keeps [.rax, .rcx, .r8, .r9, .r10, .r11, .rsp] g g2 →
              Keeps [.r11] g' g2 → (g2.get64 .r11).toNat = depthAt n B j →
              Runs ⟨stateOf s g2 f2 m, (exe).addrOf (b + 14)⟩ := by
            intro g2 f2 hg2 h12 e11
            have h2 := h'.keeps h12 (by decide)
            have e1 := h12 .rax (by decide)
            have e2 := h12 .rcx (by decide)
            have e3 := h12 .r8 (by decide)
            have e4 := h12 .r9 (by decide)
            have e5 := h12 .r10 (by decide)
            -- The block becomes the one to return.
            have take : ∀ f'', ((d < j ∧ φ d) → Deeper n B j d) →
                Runs ⟨stateOf s g2 f'' m, (exe).addrOf (b + 21)⟩ := by
              intro f'' hbetter
              refine label_step (hQ.code 21 _ rfl) (mov_step (hQ.code 22 _ rfl)
                (reads_reg (e2.trans hcx)) (mov_step (hQ.code 23 _ rfl)
                (reads_reg (v := g2.get64 .r11) rfl) (mov_step (hQ.code 24 _ rfl)
                (reads_mem (blockAt j) h2.mem (by omega) h.stateLe
                  ((BitVec.add_zero _).trans (e3.trans h8)) rfl) ?_)))
              refine next _ _ j (((hg2.set (by decide) _).set (by decide) _).set (by decide) _)
                (h2.regs rfl rfl rfl) rfl (e2.trans hcx) (e3.trans h8) (fun _ => ⟨e11, rfl⟩)
                (.inr ⟨by omega, hyes, fun a ha hpa => ?_⟩)
              by_cases e : a = j
              · exact .inl e
              · rcases hd with ⟨-, hn⟩ | ⟨hd, hp, hmax⟩
                · exact absurd hpa (hn a (by omega))
                · have hb := hbetter ⟨hd, hp⟩
                  refine .inr ?_
                  rcases hmax a (by omega) hpa with e' | e'
                  · rw [e']; exact hb
                  · unfold Deeper at hb e' ⊢; omega
            refine compare_step (hQ.code 14 _ rfl) (reads_reg (e1.trans hax)) (reads_const
              (v := BitVec.ofNat 64 16) rfl) fun f hz _ => jz_step _ (hQ.code 15 _ rfl)
              (hQ.label _ 21 rfl) hz (fun e => take _ fun hd' => ?_) fun hne => ?_
            · have := congrArg BitVec.toNat e
              have hlt : d < 2 ^ 64 := by omega
              rw [toNat_small hlt, toNat_small (by decide)] at this
              omega
            · have hdj : d < j := by
                rcases hd with ⟨hd, -⟩ | ⟨hd, -⟩
                · exact absurd (by rw [hd]) hne
                · exact hd
              obtain ⟨h9, h10⟩ := h910 (by omega)
              refine compare_step (hQ.code 16 _ rfl) (reads_reg (v := g2.get64 .r11) rfl)
                (reads_reg e4) fun f hz hcf => jb_step _ (hQ.code 17 _ rfl) (hQ.label _ 25 rfl) hcf
                (fun hlt => ?_) fun hge => jnz_step _ (hQ.code 18 _ rfl) (hQ.label _ 21 rfl) hz
                  (fun hne' => take _ fun _ => ?_) fun heq => ?_
              · rw [e11, h9] at hlt
                exact keep _ _ hg2 h2 e1 e2 e3 e4 e5 fun _ => ⟨hdj, .inl hlt⟩
              · rw [e11, h9] at hge
                have : depthAt n B j ≠ depthAt n B d := fun e =>
                  hne' (BitVec.eq_of_toNat_eq (by rw [e11, h9, e]))
                exact .inl (by omega)
              · have hde : depthAt n B j = depthAt n B d := by rw [← e11, ← h9, heq]
                refine compare_step (hQ.code 19 _ rfl) (reads_mem (blockAt j) h2.mem (by omega)
                  h.stateLe ((BitVec.add_zero _).trans (e3.trans h8)) rfl)
                  (reads_reg (e5.trans h10)) fun f _ hcf =>
                  jae_step _ (hQ.code 20 _ rfl) (hQ.label _ 25 rfl) hcf (fun hge => ?_)
                    fun hlt => ?_
                · refine keep _ _ hg2 h2 e1 e2 e3 e4 e5 fun _ => ⟨hdj, .inr ⟨hde, ?_⟩⟩
                  have hne : blockRoot B d ≠ blockRoot B j := fun e =>
                    absurd (blockRoot_inj' hw (by omega) hjc e) (by omega)
                  unfold blockRoot at hne ⊢
                  omega
                · exact take _ fun _ => .inr ⟨hde.symm, hlt⟩
          refine mov_step (hQ.code 11 _ rfl) (v := qwordAt T j) (reads_index j h'.table
            (by omega) h.tableLe ((addr_index (b := 0) h'.rsi hcx rfl).trans (by
              rw [Nat.zero_add])) rfl)
            (and_step (hQ.code 12 _ rfl) (x := qwordAt T j) (reads_mem 17 h'.table (by omega)
              h.tableLe (addr_of h'.rsi rfl) rfl) rfl fun f =>
            popcnt_step (hQ.code 13 _ rfl) (x := qwordAt T j &&& qwordAt T 17) rfl fun f => ?_)
          refine compare _ _ (((hg1.set (by decide) _).set (by decide) _).set (by decide) _)
            ((((((Keeps.refl _ g').set (by decide) _).set (by decide) _).set (by decide) _).set
              (by decide) _).set (by decide) _) ?_
          rw [get64_set64_self]; exact hdep
  refine label_step (hQ.code 0 _ rfl) (const_step (hQ.code 1 _ rfl) (c := BitVec.ofNat 64 16) rfl
    (clear_step (hQ.code 2 _ rfl) fun f => lea_step (hQ.code 3 _ rfl)
      (addr_of (j := 102) h.rdi rfl) ?_))
  exact loop 17 0 _ f 16 rfl (((Keeps.refl _ g).set (by decide) _).set (by decide) _ |>.set
    (by decide) _) (h.regs rfl rfl rfl) rfl rfl (by rw [blockAt_eq]; rfl)
    (fun h => absurd h (Nat.lt_irrefl 16)) (Nat.zero_le _)
    (.inl ⟨rfl, fun a ha => absurd ha (Nat.not_lt_zero a)⟩)

/-! ## The calls of these subroutines -/

/-- A call of `.LblockIndex`. -/
theorem call_blockIndex {i : Nat}
    (hd : P[i]? = some (callTo ".LblockIndex"))
    (hQ : HasAt P blockIndex b) (h : Setup p q w R g m B T S (k + 1)) {r : BitVec 64}
    (hr : g.get64 .rdx = r) (hc : blockCount B ≤ 16) (hk : 8 * (k + 1) ≤ S.length)
    (done : ∀ g' f' m' S', Keeps [.rax, .rcx, .r8] g g' → Setup p q w R g' m' B T S' (k + 1) →
      SameAbove (k + 1) S S' → g'.get64 .rax = BitVec.ofNat 64 (indexOf B r) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  call_sub _ hd (hQ.label _ 0 rfl) h hk fun m' S' h' hS hra =>
    blockIndex_exec hQ h' (r := r) hr hc (by rw [hS.1]; exact hk) hra fun g2 f2 hg2 h2 hax =>
      done _ _ _ _ ((((Keeps.refl (.rsp :: [.rax, .rcx, .r8]) g).set (by decide) _).trans
        (hg2.mono (by decide))).restore (h2.rsp.trans h.rsp.symm)) h2 hS hax

/-- A call of `.LviableAncestor`. -/
theorem call_viableAncestor {i : Nat}
    (hd : P[i]? = some (callTo ".LviableAncestor"))
    (hQ : HasAt P viableAncestor b) (h : Setup p q w R g m B T S (k + 1)) (hT : IsTable B T)
    {a : Nat} (ha : a ≤ 16) (hr : g.get64 .rdx = BitVec.ofNat 64 a) (hc : blockCount B ≤ 16)
    (hk : 8 * (k + 1) ≤ S.length)
    (done : ∀ g' f' m' S' d, Keeps [.rax, .rcx, .r8, .r11] g g' →
      Setup p q w R g' m' B T S' (k + 1) → SameAbove (k + 1) S S' →
      g'.get64 .rax = BitVec.ofNat 64 d →
      IsNewestTo (fun x => a < blockCount B ∧ AncOf B x a ∧ CandidateAt B x) (blockCount B) d →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  call_sub _ hd (hQ.label _ 0 rfl) h hk fun m' S' h' hS hra =>
    viableAncestor_exec hQ h' hT ha hr hc (by rw [hS.1]; exact hk) hra fun g2 f2 d hg2 h2 hax hd =>
      done _ _ _ _ d ((((Keeps.refl (.rsp :: [.rax, .rcx, .r8, .r11]) g).set (by decide) _).trans
        (hg2.mono (by decide))).restore (h2.rsp.trans h.rsp.symm)) h2 hS hax hd

/-- A call of `.Ldeepest`. -/
theorem call_deepest (n : Nat) {i : Nat}
    (hd : P[i]? = some (callTo ".Ldeepest"))
    (hQ : HasAt P deepest b) (h : Setup p q w R g m B T S (k + 1)) (hT : IsTable B T)
    (hw : ParentsFirst (tree B)) {x : BitVec 64} {φ : Nat → Prop} (hx : BlockSet B x φ)
    (hr : g.get64 .rdx = x) (hc : blockCount B ≤ 16) (hk : 8 * (k + 1) ≤ S.length)
    (done : ∀ g' f' m' S' d, Keeps [.rax, .rcx, .r8, .r9, .r10, .r11] g g' →
      Setup p q w R g' m' B T S' (k + 1) → SameAbove (k + 1) S S' →
      g'.get64 .rax = BitVec.ofNat 64 d → IsDeepest n B φ d →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  call_sub _ hd (hQ.label _ 0 rfl) h hk fun m' S' h' hS hra =>
    deepest_exec n hQ h' hT hw hx hr hc (by rw [hS.1]; exact hk) hra fun g2 f2 d hg2 h2 hax hd =>
      done _ _ _ _ d ((((Keeps.refl (.rsp :: [.rax, .rcx, .r8, .r9, .r10, .r11]) g).set
        (by decide) _).trans (hg2.mono (by decide))).restore (h2.rsp.trans h.rsp.symm)) h2 hS hax hd

end

end GoldilocksAsm
