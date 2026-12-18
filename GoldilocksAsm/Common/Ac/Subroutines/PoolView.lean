module

public import GoldilocksAsm.Common.Ac.Subroutines.ViewFill

/-! # The subroutine that makes the view of a pool

The execution of `.LpoolView` (`Common/Ac/Program.lean`) in kraken's semantics, in any program that
has it: the view table gets the votes `poolViewValue` names
(`Common/Ac/Subroutines/ViewTable.lean`), with the support alone in their flags, and no quadword of
the tables outside the view table is written. Nothing in this file defines how an instruction
executes. -/

public section

namespace GoldilocksAsm

open Kraken (WellFormedLayout)
open Std.ExtHashMap

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {b bi ba : Nat}
  {s : MachineData} {f : StatusFlags} {p q w : BitVec 64} {R : Mem 64 → Prop} {g : Reg64s}
  {m : Mem 64} {B T S : List UInt8} {k : Nat} {ra : Int64}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

/-- The registers `.LpoolView` keeps on the stack, and those a call can write. -/
private abbrev poolRegs : List Reg64 :=
  .rbx :: .r12 :: .r13 :: .r14 :: .r15 :: .rsp :: lockRegs

set_option maxHeartbeats 4000000 in
/-- **`.LpoolView`**: the view table gets the view of the pool of the slot before. -/
theorem poolView_exec (n : Nat) (hn : n < 2 ^ 64) (hQ : HasAt P (poolView n) b)
    (hI : HasAt P blockIndex bi) (hA : HasAt P viewAdd ba)
    (h : Setup p q w R g m B T S (k + 7)) (hT : IsTable B T) (hTl : 8880 ≤ T.length)
    (hc : blockCount B ≤ 16) (hpool : (qwordAt B 788680).toNat ≤ 16)
    {σ c₁ c₂ ch : BitVec 64} (hdx : g.get64 .rdx = σ) (hcx : g.get64 .rcx = c₁)
    (h8 : g.get64 .r8 = c₂) (h9 : g.get64 .r9 = ch)
    (hk : 8 * (k + 8) ≤ S.length) (hra : qwordAt S (k + 7) = ra.toBitVec)
    (done : ∀ g' f' m' T' S', Keeps (.rsp :: lockRegs) g g' →
      Setup p q w R g' m' B T' S' (k + 8) → SameAbove (k + 7) S S' →
      ViewTable B T' (poolViewValue n B σ c₁ c₂ ch) →
      Unsealed T' (poolViewValue n B σ c₁ c₂ ch) → T'.length = T.length →
      (∀ j, j < 21 ∨ 1110 ≤ j → qwordAt T' j = qwordAt T j) →
      Runs ⟨stateOf s g' f' m', ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have hBl := h.stateLength
  -- The loop over the votes of the pool, with the five registers on the stack `S1`.
  have loop : ∀ S1, SameAbove (k + 7) S S1 → qwordAt S1 (k + 6) = g.get64 .rbx →
      qwordAt S1 (k + 5) = g.get64 .r12 → qwordAt S1 (k + 4) = g.get64 .r13 →
      qwordAt S1 (k + 3) = g.get64 .r14 → qwordAt S1 (k + 2) = g.get64 .r15 →
      ∀ e i g' f' m' T' S', i + e = (qwordAt B 788680).toNat → Keeps poolRegs g g' →
      Setup p q w R g' m' B T' S' (k + 2) → SameAbove (k + 2) S1 S' →
      g'.get64 .rbx = σ → g'.get64 .r12 = c₁ → g'.get64 .r13 = c₂ → g'.get64 .r14 = ch →
      g'.get64 .r15 = BitVec.ofNat 64 i → ViewTable B T' (poolViewTo n B σ c₁ c₂ ch i) →
      Unsealed T' (poolViewTo n B σ c₁ c₂ ch i) → T'.length = T.length →
      (∀ j, j < 21 ∨ 1110 ≤ j → qwordAt T' j = qwordAt T j) → σ ≠ 0#64 →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 15)⟩ := by
    intro S1 hS1 hsbx hs12 hs13 hs14 hs15 e
    have hS1l := hS1.1
    induction e with
    | zero =>
      intro i g' f' m' T' S' hi hg h' hSS hbx h12 h13 h14 h15 hV' hU' hl' hsame hσ
      have hS'l := hSS.1
      refine label_step (hQ.code 15 _ rfl) (compare_step (hQ.code 16 _ rfl) (reads_reg h15)
        (reads_mem 788680 h'.mem (by omega) h'.stateLe (addr_of h'.rdi rfl) rfl) fun f _ hcf =>
        jae_step _ (hQ.code 17 _ rfl) (hQ.label _ 77 rfl) hcf (fun _ => ?_) fun hlt => ?_)
      · refine label_step (hQ.code 77 _ rfl) (pop_step (hQ.code 78 _ rfl) h'.stack (k := k + 2)
          (by omega) h'.stackLength h'.rsp ((hSS.2 _ (Nat.le_refl _)).trans hs15) ?_)
        have hp1 := h'.pop .r15 (by decide) (g.get64 .r15)
        refine pop_step (hQ.code 79 _ rfl) hp1.stack (k := k + 3) (by omega) hp1.stackLength
          hp1.rsp ((hSS.2 _ (by omega)).trans hs14) ?_
        have hp2 := hp1.pop .r14 (by decide) (g.get64 .r14)
        refine pop_step (hQ.code 80 _ rfl) hp2.stack (k := k + 4) (by omega) hp2.stackLength
          hp2.rsp ((hSS.2 _ (by omega)).trans hs13) ?_
        have hp3 := hp2.pop .r13 (by decide) (g.get64 .r13)
        refine pop_step (hQ.code 81 _ rfl) hp3.stack (k := k + 5) (by omega) hp3.stackLength
          hp3.rsp ((hSS.2 _ (by omega)).trans hs12) ?_
        have hp4 := hp3.pop .r12 (by decide) (g.get64 .r12)
        refine pop_step (hQ.code 82 _ rfl) hp4.stack (k := k + 6) (by omega) hp4.stackLength
          hp4.rsp ((hSS.2 _ (by omega)).trans hsbx) ?_
        have hp5 := hp4.pop .rbx (by decide) (g.get64 .rbx)
        refine label_step (hQ.code 83 _ rfl) (return_sub (hQ.code 84 _ rfl) hp5 (by omega)
          (((hSS.2 _ (by omega)).trans (hS1.2 _ (Nat.le_refl _))).trans hra) fun h'' => ?_)
        have e : i = (qwordAt B 788680).toNat := by omega
        have hval : poolViewValue n B σ c₁ c₂ ch = poolViewTo n B σ c₁ c₂ ch i := by
          unfold poolViewValue; rw [ite_eq_right hσ, e]
        rw [← hval] at hV' hU'
        refine done _ _ _ _ _ ?_ h'' (hS1.trans (hSS.mono (by omega))) hV' hU' hl' hsame
        refine ((((Keeps.restore (Keeps.restore ((((((((((((hg.set (by decide) _).set (by decide)
          _).set (by decide) _).set (by decide) _).set (by decide) _).set (by decide) _).set
          (by decide) _).set (by decide) _).set (by decide) _).set (by decide) _).set (by decide)
          _) : Keeps poolRegs g _) ?_) ?_).restore ?_).restore ?_).restore ?_) <;>
          repeat (first | rw [get64_set64_self] | rw [get64_set64_ne _ _ (by decide)])
      · rw [toNat_small (by omega)] at hlt; omega
    | succ e ih =>
      intro i g' f' m' T' S' hi hg h' hSS hbx h12 h13 h14 h15 hV' hU' hl' hsame hσ
      have hS'l := hSS.1
      have hiC : i < (qwordAt B 788680).toNat := by omega
      have hT' : IsTable B T' := hT.of_same fun j hj => hsame j (.inl hj)
      refine label_step (hQ.code 15 _ rfl) (compare_step (hQ.code 16 _ rfl) (reads_reg h15)
        (reads_mem 788680 h'.mem (by omega) h'.stateLe (addr_of h'.rdi rfl) rfl) fun f _ hcf =>
        jae_step _ (hQ.code 17 _ rfl) (hQ.label _ 77 rfl) hcf (fun hge => ?_) fun _ => ?_)
      · rw [toNat_small (by omega)] at hge; omega
      -- The end of the turn.
      have next : ∀ g3 f3 m3 T3 S3, Keeps lockRegs g' g3 → Setup p q w R g3 m3 B T3 S3 (k + 2) →
          SameAbove (k + 2) S' S3 → ViewTable B T3 (poolViewTo n B σ c₁ c₂ ch (i + 1)) →
          Unsealed T3 (poolViewTo n B σ c₁ c₂ ch (i + 1)) → T3.length = T.length →
          (∀ j, j < 21 ∨ 1110 ≤ j → qwordAt T3 j = qwordAt T j) →
          Runs ⟨stateOf s g3 f3 m3, (exe).addrOf (b + 74)⟩ := by
        intro g3 f3 m3 T3 S3 hg3 h3 hS3 hV3 hU3 hl3 hs3
        refine label_step (hQ.code 74 _ rfl) (inc_step (hQ.code 75 _ rfl)
          (v := BitVec.ofNat 64 (i + 1)) (by rw [hg3 .r15 (by decide), h15]; exact ofNat_succ i)
          fun f => jump_step _ (hQ.code 76 _ rfl) (hQ.label _ 15 rfl) ?_)
        exact ih (i + 1) _ _ _ _ _ (by omega)
          ((hg.trans (hg3.mono (by decide))).set (by decide) _)
          (h3.keeps (l := [.r15]) (by keeps_set) (by decide)) (hSS.trans hS3)
          ((get64_set64_ne _ _ (by decide)).trans ((hg3 .rbx (by decide)).trans hbx))
          ((get64_set64_ne _ _ (by decide)).trans ((hg3 .r12 (by decide)).trans h12))
          ((get64_set64_ne _ _ (by decide)).trans ((hg3 .r13 (by decide)).trans h13))
          ((get64_set64_ne _ _ (by decide)).trans ((hg3 .r14 (by decide)).trans h14))
          (get64_set64_self _ _ _) hV3 hU3 hl3 hs3 hσ
      -- The vote gives none to the view.
      have skip : ∀ g3 f3, Keeps lockRegs g' g3 → poolVote n B σ c₁ c₂ ch i = none →
          Runs ⟨stateOf s g3 f3 m', (exe).addrOf (b + 74)⟩ := fun g3 f3 hg3 hnone =>
        next _ _ _ _ _ hg3 (h'.keeps hg3 (by decide)) (SameAbove.refl _ _)
          (by rw [poolViewTo_none hnone]; exact hV') (by rw [poolViewTo_none hnone]; exact hU')
          hl' hsame
      refine mov_step (hQ.code 18 _ rfl) (reads_reg h15) (add_step (hQ.code 19 _ rfl)
        (v := BitVec.ofNat 64 (2 * i)) ?_ fun f => add_step (hQ.code 20 _ rfl)
        (v := BitVec.ofNat 64 (3 * i)) ?_ fun f => ?_)
      · rw [get64_set64_self, ← BitVec.ofNat_add]; congr 1; omega
      · rw [get64_set64_self, get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide),
          h15, ← BitVec.ofNat_add]
        congr 1; omega
      have hg1 : Keeps [.r9] g' (((g'.set64 .r9 (BitVec.ofNat 64 i)).set64 .r9
          (BitVec.ofNat 64 (2 * i))).set64 .r9 (BitVec.ofNat 64 (3 * i))) := by keeps_set
      have h91 := get64_set64_self ((g'.set64 .r9 (BitVec.ofNat 64 i)).set64 .r9
        (BitVec.ofNat 64 (2 * i))) .r9 (BitVec.ofNat 64 (3 * i))
      generalize ((g'.set64 .r9 (BitVec.ofNat 64 i)).set64 .r9 (BitVec.ofNat 64 (2 * i))).set64
        .r9 (BitVec.ofNat 64 (3 * i)) = g1 at hg1 h91 ⊢
      have h1 := h'.keeps hg1 (by decide)
      generalize hv : qwordAt B (788681 + 3 * i) = v
      generalize hh : qwordAt B (788682 + 3 * i) = hd
      refine mov_step (hQ.code 21 _ rfl) (reads_index (788681 + 3 * i) h1.mem (by omega)
        h1.stateLe (addr_index (b := 788681) (i := 3 * i) h1.rdi h91 rfl) hv)
        (const_step (hQ.code 22 _ rfl) (c := BitVec.ofNat 64 n) Int64.toBitVec_ofNat'
          (cmp_step (hQ.code 23 _ rfl) (v := v) (w := BitVec.ofNat 64 n)
            ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
            (get64_set64_self _ _ _) fun f _ hcf =>
            jae_step _ (hQ.code 24 _ rfl) (hQ.label _ 74 rfl) hcf (fun hge => ?_) fun hlt => ?_))
      · rw [toNat_small hn] at hge
        exact skip _ _ (((hg1.mono (by decide)).set (by decide) _).set (by decide) _)
          (poolVote_skip hv rfl fun hc' => hge hc'.1)
      rw [toNat_small hn] at hlt
      refine mov_step (hQ.code 25 _ rfl) (reads_index (788682 + 3 * i) h1.mem (by omega)
        h1.stateLe (addr_index (b := 788682) (i := 3 * i) ((get64_set64_ne _ _ (by decide)).trans
          ((get64_set64_ne _ _ (by decide)).trans h1.rdi)) ((get64_set64_ne _ _ (by decide)).trans
          ((get64_set64_ne _ _ (by decide)).trans h91)) rfl) hh)
        (clear_step (hQ.code 26 _ rfl) fun f => ?_)
      have hg2 : Keeps [.rax, .rcx, .r10, .r11] g1 ((((g1.set64 .r10 v).set64 .rax
          (BitVec.ofNat 64 n)).set64 .r11 hd).set64 .rcx 0#64) := by keeps_set
      have h102 : ((((g1.set64 .r10 v).set64 .rax (BitVec.ofNat 64 n)).set64 .r11 hd).set64 .rcx
          0#64).get64 .r10 = v := by
        repeat (first | rw [get64_set64_self] | rw [get64_set64_ne _ _ (by decide)])
      have h112 : ((((g1.set64 .r10 v).set64 .rax (BitVec.ofNat 64 n)).set64 .r11 hd).set64 .rcx
          0#64).get64 .r11 = hd := by
        repeat (first | rw [get64_set64_self] | rw [get64_set64_ne _ _ (by decide)])
      have hcx2 : ((((g1.set64 .r10 v).set64 .rax (BitVec.ofNat 64 n)).set64 .r11 hd).set64 .rcx
          0#64).get64 .rcx = BitVec.ofNat 64 (3 * 0) := get64_set64_self _ _ _
      generalize (((g1.set64 .r10 v).set64 .rax (BitVec.ofNat 64 n)).set64 .r11 hd).set64 .rcx
        0#64 = g2 at hg2 h102 h112 hcx2 ⊢
      have hg02 : Keeps lockRegs g' g2 := (hg1.mono (by decide)).trans (hg2.mono (by decide))
      have h2 := h'.keeps hg02 (by decide)
      generalize hF : firstFrom B v hd i 0 = F
      have hFi : F ≤ i := by
        have := firstFrom_le B v hd i 0
        rw [hF] at this
        omega
      have ht : poolStamp B i = qwordAt B (788683 + 3 * F) := by rw [poolStamp_eq hv hh, hF]
      -- From the time the vote was accepted on.
      have stamp : ∀ g3 f3, Keeps [.rcx] g2 g3 → g3.get64 .rcx = BitVec.ofNat 64 (3 * F) →
          Runs ⟨stateOf s g3 f3 m', (exe).addrOf (b + 35)⟩ := by
        intro g3 f3 hg3 hcx3
        have h3 := h2.keeps hg3 (by decide)
        refine label_step (hQ.code 35 _ rfl) (mov_step (hQ.code 36 _ rfl)
          (reads_index (788683 + 3 * F) h3.mem (by omega) h3.stateLe
            (addr_index (b := 788683) (i := 3 * F) h3.rdi hcx3 rfl) rfl) ?_)
        generalize qwordAt B (788683 + 3 * F) = t at ht ⊢
        have hg24 : Keeps [.rax, .rcx] g2 (g3.set64 .rax t) :=
          (hg3.mono (by decide)).set (by decide) _
        have hax4 := get64_set64_self g3 .rax t
        generalize g3.set64 .rax t = g4 at hg24 hax4 ⊢
        have hg04 : Keeps lockRegs g' g4 := hg02.trans (hg24.mono (by decide))
        -- The vote is in the view.
        have hin : ∀ f5, (ch &&& 1#64 ≠ 0#64 ∨ t.toNat < c₁.toNat) →
            Runs ⟨stateOf s g4 f5 m', (exe).addrOf (b + 41)⟩ := by
          intro f5 hc1
          -- The vote goes to the table.
          have add : ∀ g6 f6 m6 S6 (sup : Bool), Keeps [.rax, .rcx, .rdx, .r8, .r9] g2 g6 →
              Setup p q w R g6 m6 B T' S6 (k + 2) → SameAbove (k + 2) S' S6 →
              g6.get64 .r9 = flagsOf sup false false →
              (sup = true ↔ PoolSupport B σ c₂ ch t hd) →
              Runs ⟨stateOf s g6 f6 m6, (exe).addrOf (b + 69)⟩ := by
            intro g6 f6 m6 S6 sup hg6 h6 hS6 h96 hsup
            have hx : poolVote n B σ c₁ c₂ ch i = some (v, hd, sup) :=
              poolVote_take hv hh ht ⟨hlt, hc1⟩ hsup
            have hlenV := length_poolViewTo n B σ c₁ c₂ ch i
            refine label_step (hQ.code 69 _ rfl) (mov_step (hQ.code 70 _ rfl)
              (reads_reg ((hg6 .r10 (by decide)).trans h102)) (mov_step (hQ.code 71 _ rfl)
              (reads_reg ((get64_set64_ne _ _ (by decide)).trans
                ((hg6 .r11 (by decide)).trans h112))) (mov_step (hQ.code 72 _ rfl)
              (reads_reg ((get64_set64_ne _ _ (by decide)).trans
                ((get64_set64_ne _ _ (by decide)).trans h96))) ?_)))
            refine call_viewAdd (hQ.code 73 _ rfl) hA hI
              (h6.keeps (l := [.rdx, .rcx, .r8]) (by keeps_set) (by decide)) hV' hU' hc
              (v, hd, sup)
              ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
                (get64_set64_self _ _ _)))
              ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
              (get64_set64_self _ _ _)
              (by have := length_addVote_le (poolViewTo n B σ c₁ c₂ ch i) (v, hd, sup); omega)
              (by rw [hS6.1, hS'l, hS1l]; omega)
              fun g7 f7 m7 T7 S7 hg7 h7 hS7 hV7 hU7 hl7 hs7 => ?_
            rw [← poolViewTo_some hx] at hV7 hU7
            exact next _ _ _ _ _ ((hg02.trans ((((hg6.mono (by decide)).set (by decide) _).set
              (by decide) _).set (by decide) _)).trans hg7) h7 (hS6.trans hS7) hV7 hU7
              (hl7.trans hl') fun j hj => (hs7 j hj).trans (hsame j hj)
          refine label_step (hQ.code 41 _ rfl) (clear_step (hQ.code 42 _ rfl) fun f => ?_)
          have hg25 : Keeps [.rax, .rcx, .rdx, .r8, .r9] g2 (g4.set64 .r9 0#64) :=
            (hg24.mono (by decide)).set (by decide) _
          have h95 : (g4.set64 .r9 0#64).get64 .r9 = flagsOf false false false :=
            get64_set64_self _ _ _
          have hax5 : (g4.set64 .r9 0#64).get64 .rax = t :=
            (get64_set64_ne _ _ (by decide)).trans hax4
          generalize g4.set64 .r9 0#64 = g5 at hg25 h95 hax5 ⊢
          have hg05 : Keeps lockRegs g' g5 := hg02.trans (hg25.mono (by decide))
          have h5 := h'.keeps hg05 (by decide)
          have hbx5 := (hg05 .rbx (by decide)).trans hbx
          have h135 := (hg05 .r13 (by decide)).trans h13
          have h145 := (hg05 .r14 (by decide)).trans h14
          -- The vote is not in the support.
          have nosup : ∀ g6 f6 m6 S6, Keeps [.rax, .rcx, .rdx, .r8] g5 g6 →
              Setup p q w R g6 m6 B T' S6 (k + 2) → SameAbove (k + 2) S' S6 →
              ¬ PoolSupport B σ c₂ ch t hd →
              Runs ⟨stateOf s g6 f6 m6, (exe).addrOf (b + 69)⟩ := fun g6 f6 m6 S6 hg6 h6 hS6 hno =>
            add _ _ _ _ false (hg25.trans (hg6.mono (by decide))) h6 hS6
              ((hg6 .r9 (by decide)).trans h95)
              ⟨fun hf => Bool.noConfusion hf, fun hp => absurd hp hno⟩
          -- The head of the vote.
          have head : ∀ f6, (ch &&& 2#64 ≠ 0#64 ∨ t.toNat < c₂.toNat) →
              Runs ⟨stateOf s g5 f6 m', (exe).addrOf (b + 47)⟩ := by
            intro f6 hc2
            generalize hx : indexOf B hd = x
            have hle : x ≤ 16 := by rw [← hx]; exact indexOf_le hc hd
            refine label_step (hQ.code 47 _ rfl) (mov_step (hQ.code 48 _ rfl)
              (reads_reg ((hg25 .r11 (by decide)).trans h112)) ?_)
            refine call_blockIndex (hQ.code 49 _ rfl) hI
              (h5.keeps (l := [.rdx]) (by keeps_set) (by decide)) (get64_set64_self _ _ _) hc
              (by rw [hS'l, hS1l]; omega) fun g6 f6 m6 S6 hg6 h6 hS6 hax6 => ?_
            rw [hx] at hax6
            have hg56 : Keeps [.rax, .rcx, .rdx, .r8] g5 g6 :=
              ((Keeps.refl _ g5).set (by decide) _).trans (hg6.mono (by decide))
            clear hg6
            refine const_step (hQ.code 50 _ rfl) (c := 1#64) rfl (shlx_step (hQ.code 51 _ rfl)
              (x := 1#64) (k := x) (get64_set64_self _ _ _)
              ((congrArg BitVec.toNat ((get64_set64_ne _ _ (by decide)).trans hax6)).trans
                (toNat_small (by omega))) (by omega)
              (test_bits_step (hQ.code 52 _ rfl) (reads_reg (v := 1#64 <<< x)
                (get64_set64_self _ _ _))
                (reads_mem 17 h6.table (by omega) h6.tableLe
                  (addr_of ((get64_set64_ne _ _ (by decide)).trans
                    ((get64_set64_ne _ _ (by decide)).trans h6.rsi)) rfl) rfl) fun f hz =>
                jz_step _ (hQ.code 53 _ rfl) (hQ.label _ 69 rfl) hz (fun h0 => ?_) fun h0 => ?_))
            · refine nosup _ _ _ _ ((hg56.set (by decide) _).set (by decide) _)
                (h6.keeps (l := [.rcx]) (by keeps_set) (by decide)) hS6 fun hp => ?_
              have h3 := hp.2.1
              rw [hx] at h3
              exact (hT'.frame.test' (by omega)).1 h0 h3
            have hfr := Classical.not_not.1 (mt (hT'.frame.test' (i := x) (by omega)).2 h0)
            have hx16 : x < 16 := by have := hfr.1; omega
            refine mov_step (hQ.code 54 _ rfl) (reads_reg (v := BitVec.ofNat 64 x)
              ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
                hax6))) (const_step (hQ.code 55 _ rfl) (c := BitVec.ofNat 64 117) rfl
              (mulx_step (hQ.code 56 _ rfl) (x := BitVec.ofNat 64 x) (y := BitVec.ofNat 64 117)
                (w := BitVec.ofNat 64 (117 * x))
                ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
                (get64_set64_self _ _ _)
                (by rw [toNat_small (by omega), toNat_small (by decide), toNat_small (by omega)])
                fun u => ?_))
            have hg57 : Keeps [.rax, .rcx, .rdx, .r8] g5 ((((((g6.set64 .rcx 1#64).set64 .rcx
                (1#64 <<< x)).set64 .rdx (BitVec.ofNat 64 x)).set64 .rcx
                (BitVec.ofNat 64 117)).set64 .rcx (BitVec.ofNat 64 (117 * x))).set64 .r8 u) :=
              (((((hg56.set (by decide) _).set (by decide) _).set (by decide) _).set (by decide)
                _).set (by decide) _).set (by decide) _
            have hcx7 : ((((((g6.set64 .rcx 1#64).set64 .rcx (1#64 <<< x)).set64 .rdx
                (BitVec.ofNat 64 x)).set64 .rcx (BitVec.ofNat 64 117)).set64 .rcx
                (BitVec.ofNat 64 (117 * x))).set64 .r8 u).get64 .rcx =
                BitVec.ofNat 64 (117 * x) :=
              (get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)
            have h7 := h6.keeps (l := [.rcx, .rdx, .r8]) (g' := (((((g6.set64 .rcx 1#64).set64
              .rcx (1#64 <<< x)).set64 .rdx (BitVec.ofNat 64 x)).set64 .rcx
              (BitVec.ofNat 64 117)).set64 .rcx (BitVec.ofNat 64 (117 * x))).set64 .r8 u)
              (by keeps_set) (by decide)
            generalize (((((g6.set64 .rcx 1#64).set64 .rcx (1#64 <<< x)).set64 .rdx
              (BitVec.ofNat 64 x)).set64 .rcx (BitVec.ofNat 64 117)).set64 .rcx
              (BitVec.ofNat 64 (117 * x))).set64 .r8 u = g7 at hg57 hcx7 h7 ⊢
            have hg27 : Keeps [.rax, .rcx, .rdx, .r8, .r9] g2 g7 :=
              hg25.trans (hg57.mono (by decide))
            have hbx7 := (hg57 .rbx (by decide)).trans hbx5
            have h137 := (hg57 .r13 (by decide)).trans h135
            have h147 := (hg57 .r14 (by decide)).trans h145
            -- The vote is in the support.
            have support : ∀ f8, (qwordAt B (786889 + 117 * x) = 0#64 ∨
                (qwordAt B (786889 + 117 * x) = 1#64 ∧ (ch &&& 2#64 ≠ 0#64 ∨
                  (qwordAt B (786890 + 117 * x)).toNat < c₂.toNat))) →
                (qwordAt B (786774 + 117 * x)).toNat < σ.toNat →
                Runs ⟨stateOf s g7 f8 m6, (exe).addrOf (b + 67)⟩ := by
              intro f8 hkind hslot
              refine label_step (hQ.code 67 _ rfl) (const_step (hQ.code 68 _ rfl) (c := 1#64) rfl
                (add _ _ _ _ true (hg27.set (by decide) _)
                  (h7.keeps (l := [.r9]) (by keeps_set) (by decide)) hS6
                  (get64_set64_self _ _ _) ⟨fun _ => ?_, fun _ => rfl⟩))
              unfold PoolSupport
              rw [hx]
              exact ⟨hc2, hfr, hslot, hkind⟩
            refine compare_step (hQ.code 57 _ rfl) (reads_index (786774 + 117 * x) h7.mem
              (by omega) h7.stateLe (addr_index (b := 786774) (i := 117 * x) h7.rdi hcx7 rfl) rfl)
              (reads_reg hbx7) fun f _ hcf => jae_step _ (hQ.code 58 _ rfl) (hQ.label _ 69 rfl)
                hcf (fun hge => ?_) fun hslot => ?_
            · refine nosup _ _ _ _ hg57 h7 hS6 fun hp => ?_
              have h3 := hp.2.2.1
              rw [hx] at h3
              exact hge h3
            refine compare_step (hQ.code 59 _ rfl) (reads_index (786889 + 117 * x) h7.mem
              (by omega) h7.stateLe (addr_index (b := 786889) (i := 117 * x) h7.rdi hcx7 rfl) rfl)
              (reads_const (v := 0#64) rfl) fun f hz _ => jz_step _ (hQ.code 60 _ rfl)
                (hQ.label _ 67 rfl) hz (fun hk0 => support _ (.inl hk0) hslot) fun hk0 => ?_
            refine compare_step (hQ.code 61 _ rfl) (reads_index (786889 + 117 * x) h7.mem
              (by omega) h7.stateLe (addr_index (b := 786889) (i := 117 * x) h7.rdi hcx7 rfl) rfl)
              (reads_const (v := 1#64) rfl) fun f hz _ => jnz_step _ (hQ.code 62 _ rfl)
                (hQ.label _ 69 rfl) hz (fun hk1 => ?_) fun hk1 => ?_
            · refine nosup _ _ _ _ hg57 h7 hS6 fun hp => ?_
              have h3 := hp.2.2.2
              rw [hx] at h3
              exact h3.elim hk0 fun h4 => hk1 h4.1
            refine test_const_step (hQ.code 63 _ rfl) h147 fun f hz => jnz_step _
              (hQ.code 64 _ rfl) (hQ.label _ 67 rfl) hz
              (fun hnz => support _ (.inr ⟨hk1, .inl hnz⟩) hslot) fun hz0 => ?_
            refine compare_step (hQ.code 65 _ rfl) (reads_index (786890 + 117 * x) h7.mem
              (by omega) h7.stateLe (addr_index (b := 786890) (i := 117 * x) h7.rdi hcx7 rfl) rfl)
              (reads_reg h137) fun f _ hcf => jae_step _ (hQ.code 66 _ rfl) (hQ.label _ 69 rfl)
                hcf (fun hge => ?_) fun hrecv => support _ (.inr ⟨hk1, .inr hrecv⟩) hslot
            refine nosup _ _ _ _ hg57 h7 hS6 fun hp => ?_
            have h3 := hp.2.2.2
            rw [hx] at h3
            exact h3.elim hk0 fun h4 => h4.2.elim (fun hb => hb hz0) hge
          refine test_const_step (hQ.code 43 _ rfl) h145 fun f hz => jnz_step _ (hQ.code 44 _ rfl)
            (hQ.label _ 47 rfl) hz (fun hnz => head _ (.inl hnz)) fun hz0 =>
            cmp_step (hQ.code 45 _ rfl) hax5 h135 fun f _ hcf => jae_step _ (hQ.code 46 _ rfl)
              (hQ.label _ 69 rfl) hcf (fun hge => ?_) fun hlt2 => head _ (.inr hlt2)
          exact nosup _ _ _ _ (Keeps.refl _ _) h5 (SameAbove.refl _ _) fun hp =>
            hp.1.elim (fun hb => hb hz0) hge
        refine test_const_step (hQ.code 37 _ rfl) ((hg04 .r14 (by decide)).trans h14) fun f hz =>
          jnz_step _ (hQ.code 38 _ rfl) (hQ.label _ 41 rfl) hz (fun hnz => hin _ (.inl hnz))
            fun hz0 => cmp_step (hQ.code 39 _ rfl) hax4 ((hg04 .r12 (by decide)).trans h12)
              fun f _ hcf => jae_step _ (hQ.code 40 _ rfl) (hQ.label _ 74 rfl) hcf
                (fun hge => ?_) fun hlt1 => hin _ (.inr hlt1)
        exact skip _ _ hg04 (poolVote_skip hv ht fun hc' =>
          hc'.2.elim (fun hb => hb hz0) hge)
      -- The first vote of the pool with the `val` and the `head`.
      have first : ∀ fuel j g3 f3, j + fuel = i → firstFrom B v hd fuel j = F →
          Keeps [.rcx] g2 g3 → g3.get64 .rcx = BitVec.ofNat 64 (3 * j) →
          Runs ⟨stateOf s g3 f3 m', (exe).addrOf (b + 27)⟩ := by
        intro fuel
        induction fuel with
        | zero =>
          intro j g3 f3 hj hFj hg3 hcx3
          have ej : j = i := by omega
          have eF : j = F := hFj
          have h3 := h2.keeps hg3 (by decide)
          refine label_step (hQ.code 27 _ rfl) (compare_step (hQ.code 28 _ rfl)
            (reads_index (788681 + 3 * j) h3.mem (by omega) h3.stateLe
              (addr_index (b := 788681) (i := 3 * j) h3.rdi hcx3 rfl) (by rw [ej]; exact hv))
            (reads_reg ((hg3 .r10 (by decide)).trans h102)) fun f hz _ =>
            jnz_step _ (hQ.code 29 _ rfl) (hQ.label _ 32 rfl) hz (fun hne => absurd rfl hne)
              fun _ => compare_step (hQ.code 30 _ rfl)
                (reads_index (788682 + 3 * j) h3.mem (by omega) h3.stateLe
                  (addr_index (b := 788682) (i := 3 * j) h3.rdi hcx3 rfl)
                  (by rw [ej]; exact hh))
                (reads_reg ((hg3 .r11 (by decide)).trans h112)) fun f hz _ =>
                jz_step _ (hQ.code 31 _ rfl) (hQ.label _ 35 rfl) hz
                  (fun _ => stamp _ _ hg3 (by rw [← eF]; exact hcx3))
                  fun hne => absurd rfl hne)
        | succ fuel ihf =>
          intro j g3 f3 hj hFj hg3 hcx3
          have h3 := h2.keeps hg3 (by decide)
          have other : ∀ f4, ¬ (qwordAt B (788681 + 3 * j) = v ∧ qwordAt B (788682 + 3 * j) = hd) →
              Runs ⟨stateOf s g3 f4 m', (exe).addrOf (b + 32)⟩ := by
            intro f4 hno
            refine label_step (hQ.code 32 _ rfl) (add_const_step (hQ.code 33 _ rfl)
              (w := BitVec.ofNat 64 (3 * (j + 1)))
              (by rw [hcx3]; exact (BitVec.ofNat_add (3 * j) 3).symm) fun f =>
              jump_step _ (hQ.code 34 _ rfl) (hQ.label _ 27 rfl) ?_)
            exact ihf (j + 1) _ _ (by omega) (by rw [← hFj, firstFrom_miss hno])
              (hg3.set (by decide) _) (get64_set64_self _ _ _)
          refine label_step (hQ.code 27 _ rfl) (compare_step (hQ.code 28 _ rfl)
            (reads_index (788681 + 3 * j) h3.mem (by omega) h3.stateLe
              (addr_index (b := 788681) (i := 3 * j) h3.rdi hcx3 rfl) rfl)
            (reads_reg ((hg3 .r10 (by decide)).trans h102)) fun f hz _ =>
            jnz_step _ (hQ.code 29 _ rfl) (hQ.label _ 32 rfl) hz
              (fun hne => other _ fun hm => hne hm.1) fun he1 =>
              compare_step (hQ.code 30 _ rfl)
                (reads_index (788682 + 3 * j) h3.mem (by omega) h3.stateLe
                  (addr_index (b := 788682) (i := 3 * j) h3.rdi hcx3 rfl) rfl)
                (reads_reg ((hg3 .r11 (by decide)).trans h112)) fun f hz _ =>
                jz_step _ (hQ.code 31 _ rfl) (hQ.label _ 35 rfl) hz
                  (fun he2 => stamp _ _ hg3
                    (by rw [← hFj, firstFrom_hit ⟨he1, he2⟩]; exact hcx3))
                  fun hne => other _ fun hm => hne hm.2)
      exact first i 0 _ _ (Nat.zero_add i) hF (Keeps.refl _ _) hcx2
  -- The start: no vote yet, and the registers go on the stack.
  have h0 := h.keeps (l := [.rax]) (g' := g.set64 .rax 0#64) (by keeps_set) (by decide)
  refine label_step (hQ.code 0 _ rfl) (clear_step (hQ.code 1 _ rfl) fun f =>
    store_step 21 (hQ.code 2 _ rfl) h0.table (by omega) h0.tableLe (addr_of h0.rsi rfl)
      (get64_set64_self _ _ _) fun m1 hm1 => ?_)
  have h1 := h0.setTable hm1 (length_setQword _ (by omega))
  have hl1 : (setQword T 21 0#64).length = T.length := length_setQword _ (by omega)
  have hs1 : ∀ j, j < 21 ∨ 1110 ≤ j → qwordAt (setQword T 21 0#64) j = qwordAt T j :=
    fun j hj => qwordAt_setQword_ne _ (by omega) (by omega)
  have hV1 : ViewTable B (setQword T 21 0#64) [] :=
    ⟨by rw [hl1]; exact hTl, by decide, qwordAt_setQword_self _ (by omega),
      fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i),
      fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  have hU1 : Unsealed (setQword T 21 0#64) [] := fun i hi => absurd hi (Nat.not_lt_zero i)
  generalize setQword T 21 0#64 = T1 at h1 hl1 hs1 hV1 hU1
  refine test_step (hQ.code 3 _ rfl) ((get64_set64_ne _ _ (by decide)).trans hdx) fun f hz =>
    jz_step _ (hQ.code 4 _ rfl) (hQ.label _ 83 rfl) hz (fun hσ => ?_) fun hσ => ?_
  · refine label_step (hQ.code 83 _ rfl) (return_sub (hQ.code 84 _ rfl) h1 hk hra fun h'' => ?_)
    have hval : poolViewValue n B σ c₁ c₂ ch = [] := by
      unfold poolViewValue; rw [ite_eq_left hσ]
    rw [← hval] at hV1 hU1
    exact done _ _ _ _ _ (by unfold lockRegs; keeps_set) h'' (SameAbove.refl _ _) hV1 hU1 hl1 hs1
  refine push_step (hQ.code 5 _ rfl) h1.stack (k := k + 6) (by omega) h1.stackLength h1.rsp
    (v := g.get64 .rbx) (get64_set64_ne _ _ (by decide)) fun m2 hm2 => ?_
  have h2 := (h1.setStack hm2 (length_setQword _ (by omega))).move (k + 6)
  refine push_step (hQ.code 6 _ rfl) h2.stack (k := k + 5) (by qword_bound) h2.stackLength h2.rsp
    (v := g.get64 .r12) ((get64_set64_ne _ _ (by decide)).trans (get64_set64_ne _ _ (by decide)))
    fun m3 hm3 => ?_
  have h3 := (h2.setStack hm3 (length_setQword _ (by qword_bound))).move (k + 5)
  refine push_step (hQ.code 7 _ rfl) h3.stack (k := k + 4) (by qword_bound) h3.stackLength h3.rsp
    (v := g.get64 .r13) (by repeat rw [get64_set64_ne _ _ (by decide)])
    fun m4 hm4 => ?_
  have h4 := (h3.setStack hm4 (length_setQword _ (by qword_bound))).move (k + 4)
  refine push_step (hQ.code 8 _ rfl) h4.stack (k := k + 3) (by qword_bound) h4.stackLength h4.rsp
    (v := g.get64 .r14) (by repeat rw [get64_set64_ne _ _ (by decide)])
    fun m5 hm5 => ?_
  have h5 := (h4.setStack hm5 (length_setQword _ (by qword_bound))).move (k + 3)
  refine push_step (hQ.code 9 _ rfl) h5.stack (k := k + 2) (by qword_bound) h5.stackLength h5.rsp
    (v := g.get64 .r15) (by repeat rw [get64_set64_ne _ _ (by decide)])
    fun m6 hm6 => ?_
  have h6 := (h5.setStack hm6 (length_setQword _ (by qword_bound))).move (k + 2)
  have hS1 : SameAbove (k + 7) S (setQword (setQword (setQword (setQword (setQword S (k + 6)
      (g.get64 .rbx)) (k + 5) (g.get64 .r12)) (k + 4) (g.get64 .r13)) (k + 3) (g.get64 .r14))
      (k + 2) (g.get64 .r15)) :=
    ((((SameAbove.set _ (by omega) (by omega)).trans
      (SameAbove.set _ (by qword_bound) (by omega))).trans
      (SameAbove.set _ (by qword_bound) (by omega))).trans
      (SameAbove.set _ (by qword_bound) (by omega))).trans
      (SameAbove.set _ (by qword_bound) (by omega))
  have saved : qwordAt (setQword (setQword (setQword (setQword (setQword S (k + 6)
      (g.get64 .rbx)) (k + 5) (g.get64 .r12)) (k + 4) (g.get64 .r13)) (k + 3) (g.get64 .r14))
      (k + 2) (g.get64 .r15)) (k + 6) = g.get64 .rbx ∧
      qwordAt (setQword (setQword (setQword (setQword (setQword S (k + 6)
      (g.get64 .rbx)) (k + 5) (g.get64 .r12)) (k + 4) (g.get64 .r13)) (k + 3) (g.get64 .r14))
      (k + 2) (g.get64 .r15)) (k + 5) = g.get64 .r12 ∧
      qwordAt (setQword (setQword (setQword (setQword (setQword S (k + 6)
      (g.get64 .rbx)) (k + 5) (g.get64 .r12)) (k + 4) (g.get64 .r13)) (k + 3) (g.get64 .r14))
      (k + 2) (g.get64 .r15)) (k + 4) = g.get64 .r13 ∧
      qwordAt (setQword (setQword (setQword (setQword (setQword S (k + 6)
      (g.get64 .rbx)) (k + 5) (g.get64 .r12)) (k + 4) (g.get64 .r13)) (k + 3) (g.get64 .r14))
      (k + 2) (g.get64 .r15)) (k + 3) = g.get64 .r14 ∧
      qwordAt (setQword (setQword (setQword (setQword (setQword S (k + 6)
      (g.get64 .rbx)) (k + 5) (g.get64 .r12)) (k + 4) (g.get64 .r13)) (k + 3) (g.get64 .r14))
      (k + 2) (g.get64 .r15)) (k + 2) = g.get64 .r15 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      repeat first
        | rw [qwordAt_setQword_self _ (by qword_bound)]
        | rw [qwordAt_setQword_ne _ (by qword_bound) (by omega)]
  generalize setQword (setQword (setQword (setQword (setQword S (k + 6)
      (g.get64 .rbx)) (k + 5) (g.get64 .r12)) (k + 4) (g.get64 .r13)) (k + 3) (g.get64 .r14))
      (k + 2) (g.get64 .r15) = S1 at h6 hS1 saved
  obtain ⟨sv1, sv2, sv3, sv4, sv5⟩ := saved
  have hgA : Keeps [.rax, .rsp] g ((((((g.set64 .rax 0#64).set64 .rsp
      (w + BitVec.ofNat 64 (8 * (k + 6)))).set64 .rsp (w + BitVec.ofNat 64 (8 * (k + 5)))).set64
      .rsp (w + BitVec.ofNat 64 (8 * (k + 4)))).set64 .rsp
      (w + BitVec.ofNat 64 (8 * (k + 3)))).set64 .rsp (w + BitVec.ofNat 64 (8 * (k + 2)))) := by
    keeps_set
  generalize (((((g.set64 .rax 0#64).set64 .rsp
      (w + BitVec.ofNat 64 (8 * (k + 6)))).set64 .rsp (w + BitVec.ofNat 64 (8 * (k + 5)))).set64
      .rsp (w + BitVec.ofNat 64 (8 * (k + 4)))).set64 .rsp
      (w + BitVec.ofNat 64 (8 * (k + 3)))).set64 .rsp (w + BitVec.ofNat 64 (8 * (k + 2))) = gA
    at h6 hgA ⊢
  refine mov_step (hQ.code 10 _ rfl) (reads_reg ((hgA .rdx (by decide)).trans hdx))
    (mov_step (hQ.code 11 _ rfl) (reads_reg ((get64_set64_ne _ _ (by decide)).trans
      ((hgA .rcx (by decide)).trans hcx))) (mov_step (hQ.code 12 _ rfl)
      (reads_reg ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
        ((hgA .r8 (by decide)).trans h8)))) (mov_step (hQ.code 13 _ rfl)
      (reads_reg ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
        ((get64_set64_ne _ _ (by decide)).trans ((hgA .r9 (by decide)).trans h9)))))
      (clear_step (hQ.code 14 _ rfl) fun f => ?_))))
  refine loop S1 hS1 sv1 sv2 sv3 sv4 sv5 _ 0 _ _ _ _ _ (Nat.zero_add _)
    ((((((hgA.mono (by decide)).set (by decide) _).set (by decide) _).set (by decide) _).set
      (by decide) _).set (by decide) _)
    (h6.keeps (l := [.rbx, .r12, .r13, .r14, .r15]) (by keeps_set) (by decide))
    (SameAbove.refl _ _) ?_ ?_ ?_ ?_ (get64_set64_self _ _ _) hV1 hU1 hl1 hs1 hσ <;>
    repeat (first | rw [get64_set64_self] | rw [get64_set64_ne _ _ (by decide)])

/-- A call of `.LpoolView`. -/
theorem call_poolView (n : Nat) (hn : n < 2 ^ 64) {i : Nat}
    (hd : P[i]? = some (callTo ".LpoolView")) (hQ : HasAt P (poolView n) b)
    (hI : HasAt P blockIndex bi) (hA : HasAt P viewAdd ba)
    (h : Setup p q w R g m B T S (k + 8)) (hT : IsTable B T) (hTl : 8880 ≤ T.length)
    (hc : blockCount B ≤ 16) (hpool : (qwordAt B 788680).toNat ≤ 16)
    {σ c₁ c₂ ch : BitVec 64} (hdx : g.get64 .rdx = σ) (hcx : g.get64 .rcx = c₁)
    (h8 : g.get64 .r8 = c₂) (h9 : g.get64 .r9 = ch) (hk : 8 * (k + 8) ≤ S.length)
    (done : ∀ g' f' m' T' S', Keeps lockRegs g g' →
      Setup p q w R g' m' B T' S' (k + 8) → SameAbove (k + 8) S S' →
      ViewTable B T' (poolViewValue n B σ c₁ c₂ ch) →
      Unsealed T' (poolViewValue n B σ c₁ c₂ ch) → T'.length = T.length →
      (∀ j, j < 21 ∨ 1110 ≤ j → qwordAt T' j = qwordAt T j) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  call_sub _ hd (hQ.label _ 0 rfl) h hk fun m' S' h' hS' hra =>
    poolView_exec n hn hQ hI hA h' hT hTl hc hpool ((get64_set64_ne _ _ (by decide)).trans hdx)
      ((get64_set64_ne _ _ (by decide)).trans hcx) ((get64_set64_ne _ _ (by decide)).trans h8)
      ((get64_set64_ne _ _ (by decide)).trans h9) (by rw [hS'.1]; exact hk) hra
      fun g2 f2 m2 T2 S2 hg2 h2 hS2 hV2 hU2 hl hs =>
      done _ _ _ _ _ ((((Keeps.refl (.rsp :: lockRegs) g).set (by decide) _).trans hg2).restore
        (h2.rsp.trans h.rsp.symm)) h2 (hS'.trans (hS2.mono (Nat.le_succ _))) hV2 hU2 hl hs

end

end GoldilocksAsm
