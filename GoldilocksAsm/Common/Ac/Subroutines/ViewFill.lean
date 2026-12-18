module

public import GoldilocksAsm.Common.Ac.Subroutines.Views

/-! # The subroutines that write a view table

The execution of `.LviewAdd` and `.LviewSeal` (`Common/Ac/Program.lean`) in kraken's semantics, in
any program that has them: `.LviewAdd` puts one vote in the view table (`addVote`), and
`.LviewSeal` sets the flags of the validators once the table has all its votes (`Sealed`). Neither
writes a quadword of the tables outside the view table. Nothing in this file defines how an
instruction executes. -/

public section

namespace GoldilocksAsm

open Kraken (WellFormedLayout)
open Std.ExtHashMap

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {b bi : Nat}
  {s : MachineData} {f : StatusFlags} {p q w : BitVec 64} {R : Mem 64 → Prop} {g : Reg64s}
  {m : Mem 64} {B T S : List UInt8} {k : Nat} {ra : Int64} {V : List ViewVote}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

set_option maxHeartbeats 1000000 in
/-- **`.LviewSeal`**: each vote gets the flags of its validator. -/
theorem viewSeal_exec (hQ : HasAt P viewSeal b) (h : Setup p q w R g m B T S k)
    (hV : ViewTable B T V) (hU : Unsealed T V) (hk : 8 * (k + 1) ≤ S.length)
    (hra : qwordAt S k = ra.toBitVec)
    (done : ∀ g' f' m' T', Keeps [.rax, .rcx, .rdx, .r8, .r9, .r10, .rsp] g g' →
      Setup p q w R g' m' B T' S (k + 1) → ViewTable B T' V → Sealed T' V →
      T'.length = T.length → (∀ j, j < 21 ∨ 1110 ≤ j → qwordAt T' j = qwordAt T j) →
      Runs ⟨stateOf s g' f' m', ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have hTl := hV.length
  have hfit := hV.fits
  have loop : ∀ e i g' f' m' T', i + e = V.length →
      Keeps [.rax, .rcx, .rdx, .r8, .r9, .r10, .rsp] g g' → Setup p q w R g' m' B T' S k →
      ViewTable B T' V → SealedTo T' V i → T'.length = T.length →
      (∀ j, j < 21 ∨ 1110 ≤ j → qwordAt T' j = qwordAt T j) →
      g'.get64 .rax = BitVec.ofNat 64 i →
      g'.get64 .rcx = q + BitVec.ofNat 64 (8 * (22 + 4 * i)) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 3)⟩ := by
    intro e
    induction e with
    | zero =>
      intro i g' f' m' T' hi hg h' hV' hS' hl' hsame hax hcx
      refine label_step (hQ.code 3 _ rfl) (compare_step (hQ.code 4 _ rfl) (reads_reg hax)
        (reads_mem 21 h'.table (by omega) h'.tableLe (addr_of h'.rsi rfl) hV'.count) fun f _ hcf =>
        jae_step _ (hQ.code 5 _ rfl) (hQ.label _ 31 rfl) hcf (fun _ => ?_) fun hlt => ?_)
      · refine label_step (hQ.code 31 _ rfl) (return_sub (hQ.code 32 _ rfl) h' hk hra fun h'' => ?_)
        have e : i = V.length := by omega
        subst e
        exact done _ _ _ _ (hg.set (by decide) _) h'' hV' hS'.sealed hl' hsame
      · rw [toNat_small (by omega), toNat_small (by omega)] at hlt; omega
    | succ e ih =>
      intro i g' f' m' T' hi hg h' hV' hS' hl' hsame hax hcx
      have hiV : i < V.length := by omega
      refine label_step (hQ.code 3 _ rfl) (compare_step (hQ.code 4 _ rfl) (reads_reg hax)
        (reads_mem 21 h'.table (by omega) h'.tableLe (addr_of h'.rsi rfl) hV'.count) fun f _ hcf =>
        jae_step _ (hQ.code 5 _ rfl) (hQ.label _ 31 rfl) hcf (fun hge => ?_) fun _ => ?_)
      · rw [toNat_small (by omega), toNat_small (by omega)] at hge; omega
      generalize hv : (voteAt V i).1 = v
      have hval := hV'.val i hiV
      rw [hv] at hval
      have inner : ∀ e2 j g2 f2, j + e2 = V.length → Keeps [.rdx, .r8, .r9, .r10] g' g2 →
          g2.get64 .r8 = v → g2.get64 .r9 = sealTo V v i j → g2.get64 .rdx = BitVec.ofNat 64 j →
          g2.get64 .r10 = q + BitVec.ofNat 64 (8 * (22 + 4 * j)) →
          Runs ⟨stateOf s g2 f2 m', (exe).addrOf (b + 10)⟩ := by
        intro e2
        induction e2 with
        | zero =>
          intro j g2 f2 hj hg2 h8 h9 hdx h10
          have h2 := h'.keeps hg2 (by decide)
          refine label_step (hQ.code 10 _ rfl) (compare_step (hQ.code 11 _ rfl) (reads_reg hdx)
            (reads_mem 21 h2.table (by omega) h2.tableLe (addr_of h2.rsi rfl) hV'.count)
            fun f _ hcf => jae_step _ (hQ.code 12 _ rfl) (hQ.label _ 26 rfl) hcf (fun _ => ?_)
              fun hlt => ?_)
          · have ej : j = V.length := by omega
            subst ej
            refine label_step (hQ.code 26 _ rfl) (or_mem_step (22 + 4 * i + 3) (hQ.code 27 _ rfl)
              h2.table (by omega) h2.tableLe
              (addr_add ((hg2 .rcx (by decide)).trans hcx) rfl) h9 fun f m3 hm3 => ?_)
            have h3 := h2.setTable hm3 (length_setQword _ (by omega))
            refine inc_step (hQ.code 28 _ rfl) (v := BitVec.ofNat 64 (i + 1))
              (by rw [(hg2 .rax (by decide)).trans hax]; exact ofNat_succ i) fun f =>
              add_const_step (hQ.code 29 _ rfl) (next_vote ((get64_set64_ne _ _ (by decide)).trans
                ((hg2 .rcx (by decide)).trans hcx))) fun f =>
              jump_step _ (hQ.code 30 _ rfl) (hQ.label _ 3 rfl) ?_
            refine ih (i + 1) _ _ _ _ (by omega)
              (((hg.trans (hg2.mono (by decide))).set (by decide) _).set (by decide) _)
              (h3.keeps (l := [.rax, .rcx]) (by keeps_set) (by decide))
              (hV'.setFlags hiV _) ?_ ((length_setQword _ (by omega)).trans hl')
              (fun a ha => (qwordAt_setQword_ne _ (by omega) (by omega)).trans (hsame a ha))
              ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
              (get64_set64_self _ _ _)
            have hstep := hS'.step hiV (by omega)
            rw [hv] at hstep
            exact hstep
          · rw [toNat_small (by omega), toNat_small (by omega)] at hlt; omega
        | succ e2 ih2 =>
          intro j g2 f2 hj hg2 h8 h9 hdx h10
          have hjV : j < V.length := by omega
          have h2 := h'.keeps hg2 (by decide)
          refine label_step (hQ.code 10 _ rfl) (compare_step (hQ.code 11 _ rfl) (reads_reg hdx)
            (reads_mem 21 h2.table (by omega) h2.tableLe (addr_of h2.rsi rfl) hV'.count)
            fun f _ hcf => jae_step _ (hQ.code 12 _ rfl) (hQ.label _ 26 rfl) hcf (fun hge => ?_)
              fun _ => ?_)
          · rw [toNat_small (by omega), toNat_small (by omega)] at hge; omega
          have next : ∀ g3 f3, Keeps [.r9] g2 g3 → g3.get64 .r9 = sealTo V v i (j + 1) →
              Runs ⟨stateOf s g3 f3 m', (exe).addrOf (b + 22)⟩ := by
            intro g3 f3 hg3 h93
            refine label_step (hQ.code 22 _ rfl) (inc_step (hQ.code 23 _ rfl)
              (v := BitVec.ofNat 64 (j + 1))
              (by rw [hg3 .rdx (by decide), hdx]; exact ofNat_succ j) fun f =>
              add_const_step (hQ.code 24 _ rfl) (next_vote ((get64_set64_ne _ _ (by decide)).trans
                ((hg3 .r10 (by decide)).trans h10))) fun f =>
              jump_step _ (hQ.code 25 _ rfl) (hQ.label _ 10 rfl) ?_)
            exact ih2 (j + 1) _ _ (by omega)
              (((hg2.trans (hg3.mono (by decide))).set (by decide) _).set (by decide) _)
              ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
                ((hg3 .r8 (by decide)).trans h8)))
              ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h93))
              ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
              (get64_set64_self _ _ _)
          refine compare_step (hQ.code 13 _ rfl) (reads_mem (22 + 4 * j) h2.table (by omega)
            h2.tableLe ((BitVec.add_zero _).trans h10) (hV'.val j hjV)) (reads_reg h8)
            fun f hz _ => jnz_step _ (hQ.code 14 _ rfl) (hQ.label _ 22 rfl) hz (fun hne => ?_)
              fun heq => ?_
          · exact next _ _ (Keeps.refl _ _) (by rw [sealTo_other hne]; exact h9)
          refine compare_step (hQ.code 15 _ rfl) (reads_reg hdx)
            (reads_reg ((hg2 .rax (by decide)).trans hax)) fun f hz hcf =>
            jz_step _ (hQ.code 16 _ rfl) (hQ.label _ 22 rfl) hz (fun he => ?_) fun hne => ?_
          · have eji : j = i := by
              have := congrArg BitVec.toNat he
              rwa [toNat_small (by omega), toNat_small (by omega)] at this
            exact next _ _ (Keeps.refl _ _) (by rw [sealTo_same eji]; exact h9)
          have hji : j ≠ i := fun e => hne (by rw [e])
          rw [toNat_small (by omega), toNat_small (by omega)] at hcf
          refine jae_step _ (hQ.code 17 _ rfl) (hQ.label _ 20 rfl) hcf (fun hge => ?_)
            fun hlt => ?_
          · refine label_step (hQ.code 20 _ rfl) (or_const_step (hQ.code 21 _ rfl)
              (w := sealTo V v i (j + 1)) ?_ fun f => next _ _ (by keeps_set)
                (get64_set64_self _ _ _))
            rw [h9, sealTo_after heq (by omega)]; rfl
          · refine const_step (hQ.code 18 _ rfl) (c := 2#64) rfl (jump_step _ (hQ.code 19 _ rfl)
              (hQ.label _ 22 rfl) (next _ _ (by keeps_set) ?_))
            rw [get64_set64_self, sealTo_before heq hlt]
      refine mov_step (hQ.code 6 _ rfl) (reads_mem (22 + 4 * i) h'.table (by omega) h'.tableLe
        ((BitVec.add_zero _).trans hcx) hval) (const_step (hQ.code 7 _ rfl) (c := 4#64) rfl
        (clear_step (hQ.code 8 _ rfl) fun f => lea_step (hQ.code 9 _ rfl)
          (addr_of (j := 22) ((get64_set64_ne _ _ (by decide)).trans
            ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
              h'.rsi))) rfl) ?_))
      exact inner V.length 0 _ _ (Nat.zero_add _) (by keeps_set)
        ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
          ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))))
        ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
          (get64_set64_self _ _ _)))
        ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
        (get64_set64_self _ _ _)
  refine label_step (hQ.code 0 _ rfl) (clear_step (hQ.code 1 _ rfl) fun f =>
    lea_step (hQ.code 2 _ rfl) (addr_of (j := 22) ((get64_set64_ne _ _ (by decide)).trans h.rsi)
      rfl) ?_)
  exact loop V.length 0 _ _ _ _ (Nat.zero_add _) (by keeps_set)
    (h.keeps (l := [.rax, .rcx]) (by keeps_set) (by decide)) hV hU.sealedTo rfl (fun _ _ => rfl)
    ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (get64_set64_self _ _ _)

/-- A call of `.LviewSeal`. -/
theorem call_viewSeal {i : Nat} (hd : P[i]? = some (callTo ".LviewSeal"))
    (hQ : HasAt P viewSeal b) (h : Setup p q w R g m B T S (k + 1))
    (hV : ViewTable B T V) (hU : Unsealed T V) (hk : 8 * (k + 1) ≤ S.length)
    (done : ∀ g' f' m' T' S', Keeps [.rax, .rcx, .rdx, .r8, .r9, .r10] g g' →
      Setup p q w R g' m' B T' S' (k + 1) → SameAbove (k + 1) S S' → ViewTable B T' V →
      Sealed T' V → T'.length = T.length →
      (∀ j, j < 21 ∨ 1110 ≤ j → qwordAt T' j = qwordAt T j) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  call_sub _ hd (hQ.label _ 0 rfl) h hk fun m' S' h' hS' hra =>
    viewSeal_exec hQ h' hV hU (by rw [hS'.1]; exact hk) hra fun g2 f2 m2 T2 hg2 h2 hV2 hS2 hl hs =>
      done _ _ _ _ _ ((((Keeps.refl (.rsp :: [.rax, .rcx, .rdx, .r8, .r9, .r10]) g).set
        (by decide) _).trans (hg2.mono (by decide))).restore (h2.rsp.trans h.rsp.symm)) h2 hS'
        hV2 hS2 hl hs

set_option maxHeartbeats 1000000 in
/-- **`.LviewAdd`**: the view table gets the vote `x`. -/
theorem viewAdd_exec (hQ : HasAt P viewAdd b) (hI : HasAt P blockIndex bi)
    (h : Setup p q w R g m B T S (k + 1)) (hV : ViewTable B T V) (hU : Unsealed T V)
    (hc : blockCount B ≤ 16) (x : ViewVote) (hdx : g.get64 .rdx = x.1)
    (hcx : g.get64 .rcx = x.2.1) (h8 : g.get64 .r8 = flagsOf x.2.2 false false)
    (hroom : (addVote V x).length ≤ 272) (hk : 8 * (k + 2) ≤ S.length)
    (hra : qwordAt S (k + 1) = ra.toBitVec)
    (done : ∀ g' f' m' T' S', Keeps (.rsp :: lockRegs) g g' →
      Setup p q w R g' m' B T' S' (k + 2) → SameAbove (k + 1) S S' →
      ViewTable B T' (addVote V x) → Unsealed T' (addVote V x) → T'.length = T.length →
      (∀ j, j < 21 ∨ 1110 ≤ j → qwordAt T' j = qwordAt T j) →
      Runs ⟨stateOf s g' f' m', ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have hTl := hV.length
  have hfit := hV.fits
  have loop : ∀ e i g' f', i + e = V.length → Keeps (.rsp :: lockRegs) g g' →
      Setup p q w R g' m B T S (k + 1) → g'.get64 .rax = BitVec.ofNat 64 i →
      g'.get64 .rcx = q + BitVec.ofNat 64 (8 * (22 + 4 * i)) → g'.get64 .r11 = x.1 →
      g'.get64 .r9 = x.2.1 → g'.get64 .r10 = flagsOf x.2.2 false false →
      (∀ j, j < i → ¬ ((voteAt V j).1 = x.1 ∧ (voteAt V j).2.1 = x.2.1)) →
      Runs ⟨stateOf s g' f' m, (exe).addrOf (b + 6)⟩ := by
    intro e
    induction e with
    | zero =>
      intro i g' f' hi hg h' hax hcx' h11 h9 h10 hno
      refine label_step (hQ.code 6 _ rfl) (compare_step (hQ.code 7 _ rfl) (reads_reg hax)
        (reads_mem 21 h'.table (by omega) h'.tableLe (addr_of h'.rsi rfl) hV.count) fun f _ hcf =>
        jae_step _ (hQ.code 8 _ rfl) (hQ.label _ 19 rfl) hcf (fun _ => ?_) fun hlt => ?_)
      · have e : i = V.length := by omega
        subst e
        have hnew : addVote V x = V ++ [x] := addVote_new hno
        have hroom' : V.length < 272 := by
          rw [hnew, List.length_append] at hroom
          exact hroom
        obtain ⟨hV', hU'⟩ := hV.append hU x hroom'
        rw [← hnew] at hV' hU'
        have hb : 8 * (22 + 4 * V.length + 3) + 8 ≤ T.length := by omega
        refine label_step (hQ.code 19 _ rfl) (store_step (22 + 4 * V.length) (hQ.code 20 _ rfl)
          h'.table (by omega) h'.tableLe ((BitVec.add_zero _).trans hcx') h11 fun m1 hm1 => ?_)
        have h1 := h'.setTable hm1 (length_setQword _ (by omega))
        refine store_step (22 + 4 * V.length + 1) (hQ.code 21 _ rfl) h1.table (by qword_bound)
          h1.tableLe (addr_add hcx' rfl) h9 fun m2 hm2 => ?_
        have h2 := h1.setTable hm2 (length_setQword _ (by qword_bound))
        refine store_step (22 + 4 * V.length + 3) (hQ.code 22 _ rfl) h2.table (by qword_bound)
          h2.tableLe (addr_add hcx' rfl) h10 fun m3 hm3 => ?_
        have h3 := h2.setTable hm3 (length_setQword _ (by qword_bound))
        refine inc_step (hQ.code 23 _ rfl) (v := BitVec.ofNat 64 (V.length + 1))
          (by rw [hax]; exact ofNat_succ _) fun f => ?_
        have h3 := h3.keeps (l := [.rax]) (g' := g'.set64 .rax (BitVec.ofNat 64 (V.length + 1)))
          (by keeps_set) (by decide)
        refine store_step 21 (hQ.code 24 _ rfl) h3.table (by qword_bound) h3.tableLe
          (addr_of h3.rsi rfl) (get64_set64_self _ _ _) fun m4 hm4 => ?_
        have h4 := h3.setTable hm4 (length_setQword _ (by qword_bound))
        refine mov_step (hQ.code 25 _ rfl) (reads_reg ((get64_set64_ne _ _ (by decide)).trans
          hcx')) (mov_step (hQ.code 26 _ rfl) (reads_reg ((get64_set64_ne _ _ (by decide)).trans
            ((get64_set64_ne _ _ (by decide)).trans h9))) ?_)
        refine call_blockIndex (hQ.code 27 _ rfl) hI
          (h4.keeps (l := [.r11, .rdx]) (by keeps_set) (by decide)) (get64_set64_self _ _ _) hc
          (by omega) fun g5 f5 m5 S5 hg5 h5 hS5 hax5 => ?_
        have hS5l := hS5.1
        refine store_step (22 + 4 * V.length + 2) (hQ.code 28 _ rfl) h5.table (by qword_bound)
          h5.tableLe (addr_add ((hg5 .r11 (by decide)).trans
            ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))) rfl) hax5
          fun m6 hm6 => ?_
        have h6 := h5.setTable hm6 (length_setQword _ (by qword_bound))
        refine return_sub (hQ.code 29 _ rfl) h6 (by omega)
          ((hS5.2 _ (Nat.le_refl _)).trans hra) fun h7 => ?_
        refine done _ _ _ (appendVote B T V.length x) _ ?_ h7 hS5 hV' hU'
          (length_appendVote x hb) fun j hj => qwordAt_appendVote_ne x hb (by omega)
        exact ((((hg.set (by decide) _).set (by decide) _).set (by decide) _).trans
          (hg5.mono (by decide))).set (by decide) _
      · rw [toNat_small (by omega), toNat_small (by omega)] at hlt; omega
    | succ e ih =>
      intro i g' f' hi hg h' hax hcx' h11 h9 h10 hno
      have hiV : i < V.length := by omega
      refine label_step (hQ.code 6 _ rfl) (compare_step (hQ.code 7 _ rfl) (reads_reg hax)
        (reads_mem 21 h'.table (by omega) h'.tableLe (addr_of h'.rsi rfl) hV.count) fun f _ hcf =>
        jae_step _ (hQ.code 8 _ rfl) (hQ.label _ 19 rfl) hcf (fun hge => ?_) fun _ => ?_)
      · rw [toNat_small (by omega), toNat_small (by omega)] at hge; omega
      have next : ∀ f2, ¬ ((voteAt V i).1 = x.1 ∧ (voteAt V i).2.1 = x.2.1) →
          Runs ⟨stateOf s g' f2 m, (exe).addrOf (b + 15)⟩ := by
        intro f2 hn
        refine label_step (hQ.code 15 _ rfl) (inc_step (hQ.code 16 _ rfl)
          (v := BitVec.ofNat 64 (i + 1)) (by rw [hax]; exact ofNat_succ i) fun f =>
          add_const_step (hQ.code 17 _ rfl) (next_vote ((get64_set64_ne _ _ (by decide)).trans
            hcx')) fun f => jump_step _ (hQ.code 18 _ rfl) (hQ.label _ 6 rfl) ?_)
        refine ih (i + 1) _ _ (by omega) ((hg.set (by decide) _).set (by decide) _)
          (h'.keeps (l := [.rax, .rcx]) (by keeps_set) (by decide))
          ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
          (get64_set64_self _ _ _)
          ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h11))
          ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h9))
          ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h10))
          fun j hj => ?_
        by_cases ej : j = i
        · rw [ej]; exact hn
        · exact hno j (by omega)
      refine compare_step (hQ.code 9 _ rfl) (reads_mem (22 + 4 * i) h'.table (by omega)
        h'.tableLe ((BitVec.add_zero _).trans hcx') (hV.val i hiV)) (reads_reg h11)
        fun f hz _ => jnz_step _ (hQ.code 10 _ rfl) (hQ.label _ 15 rfl) hz
          (fun hne => next _ fun hm => hne hm.1) fun he1 => ?_
      refine compare_step (hQ.code 11 _ rfl) (reads_mem (22 + 4 * i + 1) h'.table (by omega)
        h'.tableLe (addr_add hcx' rfl)
        (by rw [show 22 + 4 * i + 1 = 23 + 4 * i by omega]; exact hV.head i hiV)) (reads_reg h9)
        fun f hz _ => jnz_step _ (hQ.code 12 _ rfl) (hQ.label _ 15 rfl) hz
          (fun hne => next _ fun hm => hne hm.2) fun he2 => ?_
      refine or_mem_step (22 + 4 * i + 3) (hQ.code 13 _ rfl) h'.table (by omega) h'.tableLe
        (addr_add hcx' rfl) h10 fun f m1 hm1 => ?_
      have h1 := h'.setTable hm1 (length_setQword _ (by omega))
      refine return_sub (hQ.code 14 _ rfl) h1 (by omega) hra fun h2 => ?_
      obtain ⟨hV', hU'⟩ := hV.merge hU hiV x he1 he2
      rw [← addVote_found hiV hno he1 he2] at hV' hU'
      exact done _ _ _ _ _ (hg.set (by decide) _) h2 (SameAbove.refl _ _) hV' hU'
        (length_setQword _ (by omega))
        fun j hj => qwordAt_setQword_ne _ (by omega) (by omega)
  refine label_step (hQ.code 0 _ rfl) (mov_step (hQ.code 1 _ rfl) (reads_reg hdx)
    (mov_step (hQ.code 2 _ rfl) (reads_reg ((get64_set64_ne _ _ (by decide)).trans hcx))
      (mov_step (hQ.code 3 _ rfl) (reads_reg ((get64_set64_ne _ _ (by decide)).trans
        ((get64_set64_ne _ _ (by decide)).trans h8))) (clear_step (hQ.code 4 _ rfl) fun f =>
        lea_step (hQ.code 5 _ rfl) (addr_of (j := 22) ((get64_set64_ne _ _ (by decide)).trans
          ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
            ((get64_set64_ne _ _ (by decide)).trans h.rsi)))) rfl) ?_))))
  exact loop V.length 0 _ _ (Nat.zero_add _) (by unfold lockRegs; keeps_set)
    (h.keeps (l := [.r11, .r9, .r10, .rax, .rcx]) (by keeps_set) (by decide))
    ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
    (get64_set64_self _ _ _)
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
        (get64_set64_self _ _ _)))))
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))))
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      (get64_set64_self _ _ _)))
    fun j hj => absurd hj (Nat.not_lt_zero j)

/-- A call of `.LviewAdd`. -/
theorem call_viewAdd {i : Nat} (hd : P[i]? = some (callTo ".LviewAdd"))
    (hQ : HasAt P viewAdd b) (hI : HasAt P blockIndex bi)
    (h : Setup p q w R g m B T S (k + 2)) (hV : ViewTable B T V) (hU : Unsealed T V)
    (hc : blockCount B ≤ 16) (x : ViewVote) (hdx : g.get64 .rdx = x.1)
    (hcx : g.get64 .rcx = x.2.1) (h8 : g.get64 .r8 = flagsOf x.2.2 false false)
    (hroom : (addVote V x).length ≤ 272) (hk : 8 * (k + 2) ≤ S.length)
    (done : ∀ g' f' m' T' S', Keeps lockRegs g g' →
      Setup p q w R g' m' B T' S' (k + 2) → SameAbove (k + 2) S S' →
      ViewTable B T' (addVote V x) → Unsealed T' (addVote V x) → T'.length = T.length →
      (∀ j, j < 21 ∨ 1110 ≤ j → qwordAt T' j = qwordAt T j) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  call_sub _ hd (hQ.label _ 0 rfl) h hk fun m' S' h' hS' hra =>
    viewAdd_exec hQ hI h' hV hU hc x ((get64_set64_ne _ _ (by decide)).trans hdx)
      ((get64_set64_ne _ _ (by decide)).trans hcx) ((get64_set64_ne _ _ (by decide)).trans h8)
      hroom (by rw [hS'.1]; exact hk) hra fun g2 f2 m2 T2 S2 hg2 h2 hS2 hV2 hU2 hl hs =>
      done _ _ _ _ _ ((((Keeps.refl (.rsp :: lockRegs) g).set (by decide) _).trans hg2).restore
        (h2.rsp.trans h.rsp.symm)) h2 (hS'.trans (hS2.mono (Nat.le_succ _))) hV2 hU2 hl hs

end

end GoldilocksAsm
