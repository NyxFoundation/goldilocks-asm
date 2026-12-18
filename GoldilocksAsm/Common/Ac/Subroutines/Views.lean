module

public import GoldilocksAsm.Common.Ac.Subroutines.Blocks
public import GoldilocksAsm.Common.Ac.Subroutines.ViewTable

/-! # The subroutines that count the votes of a view table

The execution of `.LviewTally`, `.LviewSupporters` and `.LviewOpponents`
(`Common/Ac/Program.lean`) in kraken's semantics, in any program that has them: each runs from its
first directive to the return address on the stack, writes no memory but the stack, and returns the
numbers `Common/Ac/Subroutines/ViewTable.lean` names. Nothing in this file defines how an
instruction executes. -/

public section

namespace GoldilocksAsm

open Kraken (WellFormedLayout)
open Std.ExtHashMap

/-- The next vote of a view table: a pointer to the vote `i` goes to the vote `i + 1`. -/
theorem next_vote {x q : BitVec 64} {i : Nat} (h : x = q + BitVec.ofNat 64 (8 * (22 + 4 * i))) :
    x + (32 : Int64).toBitVec = q + BitVec.ofNat 64 (8 * (22 + 4 * (i + 1))) := by
  rw [h, show (32 : Int64).toBitVec = BitVec.ofNat 64 (8 * 4) from rfl, add_qwords,
    show 22 + 4 * (i + 1) = 22 + 4 * i + 4 by omega]

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {b bt : Nat}
  {s : MachineData} {f : StatusFlags} {p q w : BitVec 64} {R : Mem 64 → Prop} {g : Reg64s}
  {m : Mem 64} {B T S : List UInt8} {k : Nat} {ra : Int64} {V : List ViewVote}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

/-- **`.LviewTally`**: the number of validators with a vote, and of those with two. -/
theorem viewTally_exec (hQ : HasAt P viewTally b) (h : Setup p q w R g m B T S k)
    (hV : ViewTable B T V) (hS : Sealed T V) (hk : 8 * (k + 1) ≤ S.length)
    (hra : qwordAt S k = ra.toBitVec)
    (done : ∀ g' f', Keeps [.rax, .rcx, .rdx, .r8, .r9, .rsp] g g' →
      Setup p q w R g' m B T S (k + 1) →
      g'.get64 .rax = BitVec.ofNat 64 (countTo (FirstAt V) V.length) →
      g'.get64 .rdx = BitVec.ofNat 64 (countTo (fun i => FirstAt V i ∧ MultiAt V i) V.length) →
      Runs ⟨stateOf s g' f' m, ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have hTl := hV.length
  have hfit := hV.fits
  have loop : ∀ d i g' f', i + d = V.length → Keeps [.rax, .rcx, .rdx, .r8, .r9, .rsp] g g' →
      Setup p q w R g' m B T S k →
      g'.get64 .rax = BitVec.ofNat 64 (countTo (FirstAt V) i) →
      g'.get64 .rdx = BitVec.ofNat 64 (countTo (fun i => FirstAt V i ∧ MultiAt V i) i) →
      g'.get64 .rcx = BitVec.ofNat 64 i →
      g'.get64 .r8 = q + BitVec.ofNat 64 (8 * (22 + 4 * i)) →
      Runs ⟨stateOf s g' f' m, (exe).addrOf (b + 5)⟩ := by
    intro d
    induction d with
    | zero =>
      intro i g' f' hi hg h' hax hdx hcx h8
      refine label_step (hQ.code 5 _ rfl) (compare_step (hQ.code 6 _ rfl) (reads_reg hcx)
        (reads_mem 21 h'.table (by omega) h'.tableLe (addr_of h'.rsi rfl) hV.count) fun f _ hcf =>
        jae_step _ (hQ.code 7 _ rfl) (hQ.label _ 19 rfl) hcf (fun _ => ?_) fun hlt => ?_)
      · refine label_step (hQ.code 19 _ rfl) (return_sub (hQ.code 20 _ rfl) h' hk hra fun h'' => ?_)
        have e : i = V.length := by omega
        subst e
        exact done _ _ (hg.set (by decide) _) h'' ((get64_set64_ne _ _ (by decide)).trans hax)
          ((get64_set64_ne _ _ (by decide)).trans hdx)
      · rw [toNat_small (by omega), toNat_small (by omega)] at hlt; omega
    | succ d ih =>
      intro i g' f' hi hg h' hax hdx hcx h8
      have hiV : i < V.length := by omega
      refine label_step (hQ.code 5 _ rfl) (compare_step (hQ.code 6 _ rfl) (reads_reg hcx)
        (reads_mem 21 h'.table (by omega) h'.tableLe (addr_of h'.rsi rfl) hV.count) fun f _ hcf =>
        jae_step _ (hQ.code 7 _ rfl) (hQ.label _ 19 rfl) hcf (fun hge => ?_) fun _ => ?_)
      · rw [toNat_small (by omega), toNat_small (by omega)] at hge; omega
      obtain ⟨a, c, hfl, ha, hc⟩ := hS i hiV
      have next : ∀ g2 f2, Keeps [.rax, .rcx, .rdx, .r8, .r9, .rsp] g g2 →
          Setup p q w R g2 m B T S k →
          g2.get64 .rax = BitVec.ofNat 64 (countTo (FirstAt V) (i + 1)) →
          g2.get64 .rdx = BitVec.ofNat 64 (countTo (fun i => FirstAt V i ∧ MultiAt V i) (i + 1)) →
          g2.get64 .rcx = BitVec.ofNat 64 i →
          g2.get64 .r8 = q + BitVec.ofNat 64 (8 * (22 + 4 * i)) →
          Runs ⟨stateOf s g2 f2 m, (exe).addrOf (b + 15)⟩ := by
        intro g2 f2 hg2 h2 hax2 hdx2 hcx2 h82
        refine label_step (hQ.code 15 _ rfl) (inc_step (hQ.code 16 _ rfl)
          (v := BitVec.ofNat 64 (i + 1)) (by rw [hcx2]; exact ofNat_succ i) fun f =>
          add_const_step (hQ.code 17 _ rfl)
            (next_vote ((get64_set64_ne _ _ (by decide)).trans h82)) fun f =>
          jump_step _ (hQ.code 18 _ rfl) (hQ.label _ 5 rfl) ?_)
        exact ih (i + 1) _ _ (by omega) ((hg2.set (by decide) _).set (by decide) _)
          (h2.keeps (l := [.rcx, .r8]) (by keeps_set) (by decide))
          ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hax2))
          ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hdx2))
          ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
          (get64_set64_self _ _ _)
      refine mov_step (hQ.code 8 _ rfl) (v := flagsOf (voteAt V i).2.2 a c)
        (reads_mem (22 + 4 * i + 3) h'.table (by omega) h'.tableLe (addr_add h8 rfl)
          (by rw [show 22 + 4 * i + 3 = 25 + 4 * i by omega, hfl])) ?_
      have hg1 : Keeps [.rax, .rcx, .rdx, .r8, .r9, .rsp] g
          (g'.set64 .r9 (flagsOf (voteAt V i).2.2 a c)) := hg.set (by decide) _
      have h1 := h'.keeps (l := [.r9]) (g' := g'.set64 .r9 (flagsOf (voteAt V i).2.2 a c))
        (by keeps_set) (by decide)
      have h91 := get64_set64_self g' .r9 (flagsOf (voteAt V i).2.2 a c)
      have hax1 := (get64_set64_ne g' (r := .r9) (a := .rax)
        (flagsOf (voteAt V i).2.2 a c) (by decide)).trans hax
      have hdx1 := (get64_set64_ne g' (r := .r9) (a := .rdx)
        (flagsOf (voteAt V i).2.2 a c) (by decide)).trans hdx
      have hcx1 := (get64_set64_ne g' (r := .r9) (a := .rcx)
        (flagsOf (voteAt V i).2.2 a c) (by decide)).trans hcx
      have h81 := (get64_set64_ne g' (r := .r9) (a := .r8)
        (flagsOf (voteAt V i).2.2 a c) (by decide)).trans h8
      generalize g'.set64 .r9 (flagsOf (voteAt V i).2.2 a c) = g1 at hg1 h1 h91 hax1 hdx1 hcx1 h81 ⊢
      refine test_const_step (hQ.code 9 _ rfl) h91 fun f hz => jz_step _ (hQ.code 10 _ rfl)
        (hQ.label _ 15 rfl) hz (fun h0 => ?_) fun h0 => ?_
      · have hnf : ¬ FirstAt V i := fun hf => by
          have := (flagsOf_first _ _ _).1 h0
          rw [hc.2 hf] at this
          exact absurd this (by decide)
        exact next _ _ hg1 h1 (by rw [countTo_neg hnf]; exact hax1)
          (by rw [countTo_neg (φ := fun i => FirstAt V i ∧ MultiAt V i) fun hh => hnf hh.1]
              exact hdx1) hcx1 h81
      · have hf : FirstAt V i := hc.1 (by
          cases hcc : c with
          | true => rfl
          | false => exact absurd ((flagsOf_first _ _ _).2 hcc) h0)
        refine inc_step (hQ.code 11 _ rfl) (v := BitVec.ofNat 64 (countTo (FirstAt V) (i + 1)))
          (by rw [hax1, countTo_pos hf]; exact ofNat_succ _) fun f => ?_
        refine test_const_step (hQ.code 12 _ rfl) ((get64_set64_ne _ _ (by decide)).trans h91)
          fun f hz => jz_step _ (hQ.code 13 _ rfl) (hQ.label _ 15 rfl) hz (fun h0 => ?_)
            fun h0 => ?_
        · have hnm : ¬ MultiAt V i := fun hm => by
            have := (flagsOf_multi _ _ _).1 h0
            rw [ha.2 hm] at this
            exact absurd this (by decide)
          exact next _ _ (hg1.set (by decide) _)
            (h1.keeps (l := [.rax]) (by keeps_set) (by decide)) (get64_set64_self _ _ _)
            (by rw [countTo_neg (φ := fun i => FirstAt V i ∧ MultiAt V i) fun hh => hnm hh.2]
                exact (get64_set64_ne _ _ (by decide)).trans hdx1)
            ((get64_set64_ne _ _ (by decide)).trans hcx1)
            ((get64_set64_ne _ _ (by decide)).trans h81)
        · have hm : MultiAt V i := ha.1 (by
            cases haa : a with
            | true => rfl
            | false => exact absurd ((flagsOf_multi _ _ _).2 haa) h0)
          refine inc_step (hQ.code 14 _ rfl)
            (v := BitVec.ofNat 64 (countTo (fun i => FirstAt V i ∧ MultiAt V i) (i + 1)))
            (by rw [get64_set64_ne _ _ (by decide), hdx1, countTo_pos (φ := fun i =>
                  FirstAt V i ∧ MultiAt V i) ⟨hf, hm⟩]
                exact ofNat_succ _) fun f => ?_
          exact next _ _ ((hg1.set (by decide) _).set (by decide) _)
            (h1.keeps (l := [.rax, .rdx]) (by keeps_set) (by decide))
            ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
            (get64_set64_self _ _ _)
            ((get64_set64_ne _ _ (by decide)).trans
              ((get64_set64_ne _ _ (by decide)).trans hcx1))
            ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h81))
  refine label_step (hQ.code 0 _ rfl) (clear_step (hQ.code 1 _ rfl) fun f =>
    clear_step (hQ.code 2 _ rfl) fun f => clear_step (hQ.code 3 _ rfl) fun f =>
    lea_step (hQ.code 4 _ rfl) (addr_of (j := 22) ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h.rsi)))
      rfl) ?_)
  exact loop V.length 0 _ _ (Nat.zero_add _) (by keeps_set)
    (h.keeps (l := [.rax, .rdx, .rcx, .r8]) (by keeps_set) (by decide)) rfl rfl rfl rfl

/-- A call of `.LviewTally`. -/
theorem call_viewTally {i : Nat} (hd : P[i]? = some (callTo ".LviewTally"))
    (hQ : HasAt P viewTally b) (h : Setup p q w R g m B T S (k + 1))
    (hV : ViewTable B T V) (hS : Sealed T V) (hk : 8 * (k + 1) ≤ S.length)
    (done : ∀ g' f' m' S', Keeps [.rax, .rcx, .rdx, .r8, .r9] g g' →
      Setup p q w R g' m' B T S' (k + 1) → SameAbove (k + 1) S S' →
      g'.get64 .rax = BitVec.ofNat 64 (countTo (FirstAt V) V.length) →
      g'.get64 .rdx = BitVec.ofNat 64 (countTo (fun i => FirstAt V i ∧ MultiAt V i) V.length) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  call_sub _ hd (hQ.label _ 0 rfl) h hk fun m' S' h' hS' hra =>
    viewTally_exec hQ h' hV hS (by rw [hS'.1]; exact hk) hra fun g2 f2 hg2 h2 hax hdx =>
      done _ _ _ _ ((((Keeps.refl (.rsp :: [.rax, .rcx, .rdx, .r8, .r9]) g).set (by decide) _).trans
        (hg2.mono (by decide))).restore (h2.rsp.trans h.rsp.symm)) h2 hS' hax hdx

/-- **`.LviewSupporters`**: the number of the votes that count as supporters of the block at the
index in `rdx`. -/
theorem viewSupporters_exec (hQ : HasAt P viewSupporters b) (h : Setup p q w R g m B T S k)
    (hT : IsTable B T) (hV : ViewTable B T V) (hS : Sealed T V) (hc : blockCount B ≤ 16)
    {d : Nat} (hd : d < 64) (hr : g.get64 .rdx = BitVec.ofNat 64 d)
    (hk : 8 * (k + 1) ≤ S.length) (hra : qwordAt S k = ra.toBitVec)
    (done : ∀ g' f', Keeps [.rax, .rcx, .r8, .r9, .r10, .rsp] g g' →
      Setup p q w R g' m B T S (k + 1) →
      g'.get64 .rax = BitVec.ofNat 64 (countTo (SupportsAt B V d) V.length) →
      Runs ⟨stateOf s g' f' m, ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have hTl := hV.length
  have hfit := hV.fits
  have loop : ∀ e i g' f', i + e = V.length → Keeps [.rax, .rcx, .r8, .r9, .r10, .rsp] g g' →
      Setup p q w R g' m B T S k →
      g'.get64 .rax = BitVec.ofNat 64 (countTo (SupportsAt B V d) i) →
      g'.get64 .rcx = BitVec.ofNat 64 i →
      g'.get64 .r8 = q + BitVec.ofNat 64 (8 * (22 + 4 * i)) →
      g'.get64 .r10 = 1#64 <<< d →
      Runs ⟨stateOf s g' f' m, (exe).addrOf (b + 6)⟩ := by
    intro e
    induction e with
    | zero =>
      intro i g' f' hi hg h' hax hcx h8 h10
      refine label_step (hQ.code 6 _ rfl) (compare_step (hQ.code 7 _ rfl) (reads_reg hcx)
        (reads_mem 21 h'.table (by omega) h'.tableLe (addr_of h'.rsi rfl) hV.count) fun f _ hcf =>
        jae_step _ (hQ.code 8 _ rfl) (hQ.label _ 21 rfl) hcf (fun _ => ?_) fun hlt => ?_)
      · refine label_step (hQ.code 21 _ rfl) (return_sub (hQ.code 22 _ rfl) h' hk hra fun h'' => ?_)
        have e : i = V.length := by omega
        subst e
        exact done _ _ (hg.set (by decide) _) h'' ((get64_set64_ne _ _ (by decide)).trans hax)
      · rw [toNat_small (by omega), toNat_small (by omega)] at hlt; omega
    | succ e ih =>
      intro i g' f' hi hg h' hax hcx h8 h10
      have hiV : i < V.length := by omega
      refine label_step (hQ.code 6 _ rfl) (compare_step (hQ.code 7 _ rfl) (reads_reg hcx)
        (reads_mem 21 h'.table (by omega) h'.tableLe (addr_of h'.rsi rfl) hV.count) fun f _ hcf =>
        jae_step _ (hQ.code 8 _ rfl) (hQ.label _ 21 rfl) hcf (fun hge => ?_) fun _ => ?_)
      · rw [toNat_small (by omega), toNat_small (by omega)] at hge; omega
      obtain ⟨a, c, hfl, ha, -⟩ := hS i hiV
      have next : ∀ g2 f2, Keeps [.rax, .r9] g' g2 →
          g2.get64 .rax = BitVec.ofNat 64 (countTo (SupportsAt B V d) (i + 1)) →
          Runs ⟨stateOf s g2 f2 m, (exe).addrOf (b + 17)⟩ := by
        intro g2 f2 hg2 hax2
        refine label_step (hQ.code 17 _ rfl) (inc_step (hQ.code 18 _ rfl)
          (v := BitVec.ofNat 64 (i + 1)) (by rw [hg2 .rcx (by decide), hcx]; exact ofNat_succ i)
          fun f => add_const_step (hQ.code 19 _ rfl) (next_vote
            ((get64_set64_ne _ _ (by decide)).trans ((hg2 .r8 (by decide)).trans h8))) fun f =>
          jump_step _ (hQ.code 20 _ rfl) (hQ.label _ 6 rfl) ?_)
        exact ih (i + 1) _ _ (by omega)
          (((hg.trans (hg2.mono (by decide))).set (by decide) _).set (by decide) _)
          ((h'.keeps hg2 (by decide)).keeps (l := [.rcx, .r8]) (by keeps_set) (by decide))
          ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hax2))
          ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
          (get64_set64_self _ _ _)
          ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
            ((hg2 .r10 (by decide)).trans h10)))
      have skip : ∀ g2 f2, Keeps [.rax, .r9] g' g2 → g2.get64 .rax = g'.get64 .rax →
          ¬ SupportsAt B V d i → Runs ⟨stateOf s g2 f2 m, (exe).addrOf (b + 17)⟩ :=
        fun g2 f2 hg2 hax2 hn => next _ _ hg2 (by rw [countTo_neg hn, hax2, hax])
      refine mov_step (hQ.code 9 _ rfl) (v := flagsOf (voteAt V i).2.2 a c)
        (reads_mem (22 + 4 * i + 3) h'.table (by omega) h'.tableLe (addr_add h8 rfl)
          (by rw [show 22 + 4 * i + 3 = 25 + 4 * i by omega, hfl])) ?_
      refine and_step (hQ.code 10 _ rfl) (reads_const (v := 3#64) rfl) (get64_set64_self _ _ _)
        fun f => cmp_const_step (hQ.code 11 _ rfl) (get64_set64_self _ _ _) (c := 1#64) rfl
        fun f hz _ => jnz_step _ (hQ.code 12 _ rfl) (hQ.label _ 17 rfl) hz (fun hne => ?_)
          fun he => ?_
      · refine skip _ _ (by keeps_set) ((get64_set64_ne _ _ (by decide)).trans
          (get64_set64_ne _ _ (by decide))) fun hs => hne ((flagsOf_single _ _ _).2
            ⟨hs.1, Bool.eq_false_iff.2 fun ht => hs.2.1 (ha.1 ht)⟩)
      have hsup := (flagsOf_single _ _ _).1 he
      have hnm : ¬ MultiAt V i := fun hm => by
        have := ha.2 hm
        rw [hsup.2] at this
        exact absurd this (by decide)
      have hle := indexOf_le hc (voteAt V i).2.1
      generalize hx : indexOf B (voteAt V i).2.1 = x at hle
      have hblock := hV.block i hiV
      rw [hx] at hblock
      refine mov_step (hQ.code 13 _ rfl) (v := BitVec.ofNat 64 x)
        (reads_mem (22 + 4 * i + 2) h'.table (by omega) h'.tableLe
          (addr_add ((get64_set64_ne _ _ (by decide)).trans
            ((get64_set64_ne _ _ (by decide)).trans h8)) rfl)
          (by rw [show 22 + 4 * i + 2 = 24 + 4 * i by omega, hblock])) ?_
      refine test_bits_step (hQ.code 14 _ rfl) (reads_reg (v := 1#64 <<< d)
        ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
          ((get64_set64_ne _ _ (by decide)).trans h10))))
        (reads_index (0 + x) h'.table (by omega) h'.tableLe
          (addr_index (b := 0) (i := x) ((get64_set64_ne _ _ (by decide)).trans
            ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
              h'.rsi))) (get64_set64_self _ _ _) rfl) rfl) fun f hz =>
        jz_step _ (hQ.code 15 _ rfl) (hQ.label _ 17 rfl) hz (fun h0 => ?_) fun h0 => ?_
      · rw [Nat.zero_add] at h0
        refine skip _ _ (by keeps_set) ((get64_set64_ne _ _ (by decide)).trans
          ((get64_set64_ne _ _ (by decide)).trans (get64_set64_ne _ _ (by decide)))) fun hs => ?_
        have h3 := hs.2.2
        rw [hx] at h3
        exact ((hT.entry x hle).test' hd).1 h0 h3
      · rw [Nat.zero_add] at h0
        have h3 := Classical.not_not.1 (mt ((hT.entry x hle).test' hd).2 h0)
        refine inc_step (hQ.code 16 _ rfl)
          (v := BitVec.ofNat 64 (countTo (SupportsAt B V d) (i + 1))) ?_ fun f =>
          next _ _ (by keeps_set) (get64_set64_self _ _ _)
        rw [get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide),
          get64_set64_ne _ _ (by decide), hax,
          countTo_pos (φ := SupportsAt B V d) ⟨hsup.1, hnm, by rw [hx]; exact h3⟩]
        exact ofNat_succ _
  refine label_step (hQ.code 0 _ rfl) (clear_step (hQ.code 1 _ rfl) fun f =>
    clear_step (hQ.code 2 _ rfl) fun f => lea_step (hQ.code 3 _ rfl)
      (addr_of (j := 22) ((get64_set64_ne _ _ (by decide)).trans
        ((get64_set64_ne _ _ (by decide)).trans h.rsi)) rfl)
      (const_step (hQ.code 4 _ rfl) (c := 1#64) rfl (shlx_step (hQ.code 5 _ rfl) (x := 1#64)
        (k := d) (get64_set64_self _ _ _) ?_ hd ?_)))
  · rw [get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide),
      get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide), hr]
    exact toNat_small (by omega)
  exact loop V.length 0 _ _ (Nat.zero_add _) (by keeps_set)
    (h.keeps (l := [.rax, .rcx, .r8, .r10]) (by keeps_set) (by decide))
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
        (get64_set64_self _ _ _)))))
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))))
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      (get64_set64_self _ _ _)))
    (get64_set64_self _ _ _)

/-- A call of `.LviewSupporters`. -/
theorem call_viewSupporters {i : Nat} (hd' : P[i]? = some (callTo ".LviewSupporters"))
    (hQ : HasAt P viewSupporters b) (h : Setup p q w R g m B T S (k + 1))
    (hT : IsTable B T) (hV : ViewTable B T V) (hS : Sealed T V) (hc : blockCount B ≤ 16)
    {d : Nat} (hd : d < 64) (hr : g.get64 .rdx = BitVec.ofNat 64 d) (hk : 8 * (k + 1) ≤ S.length)
    (done : ∀ g' f' m' S', Keeps [.rax, .rcx, .r8, .r9, .r10] g g' →
      Setup p q w R g' m' B T S' (k + 1) → SameAbove (k + 1) S S' →
      g'.get64 .rax = BitVec.ofNat 64 (countTo (SupportsAt B V d) V.length) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  call_sub _ hd' (hQ.label _ 0 rfl) h hk fun m' S' h' hS' hra =>
    viewSupporters_exec hQ h' hT hV hS hc hd ((get64_set64_ne _ _ (by decide)).trans hr)
      (by rw [hS'.1]; exact hk) hra fun g2 f2 hg2 h2 hax =>
      done _ _ _ _ ((((Keeps.refl (.rsp :: [.rax, .rcx, .r8, .r9, .r10]) g).set (by decide) _).trans
        (hg2.mono (by decide))).restore (h2.rsp.trans h.rsp.symm)) h2 hS' hax

set_option maxHeartbeats 1000000 in
/-- **`.LviewOpponents`**: the number of the validators with two votes, and of the votes that count
as opponents of the block at the index in `rdx`. -/
theorem viewOpponents_exec (hQ : HasAt P viewOpponents b) (hY : HasAt P viewTally bt)
    (h : Setup p q w R g m B T S (k + 1)) (hT : IsTable B T) (hV : ViewTable B T V)
    (hS : Sealed T V) (hc : blockCount B ≤ 16) {d : Nat} (hd : d ≤ 16)
    (hr : g.get64 .rdx = BitVec.ofNat 64 d) (hk : 8 * (k + 2) ≤ S.length)
    (hra : qwordAt S (k + 1) = ra.toBitVec)
    (done : ∀ g' f' m' S', Keeps (.rsp :: lockRegs) g g' → Setup p q w R g' m' B T S' (k + 2) →
      SameAbove (k + 1) S S' →
      g'.get64 .rax = BitVec.ofNat 64 (countTo (fun i => FirstAt V i ∧ MultiAt V i) V.length +
        countTo (OpposesAt B V d) V.length) →
      Runs ⟨stateOf s g' f' m', ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have hTl := hV.length
  have hfit := hV.fits
  generalize hn : countTo (fun i => FirstAt V i ∧ MultiAt V i) V.length = n at done
  refine label_step (hQ.code 0 _ rfl) (mov_step (hQ.code 1 _ rfl) (reads_reg hr) ?_)
  refine call_viewTally (hQ.code 2 _ rfl) hY (h.keeps (l := [.r10]) (by keeps_set) (by decide))
    hV hS (by omega) fun g0 f0 m0 S0 hg0 h0 hS0 _ hdx0 => ?_
  rw [hn] at hdx0
  have hS0l := hS0.1
  have hra0 : qwordAt S0 (k + 1) = ra.toBitVec := (hS0.2 _ (Nat.le_refl _)).trans hra
  have h100 : g0.get64 .r10 = BitVec.ofNat 64 d :=
    (hg0 .r10 (by decide)).trans (get64_set64_self _ _ _)
  have hgg : Keeps (.rsp :: lockRegs) g g0 :=
    ((Keeps.refl _ g).set (by decide) _).trans (hg0.mono (by decide))
  clear hg0
  have loop : ∀ e i g' f', i + e = V.length → Keeps (.rsp :: lockRegs) g g' →
      Setup p q w R g' m0 B T S0 (k + 1) →
      g'.get64 .rax = BitVec.ofNat 64 (n + countTo (OpposesAt B V d) i) →
      g'.get64 .rcx = BitVec.ofNat 64 i →
      g'.get64 .r8 = q + BitVec.ofNat 64 (8 * (22 + 4 * i)) →
      g'.get64 .r10 = BitVec.ofNat 64 d → g'.get64 .r11 = 1#64 <<< d →
      Runs ⟨stateOf s g' f' m0, (exe).addrOf (b + 8)⟩ := by
    intro e
    induction e with
    | zero =>
      intro i g' f' hi hg h' hax hcx h8 h10 h11
      refine label_step (hQ.code 8 _ rfl) (compare_step (hQ.code 9 _ rfl) (reads_reg hcx)
        (reads_mem 21 h'.table (by omega) h'.tableLe (addr_of h'.rsi rfl) hV.count) fun f _ hcf =>
        jae_step _ (hQ.code 10 _ rfl) (hQ.label _ 27 rfl) hcf (fun _ => ?_) fun hlt => ?_)
      · refine label_step (hQ.code 27 _ rfl) (return_sub (hQ.code 28 _ rfl) h' (by omega) hra0
          fun h'' => ?_)
        have e : i = V.length := by omega
        subst e
        exact done _ _ _ _ (hg.set (by decide) _) h'' hS0
          ((get64_set64_ne _ _ (by decide)).trans hax)
      · rw [toNat_small (by omega), toNat_small (by omega)] at hlt; omega
    | succ e ih =>
      intro i g' f' hi hg h' hax hcx h8 h10 h11
      have hiV : i < V.length := by omega
      refine label_step (hQ.code 8 _ rfl) (compare_step (hQ.code 9 _ rfl) (reads_reg hcx)
        (reads_mem 21 h'.table (by omega) h'.tableLe (addr_of h'.rsi rfl) hV.count) fun f _ hcf =>
        jae_step _ (hQ.code 10 _ rfl) (hQ.label _ 27 rfl) hcf (fun hge => ?_) fun _ => ?_)
      · rw [toNat_small (by omega), toNat_small (by omega)] at hge; omega
      obtain ⟨a, c, hfl, ha, -⟩ := hS i hiV
      have next : ∀ g2 f2, Keeps [.rax, .rdx, .r9] g' g2 →
          g2.get64 .rax = BitVec.ofNat 64 (n + countTo (OpposesAt B V d) (i + 1)) →
          Runs ⟨stateOf s g2 f2 m0, (exe).addrOf (b + 23)⟩ := by
        intro g2 f2 hg2 hax2
        refine label_step (hQ.code 23 _ rfl) (inc_step (hQ.code 24 _ rfl)
          (v := BitVec.ofNat 64 (i + 1)) (by rw [hg2 .rcx (by decide), hcx]; exact ofNat_succ i)
          fun f => add_const_step (hQ.code 25 _ rfl) (next_vote
            ((get64_set64_ne _ _ (by decide)).trans ((hg2 .r8 (by decide)).trans h8))) fun f =>
          jump_step _ (hQ.code 26 _ rfl) (hQ.label _ 8 rfl) ?_)
        exact ih (i + 1) _ _ (by omega)
          (((hg.trans (hg2.mono (by decide))).set (by decide) _).set (by decide) _)
          ((h'.keeps hg2 (by decide)).keeps (l := [.rcx, .r8]) (by keeps_set) (by decide))
          ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hax2))
          ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
          (get64_set64_self _ _ _)
          ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
            ((hg2 .r10 (by decide)).trans h10)))
          ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
            ((hg2 .r11 (by decide)).trans h11)))
      have skip : ∀ g2 f2, Keeps [.rax, .rdx, .r9] g' g2 → g2.get64 .rax = g'.get64 .rax →
          ¬ OpposesAt B V d i → Runs ⟨stateOf s g2 f2 m0, (exe).addrOf (b + 23)⟩ :=
        fun g2 f2 hg2 hax2 hno => next _ _ hg2 (by rw [countTo_neg hno, hax2, hax])
      refine mov_step (hQ.code 11 _ rfl) (v := flagsOf (voteAt V i).2.2 a c)
        (reads_mem (22 + 4 * i + 3) h'.table (by omega) h'.tableLe (addr_add h8 rfl)
          (by rw [show 22 + 4 * i + 3 = 25 + 4 * i by omega, hfl])) ?_
      refine and_step (hQ.code 12 _ rfl) (reads_const (v := 3#64) rfl) (get64_set64_self _ _ _)
        fun f => cmp_const_step (hQ.code 13 _ rfl) (get64_set64_self _ _ _) (c := 1#64) rfl
        fun f hz _ => jnz_step _ (hQ.code 14 _ rfl) (hQ.label _ 23 rfl) hz (fun hne => ?_)
          fun he => ?_
      · refine skip _ _ (by keeps_set) ((get64_set64_ne _ _ (by decide)).trans
          (get64_set64_ne _ _ (by decide))) fun hs => hne ((flagsOf_single _ _ _).2
            ⟨hs.1, Bool.eq_false_iff.2 fun ht => hs.2.1 (ha.1 ht)⟩)
      have hsup := (flagsOf_single _ _ _).1 he
      have hnm : ¬ MultiAt V i := fun hm => by
        have := ha.2 hm
        rw [hsup.2] at this
        exact absurd this (by decide)
      have hle := indexOf_le hc (voteAt V i).2.1
      generalize hx : indexOf B (voteAt V i).2.1 = x at hle
      have hblock := hV.block i hiV
      rw [hx] at hblock
      refine mov_step (hQ.code 15 _ rfl) (v := BitVec.ofNat 64 x)
        (reads_mem (22 + 4 * i + 2) h'.table (by omega) h'.tableLe
          (addr_add ((get64_set64_ne _ _ (by decide)).trans
            ((get64_set64_ne _ _ (by decide)).trans h8)) rfl)
          (by rw [show 22 + 4 * i + 2 = 24 + 4 * i by omega, hblock])) ?_
      refine const_step (hQ.code 16 _ rfl) (c := 1#64) rfl (shlx_step (hQ.code 17 _ rfl)
        (x := 1#64) (k := x) (get64_set64_self _ _ _)
        ((congrArg BitVec.toNat ((get64_set64_ne _ _ (by decide)).trans
          (get64_set64_self _ _ _))).trans (toNat_small (by omega))) (by omega) ?_)
      refine test_bits_step (hQ.code 18 _ rfl) (reads_reg (v := 1#64 <<< x)
        (get64_set64_self _ _ _))
        (reads_index (0 + d) h'.table (by omega) h'.tableLe
          (addr_index (b := 0) (i := d) ((get64_set64_ne _ _ (by decide)).trans
            ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
              ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
                h'.rsi)))))
            ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
              ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
                ((get64_set64_ne _ _ (by decide)).trans h10))))) rfl) rfl) fun f hz =>
        jnz_step _ (hQ.code 19 _ rfl) (hQ.label _ 23 rfl) hz (fun h1 => ?_) fun h1 => ?_
      · rw [Nat.zero_add] at h1
        have h3 := Classical.not_not.1 (mt ((hT.entry d hd).test' (i := x) (by omega)).2 h1)
        refine skip _ _ (by keeps_set) ?_ fun hs => ?_
        · rw [get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide),
            get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide),
            get64_set64_ne _ _ (by decide)]
        · have h4 := hs.2.2.1
          rw [hx] at h4
          exact h4 h3
      rw [Nat.zero_add] at h1
      have hno1 := ((hT.entry d hd).test' (i := x) (by omega)).1 h1
      refine test_bits_step (hQ.code 20 _ rfl) (reads_reg (v := 1#64 <<< d)
        ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
          ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
            ((get64_set64_ne _ _ (by decide)).trans h11))))))
        (reads_index (0 + x) h'.table (by omega) h'.tableLe
          (addr_index (b := 0) (i := x) ((get64_set64_ne _ _ (by decide)).trans
            ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
              ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
                h'.rsi)))))
            ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
              (get64_set64_self _ _ _))) rfl) rfl) fun f hz =>
        jnz_step _ (hQ.code 21 _ rfl) (hQ.label _ 23 rfl) hz (fun h2 => ?_) fun h2 => ?_
      · rw [Nat.zero_add] at h2
        have h3 := Classical.not_not.1 (mt ((hT.entry x hle).test' (i := d) (by omega)).2 h2)
        refine skip _ _ (by keeps_set) ?_ fun hs => ?_
        · rw [get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide),
            get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide),
            get64_set64_ne _ _ (by decide)]
        · have h4 := hs.2.2.2
          rw [hx] at h4
          exact h4 h3
      rw [Nat.zero_add] at h2
      have hno2 := ((hT.entry x hle).test' (i := d) (by omega)).1 h2
      refine inc_step (hQ.code 22 _ rfl)
        (v := BitVec.ofNat 64 (n + countTo (OpposesAt B V d) (i + 1))) ?_ fun f =>
        next _ _ (by keeps_set) (get64_set64_self _ _ _)
      rw [get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide),
        get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide),
        get64_set64_ne _ _ (by decide), hax,
        countTo_pos (φ := OpposesAt B V d) ⟨hsup.1, hnm, by rw [hx]; exact hno1,
          by rw [hx]; exact hno2⟩, ← Nat.add_assoc]
      exact ofNat_succ _
  refine mov_step (hQ.code 3 _ rfl) (reads_reg hdx0) (const_step (hQ.code 4 _ rfl) (c := 1#64) rfl
    (shlx_step (hQ.code 5 _ rfl) (x := 1#64) (k := d) (get64_set64_self _ _ _)
      ((congrArg BitVec.toNat ((get64_set64_ne _ _ (by decide)).trans
        ((get64_set64_ne _ _ (by decide)).trans h100))).trans (toNat_small (by omega))) (by omega)
      (clear_step (hQ.code 6 _ rfl) fun f => lea_step (hQ.code 7 _ rfl)
        (addr_of (j := 22) ((get64_set64_ne _ _ (by decide)).trans
          ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
            ((get64_set64_ne _ _ (by decide)).trans h0.rsi)))) rfl) ?_)))
  exact loop V.length 0 _ _ (Nat.zero_add _)
    (((((hgg.set (by decide) _).set (by decide) _).set (by decide) _).set (by decide) _).set
      (by decide) _)
    (h0.keeps (l := [.rax, .r11, .rcx, .r8]) (by keeps_set) (by decide))
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
        (get64_set64_self _ _ _)))))
    ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
    (get64_set64_self _ _ _)
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
        ((get64_set64_ne _ _ (by decide)).trans h100)))))
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      (get64_set64_self _ _ _)))

/-- A call of `.LviewOpponents`. -/
theorem call_viewOpponents {i : Nat} (hd' : P[i]? = some (callTo ".LviewOpponents"))
    (hQ : HasAt P viewOpponents b) (hY : HasAt P viewTally bt)
    (h : Setup p q w R g m B T S (k + 2)) (hT : IsTable B T) (hV : ViewTable B T V)
    (hS : Sealed T V) (hc : blockCount B ≤ 16) {d : Nat} (hd : d ≤ 16)
    (hr : g.get64 .rdx = BitVec.ofNat 64 d) (hk : 8 * (k + 2) ≤ S.length)
    (done : ∀ g' f' m' S', Keeps lockRegs g g' → Setup p q w R g' m' B T S' (k + 2) →
      SameAbove (k + 2) S S' →
      g'.get64 .rax = BitVec.ofNat 64 (countTo (fun i => FirstAt V i ∧ MultiAt V i) V.length +
        countTo (OpposesAt B V d) V.length) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  call_sub _ hd' (hQ.label _ 0 rfl) h hk fun m' S' h' hS' hra =>
    viewOpponents_exec hQ hY h' hT hV hS hc hd ((get64_set64_ne _ _ (by decide)).trans hr)
      (by rw [hS'.1]; exact hk) hra fun g2 f2 m2 S2 hg2 h2 hS2 hax =>
      done _ _ _ _ ((((Keeps.refl (.rsp :: lockRegs) g).set (by decide) _).trans hg2).restore
        (h2.rsp.trans h.rsp.symm)) h2 (hS'.trans (hS2.mono (Nat.le_succ _))) hax

end

end GoldilocksAsm
