module

public import GoldilocksAsm.MkBlock.Program
public import GoldilocksAsm.MkBlock.Correctness.Model
public import GoldilocksAsm.Common.Ac.Subroutines.Blocks

/-! # The execution of the test that a chain carried an attestation

`attCarried_exec` runs `.LattCarried` (`MkBlock/Program.lean`) in kraken's semantics, in any program
that has it: it returns 1 exactly when one of the blocks of the set it is given carried the
attestation (`CarriedIn`, `MkBlock/Correctness/Model.lean`). Nothing in this file defines how an
instruction executes. -/

public section

namespace GoldilocksAsm

open Kraken (WellFormedLayout)
open Std.ExtHashMap

/-- The registers `.LattCarried` writes. -/
@[expose] def carriedRegs : List Reg64 := [.rax, .rcx, .r8, .r9, .r11]

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {b : Nat}
  {s : MachineData} {f : StatusFlags} {p w : BitVec 64} {R : Mem 64 → Prop} {g : Reg64s}
  {m : Mem 64} {B S : List UInt8} {k : Nat} {ra : Int64}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

/-- The comparison of one carried attestation, at the quadword `c`, with the one at the quadword
`a`: the execution goes on at `.LattCarriedYes` or at `.LattCarriedNext`. -/
private theorem item_run (hQ : HasAt P attCarried b) (h : StateSetup p w R g m B S k) {a c : Nat}
    (ha : a + 6 ≤ 788864) (hc : c + 6 ≤ 788864)
    (hdx : g.get64 .rdx = p + BitVec.ofNat 64 (8 * a))
    (h9 : g.get64 .r9 = p + BitVec.ofNat 64 (8 * c))
    (yes : ∀ g' f', Keeps [.rax] g g' → SameAttestation (itemAt B c) (itemAt B a) →
      Runs ⟨stateOf s g' f' m, (exe).addrOf (b + 45)⟩)
    (no : ∀ g' f', Keeps [.rax] g g' → ¬ SameAttestation (itemAt B c) (itemAt B a) →
      Runs ⟨stateOf s g' f' m, (exe).addrOf (b + 37)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf (b + 15)⟩ := by
  have hB := h.stateLength
  -- An operand of the attestation looked for, and one of the carried attestation.
  have ra_ : ∀ {g' : Reg64s} {d : Int64} (j : Nat), j < 6 → Keeps [.rax] g g' →
      d.toBitVec = BitVec.ofNat 64 (8 * j) →
      Reads g' m (.regOrMem (.mem (at_ .rdx d))) (qwordAt B (a + j)) := fun j hj hg hd =>
    reads_mem (a + j) h.mem (by omega) h.stateLe
      (addr_add ((hg .rdx (by decide)).trans hdx) hd) rfl
  have rc_ : ∀ {g' : Reg64s} {d : Int64} (j : Nat), j < 6 → Keeps [.rax] g g' →
      d.toBitVec = BitVec.ofNat 64 (8 * j) →
      Reads g' m (.regOrMem (.mem (at_ .r9 d))) (qwordAt B (c + j)) := fun j hj hg hd =>
    reads_mem (c + j) h.mem (by omega) h.stateLe
      (addr_add ((hg .r9 (by decide)).trans h9) hd) rfl
  have k0 := Keeps.refl [.rax] g
  have st : ∀ {g' : Reg64s} (v : BitVec 64), Keeps [.rax] g g' → Keeps [.rax] g (g'.set64 .rax v) :=
    fun v hg => hg.set (by decide) v
  have self : ∀ {g' : Reg64s} (v : BitVec 64), Reads (g'.set64 .rax v) m (.regOrMem
      (.reg (.low .rax .W64))) v := fun v => reads_reg (get64_set64_self _ _ _)
  have k1 := st (qwordAt B (a + 0)) k0
  refine mov_step (hQ.code 15 _ rfl) (ra_ 0 (by omega) k0 rfl) (compare_step (hQ.code 16 _ rfl)
    (rc_ 0 (by omega) k1 rfl) (self _) fun f hz _ => jnz_step _ (hQ.code 17 _ rfl)
    (hQ.label _ 37 rfl) hz (fun hne => no _ _ k1 fun hs => hne hs.1) fun e0 => ?_)
  have k2 := st (qwordAt B (a + 1)) k1
  refine mov_step (hQ.code 18 _ rfl) (ra_ 1 (by omega) k1 rfl) (compare_step (hQ.code 19 _ rfl)
    (rc_ 1 (by omega) k2 rfl) (self _) fun f hz _ => jnz_step _ (hQ.code 20 _ rfl)
    (hQ.label _ 37 rfl) hz (fun hne => no _ _ k2 fun hs => hne hs.2.1) fun e1 => ?_)
  have k3 := st (qwordAt B (a + 2)) k2
  refine mov_step (hQ.code 21 _ rfl) (ra_ 2 (by omega) k2 rfl) (compare_step (hQ.code 22 _ rfl)
    (rc_ 2 (by omega) k3 rfl) (self _) fun f hz _ => jnz_step _ (hQ.code 23 _ rfl)
    (hQ.label _ 37 rfl) hz (fun hne => no _ _ k3 fun hs => hne hs.2.2.1) fun e2 => ?_)
  have k4 := st (qwordAt B (a + 3)) k3
  have k5 := st (qwordAt B (a + 3) ^^^ qwordAt B (c + 3)) k4
  refine mov_step (hQ.code 24 _ rfl) (ra_ 3 (by omega) k3 rfl) (xor_step (hQ.code 25 _ rfl)
    (rc_ 3 (by omega) k4 rfl) (get64_set64_self _ _ _) fun f => test_bits_step (hQ.code 26 _ rfl)
    (self _) (reads_const (v := 3#64) rfl) fun f hz => jnz_step _ (hQ.code 27 _ rfl)
    (hQ.label _ 37 rfl) hz (fun hne => no _ _ k5 fun hs => hne hs.2.2.2.1) fun e3 => ?_)
  have k6 := st (qwordAt B (a + 3)) k5
  refine mov_step (hQ.code 28 _ rfl) (ra_ 3 (by omega) k5 rfl) (test_bits_step (hQ.code 29 _ rfl)
    (self _) (reads_const (v := 2#64) rfl) fun f hz => jz_step _ (hQ.code 30 _ rfl)
    (hQ.label _ 45 rfl) hz (fun h0 => yes _ _ k6 ⟨e0, e1, e2, e3, .inl h0⟩) fun h0 => ?_)
  have k7 := st (qwordAt B (a + 4)) k6
  refine mov_step (hQ.code 31 _ rfl) (ra_ 4 (by omega) k6 rfl) (compare_step (hQ.code 32 _ rfl)
    (rc_ 4 (by omega) k7 rfl) (self _) fun f hz _ => jnz_step _ (hQ.code 33 _ rfl)
    (hQ.label _ 37 rfl) hz (fun hne => no _ _ k7 fun hs =>
      hne (hs.2.2.2.2.resolve_left h0).1) fun e4 => ?_)
  have k8 := st (qwordAt B (a + 5)) k7
  exact mov_step (hQ.code 34 _ rfl) (ra_ 5 (by omega) k7 rfl) (compare_step (hQ.code 35 _ rfl)
    (rc_ 5 (by omega) k8 rfl) (self _) fun f hz _ => jz_step _ (hQ.code 36 _ rfl)
    (hQ.label _ 45 rfl) hz (fun e5 => yes _ _ k8 ⟨e0, e1, e2, e3, .inr ⟨e4, e5⟩⟩) fun hne =>
      no _ _ k8 fun hs => hne (hs.2.2.2.2.resolve_left h0).2)

/-- **`.LattCarried`**: whether a block of the set in `r10` carried the attestation at the quadword
`a`. -/
theorem attCarried_exec (hQ : HasAt P attCarried b) (h : StateSetup p w R g m B S k) {a : Nat}
    (ha : a + 6 ≤ 788864) (hdx : g.get64 .rdx = p + BitVec.ofNat 64 (8 * a)) {x : BitVec 64}
    {φ : Nat → Prop} (hx : BlockSet B x φ) (h10 : g.get64 .r10 = x) (hc : blockCount B ≤ 16)
    (hcnt : ∀ j, j < blockCount B → (qwordAt B (metaAt j + 1)).toNat ≤ 8)
    (hk : 8 * (k + 1) ≤ S.length) (hra : qwordAt S k = ra.toBitVec)
    (done : ∀ g' f' c, Keeps (.rsp :: carriedRegs) g g' → StateSetup p w R g' m B S (k + 1) →
      g'.get64 .rax = c →
      (c = 0#64 ↔ ¬ ∃ j, j < blockCount B ∧ φ j ∧ CarriedIn B j (itemAt B a)) →
      Runs ⟨stateOf s g' f' m, ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have hB := h.stateLength
  have hm : ∀ j, metaAt j = 786774 + 117 * j := fun _ => rfl
  have loop : ∀ e j g' f', j + e = 17 → Keeps carriedRegs g g' →
      g'.get64 .rcx = BitVec.ofNat 64 j → g'.get64 .r8 = p + BitVec.ofNat 64 (8 * metaAt j) →
      j ≤ blockCount B → (∀ i, i < j → φ i → ¬ CarriedIn B i (itemAt B a)) →
      Runs ⟨stateOf s g' f' m, (exe).addrOf (b + 3)⟩ := by
    intro e
    induction e with
    | zero => intro j _ _ he _ _ _ hj _; omega
    | succ e ih =>
      intro j g' f' he hg hcx h8 hj hno
      have hg1 : Keeps carriedRegs g ((g'.set64 .rax 1#64).set64 .rax (1#64 <<< j)) :=
        (hg.set (by decide) _).set (by decide) _
      have hcx1 : ((g'.set64 .rax 1#64).set64 .rax (1#64 <<< j)).get64 .rcx = BitVec.ofNat 64 j :=
        (get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hcx)
      have h81 : ((g'.set64 .rax 1#64).set64 .rax (1#64 <<< j)).get64 .r8 =
          p + BitVec.ofNat 64 (8 * metaAt j) :=
        (get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h8)
      have hax1 := get64_set64_self (g'.set64 .rax 1#64) .rax (1#64 <<< j)
      refine label_step (hQ.code 3 _ rfl) (const_step (hQ.code 4 _ rfl) (c := 1#64) rfl
        (shlx_step (hQ.code 5 _ rfl) (x := 1#64) (k := j) (get64_set64_self _ _ _)
          ((congrArg BitVec.toNat ((get64_set64_ne _ _ (by decide)).trans hcx)).trans
            (toNat_small (by omega))) (by omega) ?_))
      generalize (g'.set64 .rax 1#64).set64 .rax (1#64 <<< j) = g1 at hg1 hcx1 h81 hax1 ⊢
      have h101 := (hg1 .r10 (by decide)).trans h10
      have h1 := h.keeps hg1 (by decide)
      refine compare_step (hQ.code 6 _ rfl) (reads_reg h101) (reads_reg hax1) fun f _ hcf =>
        jb_step _ (hQ.code 7 _ rfl) (hQ.label _ 48 rfl) hcf (fun hlt => ?_) fun hge => ?_
      · refine label_step (hQ.code 48 _ rfl) (clear_step (hQ.code 49 _ rfl) fun f =>
          return_state (hQ.code 50 _ rfl) (h1.keeps (l := [.rax]) (by keeps_set) (by decide)) hk hra
            fun h' => ?_)
        refine done _ _ 0#64 (((hg1.mono (by decide)).set (by decide) _).set (by decide) _) h'
          ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
          ⟨fun _ => ?_, fun _ => rfl⟩
        rintro ⟨i, hi, hp, hci⟩
        by_cases hij : i < j
        · exact hno i hij hp hci
        · exact hx.none_from (by omega) hlt i (by omega) (by omega) ⟨hi, hp⟩
      have hjc : j < blockCount B := hx.lt_of_ge (fun a ha => ha.1) (by omega) hge
      have hmj := hm j
      -- The block does not have it.
      have next : ∀ g2 f2, Keeps [.rax, .r9, .r11] g1 g2 →
          (φ j → ¬ CarriedIn B j (itemAt B a)) →
          Runs ⟨stateOf s g2 f2 m, (exe).addrOf (b + 41)⟩ := by
        intro g2 f2 hg2 hnj
        refine label_step (hQ.code 41 _ rfl) (inc_step (hQ.code 42 _ rfl)
          (v := BitVec.ofNat 64 (j + 1)) (by rw [hg2 .rcx (by decide), hcx1]; exact ofNat_succ j)
          fun f => add_const_step (hQ.code 43 _ rfl)
          (w := p + BitVec.ofNat 64 (8 * metaAt (j + 1))) ?_ fun f =>
          jump_step _ (hQ.code 44 _ rfl) (hQ.label _ 3 rfl) ?_)
        · rw [get64_set64_ne _ _ (by decide), hg2 .r8 (by decide), h81]
          refine (add_qwords p (metaAt j) 117).trans ?_
          rw [show metaAt j + 117 = metaAt (j + 1) by rw [hm, hm]; omega]
        · refine ih (j + 1) _ _ (by omega) (((hg1.trans (hg2.mono (by decide))).set (by decide)
            _).set (by decide) _) ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
            (get64_set64_self _ _ _) hjc fun i hi hp => ?_
          by_cases e : i = j
          · subst e; exact hnj hp
          · exact hno i (by omega) hp
      refine test_bits_step (hQ.code 8 _ rfl) (reads_reg h101) (reads_reg hax1) fun f hz =>
        jz_step _ (hQ.code 9 _ rfl) (hQ.label _ 41 rfl) hz (fun h0 => next _ _ (Keeps.refl _ _)
          fun hp => absurd ⟨hjc, hp⟩ ((hx.test (by omega)).1 h0)) fun h0 => ?_
      have hyes := (Classical.not_not.1 (mt (hx.test (by omega)).2 h0)).2
      generalize hn : (qwordAt B (metaAt j + 1)).toNat = cnt
      have hcj : cnt ≤ 8 := by rw [← hn]; exact hcnt j hjc
      have hnq : qwordAt B (metaAt j + 1) = BitVec.ofNat 64 cnt := by rw [← hn]; simp
      have items : ∀ d i g2 f2, i + d = cnt → Keeps [.rax, .r9, .r11] g1 g2 →
          g2.get64 .r11 = BitVec.ofNat 64 d →
          g2.get64 .r9 = p + BitVec.ofNat 64 (8 * (metaAt j + 2 + 6 * i)) →
          (∀ l, l < i → ¬ SameAttestation (itemAt B (metaAt j + 2 + 6 * l)) (itemAt B a)) →
          Runs ⟨stateOf s g2 f2 m, (exe).addrOf (b + 12)⟩ := by
        intro d
        induction d with
        | zero =>
          intro i g2 f2 hi hg2 h11 h9 hni
          refine label_step (hQ.code 12 _ rfl) (test_step (hQ.code 13 _ rfl) h11 fun f hz =>
            jz_step _ (hQ.code 14 _ rfl) (hQ.label _ 41 rfl) hz (fun _ => next _ _ hg2 fun _ => ?_)
              fun h => absurd rfl h)
          rintro ⟨l, hl, hs⟩
          exact hni l (by omega) hs
        | succ d ihd =>
          intro i g2 f2 hi hg2 h11 h9 hni
          have h2 := h1.keeps hg2 (by decide)
          refine label_step (hQ.code 12 _ rfl) (test_step (hQ.code 13 _ rfl) h11 fun f hz =>
            jz_step _ (hQ.code 14 _ rfl) (hQ.label _ 41 rfl) hz (fun e => ?_) fun _ => ?_)
          · have := congrArg BitVec.toNat e
            rw [toNat_small (by omega)] at this
            exact absurd this (Nat.succ_ne_zero d)
          have hdx2 := (hg2 .rdx (by decide)).trans ((hg1 .rdx (by decide)).trans hdx)
          refine item_run hQ h2 ha (by omega) hdx2 h9 (fun g3 f3 hg3 hs => ?_)
            fun g3 f3 hg3 hs => ?_
          · refine label_step (hQ.code 45 _ rfl) (const_step (hQ.code 46 _ rfl) (c := 1#64) rfl
              (return_state (hQ.code 47 _ rfl) ((h2.keeps hg3 (by decide)).keeps (l := [.rax])
                (by keeps_set) (by decide)) hk hra fun h' => ?_))
            refine done _ _ 1#64 ((((hg1.trans (hg2.mono (by decide))).trans
              (hg3.mono (by decide))).mono (by decide)).set (by decide) _ |>.set (by decide) _) h'
              ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
              ⟨fun h => absurd h (by decide), fun h => absurd ⟨j, hjc, hyes, i, ?_, hs⟩ h⟩
            rw [hn]; omega
          · refine label_step (hQ.code 37 _ rfl) (add_const_step (hQ.code 38 _ rfl)
              (w := p + BitVec.ofNat 64 (8 * (metaAt j + 2 + 6 * (i + 1)))) ?_ fun f =>
              dec_step (hQ.code 39 _ rfl) (v := BitVec.ofNat 64 d) ?_ fun f _ =>
              jump_step _ (hQ.code 40 _ rfl) (hQ.label _ 12 rfl) ?_)
            · rw [hg3 .r9 (by decide), h9]
              refine (add_qwords p (metaAt j + 2 + 6 * i) 6).trans ?_
              rw [show metaAt j + 2 + 6 * i + 6 = metaAt j + 2 + 6 * (i + 1) by omega]
            · rw [get64_set64_ne _ _ (by decide), hg3 .r11 (by decide), h11, ← ofNat_succ d]
              exact BitVec.add_sub_cancel _ _
            · refine ihd (i + 1) _ _ (by omega) (((hg2.trans (hg3.mono (by decide))).set (by decide)
                _).set (by decide) _) (get64_set64_self _ _ _)
                ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) fun l hl => ?_
              by_cases e : l = i
              · subst e; exact hs
              · exact hni l (by omega)
      refine mov_step (hQ.code 10 _ rfl) (reads_mem (metaAt j + 1) h1.mem (by omega) h.stateLe
        (addr_add h81 rfl) hnq) (lea_step (hQ.code 11 _ rfl)
        (v := p + BitVec.ofNat 64 (8 * (metaAt j + 2 + 6 * 0)))
        (addr_add (a := metaAt j) (b := 2) ((get64_set64_ne _ _ (by decide)).trans h81) rfl) ?_)
      exact items cnt 0 _ _ (Nat.zero_add _) (by keeps_set)
        ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (get64_set64_self _ _ _)
        fun l hl => absurd hl (Nat.not_lt_zero l)
  refine label_step (hQ.code 0 _ rfl) (clear_step (hQ.code 1 _ rfl) fun f =>
    lea_step (hQ.code 2 _ rfl) (v := p + BitVec.ofNat 64 (8 * metaAt 0))
      (addr_of ((get64_set64_ne _ _ (by decide)).trans h.rdi) rfl) ?_)
  exact loop 17 0 _ _ rfl (by unfold carriedRegs; keeps_set)
    ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (get64_set64_self _ _ _)
    (Nat.zero_le _) fun i hi => absurd hi (Nat.not_lt_zero i)

/-- A call of `.LattCarried`. -/
theorem call_attCarried {i : Nat} (hd : P[i]? = some (callTo ".LattCarried"))
    (hQ : HasAt P attCarried b) (h : StateSetup p w R g m B S (k + 1)) {a : Nat}
    (ha : a + 6 ≤ 788864) (hdx : g.get64 .rdx = p + BitVec.ofNat 64 (8 * a)) {x : BitVec 64}
    {φ : Nat → Prop} (hx : BlockSet B x φ) (h10 : g.get64 .r10 = x) (hc : blockCount B ≤ 16)
    (hcnt : ∀ j, j < blockCount B → (qwordAt B (metaAt j + 1)).toNat ≤ 8)
    (hk : 8 * (k + 1) ≤ S.length)
    (done : ∀ g' f' m' S' c, Keeps carriedRegs g g' → StateSetup p w R g' m' B S' (k + 1) →
      SameAbove (k + 1) S S' → g'.get64 .rax = c →
      (c = 0#64 ↔ ¬ ∃ j, j < blockCount B ∧ φ j ∧ CarriedIn B j (itemAt B a)) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  call_state _ hd (hQ.label _ 0 rfl) h hk fun m' S' h' hS hra =>
    attCarried_exec hQ h' ha ((get64_set64_ne _ _ (by decide)).trans hdx) hx
      ((get64_set64_ne _ _ (by decide)).trans h10) hc hcnt (by rw [hS.1]; exact hk) hra
      fun g2 f2 c hg2 h2 hax hcc => done _ _ _ _ c
        ((((Keeps.refl (.rsp :: carriedRegs) g).set (by decide) _).trans hg2).restore
          (h2.rsp.trans h.rsp.symm)) h2 hS hax hcc

end

end GoldilocksAsm
