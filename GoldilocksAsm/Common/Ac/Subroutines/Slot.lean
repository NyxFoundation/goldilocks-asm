module

public import GoldilocksAsm.Common.Ac.Subroutines.Blocks
public import GoldilocksAsm.Common.ConcreteState.Node

/-! # The subroutines of the current slot

The execution of `.LadvanceSlot` and `.Ljoined` (`Common/Ac/Program.lean`) in kraken's semantics, in
any program that has them. `Advanced` says which quadwords the first leaves;
`Common/Ac/Subroutines/SlotReadBack.lean` reads them as the value `advanceSlot` gives. Nothing in
this file defines how an instruction executes. -/

public section

namespace GoldilocksAsm

open Kraken (WellFormedLayout)
open Std.ExtHashMap

/-- What the concrete state `B'` holds after the current slot of `B` has moved `e` slots, to the
slot `s`, for `e` above 0. -/
structure Advanced (B B' : List UInt8) (s : BitVec 64) (e : Nat) : Prop where
  length : B'.length = B.length
  slot : qwordAt B' 788679 = s
  poolNext : e = 1 → ∀ j, j < 49 → qwordAt B' (788680 + j) = qwordAt B (788729 + j)
  poolLater : e ≠ 1 → qwordAt B' 788680 = 0#64
  pool : qwordAt B' 788729 = 0#64
  saved : ∀ i, i < 8 →
    qwordAt B' (788778 + 2 * i) =
      (if i + e < 8 then qwordAt B (788778 + 2 * (i + e)) else 0#64) ∧
    qwordAt B' (788779 + 2 * i) =
      (if i + e < 8 then qwordAt B (788779 + 2 * (i + e)) else 0#64)
  before : ∀ j, j < 788679 → qwordAt B' j = qwordAt B j
  after : ∀ j, 788794 ≤ j → qwordAt B' j = qwordAt B j

/-- The node has joined at a time of the slot `s`, for the parameter `Δ` of the AC. -/
@[expose] def JoinedAt (Δ : Nat) (B : List UInt8) (s : Nat) : Prop :=
  qwordAt B 788862 = 0#64 ∨ (0 < s ∧ (qwordAt B 788863).toNat ≤ 4 * (Δ * (s - 1)))

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {b : Nat}
  {s : MachineData} {f : StatusFlags} {p q w : BitVec 64} {R : Mem 64 → Prop} {g : Reg64s}
  {m : Mem 64} {B T S : List UInt8} {k : Nat} {ra : Int64}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

/-- **`.Ljoined`**: 1 when the node has joined, and 0 when it has not. -/
theorem joined_exec {Δ : Nat} (hQ : HasAt P (joined Δ) b) (h : Setup p q w R g m B T S k) {σ : Nat}
    (hr : g.get64 .rdx = BitVec.ofNat 64 σ) (hσ : σ < 2 ^ 64) (hΔ : Δ < 2 ^ 64)
    (hb : 4 * (Δ * σ) < 2 ^ 64) (hk : 8 * (k + 1) ≤ S.length) (hra : qwordAt S k = ra.toBitVec)
    (done : ∀ g' f' c, Keeps [.rax, .rcx, .r8, .r9, .rsp] g g' → Setup p q w R g' m B T S (k + 1) →
      g'.get64 .rax = c → (c = 0#64 ↔ ¬ JoinedAt Δ B σ) → Runs ⟨stateOf s g' f' m, ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have hBl := h.stateLength
  have finish : ∀ g' f' c, Keeps [.rax, .rcx, .r8, .r9, .rsp] g g' → g'.get64 .rsp = g.get64 .rsp →
      g'.get64 .rax = c → (c = 0#64 ↔ ¬ JoinedAt Δ B σ) →
      Runs ⟨stateOf s g' f' m, (exe).addrOf (b + 17)⟩ := by
    intro g' f' c hg hsp hax hc
    refine label_step (hQ.code 17 _ rfl) (return_sub (hQ.code 18 _ rfl)
      (h.regs (hg _ (by decide)) (hg _ (by decide)) hsp) hk hra fun h' => ?_)
    exact done _ _ c (hg.set (by decide) _) h' hax hc
  have h10 : (1#64 : BitVec 64) ≠ 0#64 := by decide
  refine label_step (hQ.code 0 _ rfl) (const_step (hQ.code 1 _ rfl) (c := 1#64) rfl
    (compare_step (hQ.code 2 _ rfl) (reads_mem 788862 h.mem (by omega) h.stateLe
      (addr_of h.rdi rfl) rfl) (reads_const (v := 0#64) rfl) fun f hz _ =>
      jz_step _ (hQ.code 3 _ rfl) (hQ.label _ 17 rfl) hz (fun h0 => ?_) fun h0 => ?_))
  · exact finish _ _ 1#64 ((Keeps.refl _ g).set (by decide) _) rfl rfl
      ⟨fun h => absurd h h10, fun h => absurd (.inl h0) h⟩
  refine clear_step (hQ.code 4 _ rfl) fun f => test_step (hQ.code 5 _ rfl) hr fun f hz =>
    jz_step _ (hQ.code 6 _ rfl) (hQ.label _ 17 rfl) hz (fun e => ?_) fun e => ?_
  · have hσ0 : σ = 0 := by
      have := congrArg BitVec.toNat e
      rwa [toNat_small hσ] at this
    refine finish _ _ 0#64 (((Keeps.refl _ g).set (by decide) _).set (by decide) _) rfl rfl
      ⟨fun _ => ?_, fun _ => rfl⟩
    rintro (h | h)
    · exact h0 h
    · omega
  have hσ0 : 0 < σ := Nat.pos_of_ne_zero fun h => e (by rw [h])
  have e1 : Δ * σ = Δ * (σ - 1) + Δ := by
    rw [← Nat.mul_succ]; congr 1; omega
  have hD : (BitVec.ofNat 64 Δ).toNat = Δ := toNat_small hΔ
  have hdec : BitVec.ofNat 64 σ - 1#64 = BitVec.ofNat 64 (σ - 1) := by
    have : BitVec.ofNat 64 σ = BitVec.ofNat 64 (σ - 1) + 1#64 := by
      rw [ofNat_succ]; congr 1; omega
    rw [this]; exact BitVec.add_sub_cancel _ _
  have dbl : ∀ x, BitVec.ofNat 64 x + BitVec.ofNat 64 x = BitVec.ofNat 64 (2 * x) := fun x => by
    rw [← BitVec.ofNat_add]; congr 1; omega
  refine mov_step (hQ.code 7 _ rfl) (reads_reg hr) (dec_step (hQ.code 8 _ rfl)
    (v := BitVec.ofNat 64 (σ - 1)) (hr ▸ hdec) fun f _ => const_step (hQ.code 9 _ rfl)
    (c := BitVec.ofNat 64 Δ) Int64.toBitVec_ofNat' (mulx_step (hQ.code 10 _ rfl)
      (x := BitVec.ofNat 64 (σ - 1)) (y := BitVec.ofNat 64 Δ)
      (w := BitVec.ofNat 64 (Δ * (σ - 1))) rfl rfl
      (by rw [hD, toNat_small (by omega), toNat_small (by omega)]) fun u => ?_))
  refine mov_step (hQ.code 11 _ rfl) (reads_reg (v := BitVec.ofNat 64 σ) rfl)
    (add_step (hQ.code 12 _ rfl) (v := BitVec.ofNat 64 (2 * (Δ * (σ - 1)))) (dbl _) fun f =>
    add_step (hQ.code 13 _ rfl) (v := BitVec.ofNat 64 (2 * (2 * (Δ * (σ - 1))))) (dbl _)
      fun f => ?_)
  have hg : Keeps [.rax, .rcx, .r8, .r9, .rsp] g ((((((((((g.set64 .rax 1#64).set64 .rax 0#64).set64
      .r8 (BitVec.ofNat 64 σ)).set64 .rdx (BitVec.ofNat 64 (σ - 1))).set64 .rcx
      (BitVec.ofNat 64 Δ)).set64 .rcx (BitVec.ofNat 64 (Δ * (σ - 1)))).set64 .r9 u).set64 .rdx
      (BitVec.ofNat 64 σ)).set64 .rcx (BitVec.ofNat 64 (2 * (Δ * (σ - 1))))).set64 .rcx
      (BitVec.ofNat 64 (2 * (2 * (Δ * (σ - 1)))))) :=
    Keeps.restore (r := .rdx) (by keeps_set) hr.symm
  refine compare_step (hQ.code 14 _ rfl) (reads_reg
    (v := BitVec.ofNat 64 (2 * (2 * (Δ * (σ - 1))))) rfl) (reads_mem 788863 h.mem (by omega)
    h.stateLe (addr_of h.rdi rfl) rfl) fun f _ hcf => jb_step _ (hQ.code 15 _ rfl)
    (hQ.label _ 17 rfl) hcf (fun hlt => ?_) fun hge => ?_
  · rw [toNat_small (by omega)] at hlt
    refine finish _ _ 0#64 hg rfl rfl ⟨fun _ => ?_, fun _ => rfl⟩
    rintro (h | h)
    · exact h0 h
    · omega
  · rw [toNat_small (by omega)] at hge
    refine const_step (hQ.code 16 _ rfl) (c := 1#64) rfl ?_
    exact finish _ _ 1#64 (hg.set (by decide) _) rfl rfl
      ⟨fun h => absurd h h10, fun h => absurd (.inr ⟨hσ0, by omega⟩) h⟩

/-- What the loop over `saved` has done after `i` places. -/
private structure Moved (B B' : List UInt8) (e i : Nat) : Prop where
  length : B'.length = B.length
  saved : ∀ a, a < i →
    qwordAt B' (788778 + 2 * a) =
      (if a + e < 8 then qwordAt B (788778 + 2 * (a + e)) else 0#64) ∧
    qwordAt B' (788779 + 2 * a) =
      (if a + e < 8 then qwordAt B (788779 + 2 * (a + e)) else 0#64)
  rest : ∀ j, j < 788778 ∨ 788778 + 2 * i ≤ j → qwordAt B' j = qwordAt B j

/-- The loop over the places of `saved`. -/
private theorem move_saved (hQ : HasAt P advanceSlotSubroutine b) {e : Nat} (he : e < 2 ^ 64)
    (he0 : 0 < e)
    (done : ∀ g' f' m' B', Keeps [.rax, .rcx, .r8, .r9, .r10] g g' → StateSetup p w R g' m' B' S k →
      Moved B B' e 8 → Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 39)⟩) :
    ∀ d i g' f' m' B', i + d = 7 → Keeps [.rax, .rcx, .r8, .r9, .r10] g g' →
      StateSetup p w R g' m' B' S k → g'.get64 .rax = BitVec.ofNat 64 e →
      g'.get64 .rcx = BitVec.ofNat 64 i → Moved B B' e i →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 20)⟩ := by
  have dbl : ∀ x, BitVec.ofNat 64 x + BitVec.ofNat 64 x = BitVec.ofNat 64 (2 * x) := fun x => by
    rw [← BitVec.ofNat_add]; congr 1; omega
  intro d
  -- One turn, with what follows it left open.
  have turn : ∀ i g' f' m' B', i < 8 → Keeps [.rax, .rcx, .r8, .r9, .r10] g g' →
      StateSetup p w R g' m' B' S k → g'.get64 .rax = BitVec.ofNat 64 e →
      g'.get64 .rcx = BitVec.ofNat 64 i → Moved B B' e i →
      (∀ g2 f2 m2 B2, Keeps [.rax, .rcx, .r8, .r9, .r10] g g2 → StateSetup p w R g2 m2 B2 S k →
        g2.get64 .rax = BitVec.ofNat 64 e → g2.get64 .rcx = BitVec.ofNat 64 (i + 1) →
        Moved B B2 e (i + 1) → f2.cf = decide (i + 1 < 8) →
        Runs ⟨stateOf s g2 f2 m2, (exe).addrOf (b + 38)⟩) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 20)⟩ := by
    intro i g' f' m' B' hi hg h' hax hcx hM cont
    have hBl := h'.stateLength
    have store : ∀ g2 f2, Keeps [.r8, .r9, .r10] g' g2 →
        g2.get64 .r9 = (if i + e < 8 then qwordAt B (788778 + 2 * (i + e)) else 0#64) →
        g2.get64 .r10 = (if i + e < 8 then qwordAt B (788779 + 2 * (i + e)) else 0#64) →
        Runs ⟨stateOf s g2 f2 m', (exe).addrOf (b + 31)⟩ := by
      intro g2 f2 hg2 h9 h10
      have h2 := h'.keeps hg2 (by decide)
      have hcx2 := (hg2 .rcx (by decide)).trans hcx
      refine label_step (hQ.code 31 _ rfl) (mov_step (hQ.code 32 _ rfl) (reads_reg hcx2)
        (add_step (hQ.code 33 _ rfl) (v := BitVec.ofNat 64 (2 * i)) (dbl i) fun f =>
        store_index_step (788778 + 2 * i) (hQ.code 34 _ rfl) h2.mem (by omega) h2.stateLe
          (addr_index (b := 788778) (i := 2 * i) h2.rdi rfl rfl) h9 fun m3 hm3 => ?_))
      have h3 := h2.setState hm3 (length_setQword _ (by omega))
      have hl3 := h3.stateLength
      refine store_index_step (788779 + 2 * i) (hQ.code 35 _ rfl) h3.mem (by omega) h3.stateLe
        (addr_index (b := 788779) (i := 2 * i) h3.rdi rfl rfl) h10 fun m4 hm4 => ?_
      have h4 := h3.setState hm4 (length_setQword _ (by omega))
      refine inc_step (hQ.code 36 _ rfl) (v := BitVec.ofNat 64 (i + 1))
        ((congrArg (· + 1#64) hcx2).trans (ofNat_succ i)) fun f => compare_step (hQ.code 37 _ rfl)
        (reads_reg (v := BitVec.ofNat 64 (i + 1)) rfl) (reads_const (v := BitVec.ofNat 64 8) rfl)
        fun f _ hcf => ?_
      refine cont _ _ _ _ ((((hg.trans (hg2.mono (by decide))).set (by decide) _).set (by decide)
        _).set (by decide) _) (h4.regs rfl rfl) ((hg2 .rax (by decide)).trans hax) rfl
        ⟨by rw [h4.stateLength, ← hM.length, hBl], fun a ha => ?_, fun j hj => ?_⟩ ?_
      · by_cases ea : a = i
        · subst ea
          rw [qwordAt_setQword_ne _ (by omega) (by omega), qwordAt_setQword_self _ (by omega),
            qwordAt_setQword_self _ (by omega)]
          exact ⟨rfl, rfl⟩
        · rw [qwordAt_setQword_ne _ (by omega) (by omega),
            qwordAt_setQword_ne _ (by omega) (by omega),
            qwordAt_setQword_ne _ (by omega) (by omega),
            qwordAt_setQword_ne _ (by omega) (by omega)]
          exact hM.saved a (by omega)
      · rw [qwordAt_setQword_ne _ (by omega) (by omega),
          qwordAt_setQword_ne _ (by omega) (by omega)]
        exact hM.rest j (by omega)
      · rw [hcf, toNat_small (by omega), toNat_small (by decide)]
    have hg5 : ∀ x, Keeps [.r8, .r9, .r10] g' ((((g'.set64 .r9 0#64).set64 .r10 0#64).set64 .r8
        (BitVec.ofNat 64 i)).set64 .r8 x) := fun x =>
      ((((Keeps.refl _ g').set (by decide) _).set (by decide) _).set (by decide) _).set
        (by decide) _
    refine label_step (hQ.code 20 _ rfl) (clear_step (hQ.code 21 _ rfl) fun f =>
      clear_step (hQ.code 22 _ rfl) fun f => mov_step (hQ.code 23 _ rfl) (reads_reg hcx)
      (add_flags_step (hQ.code 24 _ rfl) (reads_reg hax) (x := BitVec.ofNat 64 i) rfl rfl
        fun f hcf => ?_))
    rw [toNat_small (by omega), toNat_small he] at hcf
    refine jb_step _ (hQ.code 25 _ rfl) (hQ.label _ 31 rfl) hcf (fun hov => ?_) fun hov => ?_
    · exact store _ _ (hg5 _) (by rw [ite_eq_right (by omega)]; rfl)
        (by rw [ite_eq_right (by omega)]; rfl)
    rw [← BitVec.ofNat_add]
    refine compare_step (hQ.code 26 _ rfl) (reads_reg (v := BitVec.ofNat 64 (i + e)) rfl)
      (reads_const (v := BitVec.ofNat 64 8) rfl) fun f _ hcf => ?_
    rw [toNat_small (by omega), toNat_small (by decide)] at hcf
    refine jae_step _ (hQ.code 27 _ rfl) (hQ.label _ 31 rfl) hcf (fun hge => ?_) fun hlt => ?_
    · exact store _ _ (hg5 _) (by rw [ite_eq_right hge]; rfl) (by rw [ite_eq_right hge]; rfl)
    -- The two loads.
    have load : ∀ g5 f5, Keeps [.r8, .r9, .r10] g' g5 →
        g5.get64 .r8 = BitVec.ofNat 64 (2 * (i + e)) →
        Runs ⟨stateOf s g5 f5 m', (exe).addrOf (b + 29)⟩ := by
      intro g5 f5 hg5 h85
      have hdi5 := (hg5 .rdi (by decide)).trans h'.rdi
      refine mov_step (hQ.code 29 _ rfl) (v := qwordAt B (788778 + 2 * (i + e)))
        (reads_index (788778 + 2 * (i + e)) h'.mem (by omega) h'.stateLe
          (addr_index (b := 788778) (i := 2 * (i + e)) hdi5 h85 rfl) (hM.rest _ (by omega))) ?_
      generalize qwordAt B (788778 + 2 * (i + e)) = x at store ⊢
      refine mov_step (hQ.code 30 _ rfl) (v := qwordAt B (788779 + 2 * (i + e)))
        (reads_index (788779 + 2 * (i + e)) h'.mem (by omega) h'.stateLe
          (addr_index (b := 788779) (i := 2 * (i + e))
            ((get64_set64_ne _ _ (by decide)).trans hdi5)
            ((get64_set64_ne _ _ (by decide)).trans h85) rfl) (hM.rest _ (by omega))) ?_
      exact store _ _ ((hg5.set (by decide) _).set (by decide) _)
        (by rw [ite_eq_left hlt, get64_set64_ne _ _ (by decide), get64_set64_self])
        (by rw [ite_eq_left hlt, get64_set64_self])
    exact add_step (hQ.code 28 _ rfl) (v := BitVec.ofNat 64 (2 * (i + e))) (dbl _) fun f =>
      load _ _ ((hg5 _).set (by decide) _) (get64_set64_self _ _ _)
  induction d with
  | zero =>
    intro i g' f' m' B' hi hg h' hax hcx hM
    refine turn i g' f' m' B' (by omega) hg h' hax hcx hM fun g2 f2 m2 B2 hg2 h2 _ _ hM2 hcf =>
      jb_step _ (hQ.code 38 _ rfl) (hQ.label _ 20 rfl) hcf (fun h => by omega) fun _ => ?_
    exact done _ _ _ _ hg2 h2 (by rw [show 8 = i + 1 by omega]; exact hM2)
  | succ d ih =>
    intro i g' f' m' B' hi hg h' hax hcx hM
    exact turn i g' f' m' B' (by omega) hg h' hax hcx hM fun g2 f2 m2 B2 hg2 h2 hax2 hcx2 hM2 hcf =>
      jb_step _ (hQ.code 38 _ rfl) (hQ.label _ 20 rfl) hcf
        (fun _ => ih (i + 1) _ _ _ _ (by omega) hg2 h2 hax2 hcx2 hM2) fun h => absurd (by omega) h

/-- **`.LadvanceSlot`**: the current slot moves to the slot `σ` in `rdx`, which is not before it.
The subroutine reads no table. -/
theorem advanceSlot_state (hQ : HasAt P advanceSlotSubroutine b) (h : StateSetup p w R g m B S k)
    {σ : BitVec 64} (hr : g.get64 .rdx = σ) (hle : (qwordAt B 788679).toNat ≤ σ.toNat)
    (hk : 8 * (k + 1) ≤ S.length) (hra : qwordAt S k = ra.toBitVec)
    (done : ∀ g' f' m' B', Keeps [.rax, .rcx, .r8, .r9, .r10, .rsp] g g' →
      StateSetup p w R g' m' B' S (k + 1) →
      ((σ = qwordAt B 788679 ∧ B' = B) ∨ (0 < σ.toNat - (qwordAt B 788679).toNat ∧
        Advanced B B' σ (σ.toNat - (qwordAt B 788679).toNat))) →
      Runs ⟨stateOf s g' f' m', ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have hBl := h.stateLength
  have hlt := σ.isLt
  generalize he : σ.toNat - (qwordAt B 788679).toNat = e at done
  have hsub : σ - qwordAt B 788679 = BitVec.ofNat 64 e := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_small (by omega), BitVec.toNat_sub]; omega
  have finish : ∀ g' f' m' B', Keeps [.rax, .rcx, .r8, .r9, .r10] g g' →
      StateSetup p w R g' m' B' S k →
      ((σ = qwordAt B 788679 ∧ B' = B) ∨ (0 < e ∧ Advanced B B' σ e)) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 39)⟩ := by
    intro g' f' m' B' hg h' hcase
    refine label_step (hQ.code 39 _ rfl) (return_state (hQ.code 40 _ rfl) h' hk hra fun h'' => ?_)
    exact done _ _ _ _ ((hg.mono (by decide)).set (by decide) _) h'' hcase
  refine label_step (hQ.code 0 _ rfl) (mov_step (hQ.code 1 _ rfl) (reads_reg hr)
    (sub_step (hQ.code 2 _ rfl)
      (reads_mem 788679 h.mem (by omega) h.stateLe (addr_of h.rdi rfl) rfl)
      (x := σ) rfl hsub fun f hz _ => jz_step _ (hQ.code 3 _ rfl) (hQ.label _ 39 rfl) hz
      (fun e0 => ?_) fun hne => ?_))
  · exact finish _ _ _ _ (((Keeps.refl _ g).set (by decide) _).set (by decide) _)
      (h.regs rfl rfl) (.inl ⟨e0, rfl⟩)
  have he0 : 0 < e := by
    have : σ.toNat ≠ (qwordAt B 788679).toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
    omega
  refine store_step 788679 (hQ.code 4 _ rfl) h.mem (by omega) h.stateLe (addr_of h.rdi rfl) hr
    fun m1 hm1 => clear_step (hQ.code 5 _ rfl) fun f => ?_
  have h1 := h.setState hm1 (length_setQword _ (by omega))
  generalize hB1 : setQword B 788679 σ = B1 at h1
  have hl1 := h1.stateLength
  have q1s : qwordAt B1 788679 = σ := by rw [← hB1]; exact qwordAt_setQword_self _ (by omega)
  have q1 : ∀ j, j ≠ 788679 → qwordAt B1 j = qwordAt B j := fun j hj => by
    rw [← hB1]; exact qwordAt_setQword_ne _ (by omega) hj
  have hg1 : Keeps [.rax, .rcx, .r8, .r9, .r10] g (((g.set64 .rax σ).set64 .rax
      (BitVec.ofNat 64 e)).set64 .rcx 0#64) :=
    (((Keeps.refl _ g).set (by decide) _).set (by decide) _).set (by decide) _
  generalize hgg : ((g.set64 .rax σ).set64 .rax (BitVec.ofNat 64 e)).set64 .rcx 0#64 = g1 at hg1
  have hax1 : g1.get64 .rax = BitVec.ofNat 64 e := by rw [← hgg]; rfl
  have hcx1 : g1.get64 .rcx = BitVec.ofNat 64 0 := by rw [← hgg]; rfl
  have h1 := h1.keeps hg1 (by decide)
  -- From the pool of the new slot on.
  have pool : ∀ g2 f2 m2 B2, Keeps [.rax, .rcx, .r8, .r9, .r10] g g2 →
      StateSetup p w R g2 m2 B2 S k → g2.get64 .rax = BitVec.ofNat 64 e →
      (e = 1 → ∀ j, j < 49 → qwordAt B2 (788680 + j) = qwordAt B (788729 + j)) →
      (e ≠ 1 → qwordAt B2 788680 = 0#64) →
      (∀ j, j < 788680 ∨ 788729 ≤ j → qwordAt B2 j = qwordAt B1 j) →
      Runs ⟨stateOf s g2 f2 m2, (exe).addrOf (b + 17)⟩ := by
    intro g2 f2 m2 B2 hg2 h2 hax2 hp1 hp2 hrest
    have hl2 := h2.stateLength
    refine label_step (hQ.code 17 _ rfl) (clear_step (hQ.code 18 _ rfl) fun f =>
      store_step 788729 (hQ.code 19 _ rfl) h2.mem (by omega) h2.stateLe (addr_of h2.rdi rfl)
        (v := 0#64) rfl fun m3 hm3 => ?_)
    have h3 := h2.setState hm3 (length_setQword _ (by omega))
    refine move_saved (g := g) (S := S) (k := k) (B := setQword B2 788729 0#64) hQ
      (show e < 2 ^ 64 by omega) he0
      (fun g4 f4 m4 B4 hg4 h4 hM => ?_) 7 0 _ _ _ _ rfl (hg2.set (by decide) _)
      (h3.regs rfl rfl) hax2 rfl
      ⟨rfl, fun a ha => absurd ha (Nat.not_lt_zero a), fun _ _ => rfl⟩
    refine finish _ _ _ _ hg4 h4 (.inr ⟨he0, ⟨by rw [h4.stateLength, hBl], ?_, fun h1 j hj => ?_,
      fun h1 => ?_, ?_, fun i hi => ?_, fun j hj => ?_, fun j hj => ?_⟩⟩)
    · rw [hM.rest _ (by omega), qwordAt_setQword_ne _ (by omega) (by omega), hrest _ (by omega),
        q1s]
    · rw [hM.rest _ (by omega), qwordAt_setQword_ne _ (by omega) (by omega)]; exact hp1 h1 j hj
    · rw [hM.rest _ (by omega), qwordAt_setQword_ne _ (by omega) (by omega)]; exact hp2 h1
    · rw [hM.rest _ (by omega), qwordAt_setQword_self _ (by omega)]
    · have hsame : ∀ j, 788778 ≤ j → qwordAt (setQword B2 788729 0#64) j = qwordAt B j :=
        fun j hj => by
          rw [qwordAt_setQword_ne _ (by omega) (by omega), hrest _ (by omega), q1 _ (by omega)]
      have := hM.saved i hi
      rwa [hsame _ (by omega), hsame _ (by omega)] at this
    · rw [hM.rest _ (by omega), qwordAt_setQword_ne _ (by omega) (by omega), hrest _ (by omega),
        q1 _ (by omega)]
    · rw [hM.rest _ (by omega), qwordAt_setQword_ne _ (by omega) (by omega), hrest _ (by omega),
        q1 _ (by omega)]
  refine compare_step (hQ.code 6 _ rfl) (reads_reg hax1) (reads_const (v := BitVec.ofNat 64 1) rfl)
    fun f hz _ => jnz_step _ (hQ.code 7 _ rfl) (hQ.label _ 15 rfl) hz (fun hne1 => ?_) fun e1 => ?_
  · have hne1' : e ≠ 1 := fun h => hne1 (by rw [h])
    refine label_step (hQ.code 15 _ rfl) (store_step 788680 (hQ.code 16 _ rfl) h1.mem (by omega)
      h1.stateLe (addr_of h1.rdi rfl) hcx1 fun m2 hm2 => ?_)
    exact pool _ _ _ _ hg1 (h1.setState hm2 (length_setQword _ (by omega))) hax1
      (fun h => absurd h hne1') (fun _ => qwordAt_setQword_self _ (by omega))
      fun j hj => qwordAt_setQword_ne _ (by omega) (by omega)
  have e1' : e = 1 := by
    have := congrArg BitVec.toNat e1
    rwa [toNat_small (by omega), toNat_small (by decide)] at this
  -- The copy of the pool.
  have copy : ∀ d j g2 f2 m2 B2, j + d = 48 → Keeps [.rax, .rcx, .r8, .r9, .r10] g g2 →
      StateSetup p w R g2 m2 B2 S k → g2.get64 .rax = BitVec.ofNat 64 e →
      g2.get64 .rcx = BitVec.ofNat 64 j →
      (∀ a, a < j → qwordAt B2 (788680 + a) = qwordAt B (788729 + a)) →
      (∀ a, a < 788680 ∨ 788729 ≤ a → qwordAt B2 a = qwordAt B1 a) →
      Runs ⟨stateOf s g2 f2 m2, (exe).addrOf (b + 8)⟩ := by
    intro d
    have turn : ∀ j g2 f2 m2 B2, j < 49 → Keeps [.rax, .rcx, .r8, .r9, .r10] g g2 →
        StateSetup p w R g2 m2 B2 S k → g2.get64 .rax = BitVec.ofNat 64 e →
        g2.get64 .rcx = BitVec.ofNat 64 j →
        (∀ a, a < j → qwordAt B2 (788680 + a) = qwordAt B (788729 + a)) →
        (∀ a, a < 788680 ∨ 788729 ≤ a → qwordAt B2 a = qwordAt B1 a) →
        (∀ g3 f3 m3 B3, Keeps [.rax, .rcx, .r8, .r9, .r10] g g3 → StateSetup p w R g3 m3 B3 S k →
          g3.get64 .rax = BitVec.ofNat 64 e → g3.get64 .rcx = BitVec.ofNat 64 (j + 1) →
          (∀ a, a < j + 1 → qwordAt B3 (788680 + a) = qwordAt B (788729 + a)) →
          (∀ a, a < 788680 ∨ 788729 ≤ a → qwordAt B3 a = qwordAt B1 a) →
          f3.cf = decide (j + 1 < 49) → Runs ⟨stateOf s g3 f3 m3, (exe).addrOf (b + 13)⟩) →
        Runs ⟨stateOf s g2 f2 m2, (exe).addrOf (b + 8)⟩ := by
      intro j g2 f2 m2 B2 hj hg2 h2 hax2 hcx2 hcopied hrest cont
      have hl2 := h2.stateLength
      refine label_step (hQ.code 8 _ rfl) (mov_step (hQ.code 9 _ rfl)
        (v := qwordAt B (788729 + j)) (reads_index (788729 + j) h2.mem (by omega) h2.stateLe
          (addr_index (b := 788729) (i := j) h2.rdi hcx2 rfl)
          (by rw [hrest _ (by omega), q1 _ (by omega)]))
        (store_index_step (788680 + j) (hQ.code 10 _ rfl) h2.mem (by omega) h2.stateLe
          (addr_index (b := 788680) (i := j) h2.rdi hcx2 rfl) rfl fun m3 hm3 =>
        inc_step (hQ.code 11 _ rfl) (v := BitVec.ofNat 64 (j + 1))
          ((congrArg (· + 1#64) hcx2).trans (ofNat_succ j)) fun f =>
        compare_step (hQ.code 12 _ rfl) (reads_reg (v := BitVec.ofNat 64 (j + 1)) rfl)
          (reads_const (v := BitVec.ofNat 64 49) rfl) fun f _ hcf => ?_))
      refine cont _ _ _ _ ((hg2.set (by decide) _).set (by decide) _)
        ((h2.setState hm3 (length_setQword _ (by omega))).regs rfl rfl) hax2 rfl
        (fun a ha => ?_) (fun a ha => ?_) ?_
      · by_cases ea : a = j
        · rw [ea]; exact qwordAt_setQword_self _ (by omega)
        · rw [qwordAt_setQword_ne _ (by omega) (by omega)]; exact hcopied a (by omega)
      · rw [qwordAt_setQword_ne _ (by omega) (by omega)]; exact hrest a ha
      · rw [hcf, toNat_small (by omega), toNat_small (by decide)]
    induction d with
    | zero =>
      intro j g2 f2 m2 B2 hj hg2 h2 hax2 hcx2 hcopied hrest
      refine turn j g2 f2 m2 B2 (by omega) hg2 h2 hax2 hcx2 hcopied hrest
        fun g3 f3 m3 B3 hg3 h3 hax3 _ hcopied3 hrest3 hcf => jb_step _ (hQ.code 13 _ rfl)
        (hQ.label _ 8 rfl) hcf (fun h => by omega) fun _ => jump_step _ (hQ.code 14 _ rfl)
        (hQ.label _ 17 rfl) ?_
      exact pool _ _ _ _ hg3 h3 hax3 (fun _ a ha => hcopied3 a (by omega)) (fun h => absurd e1' h)
        hrest3
    | succ d ih =>
      intro j g2 f2 m2 B2 hj hg2 h2 hax2 hcx2 hcopied hrest
      exact turn j g2 f2 m2 B2 (by omega) hg2 h2 hax2 hcx2 hcopied hrest
        fun g3 f3 m3 B3 hg3 h3 hax3 hcx3 hcopied3 hrest3 hcf => jb_step _ (hQ.code 13 _ rfl)
        (hQ.label _ 8 rfl) hcf (fun _ => ih (j + 1) _ _ _ _ (by omega) hg3 h3 hax3 hcx3 hcopied3
          hrest3) fun h => absurd (by omega) h
  exact copy 48 0 _ _ _ _ rfl hg1 h1 hax1 hcx1 (fun a ha => absurd ha (Nat.not_lt_zero a))
    fun _ _ => rfl

/-- `.LadvanceSlot` in a call with tables. -/
theorem advanceSlot_exec (hQ : HasAt P advanceSlotSubroutine b) (h : Setup p q w R g m B T S k)
    {σ : BitVec 64} (hr : g.get64 .rdx = σ) (hle : (qwordAt B 788679).toNat ≤ σ.toNat)
    (hk : 8 * (k + 1) ≤ S.length) (hra : qwordAt S k = ra.toBitVec)
    (done : ∀ g' f' m' B', Keeps [.rax, .rcx, .r8, .r9, .r10, .rsp] g g' →
      Setup p q w R g' m' B' T S (k + 1) →
      ((σ = qwordAt B 788679 ∧ B' = B) ∨ (0 < σ.toNat - (qwordAt B 788679).toNat ∧
        Advanced B B' σ (σ.toNat - (qwordAt B 788679).toNat))) →
      Runs ⟨stateOf s g' f' m', ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ :=
  advanceSlot_state hQ h.state hr hle hk hra fun g' f' m' B' hg h' hcase =>
    done g' f' m' B' hg (h'.tables ((hg .rsi (by decide)).trans h.rsi) h.tableLength h.tableLe)
      hcase

end

end GoldilocksAsm
