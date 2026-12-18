module

public import GoldilocksAsm.Common.Ac.Subroutines.Blocks

/-! # The subroutines that admit a vote to a pool

The execution of `.LpoolCounted` and `.LadmitVote` (`Common/Ac/Program.lean`) in kraken's semantics,
in any program that has them. The first says whether a pool of votes holds a vote, or two votes of
its validator with different heads (`PoolCounted`). The second puts a vote after those of the pool
of its slot when the pool does not count it and has room (`Admits`, `admittedBytes`). Both are
stated on the quadwords of the concrete state. Nothing in this file defines how an instruction
executes. -/

public section

namespace GoldilocksAsm

open Kraken (WellFormedLayout)
open Std.ExtHashMap

/-! ## What the subroutines compute -/

/-- The pool at the quadword `a` of a concrete state holds a vote with the `val` `v` and the head
`hd`. -/
@[expose] def PoolHolds (B : List UInt8) (a : Nat) (v hd : BitVec 64) : Prop :=
  ∃ i, i < (qwordAt B a).toNat ∧ qwordAt B (a + 1 + 3 * i) = v ∧
    qwordAt B (a + 1 + 3 * i + 1) = hd

/-- The pool at the quadword `a` of a concrete state holds two votes with the `val` `v` whose heads
differ. -/
@[expose] def PoolTwo (B : List UInt8) (a : Nat) (v : BitVec 64) : Prop :=
  ∃ i j, i < (qwordAt B a).toNat ∧ j < (qwordAt B a).toNat ∧ qwordAt B (a + 1 + 3 * i) = v ∧
    qwordAt B (a + 1 + 3 * j) = v ∧ qwordAt B (a + 1 + 3 * i + 1) ≠ qwordAt B (a + 1 + 3 * j + 1)

/-- What `.LpoolCounted` tests: the pool holds the vote, or two votes of its validator. -/
@[expose] def PoolCounted (B : List UInt8) (a : Nat) (v hd : BitVec 64) : Prop :=
  PoolHolds B a v hd ∨ PoolTwo B a v

/-- The quadword of the pool a vote of the slot `σ` enters, if the concrete state has that pool:
the pool of the slot `m`, or that of the slot `m − 1`. -/
@[expose] def admitPool (B : List UInt8) (σ : BitVec 64) : Option Nat :=
  if σ = qwordAt B 788679 then some 788729
  else if σ.toNat + 1 = (qwordAt B 788679).toNat then some 788680
  else none

/-- The concrete state with one more vote, received at `t`, after those of the pool at the quadword
`a`. -/
@[expose] def admittedBytes (B : List UInt8) (a : Nat) (v hd t : BitVec 64) : List UInt8 :=
  setQword (setQword (setQword (setQword B (a + (1 + 3 * (qwordAt B a).toNat)) v)
    (a + (2 + 3 * (qwordAt B a).toNat)) hd) (a + (3 + 3 * (qwordAt B a).toNat)) t) a
    (BitVec.ofNat 64 ((qwordAt B a).toNat + 1))

/-- What `.LadmitVote` leaves, for a vote with the `val` `v` and the head `hd` of the slot `σ`
received at `t`: the concrete state `B'` and the value `r` of `rax`. A vote of another slot than `m`
and `m − 1`, and one its pool counts already, change nothing; one that should enter a full pool
changes nothing and gives 0; else the vote is after those of its pool. -/
@[expose] def Admits (B B' : List UInt8) (v hd t σ r : BitVec 64) : Prop :=
  (admitPool B σ = none ∧ B' = B ∧ r = 1#64) ∨
    ∃ a, admitPool B σ = some a ∧
      ((PoolCounted B a v hd ∧ B' = B ∧ r = 1#64) ∨
        (¬ PoolCounted B a v hd ∧ 16 ≤ (qwordAt B a).toNat ∧ B' = B ∧ r = 0#64) ∨
        (¬ PoolCounted B a v hd ∧ (qwordAt B a).toNat < 16 ∧
          B' = admittedBytes B a v hd t ∧ r = 1#64))

-- The places of the current slot and of the two pools.
example : acAt = 788679 ∧ poolAt 0 = 788680 ∧ poolAt 1 = 788729 ∧ voteQwords = 3 ∧
    voteCapacity = 16 := ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem one_toNat : (1#64 : BitVec 64).toNat = 1 := rfl

private theorem admitPool_before {B : List UInt8} {σ : BitVec 64} (h : σ ≠ qwordAt B 788679)
    (hc : ¬ 2 ^ 64 ≤ σ.toNat + (1#64 : BitVec 64).toNat) (he : σ + 1#64 = qwordAt B 788679) :
    admitPool B σ = some 788680 := by
  rw [one_toNat] at hc
  have e := congrArg BitVec.toNat he
  rw [BitVec.toNat_add, one_toNat, Nat.mod_eq_of_lt (by omega)] at e
  unfold admitPool
  rw [ite_eq_right h, ite_eq_left e]

private theorem admitPool_carry {B : List UInt8} {σ : BitVec 64} (h : σ ≠ qwordAt B 788679)
    (hc : 2 ^ 64 ≤ σ.toNat + (1#64 : BitVec 64).toNat) : admitPool B σ = none := by
  rw [one_toNat] at hc
  have := (qwordAt B 788679).isLt
  unfold admitPool
  rw [ite_eq_right h, ite_eq_right (by omega)]

private theorem admitPool_other {B : List UInt8} {σ : BitVec 64} (h : σ ≠ qwordAt B 788679)
    (hc : ¬ 2 ^ 64 ≤ σ.toNat + (1#64 : BitVec 64).toNat) (he : σ + 1#64 ≠ qwordAt B 788679) :
    admitPool B σ = none := by
  rw [one_toNat] at hc
  unfold admitPool
  rw [ite_eq_right h, ite_eq_right]
  intro e
  refine he (BitVec.eq_of_toNat_eq ?_)
  rw [BitVec.toNat_add, one_toNat, Nat.mod_eq_of_lt (by omega)]
  exact e

/-- The displacement `8 * c` and the index `i` from a pointer to the quadword `a`. -/
private theorem addr_item {x y p : BitVec 64} {d : Int64} {a c i : Nat}
    (h : x = p + BitVec.ofNat 64 (8 * a)) (hy : y = BitVec.ofNat 64 i)
    (hd : d.toBitVec = BitVec.ofNat 64 (8 * c)) :
    x + y * 8#64 + d.toBitVec = p + BitVec.ofNat 64 (8 * (a + (c + i))) :=
  (addr_index (b := c) rfl hy hd).trans (by rw [h, add_qwords])

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {b bc : Nat}
  {s : MachineData} {f : StatusFlags} {p w : BitVec 64} {R : Mem 64 → Prop} {g : Reg64s}
  {m : Mem 64} {B S : List UInt8} {k : Nat} {ra : Int64}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

/-- The registers `.LpoolCounted` writes. -/
@[expose] def countRegs : List Reg64 := [.rax, .r8, .r9, .r10, .r11]

/-- **`.LpoolCounted`**: `rax` says whether the pool at the quadword `a`, to which `r11` points,
counts the vote with the `val` in `rdx` and the head in `rcx`. -/
theorem poolCounted_exec (hQ : HasAt P poolCounted b) (h : StateSetup p w R g m B S k)
    {a : Nat} {v hd : BitVec 64} (ha : a + 49 ≤ 788864) (hN : (qwordAt B a).toNat ≤ 16)
    (hdx : g.get64 .rdx = v) (hcx : g.get64 .rcx = hd)
    (h11 : g.get64 .r11 = p + BitVec.ofNat 64 (8 * a))
    (hk : 8 * (k + 1) ≤ S.length) (hra : qwordAt S k = ra.toBitVec)
    (done : ∀ g' f', Keeps (.rsp :: countRegs) g g' → StateSetup p w R g' m B S (k + 1) →
      ((PoolCounted B a v hd ∧ g'.get64 .rax = 1#64) ∨
        (¬ PoolCounted B a v hd ∧ g'.get64 .rax = 0#64)) →
      Runs ⟨stateOf s g' f' m, ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have hBl := h.stateLength
  -- The return.
  have fin : ∀ g' f', Keeps countRegs g g' →
      ((PoolCounted B a v hd ∧ g'.get64 .rax = 1#64) ∨
        (¬ PoolCounted B a v hd ∧ g'.get64 .rax = 0#64)) →
      Runs ⟨stateOf s g' f' m, (exe).addrOf (b + 25)⟩ := fun g' f' hg hr =>
    label_step (hQ.code 25 _ rfl) (return_state (hQ.code 26 _ rfl) (h.keeps hg (by decide)) hk hra
      fun h' => done _ _ ((hg.mono (by decide)).set (by decide) _) h'
        (by rw [get64_set64_ne _ _ (by decide)]; exact hr))
  -- The pool counts the vote.
  have yes : ∀ g' f', Keeps countRegs g g' → PoolCounted B a v hd →
      Runs ⟨stateOf s g' f' m, (exe).addrOf (b + 23)⟩ := fun g' f' hg hc =>
    label_step (hQ.code 23 _ rfl) (const_step (hQ.code 24 _ rfl) (c := 1#64) rfl
      (fin _ _ (hg.set (by decide) _) (.inl ⟨hc, get64_set64_self _ _ _⟩)))
  -- The loop over the votes: `i` are done, `e` are left.
  have loop : ∀ e i g' f' (x9 x10 : BitVec 64), i + e = (qwordAt B a).toNat →
      Keeps countRegs g g' → g'.get64 .rax = 0#64 → g'.get64 .r8 = BitVec.ofNat 64 e →
      g'.get64 .r11 = p + BitVec.ofNat 64 (8 * (a + 1 + 3 * i)) →
      g'.get64 .r9 = x9 → g'.get64 .r10 = x10 →
      (∀ j, j < i → qwordAt B (a + 1 + 3 * j) = v → qwordAt B (a + 1 + 3 * j + 1) ≠ hd) →
      ((x9 = 0#64 ∧ ∀ j, j < i → qwordAt B (a + 1 + 3 * j) ≠ v) ∨
        (x9 ≠ 0#64 ∧ (∃ j, j < i ∧ qwordAt B (a + 1 + 3 * j) = v) ∧
          ∀ j, j < i → qwordAt B (a + 1 + 3 * j) = v → qwordAt B (a + 1 + 3 * j + 1) = x10)) →
      Runs ⟨stateOf s g' f' m, (exe).addrOf (b + 5)⟩ := by
    intro e
    induction e with
    | zero =>
      intro i g' f' x9 x10 hi hg hax h8 hp11 h9 h10 hno hseen
      refine label_step (hQ.code 5 _ rfl) (test_step (hQ.code 6 _ rfl) h8 fun f hz =>
        jz_step _ (hQ.code 7 _ rfl) (hQ.label _ 25 rfl) hz (fun _ => ?_) fun hne => absurd rfl hne)
      refine fin _ _ hg (.inr ⟨fun hc => ?_, hax⟩)
      rcases hc with ⟨j, hj, e1, e2⟩ | ⟨j, j', hj, hj', e1, e2, hne⟩
      · exact hno j (by omega) e1 e2
      · rcases hseen with h0 | h1
        · exact h0.2 j (by omega) e1
        · exact hne ((h1.2.2 j (by omega) e1).trans (h1.2.2 j' (by omega) e2).symm)
    | succ e ih =>
      intro i g' f' x9 x10 hi hg hax h8 hp11 h9 h10 hno hseen
      have h' := h.keeps hg (by decide)
      have hdx' := (hg .rdx (by decide)).trans hdx
      have hcx' := (hg .rcx (by decide)).trans hcx
      have hiN : i < (qwordAt B a).toNat := by omega
      refine label_step (hQ.code 5 _ rfl) (test_step (hQ.code 6 _ rfl) h8 fun f hz =>
        jz_step _ (hQ.code 7 _ rfl) (hQ.label _ 25 rfl) hz (fun e0 => ?_) fun _ => ?_)
      · have := congrArg BitVec.toNat e0
        rw [toNat_small (by omega)] at this
        exact absurd this (Nat.succ_ne_zero e)
      -- The next vote.
      have next : ∀ g3 f3 (y9 y10 : BitVec 64), Keeps [.r9, .r10] g' g3 → g3.get64 .r9 = y9 →
          g3.get64 .r10 = y10 →
          (∀ j, j < i + 1 → qwordAt B (a + 1 + 3 * j) = v →
            qwordAt B (a + 1 + 3 * j + 1) ≠ hd) →
          ((y9 = 0#64 ∧ ∀ j, j < i + 1 → qwordAt B (a + 1 + 3 * j) ≠ v) ∨
            (y9 ≠ 0#64 ∧ (∃ j, j < i + 1 ∧ qwordAt B (a + 1 + 3 * j) = v) ∧
              ∀ j, j < i + 1 → qwordAt B (a + 1 + 3 * j) = v →
                qwordAt B (a + 1 + 3 * j + 1) = y10)) →
          Runs ⟨stateOf s g3 f3 m, (exe).addrOf (b + 19)⟩ := by
        intro g3 f3 y9 y10 hg3 hy9 hy10 hno3 hseen3
        refine label_step (hQ.code 19 _ rfl) (dec_step (hQ.code 20 _ rfl) (v := BitVec.ofNat 64 e)
          (by rw [hg3 .r8 (by decide), h8, ← ofNat_succ e]; exact BitVec.add_sub_cancel _ _)
          fun f _ => add_const_step (hQ.code 21 _ rfl)
            (w := p + BitVec.ofNat 64 (8 * (a + 1 + 3 * (i + 1)))) ?_ fun f =>
            jump_step _ (hQ.code 22 _ rfl) (hQ.label _ 5 rfl) ?_)
        · rw [get64_set64_ne _ _ (by decide), hg3 .r11 (by decide),
            show a + 1 + 3 * (i + 1) = a + 1 + 3 * i + 3 by omega]
          exact addr_add hp11 rfl
        · exact ih (i + 1) _ _ y9 y10 (by omega)
            (((hg.trans (hg3.mono (by decide))).set (by decide) _).set (by decide) _)
            ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
              ((hg3 .rax (by decide)).trans hax)))
            ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
            (get64_set64_self _ _ _)
            ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hy9))
            ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hy10))
            hno3 hseen3
      refine compare_step (hQ.code 8 _ rfl)
        (reads_mem (a + 1 + 3 * i) h'.mem (by omega) h'.stateLe
          (addr_add (a := a + 1 + 3 * i) (b := 0) hp11 rfl) rfl)
        (reads_reg hdx') fun f hz _ => jnz_step _ (hQ.code 9 _ rfl) (hQ.label _ 19 rfl) hz
          (fun hne => ?_) fun heq => ?_
      · -- A vote of another validator.
        refine next _ _ x9 x10 (Keeps.refl _ _) h9 h10 (fun j hj e1 => ?_) ?_
        · by_cases ej : j = i
          · rw [ej] at e1; exact absurd e1 hne
          · exact hno j (by omega) e1
        · rcases hseen with h0 | h1
          · refine .inl ⟨h0.1, fun j hj => ?_⟩
            by_cases ej : j = i
            · rw [ej]; exact hne
            · exact h0.2 j (by omega)
          · obtain ⟨j0, hj0, e0⟩ := h1.2.1
            refine .inr ⟨h1.1, ⟨j0, by omega, e0⟩, fun j hj e1 => ?_⟩
            by_cases ej : j = i
            · rw [ej] at e1; exact absurd e1 hne
            · exact h1.2.2 j (by omega) e1
      -- A vote of the validator: the first one, or one with the head of the first.
      have first : ∀ f4, qwordAt B (a + 1 + 3 * i + 1) ≠ hd →
          (∀ j, j < i → qwordAt B (a + 1 + 3 * j) = v →
            qwordAt B (a + 1 + 3 * j + 1) = qwordAt B (a + 1 + 3 * i + 1)) →
          Runs ⟨stateOf s g' f4 m, (exe).addrOf (b + 16)⟩ := by
        intro f4 hnh hsame
        refine label_step (hQ.code 16 _ rfl) (const_step (hQ.code 17 _ rfl) (c := 1#64) rfl
          (mov_step (hQ.code 18 _ rfl) (reads_mem (a + 1 + 3 * i + 1) h'.mem (by omega) h'.stateLe
            (addr_add (a := a + 1 + 3 * i) (b := 1)
              ((get64_set64_ne _ _ (by decide)).trans hp11) rfl) rfl) ?_))
        refine next _ _ 1#64 (qwordAt B (a + 1 + 3 * i + 1)) (by keeps_set)
          ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
          (get64_set64_self _ _ _) (fun j hj e1 => ?_)
          (.inr ⟨by decide, ⟨i, Nat.lt_succ_self i, heq⟩, fun j hj e1 => ?_⟩)
        · by_cases ej : j = i
          · rw [ej]; exact hnh
          · exact hno j (by omega) e1
        · by_cases ej : j = i
          · rw [ej]
          · exact hsame j (by omega) e1
      refine compare_step (hQ.code 10 _ rfl)
        (reads_mem (a + 1 + 3 * i + 1) h'.mem (by omega) h'.stateLe
          (addr_add (a := a + 1 + 3 * i) (b := 1) hp11 rfl) rfl)
        (reads_reg hcx') fun f hz _ => jz_step _ (hQ.code 11 _ rfl) (hQ.label _ 23 rfl) hz
          (fun hh => yes _ _ hg (.inl ⟨i, hiN, heq, hh⟩)) fun hnh => ?_
      refine test_step (hQ.code 12 _ rfl) h9 fun f hz =>
        jz_step _ (hQ.code 13 _ rfl) (hQ.label _ 16 rfl) hz (fun h0 => ?_) fun hn0 => ?_
      · refine first _ hnh fun j hj e1 => ?_
        rcases hseen with h2 | h2
        · exact absurd e1 (h2.2 j hj)
        · exact absurd h0 h2.1
      refine compare_step (hQ.code 14 _ rfl)
        (reads_mem (a + 1 + 3 * i + 1) h'.mem (by omega) h'.stateLe
          (addr_add (a := a + 1 + 3 * i) (b := 1) hp11 rfl) rfl)
        (reads_reg h10) fun f hz _ => jnz_step _ (hQ.code 15 _ rfl) (hQ.label _ 23 rfl) hz
          (fun hne => ?_) fun he => ?_
      · rcases hseen with h2 | h2
        · exact absurd h2.1 hn0
        · obtain ⟨j0, hj0, e0⟩ := h2.2.1
          exact yes _ _ hg (.inr ⟨i, j0, hiN, by omega, heq, e0,
            fun hh => hne (hh.trans (h2.2.2 j0 hj0 e0))⟩)
      · refine first _ hnh fun j hj e1 => ?_
        rcases hseen with h2 | h2
        · exact absurd h2.1 hn0
        · exact (h2.2.2 j hj e1).trans he.symm
  -- The start.
  refine label_step (hQ.code 0 _ rfl) (clear_step (hQ.code 1 _ rfl) fun f =>
    clear_step (hQ.code 2 _ rfl) fun f => mov_step (hQ.code 3 _ rfl)
      (reads_mem a h.mem (by omega) h.stateLe (addr_add (a := a) (b := 0)
        ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h11)) rfl)
        (BitVec.eq_of_toNat_eq (toNat_small (qwordAt B a).isLt)).symm)
      (add_const_step (hQ.code 4 _ rfl) (w := p + BitVec.ofNat 64 (8 * (a + 1 + 3 * 0)))
        (by
          rw [get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide),
            get64_set64_ne _ _ (by decide)]
          exact addr_add (a := a) (b := 1) h11 rfl) fun f => ?_))
  exact loop _ 0 _ _ 0#64 (g.get64 .r10) (Nat.zero_add _) (by unfold countRegs; keeps_set)
    (by reg_read) ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
    (get64_set64_self _ _ _) (by reg_read) (by reg_read)
    (fun j hj => absurd hj (Nat.not_lt_zero j))
    (.inl ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩)

/-- The registers `.LadmitVote` writes and those it keeps on the stack. -/
private abbrev admitRegs : List Reg64 := .rbx :: .r12 :: .rsp :: countRegs

set_option maxHeartbeats 1000000 in
/-- **`.LadmitVote`**: the vote with the `val` in `rdx` and the head in `rcx`, of the slot in `r9`
and received at the time in `r8`, enters the pool of its slot as `Admits` says. -/
theorem admitVote_exec (hQ : HasAt P admitVote b) (hC : HasAt P poolCounted bc)
    (h : StateSetup p w R g m B S (k + 3))
    (hN0 : (qwordAt B 788680).toNat ≤ 16) (hN1 : (qwordAt B 788729).toNat ≤ 16)
    {v hd t σ : BitVec 64} (hdx : g.get64 .rdx = v) (hcx : g.get64 .rcx = hd)
    (h8 : g.get64 .r8 = t) (h9 : g.get64 .r9 = σ)
    (hk : 8 * (k + 4) ≤ S.length) (hra : qwordAt S (k + 3) = ra.toBitVec)
    (done : ∀ g' f' m' B' S', Keeps (.rsp :: countRegs) g g' →
      StateSetup p w R g' m' B' S' (k + 4) → SameAbove (k + 3) S S' →
      Admits B B' v hd t σ (g'.get64 .rax) → Runs ⟨stateOf s g' f' m', ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have hBl := h.stateLength
  -- The vote is of no slot the concrete state has a pool of.
  have out : ∀ g1 f1, Keeps countRegs g g1 → g1.get64 .rax = 1#64 → admitPool B σ = none →
      Runs ⟨stateOf s g1 f1 m, (exe).addrOf (b + 33)⟩ := fun g1 f1 hg1 hax hnone =>
    label_step (hQ.code 33 _ rfl) (return_state (hQ.code 34 _ rfl) (h.keeps hg1 (by decide))
      (by omega) hra fun h'' => done _ _ _ B S ((hg1.mono (by decide)).set (by decide) _) h''
        (SameAbove.refl _ _) (.inl ⟨hnone, rfl, (get64_set64_ne _ _ (by decide)).trans hax⟩))
  -- The vote is of the slot of the pool at the quadword `a`.
  have pool : ∀ a g1 f1, a = 788680 ∨ a = 788729 → admitPool B σ = some a →
      Keeps countRegs g g1 → g1.get64 .rax = 1#64 →
      g1.get64 .r11 = p + BitVec.ofNat 64 (8 * a) → g1.get64 .r8 = t →
      Runs ⟨stateOf s g1 f1 m, (exe).addrOf (b + 10)⟩ := by
    intro a g1 f1 ha hpool hg1 hax1 h111 h81
    have haN : (qwordAt B a).toNat ≤ 16 := by rcases ha with e | e <;> rw [e] <;> assumption
    have ha49 : a + 49 ≤ 788864 := by omega
    have h1 := h.keeps hg1 (by decide)
    refine label_step (hQ.code 10 _ rfl) (push_step (hQ.code 11 _ rfl) h1.stack (k := k + 2)
      (by omega) h1.stackLength h1.rsp (v := g.get64 .rbx) (hg1 .rbx (by decide))
      fun m2 hm2 => ?_)
    have h2 := (h1.setStack hm2 (length_setQword _ (by omega))).move (k + 2)
    refine push_step (hQ.code 12 _ rfl) h2.stack (k := k + 1) (by qword_bound) h2.stackLength
      h2.rsp (v := g.get64 .r12) ((get64_set64_ne _ _ (by decide)).trans (hg1 .r12 (by decide)))
      fun m3 hm3 => ?_
    have h3 := (h2.setStack hm3 (length_setQword _ (by qword_bound))).move (k + 1)
    have hS2 : SameAbove (k + 3) S (setQword (setQword S (k + 2) (g.get64 .rbx)) (k + 1)
        (g.get64 .r12)) :=
      (SameAbove.set _ (by omega) (by omega)).trans (SameAbove.set _ (by qword_bound) (by omega))
    have saved : qwordAt (setQword (setQword S (k + 2) (g.get64 .rbx)) (k + 1) (g.get64 .r12))
        (k + 2) = g.get64 .rbx ∧
        qwordAt (setQword (setQword S (k + 2) (g.get64 .rbx)) (k + 1) (g.get64 .r12))
        (k + 1) = g.get64 .r12 := by
      refine ⟨?_, ?_⟩ <;>
        repeat first
          | rw [qwordAt_setQword_self _ (by qword_bound)]
          | rw [qwordAt_setQword_ne _ (by qword_bound) (by omega)]
    generalize setQword (setQword S (k + 2) (g.get64 .rbx)) (k + 1) (g.get64 .r12) = S2
      at h3 hS2 saved
    obtain ⟨sv1, sv2⟩ := saved
    have hS2l := hS2.1
    refine mov_step (hQ.code 13 _ rfl) (reads_reg ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans h81))) (mov_step (hQ.code 14 _ rfl)
      (reads_reg ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
        ((get64_set64_ne _ _ (by decide)).trans h111)))) ?_)
    have hg4 : Keeps admitRegs g ((((g1.set64 .rsp (w + BitVec.ofNat 64 (8 * (k + 2)))).set64 .rsp
        (w + BitVec.ofNat 64 (8 * (k + 1)))).set64 .rbx t).set64 .r12
        (p + BitVec.ofNat 64 (8 * a))) :=
      ((((hg1.mono (by decide)).set (by decide) _).set (by decide) _).set (by decide) _).set
        (by decide) _
    have h4 := h3.regs (g' := (((g1.set64 .rsp (w + BitVec.ofNat 64 (8 * (k + 2)))).set64 .rsp
        (w + BitVec.ofNat 64 (8 * (k + 1)))).set64 .rbx t).set64 .r12
        (p + BitVec.ofNat 64 (8 * a))) (by reg_read) (by reg_read)
    have facts : ((((g1.set64 .rsp (w + BitVec.ofNat 64 (8 * (k + 2)))).set64 .rsp
        (w + BitVec.ofNat 64 (8 * (k + 1)))).set64 .rbx t).set64 .r12
        (p + BitVec.ofNat 64 (8 * a))).get64 .rbx = t ∧
        ((((g1.set64 .rsp (w + BitVec.ofNat 64 (8 * (k + 2)))).set64 .rsp
        (w + BitVec.ofNat 64 (8 * (k + 1)))).set64 .rbx t).set64 .r12
        (p + BitVec.ofNat 64 (8 * a))).get64 .r12 = p + BitVec.ofNat 64 (8 * a) ∧
        ((((g1.set64 .rsp (w + BitVec.ofNat 64 (8 * (k + 2)))).set64 .rsp
        (w + BitVec.ofNat 64 (8 * (k + 1)))).set64 .rbx t).set64 .r12
        (p + BitVec.ofNat 64 (8 * a))).get64 .r11 = p + BitVec.ofNat 64 (8 * a) := by
      refine ⟨by reg_read, by reg_read, ?_⟩
      rw [get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide),
        get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide)]
      exact h111
    generalize (((g1.set64 .rsp (w + BitVec.ofNat 64 (8 * (k + 2)))).set64 .rsp
        (w + BitVec.ofNat 64 (8 * (k + 1)))).set64 .rbx t).set64 .r12
        (p + BitVec.ofNat 64 (8 * a)) = g4 at hg4 h4 facts ⊢
    obtain ⟨hbx4, h124, h114⟩ := facts
    have hdx4 := (hg4 .rdx (by decide)).trans hdx
    have hcx4 := (hg4 .rcx (by decide)).trans hcx
    -- The end: the two registers come back from the stack.
    have fin : ∀ g6 f6 m6 B6 S6, Keeps admitRegs g g6 → StateSetup p w R g6 m6 B6 S6 (k + 1) →
        SameAbove (k + 1) S2 S6 → Admits B B6 v hd t σ (g6.get64 .rax) →
        Runs ⟨stateOf s g6 f6 m6, (exe).addrOf (b + 30)⟩ := by
      intro g6 f6 m6 B6 S6 hg6 h6 hS6 hA
      have hS6l := hS6.1
      refine label_step (hQ.code 30 _ rfl) (pop_step (hQ.code 31 _ rfl) h6.stack (k := k + 1)
        (by omega) h6.stackLength h6.rsp ((hS6.2 _ (Nat.le_refl _)).trans sv2) ?_)
      have hp1 := (h6.move (k + 2)).regs
        (g' := (g6.set64 .rsp (w + BitVec.ofNat 64 (8 * (k + 1 + 1)))).set64 .r12 (g.get64 .r12))
        (get64_set64_ne _ _ (by decide)) (get64_set64_ne _ _ (by decide))
      refine pop_step (hQ.code 32 _ rfl) hp1.stack (k := k + 2) (by omega) hp1.stackLength
        hp1.rsp ((hS6.2 _ (by omega)).trans sv1) ?_
      have hp2 := (hp1.move (k + 3)).regs
        (g' := (((g6.set64 .rsp (w + BitVec.ofNat 64 (8 * (k + 1 + 1)))).set64 .r12
          (g.get64 .r12)).set64 .rsp (w + BitVec.ofNat 64 (8 * (k + 2 + 1)))).set64 .rbx
          (g.get64 .rbx))
        (get64_set64_ne _ _ (by decide)) (get64_set64_ne _ _ (by decide))
      refine label_step (hQ.code 33 _ rfl) (return_state (hQ.code 34 _ rfl) hp2 (by omega)
        (((hS6.2 _ (by omega)).trans (hS2.2 _ (Nat.le_refl _))).trans hra) fun h'' => ?_)
      refine done _ _ _ _ _ ?_ h'' (hS2.trans (hS6.mono (by omega))) ?_
      · refine (Keeps.restore (Keeps.restore ((((((hg6.set (by decide) _).set (by decide) _).set
          (by decide) _).set (by decide) _).set (by decide) _) : Keeps admitRegs g _) ?_) ?_) <;>
          repeat (first | rw [get64_set64_self] | rw [get64_set64_ne _ _ (by decide)])
      · rw [get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide),
          get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide),
          get64_set64_ne _ _ (by decide)]
        exact hA
    refine call_state _ (hQ.code 15 _ rfl) (hC.label _ 0 rfl) h4 (by omega)
      fun m5 S5 h5 hS5 hra5 => poolCounted_exec hC h5 ha49 haN
        ((get64_set64_ne _ _ (by decide)).trans hdx4) ((get64_set64_ne _ _ (by decide)).trans hcx4)
        ((get64_set64_ne _ _ (by decide)).trans h114) (by rw [hS5.1]; omega) hra5
        fun g6 f6 hg6 h6 hr => ?_
    have hg46 : Keeps (.rsp :: countRegs) g4 g6 :=
      ((Keeps.refl _ g4).set (by decide) _).trans hg6
    have hg06 : Keeps admitRegs g g6 := hg4.trans (hg46.mono (by decide))
    have hS5l := hS5.1
    refine test_step (hQ.code 16 _ rfl) (v := g6.get64 .rax) rfl fun f hz =>
      jnz_step _ (hQ.code 17 _ rfl) (hQ.label _ 30 rfl) hz (fun hne => ?_) fun h0 => ?_
    · rcases hr with hc | hc
      · exact fin _ _ _ _ _ hg06 h6 hS5 (.inr ⟨a, hpool, .inl ⟨hc.1, rfl, hc.2⟩⟩)
      · exact absurd hc.2 hne
    have hnc : ¬ PoolCounted B a v hd := fun hc =>
      hr.elim (fun x => absurd (x.2.symm.trans h0) (by decide)) fun x => x.1 hc
    obtain ⟨N, hNe⟩ : ∃ N, (qwordAt B a).toNat = N := ⟨_, rfl⟩
    have hq : qwordAt B a = BitVec.ofNat 64 N := by
      rw [← hNe]; exact (BitVec.eq_of_toNat_eq (toNat_small (qwordAt B a).isLt)).symm
    have h126 := (hg46 .r12 (by decide)).trans h124
    refine mov_step (hQ.code 18 _ rfl) (reads_mem a h6.mem (by omega) h6.stateLe
      (addr_add (a := a) (b := 0) h126 rfl) hq) (cmp_const_step (hQ.code 19 _ rfl)
      (w := BitVec.ofNat 64 N) (get64_set64_self _ _ _) (c := 16#64) rfl fun f _ hcf =>
      jae_step _ (hQ.code 20 _ rfl) (hQ.label _ 30 rfl) hcf (fun hge => ?_) fun hlt => ?_)
    · -- The pool is full.
      rw [toNat_small (by omega)] at hge
      have h16 : (16#64 : BitVec 64).toNat = 16 := rfl
      exact fin _ _ _ _ _ (hg06.set (by decide) _)
        (h6.keeps (l := [.r9]) (by keeps_set) (by decide)) hS5
        (.inr ⟨a, hpool, .inr (.inl ⟨hnc, by omega, rfl,
          (get64_set64_ne _ _ (by decide)).trans h0⟩)⟩)
    rw [toNat_small (by omega)] at hlt
    have hN16 : N < 16 := hlt
    refine mov_step (hQ.code 21 _ rfl) (reads_reg (get64_set64_self _ _ _))
      (add_step (hQ.code 22 _ rfl) (v := BitVec.ofNat 64 (2 * N)) ?_ fun f =>
        add_step (hQ.code 23 _ rfl) (v := BitVec.ofNat 64 (3 * N)) ?_ fun f => ?_)
    · rw [get64_set64_self, ← BitVec.ofNat_add]; congr 1; omega
    · rw [get64_set64_self, get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide),
        get64_set64_self, ← BitVec.ofNat_add]
      congr 1; omega
    have hg67 : Keeps [.r8, .r9] g6 ((((g6.set64 .r9 (BitVec.ofNat 64 N)).set64 .r8
        (BitVec.ofNat 64 N)).set64 .r8 (BitVec.ofNat 64 (2 * N))).set64 .r8
        (BitVec.ofNat 64 (3 * N))) := by keeps_set
    have facts : ((((g6.set64 .r9 (BitVec.ofNat 64 N)).set64 .r8
        (BitVec.ofNat 64 N)).set64 .r8 (BitVec.ofNat 64 (2 * N))).set64 .r8
        (BitVec.ofNat 64 (3 * N))).get64 .r8 = BitVec.ofNat 64 (3 * N) ∧
        ((((g6.set64 .r9 (BitVec.ofNat 64 N)).set64 .r8
        (BitVec.ofNat 64 N)).set64 .r8 (BitVec.ofNat 64 (2 * N))).set64 .r8
        (BitVec.ofNat 64 (3 * N))).get64 .r9 = BitVec.ofNat 64 N :=
      ⟨by reg_read, by reg_read⟩
    generalize (((g6.set64 .r9 (BitVec.ofNat 64 N)).set64 .r8
        (BitVec.ofNat 64 N)).set64 .r8 (BitVec.ofNat 64 (2 * N))).set64 .r8
        (BitVec.ofNat 64 (3 * N)) = g7 at hg67 facts ⊢
    obtain ⟨h87, h97⟩ := facts
    have h7 := h6.keeps hg67 (by decide)
    have hg07 : Keeps admitRegs g g7 := hg06.trans (hg67.mono (by decide))
    have h127 := (hg67 .r12 (by decide)).trans h126
    have hdx7 := (hg07 .rdx (by decide)).trans hdx
    have hcx7 := (hg07 .rcx (by decide)).trans hcx
    have hbx7 := (hg67 .rbx (by decide)).trans ((hg46 .rbx (by decide)).trans hbx4)
    refine store_index_step (a + (1 + 3 * N)) (hQ.code 24 _ rfl) h7.mem (by omega) h7.stateLe
      (addr_item h127 h87 rfl) hdx7 fun m8 hm8 => ?_
    have h8' := h7.setState hm8 (length_setQword _ (by omega))
    have hl8 := h8'.stateLength
    refine store_index_step (a + (2 + 3 * N)) (hQ.code 25 _ rfl) h8'.mem (by omega) h8'.stateLe
      (addr_item h127 h87 rfl) hcx7 fun m9 hm9 => ?_
    have h9' := h8'.setState hm9 (length_setQword _ (by omega))
    have hl9 := h9'.stateLength
    refine store_index_step (a + (3 + 3 * N)) (hQ.code 26 _ rfl) h9'.mem (by omega) h9'.stateLe
      (addr_item h127 h87 rfl) hbx7 fun m10 hm10 => ?_
    have h10' := h9'.setState hm10 (length_setQword _ (by omega))
    have hl10 := h10'.stateLength
    refine inc_step (hQ.code 27 _ rfl) (v := BitVec.ofNat 64 (N + 1))
      (by rw [h97]; exact ofNat_succ N) fun f => ?_
    have h11' := h10'.keeps (l := [.r9]) (g' := g7.set64 .r9 (BitVec.ofNat 64 (N + 1)))
      (by keeps_set) (by decide)
    refine store_step a (hQ.code 28 _ rfl) h11'.mem (by omega) h11'.stateLe
      (addr_add (a := a) (b := 0) ((get64_set64_ne _ _ (by decide)).trans h127) rfl)
      (get64_set64_self _ _ _) fun m12 hm12 => ?_
    have h12' := h11'.setState hm12 (length_setQword _ (by omega))
    refine const_step (hQ.code 29 _ rfl) (c := 1#64) rfl ?_
    refine fin _ _ _ _ _ ((hg07.set (by decide) _).set (by decide) _)
      (h12'.keeps (l := [.rax]) (by keeps_set) (by decide)) hS5
      (.inr ⟨a, hpool, .inr (.inr ⟨hnc, by omega, ?_, get64_set64_self _ _ _⟩)⟩)
    subst hNe
    rfl
  -- The start: the pool of the slot of the vote.
  refine label_step (hQ.code 0 _ rfl) (const_step (hQ.code 1 _ rfl) (c := 1#64) rfl
    (lea_step (hQ.code 2 _ rfl) (v := p + BitVec.ofNat 64 (8 * 788729))
      (addr_of ((get64_set64_ne _ _ (by decide)).trans h.rdi) rfl) ?_))
  have h0 := h.keeps (l := [.rax, .r11])
    (g' := (g.set64 .rax 1#64).set64 .r11 (p + BitVec.ofNat 64 (8 * 788729))) (by keeps_set)
    (by decide)
  refine compare_step (hQ.code 3 _ rfl) (reads_reg (v := σ) (by reg_read; exact h9))
    (reads_mem 788679 h0.mem (by omega) h0.stateLe (addr_of h0.rdi rfl) rfl) fun f hz _ =>
    jz_step _ (hQ.code 4 _ rfl) (hQ.label _ 10 rfl) hz (fun he => ?_) fun hne => ?_
  · exact pool 788729 _ _ (.inr rfl) (ite_eq_left he) (by unfold countRegs; keeps_set) (by reg_read)
      (get64_set64_self _ _ _) (by reg_read; exact h8)
  refine lea_step (hQ.code 5 _ rfl) (v := p + BitVec.ofNat 64 (8 * 788680))
    (addr_of (by reg_read; exact h.rdi) rfl) (add_flags_step (hQ.code 6 _ rfl)
    (reads_const (v := 1#64) rfl) (x := σ) (by reg_read; exact h9) rfl fun f hcf =>
    jb_step _ (hQ.code 7 _ rfl) (hQ.label _ 33 rfl) hcf (fun hc => ?_) fun hnc => ?_)
  · exact out _ _ (by unfold countRegs; keeps_set) (by reg_read) (admitPool_carry hne hc)
  have h1 := h.keeps (l := [.rax, .r9, .r11])
    (g' := (((g.set64 .rax 1#64).set64 .r11 (p + BitVec.ofNat 64 (8 * 788729))).set64 .r11
      (p + BitVec.ofNat 64 (8 * 788680))).set64 .r9 (σ + 1#64)) (by keeps_set) (by decide)
  refine compare_step (hQ.code 8 _ rfl) (reads_reg (v := σ + 1#64) (get64_set64_self _ _ _))
    (reads_mem 788679 h1.mem (by omega) h1.stateLe (addr_of h1.rdi rfl) rfl) fun f hz _ =>
    jnz_step _ (hQ.code 9 _ rfl) (hQ.label _ 33 rfl) hz (fun hne2 => ?_) fun he2 => ?_
  · exact out _ _ (by unfold countRegs; keeps_set) (by reg_read) (admitPool_other hne hnc hne2)
  · exact pool 788680 _ _ (.inl rfl) (admitPool_before hne hnc he2)
      (by unfold countRegs; keeps_set) (by reg_read)
      ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
      (by reg_read; exact h8)

/-- A call of `.LadmitVote`. -/
theorem call_admitVote {i : Nat} (hd' : P[i]? = some (callTo ".LadmitVote"))
    (hQ : HasAt P admitVote b) (hC : HasAt P poolCounted bc)
    (h : StateSetup p w R g m B S (k + 4))
    (hN0 : (qwordAt B 788680).toNat ≤ 16) (hN1 : (qwordAt B 788729).toNat ≤ 16)
    {v hd t σ : BitVec 64} (hdx : g.get64 .rdx = v) (hcx : g.get64 .rcx = hd)
    (h8 : g.get64 .r8 = t) (h9 : g.get64 .r9 = σ) (hk : 8 * (k + 4) ≤ S.length)
    (done : ∀ g' f' m' B' S', Keeps countRegs g g' →
      StateSetup p w R g' m' B' S' (k + 4) → SameAbove (k + 4) S S' →
      Admits B B' v hd t σ (g'.get64 .rax) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  call_state _ hd' (hQ.label _ 0 rfl) h hk fun m' S' h' hS' hra =>
    admitVote_exec hQ hC h' hN0 hN1 ((get64_set64_ne _ _ (by decide)).trans hdx)
      ((get64_set64_ne _ _ (by decide)).trans hcx) ((get64_set64_ne _ _ (by decide)).trans h8)
      ((get64_set64_ne _ _ (by decide)).trans h9) (by rw [hS'.1]; exact hk) hra
      fun g2 f2 m2 B2 S2 hg2 h2 hS2 hA =>
      done _ _ _ _ _ ((((Keeps.refl (.rsp :: countRegs) g).set (by decide) _).trans hg2).restore
        (h2.rsp.trans h.rsp.symm)) h2 (hS'.trans (hS2.mono (Nat.le_succ _))) hA

end

end GoldilocksAsm
