module

public import GoldilocksAsm.Common.Ac.Subroutines.Slot
public import GoldilocksAsm.Common.Ac.Subroutines.Unvetoed
public import GoldilocksAsm.Common.Ac.Subroutines.Unlock
public import GoldilocksAsm.Common.Ac.Subroutines.FastLock
public import GoldilocksAsm.Common.Ac.Subroutines.Latest
import GoldilocksAsm.Common.Ac.Subroutines.BlockTable

/-! # The optimistic confirmation

The execution of `.Loptimistic` (`Common/Ac/Program.lean`) in kraken's semantics, in any program
that has it and the subroutines it calls: it runs from its first directive to the return address on
the stack and leaves what `OptimisticLeft` says. When the confirmation is open (`OptimisticOpen`)
and a block is selected, the lock table gets the live locks with a new fast lock after them, and
`latest_confirmed` moves to the block; else no memory but the stack is written. The votes of the
pool are read as quadwords here, and the blocks by their indices: a block is selected when no lock
vetoes it and enough validators vote for it (`Confirmable`, `votersAt`). Nothing in this file
defines how an instruction executes. -/

public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks
open Kraken (WellFormedLayout)
open Std.ExtHashMap

-- The unifier is not to multiply out the place of a block.
attribute [local irreducible] blockAt

/-! ## What the subroutine computes -/

/-- The index `.Loptimistic` keeps for the vote `i` of the pool of the current slot, for the number
`n` of validators: that of the block of its head, and 16, which stands for no block, for a `val`
that is not below `n`. -/
@[expose] def voteBlock (n : Nat) (B : List UInt8) (i : Nat) : Nat :=
  if (qwordAt B (788730 + 3 * i)).toNat < n then indexOf B (qwordAt B (788731 + 3 * i)) else 16

-- The quadwords of the number of votes of the pool of the current slot, and of the `val` and the
-- `head` of its first vote.
example : 8 * 788729 = 6309832 ∧ 8 * 788730 = 6309840 ∧ 8 * 788731 = 6309848 := ⟨rfl, rfl, rfl⟩

theorem voteBlock_le {n : Nat} {B : List UInt8} (hc : blockCount B ≤ 16) (i : Nat) :
    voteBlock n B i ≤ 16 := by
  unfold voteBlock
  split
  · exact indexOf_le hc _
  · exact Nat.le_refl 16

/-- The vote `i` of the pool is for the block at index `a`: the concrete state has the block of its
head, and the block at `a` is an ancestor of it. -/
@[expose] def VotesFor (n : Nat) (B : List UInt8) (a i : Nat) : Prop :=
  voteBlock n B i < blockCount B ∧ AncOf B a (voteBlock n B i)

instance (n : Nat) (B : List UInt8) (a i : Nat) : Decidable (VotesFor n B a i) := by
  unfold VotesFor; infer_instance

/-- The vote `i` of the pool is the first vote of its validator for the block at index `a`. -/
@[expose] def FirstFor (n : Nat) (B : List UInt8) (a i : Nat) : Prop :=
  VotesFor n B a i ∧ ∀ j, j < i →
    qwordAt B (788730 + 3 * j) = qwordAt B (788730 + 3 * i) → ¬ VotesFor n B a j

instance (n : Nat) (B : List UInt8) (a i : Nat) : Decidable (FirstFor n B a i) := by
  unfold FirstFor; infer_instance

/-- The number of validators with a vote in the pool of the current slot for the block at index
`a`. -/
@[expose] def votersAt (n : Nat) (B : List UInt8) (a : Nat) : Nat :=
  countTo (FirstFor n B a) (qwordAt B 788729).toNat

/-- The optimistic check can select the block at index `a`, where `d` is the index of the deepest
block a live lock is on, or 16: the block is in the tree of the frame, that lock does not veto it,
and at least three quarters of `committee` vote for it. -/
@[expose] def Confirmable (n committee : Nat) (B : List UInt8) (d a : Nat) : Prop :=
  (FrameAt B a ∧ (d = 16 ∨ AncOf B a d ∨ AncOf B d a)) ∧ (3 * committee + 3) / 4 ≤ votersAt n B a

/-- The optimistic confirmation is open at the time `τ` of the slot `σ`, for the parameter `Δ` of
the AC: the node has joined, the slot is after 0, and the time is before `4Δ·σ + 2Δ`. -/
@[expose] def OptimisticOpen (Δ : Nat) (B : List UInt8) (σ τ : BitVec 64) : Prop :=
  JoinedAt Δ B σ.toNat ∧ σ ≠ 0#64 ∧ τ.toNat < 4 * (Δ * σ.toNat) + 2 * Δ

/-- What `.Loptimistic` leaves, for the parameters `Δ`, `k` (`κ`) and `c` of the AC, the number `n`
of validators, the parameter `committeeSize`, `committee`, and the switch `on`, from the concrete
state `B` and the tables `T`, whose lock table holds the locks `L`, at the time `τ` of the slot `σ`:
the concrete state `B'` and the tables `T'`. They are `B` and `T` unless the switch is on, the
confirmation is open and a block is selected: the deepest block `e` that `Confirmable` accepts.
Then `latest_confirmed` has moved to it (`latestBytes`), and the lock table holds the live locks
and, after them, a fast lock of the slot `σ` on the viable ancestor `a` of the block. -/
@[expose] def OptimisticLeft (Δ n committee κ c : Nat) (on : Bool) (B T : List UInt8)
    (L : List AC.Lock) (σ τ : BitVec 64) (B' T' : List UInt8) : Prop :=
  (¬ (on = true ∧ OptimisticOpen Δ B σ τ) ∧ B' = B ∧ T' = T) ∨
    ((on = true ∧ OptimisticOpen Δ B σ τ) ∧ ∃ d e,
      IsDeepest n B (LockSetAt n B L σ.toNat False) d ∧
      IsDeepest n B (Confirmable n committee B d) e ∧
      ((e = 16 ∧ B' = B ∧ T' = T) ∨
        (e < blockCount B ∧ ∃ a,
          IsNewestTo (fun y => e < blockCount B ∧ AncOf B y e ∧ CandidateAt B y) (blockCount B)
            a ∧
          B' = latestBytes B e ∧
          LockTable T' (liveLocksValue (absValue n B) L σ.toNat ++
            [{ block := blockRoot B a, slot := σ.toNat, fast := true
               expiry := tableExpiry κ c (liveLocksValue (absValue n B) L σ.toNat) σ.toNat }]) ∧
          T'.length = T.length ∧ ∀ j, j < 1110 → qwordAt T' j = qwordAt T j)))

/-- The place of a quadword of the stack, as an index register reaches it from the stack
pointer. -/
theorem stack_entry_addr {x y w : BitVec 64} {a i : Nat} (h : x = w + BitVec.ofNat 64 (8 * a))
    (hy : y = BitVec.ofNat 64 i) :
    x + y * 8#64 + (0 : Int64).toBitVec = w + BitVec.ofNat 64 (8 * (a + i)) := by
  rw [h, hy, ← add_qwords w a i, show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero,
    show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm i 8]

/-! ## The execution -/

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop}
  {b bj bi bu bv bd bl bn bo bt bf ba bp : Nat}
  {s : MachineData} {f : StatusFlags} {p q w : BitVec 64} {R : Mem 64 → Prop} {g : Reg64s}
  {m : Mem 64} {B T S : List UInt8} {k : Nat} {ra : Int64}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

/-- A call of `.Ljoined`. -/
theorem call_joined {Δ : Nat} {i : Nat} (hd : P[i]? = some (callTo ".Ljoined"))
    (hQ : HasAt P (joined Δ) b) (h : Setup p q w R g m B T S (k + 1)) {σ : Nat}
    (hr : g.get64 .rdx = BitVec.ofNat 64 σ) (hσ : σ < 2 ^ 64) (hΔ : Δ < 2 ^ 64)
    (hb : 4 * (Δ * σ) < 2 ^ 64) (hk : 8 * (k + 1) ≤ S.length)
    (done : ∀ g' f' m' S' x, Keeps [.rax, .rcx, .r8, .r9] g g' →
      Setup p q w R g' m' B T S' (k + 1) → SameAbove (k + 1) S S' → g'.get64 .rax = x →
      (x = 0#64 ↔ ¬ JoinedAt Δ B σ) → Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  call_sub _ hd (hQ.label _ 0 rfl) h hk fun m' S' h' hS hra =>
    joined_exec hQ h' ((get64_set64_ne _ _ (by decide)).trans hr) hσ hΔ hb
      (by rw [hS.1]; exact hk) hra fun g2 f2 x hg2 h2 hax hx =>
      done _ _ _ _ x ((((Keeps.refl (.rsp :: [.rax, .rcx, .r8, .r9]) g).set (by decide) _).trans
        (hg2.mono (by decide))).restore (h2.rsp.trans h.rsp.symm)) h2 hS hax hx

/-- The registers `.Loptimistic` writes before it restores those it keeps. -/
private abbrev optRegs : List Reg64 :=
  [.rsp, .rbx, .rbp, .r12, .r13, .r14, .r15, .rax, .rcx, .rdx, .r8, .r9, .r10, .r11]

/-- The registers the turn of one block writes. -/
private abbrev turnRegs : List Reg64 := [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11, .r12, .r15]

/-- The registers the count of the voters of a block writes. -/
private abbrev countingRegs : List Reg64 := [.rax, .rcx, .rdx, .r8, .r9, .r11, .r12]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`.Loptimistic`**: the optimistic confirmation at the time in `rcx` of the slot in `rdx`. The
stack has the six registers the subroutine keeps and its sixteen quadwords below the return
address, and below them what `.Lunlock` uses. The lock table has room for one more lock. -/
theorem optimistic_exec (Δ n committee κ c : Nat) (on : Bool) (hΔ : Δ < 2 ^ 64)
    (hn : n < 2 ^ 64) (hcm : committee < 2 ^ 64) (hcc : c < 2 ^ 64)
    (hQ : HasAt P (optimistic Δ n committee on) b) (hJ : HasAt P (joined Δ) bj)
    (hI : HasAt P blockIndex bi) (hUV : HasAt P unvetoed bu) (hVA : HasAt P viableAncestor bv)
    (hD : HasAt P deepest bd) (hLS : HasAt P lockSet bl) (hUL : HasAt P (unlock committee) bn)
    (hO : HasAt P viewOpponents bo) (hY : HasAt P viewTally bt)
    (hF : HasAt P (fastLock κ c) bf) (hA : HasAt P lockAdd ba) (hUp : HasAt P updateLatest bp)
    (h : Setup p q w R g m B T S (k + 31)) (hT : IsTable B T) (hw : ParentsFirst (tree B))
    (hc : blockCount B ≤ 16) (hpool : (qwordAt B 788729).toNat ≤ 16)
    {L : List AC.Lock} (hL : LockTable T L) (hLl : L.length < 18)
    {σ τ : BitVec 64} (hdx : g.get64 .rdx = σ) (hcx : g.get64 .rcx = τ)
    (hb : 4 * (Δ * σ.toNat) + 2 * Δ < 2 ^ 64) (hκ : σ.toNat + κ < 2 ^ 64)
    (hk : 8 * (k + 32) ≤ S.length) (hra : qwordAt S (k + 31) = ra.toBitVec)
    (done : ∀ g' f' m' B' T' S', Keeps (.rsp :: lockRegs) g g' →
      Setup p q w R g' m' B' T' S' (k + 32) → SameAbove (k + 31) S S' →
      OptimisticLeft Δ n committee κ c on B T L σ τ B' T' → Runs ⟨stateOf s g' f' m', ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  cases on with
  | false =>
    refine label_step (hQ.code 0 _ rfl) (return_sub (hQ.code 1 _ rfl) h hk hra fun h' => ?_)
    exact done _ _ _ _ _ _ (by unfold lockRegs; keeps_set) h' (SameAbove.refl _ _)
      (.inl ⟨fun hh => Bool.noConfusion hh.1, rfl, rfl⟩)
  | true =>
    have hBl := h.stateLength
    have hTl := h.tableLength
    have hbc : blockCount B = (qwordAt B 97).toNat := rfl
    have hσn : BitVec.ofNat 64 σ.toNat = σ := by simp
    have hσl := σ.isLt
    generalize hN : (qwordAt B 788729).toNat = N at hpool
    -- The six registers go on the stack.
    refine label_step (hQ.code 0 _ rfl) (push_sub (hQ.code 1 _ rfl) h (by omega) rfl
      fun g1 m1 S1 k1 h1 a1 q1 => ?_)
    refine push_sub (hQ.code 2 _ rfl) h1 (by rw [a1.1]; omega) (k1 .rbp (by decide))
      fun g2 m2 S2 k2 h2 a2 q2 => ?_
    refine push_sub (hQ.code 3 _ rfl) h2 (by rw [a2.1, a1.1]; omega)
      ((k2 .r12 (by decide)).trans (k1 .r12 (by decide))) fun g3 m3 S3 k3 h3 a3 q3 => ?_
    refine push_sub (hQ.code 4 _ rfl) h3 (by rw [a3.1, a2.1, a1.1]; omega)
      ((k3 .r13 (by decide)).trans ((k2 .r13 (by decide)).trans (k1 .r13 (by decide))))
      fun g4 m4 S4 k4 h4 a4 q4 => ?_
    refine push_sub (hQ.code 5 _ rfl) h4 (by rw [a4.1, a3.1, a2.1, a1.1]; omega)
      ((k4 .r14 (by decide)).trans ((k3 .r14 (by decide)).trans ((k2 .r14 (by decide)).trans
        (k1 .r14 (by decide))))) fun g5 m5 S5 k5 h5 a5 q5 => ?_
    refine push_sub (hQ.code 6 _ rfl) h5 (by rw [a5.1, a4.1, a3.1, a2.1, a1.1]; omega)
      ((k5 .r15 (by decide)).trans ((k4 .r15 (by decide)).trans ((k3 .r15 (by decide)).trans
        ((k2 .r15 (by decide)).trans (k1 .r15 (by decide)))))) fun g6 m6 S6 k6 h6 a6 q6 => ?_
    have hk6 : Keeps [.rsp] g g6 := ((((k1.trans k2).trans k3).trans k4).trans k5).trans k6
    have hS6 : SameAbove (k + 31) S S6 :=
      ((((a1.trans (a2.mono (by omega))).trans (a3.mono (by omega))).trans
        (a4.mono (by omega))).trans (a5.mono (by omega))).trans (a6.mono (by omega))
    have hS6l := hS6.1
    have sbx : qwordAt S6 (k + 30) = g.get64 .rbx :=
      (a6.2 _ (by omega)).trans ((a5.2 _ (by omega)).trans ((a4.2 _ (by omega)).trans
        ((a3.2 _ (by omega)).trans ((a2.2 _ (by omega)).trans q1))))
    have sbp : qwordAt S6 (k + 29) = g.get64 .rbp :=
      (a6.2 _ (by omega)).trans ((a5.2 _ (by omega)).trans ((a4.2 _ (by omega)).trans
        ((a3.2 _ (by omega)).trans q2)))
    have s12 : qwordAt S6 (k + 28) = g.get64 .r12 :=
      (a6.2 _ (by omega)).trans ((a5.2 _ (by omega)).trans ((a4.2 _ (by omega)).trans q3))
    have s13 : qwordAt S6 (k + 27) = g.get64 .r13 :=
      (a6.2 _ (by omega)).trans ((a5.2 _ (by omega)).trans q4)
    have s14 : qwordAt S6 (k + 26) = g.get64 .r14 := (a6.2 _ (by omega)).trans q5
    clear a1 a2 a3 a4 a5 a6 q1 q2 q3 q4 q5 k1 k2 k3 k4 k5 k6 h1 h2 h3 h4 h5
    -- The end: the sixteen quadwords are left, and the six registers come back.
    have out : ∀ g' f' m' B' T' S', Keeps optRegs g g' → Setup p q w R g' m' B' T' S' (k + 9) →
        SameAbove (k + 25) S6 S' → OptimisticLeft Δ n committee κ c true B T L σ τ B' T' →
        Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 104)⟩ := by
      intro g' f' m' B' T' S' hg h' hSS hleft
      have hS'l := hSS.1
      refine label_step (hQ.code 104 _ rfl) (add_const_step (hQ.code 105 _ rfl)
        (w := w + BitVec.ofNat 64 (8 * (k + 25))) ?_ fun f => ?_)
      · rw [h'.rsp]; exact add_qwords w (k + 9) 16
      have h2 := h'.move (k + 25)
      refine pop_step (hQ.code 106 _ rfl) h2.stack (k := k + 25) (by omega) h2.stackLength
        h2.rsp ((hSS.2 _ (Nat.le_refl _)).trans q6) ?_
      have hp1 := h2.pop .r15 (by decide) (g.get64 .r15)
      refine pop_step (hQ.code 107 _ rfl) hp1.stack (k := k + 26) (by omega) hp1.stackLength
        hp1.rsp ((hSS.2 _ (by omega)).trans s14) ?_
      have hp2 := hp1.pop .r14 (by decide) (g.get64 .r14)
      refine pop_step (hQ.code 108 _ rfl) hp2.stack (k := k + 27) (by omega) hp2.stackLength
        hp2.rsp ((hSS.2 _ (by omega)).trans s13) ?_
      have hp3 := hp2.pop .r13 (by decide) (g.get64 .r13)
      refine pop_step (hQ.code 109 _ rfl) hp3.stack (k := k + 28) (by omega) hp3.stackLength
        hp3.rsp ((hSS.2 _ (by omega)).trans s12) ?_
      have hp4 := hp3.pop .r12 (by decide) (g.get64 .r12)
      refine pop_step (hQ.code 110 _ rfl) hp4.stack (k := k + 29) (by omega) hp4.stackLength
        hp4.rsp ((hSS.2 _ (by omega)).trans sbp) ?_
      have hp5 := hp4.pop .rbp (by decide) (g.get64 .rbp)
      refine pop_step (hQ.code 111 _ rfl) hp5.stack (k := k + 30) (by omega) hp5.stackLength
        hp5.rsp ((hSS.2 _ (by omega)).trans sbx) ?_
      have hp6 := hp5.pop .rbx (by decide) (g.get64 .rbx)
      refine return_sub (hQ.code 112 _ rfl) hp6 (by omega)
        (((hSS.2 _ (by omega)).trans (hS6.2 _ (Nat.le_refl _))).trans hra) fun h'' => ?_
      refine done _ _ _ _ _ _ ?_ h'' (hS6.trans (hSS.mono (by omega))) hleft
      intro r hr
      cases r <;> first
        | exact absurd (by decide) hr
        | (reg_read; done)
        | (reg_read; exact hg _ (by decide))
    -- After the votes: the blocks no lock vetoes, the selection, and what is written.
    have lock : ∀ g' f' m' S', Keeps optRegs g g' → Setup p q w R g' m' B T S' (k + 9) →
        SameAbove (k + 25) S6 S' → g'.get64 .rbx = σ → OptimisticOpen Δ B σ τ →
        (∀ j, j < N → qwordAt S' (k + 9 + j) = BitVec.ofNat 64 (voteBlock n B j)) →
        Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 39)⟩ := by
      intro g' f' m' S' hg h' hSS hbx hopen hloc
      have hS'l := hSS.1
      refine label_step (hQ.code 39 _ rfl) (mov_step (hQ.code 40 _ rfl) (reads_reg hbx) ?_)
      refine call_unvetoed n (hQ.code 41 _ rfl) hUV hI hVA hD hLS (k := k + 4)
        (h'.keeps (l := [.rdx]) (by keeps_set) (by decide)) hT hw hc hL (by omega) (σ := σ)
        (get64_set64_self _ _ _) (by omega) fun g2 f2 m2 S2 x d hg2 h2 hS2 hax2 hd hx => ?_
      have hS2l := hS2.1
      have hg02 : Keeps optRegs g g2 := (hg.set (by decide) _).trans (hg2.mono (by decide))
      have hbx2 : g2.get64 .rbx = σ :=
        (hg2 .rbx (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hbx)
      have hloc2 : ∀ j, j < N → qwordAt S2 (k + 9 + j) = BitVec.ofNat 64 (voteBlock n B j) :=
        fun j hj => (hS2.2 _ (by omega)).trans (hloc j hj)
      have hSS2 : SameAbove (k + 25) S6 S2 := hSS.trans (hS2.mono (by omega))
      clear hloc hg2 hg hbx h' hSS
      -- The selection is made: the deepest block, the locks, and `latest_confirmed`.
      have chosen : ∀ g3 f3 y, Keeps optRegs g g3 → Setup p q w R g3 m2 B T S2 (k + 9) →
          g3.get64 .rbx = σ → g3.get64 .r15 = y → BlockSet B y (Confirmable n committee B d) →
          Runs ⟨stateOf s g3 f3 m2, (exe).addrOf (b + 90)⟩ := by
        intro g3 f3 y hg3 h3 hbx3 h153 hy
        refine label_step (hQ.code 90 _ rfl) (mov_step (hQ.code 91 _ rfl) (reads_reg h153) ?_)
        refine call_deepest n (hQ.code 92 _ rfl) hD (k := k + 8)
          (h3.keeps (l := [.rdx]) (by keeps_set) (by decide)) hT hw hy (get64_set64_self _ _ _)
          hc (by omega) fun gd fd md Sd e hgd hd' hSd haxd he => ?_
        have hSdl := hSd.1
        have hg3d : Keeps lockRegs g3 gd :=
          ((Keeps.refl _ g3).set (r := .rdx) (by decide) _).trans (hgd.mono (by decide))
        have hg0d : Keeps optRegs g gd := hg3.trans (hg3d.mono (by decide))
        have hbxd := (hg3d .rbx (by decide)).trans hbx3
        have he16 : e ≤ 16 := by rcases he with ⟨e0, -⟩ | ⟨e0, -⟩ <;> omega
        refine cmp_const_step (hQ.code 93 _ rfl) haxd (c := BitVec.ofNat 64 16) rfl
          fun f hz _ => jz_step _ (hQ.code 94 _ rfl) (hQ.label _ 104 rfl) hz (fun heq => ?_)
            fun hne => ?_
        · have he' : e = 16 := by
            have := congrArg BitVec.toNat heq
            rwa [toNat_small (by omega), toNat_small (by decide)] at this
          exact out _ _ _ _ _ _ hg0d hd' (hSS2.trans (hSd.mono (by omega)))
            (.inr ⟨⟨rfl, hopen⟩, d, e, hd, he, .inl ⟨he', rfl, rfl⟩⟩)
        have he' : e ≠ 16 := fun e0 => hne (by rw [e0])
        have hec : e < blockCount B := by rcases he with ⟨e0, -⟩ | ⟨e0, -⟩ <;> omega
        refine move_step (hQ.code 95 _ rfl) haxd (move_step (hQ.code 96 _ rfl)
          ((get64_set64_ne _ _ (by decide)).trans hbxd)
          (clear_step (hQ.code 97 _ rfl) fun f => ?_))
        refine regs_named fun g5 e5 => ?_
        have hgd5 : Keeps [.r14, .rdx, .rcx] gd g5 := by rw [e5]; keeps_set
        have h145 : g5.get64 .r14 = BitVec.ofNat 64 e := by rw [e5]; reg_read
        have hdx5 : g5.get64 .rdx = σ := by rw [e5]; reg_read
        have hcx5 : g5.get64 .rcx = 0#64 := by rw [e5]; reg_read
        clear e5
        have h5 := hd'.keeps hgd5 (by decide)
        have hg05 : Keeps optRegs g g5 := hg0d.trans (hgd5.mono (by decide))
        have hbx5 := (hgd5 .rbx (by decide)).trans hbxd
        -- The live locks.
        refine call_liveLocks n committee hcm (hQ.code 98 _ rfl) hUL hI hVA hO hY (k := k) h5 hT
          hw hc hL (by omega) hdx5 hcx5 (by omega)
          fun gu fu mu Tu Su hgu hu hSu hLu hlu hsu => ?_
        have hSul := hSu.1
        have hLvl : (liveLocksValue (absValue n B) L σ.toNat).length < 18 :=
          Nat.lt_of_le_of_lt (List.length_filterMap_le _ _) hLl
        have hTu : IsTable B Tu := hT.of_same fun j hj => hsu j (by omega)
        have h14u := (hgu .r14 (by decide)).trans h145
        have hbxu := (hgu .rbx (by decide)).trans hbx5
        -- The new fast lock.
        refine move_step (hQ.code 99 _ rfl) h14u (move_step (hQ.code 100 _ rfl)
          ((get64_set64_ne _ _ (by decide)).trans hbxu) ?_)
        refine call_fastLock κ c (hQ.code 101 _ rfl) hF hA hVA (k := k + 6)
          (hu.keeps (l := [.rdx, .rcx]) (by keeps_set) (by decide)) hTu hc hLu hLvl (a := e)
          he16 ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (σ := σ)
          (get64_set64_self _ _ _) hκ hcc (by omega)
          fun gf ff mf Tf Sf a hgf hf hSf ha hLf hlf hsf => ?_
        have hSfl := hSf.1
        have hTf : IsTable B Tf := hTu.of_same fun j hj => hsf j (by omega)
        have h14f : gf.get64 .r14 = BitVec.ofNat 64 e :=
          (hgf .r14 (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
            ((get64_set64_ne _ _ (by decide)).trans h14u))
        -- `latest_confirmed`.
        refine move_step (hQ.code 102 _ rfl) h14f ?_
        refine call_updateLatest (hQ.code 103 _ rfl) hUp hI (k := k + 7)
          (hf.keeps (l := [.rdx]) (by keeps_set) (by decide)) hTf (get64_set64_self _ _ _) hec
          hc (by omega) fun gl fl ml Sl hgl hl hSl => ?_
        exact out _ _ _ _ _ _
          ((((((hg05.trans (hgu.mono (by decide))).set (by decide) _).set (by decide) _).trans
            (hgf.mono (by decide))).set (by decide) _).trans (hgl.mono (by decide))) hl
          ((((hSS2.trans (hSd.mono (by omega))).trans (hSu.mono (by omega))).trans
            (hSf.mono (by omega))).trans (hSl.mono (by omega)))
          (.inr ⟨⟨rfl, hopen⟩, d, e, hd, he, .inr ⟨hec, a, ha, rfl, hLf, hlf.trans hlu,
            fun j hj => (hsf j hj).trans (hsu j hj)⟩⟩)
      -- The loop over the blocks: `y` is the set of the blocks selected so far.
      have blocks : ∀ e a g3 f3 y, a + e = blockCount B → Keeps optRegs g g3 →
          Setup p q w R g3 m2 B T S2 (k + 9) → g3.get64 .rbx = σ → g3.get64 .r13 = x →
          g3.get64 .r14 = BitVec.ofNat 64 a → g3.get64 .r15 = y →
          Bits y (fun a' => a' < a ∧ a' < blockCount B ∧ Confirmable n committee B d a') →
          Runs ⟨stateOf s g3 f3 m2, (exe).addrOf (b + 45)⟩ := by
        intro e
        induction e with
        | zero =>
          intro a g3 f3 y ha hg3 h3 hbx3 h133 h143 h153 hy
          refine label_step (hQ.code 45 _ rfl) (compare_step (hQ.code 46 _ rfl) (reads_reg h143)
            (reads_mem 97 h3.mem (by omega) h3.stateLe (addr_of h3.rdi rfl) rfl) fun f _ hcf =>
            jae_step _ (hQ.code 47 _ rfl) (hQ.label _ 90 rfl) hcf (fun _ => ?_) fun hlt => ?_)
          · exact chosen _ _ y hg3 h3 hbx3 h153
              (hy.congr fun a' _ => ⟨fun hh => hh.2, fun hh => ⟨by omega, hh⟩⟩)
          · rw [toNat_small (by omega), ← hbc] at hlt; omega
        | succ e ih =>
          intro a g3 f3 y ha hg3 h3 hbx3 h133 h143 h153 hy
          have haC : a < blockCount B := by omega
          refine label_step (hQ.code 45 _ rfl) (compare_step (hQ.code 46 _ rfl) (reads_reg h143)
            (reads_mem 97 h3.mem (by omega) h3.stateLe (addr_of h3.rdi rfl) rfl) fun f _ hcf =>
            jae_step _ (hQ.code 47 _ rfl) (hQ.label _ 90 rfl) hcf (fun hge => ?_) fun _ => ?_)
          · rw [toNat_small (by omega), ← hbc] at hge; omega
          -- The end of the turn of the block.
          have next : ∀ g4 f4 y', Keeps turnRegs g3 g4 → g4.get64 .r15 = y' →
              Bits y' (fun a' => a' < a + 1 ∧ a' < blockCount B ∧
                Confirmable n committee B d a') →
              Runs ⟨stateOf s g4 f4 m2, (exe).addrOf (b + 87)⟩ := by
            intro g4 f4 y' hg4 h154 hy'
            refine label_step (hQ.code 87 _ rfl) (inc_step (hQ.code 88 _ rfl)
              (v := BitVec.ofNat 64 (a + 1))
              (by rw [hg4 .r14 (by decide), h143]; exact ofNat_succ a) fun f =>
              jump_step _ (hQ.code 89 _ rfl) (hQ.label _ 45 rfl) ?_)
            exact ih (a + 1) _ _ y' (by omega)
              ((hg3.trans (hg4.mono (by decide))).set (by decide) _)
              ((h3.keeps hg4 (by decide)).keeps (l := [.r14]) (by keeps_set) (by decide))
              ((get64_set64_ne _ _ (by decide)).trans ((hg4 .rbx (by decide)).trans hbx3))
              ((get64_set64_ne _ _ (by decide)).trans ((hg4 .r13 (by decide)).trans h133))
              (get64_set64_self _ _ _) ((get64_set64_ne _ _ (by decide)).trans h154) hy'
          -- The block is not selected.
          have skip : ∀ g4 f4, Keeps turnRegs g3 g4 → g4.get64 .r15 = y →
              ¬ Confirmable n committee B d a →
              Runs ⟨stateOf s g4 f4 m2, (exe).addrOf (b + 87)⟩ := fun g4 f4 hg4 h154 hno =>
            next _ _ y hg4 h154 (hy.congr fun a' _ => ⟨fun hh => ⟨by omega, hh.2⟩, fun hh =>
              ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 hh.1) fun e0 => hno (e0 ▸ hh.2.2), hh.2⟩⟩)
          refine const_step (hQ.code 48 _ rfl) (c := 1#64) rfl (shlx_step (hQ.code 49 _ rfl)
            (x := 1#64) (k := a) (get64_set64_self _ _ _)
            ((congrArg BitVec.toNat ((get64_set64_ne _ _ (by decide)).trans h143)).trans
              (toNat_small (by omega))) (by omega) ?_)
          refine regs_named fun g4 e4 => ?_
          have hg4 : Keeps [.r10] g3 g4 := by rw [e4]; keeps_set
          have h104 : g4.get64 .r10 = 1#64 <<< a := by rw [e4]; reg_read
          clear e4
          have h4 := h3.keeps hg4 (by decide)
          have h134 := (hg4 .r13 (by decide)).trans h133
          have h154 := (hg4 .r15 (by decide)).trans h153
          refine test_bits_step (hQ.code 50 _ rfl) (reads_reg h134) (reads_reg h104) fun f hz =>
            jz_step _ (hQ.code 51 _ rfl) (hQ.label _ 87 rfl) hz (fun h0 => ?_) fun hne => ?_
          · exact skip _ _ (hg4.mono (by decide)) h154 fun hcf =>
              (hx.test (by omega)).1 h0 ⟨haC, hcf.1⟩
          have hunv := (Classical.not_not.1 (mt (hx.test (i := a) (by omega)).2 hne)).2
          -- The loop over the votes of the pool: the voters of the block so far are in `r11`.
          have count : ∀ e' i g5 f5, i + e' = N → Keeps countingRegs g4 g5 →
              g5.get64 .r11 = BitVec.ofNat 64 (countTo (FirstFor n B a) i) →
              g5.get64 .rcx = BitVec.ofNat 64 i → g5.get64 .r8 = BitVec.ofNat 64 (3 * i) →
              Runs ⟨stateOf s g5 f5 m2, (exe).addrOf (b + 55)⟩ := by
            intro e'
            induction e' with
            | zero =>
              intro i g5 f5 hi hg5 h115 hcx5 h85
              have h5 := h4.keeps hg5 (by decide)
              have hcl := countTo_le (FirstFor n B a) i
              refine label_step (hQ.code 55 _ rfl) (compare_step (hQ.code 56 _ rfl)
                (reads_reg hcx5) (reads_mem 788729 h5.mem (by omega) h5.stateLe
                  (addr_of h5.rdi rfl) rfl) fun f _ hcf =>
                jae_step _ (hQ.code 57 _ rfl) (hQ.label _ 82 rfl) hcf (fun _ => ?_)
                  fun hlt => ?_)
              swap
              · rw [toNat_small (by omega), hN] at hlt; omega
              have hvt : countTo (FirstFor n B a) i = votersAt n B a := by
                rw [show i = N by omega, ← hN]; rfl
              have h155 := (hg5 .r15 (by decide)).trans h154
              refine label_step (hQ.code 82 _ rfl) (const_step (hQ.code 83 _ rfl)
                (c := BitVec.ofNat 64 ((3 * committee + 3) / 4)) Int64.toBitVec_ofNat'
                (cmp_step (hQ.code 84 _ rfl)
                  (v := BitVec.ofNat 64 (countTo (FirstFor n B a) i))
                  (w := BitVec.ofNat 64 ((3 * committee + 3) / 4))
                  ((get64_set64_ne _ _ (by decide)).trans h115) (get64_set64_self _ _ _)
                  fun f _ hcf => jb_step _ (hQ.code 85 _ rfl) (hQ.label _ 87 rfl) hcf
                    (fun hlt => ?_) fun hge => ?_))
              · rw [toNat_small (by omega), toNat_small (by omega), hvt] at hlt
                exact skip _ _
                  ((hg4.mono (by decide)).trans ((hg5.mono (by decide)).set (by decide) _))
                  ((get64_set64_ne _ _ (by decide)).trans h155)
                  fun hcf' => by have := hcf'.2; omega
              · rw [toNat_small (by omega), toNat_small (by omega), hvt] at hge
                refine or_step (hQ.code 86 _ rfl) (reads_reg (v := 1#64 <<< a)
                  ((get64_set64_ne _ _ (by decide)).trans ((hg5 .r10 (by decide)).trans h104)))
                  ((get64_set64_ne _ _ (by decide)).trans h155) fun f => ?_
                refine next _ _ (y ||| 1#64 <<< a)
                  (((hg4.mono (by decide)).trans ((hg5.mono (by decide)).set (by decide) _)).set
                    (by decide) _) (get64_set64_self _ _ _)
                  ((hy.or (Bits.one (i := a) (by omega))).congr fun a' _ => ?_)
                constructor
                · rintro (hh | e0)
                  · exact ⟨by omega, hh.2⟩
                  · rw [e0]; exact ⟨by omega, haC, hunv, by omega⟩
                · rintro ⟨h1, h2⟩
                  by_cases e0 : a' = a
                  · exact .inr e0
                  · exact .inl ⟨by omega, h2⟩
            | succ e' ihc =>
              intro i g5 f5 hi hg5 h115 hcx5 h85
              have hiN : i < N := by omega
              have h5 := h4.keeps hg5 (by decide)
              have h105 := (hg5 .r10 (by decide)).trans h104
              have hcl := countTo_le (FirstFor n B a) i
              refine label_step (hQ.code 55 _ rfl) (compare_step (hQ.code 56 _ rfl)
                (reads_reg hcx5) (reads_mem 788729 h5.mem (by omega) h5.stateLe
                  (addr_of h5.rdi rfl) rfl) fun f _ hcf =>
                jae_step _ (hQ.code 57 _ rfl) (hQ.label _ 82 rfl) hcf (fun hge => ?_)
                  fun _ => ?_)
              · rw [toNat_small (by omega), hN] at hge; omega
              -- The end of the turn of the vote, with `c'` voters.
              have cnext : ∀ g6 f6 c', Keeps [.rax, .rdx, .r9, .r11, .r12] g5 g6 →
                  g6.get64 .r11 = BitVec.ofNat 64 c' → c' = countTo (FirstFor n B a) (i + 1) →
                  Runs ⟨stateOf s g6 f6 m2, (exe).addrOf (b + 78)⟩ := by
                intro g6 f6 c' hg6 h116 hc'
                refine label_step (hQ.code 78 _ rfl) (inc_step (hQ.code 79 _ rfl)
                  (v := BitVec.ofNat 64 (i + 1))
                  (by rw [hg6 .rcx (by decide), hcx5]; exact ofNat_succ i) fun f =>
                  add_const_step (hQ.code 80 _ rfl) (w := BitVec.ofNat 64 (3 * (i + 1)))
                    (by
                      rw [get64_set64_ne _ _ (by decide), hg6 .r8 (by decide), h85]
                      exact (BitVec.ofNat_add (3 * i) 3).symm) fun f =>
                  jump_step _ (hQ.code 81 _ rfl) (hQ.label _ 55 rfl) ?_)
                exact ihc (i + 1) _ _ (by omega)
                  (((hg5.trans (hg6.mono (by decide))).set (by decide) _).set (by decide) _)
                  ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
                    (h116.trans (by rw [hc']))))
                  ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
                  (get64_set64_self _ _ _)
              have hvb16 : voteBlock n B i ≤ 16 := voteBlock_le hc i
              have hTe := hT.entry (voteBlock n B i) hvb16
              refine mov_step (hQ.code 58 _ rfl) (reads_index (k + 9 + i) h5.stack (by omega)
                h5.stackLength (stack_entry_addr h5.rsp hcx5) (hloc2 i hiN)) ?_
              refine test_bits_step (hQ.code 59 _ rfl)
                (reads_reg ((get64_set64_ne _ _ (by decide)).trans h105))
                (reads_index (voteBlock n B i) h5.table (by omega) h5.tableLe
                  (entry_addr ((get64_set64_ne _ _ (by decide)).trans h5.rsi)
                    (get64_set64_self _ _ _)) rfl) fun f hz =>
                jz_step _ (hQ.code 60 _ rfl) (hQ.label _ 78 rfl) hz (fun h0 => ?_)
                  fun hne => ?_
              · -- The vote is not for the block.
                exact cnext _ _ _ ((Keeps.refl _ g5).set (by decide) _)
                  ((get64_set64_ne _ _ (by decide)).trans h115)
                  (countTo_neg fun hf => (hTe.test' (by omega)).1 h0 ⟨haC, hf.1⟩).symm
              have hvf : VotesFor n B a i :=
                (Classical.not_not.1 (mt (hTe.test' (i := a) (by omega)).2 hne)).2
              refine mov_step (hQ.code 61 _ rfl) (reads_index (788730 + 3 * i) h5.mem (by omega)
                h5.stateLe (addr_index (b := 788730) (i := 3 * i)
                  ((get64_set64_ne _ _ (by decide)).trans h5.rdi)
                  ((get64_set64_ne _ _ (by decide)).trans h85) rfl) rfl)
                (clear_step (hQ.code 62 _ rfl) fun f => clear_step (hQ.code 63 _ rfl)
                  fun f => ?_)
              refine regs_named fun g6 e6 => ?_
              have hg6 : Keeps [.rax, .r9, .rdx] g5 g6 := by rw [e6]; keeps_set
              have h96 : g6.get64 .r9 = qwordAt B (788730 + 3 * i) := by rw [e6]; reg_read
              have hdx6 : g6.get64 .rdx = 0#64 := by rw [e6]; reg_read
              have hax6 : g6.get64 .rax = 0#64 := by rw [e6]; reg_read
              clear e6
              -- The loop over the votes before it: none of its validator is for the block.
              have earlier : ∀ e2 j g7 f7, j + e2 = i → Keeps [.rax, .rdx, .r12] g6 g7 →
                  g7.get64 .rdx = BitVec.ofNat 64 j → g7.get64 .rax = BitVec.ofNat 64 (3 * j) →
                  (∀ j', j' < j → qwordAt B (788730 + 3 * j') = qwordAt B (788730 + 3 * i) →
                    ¬ VotesFor n B a j') →
                  Runs ⟨stateOf s g7 f7 m2, (exe).addrOf (b + 64)⟩ := by
                intro e2
                induction e2 with
                | zero =>
                  intro j g7 f7 hj hg7 hdx7 hax7 hprev
                  have hcx7 := (hg7 .rcx (by decide)).trans ((hg6 .rcx (by decide)).trans hcx5)
                  refine label_step (hQ.code 64 _ rfl) (cmp_step (hQ.code 65 _ rfl) hdx7 hcx7
                    fun f _ hcf => jae_step _ (hQ.code 66 _ rfl) (hQ.label _ 76 rfl) hcf
                      (fun _ => ?_) fun hlt => ?_)
                  · refine label_step (hQ.code 76 _ rfl) (inc_step (hQ.code 77 _ rfl)
                      (v := BitVec.ofNat 64 (countTo (FirstFor n B a) i + 1))
                      (by
                        rw [hg7 .r11 (by decide), hg6 .r11 (by decide), h115]
                        exact ofNat_succ _) fun f => ?_)
                    exact cnext _ _ _
                      (((hg6.mono (by decide)).trans (hg7.mono (by decide))).set (by decide) _)
                      (get64_set64_self _ _ _)
                      (countTo_pos ⟨hvf, fun j' hj' => hprev j' (by omega)⟩).symm
                  · rw [toNat_small (by omega), toNat_small (by omega)] at hlt; omega
                | succ e2 ihe =>
                  intro j g7 f7 hj hg7 hdx7 hax7 hprev
                  have hji : j < i := by omega
                  have hg57 : Keeps [.rax, .r9, .rdx, .r12] g5 g7 :=
                    (hg6.mono (by decide)).trans (hg7.mono (by decide))
                  have h7 := h5.keeps hg57 (by decide)
                  have hcx7 := (hg57 .rcx (by decide)).trans hcx5
                  refine label_step (hQ.code 64 _ rfl) (cmp_step (hQ.code 65 _ rfl) hdx7 hcx7
                    fun f _ hcf => jae_step _ (hQ.code 66 _ rfl) (hQ.label _ 76 rfl) hcf
                      (fun hge => ?_) fun _ => ?_)
                  · rw [toNat_small (by omega), toNat_small (by omega)] at hge; omega
                  -- The end of the turn of the vote before.
                  have enext : ∀ g8 f8, Keeps [.r12] g7 g8 →
                      (qwordAt B (788730 + 3 * j) = qwordAt B (788730 + 3 * i) →
                        ¬ VotesFor n B a j) →
                      Runs ⟨stateOf s g8 f8 m2, (exe).addrOf (b + 72)⟩ := by
                    intro g8 f8 hg8 hnj
                    refine label_step (hQ.code 72 _ rfl) (inc_step (hQ.code 73 _ rfl)
                      (v := BitVec.ofNat 64 (j + 1))
                      (by rw [hg8 .rdx (by decide), hdx7]; exact ofNat_succ j) fun f =>
                      add_const_step (hQ.code 74 _ rfl) (w := BitVec.ofNat 64 (3 * (j + 1)))
                        (by
                          rw [get64_set64_ne _ _ (by decide), hg8 .rax (by decide), hax7]
                          exact (BitVec.ofNat_add (3 * j) 3).symm) fun f =>
                      jump_step _ (hQ.code 75 _ rfl) (hQ.label _ 64 rfl) ?_)
                    refine ihe (j + 1) _ _ (by omega)
                      (((hg7.trans (hg8.mono (by decide))).set (by decide) _).set (by decide) _)
                      ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
                      (get64_set64_self _ _ _) fun j' hj' he' => ?_
                    rcases Nat.lt_or_ge j' j with h1 | h1
                    · exact hprev j' h1 he'
                    · have ej : j' = j := by omega
                      subst ej
                      exact hnj he'
                  have h97 := (hg7 .r9 (by decide)).trans h96
                  refine compare_step (hQ.code 67 _ rfl) (reads_index (788730 + 3 * j) h7.mem
                    (by omega) h7.stateLe (addr_index (b := 788730) (i := 3 * j) h7.rdi hax7
                      rfl) rfl) (reads_reg h97) fun f hz _ =>
                    jnz_step _ (hQ.code 68 _ rfl) (hQ.label _ 72 rfl) hz (fun hne2 => ?_)
                      fun heq => ?_
                  · exact enext _ _ (Keeps.refl _ _) fun he' => absurd he' hne2
                  have hvbj : voteBlock n B j ≤ 16 := voteBlock_le hc j
                  have hTj := hT.entry (voteBlock n B j) hvbj
                  refine mov_step (hQ.code 69 _ rfl) (reads_index (k + 9 + j) h7.stack
                    (by omega) h7.stackLength (stack_entry_addr h7.rsp hdx7)
                    (hloc2 j (by omega))) ?_
                  refine test_bits_step (hQ.code 70 _ rfl)
                    (reads_reg ((get64_set64_ne _ _ (by decide)).trans
                      ((hg57 .r10 (by decide)).trans h105)))
                    (reads_index (voteBlock n B j) h7.table (by omega) h7.tableLe
                      (entry_addr ((get64_set64_ne _ _ (by decide)).trans h7.rsi)
                        (get64_set64_self _ _ _)) rfl) fun f hz2 =>
                    jnz_step _ (hQ.code 71 _ rfl) (hQ.label _ 78 rfl) hz2 (fun hne3 => ?_)
                      fun h03 => ?_
                  · -- A vote of the validator before this one is for the block.
                    have hvj := (Classical.not_not.1
                      (mt (hTj.test' (i := a) (by omega)).2 hne3)).2
                    exact cnext _ _ _ ((hg57.mono (by decide)).set (by decide) _)
                      ((get64_set64_ne _ _ (by decide)).trans
                        ((hg57 .r11 (by decide)).trans h115))
                      (countTo_neg fun hf => hf.2 j hji heq hvj).symm
                  · exact enext _ _ ((Keeps.refl _ _).set (by decide) _) fun _ hvj =>
                      (hTj.test' (by omega)).1 h03 ⟨haC, hvj⟩
              exact earlier i 0 _ _ (Nat.zero_add _) (Keeps.refl _ _) hdx6 hax6
                fun j' hj' => absurd hj' (Nat.not_lt_zero _)
          refine clear_step (hQ.code 52 _ rfl) fun f => clear_step (hQ.code 53 _ rfl) fun f =>
            clear_step (hQ.code 54 _ rfl) fun f => ?_
          exact count N 0 _ _ (Nat.zero_add _) (by keeps_set)
            ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
              (get64_set64_self _ _ _)))
            ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
            (get64_set64_self _ _ _)
      refine move_step (hQ.code 42 _ rfl) hax2 (clear_step (hQ.code 43 _ rfl) fun f =>
        clear_step (hQ.code 44 _ rfl) fun f => ?_)
      exact blocks (blockCount B) 0 _ _ 0#64 (Nat.zero_add _)
        (((hg02.set (by decide) _).set (by decide) _).set (by decide) _)
        (h2.keeps (l := [.r13, .r14, .r15]) (by keeps_set) (by decide))
        ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
          ((get64_set64_ne _ _ (by decide)).trans hbx2)))
        ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
          (get64_set64_self _ _ _)))
        ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
        (get64_set64_self _ _ _)
        (Bits.zero.congr fun a' _ => ⟨False.elim, fun hh => absurd hh.1 (Nat.not_lt_zero _)⟩)
    -- The loop over the votes: the block of the head of each goes to the stack.
    have votes : ∀ e i g' f' m' S', i + e = N → Keeps optRegs g g' →
        Setup p q w R g' m' B T S' (k + 9) → SameAbove (k + 25) S6 S' → g'.get64 .rbx = σ →
        OptimisticOpen Δ B σ τ → g'.get64 .r14 = BitVec.ofNat 64 i →
        g'.get64 .r15 = BitVec.ofNat 64 (3 * i) →
        (∀ j, j < i → qwordAt S' (k + 9 + j) = BitVec.ofNat 64 (voteBlock n B j)) →
        Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 24)⟩ := by
      intro e
      induction e with
      | zero =>
        intro i g' f' m' S' hi hg h' hSS hbx hopen h14 h15 hloc
        refine label_step (hQ.code 24 _ rfl) (compare_step (hQ.code 25 _ rfl) (reads_reg h14)
          (reads_mem 788729 h'.mem (by omega) h'.stateLe (addr_of h'.rdi rfl) rfl)
          fun f _ hcf => jae_step _ (hQ.code 26 _ rfl) (hQ.label _ 39 rfl) hcf (fun _ => ?_)
            fun hlt => ?_)
        · exact lock _ _ _ _ hg h' hSS hbx hopen fun j hj => hloc j (by omega)
        · rw [toNat_small (by omega), hN] at hlt; omega
      | succ e ih =>
        intro i g' f' m' S' hi hg h' hSS hbx hopen h14 h15 hloc
        have hiN : i < N := by omega
        have hS'l := hSS.1
        refine label_step (hQ.code 24 _ rfl) (compare_step (hQ.code 25 _ rfl) (reads_reg h14)
          (reads_mem 788729 h'.mem (by omega) h'.stateLe (addr_of h'.rdi rfl) rfl)
          fun f _ hcf => jae_step _ (hQ.code 26 _ rfl) (hQ.label _ 39 rfl) hcf (fun hge => ?_)
            fun _ => ?_)
        · rw [toNat_small (by omega), hN] at hge; omega
        -- The index in `rax` goes to the quadword of the vote.
        have store : ∀ g2 f2 m2 S2 x, Keeps [.rax, .rcx, .rdx, .r8] g' g2 →
            Setup p q w R g2 m2 B T S2 (k + 9) → SameAbove (k + 9) S' S2 →
            g2.get64 .rax = BitVec.ofNat 64 x → x = voteBlock n B i →
            Runs ⟨stateOf s g2 f2 m2, (exe).addrOf (b + 34)⟩ := by
          intro g2 f2 m2 S2 x hg2 h2 hS2 hax2 hx
          have hS2l := hS2.1
          have h142 := (hg2 .r14 (by decide)).trans h14
          refine label_step (hQ.code 34 _ rfl) (store_index_step (k + 9 + i) (hQ.code 35 _ rfl)
            h2.stack (by omega) h2.stackLength (stack_entry_addr h2.rsp h142) hax2
            fun m3 hm3 => ?_)
          have h3 := h2.setStack hm3 (length_setQword _ (by omega))
          refine inc_step (hQ.code 36 _ rfl) (v := BitVec.ofNat 64 (i + 1))
            (by rw [h142]; exact ofNat_succ i) fun f =>
            add_const_step (hQ.code 37 _ rfl) (w := BitVec.ofNat 64 (3 * (i + 1)))
              (by
                rw [get64_set64_ne _ _ (by decide), hg2 .r15 (by decide), h15]
                exact (BitVec.ofNat_add (3 * i) 3).symm) fun f =>
            jump_step _ (hQ.code 38 _ rfl) (hQ.label _ 24 rfl) ?_
          refine ih (i + 1) _ _ _ _ (by omega)
            (((hg.trans (hg2.mono (by decide))).set (by decide) _).set (by decide) _)
            (h3.keeps (l := [.r14, .r15]) (by keeps_set) (by decide))
            ((hSS.trans (hS2.mono (by omega))).trans (SameAbove.set _ (by omega) (by omega)))
            ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
              ((hg2 .rbx (by decide)).trans hbx))) hopen
            ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
            (get64_set64_self _ _ _) fun j hj => ?_
          by_cases ej : j = i
          · rw [ej, qwordAt_setQword_self _ (by omega), hx]
          · rw [qwordAt_setQword_ne _ (by omega) (by omega)]
            exact (hS2.2 _ (by omega)).trans (hloc j (by omega))
        refine const_step (hQ.code 27 _ rfl) (c := BitVec.ofNat 64 16) rfl
          (mov_step (hQ.code 28 _ rfl) (reads_index (788730 + 3 * i) h'.mem (by omega)
            h'.stateLe (addr_index (b := 788730) (i := 3 * i)
              ((get64_set64_ne _ _ (by decide)).trans h'.rdi)
              ((get64_set64_ne _ _ (by decide)).trans h15) rfl) rfl)
          (const_step (hQ.code 29 _ rfl) (c := BitVec.ofNat 64 n) Int64.toBitVec_ofNat'
          (cmp_step (hQ.code 30 _ rfl) (v := qwordAt B (788730 + 3 * i))
            (w := BitVec.ofNat 64 n)
            ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
            (get64_set64_self _ _ _) fun f _ hcf =>
            jae_step _ (hQ.code 31 _ rfl) (hQ.label _ 34 rfl) hcf (fun hge => ?_)
              fun hlt => ?_)))
        · rw [toNat_small hn] at hge
          exact store _ _ _ _ 16 (by keeps_set)
            (h'.keeps (l := [.rax, .rcx, .rdx]) (by keeps_set) (by decide)) (SameAbove.refl _ _)
            ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
              (get64_set64_self _ _ _)))
            (by unfold voteBlock; rw [ite_eq_right hge])
        rw [toNat_small hn] at hlt
        refine mov_step (hQ.code 32 _ rfl) (reads_index (788731 + 3 * i) h'.mem (by omega)
          h'.stateLe (addr_index (b := 788731) (i := 3 * i)
            ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
              ((get64_set64_ne _ _ (by decide)).trans h'.rdi)))
            ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
              ((get64_set64_ne _ _ (by decide)).trans h15))) rfl) rfl) ?_
        refine call_blockIndex (hQ.code 33 _ rfl) hI (k := k + 8)
          (h'.keeps (l := [.rax, .rcx, .rdx]) (by keeps_set) (by decide))
          (get64_set64_self _ _ _) hc (by omega) fun g2 f2 m2 S2 hg2 h2 hS2 hax2 => ?_
        exact store _ _ _ _ _ (Keeps.trans (by keeps_set) (hg2.mono (by decide))) h2 hS2 hax2
          (by unfold voteBlock; rw [ite_eq_left hlt])
    -- The start: the sixteen quadwords, and the checks.
    refine sub_step (hQ.code 7 _ rfl) (reads_const (v := BitVec.ofNat 64 (8 * 16)) rfl) h6.rsp
      (w := w + BitVec.ofNat 64 (8 * (k + 9)))
      (by rw [← add_qwords w (k + 9) 16]; exact BitVec.add_sub_cancel _ _) fun f _ _ => ?_
    refine mov_step (hQ.code 8 _ rfl) (reads_reg (v := σ)
      ((get64_set64_ne _ _ (by decide)).trans ((hk6 .rdx (by decide)).trans hdx)))
      (mov_step (hQ.code 9 _ rfl) (reads_reg (v := τ) ((get64_set64_ne _ _ (by decide)).trans
        ((get64_set64_ne _ _ (by decide)).trans ((hk6 .rcx (by decide)).trans hcx)))) ?_)
    have h7 := ((h6.move (k + 9)).keeps (l := [.rbx, .r12])
      (g' := ((g6.set64 .rsp (w + BitVec.ofNat 64 (8 * (k + 9)))).set64 .rbx σ).set64 .r12 τ)
      (by keeps_set) (by decide))
    refine regs_named fun g7 e7 => ?_
    have hk7 : Keeps optRegs g g7 := by
      rw [e7]
      exact (((hk6.mono (by decide)).set (by decide) _).set (by decide) _).set (by decide) _
    have hbx7 : g7.get64 .rbx = σ := by rw [e7]; reg_read
    have h127 : g7.get64 .r12 = τ := by rw [e7]; reg_read
    have hdx7 : g7.get64 .rdx = σ := by
      rw [e7]; reg_read; exact (hk6 .rdx (by decide)).trans hdx
    rw [← e7] at h7
    clear e7
    refine call_joined (hQ.code 10 _ rfl) hJ (k := k + 8) h7 (σ := σ.toNat)
      (hdx7.trans hσn.symm) hσl hΔ (by omega) (by omega)
      fun g8 f8 m8 S8 x8 hg8 h8 hS8 hax8 hx8 => ?_
    have hS8l := hS8.1
    have hg08 : Keeps optRegs g g8 := hk7.trans (hg8.mono (by decide))
    have hbx8 := (hg8 .rbx (by decide)).trans hbx7
    have hSS8 : SameAbove (k + 25) S6 S8 := hS8.mono (by omega)
    refine test_step (hQ.code 11 _ rfl) hax8 fun f hz =>
      jz_step _ (hQ.code 12 _ rfl) (hQ.label _ 104 rfl) hz (fun h0 => ?_) fun hne => ?_
    · exact out _ _ _ _ _ _ hg08 h8 hSS8 (.inl ⟨fun hh => hx8.1 h0 hh.2.1, rfl, rfl⟩)
    have hjoin : JoinedAt Δ B σ.toNat := Classical.not_not.1 fun hno => hne (hx8.2 hno)
    refine test_step (hQ.code 13 _ rfl) hbx8 fun f hz =>
      jz_step _ (hQ.code 14 _ rfl) (hQ.label _ 104 rfl) hz (fun h0 => ?_) fun hσ0 => ?_
    · exact out _ _ _ _ _ _ hg08 h8 hSS8 (.inl ⟨fun hh => hh.2.2.1 h0, rfl, rfl⟩)
    refine const_step (hQ.code 15 _ rfl) (c := BitVec.ofNat 64 Δ) Int64.toBitVec_ofNat'
      (mulx_step (hQ.code 16 _ rfl) (x := σ) (y := BitVec.ofNat 64 Δ)
        (w := BitVec.ofNat 64 (Δ * σ.toNat))
        ((get64_set64_ne _ _ (by decide)).trans ((hg8 .rdx (by decide)).trans hdx7))
        (get64_set64_self _ _ _)
        (by rw [toNat_small hΔ, toNat_small (by omega)]) fun u => ?_)
    refine regs_named fun g9 e9 => ?_
    have hg89 : Keeps [.rax, .rcx, .rdx] g8 g9 := by rw [e9]; keeps_set
    have hax9 : g9.get64 .rax = BitVec.ofNat 64 Δ := by rw [e9]; reg_read
    have hdx9 : g9.get64 .rdx = BitVec.ofNat 64 (Δ * σ.toNat) := by rw [e9]; reg_read
    clear e9
    refine add_step (hQ.code 17 _ rfl) (v := BitVec.ofNat 64 (2 * (Δ * σ.toNat)))
      (by rw [hdx9]; exact ofNat_double _) fun f =>
      add_step (hQ.code 18 _ rfl) (v := BitVec.ofNat 64 (2 * (Δ * σ.toNat) + Δ))
        (by
          rw [get64_set64_self, get64_set64_ne _ _ (by decide), hax9]
          exact (BitVec.ofNat_add _ _).symm) fun f =>
      add_step (hQ.code 19 _ rfl) (v := BitVec.ofNat 64 (2 * (2 * (Δ * σ.toNat) + Δ)))
        (by rw [get64_set64_self]; exact ofNat_double _) fun f => ?_
    refine regs_named fun g10 e10 => ?_
    have hg810 : Keeps [.rax, .rcx, .rdx] g8 g10 := by
      rw [e10]; exact ((hg89.set (by decide) _).set (by decide) _).set (by decide) _
    have hdx10 : g10.get64 .rdx = BitVec.ofNat 64 (2 * (2 * (Δ * σ.toNat) + Δ)) := by
      rw [e10]; reg_read
    clear e10
    have h10 := h8.keeps hg810 (by decide)
    have hg010 : Keeps optRegs g g10 := hg08.trans (hg810.mono (by decide))
    have hbx10 := (hg810 .rbx (by decide)).trans hbx8
    refine cmp_step (hQ.code 20 _ rfl) (v := τ)
      (w := BitVec.ofNat 64 (2 * (2 * (Δ * σ.toNat) + Δ)))
      ((hg810 .r12 (by decide)).trans ((hg8 .r12 (by decide)).trans h127)) hdx10
      fun f _ hcf => jae_step _ (hQ.code 21 _ rfl) (hQ.label _ 104 rfl) hcf (fun hge => ?_)
        fun hlt => ?_
    · rw [toNat_small (by omega)] at hge
      exact out _ _ _ _ _ _ hg010 h10 hSS8
        (.inl ⟨fun hh => hge (by have := hh.2.2.2; omega), rfl, rfl⟩)
    rw [toNat_small (by omega)] at hlt
    refine clear_step (hQ.code 22 _ rfl) fun f => clear_step (hQ.code 23 _ rfl) fun f => ?_
    exact votes N 0 _ _ _ _ (Nat.zero_add _) ((hg010.set (by decide) _).set (by decide) _)
      (h10.keeps (l := [.r14, .r15]) (by keeps_set) (by decide)) hSS8
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hbx10))
      ⟨hjoin, hσ0, by omega⟩
      ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (get64_set64_self _ _ _)
      fun j hj => absurd hj (Nat.not_lt_zero _)

/-- A call of `.Loptimistic`. -/
theorem call_optimistic (Δ n committee κ c : Nat) (on : Bool) (hΔ : Δ < 2 ^ 64)
    (hn : n < 2 ^ 64) (hcm : committee < 2 ^ 64) (hcc : c < 2 ^ 64) {i : Nat}
    (hd : P[i]? = some (callTo ".Loptimistic"))
    (hQ : HasAt P (optimistic Δ n committee on) b) (hJ : HasAt P (joined Δ) bj)
    (hI : HasAt P blockIndex bi) (hUV : HasAt P unvetoed bu) (hVA : HasAt P viableAncestor bv)
    (hD : HasAt P deepest bd) (hLS : HasAt P lockSet bl) (hUL : HasAt P (unlock committee) bn)
    (hO : HasAt P viewOpponents bo) (hY : HasAt P viewTally bt)
    (hF : HasAt P (fastLock κ c) bf) (hA : HasAt P lockAdd ba) (hUp : HasAt P updateLatest bp)
    (h : Setup p q w R g m B T S (k + 32)) (hT : IsTable B T) (hw : ParentsFirst (tree B))
    (hc : blockCount B ≤ 16) (hpool : (qwordAt B 788729).toNat ≤ 16)
    {L : List AC.Lock} (hL : LockTable T L) (hLl : L.length < 18)
    {σ τ : BitVec 64} (hdx : g.get64 .rdx = σ) (hcx : g.get64 .rcx = τ)
    (hb : 4 * (Δ * σ.toNat) + 2 * Δ < 2 ^ 64) (hκ : σ.toNat + κ < 2 ^ 64)
    (hk : 8 * (k + 32) ≤ S.length)
    (done : ∀ g' f' m' B' T' S', Keeps lockRegs g g' →
      Setup p q w R g' m' B' T' S' (k + 32) → SameAbove (k + 32) S S' →
      OptimisticLeft Δ n committee κ c on B T L σ τ B' T' →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  call_sub _ hd (hQ.label _ 0 rfl) h hk fun m' S' h' hS' hra =>
    optimistic_exec Δ n committee κ c on hΔ hn hcm hcc hQ hJ hI hUV hVA hD hLS hUL hO hY hF hA
      hUp h' hT hw hc hpool hL hLl ((get64_set64_ne _ _ (by decide)).trans hdx)
      ((get64_set64_ne _ _ (by decide)).trans hcx) hb hκ (by rw [hS'.1]; exact hk) hra
      fun g2 f2 m2 B2 T2 S2 hg2 h2 hS2 hleft =>
      done _ _ _ _ _ _ ((((Keeps.refl (.rsp :: lockRegs) g).set (by decide) _).trans hg2).restore
        (h2.rsp.trans h.rsp.symm)) h2 (hS'.trans (hS2.mono (Nat.le_succ _))) hleft

end

end GoldilocksAsm
