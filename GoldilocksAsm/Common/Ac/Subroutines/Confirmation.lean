module

public import GoldilocksAsm.Common.Ac.Subroutines.PoolView
public import GoldilocksAsm.Common.Ac.Subroutines.Unvetoed
public import GoldilocksAsm.Common.Ac.Subroutines.Unlock
public import GoldilocksAsm.Common.Ac.Subroutines.FastLock
public import GoldilocksAsm.Common.Ac.Subroutines.Latest
import GoldilocksAsm.Common.Ac.Subroutines.BlockTable

/-! # The confirmation update

The execution of `.Lconfirmation` (`Common/Ac/Program.lean`) in kraken's semantics, in any program
that has it and the subroutines it calls: it runs from its first directive to the return address on
the stack and leaves what `ConfirmationLeft` says. The last place of `saved` gets the result of the
update (`savedBytes`); when there is one, `latest_confirmed` moves to it unless a lock vetoes it,
and the lock table gets the live locks with up to two new ones after them. The votes of the view
are read as quadwords here, and the blocks by their indices. Nothing in this file defines how an
instruction executes. -/

public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks
open Kraken (WellFormedLayout)
open Std.ExtHashMap

-- The unifier is not to multiply out the place of a block.
attribute [local irreducible] blockAt

/-! ## What the subroutine computes -/

/-- The quadword `.Lconfirmation` gives `.LpoolView` as the time the support is resolved before,
for the slot `σ` of the call, a slot after 0: `4Δ·(σ − 1) + 2Δ`. -/
@[expose] def confirmationFreeze (Δ : Nat) (σ : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (2 * (2 * (Δ * σ.toNat) - Δ))

/-- The votes of the view table after `.Lconfirmation` has filled it for the slot `σ`: all those of
the pool of the slot before, with those resolved before `confirmationFreeze` as support. The
quadword `u`, which `.LpoolView` gets as its first time, is not read. -/
@[expose] def confirmationView (Δ n : Nat) (B : List UInt8) (σ u : BitVec 64) : List ViewVote :=
  poolViewValue n B σ u (confirmationFreeze Δ σ) 1#64

/-- The confirmation score of the block at index `a`, as `.Lconfirmation` counts it: the votes that
count as its supporters (`.LviewSupporters`). -/
@[expose] def confirmationScoreAt (B : List UInt8) (V : List ViewVote) (a : Nat) : Nat :=
  countTo (SupportsAt B V a) V.length

/-- The confirmation score of the block at index `a` is a strict majority of the voters. -/
@[expose] def MajorityAt (B : List UInt8) (V : List ViewVote) (a : Nat) : Prop :=
  countTo (FirstAt V) V.length < 2 * confirmationScoreAt B V a

/-- The confirmation score of the block at index `a` is half of `committee` or more. -/
@[expose] def HalfAt (committee : Nat) (B : List UInt8) (V : List ViewVote) (a : Nat) : Prop :=
  committee ≤ 2 * confirmationScoreAt B V a

/-- The concrete state with the result of the update in the last place of `saved`: none for the
index 16, and else the root of the block at the index `d`. -/
@[expose] def savedBytes (B : List UInt8) (d : Nat) : List UInt8 :=
  if d = 16 then setQword B 788792 0#64
  else setQword (setQword (setQword B 788792 0#64) 788793 (qwordAt B (102 + 49167 * d))) 788792
    1#64

-- The last place of `saved`: whether a root is saved, and the root.
example : savedAt + 2 * (lockWindowLimit - 1) = 788792 ∧ 8 * 788792 = 6310336 ∧
    8 * 788793 = 6310344 := ⟨rfl, rfl, rfl⟩

theorem length_savedBytes {B : List UInt8} (hB : B.length = 6310912) (d : Nat) :
    (savedBytes B d).length = B.length := by
  unfold savedBytes
  split
  · exact length_setQword _ (by omega)
  · repeat rw [length_setQword _ (by qword_bound)]

/-- No quadword but the last place of `saved` is written. -/
theorem qwordAt_savedBytes {B : List UInt8} (hB : B.length = 6310912) (d : Nat) {j : Nat}
    (h1 : j ≠ 788792) (h2 : j ≠ 788793) : qwordAt (savedBytes B d) j = qwordAt B j := by
  unfold savedBytes
  split
  · exact qwordAt_setQword_ne _ (by omega) h1
  · repeat rw [qwordAt_setQword_ne _ (by qword_bound) (by omega)]

/-- No lock vetoes the block at index `a`, where `dl` is the index of the deepest block a live lock
is on, or 16: the block is in the tree of the frame, and one of the two blocks is an ancestor of
the other. -/
@[expose] def UnvetoedAt (B : List UInt8) (dl a : Nat) : Prop :=
  FrameAt B a ∧ (dl = 16 ∨ AncOf B a dl ∨ AncOf B dl a)

/-- The block at index `a` can get a new lock, for the result at the index `d` and the genesis root
`γ`: no lock vetoes it, it is the result or an ancestor of it, and it is not the genesis block. -/
@[expose] def OnPath (γ : Nat) (B : List UInt8) (dl d a : Nat) : Prop :=
  (UnvetoedAt B dl a ∧ AncOf B a d) ∧ a ≠ indexOf B (BitVec.ofNat 64 γ)

/-- The block at index `a` is the block saved in the place `i` of `saved` or an ancestor of it; a
place with none saved has no such block. The two quadwords of the place `i` start at
`788778 + 2 * i`. -/
@[expose] def SavedAnc (B : List UInt8) (i a : Nat) : Prop :=
  qwordAt B (788778 + 2 * i) ≠ 0#64 ∧ indexOf B (qwordAt B (788779 + 2 * i)) < blockCount B ∧
    AncOf B a (indexOf B (qwordAt B (788779 + 2 * i)))

-- The first place of `saved`.
example : savedAt = 788778 ∧ 8 * 788778 = 6310224 := ⟨rfl, rfl⟩

/-- The locks `Ls` a new lock for the block at index `e` adds to the lock table: none for the index
16, and else the lock `lock` makes of the root of the newest ancestor candidate of the block
(`.LlockAdd`). -/
@[expose] def AddedLock (B : List UInt8) (e : Nat) (lock : Nat → AC.Lock) (Ls : List AC.Lock) :
    Prop :=
  (e = 16 ∧ Ls = []) ∨ (e < blockCount B ∧ ∃ a,
    IsNewestTo (fun y => e < blockCount B ∧ AncOf B y e ∧ CandidateAt B y) (blockCount B) a ∧
    Ls = [lock (blockRoot B a)])

/-- What `.Lconfirmation` leaves, for the parameters `Δ`, `k` (`κ`) and `c` of the AC, the number
`n` of validators, the parameter `committeeSize`, `committee`, and the genesis root `γ`, from the
concrete state `B` and the tables `T`, whose lock table holds the locks `L`, for the slot `σ`: the
concrete state `B'` and the tables `T'`. The block table is as it was. The result is at the index
`d`: the deepest block with a majority in the view of the update. With no result, none is saved and
the locks stay. Else its root is saved (`B₁`), `latest_confirmed` moves to it unless the deepest
block `dl` of the live locks vetoes it, and the lock table holds the live locks and, after them, a
fast lock of the slot `σ − 1` for the deepest block `df` of the path with half of `committee`, and
a lock that is not fast for the deepest block `ds` of the path that is an ancestor of each saved
block of the places from `8 − κ` to 6, each when there is one. -/
@[expose] def ConfirmationLeft (Δ n committee κ c γ : Nat) (B T : List UInt8) (L : List AC.Lock)
    (σ : BitVec 64) (B' T' : List UInt8) : Prop :=
  T'.length = T.length ∧ (∀ j, j < 21 → qwordAt T' j = qwordAt T j) ∧
    ∃ u d, IsDeepest n B (MajorityAt B (confirmationView Δ n B σ u)) d ∧
      ((d = 16 ∧ B' = savedBytes B 16 ∧ LockTable T' L) ∨
        (d < blockCount B ∧ ∃ B₁ dl, B₁ = savedBytes B d ∧
          IsDeepest n B₁ (LockSetAt n B₁ L σ.toNat False) dl ∧
          ((¬ UnvetoedAt B₁ dl d ∧ B' = B₁) ∨ (UnvetoedAt B₁ dl d ∧ B' = latestBytes B₁ d)) ∧
          ∃ df ds Lf Ls,
            IsDeepest n B' (fun a => HalfAt committee B (confirmationView Δ n B σ u) a ∧
              OnPath γ B₁ dl d a) df ∧
            IsDeepest n B' (fun a => OnPath γ B₁ dl d a ∧
              ∀ i, 8 - κ ≤ i → i < 7 → SavedAnc B' i a) ds ∧
            AddedLock B' df (fun r =>
              { block := r, slot := σ.toNat - 1, fast := true
                expiry := tableExpiry κ c (liveLocksValue (absValue n B') L σ.toNat)
                  (σ.toNat - 1) }) Lf ∧
            AddedLock B' ds (fun r =>
              { block := r, slot := σ.toNat - 1, fast := false, expiry := σ.toNat - 1 + κ }) Ls ∧
            LockTable T' (liveLocksValue (absValue n B') L σ.toNat ++ Lf ++ Ls)))

/-! ## Sets, indices and slots -/

/-- A set without one of its elements: the bit is set and then flipped. -/
theorem Bits.without {x : BitVec 64} {φ : Nat → Prop} (h : Bits x φ) {i : Nat} (hi : i < 64) :
    Bits ((x ||| 1#64 <<< i) ^^^ 1#64 <<< i) fun a => φ a ∧ a ≠ i := fun a ha => by
  have h1 := Bits.one hi a ha
  have h2 := h a ha
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_or]
  by_cases e : a = i
  · rw [h1.2 e, Bool.or_true]
    exact ⟨fun hh => absurd hh (by decide), fun hh => absurd e hh.2⟩
  · have h3 : (1#64 <<< i).getLsbD a = false := by
      cases hb : (1#64 <<< i).getLsbD a with
      | false => rfl
      | true => exact absurd (h1.1 hb) e
    rw [h3, Bool.or_false, Bool.xor_false]
    exact ⟨fun hh => ⟨h2.1 hh, e⟩, fun hh => h2.2 hh.1⟩

/-- The index of the block with a root depends on the part of `Σ` alone. -/
theorem indexOf_of_sigma {B B' : List UInt8} (hc : blockCount B ≤ 16)
    (h : ∀ j, j < sigmaQwords → qwordAt B' j = qwordAt B j) (r : BitVec 64) :
    indexOf B' r = indexOf B r := by
  have hs : sigmaQwords = 786774 := rfl
  unfold indexOf
  rw [blockCount_of_sigma h]
  have key : ∀ k, k ≤ 16 → indexTo B' r k = indexTo B r k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      show (if qwordAt B' (blockAt k) = r then k else indexTo B' r k) =
        (if qwordAt B (blockAt k) = r then k else indexTo B r k)
      rw [h (blockAt k) (by have := blockAt_eq k; omega), ih (by omega)]
  exact key _ hc

/-- The slot before a slot after 0. -/
theorem toNat_pred {σ : BitVec 64} (h : σ ≠ 0#64) : (σ - 1#64).toNat = σ.toNat - 1 := by
  have h0 : σ.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
  have hl := σ.isLt
  rw [BitVec.toNat_sub]
  show (2 ^ 64 - 1 + σ.toNat) % 2 ^ 64 = _
  omega

/-! ## The execution -/

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop}
  {b bpv bi bva bvs bt bsu bd bu bv bl bp bn bo bf ba : Nat}
  {s : MachineData} {f : StatusFlags} {p q w : BitVec 64} {R : Mem 64 → Prop} {g : Reg64s}
  {m : Mem 64} {B T S : List UInt8} {k : Nat} {ra : Int64}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

/-- The registers `.Lconfirmation` writes before it restores those it keeps. -/
private abbrev updateRegs : List Reg64 :=
  [.rsp, .rbx, .rbp, .r12, .r13, .r14, .r15, .rax, .rcx, .rdx, .r8, .r9, .r10, .r11]

/-- The registers the turn of one block writes. -/
private abbrev turnRegs : List Reg64 := [.rax, .rcx, .rdx, .r8, .r9, .r10, .r14, .r15]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`.Lconfirmation`**: the confirmation update of the slot before the slot in `rdx`, a slot after
0. The stack has the six registers the subroutine keeps below the return address, and below them
what `.Lunlock` uses. The lock table has room for two more locks. -/
theorem confirmation_exec (Δ n committee κ c γ : Nat) (hΔ : Δ < 2 ^ 64) (hn : n < 2 ^ 64)
    (hcm : committee < 2 ^ 64) (hcc : c < 2 ^ 64)
    (hQ : HasAt P (confirmation Δ κ γ committee) b) (hPV : HasAt P (poolView n) bpv)
    (hI : HasAt P blockIndex bi) (hVA' : HasAt P viewAdd bva) (hVS : HasAt P viewSeal bvs)
    (hY : HasAt P viewTally bt) (hSu : HasAt P viewSupporters bsu) (hD : HasAt P deepest bd)
    (hUV : HasAt P unvetoed bu) (hVA : HasAt P viableAncestor bv) (hLS : HasAt P lockSet bl)
    (hUp : HasAt P updateLatest bp) (hUL : HasAt P (unlock committee) bn)
    (hO : HasAt P viewOpponents bo) (hF : HasAt P (fastLock κ c) bf) (hA : HasAt P lockAdd ba)
    (h : Setup p q w R g m B T S (k + 15)) (hT : IsTable B T) (hw : ParentsFirst (tree B))
    (hc : blockCount B ≤ 16) (hpool : (qwordAt B 788680).toNat ≤ 16)
    {L : List AC.Lock} (hL : LockTable T L) (hLl : L.length ≤ 16)
    {σ : BitVec 64} (hdx : g.get64 .rdx = σ) (hσ0 : σ ≠ 0#64)
    (hb : 4 * (Δ * σ.toNat) + 2 * Δ < 2 ^ 64) (hκ : σ.toNat + κ < 2 ^ 64)
    (hk : 8 * (k + 16) ≤ S.length) (hra : qwordAt S (k + 15) = ra.toBitVec)
    (done : ∀ g' f' m' B' T' S', Keeps (.rsp :: lockRegs) g g' →
      Setup p q w R g' m' B' T' S' (k + 16) → SameAbove (k + 15) S S' →
      ConfirmationLeft Δ n committee κ c γ B T L σ B' T' → Runs ⟨stateOf s g' f' m', ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have hBl := h.stateLength
  have hTl := h.tableLength
  have hbc : blockCount B = (qwordAt B 97).toNat := rfl
  have hsq : sigmaQwords = 786774 := rfl
  have hσl := σ.isLt
  have hσ1 : 1 ≤ σ.toNat := Nat.pos_of_ne_zero fun e => hσ0 (BitVec.eq_of_toNat_eq e)
  have hΔσ : Δ ≤ Δ * σ.toNat := Nat.le_mul_of_pos_right Δ hσ1
  obtain ⟨ρ, hρ⟩ : ∃ ρ, σ - 1#64 = ρ := ⟨_, rfl⟩
  have hρn : ρ.toNat = σ.toNat - 1 := by rw [← hρ]; exact toNat_pred hσ0
  have hxn : (ρ + BitVec.ofNat 64 κ).toNat = σ.toNat - 1 + κ := by
    rw [BitVec.toNat_add, hρn, BitVec.toNat_ofNat]; omega
  have hsub : BitVec.ofNat 64 (2 * (Δ * σ.toNat)) - BitVec.ofNat 64 Δ =
      BitVec.ofNat 64 (2 * (Δ * σ.toNat) - Δ) := by
    have e : BitVec.ofNat 64 (2 * (Δ * σ.toNat)) =
        BitVec.ofNat 64 (2 * (Δ * σ.toNat) - Δ) + BitVec.ofNat 64 Δ := by
      rw [← BitVec.ofNat_add]; congr 1; omega
    rw [e]; exact BitVec.add_sub_cancel _ _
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
  have hS6 : SameAbove (k + 15) S S6 :=
    ((((a1.trans (a2.mono (by omega))).trans (a3.mono (by omega))).trans
      (a4.mono (by omega))).trans (a5.mono (by omega))).trans (a6.mono (by omega))
  have hS6l := hS6.1
  have sbx : qwordAt S6 (k + 14) = g.get64 .rbx :=
    (a6.2 _ (by omega)).trans ((a5.2 _ (by omega)).trans ((a4.2 _ (by omega)).trans
      ((a3.2 _ (by omega)).trans ((a2.2 _ (by omega)).trans q1))))
  have sbp : qwordAt S6 (k + 13) = g.get64 .rbp :=
    (a6.2 _ (by omega)).trans ((a5.2 _ (by omega)).trans ((a4.2 _ (by omega)).trans
      ((a3.2 _ (by omega)).trans q2)))
  have s12 : qwordAt S6 (k + 12) = g.get64 .r12 :=
    (a6.2 _ (by omega)).trans ((a5.2 _ (by omega)).trans ((a4.2 _ (by omega)).trans q3))
  have s13 : qwordAt S6 (k + 11) = g.get64 .r13 :=
    (a6.2 _ (by omega)).trans ((a5.2 _ (by omega)).trans q4)
  have s14 : qwordAt S6 (k + 10) = g.get64 .r14 := (a6.2 _ (by omega)).trans q5
  clear a1 a2 a3 a4 a5 a6 q1 q2 q3 q4 q5 k1 k2 k3 k4 k5 k6 h1 h2 h3 h4 h5
  -- The end: the six registers come back.
  have out : ∀ g' f' m' B' T' S', Keeps updateRegs g g' → Setup p q w R g' m' B' T' S' (k + 9) →
      SameAbove (k + 9) S6 S' → ConfirmationLeft Δ n committee κ c γ B T L σ B' T' →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 109)⟩ := by
    intro g' f' m' B' T' S' hg h' hSS hleft
    have hS'l := hSS.1
    refine label_step (hQ.code 109 _ rfl) ?_
    refine pop_step (hQ.code 110 _ rfl) h'.stack (k := k + 9) (by omega) h'.stackLength
      h'.rsp ((hSS.2 _ (Nat.le_refl _)).trans q6) ?_
    have hp1 := h'.pop .r15 (by decide) (g.get64 .r15)
    refine pop_step (hQ.code 111 _ rfl) hp1.stack (k := k + 10) (by omega) hp1.stackLength
      hp1.rsp ((hSS.2 _ (by omega)).trans s14) ?_
    have hp2 := hp1.pop .r14 (by decide) (g.get64 .r14)
    refine pop_step (hQ.code 112 _ rfl) hp2.stack (k := k + 11) (by omega) hp2.stackLength
      hp2.rsp ((hSS.2 _ (by omega)).trans s13) ?_
    have hp3 := hp2.pop .r13 (by decide) (g.get64 .r13)
    refine pop_step (hQ.code 113 _ rfl) hp3.stack (k := k + 12) (by omega) hp3.stackLength
      hp3.rsp ((hSS.2 _ (by omega)).trans s12) ?_
    have hp4 := hp3.pop .r12 (by decide) (g.get64 .r12)
    refine pop_step (hQ.code 114 _ rfl) hp4.stack (k := k + 13) (by omega) hp4.stackLength
      hp4.rsp ((hSS.2 _ (by omega)).trans sbp) ?_
    have hp5 := hp4.pop .rbp (by decide) (g.get64 .rbp)
    refine pop_step (hQ.code 115 _ rfl) hp5.stack (k := k + 14) (by omega) hp5.stackLength
      hp5.rsp ((hSS.2 _ (by omega)).trans sbx) ?_
    have hp6 := hp5.pop .rbx (by decide) (g.get64 .rbx)
    refine return_sub (hQ.code 116 _ rfl) hp6 (by omega)
      (((hSS.2 _ (by omega)).trans (hS6.2 _ (Nat.le_refl _))).trans hra) fun h'' => ?_
    refine done _ _ _ _ _ _ ?_ h'' (hS6.trans (hSS.mono (by omega))) hleft
    intro r hr
    cases r <;> first
      | exact absurd (by decide) hr
      | (reg_read; done)
      | (reg_read; exact hg _ (by decide))
  -- After the loop over the blocks: the result, what is saved, and the locks.
  have result : ∀ u g' f' m' T2 S' y14 y15, Keeps updateRegs g g' →
      Setup p q w R g' m' B T2 S' (k + 9) → SameAbove (k + 9) S6 S' → g'.get64 .rbx = σ →
      g'.get64 .r14 = y14 → g'.get64 .r15 = y15 → IsTable B T2 → LockTable T2 L →
      T2.length = T.length → (∀ j, j < 21 → qwordAt T2 j = qwordAt T j) →
      BlockSet B y14 (MajorityAt B (confirmationView Δ n B σ u)) →
      BlockSet B y15 (HalfAt committee B (confirmationView Δ n B σ u)) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 40)⟩ := by
    intro u g' f' m' T2 S' y14 y15 hg h' hSS hbx h14 h15 hT2 hL2 hl2 hs2 hy14 hy15
    have hS'l := hSS.1
    have hT2l := h'.tableLength
    refine label_step (hQ.code 40 _ rfl) (move_step (hQ.code 41 _ rfl) h14 ?_)
    refine call_deepest n (hQ.code 42 _ rfl) hD (k := k + 8)
      (h'.keeps (l := [.rdx]) (by keeps_set) (by decide)) hT2 hw hy14 (get64_set64_self _ _ _)
      hc (by omega) fun gd fd md Sd d hgd hd' hSd haxd hdeep => ?_
    have hSdl := hSd.1
    have hg0d : Keeps updateRegs g gd := (hg.set (by decide) _).trans (hgd.mono (by decide))
    have hbxd : gd.get64 .rbx = σ :=
      (hgd .rbx (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hbx)
    have h15d : gd.get64 .r15 = y15 :=
      (hgd .r15 (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h15)
    have hd16 : d ≤ 16 := by rcases hdeep with ⟨e0, -⟩ | ⟨e0, -⟩ <;> omega
    refine move_step (hQ.code 43 _ rfl) haxd (clear_step (hQ.code 44 _ rfl) fun f => ?_)
    refine regs_named fun g1 e1 => ?_
    have hgd1 : Keeps [.r13, .rax] gd g1 := by rw [e1]; keeps_set
    have h131 : g1.get64 .r13 = BitVec.ofNat 64 d := by rw [e1]; reg_read
    have hax1 : g1.get64 .rax = 0#64 := by rw [e1]; reg_read
    clear e1
    have h1 := hd'.keeps hgd1 (by decide)
    have hg01 : Keeps updateRegs g g1 := hg0d.trans (hgd1.mono (by decide))
    have hbx1 := (hgd1 .rbx (by decide)).trans hbxd
    have h151 := (hgd1 .r15 (by decide)).trans h15d
    have hSS1 : SameAbove (k + 9) S6 Sd := hSS.trans hSd
    -- None is saved.
    refine store_step 788792 (hQ.code 45 _ rfl) h1.mem (by omega) h1.stateLe
      (addr_of h1.rdi rfl) hax1 fun m2 hm2 => ?_
    have h2 := h1.setState hm2 (length_setQword _ (by omega))
    have hB0 := h2.stateLength
    refine cmp_const_step (hQ.code 46 _ rfl) h131 (c := BitVec.ofNat 64 16) rfl
      fun f hz _ => jz_step _ (hQ.code 47 _ rfl) (hQ.label _ 109 rfl) hz (fun heq => ?_)
        fun hne => ?_
    · have he' : d = 16 := by
        have := congrArg BitVec.toNat heq
        rwa [toNat_small (by omega), toNat_small (by decide)] at this
      exact out _ _ _ _ _ _ hg01 h2 hSS1
        ⟨hl2, hs2, u, d, hdeep, .inl ⟨he', by unfold savedBytes; exact (ite_eq_left rfl).symm, hL2⟩⟩
    have hd' : d ≠ 16 := fun e0 => hne (by rw [e0])
    have hdc : d < blockCount B := by rcases hdeep with ⟨e0, -⟩ | ⟨e0, -⟩ <;> omega
    -- The root of the result is saved.
    refine move_step (hQ.code 48 _ rfl) h131 (const_step (hQ.code 49 _ rfl)
      (c := BitVec.ofNat 64 49167) rfl ?_)
    refine mulx_step (hQ.code 50 _ rfl) (x := BitVec.ofNat 64 d) (y := BitVec.ofNat 64 49167)
      (w := BitVec.ofNat 64 (49167 * d))
      ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (get64_set64_self _ _ _)
      (by rw [toNat_small (by omega), toNat_small (by omega), toNat_small (by omega)])
      fun u' => ?_
    refine regs_named fun g3 e3 => ?_
    have hg13 : Keeps [.rdx, .rcx, .r8] g1 g3 := by rw [e3]; keeps_set
    have hcx3 : g3.get64 .rcx = BitVec.ofNat 64 (49167 * d) := by rw [e3]; reg_read
    clear e3
    have h3 := h2.keeps hg13 (by decide)
    refine mov_step (hQ.code 51 _ rfl) (reads_index (102 + 49167 * d) h3.mem (by omega)
      h3.stateLe (addr_index (b := 102) (i := 49167 * d) h3.rdi hcx3 rfl) rfl) ?_
    refine store_step 788793 (hQ.code 52 _ rfl) h3.mem (by omega) h3.stateLe
      (addr_of ((get64_set64_ne _ _ (by decide)).trans h3.rdi) rfl) (get64_set64_self _ _ _)
      fun m4 hm4 => ?_
    have h4 := (h3.keeps (l := [.rax]) (by keeps_set) (by decide)).setState hm4
      (length_setQword _ (by omega))
    have hB4 := h4.stateLength
    refine const_step (hQ.code 53 _ rfl) (c := 1#64) rfl ?_
    refine store_step 788792 (hQ.code 54 _ rfl) h4.mem (by omega) h4.stateLe
      (addr_of ((get64_set64_ne _ _ (by decide)).trans h4.rdi) rfl) (get64_set64_self _ _ _)
      fun m5 hm5 => ?_
    have h5 := (h4.keeps (l := [.rax]) (by keeps_set) (by decide)).setState hm5
      (length_setQword _ (by omega))
    have eB1 : setQword (setQword (setQword B 788792 0#64) 788793
        (qwordAt (setQword B 788792 0#64) (102 + 49167 * d))) 788792 1#64 = savedBytes B d := by
      unfold savedBytes
      rw [ite_eq_right hd', qwordAt_setQword_ne _ (by omega) (by omega)]
    obtain ⟨B1, hB1⟩ : ∃ B1, B1 = savedBytes B d := ⟨_, rfl⟩
    rw [eB1, ← hB1] at h5
    clear eB1 h4 hB4 hm4 hm5 h3 h2 hm2 hB0 h1
    refine regs_named fun g5 e5 => ?_
    have hg35 : Keeps [.rax] g3 g5 := by rw [e5]; keeps_set
    clear e5
    have h5 := h5.keeps hg35 (by decide)
    have hg05 : Keeps updateRegs g g5 :=
      (hg01.trans (hg13.mono (by decide))).trans (hg35.mono (by decide))
    have hbx5 : g5.get64 .rbx = σ := (hg35 .rbx (by decide)).trans
      ((hg13 .rbx (by decide)).trans hbx1)
    have h135 : g5.get64 .r13 = BitVec.ofNat 64 d := (hg35 .r13 (by decide)).trans
      ((hg13 .r13 (by decide)).trans h131)
    have h155 : g5.get64 .r15 = y15 := (hg35 .r15 (by decide)).trans
      ((hg13 .r15 (by decide)).trans h151)
    have hB1l := h5.stateLength
    have hq1 : ∀ j, j ≠ 788792 → j ≠ 788793 → qwordAt B1 j = qwordAt B j := by
      rw [hB1]; exact fun j e1 e2 => qwordAt_savedBytes hBl d e1 e2
    have hsig1 : ∀ j, j < sigmaQwords → qwordAt B1 j = qwordAt B j :=
      fun j hj => hq1 j (by omega) (by omega)
    have hbc1 : blockCount B1 = blockCount B := blockCount_of_sigma hsig1
    have hc1 : blockCount B1 ≤ 16 := by rw [hbc1]; exact hc
    have hw1 : ParentsFirst (tree B1) := by
      rw [tree_of_sigma (show blockCount B ≤ blockCapacity from hc) hsig1]; exact hw
    have hT_1 : IsTable B1 T2 := hT2.of_sigma hc hsig1
    have hdc1 : d < blockCount B1 := by omega
    -- The blocks no lock vetoes.
    refine move_step (hQ.code 55 _ rfl) hbx5 ?_
    refine call_unvetoed n (hQ.code 56 _ rfl) hUV hI hVA hD hLS (k := k + 4)
      (h5.keeps (l := [.rdx]) (by keeps_set) (by decide)) hT_1 hw1 hc1 hL2 (by omega) (σ := σ)
      (get64_set64_self _ _ _) (by omega) fun gv fv mv Sv x dl hgv hv hSv haxv hdl hx => ?_
    have hSvl := hSv.1
    have hg0v : Keeps updateRegs g gv := (hg05.set (by decide) _).trans (hgv.mono (by decide))
    have hbxv : gv.get64 .rbx = σ :=
      (hgv .rbx (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hbx5)
    have h13v : gv.get64 .r13 = BitVec.ofNat 64 d :=
      (hgv .r13 (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h135)
    have h15v : gv.get64 .r15 = y15 :=
      (hgv .r15 (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h155)
    have hSSv : SameAbove (k + 9) S6 Sv := hSS1.trans (hSv.mono (by omega))
    have hxu : BlockSet B1 x (UnvetoedAt B1 dl) := hx
    clear hx hgv hg05 hbx5 h135 h155 h5
    -- From the chain of the result on: the path, the saved blocks, and the new locks.
    have chain : ∀ g' f' m' B2 S', Keeps updateRegs g g' →
        Setup p q w R g' m' B2 T2 S' (k + 9) → SameAbove (k + 9) S6 S' → g'.get64 .rbx = σ →
        g'.get64 .r12 = x → g'.get64 .r13 = BitVec.ofNat 64 d → g'.get64 .r15 = y15 →
        (∀ j, j ≠ 788859 → qwordAt B2 j = qwordAt B1 j) →
        ((¬ UnvetoedAt B1 dl d ∧ B2 = B1) ∨ (UnvetoedAt B1 dl d ∧ B2 = latestBytes B1 d)) →
        Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 64)⟩ := by
      intro g' f' m' B2 S' hg h' hSS hbx h12 h13 h15 hq2 hB2
      have hS'l := hSS.1
      have hB2l := h'.stateLength
      have hsig2 : ∀ j, j < sigmaQwords → qwordAt B2 j = qwordAt B1 j :=
        fun j hj => hq2 j (by omega)
      have hbc2 : blockCount B2 = blockCount B1 := blockCount_of_sigma hsig2
      have hc2 : blockCount B2 ≤ 16 := by rw [hbc2]; exact hc1
      have hw2 : ParentsFirst (tree B2) := by
        rw [tree_of_sigma (show blockCount B1 ≤ blockCapacity from hc1) hsig2]; exact hw1
      have hT_2 : IsTable B2 T2 := hT_1.of_sigma hc1 hsig2
      have hig : indexOf B2 (BitVec.ofNat 64 γ) = indexOf B1 (BitVec.ofNat 64 γ) :=
        indexOf_of_sigma hc1 hsig2 _
      have hig16 := indexOf_le hc2 (BitVec.ofNat 64 γ)
      refine label_step (hQ.code 64 _ rfl) (and_step (hQ.code 65 _ rfl)
        (reads_index d h'.table (by omega) h'.tableLe (entry_addr h'.rsi h13) rfl) h12
        fun f => ?_)
      refine const_step (hQ.code 66 _ rfl) (c := BitVec.ofNat 64 γ) Int64.toBitVec_ofNat' ?_
      refine call_blockIndex (hQ.code 67 _ rfl) hI (k := k + 8)
        (h'.keeps (l := [.r12, .rdx]) (by keeps_set) (by decide)) (get64_set64_self _ _ _) hc2
        (by omega) fun gi fi mi Si hgi hi hSi haxi => ?_
      have hSil := hSi.1
      refine const_step (hQ.code 68 _ rfl) (c := 1#64) rfl ?_
      refine shlx_step (hQ.code 69 _ rfl) (x := 1#64)
        (k := indexOf B2 (BitVec.ofNat 64 γ)) (get64_set64_self _ _ _)
        ((congrArg BitVec.toNat ((get64_set64_ne _ _ (by decide)).trans haxi)).trans
          (toNat_small (by omega))) (by omega) ?_
      refine regs_named fun g8 e8 => ?_
      have hgi8 : Keeps [.rcx] gi g8 := by rw [e8]; keeps_set
      have hcx8 : g8.get64 .rcx = 1#64 <<< indexOf B2 (BitVec.ofNat 64 γ) := by
        rw [e8]; reg_read
      clear e8
      have h128 : g8.get64 .r12 = x &&& qwordAt T2 d :=
        (hgi8 .r12 (by decide)).trans ((hgi .r12 (by decide)).trans
          ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)))
      have h158 : g8.get64 .r15 = y15 :=
        (hgi8 .r15 (by decide)).trans ((hgi .r15 (by decide)).trans
          ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h15)))
      have hbx8 : g8.get64 .rbx = σ :=
        (hgi8 .rbx (by decide)).trans ((hgi .rbx (by decide)).trans
          ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hbx)))
      have hg08 : Keeps updateRegs g g8 :=
        (((hg.set (by decide) _).set (by decide) _).trans (hgi.mono (by decide))).trans
          (hgi8.mono (by decide))
      have h8 := hi.keeps hgi8 (by decide)
      have hSS8 : SameAbove (k + 9) S6 Si := hSS.trans hSi
      obtain ⟨pv, hpve⟩ : ∃ pv, pv = ((x &&& qwordAt T2 d) |||
          1#64 <<< indexOf B2 (BitVec.ofNat 64 γ)) ^^^
          1#64 <<< indexOf B2 (BitVec.ofNat 64 γ) := ⟨_, rfl⟩
      have hpv : Bits pv (fun a => a < blockCount B1 ∧ OnPath γ B1 dl d a) := by
        rw [hpve]
        refine ((hxu.and (hT_1.entry d (by omega))).without
          (i := indexOf B2 (BitVec.ofNat 64 γ)) (by omega)).congr fun a _ => ?_
        exact ⟨fun hh => ⟨hh.1.1.1, ⟨hh.1.1.2, hh.1.2.2.2⟩, by rw [← hig]; exact hh.2⟩,
          fun hh => ⟨⟨⟨hh.1, hh.2.1.1⟩, hh.1, hdc1, hh.2.1.2⟩, by rw [hig]; exact hh.2.2⟩⟩
      refine or_step (hQ.code 70 _ rfl) (reads_reg hcx8) h128 fun f => ?_
      refine xor_step (hQ.code 71 _ rfl)
        (reads_reg ((get64_set64_ne _ _ (by decide)).trans hcx8)) (get64_set64_self _ _ _)
        fun f => ?_
      rw [← hpve]
      refine and_step (hQ.code 72 _ rfl) (reads_reg (get64_set64_self _ _ _))
        ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h158))
        fun f => ?_
      refine move_step (hQ.code 73 _ rfl)
        ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) ?_
      refine const_step (hQ.code 74 _ rfl) (c := BitVec.ofNat 64 (2 * (8 - κ)))
        Int64.toBitVec_ofNat' ?_
      refine regs_named fun g9 e9 => ?_
      have hg89 : Keeps [.r12, .r15, .r14, .rbp] g8 g9 := by
        rw [e9]
        exact (((((Keeps.refl _ g8).set (by decide) _).set (by decide) _).set (by decide) _).set
          (by decide) _).set (by decide) _
      have h149 : g9.get64 .r14 = pv := by rw [e9]; reg_read
      have h159 : g9.get64 .r15 = y15 &&& pv := by rw [e9]; reg_read
      have hbp9 : g9.get64 .rbp = BitVec.ofNat 64 (2 * (8 - κ)) := by rw [e9]; reg_read
      clear e9
      have h9 := h8.keeps hg89 (by decide)
      have hg09 : Keeps updateRegs g g9 := hg08.trans (hg89.mono (by decide))
      have hbx9 := (hg89 .rbx (by decide)).trans hbx8
      have hy15' : BlockSet B2 (y15 &&& pv) (fun a =>
          HalfAt committee B (confirmationView Δ n B σ u) a ∧ OnPath γ B1 dl d a) :=
        (hy15.and hpv).congr fun a _ =>
          ⟨fun hh => ⟨by omega, hh.1.2, hh.2.2⟩, fun hh => ⟨⟨by omega, hh.2.1⟩, by omega, hh.2.2⟩⟩
      clear hg08 hbx8 h158 h128 hcx8 hgi8 h8 hgi hi haxi hg h' hbx h12 h13 h15
      -- The live locks and the new ones.
      have locks : ∀ g' f' m' S' y, Keeps updateRegs g g' →
          Setup p q w R g' m' B2 T2 S' (k + 9) → SameAbove (k + 9) S6 S' →
          g'.get64 .rbx = σ → g'.get64 .r14 = y → g'.get64 .r15 = y15 &&& pv →
          Bits y (fun a => a < blockCount B1 ∧ OnPath γ B1 dl d a ∧
            ∀ i, 8 - κ ≤ i → i < 7 → SavedAnc B2 i a) →
          Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 87)⟩ := by
        intro g' f' m' S' y hg h' hSS hbx h14 h15 hy
        have hS'l := hSS.1
        refine label_step (hQ.code 87 _ rfl) (move_step (hQ.code 88 _ rfl) hbx
          (clear_step (hQ.code 89 _ rfl) fun f => ?_))
        refine call_liveLocks n committee hcm (hQ.code 90 _ rfl) hUL hI hVA hO hY (k := k)
          (h'.keeps (l := [.rdx, .rcx]) (by keeps_set) (by decide)) hT_2 hw2 hc2 hL2 (by omega)
          ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
          (get64_set64_self _ _ _) (by omega)
          fun gu fu mu Tu Su hgu hu hSu hLu hlu hsu => ?_
        have hSul := hSu.1
        have hL1l : (liveLocksValue (absValue n B2) L σ.toNat).length ≤ L.length :=
          List.length_filterMap_le _ _
        have hTu : IsTable B2 Tu := hT_2.of_same fun j hj => hsu j (by omega)
        have hg0u : Keeps updateRegs g gu :=
          ((hg.set (by decide) _).set (by decide) _).trans (hgu.mono (by decide))
        have hbxu : gu.get64 .rbx = σ := (hgu .rbx (by decide)).trans
          ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hbx))
        have h14u : gu.get64 .r14 = y := (hgu .r14 (by decide)).trans
          ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h14))
        have h15u : gu.get64 .r15 = y15 &&& pv := (hgu .r15 (by decide)).trans
          ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h15))
        refine dec_step (hQ.code 91 _ rfl) (v := ρ) (by rw [hbxu]; exact hρ) fun f _ => ?_
        refine move_step (hQ.code 92 _ rfl) ((get64_set64_ne _ _ (by decide)).trans h15u) ?_
        refine call_deepest n (hQ.code 93 _ rfl) hD (k := k + 8)
          (hu.keeps (l := [.rbx, .rdx]) (by keeps_set) (by decide)) hTu hw2 hy15'
          (get64_set64_self _ _ _) hc2 (by omega) fun ge fe me Se df hge he hSe haxe hdf => ?_
        have hSel := hSe.1
        have hdf16 : df ≤ 16 := by rcases hdf with ⟨e0, -⟩ | ⟨e0, -⟩ <;> omega
        have hg0e : Keeps updateRegs g ge :=
          ((hg0u.set (by decide) _).set (by decide) _).trans (hge.mono (by decide))
        have hbxe : ge.get64 .rbx = ρ := (hge .rbx (by decide)).trans
          ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
        have h14e : ge.get64 .r14 = y := (hge .r14 (by decide)).trans
          ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h14u))
        have hSSe : SameAbove (k + 9) S6 Se :=
          (hSS.trans hSu).trans (hSe.mono (by omega))
        have hys : BlockSet B2 y (fun a => OnPath γ B1 dl d a ∧
            ∀ i, 8 - κ ≤ i → i < 7 → SavedAnc B2 i a) :=
          hy.congr fun a _ => by rw [hbc2]
        clear hg hbx h14 h15 h' hgu hbxu h14u h15u hy hge
        -- The lock that is not fast.
        have slow : ∀ g' f' m' T' S' Lf, Keeps updateRegs g g' →
            Setup p q w R g' m' B2 T' S' (k + 9) → SameAbove (k + 9) S6 S' →
            g'.get64 .rbx = ρ → g'.get64 .r14 = y → IsTable B2 T' →
            LockTable T' (liveLocksValue (absValue n B2) L σ.toNat ++ Lf) → Lf.length ≤ 1 →
            T'.length = T.length → (∀ j, j < 21 → qwordAt T' j = qwordAt T j) →
            AddedLock B2 df (fun r =>
              { block := r, slot := σ.toNat - 1, fast := true
                expiry := tableExpiry κ c (liveLocksValue (absValue n B2) L σ.toNat)
                  (σ.toNat - 1) }) Lf →
            Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 99)⟩ := by
          intro g' f' m' T' S' Lf hg h' hSS hbx h14 hT' hLT hLfl hlT hsT hAf
          have hS'l := hSS.1
          refine label_step (hQ.code 99 _ rfl) (move_step (hQ.code 100 _ rfl) h14 ?_)
          refine call_deepest n (hQ.code 101 _ rfl) hD (k := k + 8)
            (h'.keeps (l := [.rdx]) (by keeps_set) (by decide)) hT' hw2 hys
            (get64_set64_self _ _ _) hc2 (by omega)
            fun gs fs ms Ss ds hgs hs hSs haxs hds => ?_
          have hSsl := hSs.1
          have hds16 : ds ≤ 16 := by rcases hds with ⟨e0, -⟩ | ⟨e0, -⟩ <;> omega
          have hg0s : Keeps updateRegs g gs :=
            (hg.set (by decide) _).trans (hgs.mono (by decide))
          have hbxs : gs.get64 .rbx = ρ :=
            (hgs .rbx (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hbx)
          have hSSs : SameAbove (k + 9) S6 Ss := hSS.trans hSs
          refine cmp_const_step (hQ.code 102 _ rfl) haxs (c := BitVec.ofNat 64 16) rfl
            fun f hz _ => jz_step _ (hQ.code 103 _ rfl) (hQ.label _ 109 rfl) hz
              (fun heq => ?_) fun hne => ?_
          · have he' : ds = 16 := by
              have := congrArg BitVec.toNat heq
              rwa [toNat_small (by omega), toNat_small (by decide)] at this
            exact out _ _ _ _ _ _ hg0s hs hSSs
              ⟨hlT, hsT, u, d, hdeep, .inr ⟨hdc, B1, dl, hB1, hdl, hB2, df, ds, Lf, [], hdf, hds,
                hAf, .inl ⟨he', rfl⟩, by rw [List.append_nil]; exact hLT⟩⟩
          have he' : ds ≠ 16 := fun e0 => hne (by rw [e0])
          have hdsc : ds < blockCount B2 := by rcases hds with ⟨e0, -⟩ | ⟨e0, -⟩ <;> omega
          refine move_step (hQ.code 104 _ rfl) haxs (move_step (hQ.code 105 _ rfl)
            ((get64_set64_ne _ _ (by decide)).trans hbxs)
            (clear_step (hQ.code 106 _ rfl) fun f => ?_))
          refine lea_step (hQ.code 107 _ rfl) (v := ρ + BitVec.ofNat 64 κ)
            (by
              rw [get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide),
                get64_set64_ne _ _ (by decide), hbxs, Int64.toBitVec_ofNat']) ?_
          refine call_lockAdd (hQ.code 108 _ rfl) hA hVA (k := k + 6)
            (hs.keeps (l := [.rdx, .rcx, .r8, .r9]) (by keeps_set) (by decide)) hT' hc2 hLT
            (by rw [List.length_append]; omega) (a := ds) hds16
            ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
              ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))))
            (σ := ρ) (x := ρ + BitVec.ofNat 64 κ) (fb := false)
            ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
              (get64_set64_self _ _ _)))
            ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
            (get64_set64_self _ _ _) (by omega)
            fun ga fa ma Ta Sa a hga ha hSa hnew hLa hla hsa => ?_
          rw [hρn, hxn] at hLa
          exact out _ _ _ _ _ _
            (((((hg0s.set (by decide) _).set (by decide) _).set (by decide) _).set
              (by decide) _).trans (hga.mono (by decide))) ha
            (hSSs.trans (hSa.mono (by omega)))
            ⟨hla.trans hlT, fun j hj => (hsa j (by omega)).trans (hsT j hj), u, d, hdeep,
              .inr ⟨hdc, B1, dl, hB1, hdl, hB2, df, ds, Lf, _, hdf, hds, hAf,
                .inr ⟨hdsc, a, hnew, rfl⟩, hLa⟩⟩
        -- The fast lock.
        refine cmp_const_step (hQ.code 94 _ rfl) haxe (c := BitVec.ofNat 64 16) rfl
          fun f hz _ => jz_step _ (hQ.code 95 _ rfl) (hQ.label _ 99 rfl) hz (fun heq => ?_)
            fun hne => ?_
        · have he' : df = 16 := by
            have := congrArg BitVec.toNat heq
            rwa [toNat_small (by omega), toNat_small (by decide)] at this
          exact slow _ _ _ _ _ [] hg0e he hSSe hbxe h14e hTu
            (by rw [List.append_nil]; exact hLu) (Nat.zero_le _) (hlu.trans hl2)
            (fun j hj => (hsu j (by omega)).trans (hs2 j hj)) (.inl ⟨he', rfl⟩)
        have he' : df ≠ 16 := fun e0 => hne (by rw [e0])
        have hdfc : df < blockCount B2 := by rcases hdf with ⟨e0, -⟩ | ⟨e0, -⟩ <;> omega
        refine move_step (hQ.code 96 _ rfl) haxe (move_step (hQ.code 97 _ rfl)
          ((get64_set64_ne _ _ (by decide)).trans hbxe) ?_)
        refine call_fastLock κ c (hQ.code 98 _ rfl) hF hA hVA (k := k + 6)
          (he.keeps (l := [.rdx, .rcx]) (by keeps_set) (by decide)) hTu hc2 hLu (by omega)
          (a := df) hdf16 ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
          (σ := ρ) (get64_set64_self _ _ _) (by omega) hcc (by omega)
          fun gf ff mf Tf Sf a hgf hf hSf ha hLf hlf hsf => ?_
        rw [hρn] at hLf
        exact slow _ _ _ _ _ _
          (((hg0e.set (by decide) _).set (by decide) _).trans (hgf.mono (by decide))) hf
          (hSSe.trans (hSf.mono (by omega)))
          ((hgf .rbx (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
            ((get64_set64_ne _ _ (by decide)).trans hbxe)))
          ((hgf .r14 (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
            ((get64_set64_ne _ _ (by decide)).trans h14e)))
          (hTu.of_same fun j hj => hsf j (by omega)) hLf (Nat.le_refl 1)
          (hlf.trans (hlu.trans hl2))
          (fun j hj => (hsf j (by omega)).trans ((hsu j (by omega)).trans (hs2 j hj)))
          (.inr ⟨hdfc, a, ha, rfl⟩)
      -- The loop over the places of `saved`: `y` is the set cut down so far.
      have saved : ∀ e i g' f' m' S' y, 7 ≤ i + e → (i ≤ 7 ∨ i = 8 - κ) → 8 - κ ≤ i →
          Keeps updateRegs g g' → Setup p q w R g' m' B2 T2 S' (k + 9) →
          SameAbove (k + 9) S6 S' → g'.get64 .rbx = σ →
          g'.get64 .rbp = BitVec.ofNat 64 (2 * i) → g'.get64 .r14 = y →
          g'.get64 .r15 = y15 &&& pv →
          Bits y (fun a => a < blockCount B1 ∧ OnPath γ B1 dl d a ∧
            ∀ j, 8 - κ ≤ j → j < i → SavedAnc B2 j a) →
          Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 75)⟩ := by
        intro e
        induction e with
        | zero =>
          intro i g' f' m' S' y hie hi7 hlo hg h' hSS hbx hbp h14 h15 hy
          refine label_step (hQ.code 75 _ rfl) (cmp_const_step (hQ.code 76 _ rfl) hbp
            (c := BitVec.ofNat 64 14) rfl fun f _ hcf =>
            jae_step _ (hQ.code 77 _ rfl) (hQ.label _ 87 rfl) hcf (fun _ => ?_) fun hlt => ?_)
          · exact locks _ _ _ _ y hg h' hSS hbx h14 h15 (hy.congr fun a _ =>
              ⟨fun hh => ⟨hh.1, hh.2.1, fun j h1 h2 => hh.2.2 j h1 (by omega)⟩,
                fun hh => ⟨hh.1, hh.2.1, fun j h1 h2 => hh.2.2 j h1 (by omega)⟩⟩)
          · rw [toNat_small (by omega), toNat_small (by decide)] at hlt; omega
        | succ e ih =>
          intro i g' f' m' S' y hie hi7 hlo hg h' hSS hbx hbp h14 h15 hy
          have hS'l := hSS.1
          refine label_step (hQ.code 75 _ rfl) (cmp_const_step (hQ.code 76 _ rfl) hbp
            (c := BitVec.ofNat 64 14) rfl fun f _ hcf =>
            jae_step _ (hQ.code 77 _ rfl) (hQ.label _ 87 rfl) hcf (fun hge => ?_)
              fun hlt => ?_)
          · rw [toNat_small (by omega), toNat_small (by decide)] at hge
            exact locks _ _ _ _ y hg h' hSS hbx h14 h15 (hy.congr fun a _ =>
              ⟨fun hh => ⟨hh.1, hh.2.1, fun j h1 h2 => hh.2.2 j h1 (by omega)⟩,
                fun hh => ⟨hh.1, hh.2.1, fun j h1 h2 => hh.2.2 j h1 (by omega)⟩⟩)
          rw [toNat_small (by omega), toNat_small (by decide)] at hlt
          have hi : i < 7 := by omega
          -- The set is cut down to the ancestors of the block at the index in `rax`.
          have cut : ∀ g2 f2 m2 S2 e', Keeps [.rax, .rcx, .rdx, .r8] g' g2 →
              Setup p q w R g2 m2 B2 T2 S2 (k + 9) → SameAbove (k + 9) S' S2 →
              g2.get64 .rax = BitVec.ofNat 64 e' → e' ≤ 16 →
              (∀ a, (e' < blockCount B2 ∧ AncOf B2 a e') ↔ SavedAnc B2 i a) →
              Runs ⟨stateOf s g2 f2 m2, (exe).addrOf (b + 83)⟩ := by
            intro g2 f2 m2 S2 e' hg2 h2 hS2 hax2 he' hequiv
            have h142 := (hg2 .r14 (by decide)).trans h14
            have hTl2 := h2.tableLength
            refine label_step (hQ.code 83 _ rfl) (and_step (hQ.code 84 _ rfl)
              (reads_index e' h2.table (by omega) h2.tableLe (entry_addr h2.rsi hax2) rfl)
              h142 fun f => ?_)
            refine add_const_step (hQ.code 85 _ rfl) (w := BitVec.ofNat 64 (2 * (i + 1)))
              (by
                rw [get64_set64_ne _ _ (by decide), hg2 .rbp (by decide), hbp]
                exact (BitVec.ofNat_add (2 * i) 2).symm) fun f =>
              jump_step _ (hQ.code 86 _ rfl) (hQ.label _ 75 rfl) ?_
            refine ih (i + 1) _ _ _ _ (y &&& qwordAt T2 e') (by omega) (.inl (by omega))
              (by omega)
              (((hg.trans (hg2.mono (by decide))).set (by decide) _).set (by decide) _)
              (h2.keeps (l := [.r14, .rbp]) (by keeps_set) (by decide)) (hSS.trans hS2)
              ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
                ((hg2 .rbx (by decide)).trans hbx)))
              (get64_set64_self _ _ _)
              ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
              ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
                ((hg2 .r15 (by decide)).trans h15)))
              ((hy.and (hT_2.entry e' he')).congr fun a _ => ?_)
            constructor
            · intro hh
              refine ⟨hh.1.1, hh.1.2.1, fun j h1 h2 => ?_⟩
              by_cases ej : j = i
              · rw [ej]; exact (hequiv a).1 hh.2.2
              · exact hh.1.2.2 j h1 (by omega)
            · intro hh
              exact ⟨⟨hh.1, hh.2.1, fun j h1 h2 => hh.2.2 j h1 (by omega)⟩, by omega,
                (hequiv a).2 (hh.2.2 i hlo (by omega))⟩
          refine const_step (hQ.code 78 _ rfl) (c := BitVec.ofNat 64 16) rfl ?_
          refine compare_step (hQ.code 79 _ rfl) (reads_index (788778 + 2 * i) h'.mem
            (by omega) h'.stateLe (addr_index (b := 788778) (i := 2 * i)
              ((get64_set64_ne _ _ (by decide)).trans h'.rdi)
              ((get64_set64_ne _ _ (by decide)).trans hbp) rfl) rfl)
            (reads_const (v := 0#64) rfl) fun f hz _ =>
            jz_step _ (hQ.code 80 _ rfl) (hQ.label _ 83 rfl) hz (fun h0 => ?_) fun hne => ?_
          · exact cut _ _ _ _ 16 ((Keeps.refl _ g').set (by decide) _)
              (h'.keeps (l := [.rax]) (by keeps_set) (by decide)) (SameAbove.refl _ _)
              (get64_set64_self _ _ _) (Nat.le_refl 16)
              fun a => ⟨fun hh => absurd hh.1 (by omega), fun hh => absurd h0 hh.1⟩
          refine mov_step (hQ.code 81 _ rfl) (reads_index (788779 + 2 * i) h'.mem (by omega)
            h'.stateLe (addr_index (b := 788779) (i := 2 * i)
              ((get64_set64_ne _ _ (by decide)).trans h'.rdi)
              ((get64_set64_ne _ _ (by decide)).trans hbp) rfl) rfl) ?_
          refine call_blockIndex (hQ.code 82 _ rfl) hI (k := k + 8)
            (h'.keeps (l := [.rax, .rdx]) (by keeps_set) (by decide)) (get64_set64_self _ _ _)
            hc2 (by omega) fun g2 f2 m2 S2 hg2 h2 hS2 hax2 => ?_
          exact cut _ _ _ _ _ (Keeps.trans (by keeps_set) (hg2.mono (by decide))) h2 hS2 hax2
            (indexOf_le hc2 _) fun a => ⟨fun hh => ⟨hne, hh.1, hh.2⟩, fun hh => hh.2⟩
      exact saved 7 (8 - κ) _ _ _ _ pv (by omega) (.inr rfl) (Nat.le_refl _) hg09 h9 hSS8 hbx9
        hbp9 h149 h159 (hpv.congr fun a _ =>
          ⟨fun hh => ⟨hh.1, hh.2, fun j h1 h2 => absurd h2 (by omega)⟩, fun hh => ⟨hh.1, hh.2.1⟩⟩)
    -- Whether the result is vetoed.
    refine move_step (hQ.code 57 _ rfl) haxv (const_step (hQ.code 58 _ rfl) (c := 1#64) rfl ?_)
    refine shlx_step (hQ.code 59 _ rfl) (x := 1#64) (k := d) (get64_set64_self _ _ _)
      ((congrArg BitVec.toNat ((get64_set64_ne _ _ (by decide)).trans
        ((get64_set64_ne _ _ (by decide)).trans h13v))).trans (toNat_small (by omega)))
      (by omega) ?_
    refine regs_named fun g7 e7 => ?_
    have hgv7 : Keeps [.r12, .rcx] gv g7 := by rw [e7]; keeps_set
    have h127 : g7.get64 .r12 = x := by rw [e7]; reg_read
    have hcx7 : g7.get64 .rcx = 1#64 <<< d := by rw [e7]; reg_read
    clear e7
    have h7 := hv.keeps hgv7 (by decide)
    have hg07 : Keeps updateRegs g g7 := hg0v.trans (hgv7.mono (by decide))
    have hbx7 := (hgv7 .rbx (by decide)).trans hbxv
    have h137 := (hgv7 .r13 (by decide)).trans h13v
    have h157 := (hgv7 .r15 (by decide)).trans h15v
    refine test_bits_step (hQ.code 60 _ rfl) (reads_reg h127) (reads_reg hcx7) fun f hz =>
      jz_step _ (hQ.code 61 _ rfl) (hQ.label _ 64 rfl) hz (fun h0 => ?_) fun hne => ?_
    · exact chain _ _ _ B1 _ hg07 h7 hSSv hbx7 h127 h137 h157 (fun _ _ => rfl)
        (.inl ⟨fun hu => (hxu.test (by omega)).1 h0 ⟨hdc1, hu⟩, rfl⟩)
    have hunv : UnvetoedAt B1 dl d :=
      (Classical.not_not.1 (mt (hxu.test (i := d) (by omega)).2 hne)).2
    refine move_step (hQ.code 62 _ rfl) h137 ?_
    refine call_updateLatest (hQ.code 63 _ rfl) hUp hI (k := k + 7)
      (h7.keeps (l := [.rdx]) (by keeps_set) (by decide)) hT_1 (get64_set64_self _ _ _) hdc1
      hc1 (by omega) fun gl fl ml Sl hgl hl hSl => ?_
    exact chain _ _ _ _ _ ((hg07.set (by decide) _).trans (hgl.mono (by decide))) hl
      (hSSv.trans (hSl.mono (by omega)))
      ((hgl .rbx (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hbx7))
      ((hgl .r12 (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h127))
      ((hgl .r13 (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h137))
      ((hgl .r15 (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h157))
      (fun j hj => qwordAt_latestBytes hB1l d hj) (.inr ⟨hunv, rfl⟩)
  -- The start: the time the support is resolved before, and the view.
  refine move_step (hQ.code 7 _ rfl) ((hk6 .rdx (by decide)).trans hdx) ?_
  refine const_step (hQ.code 8 _ rfl) (c := BitVec.ofNat 64 Δ) Int64.toBitVec_ofNat' ?_
  refine mulx_step (hQ.code 9 _ rfl) (x := σ) (y := BitVec.ofNat 64 Δ)
    (w := BitVec.ofNat 64 (Δ * σ.toNat))
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      ((hk6 .rdx (by decide)).trans hdx)))
    (get64_set64_self _ _ _) (by rw [toNat_small hΔ, toNat_small (by omega)]) fun u => ?_
  refine regs_named fun g7 e7 => ?_
  have hk7 : Keeps updateRegs g g7 := by
    rw [e7]
    exact ((((hk6.mono (by decide)).set (by decide) _).set (by decide) _).set
      (by decide) _).set (by decide) _
  have hbx7 : g7.get64 .rbx = σ := by rw [e7]; reg_read
  have hax7 : g7.get64 .rax = BitVec.ofNat 64 Δ := by rw [e7]; reg_read
  have h87 : g7.get64 .r8 = BitVec.ofNat 64 (Δ * σ.toNat) := by rw [e7]; reg_read
  have hcx7 : g7.get64 .rcx = u := by rw [e7]; reg_read
  have hdx7 : g7.get64 .rdx = σ := by
    rw [e7]; reg_read; exact (hk6 .rdx (by decide)).trans hdx
  have h7 : Setup p q w R g7 m6 B T S6 (k + 9) := by
    rw [e7]; exact h6.keeps (l := [.rbx, .rax, .r8, .rcx]) (by keeps_set) (by decide)
  clear e7
  refine add_step (hQ.code 10 _ rfl) (v := BitVec.ofNat 64 (2 * (Δ * σ.toNat)))
    (by rw [h87]; exact ofNat_double _) fun f => ?_
  refine sub_step (hQ.code 11 _ rfl) (reads_reg ((get64_set64_ne _ _ (by decide)).trans hax7))
    (get64_set64_self _ _ _) (w := BitVec.ofNat 64 (2 * (Δ * σ.toNat) - Δ)) hsub
    fun f _ _ => ?_
  refine add_step (hQ.code 12 _ rfl) (v := confirmationFreeze Δ σ)
    (by rw [get64_set64_self]; exact ofNat_double _) fun f => ?_
  refine const_step (hQ.code 13 _ rfl) (c := 1#64) rfl ?_
  refine regs_named fun g8 e8 => ?_
  have hk8 : Keeps updateRegs g g8 := by
    rw [e8]
    exact (((hk7.set (by decide) _).set (by decide) _).set (by decide) _).set (by decide) _
  have hbx8 : g8.get64 .rbx = σ := by rw [e8]; reg_read; exact hbx7
  have h88 : g8.get64 .r8 = confirmationFreeze Δ σ := by rw [e8]; reg_read
  have h98 : g8.get64 .r9 = 1#64 := by rw [e8]; reg_read
  have hcx8 : g8.get64 .rcx = u := by rw [e8]; reg_read; exact hcx7
  have hdx8 : g8.get64 .rdx = σ := by rw [e8]; reg_read; exact hdx7
  have h8 : Setup p q w R g8 m6 B T S6 (k + 9) := by
    rw [e8]; exact h7.keeps (l := [.r8, .r9]) (by keeps_set) (by decide)
  clear e8
  refine call_poolView n hn (hQ.code 14 _ rfl) hPV hI hVA' (k := k + 1) h8 hT
    (by have := hL.length; omega) hc hpool hdx8 hcx8 h88 h98 (by omega)
    fun g9 f9 m9 T1 S9 hg9 h9 hS9 hV1 hU1 hl1 hs1 => ?_
  have hS9l := hS9.1
  refine call_viewSeal (hQ.code 15 _ rfl) hVS (k := k + 8) h9 hV1 hU1 (by omega)
    fun g10 f10 m10 T2 S10 hg10 h10 hS10 hV2 hSe hl2 hs2 => ?_
  have hS10l := hS10.1
  refine call_viewTally (hQ.code 16 _ rfl) hY (k := k + 8) h10 hV2 hSe (by omega)
    fun g11 f11 m11 S11 hg11 h11 hS11 hax11 _ => ?_
  have hS11l := hS11.1
  have hk11 : Keeps updateRegs g g11 :=
    ((hk8.trans (hg9.mono (by decide))).trans (hg10.mono (by decide))).trans
      (hg11.mono (by decide))
  have hbx11 : g11.get64 .rbx = σ := (hg11 .rbx (by decide)).trans
    ((hg10 .rbx (by decide)).trans ((hg9 .rbx (by decide)).trans hbx8))
  have hSS11 : SameAbove (k + 9) S6 S11 := (hS9.trans hS10).trans hS11
  have hT2 : IsTable B T2 :=
    (hT.of_same fun j hj => hs1 j (.inl hj)).of_same fun j hj => hs2 j (.inl hj)
  have hL2 : LockTable T2 L :=
    (hL.same hl1 fun j hj => hs1 j (.inr hj)).same hl2 fun j hj => hs2 j (.inr hj)
  have hlen2 : T2.length = T.length := hl2.trans hl1
  have hsame2 : ∀ j, j < 21 → qwordAt T2 j = qwordAt T j :=
    fun j hj => (hs2 j (.inl hj)).trans (hs1 j (.inl hj))
  obtain ⟨V, hVe⟩ : ∃ V, V = confirmationView Δ n B σ u := ⟨_, rfl⟩
  have hV2' : ViewTable B T2 V := by rw [hVe]; exact hV2
  have hSe' : Sealed T2 V := by rw [hVe]; exact hSe
  have hax11' : g11.get64 .rax = BitVec.ofNat 64 (countTo (FirstAt V) V.length) := by
    rw [hVe]; exact hax11
  have hVl : V.length ≤ 272 := hV2'.fits
  have hvt := countTo_le (FirstAt V) V.length
  clear hV1 hU1 hV2 hSe hax11 hg9 hg10 hg11 h9 h10 hk7 hk8 h7 h8
  -- The loop over the blocks: `y14` and `y15` are the sets so far.
  have blocks : ∀ e a g' f' m' S' y14 y15, a + e = blockCount B → Keeps updateRegs g g' →
      Setup p q w R g' m' B T2 S' (k + 9) → SameAbove (k + 9) S6 S' → g'.get64 .rbx = σ →
      g'.get64 .rbp = BitVec.ofNat 64 (countTo (FirstAt V) V.length) →
      g'.get64 .r13 = BitVec.ofNat 64 a → g'.get64 .r14 = y14 → g'.get64 .r15 = y15 →
      Bits y14 (fun a' => a' < a ∧ a' < blockCount B ∧ MajorityAt B V a') →
      Bits y15 (fun a' => a' < a ∧ a' < blockCount B ∧ HalfAt committee B V a') →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 21)⟩ := by
    intro e
    induction e with
    | zero =>
      intro a g' f' m' S' y14 y15 ha hg h' hSS hbx hbp h13 h14 h15 hy14 hy15
      refine label_step (hQ.code 21 _ rfl) (compare_step (hQ.code 22 _ rfl) (reads_reg h13)
        (reads_mem 97 h'.mem (by omega) h'.stateLe (addr_of h'.rdi rfl) rfl) fun f _ hcf =>
        jae_step _ (hQ.code 23 _ rfl) (hQ.label _ 40 rfl) hcf (fun _ => ?_) fun hlt => ?_)
      · refine result u _ _ _ _ _ y14 y15 hg h' hSS hbx h14 h15 hT2 hL2 hlen2 hsame2 ?_ ?_
        · rw [← hVe]
          exact hy14.congr fun a' _ => ⟨fun hh => hh.2, fun hh => ⟨by omega, hh⟩⟩
        · rw [← hVe]
          exact hy15.congr fun a' _ => ⟨fun hh => hh.2, fun hh => ⟨by omega, hh⟩⟩
      · rw [toNat_small (by omega), ← hbc] at hlt; omega
    | succ e ih =>
      intro a g' f' m' S' y14 y15 ha hg h' hSS hbx hbp h13 h14 h15 hy14 hy15
      have haC : a < blockCount B := by omega
      have hS'l := hSS.1
      refine label_step (hQ.code 21 _ rfl) (compare_step (hQ.code 22 _ rfl) (reads_reg h13)
        (reads_mem 97 h'.mem (by omega) h'.stateLe (addr_of h'.rdi rfl) rfl) fun f _ hcf =>
        jae_step _ (hQ.code 23 _ rfl) (hQ.label _ 40 rfl) hcf (fun hge => ?_) fun _ => ?_)
      · rw [toNat_small (by omega), ← hbc] at hge; omega
      refine move_step (hQ.code 24 _ rfl) h13 ?_
      refine call_viewSupporters (hQ.code 25 _ rfl) hSu (k := k + 8)
        (h'.keeps (l := [.rdx]) (by keeps_set) (by decide)) hT2 hV2' hSe' hc (d := a)
        (by omega) (get64_set64_self _ _ _) (by omega) fun g1 f1 m1 S1 hg1 h1 hS1 hax1 => ?_
      have hsc : confirmationScoreAt B V a ≤ 272 := Nat.le_trans (countTo_le _ _) hVl
      refine add_step (hQ.code 26 _ rfl)
        (v := BitVec.ofNat 64 (2 * confirmationScoreAt B V a))
        (by rw [hax1]; exact ofNat_double _) fun f => ?_
      refine const_step (hQ.code 27 _ rfl) (c := 1#64) rfl ?_
      refine shlx_step (hQ.code 28 _ rfl) (x := 1#64) (k := a) (get64_set64_self _ _ _)
        ((congrArg BitVec.toNat ((get64_set64_ne _ _ (by decide)).trans
          ((get64_set64_ne _ _ (by decide)).trans ((hg1 .r13 (by decide)).trans
            ((get64_set64_ne _ _ (by decide)).trans h13))))).trans (toNat_small (by omega)))
        (by omega) ?_
      refine regs_named fun g2 e2 => ?_
      have hg12 : Keeps [.rax, .rcx] g1 g2 := by rw [e2]; keeps_set
      have hax2 : g2.get64 .rax = BitVec.ofNat 64 (2 * confirmationScoreAt B V a) := by
        rw [e2]; reg_read
      have hcx2 : g2.get64 .rcx = 1#64 <<< a := by rw [e2]; reg_read
      clear e2
      have hg'2 : Keeps [.rax, .rcx, .rdx, .r8, .r9, .r10] g' g2 :=
        ((Keeps.refl _ g').set (r := .rdx) (by decide) _).trans
          ((hg1.mono (by decide)).trans (hg12.mono (by decide)))
      have h2 := h1.keeps hg12 (by decide)
      clear hg1 hg12 hax1
      -- The end of the turn of the block.
      have next : ∀ g4 f4 y14' y15', Keeps turnRegs g' g4 →
          g4.get64 .r14 = y14' → g4.get64 .r15 = y15' →
          Bits y14' (fun a' => a' < a + 1 ∧ a' < blockCount B ∧ MajorityAt B V a') →
          Bits y15' (fun a' => a' < a + 1 ∧ a' < blockCount B ∧ HalfAt committee B V a') →
          Runs ⟨stateOf s g4 f4 m1, (exe).addrOf (b + 37)⟩ := by
        intro g4 f4 y14' y15' hg4 h144 h154 hy14' hy15'
        refine label_step (hQ.code 37 _ rfl) (inc_step (hQ.code 38 _ rfl)
          (v := BitVec.ofNat 64 (a + 1))
          (by rw [hg4 .r13 (by decide), h13]; exact ofNat_succ a) fun f =>
          jump_step _ (hQ.code 39 _ rfl) (hQ.label _ 21 rfl) ?_)
        exact ih (a + 1) _ _ _ _ y14' y15' (by omega)
          ((hg.trans (hg4.mono (by decide))).set (by decide) _)
          ((h1.regs (((hg4 .rdi (by decide)).trans h'.rdi).trans h1.rdi.symm)
            (((hg4 .rsi (by decide)).trans h'.rsi).trans h1.rsi.symm)
            (((hg4 .rsp (by decide)).trans h'.rsp).trans h1.rsp.symm)).keeps (l := [.r13])
            (by keeps_set) (by decide))
          (hSS.trans hS1)
          ((get64_set64_ne _ _ (by decide)).trans ((hg4 .rbx (by decide)).trans hbx))
          ((get64_set64_ne _ _ (by decide)).trans ((hg4 .rbp (by decide)).trans hbp))
          (get64_set64_self _ _ _) ((get64_set64_ne _ _ (by decide)).trans h144)
          ((get64_set64_ne _ _ (by decide)).trans h154) hy14' hy15'
      -- Half of `committee`.
      have half : ∀ g3 f3 y14', Keeps [.rax, .rcx, .rdx, .r8, .r9, .r10, .r14] g' g3 →
          g3.get64 .rax = BitVec.ofNat 64 (2 * confirmationScoreAt B V a) →
          g3.get64 .rcx = 1#64 <<< a → g3.get64 .r14 = y14' →
          Bits y14' (fun a' => a' < a + 1 ∧ a' < blockCount B ∧ MajorityAt B V a') →
          Runs ⟨stateOf s g3 f3 m1, (exe).addrOf (b + 32)⟩ := by
        intro g3 f3 y14' hg3 hax3 hcx3 h143 hy14'
        have h153 := (hg3 .r15 (by decide)).trans h15
        refine label_step (hQ.code 32 _ rfl) (const_step (hQ.code 33 _ rfl)
          (c := BitVec.ofNat 64 committee) Int64.toBitVec_ofNat' ?_)
        refine cmp_step (hQ.code 34 _ rfl)
          (v := BitVec.ofNat 64 (2 * confirmationScoreAt B V a))
          (w := BitVec.ofNat 64 committee) ((get64_set64_ne _ _ (by decide)).trans hax3)
          (get64_set64_self _ _ _) fun f _ hcf =>
          jb_step _ (hQ.code 35 _ rfl) (hQ.label _ 37 rfl) hcf (fun hlt => ?_) fun hge => ?_
        · rw [toNat_small (by omega), toNat_small hcm] at hlt
          have hno : ¬ HalfAt committee B V a := fun hh => by unfold HalfAt at hh; omega
          exact next _ _ y14' y15 ((hg3.mono (by decide)).set (by decide) _)
            ((get64_set64_ne _ _ (by decide)).trans h143)
            ((get64_set64_ne _ _ (by decide)).trans h153) hy14'
            (hy15.congr fun a' _ => ⟨fun hh => ⟨by omega, hh.2⟩, fun hh =>
              ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 hh.1) fun e0 => hno (e0 ▸ hh.2.2), hh.2⟩⟩)
        · rw [toNat_small (by omega), toNat_small hcm] at hge
          have hyes : HalfAt committee B V a := by unfold HalfAt; omega
          refine or_step (hQ.code 36 _ rfl) (reads_reg (v := 1#64 <<< a)
            ((get64_set64_ne _ _ (by decide)).trans hcx3))
            ((get64_set64_ne _ _ (by decide)).trans h153) fun f => ?_
          refine next _ _ y14' (y15 ||| 1#64 <<< a)
            (((hg3.mono (by decide)).set (by decide) _).set (by decide) _)
            ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
              h143)) (get64_set64_self _ _ _) hy14'
            ((hy15.or (Bits.one (i := a) (by omega))).congr fun a' _ => ?_)
          constructor
          · rintro (hh | e0)
            · exact ⟨by omega, hh.2⟩
            · rw [e0]; exact ⟨by omega, haC, hyes⟩
          · rintro ⟨e1, e2⟩
            by_cases e0 : a' = a
            · exact .inr e0
            · exact .inl ⟨by omega, e2⟩
      -- A majority of the voters.
      refine cmp_step (hQ.code 29 _ rfl) (v := BitVec.ofNat 64 (countTo (FirstAt V) V.length))
        (w := BitVec.ofNat 64 (2 * confirmationScoreAt B V a))
        ((hg'2 .rbp (by decide)).trans hbp) hax2 fun f _ hcf =>
        jae_step _ (hQ.code 30 _ rfl) (hQ.label _ 32 rfl) hcf (fun hge => ?_) fun hlt => ?_
      · rw [toNat_small (by omega), toNat_small (by omega)] at hge
        have hno : ¬ MajorityAt B V a := fun hh => by unfold MajorityAt at hh; omega
        exact half _ _ y14 (hg'2.mono (by decide)) hax2 hcx2
          ((hg'2 .r14 (by decide)).trans h14)
          (hy14.congr fun a' _ => ⟨fun hh => ⟨by omega, hh.2⟩, fun hh =>
            ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 hh.1) fun e0 => hno (e0 ▸ hh.2.2), hh.2⟩⟩)
      · rw [toNat_small (by omega), toNat_small (by omega)] at hlt
        have hyes : MajorityAt B V a := by unfold MajorityAt; omega
        refine or_step (hQ.code 31 _ rfl) (reads_reg hcx2)
          ((hg'2 .r14 (by decide)).trans h14) fun f => ?_
        refine half _ _ (y14 ||| 1#64 <<< a) ((hg'2.mono (by decide)).set (by decide) _)
          ((get64_set64_ne _ _ (by decide)).trans hax2)
          ((get64_set64_ne _ _ (by decide)).trans hcx2) (get64_set64_self _ _ _)
          ((hy14.or (Bits.one (i := a) (by omega))).congr fun a' _ => ?_)
        constructor
        · rintro (hh | e0)
          · exact ⟨by omega, hh.2⟩
          · rw [e0]; exact ⟨by omega, haC, hyes⟩
        · rintro ⟨e1, e2⟩
          by_cases e0 : a' = a
          · exact .inr e0
          · exact .inl ⟨by omega, e2⟩
  refine move_step (hQ.code 17 _ rfl) hax11' (clear_step (hQ.code 18 _ rfl) fun f =>
    clear_step (hQ.code 19 _ rfl) fun f => clear_step (hQ.code 20 _ rfl) fun f => ?_)
  exact blocks (blockCount B) 0 _ _ _ _ 0#64 0#64 (Nat.zero_add _)
    ((((hk11.set (by decide) _).set (by decide) _).set (by decide) _).set (by decide) _)
    (h11.keeps (l := [.rbp, .r13, .r14, .r15]) (by keeps_set) (by decide)) hSS11
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hbx11))))
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))))
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      (get64_set64_self _ _ _)))
    ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (get64_set64_self _ _ _)
    (Bits.zero.congr fun a' _ => ⟨False.elim, fun hh => absurd hh.1 (Nat.not_lt_zero _)⟩)
    (Bits.zero.congr fun a' _ => ⟨False.elim, fun hh => absurd hh.1 (Nat.not_lt_zero _)⟩)

/-- A call of `.Lconfirmation`. -/
theorem call_confirmation (Δ n committee κ c γ : Nat) (hΔ : Δ < 2 ^ 64) (hn : n < 2 ^ 64)
    (hcm : committee < 2 ^ 64) (hcc : c < 2 ^ 64) {i : Nat}
    (hd : P[i]? = some (callTo ".Lconfirmation"))
    (hQ : HasAt P (confirmation Δ κ γ committee) b) (hPV : HasAt P (poolView n) bpv)
    (hI : HasAt P blockIndex bi) (hVA' : HasAt P viewAdd bva) (hVS : HasAt P viewSeal bvs)
    (hY : HasAt P viewTally bt) (hSu : HasAt P viewSupporters bsu) (hD : HasAt P deepest bd)
    (hUV : HasAt P unvetoed bu) (hVA : HasAt P viableAncestor bv) (hLS : HasAt P lockSet bl)
    (hUp : HasAt P updateLatest bp) (hUL : HasAt P (unlock committee) bn)
    (hO : HasAt P viewOpponents bo) (hF : HasAt P (fastLock κ c) bf) (hA : HasAt P lockAdd ba)
    (h : Setup p q w R g m B T S (k + 16)) (hT : IsTable B T) (hw : ParentsFirst (tree B))
    (hc : blockCount B ≤ 16) (hpool : (qwordAt B 788680).toNat ≤ 16)
    {L : List AC.Lock} (hL : LockTable T L) (hLl : L.length ≤ 16)
    {σ : BitVec 64} (hdx : g.get64 .rdx = σ) (hσ0 : σ ≠ 0#64)
    (hb : 4 * (Δ * σ.toNat) + 2 * Δ < 2 ^ 64) (hκ : σ.toNat + κ < 2 ^ 64)
    (hk : 8 * (k + 16) ≤ S.length)
    (done : ∀ g' f' m' B' T' S', Keeps lockRegs g g' →
      Setup p q w R g' m' B' T' S' (k + 16) → SameAbove (k + 16) S S' →
      ConfirmationLeft Δ n committee κ c γ B T L σ B' T' →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  call_sub _ hd (hQ.label _ 0 rfl) h hk fun m' S' h' hS' hra =>
    confirmation_exec Δ n committee κ c γ hΔ hn hcm hcc hQ hPV hI hVA' hVS hY hSu hD hUV hVA hLS
      hUp hUL hO hF hA h' hT hw hc hpool hL hLl ((get64_set64_ne _ _ (by decide)).trans hdx) hσ0
      hb hκ (by rw [hS'.1]; exact hk) hra fun g2 f2 m2 B2 T2 S2 hg2 h2 hS2 hleft =>
      done _ _ _ _ _ _ ((((Keeps.refl (.rsp :: lockRegs) g).set (by decide) _).trans hg2).restore
        (h2.rsp.trans h.rsp.symm)) h2 (hS'.trans (hS2.mono (Nat.le_succ _))) hleft

end

end GoldilocksAsm
