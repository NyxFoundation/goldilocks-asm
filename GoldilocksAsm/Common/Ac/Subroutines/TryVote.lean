module

public import GoldilocksAsm.Common.Ac.Subroutines.Optimistic
public import GoldilocksAsm.Common.Ac.Subroutines.OptimisticSpec
public import GoldilocksAsm.Common.Ac.Subroutines.PoolView
public import GoldilocksAsm.Common.Ac.Subroutines.ViewDeclared
public import GoldilocksAsm.Common.Ac.Subroutines.ViewFill
public import GoldilocksAsm.Common.Ac.Subroutines.VoteDomain
public import GoldilocksAsm.Common.Ac.Subroutines.HeadWalk
public import GoldilocksAsm.Common.Ac.Subroutines.Admit

/-! # The voting transition

The execution of `.LtryVote` (`Common/Ac/Program.lean`) in kraken's semantics, in any program that
has it and the subroutines it calls: it runs from its first directive to the return address on the
stack and leaves what `TryVoteLeft` says. A node that is not due to vote (`VoteDue`) writes no
memory but the stack. One that is due gets the merged view in the view table (`tryVoteView`), has
its locks unlocked against it (`tryVoteLocks`) and walks to a head; when it is early for this head
(`VoteEarly`) the lock table goes back to what it was, and else the node votes (`VoteCast`). The
view, the locks and the head are read as quadwords and indices here. Nothing in this file defines
how an instruction executes. -/

public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks
open Kraken (WellFormedLayout)
open Std.ExtHashMap

-- The unifier is not to multiply out the place of a block.
attribute [local irreducible] blockAt

/-! ## What the subroutine computes -/

/-- The concrete state with `voted_slot` the slot `σ`. -/
@[expose] def votedBytes (B : List UInt8) (σ : BitVec 64) : List UInt8 :=
  setQword (setQword B 788860 1#64) 788861 σ

-- The place of `voted_slot`: whether there is one, and the slot.
example : votedSlotAt = 788860 ∧ 8 * 788860 = 6310880 := ⟨rfl, rfl⟩

theorem length_votedBytes {B : List UInt8} (hB : B.length = 6310912) (σ : BitVec 64) :
    (votedBytes B σ).length = B.length := by
  unfold votedBytes
  rw [length_setQword _ (by qword_bound), length_setQword _ (by omega)]

/-- No quadword but `voted_slot` is written. -/
theorem qwordAt_votedBytes {B : List UInt8} (hB : B.length = 6310912) (σ : BitVec 64) {j : Nat}
    (h1 : j ≠ 788860) (h2 : j ≠ 788861) : qwordAt (votedBytes B σ) j = qwordAt B j := by
  unfold votedBytes
  rw [qwordAt_setQword_ne _ (by qword_bound) h2, qwordAt_setQword_ne _ (by omega) h1]

/-- The admission of a vote writes the quadwords of the two pools alone, and the pool of the
current slot still has sixteen votes at most. -/
theorem Admits.state {B B' : List UInt8} {v hd t σ r : BitVec 64}
    (h : Admits B B' v hd t σ r) (hB : B.length = 6310912)
    (hN : (qwordAt B 788729).toNat ≤ 16) :
    B'.length = B.length ∧ (∀ j, j < 788680 ∨ 788778 ≤ j → qwordAt B' j = qwordAt B j) ∧
      (qwordAt B' 788729).toNat ≤ 16 := by
  rcases h with ⟨-, rfl, -⟩ | ⟨a, ha, ⟨-, rfl, -⟩ | ⟨-, -, rfl, -⟩ | ⟨-, hlt, rfl, -⟩⟩
  · exact ⟨rfl, fun _ _ => rfl, hN⟩
  · exact ⟨rfl, fun _ _ => rfl, hN⟩
  · exact ⟨rfl, fun _ _ => rfl, hN⟩
  · have ha' : a = 788729 ∨ a = 788680 := by
      unfold admitPool at ha
      split at ha
      · exact .inl (Option.some.inj ha).symm
      · split at ha
        · exact .inr (Option.some.inj ha).symm
        · cases ha
    unfold admittedBytes
    generalize (qwordAt B a).toNat = N at hlt
    rcases ha' with rfl | rfl
    · refine ⟨?_, fun j hj => ?_, ?_⟩
      · repeat rw [length_setQword _ (by qword_bound)]
      · repeat rw [qwordAt_setQword_ne _ (by qword_bound) (by omega)]
      · rw [qwordAt_setQword_self _ (by qword_bound), toNat_small (by omega)]
        omega
    · refine ⟨?_, fun j hj => ?_, ?_⟩
      · repeat rw [length_setQword _ (by qword_bound)]
      · repeat rw [qwordAt_setQword_ne _ (by qword_bound) (by omega)]
      · repeat rw [qwordAt_setQword_ne _ (by qword_bound) (by omega)]
        exact hN

/-- The node is due to vote at the time `τ` of the slot `σ`, for the parameter `Δ` of the AC:
it has joined, it has not voted in the slot, and the time is not after `4Δ·σ + Δ`. -/
@[expose] def VoteDue (Δ : Nat) (B : List UInt8) (σ τ : BitVec 64) : Prop :=
  JoinedAt Δ B σ.toNat ∧ ¬ (qwordAt B 788860 ≠ 0#64 ∧ qwordAt B 788861 = σ) ∧
    τ.toNat ≤ 4 * (Δ * σ.toNat) + Δ

/-- The quadword `.LtryVote` gives `.LpoolView` as the vote freeze of the slot `σ`: `4Δ·σ − Δ`,
which wraps around in the slot 0, where the view has no vote of a pool. -/
@[expose] def voteFreeze (Δ : Nat) (σ : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (4 * (Δ * σ.toNat)) - BitVec.ofNat 64 Δ

/-- The votes of the view table after `.LtryVote` has filled it for the slot `σ`: those of the pool
of the slot before, accepted before the vote freeze, and the declared head votes. -/
@[expose] noncomputable def tryVoteView (Δ n : Nat) (B : List UInt8) (σ : BitVec 64) :
    List ViewVote :=
  declaredViewValue n B σ (poolViewValue n B σ (voteFreeze Δ σ) (voteFreeze Δ σ) 0#64)

/-- The locks of the lock table after the unlocking of `.LtryVote`, from the locks `L`: those the
unlocking against the view leaves, and `L` itself in the slot 0. -/
@[expose] noncomputable def tryVoteLocks (Δ n committee : Nat) (B : List UInt8)
    (L : List AC.Lock) (σ : BitVec 64) : List AC.Lock :=
  if σ = 0#64 then L else unlockedLocks n committee B (tryVoteView Δ n B σ) L 73#64 σ

/-- The node is early for the head at the index `h`: the time is before `4Δ·σ + Δ`, and the slot
is the slot 0 or the head is not a block of the slot. -/
@[expose] def VoteEarly (Δ : Nat) (B : List UInt8) (σ τ : BitVec 64) (h : Nat) : Prop :=
  τ.toNat < 4 * (Δ * σ.toNat) + Δ ∧ (σ = 0#64 ∨ qwordAt B (786774 + 117 * h) ≠ σ)

/-- What the vote of `.LtryVote` leaves, for the validator `v` with the permission `pm`, at the
time `τ` of the slot `σ`, with the locks `L` in the lock table and the root `r` of the head: the
concrete state `B'`, the tables `T'`, the value `x` of `rax` and the value `hd` of `rdx`.
`voted_slot` is `σ`. Without the permission nothing more happens. With it the vote for the head is
admitted to its pool (`Admits`); when it does not fit `x` is 0, and else the optimistic
confirmation runs (`OptimisticLeft`), `x` is 2 and `hd` is the root. -/
@[expose] def VoteCast (Δ n committee κ c : Nat) (on : Bool) (B : List UInt8)
    (L : List AC.Lock) (σ τ v pm r : BitVec 64) (B' T' : List UInt8) (x hd : BitVec 64) : Prop :=
  (pm = 0#64 ∧ B' = votedBytes B σ ∧ LockTable T' L ∧ x = 1#64) ∨
    (pm ≠ 0#64 ∧ ∃ B₁ T₁ a, Admits (votedBytes B σ) B₁ v r τ σ a ∧ LockTable T₁ L ∧
      ((a = 0#64 ∧ B' = B₁ ∧ T' = T₁ ∧ x = 0#64) ∨
        (a ≠ 0#64 ∧ OptimisticLeft Δ n committee κ c on B₁ T₁ L σ τ B' T' ∧ x = 2#64 ∧
          hd = r)))

/-- What `.LtryVote` leaves, for the parameters `Δ`, `k` (`κ`) and `c` of the AC, the number `n`
of validators, the parameter `committeeSize`, `committee`, and the switch `on` of the optimistic
confirmation, from the concrete state `B` and the tables `T`, whose lock table holds the locks
`L`, for the validator `v` with the permission `pm`, at the time `τ` of the slot `σ`: the concrete
state `B'`, the tables `T'`, the value `x` of `rax` and the value `hd` of `rdx`. The block table
is as it was. A node that is not due to vote, and one that is early for the head of its walk,
leave the concrete state and the locks, and `x` is 1. The head is at the index `h`: where the walk
from the anchor `d` of the unlocked locks ends, in the viable tree `y` of the vote domain. -/
@[expose] def TryVoteLeft (Δ n committee κ c : Nat) (on : Bool) (B T : List UInt8)
    (L : List AC.Lock) (σ τ v pm : BitVec 64) (B' T' : List UInt8) (x hd : BitVec 64) : Prop :=
  T'.length = T.length ∧ (∀ j, j < 21 → qwordAt T' j = qwordAt T j) ∧
    ((¬ VoteDue Δ B σ τ ∧ B' = B ∧ LockTable T' L ∧ x = 1#64) ∨
      (VoteDue Δ B σ τ ∧ ∃ d y h,
        IsAnchor n B (tryVoteLocks Δ n committee B L σ) σ.toNat d ∧
        BlockSet B y (VoteDomainAt B Δ σ.toNat) ∧
        h = headIndex B (tryVoteView Δ n B σ) y σ d ∧
        ((VoteEarly Δ B σ τ h ∧ B' = B ∧ LockTable T' L ∧ x = 1#64) ∨
          (¬ VoteEarly Δ B σ τ h ∧
            VoteCast Δ n committee κ c on B (tryVoteLocks Δ n committee B L σ) σ τ v pm
              (qwordAt B (102 + 49167 * h)) B' T' x hd))))

-- The place of the `slot` of the metadata of a block, and the quadwords of a lock table.
example (i : Nat) : metaAt i = 786774 + 117 * i ∧ 8 * 786774 = 6294192 ∧ lockTableAt = 1110 ∧
    lockTableQwords = 73 := ⟨rfl, rfl, rfl, rfl⟩

/-! ## The execution -/

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop}
  {b bj bpv bi bva bvd bpc bvs bn bv bo bt ban bd bl bdm bh bsu bad bop bu bf ba bp : Nat}
  {s : MachineData} {f : StatusFlags} {p q w : BitVec 64} {R : Mem 64 → Prop} {g : Reg64s}
  {m : Mem 64} {B T S : List UInt8} {k : Nat} {ra : Int64}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

/-- The registers `.LtryVote` writes before it restores those it keeps. -/
private abbrev voteRegs : List Reg64 :=
  [.rsp, .rbx, .rbp, .r12, .r13, .r14, .r15, .rax, .rcx, .rdx, .r8, .r9, .r10, .r11]

/-- The registers `.LtryVote` writes once it has the times of the slot. -/
private abbrev walkRegs : List Reg64 := [.r15, .rax, .rcx, .rdx, .r8, .r9, .r10, .r11]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **`.LtryVote`**: the voting transition of the validator in `r8` with the permission in `r9`, at
the time in `rcx` of the slot in `rdx`. The stack has the six registers the subroutine keeps and
the seventy-three quadwords of its copy of the lock table below the return address, and below them
what `.Loptimistic` uses. The lock table has room for one more lock. -/
theorem tryVote_exec (Δ n committee κ c : Nat) (on : Bool) (hΔ : Δ < 2 ^ 64) (hn : n < 2 ^ 64)
    (hcm : committee < 2 ^ 64) (hcc : c < 2 ^ 64)
    (hQ : HasAt P (tryVote Δ) b) (hJ : HasAt P (joined Δ) bj) (hPV : HasAt P (poolView n) bpv)
    (hI : HasAt P blockIndex bi) (hVA' : HasAt P viewAdd bva)
    (hVD : HasAt P (viewDeclared n) bvd) (hPC : HasAt P poolCounted bpc)
    (hVS : HasAt P viewSeal bvs) (hUL : HasAt P (unlock committee) bn)
    (hVA : HasAt P viableAncestor bv) (hO : HasAt P viewOpponents bo) (hY : HasAt P viewTally bt)
    (hAn : HasAt P anchor ban) (hD : HasAt P deepest bd) (hLS : HasAt P lockSet bl)
    (hDm : HasAt P (voteDomain Δ) bdm) (hH : HasAt P head bh) (hSu : HasAt P viewSupporters bsu)
    (hAd : HasAt P admitVote bad) (hOp : HasAt P (optimistic Δ n committee on) bop)
    (hUV : HasAt P unvetoed bu) (hF : HasAt P (fastLock κ c) bf) (hA : HasAt P lockAdd ba)
    (hUp : HasAt P updateLatest bp)
    (h : Setup p q w R g m B T S (k + 111)) (hT : IsTable B T) (hw : ParentsFirst (tree B))
    (hc : blockCount B ≤ 16) (hp0 : (qwordAt B 788680).toNat ≤ 16)
    (hp1 : (qwordAt B 788729).toNat ≤ 16)
    (hdecl : ∀ a, a < blockCount B → (qwordAt B (786824 + 117 * a)).toNat ≤ 16)
    {L : List AC.Lock} (hL : LockTable T L) (hLl : L.length < 18)
    {σ τ v pm : BitVec 64} (hdx : g.get64 .rdx = σ) (hcx : g.get64 .rcx = τ)
    (hr8 : g.get64 .r8 = v) (hr9 : g.get64 .r9 = pm)
    (hb : 4 * (Δ * σ.toNat) + 2 * Δ < 2 ^ 64) (hκ : σ.toNat + κ < 2 ^ 64)
    (hk : 8 * (k + 112) ≤ S.length) (hra : qwordAt S (k + 111) = ra.toBitVec)
    (done : ∀ g' f' m' B' T' S', Keeps (.rsp :: lockRegs) g g' →
      Setup p q w R g' m' B' T' S' (k + 112) → SameAbove (k + 111) S S' →
      TryVoteLeft Δ n committee κ c on B T L σ τ v pm B' T' (g'.get64 .rax) (g'.get64 .rdx) →
      Runs ⟨stateOf s g' f' m', ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have hBl := h.stateLength
  have hTl := hL.length
  have hσn : BitVec.ofNat 64 σ.toNat = σ := by simp
  have hσl := σ.isLt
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
  have hS6 : SameAbove (k + 111) S S6 :=
    ((((a1.trans (a2.mono (by omega))).trans (a3.mono (by omega))).trans
      (a4.mono (by omega))).trans (a5.mono (by omega))).trans (a6.mono (by omega))
  have hS6l := hS6.1
  have sbx : qwordAt S6 (k + 110) = g.get64 .rbx :=
    (a6.2 _ (by omega)).trans ((a5.2 _ (by omega)).trans ((a4.2 _ (by omega)).trans
      ((a3.2 _ (by omega)).trans ((a2.2 _ (by omega)).trans q1))))
  have sbp : qwordAt S6 (k + 109) = g.get64 .rbp :=
    (a6.2 _ (by omega)).trans ((a5.2 _ (by omega)).trans ((a4.2 _ (by omega)).trans
      ((a3.2 _ (by omega)).trans q2)))
  have s12 : qwordAt S6 (k + 108) = g.get64 .r12 :=
    (a6.2 _ (by omega)).trans ((a5.2 _ (by omega)).trans ((a4.2 _ (by omega)).trans q3))
  have s13 : qwordAt S6 (k + 107) = g.get64 .r13 :=
    (a6.2 _ (by omega)).trans ((a5.2 _ (by omega)).trans q4)
  have s14 : qwordAt S6 (k + 106) = g.get64 .r14 := (a6.2 _ (by omega)).trans q5
  clear a1 a2 a3 a4 a5 a6 q1 q2 q3 q4 q5 k1 k2 k3 k4 k5 k6 h1 h2 h3 h4 h5
  -- The end: the copy of the lock table is left, and the six registers come back.
  have out : ∀ g' f' m' B' T' S' x hd, Keeps voteRegs g g' →
      Setup p q w R g' m' B' T' S' (k + 32) → SameAbove (k + 105) S6 S' →
      g'.get64 .rax = x → g'.get64 .rdx = hd →
      TryVoteLeft Δ n committee κ c on B T L σ τ v pm B' T' x hd →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 100)⟩ := by
    intro g' f' m' B' T' S' x hd hg h' hSS hax hdx' hleft
    have hS'l := hSS.1
    refine label_step (hQ.code 100 _ rfl) (add_const_step (hQ.code 101 _ rfl)
      (w := w + BitVec.ofNat 64 (8 * (k + 105))) ?_ fun f => ?_)
    · rw [h'.rsp]; exact add_qwords w (k + 32) 73
    have h2 := h'.move (k + 105)
    refine pop_step (hQ.code 102 _ rfl) h2.stack (k := k + 105) (by omega) h2.stackLength
      h2.rsp ((hSS.2 _ (Nat.le_refl _)).trans q6) ?_
    have hp1' := h2.pop .r15 (by decide) (g.get64 .r15)
    refine pop_step (hQ.code 103 _ rfl) hp1'.stack (k := k + 106) (by omega) hp1'.stackLength
      hp1'.rsp ((hSS.2 _ (by omega)).trans s14) ?_
    have hp2 := hp1'.pop .r14 (by decide) (g.get64 .r14)
    refine pop_step (hQ.code 104 _ rfl) hp2.stack (k := k + 107) (by omega) hp2.stackLength
      hp2.rsp ((hSS.2 _ (by omega)).trans s13) ?_
    have hp3 := hp2.pop .r13 (by decide) (g.get64 .r13)
    refine pop_step (hQ.code 105 _ rfl) hp3.stack (k := k + 108) (by omega) hp3.stackLength
      hp3.rsp ((hSS.2 _ (by omega)).trans s12) ?_
    have hp4 := hp3.pop .r12 (by decide) (g.get64 .r12)
    refine pop_step (hQ.code 106 _ rfl) hp4.stack (k := k + 109) (by omega) hp4.stackLength
      hp4.rsp ((hSS.2 _ (by omega)).trans sbp) ?_
    have hp5 := hp4.pop .rbp (by decide) (g.get64 .rbp)
    refine pop_step (hQ.code 107 _ rfl) hp5.stack (k := k + 110) (by omega) hp5.stackLength
      hp5.rsp ((hSS.2 _ (by omega)).trans sbx) ?_
    have hp6 := hp5.pop .rbx (by decide) (g.get64 .rbx)
    refine return_sub (hQ.code 108 _ rfl) hp6 (by omega)
      (((hSS.2 _ (by omega)).trans (hS6.2 _ (Nat.le_refl _))).trans hra) fun h'' => ?_
    refine done _ _ _ _ _ _ ?_ h'' (hS6.trans (hSS.mono (by omega))) ?_
    · intro r hr
      cases r <;> first
        | exact absurd (by decide) hr
        | (reg_read; done)
        | (reg_read; exact hg _ (by decide))
    · reg_read
      rw [hax, hdx']
      exact hleft
  -- No vote.
  have quiet : ∀ g' f' m' B' T' S', Keeps voteRegs g g' →
      Setup p q w R g' m' B' T' S' (k + 32) → SameAbove (k + 105) S6 S' →
      (∀ hd, TryVoteLeft Δ n committee κ c on B T L σ τ v pm B' T' 1#64 hd) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 98)⟩ := by
    intro g' f' m' B' T' S' hg h' hSS hleft
    refine label_step (hQ.code 98 _ rfl) (const_step (hQ.code 99 _ rfl) (c := 1#64) rfl ?_)
    exact out _ _ _ _ _ _ _ _ (hg.set (by decide) _)
      (h'.keeps (l := [.rax]) (by keeps_set) (by decide)) hSS (get64_set64_self _ _ _) rfl
      (hleft _)
  -- The start: the copy of the lock table, and the arguments.
  refine sub_step (hQ.code 7 _ rfl) (reads_const (v := BitVec.ofNat 64 (8 * 73)) rfl) h6.rsp
    (w := w + BitVec.ofNat 64 (8 * (k + 32)))
    (by rw [← add_qwords w (k + 32) 73]; exact BitVec.add_sub_cancel _ _) fun f _ _ => ?_
  refine move_step (hQ.code 8 _ rfl)
    ((get64_set64_ne _ _ (by decide)).trans ((hk6 .rdx (by decide)).trans hdx))
    (move_step (hQ.code 9 _ rfl) ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans ((hk6 .rcx (by decide)).trans hcx)))
    (move_step (hQ.code 10 _ rfl) ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
        ((hk6 .r8 (by decide)).trans hr8))))
    (move_step (hQ.code 11 _ rfl) ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
        ((get64_set64_ne _ _ (by decide)).trans ((hk6 .r9 (by decide)).trans hr9))))) ?_)))
  refine regs_named fun g7 e7 => ?_
  have hk67 : Keeps [.rsp, .rbx, .r12, .r13, .r14] g6 g7 := by
    rw [e7]
    exact (((((Keeps.refl _ g6).set (by decide) _).set (by decide) _).set (by decide) _).set
      (by decide) _).set (by decide) _
  have hbx7 : g7.get64 .rbx = σ := by rw [e7]; reg_read
  have h127 : g7.get64 .r12 = τ := by rw [e7]; reg_read
  have h137 : g7.get64 .r13 = v := by rw [e7]; reg_read
  have h147 : g7.get64 .r14 = pm := by rw [e7]; reg_read
  have hsp7 : g7.get64 .rsp = w + BitVec.ofNat 64 (8 * (k + 32)) := by rw [e7]; reg_read
  clear e7
  have hdx7 : g7.get64 .rdx = σ :=
    (hk67 .rdx (by decide)).trans ((hk6 .rdx (by decide)).trans hdx)
  have h7 : Setup p q w R g7 m6 B T S6 (k + 32) :=
    { h6 with
      rdi := (hk67 .rdi (by decide)).trans h6.rdi
      rsi := (hk67 .rsi (by decide)).trans h6.rsi
      rsp := hsp7 }
  have hk7 : Keeps voteRegs g g7 := (hk6.mono (by decide)).trans (hk67.mono (by decide))
  refine call_joined (hQ.code 12 _ rfl) hJ (k := k + 31) h7 (σ := σ.toNat)
    (hdx7.trans hσn.symm) hσl hΔ (by omega) (by omega)
    fun g8 f8 m8 S8 x8 hg8 hs8 hS8 hax8 hx8 => ?_
  have hS8l := hS8.1
  have hk8 : Keeps voteRegs g g8 := hk7.trans (hg8.mono (by decide))
  have hbx8 := (hg8 .rbx (by decide)).trans hbx7
  have h128 := (hg8 .r12 (by decide)).trans h127
  have h138 := (hg8 .r13 (by decide)).trans h137
  have h148 := (hg8 .r14 (by decide)).trans h147
  have hdx8 := (hg8 .rdx (by decide)).trans hdx7
  have hSS8 : SameAbove (k + 105) S6 S8 := hS8.mono (by omega)
  refine test_step (hQ.code 13 _ rfl) hax8 fun f hz =>
    jz_step _ (hQ.code 14 _ rfl) (hQ.label _ 98 rfl) hz (fun h0 => ?_) fun hne => ?_
  · exact quiet _ _ _ _ _ _ hk8 hs8 hSS8 fun _ =>
      ⟨rfl, fun _ _ => rfl, .inl ⟨fun hdue => hx8.1 h0 hdue.1, rfl, hL, rfl⟩⟩
  have hjoin : JoinedAt Δ B σ.toNat := Classical.not_not.1 fun hno => hne (hx8.2 hno)
  -- The node has joined and has not voted in the slot.
  have time : ∀ f', ¬ (qwordAt B 788860 ≠ 0#64 ∧ qwordAt B 788861 = σ) →
      Runs ⟨stateOf s g8 f' m8, (exe).addrOf (b + 19)⟩ := by
    intro f' hnv
    refine label_step (hQ.code 19 _ rfl) (const_step (hQ.code 20 _ rfl)
      (c := BitVec.ofNat 64 Δ) Int64.toBitVec_ofNat'
      (mulx_step (hQ.code 21 _ rfl) (x := σ) (y := BitVec.ofNat 64 Δ)
        (w := BitVec.ofNat 64 (Δ * σ.toNat))
        ((get64_set64_ne _ _ (by decide)).trans hdx8) (get64_set64_self _ _ _)
        (by rw [toNat_small hΔ, toNat_small (by omega)]) fun u => ?_))
    refine regs_named fun g9 e9 => ?_
    have hg89 : Keeps [.rax, .rbp, .rcx] g8 g9 := by rw [e9]; keeps_set
    have hax9 : g9.get64 .rax = BitVec.ofNat 64 Δ := by rw [e9]; reg_read
    have hbp9 : g9.get64 .rbp = BitVec.ofNat 64 (Δ * σ.toNat) := by rw [e9]; reg_read
    clear e9
    have hfz :
        BitVec.ofNat 64 (2 * (2 * (Δ * σ.toNat))) - BitVec.ofNat 64 Δ = voteFreeze Δ σ := by
      unfold voteFreeze
      congr 2
      omega
    refine add_step (hQ.code 22 _ rfl) (v := BitVec.ofNat 64 (2 * (Δ * σ.toNat)))
      (by rw [hbp9]; exact ofNat_double _) fun f =>
      add_step (hQ.code 23 _ rfl) (v := BitVec.ofNat 64 (2 * (2 * (Δ * σ.toNat))))
        (by rw [get64_set64_self]; exact ofNat_double _) fun f =>
      move_step (hQ.code 24 _ rfl) (get64_set64_self _ _ _)
        (sub_step (hQ.code 25 _ rfl)
          (reads_reg (v := BitVec.ofNat 64 Δ) (by reg_read; exact hax9))
          (x := BitVec.ofNat 64 (2 * (2 * (Δ * σ.toNat)))) (get64_set64_self _ _ _) hfz
          fun f _ _ =>
        add_step (hQ.code 26 _ rfl) (v := BitVec.ofNat 64 (2 * (2 * (Δ * σ.toNat)) + Δ))
          (by reg_read; rw [hax9]; exact (BitVec.ofNat_add _ _).symm) fun f => ?_)
    refine regs_named fun gb eb => ?_
    have hg8b : Keeps [.rax, .rbp, .rcx] g8 gb := by
      rw [eb]
      exact ((((hg89.set (by decide) _).set (by decide) _).set (by decide) _).set
        (by decide) _).set (by decide) _
    have hbpb : gb.get64 .rbp = BitVec.ofNat 64 (4 * (Δ * σ.toNat) + Δ) := by
      rw [eb]; reg_read; congr 1; omega
    have hcxb : gb.get64 .rcx = voteFreeze Δ σ := by rw [eb]; reg_read
    clear eb
    have hsb := hs8.keeps hg8b (by decide)
    have hbxb := (hg8b .rbx (by decide)).trans hbx8
    have h12b := (hg8b .r12 (by decide)).trans h128
    have h13b := (hg8b .r13 (by decide)).trans h138
    have h14b := (hg8b .r14 (by decide)).trans h148
    have hdxb := (hg8b .rdx (by decide)).trans hdx8
    have hkb : Keeps voteRegs g gb := hk8.trans (hg8b.mono (by decide))
    refine cmp_step (hQ.code 27 _ rfl) hbpb h12b fun f _ hcf =>
      jb_step _ (hQ.code 28 _ rfl) (hQ.label _ 98 rfl) hcf (fun hlt => ?_) fun hge => ?_
    · rw [toNat_small (by omega)] at hlt
      exact quiet _ _ _ _ _ _ hkb hsb hSS8 fun _ =>
        ⟨rfl, fun _ _ => rfl, .inl ⟨fun hdue => by have := hdue.2.2; omega, rfl, hL, rfl⟩⟩
    rw [toNat_small (by omega)] at hge
    have hdue : VoteDue Δ B σ τ := ⟨hjoin, hnv, by omega⟩
    -- The lock table goes back to what it was, and there is no vote.
    have back : ∀ g' f' m' Tu S', Keeps walkRegs gb g' →
        Setup p q w R g' m' B Tu S' (k + 32) → SameAbove (k + 105) S6 S' →
        Tu.length = T.length → (∀ j, j < 21 → qwordAt Tu j = qwordAt T j) →
        (∀ j, j < 73 → qwordAt S' (k + 32 + j) = qwordAt T (1110 + j)) →
        (∀ T', T'.length = T.length → (∀ j, j < 21 → qwordAt T' j = qwordAt T j) →
          LockTable T' L →
          ∀ hd, TryVoteLeft Δ n committee κ c on B T L σ τ v pm B T' 1#64 hd) →
        Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 66)⟩ := by
      intro g' f' m' Tu S' hg h' hSS hTul hTu hcopy hleft
      have hS'l := hSS.1
      have restore : ∀ e i g2 f2 m2 T2, 72 - i = e → i ≤ 72 → Keeps walkRegs gb g2 →
          Setup p q w R g2 m2 B T2 S' (k + 32) → T2.length = T.length →
          g2.get64 .rcx = BitVec.ofNat 64 i → (∀ j, j < 21 → qwordAt T2 j = qwordAt T j) →
          (∀ j, j < i → qwordAt T2 (1110 + j) = qwordAt T (1110 + j)) →
          Runs ⟨stateOf s g2 f2 m2, (exe).addrOf (b + 68)⟩ := by
        intro e
        induction e using Nat.strongRecOn with
        | ind e ih =>
          intro i g2 f2 m2 T2 he hi hg2 h2 hT2l hcx2 hlow hdone
          refine label_step (hQ.code 68 _ rfl) (mov_step (hQ.code 69 _ rfl)
            (reads_index (k + 32 + i) h2.stack (by omega) h2.stackLength
              (stack_entry_addr h2.rsp hcx2) (hcopy i (by omega))) ?_)
          have h3 := h2.keeps (l := [.rax]) (g' := g2.set64 .rax (qwordAt T (1110 + i)))
            (by keeps_set) (by decide)
          refine store_index_step (1110 + i) (hQ.code 70 _ rfl) h3.table (by omega) h3.tableLe
            (addr_index (b := 1110) (i := i) h3.rsi
              ((get64_set64_ne _ _ (by decide)).trans hcx2) rfl)
            (get64_set64_self _ _ _) fun m3 hm3 => ?_
          have h4 := h3.setTable hm3 (length_setQword _ (by omega))
          have hlow' : ∀ j, j < 21 →
              qwordAt (setQword T2 (1110 + i) (qwordAt T (1110 + i))) j = qwordAt T j :=
            fun j hj => (qwordAt_setQword_ne _ (by omega) (by omega)).trans (hlow j hj)
          have hdone' : ∀ j, j < i + 1 →
              qwordAt (setQword T2 (1110 + i) (qwordAt T (1110 + i))) (1110 + j) =
                qwordAt T (1110 + j) := fun j hj => by
            by_cases ej : j = i
            · rw [ej, qwordAt_setQword_self _ (by omega)]
            · rw [qwordAt_setQword_ne _ (by omega) (by omega)]
              exact hdone j (by omega)
          have hl' : (setQword T2 (1110 + i) (qwordAt T (1110 + i))).length = T.length :=
            (length_setQword _ (by omega)).trans hT2l
          refine inc_step (hQ.code 71 _ rfl) (v := BitVec.ofNat 64 (i + 1))
            (by rw [get64_set64_ne _ _ (by decide), hcx2]; exact ofNat_succ i) fun f =>
            cmp_const_step (hQ.code 72 _ rfl) (w := BitVec.ofNat 64 (i + 1))
              (get64_set64_self _ _ _) (c := BitVec.ofNat 64 73) rfl fun f _ hcf =>
            jb_step _ (hQ.code 73 _ rfl) (hQ.label _ 68 rfl) hcf (fun hlt => ?_) fun hge => ?_
          · rw [toNat_small (by omega), toNat_small (by decide)] at hlt
            exact ih (72 - (i + 1)) (by omega) (i + 1) _ _ _ _ rfl (by omega)
              ((hg2.set (by decide) _).set (by decide) _)
              (h4.keeps (l := [.rcx]) (by keeps_set) (by decide)) hl'
              (get64_set64_self _ _ _) hlow' hdone'
          · rw [toNat_small (by omega), toNat_small (by decide)] at hge
            refine jump_step _ (hQ.code 74 _ rfl) (hQ.label _ 98 rfl) ?_
            exact quiet _ _ _ _ _ _
              (hkb.trans (((hg2.set (by decide) _).set (by decide) _).mono (by decide)))
              (h4.keeps (l := [.rcx]) (by keeps_set) (by decide)) hSS
              (hleft _ hl' hlow' (hL.window (by omega) hl' fun j h1 h2 => by
                have := hdone' (j - 1110) (by omega)
                rwa [show 1110 + (j - 1110) = j by omega] at this))
      refine label_step (hQ.code 66 _ rfl) (clear_step (hQ.code 67 _ rfl) fun f => ?_)
      exact restore 72 0 _ _ _ Tu rfl (by omega) (hg.set (by decide) _)
        (h'.keeps (l := [.rcx]) (by keeps_set) (by decide)) hTul (get64_set64_self _ _ _) hTu
        fun j hj => absurd hj (Nat.not_lt_zero _)
    -- The walk from the anchor to the head, and the vote.
    have walk : ∀ g' f' m' Tw S' (Lw : List AC.Lock), Keeps walkRegs gb g' →
        Setup p q w R g' m' B Tw S' (k + 32) → SameAbove (k + 105) S6 S' →
        (∀ j, j < 73 → qwordAt S' (k + 32 + j) = qwordAt T (1110 + j)) →
        g'.get64 .rdx = σ → Tw.length = T.length →
        (∀ j, j < 21 → qwordAt Tw j = qwordAt T j) →
        ViewTable B Tw (tryVoteView Δ n B σ) → Sealed Tw (tryVoteView Δ n B σ) →
        LockTable Tw Lw → Lw = tryVoteLocks Δ n committee B L σ → Lw.length < 18 →
        Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 47)⟩ := by
      intro g' f' m' Tw S' Lw hg h' hSS hcopy hdx' hTwl hTw hV hSe hLw hLe hLwl
      subst hLe
      have hS'l := hSS.1
      have hTw' : IsTable B Tw := hT.of_same hTw
      refine label_step (hQ.code 47 _ rfl) (call_anchor n (hQ.code 48 _ rfl) hAn hI hVA hD hLS
        (k := k + 27) h' hTw' hw hc hLw (by omega) (σ := σ) hdx' (by omega)
        fun g2 f2 m2 S2 d hg2 h2 hS2 hax2 hd2 => ?_)
      have hS2l := hS2.1
      have hdle : d < blockCount B ∨ d = 16 := by
        rcases hd2 with ⟨h, -⟩ | ⟨h, -⟩
        · exact .inl h
        · exact .inr h
      have hgg2 : Keeps walkRegs gb g2 := hg.trans (hg2.mono (by decide))
      have hbx2 := (hgg2 .rbx (by decide)).trans hbxb
      refine move_step (hQ.code 49 _ rfl) hax2 (move_step (hQ.code 50 _ rfl)
        ((get64_set64_ne _ _ (by decide)).trans hbx2) ?_)
      refine call_voteDomain Δ (hQ.code 51 _ rfl) hDm (k := k + 31)
        (h2.keeps (l := [.r15, .rdx]) (by keeps_set) (by decide)) hTw' hc (σ := σ)
        (get64_set64_self _ _ _) hΔ (by omega) (by omega)
        fun g3 f3 m3 S3 y hg3 h3 hS3 hax3 hy3 => ?_
      have hS3l := hS3.1
      have hgg3 : Keeps walkRegs gb g3 :=
        ((hgg2.set (by decide) _).set (by decide) _).trans (hg3.mono (by decide))
      have h153 : g3.get64 .r15 = BitVec.ofNat 64 d := (hg3 .r15 (by decide)).trans
        ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
      have hbx3 := (hgg3 .rbx (by decide)).trans hbxb
      refine move_step (hQ.code 52 _ rfl) h153 (move_step (hQ.code 53 _ rfl)
        ((get64_set64_ne _ _ (by decide)).trans hax3) (move_step (hQ.code 54 _ rfl)
          ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
            hbx3)) ?_))
      refine call_head (hQ.code 55 _ rfl) hH hY hSu (k := k + 19)
        (h3.keeps (l := [.rdx, .rcx, .r8]) (by keeps_set) (by decide)) hTw' hc hV hSe (d := d)
        (c := y) (σ := σ) (by omega)
        ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
          (get64_set64_self _ _ _)))
        ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
        (get64_set64_self _ _ _) (by omega) fun g4 f4 m4 S4 hg4 h4 hS4 hax4 => ?_
      have hS4l := hS4.1
      have hhle := headIndex_le (V := tryVoteView Δ n B σ) (c := y) (σ := σ) hw hc hdle
      generalize hxe : headIndex B (tryVoteView Δ n B σ) y σ d = hx at hax4 hhle
      have hgg4 : Keeps walkRegs gb g4 :=
        (((hgg3.set (by decide) _).set (by decide) _).set (by decide) _).trans
          (hg4.mono (by decide))
      have hSS4 : SameAbove (k + 105) S6 S4 :=
        ((hSS.trans (hS2.mono (by omega))).trans (hS3.mono (by omega))).trans
          (hS4.mono (by omega))
      have hcopy4 : ∀ j, j < 73 → qwordAt S4 (k + 32 + j) = qwordAt T (1110 + j) :=
        fun j hj => (hS4.2 _ (by omega)).trans ((hS3.2 _ (by omega)).trans
          ((hS2.2 _ (by omega)).trans (hcopy j hj)))
      refine move_step (hQ.code 56 _ rfl) hax4 ?_
      have h5 := h4.keeps (l := [.r15]) (g' := g4.set64 .r15 (BitVec.ofNat 64 hx))
        (by keeps_set) (by decide)
      have hgg5 : Keeps walkRegs gb (g4.set64 .r15 (BitVec.ofNat 64 hx)) :=
        hgg4.set (by decide) _
      have h155 := get64_set64_self g4 .r15 (BitVec.ofNat 64 hx)
      generalize g4.set64 .r15 (BitVec.ofNat 64 hx) = g5 at h5 hgg5 h155 ⊢
      -- The node votes.
      have cast : ∀ g6 f6 m6 Sc, Keeps walkRegs gb g6 →
          Setup p q w R g6 m6 B Tw Sc (k + 32) → SameAbove (k + 105) S6 Sc →
          g6.get64 .r15 = BitVec.ofNat 64 hx → ¬ VoteEarly Δ B σ τ hx →
          Runs ⟨stateOf s g6 f6 m6, (exe).addrOf (b + 75)⟩ := by
        intro g6 f6 m6 Sc hg6 hu0 hSSc h156 hne
        have hScl := hSSc.1
        have fin : ∀ B' T' x hd,
            VoteCast Δ n committee κ c on B (tryVoteLocks Δ n committee B L σ) σ τ v pm
              (qwordAt B (102 + 49167 * hx)) B' T' x hd →
            T'.length = T.length → (∀ j, j < 21 → qwordAt T' j = qwordAt T j) →
            TryVoteLeft Δ n committee κ c on B T L σ τ v pm B' T' x hd :=
          fun B' T' x hd hcast hl hlow =>
            ⟨hl, hlow, .inr ⟨hdue, d, y, hx, hd2, hy3, hxe.symm, .inr ⟨hne, hcast⟩⟩⟩
        have hVl : (votedBytes B σ).length = 6310912 := (length_votedBytes hBl σ).trans hBl
        have hVq : ∀ j, j ≠ 788860 → j ≠ 788861 →
            qwordAt (votedBytes B σ) j = qwordAt B j :=
          fun j h1 h2 => qwordAt_votedBytes hBl σ h1 h2
        have hre : qwordAt (votedBytes B σ) (102 + 49167 * hx) =
            qwordAt B (102 + 49167 * hx) := hVq _ (by omega) (by omega)
        generalize qwordAt B (102 + 49167 * hx) = rt at hre fin
        refine label_step (hQ.code 75 _ rfl) (const_step (hQ.code 76 _ rfl) (c := 1#64) rfl ?_)
        have hu1 := hu0.keeps (l := [.rax]) (g' := g6.set64 .rax 1#64) (by keeps_set)
          (by decide)
        refine store_step 788860 (hQ.code 77 _ rfl) hu1.mem (by omega) hu1.stateLe
          (addr_of hu1.rdi rfl) (get64_set64_self _ _ _) fun mu1 hmu1 => ?_
        have hu2 := hu1.setState hmu1 (length_setQword _ (by omega))
        refine store_step 788861 (hQ.code 78 _ rfl) hu2.mem
          (by rw [length_setQword _ (by omega)]; omega) hu2.stateLe (addr_of hu2.rdi rfl)
          ((get64_set64_ne _ _ (by decide)).trans ((hg6 .rbx (by decide)).trans hbxb))
          fun mu2 hmu2 => ?_
        have hu3 : Setup p q w R (g6.set64 .rax 1#64) mu2 (votedBytes B σ) Tw Sc (k + 32) :=
          hu2.setState hmu2 (length_setQword _ (by rw [length_setQword _ (by omega)]; omega))
        refine test_step (hQ.code 79 _ rfl)
          ((get64_set64_ne _ _ (by decide)).trans ((hg6 .r14 (by decide)).trans h14b))
          fun f hz => jz_step _ (hQ.code 80 _ rfl) (hQ.label _ 98 rfl) hz (fun h0 => ?_)
            fun hpm => ?_
        · exact quiet _ _ _ _ _ _ (hkb.trans ((hg6.set (by decide) _).mono (by decide))) hu3
            hSSc fun hd => fin _ _ _ hd (.inl ⟨h0, rfl, hLw, rfl⟩) hTwl hTw
        -- The root of the head, and the admission of the vote.
        refine move_step (hQ.code 81 _ rfl) ((get64_set64_ne _ _ (by decide)).trans h156)
          (const_step (hQ.code 82 _ rfl) (c := BitVec.ofNat 64 49167) rfl
          (mulx_step (hQ.code 83 _ rfl) (x := BitVec.ofNat 64 hx)
            (y := BitVec.ofNat 64 49167) (w := BitVec.ofNat 64 (49167 * hx))
            ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
            (get64_set64_self _ _ _)
            (by rw [toNat_small (by omega), toNat_small (by decide), toNat_small (by omega)])
            fun z => ?_))
        refine regs_named fun ga ea => ?_
        have hk1 : Keeps [.rdx, .rcx, .r8] (g6.set64 .rax 1#64) ga := by rw [ea]; keeps_set
        have hcxa : ga.get64 .rcx = BitVec.ofNat 64 (49167 * hx) := by rw [ea]; reg_read
        clear ea
        have hua := hu3.keeps hk1 (by decide)
        have hga : Keeps walkRegs gb ga := (hg6.set (by decide) _).trans (hk1.mono (by decide))
        refine mov_step (hQ.code 84 _ rfl) (v := rt)
          (reads_index (102 + 49167 * hx) hua.mem (by omega) hua.stateLe
            (addr_index (b := 102) (i := 49167 * hx) hua.rdi hcxa rfl) hre) ?_
        refine move_step (hQ.code 85 _ rfl) (v := v)
          ((get64_set64_ne _ _ (by decide)).trans ((hga .r13 (by decide)).trans h13b))
          (move_step (hQ.code 86 _ rfl) (v := rt)
            ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
          (move_step (hQ.code 87 _ rfl) (v := τ)
            ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
              ((get64_set64_ne _ _ (by decide)).trans ((hga .r12 (by decide)).trans h12b))))
          (move_step (hQ.code 88 _ rfl) (v := σ)
            ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
              ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
                ((hga .rbx (by decide)).trans hbxb))))) ?_)))
        refine regs_named fun gc ec => ?_
        have hk2 : Keeps [.r15, .rdx, .rcx, .r8, .r9] ga gc := by
          rw [ec]
          exact (((((Keeps.refl _ ga).set (by decide) _).set (by decide) _).set
            (by decide) _).set (by decide) _).set (by decide) _
        have hdxc : gc.get64 .rdx = v := by rw [ec]; reg_read
        have hcxc : gc.get64 .rcx = rt := by rw [ec]; reg_read
        have h8c : gc.get64 .r8 = τ := by rw [ec]; reg_read
        have h9c : gc.get64 .r9 = σ := by rw [ec]; reg_read
        have h15c : gc.get64 .r15 = rt := by rw [ec]; reg_read
        clear ec
        have huc := hua.keeps hk2 (by decide)
        have hgc : Keeps walkRegs gb gc := hga.trans (hk2.mono (by decide))
        refine call_admitVote (hQ.code 89 _ rfl) hAd hPC (k := k + 28) huc.state
          (by rw [hVq _ (by omega) (by omega)]; exact hp0)
          (by rw [hVq _ (by omega) (by omega)]; exact hp1) hdxc hcxc h8c h9c (by omega)
          fun gd fd md Bd Sd hgd hsd hSd hadm => ?_
        have hSdl := hSd.1
        obtain ⟨hBdl, hBdq, hBdp⟩ :=
          hadm.state hVl (by rw [hVq _ (by omega) (by omega)]; exact hp1)
        have hud : Setup p q w R gd md Bd Tw Sd (k + 32) :=
          hsd.tables ((hgd .rsi (by decide)).trans huc.rsi) huc.tableLength huc.tableLe
        have hgd' : Keeps walkRegs gb gd := hgc.trans (hgd.mono (by decide))
        have h15d : gd.get64 .r15 = rt := (hgd .r15 (by decide)).trans h15c
        have hSSd : SameAbove (k + 105) S6 Sd := hSSc.trans (hSd.mono (by omega))
        refine test_step (hQ.code 90 _ rfl) rfl fun f hz =>
          jz_step _ (hQ.code 91 _ rfl) (hQ.label _ 100 rfl) hz (fun h0 => ?_) fun hne0 => ?_
        · -- The vote does not fit in its pool.
          exact out _ _ _ _ _ _ _ _ (hkb.trans (hgd'.mono (by decide))) hud hSSd rfl rfl
            (fin _ _ _ _ (.inr ⟨hpm, Bd, Tw, _, hadm, hLw, .inl ⟨h0, rfl, rfl, h0⟩⟩) hTwl hTw)
        -- The optimistic confirmation.
        have hsig : ∀ j, j < sigmaQwords → qwordAt Bd j = qwordAt B j := fun j hj => by
          have : sigmaQwords = 786774 := rfl
          rw [hBdq j (.inl (by omega)), hVq j (by omega) (by omega)]
        refine move_step (hQ.code 92 _ rfl) ((hgd' .rbx (by decide)).trans hbxb)
          (move_step (hQ.code 93 _ rfl)
            ((get64_set64_ne _ _ (by decide)).trans ((hgd' .r12 (by decide)).trans h12b)) ?_)
        refine call_optimistic Δ n committee κ c on hΔ hn hcm hcc (hQ.code 94 _ rfl) hOp hJ hI
          hUV hVA hD hLS hUL hO hY hF hA hUp (k := k)
          (hud.keeps (l := [.rdx, .rcx]) (by keeps_set) (by decide)) (hTw'.of_sigma hc hsig)
          (by rw [tree_of_sigma hc hsig]; exact hw)
          (by rw [blockCount_of_sigma hsig]; exact hc) hBdp hLw hLwl (σ := σ) (τ := τ)
          ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
          (get64_set64_self _ _ _) hb hκ (by omega)
          fun ge fe me Be Te Se hge' hue hSo hopt => ?_
        refine const_step (hQ.code 95 _ rfl) (c := 2#64) rfl (move_step (hQ.code 96 _ rfl)
          ((get64_set64_ne _ _ (by decide)).trans ((hge' .r15 (by decide)).trans
            ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
              h15d))))
          (jump_step _ (hQ.code 97 _ rfl) (hQ.label _ 100 rfl) ?_))
        exact out _ _ _ _ _ _ _ _
          (hkb.trans ((((((hgd'.set (by decide) _).set (by decide) _).trans
            (hge'.mono (by decide))).set (by decide) _).set (by decide) _).mono (by decide)))
          (hue.keeps (l := [.rax, .rdx]) (by keeps_set) (by decide))
          (hSSd.trans (hSo.mono (by omega)))
          ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
          (get64_set64_self _ _ _)
          (fin _ _ _ _ (.inr ⟨hpm, Bd, Tw, _, hadm, hLw, .inr ⟨hne0, hopt, rfl, rfl⟩⟩)
            ((OptimisticLeft.tables hopt).1.trans hTwl) fun j hj =>
              ((OptimisticLeft.tables hopt).2 j (by omega)).trans (hTw j hj))
      -- Whether the node is early for the head.
      have hbx5 := (hgg5 .rbx (by decide)).trans hbxb
      refine cmp_step (hQ.code 57 _ rfl) ((hgg5 .r12 (by decide)).trans h12b)
        ((hgg5 .rbp (by decide)).trans hbpb) fun f _ hcf =>
        jae_step _ (hQ.code 58 _ rfl) (hQ.label _ 75 rfl) hcf (fun hge' => ?_) fun hlt => ?_
      · rw [toNat_small (by omega)] at hge'
        exact cast _ _ _ _ hgg5 h5 hSS4 h155 fun hh => hge' hh.1
      rw [toNat_small (by omega)] at hlt
      have early : ∀ g6 f6, Keeps walkRegs gb g6 → Setup p q w R g6 m4 B Tw S4 (k + 32) →
          (σ = 0#64 ∨ qwordAt B (786774 + 117 * hx) ≠ σ) →
          Runs ⟨stateOf s g6 f6 m4, (exe).addrOf (b + 66)⟩ :=
        fun g6 f6 hg6 hu6 hor => back _ _ _ Tw S4 hg6 hu6 hSS4 hTwl hTw hcopy4
          fun T' hl' hlow' hL' hd => ⟨hl', hlow', .inr ⟨hdue, d, y, hx, hd2, hy3, hxe.symm,
            .inl ⟨⟨hlt, hor⟩, rfl, hL', rfl⟩⟩⟩
      refine test_step (hQ.code 59 _ rfl) hbx5 fun f hz =>
        jz_step _ (hQ.code 60 _ rfl) (hQ.label _ 66 rfl) hz (fun h0 => ?_) fun hσ0 => ?_
      · exact early _ _ hgg5 h5 (.inl h0)
      refine move_step (hQ.code 61 _ rfl) h155 (const_step (hQ.code 62 _ rfl)
        (c := BitVec.ofNat 64 117) rfl (mulx_step (hQ.code 63 _ rfl)
          (x := BitVec.ofNat 64 hx) (y := BitVec.ofNat 64 117)
          (w := BitVec.ofNat 64 (117 * hx))
          ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
          (get64_set64_self _ _ _)
          (by rw [toNat_small (by omega), toNat_small (by decide), toNat_small (by omega)])
          fun z => ?_))
      refine regs_named fun g6 e6 => ?_
      have hk6' : Keeps [.rdx, .rcx, .r8] g5 g6 := by rw [e6]; keeps_set
      have hcx6 : g6.get64 .rcx = BitVec.ofNat 64 (117 * hx) := by rw [e6]; reg_read
      clear e6
      have hu6 := h5.keeps hk6' (by decide)
      have hgg6 : Keeps walkRegs gb g6 := hgg5.trans (hk6'.mono (by decide))
      refine compare_step (hQ.code 64 _ rfl)
        (reads_index (786774 + 117 * hx) hu6.mem (by omega) hu6.stateLe
          (addr_index (b := 786774) (i := 117 * hx) hu6.rdi hcx6 rfl) rfl)
        (reads_reg ((hk6' .rbx (by decide)).trans hbx5)) fun f hz _ =>
        jz_step _ (hQ.code 65 _ rfl) (hQ.label _ 75 rfl) hz (fun heq => ?_) fun hneq => ?_
      · exact cast _ _ _ _ hgg6 hu6 hSS4 ((hk6' .r15 (by decide)).trans h155)
          fun hh => hh.2.elim hσ0 fun h1 => h1 heq
      · exact early _ _ hgg6 hu6 (.inr hneq)
    -- The merged view.
    refine move_step (hQ.code 29 _ rfl) hcxb (clear_step (hQ.code 30 _ rfl) fun f => ?_)
    refine regs_named fun g11 e11 => ?_
    have hk11 : Keeps [.r8, .r9] gb g11 := by rw [e11]; keeps_set
    have h811 : g11.get64 .r8 = voteFreeze Δ σ := by rw [e11]; reg_read
    have h911 : g11.get64 .r9 = 0#64 := by rw [e11]; reg_read
    clear e11
    have hV0l : (poolViewValue n B σ (voteFreeze Δ σ) (voteFreeze Δ σ) 0#64).length ≤ 16 := by
      unfold poolViewValue
      split
      · exact Nat.zero_le _
      · exact Nat.le_trans (length_poolViewTo n B σ _ _ _ _) hp0
    refine call_poolView n hn (hQ.code 31 _ rfl) hPV hI hVA' (k := k + 24)
      (hsb.keeps hk11 (by decide)) hT (by omega) hc hp0 ((hk11 .rdx (by decide)).trans hdxb)
      ((hk11 .rcx (by decide)).trans hcxb) h811 h911 (by omega)
      fun g12 f12 m12 T12 S12 hg12 h12 hS12 hV12 hU12 hl12 hs12 => ?_
    have hS12l := hS12.1
    have hT12 : IsTable B T12 := hT.of_same fun j hj => hs12 j (.inl hj)
    have hgb12 : Keeps walkRegs gb g12 := (hk11.mono (by decide)).trans (hg12.mono (by decide))
    refine move_step (hQ.code 32 _ rfl) ((hgb12 .rbx (by decide)).trans hbxb) ?_
    refine call_viewDeclared n hn (hQ.code 33 _ rfl) hVD hI hVA' hPC (k := k + 24)
      (h12.keeps (l := [.rdx]) (by keeps_set) (by decide)) hT12 hV12 hU12 hV0l hc hp0 hdecl
      (σ := σ) (get64_set64_self _ _ _) (by omega)
      fun g13 f13 m13 T13 S13 hg13 h13 hS13 hV13 hU13 hl13 hs13 => ?_
    have hS13l := hS13.1
    have hV13' : ViewTable B T13 (tryVoteView Δ n B σ) := hV13
    have hU13' : Unsealed T13 (tryVoteView Δ n B σ) := hU13
    refine call_viewSeal (hQ.code 34 _ rfl) hVS (k := k + 31) h13 hV13' hU13' (by omega)
      fun g14 f14 m14 T14 S14 hg14 h14 hS14 hV14 hSe14 hl14 hs14 => ?_
    have hS14l := hS14.1
    have hT14l : T14.length = T.length := hl14.trans (hl13.trans hl12)
    have hT14low : ∀ j, j < 21 → qwordAt T14 j = qwordAt T j := fun j hj =>
      (hs14 j (.inl hj)).trans ((hs13 j (.inl hj)).trans (hs12 j (.inl hj)))
    have hT14hi : ∀ j, 1110 ≤ j → qwordAt T14 j = qwordAt T j := fun j hj =>
      (hs14 j (.inr hj)).trans ((hs13 j (.inr hj)).trans (hs12 j (.inr hj)))
    have hL14 : LockTable T14 L := hL.same hT14l hT14hi
    have hgb14 : Keeps walkRegs gb g14 :=
      ((hgb12.set (by decide) _).trans (hg13.mono (by decide))).trans (hg14.mono (by decide))
    have hSS14 : SameAbove (k + 105) S6 S14 :=
      ((hSS8.trans (hS12.mono (by omega))).trans (hS13.mono (by omega))).trans
        (hS14.mono (by omega))
    -- The copy of the lock table, and the unlocking.
    have copy : ∀ e i g' f' m' S', 72 - i = e → i ≤ 72 → Keeps walkRegs gb g' →
        Setup p q w R g' m' B T14 S' (k + 32) → SameAbove (k + 105) S6 S' →
        g'.get64 .rcx = BitVec.ofNat 64 i →
        (∀ j, j < i → qwordAt S' (k + 32 + j) = qwordAt T (1110 + j)) →
        Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 36)⟩ := by
      intro e
      induction e using Nat.strongRecOn with
      | ind e ih =>
        intro i g' f' m' S' he hi hg h' hSS hcx' hdone
        have hS'l := hSS.1
        refine label_step (hQ.code 36 _ rfl) (mov_step (hQ.code 37 _ rfl)
          (reads_index (1110 + i) h'.table (by omega) h'.tableLe
            (addr_index (b := 1110) (i := i) h'.rsi hcx' rfl) (hT14hi _ (by omega))) ?_)
        have h1 := h'.keeps (l := [.rax]) (g' := g'.set64 .rax (qwordAt T (1110 + i)))
          (by keeps_set) (by decide)
        refine store_index_step (k + 32 + i) (hQ.code 38 _ rfl) h1.stack (by omega)
          h1.stackLength
          (stack_entry_addr h1.rsp ((get64_set64_ne _ _ (by decide)).trans hcx'))
          (get64_set64_self _ _ _) fun m2 hm2 => ?_
        have h2 := h1.setStack hm2 (length_setQword _ (by omega))
        have hdone' : ∀ j, j < i + 1 →
            qwordAt (setQword S' (k + 32 + i) (qwordAt T (1110 + i))) (k + 32 + j) =
              qwordAt T (1110 + j) := fun j hj => by
          by_cases ej : j = i
          · rw [ej, qwordAt_setQword_self _ (by omega)]
          · rw [qwordAt_setQword_ne _ (by omega) (by omega)]
            exact hdone j (by omega)
        have hSS' :
            SameAbove (k + 105) S6 (setQword S' (k + 32 + i) (qwordAt T (1110 + i))) :=
          hSS.trans (SameAbove.set _ (by omega) (by omega))
        refine inc_step (hQ.code 39 _ rfl) (v := BitVec.ofNat 64 (i + 1))
          (by rw [get64_set64_ne _ _ (by decide), hcx']; exact ofNat_succ i) fun f =>
          cmp_const_step (hQ.code 40 _ rfl) (w := BitVec.ofNat 64 (i + 1))
            (get64_set64_self _ _ _) (c := BitVec.ofNat 64 73) rfl fun f _ hcf =>
          jb_step _ (hQ.code 41 _ rfl) (hQ.label _ 36 rfl) hcf (fun hlt => ?_) fun hge' => ?_
        · rw [toNat_small (by omega), toNat_small (by decide)] at hlt
          exact ih (72 - (i + 1)) (by omega) (i + 1) _ _ _ _ rfl (by omega)
            ((hg.set (by decide) _).set (by decide) _)
            (h2.keeps (l := [.rcx]) (by keeps_set) (by decide)) hSS' (get64_set64_self _ _ _)
            hdone'
        rw [toNat_small (by omega), toNat_small (by decide)] at hge'
        have hi72 : i = 72 := by omega
        have e73 : BitVec.ofNat 64 (i + 1) = 73#64 := by subst hi72; rfl
        refine regs_named fun gx ex => ?_
        have hgx : Keeps walkRegs gb gx := by
          rw [ex]; exact (hg.set (by decide) _).set (by decide) _
        have hcxx : gx.get64 .rcx = 73#64 := by rw [ex]; reg_read; exact e73
        have hx' := h2.keeps (l := [.rcx]) (g' := gx) (by rw [ex]; keeps_set) (by decide)
        clear ex
        have hbxx := (hgx .rbx (by decide)).trans hbxb
        have hS''l := hSS'.1
        refine move_step (hQ.code 42 _ rfl) hbxx (test_step (hQ.code 43 _ rfl)
          ((get64_set64_ne _ _ (by decide)).trans hbxx) fun f hz =>
          jz_step _ (hQ.code 44 _ rfl) (hQ.label _ 47 rfl) hz (fun h0 => ?_) fun hσ0 => ?_)
        · -- The slot 0: no lock is moved.
          exact walk _ _ _ T14 _ L (hgx.set (by decide) _)
            (hx'.keeps (l := [.rdx]) (by keeps_set) (by decide)) hSS'
            (fun j hj => hdone' j (by omega)) (get64_set64_self _ _ _) hT14l hT14low hV14
            hSe14 hL14 (by unfold tryVoteLocks; rw [ite_eq_left h0]) hLl
        refine call_unlock n committee hcm (hQ.code 45 _ rfl) hUL hI hVA hO hY (k := k + 23)
          (hx'.keeps (l := [.rdx]) (by keeps_set) (by decide)) (hT.of_same hT14low) hw hc hL14
          (by omega) hV14 hSe14 (σ := σ) (c := 73#64) (get64_set64_self _ _ _)
          ((get64_set64_ne _ _ (by decide)).trans hcxx) (by omega)
          fun g15 f15 m15 T15 S15 hg15 h15 hS15 hL15 hl15 hs15 => ?_
        have hS15l := hS15.1
        refine move_step (hQ.code 46 _ rfl)
          ((hg15 .rbx (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hbxx)) ?_
        exact walk _ _ _ T15 S15 _
          (((hgx.set (by decide) _).trans (hg15.mono (by decide))).set (by decide) _)
          (h15.keeps (l := [.rdx]) (by keeps_set) (by decide))
          (hSS'.trans (hS15.mono (by omega)))
          (fun j hj => (hS15.2 _ (by omega)).trans (hdone' j (by omega)))
          (get64_set64_self _ _ _) (hl15.trans hT14l)
          (fun j hj => (hs15 j (by omega)).trans (hT14low j hj))
          (hV14.of_same hl15 fun j _ hj => hs15 j hj) (hSe14.same hV14.fits hs15) hL15
          (by unfold tryVoteLocks; rw [ite_eq_right hσ0])
          (by
            unfold unlockedLocks liveLocksValue
            rw [List.length_map]
            exact Nat.lt_of_le_of_lt (List.length_filterMap_le _ _) hLl)
    refine clear_step (hQ.code 35 _ rfl) fun f => ?_
    exact copy 72 0 _ _ _ _ rfl (by omega) (hgb14.set (by decide) _)
      (h14.keeps (l := [.rcx]) (by keeps_set) (by decide)) hSS14 (get64_set64_self _ _ _)
      fun j hj => absurd hj (Nat.not_lt_zero _)
  -- Whether the node has voted in the slot.
  refine cmp_mem_const_step 788860 (hQ.code 15 _ rfl) hs8.mem (by omega) hs8.stateLe
    (addr_of hs8.rdi rfl) (c := 0#64) rfl fun f hz _ =>
    jz_step _ (hQ.code 16 _ rfl) (hQ.label _ 19 rfl) hz (fun h0 => ?_) fun hne0 => ?_
  · exact time _ fun hh => hh.1 h0
  refine cmp_mem_step 788861 (hQ.code 17 _ rfl) hs8.mem (by omega) hs8.stateLe
    (addr_of hs8.rdi rfl) hbx8 fun f hz _ =>
    jz_step _ (hQ.code 18 _ rfl) (hQ.label _ 98 rfl) hz (fun heq => ?_) fun hne1 => ?_
  · exact quiet _ _ _ _ _ _ hk8 hs8 hSS8 fun _ =>
      ⟨rfl, fun _ _ => rfl, .inl ⟨fun hdue => hdue.2.1 ⟨hne0, heq⟩, rfl, hL, rfl⟩⟩
  exact time _ fun hh => hne1 hh.2

/-- A call of `.LtryVote`. -/
theorem call_tryVote (Δ n committee κ c : Nat) (on : Bool) (hΔ : Δ < 2 ^ 64) (hn : n < 2 ^ 64)
    (hcm : committee < 2 ^ 64) (hcc : c < 2 ^ 64) {i : Nat}
    (hd : P[i]? = some (callTo ".LtryVote"))
    (hQ : HasAt P (tryVote Δ) b) (hJ : HasAt P (joined Δ) bj) (hPV : HasAt P (poolView n) bpv)
    (hI : HasAt P blockIndex bi) (hVA' : HasAt P viewAdd bva)
    (hVD : HasAt P (viewDeclared n) bvd) (hPC : HasAt P poolCounted bpc)
    (hVS : HasAt P viewSeal bvs) (hUL : HasAt P (unlock committee) bn)
    (hVA : HasAt P viableAncestor bv) (hO : HasAt P viewOpponents bo) (hY : HasAt P viewTally bt)
    (hAn : HasAt P anchor ban) (hD : HasAt P deepest bd) (hLS : HasAt P lockSet bl)
    (hDm : HasAt P (voteDomain Δ) bdm) (hH : HasAt P head bh) (hSu : HasAt P viewSupporters bsu)
    (hAd : HasAt P admitVote bad) (hOp : HasAt P (optimistic Δ n committee on) bop)
    (hUV : HasAt P unvetoed bu) (hF : HasAt P (fastLock κ c) bf) (hA : HasAt P lockAdd ba)
    (hUp : HasAt P updateLatest bp)
    (h : Setup p q w R g m B T S (k + 112)) (hT : IsTable B T) (hw : ParentsFirst (tree B))
    (hc : blockCount B ≤ 16) (hp0 : (qwordAt B 788680).toNat ≤ 16)
    (hp1 : (qwordAt B 788729).toNat ≤ 16)
    (hdecl : ∀ a, a < blockCount B → (qwordAt B (786824 + 117 * a)).toNat ≤ 16)
    {L : List AC.Lock} (hL : LockTable T L) (hLl : L.length < 18)
    {σ τ v pm : BitVec 64} (hdx : g.get64 .rdx = σ) (hcx : g.get64 .rcx = τ)
    (hr8 : g.get64 .r8 = v) (hr9 : g.get64 .r9 = pm)
    (hb : 4 * (Δ * σ.toNat) + 2 * Δ < 2 ^ 64) (hκ : σ.toNat + κ < 2 ^ 64)
    (hk : 8 * (k + 112) ≤ S.length)
    (done : ∀ g' f' m' B' T' S', Keeps lockRegs g g' →
      Setup p q w R g' m' B' T' S' (k + 112) → SameAbove (k + 112) S S' →
      TryVoteLeft Δ n committee κ c on B T L σ τ v pm B' T' (g'.get64 .rax) (g'.get64 .rdx) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  call_sub _ hd (hQ.label _ 0 rfl) h hk fun m' S' h' hS' hra =>
    tryVote_exec Δ n committee κ c on hΔ hn hcm hcc hQ hJ hPV hI hVA' hVD hPC hVS hUL hVA hO hY
      hAn hD hLS hDm hH hSu hAd hOp hUV hF hA hUp h' hT hw hc hp0 hp1 hdecl hL hLl
      ((get64_set64_ne _ _ (by decide)).trans hdx) ((get64_set64_ne _ _ (by decide)).trans hcx)
      ((get64_set64_ne _ _ (by decide)).trans hr8) ((get64_set64_ne _ _ (by decide)).trans hr9)
      hb hκ (by rw [hS'.1]; exact hk) hra fun g2 f2 m2 B2 T2 S2 hg2 h2 hS2 hleft =>
      done _ _ _ _ _ _ ((((Keeps.refl (.rsp :: lockRegs) g).set (by decide) _).trans hg2).restore
        (h2.rsp.trans h.rsp.symm)) h2 (hS'.trans (hS2.mono (Nat.le_succ _))) hleft

end

end GoldilocksAsm
