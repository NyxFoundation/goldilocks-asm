module

public import GoldilocksAsm.AcOnTick.Program
public import GoldilocksAsm.AcOnTick.Executable
public import GoldilocksAsm.Common.Ac.Subroutines.CallFrame
public import GoldilocksAsm.Common.Ac.Subroutines.VoteParts
public import GoldilocksAsm.Common.Ac.Subroutines.TryVoteSpec
public import GoldilocksAsm.Common.Ac.Subroutines.ConfirmationSpec
import Kraken.X64.Sep

/-! # The execution of `ac_on_tick`

`acOnTick_exec` runs the instructions of the procedure of `ac_on_tick` (`acOnTickCode`,
`AcOnTick/Program.lean`) in kraken's x86-64 semantics (`step1`), from its entry to the return
address, in any program that has them and the subroutines they call. The proof follows the program:
the start of a call that can vote (`Common/Ac/Subroutines/CallFrame.lean`), the test that the node
has joined, the two times of a slot at which a tick acts, with the voting transition at the first
and the confirmation update at the second (`Common/Ac/Subroutines/`), and the end of the call.
After each subroutine, what it leaves is read as a value (`MovedTo.value`, `tryVote_value`,
`confirmation_value`), so that what the call leaves is stated with `acOnTickStep`
(`AcOnTickLeft`). Nothing in this file defines how an instruction executes. -/

public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks
open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

/-- `acOnTickStep` with its times as natural numbers, for a `Δ` that is the natural number `D`:
nothing but the move of the current slot when the node has not joined; the voting transition at
`4Δ·s + Δ`; the confirmation update of the slot `s − 1` at `4Δ·s + 2Δ` in a slot after 0; and
nothing but the move at the other times. -/
private theorem acOnTickStep_eq (sp : AC.ACParams) {D : Nat} (hD : sp.Δ = (D : Int))
    (v : AbsNodeValue sp.n) (self : Fin sp.n) (mv : Bool) (t s : Nat) :
    acOnTickStep sp v self mv t s =
      if joinedValue sp (advanceSlot v s) s = false then (advanceSlot v s, none)
      else if t = 4 * (D * s) + D then tryVoteValue sp (advanceSlot v s) self mv t s
      else if t = 4 * (D * s) + 2 * D ∧ 0 < s then
        (updateConfirmationValue sp (advanceSlot v s) (s - 1), none)
      else (advanceSlot v s, none) := by
  have hpos : 0 < D := by
    have : (0 : Int) < sp.Δ := sp.toParams.hΔ
    rw [hD] at this
    exact Int.ofNat_lt.1 this
  have e : 4 * sp.Δ * (s : Int) = ((4 * (D * s) : Nat) : Int) := by
    rw [hD]
    push_cast
    rw [Int.mul_assoc]
  have c1 : ((t : Int) = 4 * sp.Δ * (s : Int) + sp.Δ) ↔ t = 4 * (D * s) + D := by
    rw [e, hD]
    generalize 4 * (D * s) = N
    omega
  have c2 : ((t : Int) = 4 * sp.Δ * (s : Int) + 2 * sp.Δ) ↔ t = 4 * (D * s) + 2 * D := by
    rw [e, hD]
    generalize 4 * (D * s) = N
    omega
  unfold acOnTickStep
  by_cases hj : joinedValue sp (advanceSlot v s) s = false
  · rw [ite_eq_left hj, ite_eq_left hj]
  rw [ite_eq_right hj, ite_eq_right hj]
  dsimp only
  by_cases h1 : t = 4 * (D * s) + D
  · rw [ite_eq_left (c1.2 h1), ite_eq_left h1, ite_eq_right (fun h => by have := c2.1 h.1; omega)]
  · rw [ite_eq_right (fun h => h1 (c1.1 h)), ite_eq_right h1]
    by_cases h2 : t = 4 * (D * s) + 2 * D ∧ 0 < s
    · rw [ite_eq_left ⟨c2.2 h2.1, h2.2⟩, ite_eq_left h2]
    · rw [ite_eq_right (fun h => h2 ⟨c2.1 h.1, h.2⟩), ite_eq_right h2]

/-- **What a call of `ac_on_tick` that passes its checks leaves**, for the parameters `sp` of the
abstract specification, from the concrete state `B`, at the time `τ` of the slot `σ`, for the
validator `self` with the vote permission `pm`: the concrete state `B'`, and `rax` and `rdx`. The
subroutines gave `x`, and `hd` with it, and left the concrete state `B₄` and the locks `L` in the
lock table. When `x` is 0, the pool of the slot of `acOnTickStep` is above its capacity; else
`acOnTickStep` gives the value of `B₄` with the locks `L`, and a vote, for the root `hd`, exactly
when `x` is 2. The call returns 0 in both registers, and leaves `B`, when `x` is 0 or the locks,
each listed once, are more than sixteen; else it stores these locks in `B₄`, which gives `B'`, and
returns `x`, with `hd` in `rdx` after 2 and 0 there after 1. `B₄` differs from `B` only in
quadwords a call of the AC can write (`AcWritten`). -/
@[expose] def AcOnTickLeft (sp : AC.ACParams) (B B' : List UInt8) (σ τ pm : BitVec 64)
    (self : Fin sp.n) (rax rdx : BitVec 64) : Prop :=
  ∃ (B₄ : List UInt8) (L : List AC.Lock) (x hd : BitVec 64),
    InvNode sp.n B₄ ∧
    (B₄.length = 6310912 ∧ ∀ z, ¬ AcWritten z → qwordAt B₄ z = qwordAt B z) ∧
    ((x = 0#64 ∧ voteCapacity <
        (acOnTickStep sp (absNodeValue sp.n B) self (decide (pm ≠ 0#64)) τ.toNat
          σ.toNat).1.pool.length) ∨
      ∃ e, acOnTickStep sp (absNodeValue sp.n B) self (decide (pm ≠ 0#64)) τ.toNat σ.toNat =
            (({ absNodeValue sp.n B₄ with locks := L } : AbsNodeValue sp.n), e) ∧
        ((x = 1#64 ∧ e = none) ∨ (x = 2#64 ∧ e = some ⟨self, σ.toNat, hd.toNat⟩))) ∧
    ((rax = 0#64 ∧ rdx = 0#64 ∧ B' = B ∧ (x = 0#64 ∨ 16 < L.dedup.length)) ∨
      (x ≠ 0#64 ∧ L.dedup.length ≤ 16 ∧ LocksStored B₄ B' L.dedup ∧ rax = x ∧
        rdx = if x = 2#64 then hd else 0#64))

section
variable {P : Program} [layout : WellFormedLayout P] {post : MachineState → Prop} {b : Nat}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **The execution of `ac_on_tick`**: entered with the time `τ` in `rsi`, the slot `σ` in `rdx`,
the validator `v` in `rcx` and its vote permission `pm` in `r8`, on a concrete state `B` that
satisfies the representation invariant and has a block with the root of `F`, it returns. When the
time and the slot do not pass the checks or `v` is not below `n`, it returns 0 in `rax` and in
`rdx` and leaves the concrete state as it was; else it leaves what `AcOnTickLeft` says. -/
theorem acOnTick_exec (sp : AC.ACParams) {Δ : Nat} (hD : sp.Δ = (Δ : Int)) (hΔl : Δ < 2 ^ 64)
    (hn : sp.n ≤ validatorLimit) (hk : sp.k ≤ lockWindowLimit)
    (hcm : sp.committeeSize < 2 ^ 64) (hcc : sp.c < 2 ^ 64) (hgr : sp.genesisRoot < 2 ^ 64)
    (hQ : HasAt P (acOnTickCode Δ sp.k sp.n) b)
    (vp : VoteParts P Δ sp.k sp.c sp.n sp.committeeSize sp.optimistic) {bcf : Nat}
    (hCf : HasAt P (confirmation Δ sp.k sp.genesisRoot sp.committeeSize) bcf)
    {pre rest : Program} (hpre : pre.length = b + 1 + 9)
    (hP : P = pre ++ (slotCheck Δ sp.k (".LacOnTick" ++ "Refuse") ++ rest))
    (hreject : (".LacOnTick" ++ "Refuse") ∈
      Kraken.Program.labels (slotCheck Δ sp.k (".LacOnTick" ++ "Refuse") ++ rest : Program))
    (hbound : (slotCheck Δ sp.k (".LacOnTick" ++ "Refuse") ++ rest : Program).usedLabels ⊆
      Kraken.Program.labels (slotCheck Δ sp.k (".LacOnTick" ++ "Refuse") ++ rest : Program))
    (s : MachineData) (ra : Int64) (B : List UInt8) (p σ τ v pm : BitVec 64)
    (R : Mem 64 → Prop) (hB : B.length = 6310912) (hI : InvNode sp.n B)
    (hF : ∃ i, i < blockCount B ∧ blockRoot B i = rootF B)
    (hdi : s.regs.get64 .rdi = p) (hsi : s.regs.get64 .rsi = τ) (hdx : s.regs.get64 .rdx = σ)
    (hcx : s.regs.get64 .rcx = v) (h8 : s.regs.get64 .r8 = pm)
    (hmem : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆
      (Reserve 12144 s.regs.rsp.toBitVec ⋆ (Eq (B.At p) ⋆ R)))
    (done : ∀ (st : MachineData) (B' : List UInt8), st.df = s.df →
      Keeps (.rsp :: .rsi :: lockRegs) s.regs st.regs →
      st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8 → B'.length = 6310912 →
      (st.dmem =⋆ Owned 8 s.regs.rsp.toBitVec ⋆
        (Reserve 12144 s.regs.rsp.toBitVec ⋆ (Eq (B'.At p) ⋆ R))) →
      ((st.regs.rax.toBitVec = 0#64 ∧ st.regs.rdx.toBitVec = 0#64 ∧ B' = B ∧
          ¬ (SlotPasses Δ sp.k (qwordAt B acAt).toNat τ.toNat σ.toNat ∧ v.toNat < sp.n)) ∨
        (SlotPasses Δ sp.k (qwordAt B acAt).toNat τ.toNat σ.toNat ∧ ∃ hv : v.toNat < sp.n,
          AcOnTickLeft sp B B' σ τ pm ⟨v.toNat, hv⟩ st.regs.rax.toBitVec
            st.regs.rdx.toBitVec)) →
      post ⟨st, ra⟩) :
    Runs ⟨s, (exe).addrOf b⟩ := by
  have parts := vp.shared
  obtain ⟨bi, hBI⟩ := parts.blockIndex
  obtain ⟨bva, hVA⟩ := parts.viableAncestor
  obtain ⟨bde, hDe⟩ := parts.deepest
  obtain ⟨bls, hLSet⟩ := parts.lockSet
  obtain ⟨ban, hAn⟩ := parts.anchor
  obtain ⟨bvd, hVAdd⟩ := parts.viewAdd
  obtain ⟨bvs, hVSeal⟩ := parts.viewSeal
  obtain ⟨bvt, hVT⟩ := parts.viewTally
  obtain ⟨bsu, hVSu⟩ := parts.viewSupporters
  obtain ⟨bvo, hVO⟩ := parts.viewOpponents
  obtain ⟨blt, hLSt⟩ := parts.lockStore
  obtain ⟨bla, hLA⟩ := parts.lockAdd
  obtain ⟨bpc, hPC⟩ := parts.poolCounted
  obtain ⟨bad, hAd⟩ := parts.admitVote
  obtain ⟨buv, hUV⟩ := parts.unvetoed
  obtain ⟨bup, hUp⟩ := parts.updateLatest
  obtain ⟨bj, hBJ⟩ := vp.joined
  obtain ⟨bpv, hBPV⟩ := vp.poolView
  obtain ⟨bdc, hBVD⟩ := vp.viewDeclared
  obtain ⟨bul, hBUL⟩ := vp.unlock
  obtain ⟨bh, hBH⟩ := vp.head
  obtain ⟨bdm, hBDm⟩ := vp.voteDomain
  obtain ⟨bfl, hBFL⟩ := vp.fastLock
  obtain ⟨bop, hBOp⟩ := vp.optimistic
  obtain ⟨btv, hBTV⟩ := vp.tryVote
  obtain ⟨bcs, hBCopy⟩ := vp.copy
  obtain ⟨⟨bcp, hCP⟩, ⟨bas, hAS⟩, ⟨bar, hAR⟩⟩ := hBCopy.acCopy
  have hn64 : sp.n < 2 ^ 64 := Nat.lt_of_le_of_lt hn (by decide)
  have hmem' : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆
      (Reserve (8 * 112 + (11200 + 8 * 6)) s.regs.rsp.toBitVec ⋆ (Eq (B.At p) ⋆ R)) := hmem
  obtain ⟨S, T, C, U, w, q, c, u, hS, hT, hC, hU, hUra, hq, hc, hu, hr, hm, join⟩ :=
    cut_frame 112 (by decide) hmem'
  rw [frame_order] at hm
  -- The code of the end of the call, and the labels.
  have hE : ∀ k d, (callEnd ".LacOnTick")[k]? = some d → P[b + 75 + k]? = some d :=
    hQ.code_of (pre := (acOnTickCode Δ sp.k sp.n).take 75) (post := []) rfl
  have hOut : P.findIdx? (·.isLabel (".LacOnTick" ++ "Out")) = some (b + 75 + 13) :=
    hQ.label _ (75 + 13) rfl
  have hLeave : P.findIdx? (·.isLabel (".LacOnTick" ++ "Leave")) = some (b + 75 + 15) :=
    hQ.label _ (75 + 15) rfl
  have hBack : P.findIdx? (·.isLabel (".LacOnTick" ++ "Back")) = some (b + 75 + 23) :=
    hQ.label _ (75 + 23) rfl
  have hUpdate : P.findIdx? (·.isLabel ".LacOnTickUpdate") = some (b + 66) := hQ.label _ 66 rfl
  have hNone : P.findIdx? (·.isLabel ".LacOnTickNone") = some (b + 73) := hQ.label _ 73 rfl
  have hEnd : P.findIdx? (·.isLabel (".LacOnTick" ++ "End")) = some (b + 75) :=
    hQ.label _ 75 rfl
  -- The return, from the memory of the call.
  have fin_ : ∀ (s1 : MachineData) (g' : Reg64s) (f' : StatusFlags) (m' : Mem 64)
      (B' T' S' C' U' : List UInt8), s1.df = s.df →
      Keeps (.rsp :: .rsi :: lockRegs) s.regs g' →
      g'.get64 .rsp = u + BitVec.ofNat 64 (8 * 7) → B'.length = 6310912 →
      S'.length = 8 * 112 → T'.length = 9464 → C'.length = 1736 → U'.length = 56 →
      (m' =⋆ Eq (B'.At p) ⋆ (Eq (T'.At q) ⋆ (Eq (S'.At w) ⋆ (Eq (C'.At c) ⋆
        (Eq (U'.At u) ⋆ R))))) →
      ((g'.get64 .rax = 0#64 ∧ g'.get64 .rdx = 0#64 ∧ B' = B ∧
          ¬ (SlotPasses Δ sp.k (qwordAt B acAt).toNat τ.toNat σ.toNat ∧ v.toNat < sp.n)) ∨
        (SlotPasses Δ sp.k (qwordAt B acAt).toNat τ.toNat σ.toNat ∧ ∃ hv : v.toNat < sp.n,
          AcOnTickLeft sp B B' σ τ pm ⟨v.toNat, hv⟩ (g'.get64 .rax) (g'.get64 .rdx))) →
      post ⟨stateOf s1 g' f' m', ra⟩ := by
    intro s1 g' f' m' B' T' S' C' U' hdf hg' hsp' hB' hS' hT' hC' hU' hm' hcase
    refine done _ B' hdf hg' ?_ hB' ?_ hcase
    · show g'.get64 .rsp = _
      rw [hsp', hr]
      exact (add_qwords u 6 1).symm
    · rw [← frame_order] at hm'
      exact join m' (Eq (B'.At p) ⋆ R) S' T' C' U' hS' hT' hC' hU' hm'
  refine label_step (s := s) (g := s.regs) (f := s.status) (m := s.dmem) (hQ.code 0 _ rfl) ?_
  refine callStart_checks (l := ".LacOnTick") hΔl hk hn64
    (hQ.code_of (pre := [.label "acOnTick"]) (post := (acOnTickCode Δ sp.k sp.n).drop 40) rfl)
    hpre hP hreject hbound (hQ.label _ 102 rfl) hm hU hB hr hdi ?_ ?_
  rotate_left
  · -- The call is rejected by its checks.
    intro s1 g1 f1 m1 U1 hdf hk1 hsp1 hU1 hra1 hm1 hno
    show Runs ⟨_, (exe).addrOf (b + 75 + 27)⟩
    refine callEnd_refuse hE hLeave hm1 hU1 (hra1.trans hUra) hsp1 (hk1.mono (by decide))
      fun g' f' hg' hax hdx' hsp' => Eventually.done _ ?_
    refine fin_ s1 g' f' m1 B T S C U1 hdf hg' hsp' hB hS hT hC hU1.length hm1
      (.inl ⟨hax, hdx', rfl, fun h => ?_⟩)
    rcases hno with h1 | h1
    · exact h1 (by rw [hsi, hdx]; exact h.1)
    · rw [hcx] at h1
      exact Nat.not_lt.2 h1 h.2
  intro s1 g1 f1 m1 U1 hdf hk1 hsp1 hU1 hra1 hm1 h12 h13 _ hdx1 hpass hvn _
  rw [hsi, hdx] at hpass
  rw [hcx] at hvn h12
  rw [h8] at h13
  rw [hdx] at hdx1
  have hpass' := hpass
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hpass'
  have hΔ0 : 0 < Δ := Nat.pos_of_ne_zero fun e => by
    rw [e] at hp1 hp2
    omega
  have hmle : (qwordAt B 788679).toNat ≤ σ.toNat := hp3
  have hlim : timeLimit = 2 ^ 62 := rfl
  rw [hlim] at hp4
  have hmul : Δ * (σ.toNat + sp.k + 2) = Δ * σ.toNat + Δ * sp.k + Δ * 2 := by
    rw [Nat.mul_add, Nat.mul_add]
  have hge : σ.toNat + sp.k + 2 ≤ Δ * (σ.toNat + sp.k + 2) := Nat.le_mul_of_pos_left _ hΔ0
  have hbnd : 4 * (Δ * σ.toNat) + 2 * Δ < 2 ^ 64 := by omega
  have hκb : σ.toNat + sp.k < 2 ^ 64 := by omega
  have hs : sigmaQwords = 786774 := rfl
  -- The frame of the call.
  have hdi1 : g1.get64 .rdi = p := (hk1 .rdi (by decide)).trans hdi
  have hsi1 : g1.get64 .rsi = τ := (hk1 .rsi (by decide)).trans hsi
  show Runs ⟨_, (exe).addrOf (b + 40)⟩
  refine callStart_frame (n := sp.n) (K := 110) (u := u)
    (hQ.code_of (pre := (acOnTickCode Δ sp.k sp.n).take 40)
      (post := (acOnTickCode Δ sp.k sp.n).drop 50) rfl)
    parts hAS hCP hm1 hB hI hT hC (by rw [hS]) (by rw [hS]; decide) hq hc hu hdi1
    (hsp1.trans (BitVec.add_zero u)) hdx1 hsi1 hmle ?_
  intro g2 f2 m2 B₁ T₁ S₁ C₁ hk2 hbx2 hbp2 h2 hS₁ hT₁ hC₁ hsv hmv hI₁ hTb₁ hLT₁
  have hB₁ := h2.stateLength
  obtain ⟨hv1, -⟩ := hmv.value hn hI hmle
  have hc₁ : blockCount B₁ ≤ 16 := hI₁.sigma.blockCount_le
  have hLl₁ : (lockItems B₁).length ≤ 16 := by
    rw [length_lockItems]
    exact hI₁.lockCount_le
  have hS₁l : S₁.length = 8 * 112 := hS₁.trans hS
  have hk02 : Keeps (savedRegs ++ .rsp :: .rsi :: lockRegs) s.regs g2 :=
    (hk1.mono (by decide)).trans (hk2.mono (by decide))
  have h122 : g2.get64 .r12 = v := (hk2 .r12 (by decide)).trans h12
  have h132 : g2.get64 .r13 = pm := (hk2 .r13 (by decide)).trans h13
  have hσall : ∀ j, j < sigmaQwords → qwordAt B₁ j = qwordAt B j :=
    fun j hj => hmv.before j (by omega)
  have hF₁ : ∃ i, i < blockCount B₁ ∧ blockRoot B₁ i = rootF B₁ := by
    obtain ⟨i, hi, hroot⟩ := hF
    refine ⟨i, by rw [blockCount_of_sigma hσall]; exact hi, ?_⟩
    rw [blockRoot_of_sigma hσall (Nat.lt_of_lt_of_le hi hI.sigma.blockCount_le), hroot]
    unfold rootF
    rw [hσall (attQwords + 1) (by decide)]
  have hσ' : σ.toNat = currentSlot B₁ := by
    show σ.toNat = (qwordAt B₁ 788679).toNat
    rw [hmv.current]
  have hdecl₁ : ∀ a, a < blockCount B₁ → (qwordAt B₁ (786824 + 117 * a)).toNat ≤ 16 :=
    fun a ha => by
      have h := (hI₁.declared a ha).1
      have e : metaAt a + metaDeclAt = 786824 + 117 * a := by
        show 786774 + 117 * a + 50 = _
        omega
      rw [e] at h
      exact h
  -- The value of the call, with the times as natural numbers.
  have e1 : ({ absNodeValue sp.n B₁ with locks := lockItems B₁ } : AbsNodeValue sp.n) =
      absNodeValue sp.n B₁ := rfl
  have hstep := acOnTickStep_eq sp hD (absNodeValue sp.n B) ⟨v.toNat, hvn⟩ (decide (pm ≠ 0#64))
    τ.toNat σ.toNat
  rw [← hv1] at hstep
  -- The end of the call, from what the subroutines left.
  have end_ : ∀ (g : Reg64s) (f : StatusFlags) (m : Mem 64) (B₄ T₄ S₄ : List UInt8)
      (L₄ : List AC.Lock) (x d : BitVec 64),
      Setup p q w (Eq (C₁.At c) ⋆ (Eq (U1.At u) ⋆ R)) g m B₄ T₄ S₄ 112 →
      Keeps (savedRegs ++ .rsp :: .rsi :: lockRegs) s.regs g →
      g.get64 .rax = x → g.get64 .rdx = d → InvNode sp.n B₄ → S₄.length = 8 * 112 →
      T₄.length = 9464 → (∀ j, j < 788679 → qwordAt B₄ j = qwordAt B₁ j) →
      LockTable T₄ L₄ → L₄.length ≤ 18 →
      ((x = 0#64 ∧ voteCapacity <
          (acOnTickStep sp (absNodeValue sp.n B) ⟨v.toNat, hvn⟩ (decide (pm ≠ 0#64)) τ.toNat
            σ.toNat).1.pool.length) ∨
        ∃ e, acOnTickStep sp (absNodeValue sp.n B) ⟨v.toNat, hvn⟩ (decide (pm ≠ 0#64)) τ.toNat
              σ.toNat = (({ absNodeValue sp.n B₄ with locks := L₄ } : AbsNodeValue sp.n), e) ∧
          ((x = 1#64 ∧ e = none) ∨
            (x = 2#64 ∧ e = some ⟨⟨v.toNat, hvn⟩, σ.toNat, d.toNat⟩))) →
      Runs ⟨stateOf s1 g f m, (exe).addrOf (b + 75)⟩ := by
    intro g f m B₄ T₄ S₄ L₄ x d h4 hk4 hax hdx4 hI₄ hS₄ hT₄ hq₄ hLT₄ hL₄ hcase
    have hB₄ := h4.stateLength
    have hW : ∀ x, ¬ AcWritten x → qwordAt B₄ x = qwordAt B x :=
      unwritten_of_before (hB₄.trans hB.symm) hB fun x hx _ =>
        (hq₄ x hx).trans (hmv.before x hx)
    refine callEnd_exec (K := 110) hE hOut hLeave hBack hLSt hAR hCP h4 (by rw [hS₄]) hC₁
      hq hc hu hB hsv hW hLT₄ hL₄ hU1 (hra1.trans hUra) hk4 hax hdx4
      fun g' f' m' B' T' S' hg' hsp' hm' hT' hS' hres => Eventually.done _ ?_
    have hB' : B'.length = 6310912 := by
      rcases hres with ⟨-, -, e, -⟩ | ⟨-, -, hst, -⟩
      · rw [e]; exact hB
      · exact hst.length.trans hB₄
    exact fin_ s1 g' f' m' B' T' S' C₁ U1 hdf hg' hsp' hB' (hS'.trans hS₄) (hT'.trans hT₄) hC₁
      hU1.length hm' (.inr ⟨hpass, hvn, B₄, L₄, x, d, hI₄, ⟨hB₄, hW⟩, hcase, hres⟩)
  -- The same from the `None` label: there is no vote.
  have none_ : ∀ (g : Reg64s) (f : StatusFlags) (m : Mem 64) (B₄ T₄ S₄ : List UInt8)
      (L₄ : List AC.Lock),
      Setup p q w (Eq (C₁.At c) ⋆ (Eq (U1.At u) ⋆ R)) g m B₄ T₄ S₄ 112 →
      Keeps (savedRegs ++ .rsp :: .rsi :: lockRegs) s.regs g → InvNode sp.n B₄ →
      S₄.length = 8 * 112 → T₄.length = 9464 →
      (∀ j, j < 788679 → qwordAt B₄ j = qwordAt B₁ j) → LockTable T₄ L₄ → L₄.length ≤ 18 →
      acOnTickStep sp (absNodeValue sp.n B) ⟨v.toNat, hvn⟩ (decide (pm ≠ 0#64)) τ.toNat
        σ.toNat = (({ absNodeValue sp.n B₄ with locks := L₄ } : AbsNodeValue sp.n), none) →
      Runs ⟨stateOf s1 g f m, (exe).addrOf (b + 73)⟩ := by
    intro g f m B₄ T₄ S₄ L₄ h4 hk4 hI₄ hS₄ hT₄ hq₄ hLT₄ hL₄ hval
    refine label_step (hQ.code 73 _ rfl) (const_step (hQ.code 74 _ rfl) (c := 1#64) rfl ?_)
    exact end_ _ f m B₄ T₄ S₄ L₄ 1#64 _
      (h4.keeps (l := [.rax]) (by keeps_set) (by decide)) (hk4.set (by decide) _)
      (get64_set64_self _ _ _) rfl hI₄ hS₄ hT₄ hq₄ hLT₄ hL₄
      (.inr ⟨none, hval, .inl ⟨rfl, rfl⟩⟩)
  -- Has the node joined?
  show Runs ⟨_, (exe).addrOf (b + 50)⟩
  refine mov_step (hQ.code 50 _ rfl) (reads_reg hbx2) ?_
  refine regs_named fun g3 e3 => ?_
  have hk3 : Keeps [.rdx] g2 g3 := by rw [e3]; keeps_set
  have hdx3 : g3.get64 .rdx = σ := by rw [e3]; reg_read
  clear e3
  have hσn : BitVec.ofNat 64 σ.toNat = σ := by simp
  refine call_joined (hQ.code 51 _ rfl) hBJ (k := 111) (h2.keeps hk3 (by decide))
    (σ := σ.toNat) (hdx3.trans hσn.symm) σ.isLt hΔl (by omega) (by rw [hS₁l])
    fun g4 f4 m4 S4 x4 hk4 h4 hS4 hax4 hx4 => ?_
  have hS4l : S4.length = 8 * 112 := by rw [hS4.1, hS₁l]
  have hk04 : Keeps (savedRegs ++ .rsp :: .rsi :: lockRegs) s.regs g4 :=
    hk02.trans ((hk3.mono (by decide)).trans (hk4.mono (by decide)))
  have hk24 : Keeps lockRegs g2 g4 := (hk3.mono (by decide)).trans (hk4.mono (by decide))
  have hdx4 : g4.get64 .rdx = σ := (hk4 .rdx (by decide)).trans hdx3
  have hjv : (joinedValue sp (absNodeValue sp.n B₁) σ.toNat = false) ↔
      ¬ JoinedAt Δ B₁ σ.toNat := by
    rw [← joined_value sp hD (B := B₁) (n := sp.n) σ.toNat]
    exact Bool.eq_false_iff
  refine test_step (hQ.code 52 _ rfl) hax4 fun f5 hz5 =>
    jz_step _ (hQ.code 53 _ rfl) hNone hz5 (fun h0 => ?_) fun hne => ?_
  · -- The node has not joined.
    refine none_ g4 f5 m4 B₁ T₁ S4 (lockItems B₁) h4 hk04 hI₁ hS4l hT₁ (fun _ _ => rfl) hLT₁
      (by omega) (hstep.trans (ite_eq_left (hjv.2 (hx4.1 h0))))
  have hjoin : ¬ (joinedValue sp (absNodeValue sp.n B₁) σ.toNat = false) :=
    fun h => hjv.1 h (Classical.not_not.1 fun hno => hne (hx4.2 hno))
  rw [ite_eq_right hjoin] at hstep
  -- The time to vote, `4Δ·s + Δ`.
  refine const_step (hQ.code 54 _ rfl) (c := BitVec.ofNat 64 Δ) Int64.toBitVec_ofNat'
    (mulx_step (hQ.code 55 _ rfl) (x := σ) (y := BitVec.ofNat 64 Δ)
      (w := BitVec.ofNat 64 (Δ * σ.toNat))
      ((get64_set64_ne _ _ (by decide)).trans hdx4) (get64_set64_self _ _ _)
      (by rw [toNat_small hΔl, toNat_small (by omega)]) fun hi => ?_)
  refine regs_named fun g5 e5 => ?_
  have hk5 : Keeps [.rcx, .rax, .r8] g4 g5 := by rw [e5]; keeps_set
  have hax5 : g5.get64 .rax = BitVec.ofNat 64 (Δ * σ.toNat) := by rw [e5]; reg_read
  have hcx5 : g5.get64 .rcx = BitVec.ofNat 64 Δ := by rw [e5]; reg_read
  clear e5
  refine add_step (hQ.code 56 _ rfl) (v := BitVec.ofNat 64 (2 * (Δ * σ.toNat)))
    (by rw [hax5]; exact ofNat_double _) fun _ =>
    add_step (hQ.code 57 _ rfl) (v := BitVec.ofNat 64 (2 * (2 * (Δ * σ.toNat))))
      (by rw [get64_set64_self]; exact ofNat_double _) fun _ =>
    add_step (hQ.code 58 _ rfl) (v := BitVec.ofNat 64 (2 * (2 * (Δ * σ.toNat)) + Δ))
      (by reg_read; rw [hcx5]; exact (BitVec.ofNat_add _ _).symm) fun f6 => ?_
  refine regs_named fun g6 e6 => ?_
  have hk6 : Keeps [.rax] g5 g6 := by rw [e6]; keeps_set
  have hax6 : g6.get64 .rax = BitVec.ofNat 64 (4 * (Δ * σ.toNat) + Δ) := by
    rw [e6]; reg_read; congr 1; omega
  clear e6
  have hcx6 : g6.get64 .rcx = BitVec.ofNat 64 Δ := (hk6 .rcx (by decide)).trans hcx5
  have hk26 : Keeps lockRegs g2 g6 :=
    hk24.trans ((hk5.mono (by decide)).trans (hk6.mono (by decide)))
  have hk06 : Keeps (savedRegs ++ .rsp :: .rsi :: lockRegs) s.regs g6 :=
    hk02.trans (hk26.mono (by decide))
  have h6 : Setup p q w (Eq (C₁.At c) ⋆ (Eq (U1.At u) ⋆ R)) g6 m4 B₁ T₁ S4 112 :=
    (h4.keeps hk5 (by decide)).keeps hk6 (by decide)
  have hbp6 : g6.get64 .rbp = τ := (hk26 .rbp (by decide)).trans hbp2
  have hdx6 : g6.get64 .rdx = σ :=
    (hk6 .rdx (by decide)).trans ((hk5 .rdx (by decide)).trans hdx4)
  have h126 : g6.get64 .r12 = v := (hk26 .r12 (by decide)).trans h122
  have h136 : g6.get64 .r13 = pm := (hk26 .r13 (by decide)).trans h132
  have hτ : ∀ x, x < 2 ^ 64 → (τ = BitVec.ofNat 64 x ↔ τ.toNat = x) := fun x hx =>
    ⟨fun e => by rw [e, toNat_small hx],
      fun e => BitVec.eq_of_toNat_eq (by rw [toNat_small hx]; exact e)⟩
  refine cmp_step (hQ.code 59 _ rfl) hbp6 hax6 fun f7 hz7 _ =>
    jnz_step _ (hQ.code 60 _ rfl) hUpdate hz7 (fun hne7 => ?_) fun heq7 => ?_
  rotate_left
  · -- The voting transition.
    have hvote : τ.toNat = 4 * (Δ * σ.toNat) + Δ := (hτ _ (by omega)).1 heq7
    rw [ite_eq_left hvote] at hstep
    refine mov_step (hQ.code 61 _ rfl) (reads_reg hbp6) (mov_step (hQ.code 62 _ rfl)
      (reads_reg (v := v) ((get64_set64_ne _ _ (by decide)).trans h126))
      (mov_step (hQ.code 63 _ rfl) (reads_reg (v := pm) ((get64_set64_ne _ _ (by decide)).trans
        ((get64_set64_ne _ _ (by decide)).trans h136))) ?_))
    refine regs_named fun g7 e7 => ?_
    have hk7 : Keeps [.rcx, .r8, .r9] g6 g7 := by rw [e7]; keeps_set
    have hdx7 : g7.get64 .rdx = σ := by rw [e7]; reg_read; exact hdx6
    have hcx7 : g7.get64 .rcx = τ := by rw [e7]; reg_read
    have h87 : g7.get64 .r8 = v := by rw [e7]; reg_read
    have h97 : g7.get64 .r9 = pm := by rw [e7]; reg_read
    clear e7
    refine call_tryVote Δ sp.n sp.committeeSize sp.k sp.c sp.optimistic hΔl hn64 hcm hcc
      (hQ.code 64 _ rfl) hBTV hBJ hBPV hBI hVAdd hBVD hPC hVSeal hBUL hVA hVO hVT hAn hDe hLSet
      hBDm hBH hVSu hAd hBOp hUV hBFL hLA hUp (k := 0) (h6.keeps hk7 (by decide)) hTb₁
      hI₁.sigma.parentsFirst hc₁ (hI₁.pools 0 (by decide)).1 (hI₁.pools 1 (by decide)).1 hdecl₁
      hLT₁ (by omega) hdx7 hcx7 h87 h97 hbnd hκb (by rw [hS4l])
      fun g8 f8 m8 B₄ T₄ S8 hk8 h8' hS8 hleft₄ => ?_
    have hS8l : S8.length = 8 * 112 := by rw [hS8.1, hS4l]
    obtain ⟨hI₄, hB₄l, hq₄, L₄, hLT₄, hL₄l, hcase⟩ :=
      tryVote_value sp hD hn hI₁ hB₁ hF₁ hσ' hbnd hvn hleft₄
    rw [e1, ← hstep] at hcase
    have hk08 : Keeps (savedRegs ++ .rsp :: .rsi :: lockRegs) s.regs g8 :=
      hk06.trans ((hk7.mono (by decide)).trans (hk8.mono (by decide)))
    show Runs ⟨_, (exe).addrOf (b + 65)⟩
    refine jump_step _ (hQ.code 65 _ rfl) hEnd ?_
    exact end_ g8 f8 m8 B₄ T₄ S8 L₄ (g8.get64 .rax) (g8.get64 .rdx) h8' hk08 rfl rfl hI₄ hS8l
      (hleft₄.1.trans hT₁) (fun j hj => hq₄ j (by omega)) hLT₄ (by omega) hcase
  -- The time of the update, `4Δ·s + 2Δ`.
  have hnovote : ¬ τ.toNat = 4 * (Δ * σ.toNat) + Δ := fun e => hne7 ((hτ _ (by omega)).2 e)
  rw [ite_eq_right hnovote] at hstep
  refine label_step (hQ.code 66 _ rfl) (add_step (hQ.code 67 _ rfl)
    (v := BitVec.ofNat 64 (4 * (Δ * σ.toNat) + 2 * Δ))
    (by rw [hax6, hcx6, ← BitVec.ofNat_add]; congr 1; omega) fun f8 => ?_)
  refine regs_named fun g8 e8 => ?_
  have hk8 : Keeps [.rax] g6 g8 := by rw [e8]; keeps_set
  have hax8 : g8.get64 .rax = BitVec.ofNat 64 (4 * (Δ * σ.toNat) + 2 * Δ) := by
    rw [e8]; reg_read
  clear e8
  have h8s : Setup p q w (Eq (C₁.At c) ⋆ (Eq (U1.At u) ⋆ R)) g8 m4 B₁ T₁ S4 112 :=
    h6.keeps hk8 (by decide)
  have hk08 : Keeps (savedRegs ++ .rsp :: .rsi :: lockRegs) s.regs g8 :=
    hk06.trans (hk8.mono (by decide))
  have hbp8 : g8.get64 .rbp = τ := (hk8 .rbp (by decide)).trans hbp6
  have hdx8 : g8.get64 .rdx = σ := (hk8 .rdx (by decide)).trans hdx6
  have idle : ∀ f, ¬ (τ.toNat = 4 * (Δ * σ.toNat) + 2 * Δ ∧ 0 < σ.toNat) →
      Runs ⟨stateOf s1 g8 f m4, (exe).addrOf (b + 73)⟩ := by
    intro f hno
    refine none_ g8 f m4 B₁ T₁ S4 (lockItems B₁) h8s hk08 hI₁ hS4l hT₁ (fun _ _ => rfl) hLT₁
      (by omega) (hstep.trans (ite_eq_right hno))
  refine cmp_step (hQ.code 68 _ rfl) hbp8 hax8 fun f9 hz9 _ =>
    jnz_step _ (hQ.code 69 _ rfl) hNone hz9
      (fun hne9 => idle f9 fun h => hne9 ((hτ _ hbnd).2 h.1)) fun heq9 => ?_
  have hupd : τ.toNat = 4 * (Δ * σ.toNat) + 2 * Δ := (hτ _ hbnd).1 heq9
  refine test_step (hQ.code 70 _ rfl) hdx8 fun fa hza =>
    jz_step _ (hQ.code 71 _ rfl) hNone hza
      (fun h0 => idle fa fun h => by rw [h0] at h; exact absurd h.2 (by decide))
      fun hσ0 => ?_
  have hσpos : 0 < σ.toNat := Nat.pos_of_ne_zero fun e => hσ0 (BitVec.eq_of_toNat_eq e)
  rw [ite_eq_left ⟨hupd, hσpos⟩] at hstep
  -- The confirmation update.
  refine call_confirmation Δ sp.n sp.committeeSize sp.k sp.c sp.genesisRoot hΔl hn64 hcm hcc
    (hQ.code 72 _ rfl) hCf hBPV hBI hVAdd hVSeal hVT hVSu hDe hUV hVA hLSet hUp hBUL hVO hBFL
    hLA (k := 96) h8s hTb₁ hI₁.sigma.parentsFirst hc₁ (hI₁.pools 0 (by decide)).1 hLT₁ hLl₁
    hdx8 hσ0 hbnd hκb (by rw [hS4l]) fun g9 f9 m9 B₄ T₄ S9 hk9 h9 hS9 hleft => ?_
  obtain ⟨hI₄, hB₄l, hq₄, L₄, hLT₄, hL₄l, hval⟩ :=
    confirmation_value sp hD hn hgr hI₁ hB₁ hσ' hσ0 hbnd hleft
  show Runs ⟨_, (exe).addrOf (b + 73)⟩
  exact none_ g9 f9 m9 B₄ T₄ S9 L₄ h9
    (hk08.trans (hk9.mono (by decide))) hI₄ (by rw [hS9.1, hS4l]) (hleft.1.trans hT₁)
    (fun j hj => hq₄ j (by omega) (by omega) (by omega)) hLT₄ (by omega)
    (hstep.trans (congrArg (fun x => (x, none)) hval.symm))

end

end GoldilocksAsm
