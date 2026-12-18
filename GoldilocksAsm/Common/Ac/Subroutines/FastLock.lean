module

public import GoldilocksAsm.Common.Ac.Subroutines.LockWrite

/-! # A new fast lock

The execution of `.LfastLock` (`Common/Ac/Program.lean`) in kraken's semantics, in any program that
has it, `.LlockAdd` and `.LviableAncestor`: the lock table gets a fast lock on the viable ancestor
of a block, whose expiry is read from the locks of the table (`tableExpiry`). `tableExpiry_eq` says
that, for locks none of which expires before the slot, it is the expiry the abstract specification
gives a new fast lock. Nothing in this file defines how an instruction executes. -/

public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks
open Kraken (WellFormedLayout)
open Std.ExtHashMap

/-! ## The expiry -/

/-- The latest expiry after one more lock: a fast lock of a slot before `u` that expires later than
`e` gives its own expiry. -/
@[expose] def laterExpiry (u e : Nat) (l : AC.Lock) : Nat :=
  if l.fast = true ∧ l.slot < u ∧ e < l.expiry then l.expiry else e

/-- The latest expiry of the fast locks of a slot before `u`, and at least `u`. -/
@[expose] def latestExpiry (L : List AC.Lock) (u : Nat) : Nat := L.foldl (laterExpiry u) u

/-- The expiry `.LfastLock` gives a new fast lock of the slot `u`, for the parameters `κ` and `c` of
the AC and the locks of the lock table: `c` slots after the latest expiry, and at most `u + κ`. -/
@[expose] def tableExpiry (κ c : Nat) (L : List AC.Lock) (u : Nat) : Nat :=
  min (u + κ) (latestExpiry L u + c)

private theorem foldl_laterExpiry (u : Nat) : ∀ (L : List AC.Lock) (e : Nat),
    L.foldl (laterExpiry u) e =
      max e (((L.filter fun l => l.fast && decide (l.slot < u)).map fun l => l.expiry).foldr max 0)
  | [], e => by
    rw [List.foldl_nil, List.filter_nil, List.map_nil, List.foldr_nil, Nat.max_zero]
  | l :: L, e => by
    rw [List.foldl_cons, foldl_laterExpiry u L]
    by_cases hp : l.fast = true ∧ l.slot < u
    · have hf : (l.fast && decide (l.slot < u)) = true := by
        rw [Bool.and_eq_true, decide_eq_true_eq]; exact hp
      rw [List.filter_cons_of_pos (p := fun l : AC.Lock => l.fast && decide (l.slot < u)) hf,
        List.map_cons, List.foldr_cons]
      unfold laterExpiry
      by_cases he : e < l.expiry
      · rw [ite_eq_left ⟨hp.1, hp.2, he⟩]; omega
      · rw [ite_eq_right fun h => he h.2.2]; omega
    · have hf : ¬ (l.fast && decide (l.slot < u)) = true := by
        rw [Bool.and_eq_true, decide_eq_true_eq]; exact hp
      rw [List.filter_cons_of_neg (p := fun l : AC.Lock => l.fast && decide (l.slot < u)) hf]
      unfold laterExpiry
      rw [ite_eq_right fun h => hp ⟨h.1, h.2.1⟩]

/-- For locks none of which expires before `u`, the expiry is that of the abstract values
(`fastExpiryValue`, with the live locks in place of these). -/
theorem tableExpiry_eq {κ c u : Nat} {L : List AC.Lock} (h : ∀ l ∈ L, u ≤ l.expiry) :
    tableExpiry κ c L u =
      min (u + κ)
        (if ((L.filter fun l => l.fast && decide (l.slot < u)).map fun l => l.expiry) = [] then
          u + c
        else ((L.filter fun l => l.fast && decide (l.slot < u)).map fun l => l.expiry).foldr max 0
          + c) := by
  unfold tableExpiry latestExpiry
  rw [foldl_laterExpiry]
  generalize hes : ((L.filter fun l => l.fast && decide (l.slot < u)).map fun l => l.expiry) = es
  have hge : ∀ x ∈ es, u ≤ x := by
    intro x hx
    rw [← hes] at hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    exact h l (List.mem_filter.1 hl).1
  cases es with
  | nil => rw [ite_eq_left rfl, List.foldr_nil, Nat.max_zero]
  | cons x es =>
    have hx := hge x List.mem_cons_self
    rw [ite_eq_right (List.cons_ne_nil _ _), List.foldr_cons]
    omega

/-- The new fast lock of the slot `u` has not expired at the slot `u`. -/
theorem le_tableExpiry (κ c : Nat) (L : List AC.Lock) (u : Nat) : u ≤ tableExpiry κ c L u := by
  unfold tableExpiry latestExpiry
  rw [foldl_laterExpiry]
  omega

/-! ## The execution -/

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {b ba bv : Nat}
  {s : MachineData} {f : StatusFlags} {p q w : BitVec 64} {R : Mem 64 → Prop} {g : Reg64s}
  {m : Mem 64} {B T S : List UInt8} {k : Nat} {ra : Int64}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post
local notation "ownRegs" => ([Reg64.rax, Reg64.rcx, Reg64.r8, Reg64.r9, Reg64.r10] : List Reg64)

set_option maxHeartbeats 1000000 in
/-- **`.LfastLock`**: the lock table gets one more lock, a fast lock of the slot in `rcx` on the
viable ancestor of the block at the index in `rdx`, with the expiry `tableExpiry` reads from the
locks of the table. `d` is the index of that viable ancestor, as `.LviableAncestor` gives it. The
subroutine ends in `.LlockAdd`, which returns to the caller. -/
theorem fastLock_exec (κ c : Nat) (hQ : HasAt P (fastLock κ c) b) (hA : HasAt P lockAdd ba)
    (hV : HasAt P viableAncestor bv) (h : Setup p q w R g m B T S (k + 2)) (hT : IsTable B T)
    (hc : blockCount B ≤ 16) {L : List AC.Lock} (hL : LockTable T L) (hLl : L.length < 18)
    {a : Nat} (ha : a ≤ 16) (hr : g.get64 .rdx = BitVec.ofNat 64 a) {σ : BitVec 64}
    (hσ : g.get64 .rcx = σ) (hκ : σ.toNat + κ < 2 ^ 64) (hcc : c < 2 ^ 64)
    (hk : 8 * (k + 3) ≤ S.length) (hra : qwordAt S (k + 2) = ra.toBitVec)
    (done : ∀ g' f' m' T' S' d, Keeps (.rsp :: lockRegs) g g' →
      Setup p q w R g' m' B T' S' (k + 3) → SameAbove (k + 2) S S' →
      IsNewestTo (fun y => a < blockCount B ∧ AncOf B y a ∧ CandidateAt B y) (blockCount B) d →
      LockTable T' (L ++ [{ block := blockRoot B d, slot := σ.toNat, fast := true
                            expiry := tableExpiry κ c L σ.toNat }]) →
      T'.length = T.length → (∀ j, j < 1110 → qwordAt T' j = qwordAt T j) →
      Runs ⟨stateOf s g' f' m', ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have hTl := hL.length
  have hσl := σ.isLt
  -- The new lock, with its expiry in `r9`.
  have add : ∀ g' f' (x : BitVec 64), Keeps ownRegs g g' → g'.get64 .r10 = σ →
      g'.get64 .r9 = x → x.toNat = tableExpiry κ c L σ.toNat →
      Runs ⟨stateOf s g' f' m, (exe).addrOf (b + 29)⟩ := by
    intro g' f' x hg h10 h9 hx
    refine label_step (hQ.code 29 _ rfl) (move_step (hQ.code 30 _ rfl) h10
      (const_step (hQ.code 31 _ rfl) (c := 1#64) rfl
        (jump_step _ (hQ.code 32 _ rfl) (hA.label _ 0 rfl) ?_)))
    have hg2 : Keeps ownRegs g ((g'.set64 .rcx σ).set64 .r8 1#64) :=
      (hg.set (by decide) _).set (by decide) _
    refine lockAdd_exec hA hV (h.keeps hg2 (by decide)) hT hc hL hLl ha
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
        ((hg .rdx (by decide)).trans hr))) (σ := σ) (x := x) (fb := true)
      ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (get64_set64_self _ _ _)
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h9)) hk hra
      fun g3 f3 m3 T3 S3 d hg3 h3 hS3 hd hLT hl hbef => ?_
    rw [hx] at hLT
    exact done _ _ _ _ _ d ((hg2.mono (by decide)).trans (hg3.mono (by decide))) h3 hS3 hd hLT hl
      hbef
  -- The expiry of the new lock, from the latest expiry in `r8`.
  have bound : ∀ g' f' (x : BitVec 64), Keeps ownRegs g g' → g'.get64 .r10 = σ →
      g'.get64 .r8 = x → x.toNat = latestExpiry L σ.toNat →
      Runs ⟨stateOf s g' f' m, (exe).addrOf (b + 21)⟩ := by
    intro g' f' x hg h10 h8 hx
    have hN : (Int64.ofNat κ).toBitVec = BitVec.ofNat 64 κ := Int64.toBitVec_ofNat'
    have hsum : σ + BitVec.ofNat 64 κ = BitVec.ofNat 64 (σ.toNat + κ) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    refine label_step (hQ.code 21 _ rfl) (lea_step (hQ.code 22 _ rfl)
      (v := BitVec.ofNat 64 (σ.toNat + κ)) (by rw [h10, hN]; exact hsum) ?_)
    refine const_step (hQ.code 23 _ rfl) (c := BitVec.ofNat 64 c) Int64.toBitVec_ofNat' ?_
    refine add_flags_step (hQ.code 24 _ rfl)
      (reads_reg (v := BitVec.ofNat 64 c) (get64_set64_self _ _ _)) (x := x)
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h8)) rfl
      fun f1 hcf => ?_
    rw [toNat_small hcc] at hcf
    refine regs_named fun g1 e1 => ?_
    have hg1 : Keeps ownRegs g g1 := by
      rw [e1]
      exact ((hg.set (by decide) _).set (by decide) _).set (by decide) _
    have h101 : g1.get64 .r10 = σ := by rw [e1]; reg_read; exact h10
    have h91 : g1.get64 .r9 = BitVec.ofNat 64 (σ.toNat + κ) := by rw [e1]; reg_read
    have h81 : g1.get64 .r8 = x + BitVec.ofNat 64 c := by rw [e1]; reg_read
    clear e1
    refine jb_step _ (hQ.code 25 _ rfl) (hQ.label _ 29 rfl) hcf (fun hov => ?_) fun hno => ?_
    · -- The sum does not fit in a quadword: it is above `u + κ`.
      refine add _ _ _ hg1 h101 h91 ?_
      rw [toNat_small hκ]
      unfold tableExpiry
      omega
    have hs : (x + BitVec.ofNat 64 c).toNat = x.toNat + c := by
      rw [BitVec.toNat_add, toNat_small hcc]
      omega
    refine compare_step (hQ.code 26 _ rfl) (reads_reg h81) (reads_reg h91) fun f2 _ hcf2 =>
      jae_step _ (hQ.code 27 _ rfl) (hQ.label _ 29 rfl) hcf2 (fun hge => ?_) fun hlt => ?_
    · rw [hs, toNat_small hκ] at hge
      refine add _ _ _ hg1 h101 h91 ?_
      rw [toNat_small hκ]
      unfold tableExpiry
      omega
    · rw [hs, toNat_small hκ] at hlt
      refine move_step (hQ.code 28 _ rfl) h81 ?_
      refine add _ _ _ (hg1.set (by decide) _) ((get64_set64_ne _ _ (by decide)).trans h101)
        (get64_set64_self _ _ _) ?_
      rw [hs]
      unfold tableExpiry
      omega
  -- The locks, one by one: `x` is the latest expiry so far.
  have loop : ∀ e i g' f' (x : BitVec 64), i + e = L.length → Keeps ownRegs g g' →
      g'.get64 .r10 = σ → g'.get64 .r9 = BitVec.ofNat 64 (4 * L.length) →
      g'.get64 .rcx = BitVec.ofNat 64 (4 * i) → g'.get64 .r8 = x →
      (L.drop i).foldl (laterExpiry σ.toNat) x.toNat = latestExpiry L σ.toNat →
      Runs ⟨stateOf s g' f' m, (exe).addrOf (b + 7)⟩ := by
    intro e
    induction e with
    | zero =>
      intro i g' f' x hi hg h10 h9 hcx h8 hx
      refine label_step (hQ.code 7 _ rfl) (compare_step (hQ.code 8 _ rfl) (reads_reg hcx)
        (reads_reg h9) fun f1 _ hcf => jae_step _ (hQ.code 9 _ rfl) (hQ.label _ 21 rfl) hcf
        (fun _ => ?_) fun hlt => ?_)
      · refine bound _ _ x hg h10 h8 ?_
        have hx' := hx
        rw [List.drop_of_length_le (by omega), List.foldl_nil] at hx'
        exact hx'
      · rw [toNat_small (by omega), toNat_small (by omega)] at hlt
        omega
    | succ e ih =>
      intro i g' f' x hi hg h10 h9 hcx h8 hx
      have hiL : i < L.length := by omega
      have h' := h.keeps hg (by decide)
      refine label_step (hQ.code 7 _ rfl) (compare_step (hQ.code 8 _ rfl) (reads_reg hcx)
        (reads_reg h9) fun f1 _ hcf => jae_step _ (hQ.code 9 _ rfl) (hQ.label _ 21 rfl) hcf
        (fun hge => ?_) fun _ => ?_)
      · rw [toNat_small (by omega), toNat_small (by omega)] at hge
        omega
      -- The next lock.
      have next : ∀ g2 f2 (y : BitVec 64), Keeps [.rax, .r8] g' g2 → g2.get64 .r8 = y →
          y.toNat = laterExpiry σ.toNat x.toNat L[i] →
          Runs ⟨stateOf s g2 f2 m, (exe).addrOf (b + 18)⟩ := by
        intro g2 f2 y hg2 h82 hy
        refine label_step (hQ.code 18 _ rfl) (add_const_step (hQ.code 19 _ rfl)
          (w := BitVec.ofNat 64 (4 * (i + 1))) ?_ fun f3 =>
          jump_step _ (hQ.code 20 _ rfl) (hQ.label _ 7 rfl) ?_)
        · rw [(hg2 .rcx (by decide)).trans hcx]
          show BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 4 = _
          rw [← BitVec.ofNat_add]
          congr 1
        · refine ih (i + 1) _ _ y (by omega)
            ((hg.trans (hg2.mono (by decide))).set (by decide) _)
            ((get64_set64_ne _ _ (by decide)).trans ((hg2 .r10 (by decide)).trans h10))
            ((get64_set64_ne _ _ (by decide)).trans ((hg2 .r9 (by decide)).trans h9))
            (get64_set64_self _ _ _) ((get64_set64_ne _ _ (by decide)).trans h82) ?_
          have hx' := hx
          rw [List.drop_eq_getElem_cons hiL, List.foldl_cons, ← hy] at hx'
          exact hx'
      have hsl := hL.slot i hiL
      have hfa := hL.fast i hiL
      have hex := hL.expiry i hiL
      refine compare_step (hQ.code 10 _ rfl) (reads_index (1113 + 4 * i) h'.table (by omega)
        h'.tableLe (addr_index (b := 1113) (i := 4 * i) h'.rsi hcx rfl) hfa)
        (reads_const (v := 0#64) rfl) fun f2 hz _ => jz_step _ (hQ.code 11 _ rfl)
        (hQ.label _ 18 rfl) hz (fun h0 => ?_) fun h0 => ?_
      · -- Not a fast lock.
        refine next _ _ x (Keeps.refl _ _) h8 ?_
        unfold laterExpiry
        rw [ite_eq_right fun hh => ?_]
        rw [hh.1] at h0
        exact absurd h0 (by decide)
      have hfast : L[i].fast = true := by
        cases hf : L[i].fast with
        | true => rfl
        | false => rw [hf] at h0; exact absurd rfl h0
      generalize hsv : qwordAt T (1112 + 4 * i) = sv at hsl
      refine compare_step (hQ.code 12 _ rfl) (reads_index (1112 + 4 * i) h'.table (by omega)
        h'.tableLe (addr_index (b := 1112) (i := 4 * i) h'.rsi hcx rfl) hsv) (reads_reg h10)
        fun f3 _ hcf3 => jae_step _ (hQ.code 13 _ rfl) (hQ.label _ 18 rfl) hcf3 (fun hge => ?_)
        fun hlt => ?_
      · -- Not of a slot before `u`.
        refine next _ _ x (Keeps.refl _ _) h8 ?_
        unfold laterExpiry
        rw [ite_eq_right fun hh => hge (by rw [hsl]; exact hh.2.1)]
      rw [hsl] at hlt
      generalize hxv : qwordAt T (1114 + 4 * i) = xv at hex
      refine mov_step (hQ.code 14 _ rfl) (reads_index (1114 + 4 * i) h'.table (by omega)
        h'.tableLe (addr_index (b := 1114) (i := 4 * i) h'.rsi hcx rfl) hxv) ?_
      refine compare_step (hQ.code 15 _ rfl)
        (reads_reg (v := x) ((get64_set64_ne _ _ (by decide)).trans h8))
        (reads_reg (v := xv) (get64_set64_self _ _ _)) fun f4 _ hcf4 =>
        jae_step _ (hQ.code 16 _ rfl) (hQ.label _ 18 rfl) hcf4 (fun hge => ?_) fun hlt2 => ?_
      · -- Not a later expiry.
        refine next _ _ x ((Keeps.refl _ _).set (by decide) _)
          ((get64_set64_ne _ _ (by decide)).trans h8) ?_
        unfold laterExpiry
        rw [ite_eq_right fun hh => hge (by rw [hex]; exact hh.2.2)]
      · refine move_step (hQ.code 17 _ rfl) (get64_set64_self _ _ _) ?_
        refine next _ _ xv (((Keeps.refl _ _).set (by decide) _).set (by decide) _)
          (get64_set64_self _ _ _) ?_
        unfold laterExpiry
        rw [ite_eq_left ⟨hfast, hlt, by rw [← hex]; exact hlt2⟩, hex]
  refine label_step (hQ.code 0 _ rfl) (move_step (hQ.code 1 _ rfl) hσ (move_step (hQ.code 2 _ rfl)
    ((get64_set64_ne _ _ (by decide)).trans hσ) ?_))
  refine mov_step (hQ.code 3 _ rfl) (v := BitVec.ofNat 64 L.length)
    (reads_mem 1110 h.table (by omega) h.tableLe
      (addr_of ((get64_set64_ne _ _ (by decide)).trans
        ((get64_set64_ne _ _ (by decide)).trans h.rsi)) rfl)
      (by rw [← hL.count]; simp)) ?_
  refine add_step (hQ.code 4 _ rfl) (v := BitVec.ofNat 64 (2 * L.length)) (ofNat_double _)
    fun f1 => add_step (hQ.code 5 _ rfl) (v := BitVec.ofNat 64 (2 * (2 * L.length)))
    (ofNat_double _) fun f2 => clear_step (hQ.code 6 _ rfl) fun f3 => ?_
  refine regs_named fun g1 e1 => ?_
  have hg1 : Keeps ownRegs g g1 := by
    rw [e1]
    exact ((((((Keeps.refl _ g).set (by decide) _).set (by decide) _).set (by decide) _).set
      (by decide) _).set (by decide) _).set (by decide) _
  have h101 : g1.get64 .r10 = σ := by rw [e1]; reg_read
  have h91 : g1.get64 .r9 = BitVec.ofNat 64 (4 * L.length) := by
    rw [e1]; reg_read; congr 1; omega
  have hcx1 : g1.get64 .rcx = 0#64 := by rw [e1]; reg_read
  have h81 : g1.get64 .r8 = σ := by rw [e1]; reg_read
  clear e1
  refine loop L.length 0 _ _ σ (Nat.zero_add _) hg1 h101 h91 hcx1 h81 ?_
  rw [List.drop_zero]
  rfl

/-- A call of `.LfastLock`. -/
theorem call_fastLock (κ c : Nat) {i : Nat} (hd : P[i]? = some (callTo ".LfastLock"))
    (hQ : HasAt P (fastLock κ c) b) (hA : HasAt P lockAdd ba) (hV : HasAt P viableAncestor bv)
    (h : Setup p q w R g m B T S (k + 3)) (hT : IsTable B T) (hc : blockCount B ≤ 16)
    {L : List AC.Lock} (hL : LockTable T L) (hLl : L.length < 18) {a : Nat} (ha : a ≤ 16)
    (hr : g.get64 .rdx = BitVec.ofNat 64 a) {σ : BitVec 64} (hσ : g.get64 .rcx = σ)
    (hκ : σ.toNat + κ < 2 ^ 64) (hcc : c < 2 ^ 64) (hk : 8 * (k + 3) ≤ S.length)
    (done : ∀ g' f' m' T' S' d, Keeps lockRegs g g' → Setup p q w R g' m' B T' S' (k + 3) →
      SameAbove (k + 3) S S' →
      IsNewestTo (fun y => a < blockCount B ∧ AncOf B y a ∧ CandidateAt B y) (blockCount B) d →
      LockTable T' (L ++ [{ block := blockRoot B d, slot := σ.toNat, fast := true
                            expiry := tableExpiry κ c L σ.toNat }]) →
      T'.length = T.length → (∀ j, j < 1110 → qwordAt T' j = qwordAt T j) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  call_sub _ hd (hQ.label _ 0 rfl) h hk fun m' S' h' hS hra =>
    fastLock_exec κ c hQ hA hV h' hT hc hL hLl ha ((get64_set64_ne _ _ (by decide)).trans hr)
      ((get64_set64_ne _ _ (by decide)).trans hσ) hκ hcc (by rw [hS.1]; exact hk) hra
      fun g2 f2 m2 T2 S2 d hg2 h2 hS2 hd2 hLT hl hb =>
      done _ _ _ T2 S2 d ((((Keeps.refl (.rsp :: lockRegs) g).set (by decide) _).trans
        hg2).restore (h2.rsp.trans h.rsp.symm)) h2 (hS.trans (hS2.mono (Nat.le_succ _))) hd2 hLT
        hl hb

end

end GoldilocksAsm
