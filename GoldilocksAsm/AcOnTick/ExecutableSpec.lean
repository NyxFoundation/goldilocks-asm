module

public import GoldilocksAsm.AcOnTick.Executable
public import GoldilocksAsm.Common.Ac.VoteSpec
public import GoldilocksAsm.AcProposal.ExecutableSpec

/-! # `ac_on_tick` on abstract values agrees with the abstract specification

`acOnTickExecutable` (`AcOnTick/Executable.lean`) computes `ac_on_tick` on the abstract value of a
concrete state with all its parts. This file proves `acOnTickExecutable_spec`: for a concrete state
that satisfies the representation invariant, and every store and every AC state the concrete state
is in the abstraction relation with, the function rejects exactly in the cases it names, the value
it returns is in the abstraction relation of the AC state with the state `AC.acOnTick` returns for
the frame of the store, and the vote it returns is the message `AC.acOnTick` emits.

`AC.acOnTick` runs the voting transition at `4Δ·s + Δ`, which is what `tryVoteValue` computes
(`Common/Ac/VoteSpec.lean`), and the confirmation update of the slot `s − 1` at `4Δ·s + 2Δ`, which
is what `updateConfirmationValue` computes (`AbsAC.updateConfirmation`, here). The update reads
`saved` of the slots `s − k` … `s − 2`; the abstraction relation says what they are when `k` is at
most the upper bound on the lock window. Nothing here depends on the machine. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-- `saved` of a value at the place `i` is `saved` of the AC state at the slot
`m − lockWindowLimit + i`. -/
theorem AbsAC.saved_get {n : Nat} {v : AbsNodeValue n} {A : AC.ACState n} (hA : AbsAC v A)
    {i : Nat} (hi : i < lockWindowLimit) :
    v.saved[i]?.join = A.saved ((v.m : Int) - (lockWindowLimit : Int) + (i : Int)) := by
  have hsv : v.saved = (List.range lockWindowLimit).map fun (i : Nat) =>
      A.saved ((v.m : Int) - (lockWindowLimit : Int) + (i : Int)) := by
    rw [hA.saved]; rfl
  rw [hsv, List.getElem?_map, List.getElem?_range hi]
  rfl

/-- One of two values and one of two AC states, chosen by tests that agree, are in the
abstraction relation when both pairs are. -/
theorem AbsAC.of_ite {n : Nat} {v1 v2 : AbsNodeValue n} {A1 A2 : AC.ACState n} {c : Prop}
    [inst : Decidable c] {b : Bool} (hcb : c ↔ b = true) (h1 : AbsAC v1 A1) (h2 : AbsAC v2 A2) :
    AbsAC (if b = true then v1 else v2) (if c then A1 else A2) := by
  by_cases h : c
  · rw [ite_eq_left h, ite_eq_left (hcb.1 h)]
    exact h1
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hcb.2 h'))]
    exact h2

/-- Moving the record `latest_confirmed` keeps the locks. -/
theorem updateLatestConfirmed_locks {FGP : Type} (sp : AC.ACParams) (A : AC.ACState sp.n)
    (Φ : AC.Frm sp.n FGP) (C : AC.Blk sp.n FGP) :
    (AC.updateLatestConfirmed sp A Φ C).locks = A.locks := by
  unfold AC.updateLatestConfirmed
  split <;> rfl

/-- The locks of one of two AC states with the same locks. -/
theorem ite_locks {n : Nat} (c : Prop) [inst : Decidable c] (A B : AC.ACState n) (L : Set AC.Lock)
    (h1 : A.locks = L) (h2 : B.locks = L) : (if c then A else B).locks = L := by
  split <;> assumption

/-- The elements of the list of an option under a function. -/
theorem mem_toList_map {α β : Type} (f : α → β) (o : Option α) (b : β) :
    b ∈ (o.map f).toList ↔ ∃ a, o = some a ∧ b = f a := by
  cases o with
  | none => exact ⟨fun h => (nomatch h), fun ⟨_, h, _⟩ => (nomatch h)⟩
  | some a =>
    exact ⟨fun h => ⟨a, rfl, List.mem_singleton.1 h⟩,
      fun ⟨a', h, hb⟩ => by cases h; exact List.mem_singleton.2 hb⟩

section Tick

variable {sp : AC.ACParams} {v : AbsNodeValue sp.n}
  {st : Store sp.toParams (AC.Payload sp.n)} {A : AC.ACState sp.n}

/-! ## The confirmation update -/

/-- The pool of the slot `u` of an AC state is the pool of the slot before of a value whose current
slot is `u + 1`. -/
theorem pool_before (hA : AbsAC v A) {u : Nat} (hm : v.m = u + 1) :
    A.pool u = v.poolBefore.map Prod.fst := by
  unfold AC.ACState.pool
  rw [← hA.poolBefore (by omega), show v.m - 1 = u by omega]

/-- The time a vote of the pool of the slot `u` was accepted is what `voteStampValue` reads in the
pool of the slot before of a value whose current slot is `u + 1`. -/
theorem voteStamp_pool (hA : AbsAC v A) {u : Nat} (hm : v.m = u + 1)
    (hsl : ∀ x ∈ v.poolBefore, x.1.slot = u) :
    ∀ x ∈ v.poolBefore.map Prod.fst, A.voteStamp x = voteStampValue v.poolBefore x := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  unfold AC.ACState.voteStamp voteStampValue
  rw [hsl y hy, ← hA.poolBefore (by omega), show v.m - 1 = u by omega]

/-- `F` is an ancestor of each block of the tree of the frame. -/
theorem frame_F_anc (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree)
    {X : NodeBlock sp.toParams (AC.Payload sp.n)} (hX : X ∈ (Store.toFrame st).tree) :
    (Store.toFrame st).Anc (Store.toFrame st).F X :=
  (frame_anc_iff hv hw (frame_F hv) hX).2
    (by rw [← hv.2.2.2.1.1]; exact ((mem_frame hv hw).1 hX).2)

/-- **The view of the confirmation update.** For a value whose current slot is `u + 1` and whose
pool of the slot before holds votes of the slot `u`, the view the update of the slot `u` counts with
is what `confirmationViewValue` computes. -/
theorem confirmationView_eq (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree)
    (hI : AbsMeta v st) (hA : AbsAC v A) {u : Nat} (hm : v.m = u + 1)
    (hsl : ∀ x ∈ v.poolBefore, x.1.slot = u) :
    (⟨{x | x ∈ A.pool u}, {x | x ∈ A.pool u ∧ AC.resolutionTime A (Store.toFrame st) x <
        AC.ETime.of (sp.ts (u : Int) + 2 * sp.Δ)}⟩ : AC.View sp.n) =
      AC.View.ofLists (confirmationViewValue sp v u) := by
  rw [pool_before hA hm]
  unfold AC.View.ofLists confirmationViewValue
  refine congrArg (AC.View.mk _) ?_
  ext x
  show (x ∈ v.poolBefore.map Prod.fst ∧ _) ↔ x ∈ List.filter _ _
  rw [List.mem_filter, decide_eq_true_eq]
  refine and_congr_right fun hx => ?_
  rw [resolution_eq hv hw hI hA (voteStamp_pool hA hm hsl x hx)]
  rfl

/-- **The confirmation score.** The confirmation score of a block of the tree of the frame at
the slot `u` is what `confirmationScoreValue` computes for its root. -/
theorem confirmationScore_eq (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree)
    (hI : AbsMeta v st) (hA : AbsAC v A) {u : Nat} (hm : v.m = u + 1)
    (hsl : ∀ x ∈ v.poolBefore, x.1.slot = u) {X : NodeBlock sp.toParams (AC.Payload sp.n)}
    (hX : X ∈ (Store.toFrame st).tree) :
    AC.confirmationScore sp A (Store.toFrame st) u X = confirmationScoreValue sp v u X.root := by
  show (AC.supporters (Store.toFrame st)
    (⟨{x | x ∈ A.pool u}, {x | x ∈ A.pool u ∧ AC.resolutionTime A (Store.toFrame st) x <
      AC.ETime.of (sp.ts (u : Int) + 2 * sp.Δ)}⟩ : AC.View sp.n) (u : Int) X).ncard = _
  unfold confirmationScoreValue
  rw [confirmationView_eq hv hw hI hA hm hsl, ← ncard_list]
  congr 1
  ext i
  exact supporters_iff hv hw _ _ hX i

/-- **The result of the confirmation update.** The block `AC.getConfirmation` finds at the slot
`u`, if there is one, is in the tree of the frame, and its root is what `confirmationValue`
finds. -/
theorem getConfirmation_root (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree)
    (hI : AbsMeta v st) (hA : AbsAC v A) {u : Nat} (hm : v.m = u + 1)
    (hsl : ∀ x ∈ v.poolBefore, x.1.slot = u) :
    (∀ X, AC.getConfirmation sp A (Store.toFrame st) u = some X → X ∈ (Store.toFrame st).tree) ∧
      (AC.getConfirmation sp A (Store.toFrame st) u).map (fun X => X.root) =
        confirmationValue sp v u := by
  have hvot : (AC.voters {x | x ∈ A.pool u}).ncard =
      ((confirmationViewValue sp v u).1.map fun x => x.val).dedup.length := by
    rw [pool_before hA hm]
    exact voters_ncard (confirmationViewValue sp v u)
  exact deepest_root hv hw
    (R := (v.sigma.tree.map Prod.fst).filter fun r =>
      inFrame v.sigma r &&
        decide (((confirmationViewValue sp v u).1.map fun x => x.val).dedup.length <
          2 * confirmationScoreValue sp v u r))
    (S := {B | B ∈ (Store.toFrame st).tree ∧ (Store.toFrame st).Anc (Store.toFrame st).F B ∧
      (AC.voters {x | x ∈ A.pool u}).ncard <
        2 * AC.confirmationScore sp A (Store.toFrame st) u B})
    (fun r hr => by
      have h := (List.mem_filter.1 hr).2
      rw [Bool.and_eq_true] at h
      exact h.1)
    (fun Y => by
      show (_ ∧ _ ∧ _) ↔ _
      constructor
      · rintro ⟨hY, -, h⟩
        refine ⟨hY, List.mem_filter.2 ⟨List.mem_map.2 (frame_root_mem hv hY), ?_⟩⟩
        rw [Bool.and_eq_true, decide_eq_true_eq, ← confirmationScore_eq hv hw hI hA hm hsl hY,
          ← hvot]
        exact ⟨((mem_frame hv hw).1 hY).2, h⟩
      · rintro ⟨hY, hYR⟩
        have h := (List.mem_filter.1 hYR).2
        rw [Bool.and_eq_true, decide_eq_true_eq, ← confirmationScore_eq hv hw hI hA hm hsl hY,
          ← hvot] at h
        exact ⟨hY, frame_F_anc hv hw hY, h.2⟩)

/-- **The slow test.** For a value whose current slot is `u + 1`, `k` at most `lockWindowLimit`, and
`saved` that agrees with that of the AC state before the slot `u`: the saved results of the slots `u
− k + 1` … `u − 1` extend a block of the tree of the frame exactly when `slowValue` says so of its
root. -/
theorem slow_iff (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree) (hA : AbsAC v A)
    {u : Nat} (hm : v.m = u + 1) (hk : sp.k ≤ lockWindowLimit) {sv : Int → Option Nat}
    (hsv : ∀ j : Int, j < (u : Int) → sv j = A.saved j)
    {X : NodeBlock sp.toParams (AC.Payload sp.n)} (hX : X ∈ (Store.toFrame st).tree) :
    (∀ j : Int, (u : Int) - (sp.k : Int) < j → j < (u : Int) →
      ∃ S ∈ (Store.toFrame st).tree, sv j = some S.root ∧ (Store.toFrame st).Anc X S) ↔
      slowValue sp v X.root = true := by
  have h8 : lockWindowLimit = 8 := rfl
  unfold slowValue
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    rw [List.mem_range] at hi
    rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    by_cases c : i + sp.k < lockWindowLimit ∨ lockWindowLimit ≤ i + 1
    · exact .inl c
    · refine .inr ?_
      obtain ⟨S, hS, hsS, hanc⟩ :=
        h ((v.m : Int) - (lockWindowLimit : Int) + (i : Int)) (by omega) (by omega)
      rw [hsv _ (by omega), ← hA.saved_get hi] at hsS
      rw [hsS]
      show (inFrame v.sigma S.root && anc v.sigma.tree X.root S.root) = true
      rw [Bool.and_eq_true]
      exact ⟨((mem_frame hv hw).1 hS).2, (frame_anc_iff hv hw hX hS).1 hanc⟩
  · intro h j h1 h2
    have hi : (j - ((v.m : Int) - (lockWindowLimit : Int))).toNat < lockWindowLimit := by omega
    have hj : (v.m : Int) - (lockWindowLimit : Int) +
        ((j - ((v.m : Int) - (lockWindowLimit : Int))).toNat : Int) = j := by omega
    have h' := h _ (List.mem_range.2 hi)
    rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h'
    rcases h' with (h' | h') | h'
    · omega
    · omega
    · rw [hA.saved_get hi, hj] at h'
      rw [hsv j h2]
      cases hs : A.saved j with
      | none =>
        rw [hs] at h'
        exact absurd h' Bool.false_ne_true
      | some x =>
        rw [hs] at h'
        have h'' : (inFrame v.sigma x && anc v.sigma.tree X.root x) = true := h'
        rw [Bool.and_eq_true] at h''
        obtain ⟨S, hS, hr⟩ := frame_of_root hv hw h''.1
        exact ⟨S, hS, by rw [hr], (frame_anc_iff hv hw hX hS).2 (by rw [hr]; exact h''.2)⟩

/-- **The expiry of a new fast lock of an earlier slot.** At a time of the slot `s`, the expiry
of a new fast lock of the slot `u` is what `fastExpiryAtValue` computes. -/
theorem fastExpiryAt_eq (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree)
    {locks : List AC.Lock} {t : Time} {s : Nat} (hs : sp.slot t = s) (u : Nat) :
    AC.fastExpiry sp {l | l ∈ locks} (Store.toFrame st) t u =
      fastExpiryAtValue sp v.sigma locks s u := by
  have hE : {e | ∃ l ∈ AC.liveLocks sp {l | l ∈ locks} (Store.toFrame st) t,
      l.fast = true ∧ l.slot < u ∧ e = l.expiry} =
      {e | e ∈ ((liveLocksValue v.sigma locks s).filter fun l =>
        l.fast && decide (l.slot < u)).map fun l => l.expiry} := by
    ext e
    simp only [Set.mem_ofPred_eq, List.mem_map, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨l, hl, hf, hsl, rfl⟩
      exact ⟨l, ⟨(liveLocks_iff hv hw hs l).1 hl, hf, hsl⟩, rfl⟩
    · rintro ⟨l, ⟨hl, hf, hsl⟩, rfl⟩
      exact ⟨l, (liveLocks_iff hv hw hs l).2 hl, hf, hsl, rfl⟩
  unfold AC.fastExpiry fastExpiryAtValue
  dsimp only
  rw [hE]
  by_cases c : ((liveLocksValue v.sigma locks s).filter fun l =>
      l.fast && decide (l.slot < u)).map (fun l => l.expiry) = []
  · rw [ite_eq_left c, ite_eq_right (by rw [c]; exact fun ⟨e, he⟩ => nomatch he)]
  · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ c
    rw [ite_eq_right c, ite_eq_left ⟨e, he⟩, sSup_list _ c]

/-- **The confirmation update keeps the abstraction relation of the AC state.** At a time of the
slot `u + 1`, for a value whose current slot is `u + 1` and whose pool of the slot before holds
votes of the slot `u`, and `k` at most `lockWindowLimit`: the value `updateConfirmationValue` gives
is in the relation with the state `AC.updateConfirmation` gives for the slot `u`. -/
theorem AbsAC.updateConfirmation (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree)
    (hI : AbsMeta v st) (hA : AbsAC v A) {t : Time} {u : Nat} (hs : sp.slot t = u + 1)
    (hm : v.m = u + 1) (hsl : ∀ x ∈ v.poolBefore, x.1.slot = u) (hk : sp.k ≤ lockWindowLimit) :
    AbsAC (updateConfirmationValue sp v u)
      (AC.updateConfirmation sp A (Store.toFrame st) t u) := by
  have h8 : lockWindowLimit = 8 := rfl
  obtain ⟨hmem, hroot⟩ := getConfirmation_root hv hw hI hA hm hsl
  -- The saved result.
  have hA1 : ∀ c : Option Nat, AbsAC
      { v with
        saved := (List.range lockWindowLimit).map fun i =>
          if i + 1 = lockWindowLimit then c else v.saved[i]?.join }
      { A with saved := Function.update A.saved (u : Int) c } := by
    intro c
    refine
      { pool := hA.pool
        poolBefore := hA.poolBefore
        entriesAfter := hA.entriesAfter
        saved := ?_
        savedAfter := fun j h => ?_
        locks := hA.locks
        latestConfirmed := hA.latestConfirmed
        votedSlot := hA.votedSlot
        restartTime := hA.restartTime
        stamps := hA.stamps }
    · show ((List.range lockWindowLimit).map fun i =>
          if i + 1 = lockWindowLimit then c else v.saved[i]?.join) =
        (List.range lockWindowLimit).map fun (i : Nat) =>
          Function.update A.saved (u : Int) c ((v.m : Int) - (lockWindowLimit : Int) + (i : Int))
      refine List.map_congr_left fun i hi => ?_
      rw [List.mem_range] at hi
      by_cases e : i + 1 = lockWindowLimit
      · rw [ite_eq_left e,
          show (v.m : Int) - (lockWindowLimit : Int) + (i : Int) = (u : Int) by omega,
          Function.update_self]
      · rw [ite_eq_right e, Function.update_of_ne (by omega), hA.saved_get hi]
    · have h' : (v.m : Int) ≤ j := h
      show Function.update A.saved (u : Int) c j = none
      rw [Function.update_of_ne (by omega)]
      exact hA.savedAfter j h'
  unfold AC.updateConfirmation updateConfirmationValue
  rw [← hroot]
  cases hsel : AC.getConfirmation sp A (Store.toFrame st) u with
  | none => exact hA1 none
  | some C =>
    have hC := hmem C hsel
    have hL : A.locks = {l | l ∈ v.locks} := hA.locks
    have hconf : ∀ {Y : NodeBlock sp.toParams (AC.Payload sp.n)}, Y ∈ (Store.toFrame st).tree →
        (AC.conflictsWithLock sp A.locks (Store.toFrame st) t Y ↔
          conflictsValue v.sigma v.locks (u + 1) Y.root = true) := fun hY => by
      rw [hL]
      exact conflicts_iff hv hw hs hY
    -- The state and the value before the locks are written.
    let A1 : AC.ACState sp.n := { A with saved := Function.update A.saved (u : Int) (some C.root) }
    let v1 : AbsNodeValue sp.n :=
      { v with
        saved := (List.range lockWindowLimit).map fun i =>
          if i + 1 = lockWindowLimit then some C.root else v.saved[i]?.join }
    let A2 : AC.ACState sp.n :=
      @_root_.ite _ (AC.conflictsWithLock sp A.locks (Store.toFrame st) t C)
        (Classical.propDecidable _) A1 (AC.updateLatestConfirmed sp A1 (Store.toFrame st) C)
    have hA2 : AbsAC
        (if conflictsValue v.sigma v.locks (u + 1) C.root = true then v1
          else updateLatestValue v1 C.root) A2 :=
      AbsAC.of_ite (inst := Classical.propDecidable _) (hconf hC) (hA1 _)
        (AbsAC.updateLatest (v := v1) hv hw (hA1 _) hC)
    have hA2locks : A2.locks = {l | l ∈ v.locks} :=
      ite_locks (inst := Classical.propDecidable _) _ _ _ _ hL
        ((updateLatestConfirmed_locks _ _ _ _).trans hL)
    -- The path of the update.
    let path : List Nat := (v.sigma.tree.map Prod.fst).filter fun r =>
      inFrame v.sigma r && decide (r ≠ sp.genesisRoot) && anc v.sigma.tree r C.root &&
        !conflictsValue v.sigma v.locks (u + 1) r
    let PathS : Set (NodeBlock sp.toParams (AC.Payload sp.n)) :=
      {Y | Y ∈ AC.confirmationPath sp (Store.toFrame st) C ∧
        ¬ AC.conflictsWithLock sp A.locks (Store.toFrame st) t Y}
    have hpathR : ∀ r ∈ path, inFrame v.sigma r = true := by
      intro r hr
      have h := (List.mem_filter.1 hr).2
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
      exact h.1.1.1
    have hpath : ∀ Y, Y ∈ PathS ↔ Y ∈ (Store.toFrame st).tree ∧ Y.root ∈ path := by
      intro Y
      show ((Y ∈ (Store.toFrame st).tree ∧ Y.root ≠ sp.genesisRoot ∧
        (Store.toFrame st).Anc Y C) ∧ ¬ AC.conflictsWithLock sp A.locks (Store.toFrame st) t Y) ↔
        Y ∈ (Store.toFrame st).tree ∧ Y.root ∈ List.filter _ _
      rw [List.mem_filter, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, Bool.not_eq_true']
      constructor
      · rintro ⟨⟨hY, hne, hanc⟩, hnc⟩
        exact ⟨hY, List.mem_map.2 (frame_root_mem hv hY),
          ⟨⟨((mem_frame hv hw).1 hY).2, hne⟩, (frame_anc_iff hv hw hY hC).1 hanc⟩,
          Bool.eq_false_iff.2 fun h => hnc ((hconf hY).2 h)⟩
      · rintro ⟨hY, -, ⟨⟨-, hne⟩, hanc⟩, hnc⟩
        exact ⟨⟨hY, hne, (frame_anc_iff hv hw hY hC).2 hanc⟩,
          fun h => absurd ((hconf hY).1 h) (Bool.eq_false_iff.1 hnc)⟩
    -- The deepest block of the path that passes the fast test, and the slow test.
    let DS := AC.deepest (Store.toFrame st)
      {Y | Y ∈ PathS ∧ AC.FastTest sp A (Store.toFrame st) u Y}
    let XS := AC.deepest (Store.toFrame st)
      {Y | Y ∈ PathS ∧ ∀ j : Int, (u : Int) - (sp.k : Int) < j → j < (u : Int) →
        ∃ S ∈ (Store.toFrame st).tree, A1.saved j = some S.root ∧ (Store.toFrame st).Anc Y S}
    let dv := deepestValue v.sigma (path.filter fun r =>
      decide (sp.committeeSize ≤ 2 * confirmationScoreValue sp v u r))
    let xv := deepestValue v.sigma (path.filter (slowValue sp v))
    have hD := deepest_root hv hw
      (R := path.filter fun r =>
        decide (sp.committeeSize ≤ 2 * confirmationScoreValue sp v u r))
      (S := {Y | Y ∈ PathS ∧ AC.FastTest sp A (Store.toFrame st) u Y})
      (fun r hr => hpathR r (List.mem_filter.1 hr).1)
      (fun Y => by
        show (Y ∈ PathS ∧
          sp.committeeSize ≤ 2 * AC.confirmationScore sp A (Store.toFrame st) u Y) ↔ _
        rw [List.mem_filter, decide_eq_true_eq, hpath Y]
        constructor
        · rintro ⟨⟨hY, hp⟩, h⟩
          exact ⟨hY, hp, by rw [← confirmationScore_eq hv hw hI hA hm hsl hY]; exact h⟩
        · rintro ⟨hY, hp, h⟩
          exact ⟨⟨hY, hp⟩, by rw [confirmationScore_eq hv hw hI hA hm hsl hY]; exact h⟩)
    have hX := deepest_root hv hw
      (R := path.filter (slowValue sp v))
      (S := {Y | Y ∈ PathS ∧ ∀ j : Int, (u : Int) - (sp.k : Int) < j → j < (u : Int) →
        ∃ S ∈ (Store.toFrame st).tree, A1.saved j = some S.root ∧ (Store.toFrame st).Anc Y S})
      (fun r hr => hpathR r (List.mem_filter.1 hr).1)
      (fun Y => by
        show (Y ∈ PathS ∧ ∀ j : Int, (u : Int) - (sp.k : Int) < j → j < (u : Int) →
          ∃ S ∈ (Store.toFrame st).tree, A1.saved j = some S.root ∧
            (Store.toFrame st).Anc Y S) ↔ _
        rw [List.mem_filter, hpath Y]
        have hsv : ∀ j : Int, j < (u : Int) → A1.saved j = A.saved j := fun j hj =>
          Function.update_of_ne (by omega) _ _
        constructor
        · rintro ⟨⟨hY, hp⟩, h⟩
          exact ⟨hY, hp, (slow_iff hv hw hA hm hk hsv hY).1 h⟩
        · rintro ⟨hY, hp, h⟩
          exact ⟨⟨hY, hp⟩, (slow_iff hv hw hA hm hk hsv hY).2 h⟩)
    have hDv : DS.map (fun X => X.root) = dv := hD.2
    have hXv : XS.map (fun X => X.root) = xv := hX.2
    have hfe : AC.fastExpiry sp A2.locks (Store.toFrame st) t u =
        fastExpiryAtValue sp v.sigma v.locks (u + 1) u := by
      rw [hA2locks]
      exact fastExpiryAt_eq hv hw hs u
    -- The new locks.
    let new : List AC.Lock :=
      (dv.map fun b => ⟨b, u, true, fastExpiryAtValue sp v.sigma v.locks (u + 1) u⟩).toList ++
        (xv.map fun b => ⟨b, u, false, u + sp.k⟩).toList
    let N : Set (Nat × Bool × Nat) :=
      {p | (∃ B, DS = some B ∧
          p = (B.root, true, AC.fastExpiry sp A2.locks (Store.toFrame st) t u)) ∨
        (∃ B, XS = some B ∧ p = (B.root, false, u + sp.k))}
    have hN : ∀ l : AC.Lock, (∃ p ∈ N, l = ⟨p.1, u, p.2.1, p.2.2⟩) ↔ l ∈ new := by
      intro l
      constructor
      · rintro ⟨p, (⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩), rfl⟩
        · have hd : dv = some B.root := by rw [← hDv, hB]; rfl
          exact List.mem_append.2 (.inl ((mem_toList_map _ _ _).2
            ⟨B.root, hd, congrArg (fun e => (⟨B.root, u, true, e⟩ : AC.Lock)) hfe⟩))
        · have hx : xv = some B.root := by rw [← hXv, hB]; rfl
          exact List.mem_append.2 (.inr ((mem_toList_map _ _ _).2 ⟨B.root, hx, rfl⟩))
      · intro h
        rcases List.mem_append.1 h with h | h
        · obtain ⟨a, ha, rfl⟩ := (mem_toList_map _ _ _).1 h
          rw [← hDv] at ha
          rcases Option.eq_none_or_eq_some DS with hB | ⟨B, hB⟩
          · rw [hB] at ha
            exact nomatch ha
          · rw [hB] at ha
            have ha' : some B.root = some a := ha
            cases ha'
            exact ⟨_, .inl ⟨B, hB, rfl⟩,
              congrArg (fun e => (⟨B.root, u, true, e⟩ : AC.Lock)) hfe.symm⟩
        · obtain ⟨a, ha, rfl⟩ := (mem_toList_map _ _ _).1 h
          rw [← hXv] at ha
          rcases Option.eq_none_or_eq_some XS with hB | ⟨B, hB⟩
          · rw [hB] at ha
            exact nomatch ha
          · rw [hB] at ha
            have ha' : some B.root = some a := ha
            cases ha'
            exact ⟨_, .inr ⟨B, hB, rfl⟩, rfl⟩
    have hset : (A2.locks ∪ {l | ∃ p ∈ N, l = ⟨p.1, u, p.2.1, p.2.2⟩} : Set AC.Lock) =
        {l | l ∈ v.locks ++ new} := by
      ext l
      constructor
      · rintro (h | h)
        · rw [hA2locks] at h
          exact List.mem_append.2 (.inl h)
        · exact List.mem_append.2 (.inr ((hN l).1 h))
      · intro h
        rcases List.mem_append.1 h with h | h
        · exact .inl (by rw [hA2locks]; exact h)
        · exact .inr ((hN l).2 h)
    refine AbsAC.congr hA2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
      hA2.latestConfirmed
    ext l
    show l ∈ AC.liveLocks sp (A2.locks ∪ {l | ∃ p ∈ N, l = ⟨p.1, u, p.2.1, p.2.2⟩})
      (Store.toFrame st) t ↔ l ∈ liveLocksValue v.sigma (v.locks ++ new) (u + 1)
    rw [hset]
    exact liveLocks_iff hv hw hs l

/-- `updateConfirmationValue` writes `saved`, the locks and the record `latest_confirmed`
alone. -/
theorem updateConfirmation_same (sp : AC.ACParams) (v : AbsNodeValue sp.n) (u : Nat) :
    SameFields (updateConfirmationValue sp v u) v := by
  unfold updateConfirmationValue
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rename_i c _
    have h2 : ∀ v1 : AbsNodeValue sp.n, SameFields
        (if conflictsValue v.sigma v.locks (u + 1) c = true then v1 else updateLatestValue v1 c)
        v1 := by
      intro v1
      split
      · exact .refl _
      · exact updateLatest_same _ _
    have h := h2 { v with
      saved := (List.range lockWindowLimit).map fun i =>
        if i + 1 = lockWindowLimit then confirmationValue sp v u else v.saved[i]?.join }
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

end Tick

/-- A time is not both `Δ` and `2Δ` after the start of a slot. -/
private theorem not_both (X D T : Int) (hD : 0 < D) (h1 : T = X + D) (h2 : T = X + 2 * D) :
    False := by
  omega

/-- `ac_on_tick` on abstract values agrees with `AC.acOnTick`, for a value that need not be the
abstract value of a concrete state: a value `v` whose part of `Σ` and whose metadata are in the
abstraction relation with a store `st`, whose tree has each `parent` at an older block, whose
declared head votes are each of the slot before that of their block, whose pool of the slot before
holds votes of that slot once the current slot is moved, and that is in the abstraction relation of
the AC state with `A`. The node handler of a tick calls the other functions on the value
`ac_on_tick` returns; so the current slot and the pool of the slot before of that value are stated
too. -/
theorem acOnTickExecutable_absValue (sp : AC.ACParams) (v : AbsNodeValue sp.n)
    (st : Store sp.toParams (AC.Payload sp.n)) (A : AC.ACState sp.n) (self : Fin sp.n)
    (mv : Bool) (t s : Nat)
    (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree) (hD : DeclSlots v)
    (hsl : ∀ x ∈ (advanceSlot v s).poolBefore, x.1.slot = s - 1)
    (hN : AbsMeta v st) (hA : AbsAC v A) (hk : sp.k ≤ lockWindowLimit)
    (hmv : A.mayVote s = mv) :
    (acOnTickExecutable sp v self mv t s = none ↔
      ¬ (4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1)) ∨
        s < v.m ∨ timeLimit ≤ t ∨
        (timeLimit : Int) ≤ 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2) ∨
        lockCapacity < (AC.acOnTick sp self A (Store.toFrame st) (t : Int)).1.locks.ncard ∨
        voteCapacity <
          ((AC.acOnTick sp self A (Store.toFrame st) (t : Int)).1.entries s).length) ∧
      ∀ v' r, acOnTickExecutable sp v self mv t s = some (v', r) →
        v'.sigma = v.sigma ∧
        v'.record = v.record ∧
        v'.metadata = v.metadata ∧
        v'.m = s ∧ v'.poolBefore = (advanceSlot v s).poolBefore ∧
        DeclSlots v' ∧
        AbsAC v' (AC.acOnTick sp self A (Store.toFrame st) (t : Int)).1 ∧
        (AC.acOnTick sp self A (Store.toFrame st) (t : Int)).2.map (fun e => e.msg) =
          r.toList := by
  -- What the call does when the times are those of a call that is not rejected.
  have main : 4 * sp.Δ * (s : Int) ≤ (t : Int) → (t : Int) < 4 * sp.Δ * ((s : Int) + 1) →
      v.m ≤ s →
      (acOnTickStep sp v self mv t s).1.sigma = v.sigma ∧
      (acOnTickStep sp v self mv t s).1.record = v.record ∧
      (acOnTickStep sp v self mv t s).1.metadata = v.metadata ∧
      (acOnTickStep sp v self mv t s).1.m = s ∧
      AbsAC (acOnTickStep sp v self mv t s).1
        (AC.acOnTick sp self A (Store.toFrame st) (t : Int)).1 ∧
      (AC.acOnTick sp self A (Store.toFrame st) (t : Int)).2.map (fun e => e.msg) =
        (acOnTickStep sp v self mv t s).2.toList ∧
      (acOnTickStep sp v self mv t s).1.poolBefore = (advanceSlot v s).poolBefore := by
    intro h1 h2 h3
    have hs : sp.slot (t : Int) = s := slot_of_range sp h1 h2
    have hΔ : (0 : Int) < sp.Δ := sp.toParams.hΔ
    have hA1 : AbsAC (advanceSlot v s) A := hA.advanceSlot h3
    unfold acOnTickStep AC.acOnTick
    dsimp only
    rw [hs]
    by_cases hj : joinedValue sp (advanceSlot v s) s = false
    · have hj' : ¬ AC.joined sp A (t : Int) := by
        rw [joined_iff hA1 hs, hj]
        exact Bool.false_ne_true
      rw [ite_eq_left hj, ite_eq_left hj']
      exact ⟨rfl, rfl, rfl, rfl, hA1, rfl, rfl⟩
    · have hj' : ¬ ¬ AC.joined sp A (t : Int) := by
        rw [joined_iff hA1 hs]
        exact fun h => hj (Bool.eq_false_iff.2 h)
      rw [ite_eq_right hj, ite_eq_right hj']
      by_cases c1 : (t : Int) = 4 * sp.Δ * (s : Int) + sp.Δ
      · -- The voting transition.
        have c1' : (t : Int) = sp.ts (s : Int) + sp.Δ := c1
        have c2 : ¬ ((t : Int) = 4 * sp.Δ * (s : Int) + 2 * sp.Δ ∧ 0 < s) := fun h =>
          not_both _ _ _ hΔ c1 h.1
        have c2' : ¬ ((t : Int) = sp.ts (s : Int) + 2 * sp.Δ ∧ 0 < s) := c2
        rw [ite_eq_left c1, ite_eq_left c1', ite_eq_right c2, ite_eq_right c2']
        have hvote := tryVote_abs (mv := mv) (v := advanceSlot v s) hv hw hN hD hA1 self hs rfl
          hsl hmv
        have hsame := tryVote_same sp (advanceSlot v s) self mv t s
        exact ⟨hsame.1, hsame.2.2.1, hsame.2.1, hsame.2.2.2.1, hvote.1, hvote.2, hsame.2.2.2.2⟩
      · have c1' : ¬ (t : Int) = sp.ts (s : Int) + sp.Δ := c1
        rw [ite_eq_right c1, ite_eq_right c1']
        by_cases c2 : (t : Int) = 4 * sp.Δ * (s : Int) + 2 * sp.Δ ∧ 0 < s
        · -- The confirmation update.
          have c2' : (t : Int) = sp.ts (s : Int) + 2 * sp.Δ ∧ 0 < s := c2
          rw [ite_eq_left c2, ite_eq_left c2']
          have hu : s - 1 + 1 = s := by omega
          have hupd := AbsAC.updateConfirmation (v := advanceSlot v s) (t := (t : Int))
            (u := s - 1) hv hw hN hA1 (by rw [hs, hu]) hu.symm hsl hk
          have hsame := updateConfirmation_same sp (advanceSlot v s) (s - 1)
          exact ⟨hsame.1, hsame.2.2.1, hsame.2.1, hsame.2.2.2.1, hupd, rfl, hsame.2.2.2.2⟩
        · have c2' : ¬ ((t : Int) = sp.ts (s : Int) + 2 * sp.Δ ∧ 0 < s) := c2
          rw [ite_eq_right c2, ite_eq_right c2']
          exact ⟨rfl, rfl, rfl, rfl, hA1, rfl, rfl⟩
  unfold acOnTickExecutable
  constructor
  · by_cases hc : 4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1) ∧
        v.m ≤ s ∧ t < timeLimit ∧ 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2) < (timeLimit : Int)
    · rw [ite_eq_left hc]
      obtain ⟨h1, h2, h3, h4, h5⟩ := hc
      obtain ⟨-, -, -, hm, hAw, -, -⟩ := main h1 h2 h3
      have hlocks : (AC.acOnTick sp self A (Store.toFrame st) (t : Int)).1.locks.ncard =
          (acOnTickStep sp v self mv t s).1.locks.dedup.length := by
        rw [hAw.locks]
        exact ncard_list _
      have hpool : ((AC.acOnTick sp self A (Store.toFrame st) (t : Int)).1.entries s).length =
          (acOnTickStep sp v self mv t s).1.pool.length := by
        have h := hAw.pool
        rw [hm] at h
        rw [h]
      rw [hlocks, hpool]
      dsimp only
      by_cases hcap : (acOnTickStep sp v self mv t s).1.locks.dedup.length ≤ lockCapacity ∧
          (acOnTickStep sp v self mv t s).1.pool.length ≤ voteCapacity
      · rw [ite_eq_left hcap]
        refine ⟨fun h => (Option.some_ne_none _ h).elim, fun h => ?_⟩
        rcases h with h | h | h | h | h | h
        · exact absurd ⟨h1, h2⟩ h
        · omega
        · omega
        · exact absurd h5 (Int.not_lt.2 h)
        · omega
        · omega
      · rw [ite_eq_right hcap]
        refine ⟨fun _ => ?_, fun _ => rfl⟩
        by_cases hl : (acOnTickStep sp v self mv t s).1.locks.dedup.length ≤ lockCapacity
        · exact .inr (.inr (.inr (.inr (.inr (by
            have := fun h => hcap ⟨hl, h⟩
            omega)))))
        · exact .inr (.inr (.inr (.inr (.inl (by omega)))))
    · rw [ite_eq_right hc]
      refine ⟨fun _ => ?_, fun _ => rfl⟩
      by_cases h1 : 4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1)
      · by_cases h3 : v.m ≤ s
        · by_cases h4 : t < timeLimit
          · exact .inr (.inr (.inr (.inl (Int.not_lt.1 fun h5 => hc ⟨h1.1, h1.2, h3, h4, h5⟩))))
          · exact .inr (.inr (.inl (by omega)))
        · exact .inr (.inl (by omega))
      · exact .inl h1
  · intro v' r hr
    split at hr
    case isFalse => exact nomatch hr
    case isTrue hc =>
      obtain ⟨g1, g2, g3, gm, hAw, hmsg, gpb⟩ := main hc.1 hc.2.1 hc.2.2.1
      dsimp only at hr
      split at hr
      case isFalse => exact nomatch hr
      case isTrue =>
        cases hr
        refine ⟨g1, g2, g3, gm, gpb, ?_, ?_, hmsg⟩
        · exact fun f hf => hD f (by rw [← g3]; exact hf)
        · refine hAw.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
            hAw.latestConfirmed
          rw [hAw.locks]
          ext l
          exact List.mem_dedup.symm

/-- **`ac_on_tick` on abstract values agrees with `AC.acOnTick`.** For parameters `sp` of the
abstract specification whose `k` is at most the upper bound on the lock window, a concrete state `B`
that satisfies the representation invariant with all its parts, every store `st` and every AC state
`A` that `B` is in the abstraction relation with, every validator `self`, every time `t` and slot
`s`, and the vote permission `mv` of `A` for the slot `s`: `acOnTickExecutable` rejects exactly when
`t` is not a time of the slot `s`, `s` is before `m`, `t` or `4Δ·(s + k + 2)` reaches the upper
bound on times, or the state `AC.acOnTick` returns for the frame of `st` has more locks than the
capacity of the locks or more votes of the slot `s` than the capacity of a pool; and when it returns
a value and a vote, the part of `Σ`, the record and the metadata of the blocks stay, the declared
head votes are still each of the slot before that of their block, the value is in the abstraction
relation of the AC state with the state `AC.acOnTick` returns, and the vote is the message
`AC.acOnTick` emits, none when it emits none.

The only hypotheses are the representation invariant, the abstraction relation, that `k` is at most
the upper bound on the lock window, and that `mv` is the vote permission of the slot. -/
theorem acOnTickExecutable_spec (sp : AC.ACParams) (B : ConcreteState)
    (st : Store sp.toParams (AC.Payload sp.n)) (A : AC.ACState sp.n) (self : Fin sp.n)
    (mv : Bool) (t s : Nat)
    (hI : InvNode sp.n B.bytes) (hS : Abs B.bytes st) (hN : AbsMeta (absNodeValue sp.n B.bytes) st)
    (hA : AbsAC (absNodeValue sp.n B.bytes) A) (hk : sp.k ≤ lockWindowLimit)
    (hmv : A.mayVote s = mv) :
    (acOnTickExecutable sp (absNodeValue sp.n B.bytes) self mv t s = none ↔
      ¬ (4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1)) ∨
        s < (absNodeValue sp.n B.bytes).m ∨ timeLimit ≤ t ∨
        (timeLimit : Int) ≤ 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2) ∨
        lockCapacity < (AC.acOnTick sp self A (Store.toFrame st) (t : Int)).1.locks.ncard ∨
        voteCapacity <
          ((AC.acOnTick sp self A (Store.toFrame st) (t : Int)).1.entries s).length) ∧
      ∀ v' r, acOnTickExecutable sp (absNodeValue sp.n B.bytes) self mv t s = some (v', r) →
        v'.sigma = (absNodeValue sp.n B.bytes).sigma ∧
        v'.record = (absNodeValue sp.n B.bytes).record ∧
        v'.metadata = (absNodeValue sp.n B.bytes).metadata ∧
        DeclSlots v' ∧
        AbsAC v' (AC.acOnTick sp self A (Store.toFrame st) (t : Int)).1 ∧
        (AC.acOnTick sp self A (Store.toFrame st) (t : Int)).2.map (fun e => e.msg) =
          r.toList := by
  have hw : ParentsFirst (absNodeValue sp.n B.bytes).sigma.tree := by
    show ParentsFirst (absValue sp.n B.bytes).tree
    rw [tree_absValue]; exact hI.1.parentsFirst
  have hv : AbsD (absNodeValue sp.n B.bytes).sigma st := Abs_iff.1 hS
  have hD : DeclSlots (absNodeValue sp.n B.bytes) := hI.2
  have hpb : ∀ x ∈ (absNodeValue sp.n B.bytes).poolBefore,
      x.1.slot = (absNodeValue sp.n B.bytes).m - 1 := fun x hx => poolVotes_slot hx
  have hpl : ∀ x ∈ (absNodeValue sp.n B.bytes).pool, x.1.slot = (absNodeValue sp.n B.bytes).m :=
    fun x hx => poolVotes_slot hx
  have h := acOnTickExecutable_absValue sp _ st A self mv t s hv hw hD (advanceSlot_slots s hpb hpl)
    hN hA hk hmv
  exact ⟨h.1, fun v' r hr => by
    obtain ⟨g1, g2, g3, -, -, g4, g5, g6⟩ := h.2 v' r hr
    exact ⟨g1, g2, g3, g4, g5, g6⟩⟩

end GoldilocksAsm
