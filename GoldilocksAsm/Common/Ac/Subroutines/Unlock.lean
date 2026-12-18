module

public import GoldilocksAsm.Common.Ac.Subroutines.Locks
public import GoldilocksAsm.Common.Ac.Subroutines.Views
import GoldilocksAsm.Common.Ac.BasicSpec
import GoldilocksAsm.Common.Ac.Subroutines.BlockTable

/-! # The subroutine that unlocks

The execution of `.Lunlock` (`Common/Ac/Program.lean`) in kraken's semantics, in any program that
has it: it runs from its first directive to the return address on the stack, writes no memory but
the lock table and the stack, and leaves in the lock table the locks `unlockedLocks` names, by the
indices of the blocks and the counts of the view table (`Common/Ac/Subroutines/ViewTable.lean`).
The block a lock moves to is the deepest one of `deepestValue` (`Common/Ac/Basic.lean`) for a count
of opponents that agrees with that of the indices; that the counts of a view table are the
opponents of the abstract values is in `Common/Ac/Subroutines/ViewSpec.lean`. Nothing in this file
defines how an instruction executes. -/

public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks
open Kraken (WellFormedLayout)
open Std.ExtHashMap

/-! ## What the subroutine computes -/

/-- The newest of the first `k` indices with the property `φ`, or 16 when there is none. -/
@[expose] def newestTo (φ : Nat → Prop) [DecidablePred φ] : Nat → Nat
  | 0 => 16
  | k + 1 => if φ k then k else newestTo φ k

theorem newestTo_hit {φ : Nat → Prop} [DecidablePred φ] {k : Nat} (h : φ k) :
    newestTo φ (k + 1) = k := ite_eq_left h

theorem newestTo_miss {φ : Nat → Prop} [DecidablePred φ] {k : Nat} (h : ¬ φ k) :
    newestTo φ (k + 1) = newestTo φ k := ite_eq_right h

instance (B : List UInt8) (a : Nat) : Decidable (FrameAt B a) := by
  unfold FrameAt; infer_instance

/-- The number `.LviewOpponents` returns for the block at index `a`: the validators with two votes,
and the votes that count as opponents of the block. -/
@[expose] def opponentsAt (B : List UInt8) (V : List ViewVote) (a : Nat) : Nat :=
  countTo (fun i => FirstAt V i ∧ MultiAt V i) V.length + countTo (OpposesAt B V a) V.length

/-- A lock on the block at index `d` can move to the block at index `a`: a block of the tree of the
frame that is the block or an ancestor of it, with fewer than half of `committee` as opponents. -/
@[expose] def UnlocksTo (committee : Nat) (B : List UInt8) (V : List ViewVote) (d a : Nat) : Prop :=
  a < blockCount B ∧ AncOf B a d ∧ FrameAt B a ∧ 2 * opponentsAt B V a < committee

instance (committee : Nat) (B : List UInt8) (V : List ViewVote) (d a : Nat) :
    Decidable (UnlocksTo committee B V d a) := by
  unfold UnlocksTo; infer_instance

/-- The root of the block a lock on the block with the root `r` moves to: the newest block it can
move to, or the root of `F` when there is none. -/
@[expose] def unlockRoot (committee : Nat) (B : List UInt8) (V : List ViewVote) (r : Nat) : Nat :=
  if newestTo (UnlocksTo committee B V (indexOf B (BitVec.ofNat 64 r))) 16 < 16 then
    blockRoot B (newestTo (UnlocksTo committee B V (indexOf B (BitVec.ofNat 64 r))) 16)
  else rootF B

/-- A live lock after the unlocking: a lock of a slot before `j` has moved. -/
@[expose] def unlockLock (committee : Nat) (B : List UInt8) (V : List ViewVote) (j : Nat)
    (l : AC.Lock) : AC.Lock :=
  if l.slot < j then { l with block := unlockRoot committee B V l.block } else l

/-- The slot below which `.Lunlock` moves a lock, for the choice `c` and the slot `σ` of the call:
`σ − 1`, or 0 when no lock is moved. -/
@[expose] def unlockSlot (c σ : BitVec 64) : Nat :=
  if c = 0#64 ∨ σ = 0#64 then 0 else σ.toNat - 1

/-- The locks `.Lunlock` leaves in the lock table: the live locks at the slot `σ`, in their order,
each of a slot before `unlockSlot c σ` moved against the view `V`. -/
@[expose] def unlockedLocks (n committee : Nat) (B : List UInt8) (V : List ViewVote)
    (L : List AC.Lock) (c σ : BitVec 64) : List AC.Lock :=
  (liveLocksValue (absValue n B) L σ.toNat).map (unlockLock committee B V (unlockSlot c σ))

section
variable {n committee j s : Nat} {B : List UInt8} {V : List ViewVote} {L : List AC.Lock}

theorem unlockLock_keep {l : AC.Lock} (h : ¬ l.slot < j) : unlockLock committee B V j l = l :=
  ite_eq_right h

theorem unlockLock_move {l : AC.Lock} (h : l.slot < j) :
    unlockLock committee B V j l = { l with block := unlockRoot committee B V l.block } :=
  ite_eq_left h

/-- With no lock moved, the locks `.Lunlock` leaves are the live locks, whatever the view. -/
theorem unlockedLocks_zero (n committee : Nat) (B : List UInt8) (V : List ViewVote)
    (L : List AC.Lock) (σ : BitVec 64) :
    unlockedLocks n committee B V L 0#64 σ = liveLocksValue (absValue n B) L σ.toNat := by
  unfold unlockedLocks unlockSlot
  rw [ite_eq_left (.inl rfl),
    show unlockLock committee B V 0 = id from
      funext fun l => unlockLock_keep (Nat.not_lt_zero _),
    List.map_id]

/-- The unlocking leaves the `slot`, `fast` and `expiry` of a lock. -/
theorem unlockLock_fields (l : AC.Lock) :
    (unlockLock committee B V j l).slot = l.slot ∧
      (unlockLock committee B V j l).fast = l.fast ∧
      (unlockLock committee B V j l).expiry = l.expiry := by
  by_cases h : l.slot < j
  · rw [unlockLock_move h]; exact ⟨rfl, rfl, rfl⟩
  · rw [unlockLock_keep h]; exact ⟨rfl, rfl, rfl⟩

private theorem ofNat_toNat' (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by simp

/-- Where a lock on a block of the concrete state moves, by the index of the block. -/
theorem unlockRoot_block (hw : ParentsFirst (tree B)) {d : Nat} (hd : d < blockCount B) :
    unlockRoot committee B V (blockRoot B d) =
      if newestTo (UnlocksTo committee B V d) 16 < 16 then
        blockRoot B (newestTo (UnlocksTo committee B V d) 16)
      else rootF B := by
  unfold unlockRoot
  rw [show BitVec.ofNat 64 (blockRoot B d) = qwordAt B (blockAt d) from ofNat_toNat' _,
    indexOf_blockRoot hw hd]

/-- A live lock has the `slot`, `fast` and `expiry` of the lock it comes from. -/
theorem liveLock_fields {l l' : AC.Lock} (h : liveLock (absValue n B) s l = some l') :
    l'.slot = l.slot ∧ l'.fast = l.fast ∧ l'.expiry = l.expiry := by
  unfold liveLock at h
  by_cases hc : inFrame (absValue n B) l.block = true ∧ s ≤ l.expiry
  · rw [ite_eq_left hc] at h
    obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨rfl, rfl, rfl⟩
  · rw [ite_eq_right hc] at h; exact nomatch h

/-- A lock that has expired is not live. -/
theorem liveLock_expired {l : AC.Lock} (h : l.expiry < s) :
    liveLock (absValue n B) s l = none := by
  unfold liveLock
  exact ite_eq_right fun hc => by omega

/-- A lock on a block outside the tree of the frame is not live. -/
theorem liveLock_outside {l : AC.Lock} (h : inFrame (absValue n B) l.block ≠ true) :
    liveLock (absValue n B) s l = none := by
  unfold liveLock
  exact ite_eq_right fun hc => h hc.1

/-- The live lock of a lock on the block at index `i`, by the index `.LviableAncestor` returns. -/
theorem liveLock_at (hw : ParentsFirst (tree B)) (hc : blockCount B ≤ 16) {l : AC.Lock}
    (he : s ≤ l.expiry) {i d : Nat} (hi : i < blockCount B) (hr : blockRoot B i = l.block)
    (hf : FrameAt B i)
    (hd : IsNewestTo (fun x => i < blockCount B ∧ AncOf B x i ∧ CandidateAt B x) (blockCount B)
      d) :
    liveLock (absValue n B) s l = (rootOption B d).map fun x => { l with block := x } := by
  have hd' : IsNewestTo (fun x => AncOf B x i ∧ CandidateAt B x) (blockCount B) d := by
    rcases hd with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact .inl ⟨h1, fun x hx hp => h2 x hx ⟨hi, hp⟩⟩
    · exact .inr ⟨h1, h2.2, fun x hx hp => h3 x hx ⟨hi, hp⟩⟩
  have hv := hd'.value (n := n) hc hw
  unfold liveLock
  rw [← hr, ite_eq_left ⟨inFrame_iff.2 hf, he⟩, hv]

/-- The locks `.Lunlock` has written after the first `i` locks of the table. -/
private def unlockedTo (n committee : Nat) (B : List UInt8) (V : List ViewVote) (L : List AC.Lock)
    (j s i : Nat) : List AC.Lock :=
  ((L.take i).filterMap (liveLock (absValue n B) s)).map (unlockLock committee B V j)

private theorem unlockedTo_drop {i : Nat} (hi : i < L.length)
    (h : liveLock (absValue n B) s L[i] = none) :
    unlockedTo n committee B V L j s (i + 1) = unlockedTo n committee B V L j s i := by
  unfold unlockedTo
  rw [List.take_succ_eq_append_getElem hi, List.filterMap_append, List.filterMap_cons_none h]
  simp

private theorem unlockedTo_keep {i : Nat} (hi : i < L.length) {l' : AC.Lock}
    (h : liveLock (absValue n B) s L[i] = some l') :
    unlockedTo n committee B V L j s (i + 1) =
      unlockedTo n committee B V L j s i ++ [unlockLock committee B V j l'] := by
  unfold unlockedTo
  rw [List.take_succ_eq_append_getElem hi, List.filterMap_append, List.filterMap_cons_some h,
    List.map_append]
  simp

private theorem unlockedTo_all (c σ : BitVec 64) :
    unlockedTo n committee B V L (unlockSlot c σ) σ.toNat L.length =
      unlockedLocks n committee B V L c σ := by
  unfold unlockedTo unlockedLocks
  rw [List.take_length]
  rfl

end

/-! ## The block a lock moves to, by roots -/

/-- A block of a tree is an ancestor of itself. -/
theorem anc_refl : ∀ (t : List (Nat × Option Nat)) {b : Nat}, b ∈ t.map Prod.fst →
    anc t b b = true
  | [], _, h => nomatch h
  | (r, p) :: l, b, h => by
    rw [anc_cons]
    by_cases e : b = r
    · rw [ite_eq_left e, Bool.or_eq_true, decide_eq_true_eq]; exact .inl rfl
    · rw [ite_eq_right e]
      exact anc_refl l ((List.mem_cons.1 h).resolve_left e)

/-- Ancestry among the older blocks of a tree is ancestry in the tree. -/
theorem anc_older {r : Nat} {p : Option Nat} {l : List (Nat × Option Nat)}
    (hw : ParentsFirst ((r, p) :: l)) {a b : Nat} (h : anc l a b = true) :
    anc ((r, p) :: l) a b = true := by
  have e : b ≠ r := fun e => hw.1 (by rw [← e]; exact anc_mem h)
  rw [anc_cons, ite_eq_right e]; exact h

/-- An ancestor of an ancestor is an ancestor. -/
theorem anc_trans : ∀ (t : List (Nat × Option Nat)), ParentsFirst t → ∀ {a b c : Nat},
    anc t a b = true → anc t b c = true → anc t a c = true
  | [], _, _, _, _, h, _ => absurd h Bool.false_ne_true
  | (r, p) :: l, hw, a, b, c, h1, h2 => by
    by_cases ec : c = r
    · by_cases eb : b = c
      · rw [← eb]; exact h1
      · rw [anc_cons, ite_eq_left ec, Bool.or_eq_true, decide_eq_true_eq] at h2
        have h2' := h2.resolve_left eb
        rw [anc_cons, ite_eq_right (fun e => eb (e.trans ec.symm))] at h1
        rw [anc_cons, ite_eq_left ec, Bool.or_eq_true]
        cases p with
        | none => exact absurd h2' Bool.false_ne_true
        | some q => exact .inr (anc_trans l hw.2.2 h1 h2')
    · rw [anc_cons, ite_eq_right ec] at h2
      have eb : b ≠ r := fun e => hw.1 (by rw [← e]; exact anc_mem_left h2)
      rw [anc_cons, ite_eq_right eb] at h1
      exact anc_older hw (anc_trans l hw.2.2 h1 h2)

/-- Two ancestors of a block are on one chain: one is an ancestor of the other. -/
theorem anc_chain : ∀ (t : List (Nat × Option Nat)), ParentsFirst t → ∀ {a b c : Nat},
    anc t a c = true → anc t b c = true → anc t a b = true ∨ anc t b a = true
  | [], _, _, _, _, h, _ => absurd h Bool.false_ne_true
  | (r, p) :: l, hw, a, b, c, h1, h2 => by
    by_cases ec : c = r
    · by_cases ea : a = c
      · rw [ea]; exact .inr h2
      · by_cases eb : b = c
        · rw [eb]; exact .inl h1
        · rw [anc_cons, ite_eq_left ec, Bool.or_eq_true, decide_eq_true_eq] at h1 h2
          have h1' := h1.resolve_left ea
          have h2' := h2.resolve_left eb
          cases p with
          | none => exact absurd h1' Bool.false_ne_true
          | some q =>
            exact (anc_chain l hw.2.2 h1' h2').imp (anc_older hw) (anc_older hw)
    · rw [anc_cons, ite_eq_right ec] at h1 h2
      exact (anc_chain l hw.2.2 h1 h2).imp (anc_older hw) (anc_older hw)

/-- A test that passes more elements of a list, and one more of them at least, leaves a longer
list. -/
theorem length_filter_lt {α : Type} {p q : α → Bool} : ∀ {l : List α},
    (∀ x, x ∈ l → p x = true → q x = true) →
    ((∃ x, x ∈ l ∧ q x = true ∧ p x = false) → (l.filter p).length < (l.filter q).length) ∧
      (l.filter p).length ≤ (l.filter q).length
  | [], _ => ⟨fun ⟨_, h, _⟩ => (nomatch h), Nat.le_refl _⟩
  | x :: l, h => by
    have ih := length_filter_lt (l := l) fun y hy => h y (List.mem_cons_of_mem _ hy)
    cases hp : p x with
    | true =>
      have hq := h x List.mem_cons_self hp
      rw [List.filter_cons_of_pos hp, List.filter_cons_of_pos hq, List.length_cons,
        List.length_cons]
      refine ⟨fun ⟨y, hy, hqy, hpy⟩ => ?_, by omega⟩
      rcases List.mem_cons.1 hy with e | hy'
      · rw [e, hp] at hpy; exact absurd hpy (by decide)
      · have := ih.1 ⟨y, hy', hqy, hpy⟩
        omega
    | false =>
      rw [List.filter_cons_of_neg (by rw [hp]; decide)]
      cases hq : q x with
      | true =>
        rw [List.filter_cons_of_pos hq, List.length_cons]
        exact ⟨fun _ => by omega, by omega⟩
      | false =>
        rw [List.filter_cons_of_neg (by rw [hq]; decide)]
        refine ⟨fun ⟨y, hy, hqy, hpy⟩ => ?_, ih.2⟩
        rcases List.mem_cons.1 hy with e | hy'
        · rw [e, hq] at hqy; exact absurd hqy (by decide)
        · exact ih.1 ⟨y, hy', hqy, hpy⟩

section
variable {n committee : Nat} {B : List UInt8} {V : List ViewVote}

/-- A proper ancestor of a block of the tree of the frame is less deep. -/
theorem depthAt_lt (hw : ParentsFirst (tree B)) {a d : Nat} (hd : d < blockCount B)
    (hf : FrameAt B d) (h : AncOf B a d) (hne : a ≠ d) (ha : a < blockCount B) :
    depthAt n B a < depthAt n B d := by
  unfold depthAt depthValue
  rw [tree_absValue]
  have hmem : blockRoot B d ∈ (tree B).map Prod.fst := anc_mem h
  obtain ⟨e, he, hed⟩ := List.mem_map.1 hmem
  refine (length_filter_lt (fun x _ hx => ?_)).1 ⟨e, he, ?_, ?_⟩
  · rw [Bool.and_eq_true] at hx ⊢
    exact ⟨hx.1, anc_trans _ hw hx.2 h⟩
  · rw [hed, Bool.and_eq_true]
    exact ⟨inFrame_iff.2 hf, anc_refl _ hmem⟩
  · rw [hed, Bool.and_eq_false_iff]
    refine .inr (Bool.eq_false_iff.2 fun hda => hne ?_)
    exact blockRoot_inj' hw ha hd (anc_antisymm _ hw h hda)

theorem newestTo_spec (φ : Nat → Prop) [DecidablePred φ] : ∀ k,
    (newestTo φ k = 16 ∧ ∀ a, a < k → ¬ φ a) ∨
      (newestTo φ k < k ∧ φ (newestTo φ k) ∧ ∀ a, a < k → φ a → a ≤ newestTo φ k)
  | 0 => .inl ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | k + 1 => by
    by_cases h : φ k
    · rw [newestTo_hit h]
      exact .inr ⟨Nat.lt_succ_self k, h, fun a ha _ => by omega⟩
    · rw [newestTo_miss h]
      rcases newestTo_spec φ k with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · refine .inl ⟨h1, fun a ha hpa => ?_⟩
        by_cases e : a = k
        · rw [e] at hpa; exact h hpa
        · exact h2 a (by omega) hpa
      · refine .inr ⟨by omega, h2, fun a ha hpa => ?_⟩
        by_cases e : a = k
        · rw [e] at hpa; exact absurd hpa h
        · exact h3 a (by omega) hpa

/-- **The block a lock moves to, by roots**: for a count `opp` that is the number of opponents of
the indices, the deepest ancestor in the tree of the frame of the block at index `d` with fewer
than half of `committee` as opponents, or `F`, is the root `unlockRoot` names. -/
theorem unlockRoot_deepest (hw : ParentsFirst (tree B)) (hc : blockCount B ≤ 16)
    {opp : Nat → Nat} (ho : ∀ a, a < blockCount B → opp (blockRoot B a) = opponentsAt B V a)
    {d : Nat} (hd : d < blockCount B) :
    (deepestValue (absValue n B) (((tree B).map Prod.fst).filter fun r =>
      inFrame (absValue n B) r && anc (tree B) r (blockRoot B d) &&
        decide (2 * opp r < committee))).getD (rootF B) =
      unlockRoot committee B V (blockRoot B d) := by
  rw [unlockRoot_block hw hd]
  have hR : ∀ r, r ∈ (((tree B).map Prod.fst).filter fun r =>
      inFrame (absValue n B) r && anc (tree B) r (blockRoot B d) &&
        decide (2 * opp r < committee)) ↔
      ∃ a, a < blockCount B ∧ UnlocksTo committee B V d a ∧ blockRoot B a = r := by
    intro r
    rw [List.mem_filter, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hm, ⟨hf, han⟩, hlt⟩
      obtain ⟨a, ha, rfl⟩ := mem_tree_root hm
      rw [ho a ha] at hlt
      exact ⟨a, ha, ⟨ha, han, inFrame_iff.1 hf, hlt⟩, rfl⟩
    · rintro ⟨a, ha, ⟨-, han, hf, hlt⟩, rfl⟩
      rw [ho a ha]
      exact ⟨anc_mem_left han, ⟨inFrame_iff.2 hf, han⟩, hlt⟩
  have key : IsDeepest n B (UnlocksTo committee B V d)
      (newestTo (UnlocksTo committee B V d) 16) := by
    rcases newestTo_spec (UnlocksTo committee B V d) 16 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact .inl ⟨h1, fun a ha => h2 a (by omega)⟩
    · generalize newestTo (UnlocksTo committee B V d) 16 = D at h1 h2 h3
      refine .inr ⟨h2.1, h2, fun a ha hpa => ?_⟩
      by_cases e : a = D
      · exact .inl e
      · refine .inr (.inl ?_)
        have hle := h3 a (by omega) hpa
        rcases anc_chain _ hw hpa.2.1 h2.2.1 with hx | hx
        · exact depthAt_lt hw h2.1 h2.2.2.1 hx e ha
        · have := AncOf.le hw h2.1 ha hx
          omega
  rw [IsDeepest.value hc key hR]
  unfold rootOption
  rcases newestTo_spec (UnlocksTo committee B V d) 16 with ⟨h1, -⟩ | ⟨h1, h2, -⟩
  · rw [h1, ite_eq_right (by omega), ite_eq_right (Nat.lt_irrefl 16)]; rfl
  · rw [ite_eq_left h2.1, ite_eq_left h1]; rfl

end

/-! ## The lock table while it is rewritten -/

/-- The lock table in `T'` is that of `T` with its first `o` locks replaced by those of the list;
its count is still that of `T`. -/
private structure Unlocking (T T' : List UInt8) (o : Nat) (out : List AC.Lock) : Prop where
  length : T'.length = T.length
  before : ∀ j, j < 1111 → qwordAt T' j = qwordAt T j
  after : ∀ j, 1111 + 4 * o ≤ j → qwordAt T' j = qwordAt T j
  count : out.length = o
  block : ∀ a (h : a < out.length), (qwordAt T' (1111 + 4 * a)).toNat = out[a].block
  slot : ∀ a (h : a < out.length), (qwordAt T' (1112 + 4 * a)).toNat = out[a].slot
  fast : ∀ a (h : a < out.length),
    qwordAt T' (1113 + 4 * a) = if out[a].fast then 1#64 else 0#64
  expiry : ∀ a (h : a < out.length), (qwordAt T' (1114 + 4 * a)).toNat = out[a].expiry

private theorem Unlocking.start (T : List UInt8) : Unlocking T T 0 [] :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- One lock more: the lock `i` of `T`, on the block with the root `x`, goes to the place `o`. -/
private theorem Unlocking.push {T T' : List UInt8} {o i : Nat} {out L : List AC.Lock}
    (h : Unlocking T T' o out) (hL : LockTable T L) (hi : i < L.length) (hoi : o ≤ i)
    (hLl : L.length ≤ 18) {x : BitVec 64} {l : AC.Lock} (hb : x.toNat = l.block)
    (hs : l.slot = L[i].slot) (hf : l.fast = L[i].fast) (he : l.expiry = L[i].expiry) :
    Unlocking T (setQword (setQword (setQword (setQword T' (1111 + 4 * o) x) (1112 + 4 * o)
      (qwordAt T (1112 + 4 * i))) (1113 + 4 * o) (qwordAt T (1113 + 4 * i))) (1114 + 4 * o)
      (qwordAt T (1114 + 4 * i))) (o + 1) (out ++ [l]) := by
  have hTl := hL.length
  have hTl' := h.length
  have hc := h.count
  have key : ∀ a (ha : a < (out ++ [l]).length),
      (∃ h' : a < out.length, (out ++ [l])[a] = out[a]) ∨ (a = o ∧ (out ++ [l])[a] = l) := by
    intro a ha
    by_cases hlt : a < out.length
    · exact .inl ⟨hlt, List.getElem_append_left hlt⟩
    · have e : a = out.length := by
        rw [List.length_append, List.length_singleton] at ha; omega
      subst e
      exact .inr ⟨hc, by simp⟩
  refine ⟨?_, fun j hj => ?_, fun j hj => ?_, by simp [hc], fun a ha => ?_, fun a ha => ?_,
    fun a ha => ?_, fun a ha => ?_⟩
  · repeat rw [length_setQword _ (by qword_bound)]
    exact hTl'
  · repeat rw [qwordAt_setQword_ne _ (by qword_bound) (by omega)]
    exact h.before j hj
  · repeat rw [qwordAt_setQword_ne _ (by qword_bound) (by omega)]
    exact h.after j (by omega)
  · rcases key a ha with ⟨h', e⟩ | ⟨rfl, e⟩
    · rw [e]
      repeat rw [qwordAt_setQword_ne _ (by qword_bound) (by omega)]
      exact h.block a h'
    · rw [e]
      repeat first
        | rw [qwordAt_setQword_ne _ (by qword_bound) (by omega)]
        | rw [qwordAt_setQword_self _ (by qword_bound)]
      exact hb
  · rcases key a ha with ⟨h', e⟩ | ⟨rfl, e⟩
    · rw [e]
      repeat rw [qwordAt_setQword_ne _ (by qword_bound) (by omega)]
      exact h.slot a h'
    · rw [e]
      repeat first
        | rw [qwordAt_setQword_ne _ (by qword_bound) (by omega)]
        | rw [qwordAt_setQword_self _ (by qword_bound)]
      rw [hs]
      exact hL.slot i hi
  · rcases key a ha with ⟨h', e⟩ | ⟨rfl, e⟩
    · rw [e]
      repeat rw [qwordAt_setQword_ne _ (by qword_bound) (by omega)]
      exact h.fast a h'
    · rw [e]
      repeat first
        | rw [qwordAt_setQword_ne _ (by qword_bound) (by omega)]
        | rw [qwordAt_setQword_self _ (by qword_bound)]
      rw [hf]
      exact hL.fast i hi
  · rcases key a ha with ⟨h', e⟩ | ⟨rfl, e⟩
    · rw [e]
      repeat rw [qwordAt_setQword_ne _ (by qword_bound) (by omega)]
      exact h.expiry a h'
    · rw [e, qwordAt_setQword_self _ (by qword_bound), he]
      exact hL.expiry i hi

/-- The count is written: the lock table holds the locks of the list. -/
private theorem Unlocking.finish {T T' : List UInt8} {o : Nat} {out : List AC.Lock}
    (h : Unlocking T T' o out) (hTl : 9464 ≤ T.length) (ho : o ≤ 18) :
    LockTable (setQword T' 1110 (BitVec.ofNat 64 o)) out := by
  have hTl' := h.length
  have hc := h.count
  refine ⟨by rw [length_setQword _ (by omega)]; omega, ?_, fun a ha => ?_, fun a ha => ?_,
    fun a ha => ?_, fun a ha => ?_⟩
  · rw [qwordAt_setQword_self _ (by omega), toNat_small (by omega), hc]
  · rw [qwordAt_setQword_ne _ (by omega) (by omega)]; exact h.block a ha
  · rw [qwordAt_setQword_ne _ (by omega) (by omega)]; exact h.slot a ha
  · rw [qwordAt_setQword_ne _ (by omega) (by omega)]; exact h.fast a ha
  · rw [qwordAt_setQword_ne _ (by omega) (by omega)]; exact h.expiry a ha

/-! ## The execution -/

/-- The registers one turn of the loop over the locks writes. -/
private abbrev turnRegs : List Reg64 :=
  [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11, .rbp, .r14, .r15]

/-- The registers `.Lunlock` writes before it restores those it keeps. -/
private abbrev unlockRegs : List Reg64 :=
  [.rsp, .rbx, .rbp, .r12, .r13, .r14, .r15, .rax, .rcx, .rdx, .r8, .r9, .r10, .r11]

private theorem pred_eq {σ : BitVec 64} (h : σ ≠ 0#64) :
    σ - 1#64 = BitVec.ofNat 64 (σ.toNat - 1) := by
  have h1 : σ.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
  have h2 : σ = BitVec.ofNat 64 (σ.toNat - 1) + 1#64 := by
    rw [ofNat_succ, show σ.toNat - 1 + 1 = σ.toNat by omega]; simp
  exact (congrArg (· - 1#64) h2).trans (BitVec.add_sub_cancel _ _)

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {b bi bv bo bt : Nat}
  {s : MachineData} {f : StatusFlags} {p q w : BitVec 64} {R : Mem 64 → Prop} {g : Reg64s}
  {m : Mem 64} {B T S : List UInt8} {k : Nat} {ra : Int64} {V : List ViewVote}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- **`.Lunlock`**: the lock table gets the live locks, moved against the view. The view table is
read only when a lock can move (`unlockSlot` is not 0), so it need hold a view only then. -/
theorem unlock_exec (n committee : Nat) (hcm : committee < 2 ^ 64)
    (hQ : HasAt P (unlock committee) b) (hI : HasAt P blockIndex bi)
    (hA : HasAt P viableAncestor bv) (hO : HasAt P viewOpponents bo) (hY : HasAt P viewTally bt)
    (h : Setup p q w R g m B T S (k + 8)) (hT : IsTable B T) (hw : ParentsFirst (tree B))
    (hc : blockCount B ≤ 16) {L : List AC.Lock} (hL : LockTable T L) (hLl : L.length ≤ 18)
    {σ c : BitVec 64} (hV : unlockSlot c σ ≠ 0 → ViewTable B T V ∧ Sealed T V)
    (hr : g.get64 .rdx = σ) (hrc : g.get64 .rcx = c) (hk : 8 * (k + 9) ≤ S.length)
    (hra : qwordAt S (k + 8) = ra.toBitVec)
    (done : ∀ g' f' m' T' S', Keeps (.rsp :: lockRegs) g g' →
      Setup p q w R g' m' B T' S' (k + 9) → SameAbove (k + 8) S S' →
      LockTable T' (unlockedLocks n committee B V L c σ) → T'.length = T.length →
      (∀ j, j < 1110 → qwordAt T' j = qwordAt T j) → Runs ⟨stateOf s g' f' m', ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have hBl := h.stateLength
  have hTl := hL.length
  rw [← unlockedTo_all] at done
  generalize hJ : unlockSlot c σ = J at done hV
  have hσ := σ.isLt
  have hJlt : J < 2 ^ 64 := by
    rw [← hJ]; unfold unlockSlot; split <;> omega
  -- The loop over the locks, with the six registers on the stack `S1`.
  have loop : ∀ S1, SameAbove (k + 8) S S1 → qwordAt S1 (k + 7) = g.get64 .rbx →
      qwordAt S1 (k + 6) = g.get64 .rbp → qwordAt S1 (k + 5) = g.get64 .r12 →
      qwordAt S1 (k + 4) = g.get64 .r13 → qwordAt S1 (k + 3) = g.get64 .r14 →
      qwordAt S1 (k + 2) = g.get64 .r15 →
      ∀ e i o g' f' m' T' S', i + e = L.length → o ≤ i → Keeps unlockRegs g g' →
      Setup p q w R g' m' B T' S' (k + 2) → SameAbove (k + 2) S1 S' →
      g'.get64 .rbx = σ → g'.get64 .r12 = BitVec.ofNat 64 J →
      g'.get64 .r13 = BitVec.ofNat 64 i → g'.get64 .r14 = BitVec.ofNat 64 o →
      Unlocking T T' o (unlockedTo n committee B V L J σ.toNat i) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 18)⟩ := by
    intro S1 hS1 sbx sbp s12 s13 s14 s15 e
    have hS1l := hS1.1
    induction e with
    | zero =>
      intro i o g' f' m' T' S' hi hoi hg h' hSS hbx h12 h13 h14 hU
      have hS'l := hSS.1
      have hTl' := hU.length
      have hcnt := hU.before 1110 (by omega)
      refine label_step (hQ.code 18 _ rfl) (compare_step (hQ.code 19 _ rfl) (reads_reg h13)
        (reads_mem 1110 h'.table (by omega) h'.tableLe (addr_of h'.rsi rfl) hcnt) fun f _ hcf =>
        jae_step _ (hQ.code 20 _ rfl) (hQ.label _ 85 rfl) hcf (fun _ => ?_) fun hlt => ?_)
      · refine label_step (hQ.code 85 _ rfl) (store_step 1110 (hQ.code 86 _ rfl) h'.table
          (by omega) h'.tableLe (addr_of h'.rsi rfl) h14 fun m1 hm1 => ?_)
        have h1 := h'.setTable hm1 (length_setQword _ (by omega))
        refine pop_step (hQ.code 87 _ rfl) h1.stack (k := k + 2) (by omega) h1.stackLength
          h1.rsp ((hSS.2 _ (Nat.le_refl _)).trans s15) ?_
        have hp1 := h1.pop .r15 (by decide) (g.get64 .r15)
        refine pop_step (hQ.code 88 _ rfl) hp1.stack (k := k + 3) (by omega) hp1.stackLength
          hp1.rsp ((hSS.2 _ (by omega)).trans s14) ?_
        have hp2 := hp1.pop .r14 (by decide) (g.get64 .r14)
        refine pop_step (hQ.code 89 _ rfl) hp2.stack (k := k + 4) (by omega) hp2.stackLength
          hp2.rsp ((hSS.2 _ (by omega)).trans s13) ?_
        have hp3 := hp2.pop .r13 (by decide) (g.get64 .r13)
        refine pop_step (hQ.code 90 _ rfl) hp3.stack (k := k + 5) (by omega) hp3.stackLength
          hp3.rsp ((hSS.2 _ (by omega)).trans s12) ?_
        have hp4 := hp3.pop .r12 (by decide) (g.get64 .r12)
        refine pop_step (hQ.code 91 _ rfl) hp4.stack (k := k + 6) (by omega) hp4.stackLength
          hp4.rsp ((hSS.2 _ (by omega)).trans sbp) ?_
        have hp5 := hp4.pop .rbp (by decide) (g.get64 .rbp)
        refine pop_step (hQ.code 92 _ rfl) hp5.stack (k := k + 7) (by omega) hp5.stackLength
          hp5.rsp ((hSS.2 _ (by omega)).trans sbx) ?_
        have hp6 := hp5.pop .rbx (by decide) (g.get64 .rbx)
        refine return_sub (hQ.code 93 _ rfl) hp6 (by omega)
          (((hSS.2 _ (by omega)).trans (hS1.2 _ (Nat.le_refl _))).trans hra) fun h'' => ?_
        have e : i = L.length := by omega
        subst e
        refine done _ _ _ _ _ ?_ h'' (hS1.trans (hSS.mono (by omega)))
          (hU.finish hTl (by omega)) ((length_setQword _ (by omega)).trans hTl')
          fun j hj => (qwordAt_setQword_ne _ (by omega) (by omega)).trans (hU.before j (by omega))
        intro r hr
        cases r <;> first
          | exact absurd (by decide) hr
          | (reg_read; done)
          | (reg_read; exact hg _ (by decide))
      · rw [toNat_small (by omega), hL.count] at hlt; omega
    | succ e ih =>
      intro i o g' f' m' T' S' hi hoi hg h' hSS hbx h12 h13 h14 hU
      have hS'l := hSS.1
      have hTl' := hU.length
      have hiL : i < L.length := by omega
      have hcnt := hU.before 1110 (by omega)
      refine label_step (hQ.code 18 _ rfl) (compare_step (hQ.code 19 _ rfl) (reads_reg h13)
        (reads_mem 1110 h'.table (by omega) h'.tableLe (addr_of h'.rsi rfl) hcnt) fun f _ hcf =>
        jae_step _ (hQ.code 20 _ rfl) (hQ.label _ 85 rfl) hcf (fun hge => ?_) fun _ => ?_)
      · rw [toNat_small (by omega), hL.count] at hge; omega
      have hT' : IsTable B T' := hT.of_same fun j hj => hU.before j (by omega)
      have hV' : J ≠ 0 → ViewTable B T' V := fun hJ0 =>
        (hV hJ0).1.of_same hTl' fun j _ hj => hU.before j (by omega)
      have hS'' : J ≠ 0 → Sealed T' V := fun hJ0 a ha => by
        have hVf := (hV hJ0).1.fits
        rw [hU.before (25 + 4 * a) (by omega)]; exact (hV hJ0).2 a ha
      have e1 := hU.after (1111 + 4 * i) (by omega)
      have e2 := hU.after (1112 + 4 * i) (by omega)
      have e3 := hU.after (1113 + 4 * i) (by omega)
      have e4 := hU.after (1114 + 4 * i) (by omega)
      have hb := hL.block i hiL
      have hsl := hL.slot i hiL
      have hex := hL.expiry i hiL
      -- The end of the turn.
      have next : ∀ g2 f2 m2 T2 S2 o2, Keeps turnRegs g' g2 →
          Setup p q w R g2 m2 B T2 S2 (k + 2) → SameAbove (k + 2) S' S2 →
          g2.get64 .r14 = BitVec.ofNat 64 o2 → o2 ≤ i + 1 →
          Unlocking T T2 o2 (unlockedTo n committee B V L J σ.toNat (i + 1)) →
          Runs ⟨stateOf s g2 f2 m2, (exe).addrOf (b + 82)⟩ := by
        intro g2 f2 m2 T2 S2 o2 hg2 h2 hS2 h142 ho2 hU2
        refine label_step (hQ.code 82 _ rfl) (inc_step (hQ.code 83 _ rfl)
          (v := BitVec.ofNat 64 (i + 1)) (by rw [hg2 .r13 (by decide), h13]; exact ofNat_succ i)
          fun f => jump_step _ (hQ.code 84 _ rfl) (hQ.label _ 18 rfl) ?_)
        exact ih (i + 1) o2 _ _ _ _ _ (by omega) ho2
          ((hg.trans (hg2.mono (by decide))).set (by decide) _)
          (h2.keeps (l := [.r13]) (by keeps_set) (by decide)) (hSS.trans hS2)
          ((get64_set64_ne _ _ (by decide)).trans ((hg2 .rbx (by decide)).trans hbx))
          ((get64_set64_ne _ _ (by decide)).trans ((hg2 .r12 (by decide)).trans h12))
          (get64_set64_self _ _ _) ((get64_set64_ne _ _ (by decide)).trans h142) hU2
      -- The lock is dropped.
      have skip : ∀ g2 f2 m2 S2, Keeps turnRegs g' g2 → Setup p q w R g2 m2 B T' S2 (k + 2) →
          SameAbove (k + 2) S' S2 → g2.get64 .r14 = BitVec.ofNat 64 o →
          liveLock (absValue n B) σ.toNat L[i] = none →
          Runs ⟨stateOf s g2 f2 m2, (exe).addrOf (b + 82)⟩ :=
        fun g2 f2 m2 S2 hg2 h2 hS2 h142 hno =>
          next _ _ _ _ _ o hg2 h2 hS2 h142 (by omega) (by rw [unlockedTo_drop hiL hno]; exact hU)
      -- The lock is written, on the block with the root in `rax`.
      have store : ∀ g2 f2 m2 S2 (x : BitVec 64) (l' : AC.Lock), Keeps turnRegs g' g2 →
          Setup p q w R g2 m2 B T' S2 (k + 2) → SameAbove (k + 2) S' S2 →
          g2.get64 .r14 = BitVec.ofNat 64 o → g2.get64 .rax = x →
          liveLock (absValue n B) σ.toNat L[i] = some l' →
          x.toNat = (unlockLock committee B V J l').block →
          Runs ⟨stateOf s g2 f2 m2, (exe).addrOf (b + 67)⟩ := by
        intro g2 f2 m2 S2 x l' hg2 h2 hS2 h142 hax2 hlive hx
        refine label_step (hQ.code 67 _ rfl) (mov_step (hQ.code 68 _ rfl)
          (reads_reg ((hg2 .r13 (by decide)).trans h13))
          (add_step (hQ.code 69 _ rfl) (v := BitVec.ofNat 64 (2 * i)) (ofNat_double i) fun f =>
          add_step (hQ.code 70 _ rfl) (v := BitVec.ofNat 64 (2 * (2 * i))) (ofNat_double _) fun f =>
          mov_step (hQ.code 71 _ rfl) (reads_reg (v := BitVec.ofNat 64 o)
            (by reg_read; exact h142))
          (add_step (hQ.code 72 _ rfl) (v := BitVec.ofNat 64 (2 * o)) (ofNat_double o) fun f =>
          add_step (hQ.code 73 _ rfl) (v := BitVec.ofNat 64 (2 * (2 * o))) (ofNat_double _)
            fun f => ?_)))
        refine regs_named fun g3 eg3 => ?_
        have hk3 : Keeps [.r10, .r11] g2 g3 := by
          rw [eg3]
          exact (((((Keeps.refl _ g2).set (by decide) _).set (by decide) _).set (by decide)
            _).set (by decide) _).set (by decide) _ |>.set (by decide) _
        have h113 : g3.get64 .r11 = BitVec.ofNat 64 (4 * i) := by
          rw [eg3]; reg_read; congr 1; omega
        have h103 : g3.get64 .r10 = BitVec.ofNat 64 (4 * o) := by
          rw [eg3]; reg_read; congr 1; omega
        clear eg3
        have hax3 : g3.get64 .rax = x := (hk3 .rax (by decide)).trans hax2
        have h3 := h2.keeps hk3 (by decide)
        refine store_index_step (1111 + 4 * o) (hQ.code 74 _ rfl) h3.table (by omega) h3.tableLe
          (addr_index (b := 1111) (i := 4 * o) h3.rsi h103 rfl) hax3 fun m4 hm4 => ?_
        have h4 := h3.setTable hm4 (length_setQword _ (by omega))
        refine mov_step (hQ.code 75 _ rfl) (reads_index (1112 + 4 * i) h4.table (by qword_bound)
          h4.tableLe (addr_index (b := 1112) (i := 4 * i) h4.rsi h113 rfl)
          ((qwordAt_setQword_ne _ (by omega) (by omega)).trans e2)) ?_
        have h4' := h4.keeps (l := [.rcx]) (g' := g3.set64 .rcx (qwordAt T (1112 + 4 * i)))
          (by keeps_set) (by decide)
        refine store_index_step (1112 + 4 * o) (hQ.code 76 _ rfl) h4'.table (by qword_bound)
          h4'.tableLe (addr_index (b := 1112) (i := 4 * o) h4'.rsi
            ((get64_set64_ne _ _ (by decide)).trans h103) rfl) (get64_set64_self _ _ _)
          fun m5 hm5 => ?_
        have h5 := h4'.setTable hm5 (length_setQword _ (by qword_bound))
        refine mov_step (hQ.code 77 _ rfl) (reads_index (1113 + 4 * i) h5.table (by qword_bound)
          h5.tableLe (addr_index (b := 1113) (i := 4 * i) h5.rsi
            ((get64_set64_ne _ _ (by decide)).trans h113) rfl)
          ((qwordAt_setQword_ne _ (by qword_bound) (by omega)).trans
            ((qwordAt_setQword_ne _ (by omega) (by omega)).trans e3))) ?_
        have h5' := h5.keeps (l := [.rcx])
          (g' := (g3.set64 .rcx (qwordAt T (1112 + 4 * i))).set64 .rcx (qwordAt T (1113 + 4 * i)))
          (by keeps_set) (by decide)
        refine store_index_step (1113 + 4 * o) (hQ.code 78 _ rfl) h5'.table (by qword_bound)
          h5'.tableLe (addr_index (b := 1113) (i := 4 * o) h5'.rsi
            ((get64_set64_ne _ _ (by decide)).trans
              ((get64_set64_ne _ _ (by decide)).trans h103)) rfl) (get64_set64_self _ _ _)
          fun m6 hm6 => ?_
        have h6 := h5'.setTable hm6 (length_setQword _ (by qword_bound))
        refine mov_step (hQ.code 79 _ rfl) (reads_index (1114 + 4 * i) h6.table (by qword_bound)
          h6.tableLe (addr_index (b := 1114) (i := 4 * i) h6.rsi
            ((get64_set64_ne _ _ (by decide)).trans
              ((get64_set64_ne _ _ (by decide)).trans h113)) rfl)
          ((qwordAt_setQword_ne _ (by qword_bound) (by omega)).trans
            ((qwordAt_setQword_ne _ (by qword_bound) (by omega)).trans
              ((qwordAt_setQword_ne _ (by omega) (by omega)).trans e4)))) ?_
        have h6' := h6.keeps (l := [.rcx])
          (g' := ((g3.set64 .rcx (qwordAt T (1112 + 4 * i))).set64 .rcx
            (qwordAt T (1113 + 4 * i))).set64 .rcx (qwordAt T (1114 + 4 * i)))
          (by keeps_set) (by decide)
        refine store_index_step (1114 + 4 * o) (hQ.code 80 _ rfl) h6'.table (by qword_bound)
          h6'.tableLe (addr_index (b := 1114) (i := 4 * o) h6'.rsi
            ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
              ((get64_set64_ne _ _ (by decide)).trans h103))) rfl) (get64_set64_self _ _ _)
          fun m7 hm7 => ?_
        have h7 := h6'.setTable hm7 (length_setQword _ (by qword_bound))
        refine inc_step (hQ.code 81 _ rfl) (v := BitVec.ofNat 64 (o + 1)) ?_ fun f => ?_
        · rw [get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide),
            get64_set64_ne _ _ (by decide), hk3 .r14 (by decide), h142]
          exact ofNat_succ o
        refine next _ _ _ _ _ (o + 1)
          (((((hg2.trans (hk3.mono (by decide))).set (by decide) _).set (by decide) _).set
            (by decide) _).set (by decide) _)
          (h7.keeps (l := [.r14]) (by keeps_set) (by decide)) hS2 (get64_set64_self _ _ _)
          (by omega) ?_
        rw [unlockedTo_keep hiL hlive]
        have hl := liveLock_fields hlive
        have hu := unlockLock_fields (committee := committee) (B := B) (V := V) (j := J) l'
        exact hU.push hL hiL hoi hLl hx (hu.1.trans hl.1) (hu.2.1.trans hl.2.1)
          (hu.2.2.trans hl.2.2)
      -- `r11` is four times the index of the lock.
      refine mov_step (hQ.code 21 _ rfl) (reads_reg h13) (add_step (hQ.code 22 _ rfl)
        (v := BitVec.ofNat 64 (2 * i)) (ofNat_double i) fun f => add_step (hQ.code 23 _ rfl)
        (v := BitVec.ofNat 64 (2 * (2 * i))) (ofNat_double _) fun f => ?_)
      refine regs_named fun g1 eg1 => ?_
      have hk1 : Keeps [.r11] g' g1 := by rw [eg1]; keeps_set
      have h111 : g1.get64 .r11 = BitVec.ofNat 64 (4 * i) := by
        rw [eg1]; reg_read; congr 1; omega
      clear eg1
      have h1 := h'.keeps hk1 (by decide)
      refine compare_step (hQ.code 24 _ rfl) (reads_index (1114 + 4 * i) h1.table (by omega)
        h1.tableLe (addr_index (b := 1114) (i := 4 * i) h1.rsi h111 rfl) e4)
        (reads_reg ((hk1 .rbx (by decide)).trans hbx)) fun f _ hcf =>
        jb_step _ (hQ.code 25 _ rfl) (hQ.label _ 82 rfl) hcf (fun hlt => ?_) fun hge => ?_
      · rw [hex] at hlt
        exact skip _ _ _ _ (hk1.mono (by decide)) h1 (SameAbove.refl _ _)
          ((hk1 .r14 (by decide)).trans h14) (liveLock_expired hlt)
      rw [hex] at hge
      generalize hrt : qwordAt T (1111 + 4 * i) = rt at hb e1
      refine mov_step (hQ.code 26 _ rfl) (reads_index (1111 + 4 * i) h1.table (by omega)
        h1.tableLe (addr_index (b := 1111) (i := 4 * i) h1.rsi h111 rfl) e1) ?_
      refine call_blockIndex (hQ.code 27 _ rfl) hI
        (h1.keeps (l := [.rdx]) (by keeps_set) (by decide)) (get64_set64_self _ _ _) hc (by omega)
        fun g3 f3 m3 S3 hg3 h3 hS3 hax3 => ?_
      have hS3l : S3.length = S'.length := hS3.1
      have hle := indexOf_le hc rt
      have hk3 : Keeps [.rax, .rcx, .rdx, .r8, .r11] g' g3 :=
        ((hk1.mono (by decide)).set (r := .rdx) (by decide) _).trans (hg3.mono (by decide))
      refine const_step (hQ.code 28 _ rfl) (c := 1#64) rfl (shlx_step (hQ.code 29 _ rfl)
        (x := 1#64) (k := indexOf B rt) rfl
        ((congrArg BitVec.toNat hax3).trans (toNat_small (by omega))) (by omega)
        (test_bits_step (hQ.code 30 _ rfl) (reads_reg (v := 1#64 <<< indexOf B rt) rfl)
        (reads_mem 17 h3.table (by omega) h3.tableLe (addr_of h3.rsi rfl) rfl) fun f hz =>
        jz_step _ (hQ.code 31 _ rfl) (hQ.label _ 82 rfl) hz (fun h0 => ?_) fun h0 => ?_))
      · have hno := (hT'.frame.test' (by omega)).1 h0
        refine skip _ _ _ _ (((hk3.mono (by decide)).set (by decide) _).set (by decide) _)
          (h3.keeps (l := [.rcx]) (by keeps_set) (by decide)) hS3
          ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
            ((hk3 .r14 (by decide)).trans h14))) (liveLock_outside fun hin => hno ?_)
        rw [← hb] at hin
        unfold inFrame at hin
        rw [tree_absValue] at hin
        exact (anc_index_right hc rt).1 hin
      have hin := Classical.not_not.1 (mt (hT'.frame.test' (by omega)).2 h0)
      have hroot : blockRoot B (indexOf B rt) = L[i].block := by
        rw [← hb]
        rcases indexTo_spec B rt (blockCount B) with ⟨h1, -⟩ | ⟨-, h2⟩
        · have : indexOf B rt = 16 := h1
          omega
        · exact congrArg BitVec.toNat h2
      refine mov_step (hQ.code 32 _ rfl) (reads_reg (v := BitVec.ofNat 64 (indexOf B rt)) hax3) ?_
      refine call_viableAncestor (hQ.code 33 _ rfl) hA
        (h3.keeps (l := [.rcx, .rdx]) (by keeps_set) (by decide)) hT' hle (get64_set64_self _ _ _)
        hc (by omega) fun g4 f4 m4 S4 d hg4 h4 hS4 hax4 hd => ?_
      have hS4l : S4.length = S3.length := hS4.1
      have hd16 : d ≤ 16 := by rcases hd with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
      have hk4 : Keeps [.rax, .rcx, .rdx, .r8, .r11] g' g4 :=
        (((hk3.set (r := .rcx) (by decide) _).set (r := .rcx) (by decide) _).set (r := .rdx)
          (by decide) _).trans (hg4.mono (by decide))
      have h144 := (hk4 .r14 (by decide)).trans h14
      have hlive0 := liveLock_at (n := n) hw hc (l := L[i]) (s := σ.toNat) (by omega) hin.1 hroot
        hin.2 hd
      refine compare_step (hQ.code 34 _ rfl) (reads_reg hax4)
        (reads_const (v := BitVec.ofNat 64 16) rfl) fun f hz _ =>
        jz_step _ (hQ.code 35 _ rfl) (hQ.label _ 82 rfl) hz (fun he => ?_) fun hne => ?_
      · have hd' : d = 16 := by
          have := congrArg BitVec.toNat he
          rwa [toNat_small (by omega), toNat_small (by decide)] at this
        refine skip _ _ _ _ (hk4.mono (by decide)) h4 (hS3.trans hS4) h144 ?_
        rw [hlive0]
        unfold rootOption
        rw [ite_eq_right (by omega)]
        rfl
      have hdc : d < blockCount B := by
        rcases hd with ⟨h, -⟩ | ⟨h, -⟩
        · exact absurd (by rw [h]) hne
        · exact h
      have hlive : liveLock (absValue n B) σ.toNat L[i] =
          some { L[i] with block := blockRoot B d } := by
        rw [hlive0]
        unfold rootOption
        rw [ite_eq_left hdc]
        rfl
      -- The lock goes to the block at the index in `rbp`.
      have keep : ∀ g5 f5 m5 S5 x, Keeps turnRegs g' g5 →
          Setup p q w R g5 m5 B T' S5 (k + 2) → SameAbove (k + 2) S' S5 →
          g5.get64 .r14 = BitVec.ofNat 64 o → g5.get64 .rbp = BitVec.ofNat 64 x → x < 16 →
          (unlockLock committee B V J { L[i] with block := blockRoot B d }).block =
            blockRoot B x →
          Runs ⟨stateOf s g5 f5 m5, (exe).addrOf (b + 59)⟩ := by
        intro g5 f5 m5 S5 x hg5 h5 hS5 h145 hbp5 hx16 hval
        refine label_step (hQ.code 59 _ rfl) (mov_step (hQ.code 60 _ rfl) (reads_reg hbp5)
          (const_step (hQ.code 61 _ rfl) (c := BitVec.ofNat 64 49167) rfl
          (mulx_step (hQ.code 62 _ rfl) (x := BitVec.ofNat 64 x) (y := BitVec.ofNat 64 49167)
            (w := BitVec.ofNat 64 (49167 * x))
            ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
            (get64_set64_self _ _ _)
            (by rw [toNat_small (by omega), toNat_small (by decide), toNat_small (by omega)])
            fun z => ?_)))
        refine regs_named fun g6 eg6 => ?_
        have hk6 : Keeps [.rdx, .rcx, .r8] g5 g6 := by rw [eg6]; keeps_set
        have hcx6 : g6.get64 .rcx = BitVec.ofNat 64 (49167 * x) := by rw [eg6]; reg_read
        clear eg6
        have h6 := h5.keeps hk6 (by decide)
        refine mov_step (hQ.code 63 _ rfl) (reads_index (102 + 49167 * x) h6.mem (by omega)
          h6.stateLe (addr_index (b := 102) (i := 49167 * x) h6.rdi hcx6 rfl) rfl)
          (jump_step _ (hQ.code 64 _ rfl) (hQ.label _ 67 rfl) ?_)
        exact store _ _ _ _ _ _ ((hg5.trans (hk6.mono (by decide))).set (by decide) _)
          (h6.keeps (l := [.rax]) (by keeps_set) (by decide)) hS5
          ((get64_set64_ne _ _ (by decide)).trans ((hk6 .r14 (by decide)).trans h145))
          (get64_set64_self _ _ _) hlive
          ((show (qwordAt B (102 + 49167 * x)).toNat = blockRoot B x from rfl).trans hval.symm)
      -- The loop over the ancestors, from the newest down.
      have hbits : Bits (qwordAt T' d &&& qwordAt T' 17) fun a =>
          (a < blockCount B ∧ (d < blockCount B ∧ AncOf B a d)) ∧
            (a < blockCount B ∧ FrameAt B a) := (hT'.entry d hd16).and hT'.frame
      have ancestors : ∀ y g5 f5 m5 S5, y ≤ 16 → Keeps turnRegs g' g5 →
          Setup p q w R g5 m5 B T' S5 (k + 2) → SameAbove (k + 2) S' S5 →
          g5.get64 .r14 = BitVec.ofNat 64 o → g5.get64 .rbp = BitVec.ofNat 64 y →
          g5.get64 .r15 = qwordAt T' d &&& qwordAt T' 17 → L[i].slot < J →
          newestTo (UnlocksTo committee B V d) 16 = newestTo (UnlocksTo committee B V d) y →
          Runs ⟨stateOf s g5 f5 m5, (exe).addrOf (b + 45)⟩ := by
        intro y
        induction y with
        | zero =>
          intro g5 f5 m5 S5 _ hg5 h5 hS5 h145 hbp5 h155 hlt hnew
          have h16 : newestTo (UnlocksTo committee B V d) 16 = 16 := hnew
          have hval : (unlockLock committee B V J { L[i] with block := blockRoot B d }).block =
              rootF B := by
            rw [unlockLock_move (j := J)
              (show ({ L[i] with block := blockRoot B d } : AC.Lock).slot < J from hlt)]
            show unlockRoot committee B V (blockRoot B d) = rootF B
            rw [unlockRoot_block hw hdc, h16]
            exact ite_eq_right (Nat.lt_irrefl 16)
          refine label_step (hQ.code 45 _ rfl) (test_step (hQ.code 46 _ rfl) hbp5 fun f hz =>
            jz_step _ (hQ.code 47 _ rfl) (hQ.label _ 65 rfl) hz (fun _ => ?_)
              fun hne => absurd rfl hne)
          refine label_step (hQ.code 65 _ rfl) (mov_step (hQ.code 66 _ rfl) (reads_mem 98 h5.mem
            (by omega) h5.stateLe (addr_of h5.rdi rfl) rfl) ?_)
          exact store _ _ _ _ _ _ (hg5.set (by decide) _)
            (h5.keeps (l := [.rax]) (by keeps_set) (by decide)) hS5
            ((get64_set64_ne _ _ (by decide)).trans h145) (get64_set64_self _ _ _) hlive
            ((show (qwordAt B 98).toNat = rootF B from rfl).trans hval.symm)
        | succ y ihy =>
          intro g5 f5 m5 S5 hy hg5 h5 hS5 h145 hbp5 h155 hlt hnew
          have hS5l : S5.length = S'.length := hS5.1
          refine label_step (hQ.code 45 _ rfl) (test_step (hQ.code 46 _ rfl) hbp5 fun f hz =>
            jz_step _ (hQ.code 47 _ rfl) (hQ.label _ 65 rfl) hz (fun h0 => ?_) fun _ => ?_)
          · exact absurd (congrArg BitVec.toNat h0)
              (by rw [toNat_small (by omega)]; exact Nat.succ_ne_zero y)
          refine dec_step (hQ.code 48 _ rfl) (v := BitVec.ofNat 64 y)
            (by rw [hbp5, ← ofNat_succ y]; exact BitVec.add_sub_cancel _ _) fun f _ => ?_
          refine const_step (hQ.code 49 _ rfl) (c := 1#64) rfl (shlx_step (hQ.code 50 _ rfl)
            (x := 1#64) (k := y) (get64_set64_self _ _ _)
            ((congrArg BitVec.toNat ((get64_set64_ne _ _ (by decide)).trans
              (get64_set64_self _ _ _))).trans (toNat_small (by omega))) (by omega) ?_)
          refine regs_named fun g6 eg6 => ?_
          have hk6 : Keeps [.rbp, .rax] g5 g6 := by rw [eg6]; keeps_set
          have hbp6 : g6.get64 .rbp = BitVec.ofNat 64 y := by rw [eg6]; reg_read
          have hax6 : g6.get64 .rax = 1#64 <<< y := by rw [eg6]; reg_read
          clear eg6
          have h6 := h5.keeps hk6 (by decide)
          have hg6 := hg5.trans (hk6.mono (by decide))
          have h146 := (hk6 .r14 (by decide)).trans h145
          have h156 := (hk6 .r15 (by decide)).trans h155
          -- The block at `y` is not one the lock can move to.
          have again : ∀ g7 f7 m7 S7, Keeps turnRegs g' g7 →
              Setup p q w R g7 m7 B T' S7 (k + 2) → SameAbove (k + 2) S' S7 →
              g7.get64 .r14 = BitVec.ofNat 64 o → g7.get64 .rbp = BitVec.ofNat 64 y →
              g7.get64 .r15 = qwordAt T' d &&& qwordAt T' 17 →
              ¬ UnlocksTo committee B V d y →
              Runs ⟨stateOf s g7 f7 m7, (exe).addrOf (b + 45)⟩ :=
            fun g7 f7 m7 S7 hg7 h7 hS7 h147 hbp7 h157 hno =>
              ihy _ _ _ _ (by omega) hg7 h7 hS7 h147 hbp7 h157 hlt
                (hnew.trans (newestTo_miss hno))
          refine test_bits_step (hQ.code 51 _ rfl) (reads_reg h156) (reads_reg hax6) fun f hz =>
            jz_step _ (hQ.code 52 _ rfl) (hQ.label _ 45 rfl) hz (fun h0 => ?_) fun h0 => ?_
          · exact again _ _ _ _ hg6 h6 hS5 h146 hbp6 h156 fun hu =>
              (hbits.test (by omega)).1 h0 ⟨⟨hu.1, hdc, hu.2.1⟩, hu.1, hu.2.2.1⟩
          have hψ := Classical.not_not.1 (mt (hbits.test (i := y) (by omega)).2 h0)
          have hJ0 : J ≠ 0 := by omega
          have hVf := (hV hJ0).1.fits
          refine mov_step (hQ.code 53 _ rfl) (reads_reg hbp6) ?_
          refine call_viewOpponents (hQ.code 54 _ rfl) hO hY
            (h6.keeps (l := [.rdx]) (by keeps_set) (by decide)) hT' (hV' hJ0) (hS'' hJ0) hc
            (by omega : y ≤ 16) (get64_set64_self _ _ _) (by omega)
            fun g7 f7 m7 S7 hg7 h7 hS7 hax7 => ?_
          have hk7 : Keeps lockRegs g6 g7 :=
            ((Keeps.refl _ g6).set (r := .rdx) (by decide) _).trans hg7
          have hcnt : opponentsAt B V y ≤ 544 := by
            unfold opponentsAt
            have := countTo_le (fun i => FirstAt V i ∧ MultiAt V i) V.length
            have := countTo_le (OpposesAt B V y) V.length
            omega
          refine add_step (hQ.code 55 _ rfl) (v := BitVec.ofNat 64 (2 * opponentsAt B V y))
            (by rw [hax7]; exact ofNat_double _) fun f =>
            const_step (hQ.code 56 _ rfl) (c := BitVec.ofNat 64 committee) Int64.toBitVec_ofNat'
            (compare_step (hQ.code 57 _ rfl)
              (reads_reg (v := BitVec.ofNat 64 (2 * opponentsAt B V y))
                ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)))
              (reads_reg (v := BitVec.ofNat 64 committee) (get64_set64_self _ _ _))
              fun f _ hcf => jae_step _ (hQ.code 58 _ rfl) (hQ.label _ 45 rfl) hcf
                (fun hge2 => ?_) fun hlt2 => ?_)
          · rw [toNat_small (by omega), toNat_small hcm] at hge2
            exact again _ _ _ _
              (((hg6.trans (hk7.mono (by decide))).set (by decide) _).set (by decide) _)
              (h7.keeps (l := [.rax, .rcx]) (by keeps_set) (by decide)) (hS5.trans hS7)
              ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
                ((hk7 .r14 (by decide)).trans h146)))
              ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
                ((hk7 .rbp (by decide)).trans hbp6)))
              ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
                ((hk7 .r15 (by decide)).trans h156))) fun hu => hge2 hu.2.2.2
          rw [toNat_small (by omega), toNat_small hcm] at hlt2
          have hφ : UnlocksTo committee B V d y := ⟨hψ.1.1, hψ.1.2.2, hψ.2.2, hlt2⟩
          have hval : (unlockLock committee B V J { L[i] with block := blockRoot B d }).block =
              blockRoot B y := by
            rw [unlockLock_move (j := J)
              (show ({ L[i] with block := blockRoot B d } : AC.Lock).slot < J from hlt)]
            show unlockRoot committee B V (blockRoot B d) = blockRoot B y
            rw [unlockRoot_block hw hdc, hnew, newestTo_hit hφ]
            exact ite_eq_left (by omega)
          exact keep _ _ _ _ y
            (((hg6.trans (hk7.mono (by decide))).set (by decide) _).set (by decide) _)
            (h7.keeps (l := [.rax, .rcx]) (by keeps_set) (by decide)) (hS5.trans hS7)
            ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
              ((hk7 .r14 (by decide)).trans h146)))
            ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
              ((hk7 .rbp (by decide)).trans hbp6))) (by omega) hval
      -- The block the lock is on, and whether it moves.
      refine mov_step (hQ.code 36 _ rfl) (reads_reg hax4) (mov_step (hQ.code 37 _ rfl)
        (reads_reg ((get64_set64_ne _ _ (by decide)).trans ((hk4 .r13 (by decide)).trans h13)))
        (add_step (hQ.code 38 _ rfl) (v := BitVec.ofNat 64 (2 * i)) (ofNat_double i) fun f =>
        add_step (hQ.code 39 _ rfl) (v := BitVec.ofNat 64 (2 * (2 * i))) (ofNat_double _)
          fun f => ?_))
      refine regs_named fun g5 eg5 => ?_
      have hk5 : Keeps [.rbp, .r11] g4 g5 := by rw [eg5]; keeps_set
      have hbp5 : g5.get64 .rbp = BitVec.ofNat 64 d := by rw [eg5]; reg_read
      have h115 : g5.get64 .r11 = BitVec.ofNat 64 (4 * i) := by
        rw [eg5]; reg_read; congr 1; omega
      clear eg5
      have hg5 : Keeps turnRegs g' g5 := (hk4.mono (by decide)).trans (hk5.mono (by decide))
      have h5 := h4.keeps hk5 (by decide)
      have h145 := (hk5 .r14 (by decide)).trans h144
      refine compare_step (hQ.code 40 _ rfl) (reads_index (1112 + 4 * i) h5.table (by omega)
        h5.tableLe (addr_index (b := 1112) (i := 4 * i) h5.rsi h115 rfl) e2)
        (reads_reg ((hk5 .r12 (by decide)).trans ((hk4 .r12 (by decide)).trans h12)))
        fun f _ hcf => jae_step _ (hQ.code 41 _ rfl) (hQ.label _ 59 rfl) hcf (fun hge2 => ?_)
          fun hlt2 => ?_
      · rw [hsl, toNat_small hJlt] at hge2
        exact keep _ _ _ _ d hg5 h5 (hS3.trans hS4) h145 hbp5 (by omega)
          (congrArg AC.Lock.block (unlockLock_keep (committee := committee) (B := B) (V := V)
            (j := J) (l := { L[i] with block := blockRoot B d }) hge2))
      rw [hsl, toNat_small hJlt] at hlt2
      refine mov_step (hQ.code 42 _ rfl) (reads_index d h5.table (by omega) h5.tableLe
        (entry_addr h5.rsi hbp5) rfl) ?_
      refine and_step (hQ.code 43 _ rfl) (reads_mem 17 h5.table (by omega) h5.tableLe
        (addr_of h5.rsi rfl) rfl) (get64_set64_self _ _ _) fun f => ?_
      refine const_step (hQ.code 44 _ rfl) (c := BitVec.ofNat 64 16) rfl ?_
      exact ancestors 16 _ _ _ _ (Nat.le_refl _)
        (((hg5.set (by decide) _).set (by decide) _).set (by decide) _)
        (h5.keeps (l := [.r15, .rbp]) (by keeps_set) (by decide)) (hS3.trans hS4)
        ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
          ((get64_set64_ne _ _ (by decide)).trans h145))) (get64_set64_self _ _ _)
        ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) hlt2 rfl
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
  have hS6 : SameAbove (k + 8) S S6 :=
    ((((a1.trans (a2.mono (by omega))).trans (a3.mono (by omega))).trans
      (a4.mono (by omega))).trans (a5.mono (by omega))).trans (a6.mono (by omega))
  have sbx : qwordAt S6 (k + 7) = g.get64 .rbx :=
    (a6.2 _ (by omega)).trans ((a5.2 _ (by omega)).trans ((a4.2 _ (by omega)).trans
      ((a3.2 _ (by omega)).trans ((a2.2 _ (by omega)).trans q1))))
  have sbp : qwordAt S6 (k + 6) = g.get64 .rbp :=
    (a6.2 _ (by omega)).trans ((a5.2 _ (by omega)).trans ((a4.2 _ (by omega)).trans
      ((a3.2 _ (by omega)).trans q2)))
  have s12 : qwordAt S6 (k + 5) = g.get64 .r12 :=
    (a6.2 _ (by omega)).trans ((a5.2 _ (by omega)).trans ((a4.2 _ (by omega)).trans q3))
  have s13 : qwordAt S6 (k + 4) = g.get64 .r13 :=
    (a6.2 _ (by omega)).trans ((a5.2 _ (by omega)).trans q4)
  have s14 : qwordAt S6 (k + 3) = g.get64 .r14 := (a6.2 _ (by omega)).trans q5
  -- The slot below which a lock moves.
  have start : ∀ g7 f7, Keeps [.rbx, .r12] g6 g7 → g7.get64 .rbx = σ →
      g7.get64 .r12 = BitVec.ofNat 64 J →
      Runs ⟨stateOf s g7 f7 m6, (exe).addrOf (b + 15)⟩ := by
    intro g7 f7 hk7 hbx7 h127
    refine label_step (hQ.code 15 _ rfl) (clear_step (hQ.code 16 _ rfl) fun f =>
      clear_step (hQ.code 17 _ rfl) fun f => ?_)
    exact loop S6 hS6 sbx sbp s12 s13 s14 q6 L.length 0 0 _ _ _ _ _ (Nat.zero_add _)
      (Nat.le_refl 0)
      ((((hk6.mono (by decide)).trans (hk7.mono (by decide))).set (by decide) _).set
        (by decide) _)
      ((h6.keeps hk7 (by decide)).keeps (l := [.r13, .r14]) (by keeps_set) (by decide))
      (SameAbove.refl _ _)
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hbx7))
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h127))
      ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (get64_set64_self _ _ _)
      (Unlocking.start T)
  have hdx6 : g6.get64 .rdx = σ := (hk6 .rdx (by decide)).trans hr
  have hcx6 : g6.get64 .rcx = c := (hk6 .rcx (by decide)).trans hrc
  refine mov_step (hQ.code 7 _ rfl) (reads_reg hdx6) (clear_step (hQ.code 8 _ rfl) fun f =>
    test_step (hQ.code 9 _ rfl) (v := c)
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hcx6))
      fun f hz => jz_step _ (hQ.code 10 _ rfl) (hQ.label _ 15 rfl) hz (fun h0 => ?_)
        fun h0 => ?_)
  · refine start _ _ (by keeps_set) ((get64_set64_ne _ _ (by decide)).trans
      (get64_set64_self _ _ _)) ?_
    rw [get64_set64_self, ← hJ]
    unfold unlockSlot
    rw [ite_eq_left (.inl h0)]
  refine test_step (hQ.code 11 _ rfl) (v := σ)
    ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) fun f hz =>
    jz_step _ (hQ.code 12 _ rfl) (hQ.label _ 15 rfl) hz (fun h1 => ?_) fun h1 => ?_
  · refine start _ _ (by keeps_set) ((get64_set64_ne _ _ (by decide)).trans
      (get64_set64_self _ _ _)) ?_
    rw [get64_set64_self, ← hJ]
    unfold unlockSlot
    rw [ite_eq_left (.inr h1)]
  refine mov_step (hQ.code 13 _ rfl) (reads_reg (v := σ)
    ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)))
    (dec_step (hQ.code 14 _ rfl) (v := BitVec.ofNat 64 J) ?_ fun f _ => ?_)
  · rw [get64_set64_self, ← hJ]
    unfold unlockSlot
    rw [ite_eq_right (fun hh => hh.elim h0 h1)]
    exact pred_eq h1
  exact start _ _ (by keeps_set)
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))))
    (get64_set64_self _ _ _)

/-- A call of `.Lunlock`. -/
theorem call_unlock (n committee : Nat) (hcm : committee < 2 ^ 64) {i : Nat}
    (hd : P[i]? = some (callTo ".Lunlock")) (hQ : HasAt P (unlock committee) b)
    (hI : HasAt P blockIndex bi) (hA : HasAt P viableAncestor bv)
    (hO : HasAt P viewOpponents bo) (hY : HasAt P viewTally bt)
    (h : Setup p q w R g m B T S (k + 9)) (hT : IsTable B T) (hw : ParentsFirst (tree B))
    (hc : blockCount B ≤ 16) {L : List AC.Lock} (hL : LockTable T L) (hLl : L.length ≤ 18)
    (hV : ViewTable B T V) (hS : Sealed T V) {σ c : BitVec 64} (hr : g.get64 .rdx = σ)
    (hrc : g.get64 .rcx = c) (hk : 8 * (k + 9) ≤ S.length)
    (done : ∀ g' f' m' T' S', Keeps lockRegs g g' → Setup p q w R g' m' B T' S' (k + 9) →
      SameAbove (k + 9) S S' → LockTable T' (unlockedLocks n committee B V L c σ) →
      T'.length = T.length → (∀ j, j < 1110 → qwordAt T' j = qwordAt T j) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  call_sub _ hd (hQ.label _ 0 rfl) h hk fun m' S' h' hS' hra =>
    unlock_exec n committee hcm hQ hI hA hO hY h' hT hw hc hL hLl (fun _ => ⟨hV, hS⟩)
      ((get64_set64_ne _ _ (by decide)).trans hr) ((get64_set64_ne _ _ (by decide)).trans hrc)
      (by rw [hS'.1]; exact hk) hra fun g2 f2 m2 T2 S2 hg2 h2 hS2 hL2 hl2 hs2 =>
      done _ _ _ _ _ ((((Keeps.refl (.rsp :: lockRegs) g).set (by decide) _).trans hg2).restore
        (h2.rsp.trans h.rsp.symm)) h2 (hS'.trans (hS2.mono (Nat.le_succ _))) hL2 hl2 hs2

/-- A call of `.Lunlock` that moves no lock (`rcx` is 0): the lock table gets the live locks. The
view table is not read, so it can hold anything. -/
theorem call_liveLocks (n committee : Nat) (hcm : committee < 2 ^ 64) {i : Nat}
    (hd : P[i]? = some (callTo ".Lunlock")) (hQ : HasAt P (unlock committee) b)
    (hI : HasAt P blockIndex bi) (hA : HasAt P viableAncestor bv)
    (hO : HasAt P viewOpponents bo) (hY : HasAt P viewTally bt)
    (h : Setup p q w R g m B T S (k + 9)) (hT : IsTable B T) (hw : ParentsFirst (tree B))
    (hc : blockCount B ≤ 16) {L : List AC.Lock} (hL : LockTable T L) (hLl : L.length ≤ 18)
    {σ : BitVec 64} (hr : g.get64 .rdx = σ) (hrc : g.get64 .rcx = 0#64)
    (hk : 8 * (k + 9) ≤ S.length)
    (done : ∀ g' f' m' T' S', Keeps lockRegs g g' → Setup p q w R g' m' B T' S' (k + 9) →
      SameAbove (k + 9) S S' → LockTable T' (liveLocksValue (absValue n B) L σ.toNat) →
      T'.length = T.length → (∀ j, j < 1110 → qwordAt T' j = qwordAt T j) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  call_sub _ hd (hQ.label _ 0 rfl) h hk fun m' S' h' hS' hra =>
    unlock_exec (V := []) n committee hcm hQ hI hA hO hY h' hT hw hc hL hLl
      (fun h0 => absurd (show unlockSlot 0#64 σ = 0 from ite_eq_left (.inl rfl)) h0)
      ((get64_set64_ne _ _ (by decide)).trans hr) ((get64_set64_ne _ _ (by decide)).trans hrc)
      (by rw [hS'.1]; exact hk) hra fun g2 f2 m2 T2 S2 hg2 h2 hS2 hL2 hl2 hs2 =>
      done _ _ _ _ _ ((((Keeps.refl (.rsp :: lockRegs) g).set (by decide) _).trans hg2).restore
        (h2.rsp.trans h.rsp.symm)) h2 (hS'.trans (hS2.mono (Nat.le_succ _)))
        (by rw [← unlockedLocks_zero n committee B [] L σ]; exact hL2) hl2 hs2

end

end GoldilocksAsm
