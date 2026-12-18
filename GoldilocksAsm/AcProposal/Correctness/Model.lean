module

public import GoldilocksAsm.AcProposal.Executable
public import GoldilocksAsm.Common.Ac.Subroutines.ViewSpec
public import GoldilocksAsm.Common.PayloadArgument

/-! # The payload of a proposal, as the procedure writes it

The procedure of `ac_proposal` (`AcProposal/Program.lean`) writes the payload it returns with one
loop over the votes of the pool of the slot before: it finds each vote in the view table and writes
it with the support flag it has there. This file states what the loop writes on the quadwords of
the concrete state and of the view table (`payloadList`, `PayloadHolds`), gives the abstract value
of the quadwords written (`absPayloadOutput`), and proves that this abstract value is the view of
the whole pool (`payload_value`), and that the parent and the payload the procedure returns are
those `proposalValue` computes (`proposal_value`). The quadwords written also have an abstract value
as an AC payload argument (`payload_arg`), which the node handler of a tick passes on with the block
it proposes. Nothing here depends on the machine. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-! ## The abstract value of a payload -/

/-- The declared head votes that the quadwords of an AC payload stand for, each with whether it is
also in the support, in the order of the items. A vote whose `val` is not below `n` stands for
none. -/
def payloadVotes (n : Nat) (W : List UInt8) : List (AC.Vote n × Bool) :=
  (List.range (qwordAt W 0).toNat).filterMap fun k => declAt n W (1 + declQwords * k)

/-- The number of bytes of an AC payload. -/
def payloadBytes : Nat := 8 * payloadQwords

/-- The abstract value of the payload the procedure of `ac_proposal` writes, with the layout of an
AC payload argument: the declared head votes, and those of them with the support flag. -/
def absPayloadOutput (n : Nat) (W : List UInt8) : AC.Payload n :=
  ((payloadVotes n W).map Prod.fst, ((payloadVotes n W).filter Prod.snd).map Prod.fst)

/-! ## What the loop writes -/

/-- The index of the first vote of a view table with the `val` `v` and the `head` `h`; the number of
the votes when there is none. -/
def viewIdx (V : List ViewVote) (v h : BitVec 64) : Nat :=
  V.findIdx fun x => decide (x.1 = v ∧ x.2.1 = h)

/-- The vote the loop writes for the vote `i` of the pool of the slot before: its `val`, its `head`
and the support flag of its vote of the view table; none for a `val` that is not below `n`. -/
def payloadItem (n : Nat) (B : List UInt8) (V : List ViewVote) (i : Nat) : Option ViewVote :=
  if (qwordAt B (788681 + 3 * i)).toNat < n then
    some (qwordAt B (788681 + 3 * i), qwordAt B (788682 + 3 * i),
      (voteAt V (viewIdx V (qwordAt B (788681 + 3 * i)) (qwordAt B (788682 + 3 * i)))).2.2)
  else none

/-- The votes the loop has written after the first `N` votes of the pool. -/
def payloadItems (n : Nat) (B : List UInt8) (V : List ViewVote) (N : Nat) : List ViewVote :=
  (List.range N).filterMap (payloadItem n B V)

/-- The votes of the payload the procedure writes at the slot `σ`: none in the slot 0. -/
def payloadList (n : Nat) (B : List UInt8) (V : List ViewVote) (σ : BitVec 64) : List ViewVote :=
  if σ = 0#64 then [] else payloadItems n B V (qwordAt B 788680).toNat

/-- The payload `W'` holds the votes `L`, each of the slot `j`, where `W` was: the number of votes,
then the votes, and the quadwords after them as they were. -/
structure PayloadHolds (L : List ViewVote) (j : BitVec 64) (W W' : List UInt8) : Prop where
  length : W'.length = W.length
  count : qwordAt W' 0 = BitVec.ofNat 64 L.length
  val : ∀ k, k < L.length → qwordAt W' (1 + 4 * k) = (voteAt L k).1
  slot : ∀ k, k < L.length → qwordAt W' (2 + 4 * k) = j
  head : ∀ k, k < L.length → qwordAt W' (3 + 4 * k) = (voteAt L k).2.1
  flag : ∀ k, k < L.length →
    qwordAt W' (4 + 4 * k) = if (voteAt L k).2.2 then 1#64 else 0#64
  rest : ∀ x, 1 + 4 * L.length ≤ x → qwordAt W' x = qwordAt W x

theorem qwordAt_setQword {B : List UInt8} {j : Nat} (v : BitVec 64) (h : 8 * j + 8 ≤ B.length)
    (y : Nat) : qwordAt (setQword B j v) y = if y = j then v else qwordAt B y := by
  by_cases e : y = j
  · rw [ite_eq_left e, e]; exact qwordAt_setQword_self _ h
  · rw [ite_eq_right e]; exact qwordAt_setQword_ne _ h e

/-- The payload with no vote. -/
theorem PayloadHolds.nil {j : BitVec 64} {W : List UInt8} (hl : 8 ≤ W.length) :
    PayloadHolds [] j W (setQword W 0 0#64) where
  length := length_setQword _ (by omega)
  count := qwordAt_setQword_self _ (by omega)
  val := fun k hk => absurd hk (Nat.not_lt_zero _)
  slot := fun k hk => absurd hk (Nat.not_lt_zero _)
  head := fun k hk => absurd hk (Nat.not_lt_zero _)
  flag := fun k hk => absurd hk (Nat.not_lt_zero _)
  rest := fun x hx => qwordAt_setQword_ne _ (by omega) (by
    have : 1 ≤ x := hx
    omega)

/-- One vote more: its four quadwords after the votes, then the number of votes. -/
theorem PayloadHolds.push {L : List ViewVote} {j : BitVec 64} {W W' : List UInt8}
    (h : PayloadHolds L j W W') (x : ViewVote) (hl : 8 * (4 + 4 * L.length) + 8 ≤ W.length) :
    PayloadHolds (L ++ [x]) j W
      (setQword (setQword (setQword (setQword (setQword W' (1 + 4 * L.length) x.1)
        (2 + 4 * L.length) j) (3 + 4 * L.length) x.2.1) (4 + 4 * L.length)
        (if x.2.2 then 1#64 else 0#64)) 0 (BitVec.ofNat 64 (L.length + 1))) := by
  have l0 := h.length
  have q1 := qwordAt_setQword (B := W') (j := 1 + 4 * L.length) x.1 (by omega)
  have l1 := (length_setQword (B := W') (j := 1 + 4 * L.length) x.1 (by omega)).trans l0
  generalize setQword W' (1 + 4 * L.length) x.1 = W1 at q1 l1 ⊢
  have q2 := qwordAt_setQword (B := W1) (j := 2 + 4 * L.length) j (by omega)
  have l2 := (length_setQword (B := W1) (j := 2 + 4 * L.length) j (by omega)).trans l1
  generalize setQword W1 (2 + 4 * L.length) j = W2 at q2 l2 ⊢
  have q3 := qwordAt_setQword (B := W2) (j := 3 + 4 * L.length) x.2.1 (by omega)
  have l3 := (length_setQword (B := W2) (j := 3 + 4 * L.length) x.2.1 (by omega)).trans l2
  generalize setQword W2 (3 + 4 * L.length) x.2.1 = W3 at q3 l3 ⊢
  have q4 := qwordAt_setQword (B := W3) (j := 4 + 4 * L.length)
    (if x.2.2 then 1#64 else 0#64) (by omega)
  have l4 := (length_setQword (B := W3) (j := 4 + 4 * L.length)
    (if x.2.2 then 1#64 else 0#64) (by omega)).trans l3
  generalize setQword W3 (4 + 4 * L.length) (if x.2.2 then 1#64 else 0#64) = W4 at q4 l4 ⊢
  have q5 := qwordAt_setQword (B := W4) (j := 0) (BitVec.ofNat 64 (L.length + 1)) (by omega)
  have l5 := (length_setQword (B := W4) (j := 0) (BitVec.ofNat 64 (L.length + 1))
    (by omega)).trans l4
  generalize setQword W4 0 (BitVec.ofNat 64 (L.length + 1)) = W5 at q5 l5 ⊢
  have hlen : (L ++ [x]).length = L.length + 1 := by rw [List.length_append]; rfl
  have old : ∀ y, y ≠ 0 → y < 1 + 4 * L.length → qwordAt W5 y = qwordAt W' y := fun y h0 hy => by
    rw [q5, ite_eq_right h0, q4, ite_eq_right (by omega), q3, ite_eq_right (by omega), q2,
      ite_eq_right (by omega), q1, ite_eq_right (by omega)]
  refine ⟨l5, by rw [q5, ite_eq_left rfl, hlen], fun k hk => ?_, fun k hk => ?_, fun k hk => ?_,
    fun k hk => ?_, fun y hy => ?_⟩
  · rw [hlen] at hk
    by_cases e : k = L.length
    · rw [e, voteAt_append_self, q5, ite_eq_right (by omega), q4, ite_eq_right (by omega), q3,
        ite_eq_right (by omega), q2, ite_eq_right (by omega), q1, ite_eq_left rfl]
    · rw [voteAt_append_left (by omega), old _ (by omega) (by omega)]
      exact h.val k (by omega)
  · rw [hlen] at hk
    by_cases e : k = L.length
    · rw [e, q5, ite_eq_right (by omega), q4, ite_eq_right (by omega), q3, ite_eq_right (by omega),
        q2, ite_eq_left rfl]
    · rw [old _ (by omega) (by omega)]
      exact h.slot k (by omega)
  · rw [hlen] at hk
    by_cases e : k = L.length
    · rw [e, voteAt_append_self, q5, ite_eq_right (by omega), q4, ite_eq_right (by omega), q3,
        ite_eq_left rfl]
    · rw [voteAt_append_left (by omega), old _ (by omega) (by omega)]
      exact h.head k (by omega)
  · rw [hlen] at hk
    by_cases e : k = L.length
    · rw [e, voteAt_append_self, q5, ite_eq_right (by omega), q4, ite_eq_left rfl]
    · rw [voteAt_append_left (by omega), old _ (by omega) (by omega)]
      exact h.flag k (by omega)
  · rw [hlen] at hy
    rw [q5, ite_eq_right (by omega), q4, ite_eq_right (by omega), q3, ite_eq_right (by omega), q2,
      ite_eq_right (by omega), q1, ite_eq_right (by omega)]
    exact h.rest y (by omega)

theorem payloadItems_succ (n : Nat) (B : List UInt8) (V : List ViewVote) (N : Nat) :
    payloadItems n B V (N + 1) =
      payloadItems n B V N ++ (payloadItem n B V N).toList := by
  unfold payloadItems
  rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  cases payloadItem n B V N <;> rfl

theorem length_payloadItems (n : Nat) (B : List UInt8) (V : List ViewVote) (N : Nat) :
    (payloadItems n B V N).length ≤ N := by
  unfold payloadItems
  exact (List.length_filterMap_le _ _).trans (by rw [List.length_range])

/-! ## The search in the view table -/

theorem viewIdx_spec {V : List ViewVote} {v h : BitVec 64} (hi : viewIdx V v h < V.length) :
    (voteAt V (viewIdx V v h)).1 = v ∧ (voteAt V (viewIdx V v h)).2.1 = h := by
  rw [voteAt_eq hi]
  have := List.findIdx_getElem (w := hi)
  exact of_decide_eq_true this

theorem viewIdx_before {V : List ViewVote} {v h : BitVec 64} {j : Nat} (hj : j < viewIdx V v h) :
    ¬ ((voteAt V j).1 = v ∧ (voteAt V j).2.1 = h) := by
  have hl : j < V.length := Nat.lt_of_lt_of_le hj List.findIdx_le_length
  rw [voteAt_eq hl]
  have := List.not_of_lt_findIdx hj
  exact fun hc => absurd (decide_eq_true hc) (by rw [this]; exact Bool.false_ne_true)

theorem viewIdx_lt {V : List ViewVote} {v h : BitVec 64} {j : Nat} (hj : j < V.length)
    (hv : (voteAt V j).1 = v) (hh : (voteAt V j).2.1 = h) : viewIdx V v h < V.length := by
  refine List.findIdx_lt_length_of_exists ⟨V[j], List.getElem_mem hj, ?_⟩
  rw [voteAt_eq hj] at hv hh
  exact decide_eq_true ⟨hv, hh⟩

/-! ## The votes of the pool, by their quadwords -/

section
variable {n : Nat} {B : List UInt8}

/-- The vote `i` of the pool of the slot before, read as a vote of the slot `S` with the time it
was accepted. -/
def poolItem (n : Nat) (B : List UInt8) (S i : Nat) : Option (AC.Vote n × Time) :=
  if h : (qwordAt B (788681 + 3 * i)).toNat < n then
    some (⟨⟨(qwordAt B (788681 + 3 * i)).toNat, h⟩, S, (qwordAt B (788682 + 3 * i)).toNat⟩,
      ((qwordAt B (788683 + 3 * i)).toNat : Int))
  else none

theorem poolVotes_items (n : Nat) (B : List UInt8) (S : Nat) :
    poolVotes n B 0 S = (List.range (qwordAt B 788680).toNat).filterMap (poolItem n B S) := by
  have e0 : poolAt 0 = 788680 := rfl
  have ev : voteQwords = 3 := rfl
  unfold poolVotes
  rw [e0]
  congr 1
  funext i
  unfold poolItem
  rw [show 788680 + 1 + voteQwords * i = 788681 + 3 * i by rw [ev],
    show 788681 + 3 * i + 1 = 788682 + 3 * i by omega,
    show 788681 + 3 * i + 2 = 788683 + 3 * i by omega]

/-- A pool gives a time for each of its votes. -/
private theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {E : List (α × β)} {y : α × β}, y ∈ E → ∃ t, E.lookup y.1 = some t
  | (a, b) :: E, y, hy => by
    by_cases e : y.1 = a
    · exact ⟨b, by rw [e, List.lookup_cons_self]⟩
    · rcases List.mem_cons.1 hy with h | h
      · exact absurd (by rw [h]) e
      · obtain ⟨t, ht⟩ := lookup_mem h
        exact ⟨t, by
          rw [List.lookup_cons, show (y.1 == a) = false from beq_false_of_ne e]; exact ht⟩

/-- A vote of the pool is a vote of the view with no cutoff. -/
theorem pool_mem_view {y : AC.Vote n × Time} {v : AbsNodeValue n}
    {E : List (AC.Vote n × Time)} (hy : y ∈ E) : y.1 ∈ (voteViewValue v E ⊤).1 := by
  unfold voteViewValue
  refine List.mem_filter.2 ⟨List.mem_map.2 ⟨y, hy, rfl⟩, decide_eq_true ?_⟩
  unfold voteStampValue
  obtain ⟨t, ht⟩ := lookup_mem hy
  rw [ht]
  exact WithBot.coe_lt_coe.2 (WithTop.coe_lt_top _)

/-- The view of a pool with no cutoff has all the votes of the pool, and its support is a part of
them. -/
theorem view_whole_fst (v : AbsNodeValue n) (E : List (AC.Vote n × Time)) :
    (voteViewValue v E ⊤).1 = E.map Prod.fst := by
  have h : ∀ x ∈ E.map Prod.fst, x ∈ (voteViewValue v E ⊤).1 := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact pool_mem_view hy
  show (E.map Prod.fst).filter _ = _
  exact List.filter_eq_self.2 fun x hx => (List.mem_filter.1 (h x hx)).2

end

/-! ## The abstract value of what is written -/

/-- The declared head votes of a payload that holds the votes `L`. -/
private theorem filterMap_range' {α : Type} (F : Nat → Option α) (G : ViewVote → Option α) :
    ∀ (L : List ViewVote) (c : Nat), (∀ k, k < L.length → F (c + k) = G (voteAt L k)) →
      (List.range' c L.length).filterMap F = L.filterMap G
  | [], _, _ => rfl
  | x :: L, c, h => by
    have h0 : F c = G x := h 0 (Nat.succ_pos _)
    have ht := filterMap_range' F G L (c + 1) fun k hk => by
      have := h (k + 1) (Nat.succ_lt_succ hk)
      rw [show c + 1 + k = c + (k + 1) by omega]
      exact this
    rw [List.length_cons, List.range'_succ, List.filterMap_cons, List.filterMap_cons, h0, ht]

/-- The vote of the slot `S` a written vote stands for, with its flag. -/
private def declOf (n S : Nat) (x : ViewVote) : Option (AC.Vote n × Bool) :=
  if h : x.1.toNat < n then some (⟨⟨x.1.toNat, h⟩, S, x.2.1.toNat⟩, x.2.2) else none

private theorem payloadVotes_written {n : Nat} {L : List ViewVote} {j : BitVec 64}
    {W W' : List UInt8} (hW : PayloadHolds L j W W') (hL : L.length < 2 ^ 64) :
    payloadVotes n W' = L.filterMap (declOf n j.toNat) := by
  unfold payloadVotes
  rw [hW.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL, List.range_eq_range']
  refine filterMap_range' _ _ L 0 fun k hk => ?_
  have ed : declQwords = 4 := rfl
  unfold declAt declOf
  rw [Nat.zero_add, ed, show 1 + 4 * k + 1 = 2 + 4 * k by omega,
    show 1 + 4 * k + 2 = 3 + 4 * k by omega, show 1 + 4 * k + 3 = 4 + 4 * k by omega,
    hW.val k hk, hW.slot k hk, hW.head k hk, hW.flag k hk]
  have hf : decide ((if (voteAt L k).2.2 then (1#64 : BitVec 64) else 0#64) ≠ 0#64) =
      (voteAt L k).2.2 := by
    cases (voteAt L k).2.2 <;> decide
  rw [hf]

/-- A vote the loop writes has its `val` below `n`, and the support flag of the first vote of the
view table with its `val` and its `head`. -/
private theorem mem_payloadList {n : Nat} {B : List UInt8} {V : List ViewVote} {σ : BitVec 64}
    {u : ViewVote} (h : u ∈ payloadList n B V σ) :
    u.1.toNat < n ∧ u.2.2 = (voteAt V (viewIdx V u.1 u.2.1)).2.2 := by
  unfold payloadList at h
  split at h
  · exact nomatch h
  · obtain ⟨i, -, hi⟩ := List.mem_filterMap.1 h
    unfold payloadItem at hi
    split at hi
    · next hlt =>
      rw [← Option.some.inj hi]
      exact ⟨hlt, rfl⟩
    · exact nomatch hi

/-- **The payload the procedure writes, as an AC payload argument.** A payload that holds the votes
of `payloadList`, for a pool of at most sixteen votes, has an abstract value as an AC payload
argument: its declared head votes with their support flags (`payloadVotes`). A vote has one flag
there, whichever of its items is read. -/
theorem payload_arg {n : Nat} {B W W' : List UInt8} {V : List ViewVote} {σ : BitVec 64}
    (hN : (qwordAt B 788680).toNat ≤ 16)
    (hW : PayloadHolds (payloadList n B V σ) (σ - 1#64) W W') :
    absPayloadArg n W' = some (payloadVotes n W') ∧
      ∀ (x : AC.Vote n) (b b' : Bool), (x, b) ∈ payloadVotes n W' → (x, b') ∈ payloadVotes n W' →
        b = b' := by
  have hlen : (payloadList n B V σ).length ≤ 16 := by
    unfold payloadList
    split
    · exact Nat.zero_le _
    · exact Nat.le_trans (length_payloadItems n B V _) hN
  have hL : (payloadList n B V σ).length < 2 ^ 64 := Nat.lt_of_le_of_lt hlen (by decide)
  have hcount : payloadCount W' = (payloadList n B V σ).length := by
    show (qwordAt W' 0).toNat = _
    rw [hW.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL]
  refine ⟨?_, fun x b b' h1 h2 => ?_⟩
  · unfold absPayloadArg
    refine (ite_eq_left ⟨by rw [hcount]; exact hlen, fun k hk => ?_⟩).trans rfl
    rw [hcount] at hk
    have ed : declQwords = 4 := rfl
    rw [ed, hW.val k hk, voteAt_eq hk]
    exact (mem_payloadList (List.getElem_mem hk)).1
  · rw [payloadVotes_written hW hL] at h1 h2
    obtain ⟨u, hu, e⟩ := List.mem_filterMap.1 h1
    obtain ⟨u', hu', e'⟩ := List.mem_filterMap.1 h2
    unfold declOf at e e'
    split at e
    swap
    · exact nomatch e
    split at e'
    swap
    · exact nomatch e'
    have e1 := Option.some.inj e
    have e2 := Option.some.inj e'
    have ex := (congrArg Prod.fst e1).trans (congrArg Prod.fst e2).symm
    have hv : u.1 = u'.1 := BitVec.eq_of_toNat_eq (congrArg (fun y : AC.Vote n => y.val.val) ex)
    have hh : u.2.1 = u'.2.1 := BitVec.eq_of_toNat_eq (congrArg (fun y : AC.Vote n => y.head) ex)
    have hb : u.2.2 = b := congrArg Prod.snd e1
    have hb' : u'.2.2 = b' := congrArg Prod.snd e2
    rw [← hb, ← hb', (mem_payloadList hu).2, (mem_payloadList hu').2, hv, hh]

/-- **The payload the procedure writes is the view of the whole pool.** For a concrete state `B`
whose current slot is the slot `σ` of the call, and votes `V` of a view table that stand for the
view of the whole pool of the slot before: a payload that holds the votes of `payloadList`, each of
the slot `σ − 1`, has that view as its abstract value. -/
theorem payload_value {n : Nat} {B W W' : List UInt8} {V : List ViewVote} {σ : BitVec 64}
    (hσ : σ.toNat = currentSlot B)
    (hV : ViewOf n B ((currentSlot B : Int) - 1) V
      (voteViewValue (absNodeValue n B)
        (if currentSlot B = 0 then [] else (absNodeValue n B).poolBefore) ⊤))
    (hW : PayloadHolds (payloadList n B V σ) (σ - 1#64) W W') :
    absPayloadOutput n W' = voteViewValue (absNodeValue n B)
      (if currentSlot B = 0 then [] else (absNodeValue n B).poolBefore) ⊤ := by
  by_cases h0 : σ = 0#64
  · have hs : currentSlot B = 0 := by rw [← hσ, h0]; rfl
    have hL : payloadList n B V σ = [] := by unfold payloadList; rw [ite_eq_left h0]
    rw [hL] at hW
    have hp : payloadVotes n W' = [] := by
      unfold payloadVotes
      rw [hW.count]
      rfl
    unfold absPayloadOutput
    rw [hp, ite_eq_left hs]
    rfl
  have hs : currentSlot B ≠ 0 := fun e => h0 (BitVec.eq_of_toNat_eq (by rw [hσ, e]; rfl))
  have hL : payloadList n B V σ = payloadItems n B V (qwordAt B 788680).toNat := by
    unfold payloadList; rw [ite_eq_right h0]
  rw [hL] at hW
  rw [ite_eq_right hs] at hV ⊢
  generalize hP : voteViewValue (absNodeValue n B) (absNodeValue n B).poolBefore ⊤ = P at hV
  have hσ1 : (σ - 1#64).toNat = currentSlot B - 1 := by
    have h1 : 1 ≤ σ.toNat := by omega
    rw [BitVec.toNat_sub_of_le (by show (1#64 : BitVec 64).toNat ≤ σ.toNat; exact h1), hσ]
    rfl
  have hpb : (absNodeValue n B).poolBefore =
      (List.range (qwordAt B 788680).toNat).filterMap (poolItem n B (currentSlot B - 1)) :=
    poolVotes_items n B _
  have hlen : (payloadItems n B V (qwordAt B 788680).toNat).length < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (length_payloadItems _ _ _ _) (qwordAt B 788680).isLt
  -- The votes written, as the votes of the pool with the flag of each.
  have hvotes : payloadVotes n W' = (absNodeValue n B).poolBefore.map fun y =>
      (y.1, decide (y.1 ∈ P.2)) := by
    rw [payloadVotes_written hW hlen, hσ1, hpb, List.map_filterMap]
    unfold payloadItems
    rw [List.filterMap_filterMap]
    refine List.filterMap_congr fun i hi => ?_
    have hi' := List.mem_range.1 hi
    unfold payloadItem poolItem
    by_cases hn : (qwordAt B (788681 + 3 * i)).toNat < n
    · rw [ite_eq_left hn, dite_eq_left hn]
      show declOf n (currentSlot B - 1) _ = _
      unfold declOf
      rw [dite_eq_left hn]
      show some _ = some _
      refine congrArg some (Prod.ext rfl ?_)
      -- The flag of the vote of the view table says whether the vote is in the support.
      generalize hx : (⟨⟨(qwordAt B (788681 + 3 * i)).toNat, hn⟩, currentSlot B - 1,
        (qwordAt B (788682 + 3 * i)).toNat⟩ : AC.Vote n) = x
      have hxm : x ∈ P.1 := by
        rw [← hP, ← hx]
        refine pool_mem_view (y := (_, ((qwordAt B (788683 + 3 * i)).toNat : Int)))
          ?_
        rw [hpb]
        exact List.mem_filterMap.2 ⟨i, hi, by unfold poolItem; rw [dite_eq_left hn]⟩
      obtain ⟨hsl, j, hj, hjv, hjh⟩ := (hV.votes x).1 hxm
      have hxv : x.val.val = (qwordAt B (788681 + 3 * i)).toNat := by rw [← hx]
      have hxh : x.head = (qwordAt B (788682 + 3 * i)).toNat := by rw [← hx]
      have hlt := viewIdx_lt hj (BitVec.eq_of_toNat_eq (hjv.trans hxv))
        (BitVec.eq_of_toNat_eq (hjh.trans hxh))
      obtain ⟨e1, e2⟩ := viewIdx_spec hlt
      show (voteAt V (viewIdx V _ _)).2.2 = decide (x ∈ P.2)
      generalize viewIdx V (qwordAt B (788681 + 3 * i)) (qwordAt B (788682 + 3 * i)) = j0
        at hlt e1 e2
      have hv0 : (voteAt V j0).1.toNat = x.val.val := by rw [e1, hxv]
      have hh0 : (voteAt V j0).2.1.toNat = x.head := by rw [e2, hxh]
      by_cases hf : (voteAt V j0).2.2 = true
      · rw [hf]
        exact (decide_eq_true ((hV.support x).2 ⟨hsl, j0, hlt, hv0, hh0, hf⟩)).symm
      · rw [Bool.not_eq_true] at hf
        rw [hf]
        refine (decide_eq_false fun hx2 => ?_).symm
        obtain ⟨-, j', hj', hv', hh', hf'⟩ := (hV.support x).1 hx2
        have := hV.distinct j' j0 hj' hlt (BitVec.eq_of_toNat_eq (hv'.trans hv0.symm))
          (BitVec.eq_of_toNat_eq (hh'.trans hh0.symm))
        rw [this, hf] at hf'
        exact nomatch hf'
    · rw [ite_eq_right hn, dite_eq_right hn]
      rfl
  have h1 : P.1 = (absNodeValue n B).poolBefore.map Prod.fst := by
    rw [← hP]; exact view_whole_fst _ _
  have h2 : P.2 = P.1.filter fun x => decide (x ∈ P.2) := by
    have hsub : ∀ x ∈ P.2, x ∈ P.1 := fun x hx => by
      rw [← hP] at hx ⊢
      exact (List.mem_filter.1 hx).1
    have hq : P.2 = P.1.filter fun x =>
        decide (resolutionValue (absNodeValue n B) (absNodeValue n B).poolBefore x < ⊤) := by
      rw [← hP]; rfl
    refine hq.trans (List.filter_congr fun x hx => ?_)
    by_cases hr : resolutionValue (absNodeValue n B) (absNodeValue n B).poolBefore x < ⊤
    · rw [decide_eq_true hr]
      exact (decide_eq_true (by rw [hq]; exact List.mem_filter.2 ⟨hx, decide_eq_true hr⟩)).symm
    · rw [decide_eq_false hr]
      refine (decide_eq_false fun hx2 => hr ?_).symm
      rw [hq] at hx2
      exact of_decide_eq_true (List.mem_filter.1 hx2).2
  unfold absPayloadOutput
  rw [hvotes]
  refine Prod.ext ?_ ?_
  · show List.map Prod.fst (List.map _ _) = P.1
    rw [List.map_map, h1]
    rfl
  · show List.map Prod.fst (List.filter Prod.snd (List.map _ _)) = P.2
    refine Eq.trans ?_ h2.symm
    rw [h1, List.filter_map, List.map_map, List.filter_map]
    rfl

/-- **Each vote of the pool is in the view table.** For a concrete state whose current slot is not
0 and votes `V` of a view table that stand for the view of the whole pool of the slot before, the
search of the loop for the vote `i` of the pool ends at a vote of the table. -/
theorem payload_found {n : Nat} {B : List UInt8} {V : List ViewVote}
    (hs : currentSlot B ≠ 0)
    (hV : ViewOf n B ((currentSlot B : Int) - 1) V
      (voteViewValue (absNodeValue n B)
        (if currentSlot B = 0 then [] else (absNodeValue n B).poolBefore) ⊤))
    {i : Nat} (hi : i < (qwordAt B 788680).toNat) (hn : (qwordAt B (788681 + 3 * i)).toNat < n) :
    viewIdx V (qwordAt B (788681 + 3 * i)) (qwordAt B (788682 + 3 * i)) < V.length := by
  rw [ite_eq_right hs] at hV
  have hpb : (absNodeValue n B).poolBefore =
      (List.range (qwordAt B 788680).toNat).filterMap (poolItem n B (currentSlot B - 1)) :=
    poolVotes_items n B _
  have hxm := pool_mem_view (v := absNodeValue n B) (E := (absNodeValue n B).poolBefore)
    (y := ((⟨⟨(qwordAt B (788681 + 3 * i)).toNat, hn⟩, currentSlot B - 1,
      (qwordAt B (788682 + 3 * i)).toNat⟩ : AC.Vote n), ((qwordAt B (788683 + 3 * i)).toNat : Int)))
    (by
      rw [hpb]
      exact List.mem_filterMap.2 ⟨i, List.mem_range.2 hi, by
        unfold poolItem; rw [dite_eq_left hn]⟩)
  obtain ⟨-, j, hj, hjv, hjh⟩ := (hV.votes _).1 hxm
  exact viewIdx_lt hj (BitVec.eq_of_toNat_eq hjv) (BitVec.eq_of_toNat_eq hjh)

/-- **The parent and the payload of a proposal, as the procedure returns them.** For a concrete
state `B` that satisfies the representation invariant, has a block with the root of `F`, and whose
current slot is the slot `σ` of the call: with the votes `poolViewValue` of the whole pool in the
view table, the root of the block at the end of the walk through the viable tree `c` from the
anchor `d` of the locks unlocked against that view, and a payload that holds the votes of
`payloadList`, are the parent and the payload `proposalValue` computes. -/
theorem proposal_value (sp : AC.ACParams) {B W W' : List UInt8} {σ rdx c : BitVec 64} {d : Nat}
    (hI : InvNode sp.n B) (hslot : σ.toNat = currentSlot B)
    (hF : ∃ i, i < blockCount B ∧ blockRoot B i = rootF B) (hcv : BlockSet B c (ViableAt B))
    (hanc : IsAnchor sp.n B (unlockedLocks sp.n sp.committeeSize B
      (poolViewValue sp.n B σ 0#64 0#64 3#64) (lockItems B) 1#64 σ) σ.toNat d)
    (hrdx : rdx = qwordAt B (102 + 49167 *
      headIndex B (poolViewValue sp.n B σ 0#64 0#64 3#64) c σ d))
    (hwr : PayloadHolds (payloadList sp.n B (poolViewValue sp.n B σ 0#64 0#64 3#64) σ) (σ - 1#64)
      W W') :
    proposalValue sp (absNodeValue sp.n B) σ.toNat = (rdx.toNat, absPayloadOutput sp.n W') := by
  have hw := hI.sigma.parentsFirst
  have hc := hI.sigma.blockCount_le
  have hview := poolView_whole (n := sp.n) (c₁ := 0#64) (c₂ := 0#64) hw hc hslot
  have hpay := payload_value hslot hview hwr
  rw [← hslot] at hview hpay
  generalize poolViewValue sp.n B σ 0#64 0#64 3#64 = V at hview hanc hrdx
  rw [ViewOf.unlocked (sp := sp) hview hw hc (c := 1#64) (σ := σ) (by decide) rfl (lockItems B)]
    at hanc
  obtain ⟨hd, ha⟩ : d < blockCount B ∧ blockRoot B d = anchorValue (absValue sp.n B)
      (unlockValue sp (absNodeValue sp.n B) (lockItems B) σ.toNat ((σ.toNat : Int) - 1)
        (voteViewValue (absNodeValue sp.n B)
          (if σ.toNat = 0 then [] else (absNodeValue sp.n B).poolBefore) ⊤)) σ.toNat := by
    rcases hanc with h | ⟨-, -, h3⟩
    · exact h
    · obtain ⟨i, hi, e⟩ := hF
      exact absurd e (h3 i hi)
  have hhead := ViewOf.head hview hw hc hcv (s := σ.toNat) rfl hd ha.symm
  exact Prod.ext (hhead.trans (by rw [hrdx]; rfl)) hpay.symm

end GoldilocksAsm
