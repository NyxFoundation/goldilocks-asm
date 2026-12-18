module

public import GoldilocksAsm.Common.Ac.Subroutines.Views
public import GoldilocksAsm.Common.Ac.Head

/-! # The subroutine that walks to a head

The execution of `.Lhead` (`Common/Ac/Program.lean`) in kraken's semantics, in any program that has
it: it runs from its first directive to the return address on the stack, writes no memory but the
stack, and returns the index `headIndex` names, by the indices of the blocks and the counts of the
view table (`Common/Ac/Subroutines/ViewTable.lean`). The walk by indices is the walk by roots
(`ghostValue`, `Common/Ac/Head.lean`) for a head score and children that agree with those of the
indices; that the counts of a view table are the head score of the abstract values is in
`Common/Ac/Subroutines/ViewSpec.lean`. Nothing in this file defines how an instruction executes. -/

public section

namespace GoldilocksAsm

open Kraken (WellFormedLayout)
open Std.ExtHashMap

/-! ## What the subroutine computes -/

/-- The head score of the block at index `a`, as `.Lhead` counts it: the votes that count as its
supporters (`.LviewSupporters`), and the validators with two votes (`.LviewTally`). -/
@[expose] def scoreAt (B : List UInt8) (V : List ViewVote) (a : Nat) : Nat :=
  countTo (SupportsAt B V a) V.length + countTo (fun i => FirstAt V i ∧ MultiAt V i) V.length

instance (B : List UInt8) (a : Nat) : Decidable (HeadAt B a) := by
  unfold HeadAt; infer_instance

/-- The block at index `a` is a child the walk at the block at index `x` can go to: a block of the
set `c` with a parent whose root is that of the block at `x`, and eligible in the slot `σ`. It is
eligible when the block at `x` is not a viable head, or it is a block of the tree of the frame of
the slot `σ`, or twice its head score is above the number of the validators with a vote. The
quadwords of the block at index `a` start at `102 + 49167 * a`: its root, whether it has a parent,
and the root of the parent; its slot is the quadword `786774 + 117 * a`. -/
@[expose] def ChildAt (B : List UInt8) (V : List ViewVote) (c σ : BitVec 64) (x a : Nat) : Prop :=
  c.getLsbD a = true ∧ qwordAt B (103 + 49167 * a) ≠ 0#64 ∧
    qwordAt B (104 + 49167 * a) = qwordAt B (102 + 49167 * x) ∧
    (¬ (x < blockCount B ∧ HeadAt B x) ∨
      ((a < blockCount B ∧ FrameAt B a) ∧ qwordAt B (786774 + 117 * a) = σ) ∨
      countTo (FirstAt V) V.length < 2 * scoreAt B V a)

-- The quadwords of a block and of its metadata that `ChildAt` reads.
example (a : Nat) : blockAt a = 102 + 49167 * a ∧ metaAt a = 786774 + 117 * a := ⟨rfl, rfl⟩

instance (B : List UInt8) (V : List ViewVote) (c σ : BitVec 64) (x a : Nat) :
    Decidable (ChildAt B V c σ x a) := by
  unfold ChildAt; infer_instance

/-- The block at index `a` goes before the best child so far, at index `b`: there is none yet
(`b` is 16), or it has the greater head score, or the same head score and the smaller root. -/
@[expose] def Outranks (B : List UInt8) (V : List ViewVote) (a b : Nat) : Prop :=
  b = 16 ∨ scoreAt B V b < scoreAt B V a ∨
    (scoreAt B V b = scoreAt B V a ∧
      (qwordAt B (102 + 49167 * a)).toNat < (qwordAt B (102 + 49167 * b)).toNat)

instance (B : List UInt8) (V : List ViewVote) (a b : Nat) : Decidable (Outranks B V a b) := by
  unfold Outranks; infer_instance

/-- The best of the first `k` indices with the property `φ`, or 16 when there is none: the indices
are taken from 0 on, and one replaces the best so far when it goes before it. -/
@[expose] def bestTo (φ : Nat → Prop) [DecidablePred φ] (B : List UInt8) (V : List ViewVote) :
    Nat → Nat
  | 0 => 16
  | k + 1 => if φ k ∧ Outranks B V k (bestTo φ B V k) then k else bestTo φ B V k

section
variable {φ : Nat → Prop} [DecidablePred φ] {B : List UInt8} {V : List ViewVote} {k : Nat}

theorem bestTo_take (h : φ k ∧ Outranks B V k (bestTo φ B V k)) : bestTo φ B V (k + 1) = k :=
  ite_eq_left h

theorem bestTo_skip (h : ¬ (φ k ∧ Outranks B V k (bestTo φ B V k))) :
    bestTo φ B V (k + 1) = bestTo φ B V k :=
  ite_eq_right h

theorem bestTo_le (φ : Nat → Prop) [DecidablePred φ] (B : List UInt8) (V : List ViewVote) :
    ∀ {k : Nat}, k ≤ 16 → bestTo φ B V k ≤ 16
  | 0, _ => Nat.le_refl 16
  | k + 1, h => by
    by_cases hc : φ k ∧ Outranks B V k (bestTo φ B V k)
    · rw [bestTo_take hc]; omega
    · rw [bestTo_skip hc]; exact bestTo_le φ B V (by omega)

end

/-- The index of the child the walk at the block at index `x` goes to, or 16 when it ends there. -/
@[expose] def childOf (B : List UInt8) (V : List ViewVote) (c σ : BitVec 64) (x : Nat) : Nat :=
  bestTo (ChildAt B V c σ x) B V (blockCount B)

/-- The index of the block a walk of at most `fuel` steps from the block at index `x` ends at. -/
@[expose] def walkTo (B : List UInt8) (V : List ViewVote) (c σ : BitVec 64) : Nat → Nat → Nat
  | 0, x => x
  | fuel + 1, x => if childOf B V c σ x = 16 then x else walkTo B V c σ fuel (childOf B V c σ x)

/-- The number of the blocks of the tree of the frame. -/
@[expose] def frameCount (B : List UInt8) : Nat :=
  (List.range (blockCount B)).countP fun a => decide (FrameAt B a)

/-- The index `.Lhead` returns for the index `d` of a block, the set `c` and the slot `σ`: where
the walk from the block ends, with a step for each block of the tree of the frame; 16 for 16. -/
@[expose] def headIndex (B : List UInt8) (V : List ViewVote) (c σ : BitVec 64) (d : Nat) : Nat :=
  if d = 16 then 16 else walkTo B V c σ (frameCount B) d

section
variable {B : List UInt8} {V : List ViewVote} {c σ : BitVec 64} {fuel x : Nat}

theorem walkTo_stop (h : childOf B V c σ x = 16) : walkTo B V c σ (fuel + 1) x = x :=
  ite_eq_left h

theorem walkTo_go (h : childOf B V c σ x ≠ 16) :
    walkTo B V c σ (fuel + 1) x = walkTo B V c σ fuel (childOf B V c σ x) :=
  ite_eq_right h

theorem scoreAt_le (B : List UInt8) (V : List ViewVote) (a : Nat) :
    scoreAt B V a ≤ 2 * V.length := by
  unfold scoreAt
  have := countTo_le (SupportsAt B V a) V.length
  have := countTo_le (fun i => FirstAt V i ∧ MultiAt V i) V.length
  omega

/-- The population count of the tree of the frame of a block table. -/
theorem cpop_frame {T : List UInt8} (hT : IsTable B T) (hc : blockCount B ≤ 16) :
    (qwordAt T 17).cpop.toNat = frameCount B := by
  rw [hT.frame.cpop (c := blockCount B) (by omega) fun a h => h.1]
  unfold frameCount
  refine List.countP_congr fun a ha => ?_
  have ha' := List.mem_range.1 ha
  rw [hT.frame a (by omega), decide_eq_true_iff]
  exact ⟨fun h => h.2, fun h => ⟨ha', h⟩⟩

end

/-! ## The walk by roots -/

section
variable {B : List UInt8} {V : List ViewVote}

/-- **What `bestTo` returns** for the first `k` blocks: 16 when none has the property, else one
with the property that goes before every other one with it. -/
theorem bestTo_spec (hw : ParentsFirst (tree B)) (φ : Nat → Prop) [DecidablePred φ]
    (V : List ViewVote) : ∀ k, k ≤ blockCount B → k ≤ 16 →
    (bestTo φ B V k = 16 ∧ ∀ a, a < k → ¬ φ a) ∨
      (bestTo φ B V k < k ∧ φ (bestTo φ B V k) ∧
        ∀ a, a < k → φ a → a = bestTo φ B V k ∨ Outranks B V (bestTo φ B V k) a)
  | 0, _, _ => .inl ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | k + 1, hk, h16 => by
    have ih := bestTo_spec hw φ V k (by omega) (by omega)
    by_cases hc : φ k ∧ Outranks B V k (bestTo φ B V k)
    · rw [bestTo_take hc]
      refine .inr ⟨Nat.lt_succ_self k, hc.1, fun a ha hpa => ?_⟩
      by_cases e : a = k
      · exact .inl e
      · refine .inr ?_
        have hout := hc.2
        rcases ih with ⟨-, h2⟩ | ⟨h1, -, h3⟩
        · exact absurd hpa (h2 a (by omega))
        · rcases h3 a (by omega) hpa with e' | e'
          · rw [e']; exact hout
          · unfold Outranks at hout e' ⊢
            omega
    · rw [bestTo_skip hc]
      rcases ih with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · refine .inl ⟨h1, fun a ha hpa => ?_⟩
        by_cases e : a = k
        · rw [e] at hpa; exact hc ⟨hpa, .inl h1⟩
        · exact h2 a (by omega) hpa
      · refine .inr ⟨by omega, h2, fun a ha hpa => ?_⟩
        by_cases e : a = k
        · rw [e] at hpa ⊢
          refine .inr ?_
          have hne : blockRoot B k ≠ blockRoot B (bestTo φ B V k) := fun er => by
            have := blockRoot_inj' hw (by omega) (by omega) er
            omega
          have hne' : (qwordAt B (102 + 49167 * k)).toNat ≠
              (qwordAt B (102 + 49167 * bestTo φ B V k)).toNat := hne
          have hno : ¬ Outranks B V k (bestTo φ B V k) := fun ho => hc ⟨hpa, ho⟩
          unfold Outranks at hno ⊢
          omega
        · exact h3 a (by omega) hpa

variable {c σ : BitVec 64} {score : Nat → Nat} {children : Nat → List Nat}

/-- **The best child, by roots**: for a score that is the head score of the indices and the roots
`R` of the children of the block at index `x`, `bestValue` is the root of the block `childOf`
names, and none when it names none. -/
theorem bestValue_childOf (hw : ParentsFirst (tree B)) (hc : blockCount B ≤ 16) {x : Nat}
    (hs : ∀ a, a < blockCount B → score (blockRoot B a) = scoreAt B V a) {R : List Nat}
    (hR : ∀ r, r ∈ R ↔ ∃ a, a < blockCount B ∧ ChildAt B V c σ x a ∧ blockRoot B a = r) :
    bestValue score R = rootOption B (childOf B V c σ x) := by
  unfold rootOption childOf
  rcases bestTo_spec hw (ChildAt B V c σ x) V (blockCount B) (Nat.le_refl _) hc with
    ⟨h1, h2⟩ | ⟨hd, hp, h3⟩
  · rw [h1, ite_eq_right (by omega)]
    have : R = [] := List.eq_nil_iff_forall_not_mem.2 fun r hr => by
      obtain ⟨a, ha, hpa, -⟩ := (hR r).1 hr
      exact h2 a ha hpa
    rw [this]; rfl
  · generalize bestTo (ChildAt B V c σ x) B V (blockCount B) = d at hd hp h3
    rw [ite_eq_left hd]
    have hm : blockRoot B d ∈ R := (hR _).2 ⟨d, hd, hp, rfl⟩
    have e1 : ∀ a, (qwordAt B (102 + 49167 * a)).toNat = blockRoot B a := fun _ => rfl
    unfold bestValue
    cases hf : R.find? (fun b => R.all fun r =>
        r == b || decide (score r < score b) || (score r == score b && decide (b < r))) with
    | none =>
      refine absurd ?_ (List.find?_eq_none.1 hf _ hm)
      rw [List.all_eq_true]
      intro r hr
      obtain ⟨a, ha, hpa, rfl⟩ := (hR r).1 hr
      rcases h3 a ha hpa with e | e
      · simp [e]
      · unfold Outranks at e
        rw [e1, e1] at e
        rw [hs a ha, hs d hd]
        rcases e with e | e | ⟨e, e'⟩
        · omega
        · simp [e]
        · simp [e, e']
    | some b =>
      have hs' := List.find?_some hf
      have hb := List.all_eq_true.1 hs' _ hm
      obtain ⟨a, ha, hpa, rfl⟩ := (hR b).1 (List.mem_of_find?_eq_some hf)
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
      rcases h3 a ha hpa with e | e
      · rw [e]
      · unfold Outranks at e
        rw [e1, e1] at e
        rw [hs a ha, hs d hd] at hb
        rcases hb with (hb | hb) | hb
        · rw [hb]
        · omega
        · omega

/-- **The walk, by roots**: for a score that is the head score of the indices and children that
are those of the indices, the walk `ghostValue` from the root of the block at index `x` ends at the
root of the block `walkTo` names. -/
theorem ghostValue_walkTo (hw : ParentsFirst (tree B)) (hc : blockCount B ≤ 16)
    (hs : ∀ a, a < blockCount B → score (blockRoot B a) = scoreAt B V a)
    (hR : ∀ x, x < blockCount B → ∀ r, r ∈ children (blockRoot B x) ↔
      ∃ a, a < blockCount B ∧ ChildAt B V c σ x a ∧ blockRoot B a = r) :
    ∀ fuel x, x < blockCount B →
      ghostValue children score fuel (blockRoot B x) = blockRoot B (walkTo B V c σ fuel x)
  | 0, _, _ => rfl
  | fuel + 1, x, hx => by
    have hv := bestValue_childOf hw hc hs (hR x hx)
    unfold ghostValue
    rw [hv]
    unfold rootOption
    by_cases hlt : childOf B V c σ x < blockCount B
    · rw [ite_eq_left hlt, walkTo_go (by omega)]
      exact ghostValue_walkTo hw hc hs hR fuel _ hlt
    · rw [ite_eq_right hlt]
      have h16 : childOf B V c σ x = 16 := by
        rcases bestTo_spec hw (ChildAt B V c σ x) V (blockCount B) (Nat.le_refl _) hc with
          ⟨h1, -⟩ | ⟨h1, -⟩
        · exact h1
        · exact absurd h1 hlt
      rw [walkTo_stop h16]

/-- The walk stays at a block of the concrete state. -/
theorem walkTo_lt (hw : ParentsFirst (tree B)) (hc : blockCount B ≤ 16) :
    ∀ fuel x, x < blockCount B → walkTo B V c σ fuel x < blockCount B
  | 0, _, hx => hx
  | fuel + 1, x, hx => by
    rcases bestTo_spec hw (ChildAt B V c σ x) V (blockCount B) (Nat.le_refl _) hc with
      ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [walkTo_stop h1]; exact hx
    · rw [walkTo_go (by have : childOf B V c σ x < blockCount B := h1; omega)]
      exact walkTo_lt hw hc fuel _ h1

/-- The walk to the head ends at an index of a block, or at 16 from 16. -/
theorem headIndex_le {d : Nat} (hw : ParentsFirst (tree B)) (hc : blockCount B ≤ 16)
    (hd : d < blockCount B ∨ d = 16) : headIndex B V c σ d ≤ 16 := by
  unfold headIndex
  rcases hd with hd | hd
  · rw [ite_eq_right (by omega)]
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le (walkTo_lt hw hc _ _ hd) hc)
  · rw [ite_eq_left hd]

end

/-! ## The execution -/

/-- The registers `.Lhead` writes before it restores those it keeps. -/
private abbrev headRegs : List Reg64 :=
  [.rsp, .rbx, .rbp, .r12, .r13, .r14, .r15, .rax, .rcx, .rdx, .r8, .r9, .r10, .r11]

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {b bt bu : Nat}
  {s : MachineData} {f : StatusFlags} {p q w : BitVec 64} {R : Mem 64 → Prop} {g : Reg64s}
  {m : Mem 64} {B T S : List UInt8} {k : Nat} {ra : Int64} {V : List ViewVote}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- **`.Lhead`**: the index of the block the walk ends at. The stack has the six registers the
subroutine keeps and its five quadwords below the return address, and below them the return address
of a call. -/
theorem head_exec (hQ : HasAt P head b) (hY : HasAt P viewTally bt)
    (hU : HasAt P viewSupporters bu) (h : Setup p q w R g m B T S (k + 12)) (hT : IsTable B T)
    (hc : blockCount B ≤ 16) (hV : ViewTable B T V) (hS : Sealed T V) {d : Nat} {c σ : BitVec 64}
    (hd : d ≤ 16) (hr : g.get64 .rdx = BitVec.ofNat 64 d) (hrc : g.get64 .rcx = c)
    (hr8 : g.get64 .r8 = σ) (hk : 8 * (k + 13) ≤ S.length)
    (hra : qwordAt S (k + 12) = ra.toBitVec)
    (done : ∀ g' f' m' S', Keeps (.rsp :: lockRegs) g g' →
      Setup p q w R g' m' B T S' (k + 13) → SameAbove (k + 12) S S' →
      g'.get64 .rax = BitVec.ofNat 64 (headIndex B V c σ d) → Runs ⟨stateOf s g' f' m', ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have hBl := h.stateLength
  have hTl := hV.length
  have hVf := hV.fits
  have hvo : countTo (FirstAt V) V.length ≤ 272 := Nat.le_trans (countTo_le _ _) hVf
  have hsc : ∀ a, scoreAt B V a ≤ 544 := fun a => by have := scoreAt_le B V a; omega
  have hcb : Bits c fun a => c.getLsbD a = true := fun _ _ => Iff.rfl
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
  have hS6 : SameAbove (k + 12) S S6 :=
    ((((a1.trans (a2.mono (by omega))).trans (a3.mono (by omega))).trans
      (a4.mono (by omega))).trans (a5.mono (by omega))).trans (a6.mono (by omega))
  have hS6l := hS6.1
  have sbx : qwordAt S6 (k + 11) = g.get64 .rbx :=
    (a6.2 _ (by omega)).trans ((a5.2 _ (by omega)).trans ((a4.2 _ (by omega)).trans
      ((a3.2 _ (by omega)).trans ((a2.2 _ (by omega)).trans q1))))
  have sbp : qwordAt S6 (k + 10) = g.get64 .rbp :=
    (a6.2 _ (by omega)).trans ((a5.2 _ (by omega)).trans ((a4.2 _ (by omega)).trans
      ((a3.2 _ (by omega)).trans q2)))
  have s12 : qwordAt S6 (k + 9) = g.get64 .r12 :=
    (a6.2 _ (by omega)).trans ((a5.2 _ (by omega)).trans ((a4.2 _ (by omega)).trans q3))
  have s13 : qwordAt S6 (k + 8) = g.get64 .r13 :=
    (a6.2 _ (by omega)).trans ((a5.2 _ (by omega)).trans q4)
  have s14 : qwordAt S6 (k + 7) = g.get64 .r14 := (a6.2 _ (by omega)).trans q5
  clear a1 a2 a3 a4 a5 a6 q1 q2 q3 q4 q5 k1 k2 k3 k4 k5 k6 h1 h2 h3 h4 h5
  -- The end: the index in `rbx` is returned, and the six registers come back.
  have finish : ∀ x g' f' m' S', Keeps headRegs g g' → Setup p q w R g' m' B T S' (k + 1) →
      SameAbove (k + 6) S6 S' → g'.get64 .rbx = BitVec.ofNat 64 x → headIndex B V c σ d = x →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 90)⟩ := by
    intro x g' f' m' S' hg h' hSS hbx hx
    have hS'l := hSS.1
    refine label_step (hQ.code 90 _ rfl) (mov_step (hQ.code 91 _ rfl) (reads_reg hbx) ?_)
    have h1 := h'.keeps (l := [.rax]) (g' := g'.set64 .rax (BitVec.ofNat 64 x)) (by keeps_set)
      (by decide)
    refine add_const_step (hQ.code 92 _ rfl) (w := w + BitVec.ofNat 64 (8 * (k + 6))) ?_
      fun f => ?_
    · rw [h1.rsp]; exact add_qwords w (k + 1) 5
    have h2 := h1.move (k + 6)
    refine pop_step (hQ.code 93 _ rfl) h2.stack (k := k + 6) (by omega) h2.stackLength
      h2.rsp ((hSS.2 _ (Nat.le_refl _)).trans q6) ?_
    have hp1 := h2.pop .r15 (by decide) (g.get64 .r15)
    refine pop_step (hQ.code 94 _ rfl) hp1.stack (k := k + 7) (by omega) hp1.stackLength
      hp1.rsp ((hSS.2 _ (by omega)).trans s14) ?_
    have hp2 := hp1.pop .r14 (by decide) (g.get64 .r14)
    refine pop_step (hQ.code 95 _ rfl) hp2.stack (k := k + 8) (by omega) hp2.stackLength
      hp2.rsp ((hSS.2 _ (by omega)).trans s13) ?_
    have hp3 := hp2.pop .r13 (by decide) (g.get64 .r13)
    refine pop_step (hQ.code 96 _ rfl) hp3.stack (k := k + 9) (by omega) hp3.stackLength
      hp3.rsp ((hSS.2 _ (by omega)).trans s12) ?_
    have hp4 := hp3.pop .r12 (by decide) (g.get64 .r12)
    refine pop_step (hQ.code 97 _ rfl) hp4.stack (k := k + 10) (by omega) hp4.stackLength
      hp4.rsp ((hSS.2 _ (by omega)).trans sbp) ?_
    have hp5 := hp4.pop .rbp (by decide) (g.get64 .rbp)
    refine pop_step (hQ.code 98 _ rfl) hp5.stack (k := k + 11) (by omega) hp5.stackLength
      hp5.rsp ((hSS.2 _ (by omega)).trans sbx) ?_
    have hp6 := hp5.pop .rbx (by decide) (g.get64 .rbx)
    refine return_sub (hQ.code 99 _ rfl) hp6 (by omega)
      (((hSS.2 _ (by omega)).trans (hS6.2 _ (Nat.le_refl _))).trans hra) fun h'' => ?_
    refine done _ _ _ _ ?_ h'' (hS6.trans (hSS.mono (by omega))) (by reg_read; rw [hx])
    intro r hr
    cases r <;> first
      | exact absurd (by decide) hr
      | (reg_read; done)
      | (reg_read; exact hg _ (by decide))
  -- The steps of the walk, with the voters and the equivocators in the quadwords of the stack.
  have step : ∀ fuel x g' f' m' S', Keeps headRegs g g' → Setup p q w R g' m' B T S' (k + 1) →
      SameAbove (k + 6) S6 S' → g'.get64 .rbx = BitVec.ofNat 64 x → x < 16 →
      g'.get64 .r12 = c → g'.get64 .r13 = σ →
      qwordAt S' (k + 1 + 0) = BitVec.ofNat 64 (countTo (FirstAt V) V.length) →
      qwordAt S' (k + 1 + 1) =
        BitVec.ofNat 64 (countTo (fun i => FirstAt V i ∧ MultiAt V i) V.length) →
      qwordAt S' (k + 1 + 2) = BitVec.ofNat 64 fuel → fuel < 2 ^ 64 →
      headIndex B V c σ d = walkTo B V c σ fuel x →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 19)⟩ := by
    intro fuel
    induction fuel with
    | zero =>
      intro x g' f' m' S' hg h' hSS hbx hx h12 h13 l0 l1 l2 hf hres
      have hS'l := hSS.1
      refine label_step (hQ.code 19 _ rfl) (mov_step (hQ.code 20 _ rfl)
        (reads_mem (k + 1 + 2) h'.stack (by omega) h'.stackLength (addr_add h'.rsp rfl) l2)
        (test_step (hQ.code 21 _ rfl) (get64_set64_self _ _ _) fun f hz =>
          jz_step _ (hQ.code 22 _ rfl) (hQ.label _ 90 rfl) hz (fun _ => ?_)
            fun hne => absurd rfl hne))
      exact finish x _ _ _ _ (hg.set (by decide) _)
        (h'.keeps (l := [.rax]) (by keeps_set) (by decide)) hSS
        ((get64_set64_ne _ _ (by decide)).trans hbx) hres
    | succ fuel ih =>
      intro x g' f' m' S' hg h' hSS hbx hx h12 h13 l0 l1 l2 hf hres
      have hS'l := hSS.1
      -- The children of the block at `x`, from the block `a` on.
      have children : ∀ e a g2 f2 m2 S2, a + e = blockCount B → Keeps headRegs g g2 →
          Setup p q w R g2 m2 B T S2 (k + 1) → SameAbove (k + 6) S6 S2 →
          g2.get64 .rbx = BitVec.ofNat 64 x → g2.get64 .r12 = c → g2.get64 .r13 = σ →
          g2.get64 .r14 = BitVec.ofNat 64 a →
          g2.get64 .r15 = BitVec.ofNat 64 (bestTo (ChildAt B V c σ x) B V a) →
          qwordAt S2 (k + 1 + 0) = BitVec.ofNat 64 (countTo (FirstAt V) V.length) →
          qwordAt S2 (k + 1 + 1) =
            BitVec.ofNat 64 (countTo (fun i => FirstAt V i ∧ MultiAt V i) V.length) →
          qwordAt S2 (k + 1 + 2) = BitVec.ofNat 64 fuel →
          qwordAt S2 (k + 1 + 4) = qwordAt B (102 + 49167 * x) →
          (bestTo (ChildAt B V c σ x) B V a < 16 →
            g2.get64 .rbp = BitVec.ofNat 64 (scoreAt B V (bestTo (ChildAt B V c σ x) B V a)) ∧
            qwordAt S2 (k + 1 + 3) =
              qwordAt B (102 + 49167 * bestTo (ChildAt B V c σ x) B V a)) →
          Runs ⟨stateOf s g2 f2 m2, (exe).addrOf (b + 32)⟩ := by
        intro e
        induction e with
        | zero =>
          intro a g2 f2 m2 S2 ha hg2 h2 hS2 hbx2 h122 h132 h142 h152 l0 l1 l2 l4 hbest
          have e : a = blockCount B := by omega
          subst e
          have hle := bestTo_le (ChildAt B V c σ x) B V hc
          refine label_step (hQ.code 32 _ rfl) (compare_step (hQ.code 33 _ rfl) (reads_reg h142)
            (reads_mem 97 h2.mem (by omega) h2.stateLe (addr_of h2.rdi rfl) rfl) fun f _ hcf =>
            jae_step _ (hQ.code 34 _ rfl) (hQ.label _ 85 rfl) hcf (fun _ => ?_) fun hlt => ?_)
          · refine label_step (hQ.code 85 _ rfl) (compare_step (hQ.code 86 _ rfl) (reads_reg h152)
              (reads_const (v := BitVec.ofNat 64 16) rfl) fun f hz _ =>
              jz_step _ (hQ.code 87 _ rfl) (hQ.label _ 90 rfl) hz (fun he => ?_) fun hne => ?_)
            · have hb : childOf B V c σ x = 16 := by
                have := congrArg BitVec.toNat he
                rwa [toNat_small (by omega), toNat_small (by decide)] at this
              exact finish x _ _ _ _ hg2 h2 hS2 hbx2 (hres.trans (walkTo_stop hb))
            · have hb : childOf B V c σ x ≠ 16 := fun e => hne (congrArg (BitVec.ofNat 64) e)
              have hb' : childOf B V c σ x ≤ 16 := hle
              refine mov_step (hQ.code 88 _ rfl) (reads_reg h152)
                (jump_step _ (hQ.code 89 _ rfl) (hQ.label _ 19 rfl) ?_)
              exact ih (childOf B V c σ x) _ _ _ _ (hg2.set (by decide) _)
                (h2.keeps (l := [.rbx]) (by keeps_set) (by decide)) hS2 (get64_set64_self _ _ _)
                (by omega) ((get64_set64_ne _ _ (by decide)).trans h122)
                ((get64_set64_ne _ _ (by decide)).trans h132) l0 l1 l2 (by omega)
                (hres.trans (walkTo_go hb))
          · rw [toNat_small (by omega)] at hlt
            exact absurd hlt (Nat.lt_irrefl _)
        | succ e ihc =>
          intro a g2 f2 m2 S2 ha hg2 h2 hS2 hbx2 h122 h132 h142 h152 l0 l1 l2 l4 hbest
          have haB : a < blockCount B := by omega
          have hS2l := hS2.1
          refine label_step (hQ.code 32 _ rfl) (compare_step (hQ.code 33 _ rfl) (reads_reg h142)
            (reads_mem 97 h2.mem (by omega) h2.stateLe (addr_of h2.rdi rfl) rfl) fun f _ hcf =>
            jae_step _ (hQ.code 34 _ rfl) (hQ.label _ 85 rfl) hcf (fun hge => ?_) fun _ => ?_)
          · exact absurd (show (BitVec.ofNat 64 a).toNat < blockCount B by
              rw [toNat_small (by omega)]; exact haB) hge
          have hβ16 : bestTo (ChildAt B V c σ x) B V a ≤ 16 := bestTo_le _ B V (by omega)
          generalize hβ : bestTo (ChildAt B V c σ x) B V a = β at h152 hbest hβ16
          -- The end of the turn, with the best child so far at `β'`.
          have next : ∀ g3 f3 m3 S3 β', Keeps headRegs g g3 →
              Setup p q w R g3 m3 B T S3 (k + 1) → SameAbove (k + 6) S6 S3 →
              g3.get64 .rbx = BitVec.ofNat 64 x → g3.get64 .r12 = c → g3.get64 .r13 = σ →
              g3.get64 .r14 = BitVec.ofNat 64 a → g3.get64 .r15 = BitVec.ofNat 64 β' →
              qwordAt S3 (k + 1 + 0) = BitVec.ofNat 64 (countTo (FirstAt V) V.length) →
              qwordAt S3 (k + 1 + 1) =
                BitVec.ofNat 64 (countTo (fun i => FirstAt V i ∧ MultiAt V i) V.length) →
              qwordAt S3 (k + 1 + 2) = BitVec.ofNat 64 fuel →
              qwordAt S3 (k + 1 + 4) = qwordAt B (102 + 49167 * x) →
              bestTo (ChildAt B V c σ x) B V (a + 1) = β' →
              (β' < 16 → g3.get64 .rbp = BitVec.ofNat 64 (scoreAt B V β') ∧
                qwordAt S3 (k + 1 + 3) = qwordAt B (102 + 49167 * β')) →
              Runs ⟨stateOf s g3 f3 m3, (exe).addrOf (b + 82)⟩ := by
            intro g3 f3 m3 S3 β' hg3 h3 hS3 hbx3 h123 h133 h143 h153 m0 m1 m2' m4 hb' hbest'
            refine label_step (hQ.code 82 _ rfl) (inc_step (hQ.code 83 _ rfl)
              (v := BitVec.ofNat 64 (a + 1)) (by rw [h143]; exact ofNat_succ a) fun f =>
              jump_step _ (hQ.code 84 _ rfl) (hQ.label _ 32 rfl) ?_)
            refine ihc (a + 1) _ _ _ _ (by omega) (hg3.set (by decide) _)
              (h3.keeps (l := [.r14]) (by keeps_set) (by decide)) hS3
              ((get64_set64_ne _ _ (by decide)).trans hbx3)
              ((get64_set64_ne _ _ (by decide)).trans h123)
              ((get64_set64_ne _ _ (by decide)).trans h133) (get64_set64_self _ _ _)
              ((get64_set64_ne _ _ (by decide)).trans (by rw [hb']; exact h153)) m0 m1 m2' m4 ?_
            rw [hb']
            intro hlt
            exact ⟨(get64_set64_ne _ _ (by decide)).trans (hbest' hlt).1, (hbest' hlt).2⟩
          -- The block at `a` does not become the best child.
          have skip : ∀ g3 f3 m3 S3, Keeps lockRegs g2 g3 →
              Setup p q w R g3 m3 B T S3 (k + 1) → SameAbove (k + 1) S2 S3 →
              ¬ (ChildAt B V c σ x a ∧ Outranks B V a β) →
              Runs ⟨stateOf s g3 f3 m3, (exe).addrOf (b + 82)⟩ := by
            intro g3 f3 m3 S3 hk3 h3 hS3 hno
            refine next _ _ _ _ β (hg2.trans (hk3.mono (by decide))) h3
              (hS2.trans (hS3.mono (by omega))) ((hk3 .rbx (by decide)).trans hbx2)
              ((hk3 .r12 (by decide)).trans h122) ((hk3 .r13 (by decide)).trans h132)
              ((hk3 .r14 (by decide)).trans h142) ((hk3 .r15 (by decide)).trans h152)
              ((hS3.2 _ (by omega)).trans l0) ((hS3.2 _ (by omega)).trans l1)
              ((hS3.2 _ (by omega)).trans l2) ((hS3.2 _ (by omega)).trans l4)
              (by rw [bestTo_skip (by rw [hβ]; exact hno), hβ]) fun hlt =>
              ⟨(hk3 .rbp (by decide)).trans (hbest hlt).1,
                (hS3.2 _ (by omega)).trans (hbest hlt).2⟩
          -- The block at `a` becomes the best child: its root is in `rax`.
          have take : ∀ g3 f3 m3 S3, Keeps lockRegs g2 g3 →
              Setup p q w R g3 m3 B T S3 (k + 1) → SameAbove (k + 1) S2 S3 →
              g3.get64 .rax = qwordAt B (102 + 49167 * a) →
              g3.get64 .r11 = BitVec.ofNat 64 (scoreAt B V a) →
              ChildAt B V c σ x a ∧ Outranks B V a β →
              Runs ⟨stateOf s g3 f3 m3, (exe).addrOf (b + 78)⟩ := by
            intro g3 f3 m3 S3 hk3 h3 hS3 hax3 h113 hyes
            have hS3l := hS3.1
            refine label_step (hQ.code 78 _ rfl) (mov_step (hQ.code 79 _ rfl)
              (reads_reg ((hk3 .r14 (by decide)).trans h142)) (mov_step (hQ.code 80 _ rfl)
              (reads_reg ((get64_set64_ne _ _ (by decide)).trans h113)) ?_))
            refine regs_named fun g4 e4 => ?_
            have hk4 : Keeps [.r15, .rbp] g3 g4 := by rw [e4]; keeps_set
            have h154 : g4.get64 .r15 = BitVec.ofNat 64 a := by rw [e4]; reg_read
            have hbp4 : g4.get64 .rbp = BitVec.ofNat 64 (scoreAt B V a) := by rw [e4]; reg_read
            clear e4
            have h4 := h3.keeps hk4 (by decide)
            refine store_sub (j := 3) (hQ.code 81 _ rfl) h4 rfl (by omega)
              ((hk4 .rax (by decide)).trans hax3) fun m5 S5 h5 hl5 hv5 ho5 => ?_
            refine next _ _ _ _ a
              ((hg2.trans (hk3.mono (by decide))).trans (hk4.mono (by decide))) h5
              (hS2.trans ⟨hl5.trans hS3l, fun j hj =>
                (ho5 j (by omega)).trans (hS3.2 j (by omega))⟩)
              ((hk4 .rbx (by decide)).trans ((hk3 .rbx (by decide)).trans hbx2))
              ((hk4 .r12 (by decide)).trans ((hk3 .r12 (by decide)).trans h122))
              ((hk4 .r13 (by decide)).trans ((hk3 .r13 (by decide)).trans h132))
              ((hk4 .r14 (by decide)).trans ((hk3 .r14 (by decide)).trans h142)) h154
              ((ho5 _ (by omega)).trans ((hS3.2 _ (by omega)).trans l0))
              ((ho5 _ (by omega)).trans ((hS3.2 _ (by omega)).trans l1))
              ((ho5 _ (by omega)).trans ((hS3.2 _ (by omega)).trans l2))
              ((ho5 _ (by omega)).trans ((hS3.2 _ (by omega)).trans l4))
              (bestTo_take (by rw [hβ]; exact hyes)) fun _ => ⟨hbp4, hv5⟩
          -- The block at `a` is a child the walk can go to: is it the best so far?
          have eligible : ∀ g3 f3 m3 S3, Keeps lockRegs g2 g3 →
              Setup p q w R g3 m3 B T S3 (k + 1) → SameAbove (k + 1) S2 S3 →
              g3.get64 .rdx = BitVec.ofNat 64 a →
              g3.get64 .r11 = BitVec.ofNat 64 (scoreAt B V a) → ChildAt B V c σ x a →
              Runs ⟨stateOf s g3 f3 m3, (exe).addrOf (b + 67)⟩ := by
            intro g3 f3 m3 S3 hk3 h3 hS3 hdx3 h113 hch
            have hS3l := hS3.1
            refine label_step (hQ.code 67 _ rfl) (const_step (hQ.code 68 _ rfl)
              (c := BitVec.ofNat 64 49167) rfl (mulx_step (hQ.code 69 _ rfl)
              (x := BitVec.ofNat 64 a) (y := BitVec.ofNat 64 49167)
              (w := BitVec.ofNat 64 (49167 * a)) ((get64_set64_ne _ _ (by decide)).trans hdx3)
              (get64_set64_self _ _ _)
              (by rw [toNat_small (by omega), toNat_small (by decide), toNat_small (by omega)])
              fun z => ?_))
            refine regs_named fun g4 e4 => ?_
            have hk4 : Keeps [.rcx, .r8] g3 g4 := by rw [e4]; keeps_set
            have hcx4 : g4.get64 .rcx = BitVec.ofNat 64 (49167 * a) := by rw [e4]; reg_read
            clear e4
            have h4 := h3.keeps hk4 (by decide)
            refine mov_step (hQ.code 70 _ rfl) (reads_index (102 + 49167 * a) h4.mem (by omega)
              h4.stateLe (addr_index (b := 102) (i := 49167 * a) h4.rdi hcx4 rfl) rfl) ?_
            have hk5 : Keeps lockRegs g2 (g4.set64 .rax (qwordAt B (102 + 49167 * a))) :=
              (hk3.trans (hk4.mono (by decide))).set (by decide) _
            have h5 := h4.keeps (l := [.rax]) (g' := g4.set64 .rax (qwordAt B (102 + 49167 * a)))
              (by keeps_set) (by decide)
            have hax5 := get64_set64_self g4 .rax (qwordAt B (102 + 49167 * a))
            have h115 : (g4.set64 .rax (qwordAt B (102 + 49167 * a))).get64 .r11 =
                BitVec.ofNat 64 (scoreAt B V a) :=
              (get64_set64_ne _ _ (by decide)).trans ((hk4 .r11 (by decide)).trans h113)
            generalize g4.set64 .rax (qwordAt B (102 + 49167 * a)) = g5 at hk5 h5 hax5 h115 ⊢
            refine compare_step (hQ.code 71 _ rfl)
              (reads_reg ((hk5 .r15 (by decide)).trans h152))
              (reads_const (v := BitVec.ofNat 64 16) rfl) fun f hz _ =>
              jz_step _ (hQ.code 72 _ rfl) (hQ.label _ 78 rfl) hz (fun he => ?_) fun hne => ?_
            · have e16 : β = 16 := by
                have := congrArg BitVec.toNat he
                rwa [toNat_small (by omega), toNat_small (by decide)] at this
              exact take _ _ _ _ hk5 h5 hS3 hax5 h115 ⟨hch, .inl e16⟩
            have hβlt : β < 16 := by
              have : β ≠ 16 := fun e => hne (by rw [e])
              omega
            obtain ⟨hbp, hroot⟩ := hbest hβlt
            have hsa := hsc a
            have hsb := hsc β
            refine compare_step (hQ.code 73 _ rfl) (reads_reg h115)
              (reads_reg ((hk5 .rbp (by decide)).trans hbp)) fun f hz hcf =>
              jb_step _ (hQ.code 74 _ rfl) (hQ.label _ 82 rfl) hcf (fun hlt => ?_) fun hge =>
              jnz_step _ (hQ.code 75 _ rfl) (hQ.label _ 78 rfl) hz (fun hne2 => ?_)
                fun heq2 => ?_
            · rw [toNat_small (by omega), toNat_small (by omega)] at hlt
              exact skip _ _ _ _ hk5 h5 hS3 fun hh => by
                rcases hh.2 with e | e | e <;> omega
            · rw [toNat_small (by omega), toNat_small (by omega)] at hge
              have hne3 : scoreAt B V a ≠ scoreAt B V β := fun e => hne2 (by rw [e])
              exact take _ _ _ _ hk5 h5 hS3 hax5 h115 ⟨hch, .inr (.inl (by omega))⟩
            · have hsame : scoreAt B V a = scoreAt B V β := by
                have := congrArg BitVec.toNat heq2
                rwa [toNat_small (by omega), toNat_small (by omega)] at this
              refine compare_step (hQ.code 76 _ rfl) (reads_reg hax5)
                (reads_mem (k + 1 + 3) h5.stack (by omega) h5.stackLength (addr_add h5.rsp rfl)
                  ((hS3.2 _ (by omega)).trans hroot)) fun f _ hcf =>
                jae_step _ (hQ.code 77 _ rfl) (hQ.label _ 82 rfl) hcf (fun hge3 => ?_)
                  fun hlt3 => ?_
              · exact skip _ _ _ _ hk5 h5 hS3 fun hh => by
                  rcases hh.2 with e | e | e
                  · omega
                  · omega
                  · exact hge3 e.2
              · exact take _ _ _ _ hk5 h5 hS3 hax5 h115 ⟨hch, .inr (.inr ⟨hsame.symm, hlt3⟩)⟩
          -- The block at `a` is a child the walk can go to when its head score is a majority.
          have majority : ∀ g3 f3 m3 S3, Keeps lockRegs g2 g3 →
              Setup p q w R g3 m3 B T S3 (k + 1) → SameAbove (k + 1) S2 S3 →
              g3.get64 .rdx = BitVec.ofNat 64 a →
              g3.get64 .r11 = BitVec.ofNat 64 (scoreAt B V a) →
              (ChildAt B V c σ x a ↔ countTo (FirstAt V) V.length < 2 * scoreAt B V a) →
              Runs ⟨stateOf s g3 f3 m3, (exe).addrOf (b + 62)⟩ := by
            intro g3 f3 m3 S3 hk3 h3 hS3 hdx3 h113 hiff
            have hS3l := hS3.1
            have hsa := hsc a
            refine label_step (hQ.code 62 _ rfl) (mov_step (hQ.code 63 _ rfl) (reads_reg h113)
              (add_step (hQ.code 64 _ rfl) (v := BitVec.ofNat 64 (2 * scoreAt B V a))
                (by rw [get64_set64_self]; exact ofNat_double _) fun f => ?_))
            refine regs_named fun g4 e4 => ?_
            have hk4 : Keeps [.rax] g3 g4 := by rw [e4]; keeps_set
            have hax4 : g4.get64 .rax = BitVec.ofNat 64 (2 * scoreAt B V a) := by
              rw [e4]; reg_read
            clear e4
            have h4 := h3.keeps hk4 (by decide)
            refine compare_step (hQ.code 65 _ rfl) (reads_mem (k + 1 + 0) h4.stack (by omega)
              h4.stackLength (addr_add h4.rsp rfl) ((hS3.2 _ (by omega)).trans l0))
              (reads_reg hax4) fun f _ hcf =>
              jae_step _ (hQ.code 66 _ rfl) (hQ.label _ 82 rfl) hcf (fun hge => ?_) fun hlt => ?_
            · rw [toNat_small (by omega), toNat_small (by omega)] at hge
              exact skip _ _ _ _ (hk3.trans (hk4.mono (by decide))) h4 hS3
                fun hh => hge (hiff.1 hh.1)
            · rw [toNat_small (by omega), toNat_small (by omega)] at hlt
              exact eligible _ _ _ _ (hk3.trans (hk4.mono (by decide))) h4 hS3
                ((hk4 .rdx (by decide)).trans hdx3) ((hk4 .r11 (by decide)).trans h113)
                (hiff.2 hlt)
          -- Is the block at `a` in the set?
          refine const_step (hQ.code 35 _ rfl) (c := 1#64) rfl (shlx_step (hQ.code 36 _ rfl)
            (x := 1#64) (k := a) (get64_set64_self _ _ _)
            ((congrArg BitVec.toNat ((get64_set64_ne _ _ (by decide)).trans h142)).trans
              (toNat_small (by omega))) (by omega) ?_)
          refine regs_named fun ga ea => ?_
          have hka : Keeps [.rax] g2 ga := by rw [ea]; keeps_set
          have haxa : ga.get64 .rax = 1#64 <<< a := by rw [ea]; reg_read
          clear ea
          have ha' := h2.keeps hka (by decide)
          refine test_bits_step (hQ.code 37 _ rfl) (reads_reg ((hka .r12 (by decide)).trans h122))
            (reads_reg haxa) fun f hz =>
            jz_step _ (hQ.code 38 _ rfl) (hQ.label _ 82 rfl) hz (fun h0 => ?_) fun h0 => ?_
          · exact skip _ _ _ _ (hka.mono (by decide)) ha' (SameAbove.refl _ _)
              fun hh => (hcb.test (by omega)).1 h0 hh.1.1
          have hin : c.getLsbD a = true :=
            Classical.not_not.1 (mt (hcb.test (i := a) (by omega)).2 h0)
          -- Is it a child of the block at `x`?
          refine mov_step (hQ.code 39 _ rfl) (reads_reg ((hka .r14 (by decide)).trans h142))
            (const_step (hQ.code 40 _ rfl) (c := BitVec.ofNat 64 49167) rfl
            (mulx_step (hQ.code 41 _ rfl) (x := BitVec.ofNat 64 a) (y := BitVec.ofNat 64 49167)
              (w := BitVec.ofNat 64 (49167 * a))
              ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
              (get64_set64_self _ _ _)
              (by rw [toNat_small (by omega), toNat_small (by decide), toNat_small (by omega)])
              fun z => ?_))
          refine regs_named fun gb eb => ?_
          have hkb : Keeps [.rdx, .rcx, .r8] ga gb := by rw [eb]; keeps_set
          have hcxb : gb.get64 .rcx = BitVec.ofNat 64 (49167 * a) := by rw [eb]; reg_read
          have hdxb : gb.get64 .rdx = BitVec.ofNat 64 a := by rw [eb]; reg_read
          clear eb
          have hkb' : Keeps lockRegs g2 gb := (hka.mono (by decide)).trans (hkb.mono (by decide))
          have hb := ha'.keeps hkb (by decide)
          refine compare_step (hQ.code 42 _ rfl) (reads_index (103 + 49167 * a) hb.mem (by omega)
            hb.stateLe (addr_index (b := 103) (i := 49167 * a) hb.rdi hcxb rfl) rfl)
            (reads_const (v := 0#64) rfl) fun f hz _ =>
            jz_step _ (hQ.code 43 _ rfl) (hQ.label _ 82 rfl) hz (fun h0 => ?_) fun hpar => ?_
          · exact skip _ _ _ _ hkb' hb (SameAbove.refl _ _) fun hh => hh.1.2.1 h0
          refine mov_step (hQ.code 44 _ rfl) (reads_index (104 + 49167 * a) hb.mem (by omega)
            hb.stateLe (addr_index (b := 104) (i := 49167 * a) hb.rdi hcxb rfl) rfl) ?_
          have hkc : Keeps lockRegs g2 (gb.set64 .rax (qwordAt B (104 + 49167 * a))) :=
            hkb'.set (by decide) _
          have hc' := hb.keeps (l := [.rax]) (g' := gb.set64 .rax (qwordAt B (104 + 49167 * a)))
            (by keeps_set) (by decide)
          have haxc := get64_set64_self gb .rax (qwordAt B (104 + 49167 * a))
          have hdxc : (gb.set64 .rax (qwordAt B (104 + 49167 * a))).get64 .rdx =
              BitVec.ofNat 64 a := (get64_set64_ne _ _ (by decide)).trans hdxb
          generalize gb.set64 .rax (qwordAt B (104 + 49167 * a)) = gc at hkc hc' haxc hdxc ⊢
          refine compare_step (hQ.code 45 _ rfl) (reads_reg haxc) (reads_mem (k + 1 + 4)
            hc'.stack (by omega) hc'.stackLength (addr_add hc'.rsp rfl) l4) fun f hz _ =>
            jnz_step _ (hQ.code 46 _ rfl) (hQ.label _ 82 rfl) hz (fun hne => ?_) fun hchild => ?_
          · exact skip _ _ _ _ hkc hc' (SameAbove.refl _ _) fun hh => hne hh.1.2.2.1
          -- Its head score.
          refine call_viewSupporters (hQ.code 47 _ rfl) hU hc' hT hV hS hc (by omega : a < 64)
            hdxc (by omega) fun gd fd md Sd hgd hd' hSd haxd => ?_
          have hSdl := hSd.1
          have hkd : Keeps lockRegs g2 gd := hkc.trans (hgd.mono (by decide))
          have hdxd : gd.get64 .rdx = BitVec.ofNat 64 a := (hgd .rdx (by decide)).trans hdxc
          refine add_flags_step (hQ.code 48 _ rfl) (reads_mem (k + 1 + 1) hd'.stack (by omega)
            hd'.stackLength (addr_add hd'.rsp rfl) ((hSd.2 _ (by omega)).trans l1)) haxd
            (w := BitVec.ofNat 64 (scoreAt B V a))
            (by unfold scoreAt; exact (BitVec.ofNat_add _ _).symm) fun f _ => ?_
          refine mov_step (hQ.code 49 _ rfl) (reads_reg (get64_set64_self _ _ _))
            (const_step (hQ.code 50 _ rfl) (c := 1#64) rfl (shlx_step (hQ.code 51 _ rfl)
            (x := 1#64) (k := x) (get64_set64_self _ _ _)
            ((congrArg BitVec.toNat ((get64_set64_ne _ _ (by decide)).trans
              ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
                ((hkd .rbx (by decide)).trans hbx2))))).trans (toNat_small (by omega)))
            (by omega) ?_))
          refine regs_named fun ge ee => ?_
          have hke : Keeps [.rax, .r11] gd ge := by rw [ee]; keeps_set
          have h11e : ge.get64 .r11 = BitVec.ofNat 64 (scoreAt B V a) := by rw [ee]; reg_read
          have haxe : ge.get64 .rax = 1#64 <<< x := by rw [ee]; reg_read
          clear ee
          have hke' : Keeps lockRegs g2 ge := hkd.trans (hke.mono (by decide))
          have he' := hd'.keeps hke (by decide)
          have hdxe : ge.get64 .rdx = BitVec.ofNat 64 a := (hke .rdx (by decide)).trans hdxd
          -- Is the block at `x` a viable head?
          refine test_bits_step (hQ.code 52 _ rfl) (reads_reg haxe) (reads_mem 18 he'.table
            (by omega) he'.tableLe (addr_of he'.rsi rfl) rfl) fun f hz =>
            jz_step _ (hQ.code 53 _ rfl) (hQ.label _ 67 rfl) hz (fun h0 => ?_) fun h0 => ?_
          · exact eligible _ _ _ _ hke' he' hSd hdxe h11e
              ⟨hin, hpar, hchild, .inl ((hT.heads.test' (i := x) (by omega)).1 h0)⟩
          have hhead := Classical.not_not.1 (mt (hT.heads.test' (i := x) (by omega)).2 h0)
          -- Is the block at `a` in the tree of the frame, and of the slot of the call?
          refine const_step (hQ.code 54 _ rfl) (c := 1#64) rfl (shlx_step (hQ.code 55 _ rfl)
            (x := 1#64) (k := a) (get64_set64_self _ _ _)
            ((congrArg BitVec.toNat ((get64_set64_ne _ _ (by decide)).trans
              ((hke' .r14 (by decide)).trans h142))).trans (toNat_small (by omega))) (by omega) ?_)
          refine regs_named fun gf ef => ?_
          have hkf : Keeps [.rax] ge gf := by rw [ef]; keeps_set
          have haxf : gf.get64 .rax = 1#64 <<< a := by rw [ef]; reg_read
          clear ef
          have hkf' : Keeps lockRegs g2 gf := hke'.trans (hkf.mono (by decide))
          have hf' := he'.keeps hkf (by decide)
          have hdxf : gf.get64 .rdx = BitVec.ofNat 64 a := (hkf .rdx (by decide)).trans hdxe
          have h11f : gf.get64 .r11 = BitVec.ofNat 64 (scoreAt B V a) :=
            (hkf .r11 (by decide)).trans h11e
          have hmaj : ∀ (hno : ¬ ((a < blockCount B ∧ FrameAt B a) ∧
              qwordAt B (786774 + 117 * a) = σ)),
              (ChildAt B V c σ x a ↔ countTo (FirstAt V) V.length < 2 * scoreAt B V a) :=
            fun hno => ⟨fun hh => (hh.2.2.2.resolve_left fun e => e hhead).resolve_left hno,
              fun hm => ⟨hin, hpar, hchild, .inr (.inr hm)⟩⟩
          refine test_bits_step (hQ.code 56 _ rfl) (reads_reg haxf) (reads_mem 17 hf'.table
            (by omega) hf'.tableLe (addr_of hf'.rsi rfl) rfl) fun f hz =>
            jz_step _ (hQ.code 57 _ rfl) (hQ.label _ 62 rfl) hz (fun h0 => ?_) fun h0 => ?_
          · exact majority _ _ _ _ hkf' hf' hSd hdxf h11f
              (hmaj fun e => (hT.frame.test' (i := a) (by omega)).1 h0 e.1)
          have hfr := Classical.not_not.1 (mt (hT.frame.test' (i := a) (by omega)).2 h0)
          refine const_step (hQ.code 58 _ rfl) (c := BitVec.ofNat 64 117) rfl
            (mulx_step (hQ.code 59 _ rfl) (x := BitVec.ofNat 64 a) (y := BitVec.ofNat 64 117)
              (w := BitVec.ofNat 64 (117 * a)) ((get64_set64_ne _ _ (by decide)).trans hdxf)
              (get64_set64_self _ _ _)
              (by rw [toNat_small (by omega), toNat_small (by decide), toNat_small (by omega)])
              fun z => ?_)
          refine regs_named fun gg eg => ?_
          have hkg : Keeps [.rcx, .r8] gf gg := by rw [eg]; keeps_set
          have hcxg : gg.get64 .rcx = BitVec.ofNat 64 (117 * a) := by rw [eg]; reg_read
          clear eg
          have hkg' : Keeps lockRegs g2 gg := hkf'.trans (hkg.mono (by decide))
          have hg' := hf'.keeps hkg (by decide)
          refine compare_step (hQ.code 60 _ rfl) (reads_index (786774 + 117 * a) hg'.mem
            (by omega) hg'.stateLe (addr_index (b := 786774) (i := 117 * a) hg'.rdi hcxg rfl)
            rfl) (reads_reg ((hkg' .r13 (by decide)).trans h132)) fun f hz _ =>
            jz_step _ (hQ.code 61 _ rfl) (hQ.label _ 67 rfl) hz (fun hs => ?_) fun hns => ?_
          · exact eligible _ _ _ _ hkg' hg' hSd ((hkg .rdx (by decide)).trans hdxf)
              ((hkg .r11 (by decide)).trans h11f) ⟨hin, hpar, hchild, .inr (.inl ⟨hfr, hs⟩)⟩
          · exact majority _ _ _ _ hkg' hg' hSd ((hkg .rdx (by decide)).trans hdxf)
              ((hkg .r11 (by decide)).trans h11f) (hmaj fun e => hns e.2)
      -- A step: one step less is left, and the root of the block at `x` goes on the stack.
      refine label_step (hQ.code 19 _ rfl) (mov_step (hQ.code 20 _ rfl)
        (reads_mem (k + 1 + 2) h'.stack (by omega) h'.stackLength (addr_add h'.rsp rfl) l2)
        (test_step (hQ.code 21 _ rfl) (get64_set64_self _ _ _) fun f hz =>
          jz_step _ (hQ.code 22 _ rfl) (hQ.label _ 90 rfl) hz (fun h0 => ?_) fun _ => ?_))
      · exact absurd (congrArg BitVec.toNat h0)
          (by rw [toNat_small hf]; exact Nat.succ_ne_zero fuel)
      refine dec_step (hQ.code 23 _ rfl) (v := BitVec.ofNat 64 fuel)
        (by rw [get64_set64_self, ← ofNat_succ fuel]; exact BitVec.add_sub_cancel _ _)
        fun f _ => ?_
      refine regs_named fun g1 e1 => ?_
      have hk1 : Keeps [.rax] g' g1 := by rw [e1]; keeps_set
      have hax1 : g1.get64 .rax = BitVec.ofNat 64 fuel := by rw [e1]; reg_read
      clear e1
      have h1 := h'.keeps hk1 (by decide)
      refine store_sub (j := 2) (hQ.code 24 _ rfl) h1 rfl (by omega) hax1
        fun m2 S2 h2 hl2 hv2 ho2 => ?_
      refine mov_step (hQ.code 25 _ rfl) (reads_reg ((hk1 .rbx (by decide)).trans hbx))
        (const_step (hQ.code 26 _ rfl) (c := BitVec.ofNat 64 49167) rfl
        (mulx_step (hQ.code 27 _ rfl) (x := BitVec.ofNat 64 x) (y := BitVec.ofNat 64 49167)
          (w := BitVec.ofNat 64 (49167 * x))
          ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
          (get64_set64_self _ _ _)
          (by rw [toNat_small (by omega), toNat_small (by decide), toNat_small (by omega)])
          fun z => ?_))
      refine regs_named fun g3 e3 => ?_
      have hk3 : Keeps [.rdx, .rcx, .r8] g1 g3 := by rw [e3]; keeps_set
      have hcx3 : g3.get64 .rcx = BitVec.ofNat 64 (49167 * x) := by rw [e3]; reg_read
      clear e3
      have h3 := h2.keeps hk3 (by decide)
      refine mov_step (hQ.code 28 _ rfl) (reads_index (102 + 49167 * x) h3.mem (by omega)
        h3.stateLe (addr_index (b := 102) (i := 49167 * x) h3.rdi hcx3 rfl) rfl) ?_
      have h4 := h3.keeps (l := [.rax]) (g' := g3.set64 .rax (qwordAt B (102 + 49167 * x)))
        (by keeps_set) (by decide)
      refine store_sub (j := 4) (hQ.code 29 _ rfl) h4 rfl (by omega) (get64_set64_self _ _ _)
        fun m5 S5 h5 hl5 hv5 ho5 => ?_
      refine clear_step (hQ.code 30 _ rfl) fun f =>
        const_step (hQ.code 31 _ rfl) (c := BitVec.ofNat 64 16) rfl ?_
      have hk13 : Keeps [.rax, .rdx, .rcx, .r8] g' g3 :=
        (hk1.mono (by decide)).trans (hk3.mono (by decide))
      exact children (blockCount B) 0 _ _ _ _ (Nat.zero_add _)
        ((((hg.trans (hk13.mono (by decide))).set (by decide) _).set (by decide) _).set
          (by decide) _)
        (h5.keeps (l := [.r14, .r15]) (by keeps_set) (by decide))
        (hSS.trans ⟨hl5.trans hl2, fun j hj => (ho5 j (by omega)).trans (ho2 j (by omega))⟩)
        ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
          ((get64_set64_ne _ _ (by decide)).trans ((hk13 .rbx (by decide)).trans hbx))))
        ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
          ((get64_set64_ne _ _ (by decide)).trans ((hk13 .r12 (by decide)).trans h12))))
        ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
          ((get64_set64_ne _ _ (by decide)).trans ((hk13 .r13 (by decide)).trans h13))))
        ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
        (get64_set64_self _ _ _)
        ((ho5 _ (by omega)).trans ((ho2 _ (by omega)).trans l0))
        ((ho5 _ (by omega)).trans ((ho2 _ (by omega)).trans l1))
        ((ho5 _ (by omega)).trans hv2) hv5 fun hlt => absurd hlt (Nat.lt_irrefl 16)
  -- The start: the six registers are on the stack, and the five quadwords are below them.
  refine sub_step (hQ.code 7 _ rfl) (reads_const (v := BitVec.ofNat 64 (8 * 5)) rfl) h6.rsp
    (w := w + BitVec.ofNat 64 (8 * (k + 1)))
    (by rw [← add_qwords w (k + 1) 5]; exact BitVec.add_sub_cancel _ _) fun f _ _ => ?_
  refine mov_step (hQ.code 8 _ rfl) (reads_reg (v := BitVec.ofNat 64 d)
    ((get64_set64_ne _ _ (by decide)).trans ((hk6 .rdx (by decide)).trans hr)))
    (mov_step (hQ.code 9 _ rfl) (reads_reg (v := c) ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans ((hk6 .rcx (by decide)).trans hrc))))
    (mov_step (hQ.code 10 _ rfl) (reads_reg (v := σ) ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
        ((hk6 .r8 (by decide)).trans hr8))))) ?_))
  have h7 := ((h6.move (k + 1)).keeps (l := [.rbx, .r12, .r13])
    (g' := (((g6.set64 .rsp (w + BitVec.ofNat 64 (8 * (k + 1)))).set64 .rbx
      (BitVec.ofNat 64 d)).set64 .r12 c).set64 .r13 σ) (by keeps_set) (by decide))
  refine regs_named fun g7 e7 => ?_
  have hk7 : Keeps headRegs g g7 := by
    rw [e7]
    exact ((((hk6.mono (by decide)).set (by decide) _).set (by decide) _).set (by decide) _).set
      (by decide) _
  have hbx7 : g7.get64 .rbx = BitVec.ofNat 64 d := by rw [e7]; reg_read
  have h127 : g7.get64 .r12 = c := by rw [e7]; reg_read
  have h137 : g7.get64 .r13 = σ := by rw [e7]; reg_read
  rw [← e7] at h7
  clear e7
  refine compare_step (hQ.code 11 _ rfl) (reads_reg hbx7)
    (reads_const (v := BitVec.ofNat 64 16) rfl) fun f hz _ =>
    jz_step _ (hQ.code 12 _ rfl) (hQ.label _ 90 rfl) hz (fun he => ?_) fun hne => ?_
  · have hd16 : d = 16 := by
      have := congrArg BitVec.toNat he
      rwa [toNat_small (by omega), toNat_small (by decide)] at this
    exact finish d _ _ _ _ hk7 h7 (SameAbove.refl _ _) hbx7
      (by unfold headIndex; rw [ite_eq_left hd16, hd16])
  have hd16 : d ≠ 16 := fun e => hne (by rw [e])
  refine call_viewTally (hQ.code 13 _ rfl) hY h7 hV hS (by omega)
    fun g8 f8 m8 S8 hg8 h8 hS8 hax8 hdx8 => ?_
  have hS8l := hS8.1
  refine store_sub (j := 0) (hQ.code 14 _ rfl) h8 rfl (by omega) hax8
    fun m9 S9 h9 hl9 hv9 ho9 => ?_
  refine store_sub (j := 1) (hQ.code 15 _ rfl) h9 rfl (by omega) hdx8
    fun m10 S10 h10 hl10 hv10 ho10 => ?_
  refine mov_step (hQ.code 16 _ rfl) (reads_mem 17 h10.table (by omega) h10.tableLe
    (addr_of h10.rsi rfl) rfl) (popcnt_step (hQ.code 17 _ rfl) (get64_set64_self _ _ _)
    fun f => ?_)
  refine regs_named fun g11 e11 => ?_
  have hk11 : Keeps [.rax] g8 g11 := by rw [e11]; keeps_set
  have hax11 : g11.get64 .rax = BitVec.ofNat 64 (frameCount B) := by
    rw [e11]; reg_read
    rw [← cpop_frame hT hc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear e11
  have h11 := h10.keeps hk11 (by decide)
  refine store_sub (j := 2) (hQ.code 18 _ rfl) h11 rfl (by omega) hax11
    fun m12 S12 h12 hl12 hv12 ho12 => ?_
  have hfc : frameCount B ≤ 16 := by
    unfold frameCount
    exact Nat.le_trans List.countP_le_length (by rw [List.length_range]; exact hc)
  exact step (frameCount B) d _ _ _ _
    ((hk7.trans (hg8.mono (by decide))).trans (hk11.mono (by decide))) h12
    ((hS8.mono (by omega)).trans ⟨hl12.trans (hl10.trans hl9), fun j hj =>
      (ho12 j (by omega)).trans ((ho10 j (by omega)).trans (ho9 j (by omega)))⟩)
    ((hk11 .rbx (by decide)).trans ((hg8 .rbx (by decide)).trans hbx7)) (by omega)
    ((hk11 .r12 (by decide)).trans ((hg8 .r12 (by decide)).trans h127))
    ((hk11 .r13 (by decide)).trans ((hg8 .r13 (by decide)).trans h137))
    ((ho12 _ (by omega)).trans ((ho10 _ (by omega)).trans hv9))
    ((ho12 _ (by omega)).trans hv10) hv12 (by omega)
    (by unfold headIndex; rw [ite_eq_right hd16])

/-- A call of `.Lhead`. -/
theorem call_head {i : Nat} (hd' : P[i]? = some (callTo ".Lhead")) (hQ : HasAt P head b)
    (hY : HasAt P viewTally bt) (hU : HasAt P viewSupporters bu)
    (h : Setup p q w R g m B T S (k + 13)) (hT : IsTable B T) (hc : blockCount B ≤ 16)
    (hV : ViewTable B T V) (hS : Sealed T V) {d : Nat} {c σ : BitVec 64} (hd : d ≤ 16)
    (hr : g.get64 .rdx = BitVec.ofNat 64 d) (hrc : g.get64 .rcx = c) (hr8 : g.get64 .r8 = σ)
    (hk : 8 * (k + 13) ≤ S.length)
    (done : ∀ g' f' m' S', Keeps lockRegs g g' → Setup p q w R g' m' B T S' (k + 13) →
      SameAbove (k + 13) S S' → g'.get64 .rax = BitVec.ofNat 64 (headIndex B V c σ d) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  call_sub _ hd' (hQ.label _ 0 rfl) h hk fun m' S' h' hS' hra =>
    head_exec hQ hY hU h' hT hc hV hS hd ((get64_set64_ne _ _ (by decide)).trans hr)
      ((get64_set64_ne _ _ (by decide)).trans hrc) ((get64_set64_ne _ _ (by decide)).trans hr8)
      (by rw [hS'.1]; exact hk) hra fun g2 f2 m2 S2 hg2 h2 hS2 hax =>
      done _ _ _ _ ((((Keeps.refl (.rsp :: lockRegs) g).set (by decide) _).trans hg2).restore
        (h2.rsp.trans h.rsp.symm)) h2 (hS'.trans (hS2.mono (Nat.le_succ _))) hax

end

end GoldilocksAsm
