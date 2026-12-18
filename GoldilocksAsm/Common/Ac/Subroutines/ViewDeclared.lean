module

public import GoldilocksAsm.Common.Ac.Subroutines.ViewFill
public import GoldilocksAsm.Common.Ac.Subroutines.Admit

/-! # The subroutine that adds the declared head votes to a view

The execution of `.LviewDeclared` (`Common/Ac/Program.lean`) in kraken's semantics, in any program
that has it: the view table gets, besides the votes it has, the declared head votes of the blocks of
the slot of the tree of the frame that the pool of the slot before counts (`declaredViewValue`),
with the support alone in their flags, and no quadword of the tables outside the view table is
written. The votes are read as quadwords here. Nothing in this file defines how an instruction
executes. -/

public section

namespace GoldilocksAsm

open Kraken (WellFormedLayout)
open Std.ExtHashMap

/-! ## What the subroutine computes -/

/-- The block at index `a` gives its declared head votes to the view of the slot `σ`: it is in the
tree of the frame and of the slot `σ`. -/
@[expose] def DeclTaken (B : List UInt8) (σ : BitVec 64) (a : Nat) : Prop :=
  (a < blockCount B ∧ FrameAt B a) ∧ qwordAt B (786774 + 117 * a) = σ

instance (B : List UInt8) (σ : BitVec 64) (a : Nat) : Decidable (DeclTaken B σ a) := by
  unfold DeclTaken; infer_instance

/-- The declared head vote `j` of the block at index `a`, with the head `hd`, is in the support of
the view of the slot `σ`: the block flags it as support, and the block of its head is in the tree of
the frame and of a slot before `σ`. -/
@[expose] def DeclSupport (B : List UInt8) (σ : BitVec 64) (a j : Nat) (hd : BitVec 64) : Prop :=
  qwordAt B (786828 + (117 * a + 4 * j)) ≠ 0#64 ∧
    (indexOf B hd < blockCount B ∧ FrameAt B (indexOf B hd)) ∧
    (qwordAt B (786774 + 117 * indexOf B hd)).toNat < σ.toNat

instance (B : List UInt8) (σ : BitVec 64) (a j : Nat) (hd : BitVec 64) :
    Decidable (DeclSupport B σ a j hd) := by
  unfold DeclSupport; infer_instance

-- The quadwords of the slot of a block, of the number of its declared head votes, and of the
-- `val` of the first of them.
example : 8 * 786774 = 6294192 ∧ 8 * 786824 = 6294592 ∧ 8 * 786825 = 6294600 ∧
    8 * 786827 = 6294616 ∧ 8 * 786828 = 6294624 := ⟨rfl, rfl, rfl, rfl, rfl⟩

open Classical in
/-- The vote the declared head vote `j` of the block at index `a` gives to the view, for the number
`n` of validators: none for a `val` that is not below `n`, and for a vote the pool of the slot
before does not count. -/
@[expose] noncomputable def declVote (n : Nat) (B : List UInt8) (σ : BitVec 64) (a j : Nat) :
    Option ViewVote :=
  if (qwordAt B (786825 + (117 * a + 4 * j))).toNat < n ∧
      PoolCounted B 788680 (qwordAt B (786825 + (117 * a + 4 * j)))
        (qwordAt B (786827 + (117 * a + 4 * j))) then
    some (qwordAt B (786825 + (117 * a + 4 * j)), qwordAt B (786827 + (117 * a + 4 * j)),
      decide (DeclSupport B σ a j (qwordAt B (786827 + (117 * a + 4 * j)))))
  else none

/-- The votes after the first `j` declared head votes of the block at index `a`, from the votes
`W`. -/
@[expose] noncomputable def declBlockTo (n : Nat) (B : List UInt8) (σ : BitVec 64) (a : Nat)
    (W : List ViewVote) : Nat → List ViewVote
  | 0 => W
  | j + 1 =>
    match declVote n B σ a j with
    | some x => addVote (declBlockTo n B σ a W j) x
    | none => declBlockTo n B σ a W j

/-- The votes after the declared head votes of the first `a` blocks, from the votes `V`. -/
@[expose] noncomputable def declViewTo (n : Nat) (B : List UInt8) (σ : BitVec 64)
    (V : List ViewVote) : Nat → List ViewVote
  | 0 => V
  | a + 1 =>
    if DeclTaken B σ a then
      declBlockTo n B σ a (declViewTo n B σ V a) (qwordAt B (786824 + 117 * a)).toNat
    else declViewTo n B σ V a

/-- The votes of the view table after `.LviewDeclared`, from the votes `V`: no vote more in the
slot 0. -/
@[expose] noncomputable def declaredViewValue (n : Nat) (B : List UInt8) (σ : BitVec 64)
    (V : List ViewVote) : List ViewVote :=
  if σ = 0#64 then V else declViewTo n B σ V (blockCount B)

section
variable {n : Nat} {B : List UInt8} {σ : BitVec 64} {a j : Nat} {V W : List ViewVote}

theorem declBlockTo_none (h : declVote n B σ a j = none) :
    declBlockTo n B σ a W (j + 1) = declBlockTo n B σ a W j := by
  show (match declVote n B σ a j with | some x => _ | none => _) = _
  rw [h]

theorem declBlockTo_some {x : ViewVote} (h : declVote n B σ a j = some x) :
    declBlockTo n B σ a W (j + 1) = addVote (declBlockTo n B σ a W j) x := by
  show (match declVote n B σ a j with | some x => _ | none => _) = _
  rw [h]

theorem length_declBlockTo (n : Nat) (B : List UInt8) (σ : BitVec 64) (a : Nat)
    (W : List ViewVote) : ∀ j, (declBlockTo n B σ a W j).length ≤ W.length + j
  | 0 => Nat.le_refl _
  | j + 1 => by
    have ih := length_declBlockTo n B σ a W j
    cases hx : declVote n B σ a j with
    | none => rw [declBlockTo_none hx]; omega
    | some x =>
      rw [declBlockTo_some hx]
      have := length_addVote_le (declBlockTo n B σ a W j) x
      omega

theorem declViewTo_skip (h : ¬ DeclTaken B σ a) :
    declViewTo n B σ V (a + 1) = declViewTo n B σ V a := by
  show (if DeclTaken B σ a then _ else _) = _
  rw [ite_eq_right h]

theorem declViewTo_take (h : DeclTaken B σ a) :
    declViewTo n B σ V (a + 1) =
      declBlockTo n B σ a (declViewTo n B σ V a) (qwordAt B (786824 + 117 * a)).toNat := by
  show (if DeclTaken B σ a then _ else _) = _
  rw [ite_eq_left h]

/-- Each block gives sixteen votes at most. -/
theorem length_declViewTo (n : Nat) (σ : BitVec 64) (V : List ViewVote)
    (hdecl : ∀ a, a < blockCount B → (qwordAt B (786824 + 117 * a)).toNat ≤ 16) :
    ∀ a, (declViewTo n B σ V a).length ≤ V.length + 16 * a
  | 0 => Nat.le_refl _
  | a + 1 => by
    have ih := length_declViewTo n σ V hdecl a
    by_cases h : DeclTaken B σ a
    · rw [declViewTo_take h]
      have h1 := length_declBlockTo n B σ a (declViewTo n B σ V a)
        (qwordAt B (786824 + 117 * a)).toNat
      have h2 := hdecl a h.1.1
      omega
    · rw [declViewTo_skip h]; omega

open Classical in
theorem declVote_skip {v hd : BitVec 64} (hv : qwordAt B (786825 + (117 * a + 4 * j)) = v)
    (hh : qwordAt B (786827 + (117 * a + 4 * j)) = hd)
    (h : ¬ (v.toNat < n ∧ PoolCounted B 788680 v hd)) : declVote n B σ a j = none := by
  unfold declVote
  rw [hv, hh, ite_eq_right h]

open Classical in
theorem declVote_take {v hd : BitVec 64} {sup : Bool}
    (hv : qwordAt B (786825 + (117 * a + 4 * j)) = v)
    (hh : qwordAt B (786827 + (117 * a + 4 * j)) = hd)
    (h : v.toNat < n ∧ PoolCounted B 788680 v hd)
    (hs : sup = true ↔ DeclSupport B σ a j hd) : declVote n B σ a j = some (v, hd, sup) := by
  unfold declVote
  rw [hv, hh, ite_eq_left h]
  congr 3
  cases sup with
  | true => exact decide_eq_true (hs.1 rfl)
  | false => exact decide_eq_false fun hp => Bool.noConfusion (hs.2 hp)

end

/-! ## The execution -/

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {b bi ba bc : Nat}
  {s : MachineData} {f : StatusFlags} {p q w : BitVec 64} {R : Mem 64 → Prop} {g : Reg64s}
  {m : Mem 64} {B T S : List UInt8} {k : Nat} {ra : Int64}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

/-- A call of `.LpoolCounted`, from a subroutine that has the tables. -/
theorem call_poolCounted {i : Nat} (hd' : P[i]? = some (callTo ".LpoolCounted"))
    (hC : HasAt P poolCounted bc) (h : Setup p q w R g m B T S (k + 1))
    {a : Nat} {v hd : BitVec 64} (ha : a + 49 ≤ 788864) (hN : (qwordAt B a).toNat ≤ 16)
    (hdx : g.get64 .rdx = v) (hcx : g.get64 .rcx = hd)
    (h11 : g.get64 .r11 = p + BitVec.ofNat 64 (8 * a)) (hk : 8 * (k + 1) ≤ S.length)
    (done : ∀ g' f' m' S', Keeps countRegs g g' → Setup p q w R g' m' B T S' (k + 1) →
      SameAbove (k + 1) S S' →
      ((PoolCounted B a v hd ∧ g'.get64 .rax = 1#64) ∨
        (¬ PoolCounted B a v hd ∧ g'.get64 .rax = 0#64)) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  call_state _ hd' (hC.label _ 0 rfl) h.state hk fun m' S' h' hS' hra =>
    poolCounted_exec hC h' ha hN ((get64_set64_ne _ _ (by decide)).trans hdx)
      ((get64_set64_ne _ _ (by decide)).trans hcx) ((get64_set64_ne _ _ (by decide)).trans h11)
      (by rw [hS'.1]; exact hk) hra fun g2 f2 hg2 h2 hres =>
      done _ _ _ _ ((((Keeps.refl (.rsp :: countRegs) g).set (by decide) _).trans hg2).restore
        (h2.rsp.trans h.rsp.symm))
        (h2.tables ((hg2 .rsi (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h.rsi))
          h.tableLength h.tableLe) hS' hres

/-- The registers `.LviewDeclared` keeps on the stack, and those a call can write. -/
private abbrev declRegs : List Reg64 :=
  .rbx :: .r12 :: .r13 :: .r14 :: .r15 :: .rsp :: lockRegs

set_option maxHeartbeats 4000000 in
/-- **`.LviewDeclared`**: the view table gets the declared head votes of the blocks of the slot. -/
theorem viewDeclared_exec (n : Nat) (hn : n < 2 ^ 64) (hQ : HasAt P (viewDeclared n) b)
    (hI : HasAt P blockIndex bi) (hA : HasAt P viewAdd ba) (hC : HasAt P poolCounted bc)
    (h : Setup p q w R g m B T S (k + 7)) (hT : IsTable B T) {V : List ViewVote}
    (hV : ViewTable B T V) (hU : Unsealed T V) (hVl : V.length ≤ 16)
    (hc : blockCount B ≤ 16) (hpool : (qwordAt B 788680).toNat ≤ 16)
    (hdecl : ∀ a, a < blockCount B → (qwordAt B (786824 + 117 * a)).toNat ≤ 16)
    {σ : BitVec 64} (hdx : g.get64 .rdx = σ)
    (hk : 8 * (k + 8) ≤ S.length) (hra : qwordAt S (k + 7) = ra.toBitVec)
    (done : ∀ g' f' m' T' S', Keeps (.rsp :: lockRegs) g g' →
      Setup p q w R g' m' B T' S' (k + 8) → SameAbove (k + 7) S S' →
      ViewTable B T' (declaredViewValue n B σ V) →
      Unsealed T' (declaredViewValue n B σ V) → T'.length = T.length →
      (∀ j, j < 21 ∨ 1110 ≤ j → qwordAt T' j = qwordAt T j) →
      Runs ⟨stateOf s g' f' m', ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have hBl := h.stateLength
  have hbc : blockCount B = (qwordAt B 97).toNat := rfl
  -- The loop over the blocks, with the five registers on the stack `S1`.
  have loop : ∀ S1, SameAbove (k + 7) S S1 → qwordAt S1 (k + 6) = g.get64 .rbx →
      qwordAt S1 (k + 5) = g.get64 .r12 → qwordAt S1 (k + 4) = g.get64 .r13 →
      qwordAt S1 (k + 3) = g.get64 .r14 → qwordAt S1 (k + 2) = g.get64 .r15 →
      ∀ e a g' f' m' T' S', a + e = blockCount B → Keeps declRegs g g' →
      Setup p q w R g' m' B T' S' (k + 2) → SameAbove (k + 2) S1 S' →
      g'.get64 .rbx = σ → g'.get64 .r12 = BitVec.ofNat 64 a →
      g'.get64 .r13 = BitVec.ofNat 64 (117 * a) → ViewTable B T' (declViewTo n B σ V a) →
      Unsealed T' (declViewTo n B σ V a) → T'.length = T.length →
      (∀ j, j < 21 ∨ 1110 ≤ j → qwordAt T' j = qwordAt T j) → σ ≠ 0#64 →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 11)⟩ := by
    intro S1 hS1 hsbx hs12 hs13 hs14 hs15 e
    have hS1l := hS1.1
    induction e with
    | zero =>
      intro a g' f' m' T' S' hi hg h' hSS hbx h12 h13 hV' hU' hl' hsame hσ
      have hS'l := hSS.1
      refine label_step (hQ.code 11 _ rfl) (compare_step (hQ.code 12 _ rfl) (reads_reg h12)
        (reads_mem 97 h'.mem (by omega) h'.stateLe (addr_of h'.rdi rfl) rfl) fun f _ hcf =>
        jae_step _ (hQ.code 13 _ rfl) (hQ.label _ 64 rfl) hcf (fun _ => ?_) fun hlt => ?_)
      · refine label_step (hQ.code 64 _ rfl) (pop_step (hQ.code 65 _ rfl) h'.stack (k := k + 2)
          (by omega) h'.stackLength h'.rsp ((hSS.2 _ (Nat.le_refl _)).trans hs15) ?_)
        have hp1 := h'.pop .r15 (by decide) (g.get64 .r15)
        refine pop_step (hQ.code 66 _ rfl) hp1.stack (k := k + 3) (by omega) hp1.stackLength
          hp1.rsp ((hSS.2 _ (by omega)).trans hs14) ?_
        have hp2 := hp1.pop .r14 (by decide) (g.get64 .r14)
        refine pop_step (hQ.code 67 _ rfl) hp2.stack (k := k + 4) (by omega) hp2.stackLength
          hp2.rsp ((hSS.2 _ (by omega)).trans hs13) ?_
        have hp3 := hp2.pop .r13 (by decide) (g.get64 .r13)
        refine pop_step (hQ.code 68 _ rfl) hp3.stack (k := k + 5) (by omega) hp3.stackLength
          hp3.rsp ((hSS.2 _ (by omega)).trans hs12) ?_
        have hp4 := hp3.pop .r12 (by decide) (g.get64 .r12)
        refine pop_step (hQ.code 69 _ rfl) hp4.stack (k := k + 6) (by omega) hp4.stackLength
          hp4.rsp ((hSS.2 _ (by omega)).trans hsbx) ?_
        have hp5 := hp4.pop .rbx (by decide) (g.get64 .rbx)
        refine label_step (hQ.code 70 _ rfl) (return_sub (hQ.code 71 _ rfl) hp5 (by omega)
          (((hSS.2 _ (by omega)).trans (hS1.2 _ (Nat.le_refl _))).trans hra) fun h'' => ?_)
        have ea : a = blockCount B := by omega
        have hval : declaredViewValue n B σ V = declViewTo n B σ V a := by
          unfold declaredViewValue; rw [ite_eq_right hσ, ea]
        rw [← hval] at hV' hU'
        refine done _ _ _ _ _ ?_ h'' (hS1.trans (hSS.mono (by omega))) hV' hU' hl' hsame
        refine ((((Keeps.restore (Keeps.restore ((((((((((((hg.set (by decide) _).set (by decide)
          _).set (by decide) _).set (by decide) _).set (by decide) _).set (by decide) _).set
          (by decide) _).set (by decide) _).set (by decide) _).set (by decide) _).set (by decide)
          _) : Keeps declRegs g _) ?_) ?_).restore ?_).restore ?_).restore ?_) <;>
          repeat (first | rw [get64_set64_self] | rw [get64_set64_ne _ _ (by decide)])
      · rw [toNat_small (by omega), ← hbc] at hlt; omega
    | succ e ih =>
      intro a g' f' m' T' S' hi hg h' hSS hbx h12 h13 hV' hU' hl' hsame hσ
      have hS'l := hSS.1
      have haC : a < blockCount B := by omega
      have ha16 : a < 16 := by omega
      have hT' : IsTable B T' := hT.of_same fun j hj => hsame j (.inl hj)
      have hWl := length_declViewTo n σ V hdecl a
      have hT'l := hV'.length
      refine label_step (hQ.code 11 _ rfl) (compare_step (hQ.code 12 _ rfl) (reads_reg h12)
        (reads_mem 97 h'.mem (by omega) h'.stateLe (addr_of h'.rdi rfl) rfl) fun f _ hcf =>
        jae_step _ (hQ.code 13 _ rfl) (hQ.label _ 64 rfl) hcf (fun hge => ?_) fun _ => ?_)
      · rw [toNat_small (by omega), ← hbc] at hge; omega
      -- The end of the turn of the block.
      have next : ∀ g3 f3 m3 T3 S3, Keeps (.r14 :: .r15 :: lockRegs) g' g3 →
          Setup p q w R g3 m3 B T3 S3 (k + 2) → SameAbove (k + 2) S' S3 →
          ViewTable B T3 (declViewTo n B σ V (a + 1)) →
          Unsealed T3 (declViewTo n B σ V (a + 1)) → T3.length = T.length →
          (∀ j, j < 21 ∨ 1110 ≤ j → qwordAt T3 j = qwordAt T j) →
          Runs ⟨stateOf s g3 f3 m3, (exe).addrOf (b + 60)⟩ := by
        intro g3 f3 m3 T3 S3 hg3 h3 hS3 hV3 hU3 hl3 hs3
        refine label_step (hQ.code 60 _ rfl) (inc_step (hQ.code 61 _ rfl)
          (v := BitVec.ofNat 64 (a + 1)) (by rw [hg3 .r12 (by decide), h12]; exact ofNat_succ a)
          fun f => add_const_step (hQ.code 62 _ rfl) (w := BitVec.ofNat 64 (117 * (a + 1)))
            (by
              rw [get64_set64_ne _ _ (by decide), hg3 .r13 (by decide), h13]
              exact (BitVec.ofNat_add (117 * a) 117).symm) fun f =>
            jump_step _ (hQ.code 63 _ rfl) (hQ.label _ 11 rfl) ?_)
        exact ih (a + 1) _ _ _ _ _ (by omega)
          (((hg.trans (hg3.mono (by decide))).set (by decide) _).set (by decide) _)
          (h3.keeps (l := [.r12, .r13]) (by keeps_set) (by decide)) (hSS.trans hS3)
          ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
            ((hg3 .rbx (by decide)).trans hbx)))
          ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
          (get64_set64_self _ _ _) hV3 hU3 hl3 hs3 hσ
      -- The block gives no vote to the view.
      have skip : ∀ g3 f3, Keeps (.r14 :: .r15 :: lockRegs) g' g3 → ¬ DeclTaken B σ a →
          Runs ⟨stateOf s g3 f3 m', (exe).addrOf (b + 60)⟩ := fun g3 f3 hg3 hno =>
        next _ _ _ _ _ hg3 (h'.keeps hg3 (by decide)) (SameAbove.refl _ _)
          (by rw [declViewTo_skip hno]; exact hV') (by rw [declViewTo_skip hno]; exact hU')
          hl' hsame
      refine const_step (hQ.code 14 _ rfl) (c := 1#64) rfl (shlx_step (hQ.code 15 _ rfl)
        (x := 1#64) (k := a) (get64_set64_self _ _ _)
        ((congrArg BitVec.toNat ((get64_set64_ne _ _ (by decide)).trans h12)).trans
          (toNat_small (by omega))) (by omega) ?_)
      refine regs_named fun g1 e1 => ?_
      have hg1 : Keeps [.rax] g' g1 := by rw [e1]; keeps_set
      have hax1 : g1.get64 .rax = 1#64 <<< a := by rw [e1]; reg_read
      clear e1
      have h1 := h'.keeps hg1 (by decide)
      refine test_bits_step (hQ.code 16 _ rfl) (reads_reg hax1)
        (reads_mem 17 h1.table (by omega) h1.tableLe (addr_of h1.rsi rfl) rfl) fun f hz =>
        jz_step _ (hQ.code 17 _ rfl) (hQ.label _ 60 rfl) hz (fun h0 => ?_) fun h0 => ?_
      · exact skip _ _ (hg1.mono (by decide)) fun ht =>
          (hT'.frame.test' (i := a) (by omega)).1 h0 ht.1
      have hfr := Classical.not_not.1 (mt (hT'.frame.test' (i := a) (by omega)).2 h0)
      refine compare_step (hQ.code 18 _ rfl) (reads_index (786774 + 117 * a) h1.mem (by omega)
        h1.stateLe (addr_index (b := 786774) (i := 117 * a) h1.rdi
          ((hg1 .r13 (by decide)).trans h13) rfl) rfl)
        (reads_reg ((hg1 .rbx (by decide)).trans hbx)) fun f hz _ =>
        jnz_step _ (hQ.code 19 _ rfl) (hQ.label _ 60 rfl) hz (fun hne => ?_) fun hslot => ?_
      · exact skip _ _ (hg1.mono (by decide)) fun ht => hne ht.2
      have hTaken : DeclTaken B σ a := ⟨hfr, hslot⟩
      have hW1 := declViewTo_take (n := n) (V := V) hTaken
      have hN16 := hdecl a haC
      generalize hN : (qwordAt B (786824 + 117 * a)).toNat = N at hW1 hN16
      generalize declViewTo n B σ V a = W at hV' hU' hWl hW1
      -- The loop over the declared head votes of the block.
      have votes : ∀ e j g2 f2 m2 T2 S2, j + e = N → Keeps (.r14 :: .r15 :: lockRegs) g' g2 →
          Setup p q w R g2 m2 B T2 S2 (k + 2) → SameAbove (k + 2) S' S2 →
          g2.get64 .r14 = BitVec.ofNat 64 j → g2.get64 .r15 = BitVec.ofNat 64 (117 * a + 4 * j) →
          ViewTable B T2 (declBlockTo n B σ a W j) → Unsealed T2 (declBlockTo n B σ a W j) →
          T2.length = T.length → (∀ j, j < 21 ∨ 1110 ≤ j → qwordAt T2 j = qwordAt T j) →
          Runs ⟨stateOf s g2 f2 m2, (exe).addrOf (b + 22)⟩ := by
        intro e
        induction e with
        | zero =>
          intro j g2 f2 m2 T2 S2 hj hg2 h2 hS2 h14 h15 hV2 hU2 hl2 hs2
          have ej : j = N := by omega
          refine label_step (hQ.code 22 _ rfl) (compare_step (hQ.code 23 _ rfl) (reads_reg h14)
            (reads_index (786824 + 117 * a) h2.mem (by omega) h2.stateLe
              (addr_index (b := 786824) (i := 117 * a) h2.rdi
                ((hg2 .r13 (by decide)).trans h13) rfl) rfl) fun f _ hcf =>
            jae_step _ (hQ.code 24 _ rfl) (hQ.label _ 60 rfl) hcf (fun _ => ?_) fun hlt => ?_)
          · rw [ej, ← hW1] at hV2 hU2
            exact next _ _ _ _ _ hg2 h2 hS2 hV2 hU2 hl2 hs2
          · rw [toNat_small (by omega), hN] at hlt; omega
        | succ e ihv =>
          intro j g2 f2 m2 T2 S2 hj hg2 h2 hS2 h14 h15 hV2 hU2 hl2 hs2
          have hjN : j < N := by omega
          have hS2l := hS2.1
          have hT2 : IsTable B T2 := hT.of_same fun j hj => hs2 j (.inl hj)
          have hbx2 := (hg2 .rbx (by decide)).trans hbx
          have hlenW := length_declBlockTo n B σ a W j
          have hT2l := hV2.length
          refine label_step (hQ.code 22 _ rfl) (compare_step (hQ.code 23 _ rfl) (reads_reg h14)
            (reads_index (786824 + 117 * a) h2.mem (by omega) h2.stateLe
              (addr_index (b := 786824) (i := 117 * a) h2.rdi
                ((hg2 .r13 (by decide)).trans h13) rfl) rfl) fun f _ hcf =>
            jae_step _ (hQ.code 24 _ rfl) (hQ.label _ 60 rfl) hcf (fun hge => ?_) fun _ => ?_)
          · rw [toNat_small (by omega), hN] at hge; omega
          -- The end of the turn of the vote.
          have nextV : ∀ g3 f3 m3 T3 S3, Keeps lockRegs g2 g3 →
              Setup p q w R g3 m3 B T3 S3 (k + 2) → SameAbove (k + 2) S2 S3 →
              ViewTable B T3 (declBlockTo n B σ a W (j + 1)) →
              Unsealed T3 (declBlockTo n B σ a W (j + 1)) → T3.length = T.length →
              (∀ j, j < 21 ∨ 1110 ≤ j → qwordAt T3 j = qwordAt T j) →
              Runs ⟨stateOf s g3 f3 m3, (exe).addrOf (b + 56)⟩ := by
            intro g3 f3 m3 T3 S3 hg3 h3 hS3 hV3 hU3 hl3 hs3
            refine label_step (hQ.code 56 _ rfl) (inc_step (hQ.code 57 _ rfl)
              (v := BitVec.ofNat 64 (j + 1))
              (by rw [hg3 .r14 (by decide), h14]; exact ofNat_succ j)
              fun f => add_const_step (hQ.code 58 _ rfl)
                (w := BitVec.ofNat 64 (117 * a + 4 * (j + 1)))
                (by
                  rw [get64_set64_ne _ _ (by decide), hg3 .r15 (by decide), h15]
                  exact (BitVec.ofNat_add (117 * a + 4 * j) 4).symm) fun f =>
                jump_step _ (hQ.code 59 _ rfl) (hQ.label _ 22 rfl) ?_)
            exact ihv (j + 1) _ _ _ _ _ (by omega)
              (((hg2.trans (hg3.mono (by decide))).set (by decide) _).set (by decide) _)
              (h3.keeps (l := [.r14, .r15]) (by keeps_set) (by decide)) (hS2.trans hS3)
              ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
              (get64_set64_self _ _ _) hV3 hU3 hl3 hs3
          -- The vote gives none to the view.
          have skipV : ∀ g3 f3 m3 S3, Keeps lockRegs g2 g3 →
              Setup p q w R g3 m3 B T2 S3 (k + 2) → SameAbove (k + 2) S2 S3 →
              declVote n B σ a j = none →
              Runs ⟨stateOf s g3 f3 m3, (exe).addrOf (b + 56)⟩ :=
            fun g3 f3 m3 S3 hg3 h3 hS3 hnone =>
            nextV _ _ _ _ _ hg3 h3 hS3 (by rw [declBlockTo_none hnone]; exact hV2)
              (by rw [declBlockTo_none hnone]; exact hU2) hl2 hs2
          generalize hv : qwordAt B (786825 + (117 * a + 4 * j)) = v
          generalize hh : qwordAt B (786827 + (117 * a + 4 * j)) = hd
          refine mov_step (hQ.code 25 _ rfl) (reads_index (786825 + (117 * a + 4 * j)) h2.mem
            (by omega) h2.stateLe (addr_index (b := 786825) (i := 117 * a + 4 * j) h2.rdi h15 rfl)
            hv) (const_step (hQ.code 26 _ rfl) (c := BitVec.ofNat 64 n) Int64.toBitVec_ofNat'
            (cmp_step (hQ.code 27 _ rfl) (v := v) (w := BitVec.ofNat 64 n)
              ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
              (get64_set64_self _ _ _) fun f _ hcf =>
              jae_step _ (hQ.code 28 _ rfl) (hQ.label _ 56 rfl) hcf (fun hge => ?_) fun hlt => ?_))
          · rw [toNat_small hn] at hge
            exact skipV _ _ _ _ (by unfold lockRegs; keeps_set)
              (h2.keeps (l := [.rdx, .rax]) (by keeps_set) (by decide)) (SameAbove.refl _ _)
              (declVote_skip hv hh fun hc' => hge hc'.1)
          rw [toNat_small hn] at hlt
          refine regs_named fun g3 e3 => ?_
          have hg3 : Keeps [.rax, .rdx] g2 g3 := by rw [e3]; keeps_set
          have hdx3 : g3.get64 .rdx = v := by rw [e3]; reg_read
          clear e3
          have h3 := h2.keeps hg3 (by decide)
          refine mov_step (hQ.code 29 _ rfl) (reads_index (786827 + (117 * a + 4 * j)) h3.mem
            (by omega) h3.stateLe (addr_index (b := 786827) (i := 117 * a + 4 * j) h3.rdi
              ((hg3 .r15 (by decide)).trans h15) rfl) hh)
            (lea_step (hQ.code 30 _ rfl) (v := p + BitVec.ofNat 64 (8 * 788680))
              (addr_of ((get64_set64_ne _ _ (by decide)).trans h3.rdi) rfl) ?_)
          refine regs_named fun g4 e4 => ?_
          have hg4 : Keeps [.rcx, .r11] g3 g4 := by rw [e4]; keeps_set
          have hcx4 : g4.get64 .rcx = hd := by rw [e4]; reg_read
          have h114 : g4.get64 .r11 = p + BitVec.ofNat 64 (8 * 788680) := by rw [e4]; reg_read
          clear e4
          have h4 := h3.keeps hg4 (by decide)
          have hdx4 := (hg4 .rdx (by decide)).trans hdx3
          have hg24 : Keeps lockRegs g2 g4 := (hg3.mono (by decide)).trans (hg4.mono (by decide))
          refine call_poolCounted (hQ.code 31 _ rfl) hC h4 (a := 788680) (by omega) hpool hdx4
            hcx4 h114 (by rw [hS2l, hS'l, hS1l]; omega) fun g5 f5 m5 S5 hg5 h5 hS5 hres => ?_
          have hS5l := hS5.1
          have hg25 : Keeps lockRegs g2 g5 := hg24.trans (hg5.mono (by decide))
          have hdx5 := (hg5 .rdx (by decide)).trans hdx4
          have hcx5 := (hg5 .rcx (by decide)).trans hcx4
          rcases hres with ⟨hcnt, hax5⟩ | ⟨hcnt, hax5⟩
          swap
          · refine test_step (hQ.code 32 _ rfl) hax5 fun f hz =>
              jz_step _ (hQ.code 33 _ rfl) (hQ.label _ 56 rfl) hz (fun _ => ?_)
                fun hne => absurd rfl hne
            exact skipV _ _ _ _ hg25 h5 hS5 (declVote_skip hv hh fun hc' => hcnt hc'.2)
          refine test_step (hQ.code 32 _ rfl) hax5 fun f hz =>
            jz_step _ (hQ.code 33 _ rfl) (hQ.label _ 56 rfl) hz
              (fun h0 => absurd h0 (by decide)) fun _ => ?_
          refine mov_step (hQ.code 34 _ rfl) (reads_reg hdx5) (mov_step (hQ.code 35 _ rfl)
            (reads_reg ((get64_set64_ne _ _ (by decide)).trans hcx5))
            (clear_step (hQ.code 36 _ rfl) fun f => ?_))
          refine regs_named fun g6 e6 => ?_
          have hg6 : Keeps [.r9, .r10, .r11] g5 g6 := by rw [e6]; keeps_set
          have h106 : g6.get64 .r10 = v := by rw [e6]; reg_read
          have h116 : g6.get64 .r11 = hd := by rw [e6]; reg_read
          have h96 : g6.get64 .r9 = flagsOf false false false := by
            rw [e6]; exact get64_set64_self _ _ _
          clear e6
          have h6 := h5.keeps hg6 (by decide)
          have hg26 : Keeps lockRegs g2 g6 := hg25.trans (hg6.mono (by decide))
          have hbx6 := (hg26 .rbx (by decide)).trans hbx2
          have h156 := (hg26 .r15 (by decide)).trans h15
          -- The vote goes to the table.
          have add : ∀ g8 f8 m8 S8 (sup : Bool), Keeps [.rax, .rcx, .rdx, .r8, .r9] g6 g8 →
              Setup p q w R g8 m8 B T2 S8 (k + 2) → SameAbove (k + 2) S5 S8 →
              g8.get64 .r9 = flagsOf sup false false →
              (sup = true ↔ DeclSupport B σ a j hd) →
              Runs ⟨stateOf s g8 f8 m8, (exe).addrOf (b + 51)⟩ := by
            intro g8 f8 m8 S8 sup hg8 h8 hS8 h98 hsup
            have hx : declVote n B σ a j = some (v, hd, sup) :=
              declVote_take hv hh ⟨hlt, hcnt⟩ hsup
            refine label_step (hQ.code 51 _ rfl) (mov_step (hQ.code 52 _ rfl)
              (reads_reg ((hg8 .r10 (by decide)).trans h106)) (mov_step (hQ.code 53 _ rfl)
              (reads_reg ((get64_set64_ne _ _ (by decide)).trans
                ((hg8 .r11 (by decide)).trans h116))) (mov_step (hQ.code 54 _ rfl)
              (reads_reg ((get64_set64_ne _ _ (by decide)).trans
                ((get64_set64_ne _ _ (by decide)).trans h98))) ?_)))
            refine call_viewAdd (hQ.code 55 _ rfl) hA hI
              (h8.keeps (l := [.rdx, .rcx, .r8]) (by keeps_set) (by decide)) hV2 hU2 hc
              (v, hd, sup)
              ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
                (get64_set64_self _ _ _)))
              ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
              (get64_set64_self _ _ _)
              (by have := length_addVote_le (declBlockTo n B σ a W j) (v, hd, sup); omega)
              (by rw [hS8.1, hS5l, hS2l, hS'l, hS1l]; omega)
              fun g9 f9 m9 T9 S9 hg9 h9 hS9 hV9 hU9 hl9 hs9 => ?_
            rw [← declBlockTo_some hx] at hV9 hU9
            exact nextV _ _ _ _ _ ((hg26.trans ((((hg8.mono (by decide)).set (by decide) _).set
              (by decide) _).set (by decide) _)).trans hg9) h9 ((hS5.trans hS8).trans hS9) hV9 hU9
              (hl9.trans hl2) fun j hj => (hs9 j hj).trans (hs2 j hj)
          -- The vote is not in the support.
          have nosup : ∀ g8 f8 m8 S8, Keeps [.rax, .rcx, .rdx, .r8] g6 g8 →
              Setup p q w R g8 m8 B T2 S8 (k + 2) → SameAbove (k + 2) S5 S8 →
              ¬ DeclSupport B σ a j hd →
              Runs ⟨stateOf s g8 f8 m8, (exe).addrOf (b + 51)⟩ := fun g8 f8 m8 S8 hg8 h8 hS8 hno =>
            add _ _ _ _ false (hg8.mono (by decide)) h8 hS8 ((hg8 .r9 (by decide)).trans h96)
              ⟨fun hf => Bool.noConfusion hf, fun hp => absurd hp hno⟩
          refine compare_step (hQ.code 37 _ rfl) (reads_index (786828 + (117 * a + 4 * j)) h6.mem
            (by omega) h6.stateLe (addr_index (b := 786828) (i := 117 * a + 4 * j) h6.rdi h156
              rfl) rfl) (reads_const (v := 0#64) rfl) fun f hz _ =>
            jz_step _ (hQ.code 38 _ rfl) (hQ.label _ 51 rfl) hz (fun hf0 => ?_) fun hf1 => ?_
          · exact nosup _ _ _ _ (Keeps.refl _ _) h6 (SameAbove.refl _ _) fun hp => hp.1 hf0
          -- The head of the vote.
          generalize hx : indexOf B hd = x
          have hle : x ≤ 16 := by rw [← hx]; exact indexOf_le hc hd
          refine mov_step (hQ.code 39 _ rfl) (reads_reg h116) ?_
          refine call_blockIndex (hQ.code 40 _ rfl) hI
            (h6.keeps (l := [.rdx]) (by keeps_set) (by decide)) (get64_set64_self _ _ _) hc
            (by rw [hS5l, hS2l, hS'l, hS1l]; omega) fun g7 f7 m7 S7 hg7 h7 hS7 hax7 => ?_
          rw [hx] at hax7
          have hg67 : Keeps [.rax, .rcx, .rdx, .r8] g6 g7 :=
            ((Keeps.refl _ g6).set (by decide) _).trans (hg7.mono (by decide))
          clear hg7
          refine const_step (hQ.code 41 _ rfl) (c := 1#64) rfl (shlx_step (hQ.code 42 _ rfl)
            (x := 1#64) (k := x) (get64_set64_self _ _ _)
            ((congrArg BitVec.toNat ((get64_set64_ne _ _ (by decide)).trans hax7)).trans
              (toNat_small (by omega))) (by omega)
            (test_bits_step (hQ.code 43 _ rfl) (reads_reg (v := 1#64 <<< x)
              (get64_set64_self _ _ _))
              (reads_mem 17 h7.table (by omega) h7.tableLe
                (addr_of ((get64_set64_ne _ _ (by decide)).trans
                  ((get64_set64_ne _ _ (by decide)).trans h7.rsi)) rfl) rfl) fun f hz =>
              jz_step _ (hQ.code 44 _ rfl) (hQ.label _ 51 rfl) hz (fun h0 => ?_) fun h0 => ?_))
          · refine nosup _ _ _ _ ((hg67.set (by decide) _).set (by decide) _)
              (h7.keeps (l := [.rcx]) (by keeps_set) (by decide)) hS7 fun hp => ?_
            have h3' := hp.2.1
            rw [hx] at h3'
            exact (hT2.frame.test' (by omega)).1 h0 h3'
          have hfrx := Classical.not_not.1 (mt (hT2.frame.test' (i := x) (by omega)).2 h0)
          have hx16 : x < 16 := by have := hfrx.1; omega
          refine mov_step (hQ.code 45 _ rfl) (reads_reg (v := BitVec.ofNat 64 x)
            ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
              hax7))) (const_step (hQ.code 46 _ rfl) (c := BitVec.ofNat 64 117) rfl
            (mulx_step (hQ.code 47 _ rfl) (x := BitVec.ofNat 64 x) (y := BitVec.ofNat 64 117)
              (w := BitVec.ofNat 64 (117 * x))
              ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
              (get64_set64_self _ _ _)
              (by rw [toNat_small (by omega), toNat_small (by decide), toNat_small (by omega)])
              fun u => ?_))
          refine regs_named fun g8 e8 => ?_
          have hg78 : Keeps [.rcx, .rdx, .r8] g7 g8 := by rw [e8]; keeps_set
          have hcx8 : g8.get64 .rcx = BitVec.ofNat 64 (117 * x) := by rw [e8]; reg_read
          clear e8
          have h8 := h7.keeps hg78 (by decide)
          have hg68 : Keeps [.rax, .rcx, .rdx, .r8] g6 g8 := hg67.trans (hg78.mono (by decide))
          refine compare_step (hQ.code 48 _ rfl) (reads_index (786774 + 117 * x) h8.mem
            (by omega) h8.stateLe (addr_index (b := 786774) (i := 117 * x) h8.rdi hcx8 rfl) rfl)
            (reads_reg ((hg68 .rbx (by decide)).trans hbx6)) fun f _ hcf =>
            jae_step _ (hQ.code 49 _ rfl) (hQ.label _ 51 rfl) hcf (fun hge => ?_) fun hsl => ?_
          · refine nosup _ _ _ _ hg68 h8 hS7 fun hp => ?_
            have h3' := hp.2.2
            rw [hx] at h3'
            exact hge h3'
          refine const_step (hQ.code 50 _ rfl) (c := 1#64) rfl
            (add _ _ _ _ true ((hg68.mono (by decide)).set (by decide) _)
              (h8.keeps (l := [.r9]) (by keeps_set) (by decide)) hS7
              (get64_set64_self _ _ _) ⟨fun _ => ?_, fun _ => rfl⟩)
          unfold DeclSupport
          rw [hx]
          exact ⟨hf1, hfrx, hsl⟩
      -- The first vote of the block.
      refine clear_step (hQ.code 20 _ rfl) fun f => mov_step (hQ.code 21 _ rfl)
        (reads_reg ((get64_set64_ne _ _ (by decide)).trans ((hg1 .r13 (by decide)).trans h13)))
        ?_
      exact votes N 0 _ _ _ _ _ (Nat.zero_add N)
        (((hg1.mono (by decide)).set (by decide) _).set (by decide) _)
        (h1.keeps (l := [.r14, .r15]) (by keeps_set) (by decide)) (SameAbove.refl _ _)
        ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
        (get64_set64_self _ _ _) hV' hU' hl' hsame
  -- The start: nothing in the slot 0, and the registers go on the stack.
  refine label_step (hQ.code 0 _ rfl) (test_step (hQ.code 1 _ rfl) hdx fun f hz =>
    jz_step _ (hQ.code 2 _ rfl) (hQ.label _ 70 rfl) hz (fun hσ => ?_) fun hσ => ?_)
  · refine label_step (hQ.code 70 _ rfl) (return_sub (hQ.code 71 _ rfl) h hk hra fun h'' => ?_)
    have hval : declaredViewValue n B σ V = V := by
      unfold declaredViewValue; rw [ite_eq_left hσ]
    rw [← hval] at hV hU
    exact done _ _ _ _ _ (by unfold lockRegs; keeps_set) h'' (SameAbove.refl _ _) hV hU rfl
      fun _ _ => rfl
  refine push_step (hQ.code 3 _ rfl) h.stack (k := k + 6) (by omega) h.stackLength h.rsp
    (v := g.get64 .rbx) rfl fun m2 hm2 => ?_
  have h2 := (h.setStack hm2 (length_setQword _ (by omega))).move (k + 6)
  refine push_step (hQ.code 4 _ rfl) h2.stack (k := k + 5) (by qword_bound) h2.stackLength h2.rsp
    (v := g.get64 .r12) (get64_set64_ne _ _ (by decide)) fun m3 hm3 => ?_
  have h3 := (h2.setStack hm3 (length_setQword _ (by qword_bound))).move (k + 5)
  refine push_step (hQ.code 5 _ rfl) h3.stack (k := k + 4) (by qword_bound) h3.stackLength h3.rsp
    (v := g.get64 .r13) (by repeat rw [get64_set64_ne _ _ (by decide)])
    fun m4 hm4 => ?_
  have h4 := (h3.setStack hm4 (length_setQword _ (by qword_bound))).move (k + 4)
  refine push_step (hQ.code 6 _ rfl) h4.stack (k := k + 3) (by qword_bound) h4.stackLength h4.rsp
    (v := g.get64 .r14) (by repeat rw [get64_set64_ne _ _ (by decide)])
    fun m5 hm5 => ?_
  have h5 := (h4.setStack hm5 (length_setQword _ (by qword_bound))).move (k + 3)
  refine push_step (hQ.code 7 _ rfl) h5.stack (k := k + 2) (by qword_bound) h5.stackLength h5.rsp
    (v := g.get64 .r15) (by repeat rw [get64_set64_ne _ _ (by decide)])
    fun m6 hm6 => ?_
  have h6 := (h5.setStack hm6 (length_setQword _ (by qword_bound))).move (k + 2)
  have hS1 : SameAbove (k + 7) S (setQword (setQword (setQword (setQword (setQword S (k + 6)
      (g.get64 .rbx)) (k + 5) (g.get64 .r12)) (k + 4) (g.get64 .r13)) (k + 3) (g.get64 .r14))
      (k + 2) (g.get64 .r15)) :=
    ((((SameAbove.set _ (by omega) (by omega)).trans
      (SameAbove.set _ (by qword_bound) (by omega))).trans
      (SameAbove.set _ (by qword_bound) (by omega))).trans
      (SameAbove.set _ (by qword_bound) (by omega))).trans
      (SameAbove.set _ (by qword_bound) (by omega))
  have saved : qwordAt (setQword (setQword (setQword (setQword (setQword S (k + 6)
      (g.get64 .rbx)) (k + 5) (g.get64 .r12)) (k + 4) (g.get64 .r13)) (k + 3) (g.get64 .r14))
      (k + 2) (g.get64 .r15)) (k + 6) = g.get64 .rbx ∧
      qwordAt (setQword (setQword (setQword (setQword (setQword S (k + 6)
      (g.get64 .rbx)) (k + 5) (g.get64 .r12)) (k + 4) (g.get64 .r13)) (k + 3) (g.get64 .r14))
      (k + 2) (g.get64 .r15)) (k + 5) = g.get64 .r12 ∧
      qwordAt (setQword (setQword (setQword (setQword (setQword S (k + 6)
      (g.get64 .rbx)) (k + 5) (g.get64 .r12)) (k + 4) (g.get64 .r13)) (k + 3) (g.get64 .r14))
      (k + 2) (g.get64 .r15)) (k + 4) = g.get64 .r13 ∧
      qwordAt (setQword (setQword (setQword (setQword (setQword S (k + 6)
      (g.get64 .rbx)) (k + 5) (g.get64 .r12)) (k + 4) (g.get64 .r13)) (k + 3) (g.get64 .r14))
      (k + 2) (g.get64 .r15)) (k + 3) = g.get64 .r14 ∧
      qwordAt (setQword (setQword (setQword (setQword (setQword S (k + 6)
      (g.get64 .rbx)) (k + 5) (g.get64 .r12)) (k + 4) (g.get64 .r13)) (k + 3) (g.get64 .r14))
      (k + 2) (g.get64 .r15)) (k + 2) = g.get64 .r15 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      repeat first
        | rw [qwordAt_setQword_self _ (by qword_bound)]
        | rw [qwordAt_setQword_ne _ (by qword_bound) (by omega)]
  generalize setQword (setQword (setQword (setQword (setQword S (k + 6)
      (g.get64 .rbx)) (k + 5) (g.get64 .r12)) (k + 4) (g.get64 .r13)) (k + 3) (g.get64 .r14))
      (k + 2) (g.get64 .r15) = S1 at h6 hS1 saved
  obtain ⟨sv1, sv2, sv3, sv4, sv5⟩ := saved
  refine regs_named fun gA eA => ?_
  have hgA : Keeps [.rsp] g gA := by
    rw [eA]
    exact (((((Keeps.refl _ g).set (by decide) _).set (by decide) _).set (by decide) _).set
      (by decide) _).set (by decide) _
  rw [← eA] at h6
  clear eA
  refine mov_step (hQ.code 8 _ rfl) (reads_reg ((hgA .rdx (by decide)).trans hdx))
    (clear_step (hQ.code 9 _ rfl) fun f => clear_step (hQ.code 10 _ rfl) fun f => ?_)
  refine loop S1 hS1 sv1 sv2 sv3 sv4 sv5 _ 0 _ _ _ _ _ (Nat.zero_add _)
    ((((hgA.mono (by decide)).set (by decide) _).set (by decide) _).set (by decide) _)
    (h6.keeps (l := [.rbx, .r12, .r13]) (by keeps_set) (by decide))
    (SameAbove.refl _ _) ?_ ?_ ?_ hV hU rfl (fun _ _ => rfl) hσ <;>
    repeat (first | rw [get64_set64_self] | rw [get64_set64_ne _ _ (by decide)])

/-- A call of `.LviewDeclared`. -/
theorem call_viewDeclared (n : Nat) (hn : n < 2 ^ 64) {i : Nat}
    (hd : P[i]? = some (callTo ".LviewDeclared")) (hQ : HasAt P (viewDeclared n) b)
    (hI : HasAt P blockIndex bi) (hA : HasAt P viewAdd ba) (hC : HasAt P poolCounted bc)
    (h : Setup p q w R g m B T S (k + 8)) (hT : IsTable B T) {V : List ViewVote}
    (hV : ViewTable B T V) (hU : Unsealed T V) (hVl : V.length ≤ 16)
    (hc : blockCount B ≤ 16) (hpool : (qwordAt B 788680).toNat ≤ 16)
    (hdecl : ∀ a, a < blockCount B → (qwordAt B (786824 + 117 * a)).toNat ≤ 16)
    {σ : BitVec 64} (hdx : g.get64 .rdx = σ) (hk : 8 * (k + 8) ≤ S.length)
    (done : ∀ g' f' m' T' S', Keeps lockRegs g g' →
      Setup p q w R g' m' B T' S' (k + 8) → SameAbove (k + 8) S S' →
      ViewTable B T' (declaredViewValue n B σ V) →
      Unsealed T' (declaredViewValue n B σ V) → T'.length = T.length →
      (∀ j, j < 21 ∨ 1110 ≤ j → qwordAt T' j = qwordAt T j) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  call_sub _ hd (hQ.label _ 0 rfl) h hk fun m' S' h' hS' hra =>
    viewDeclared_exec n hn hQ hI hA hC h' hT hV hU hVl hc hpool hdecl
      ((get64_set64_ne _ _ (by decide)).trans hdx) (by rw [hS'.1]; exact hk) hra
      fun g2 f2 m2 T2 S2 hg2 h2 hS2 hV2 hU2 hl hs =>
      done _ _ _ _ _ ((((Keeps.refl (.rsp :: lockRegs) g).set (by decide) _).trans hg2).restore
        (h2.rsp.trans h.rsp.symm)) h2 (hS'.trans (hS2.mono (Nat.le_succ _))) hV2 hU2 hl hs

end

end GoldilocksAsm
