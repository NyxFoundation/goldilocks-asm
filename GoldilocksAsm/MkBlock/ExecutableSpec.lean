module

public import GoldilocksAsm.MkBlock.Executable
public import GoldilocksAsm.Common.Ac.BasicSpec
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Node.Handlers

/-! # The block of a proposal on abstract values agrees with the abstract specification

`mkBlockExecutable` (`MkBlock/Executable.lean`) computes the block of a proposal on the abstract
value of a concrete state with all its parts. This file proves `mkBlockExecutable_spec`: for a
concrete state that satisfies the representation invariant and every store the concrete state is in
the abstraction relation with, the function rejects exactly in the cases it names, and the block it
returns has the `root`, `parent`, `slot`, `proposer` and attestations of the block `Node.mkBlock`
makes, when the digest the caller passed is the digest of the content of that block.

The attestations of that block are those of the pool that are valid against the chain state of the
parent and that no block of the chain of the parent carried; a concrete state keeps what each block
carried in the metadata of the blocks (`onChain_iff`, `proposalAtts_eq`). Nothing here depends on
the machine. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-- Each pair of two lists in a relation, as they are zipped, is in the relation. -/
private theorem zip_rel {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ x ∈ l₁.zip l₂, R x.1 x.2
  | _, _, .nil, _, hx => nomatch hx
  | _, _, .cons h t, x, hx => by
    rcases List.mem_cons.1 hx with e | hx
    · rw [e]; exact h
    · exact zip_rel t x hx

/-- Each element of the first of two lists in a relation is zipped with one of the second. -/
private theorem zip_left {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ a ∈ l₁, ∃ b, (a, b) ∈ l₁.zip l₂
  | _, _, .nil, _, ha => nomatch ha
  | _, _, .cons (b := b) _ t, a, ha => by
    rcases List.mem_cons.1 ha with e | ha
    · exact ⟨b, by rw [e]; exact List.mem_cons_self⟩
    · obtain ⟨b', hb'⟩ := zip_left t a ha
      exact ⟨b', List.mem_cons_of_mem _ hb'⟩

section Proposal

variable {sp : AC.ACParams} {v : AbsNodeValue sp.n}
  {st : Store sp.toParams (AC.Payload sp.n)}

/-- **The attestations on a chain.** For a block the store holds, an attestation is on its chain
exactly when `onChainValue` says so of its root. -/
theorem onChain_iff (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree) (hI : AbsMeta v st)
    {H : NodeBlock sp.toParams (AC.Payload sp.n)} (hH : st.blocks H.root = some H)
    (a : FG.Att sp.n) : st.OnChain H a ↔ onChainValue v H.root a = true := by
  unfold Store.OnChain onChainValue
  rw [List.any_eq_true]
  constructor
  · rintro ⟨X, hX, hanc, ha⟩
    have hX' : st.blocks X.root = some X := hX
    obtain ⟨e, he, her⟩ := (mem_tree v.sigma X.root).1 ((hv.2.1.1 _).1 (by rw [hX']; rfl))
    obtain ⟨f, hf⟩ := zip_left hI e he
    have hpay : X.fgPayload = f.atts :=
      ((zip_rel hI (e, f) hf) X (by rw [← her] at hX'; exact hX')).2.1
    refine ⟨(e, f), hf, ?_⟩
    show (anc v.sigma.tree e.1 H.root && decide (a ∈ f.atts)) = true
    rw [Bool.and_eq_true, decide_eq_true_eq, her, ← hpay]
    exact ⟨(anc_iff hv.2.1 hw hX' hH).1 hanc, ha⟩
  · rintro ⟨⟨e, f⟩, hx, hb⟩
    have hb' : (anc v.sigma.tree e.1 H.root && decide (a ∈ f.atts)) = true := hb
    rw [Bool.and_eq_true, decide_eq_true_eq] at hb'
    have he : e ∈ v.sigma.blocks := (List.of_mem_zip hx).1
    have ht : (e.1, e.2.1) ∈ v.sigma.tree := by
      unfold AbsValue.tree
      rw [List.mem_reverse]
      exact List.mem_map.2 ⟨e, he, rfl⟩
    obtain ⟨X, hX, hXr, -⟩ := hv.2.1.2 _ ht
    have hXr' : X.root = e.1 := hXr
    have hX' : st.blocks X.root = some X := by rw [hXr']; exact hX
    refine ⟨X, hX', (anc_iff hv.2.1 hw hX' hH).2 (by rw [hXr']; exact hb'.1), ?_⟩
    rw [((zip_rel hI (e, f) hx) X hX).2.1]
    exact hb'.2

/-- **The attestations of a proposal.** For the block `H` the store holds at the root `h`, the
attestations of a proposal on `H` are what `proposalAttsValue` computes. -/
theorem proposalAtts_eq (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree)
    (hI : AbsMeta v st) {h : Nat} {H : NodeBlock sp.toParams (AC.Payload sp.n)}
    (hH : st.blocks h = some H) :
    proposalAttsValue v h = some (st.proposalAttestations H) := by
  have hHr : H.root = h := hv.2.1.root hH
  have hH' : st.blocks H.root = some H := by rw [hHr]; exact hH
  obtain ⟨e0, he0, her0⟩ := (mem_tree v.sigma h).1 ((hv.2.1.1 h).1 (by rw [hH]; rfl))
  unfold proposalAttsValue
  cases hfind : v.sigma.blocks.find? (fun e => e.1 == h) with
  | none => exact absurd (beq_iff_eq.2 her0) (List.find?_eq_none.1 hfind e0 he0)
  | some e =>
    have he := List.mem_of_find?_eq_some hfind
    have hbeq := List.find?_some hfind
    have her : e.1 = h := beq_iff_eq.1 hbeq
    have hsc : SameChain e.2.2 (st.σ e.1) := hv.2.2.1 e he
    show some (v.sigma.atts.filter _) = some _
    unfold Store.proposalAttestations
    rw [hv.1]
    refine congrArg some (List.filter_congr fun a _ => ?_)
    have hva : (st.σ H.root).validAtt a ↔ e.2.2.validAtt a := by
      rw [hHr, ← her, ← hsc.1]
      exact Iff.rfl
    have hoc := onChain_iff hv hw hI hH' a
    rw [hHr] at hoc
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true']
    rw [hva, hoc, Bool.not_eq_true]

end Proposal

/-- The block of a proposal on abstract values agrees with `Node.mkBlock`, for a value that need not
be the abstract value of a concrete state: the node handler of a tick makes the block from the value
`ac_proposal` returns. -/
theorem mkBlockExecutable_absValue (sp : AC.ACParams) (v : AbsNodeValue sp.n)
    (st : Store sp.toParams (AC.Payload sp.n)) (self : Fin sp.n) (t s h d : Nat)
    (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree) (hN : AbsMeta v st) :
    (mkBlockExecutable sp v self t s h d = none ↔
      ¬ (4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1)) ∨
        s < v.m ∨ timeLimit ≤ t ∨
        (timeLimit : Int) ≤ 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2) ∨
        (∀ e ∈ v.sigma.blocks, e.1 ≠ h) ∨
        ∃ l, proposalAttsValue v h = some l ∧
          blockAttCapacity < l.length) ∧
      ∀ v' a, mkBlockExecutable sp v self t s h d = some (v', a) →
        v'.sigma = v.sigma ∧
        v'.record = v.record ∧
        v'.metadata = v.metadata ∧
        v'.m = s ∧ v'.poolBefore = (advanceSlot v s).poolBefore ∧
        (∀ A : AC.ACState sp.n, AbsAC v A → AbsAC v' A) ∧
        ∀ (H : NodeBlock sp.toParams (AC.Payload sp.n)) (x : Nat) (p : AC.Payload sp.n)
          (dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)),
          st.blocks h = some H → d = dg (some h) s x (st.proposalAttestations H) p →
          a.Of (Node.mkBlock (A := AC.goldilocksAC sp (List (FG.Att sp.n))) dg self st
            (t : Int) x H p) := by
  have hnone : proposalAttsValue v h = none → ∀ e ∈ v.sigma.blocks, e.1 ≠ h := by
    intro hp e he her
    unfold proposalAttsValue at hp
    rw [Option.map_eq_none_iff] at hp
    exact absurd (beq_iff_eq.2 her) (List.find?_eq_none.1 hp e he)
  have hsome : ∀ l, proposalAttsValue v h = some l → ¬ ∀ e ∈ v.sigma.blocks, e.1 ≠ h := by
    intro l hp hall
    unfold proposalAttsValue at hp
    obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.1 hp
    have hbeq := List.find?_some he
    exact hall e (List.mem_of_find?_eq_some he) (beq_iff_eq.1 hbeq)
  unfold mkBlockExecutable
  constructor
  · by_cases hc : 4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1) ∧
        v.m ≤ s ∧ t < timeLimit ∧ 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2) < (timeLimit : Int)
    · rw [ite_eq_left hc]
      obtain ⟨h1, h2, h3, h4, h5⟩ := hc
      cases hp : proposalAttsValue v h with
      | none =>
        exact ⟨fun _ => .inr (.inr (.inr (.inr (.inl (hnone hp))))), fun _ => rfl⟩
      | some l =>
        show (if l.length ≤ blockAttCapacity then _ else none) = none ↔ _
        by_cases hl : l.length ≤ blockAttCapacity
        · rw [ite_eq_left hl]
          refine ⟨fun e => (Option.some_ne_none _ e).elim, fun e => ?_⟩
          rcases e with e | e | e | e | e | ⟨l', e, hl'⟩
          · exact absurd ⟨h1, h2⟩ e
          · omega
          · omega
          · exact absurd h5 (Int.not_lt.2 e)
          · exact absurd e (hsome l hp)
          · rw [← Option.some.inj e] at hl'
            omega
        · rw [ite_eq_right hl]
          exact ⟨fun _ => .inr (.inr (.inr (.inr (.inr ⟨l, rfl, by omega⟩)))), fun _ => rfl⟩
    · rw [ite_eq_right hc]
      refine ⟨fun _ => ?_, fun _ => rfl⟩
      by_cases h1 : 4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1)
      · by_cases h3 : v.m ≤ s
        · by_cases h4 : t < timeLimit
          · exact .inr (.inr (.inr (.inl (Int.not_lt.1 fun h5 => hc ⟨h1.1, h1.2, h3, h4, h5⟩))))
          · exact .inr (.inr (.inl (by omega)))
        · exact .inr (.inl (by omega))
      · exact .inl h1
  · intro v' a hr
    split at hr
    case isFalse => exact nomatch hr
    case isTrue hc =>
      have hs : sp.toParams.slotOf (t : Int) = s := slot_of_range sp hc.1 hc.2.1
      cases hp : proposalAttsValue v h with
      | none =>
        rw [hp] at hr
        exact nomatch hr
      | some l =>
        rw [hp] at hr
        have hr' : (if l.length ≤ blockAttCapacity then
            some (advanceSlot v s, (⟨d, some h, s, self, l⟩ : BlockArg sp.n))
          else none) = some (v', a) := hr
        split at hr'
        case isFalse => exact nomatch hr'
        case isTrue =>
          cases hr'
          refine ⟨rfl, rfl, rfl, rfl, rfl, fun A hA => hA.advanceSlot hc.2.2.1, ?_⟩
          intro H x p dg hH hd
          have hHr : H.root = h := hv.2.1.root hH
          have hl : st.proposalAttestations H = l :=
            Option.some.inj ((proposalAtts_eq hv hw hN hH).symm.trans hp)
          unfold BlockArg.Of Node.mkBlock
          dsimp only
          rw [hs, hHr, hl]
          rw [hl] at hd
          exact ⟨hd.symm, rfl, rfl, rfl, rfl⟩

/-- **The block of a proposal on abstract values agrees with `Node.mkBlock`.** For parameters `sp`
of the abstract specification, a concrete state `B` that satisfies the representation invariant,
every store `st` that `B` is in the abstraction relation with, every proposer `self`, time `t`, slot
`s`, root `h` and digest `d`: `mkBlockExecutable` rejects exactly when `t` is not a time of the slot
`s`, `s` is before `m`, `t` or `4Δ·(s + k + 2)` reaches the upper bound on times, the concrete state
has no block with the root `h`, or the attestations of the proposal are more than one block can
carry; and when it returns a value and a block, the part of `Σ`, the record and the metadata of the
blocks stay, the value is in the abstraction relation of the AC state with every AC state `B` is,
and for the block `H` the store holds at `h`, every input `x`, AC payload `p` and digest function
`dg` such that `d` is the digest of the content of the block `Node.mkBlock` makes, the block
returned has the `root`, `parent`, `slot`, `proposer` and attestations of that block.

The only hypotheses are the representation invariant, the abstraction relation, and that the digest
the caller passed is the value of the digest function. -/
theorem mkBlockExecutable_spec (sp : AC.ACParams) (B : ConcreteState)
    (st : Store sp.toParams (AC.Payload sp.n)) (self : Fin sp.n) (t s h d : Nat)
    (hI : Inv sp.n B.bytes) (hS : Abs B.bytes st) (hN : AbsMeta (absNodeValue sp.n B.bytes) st) :
    (mkBlockExecutable sp (absNodeValue sp.n B.bytes) self t s h d = none ↔
      ¬ (4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1)) ∨
        s < (absNodeValue sp.n B.bytes).m ∨ timeLimit ≤ t ∨
        (timeLimit : Int) ≤ 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2) ∨
        (∀ e ∈ (absNodeValue sp.n B.bytes).sigma.blocks, e.1 ≠ h) ∨
        ∃ l, proposalAttsValue (absNodeValue sp.n B.bytes) h = some l ∧
          blockAttCapacity < l.length) ∧
      ∀ v' a, mkBlockExecutable sp (absNodeValue sp.n B.bytes) self t s h d = some (v', a) →
        v'.sigma = (absNodeValue sp.n B.bytes).sigma ∧
        v'.record = (absNodeValue sp.n B.bytes).record ∧
        v'.metadata = (absNodeValue sp.n B.bytes).metadata ∧
        (∀ A : AC.ACState sp.n, AbsAC (absNodeValue sp.n B.bytes) A → AbsAC v' A) ∧
        ∀ (H : NodeBlock sp.toParams (AC.Payload sp.n)) (x : Nat) (p : AC.Payload sp.n)
          (dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)),
          st.blocks h = some H → d = dg (some h) s x (st.proposalAttestations H) p →
          a.Of (Node.mkBlock (A := AC.goldilocksAC sp (List (FG.Att sp.n))) dg self st
            (t : Int) x H p) := by
  have hw : ParentsFirst (absNodeValue sp.n B.bytes).sigma.tree := by
    show ParentsFirst (absValue sp.n B.bytes).tree
    rw [tree_absValue]; exact hI.parentsFirst
  have hv : AbsD (absNodeValue sp.n B.bytes).sigma st := Abs_iff.1 hS
  have h' := mkBlockExecutable_absValue sp _ st self t s h d hv hw hN
  exact ⟨h'.1, fun v' a hr => by
    obtain ⟨g1, g2, g3, -, -, g4, g5⟩ := h'.2 v' a hr
    exact ⟨g1, g2, g3, g4, g5⟩⟩

end GoldilocksAsm
