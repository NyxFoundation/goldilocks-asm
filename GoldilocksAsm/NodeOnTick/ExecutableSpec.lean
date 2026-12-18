module

public import GoldilocksAsm.NodeOnTick.AttestSpec
public import GoldilocksAsm.AcOnTick.ExecutableSpec
public import GoldilocksAsm.AcProposal.ExecutableSpec
public import GoldilocksAsm.AcToFG.ExecutableSpec
public import GoldilocksAsm.MkBlock.ExecutableSpec
public import GoldilocksAsm.NodeOnBlock.ExecutableSpec
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Node.Handlers

/-! # The node handler of a tick on abstract values agrees with the abstract specification

`nodeOnTickExecutable` (`NodeOnTick/Executable.lean`) computes the node handler of a tick on the
abstract value of a concrete state with all its parts. This file proves `nodeOnTickExecutable_spec`:
for a concrete state that satisfies the representation invariant and every node state the concrete
state is in the abstraction relation with, the function rejects exactly in the cases it names, every
concrete state whose abstract value is the value it returns is in the abstraction relation with the
node state `Node.onTick` returns, and the votes, the block and the attestation it returns are those
of `Node.onTick`.

`Node.onTick` runs its steps in order, each from the node state the one before left. The value after
a step is not the value of a concrete state at hand, so each step is proved on abstract values
(`AbsNodeD`): the tick of the AC by `acOnTickExecutable_absValue`, the proposal step by
`tickProposalStep_absValue`, and the FG update by `tickFgStep_absValue`. Nothing here depends on the
machine. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-- The votes a cut of the node carries: the messages of the emissions of a call of the AC, and
none for a call of the FG. -/
def cutVotes {sp : AC.ACParams} :
    Cut (AC.goldilocksAC sp (List (FG.Att sp.n))) → List (AC.Vote sp.n)
  | .ac ℓ => ℓ.emits.map fun e => e.msg
  | .fg _ => []

/-! ## The declared head votes of a payload -/

/-- The declared head votes of `declaredOf` are those of the payload. -/
theorem declaredOf_fst {n : Nat} (p : AC.Payload n) (y : AC.Vote n) :
    y ∈ p.1 ↔ ∃ b, (y, b) ∈ declaredOf p := by
  unfold declaredOf
  constructor
  · intro h
    exact ⟨_, List.mem_map.2 ⟨y, h, rfl⟩⟩
  · rintro ⟨b, hb⟩
    obtain ⟨z, hz, e⟩ := List.mem_map.1 hb
    have e1 : z = y := congrArg Prod.fst e
    rw [← e1]
    exact hz

/-- The votes `declaredOf` flags as support are those of the support that are also declared. -/
theorem declaredOf_snd {n : Nat} (p : AC.Payload n) (y : AC.Vote n) :
    y ∈ p.2 ∧ y ∈ p.1 ↔ (y, true) ∈ declaredOf p := by
  unfold declaredOf
  constructor
  · rintro ⟨h2, h1⟩
    exact List.mem_map.2 ⟨y, h1, by rw [decide_eq_true h2]⟩
  · intro h
    obtain ⟨z, hz, e⟩ := List.mem_map.1 h
    have e1 : z = y := congrArg Prod.fst e
    have e2 : decide (z ∈ p.2) = true := congrArg Prod.snd e
    rw [← e1]
    exact ⟨of_decide_eq_true e2, hz⟩

/-! ## The vote permission -/

section MayVote

variable {FGP : Type} (sp : AC.ACParams)

/-- The admission of a vote keeps the vote permission. -/
theorem admitVote_mayVote (A : AC.ACState sp.n) (t : Time) (x : AC.Vote sp.n) :
    (AC.admitVote sp A t x).mayVote = A.mayVote := by
  unfold AC.admitVote
  split
  · rfl
  · split <;> rfl

/-- The voting transition keeps the vote permission. -/
theorem tryVote_mayVote (self : Fin sp.n) (A : AC.ACState sp.n) (Φ : AC.Frm sp.n FGP)
    (t : Time) : (AC.tryVote sp self A Φ t).1.mayVote = A.mayVote := by
  unfold AC.tryVote
  dsimp only
  repeat' split
  all_goals first | rfl | (dsimp only; rw [optimistic_mayVote, admitVote_mayVote])

/-- The confirmation update keeps the vote permission. -/
theorem updateConfirmation_mayVote (A : AC.ACState sp.n) (Φ : AC.Frm sp.n FGP) (t : Time)
    (u : Nat) : (AC.updateConfirmation sp A Φ t u).mayVote = A.mayVote := by
  unfold AC.updateConfirmation
  dsimp only
  split
  · rfl
  · dsimp only
    split
    · rfl
    · unfold AC.updateLatestConfirmed
      split <;> rfl

/-- `ac_on_tick` keeps the vote permission. -/
theorem acOnTick_mayVote (self : Fin sp.n) (A : AC.ACState sp.n) (Φ : AC.Frm sp.n FGP)
    (t : Time) : (AC.acOnTick sp self A Φ t).1.mayVote = A.mayVote := by
  unfold AC.acOnTick
  dsimp only
  split
  · rfl
  · split
    · rw [updateConfirmation_mayVote]
      split
      · exact tryVote_mayVote sp self A Φ t
      · rfl
    · split
      · exact tryVote_mayVote sp self A Φ t
      · rfl

end MayVote

/-! ## The calls of a tick as the node makes them -/

section Calls

variable (sp : AC.ACParams) (proposer : Nat → Fin sp.n)
  (dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)) (self : Fin sp.n)
  (st : NodeState (AC.goldilocksAC sp (List (FG.Att sp.n)))) (t : Time) (x : Nat)

/-- `ac_proposal` as the node calls it: the node state stays. -/
theorem node_acProposal_eq :
    Node.acProposal st t =
      (st, .ac ⟨.proposal, Store.toFrame st.fg, []⟩,
        (AC.acProposal sp st.ac (Store.toFrame st.fg) t).2) := by
  have hfst : (AC.acProposal sp st.ac (Store.toFrame st.fg) t).1 = st.ac := by
    unfold AC.acProposal
    split <;> rfl
  show (({ st with ac := (AC.acProposal sp st.ac (Store.toFrame st.fg) t).1 } :
    NodeState (AC.goldilocksAC sp (List (FG.Att sp.n)))), _, _) = _
  rw [hfst]
  rfl

/-- `ac_to_fg` as the node calls it: the node state stays. -/
theorem node_acToFG_eq :
    Node.acToFG st t =
      (st, .ac ⟨.toFG, Store.toFrame st.fg, []⟩,
        (AC.acToFG sp st.ac (Store.toFrame st.fg) t).2) := by
  have hfst : (AC.acToFG sp st.ac (Store.toFrame st.fg) t).1 = st.ac := by
    unfold AC.acToFG
    split <;> rfl
  show (({ st with ac := (AC.acToFG sp st.ac (Store.toFrame st.fg) t).1 } :
    NodeState (AC.goldilocksAC sp (List (FG.Att sp.n)))), _, _) = _
  rw [hfst]
  rfl

/-- The proposal step of a tick of the proposer of the slot at the start of the slot:
`ac_proposal`, and the node handler of a block for the block of the proposal when there is
one. -/
theorem tickStep_proposal (hP : Node.Proposes (P := sp.toParams) proposer self t) :
    Node.tickStep proposer dg self st t x .proposal =
      match (AC.acProposal sp st.ac (Store.toFrame st.fg) t).2 with
      | none => (st, [.ac ⟨.proposal, Store.toFrame st.fg, []⟩])
      | some y =>
        ((Node.onBlock self st t (Node.mkBlock dg self st.fg t x y.1.head y.2)).1,
          .ac ⟨.proposal, Store.toFrame st.fg, []⟩ ::
            (Node.onBlock self st t (Node.mkBlock dg self st.fg t x y.1.head y.2)).2) := by
  rw [Node.tickStep, ite_eq_left hP, node_acProposal_eq]
  cases (AC.acProposal sp st.ac (Store.toFrame st.fg) t).2 with
  | none => rfl
  | some y =>
    obtain ⟨dh, p⟩ := y
    rfl

/-- The FG update of a tick: `ac_to_fg`, and the attestation duty of the FG for the block it
returns when there is one. -/
theorem tickStep_fgUpdate :
    Node.tickStep proposer dg self st t x .fgUpdate =
      match (AC.acToFG sp st.ac (Store.toFrame st.fg) t).2 with
      | none => (st, [.ac ⟨.toFG, Store.toFrame st.fg, []⟩])
      | some C =>
        ((Node.attest self st C).1,
          .ac ⟨.toFG, Store.toFrame st.fg, []⟩ :: (Node.attest self st C).2) := by
  rw [Node.tickStep, node_acToFG_eq]
  cases (AC.acToFG sp st.ac (Store.toFrame st.fg) t).2 with
  | none => rfl
  | some C => rfl

/-- The node state after a tick: that after the FG update when it is due, else that after the
proposal step. -/
theorem onTick_fst (fd : Bool) :
    (Node.onTick proposer dg self st t x fd).1 =
      if fd = true then
        (Node.tickStep proposer dg self
          (Node.tickStep proposer dg self (Node.tickStep proposer dg self st t x .acTick).1 t x
            .proposal).1 t x .fgUpdate).1
      else
        (Node.tickStep proposer dg self (Node.tickStep proposer dg self st t x .acTick).1 t x
          .proposal).1 := by
  cases fd <;> rfl

/-- The cuts of a tick: those of its steps, in order. -/
theorem onTick_snd (fd : Bool) :
    (Node.onTick proposer dg self st t x fd).2 =
      (Node.tickStep proposer dg self st t x .acTick).2 ++
        (Node.tickStep proposer dg self (Node.tickStep proposer dg self st t x .acTick).1 t x
          .proposal).2 ++
        if fd = true then
          (Node.tickStep proposer dg self
            (Node.tickStep proposer dg self (Node.tickStep proposer dg self st t x .acTick).1 t x
              .proposal).1 t x .fgUpdate).2
        else [] := by
  cases fd
  · exact (List.append_nil _).symm
  · rfl

end Calls

/-! ## The proposal step -/

/-- **The proposal step of a tick on abstract values agrees with the proposal step of
`Node.onTick`.** For a value `v` in the relation on abstract values with the node state `st`, whose
current slot is `s` and whose pool of the slot before holds votes of that slot, at a time `t` of the
slot `s` that passes the tests on the times, with the proposer `pr` of the slot and the digest `d`
of the block of the proposal: the step rejects exactly when the validator proposes, `ac_proposal`
returns a parent and a payload, and the node handler of a block rejects the block of the proposal
for one of its capacities or because the FG refuses it; and else the value is in the relation with
the node state after the step, and the vote and the block are those of the step. -/
theorem tickProposalStep_absValue (sp : AC.ACParams) (v : AbsNodeValue sp.n)
    (st : NodeState (AC.goldilocksAC sp (List (FG.Att sp.n)))) (self pr : Fin sp.n) (mv : Bool)
    (t s d x : Nat) (proposer : Nat → Fin sp.n)
    (dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n))
    (hV : AbsNodeD sp v st) (hm : v.m = s) (hsl : ∀ y ∈ v.poolBefore, y.1.slot = s - 1)
    (ht1 : 4 * sp.Δ * (s : Int) ≤ (t : Int)) (ht2 : (t : Int) < 4 * sp.Δ * ((s : Int) + 1))
    (ht4 : t < timeLimit) (ht5 : 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2) < (timeLimit : Int))
    (hmv : st.ac.mayVote s = mv) (hpr : proposer s = pr)
    (hd : ∀ H p, (Node.acProposal st (t : Int)).2.2 = some (H, p) →
      d = dg (some H.head.root) s x (st.fg.proposalAttestations H.head) p) :
    ((if 0 < s ∧ (t : Int) = 4 * sp.Δ * (s : Int) ∧ pr = self then
        tickProposalValue sp v self mv t s d else some (v, none, none)) = none ↔
      Node.Proposes (P := sp.toParams) proposer self (t : Int) ∧ ∃ H p blk,
        (Node.acProposal st (t : Int)).2.2 = some (H, p) ∧
        blk = Node.mkBlock (A := AC.goldilocksAC sp (List (FG.Att sp.n))) dg self st.fg
          (t : Int) x H.head p ∧
        (declCapacity < p.1.length ∨ (∃ y ∈ p.1, y.slot + 1 ≠ s) ∨
          Store.onBlock st.fg blk = none ∨ blockCapacity ≤ v.sigma.blocks.length ∨
          blockAttCapacity < blk.fgPayload.length ∨
          attCapacity < (st.fg.addAtts blk.fgPayload).atts.length ∨
          lockCapacity <
            (Node.tickStep proposer dg self st (t : Int) x .proposal).1.ac.locks.ncard ∨
          voteCapacity <
            ((Node.tickStep proposer dg self st (t : Int) x .proposal).1.ac.entries s).length)) ∧
    ∀ v' r b, (if 0 < s ∧ (t : Int) = 4 * sp.Δ * (s : Int) ∧ pr = self then
        tickProposalValue sp v self mv t s d else some (v, none, none)) = some (v', r, b) →
      AbsNodeD sp v' (Node.tickStep proposer dg self st (t : Int) x .proposal).1 ∧
      v'.m = s ∧ v'.poolBefore = v.poolBefore ∧ v'.record = v.record ∧
      (Node.tickStep proposer dg self st (t : Int) x .proposal).2.flatMap cutVotes = r.toList ∧
      (∀ H p, Node.Proposes (P := sp.toParams) proposer self (t : Int) →
        (Node.acProposal st (t : Int)).2.2 = some (H, p) →
        ∃ a, b = some (a, p) ∧
          a.Of (Node.mkBlock (A := AC.goldilocksAC sp (List (FG.Att sp.n))) dg self st.fg
            (t : Int) x H.head p)) ∧
      ((¬ Node.Proposes (P := sp.toParams) proposer self (t : Int) ∨
        (Node.acProposal st (t : Int)).2.2 = none) → b = none) := by
  obtain ⟨hv, hw, hD, hN, hR, hC⟩ := hV
  have hs : sp.toParams.slotOf (t : Int) = s := slot_of_range sp ht1 ht2
  have hPiff : Node.Proposes (P := sp.toParams) proposer self (t : Int) ↔
      (0 < s ∧ (t : Int) = 4 * sp.Δ * (s : Int) ∧ pr = self) := by
    unfold Node.Proposes
    rw [hs, sp.slotTime_eq, hpr]
  by_cases hP : 0 < s ∧ (t : Int) = 4 * sp.Δ * (s : Int) ∧ pr = self
  swap
  · have hnP := mt hPiff.1 hP
    have hT : Node.tickStep proposer dg self st (t : Int) x .proposal = (st, []) := by
      rw [Node.tickStep, ite_eq_right hnP]
    rw [ite_eq_right hP, hT]
    refine ⟨⟨fun h => (nomatch h), fun h => absurd h.1 hnP⟩, fun v' r b h => ?_⟩
    cases h
    exact ⟨⟨hv, hw, hD, hN, hR, hC⟩, hm, rfl, rfl, rfl, fun H p h _ => absurd h hnP,
      fun _ => rfl⟩
  have hPr := hPiff.2 hP
  rw [ite_eq_left hP, tickStep_proposal sp proposer dg self st (t : Int) x hPr]
  have hNP : (Node.acProposal st (t : Int)).2.2 =
      (AC.acProposal sp st.ac (Store.toFrame st.fg) (t : Int)).2 := rfl
  rw [hNP] at hd ⊢
  -- `ac_proposal`.
  have hfst : (AC.acProposal sp st.ac (Store.toFrame st.fg) (t : Int)).1 = st.ac := by
    unfold AC.acProposal
    split <;> rfl
  have hslA : ∀ y ∈ (advanceSlot v s).poolBefore, y.1.slot = s - 1 := by
    rw [advanceSlot_poolBefore hm]
    exact hsl
  obtain ⟨kPrej, kPacc⟩ := acProposalExecutable_absValue sp v st.fg st.ac t s hv hw hslA hN hC
  unfold tickProposalValue
  cases hpv : acProposalExecutable sp v t s with
  | none =>
    rcases kPrej.1 hpv with h | h | h | h
    · exact absurd ⟨ht1, ht2⟩ h
    · omega
    · omega
    · exact absurd ht5 (Int.not_lt.2 h)
  | some w =>
    obtain ⟨v1, r1⟩ := w
    obtain ⟨e1σ, e1r, e1i, e1m, e1pb, hC1, hr1⟩ := kPacc v1 r1 hpv
    rw [hfst] at hC1
    rw [advanceSlot_poolBefore hm] at e1pb
    have hv1 : AbsD v1.sigma st.fg := by rw [e1σ]; exact hv
    have hw1 : ParentsFirst v1.sigma.tree := by rw [e1σ]; exact hw
    have hN1 : AbsMeta v1 st.fg := by
      show List.Forall₂ _ v1.sigma.blocks v1.metadata
      rw [e1σ, e1i]
      exact hN
    have hD1 : DeclSlots v1 := fun f hf => hD f (by rw [← e1i]; exact hf)
    have hR1 : AbsRecord v1.record st.record := by rw [e1r]; exact hR
    cases hap : (AC.acProposal sp st.ac (Store.toFrame st.fg) (t : Int)).2 with
    | none =>
      rw [hap] at hr1
      have hr1' : r1 = none := hr1
      subst hr1'
      dsimp only
      refine ⟨⟨fun h => (nomatch h), fun h => ?_⟩, fun v' r b h => ?_⟩
      · obtain ⟨-, H, p, blk, h, -⟩ := h
        exact nomatch h
      · cases h
        exact ⟨⟨hv1, hw1, hD1, hN1, hR1, hC1⟩, e1m, e1pb, e1r, rfl, fun H p _ h => (nomatch h),
          fun _ => rfl⟩
    | some y =>
      obtain ⟨dh, p⟩ := y
      rw [hap] at hr1 hd
      have hr1' : r1 = some (dh.head.root, p) := hr1
      subst hr1'
      dsimp only
      have hmem : dh.head ∈ (Store.toFrame st.fg).tree :=
        proposal_head_mem sp hv hw hN hC hs hap
      have hH : st.fg.blocks dh.head.root = some dh.head := hmem.1
      have hdd := hd dh p rfl
      obtain ⟨blk, hblk⟩ : ∃ blk, blk = Node.mkBlock
          (A := AC.goldilocksAC sp (List (FG.Att sp.n))) dg self st.fg (t : Int) x dh.head p :=
        ⟨_, rfl⟩
      have hslot : blk.slot = s := by rw [hblk]; exact hs
      have hfg : blk.fgPayload = st.fg.proposalAttestations dh.head := by rw [hblk]; rfl
      have hacp : blk.acPayload = p := by rw [hblk]; rfl
      rw [← hblk]
      obtain ⟨kMrej, kMacc⟩ :=
        mkBlockExecutable_absValue sp v1 st.fg self t s dh.head.root d hv1 hw1
        hN1
      have hpa := proposalAtts_eq hv1 hw1 hN1 hH
      cases hmk : mkBlockExecutable sp v1 self t s dh.head.root d with
      | none =>
        dsimp only
        refine ⟨⟨fun _ => ⟨hPr, dh, p, blk, rfl, hblk, ?_⟩, fun _ => rfl⟩,
          fun v' r b h => (nomatch h)⟩
        rcases kMrej.1 hmk with h | h | h | h | h | ⟨l, hl, hlt⟩
        · exact absurd ⟨ht1, ht2⟩ h
        · omega
        · omega
        · exact absurd ht5 (Int.not_lt.2 h)
        · obtain ⟨e, he, her⟩ := frame_root_mem hv1 hmem
          obtain ⟨e', he', her'⟩ := (mem_tree v1.sigma e.1).1 (List.mem_map.2 ⟨e, he, rfl⟩)
          exact absurd (her'.trans her) (h e' he')
        · rw [hpa] at hl
          rw [← Option.some.inj hl, ← hfg] at hlt
          exact .inr (.inr (.inr (.inr (.inl hlt))))
      | some w2 =>
        obtain ⟨v2, a⟩ := w2
        dsimp only
        obtain ⟨e2σ, e2r, e2i, e2m, e2pb, hAC2, hOf⟩ := kMacc v2 a hmk
        rw [advanceSlot_poolBefore e1m] at e2pb
        have hOf' : a.Of blk := by
          rw [hblk]
          exact hOf dh.head x p dg hH hdd
        have hv2 : AbsD v2.sigma st.fg := by rw [e2σ]; exact hv1
        have hw2 : ParentsFirst v2.sigma.tree := by rw [e2σ]; exact hw1
        have hN2 : AbsMeta v2 st.fg := by
          show List.Forall₂ _ v2.sigma.blocks v2.metadata
          rw [e2σ, e2i]
          exact hN1
        have hD2 : DeclSlots v2 := fun f hf => hD1 f (by rw [← e2i]; exact hf)
        have hR2 : AbsRecord v2.record st.record := by rw [e2r]; exact hR1
        have hsl2 : ∀ y ∈ (advanceSlot v2 s).poolBefore, y.1.slot = s - 1 := by
          rw [advanceSlot_poolBefore e2m, e2pb, e1pb]
          exact hsl
        obtain ⟨kBrej, kBacc⟩ := nodeOnBlockExecutable_absValue sp v2 st self mv t s
          ⟨hv2, hw2, hD2, hN2, hR2, hAC2 st.ac hC1⟩ hsl2 hmv a (declaredOf p) blk hOf'
          (by rw [hacp]; exact declaredOf_fst p) (by rw [hacp]; exact declaredOf_snd p)
        have hlen : (declaredOf p).length = p.1.length := List.length_map _
        have hblen : v2.sigma.blocks.length = v.sigma.blocks.length := by rw [e2σ, e1σ]
        cases hnb : nodeOnBlockExecutable sp v2 self mv t s (some a) (some (declaredOf p)) with
        | none =>
          dsimp only
          refine ⟨⟨fun _ => ⟨hPr, dh, p, blk, rfl, hblk, ?_⟩, fun _ => rfl⟩,
            fun v' r b h => (nomatch h)⟩
          rcases kBrej.1 hnb with h | h | h | h | h | h | h | h | h | h | h | h | h
          · exact absurd ⟨ht1, ht2⟩ h
          · omega
          · omega
          · exact absurd ht5 (Int.not_lt.2 h)
          · omega
          · exact .inl (by omega)
          · obtain ⟨z, hz, hne⟩ := h
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
            exact .inr (.inl ⟨y, hy, fun e => hne (e.trans hslot.symm)⟩)
          · exact .inr (.inr (.inl h))
          · exact .inr (.inr (.inr (.inl (by omega))))
          · exact .inr (.inr (.inr (.inr (.inl h))))
          · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
          · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
          · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))
        | some w3 =>
          obtain ⟨v3, x3⟩ := w3
          dsimp only
          obtain ⟨hV3, e3m, e3pb, e3r, st', es, ho, hcuts, hmsg⟩ := kBacc v3 x3 hnb
          rw [advanceSlot_poolBefore e2m] at e3pb
          have hnot := fun h => Option.some_ne_none _ (hnb.symm.trans (kBrej.2 h))
          refine ⟨⟨fun h => (nomatch h), fun h => ?_⟩, fun v' r b h => ?_⟩
          · obtain ⟨-, H, p', blk', hH', hblk', hdis⟩ := h
            cases hH'
            rw [← hblk] at hblk'
            subst hblk'
            refine (hnot ?_).elim
            rcases hdis with h | h | h | h | h | h | h | h
            · exact .inr (.inr (.inr (.inr (.inr (.inl (by omega))))))
            · obtain ⟨y, hy, hne⟩ := h
              exact .inr (.inr (.inr (.inr (.inr (.inr (.inl
                ⟨(y, decide (y ∈ p.2)), List.mem_map.2 ⟨y, hy, rfl⟩,
                  fun e => hne (e.trans hslot)⟩))))))
            · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
            · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega)))))))))
            · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
            · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))
            · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
                (.inl h)))))))))))
            · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
                (.inr h)))))))))))
          · cases h
            refine ⟨hV3, e3m, e3pb.trans (e2pb.trans e1pb), e3r.trans (e2r.trans e1r), ?_,
              fun H p' _ hH' => ?_, fun h => ?_⟩
            · rw [hcuts]
              show [] ++ ([] ++ (es.map (fun e => e.msg) ++ [])) = _
              rw [List.nil_append, List.nil_append, List.append_nil]
              exact hmsg
            · cases hH'
              exact ⟨a, rfl, by rw [← hblk]; exact hOf'⟩
            · rcases h with h | h
              · exact absurd hPr h
              · exact nomatch h

/-! ## The FG update -/

/-- **The FG update of a tick on abstract values agrees with the FG update of `Node.onTick`.** For a
value `v` in the relation on abstract values with the node state `st`, whose current slot is `s`, at
a time `t` of the slot `s` that passes the tests on the times: the step rejects exactly when it is
due, `ac_to_fg` returns a block, and the attestation duty of the FG rejects it as the source; and
else the value is in the relation with the node state after the step, the step emits no vote, the
root is that of the block `ac_to_fg` returns, and the attestation is the one the step signs. -/
theorem tickFgStep_absValue (sp : AC.ACParams) (v : AbsNodeValue sp.n)
    (st : NodeState (AC.goldilocksAC sp (List (FG.Att sp.n)))) (self : Fin sp.n) (fd : Bool)
    (t s x : Nat) (proposer : Nat → Fin sp.n)
    (dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n))
    (hV : AbsNodeD sp v st) (hm : v.m = s)
    (ht1 : 4 * sp.Δ * (s : Int) ≤ (t : Int)) (ht2 : (t : Int) < 4 * sp.Δ * ((s : Int) + 1))
    (ht4 : t < timeLimit)
    (ht5 : 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2) < (timeLimit : Int)) :
    ((if fd = true then tickFgValue sp v self t s else some (v, none, none)) = none ↔
      fd = true ∧ ∃ C, (Node.acToFG st (t : Int)).2.2 = some C ∧
        (st.fg.blocks C.root = none ∨ st.fg.blocks (st.fg.σ C.root).Th = none ∨
          ∃ a Λ', st.fg.attest st.record self C = some (a, Λ') ∧
            (recordCapacity < (recordAttValue v.record a).length ∨
              (a.timeout = true ∧ ∃ it ∈ recordAttValue v.record a,
                it.height = a.h ∧ timeoutCapacity < it.timeouts.length)))) ∧
    ∀ v' c a, (if fd = true then tickFgValue sp v self t s else some (v, none, none)) =
        some (v', c, a) →
      AbsNodeD sp v'
        (if fd = true then (Node.tickStep proposer dg self st (t : Int) x .fgUpdate).1
          else st) ∧
      (if fd = true then (Node.tickStep proposer dg self st (t : Int) x .fgUpdate).2
        else []).flatMap cutVotes = [] ∧
      (c = if fd = true then (Node.acToFG st (t : Int)).2.2.map fun C => C.root else none) ∧
      a = if fd = true then
        ((Node.acToFG st (t : Int)).2.2.bind fun C => st.fg.attest st.record self C).map Prod.fst
        else none := by
  cases fd with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, false_and, iff_false]
    refine ⟨fun h => (nomatch h), fun v' c a h => ?_⟩
    cases h
    exact ⟨hV, rfl, rfl, rfl⟩
  | true =>
    simp only [↓reduceIte, true_and]
    obtain ⟨hv, hw, hD, hN, hR, hC⟩ := hV
    have hNP : (Node.acToFG st (t : Int)).2.2 =
        (AC.acToFG sp st.ac (Store.toFrame st.fg) (t : Int)).2 := rfl
    rw [hNP, tickStep_fgUpdate sp proposer dg self st (t : Int) x]
    have hfst : (AC.acToFG sp st.ac (Store.toFrame st.fg) (t : Int)).1 = st.ac := by
      unfold AC.acToFG
      split <;> rfl
    obtain ⟨kFrej, kFacc⟩ := acToFGExecutable_absValue sp v st.fg st.ac t s hv hw hC
    unfold tickFgValue
    cases hfv : acToFGExecutable sp v t s with
    | none =>
      rcases kFrej.1 hfv with h | h | h | h
      · exact absurd ⟨ht1, ht2⟩ h
      · omega
      · omega
      · exact absurd ht5 (Int.not_lt.2 h)
    | some w =>
      obtain ⟨v1, r1⟩ := w
      obtain ⟨e1σ, e1r, e1i, e1m, e1pb, hC1, hr1⟩ := kFacc v1 r1 hfv
      rw [hfst] at hC1
      have hv1 : AbsD v1.sigma st.fg := by rw [e1σ]; exact hv
      have hw1 : ParentsFirst v1.sigma.tree := by rw [e1σ]; exact hw
      have hN1 : AbsMeta v1 st.fg := by
        show List.Forall₂ _ v1.sigma.blocks v1.metadata
        rw [e1σ, e1i]
        exact hN
      have hD1 : DeclSlots v1 := fun f hf => hD f (by rw [← e1i]; exact hf)
      have hR1 : AbsRecord v1.record st.record := by rw [e1r]; exact hR
      cases hat : (AC.acToFG sp st.ac (Store.toFrame st.fg) (t : Int)).2 with
      | none =>
        rw [hat] at hr1
        have hr1' : r1 = none := hr1
        subst hr1'
        dsimp only
        refine ⟨⟨fun h => (nomatch h), fun h => ?_⟩, fun v' c a h => ?_⟩
        · obtain ⟨C, h, -⟩ := h
          exact nomatch h
        · cases h
          exact ⟨⟨hv1, hw1, hD1, hN1, hR1, hC1⟩, rfl, rfl, rfl⟩
      | some C =>
        rw [hat] at hr1
        have hr1' : r1 = some C.root := hr1
        subst hr1'
        dsimp only
        obtain ⟨kArej, kAacc⟩ := attestValue_absValue v1 st.fg st.record self C hv1 hR1
        rw [e1r] at kArej
        cases hav : attestValue v1 self C.root with
        | none =>
          dsimp only
          exact ⟨⟨fun _ => ⟨C, rfl, kArej.1 hav⟩, fun _ => rfl⟩, fun v' c a h => (nomatch h)⟩
        | some w2 =>
          obtain ⟨v2, a2⟩ := w2
          dsimp only
          refine ⟨⟨fun h => (nomatch h), fun h => ?_⟩, fun v' c a h => ?_⟩
          · obtain ⟨C', hC', hdis⟩ := h
            cases hC'
            exact (Option.some_ne_none _ (hav.symm.trans (kArej.2 hdis))).elim
          · cases h
            obtain ⟨l', hv', hR', ha⟩ := kAacc v2 a2 hav
            subst hv'
            have hC' : AbsAC { v1 with record := l' } st.ac :=
              ⟨hC1.pool, hC1.poolBefore, hC1.entriesAfter, hC1.saved, hC1.savedAfter, hC1.locks,
                hC1.latestConfirmed, hC1.votedSlot, hC1.restartTime, hC1.stamps⟩
            refine ⟨?_, ?_, rfl, ha⟩
            · unfold Node.attest
              cases hatt : st.fg.attest st.record self C with
              | none =>
                rw [hatt] at hR'
                exact ⟨hv1, hw1, hD1, hN1, hR', hC'⟩
              | some y =>
                rw [hatt] at hR'
                exact ⟨hv1, hw1, hD1, hN1, hR', hC'⟩
            · unfold Node.attest
              cases st.fg.attest st.record self C with
              | none => rfl
              | some y => rfl

/-! ## The function agrees with `Node.onTick` -/

/-- **The node handler of a tick on abstract values agrees with `Node.onTick`.** For parameters `sp`
of the abstract specification whose `k` is at most the upper bound on the lock window, a concrete
state `B` that satisfies the representation invariant with all its parts, every node state `st` with
the Goldilocks AC that `B` is in the abstraction relation with, every validator `self`, every time
`t` and slot `s`, the vote permission `mv` of the AC state of `st` for the slot `s`, the proposer
`pr` of the slot `s`, whether the FG update is due (`fd`), every input `x` of the tick and every
digest function `dg` such that `d` is the digest of the content of the block of the proposal, with
`st1` the node state after the tick of the AC and `st2` that after the proposal step:

- `nodeOnTickExecutable` rejects exactly when `t` is not a time of the slot `s`, `s` is before `m`,
  `t` or `4Δ·(s + k + 2)` reaches the upper bound on times, or the AC state of `st1` has more locks
  than the capacity of the locks or more votes of the slot `s` than the capacity of a pool; or
  `self` proposes, `ac_proposal` returns a parent and a payload, and the payload declares more head
  votes than `declCapacity`, one of them is not of the slot before `s`, `Store.onBlock` is none for
  the block of the proposal, the concrete state is full of blocks, the block carries more
  attestations than `blockAttCapacity`, the attestations of the store with those of the block added
  are more than `attCapacity`, or the AC state of `st2` has more locks than the capacity of the
  locks or more votes of the slot `s` than the capacity of a pool; or the FG update is due,
  `ac_to_fg` returns a block, and the store of `st2` has no block at its root or none at `Th` of its
  chain state there, or `Store.attest` returns an attestation and, with it recorded, the heights of
  the record of the concrete state are more than `recordCapacity`, or the attestation is a timeout
  and its height has more roots of timeouts than `timeoutCapacity`;
- and when it returns a value, votes, a block, a root and an attestation, the declared head votes of
  the value are still each of the slot before that of their block, every concrete state whose
  abstract value is the value is in the abstraction relation with the node state `Node.onTick`
  returns, the votes are the messages of the emissions of the cuts of `Node.onTick`, in order, the
  block is the block of the proposal with the payload `ac_proposal` returned (none when `self` does
  not propose or `ac_proposal` returns none), the root is that of the block `ac_to_fg` returns, and
  the attestation is the one `Store.attest` returns for that block (both none when the FG update is
  not due or there is none).

The only hypotheses are the representation invariant, the abstraction relation, that `k` is at most
the upper bound on the lock window, and that the values the caller passed are those of the abstract
specification: the vote permission and the proposer of the slot, and the digest. -/
theorem nodeOnTickExecutable_spec (sp : AC.ACParams) (B : ConcreteState)
    (st st1 st2 : NodeState (AC.goldilocksAC sp (List (FG.Att sp.n)))) (self pr : Fin sp.n)
    (mv fd : Bool) (t s d x : Nat) (proposer : Nat → Fin sp.n)
    (dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n))
    (hI : InvNode sp.n B.bytes) (hA : AbsNode sp B.bytes st) (hk : sp.k ≤ lockWindowLimit)
    (hmv : st.ac.mayVote s = mv) (hpr : proposer s = pr)
    (h1 : st1 = (Node.tickStep proposer dg self st (t : Int) x .acTick).1)
    (h2 : st2 = (Node.tickStep proposer dg self st1 (t : Int) x .proposal).1)
    (hd : ∀ H p, (Node.acProposal st1 (t : Int)).2.2 = some (H, p) →
      d = dg (some H.head.root) s x (st1.fg.proposalAttestations H.head) p) :
    (nodeOnTickExecutable sp (absNodeValue sp.n B.bytes) self pr mv fd t s d = none ↔
      ¬ (4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1)) ∨
        s < (absNodeValue sp.n B.bytes).m ∨ timeLimit ≤ t ∨
        (timeLimit : Int) ≤ 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2) ∨
        lockCapacity < st1.ac.locks.ncard ∨ voteCapacity < (st1.ac.entries s).length ∨
        (Node.Proposes (P := sp.toParams) proposer self (t : Int) ∧ ∃ H p blk,
          (Node.acProposal st1 (t : Int)).2.2 = some (H, p) ∧
          blk = Node.mkBlock (A := AC.goldilocksAC sp (List (FG.Att sp.n))) dg self st1.fg
            (t : Int) x H.head p ∧
          (declCapacity < p.1.length ∨ (∃ y ∈ p.1, y.slot + 1 ≠ s) ∨
            Store.onBlock st1.fg blk = none ∨ blockCount B.bytes = blockCapacity ∨
            blockAttCapacity < blk.fgPayload.length ∨
            attCapacity < (st1.fg.addAtts blk.fgPayload).atts.length ∨
            lockCapacity < st2.ac.locks.ncard ∨ voteCapacity < (st2.ac.entries s).length)) ∨
        (fd = true ∧ ∃ C, (Node.acToFG st2 (t : Int)).2.2 = some C ∧
          (st2.fg.blocks C.root = none ∨ st2.fg.blocks (st2.fg.σ C.root).Th = none ∨
            ∃ a Λ', st2.fg.attest st2.record self C = some (a, Λ') ∧
              (recordCapacity < (recordAttValue (absNodeValue sp.n B.bytes).record a).length ∨
                (a.timeout = true ∧ ∃ it ∈ recordAttValue (absNodeValue sp.n B.bytes).record a,
                  it.height = a.h ∧ timeoutCapacity < it.timeouts.length))))) ∧
    ∀ v' xs b c a,
      nodeOnTickExecutable sp (absNodeValue sp.n B.bytes) self pr mv fd t s d =
        some (v', xs, b, c, a) →
      DeclSlots v' ∧
      (∀ B' : ConcreteState, absNodeValue sp.n B'.bytes = v' →
        AbsNode sp B'.bytes (Node.onTick proposer dg self st (t : Int) x fd).1) ∧
      (Node.onTick proposer dg self st (t : Int) x fd).2.flatMap cutVotes = xs ∧
      (∀ H p, Node.Proposes (P := sp.toParams) proposer self (t : Int) →
        (Node.acProposal st1 (t : Int)).2.2 = some (H, p) →
        ∃ a', b = some (a', p) ∧
          a'.Of (Node.mkBlock (A := AC.goldilocksAC sp (List (FG.Att sp.n))) dg self st1.fg
            (t : Int) x H.head p)) ∧
      ((¬ Node.Proposes (P := sp.toParams) proposer self (t : Int) ∨
        (Node.acProposal st1 (t : Int)).2.2 = none) → b = none) ∧
      (c = if fd = true then (Node.acToFG st2 (t : Int)).2.2.map fun C => C.root else none) ∧
      a = if fd = true then
        ((Node.acToFG st2 (t : Int)).2.2.bind fun C =>
          st2.fg.attest st2.record self C).map Prod.fst
        else none := by
  have hT1 : Node.tickStep proposer dg self st (t : Int) x .acTick =
      ({ st with ac := (AC.acOnTick sp self st.ac (Store.toFrame st.fg) (t : Int)).1 },
        [.ac ⟨.tick, Store.toFrame st.fg,
          (AC.acOnTick sp self st.ac (Store.toFrame st.fg) (t : Int)).2⟩]) := rfl
  have hon1 := onTick_fst sp proposer dg self st (t : Int) x fd
  have hon2 := onTick_snd sp proposer dg self st (t : Int) x fd
  rw [← h1] at hon1 hon2
  rw [← h2] at hon1 hon2
  rw [hon1, hon2]
  have hcut1 : (Node.tickStep proposer dg self st (t : Int) x .acTick).2.flatMap cutVotes =
      (AC.acOnTick sp self st.ac (Store.toFrame st.fg) (t : Int)).2.map fun e => e.msg := by
    rw [hT1]
    exact List.append_nil _
  have hst1 : st1 =
      { st with ac := (AC.acOnTick sp self st.ac (Store.toFrame st.fg) (t : Int)).1 } := by
    rw [h1, hT1]
  clear hon1 hon2 hT1 h1
  obtain ⟨hv, hw, hD, hN, hR, hC⟩ := AbsNodeD.of_state hI hA
  have hsl : ∀ y ∈ (advanceSlot (absNodeValue sp.n B.bytes) s).poolBefore, y.1.slot = s - 1 :=
    advanceSlot_slots s (fun y hy => poolVotes_slot hy) (fun y hy => poolVotes_slot hy)
  have hfull : blockCapacity ≤ (absNodeValue sp.n B.bytes).sigma.blocks.length ↔
      blockCount B.bytes = blockCapacity := by
    show blockCapacity ≤ (absValue sp.n B.bytes).blocks.length ↔ _
    rw [length_absValue]
    exact ⟨fun h => Nat.le_antisymm hI.1.blockCount_le h, fun h => Nat.le_of_eq h.symm⟩
  generalize absNodeValue sp.n B.bytes = v at hv hw hD hN hR hC hsl hfull ⊢
  -- The tick of the AC.
  obtain ⟨k1rej, k1acc⟩ := acOnTickExecutable_absValue sp v st.fg st.ac self mv t s hv hw hD hsl hN
    hC hk hmv
  have hac1 : st1.ac = (AC.acOnTick sp self st.ac (Store.toFrame st.fg) (t : Int)).1 := by
    rw [hst1]
  rw [← hac1] at k1rej k1acc
  unfold nodeOnTickExecutable
  cases h1v : acOnTickExecutable sp v self mv t s with
  | none =>
    dsimp only
    refine ⟨⟨fun _ => ?_, fun _ => rfl⟩, fun v' xs b c a h => (nomatch h)⟩
    rcases k1rej.1 h1v with h | h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
  | some w =>
    obtain ⟨v1, x1⟩ := w
    dsimp only
    obtain ⟨e1σ, e1r, e1i, e1m, e1pb, hD1, hC1, hmsg1⟩ := k1acc v1 x1 h1v
    have hnot1 := fun h => Option.some_ne_none _ (h1v.symm.trans (k1rej.2 h))
    have ht12 : 4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1) :=
      Classical.byContradiction fun h => hnot1 (.inl h)
    have ht4 : t < timeLimit := Nat.lt_of_not_le fun h => hnot1 (.inr (.inr (.inl h)))
    have ht5 : 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2) < (timeLimit : Int) :=
      Int.not_le.1 fun h => hnot1 (.inr (.inr (.inr (.inl h))))
    have hV1 : AbsNodeD sp v1 st1 := by
      rw [hst1]
      refine ⟨by rw [e1σ]; exact hv, by rw [e1σ]; exact hw, hD1, ?_, by rw [e1r]; exact hR, ?_⟩
      · show List.Forall₂ _ v1.sigma.blocks v1.metadata
        rw [e1σ, e1i]
        exact hN
      · rw [hac1] at hC1
        exact hC1
    have hmv1 : st1.ac.mayVote s = mv := by
      rw [hac1, acOnTick_mayVote]
      exact hmv
    have hsl1 : ∀ y ∈ v1.poolBefore, y.1.slot = s - 1 := by
      rw [e1pb]
      exact hsl
    -- The proposal step.
    obtain ⟨k2rej, k2acc⟩ := tickProposalStep_absValue sp v1 st1 self pr mv t s d x proposer dg
      hV1 e1m hsl1 ht12.1 ht12.2 ht4 ht5 hmv1 hpr hd
    rw [← h2] at k2rej k2acc
    rw [e1σ, hfull] at k2rej
    cases h2v : (if 0 < s ∧ (t : Int) = 4 * sp.Δ * (s : Int) ∧ pr = self then
        tickProposalValue sp v1 self mv t s d else some (v1, none, none)) with
    | none =>
      dsimp only
      exact ⟨⟨fun _ => .inr (.inr (.inr (.inr (.inr (.inr (.inl (k2rej.1 h2v))))))),
        fun _ => rfl⟩, fun v' xs b c a h => (nomatch h)⟩
    | some w2 =>
      obtain ⟨v2, x2, b2⟩ := w2
      dsimp only
      obtain ⟨hV2, e2m, e2pb, e2r, hvotes2, hb1, hb2⟩ := k2acc v2 x2 b2 h2v
      have hnot2 := fun h => Option.some_ne_none _ (h2v.symm.trans (k2rej.2 h))
      -- The FG update.
      obtain ⟨k3rej, k3acc⟩ := tickFgStep_absValue sp v2 st2 self fd t s x proposer dg hV2 e2m
        ht12.1 ht12.2 ht4 ht5
      rw [e2r, e1r] at k3rej
      cases h3v : (if fd = true then tickFgValue sp v2 self t s else some (v2, none, none)) with
      | none =>
        dsimp only
        exact ⟨⟨fun _ => .inr (.inr (.inr (.inr (.inr (.inr (.inr (k3rej.1 h3v))))))),
          fun _ => rfl⟩, fun v' xs b c a h => (nomatch h)⟩
      | some w3 =>
        obtain ⟨v3, c3, a3⟩ := w3
        dsimp only
        obtain ⟨hV3, hvotes3, hc3, ha3⟩ := k3acc v3 c3 a3 h3v
        have hnot3 := fun h => Option.some_ne_none _ (h3v.symm.trans (k3rej.2 h))
        refine ⟨⟨fun h => (nomatch h), fun h => ?_⟩, fun v' xs b c a h => ?_⟩
        · rcases h with h | h | h | h | h | h | h | h
          · exact (hnot1 (.inl h)).elim
          · exact (hnot1 (.inr (.inl h))).elim
          · exact (hnot1 (.inr (.inr (.inl h)))).elim
          · exact (hnot1 (.inr (.inr (.inr (.inl h))))).elim
          · exact (hnot1 (.inr (.inr (.inr (.inr (.inl h)))))).elim
          · exact (hnot1 (.inr (.inr (.inr (.inr (.inr h)))))).elim
          · exact (hnot2 h).elim
          · exact (hnot3 h).elim
        · cases h
          refine ⟨hV3.2.2.1, fun B' hB' => ?_, ?_, hb1, hb2, hc3, ha3⟩
          · subst hB'
            exact hV3.absNode
          · rw [List.flatMap_append, List.flatMap_append, hcut1, hvotes2, hvotes3, hmsg1,
              List.append_nil]

end GoldilocksAsm
