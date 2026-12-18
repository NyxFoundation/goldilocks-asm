module

public import GoldilocksAsm.NodeOnTick.Correctness.Run
public import GoldilocksAsm.NodeOnTick.Executable
public import GoldilocksAsm.AcProposal.Correctness.Model
public import GoldilocksAsm.Common.BlockArgument
import GoldilocksAsm.AcOnTick.Correctness
import GoldilocksAsm.AcProposal.Correctness
import GoldilocksAsm.AcToFG.Correctness
import GoldilocksAsm.MkBlock.Correctness
import GoldilocksAsm.NodeOnBlock.Correctness
import GoldilocksAsm.Attest.Correctness.ReadBack

/-! # What the node handler of a tick leaves, as a value

`nodeOnTick_exec` (`NodeOnTick/Correctness/Run.lean`) says what a call of the procedure of the node
handler of a tick leaves as the steps the call took (`NodeOnTickLeft`), each with what its procedure
left. `nodeOnTick_left_value` reads it as `nodeOnTickExecutable` (`NodeOnTick/Executable.lean`):
the call returns 0 exactly on what the function rejects, and else the abstract value of the
concrete state is the one the function returns, and the tick output stands for the rest of what it
returns.

The abstraction function of a tick output is `absTickOutput`: the head of the vote of `ac_on_tick`,
the head of the vote of `ac_on_block` for the proposed block, the proposed block with its AC
payload, the root of the block `ac_to_fg` returns, and the attestation signed, each if the tick
output says there is one.

Each step is read with the theorem of its procedure: `acOnTick_left_value`,
`acProposal_left_value`, `mkBlock_left_value`, `nodeOnBlock_left_value`, `acToFG_left_value`, and
the value `AttestOutcome` already states. The proposal and the FG update are read on their own
(`tickProposal_value`, `tickUpdate_value`), each with the quadwords of the tick output it writes,
and `tickPath_value` puts them after `ac_on_tick`. Nothing here depends on the machine. -/

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-- **The abstraction function of a tick output**: the head of the vote `ac_on_tick` emits, the head
of the vote `ac_on_block` emits when the proposed block is received, the proposed block with its AC
payload, the root of the block `ac_to_fg` returns, and the attestation signed. Each is there when
its quadword of the tick output is not 0. The votes are those of the validator of the call in its
slot. -/
@[expose] public def absTickOutput (n : Nat) (W : List UInt8) :
    Option Nat × Option Nat × Option (BlockArg n × AC.Payload n) × Option Nat ×
      Option (FG.Att n) :=
  (if qwordAt W 0 = 0#64 then none else some (qwordAt W 1).toNat,
    if qwordAt W 2 = 0#64 then none else some (qwordAt W 3).toNat,
    if qwordAt W 4 = 0#64 then none else
      (absArg n (window W tickBlockAt argQwords)).map fun a =>
        (a, absPayloadOutput n (window W tickPayloadAt payloadQwords)),
    if qwordAt W tickSourceAt = 0#64 then none else some (qwordAt W (tickSourceAt + 1)).toNat,
    if qwordAt W (tickSourceAt + 2) = 0#64 then none else
      absItem? n (itemAt (window W tickAttAt itemQwords) 0))

/-! ## The steps on abstract values, case by case -/

section
variable {sp : AC.ACParams} {v v1 v2 v3 : AbsNodeValue sp.n} {self pr : Fin sp.n} {mv fd : Bool}
  {t s d r : Nat}

private theorem tickProposalValue_none (h : acProposalExecutable sp v t s = none) :
    tickProposalValue sp v self mv t s d = none := by
  simp only [tickProposalValue, h]

private theorem tickProposalValue_stay (h : acProposalExecutable sp v t s = some (v1, none)) :
    tickProposalValue sp v self mv t s d = some (v1, none, none) := by
  simp only [tickProposalValue, h]

private theorem tickProposalValue_none₂ {p : AC.Payload sp.n}
    (h : acProposalExecutable sp v t s = some (v1, some (r, p)))
    (hm : mkBlockExecutable sp v1 self t s r d = none) :
    tickProposalValue sp v self mv t s d = none := by
  simp only [tickProposalValue, h, hm]

private theorem tickProposalValue_none₃ {p : AC.Payload sp.n} {a : BlockArg sp.n}
    (h : acProposalExecutable sp v t s = some (v1, some (r, p)))
    (hm : mkBlockExecutable sp v1 self t s r d = some (v2, a))
    (hb : nodeOnBlockExecutable sp v2 self mv t s (some a) (some (declaredOf p)) = none) :
    tickProposalValue sp v self mv t s d = none := by
  simp only [tickProposalValue, h, hm, hb]

private theorem tickProposalValue_some {p : AC.Payload sp.n} {a : BlockArg sp.n}
    {x : Option (AC.Vote sp.n)}
    (h : acProposalExecutable sp v t s = some (v1, some (r, p)))
    (hm : mkBlockExecutable sp v1 self t s r d = some (v2, a))
    (hb : nodeOnBlockExecutable sp v2 self mv t s (some a) (some (declaredOf p)) =
      some (v3, x)) :
    tickProposalValue sp v self mv t s d = some (v3, x, some (a, p)) := by
  simp only [tickProposalValue, h, hm, hb]

private theorem tickFgValue_none (h : acToFGExecutable sp v t s = none) :
    tickFgValue sp v self t s = none := by
  simp only [tickFgValue, h]

private theorem tickFgValue_stay (h : acToFGExecutable sp v t s = some (v1, none)) :
    tickFgValue sp v self t s = some (v1, none, none) := by
  simp only [tickFgValue, h]

private theorem tickFgValue_none₂ (h : acToFGExecutable sp v t s = some (v1, some r))
    (ha : attestValue v1 self r = none) : tickFgValue sp v self t s = none := by
  simp only [tickFgValue, h, ha]

private theorem tickFgValue_some {a : Option (FG.Att sp.n)}
    (h : acToFGExecutable sp v t s = some (v1, some r))
    (ha : attestValue v1 self r = some (v2, a)) :
    tickFgValue sp v self t s = some (v2, some r, a) := by
  simp only [tickFgValue, h, ha]

private theorem onTick_none (h : acOnTickExecutable sp v self mv t s = none) :
    nodeOnTickExecutable sp v self pr mv fd t s d = none := by
  simp only [nodeOnTickExecutable, h]

private theorem onTick_none₂ {x1 : Option (AC.Vote sp.n)}
    (h : acOnTickExecutable sp v self mv t s = some (v1, x1))
    (hp : (if 0 < s ∧ (t : Int) = 4 * sp.Δ * (s : Int) ∧ pr = self then
      tickProposalValue sp v1 self mv t s d else some (v1, none, none)) = none) :
    nodeOnTickExecutable sp v self pr mv fd t s d = none := by
  unfold nodeOnTickExecutable
  rw [h]
  dsimp only
  rw [hp]

private theorem onTick_none₃ {x1 x2 : Option (AC.Vote sp.n)}
    {b : Option (BlockArg sp.n × AC.Payload sp.n)}
    (h : acOnTickExecutable sp v self mv t s = some (v1, x1))
    (hp : (if 0 < s ∧ (t : Int) = 4 * sp.Δ * (s : Int) ∧ pr = self then
      tickProposalValue sp v1 self mv t s d else some (v1, none, none)) = some (v2, x2, b))
    (hf : (if fd = true then tickFgValue sp v2 self t s else some (v2, none, none)) = none) :
    nodeOnTickExecutable sp v self pr mv fd t s d = none := by
  unfold nodeOnTickExecutable
  rw [h]
  dsimp only
  rw [hp]
  dsimp only
  rw [hf]

private theorem onTick_some {x1 x2 : Option (AC.Vote sp.n)}
    {b : Option (BlockArg sp.n × AC.Payload sp.n)} {c : Option Nat} {a : Option (FG.Att sp.n)}
    (h : acOnTickExecutable sp v self mv t s = some (v1, x1))
    (hp : (if 0 < s ∧ (t : Int) = 4 * sp.Δ * (s : Int) ∧ pr = self then
      tickProposalValue sp v1 self mv t s d else some (v1, none, none)) = some (v2, x2, b))
    (hf : (if fd = true then tickFgValue sp v2 self t s else some (v2, none, none)) =
      some (v3, c, a)) :
    nodeOnTickExecutable sp v self pr mv fd t s d =
      some (v3, x1.toList ++ x2.toList, b, c, a) := by
  unfold nodeOnTickExecutable
  rw [h]
  dsimp only
  rw [hp]
  dsimp only
  rw [hf]

end

/-! ## The quadwords of a tick output -/

/-- A window of bytes is the bytes whose quadwords it has. -/
private theorem window_of_qwords {X V : List UInt8} {a n : Nat} (hX : 8 * (a + n) ≤ X.length)
    (hV : V.length = 8 * n) (h : ∀ j, j < n → qwordAt X (a + j) = qwordAt V j) :
    window X a n = V :=
  eq_of_qwordAt n (length_window hX) hV fun j hj => (qwordAt_window hj).trans (h j hj)

/-- Declared head votes with one support flag each are those of `declaredOf` for the payload they
stand for. -/
private theorem declared_eq {n : Nat} {l : List (AC.Vote n × Bool)}
    (h : ∀ (x : AC.Vote n) (b b' : Bool), (x, b) ∈ l → (x, b') ∈ l → b = b') :
    l = declaredOf (l.map Prod.fst, (l.filter Prod.snd).map Prod.fst) := by
  show l = (l.map Prod.fst).map fun x => (x, decide (x ∈ (l.filter Prod.snd).map Prod.fst))
  rw [List.map_map]
  refine (List.map_id l).symm.trans (List.map_congr_left fun y hy => ?_)
  obtain ⟨x, b⟩ := y
  show (x, b) = (x, decide (x ∈ (l.filter Prod.snd).map Prod.fst))
  refine congrArg (Prod.mk x) ?_
  cases b with
  | true =>
    exact (decide_eq_true (List.mem_map.2 ⟨(x, true), List.mem_filter.2 ⟨hy, rfl⟩, rfl⟩)).symm
  | false =>
    refine (decide_eq_false fun hm => ?_).symm
    obtain ⟨z, hz, ez⟩ := List.mem_map.1 hm
    obtain ⟨hz1, hz2⟩ := List.mem_filter.1 hz
    have ez' : z = (x, true) := Prod.ext ez hz2
    rw [ez'] at hz1
    exact absurd (h x false true hy hz1) (by decide)

/-- **The tick output of a proposal.** The tick output `W` gets the payload `V`, the block `V₂` and
the quadword 4 that says a block is proposed. A tick output `W'` that has these quadwords, but for
the quadwords 2 and 3 of the vote, has the quadwords of `W` outside the proposal, and stands for the
block and the payload. The quadwords before the block are those of `W` until the vote is
written. -/
private theorem proposal_output {n : Nat} {W V V₂ W' : List UInt8} {blk : BlockArg n}
    (hW : W.length = 1064) (hVl : V.length = 520) (hV₂ : V₂.length = 432)
    (hblk : absArg n V₂ = some blk) (hWl : W'.length = 1064)
    (hq : ∀ j, j ≠ 2 → j ≠ 3 →
      qwordAt W' j = qwordAt (setQword (setWindow (setWindow W 59 V) 5 V₂) 4 1#64) j) :
    (∀ j, j < 2 ∨ 124 ≤ j → qwordAt W' j = qwordAt W j) ∧
    (if qwordAt W' 4 = 0#64 then none else
        (absArg n (window W' 5 54)).map fun a => (a, absPayloadOutput n (window W' 59 65))) =
      some (blk, absPayloadOutput n V) ∧
    ∀ j, j < 4 → qwordAt (setQword (setWindow (setWindow W 59 V) 5 V₂) 4 1#64) j = qwordAt W j := by
  have hX : (setWindow W 59 V).length = 1064 :=
    (length_setWindow (n := 65) hVl (by rw [hW]; decide)).trans hW
  have hX₂ : (setWindow (setWindow W 59 V) 5 V₂).length = 1064 :=
    (length_setWindow (n := 54) hV₂ (by rw [hX]; decide)).trans hX
  have qY : ∀ j, j ≠ 4 → qwordAt (setQword (setWindow (setWindow W 59 V) 5 V₂) 4 1#64) j =
      qwordAt (setWindow (setWindow W 59 V) 5 V₂) j :=
    fun j hj => qwordAt_setQword_ne _ (by rw [hX₂]; decide) hj
  have low : ∀ j, j < 5 → qwordAt (setWindow (setWindow W 59 V) 5 V₂) j = qwordAt W j :=
    fun j hj => (qwordAt_setWindow_of_lt (by rw [hX]; decide) hj).trans
      (qwordAt_setWindow_of_lt (by rw [hW]; decide) (by omega))
  have eA : window W' 5 54 = V₂ :=
    window_of_qwords (by rw [hWl]; decide) hV₂ fun j hj =>
      (hq (5 + j) (by omega) (by omega)).trans ((qY (5 + j) (by omega)).trans
        (qwordAt_setWindow_window (n := 54) (by rw [hX]; decide) hV₂ hj))
  have eD : window W' 59 65 = V :=
    window_of_qwords (by rw [hWl]; decide) hVl fun j hj =>
      (hq (59 + j) (by omega) (by omega)).trans ((qY (59 + j) (by omega)).trans
        ((qwordAt_setWindow_of_ge (n := 54) (by rw [hX]; decide) hV₂ (by omega)).trans
          (qwordAt_setWindow_window (n := 65) (by rw [hW]; decide) hVl hj)))
  have e4 : qwordAt W' 4 = 1#64 :=
    (hq 4 (by decide) (by decide)).trans (qwordAt_setQword_self _ (by rw [hX₂]; decide))
  refine ⟨fun j hj => ?_, ?_, fun j hj => (qY j (by omega)).trans (low j (by omega))⟩
  · refine (hq j (by omega) (by omega)).trans ((qY j (by omega)).trans ?_)
    rcases hj with hj | hj
    · exact low j (by omega)
    · exact (qwordAt_setWindow_of_ge (n := 54) (by rw [hX]; decide) hV₂ (by omega)).trans
        (qwordAt_setWindow_of_ge (n := 65) (by rw [hW]; decide) hVl (by omega))
  · rw [ite_eq_right (by rw [e4]; decide), eA, eD, hblk]
    rfl

/-! ## The proposal -/

/-- A proposal is due exactly when the function runs the proposal step. -/
private theorem due_iff (sp : AC.ACParams) {Δ : Nat} (hDl : sp.Δ = (Δ : Int))
    {σ τ v π : BitVec 64} (hv : v.toNat < sp.n) (hπ : π.toNat < sp.n) :
    ProposalDue Δ σ τ v π ↔
      (0 < σ.toNat ∧ (τ.toNat : Int) = 4 * sp.Δ * (σ.toNat : Int) ∧
        (⟨π.toNat, hπ⟩ : Fin sp.n) = ⟨v.toNat, hv⟩) := by
  have c : 4 * sp.Δ * (σ.toNat : Int) = ((4 * (Δ * σ.toNat) : Nat) : Int) := by
    rw [hDl, Int.mul_assoc, Int.natCast_mul, Int.natCast_mul]; rfl
  rw [c]
  unfold ProposalDue
  constructor
  · rintro ⟨h0, e, ht⟩
    refine ⟨Nat.pos_of_ne_zero fun h => h0 (BitVec.eq_of_toNat_eq h), by rw [ht], ?_⟩
    exact Fin.ext (congrArg BitVec.toNat e)
  · rintro ⟨h0, ht, he⟩
    refine ⟨fun h => ?_, BitVec.eq_of_toNat_eq (Fin.mk.inj he), Int.ofNat_inj.1 ht⟩
    rw [h] at h0
    exact absurd h0 (by decide)

set_option maxHeartbeats 1000000 in
/-- **What the proposal of a tick leaves, read as the proposal step of `nodeOnTickExecutable`.**
From a concrete state `B` the procedures can run on and a tick output `W` whose quadwords 2 and 4
are 0, for a validator `v` and a proposer `π` below `n`: a rejected proposal is one the step
rejects; and else the procedures can run on the concrete state `B'`, the tick output `W'` has the
quadwords of `W` outside those of the proposal, the abstract value of `B'` is the one the step
returns, and `W'` stands for the vote and the block with its AC payload the step returns. -/
private theorem tickProposal_value (sp : AC.ACParams) (hn : sp.n ≤ validatorLimit) {Δ : Nat}
    (hDl : sp.Δ = (Δ : Int)) {B W B' W' : List UInt8} {σ τ v π pm dg : BitVec 64} {ok : Bool}
    (hs : TickState sp.n B) (hv : v.toNat < sp.n) (hπ : π.toNat < sp.n) (hW : W.length = 1064)
    (h2 : qwordAt W 2 = 0#64) (h4 : qwordAt W 4 = 0#64)
    (h : TickProposalLeft sp Δ B W B' W' σ τ v π pm dg ok) :
    (ok = false →
      (if 0 < σ.toNat ∧ (τ.toNat : Int) = 4 * sp.Δ * (σ.toNat : Int) ∧
          (⟨π.toNat, hπ⟩ : Fin sp.n) = ⟨v.toNat, hv⟩ then
        tickProposalValue sp (absNodeValue sp.n B) ⟨v.toNat, hv⟩ (decide (pm ≠ 0#64)) τ.toNat
          σ.toNat dg.toNat
      else some (absNodeValue sp.n B, none, none)) = none) ∧
    (ok = true → TickState sp.n B' ∧ W'.length = 1064 ∧
      (∀ j, j < 2 ∨ 124 ≤ j → qwordAt W' j = qwordAt W j) ∧
      ∃ (x : Option Nat) (b : Option (BlockArg sp.n × AC.Payload sp.n)),
        (if 0 < σ.toNat ∧ (τ.toNat : Int) = 4 * sp.Δ * (σ.toNat : Int) ∧
            (⟨π.toNat, hπ⟩ : Fin sp.n) = ⟨v.toNat, hv⟩ then
          tickProposalValue sp (absNodeValue sp.n B) ⟨v.toNat, hv⟩ (decide (pm ≠ 0#64)) τ.toNat
            σ.toNat dg.toNat
        else some (absNodeValue sp.n B, none, none)) =
          some (absNodeValue sp.n B',
            x.map fun r => (⟨⟨v.toNat, hv⟩, σ.toNat, r⟩ : AC.Vote sp.n), b) ∧
        (if qwordAt W' 2 = 0#64 then none else some (qwordAt W' 3).toNat) = x ∧
        (if qwordAt W' 4 = 0#64 then none else
          (absArg sp.n (window W' 5 54)).map fun a =>
            (a, absPayloadOutput sp.n (window W' 59 65))) = b) := by
  obtain ⟨hB, hI, hF⟩ := hs
  have hdue := due_iff sp hDl (σ := σ) (τ := τ) hv hπ
  rcases h with ⟨hnd, hok, eB, eW⟩ | ⟨hd, B₂, V, x, y, hpo, hcase⟩
  · -- No proposal is due.
    rw [eB, eW, ite_eq_right fun hc => hnd (hdue.2 hc)]
    exact ⟨fun hf => absurd (hok.symm.trans hf) (by decide),
      fun _ => ⟨⟨hB, hI, hF⟩, hW, fun _ _ => rfl, none, none, rfl, ite_eq_left h2, ite_eq_left h4⟩⟩
  rw [ite_eq_left (hdue.1 hd)]
  obtain ⟨hI₂, hres⟩ := acProposal_left_value sp hn hDl hI hF hpo
  have hWw : (window W 59 65).length = 520 := length_window (by rw [hW]; decide)
  rcases hcase with ⟨hx0, hok⟩ | ⟨hx0, hx2, hok, eB, eW⟩ | ⟨hx2, B₃, V₂, z, hV₂, hmk, hcase⟩
  · -- The procedure of `ac_proposal` rejects.
    refine ⟨fun _ => ?_, fun ht => absurd (hok.symm.trans ht) (by decide)⟩
    rcases hres with ⟨-, -, -, hno⟩ | ⟨r, -, ⟨h1, -⟩ | ⟨h2', -⟩⟩
    · exact tickProposalValue_none hno
    · exact absurd (hx0.symm.trans h1) (by decide)
    · exact absurd (hx0.symm.trans h2') (by decide)
  · -- It returns no parent.
    rw [eB, eW]
    refine ⟨fun hf => absurd (hok.symm.trans hf) (by decide), fun _ => ?_⟩
    obtain ⟨hs₂, -⟩ := hpo.state hn ⟨hB, hI, hF⟩ hx0
    rcases hres with ⟨h0, -⟩ | ⟨r, hex, ⟨-, eV, er⟩ | ⟨h2', -⟩⟩
    · exact absurd h0 hx0
    · rw [eV, setWindow_window (W := W) (a := 59) (n := 65) (by rw [hW]; decide)]
      rw [er] at hex
      exact ⟨hs₂, hW, fun _ _ => rfl, none, none, tickProposalValue_stay hex, ite_eq_left h2,
        ite_eq_left h4⟩
    · exact absurd h2' hx2
  -- It returns a parent: the procedure that builds the block.
  subst hx2
  obtain ⟨hs₂, -⟩ := hpo.state hn ⟨hB, hI, hF⟩ (by decide)
  have hex : acProposalExecutable sp (absNodeValue sp.n B) τ.toNat σ.toNat =
      some (absNodeValue sp.n B₂, some (y.toNat, absPayloadOutput sp.n V)) := by
    rcases hres with ⟨h0, -⟩ | ⟨r, hex, ⟨h1, -⟩ | ⟨-, er⟩⟩
    · exact absurd h0 (by decide)
    · exact absurd h1 (by decide)
    · rw [er] at hex
      exact hex
  obtain ⟨hVl, hpa⟩ : V.length = 520 ∧
      absPayloadArg sp.n V = some (declaredOf (absPayloadOutput sp.n V)) := by
    rcases hpo with ⟨h0, -⟩ | ⟨-, -, ⟨h1, -⟩ | ⟨-, -, c, d, -, -, -, hwr⟩⟩
    · exact absurd h0 (by decide)
    · exact absurd h1 (by decide)
    · obtain ⟨g1, g2⟩ := payload_arg (n := sp.n) (hI₂.pools 0 (by decide)).1 hwr
      exact ⟨hwr.length.trans hWw, g1.trans (congrArg some (declared_eq g2))⟩
  have hX : (setWindow W 59 V).length = 1064 :=
    (length_setWindow (n := 65) hVl (by rw [hW]; decide)).trans hW
  have hX₂ : (setWindow (setWindow W 59 V) 5 V₂).length = 1064 :=
    (length_setWindow (n := 54) hV₂ (by rw [hX]; decide)).trans hX
  obtain ⟨hI₃, hmres⟩ := mkBlock_left_value sp hn hDl hs₂.2.1 hmk
  rcases hcase with ⟨hz0, hok⟩ | ⟨hz0, B₄, a, c, hnb, hcase⟩
  · -- It rejects.
    refine ⟨fun _ => ?_, fun ht => absurd (hok.symm.trans ht) (by decide)⟩
    rcases hmres with ⟨-, -, -, hno⟩ | ⟨h1, -⟩
    · exact tickProposalValue_none₂ hex (hno hv)
    · exact absurd (hz0.symm.trans h1) (by decide)
  obtain ⟨hs₃, -⟩ := hmk.state hn hs₂ hz0
  obtain ⟨blk, hmx, hblk, hcnt⟩ : ∃ blk,
      mkBlockExecutable sp (absNodeValue sp.n B₂) ⟨v.toNat, hv⟩ τ.toNat σ.toNat y.toNat
        dg.toNat = some (absNodeValue sp.n B₃, blk) ∧
      absArg sp.n V₂ = some blk ∧ argCount V₂ ≤ blockAttCapacity := by
    rcases hmres with ⟨h0, -⟩ | ⟨-, _, blk, g1, g2, g3⟩
    · exact absurd h0 hz0
    · exact ⟨blk, g1, g2, g3⟩
  -- The procedure of the node handler of a block, on the block and the payload written.
  have eA : window (setWindow (setWindow W 59 V) 5 V₂) 5 54 = V₂ :=
    window_of_qwords (by rw [hX₂]; decide) hV₂ fun j hj =>
      qwordAt_setWindow_window (n := 54) (by rw [hX]; decide) hV₂ hj
  have eD : window (setWindow (setWindow W 59 V) 5 V₂) 59 65 = V :=
    window_of_qwords (by rw [hX₂]; decide) hVl fun j hj =>
      (qwordAt_setWindow_of_ge (n := 54) (by rw [hX]; decide) hV₂ (by omega)).trans
        (qwordAt_setWindow_window (n := 65) (by rw [hW]; decide) hVl hj)
  rw [eA, eD] at hnb
  obtain ⟨hI₄, hnres⟩ := nodeOnBlock_left_value sp hn hDl hs₃.1 hs₃.2.1 hnb
  rcases hcase with ⟨ha0, hok⟩ | ⟨ha0, hok, eB, hWe⟩
  · -- It rejects.
    refine ⟨fun _ => ?_, fun ht => absurd (hok.symm.trans ht) (by decide)⟩
    rcases hnres with ⟨-, -, hge | hgt | ⟨_, hno⟩⟩ | ⟨_, e, -, -, ⟨h1, -⟩ | ⟨h2', -⟩⟩
    · exact absurd hv (Nat.not_lt.2 hge)
    · exact absurd hcnt (Nat.not_le.2 hgt)
    · rw [hblk, hpa] at hno
      exact tickProposalValue_none₃ hex hmx hno
    · exact absurd (ha0.symm.trans h1) (by decide)
    · exact absurd (ha0.symm.trans h2') (by decide)
  -- The block is proposed.
  rw [eB]
  refine ⟨fun hf => absurd (hok.symm.trans hf) (by decide), fun _ => ?_⟩
  obtain ⟨hs₄, -⟩ := hnb.state hn hs₃ ha0
  obtain ⟨e, hnx, hr⟩ : ∃ e,
      nodeOnBlockExecutable sp (absNodeValue sp.n B₃) ⟨v.toNat, hv⟩ (decide (pm ≠ 0#64)) τ.toNat
        σ.toNat (some blk) (some (declaredOf (absPayloadOutput sp.n V))) =
          some (absNodeValue sp.n B₄, e) ∧
      ((a = 1#64 ∧ e = none) ∨ (a = 2#64 ∧ e = some ⟨⟨v.toNat, hv⟩, σ.toNat, c.toNat⟩)) := by
    rcases hnres with ⟨h0, -⟩ | ⟨_, e, -, hval, hr⟩
    · exact absurd h0 ha0
    · rw [hblk, hpa] at hval
      exact ⟨e, hval, hr⟩
  have hval := tickProposalValue_some hex hmx hnx
  have hYl : (setQword (setWindow (setWindow W 59 V) 5 V₂) 4 1#64).length = 1064 :=
    (length_setQword _ (by rw [hX₂]; decide)).trans hX₂
  rcases hWe with ⟨ha2, eW⟩ | ⟨ha2, eW⟩
  · -- No vote.
    have he : e = none := by
      rcases hr with ⟨-, he⟩ | ⟨h2', -⟩
      · exact he
      · exact absurd h2' ha2
    rw [he] at hval
    rw [eW]
    obtain ⟨o1, o2, o3⟩ := proposal_output hW hVl hV₂ hblk hYl fun _ _ _ => rfl
    exact ⟨hs₄, hYl, o1, none, some (blk, absPayloadOutput sp.n V), hval,
      ite_eq_left ((o3 2 (by decide)).trans h2), o2⟩
  · -- A vote.
    have he : e = some ⟨⟨v.toNat, hv⟩, σ.toNat, c.toNat⟩ := by
      rcases hr with ⟨h1, -⟩ | ⟨-, he⟩
      · exact absurd (ha2.symm.trans h1) (by decide)
      · exact he
    rw [he] at hval
    rw [eW]
    have hZ1 : (setQword (setQword (setWindow (setWindow W 59 V) 5 V₂) 4 1#64) 2
        1#64).length = 1064 := (length_setQword _ (by rw [hYl]; decide)).trans hYl
    have hZ2 : (setQword (setQword (setQword (setWindow (setWindow W 59 V) 5 V₂) 4 1#64) 2
        1#64) 3 c).length = 1064 := (length_setQword _ (by rw [hZ1]; decide)).trans hZ1
    obtain ⟨o1, o2, -⟩ := proposal_output hW hVl hV₂ hblk hZ2 fun j g2 g3 =>
      (qwordAt_setQword_ne _ (by rw [hZ1]; decide) g3).trans
        (qwordAt_setQword_ne _ (by rw [hYl]; decide) g2)
    have q2 : qwordAt (setQword (setQword (setQword (setWindow (setWindow W 59 V) 5 V₂) 4
        1#64) 2 1#64) 3 c) 2 = 1#64 :=
      (qwordAt_setQword_ne _ (by rw [hZ1]; decide) (by decide)).trans
        (qwordAt_setQword_self _ (by rw [hYl]; decide))
    exact ⟨hs₄, hZ2, o1, some c.toNat, some (blk, absPayloadOutput sp.n V), hval,
      by rw [ite_eq_right (by rw [q2]; decide), qwordAt_setQword_self _ (by rw [hZ1]; decide)], o2⟩

/-! ## The FG update -/

set_option maxHeartbeats 1000000 in
/-- **What the FG update of a tick leaves, read as the FG update of `nodeOnTickExecutable`.** From a
concrete state `B` the procedures can run on and a tick output `W` whose quadwords 124 and 126 are
0, for a validator `v` below `n`: a rejected FG update is one the step rejects; and else the
concrete state `B'` satisfies the representation invariant, the tick output `W'` has the quadwords
of `W` before those of the FG update, the abstract value of `B'` is the one the step returns, and
`W'` stands for the source and the attestation the step returns. -/
private theorem tickUpdate_value (sp : AC.ACParams) (hn : sp.n ≤ validatorLimit) {Δ : Nat}
    (hDl : sp.Δ = (Δ : Int)) {B W B' W' : List UInt8} {σ τ v fd : BitVec 64} {ok : Bool}
    (hs : TickState sp.n B) (hv : v.toNat < sp.n) (hW : W.length = 1064)
    (h124 : qwordAt W 124 = 0#64) (h126 : qwordAt W 126 = 0#64)
    (h : TickUpdateLeft sp Δ B W B' W' σ τ v fd ok) :
    (ok = false →
      (if decide (fd ≠ 0#64) = true then
        tickFgValue sp (absNodeValue sp.n B) ⟨v.toNat, hv⟩ τ.toNat σ.toNat
      else some (absNodeValue sp.n B, none, none)) = none) ∧
    (ok = true → InvNode sp.n B' ∧ W'.length = 1064 ∧
      (∀ j, j < 124 → qwordAt W' j = qwordAt W j) ∧
      ∃ (c : Option Nat) (a : Option (FG.Att sp.n)),
        (if decide (fd ≠ 0#64) = true then
          tickFgValue sp (absNodeValue sp.n B) ⟨v.toNat, hv⟩ τ.toNat σ.toNat
        else some (absNodeValue sp.n B, none, none)) = some (absNodeValue sp.n B', c, a) ∧
        (if qwordAt W' 124 = 0#64 then none else some (qwordAt W' 125).toNat) = c ∧
        (if qwordAt W' 126 = 0#64 then none else
          absItem? sp.n (itemAt (window W' 127 6) 0)) = a) := by
  obtain ⟨hB, hI, hF⟩ := hs
  rcases h with ⟨hfd, hok, eB, eW⟩ | ⟨hfd, B₂, x, y, hfg, hcase⟩
  · -- No FG update is due.
    have hc : ¬ decide (fd ≠ 0#64) = true := by rw [hfd]; decide
    rw [eB, eW, ite_eq_right hc]
    exact ⟨fun hf => absurd (hok.symm.trans hf) (by decide),
      fun _ => ⟨hI, hW, fun _ _ => rfl, none, none, rfl, ite_eq_left h124, ite_eq_left h126⟩⟩
  rw [ite_eq_left (decide_eq_true hfd)]
  obtain ⟨hI₂, hres⟩ := acToFG_left_value sp hn hDl hI hfg
  rcases hcase with ⟨hx0, hok⟩ | ⟨hx0, hx2, hok, eB, eW⟩ | ⟨hx2, B₃, V, c, hat, hcase⟩
  · -- The procedure of `ac_to_fg` rejects.
    refine ⟨fun _ => ?_, fun ht => absurd (hok.symm.trans ht) (by decide)⟩
    rcases hres with ⟨-, -, hno⟩ | ⟨r, -, ⟨h1, -⟩ | ⟨h2, -⟩⟩
    · exact tickFgValue_none hno
    · exact absurd (hx0.symm.trans h1) (by decide)
    · exact absurd (hx0.symm.trans h2) (by decide)
  · -- It returns no block.
    rw [eB, eW]
    refine ⟨fun hf => absurd (hok.symm.trans hf) (by decide), fun _ => ?_⟩
    rcases hres with ⟨h0, -⟩ | ⟨r, hex, ⟨-, er⟩ | ⟨h2, -⟩⟩
    · exact absurd h0 hx0
    · rw [er] at hex
      exact ⟨hI₂, hW, fun _ _ => rfl, none, none, tickFgValue_stay hex, ite_eq_left h124,
        ite_eq_left h126⟩
    · exact absurd h2 hx2
  -- It returns a block: the attestation duty of the FG.
  subst hx2
  have hex : acToFGExecutable sp (absNodeValue sp.n B) τ.toNat σ.toNat =
      some (absNodeValue sp.n B₂, some y.toNat) := by
    rcases hres with ⟨h0, -⟩ | ⟨r, hex, ⟨h1, -⟩ | ⟨-, er⟩⟩
    · exact absurd h0 (by decide)
    · exact absurd h1 (by decide)
    · rw [er] at hex
      exact hex
  obtain ⟨hVl, hat⟩ := hat
  rcases hcase with ⟨hc0, hok⟩ | ⟨hc0, hok, eB, hWe⟩
  · -- It rejects.
    refine ⟨fun _ => ?_, fun ht => absurd (hok.symm.trans ht) (by decide)⟩
    rcases hat with ⟨-, -, hno⟩ | ⟨h1, -⟩ | ⟨h2, -⟩
    · exact tickFgValue_none₂ hex (hno hv)
    · exact absurd (hc0.symm.trans h1) (by decide)
    · exact absurd (hc0.symm.trans h2) (by decide)
  rw [eB]
  refine ⟨fun hf => absurd (hok.symm.trans hf) (by decide), fun _ => ?_⟩
  -- The quadwords of the tick output with the source and what the procedure wrote.
  have hW1 : (setQword W 124 1#64).length = 1064 :=
    (length_setQword _ (by rw [hW]; decide)).trans hW
  have hW2 : (setQword (setQword W 124 1#64) 125 y).length = 1064 :=
    (length_setQword _ (by rw [hW1]; decide)).trans hW1
  have hW3 : (setWindow (setQword (setQword W 124 1#64) 125 y) 127 V).length = 1064 :=
    (length_setWindow (n := 6) hVl (by omega)).trans hW2
  have qlow : ∀ j, j < 127 → j ≠ 124 → j ≠ 125 →
      qwordAt (setWindow (setQword (setQword W 124 1#64) 125 y) 127 V) j = qwordAt W j :=
    fun j hj g4 g5 => (qwordAt_setWindow_of_lt (by rw [hW2]; decide) hj).trans
      ((qwordAt_setQword_ne _ (by rw [hW1]; decide) g5).trans
        (qwordAt_setQword_ne _ (by rw [hW]; decide) g4))
  have q124 : qwordAt (setWindow (setQword (setQword W 124 1#64) 125 y) 127 V) 124 = 1#64 :=
    (qwordAt_setWindow_of_lt (by rw [hW2]; decide) (by decide)).trans
      ((qwordAt_setQword_ne _ (by rw [hW1]; decide) (by decide)).trans
        (qwordAt_setQword_self _ (by rw [hW]; decide)))
  have q125 : qwordAt (setWindow (setQword (setQword W 124 1#64) 125 y) 127 V) 125 = y :=
    (qwordAt_setWindow_of_lt (by rw [hW2]; decide) (by decide)).trans
      (qwordAt_setQword_self _ (by rw [hW1]; decide))
  rcases hWe with ⟨hc2, eW⟩ | ⟨hc2, eW⟩
  · -- No attestation is signed.
    rw [eW]
    rcases hat with ⟨h0, -⟩ | ⟨-, eX, _, hav⟩ | ⟨h2, -⟩
    · exact absurd h0 hc0
    · rw [eX]
      exact ⟨hI₂, hW3, fun j hj => qlow j (by omega) (by omega) (by omega), some y.toNat, none,
        tickFgValue_some hex hav, by rw [ite_eq_right (by rw [q124]; decide), q125],
        ite_eq_left ((qlow 126 (by decide) (by decide) (by decide)).trans h126)⟩
    · exact absurd h2 hc2
  · -- An attestation is signed.
    rw [eW]
    have hW4 : (setQword (setWindow (setQword (setQword W 124 1#64) 125 y) 127 V) 126
        1#64).length = 1064 := (length_setQword _ (by rw [hW3]; decide)).trans hW3
    have q' : ∀ j, j ≠ 126 →
        qwordAt (setQword (setWindow (setQword (setQword W 124 1#64) 125 y) 127 V) 126 1#64) j =
          qwordAt (setWindow (setQword (setQword W 124 1#64) 125 y) 127 V) j :=
      fun j hj => qwordAt_setQword_ne _ (by rw [hW3]; decide) hj
    rcases hat with ⟨h0, -⟩ | ⟨h1, -⟩ | ⟨-, ho, hcap, hto, _, a, hav, hitem⟩
    · exact absurd h0 hc0
    · exact absurd (hc2.symm.trans h1) (by decide)
    · have hav' : attestValue (absNodeValue sp.n B₂) ⟨v.toNat, hv⟩ y.toNat =
          some (absNodeValue sp.n B₃, some a) :=
        hav.trans (congrArg (fun x => some (x, some a)) (absNodeValue_of_record hn hI₂ ho).symm)
      have eV : window (setQword (setWindow (setQword (setQword W 124 1#64) 125 y) 127 V) 126
          1#64) 127 6 = V :=
        window_of_qwords (by omega) hVl fun j hj =>
          (q' (127 + j) (by omega)).trans
            (qwordAt_setWindow_window (n := 6) (by rw [hW2]; decide) hVl hj)
      exact ⟨hI₂.of_record hn ho hcap hto, hW4,
        fun j hj => (q' j (by omega)).trans (qlow j (by omega) (by omega) (by omega)),
        some y.toNat, some a, tickFgValue_some hex hav',
        by rw [ite_eq_right (by rw [q' 124 (by decide), q124]; decide), q' 125 (by decide), q125],
        by rw [ite_eq_right (by rw [qwordAt_setQword_self _ (by rw [hW3]; decide)]; decide), eV,
          hitem]⟩

/-! ## The tick -/

set_option maxHeartbeats 1000000 in
/-- **The steps of a tick, read as `nodeOnTickExecutable`.** From a concrete state `B` the
procedures can run on and a wiped tick output: rejected steps are those of a validator or a proposer
that is not below `n`, or ones the function rejects; and else the concrete state `B'` satisfies the
representation invariant, its abstract value is the one the function returns, and the tick output
`W'` stands for the rest of what the function returns. -/
private theorem tickPath_value (sp : AC.ACParams) (hn : sp.n ≤ validatorLimit) {Δ : Nat}
    (hDl : sp.Δ = (Δ : Int)) {B W B' W' : List UInt8} {σ τ v π pm fd dg : BitVec 64} {ok : Bool}
    (hs : TickState sp.n B) (hw : Wiped W)
    (h : TickPath sp Δ B W B' W' σ τ v π pm fd dg ok) :
    (ok = false → sp.n ≤ v.toNat ∨ sp.n ≤ π.toNat ∨
      ∃ (hv : v.toNat < sp.n) (hπ : π.toNat < sp.n),
        nodeOnTickExecutable sp (absNodeValue sp.n B) ⟨v.toNat, hv⟩ ⟨π.toNat, hπ⟩
          (decide (pm ≠ 0#64)) (decide (fd ≠ 0#64)) τ.toNat σ.toNat dg.toNat = none) ∧
    (ok = true → InvNode sp.n B' ∧
      ∃ (hv : v.toNat < sp.n) (hπ : π.toNat < sp.n) (x₁ x₂ : Option Nat)
        (b : Option (BlockArg sp.n × AC.Payload sp.n)) (c : Option Nat)
        (a : Option (FG.Att sp.n)),
        nodeOnTickExecutable sp (absNodeValue sp.n B) ⟨v.toNat, hv⟩ ⟨π.toNat, hπ⟩
            (decide (pm ≠ 0#64)) (decide (fd ≠ 0#64)) τ.toNat σ.toNat dg.toNat =
          some (absNodeValue sp.n B',
            (x₁.map fun r => (⟨⟨v.toNat, hv⟩, σ.toNat, r⟩ : AC.Vote sp.n)).toList ++
              (x₂.map fun r => (⟨⟨v.toNat, hv⟩, σ.toNat, r⟩ : AC.Vote sp.n)).toList, b, c, a) ∧
        absTickOutput sp.n W' = (x₁, x₂, b, c, a)) := by
  obtain ⟨hWl, hz⟩ := hw
  rcases h with ⟨hπ, hok⟩ | ⟨hπ, B₁, x, y, hta, hcase⟩
  · exact ⟨fun _ => .inr (.inl (Nat.le_of_not_lt hπ)),
      fun ht => absurd (hok.symm.trans ht) (by decide)⟩
  obtain ⟨hI₁, hres⟩ := acOnTick_left_value sp hn hDl hs.2.1 hta
  rcases hcase with ⟨hx0, hok⟩ | ⟨hx0, W₁, B₂, W₂, ok₁, hW₁, hpl, hcase⟩
  · -- The procedure of `ac_on_tick` rejects.
    refine ⟨fun _ => ?_, fun ht => absurd (hok.symm.trans ht) (by decide)⟩
    rcases hres with ⟨-, -, hge | ⟨hv, hno⟩⟩ | ⟨_, e, -, ⟨h1, -⟩ | ⟨h2, -⟩⟩
    · exact .inl hge
    · exact .inr (.inr ⟨hv, hπ, onTick_none hno⟩)
    · exact absurd (hx0.symm.trans h1) (by decide)
    · exact absurd (hx0.symm.trans h2) (by decide)
  obtain ⟨hs₁, -, -⟩ := hta.state hs hx0
  obtain ⟨hv, e, hex, hr⟩ : ∃ (hv : v.toNat < sp.n) (e : Option (AC.Vote sp.n)),
      acOnTickExecutable sp (absNodeValue sp.n B) ⟨v.toNat, hv⟩ (decide (pm ≠ 0#64)) τ.toNat
        σ.toNat = some (absNodeValue sp.n B₁, e) ∧
      ((x = 1#64 ∧ e = none) ∨ (x = 2#64 ∧ e = some ⟨⟨v.toNat, hv⟩, σ.toNat, y.toNat⟩)) := by
    rcases hres with ⟨h0, -⟩ | g
    · exact absurd h0 hx0
    · exact g
  -- The tick output with the vote of `ac_on_tick`.
  obtain ⟨x₁, he, hW₁l, hq₁, hc₁⟩ : ∃ x₁ : Option Nat,
      e = x₁.map (fun r => (⟨⟨v.toNat, hv⟩, σ.toNat, r⟩ : AC.Vote sp.n)) ∧ W₁.length = 1064 ∧
      (∀ j, 2 ≤ j → j < 133 → qwordAt W₁ j = 0#64) ∧
      (if qwordAt W₁ 0 = 0#64 then none else some (qwordAt W₁ 1).toNat) = x₁ := by
    rcases hW₁ with ⟨hx2, eW⟩ | ⟨hx2, eW⟩
    · rw [eW]
      rcases hr with ⟨-, he⟩ | ⟨h2, -⟩
      · exact ⟨none, he, hWl, fun j _ hj => hz j hj, ite_eq_left (hz 0 (by decide))⟩
      · exact absurd h2 hx2
    · rw [eW]
      have hl1 : (setQword W 0 1#64).length = 1064 :=
        (length_setQword _ (by rw [hWl]; decide)).trans hWl
      have q0 : qwordAt (setQword (setQword W 0 1#64) 1 y) 0 = 1#64 :=
        (qwordAt_setQword_ne _ (by rw [hl1]; decide) (by decide)).trans
          (qwordAt_setQword_self _ (by rw [hWl]; decide))
      rcases hr with ⟨h1, -⟩ | ⟨-, he⟩
      · exact absurd (hx2.symm.trans h1) (by decide)
      · refine ⟨some y.toNat, he, (length_setQword _ (by rw [hl1]; decide)).trans hl1,
          fun j g2 hj => ?_, ?_⟩
        · exact (qwordAt_setQword_ne _ (by rw [hl1]; decide) (by omega)).trans
            ((qwordAt_setQword_ne _ (by rw [hWl]; decide) (by omega)).trans (hz j hj))
        · rw [ite_eq_right (by rw [q0]; decide), qwordAt_setQword_self _ (by rw [hl1]; decide)]
  -- The proposal.
  have hP := tickProposal_value sp hn hDl hs₁ hv hπ hW₁l (hq₁ 2 (by decide) (by decide))
    (hq₁ 4 (by decide) (by decide)) hpl
  rcases hcase with ⟨hok₁, hok⟩ | ⟨hok₁, hul⟩
  · exact ⟨fun _ => .inr (.inr ⟨hv, hπ, onTick_none₂ hex (hP.1 hok₁)⟩),
      fun ht => absurd (hok.symm.trans ht) (by decide)⟩
  obtain ⟨hs₂, hW₂l, hq₂, x₂, b, hpv, hc₂, hc₃⟩ := hP.2 hok₁
  -- The FG update.
  have hU := tickUpdate_value sp hn hDl hs₂ hv hW₂l
    ((hq₂ 124 (.inr (by decide))).trans (hq₁ 124 (by decide) (by decide)))
    ((hq₂ 126 (.inr (by decide))).trans (hq₁ 126 (by decide) (by decide))) hul
  refine ⟨fun hf => .inr (.inr ⟨hv, hπ, onTick_none₃ hex hpv (hU.1 hf)⟩), fun ht => ?_⟩
  obtain ⟨hI', hW'l, hq₃, c, a, hfv, hc₄, hc₅⟩ := hU.2 ht
  refine ⟨hI', hv, hπ, x₁, x₂, b, c, a, ?_, ?_⟩
  · rw [he] at hex
    exact onTick_some hex hpv hfv
  · -- What the tick output stands for.
    have e1 : (if qwordAt W' 0 = 0#64 then none else some (qwordAt W' 1).toNat) = x₁ := by
      rw [hq₃ 0 (by decide), hq₃ 1 (by decide), hq₂ 0 (.inl (by decide)),
        hq₂ 1 (.inl (by decide))]
      exact hc₁
    have e2 : (if qwordAt W' 2 = 0#64 then none else some (qwordAt W' 3).toNat) = x₂ := by
      rw [hq₃ 2 (by decide), hq₃ 3 (by decide)]
      exact hc₂
    have eA : window W' 5 54 = window W₂ 5 54 :=
      window_of_qwords (by rw [hW'l]; decide) (length_window (by rw [hW₂l]; decide))
        fun j hj => (hq₃ (5 + j) (by omega)).trans (qwordAt_window hj).symm
    have eD : window W' 59 65 = window W₂ 59 65 :=
      window_of_qwords (by rw [hW'l]; decide) (length_window (by rw [hW₂l]; decide))
        fun j hj => (hq₃ (59 + j) (by omega)).trans (qwordAt_window hj).symm
    have e3 : (if qwordAt W' 4 = 0#64 then none else
        (absArg sp.n (window W' 5 54)).map fun a =>
          (a, absPayloadOutput sp.n (window W' 59 65))) = b := by
      rw [hq₃ 4 (by decide), eA, eD]
      exact hc₃
    exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 (Prod.ext hc₄ hc₅)))

/-- **What a call of the node handler of a tick leaves, read as `nodeOnTickExecutable`.** For a
concrete state `B` that satisfies the representation invariant and has a block with the root of `F`,
the concrete state `B'`, the tick output `W'` and the quadword `rax` that `nodeOnTick_exec` says the
procedure leaves (`NodeOnTickLeft`), for the time `τ`, the slot `σ`, the validator `v`, its vote
permission `pm`, the proposer `π` of the slot, the quadword `fd` that says whether the FG update is
due and the digest `dg`: `B'` satisfies the representation invariant, and either `rax` is 0, `B'` is
`B`, the tick output is wiped, and `v` or `π` is not below `n` or `nodeOnTickExecutable` rejects; or
`rax` is 1, the abstract value of `B'` is the one `nodeOnTickExecutable` returns, and what the tick
output stands for (`absTickOutput`) is the rest of what it returns: the heads of the votes it
emits, which are votes of `v` in the slot `σ`, the block it proposes with its AC payload, the root
of the block `ac_to_fg` returns, and the attestation it signs. -/
public theorem nodeOnTick_left_value (sp : AC.ACParams) (hn : sp.n ≤ validatorLimit) {Δ : Nat}
    (hDl : sp.Δ = (Δ : Int)) {B B' W' : List UInt8} {σ τ v π pm fd dg rax : BitVec 64}
    (hB : B.length = stateBytes) (hI : InvNode sp.n B)
    (hF : ∃ i, i < blockCount B ∧ blockRoot B i = rootF B)
    (h : NodeOnTickLeft sp Δ B B' W' σ τ v π pm fd dg rax) :
    InvNode sp.n B' ∧
    ((rax = 0#64 ∧ B' = B ∧ Wiped W' ∧
        (sp.n ≤ v.toNat ∨ sp.n ≤ π.toNat ∨
          ∃ (hv : v.toNat < sp.n) (hπ : π.toNat < sp.n),
            nodeOnTickExecutable sp (absNodeValue sp.n B) ⟨v.toNat, hv⟩ ⟨π.toNat, hπ⟩
              (decide (pm ≠ 0#64)) (decide (fd ≠ 0#64)) τ.toNat σ.toNat dg.toNat = none)) ∨
     (rax = 1#64 ∧
        ∃ (hv : v.toNat < sp.n) (hπ : π.toNat < sp.n) (x₁ x₂ : Option Nat)
          (b : Option (BlockArg sp.n × AC.Payload sp.n)) (c : Option Nat)
          (a : Option (FG.Att sp.n)),
          nodeOnTickExecutable sp (absNodeValue sp.n B) ⟨v.toNat, hv⟩ ⟨π.toNat, hπ⟩
              (decide (pm ≠ 0#64)) (decide (fd ≠ 0#64)) τ.toNat σ.toNat dg.toNat =
            some (absNodeValue sp.n B',
              (x₁.map fun r => (⟨⟨v.toNat, hv⟩, σ.toNat, r⟩ : AC.Vote sp.n)).toList ++
                (x₂.map fun r => (⟨⟨v.toNat, hv⟩, σ.toNat, r⟩ : AC.Vote sp.n)).toList,
              b, c, a) ∧
          absTickOutput sp.n W' = (x₁, x₂, b, c, a))) := by
  obtain ⟨W₀, B₉, W₉, ok, hw, hpath, hend⟩ := h
  obtain ⟨hrej, hacc⟩ := tickPath_value sp hn hDl ⟨hB, hI, hF⟩ hw hpath
  rcases hend with ⟨hok, hax, eB, hw'⟩ | ⟨hok, hax, eB, eW⟩
  · rw [eB]
    exact ⟨hI, .inl ⟨hax, rfl, hw', hrej hok⟩⟩
  · rw [eB, eW]
    obtain ⟨hI', hres⟩ := hacc hok
    exact ⟨hI', .inr ⟨hax, hres⟩⟩

end GoldilocksAsm
