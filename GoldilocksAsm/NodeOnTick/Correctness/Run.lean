module

public import GoldilocksAsm.NodeOnTick.Correctness.Symbolic
import Kraken.X64.Sep

/-! # The execution of the node handler of a tick, from its entry to the return

`nodeOnTick_exec` runs the instructions of the procedure of the node handler of a tick
(`nodeOnTickCode`, `NodeOnTick/Program.lean`) in kraken's x86-64 semantics (`step1`), from its entry
to the return address, in any program that has them, the six procedures they call and the
subroutines. It joins the parts of `NodeOnTick/Correctness/Symbolic.lean` in the order of the
program: the frame with the two copies, the proposer, the procedure of `ac_on_tick`, whether a
proposal is due, the procedures of `ac_proposal`, of the building of the block and of the node
handler of a block, the procedures of `ac_to_fg` and of the attestation duty of the FG, and the two
ways out.

Between the parts, the concrete state is read back: it satisfies the representation invariant and
has a block with the root of `F` (`TickState`), which the procedures ask for, and it differs from
the concrete state before the call only in what the two copies hold, so the way back gives that
concrete state (`tick_undo`). The heights of the record are those before the call until the
attestation duty runs.

What the call leaves is `NodeOnTickLeft`: the steps the call took (`TickPath`,
`TickProposalLeft`, `TickUpdateLeft`), each with what its procedure left. Nothing in this file
defines how an instruction executes. -/

public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks
open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

private instance : Std.Associative (sep (key := BitVec 64) (value := UInt8)) := ⟨sep_assoc⟩

private instance : Std.Commutative (sep (key := BitVec 64) (value := UInt8)) := ⟨sep_comm⟩

/-! ## The concrete state between the parts -/

/-- The concrete state `B'` differs from `B` only in quadwords a call of the AC can write. -/
@[expose] def AcOnly (B B' : List UInt8) : Prop :=
  ∀ x, ¬ AcWritten x → qwordAt B' x = qwordAt B x

/-- **What the procedures the call calls ask of a concrete state**: its length, the representation
invariant, and a block with the root of `F`. -/
@[expose] def TickState (n : Nat) (B : List UInt8) : Prop :=
  B.length = 6310912 ∧ InvNode n B ∧ ∃ i, i < blockCount B ∧ blockRoot B i = rootF B

section
variable {n : Nat} {B B' B₄ : List UInt8}

theorem AcOnly.trans {B'' : List UInt8} (h : AcOnly B B') (h' : AcOnly B' B'') : AcOnly B B'' :=
  fun x hx => (h' x hx).trans (h x hx)

/-- A call of the AC writes no quadword of the part of `Σ`. -/
private theorem sigma_of_acOnly (h : AcOnly B B') :
    ∀ j, j < sigmaQwords → qwordAt B' j = qwordAt B j := by
  intro j hj
  have hs : sigmaQwords = 786774 := rfl
  refine h j fun hw => ?_
  rcases hw with ⟨h1, -⟩ | ⟨i, -, h1 | h1⟩ <;> omega

/-- The number of blocks stays in a call of the AC. -/
theorem AcOnly.blockCount (h : AcOnly B B') : blockCount B' = blockCount B :=
  blockCount_of_sigma (sigma_of_acOnly h)

/-- A concrete state that satisfies the representation invariant and differs from one the
procedures can run on only in quadwords a call of the AC can write is one they can run on. -/
theorem TickState.acOnly (hs : TickState n B) (hl : B'.length = 6310912) (hI : InvNode n B')
    (h : AcOnly B B') : TickState n B' := by
  obtain ⟨-, hI₀, i, hi, hroot⟩ := hs
  have hσ := sigma_of_acOnly h
  refine ⟨hl, hI, i, by rw [blockCount_of_sigma hσ]; exact hi, ?_⟩
  rw [blockRoot_of_sigma hσ (Nat.lt_of_lt_of_le hi hI₀.sigma.blockCount_le), hroot]
  unfold rootF
  rw [hσ (attQwords + 1) (by decide)]

/-- The concrete state after the locks are stored, when the concrete state before differs from `B`
only in quadwords a call of the AC can write. -/
private theorem stored_state {K : List AC.Lock} (hs : TickState n B) (hI₄ : InvNode n B₄)
    (hB₄ : B₄.length = 6310912) (hW : AcOnly B B₄) (hfit : K.length ≤ 16)
    (hst : LocksStored B₄ B' K) : TickState n B' ∧ AcOnly B B' := by
  have hA : AcOnly B B' := fun z hz => by
    refine (hst.rest z ?_).trans (hW z hz)
    by_cases h1 : z < 788679
    · exact .inl (by omega)
    · exact .inr (by
        have h2 : ¬ z < 788864 := fun h2 => hz (.inl ⟨Nat.le_of_not_lt h1, h2⟩)
        omega)
  exact ⟨hs.acOnly (hst.length.trans hB₄) (InvNode_locksStored hI₄ hfit hst) hA, hA⟩

/-- The concrete state after the current slot moved. -/
private theorem moved_state {σ : BitVec 64} (hn : n ≤ validatorLimit) (hs : TickState n B)
    (hle : (qwordAt B 788679).toNat ≤ σ.toNat) (h : MovedTo B B' σ) :
    TickState n B' ∧ AcOnly B B' := by
  have hl : B'.length = 6310912 := by
    rcases h with ⟨-, rfl⟩ | ⟨-, h⟩
    · exact hs.1
    · exact h.length.trans hs.1
  have hA : AcOnly B B' :=
    unwritten_of_before (hl.trans hs.1.symm) hs.1 fun x hx _ => h.before x hx
  exact ⟨hs.acOnly hl (h.value hn hs.2.1 hle).2 hA, hA⟩

/-- The heights of the record read the same when the quadwords of the part of `Λ` are the same. -/
private theorem recordItems_of_record (hI : InvNode n B)
    (h : ∀ j, recordAt ≤ j → j < acAt → qwordAt B' j = qwordAt B j) :
    recordItems B' = recordItems B := by
  have h2 : recordAt = 788646 := rfl
  have h3 : acAt = 788679 := rfl
  have h4 : recordCapacity = 4 := rfl
  have h5 : timeoutCapacity = 2 := rfl
  have hc := hI.recordCount_le
  unfold recordItems
  rw [h recordAt (by omega) (by omega)]
  refine List.map_congr_left fun i hi => ?_
  have hi' := List.mem_range.1 hi
  have hat : recordItemAt i = 788647 + 8 * i := rfl
  have ht := hI.timeoutCount_le i hi'
  have q : ∀ k, k < 8 → qwordAt B' (recordItemAt i + k) = qwordAt B (recordItemAt i + k) :=
    fun k hk => h _ (by omega) (by omega)
  have q0 : qwordAt B' (recordItemAt i) = qwordAt B (recordItemAt i) := q 0 (by omega)
  have o1 : optionAt B' (recordItemAt i + 1) = optionAt B (recordItemAt i + 1) := by
    unfold optionAt
    rw [q 1 (by omega), show recordItemAt i + 1 + 1 = recordItemAt i + 2 from rfl,
      q 2 (by omega)]
  have o3 : optionAt B' (recordItemAt i + 3) = optionAt B (recordItemAt i + 3) := by
    unfold optionAt
    rw [q 3 (by omega), show recordItemAt i + 3 + 1 = recordItemAt i + 4 from rfl,
      q 4 (by omega)]
  have et : (List.range (qwordAt B (recordItemAt i + 5)).toNat).map
        (fun k => (qwordAt B' (recordItemAt i + 6 + k)).toNat) =
      (List.range (qwordAt B (recordItemAt i + 5)).toNat).map
        (fun k => (qwordAt B (recordItemAt i + 6 + k)).toNat) :=
    List.map_congr_left fun k hk => by
      have hk' := List.mem_range.1 hk
      rw [show recordItemAt i + 6 + k = recordItemAt i + (6 + k) from Nat.add_assoc ..,
        q (6 + k) (by omega)]
  unfold recordItem
  rw [q0, o1, o3, q 5 (by omega), et]

/-- The heights of the record are those before the call when the call wrote only what its two
copies hold. -/
theorem recordItems_of_tick {N : Nat} (hI : InvNode n B)
    (h : ∀ z, ¬ BlockWritten N z → ¬ AcWritten z → qwordAt B' z = qwordAt B z) :
    recordItems B' = recordItems B := by
  have h2 : recordAt = 788646 := rfl
  have h3 : acAt = 788679 := rfl
  refine recordItems_of_record hI fun j h1 h4 => h j (fun hw => ?_) fun hw => ?_
  · rcases hw with g | ⟨g1, g | g⟩ <;> omega
  · rcases hw with ⟨g, -⟩ | ⟨i, g1, g | g⟩ <;> omega

end

/-! ## What the procedures leave, on the concrete state -/

section
variable {sp : AC.ACParams} {Δ : Nat} {B B' : List UInt8} {σ τ v pm x y : BitVec 64}

/-- The procedure of `ac_on_tick` that returns 0 leaves the concrete state. -/
theorem TickAcLeft.zero (h : TickAcLeft sp Δ B B' σ τ v pm 0#64 y) : B' = B := by
  rcases h with ⟨-, -, e, -⟩ | ⟨-, -, B₄, L, x, hd, -, -, -, hend⟩
  · exact e
  · rcases hend with ⟨-, -, e, -⟩ | ⟨hx, -, -, hax, -⟩
    · exact e
    · exact absurd hax.symm hx

/-- **The concrete state after the procedure of `ac_on_tick`**, when it does not return 0: the
procedures can run on it, it differs from the one before only in quadwords a call of the AC can
write, and the time and the slot passed the checks. -/
theorem TickAcLeft.state (hs : TickState sp.n B) (hx : x ≠ 0#64)
    (h : TickAcLeft sp Δ B B' σ τ v pm x y) :
    TickState sp.n B' ∧ AcOnly B B' ∧
      SlotPasses Δ sp.k (qwordAt B acAt).toNat τ.toNat σ.toNat := by
  rcases h with ⟨h0, -⟩ | ⟨hp, -, B₄, L, x', hd, hI₄, ⟨hB₄, hW⟩, -, hend⟩
  · exact absurd h0 hx
  · rcases hend with ⟨h0, -⟩ | ⟨-, hfit, hst, -, -⟩
    · exact absurd h0 hx
    · obtain ⟨h1, h2⟩ := stored_state hs hI₄ hB₄ hW hfit hst
      exact ⟨h1, h2, hp⟩

/-- The concrete state after the procedure of `ac_proposal`, when it does not return 0. -/
theorem ProposalOutcome.state {κ n committee : Nat} {W W' : List UInt8}
    (hn : n ≤ validatorLimit) (hs : TickState n B) (hx : x ≠ 0#64)
    (h : ProposalOutcome Δ κ n committee B B' W W' τ σ x y) : TickState n B' ∧ AcOnly B B' := by
  rcases h with ⟨h0, -⟩ | ⟨hp, hmv, -⟩
  · exact absurd h0 hx
  · exact moved_state hn hs hp.2.2.1 hmv

/-- The concrete state after the procedure that builds the block, when it does not return 0. -/
theorem MkBlockOutcome.state {κ n : Nat} {W W' : List UInt8} {h d : BitVec 64}
    (hn : n ≤ validatorLimit) (hs : TickState n B) (hx : x ≠ 0#64)
    (ho : MkBlockOutcome Δ κ n B B' W W' τ σ v h d x) : TickState n B' ∧ AcOnly B B' := by
  rcases ho with ⟨h0, -⟩ | ⟨-, hp, -, -, hmv, -⟩
  · exact absurd h0 hx
  · exact moved_state hn hs hp.2.2.1 hmv

/-- The procedure of `ac_to_fg` that returns 0 leaves the concrete state. -/
theorem TickFgLeft.zero (h : TickFgLeft sp Δ B B' σ τ 0#64 y) : B' = B := by
  rcases h with ⟨-, e, -⟩ | ⟨-, -, ⟨h1, -⟩ | ⟨h2, -⟩⟩
  · exact e
  · exact absurd h1 (by decide)
  · exact absurd h2 (by decide)

/-- The concrete state after the procedure of `ac_to_fg`, when it does not return 0. -/
theorem TickFgLeft.state (hn : sp.n ≤ validatorLimit) (hs : TickState sp.n B) (hx : x ≠ 0#64)
    (h : TickFgLeft sp Δ B B' σ τ x y) : TickState sp.n B' ∧ AcOnly B B' := by
  rcases h with ⟨h0, -⟩ | ⟨hp, hmv, -⟩
  · exact absurd h0 hx
  · exact moved_state hn hs hp.2.2.1 hmv

/-- The procedure of the node handler of a block that returns 0 leaves the concrete state. -/
theorem NodeOnBlockLeft.zero {A D : List UInt8}
    (h : NodeOnBlockLeft sp Δ B A D B' σ τ v pm 0#64 y) : B' = B := by
  rcases h with ⟨-, -, e, -⟩ | ⟨-, i, B₂, -, -, hac⟩
  · exact e
  · rcases hac with ⟨-, -, e, -⟩ | ⟨-, -, B₃, x', y', -, hfin⟩
    · exact e
    · rcases hfin with ⟨-, -, -, e⟩ | ⟨hx', hax, -, -⟩
      · exact e
      · exact absurd hax.symm hx'

/-- **The concrete state after the procedure of the node handler of a block**, when it does not
return 0: the procedures can run on it, and it differs from the one before only in quadwords that
adding a block or a call of the AC can write. -/
theorem NodeOnBlockLeft.state {A D : List UInt8} (hn : sp.n ≤ validatorLimit)
    (hs : TickState sp.n B) (hx : x ≠ 0#64)
    (h : NodeOnBlockLeft sp Δ B A D B' σ τ v pm x y) :
    TickState sp.n B' ∧
      ∀ z, ¬ BlockWritten (blockCount B) z → ¬ AcWritten z → qwordAt B' z = qwordAt B z := by
  obtain ⟨hB, hI, hF⟩ := hs
  rcases h with ⟨h0, -⟩ | ⟨hck, i, B₂, hacc, hw, hac⟩
  · exact absurd h0 hx
  have hI₂ : InvNode sp.n B₂ := InvNode_blockAdded (P := sp.toParams) hn hB hI hacc hck hw
  have hF₂ : ∃ k, k < blockCount B₂ ∧ blockRoot B₂ k = rootF B₂ :=
    rootF_blockAdded (P := sp.toParams) hn hB hI.sigma hacc hw hF
  obtain ⟨hl₂, hun₂⟩ := unwritten_blockAdded (P := sp.toParams) hn hB hI.sigma hacc hw
  have hs₂ : TickState sp.n B₂ := ⟨hl₂.trans hB, hI₂, hF₂⟩
  rcases hac with ⟨h0, -⟩ | ⟨-, hv, B₃, x', y', hleft, hfin⟩
  · exact absurd h0 hx
  rcases hfin with ⟨-, h0, -⟩ | ⟨hx', -, -, e⟩
  · exact absurd h0 hx
  obtain ⟨B₄, L, x'', hd, hI₄, ⟨hB₄, hW⟩, -, hend⟩ := hleft
  rcases hend with ⟨h0, -⟩ | ⟨-, hfit, hst, -, -⟩
  · exact absurd h0 hx'
  obtain ⟨h1, h2⟩ := stored_state hs₂ hI₄ hB₄ hW hfit hst
  rw [e]
  exact ⟨h1, fun z hz hz' => (h2 z hz').trans (hun₂ z hz)⟩

end

/-! ## What the call leaves -/

/-- **What the proposal of a tick leaves**, from the concrete state `B` and the tick output `W`
after the procedure of `ac_on_tick`: the concrete state `B'` and the tick output `W'`, when `ok` is
true, and a rejected call when it is false.

No proposal is due (`ProposalDue`), and nothing changes. Or one is, and the procedure of
`ac_proposal` runs with the quadwords of the payload in `W` (`ProposalOutcome`): the call is
rejected when it returns 0; nothing more happens when it returns no parent; and when it returns the
root `y` of a parent, the procedure that builds the block runs with the 432 bytes of the block
(`MkBlockOutcome`), the call is rejected when it returns 0, and else the procedure of the node
handler of a block runs for the block and the payload the tick output holds (`NodeOnBlockLeft`).
The call is rejected when it returns 0; else the tick output says that a block is proposed, and
holds the vote when the procedure returned one. -/
@[expose] def TickProposalLeft (sp : AC.ACParams) (Δ : Nat) (B W B' W' : List UInt8)
    (σ τ v π pm dg : BitVec 64) (ok : Bool) : Prop :=
  (¬ ProposalDue Δ σ τ v π ∧ ok = true ∧ B' = B ∧ W' = W) ∨
  (ProposalDue Δ σ τ v π ∧ ∃ (B₂ V : List UInt8) (x y : BitVec 64),
    ProposalOutcome Δ sp.k sp.n sp.committeeSize B B₂ (window W 59 65) V τ σ x y ∧
    ((x = 0#64 ∧ ok = false) ∨
     (x ≠ 0#64 ∧ x ≠ 2#64 ∧ ok = true ∧ B' = B₂ ∧ W' = setWindow W 59 V) ∨
     (x = 2#64 ∧ ∃ (B₃ V₂ : List UInt8) (z : BitVec 64), V₂.length = 432 ∧
        MkBlockOutcome Δ sp.k sp.n B₂ B₃ (window (setWindow W 59 V) 5 54) V₂ τ σ v y dg z ∧
        ((z = 0#64 ∧ ok = false) ∨
         (z ≠ 0#64 ∧ ∃ (B₄ : List UInt8) (a c : BitVec 64),
            NodeOnBlockLeft sp Δ B₃ (window (setWindow (setWindow W 59 V) 5 V₂) 5 54)
              (window (setWindow (setWindow W 59 V) 5 V₂) 59 65) B₄ σ τ v pm a c ∧
            ((a = 0#64 ∧ ok = false) ∨
             (a ≠ 0#64 ∧ ok = true ∧ B' = B₄ ∧
               ((a ≠ 2#64 ∧ W' = setQword (setWindow (setWindow W 59 V) 5 V₂) 4 1#64) ∨
                (a = 2#64 ∧ W' = setQword (setQword
                  (setQword (setWindow (setWindow W 59 V) 5 V₂) 4 1#64) 2 1#64) 3 c)))))))))

/-- **What the FG update of a tick leaves**, from the concrete state `B` and the tick output `W`
after the proposal: the concrete state `B'` and the tick output `W'`, when `ok` is true, and a
rejected call when it is false.

The quadword `fd` is 0, no FG update is due, and nothing changes. Or the procedure of `ac_to_fg`
runs (`TickFgLeft`): the call is rejected when it returns 0; nothing more happens when it returns
no block; and when it returns the root `y` of a block, the tick output gets that source, and the
procedure of the attestation duty of the FG runs for it with the quadwords of the attestation
(`AttestOutcome`). The call is rejected when it returns 0; else the tick output holds what the
procedure wrote, and says that an attestation is signed when it returned 2. -/
@[expose] def TickUpdateLeft (sp : AC.ACParams) (Δ : Nat) (B W B' W' : List UInt8)
    (σ τ v fd : BitVec 64) (ok : Bool) : Prop :=
  (fd = 0#64 ∧ ok = true ∧ B' = B ∧ W' = W) ∨
  (fd ≠ 0#64 ∧ ∃ (B₂ : List UInt8) (x y : BitVec 64), TickFgLeft sp Δ B B₂ σ τ x y ∧
    ((x = 0#64 ∧ ok = false) ∨
     (x ≠ 0#64 ∧ x ≠ 2#64 ∧ ok = true ∧ B' = B₂ ∧ W' = W) ∨
     (x = 2#64 ∧ ∃ (B₃ V : List UInt8) (c : BitVec 64),
        AttestOutcome sp.n B₂ v y c B₃ V ∧
        ((c = 0#64 ∧ ok = false) ∨
         (c ≠ 0#64 ∧ ok = true ∧ B' = B₃ ∧
           ((c ≠ 2#64 ∧ W' = setWindow (setQword (setQword W 124 1#64) 125 y) 127 V) ∨
            (c = 2#64 ∧ W' = setQword
              (setWindow (setQword (setQword W 124 1#64) 125 y) 127 V) 126 1#64)))))))

/-- **The steps of a tick**, from the concrete state `B` and the wiped tick output `W`: the
concrete state `B'` and the tick output `W'`, when `ok` is true, and a rejected call when it is
false.

The call is rejected when the proposer `π` is not below `n`. Else the procedure of `ac_on_tick`
runs (`TickAcLeft`); the call is rejected when it returns 0, and else the tick output gets the vote
when the procedure returned one. Then the proposal runs (`TickProposalLeft`), and, when it does not
reject the call, the FG update (`TickUpdateLeft`). -/
@[expose] def TickPath (sp : AC.ACParams) (Δ : Nat) (B W B' W' : List UInt8)
    (σ τ v π pm fd dg : BitVec 64) (ok : Bool) : Prop :=
  (¬ π.toNat < sp.n ∧ ok = false) ∨
  (π.toNat < sp.n ∧ ∃ (B₁ : List UInt8) (x y : BitVec 64), TickAcLeft sp Δ B B₁ σ τ v pm x y ∧
    ((x = 0#64 ∧ ok = false) ∨
     (x ≠ 0#64 ∧ ∃ (W₁ B₂ W₂ : List UInt8) (ok₁ : Bool),
        ((x ≠ 2#64 ∧ W₁ = W) ∨ (x = 2#64 ∧ W₁ = setQword (setQword W 0 1#64) 1 y)) ∧
        TickProposalLeft sp Δ B₁ W₁ B₂ W₂ σ τ v π pm dg ok₁ ∧
        ((ok₁ = false ∧ ok = false) ∨
          (ok₁ = true ∧ TickUpdateLeft sp Δ B₂ W₂ B' W' σ τ v fd ok)))))

/-- **What a call of the node handler of a tick leaves**, for the parameters `sp` of the abstract
specification and the quadword `Δ` of its `Δ`, from the concrete state `B`, at the time `τ` of the
slot `σ`, for the validator `v` with the vote permission `pm`, the proposer `π` of the slot, the
quadword `fd` that says whether the FG update is due and the digest `dg`: the concrete state `B'`,
the tick output `W'` and `rax`.

The steps of the tick run from a wiped tick output (`TickPath`). When they reject the call, it
returns 0 and leaves `B` and a wiped tick output; else it returns 1 and leaves the concrete state
and the tick output of the steps. -/
@[expose] def NodeOnTickLeft (sp : AC.ACParams) (Δ : Nat) (B B' W' : List UInt8)
    (σ τ v π pm fd dg rax : BitVec 64) : Prop :=
  ∃ (W₀ B₉ W₉ : List UInt8) (ok : Bool), Wiped W₀ ∧
    TickPath sp Δ B W₀ B₉ W₉ σ τ v π pm fd dg ok ∧
    ((ok = false ∧ rax = 0#64 ∧ B' = B ∧ Wiped W') ∨
      (ok = true ∧ rax = 1#64 ∧ B' = B₉ ∧ W' = W₉))

/-! ## The memory of the call

The memory of the call is the stack `S` of what the call calls, the concrete state `B`, the tick
output `W`, the frame `T`, the callee-saved registers with the return address `U`, and the three
stack slots of the arguments: `F` of whether the FG update is due, `D` of the digest and `O` of the
pointer to `W`. Each part of the procedure takes them in its own order. -/

/-- The parts of the stack, from the order in which `cut_stack` gives them. -/
private theorem order_cut (S T U X : Mem 64 → Prop) :
    (S ⋆ (T ⋆ (U ⋆ X))) = U ⋆ (S ⋆ (T ⋆ X)) := by ac_rfl

/-- The memory of the frame, from the order of the entry. -/
private theorem order_frame (S B W T U F D O R : Mem 64 → Prop) :
    (U ⋆ (S ⋆ (T ⋆ (B ⋆ (W ⋆ (F ⋆ (D ⋆ (O ⋆ R)))))))) =
      U ⋆ (T ⋆ (S ⋆ (B ⋆ (W ⋆ (O ⋆ (F ⋆ (D ⋆ R))))))) := by ac_rfl

/-- The memory of the calls, from that of the frame. -/
private theorem order_calls (S B W T U F D O R : Mem 64 → Prop) :
    (U ⋆ (T ⋆ (S ⋆ (B ⋆ (W ⋆ (O ⋆ (F ⋆ (D ⋆ R)))))))) =
      S ⋆ (B ⋆ (W ⋆ (T ⋆ (U ⋆ (F ⋆ (D ⋆ (O ⋆ R))))))) := by ac_rfl

/-- The frame first, from the memory of the calls. -/
private theorem order_table (S B W T U F D O R : Mem 64 → Prop) :
    (S ⋆ (B ⋆ (W ⋆ (T ⋆ (U ⋆ (F ⋆ (D ⋆ (O ⋆ R)))))))) =
      T ⋆ (S ⋆ (B ⋆ (W ⋆ (U ⋆ (F ⋆ (D ⋆ (O ⋆ R))))))) := by ac_rfl

/-- The stack slot of the digest after the tick output, from the memory of the calls. -/
private theorem order_digest (S B W T U F D O R : Mem 64 → Prop) :
    (S ⋆ (B ⋆ (W ⋆ (T ⋆ (U ⋆ (F ⋆ (D ⋆ (O ⋆ R)))))))) =
      S ⋆ (B ⋆ (W ⋆ (D ⋆ (T ⋆ (U ⋆ (F ⋆ (O ⋆ R))))))) := by ac_rfl

/-- The stack slot of whether the FG update is due after the tick output, from the memory of the
calls. -/
private theorem order_due (S B W T U F D O R : Mem 64 → Prop) :
    (S ⋆ (B ⋆ (W ⋆ (T ⋆ (U ⋆ (F ⋆ (D ⋆ (O ⋆ R)))))))) =
      S ⋆ (B ⋆ (W ⋆ (F ⋆ (T ⋆ (U ⋆ (D ⋆ (O ⋆ R))))))) := by ac_rfl

/-- The memory of the way back, from that of the calls. -/
private theorem order_reject (S B W T U F D O R : Mem 64 → Prop) :
    (S ⋆ (B ⋆ (W ⋆ (T ⋆ (U ⋆ (F ⋆ (D ⋆ (O ⋆ R)))))))) =
      B ⋆ (T ⋆ (S ⋆ (W ⋆ (U ⋆ (F ⋆ (D ⋆ (O ⋆ R))))))) := by ac_rfl

/-- The memory of the end of the call, from that of the calls. -/
private theorem order_out (S B W T U F D O R : Mem 64 → Prop) :
    (S ⋆ (B ⋆ (W ⋆ (T ⋆ (U ⋆ (F ⋆ (D ⋆ (O ⋆ R)))))))) =
      U ⋆ (S ⋆ (T ⋆ (B ⋆ (W ⋆ (F ⋆ (D ⋆ (O ⋆ R))))))) := by ac_rfl

/-- **The stack of the node handler of a tick**, cut into its parts: the reserved stack and the
return address are the stack of what the call calls (`S`, of 50914 quadwords, at `w`), the frame of
the call (`T`, at `q`), and the callee-saved registers with the return address after them (`U`, at
`u`). The parts, whatever they hold by then, are the reserved stack again. -/
private theorem cut_tick {m : Mem 64} {ra : Int64} {r : BitVec 64} {X : Mem 64 → Prop}
    (h : m =⋆ RetCell ra r ⋆ (Reserve (8 * 50914 + (396840 + 8 * 6)) r ⋆ X)) :
    ∃ (S T U : List UInt8) (w q u : BitVec 64), S.length = 8 * 50914 ∧ T.length = 396840 ∧
      U.length = 56 ∧ qwordAt U 6 = ra.toBitVec ∧ q = w + BitVec.ofNat 64 (8 * 50914) ∧
      u = q + BitVec.ofNat 64 396840 ∧ r = u + BitVec.ofNat 64 (8 * 6) ∧
      (m =⋆ Eq (U.At u) ⋆ (Eq (S.At w) ⋆ (Eq (T.At q) ⋆ X))) ∧
      ∀ (m' : Mem 64) (X' : Mem 64 → Prop) (S' T' U' : List UInt8), S'.length = 8 * 50914 →
        T'.length = 396840 → U'.length = 56 →
        (m' =⋆ Eq (U'.At u) ⋆ (Eq (S'.At w) ⋆ (Eq (T'.At q) ⋆ X'))) →
        m' =⋆ Owned 8 r ⋆ (Reserve (8 * 50914 + (396840 + 8 * 6)) r ⋆ X') := by
  have hK : 8 * 50914 + (396840 + (8 * 6 + 8)) ≤ 2 ^ 64 := by decide
  obtain ⟨S, T, U, hS, hT, hU, hUra, hm⟩ := cut_stack (8 * 50914) 396840 6 hK h
  have hjoin := fun (m' : Mem 64) (X' : Mem 64 → Prop) (S' T' U' : List UInt8) =>
    join_stack (m := m') (r := r) (X := X') (lo := 8 * 50914) (t := 396840) (j := 6) (S := S')
      (T := T') (U := U') hK
  generalize hw : r - BitVec.ofNat 64 (8 * 50914 + (396840 + 8 * 6)) = w at hm hjoin
  generalize hu : r - BitVec.ofNat 64 (8 * 6) = u at hm hjoin
  have hr : r = w + BitVec.ofNat 64 (8 * 50914 + (396840 + 8 * 6)) := by
    rw [← hw]; exact (BitVec.sub_add_cancel _ _).symm
  have hru : r = u + BitVec.ofNat 64 (8 * 6) := by
    rw [← hu]; exact (BitVec.sub_add_cancel _ _).symm
  have huq : u = w + BitVec.ofNat 64 (8 * 50914) + BitVec.ofNat 64 396840 := by
    rw [← hu, hr, ← Nat.add_assoc, BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc,
      ← BitVec.add_assoc]
    exact BitVec.add_sub_cancel _ _
  generalize hq : w + BitVec.ofNat 64 (8 * 50914) = q at hm hjoin huq
  rw [order_cut] at hm
  refine ⟨S, T, U, w, q, u, hS, hT, hU, hUra, hq.symm, huq, hru, hm,
    fun m' X' S' T' U' hS' hT' hU' hm' => hjoin m' X' S' T' U' hS' hT' hU' ?_⟩
  rw [order_cut]
  exact hm'

/-! ## The registers -/

/-- The registers that keep the arguments of the call, and the stack pointer at the frame. -/
private def TickRegs (g : Reg64s) (q p τ σ v pm o : BitVec 64) : Prop :=
  g.get64 .rsp = q ∧ g.get64 .rbx = p ∧ g.get64 .rbp = τ ∧ g.get64 .r12 = σ ∧
    g.get64 .r13 = v ∧ g.get64 .r14 = pm ∧ g.get64 .r15 = o

/-- The calls of the procedures keep them. -/
private theorem TickRegs.keeps {g g' : Reg64s} {q p τ σ v pm o : BitVec 64}
    (h : TickRegs g q p τ σ v pm o) (hk : Keeps tickCallRegs g g') :
    TickRegs g' q p τ σ v pm o :=
  ⟨(hk .rsp (by decide)).trans h.1, (hk .rbx (by decide)).trans h.2.1,
    (hk .rbp (by decide)).trans h.2.2.1, (hk .r12 (by decide)).trans h.2.2.2.1,
    (hk .r13 (by decide)).trans h.2.2.2.2.1, (hk .r14 (by decide)).trans h.2.2.2.2.2.1,
    (hk .r15 (by decide)).trans h.2.2.2.2.2.2⟩

/-- Every register is a callee-saved one, the stack pointer, or one a procedure may write. -/
private theorem keeps_all (g g' : Reg64s) : Keeps (savedRegs ++ .rsp :: nodeBlockRegs) g g' :=
  fun a ha => absurd (show a ∈ savedRegs ++ .rsp :: nodeBlockRegs by cases a <;> decide) ha

/-! ## The execution -/

section
variable {P : Program} [layout : WellFormedLayout P] {post : MachineState → Prop} {b : Nat}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- **The execution of the node handler of a tick**: entered with the pointer to the concrete state
`B` in `rdi`, the time `τ` in `rsi`, the slot `σ` in `rdx`, the validator `v` in `rcx`, the proposer
`π` in `r8`, the vote permission `pm` in `r9` and, on the stack above the return address, the
quadword `fd` that says whether the FG update is due, the digest `dg` and the pointer to the tick
output `W`, on a concrete state that satisfies the representation invariant, has a block with the
root of `F`, and has one target for the heights of its record that are equal, it returns. The stack
pointer is past the return address, the registers the calling convention does not let a procedure
write are as they were, the memory outside the concrete state, the tick output and the stack of the
call is as it was, and the concrete state, the tick output and `rax` are what `NodeOnTickLeft`
says. -/
theorem nodeOnTick_exec (sp : AC.ACParams) {Δ bt bp bm bn ba bf bs br bc bas bar bcf : Nat}
    (hD : sp.Δ = (Δ : Int)) (hΔl : Δ < 2 ^ 64) (hn : sp.n ≤ validatorLimit)
    (hk : sp.k ≤ lockWindowLimit) (hcm : sp.committeeSize < 2 ^ 64) (hcc : sp.c < 2 ^ 64)
    (hgr : sp.genesisRoot < 2 ^ 64) (hδ : sp.toParams.δt < 2 ^ 64)
    (hDd : ∀ D, sp.deepDepth = some D → D < 2 ^ 64)
    (hQ : HasAt P (nodeOnTickCode Δ sp.n) b)
    (hAS : HasAt P acSave bas) (hAR : HasAt P acRestore bar) (hBS : HasAt P blockSave bs)
    (hBR : HasAt P blockRestore br) (hCP : HasAt P quadwordCopy bc)
    (vp : VoteParts P Δ sp.k sp.c sp.n sp.committeeSize sp.optimistic)
    -- The procedure of `ac_on_tick`.
    (hAT : HasAt P (acOnTickCode Δ sp.k sp.n) bt)
    (hCf : HasAt P (confirmation Δ sp.k sp.genesisRoot sp.committeeSize) bcf)
    {pre₁ rest₁ : Program} (hpre₁ : pre₁.length = bt + 1 + 9)
    (hP₁ : P = pre₁ ++ (slotCheck Δ sp.k (".LacOnTick" ++ "Refuse") ++ rest₁))
    (hrej₁ : (".LacOnTick" ++ "Refuse") ∈
      Kraken.Program.labels (slotCheck Δ sp.k (".LacOnTick" ++ "Refuse") ++ rest₁ : Program))
    (hbound₁ : (slotCheck Δ sp.k (".LacOnTick" ++ "Refuse") ++ rest₁ : Program).usedLabels ⊆
      Kraken.Program.labels (slotCheck Δ sp.k (".LacOnTick" ++ "Refuse") ++ rest₁ : Program))
    -- The procedure of `ac_proposal`.
    (hAP : HasAt P (acProposalCode Δ sp.k sp.n) bp)
    {pre₂ rest₂ : Program} (hpre₂ : pre₂.length = bp + 5)
    (hP₂ : P = pre₂ ++ (slotCheck Δ sp.k ".LacProposalRefuse" ++ rest₂))
    (hrej₂ : ".LacProposalRefuse" ∈
      Kraken.Program.labels (slotCheck Δ sp.k ".LacProposalRefuse" ++ rest₂ : Program))
    (hbound₂ : (slotCheck Δ sp.k ".LacProposalRefuse" ++ rest₂ : Program).usedLabels ⊆
      Kraken.Program.labels (slotCheck Δ sp.k ".LacProposalRefuse" ++ rest₂ : Program))
    -- The procedure that builds the block.
    (hMB : HasAt P (mkBlockCode Δ sp.k sp.n) bm) (hC : ∃ b, HasAt P attCarried b)
    {pre₃ rest₃ : Program} (hpre₃ : pre₃.length = bm + 10)
    (hP₃ : P = pre₃ ++ (slotCheck Δ sp.k ".LmkBlockRefuse" ++ rest₃))
    (hrej₃ : ".LmkBlockRefuse" ∈
      Kraken.Program.labels (slotCheck Δ sp.k ".LmkBlockRefuse" ++ rest₃ : Program))
    (hbound₃ : (slotCheck Δ sp.k ".LmkBlockRefuse" ++ rest₃ : Program).usedLabels ⊆
      Kraken.Program.labels (slotCheck Δ sp.k ".LmkBlockRefuse" ++ rest₃ : Program))
    -- The procedure of the node handler of a block.
    (hNB : HasAt P (nodeOnBlockCode sp.n) bn) (hAC : HasAt P (acOnBlockCode Δ sp.k sp.n) ba)
    {pre₄ rest₄ : Program} (hP₄ : P = pre₄ ++ (onBlockProg sp.n sp.toParams.δt ++ rest₄))
    (hown₄ : (onBlockProg sp.n sp.toParams.δt).usedLabels ⊆
      Kraken.Program.labels (onBlockProg sp.n sp.toParams.δt))
    (hbound₄ : (onBlockProg sp.n sp.toParams.δt ++ rest₄ : Program).usedLabels ⊆
      Kraken.Program.labels (onBlockProg sp.n sp.toParams.δt ++ rest₄ : Program))
    (hl₄ : P.findIdx? (·.isLabel "onBlock") = some pre₄.length)
    {pre₅ rest₅ : Program} (hpre₅ : pre₅.length = ba + 1 + 9)
    (hP₅ : P = pre₅ ++ (slotCheck Δ sp.k (".LacOnBlock" ++ "Refuse") ++ rest₅))
    (hrej₅ : (".LacOnBlock" ++ "Refuse") ∈
      Kraken.Program.labels (slotCheck Δ sp.k (".LacOnBlock" ++ "Refuse") ++ rest₅ : Program))
    (hbound₅ : (slotCheck Δ sp.k (".LacOnBlock" ++ "Refuse") ++ rest₅ : Program).usedLabels ⊆
      Kraken.Program.labels (slotCheck Δ sp.k (".LacOnBlock" ++ "Refuse") ++ rest₅ : Program))
    -- The procedure of `ac_to_fg`.
    (hTF : HasAt P (acToFGCode Δ sp.k) bf)
    (hFS : ∃ b, HasAt P (fgSource Δ sp.genesisRoot sp.deepDepth) b)
    {pre₆ rest₆ : Program} (hpre₆ : pre₆.length = bf + 2)
    (hP₆ : P = pre₆ ++ (slotCheck Δ sp.k ".LacToFGRefuse" ++ rest₆))
    (hrej₆ : ".LacToFGRefuse" ∈
      Kraken.Program.labels (slotCheck Δ sp.k ".LacToFGRefuse" ++ rest₆ : Program))
    (hbound₆ : (slotCheck Δ sp.k ".LacToFGRefuse" ++ rest₆ : Program).usedLabels ⊆
      Kraken.Program.labels (slotCheck Δ sp.k ".LacToFGRefuse" ++ rest₆ : Program))
    -- The procedure of the attestation duty of the FG.
    {pre₇ rest₇ : Program} (hP₇ : P = pre₇ ++ (attestProg sp.n ++ rest₇))
    (hown₇ : (attestProg sp.n).usedLabels ⊆ Kraken.Program.labels (attestProg sp.n))
    (hbound₇ : (attestProg sp.n ++ rest₇ : Program).usedLabels ⊆
      Kraken.Program.labels (attestProg sp.n ++ rest₇ : Program))
    (hl₇ : P.findIdx? (·.isLabel "attest") = some pre₇.length)
    (s : MachineData) (ra : Int64) (B W : List UInt8) (p o σ τ v π pm fd dg : BitVec 64)
    (R : Mem 64 → Prop) (hB : B.length = 6310912) (hW : W.length = 1064)
    (hI : InvNode sp.n B) (hF : ∃ i, i < blockCount B ∧ blockRoot B i = rootF B)
    (hsame : ∀ it ∈ recordItems B, ∀ it' ∈ recordItems B, it.height = it'.height →
      it.target = it'.target)
    (hdi : s.regs.get64 .rdi = p) (hsi : s.regs.get64 .rsi = τ) (hdx : s.regs.get64 .rdx = σ)
    (hcx : s.regs.get64 .rcx = v) (h8 : s.regs.get64 .r8 = π) (h9 : s.regs.get64 .r9 = pm)
    (hmem : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆
      (Reserve 804200 s.regs.rsp.toBitVec ⋆ (Eq (B.At p) ⋆ (Eq (W.At o) ⋆
        (StackArg fd s.regs.rsp.toBitVec ⋆ (StackArg dg (s.regs.rsp.toBitVec + 8#64) ⋆
          (StackArg o (s.regs.rsp.toBitVec + 16#64) ⋆ R)))))))
    (done : ∀ (st : MachineData) (B' W' : List UInt8), st.df = s.df →
      Keeps (.rsp :: nodeBlockRegs) s.regs st.regs →
      st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8 → B'.length = 6310912 →
      W'.length = 1064 →
      (st.dmem =⋆ Owned 8 s.regs.rsp.toBitVec ⋆
        (Reserve 804200 s.regs.rsp.toBitVec ⋆ (Eq (B'.At p) ⋆ (Eq (W'.At o) ⋆
          (StackArg fd s.regs.rsp.toBitVec ⋆ (StackArg dg (s.regs.rsp.toBitVec + 8#64) ⋆
            (StackArg o (s.regs.rsp.toBitVec + 16#64) ⋆ R))))))) →
      NodeOnTickLeft sp Δ B B' W' σ τ v π pm fd dg st.regs.rax.toBitVec →
      post ⟨st, ra⟩) :
    Runs ⟨s, (exe).addrOf b⟩ := by
  have hn64 : sp.n < 2 ^ 64 := Nat.lt_of_le_of_lt hn (by decide)
  have parts := vp.shared
  have hmem' : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆
      (Reserve (8 * 50914 + (396840 + 8 * 6)) s.regs.rsp.toBitVec ⋆ (Eq (B.At p) ⋆
        (Eq (W.At o) ⋆ (StackArg fd s.regs.rsp.toBitVec ⋆
          (StackArg dg (s.regs.rsp.toBitVec + 8#64) ⋆
            (StackArg o (s.regs.rsp.toBitVec + 16#64) ⋆ R)))))) := hmem
  obtain ⟨S, T, U, w, q, u, hS, hT, hU, hUra, hq, hu, hr, hm, join⟩ := cut_tick hmem'
  have hrq : s.regs.rsp.toBitVec = q + BitVec.ofNat 64 396840 + BitVec.ofNat 64 (8 * 6) := by
    rw [hr, hu]
  generalize hFd : StackArg fd s.regs.rsp.toBitVec = Fd at hm
  generalize hDg : StackArg dg (s.regs.rsp.toBitVec + 8#64) = Dg at hm
  generalize hOo : StackArg o (s.regs.rsp.toBitVec + 16#64) = Oo at hm
  -- The return, from the memory of the call.
  have fin_ : ∀ (s1 : MachineData) (g' : Reg64s) (f' : StatusFlags) (m' : Mem 64)
      (B' W' S' T' U' : List UInt8), s1.df = s.df → Keeps (.rsp :: nodeBlockRegs) s.regs g' →
      g'.get64 .rsp = u + BitVec.ofNat 64 (8 * 7) → B'.length = 6310912 → W'.length = 1064 →
      S'.length = 8 * 50914 → T'.length = 396840 → U'.length = 56 →
      (m' =⋆ Eq (U'.At u) ⋆ (Eq (S'.At w) ⋆ (Eq (T'.At q) ⋆ (Eq (B'.At p) ⋆ (Eq (W'.At o) ⋆
        (Fd ⋆ (Dg ⋆ (Oo ⋆ R)))))))) →
      NodeOnTickLeft sp Δ B B' W' σ τ v π pm fd dg (g'.get64 .rax) →
      post ⟨stateOf s1 g' f' m', ra⟩ := by
    intro s1 g' f' m' B' W' S' T' U' hdf hg' hsp' hB' hW' hS' hT' hU' hm' hcase
    refine done _ B' W' hdf hg' ?_ hB' hW' ?_ hcase
    · show g'.get64 .rsp = _
      rw [hsp', hr]
      exact (add_qwords u 6 1).symm
    · rw [hFd, hDg, hOo]
      exact join m' _ S' T' U' hS' hT' hU' hm'
  -- The frame of the call, with the two copies.
  have hmF := hm
  rw [order_frame, ← hOo] at hmF
  refine nodeOnTick_frame (s := s) (g := s.regs) (f := s.status) (m := s.dmem) hQ hAS hBS hCP hmF
    hU hT hS hB hW hq hu hr rfl hdi h8 ?_
  intro g1 f1 m1 U1 T1 S1 W0 hk1 hsp1 hU1 hra1 hm1 hbx1 hbp1 h121 h131 h141 h151 hT1 hS1 hπ hAc
    hBl hw0
  rw [hsi] at hbp1
  rw [hdx] at h121
  rw [hcx] at h131
  rw [h9] at h141
  have hreg1 : TickRegs g1 q p τ σ v pm o := ⟨hsp1, hbx1, hbp1, h121, h131, h141, h151⟩
  rw [hOo, order_calls] at hm1
  -- The end of the call.
  have out_ : ∀ (s1 : MachineData) (g : Reg64s) (f : StatusFlags) (m : Mem 64)
      (B' W' S' : List UInt8), s1.df = s.df → g.get64 .rsp = q → B'.length = 6310912 →
      W'.length = 1064 → S'.length = 8 * 50914 →
      (m =⋆ Eq (S'.At w) ⋆ (Eq (B'.At p) ⋆ (Eq (W'.At o) ⋆ (Eq (T1.At q) ⋆ (Eq (U1.At u) ⋆
        (Fd ⋆ (Dg ⋆ (Oo ⋆ R)))))))) →
      NodeOnTickLeft sp Δ B B' W' σ τ v π pm fd dg (g.get64 .rax) →
      Runs ⟨stateOf s1 g f m, (exe).addrOf (b + 122)⟩ := by
    intro s1 g f m B' W' S' hdf hsp hB' hW' hS' hm' hleft
    rw [order_out] at hm'
    refine nodeOnTick_out hQ hm' hU1 (hra1.trans hUra) hu hsp (keeps_all _ _)
      fun g' f' hg' hax' hsp' => Eventually.done _ ?_
    refine fin_ s1 g' f' m B' W' S' T1 U1 hdf hg' hsp' hB' hW' hS' hT1 hU1.length hm' ?_
    rw [hax']
    exact hleft
  -- The way out of a call that ran.
  have acc_ : ∀ (s1 : MachineData) (g : Reg64s) (f : StatusFlags) (m : Mem 64)
      (B' W' S' : List UInt8), s1.df = s.df → g.get64 .rsp = q → B'.length = 6310912 →
      W'.length = 1064 → S'.length = 8 * 50914 →
      (m =⋆ Eq (S'.At w) ⋆ (Eq (B'.At p) ⋆ (Eq (W'.At o) ⋆ (Eq (T1.At q) ⋆ (Eq (U1.At u) ⋆
        (Fd ⋆ (Dg ⋆ (Oo ⋆ R)))))))) →
      TickPath sp Δ B W0 B' W' σ τ v π pm fd dg true →
      Runs ⟨stateOf s1 g f m, (exe).addrOf (b + 111)⟩ := by
    intro s1 g f m B' W' S' hdf hsp hB' hW' hS' hm' hpath
    refine nodeOnTick_accept hQ fun g' hg' hax' => ?_
    refine out_ s1 g' f m B' W' S' hdf ((hg' .rsp (by decide)).trans hsp) hB' hW' hS' hm' ?_
    rw [hax']
    exact ⟨W0, B', W', true, hw0, hpath, .inr ⟨rfl, rfl, rfl, rfl⟩⟩
  -- The way back of a call that is rejected.
  have rej_ : ∀ (s1 : MachineData) (g : Reg64s) (f : StatusFlags) (m : Mem 64)
      (Bk Wk Sk : List UInt8), s1.df = s.df → TickRegs g q p τ σ v pm o →
      Bk.length = 6310912 → Wk.length = 1064 → Sk.length = 8 * 50914 →
      (m =⋆ Eq (Sk.At w) ⋆ (Eq (Bk.At p) ⋆ (Eq (Wk.At o) ⋆ (Eq (T1.At q) ⋆ (Eq (U1.At u) ⋆
        (Fd ⋆ (Dg ⋆ (Oo ⋆ R)))))))) →
      (∀ z, ¬ BlockWritten (blockCount B) z → ¬ AcWritten z → qwordAt Bk z = qwordAt B z) →
      (∃ B₉ W₉, TickPath sp Δ B W0 B₉ W₉ σ τ v π pm fd dg false) →
      Runs ⟨stateOf s1 g f m, (exe).addrOf (b + 114)⟩ := by
    intro s1 g f m Bk Wk Sk hdf hreg hBk hWk hSk hm' hun hpath
    obtain ⟨B₉, W₉, hpath⟩ := hpath
    rw [order_reject] at hm'
    refine nodeOnTick_reject hQ hBR hAR hCP hm' hBk hT1 hSk hWk hq hreg.1 hreg.2.1
      hreg.2.2.2.2.2.2 fun g' f' m2 B₁ B' S' W' hk' hax' hm2 hS' hrs hrs' hw' => ?_
    have e : B' = B := tick_undo hAc hBl (hBk.trans hB.symm) rfl hun hrs hrs' hB
    rw [e, ← order_reject] at hm2
    refine out_ s1 g' f' m2 B W' S' hdf ((hk' .rsp (by decide)).trans hreg.1) hB hw'.1 hS' hm2 ?_
    rw [hax']
    exact ⟨W0, B₉, W₉, false, hw0, hpath, .inl ⟨rfl, rfl, rfl, hw'⟩⟩
  -- The FG update, from `.LtickFG`.
  have fg_ : ∀ (s1 : MachineData) (g : Reg64s) (f : StatusFlags) (m : Mem 64)
      (Bk Wk Sk : List UInt8), s1.df = s.df → TickRegs g q p τ σ v pm o →
      TickState sp.n Bk → Wk.length = 1064 → Sk.length = 8 * 50914 →
      (m =⋆ Eq (Sk.At w) ⋆ (Eq (Bk.At p) ⋆ (Eq (Wk.At o) ⋆ (Eq (T1.At q) ⋆ (Eq (U1.At u) ⋆
        (Fd ⋆ (Dg ⋆ (Oo ⋆ R)))))))) →
      (∀ z, ¬ BlockWritten (blockCount B) z → ¬ AcWritten z → qwordAt Bk z = qwordAt B z) →
      (∀ (B' W' : List UInt8) (ok : Bool), TickUpdateLeft sp Δ Bk Wk B' W' σ τ v fd ok →
        TickPath sp Δ B W0 B' W' σ τ v π pm fd dg ok) →
      Runs ⟨stateOf s1 g f m, (exe).addrOf (b + 87)⟩ := by
    intro s1 g f m Bk Wk Sk hdf hreg hst hWk hSk hm' hun emb
    obtain ⟨hBk, hIk, hFk⟩ := hst
    rw [order_due, ← hFd] at hm'
    refine nodeOnTick_source sp hD hΔl hgr hDd hk hQ hTF parts vp.joined hFS hpre₆ hP₆ hrej₆
      hbound₆ hm' hBk hIk hSk hWk hq hrq hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2.1
      hreg.2.2.2.2.2.2 ?_ ?_ ?_ ?_
    · -- No FG update is due.
      intro h0 f'
      rw [hFd, ← order_due] at hm'
      exact acc_ s1 g f' m Bk Wk Sk hdf hreg.1 hBk hWk hSk hm'
        (emb _ _ _ (.inl ⟨h0, rfl, rfl, rfl⟩))
    · -- The procedure of `ac_to_fg` rejects.
      intro hfd s2 g2 f2 m2 B' S' y hdf2 hk2 hB' hS' hm2 hleft
      have e : B' = Bk := hleft.zero
      rw [hFd, ← order_due] at hm2
      refine rej_ s2 g2 f2 m2 B' Wk S' (hdf2.trans hdf) (hreg.keeps hk2) hB' hWk hS' hm2
        (fun z hz hz' => by rw [e]; exact hun z hz hz')
        ⟨Bk, Wk, emb _ _ _ (.inr ⟨hfd, B', 0#64, y, hleft, .inl ⟨rfl, rfl⟩⟩)⟩
    · -- It returns no block.
      intro hfd s2 g2 f2 m2 B' S' x y hdf2 hk2 hB' hS' hm2 hx0 hx2 hleft
      rw [hFd, ← order_due] at hm2
      exact acc_ s2 g2 f2 m2 B' Wk S' (hdf2.trans hdf) ((hk2 .rsp (by decide)).trans hreg.1) hB'
        hWk hS' hm2
        (emb _ _ _ (.inr ⟨hfd, B', x, y, hleft, .inr (.inl ⟨hx0, hx2, rfl, rfl, rfl⟩)⟩))
    · -- It returns a block: the attestation duty of the FG.
      intro hfd s2 g2 f2 m2 B' S' y hdf2 hk2 hB' hS' hm2 hdx2 hleft
      obtain ⟨hst', hA'⟩ := hleft.state hn ⟨hBk, hIk, hFk⟩ (by decide)
      have hun' : ∀ z, ¬ BlockWritten (blockCount B) z → ¬ AcWritten z →
          qwordAt B' z = qwordAt B z := fun z hz hz' => (hA' z hz').trans (hun z hz hz')
      have hrec : recordItems B' = recordItems B := recordItems_of_tick hI hun'
      have hreg2 := hreg.keeps hk2
      have hW5 : (setQword (setQword Wk 124 1#64) 125 y).length = 1064 :=
        (length_setQword _ (by
          rw [length_setQword _ (by rw [hWk]; decide), hWk]; decide)).trans
          ((length_setQword _ (by rw [hWk]; decide)).trans hWk)
      have hcap : (recordItems B').length ≤ recordCapacity := by
        simp only [recordItems, List.length_map, List.length_range]
        exact hst'.2.1.recordCount_le
      have hb : ∀ it ∈ recordItems B', it.timeouts.length ≤ timeoutCapacity := by
        intro it hit
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hit
        rw [length_timeouts]
        exact hst'.2.1.timeoutCount_le i (List.mem_range.1 hi)
      rw [hFd, ← order_due] at hm2
      refine nodeOnTick_attest hn64 hQ hP₇ hown₇ hbound₇ hl₇ hm2 hB'
        hst'.2.1.sigma.blockCount_le hcap hb (by rw [hrec]; exact hsame) hS' hW5 hq hreg2.1
        hreg2.2.1 hreg2.2.2.2.2.1 hreg2.2.2.2.2.2.2 hdx2 ?_ ?_
      · -- The attestation duty rejects.
        intro s3 g3 f3 m3 B'' S'' V' hdf3 hk3 hS'' hm3 hout
        have e : B'' = B' := by
          rcases hout.2 with ⟨-, e, -⟩ | ⟨h1, -⟩ | ⟨h2, -⟩
          · exact e
          · exact absurd h1 (by decide)
          · exact absurd h2 (by decide)
        have hWl : (setWindow (setQword (setQword Wk 124 1#64) 125 y) 127 V').length = 1064 :=
          (length_setWindow (n := 6) hout.1 (by rw [hW5])).trans hW5
        refine rej_ s3 g3 f3 m3 B'' _ S'' (hdf3.trans (hdf2.trans hdf)) (hreg2.keeps hk3)
          (by rw [e]; exact hB') hWl hS'' hm3 (fun z hz hz' => by rw [e]; exact hun' z hz hz')
          ⟨Bk, Wk, emb _ _ _ (.inr ⟨hfd, B', 2#64, y, hleft,
            .inr (.inr ⟨rfl, B'', V', 0#64, hout, .inl ⟨rfl, rfl⟩⟩)⟩)⟩
      · -- The call ran.
        intro s3 g3 f3 m3 B'' S'' V' W' x hdf3 hk3 hS'' hW' hm3 hx0 hout hWe
        have hB'' : B''.length = 6310912 := by
          rcases hout.2 with ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩
          · rw [e]; exact hB'
          · rw [e]; exact hB'
          · exact e.1
        exact acc_ s3 g3 f3 m3 B'' W' S'' (hdf3.trans (hdf2.trans hdf))
          ((hk3 .rsp (by decide)).trans hreg2.1) hB'' hW' hS'' hm3
          (emb _ _ _ (.inr ⟨hfd, B', 2#64, y, hleft,
            .inr (.inr ⟨rfl, B'', V', x, hout, .inr ⟨hx0, rfl, rfl, hWe⟩⟩)⟩))
  -- The proposer.
  have hmT := hm1
  rw [order_table] at hmT
  refine nodeOnTick_proposer hn64 hQ hmT hT1 hreg1.1 hπ ?_ ?_
  · intro hno g' f' hk'
    exact rej_ s g' f' m1 B W0 S1 rfl (hreg1.keeps (hk'.mono (by decide))) hB hw0.1 hS1 hm1
      (fun _ _ _ => rfl) ⟨B, W0, .inl ⟨hno, rfl⟩⟩
  intro hπn g2 f2 hk2
  have hreg2 := hreg1.keeps (hk2.mono (by decide))
  -- The procedure of `ac_on_tick`.
  refine nodeOnTick_tick sp hD hΔl hn hk hcm hcc hgr hQ hAT vp hCf hpre₁ hP₁ hrej₁ hbound₁ hm1 hB
    hI hF hS1 hw0.1 hq hreg2.1 hreg2.2.1 hreg2.2.2.1 hreg2.2.2.2.1 hreg2.2.2.2.2.1
    hreg2.2.2.2.2.2.1 hreg2.2.2.2.2.2.2 ?_ ?_
  · intro s1 g3 f3 m3 B' S' y hdf hk3 hB' hS' hm3 hleft
    have e : B' = B := hleft.zero
    exact rej_ s1 g3 f3 m3 B' W0 S' hdf (hreg2.keeps hk3) hB' hw0.1 hS' hm3
      (fun z _ _ => by rw [e]) ⟨B, W0, .inr ⟨hπn, B', 0#64, y, hleft, .inl ⟨rfl, rfl⟩⟩⟩
  intro s1 g3 f3 m3 B₁ S3 W₁ x y hdf1 hk3 hB₁ hS3 hW₁ hm3 hx0 hleft hWe
  obtain ⟨hst₁, hA₁, hpass⟩ := hleft.state ⟨hB, hI, hF⟩ hx0
  have hreg3 := hreg2.keeps hk3
  have emb₁ : ∀ (B₂ W₂ : List UInt8) (ok₁ : Bool) (B' W' : List UInt8) (ok : Bool),
      TickProposalLeft sp Δ B₁ W₁ B₂ W₂ σ τ v π pm dg ok₁ →
      ((ok₁ = false ∧ ok = false) ∨
        (ok₁ = true ∧ TickUpdateLeft sp Δ B₂ W₂ B' W' σ τ v fd ok)) →
      TickPath sp Δ B W0 B' W' σ τ v π pm fd dg ok :=
    fun B₂ W₂ ok₁ B' W' ok h1 h2 =>
      .inr ⟨hπn, B₁, x, y, hleft, .inr ⟨hx0, W₁, B₂, W₂, ok₁, hWe, h1, h2⟩⟩
  have hun₁ : ∀ z, ¬ BlockWritten (blockCount B) z → ¬ AcWritten z →
      qwordAt B₁ z = qwordAt B z := fun z _ hz => hA₁ z hz
  -- Whether a proposal is due.
  have hfit : 4 * (Δ * σ.toNat) < 2 ^ 64 := by
    obtain ⟨-, -, -, h4⟩ := hpass
    have hlim : timeLimit = 2 ^ 62 := rfl
    rw [hlim] at h4
    have hle : Δ * σ.toNat ≤ Δ * (σ.toNat + sp.k + 2) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hmT3 := hm3
  rw [order_table] at hmT3
  refine nodeOnTick_due hΔl hfit hQ hmT3 hT1 hreg3.1 hπ hreg3.2.2.1 hreg3.2.2.2.1
    hreg3.2.2.2.2.1 ?_ ?_
  · intro hnd g4 f4 hk4
    exact fg_ s1 g4 f4 m3 B₁ W₁ S3 hdf1 (hreg3.keeps (hk4.mono (by decide))) hst₁ hW₁ hS3 hm3
      hun₁ fun B' W' ok h => emb₁ B₁ W₁ true B' W' ok (.inl ⟨hnd, rfl, rfl, rfl⟩) (.inr ⟨rfl, h⟩)
  intro hdue g4 f4 hk4 hdx4
  have hreg4 := hreg3.keeps (hk4.mono (by decide))
  -- The procedure of `ac_proposal`.
  refine nodeOnTick_proposal hΔl hk hn64 hcm hQ hAP vp hpre₂ hP₂ hrej₂ hbound₂ hm3 hB₁ hst₁.2.1
    hS3 hW₁ hq hreg4.1 hreg4.2.1 hreg4.2.2.1 hdx4 hreg4.2.2.2.2.2.2 ?_ ?_ ?_
  · -- It rejects.
    intro s2 g5 f5 m5 S' hdf2 hk5 hS' hm5 hno
    exact rej_ s2 g5 f5 m5 B₁ W₁ S' (hdf2.trans hdf1) (hreg4.keeps hk5) hB₁ hW₁ hS' hm5 hun₁
      ⟨B, W0, emb₁ B W0 false B W0 false
        (.inr ⟨hdue, B₁, window W₁ 59 65, 0#64, 0#64, .inl ⟨rfl, rfl, rfl, hno⟩,
          .inl ⟨rfl, rfl⟩⟩) (.inl ⟨rfl, rfl⟩)⟩
  · -- It returns no parent.
    intro s2 g5 f5 m5 B₂ S' V' x' y' hdf2 hk5 hB₂ hS' hV' hm5 hx0' hx2' hout
    obtain ⟨hst₂, hA₂⟩ := hout.state hn hst₁ hx0'
    have hW₂ : (setWindow W₁ 59 V').length = 1064 :=
      (length_setWindow (n := 65) hV' (by rw [hW₁]; decide)).trans hW₁
    exact fg_ s2 g5 f5 m5 B₂ _ S' (hdf2.trans hdf1) (hreg4.keeps hk5) hst₂ hW₂ hS' hm5
      (fun z _ hz => (hA₂ z hz).trans (hA₁ z hz)) fun B' W' ok h =>
        emb₁ B₂ _ true B' W' ok
          (.inr ⟨hdue, B₂, V', x', y', hout, .inr (.inl ⟨hx0', hx2', rfl, rfl, rfl⟩)⟩)
          (.inr ⟨rfl, h⟩)
  -- It returns a parent: the procedure that builds the block.
  intro s2 g5 f5 m5 B₂ S5 V' y' hdf2 hk5 hB₂ hS5 hV' hm5 hdx5 hout
  obtain ⟨hst₂, hA₂⟩ := hout.state hn hst₁ (by decide)
  have hW₂ : (setWindow W₁ 59 V').length = 1064 :=
    (length_setWindow (n := 65) hV' (by rw [hW₁]; decide)).trans hW₁
  have hreg5 := hreg4.keeps hk5
  have hA₁₂ : AcOnly B B₂ := AcOnly.trans hA₁ hA₂
  rw [order_digest, ← hDg] at hm5
  refine nodeOnTick_block hΔl hk hn64 hQ hMB parts hC ⟨bc, hCP⟩ hpre₃ hP₃ hrej₃ hbound₃ hm5 hB₂
    hst₂.2.1 hS5 hW₂ hq hrq hreg5.1 hreg5.2.1 hreg5.2.2.1 hreg5.2.2.2.1 hreg5.2.2.2.2.1
    hreg5.2.2.2.2.2.2 hdx5 ?_ ?_
  · -- It rejects.
    intro s3 g6 f6 m6 B' S' V₂ hdf3 hk6 hB' hS' hV₂ hm6 hout₂
    have e : B' = B₂ := by
      rcases hout₂ with ⟨-, e, -⟩ | ⟨h1, -⟩
      · exact e
      · exact absurd h1 (by decide)
    have hWl : (setWindow (setWindow W₁ 59 V') 5 V₂).length = 1064 :=
      (length_setWindow (n := 54) hV₂ (by rw [hW₂]; decide)).trans hW₂
    rw [hDg, ← order_digest] at hm6
    exact rej_ s3 g6 f6 m6 B' _ S' (hdf3.trans (hdf2.trans hdf1)) (hreg5.keeps hk6) hB' hWl hS'
      hm6 (fun z _ hz => by rw [e]; exact hA₁₂ z hz)
      ⟨B, W0, emb₁ B W0 false B W0 false
        (.inr ⟨hdue, B₂, V', 2#64, y', hout,
          .inr (.inr ⟨rfl, B', V₂, 0#64, hV₂, hout₂, .inl ⟨rfl, rfl⟩⟩)⟩) (.inl ⟨rfl, rfl⟩)⟩
  intro s3 g6 f6 m6 B₃ S6 V₂ c hdf3 hk6 hB₃ hS6 hV₂ hm6 hc0 hout₂
  obtain ⟨hst₃, hA₃⟩ := hout₂.state hn hst₂ hc0
  have hW₃ : (setWindow (setWindow W₁ 59 V') 5 V₂).length = 1064 :=
    (length_setWindow (n := 54) hV₂ (by rw [hW₂]; decide)).trans hW₂
  have hreg6 := hreg5.keeps hk6
  have hA₁₃ : AcOnly B B₃ := AcOnly.trans hA₁₂ hA₃
  rw [hDg, ← order_digest] at hm6
  -- The procedure of the node handler of a block.
  refine nodeOnTick_node sp hD hΔl hn hk hcm hcc hδ hQ hNB hAC hBS hBR hCP vp hP₄ hown₄ hbound₄
    hl₄ hpre₅ hP₅ hrej₅ hbound₅ hm6 hB₃ hst₃.2.1 hst₃.2.2 hS6 hW₃ hq hreg6.1 hreg6.2.1
    hreg6.2.2.1 hreg6.2.2.2.1 hreg6.2.2.2.2.1 hreg6.2.2.2.2.2.1 hreg6.2.2.2.2.2.2 ?_ ?_
  · -- It rejects.
    intro s4 g7 f7 m7 B' S' d hdf4 hk7 hB' hS' hm7 hleft₃
    have e : B' = B₃ := hleft₃.zero
    exact rej_ s4 g7 f7 m7 B' _ S' (hdf4.trans (hdf3.trans (hdf2.trans hdf1))) (hreg6.keeps hk7)
      hB' hW₃ hS' hm7 (fun z _ hz => by rw [e]; exact hA₁₃ z hz)
      ⟨B, W0, emb₁ B W0 false B W0 false
        (.inr ⟨hdue, B₂, V', 2#64, y', hout,
          .inr (.inr ⟨rfl, B₃, V₂, c, hV₂, hout₂,
            .inr ⟨hc0, B', 0#64, d, hleft₃, .inl ⟨rfl, rfl⟩⟩⟩)⟩) (.inl ⟨rfl, rfl⟩)⟩
  intro s4 g7 f7 m7 B₄ S7 W₄ a d hdf4 hk7 hB₄ hS7 hW₄ hm7 ha0 hleft₃ hWe₃
  obtain ⟨hst₄, hun₄⟩ := hleft₃.state hn hst₃ ha0
  rw [hA₁₃.blockCount] at hun₄
  exact fg_ s4 g7 f7 m7 B₄ W₄ S7 (hdf4.trans (hdf3.trans (hdf2.trans hdf1))) (hreg6.keeps hk7)
    hst₄ hW₄ hS7 hm7 (fun z hz hz' => (hun₄ z hz hz').trans (hA₁₃ z hz')) fun B' W' ok h =>
      emb₁ B₄ W₄ true B' W' ok
        (.inr ⟨hdue, B₂, V', 2#64, y', hout,
          .inr (.inr ⟨rfl, B₃, V₂, c, hV₂, hout₂,
            .inr ⟨hc0, B₄, a, d, hleft₃, .inr ⟨ha0, rfl, rfl, hWe₃⟩⟩⟩)⟩) (.inr ⟨rfl, h⟩)

end

end GoldilocksAsm
