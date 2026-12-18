module

public import GoldilocksAsm.Common.Ac.Subroutines.BlockTable
public import GoldilocksAsm.Common.Ac.Subroutines.Locks
public import GoldilocksAsm.AcToFG.Executable
import GoldilocksAsm.OnBlock.ExecutableSpec

/-! # The subroutine of the block `ac_to_fg` considers

The execution of `.LfgSource` (`Common/Ac/Program.lean`) in kraken's semantics, in any program that
has it and the subroutines it calls (`fgSource_exec`): it returns the index of the block whose root
is `fgSourceValue` (`AcToFG/Executable.lean`). Nothing in this file defines how an instruction
executes. -/

public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks
open Kraken (WellFormedLayout)
open Std.ExtHashMap

-- The unifier is not to multiply out the place of a block.
attribute [local irreducible] blockAt

/-! ## The blocks of a deep source -/

/-- The block at index `a` was received at −∞, or at a time that is at most `4Δ·(σ − D)`. -/
@[expose] def ReceivedBy (B : List UInt8) (Δ D σ a : Nat) : Prop :=
  qwordAt B (786889 + 117 * a) = 0#64 ∨ (qwordAt B (786889 + 117 * a) = 1#64 ∧ D ≤ σ ∧
    (qwordAt B (786890 + 117 * a)).toNat ≤ 4 * (Δ * (σ - D)))

/-- The block at index `a` is one a deep source can be: at or below the anchor, at the index `d`, in
the tree of the frame, other than genesis, and received in time. -/
@[expose] def DeepAt (B : List UInt8) (Δ D σ : Nat) (gen : BitVec 64) (d a : Nat) : Prop :=
  ((d < blockCount B ∧ AncOf B a d) ∧ FrameAt B a) ∧
    (qwordAt B (blockAt a) ≠ gen ∧ ReceivedBy B Δ D σ a)

theorem receivedBy_iff (sp : AC.ACParams) {B : List UInt8} {Δ : Nat} (hΔ : sp.Δ = (Δ : Int))
    (D σ a : Nat) : ReceivedBy B Δ D σ a ↔
      (blockMetadata sp.n B a).stamp ≤ AC.ETime.of (4 * sp.Δ * ((σ : Int) - (D : Int))) := by
  have hpos : 0 < Δ := by
    have : (0 : Int) < sp.Δ := sp.toParams.hΔ
    rw [hΔ] at this; exact Int.ofNat_lt.1 this
  have e1 : metaAt a + metaStampAt = 786889 + 117 * a := by
    show 786774 + 117 * a + 115 = _; omega
  show _ ↔ stampAt B (metaAt a + metaStampAt) ≤ _
  rw [e1]
  unfold ReceivedBy stampAt
  rw [show 786889 + 117 * a + 1 = 786890 + 117 * a by omega]
  by_cases h0 : qwordAt B (786889 + 117 * a) = 0#64
  · rw [ite_eq_left h0]; exact ⟨fun _ => bot_le, fun _ => .inl h0⟩
  rw [ite_eq_right h0]
  by_cases h1 : qwordAt B (786889 + 117 * a) = 1#64
  · rw [ite_eq_left h1]
    have e2 : (AC.ETime.of (((qwordAt B (786890 + 117 * a)).toNat : Nat) : Int) ≤
        AC.ETime.of (4 * sp.Δ * ((σ : Int) - (D : Int)))) ↔
        (((qwordAt B (786890 + 117 * a)).toNat : Nat) : Int) ≤
          4 * sp.Δ * ((σ : Int) - (D : Int)) := by
      unfold AC.ETime.of
      rw [WithBot.coe_le_coe, WithTop.coe_le_coe]
    rw [e2]
    by_cases hD : D ≤ σ
    · have e : 4 * sp.Δ * ((σ : Int) - (D : Int)) = ((4 * (Δ * (σ - D)) : Nat) : Int) := by
        rw [hΔ, Int.mul_assoc, show ((σ : Int) - (D : Int)) = ((σ - D : Nat) : Int) by omega,
          Int.natCast_mul, Int.natCast_mul]; rfl
      rw [e, Int.ofNat_le]
      exact ⟨fun h => (h.resolve_left h0).2.2, fun h => .inr ⟨h1, hD, h⟩⟩
    · refine ⟨fun h => absurd (h.resolve_left h0).2.1 hD, fun h => ?_⟩
      have e : 4 * (Δ : Int) * ((σ : Int) - (D : Int)) < 0 :=
        Int.mul_neg_of_pos_of_neg (by omega) (by omega)
      rw [hΔ] at h
      have h' : (((qwordAt B (786890 + 117 * a)).toNat : Nat) : Int) ≤
        4 * (Δ : Int) * ((σ : Int) - (D : Int)) := h
      omega
  · rw [ite_eq_right h1]
    refine ⟨fun h => absurd (h.resolve_left h0).1 h1, fun h => ?_⟩
    unfold AC.ETime.of at h
    rw [WithBot.coe_le_coe] at h
    exact absurd (top_le_iff.1 h) (WithTop.coe_ne_top)

private theorem zip_map_map {α β γ : Type} (u : α → β) (v : α → γ) : ∀ l : List α,
    (l.map u).zip (l.map v) = l.map fun x => (u x, v x)
  | [] => rfl
  | x :: l => by simp only [List.map_cons, List.zip_cons_cons, zip_map_map u v l]

/-- The deepest of the blocks a deep source can be is that of `fgSourceValue`. -/
theorem IsDeepest.deep (sp : AC.ACParams) {B : List UInt8} {Δ : Nat} (hΔ : sp.Δ = (Δ : Int))
    (hg : sp.genesisRoot < 2 ^ 64) (hc : blockCount B ≤ 16) {D σ d e : Nat}
    (hd : IsAnchor sp.n B (lockItems B) σ d)
    (h : IsDeepest sp.n B (DeepAt B Δ D σ (BitVec.ofNat 64 sp.genesisRoot) d) e) :
    deepestValue (absNodeValue sp.n B).sigma
      ((((absNodeValue sp.n B).sigma.blocks.zip (absNodeValue sp.n B).metadata).filter fun x =>
        inFrame (absNodeValue sp.n B).sigma x.1.1 &&
          anc (absNodeValue sp.n B).sigma.tree x.1.1
            (anchorValue (absNodeValue sp.n B).sigma (absNodeValue sp.n B).locks σ) &&
          decide (x.1.1 ≠ sp.genesisRoot) &&
          decide (x.2.stamp ≤ AC.ETime.of (4 * sp.Δ * ((σ : Int) - (D : Int))))).map
        fun x => x.1.1) = rootOption B e := by
  refine h.value hc fun r => ?_
  have hG : (BitVec.ofNat 64 sp.genesisRoot).toNat = sp.genesisRoot := toNat_small hg
  have hz : (absNodeValue sp.n B).sigma.blocks.zip (absNodeValue sp.n B).metadata =
      (List.range (blockCount B)).map fun i =>
        ((blockRoot B i, blockParent B i, blockChain sp.n B i), blockMetadata sp.n B i) :=
    zip_map_map _ _ _
  have hp : ∀ a, (inFrame (absNodeValue sp.n B).sigma (blockRoot B a) &&
      anc (absNodeValue sp.n B).sigma.tree (blockRoot B a)
        (anchorValue (absNodeValue sp.n B).sigma (absNodeValue sp.n B).locks σ) &&
      decide (blockRoot B a ≠ sp.genesisRoot) &&
      decide ((blockMetadata sp.n B a).stamp ≤
        AC.ETime.of (4 * sp.Δ * ((σ : Int) - (D : Int))))) = true ↔
      DeepAt B Δ D σ (BitVec.ofNat 64 sp.genesisRoot) d a := by
    intro a
    have e1 : (absNodeValue sp.n B).sigma = absValue sp.n B := rfl
    have e2 : (absNodeValue sp.n B).locks = lockItems B := rfl
    rw [e1, e2, tree_absValue]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [inFrame_iff, hd.above hc, ← receivedBy_iff sp hΔ]
    unfold DeepAt
    have e3 : blockRoot B a ≠ sp.genesisRoot ↔
        qwordAt B (blockAt a) ≠ BitVec.ofNat 64 sp.genesisRoot := by
      refine not_congr ⟨fun h => BitVec.eq_of_toNat_eq (by rw [hG]; exact h), fun h => ?_⟩
      unfold blockRoot; rw [h, hG]
    rw [e3]
    exact ⟨fun h => ⟨⟨h.1.1.2, h.1.1.1⟩, h.1.2, h.2⟩, fun h => ⟨⟨⟨h.1.2, h.1.1⟩, h.2.1⟩, h.2.2⟩⟩
  rw [hz, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hx, hpx⟩ := List.mem_filter.1 hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact ⟨a, List.mem_range.1 ha, (hp a).1 hpx, rfl⟩
  · rintro ⟨a, ha, hpa, rfl⟩
    exact ⟨_, List.mem_filter.2 ⟨List.mem_map.2 ⟨a, List.mem_range.2 ha, rfl⟩, (hp a).2 hpa⟩, rfl⟩

/-- The viable tree is empty exactly when its set in the table is. -/
theorem viable_empty {n : Nat} {B T : List UInt8} (hT : IsTable B T) (hc : blockCount B ≤ 16) :
    qwordAt T 19 = 0#64 ↔ ¬ ((absNodeValue n B).sigma.tree.any
      fun e => inViableTree (absNodeValue n B).sigma e.1) = true := by
  have e1 : (absNodeValue n B).sigma = absValue n B := rfl
  rw [hT.viable.eq_zero, e1, List.any_eq_true, tree_absValue]
  constructor
  · rintro h ⟨e, he, hv⟩
    obtain ⟨a, ha, hr⟩ := mem_tree_root (List.mem_map_of_mem (f := Prod.fst) he)
    rw [← hr] at hv
    exact h a (by omega) ⟨ha, inViableTree_iff.1 hv⟩
  · rintro h a _ ⟨ha, hv⟩
    refine h ⟨(blockRoot B a, blockParent B a), ?_, inViableTree_iff.2 hv⟩
    rw [tree, List.mem_reverse]
    exact List.mem_map.2 ⟨a, List.mem_range.2 ha, rfl⟩

/-! ## The execution -/

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop}
  {b bi bv bd bl ba : Nat}
  {s : MachineData} {f : StatusFlags} {p q w : BitVec 64} {R : Mem 64 → Prop} {g : Reg64s}
  {m : Mem 64} {B T S : List UInt8} {k : Nat} {ra : Int64}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

private theorem dbl (x : Nat) :
    BitVec.ofNat 64 x + BitVec.ofNat 64 x = BitVec.ofNat 64 (2 * x) := by
  rw [← BitVec.ofNat_add]; congr 1; omega

/-- The loop over the blocks that gathers those a deep source can be, in `r9`. -/
private theorem deep_loop {Δ gen D : Nat} (hQ : HasAt P (fgSource Δ gen (some D)) b)
    (hc : blockCount B ≤ 16) {σ d : Nat} {y : BitVec 64}
    (hy : BlockSet B y fun a => (d < blockCount B ∧ AncOf B a d) ∧ FrameAt B a)
    {u v : BitVec 64} (hu : u = 0#64 ↔ D ≤ σ) (hv : D ≤ σ → v.toNat = 4 * (Δ * (σ - D)))
    (done : ∀ g' f' x, Keeps [.rax, .rcx, .r8, .r9, .r11] g g' → Setup p q w R g' m B T S k →
      g'.get64 .r9 = x → BlockSet B x (DeepAt B Δ D σ (BitVec.ofNat 64 gen) d) →
      Runs ⟨stateOf s g' f' m, (exe).addrOf (b + 59)⟩)
    (hbx : g.get64 .rbx = u) (hdx : g.get64 .rdx = v) (h10 : g.get64 .r10 = y) :
    ∀ e i g' f' x, i + e = 17 → Keeps [.rax, .rcx, .r8, .r9, .r11] g g' →
      Setup p q w R g' m B T S k → i ≤ blockCount B → g'.get64 .rcx = BitVec.ofNat 64 i →
      g'.get64 .r8 = p + BitVec.ofNat 64 (8 * blockAt i) →
      g'.get64 .r11 = p + BitVec.ofNat 64 (8 * (786889 + 117 * i)) → g'.get64 .r9 = x →
      Bits x (fun a => a < i ∧ DeepAt B Δ D σ (BitVec.ofNat 64 gen) d a) →
      Runs ⟨stateOf s g' f' m, (exe).addrOf (b + 32)⟩ := by
  intro e
  induction e with
  | zero => intro i g' f' x hi _ _ hic; omega
  | succ e ih =>
    intro i g' f' x hi hg h' hic hcx h8 h11 h9 hx
    have hBl := h'.stateLength
    refine label_step (hQ.code 32 _ rfl) (const_step (hQ.code 33 _ rfl) (c := 1#64) rfl
      (shlx_step (hQ.code 34 _ rfl) (x := 1#64) (k := i) rfl
        ((congrArg BitVec.toNat hcx).trans (toNat_small (by omega))) (by omega)
        (compare_step (hQ.code 35 _ rfl) (reads_reg (v := y) ((get64_set64_ne _ _ (by decide)).trans
          ((get64_set64_ne _ _ (by decide)).trans ((hg .r10 (by decide)).trans h10))))
          (reads_reg (v := 1#64 <<< i) (get64_set64_self _ _ _)) fun f _ hcf =>
          jb_step _ (hQ.code 36 _ rfl) (hQ.label _ 59 rfl) hcf (fun hlt => ?_) fun hge => ?_)))
    · have hn := hy.none_from (by omega) hlt
      refine done _ _ x ((hg.set (by decide) _).set (by decide) _)
        (h'.keeps (l := [.rax]) (by keeps_set) (by decide)) h9 (hx.congr fun a ha => ?_)
      refine ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨Nat.lt_of_not_le fun hia => ?_, h.2⟩⟩
      exact hn a ha hia ⟨h.1, h.2.1⟩
    have hic' : i < blockCount B := hy.lt_of_ge (fun a ha => ha.1) (by omega) hge
    have hat := blockAt_eq i
    have hg1 : Keeps [.rax] g' ((g'.set64 .rax 1#64).set64 .rax (1#64 <<< i)) := by keeps_set
    have hax1 := get64_set64_self (g'.set64 .rax 1#64) .rax (1#64 <<< i)
    generalize (g'.set64 .rax 1#64).set64 .rax (1#64 <<< i) = g1 at hg1 hax1 ⊢
    -- The end of the turn.
    have next : ∀ g2 f2 x', Keeps [.rax, .r9] g' g2 → g2.get64 .r9 = x' →
        Bits x' (fun a => a < i + 1 ∧ DeepAt B Δ D σ (BitVec.ofNat 64 gen) d a) →
        Runs ⟨stateOf s g2 f2 m, (exe).addrOf (b + 54)⟩ := by
      intro g2 f2 x' hg2 h92 hx'
      refine label_step (hQ.code 54 _ rfl) (inc_step (hQ.code 55 _ rfl)
        (v := BitVec.ofNat 64 (i + 1))
        (by rw [(hg2 .rcx (by decide)).trans hcx]; exact ofNat_succ i) fun f =>
        add_const_step (hQ.code 56 _ rfl) (next_block
          ((get64_set64_ne _ _ (by decide)).trans ((hg2 .r8 (by decide)).trans h8))) fun f =>
        add_const_step (hQ.code 57 _ rfl) (w := p + BitVec.ofNat 64 (8 * (786889 + 117 * (i + 1))))
          ?_ fun f => jump_step _ (hQ.code 58 _ rfl) (hQ.label _ 32 rfl) ?_)
      · rw [get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide),
          (hg2 .r11 (by decide)).trans h11,
          show (936 : Int64).toBitVec = BitVec.ofNat 64 (8 * 117) from rfl, add_qwords,
          show 786889 + 117 * i + 117 = 786889 + 117 * (i + 1) by omega]
      refine ih (i + 1) _ _ x' (by omega) ((((hg.trans (hg2.mono (by decide))).set (by decide)
        _).set (by decide) _).set (by decide) _)
        ((h'.keeps hg2 (by decide)).keeps (l := [.rcx, .r8, .r11]) (by keeps_set) (by decide)) hic'
        ?_ ?_ (get64_set64_self _ _ _) ?_ hx'
      · rw [get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide), get64_set64_self]
      · rw [get64_set64_ne _ _ (by decide), get64_set64_self]
      · rw [get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide),
          get64_set64_ne _ _ (by decide)]
        exact h92
    have skip : ∀ g2 f2, Keeps [.rax] g' g2 → ¬ DeepAt B Δ D σ (BitVec.ofNat 64 gen) d i →
        Runs ⟨stateOf s g2 f2 m, (exe).addrOf (b + 54)⟩ := fun g2 f2 hg2 hno =>
      next _ _ x (hg2.mono (by decide)) ((hg2 .r9 (by decide)).trans h9) (range_skip hx hno)
    have take : ∀ g2 f2, Keeps [.rax] g' g2 → DeepAt B Δ D σ (BitVec.ofNat 64 gen) d i →
        Runs ⟨stateOf s g2 f2 m, (exe).addrOf (b + 50)⟩ := by
      intro g2 f2 hg2 hyes
      refine label_step (hQ.code 50 _ rfl) (const_step (hQ.code 51 _ rfl) (c := 1#64) rfl
        (shlx_step (hQ.code 52 _ rfl) (x := 1#64) (k := i) (get64_set64_self _ _ _)
          ((congrArg BitVec.toNat ((get64_set64_ne _ _ (by decide)).trans
            ((hg2 .rcx (by decide)).trans hcx))).trans (toNat_small (by omega))) (by omega)
          (or_step (hQ.code 53 _ rfl) (x := x) (reads_reg (v := 1#64 <<< i)
            (get64_set64_self _ _ _)) ((get64_set64_ne _ _ (by decide)).trans
            ((get64_set64_ne _ _ (by decide)).trans ((hg2 .r9 (by decide)).trans h9)))
            fun f => ?_)))
      exact next _ _ (x ||| 1#64 <<< i) (((hg2.mono (by decide)).set (by decide) _).set (by decide)
        _ |>.set (by decide) _) (get64_set64_self _ _ _) (range_succ (by omega) hx hyes rfl)
    refine test_bits_step (hQ.code 37 _ rfl) (reads_reg ((hg1 .r10 (by decide)).trans
      ((hg .r10 (by decide)).trans h10))) (reads_reg hax1) fun f hz => jz_step _ (hQ.code 38 _ rfl)
      (hQ.label _ 54 rfl) hz (fun h0 => skip _ _ hg1 fun h =>
        (hy.test (by omega)).1 h0 ⟨hic', h.1⟩) fun h0 => ?_
    have hin := (Classical.not_not.1 (mt (hy.test (by omega)).2 h0)).2
    refine const_step (hQ.code 39 _ rfl) (c := BitVec.ofNat 64 gen) Int64.toBitVec_ofNat' ?_
    have hg2 : Keeps [.rax] g' (g1.set64 .rax (BitVec.ofNat 64 gen)) := hg1.set (by decide) _
    have hax2 := get64_set64_self g1 .rax (BitVec.ofNat 64 gen)
    generalize g1.set64 .rax (BitVec.ofNat 64 gen) = g2 at hg2 hax2 ⊢
    have h2 := h'.keeps hg2 (by decide)
    have h112 := (hg2 .r11 (by decide)).trans h11
    refine compare_step (hQ.code 40 _ rfl) (reads_mem (blockAt i) h2.mem (by omega) h2.stateLe
      ((BitVec.add_zero _).trans ((hg2 .r8 (by decide)).trans h8)) rfl) (reads_reg hax2)
      fun f hz _ => jz_step _ (hQ.code 41 _ rfl) (hQ.label _ 54 rfl) hz
      (fun he => skip _ _ hg2 fun h => h.2.1 he) fun hgen => ?_
    refine compare_step (hQ.code 42 _ rfl) (reads_mem (786889 + 117 * i) h2.mem (by omega)
      h2.stateLe ((BitVec.add_zero _).trans h112) rfl) (reads_const (v := 0#64) rfl) fun f hz _ =>
      jz_step _ (hQ.code 43 _ rfl) (hQ.label _ 50 rfl) hz
      (fun he => take _ _ hg2 ⟨hin, hgen, .inl he⟩) fun hk0 => ?_
    refine compare_step (hQ.code 44 _ rfl) (reads_mem (786889 + 117 * i) h2.mem (by omega)
      h2.stateLe ((BitVec.add_zero _).trans h112) rfl) (reads_const (v := 1#64) rfl) fun f hz _ =>
      jnz_step _ (hQ.code 45 _ rfl) (hQ.label _ 54 rfl) hz
      (fun hk1 => skip _ _ hg2 fun h => hk1 (h.2.2.resolve_left hk0).1) fun hk1 => ?_
    refine test_step (hQ.code 46 _ rfl) ((hg2 .rbx (by decide)).trans
      ((hg .rbx (by decide)).trans hbx)) fun f hz => jnz_step _ (hQ.code 47 _ rfl)
      (hQ.label _ 54 rfl) hz (fun hu0 => skip _ _ hg2 fun h =>
        hu0 (hu.2 (h.2.2.resolve_left hk0).2.1)) fun hu0 => ?_
    have hDσ := hu.1 hu0
    refine compare_step (hQ.code 48 _ rfl) (reads_reg ((hg2 .rdx (by decide)).trans
      ((hg .rdx (by decide)).trans hdx))) (reads_mem (786890 + 117 * i) h2.mem (by omega)
      h2.stateLe ((addr_add (b := 1) h112 rfl).trans (by
        rw [show 786889 + 117 * i + 1 = 786890 + 117 * i by omega])) rfl) fun f _ hcf =>
      jb_step _ (hQ.code 49 _ rfl) (hQ.label _ 54 rfl) hcf (fun hlt => ?_) fun hge2 => ?_
    · rw [hv hDσ] at hlt
      refine skip _ _ hg2 fun h => ?_
      have := (h.2.2.resolve_left hk0).2.2
      omega
    · rw [hv hDσ] at hge2
      exact take _ _ hg2 ⟨hin, hgen, .inr ⟨hk1, hDσ, by omega⟩⟩

set_option maxHeartbeats 1000000 in
/-- **`.LfgSource`**: the index of the block `ac_to_fg` considers. -/
theorem fgSource_exec (sp : AC.ACParams) {Δ : Nat} (hΔ : sp.Δ = (Δ : Int)) (hΔl : Δ < 2 ^ 64)
    (hg : sp.genesisRoot < 2 ^ 64) (hDl : ∀ D, sp.deepDepth = some D → D < 2 ^ 64)
    (hQ : HasAt P (fgSource Δ sp.genesisRoot sp.deepDepth) b) (hI : HasAt P blockIndex bi)
    (hV : HasAt P viableAncestor bv) (hD : HasAt P deepest bd) (hS : HasAt P lockSet bl)
    (hA : HasAt P anchor ba) (h : Setup p q w R g m B T S (k + 6)) (hT : IsTable B T)
    (hw : ParentsFirst (tree B)) (hc : blockCount B ≤ 16) (hL : LockTable T (lockItems B))
    (hLl : (lockItems B).length ≤ 18) {σ : Nat} (hr : g.get64 .rdx = BitVec.ofNat 64 σ)
    (hσl : σ < 2 ^ 64) (hσ : 4 * (Δ * σ) < 2 ^ 64)
    (hk : 8 * (k + 7) ≤ S.length) (hra : qwordAt S (k + 6) = ra.toBitVec)
    (done : ∀ g' f' m' S' d, Keeps (.rsp :: lockRegs) g g' → Setup p q w R g' m' B T S' (k + 7) →
      SameAbove (k + 6) S S' → g'.get64 .rax = BitVec.ofNat 64 d → (d = 16 ∨ d < blockCount B) →
      rootOption B d = fgSourceValue sp (absNodeValue sp.n B) σ →
      Runs ⟨stateOf s g' f' m', ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have hBl := h.stateLength
  have hTl := h.tableLength
  have hσn : (BitVec.ofNat 64 σ).toNat = σ := toNat_small hσl
  have e1 : (absNodeValue sp.n B).sigma = absValue sp.n B := rfl
  have e2 : (absNodeValue sp.n B).locks = lockItems B := rfl
  generalize hdeep : sp.deepDepth = deep at hQ hDl
  have hdone : ∃ j, (fgSource Δ sp.genesisRoot deep)[j]? = some (.label ".LfgSourceDone") ∧
      (fgSource Δ sp.genesisRoot deep)[j + 1]? = some (ins .ret) ∧
      (fgSource Δ sp.genesisRoot deep).findIdx? (·.isLabel ".LfgSourceDone") = some j := by
    cases deep with
    | none => exact ⟨11, rfl, rfl, rfl⟩
    | some D => exact ⟨64, rfl, rfl, rfl⟩
  obtain ⟨jd, hj1, hj2, hj3⟩ := hdone
  refine label_step (hQ.code 0 _ rfl) (const_step (hQ.code 1 _ rfl) (c := BitVec.ofNat 64 16) rfl
    ?_)
  have h0 := h.keeps (l := [.rax]) (g' := g.set64 .rax (BitVec.ofNat 64 16)) (by keeps_set)
    (by decide)
  refine compare_step (hQ.code 2 _ rfl) (reads_mem 19 h0.table (by omega) h0.tableLe
    (addr_of h0.rsi rfl) rfl) (reads_const (v := 0#64) rfl) fun f hz _ =>
    jz_step _ (hQ.code 3 _ rfl) (hQ.label _ _ hj3) hz (fun hemp => ?_) fun hne => ?_
  · refine label_step (hQ.code _ _ hj1) (return_sub (hQ.code _ _ hj2) h0 hk hra fun h'' => ?_)
    refine done _ _ _ _ 16 (by unfold lockRegs; keeps_set) h'' (SameAbove.refl _ _)
      ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (.inl rfl) ?_
    unfold rootOption fgSourceValue
    rw [ite_eq_right (by omega), ite_eq_right ((viable_empty hT hc).1 hemp)]
  have hnonempty := Classical.not_not.1 (mt (viable_empty (n := sp.n) hT hc).2 hne)
  refine push_step (hQ.code 4 _ rfl) h0.stack (k := k + 5) (by omega) h0.stackLength h0.rsp
    (v := g.get64 .rbx) (get64_set64_ne _ _ (by decide)) fun m1 hm1 => ?_
  have h1 := (h0.setStack hm1 (length_setQword _ (by omega))).move (k + 5)
  have hS1 : SameAbove (k + 6) S (setQword S (k + 5) (g.get64 .rbx)) :=
    SameAbove.set _ (by omega) (by omega)
  have hs1 : qwordAt (setQword S (k + 5) (g.get64 .rbx)) (k + 5) = g.get64 .rbx :=
    qwordAt_setQword_self _ (by omega)
  generalize setQword S (k + 5) (g.get64 .rbx) = S1 at h1 hS1 hs1
  have hS1l := hS1.1
  refine mov_step (hQ.code 5 _ rfl) (reads_reg (v := BitVec.ofNat 64 σ)
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hr)))
    (const_step (hQ.code 6 _ rfl) (c := 1#64) rfl ?_)
  -- From here on `rbx` is the slot, and the stack keeps the one of the caller.
  let l' : List Reg64 := .rsp :: .rbx :: lockRegs
  have hg2 : Keeps l' g ((((g.set64 .rax (BitVec.ofNat 64 16)).set64 .rsp
      (w + BitVec.ofNat 64 (8 * (k + 5)))).set64 .rbx (BitVec.ofNat 64 σ)).set64 .rcx 1#64) := by
    show Keeps (.rsp :: .rbx :: lockRegs) _ _
    unfold lockRegs; keeps_set
  refine call_lockSet sp.n (hQ.code 7 _ rfl) hS hI hV (k := k + 1)
    (h1.keeps (l := [.rbx, .rcx]) (by keeps_set) (by decide)) hT hw hc hL hLl
    (σ := BitVec.ofNat 64 σ) ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
        ((get64_set64_ne _ _ (by decide)).trans hr)))) (c := 1#64) (get64_set64_self _ _ _)
    (by omega) fun g3 f3 m3 S3 x hg3 h3 hS3 hax3 hx => ?_
  have hS3l := hS3.1
  have e10 : ((1#64 : BitVec 64) ≠ 0#64) = True := by simp
  rw [e10, hσn] at hx
  have hg03 : Keeps l' g g3 := hg2.trans (hg3.mono (by decide))
  have hbx3 : g3.get64 .rbx = BitVec.ofNat 64 σ := (hg3 .rbx (by decide)).trans
    ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
  refine mov_step (hQ.code 8 _ rfl) (reads_reg hax3) (call_deepest sp.n (hQ.code 9 _ rfl) hD
    (k := k + 4) (h3.keeps (l := [.rdx]) (by keeps_set) (by decide)) hT hw hx
    (get64_set64_self _ _ _) hc (by omega) fun g4 f4 m4 S4 d hg4 h4 hS4 hax4 hd => ?_)
  have hS4l := hS4.1
  have hg04 : Keeps l' g g4 := (hg03.set (r := .rdx) (by decide) _).trans (hg4.mono (by decide))
  have hbx4 : g4.get64 .rbx = BitVec.ofNat 64 σ := (hg4 .rbx (by decide)).trans
    ((get64_set64_ne _ _ (by decide)).trans hbx3)
  have hfast := hd.fastLocks hc hw
  have hd16 : d ≤ 16 := by rcases hd with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have hS04 : SameAbove (k + 5) S1 S4 := hS3.trans hS4
  -- The end: `rbx` of the caller is back.
  have finish : ∀ j,
      (fgSource Δ sp.genesisRoot deep)[j]? = some (ins (.pop (.reg (.low .rbx .W64)))) →
      (fgSource Δ sp.genesisRoot deep)[j + 1]? = some (.label ".LfgSourceDone") →
      (fgSource Δ sp.genesisRoot deep)[j + 2]? = some (ins .ret) →
      ∀ g' f' m' S' e, Keeps l' g g' → Setup p q w R g' m' B T S' (k + 5) →
      SameAbove (k + 5) S1 S' → g'.get64 .rax = BitVec.ofNat 64 e → (e = 16 ∨ e < blockCount B) →
      rootOption B e = fgSourceValue sp (absNodeValue sp.n B) σ →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + j)⟩ := by
    intro j c1 c2 c3 g' f' m' S' e hg' h' hS' hax' he hval
    have hl := hS'.1
    refine pop_step (hQ.code j _ c1) h'.stack (by omega) h'.stackLength h'.rsp
      ((hS'.2 _ (Nat.le_refl _)).trans hs1) (label_step (hQ.code (j + 1) _ c2) ?_)
    have h5 := (h'.move (k + 6)).keeps (l := [.rbx]) (g' := (g'.set64 .rsp
      (w + BitVec.ofNat 64 (8 * (k + 6)))).set64 .rbx (g.get64 .rbx)) (by keeps_set) (by decide)
    refine return_sub (hQ.code (j + 2) _ c3) h5 (by omega)
      (by rw [hS'.2 _ (by omega), hS1.2 _ (Nat.le_refl _)]; exact hra) fun h6 => ?_
    refine done _ _ _ _ e ?_ h6 (hS1.trans (hS'.mono (by omega)))
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
        ((get64_set64_ne _ _ (by decide)).trans hax'))) he hval
    intro r hr'
    by_cases e1 : r = .rbx
    · subst e1
      rw [get64_set64_ne _ _ (by decide), get64_set64_self]
    have e3 : r ≠ .rsp := fun e => hr' (by rw [e]; exact List.mem_cons_self)
    rw [get64_set64_ne _ _ e3, get64_set64_ne _ _ e1, get64_set64_ne _ _ e3]
    refine hg' r fun hm => ?_
    rcases List.mem_cons.1 hm with e | hm
    · exact e3 e
    rcases List.mem_cons.1 hm with e | hm
    · exact e1 e
    · exact hr' (List.mem_cons_of_mem _ hm)
  cases deep with
  | none =>
    refine finish 10 rfl rfl rfl _ _ _ _ d hg04 h4 hS04 hax4 (hd.imp And.left And.left) ?_
    unfold fgSourceValue
    rw [ite_eq_left hnonempty, hdeep, e1, e2]
    exact hfast.symm
  | some D =>
    have hDl' := hDl D rfl
    have fin := finish 63 rfl rfl rfl
    have out : ∀ g' f' m' S' e, Keeps l' g g' → Setup p q w R g' m' B T S' (k + 5) →
        SameAbove (k + 5) S1 S' → g'.get64 .rax = BitVec.ofNat 64 e → (e = 16 ∨ e < blockCount B) →
        rootOption B e = fgSourceValue sp (absNodeValue sp.n B) σ →
        Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 62)⟩ := fun g' f' m' S' e h1 h2 h3 h4 h5 h6 =>
      label_step (hQ.code 62 _ rfl) (fin g' f' m' S' e h1 h2 h3 h4 h5 h6)
    refine compare_step (hQ.code 10 _ rfl) (reads_reg hax4)
      (reads_const (v := BitVec.ofNat 64 16) rfl) fun f hz _ => jnz_step _ (hQ.code 11 _ rfl)
      (hQ.label _ 62 rfl) hz (fun hne => ?_) fun he => ?_
    · have hdc : d < blockCount B := by
        rcases hd with ⟨h, -⟩ | ⟨h, -⟩
        · exact absurd (by rw [h]) hne
        · exact h
      refine out _ _ _ _ d hg04 h4 hS04 hax4 (.inr hdc) ?_
      unfold fgSourceValue
      rw [ite_eq_left hnonempty, hdeep, e1, e2]
      show _ = Option.orElse _ _
      rw [hfast, rootOption, ite_eq_left hdc]; rfl
    have hd' : d = 16 := by
      have := congrArg BitVec.toNat he
      rwa [toNat_small (by omega), toNat_small (by decide)] at this
    have hnone : rootOption B d = none := ite_eq_right (by omega)
    refine mov_step (hQ.code 12 _ rfl) (reads_reg hbx4) (call_anchor sp.n (hQ.code 13 _ rfl) hA hI
      hV hD hS (h4.keeps (l := [.rdx]) (by keeps_set) (by decide)) hT hw hc hL hLl
      (get64_set64_self _ _ _) (by omega) fun g5 f5 m5 S5 a hg5 h5 hS5 hax5 ha => ?_)
    have hS5l := hS5.1
    rw [hσn] at ha
    have ha16 : a ≤ 16 := by rcases ha with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
    have hg05 : Keeps l' g g5 := (hg04.set (r := .rdx) (by decide) _).trans (hg5.mono (by decide))
    have hbx5 : g5.get64 .rbx = BitVec.ofNat 64 σ := (hg5 .rbx (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans hbx4)
    have hy : BlockSet B (qwordAt T a &&& qwordAt T 17) fun x =>
        (a < blockCount B ∧ AncOf B x a) ∧ FrameAt B x :=
      ((hT.entry a ha16).and hT.frame).congr fun x _ =>
        ⟨fun h => ⟨h.1.1, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩⟩
    generalize hyy : qwordAt T a &&& qwordAt T 17 = y at hy
    refine mov_step (hQ.code 14 _ rfl) (v := qwordAt T a) (reads_index a h5.table (by omega)
      h5.tableLe (entry_addr h5.rsi hax5) rfl) ?_
    refine and_step (hQ.code 15 _ rfl) (reads_mem 17 h5.table (by omega) h5.tableLe
      (addr_of ((get64_set64_ne _ _ (by decide)).trans h5.rsi) rfl) rfl) (x := qwordAt T a)
      (get64_set64_self _ _ _) fun f => ?_
    rw [hyy]
    have hg6 : Keeps [.r10] g5 ((g5.set64 .r10 (qwordAt T a)).set64 .r10 y) := by keeps_set
    have h106 := get64_set64_self (g5.set64 .r10 (qwordAt T a)) .r10 y
    generalize (g5.set64 .r10 (qwordAt T a)).set64 .r10 y = g6 at hg6 h106 ⊢
    -- From the bound on.
    have bound : ∀ g7 f7 u x', Keeps [.rax, .rbx, .rdx] g6 g7 → g7.get64 .rbx = u →
        (u = 0#64 ↔ D ≤ σ) → g7.get64 .rdx = BitVec.ofNat 64 x' → x' ≤ σ →
        (D ≤ σ → x' = σ - D) → Runs ⟨stateOf s g7 f7 m5, (exe).addrOf (b + 23)⟩ := by
      intro g7 f7 u x' hg7 hbx7 hu hdx7 hx' hxD
      have hmul : Δ * x' ≤ Δ * σ := Nat.mul_le_mul_left Δ hx'
      have hx64 : x' < 2 ^ 64 := by omega
      refine label_step (hQ.code 23 _ rfl) (const_step (hQ.code 24 _ rfl) (c := BitVec.ofNat 64 Δ)
        Int64.toBitVec_ofNat' (mulx_step (hQ.code 25 _ rfl) (x := BitVec.ofNat 64 x')
          (y := BitVec.ofNat 64 Δ) (w := BitVec.ofNat 64 (Δ * x'))
          ((get64_set64_ne _ _ (by decide)).trans hdx7) (get64_set64_self _ _ _)
          (by rw [toNat_small hΔl, toNat_small hx64, toNat_small (by omega)]) fun z => ?_))
      refine add_step (hQ.code 26 _ rfl) (v := BitVec.ofNat 64 (2 * (Δ * x')))
        (by rw [get64_set64_ne _ _ (by decide), get64_set64_self]; exact dbl _) fun f =>
        add_step (hQ.code 27 _ rfl) (v := BitVec.ofNat 64 (2 * (2 * (Δ * x'))))
        (by rw [get64_set64_self]; exact dbl _) fun f => ?_
      have hg8 : Keeps [.rax, .rcx, .rdx] g7 (((((g7.set64 .rax (BitVec.ofNat 64 Δ)).set64 .rdx
          (BitVec.ofNat 64 (Δ * x'))).set64 .rcx z).set64 .rdx
          (BitVec.ofNat 64 (2 * (Δ * x')))).set64 .rdx
          (BitVec.ofNat 64 (2 * (2 * (Δ * x'))))) := by keeps_set
      have hdx8 := get64_set64_self ((((g7.set64 .rax (BitVec.ofNat 64 Δ)).set64 .rdx
          (BitVec.ofNat 64 (Δ * x'))).set64 .rcx z).set64 .rdx
          (BitVec.ofNat 64 (2 * (Δ * x')))) .rdx (BitVec.ofNat 64 (2 * (2 * (Δ * x'))))
      generalize ((((g7.set64 .rax (BitVec.ofNat 64 Δ)).set64 .rdx
          (BitVec.ofNat 64 (Δ * x'))).set64 .rcx z).set64 .rdx
          (BitVec.ofNat 64 (2 * (Δ * x')))).set64 .rdx
          (BitVec.ofNat 64 (2 * (2 * (Δ * x')))) = g8 at hg8 hdx8 ⊢
      have hg58 : Keeps [.rax, .rbx, .rcx, .rdx, .r10] g5 g8 :=
        ((hg6.mono (by decide)).trans (hg7.mono (by decide))).trans (hg8.mono (by decide))
      have h8 := h5.keeps hg58 (by decide)
      refine clear_step (hQ.code 28 _ rfl) fun f => clear_step (hQ.code 29 _ rfl) fun f =>
        lea_step (hQ.code 30 _ rfl) (addr_of (j := 102)
          ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h8.rdi))
          rfl) (lea_step (hQ.code 31 _ rfl) (addr_of (j := 786889)
          ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
            ((get64_set64_ne _ _ (by decide)).trans h8.rdi))) rfl) ?_)
      refine deep_loop (g := g8) (S := S5) (k := k + 5) (T := T) hQ hc hy hu
        (v := BitVec.ofNat 64 (2 * (2 * (Δ * x'))))
        (fun hDσ => by rw [toNat_small (by omega), hxD hDσ]; omega)
        (fun g9 f9 x9 hg9 h9 h99 hx9 => ?_)
        ((hg8 .rbx (by decide)).trans hbx7) hdx8
        ((hg8 .r10 (by decide)).trans ((hg7 .r10 (by decide)).trans h106))
        17 0 _ _ 0#64 rfl (by keeps_set)
        (h8.keeps (l := [.rcx, .r8, .r9, .r11]) (by keeps_set) (by decide)) (Nat.zero_le _)
        ?_ ?_ ?_ ?_ (Bits.zero.congr fun a _ =>
          ⟨False.elim, fun h => absurd h.1 (Nat.not_lt_zero a)⟩)
      · refine label_step (hQ.code 59 _ rfl) (mov_step (hQ.code 60 _ rfl) (reads_reg h99)
          (call_deepest sp.n (hQ.code 61 _ rfl) hD (k := k + 4)
          (h9.keeps (l := [.rdx]) (by keeps_set) (by decide)) hT hw hx9 (get64_set64_self _ _ _) hc
          (by omega) fun g10 f10 m10 S10 e hg10 h10 hS10 hax10 he => ?_))
        refine out _ _ _ _ e ((((hg05.trans (hg58.mono (by decide))).trans (hg9.mono
          (by decide))).set (r := .rdx) (by decide) _).trans (hg10.mono (by decide))) h10
          ((hS04.trans hS5).trans hS10) hax10 (he.imp And.left And.left) ?_
        have hdv := IsDeepest.deep sp hΔ hg hc ha he
        unfold fgSourceValue
        rw [ite_eq_left hnonempty, hdeep]
        show _ = Option.orElse _ _
        rw [hdv, e1, e2, hfast, hnone]; rfl
      · rw [get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide), get64_set64_self]
      · rw [get64_set64_ne _ _ (by decide), get64_set64_self, blockAt_eq]
      · exact get64_set64_self _ _ _
      · rw [get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide),
          get64_set64_ne _ _ (by decide), get64_set64_self]
    refine mov_step (hQ.code 16 _ rfl) (reads_reg (v := BitVec.ofNat 64 σ)
      ((hg6 .rbx (by decide)).trans hbx5)) (clear_step (hQ.code 17 _ rfl) fun f =>
      const_step (hQ.code 18 _ rfl) (c := BitVec.ofNat 64 D) Int64.toBitVec_ofNat' ?_)
    by_cases hDσ : D ≤ σ
    · have hsub : BitVec.ofNat 64 σ - BitVec.ofNat 64 D = BitVec.ofNat 64 (σ - D) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, hσn, toNat_small hDl', toNat_small (by omega)]; omega
      refine sub_step (hQ.code 19 _ rfl) (reads_reg (v := BitVec.ofNat 64 D)
        (get64_set64_self _ _ _)) (x := BitVec.ofNat 64 σ) ((get64_set64_ne _ _ (by decide)).trans
        ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))) hsub fun f _ hcf =>
        jae_step _ (hQ.code 20 _ rfl) (hQ.label _ 23 rfl) hcf (fun _ => ?_) fun hlt => ?_
      · exact bound _ _ 0#64 (σ - D) (by keeps_set)
          ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
            (get64_set64_self _ _ _))) ⟨fun _ => hDσ, fun _ => rfl⟩ (get64_set64_self _ _ _)
          (Nat.sub_le _ _) fun _ => rfl
      · rw [hσn, toNat_small hDl'] at hlt; omega
    · refine sub_step (hQ.code 19 _ rfl) (reads_reg (v := BitVec.ofNat 64 D)
        (get64_set64_self _ _ _)) (x := BitVec.ofNat 64 σ) ((get64_set64_ne _ _ (by decide)).trans
        ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))) rfl fun f _ hcf =>
        jae_step _ (hQ.code 20 _ rfl) (hQ.label _ 23 rfl) hcf (fun hge => ?_) fun _ => ?_
      · rw [hσn, toNat_small hDl'] at hge; omega
      · refine const_step (hQ.code 21 _ rfl) (c := 1#64) rfl (clear_step (hQ.code 22 _ rfl)
          fun f => ?_)
        exact bound _ _ 1#64 0 (by keeps_set)
          ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
          ⟨fun h => absurd h (by decide), fun h => absurd h hDσ⟩ (get64_set64_self _ _ _)
          (Nat.zero_le _) fun h => absurd h hDσ

end

end GoldilocksAsm
