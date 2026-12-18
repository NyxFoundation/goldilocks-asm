module

public import GoldilocksAsm.MkBlock.Correctness.Carried
public import GoldilocksAsm.Common.Ac.Subroutines.BlockTable
public import GoldilocksAsm.Common.Ac.Subroutines.Copy

/-! # The loops of the procedure of the block of a proposal

The execution of the three loops of the procedure (`mkBlockCode`, `MkBlock/Program.lean`) in
kraken's semantics: the one that decides which attestations the block takes (`choose_run`), the one
that writes them (`items_run`), and the one that writes the zeros after them (`zero_run`). Each is
stated for any program that has the procedure and the subroutines it calls. Nothing in this file
defines how an instruction executes. -/

public section

namespace GoldilocksAsm

open Kraken (WellFormedLayout)
open Std.ExtHashMap

-- The labels of the program are looked up directive by directive.
set_option maxRecDepth 100000
-- The unifier is not to multiply out the place of a block.
attribute [local irreducible] blockAt

/-- The registers the loop over the attestations writes. -/
@[expose] def chooseRegs : List Reg64 := [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r11, .r15]

/-- The registers the loop that writes the attestations writes. -/
@[expose] def outRegs : List Reg64 := [.rax, .rcx, .rdx, .r8, .r9]

/-- The quadwords `W'` have the six quadwords of `W` before the items, and as items the attestations
of `B` below `i` whose bit is set in `x`. -/
structure Written (B W W' : List UInt8) (x : BitVec 64) (i : Nat) : Prop where
  length : W'.length = 432
  head : ∀ j, j < 6 → qwordAt W' j = qwordAt W j
  items : ∀ j (hj : j < (pick x i).length), itemAt W' (6 + 6 * j) = attItem B (pick x i)[j]

-- The size of a block argument, in bytes.
example : argBytes = 432 := rfl

theorem bit_double {i : Nat} (h : i < 63) : 1#64 <<< i + 1#64 <<< i = 1#64 <<< (i + 1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : 2 ^ (i + 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have h2 : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [Nat.pow_succ]; omega
  rw [BitVec.toNat_add, toNat_one_shiftLeft (by omega), toNat_one_shiftLeft (by omega), ← h2]
  exact Nat.mod_eq_of_lt h1

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {Δ κ n b bc : Nat}
  {s : MachineData} {f : StatusFlags} {p w o : BitVec 64} {R : Mem 64 → Prop} {g : Reg64s}
  {m : Mem 64} {B S W : List UInt8} {k : Nat}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

/-- The test that the attestation at the quadword `a` is valid against the chain state of the block
at the quadword `c`. -/
private theorem valid_run (hQ : HasAt P (mkBlockCode Δ κ n) b) (h : StateSetup p w R g m B S k)
    {a c : Nat} (ha : a + 6 ≤ 788864) (hc : c + 15 ≤ 788864)
    (hdx : g.get64 .rdx = p + BitVec.ofNat 64 (8 * a))
    (hbp : g.get64 .rbp = p + BitVec.ofNat 64 (8 * c))
    (yes : ∀ g' f', Keeps [.rax, .rcx] g g' → ValidAt B (c + 3) (itemAt B a) →
      Runs ⟨stateOf s g' f' m, (exe).addrOf (b + 82)⟩)
    (no : ∀ g' f', Keeps [.rax, .rcx] g g' → ¬ ValidAt B (c + 3) (itemAt B a) →
      Runs ⟨stateOf s g' f' m, (exe).addrOf (b + 89)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf (b + 59)⟩ := by
  have hB := h.stateLength
  have ra_ : ∀ {g' : Reg64s} {d : Int64} (j : Nat), j < 6 → Keeps [.rax, .rcx] g g' →
      d.toBitVec = BitVec.ofNat 64 (8 * j) →
      Reads g' m (.regOrMem (.mem (at_ .rdx d))) (qwordAt B (a + j)) := fun j hj hg hd =>
    reads_mem (a + j) h.mem (by omega) h.stateLe
      (addr_add ((hg .rdx (by decide)).trans hdx) hd) rfl
  have rc_ : ∀ {g' : Reg64s} {d : Int64} (j : Nat), j < 15 → Keeps [.rax, .rcx] g g' →
      d.toBitVec = BitVec.ofNat 64 (8 * j) →
      Reads g' m (.regOrMem (.mem (at_ .rbp d))) (qwordAt B (c + j)) := fun j hj hg hd =>
    reads_mem (c + j) h.mem (by omega) h.stateLe
      (addr_add ((hg .rbp (by decide)).trans hbp) hd) rfl
  have k0 := Keeps.refl [.rax, .rcx] g
  have k1 := k0.set (r := .rax) (by decide) (qwordAt B (a + 1))
  refine mov_step (hQ.code 59 _ rfl) (ra_ 1 (by omega) k0 rfl) (compare_step (hQ.code 60 _ rfl)
    (rc_ 5 (by omega) k1 rfl) (reads_reg (get64_set64_self _ _ _)) fun f hz _ =>
    jnz_step _ (hQ.code 61 _ rfl) (hQ.label _ 66 rfl) hz (fun hne => ?_) fun e0 => ?_)
  rotate_left
  · -- The height is that of the parent.
    have k2 := k1.set (r := .rax) (by decide) (qwordAt B (a + 2))
    refine mov_step (hQ.code 62 _ rfl) (ra_ 2 (by omega) k1 rfl) (compare_step (hQ.code 63 _ rfl)
      (rc_ 6 (by omega) k2 rfl) (reads_reg (get64_set64_self _ _ _)) fun f hz _ =>
      jz_step _ (hQ.code 64 _ rfl) (hQ.label _ 82 rfl) hz
        (fun e1 => yes _ _ k2 (.inl ⟨e0.symm, e1.symm⟩)) fun hne => ?_)
    refine jump_step _ (hQ.code 65 _ rfl) (hQ.label _ 89 rfl) (no _ _ k2 ?_)
    rintro (⟨-, h1⟩ | ⟨h1, -⟩)
    · exact hne h1.symm
    · have h1 : (qwordAt B (a + 1)).toNat < (qwordAt B (c + 5)).toNat := h1
      rw [e0] at h1; omega
  refine label_step (hQ.code 66 _ rfl) (compare_step (hQ.code 67 _ rfl)
    (reads_reg (get64_set64_self _ _ _)) (rc_ 5 (by omega) k1 rfl) fun f _ hcf =>
    jae_step _ (hQ.code 68 _ rfl) (hQ.label _ 89 rfl) hcf (fun hge => no _ _ k1 ?_) fun hlt => ?_)
  · rintro (⟨h1, -⟩ | ⟨h1, -⟩)
    · exact hne h1.symm
    · exact hge h1
  -- From here on the first case is out.
  have out : ValidAt B (c + 3) (itemAt B a) → qwordAt B (a + 3) &&& 2#64 ≠ 0#64 ∧
      qwordAt B (c + 12) ≠ 0#64 ∧ qwordAt B (a + 4) = qwordAt B (c + 13) ∧
      (qwordAt B (a + 4)).toNat < (qwordAt B (a + 1)).toNat ∧
      qwordAt B (a + 5) = qwordAt B (c + 14) := by
    rintro (⟨h1, -⟩ | ⟨-, h1⟩)
    · exact absurd h1.symm hne
    · exact h1
  have k2 := k1.set (r := .rcx) (by decide) (qwordAt B (a + 3))
  refine mov_step (hQ.code 69 _ rfl) (ra_ 3 (by omega) k1 rfl) (test_bits_step (hQ.code 70 _ rfl)
    (reads_reg (get64_set64_self _ _ _)) (reads_const (v := 2#64) rfl) fun f hz =>
    jz_step _ (hQ.code 71 _ rfl) (hQ.label _ 89 rfl) hz
      (fun h0 => no _ _ k2 fun hv => (out hv).1 h0) fun e1 => ?_)
  refine compare_step (hQ.code 72 _ rfl) (rc_ 12 (by omega) k2 rfl) (reads_const (v := 0#64) rfl)
    fun f hz _ => jz_step _ (hQ.code 73 _ rfl) (hQ.label _ 89 rfl) hz
      (fun h0 => no _ _ k2 fun hv => (out hv).2.1 h0) fun e2 => ?_
  have k3 := k2.set (r := .rcx) (by decide) (qwordAt B (a + 4))
  refine mov_step (hQ.code 74 _ rfl) (ra_ 4 (by omega) k2 rfl) (compare_step (hQ.code 75 _ rfl)
    (rc_ 13 (by omega) k3 rfl) (reads_reg (get64_set64_self _ _ _)) fun f hz _ =>
    jnz_step _ (hQ.code 76 _ rfl) (hQ.label _ 89 rfl) hz
      (fun h0 => no _ _ k3 fun hv => h0 (out hv).2.2.1.symm) fun e3 => ?_)
  refine compare_step (hQ.code 77 _ rfl) (reads_reg (get64_set64_self _ _ _))
    (reads_reg (v := qwordAt B (a + 1)) ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)))) fun f _ hcf =>
    jae_step _ (hQ.code 78 _ rfl) (hQ.label _ 89 rfl) hcf
      (fun h0 => no _ _ k3 fun hv => h0 (out hv).2.2.2.1) fun e4 => ?_
  have k4 := k3.set (r := .rcx) (by decide) (qwordAt B (a + 5))
  exact mov_step (hQ.code 79 _ rfl) (ra_ 5 (by omega) k3 rfl) (compare_step (hQ.code 80 _ rfl)
    (rc_ 14 (by omega) k4 rfl) (reads_reg (get64_set64_self _ _ _)) fun f hz _ =>
    jnz_step _ (hQ.code 81 _ rfl) (hQ.label _ 89 rfl) hz
      (fun h0 => no _ _ k4 fun hv => h0 (out hv).2.2.2.2.symm)
      fun e5 => yes _ _ k4 (.inr ⟨hlt, e1, e2, e3.symm, e4, e5.symm⟩))

/-- **The loop over the attestations**, from `.LmkBlockAtt` to `.LmkBlockChosen`: `r15` gets the set
of those the block takes. -/
theorem choose_run (hQ : HasAt P (mkBlockCode Δ κ n) b) (hC : HasAt P attCarried bc)
    (h : StateSetup p w R g m B S (k + 1)) (hac : attCount B ≤ 16) (hc : blockCount B ≤ 16)
    (hcnt : ∀ j, j < blockCount B → (qwordAt B (metaAt j + 1)).toNat ≤ 8) {e : Nat}
    (he : e < blockCount B) (hbp : g.get64 .rbp = p + BitVec.ofNat 64 (8 * blockAt e))
    {x : BitVec 64} (hx : BlockSet B x fun a => e < blockCount B ∧ AncOf B a e)
    (h10 : g.get64 .r10 = x) (h15 : g.get64 .r15 = 0#64) (hsi : g.get64 .rsi = BitVec.ofNat 64 0)
    (hdx : g.get64 .rdx = p + BitVec.ofNat 64 (8 * (1 + 6 * 0))) (hk : 8 * (k + 1) ≤ S.length)
    (done : ∀ g' f' m' S' y, Keeps chooseRegs g g' → StateSetup p w R g' m' B S' (k + 1) →
      S'.length = S.length → g'.get64 .r15 = y → TakenSet B e y →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 93)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf (b + 56)⟩ := by
  have hB := h.stateLength
  have hcount : attCount B = (qwordAt B 0).toNat := rfl
  have hat := blockAt_eq e
  have loop : ∀ d i g' f' m' S' y, i + d = attCount B → Keeps chooseRegs g g' →
      StateSetup p w R g' m' B S' (k + 1) → S'.length = S.length → g'.get64 .r15 = y →
      g'.get64 .rsi = BitVec.ofNat 64 i →
      g'.get64 .rdx = p + BitVec.ofNat 64 (8 * (1 + 6 * i)) →
      (Bits y fun a => a < i ∧ TakenAt B e a) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 56)⟩ := by
    intro d
    induction d with
    | zero =>
      intro i g' f' m' S' y hi hg h' hS h15' hsi' _ hy
      refine label_step (hQ.code 56 _ rfl) (compare_step (hQ.code 57 _ rfl) (reads_reg hsi')
        (reads_mem 0 h'.mem (by omega) h'.stateLe (addr_of h'.rdi rfl) rfl) fun f _ hcf =>
        jae_step _ (hQ.code 58 _ rfl) (hQ.label _ 93 rfl) hcf (fun _ => ?_) fun hlt => ?_)
      · have hic : i = attCount B := by omega
        exact done _ _ _ _ y hg h' hS h15' (by rw [hic] at hy; exact hy)
      · rw [toNat_small (by omega)] at hlt; omega
    | succ d ih =>
      intro i g' f' m' S' y hi hg h' hS h15' hsi' hdx' hy
      refine label_step (hQ.code 56 _ rfl) (compare_step (hQ.code 57 _ rfl) (reads_reg hsi')
        (reads_mem 0 h'.mem (by omega) h'.stateLe (addr_of h'.rdi rfl) rfl) fun f _ hcf =>
        jae_step _ (hQ.code 58 _ rfl) (hQ.label _ 93 rfl) hcf (fun hge => ?_) fun _ => ?_)
      · rw [toNat_small (by omega)] at hge; omega
      -- The end of the turn.
      have next : ∀ g2 f2 m2 S2 z, Keeps [.rax, .rcx, .r8, .r9, .r11, .r15] g' g2 →
          StateSetup p w R g2 m2 B S2 (k + 1) → S2.length = S.length → g2.get64 .r15 = z →
          (Bits z fun a => a < i + 1 ∧ TakenAt B e a) →
          Runs ⟨stateOf s g2 f2 m2, (exe).addrOf (b + 89)⟩ := by
        intro g2 f2 m2 S2 z hg2 h2 hS2 h152 hz
        refine label_step (hQ.code 89 _ rfl) (inc_step (hQ.code 90 _ rfl)
          (v := BitVec.ofNat 64 (i + 1)) (by rw [hg2 .rsi (by decide), hsi']; exact ofNat_succ i)
          fun f => add_const_step (hQ.code 91 _ rfl)
          (w := p + BitVec.ofNat 64 (8 * (1 + 6 * (i + 1)))) ?_ fun f =>
          jump_step _ (hQ.code 92 _ rfl) (hQ.label _ 56 rfl) ?_)
        · rw [get64_set64_ne _ _ (by decide), hg2 .rdx (by decide), hdx']
          refine (add_qwords p (1 + 6 * i) 6).trans ?_
          rw [show 1 + 6 * i + 6 = 1 + 6 * (i + 1) by omega]
        · refine ih (i + 1) _ _ _ _ z (by omega) (((hg.trans (hg2.mono (by decide))).set (by decide)
            _).set (by decide) _) (h2.keeps (l := [.rsi, .rdx]) (by keeps_set) (by decide)) hS2
            ?_ ?_
            (get64_set64_self _ _ _) hz
          · exact (get64_set64_ne _ _ (by decide)).trans
              ((get64_set64_ne _ _ (by decide)).trans h152)
          · exact (get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)
      refine valid_run hQ h' (a := 1 + 6 * i) (c := blockAt e) (by omega) (by omega) hdx'
        ((hg .rbp (by decide)).trans hbp) (fun g2 f2 hg2 hv => ?_) fun g2 f2 hg2 hv => ?_
      rotate_left
      · exact next _ _ _ _ y (hg2.mono (by decide)) (h'.keeps hg2 (by decide)) hS
          ((hg2 .r15 (by decide)).trans h15') (range_skip hy fun ht => hv ht.1)
      refine label_step (hQ.code 82 _ rfl) (call_attCarried (hQ.code 83 _ rfl) hC
        (h'.keeps hg2 (by decide)) (a := 1 + 6 * i) (by omega) ((hg2 .rdx (by decide)).trans hdx')
        hx
        ((hg2 .r10 (by decide)).trans ((hg .r10 (by decide)).trans h10)) hc hcnt
        (by rw [hS]; exact hk) fun g3 f3 m3 S3 c hg3 h3 hS3 hax3 hcar => ?_)
      have hg13 : Keeps [.rax, .rcx, .r8, .r9, .r11, .r15] g' g3 :=
        (hg2.mono (by decide)).trans (hg3.mono (by decide))
      have h153 : g3.get64 .r15 = y :=
        (hg3 .r15 (by decide)).trans ((hg2 .r15 (by decide)).trans h15')
      have hS3l : S3.length = S.length := hS3.1.trans hS
      refine test_step (hQ.code 84 _ rfl) hax3 fun f hz => jnz_step _ (hQ.code 85 _ rfl)
        (hQ.label _ 89 rfl) hz (fun hne => ?_) fun h0 => ?_
      · refine next _ _ _ _ y hg13 h3 hS3l h153 (range_skip hy fun ht => hne (hcar.2 ?_))
        rintro ⟨j, h1, h2, h4⟩
        exact ht.2 ⟨j, h1, h2.2, h4⟩
      · have hnc : ¬ CarriedAt B e (attItem B i) := by
          rintro ⟨j, h1, h2, h4⟩
          exact hcar.1 h0 ⟨j, h1, ⟨he, h2⟩, h4⟩
        have hsi3 : g3.get64 .rsi = BitVec.ofNat 64 i := (hg13 .rsi (by decide)).trans hsi'
        refine const_step (hQ.code 86 _ rfl) (c := 1#64) rfl (shlx_step (hQ.code 87 _ rfl)
          (x := 1#64) (k := i) (get64_set64_self _ _ _) ((congrArg BitVec.toNat
            ((get64_set64_ne _ _ (by decide)).trans hsi3)).trans (toNat_small (by omega)))
          (by omega)
          (or_step (hQ.code 88 _ rfl) (x := y) (reads_reg (v := 1#64 <<< i)
            (get64_set64_self _ _ _)) ((get64_set64_ne _ _ (by decide)).trans
              ((get64_set64_ne _ _ (by decide)).trans h153)) fun f => ?_))
        exact next _ _ _ _ (y ||| 1#64 <<< i) (((hg13.set (by decide) _).set (by decide) _).set
          (by decide) _) (h3.keeps (l := [.rax, .r15]) (by keeps_set) (by decide)) hS3l
          (get64_set64_self _ _ _) (range_succ (by omega) hy ⟨hv, hnc⟩ rfl)
  exact loop (attCount B) 0 _ _ _ _ 0#64 (Nat.zero_add _) (Keeps.refl _ g) h rfl h15 hsi hdx
    (Bits.zero.congr fun a _ => ⟨False.elim, fun h => absurd h.1 (Nat.not_lt_zero a)⟩)

/-- **The loop that writes the attestations**, from `.LmkBlockItem` to `.LmkBlockPad`. -/
theorem items_run (hQ : HasAt P (mkBlockCode Δ κ n) b) (hC : HasAt P quadwordCopy bc)
    (h : StateSetup p w (Eq (W.At o) ⋆ R) g m B S (k + 1)) (hW : W.length = 432) {c : Nat}
    (hc : c ≤ 16) {x : BitVec 64} {φ : Nat → Prop} (hx : Bits x fun a => a < c ∧ φ a)
    (hl : (pick x c).length ≤ 8) (h15 : g.get64 .r15 = x)
    (h8 : g.get64 .r8 = p + BitVec.ofNat 64 (8 * (1 + 6 * 0)))
    (h9 : g.get64 .r9 = o + BitVec.ofNat 64 (8 * (6 + 6 * 0))) (hdx : g.get64 .rdx = 1#64 <<< 0)
    (hk : 8 * (k + 1) ≤ S.length)
    (done : ∀ g' f' m' S' W', Keeps outRegs g g' →
      StateSetup p w (Eq (W'.At o) ⋆ R) g' m' B S' (k + 1) → S'.length = S.length →
      g'.get64 .r9 = o + BitVec.ofNat 64 (8 * (6 + 6 * (pick x c).length)) →
      Written B W W' x c → Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 123)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf (b + 111)⟩ := by
  have hB := h.stateLength
  have loop : ∀ e i g' f' m' S' W', i + e = 17 → i ≤ c → Keeps outRegs g g' →
      StateSetup p w (Eq (W'.At o) ⋆ R) g' m' B S' (k + 1) → S'.length = S.length →
      g'.get64 .rdx = 1#64 <<< i → g'.get64 .r8 = p + BitVec.ofNat 64 (8 * (1 + 6 * i)) →
      g'.get64 .r9 = o + BitVec.ofNat 64 (8 * (6 + 6 * (pick x i).length)) →
      Written B W W' x i → Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 111)⟩ := by
    intro e
    induction e with
    | zero => intro i _ _ _ _ _ he hi; omega
    | succ e ih =>
      intro i g' f' m' S' W' he hic hg h' hS hdx' h8' h9' hM
      have h15' := (hg .r15 (by decide)).trans h15
      refine label_step (hQ.code 111 _ rfl) (compare_step (hQ.code 112 _ rfl) (reads_reg h15')
        (reads_reg hdx') fun f _ hcf => jb_step _ (hQ.code 113 _ rfl) (hQ.label _ 123 rfl) hcf
        (fun hlt => ?_) fun hge => ?_)
      · have hp : pick x c = pick x i := by
          have := pick_add x (i := i) (fun a ha => ?_) (c - i)
          · rwa [show i + (c - i) = c by omega] at this
          · by_cases h64 : a < 64
            · rw [Bool.eq_false_iff]
              exact fun hb => hx.none_from (by omega) hlt a h64 ha ((hx a h64).1 hb)
            · exact BitVec.getLsbD_of_ge _ _ (by omega)
        refine done _ _ _ _ W' hg h' hS (by rw [hp]; exact h9') ⟨hM.length, hM.head, ?_⟩
        rw [hp]; exact hM.items
      have hlt : i < c := hx.lt_of_ge (fun a ha => ha.1) (by omega) hge
      -- The end of the turn.
      have next : ∀ g2 f2 m2 S2 W2, Keeps [.rax, .rcx, .r9] g' g2 →
          StateSetup p w (Eq (W2.At o) ⋆ R) g2 m2 B S2 (k + 1) → S2.length = S.length →
          g2.get64 .r9 = o + BitVec.ofNat 64 (8 * (6 + 6 * (pick x (i + 1)).length)) →
          Written B W W2 x (i + 1) → Runs ⟨stateOf s g2 f2 m2, (exe).addrOf (b + 119)⟩ := by
        intro g2 f2 m2 S2 W2 hg2 h2 hS2 h92 hM2
        refine label_step (hQ.code 119 _ rfl) (add_const_step (hQ.code 120 _ rfl)
          (w := p + BitVec.ofNat 64 (8 * (1 + 6 * (i + 1)))) ?_ fun f =>
          add_step (hQ.code 121 _ rfl) (v := 1#64 <<< (i + 1)) ?_ fun f =>
          jump_step _ (hQ.code 122 _ rfl) (hQ.label _ 111 rfl) ?_)
        · rw [hg2 .r8 (by decide), h8']
          refine (add_qwords p (1 + 6 * i) 6).trans ?_
          rw [show 1 + 6 * i + 6 = 1 + 6 * (i + 1) by omega]
        · rw [get64_set64_ne _ _ (by decide), hg2 .rdx (by decide), hdx']
          exact bit_double (by omega)
        · exact ih (i + 1) _ _ _ _ W2 (by omega) hlt (((hg.trans (hg2.mono (by decide))).set
            (by decide) _).set (by decide) _) (h2.keeps (l := [.r8, .rdx]) (by keeps_set)
            (by decide)) hS2 (get64_set64_self _ _ _)
            ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
            ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h92))
            hM2
      refine test_bits_step (hQ.code 114 _ rfl) (reads_reg h15') (reads_reg hdx') fun f hz =>
        jz_step _ (hQ.code 115 _ rfl) (hQ.label _ 119 rfl) hz (fun h0 => ?_) fun h0 => ?_
      · have hp : pick x (i + 1) = pick x i := by
          rw [pick_succ, ite_eq_right fun hb => (hx.test (by omega)).1 h0 ((hx i (by omega)).1 hb),
            List.append_nil]
        refine next _ _ _ _ W' (Keeps.refl _ _) h' hS (by rw [hp]; exact h9')
          ⟨hM.length, hM.head, ?_⟩
        rw [hp]; exact hM.items
      have hbit := (hx i (by omega)).2 (Classical.not_not.1 (mt (hx.test (by omega)).2 h0))
      have hp : pick x (i + 1) = pick x i ++ [i] := by rw [pick_succ, ite_eq_left hbit]
      have hp1 : (pick x (i + 1)).length = (pick x i).length + 1 := by
        rw [hp, List.length_append]; rfl
      have hp8 : (pick x i).length + 1 ≤ 8 := by
        have := length_pick_le x (i + 1) (c - (i + 1))
        rw [show i + 1 + (c - (i + 1)) = c by omega] at this
        omega
      generalize hj : (pick x i).length = j at h9' hp1 hp8
      refine const_step (hQ.code 116 _ rfl) (c := BitVec.ofNat 64 6) rfl (call_state _
        (hQ.code 117 _ rfl) (hC.label _ 0 rfl) (h'.keeps (l := [.rcx]) (by keeps_set) (by decide))
        (by rw [hS]; exact hk) fun m2 S2 h2 hS2 hra2 => ?_)
      have hS2l : S2.length = S.length := hS2.1.trans hS
      have hm2 := h2.mem
      rw [sep_comm_l (Eq (S2.At w))] at hm2
      have hWl := hM.length
      refine copy_exec hC hm2 (a := 1 + 6 * i) (d := 6 + 6 * j) (n := 6) h2.stateLe (by omega)
        h2.stackLength
        ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h8'))
        ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h9'))
        ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (by omega) (by omega)
        h2.rsp (by rw [hS2l]; exact hk) hra2 fun g3 f3 m3 W3 hg3 hsp3 hm3 hcp => ?_
      have hg13 : Keeps [.rax, .rcx] g' g3 :=
        ((((Keeps.refl [.rsp, .rax, .rcx] g').set (r := .rcx) (by decide) _).set (r := .rsp)
          (by decide) _).trans (hg3.mono (by decide))).restore (hsp3.trans h'.rsp.symm)
      rw [sep_comm_l (Eq (W3.At o))] at hm3
      have h3 : StateSetup p w (Eq (W3.At o) ⋆ R) g3 m3 B S2 (k + 1) :=
        ⟨hm3, (hg13 .rdi (by decide)).trans h'.rdi, hsp3, hB, h2.stackLength⟩
      refine add_const_step (hQ.code 118 _ rfl)
        (w := o + BitVec.ofNat 64 (8 * (6 + 6 * (pick x (i + 1)).length))) ?_ fun f => ?_
      · rw [hg13 .r9 (by decide), h9', hp1]
        refine (add_qwords o (6 + 6 * j) 6).trans ?_
        rw [show 6 + 6 * j + 6 = 6 + 6 * (j + 1) by omega]
      refine next _ _ _ _ W3 ((hg13.mono (by decide)).set (by decide) _)
        (h3.keeps (l := [.r9]) (by keeps_set) (by decide)) hS2l (get64_set64_self _ _ _)
        ⟨hcp.length.trans hWl, fun a ha => ?_, fun a ha => ?_⟩
      · rw [hcp.rest a (.inl (by omega))]; exact hM.head a ha
      · by_cases ea : a = j
        · subst ea
          have hget : (pick x (i + 1))[a] = i := by
            simp only [hp]
            rw [List.getElem_append_right (by omega)]
            simp [hj]
          rw [hget]
          unfold itemAt attItem itemAt
          rw [Item.mk.injEq]
          exact ⟨hcp.copied 0 (by omega), hcp.copied 1 (by omega), hcp.copied 2 (by omega),
            hcp.copied 3 (by omega), hcp.copied 4 (by omega), hcp.copied 5 (by omega)⟩
        · have haj : a < (pick x i).length := by omega
          have hget : (pick x (i + 1))[a] = (pick x i)[a] := by
            simp only [hp]
            exact List.getElem_append_left haj
          rw [hget, ← hM.items a haj]
          exact itemAt_congr fun t ht => hcp.rest _ (.inl (by omega))
  exact loop 17 0 _ _ _ _ W rfl (Nat.zero_le c) (Keeps.refl _ g) h rfl hdx h8 h9
    ⟨hW, fun _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩

/-- **The loop that writes the zeros**, from `.LmkBlockZero` to `.LmkBlockDone`: the quadwords from
`i` on. -/
theorem zero_run (hQ : HasAt P (mkBlockCode Δ κ n) b)
    (h : StateSetup p w (Eq (W.At o) ⋆ R) g m B S k) (hW : W.length = 432) {i : Nat} (hi : i ≤ 54)
    (hax : g.get64 .rax = 0#64) (hcx : g.get64 .rcx = o + BitVec.ofNat 64 (8 * 54))
    (h9 : g.get64 .r9 = o + BitVec.ofNat 64 (8 * i))
    (done : ∀ g' f' m' W', Keeps [.r9] g g' → StateSetup p w (Eq (W'.At o) ⋆ R) g' m' B S k →
      W'.length = 432 → (∀ j, j < i → qwordAt W' j = qwordAt W j) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 133)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf (b + 127)⟩ := by
  have inj : ∀ {a : Nat}, a ≤ 54 → (o + BitVec.ofNat 64 (8 * a) = o + BitVec.ofNat 64 (8 * 54) ↔
      a = 54) := fun {a} ha => by
    constructor
    · intro e
      have e' := congrArg (fun z => (z - o).toNat) e
      simp only [BitVec.add_comm o, BitVec.add_sub_cancel] at e'
      rw [toNat_small (by omega), toNat_small (by omega)] at e'
      omega
    · rintro rfl; rfl
  have loop : ∀ d a g' f' m' W', a + d = 54 → i ≤ a → Keeps [.r9] g g' →
      StateSetup p w (Eq (W'.At o) ⋆ R) g' m' B S k → W'.length = 432 →
      g'.get64 .r9 = o + BitVec.ofNat 64 (8 * a) → (∀ j, j < i → qwordAt W' j = qwordAt W j) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 127)⟩ := by
    intro d
    induction d with
    | zero =>
      intro a g' f' m' W' ha _ hg h' hl h9' hs
      refine label_step (hQ.code 127 _ rfl) (compare_step (hQ.code 128 _ rfl) (reads_reg h9')
        (reads_reg ((hg .rcx (by decide)).trans hcx)) fun f hz _ => jz_step _ (hQ.code 129 _ rfl)
        (hQ.label _ 133 rfl) hz (fun _ => done _ _ _ W' hg h' hl hs) fun hne => ?_)
      exact absurd ((inj (by omega)).2 (by omega)) hne
    | succ d ih =>
      intro a g' f' m' W' ha hia hg h' hl h9' hs
      refine label_step (hQ.code 127 _ rfl) (compare_step (hQ.code 128 _ rfl) (reads_reg h9')
        (reads_reg ((hg .rcx (by decide)).trans hcx)) fun f hz _ => jz_step _ (hQ.code 129 _ rfl)
        (hQ.label _ 133 rfl) hz (fun e => ?_) fun _ => ?_)
      · have := (inj (by omega)).1 e; omega
      have hm' := h'.mem
      rw [third_first] at hm'
      refine store_step a (hQ.code 130 _ rfl) hm' (by omega) (by omega)
        ((BitVec.add_zero _).trans h9') ((hg .rax (by decide)).trans hax) fun m2 hm2 =>
        add_const_step (hQ.code 131 _ rfl) (w := o + BitVec.ofNat 64 (8 * (a + 1)))
          (by rw [h9']; exact add_qwords o a 1) fun f =>
        jump_step _ (hQ.code 132 _ rfl) (hQ.label _ 127 rfl) ?_
      rw [← third_first] at hm2
      refine ih (a + 1) _ _ _ _ (by omega) (by omega) (hg.set (by decide) _)
        (StateSetup.keeps (l := [.r9]) { h' with mem := hm2 } (by keeps_set) (by decide))
        ((length_setQword _ (by omega)).trans hl) (get64_set64_self _ _ _) fun j hj => ?_
      rw [qwordAt_setQword_ne _ (by omega) (by omega)]; exact hs j hj
  exact loop (54 - i) i _ _ _ W (by omega) (Nat.le_refl i) (Keeps.refl _ g) h hW h9 fun _ _ => rfl

end

end GoldilocksAsm
