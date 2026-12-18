module

public import GoldilocksAsm.Common.Ac.Subroutines.Locks
public import GoldilocksAsm.Common.Ac.Vote
import GoldilocksAsm.Common.Ac.Subroutines.BlockTable
import GoldilocksAsm.OnBlock.ExecutableSpec

/-! # The blocks no lock vetoes

The execution of `.Lunvetoed` (`Common/Ac/Program.lean`) in kraken's semantics, in any program that
has it and the subroutines it calls: it runs from its first directive to the return address on the
stack, writes no memory but the stack, and returns the set of the blocks of the tree of the frame
that the block of the highest live lock does not veto, by the indices of the blocks
(`Common/Ac/Subroutines/Table.lean`). On the abstract value, a block is in the set when
`conflictsValue` (`Common/Ac/Vote.lean`) is false for it (`unvetoed_iff`). Nothing in this file
defines how an instruction executes. -/

public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks
open Kraken (WellFormedLayout)
open Std.ExtHashMap

-- The unifier is not to multiply out the place of a block.
attribute [local irreducible] blockAt

/-- **The set of `.Lunvetoed`, read on the abstract value**: the block at the index `a` is in it
when the highest live lock does not veto it. -/
theorem unvetoed_iff {n : Nat} {B : List UInt8} (hc : blockCount B ≤ 16)
    (hw : ParentsFirst (tree B)) {L : List AC.Lock} {s d a : Nat}
    (h : IsDeepest n B (LockSetAt n B L s False) d) :
    (d = 16 ∨ AncOf B a d ∨ AncOf B d a) ↔
      conflictsValue (absValue n B) L s (blockRoot B a) = false := by
  unfold conflictsValue
  rw [h.locks hc hw, tree_absValue]
  unfold rootOption
  rcases h with ⟨rfl, -⟩ | ⟨hd, -⟩
  · rw [ite_eq_right (by omega)]
    exact ⟨fun _ => rfl, fun _ => .inl rfl⟩
  · rw [ite_eq_left hd]
    show _ ↔ (!(anc (tree B) (blockRoot B a) (blockRoot B d) ||
      anc (tree B) (blockRoot B d) (blockRoot B a))) = false
    rw [Bool.not_eq_false', Bool.or_eq_true]
    exact ⟨fun h => h.resolve_left (by omega), .inr⟩

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {b bi bv bd bl : Nat}
  {s : MachineData} {f : StatusFlags} {p q w : BitVec 64} {R : Mem 64 → Prop} {g : Reg64s}
  {m : Mem 64} {B T S : List UInt8} {k : Nat} {ra : Int64}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

/-- **`.Lunvetoed`**: for the slot in `rdx`, `rax` gets the set of the blocks of the tree of the
frame that are an ancestor of the block at the index `d`, or have it as an ancestor, where `d` is
the index of the deepest block a live lock is on; all the blocks of the tree of the frame when
there is none (`d` is 16). The stack has room for what `.LlockSet` uses below the return address
of the subroutine. -/
theorem unvetoed_exec (n : Nat) (hQ : HasAt P unvetoed b) (hI : HasAt P blockIndex bi)
    (hV : HasAt P viableAncestor bv) (hD : HasAt P deepest bd) (hLS : HasAt P lockSet bl)
    (h : Setup p q w R g m B T S (k + 4)) (hT : IsTable B T) (hw : ParentsFirst (tree B))
    (hc : blockCount B ≤ 16) {L : List AC.Lock} (hL : LockTable T L) (hLl : L.length ≤ 18)
    {σ : BitVec 64} (hr : g.get64 .rdx = σ) (hk : 8 * (k + 5) ≤ S.length)
    (hra : qwordAt S (k + 4) = ra.toBitVec)
    (done : ∀ g' f' m' S' x d, Keeps (.rsp :: lockRegs) g g' →
      Setup p q w R g' m' B T S' (k + 5) → SameAbove (k + 4) S S' → g'.get64 .rax = x →
      IsDeepest n B (LockSetAt n B L σ.toNat False) d →
      BlockSet B x (fun a => FrameAt B a ∧ (d = 16 ∨ AncOf B a d ∨ AncOf B d a)) →
      Runs ⟨stateOf s g' f' m', ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have hTl := h.tableLength
  refine label_step (hQ.code 0 _ rfl) (clear_step (hQ.code 1 _ rfl) fun f0 => ?_)
  refine call_lockSet n (hQ.code 2 _ rfl) hLS hI hV
    (h.keeps (l := [.rcx]) (by keeps_set) (by decide)) hT hw hc hL hLl (σ := σ) (c := 0#64)
    ((get64_set64_ne _ _ (by decide)).trans hr) (get64_set64_self _ _ _) (by omega)
    fun g1 f1 m1 S1 x1 hg1 h1 hS1 hax1 hx1 => ?_
  rw [show ((0#64 : BitVec 64) ≠ 0#64) = False from propext ⟨fun h => h rfl, False.elim⟩] at hx1
  have hS1l : S1.length = S.length := hS1.1
  refine move_step (hQ.code 3 _ rfl) hax1 ?_
  refine call_deepest n (hQ.code 4 _ rfl) hD (k := k + 3)
    (h1.keeps (l := [.rdx]) (by keeps_set) (by decide)) hT hw hx1 (get64_set64_self _ _ _) hc
    (by omega) fun g2 f2 m2 S2 d hg2 h2 hS2 hax2 hd => ?_
  have hS2l : S2.length = S1.length := hS2.1
  have hS02 : SameAbove (k + 4) S S2 := hS1.trans hS2
  have hg02 : Keeps lockRegs g g2 :=
    ((Keeps.trans (by unfold lockRegs; keeps_set) hg1).set (r := .rdx) (by decide) _).trans
      (hg2.mono (by decide))
  have hd16 : d ≤ 16 := by rcases hd with ⟨e, -⟩ | ⟨e, -⟩ <;> omega
  refine move_step (hQ.code 5 _ rfl) hax2 ?_
  refine mov_step (hQ.code 6 _ rfl) (reads_mem 17 h2.table (by omega) h2.tableLe
    (addr_of ((get64_set64_ne _ _ (by decide)).trans h2.rsi) rfl) rfl) ?_
  refine regs_named fun g3 e3 => ?_
  have hg03 : Keeps lockRegs g g3 := by
    rw [e3]
    repeat (refine Keeps.set ?_ (by decide) _)
    exact hg02
  have h3 : Setup p q w R g3 m2 B T S2 (k + 4) := by
    rw [e3]; exact h2.keeps (l := [.rcx, .rax]) (by keeps_set) (by decide)
  have hcx3 : g3.get64 .rcx = BitVec.ofNat 64 d := by rw [e3]; reg_read
  have hax3 : g3.get64 .rax = qwordAt T 17 := by rw [e3]; reg_read
  clear e3
  -- The return.
  have fin : ∀ g' f' x, Keeps lockRegs g g' → Setup p q w R g' m2 B T S2 (k + 4) →
      g'.get64 .rax = x →
      BlockSet B x (fun a => FrameAt B a ∧ (d = 16 ∨ AncOf B a d ∨ AncOf B d a)) →
      Runs ⟨stateOf s g' f' m2, (exe).addrOf (b + 23)⟩ := by
    intro g' f' x hg h' hax hx
    refine label_step (hQ.code 23 _ rfl) (return_sub (hQ.code 24 _ rfl) h' (by omega)
      ((hS02.2 (k + 4) (Nat.le_refl _)).trans hra) fun h'' => ?_)
    exact done _ _ _ _ x d ((hg.mono (by decide)).set (by decide) _) h'' hS02
      ((get64_set64_ne _ _ (by decide)).trans hax) hd hx
  refine cmp_const_step (hQ.code 7 _ rfl) hcx3 (c := BitVec.ofNat 64 16) rfl fun f4 hz _ => ?_
  refine jz_step _ (hQ.code 8 _ rfl) (hQ.label _ 23 rfl) hz (fun he => ?_) fun hne => ?_
  · -- No lock is live: every block of the tree of the frame.
    have hd' : d = 16 := by
      have := congrArg BitVec.toNat he
      rwa [toNat_small (by omega), toNat_small (by decide)] at this
    exact fin _ _ _ hg03 h3 hax3
      (hT.frame.congr fun a _ => ⟨fun h => ⟨h.1, h.2, .inl hd'⟩, fun h => ⟨h.1, h.2.1⟩⟩)
  have hd' : d ≠ 16 := fun e => hne (by rw [e])
  have hdc : d < blockCount B := by rcases hd with ⟨e, -⟩ | ⟨e, -⟩ <;> omega
  refine mov_step (hQ.code 9 _ rfl) (reads_index d h3.table (by omega) h3.tableLe
    (entry_addr h3.rsi hcx3) rfl) ?_
  refine const_step (hQ.code 10 _ rfl) (c := 1#64) rfl ?_
  refine shlx_step (hQ.code 11 _ rfl) (x := 1#64) (k := d) (get64_set64_self _ _ _)
    ((congrArg BitVec.toNat ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans hcx3))).trans (toNat_small (by omega)))
    (by omega) ?_
  refine regs_named fun g5 e5 => ?_
  have hg05 : Keeps lockRegs g g5 := by
    rw [e5]
    repeat (refine Keeps.set ?_ (by decide) _)
    exact hg03
  have h5 : Setup p q w R g5 m2 B T S2 (k + 4) := by
    rw [e5]; exact h3.keeps (l := [.r8, .r9]) (by keeps_set) (by decide)
  have hcx5 : g5.get64 .rcx = BitVec.ofNat 64 d := by rw [e5]; reg_read; exact hcx3
  have hax5 : g5.get64 .rax = qwordAt T 17 := by rw [e5]; reg_read; exact hax3
  have h85 : g5.get64 .r8 = qwordAt T d := by rw [e5]; reg_read
  have h95 : g5.get64 .r9 = 1#64 <<< d := by rw [e5]; reg_read
  clear e5
  -- One block: the set in `r8` gets it when the block at `d` is an ancestor of it.
  have body : ∀ i g' f' y, i < 16 → d ≤ i → Keeps lockRegs g g' →
      Setup p q w R g' m2 B T S2 (k + 4) → g'.get64 .rcx = BitVec.ofNat 64 i →
      g'.get64 .r8 = y → g'.get64 .r9 = 1#64 <<< d → g'.get64 .rax = qwordAt T 17 →
      Bits y (fun a => a < blockCount B ∧ (AncOf B a d ∨ (a < i ∧ AncOf B d a))) →
      (∀ g'' f'' y', Keeps lockRegs g g'' → Setup p q w R g'' m2 B T S2 (k + 4) →
        g''.get64 .rcx = BitVec.ofNat 64 (i + 1) → g''.get64 .r8 = y' →
        g''.get64 .r9 = 1#64 <<< d → g''.get64 .rax = qwordAt T 17 →
        Bits y' (fun a => a < blockCount B ∧ (AncOf B a d ∨ (a < i + 1 ∧ AncOf B d a))) →
        Runs ⟨stateOf s g'' f'' m2, (exe).addrOf (b + 20)⟩) →
      Runs ⟨stateOf s g' f' m2, (exe).addrOf (b + 12)⟩ := by
    intro i g' f' y hi hdi hg h' hcx h8 h9 hax hy cont
    have next : ∀ g'' f'' y', Keeps lockRegs g g'' → Setup p q w R g'' m2 B T S2 (k + 4) →
        g''.get64 .rcx = BitVec.ofNat 64 i → g''.get64 .r8 = y' →
        g''.get64 .r9 = 1#64 <<< d → g''.get64 .rax = qwordAt T 17 →
        Bits y' (fun a => a < blockCount B ∧ (AncOf B a d ∨ (a < i + 1 ∧ AncOf B d a))) →
        Runs ⟨stateOf s g'' f'' m2, (exe).addrOf (b + 18)⟩ := by
      intro g'' f'' y' hg'' h'' hcx'' h8'' h9'' hax'' hy'
      refine label_step (hQ.code 18 _ rfl) (inc_step (hQ.code 19 _ rfl)
        (v := BitVec.ofNat 64 (i + 1)) (by rw [hcx'']; exact ofNat_succ i) fun f => ?_)
      exact cont _ _ y' (hg''.set (by decide) _)
        (h''.keeps (l := [.rcx]) (by keeps_set) (by decide)) (get64_set64_self _ _ _)
        ((get64_set64_ne _ _ (by decide)).trans h8'') ((get64_set64_ne _ _ (by decide)).trans h9'')
        ((get64_set64_ne _ _ (by decide)).trans hax'') hy'
    have hTi := hT.entry i (by omega)
    refine label_step (hQ.code 12 _ rfl) (test_bits_step (hQ.code 13 _ rfl) (reads_reg h9)
      (reads_index i h'.table (by omega) h'.tableLe (entry_addr h'.rsi hcx) rfl) fun f1 hz => ?_)
    refine jz_step _ (hQ.code 14 _ rfl) (hQ.label _ 18 rfl) hz (fun h0 => ?_) fun hne => ?_
    · have hno := (hTi.test' (by omega)).1 h0
      refine next _ _ y hg h' hcx h8 h9 hax (hy.congr fun a _ => ?_)
      constructor
      · rintro ⟨a1, a2⟩
        exact ⟨a1, a2.imp id fun a3 => ⟨by omega, a3.2⟩⟩
      · rintro ⟨a1, a2⟩
        refine ⟨a1, a2.imp id fun a3 => ⟨?_, a3.2⟩⟩
        by_cases e : a = i
        · rw [e] at a1 a3
          exact absurd ⟨hdc, a1, a3.2⟩ hno
        · omega
    · have hin := Classical.not_not.1 (mt (hTi.test' (by omega)).2 hne)
      refine const_step (hQ.code 15 _ rfl) (c := 1#64) rfl ?_
      refine shlx_step (hQ.code 16 _ rfl) (x := 1#64) (k := i) (get64_set64_self _ _ _)
        ((congrArg BitVec.toNat ((get64_set64_ne _ _ (by decide)).trans hcx)).trans
          (toNat_small (by omega))) (by omega) ?_
      refine or_step (hQ.code 17 _ rfl) (reads_reg (v := 1#64 <<< i) (get64_set64_self _ _ _))
        ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h8))
        fun f => ?_
      refine regs_named fun g6 e6 => ?_
      have hg6 : Keeps lockRegs g g6 := by
        rw [e6]
        repeat (refine Keeps.set ?_ (by decide) _)
        exact hg
      have h6 : Setup p q w R g6 m2 B T S2 (k + 4) := by
        rw [e6]; exact h'.keeps (l := [.r10, .r8]) (by keeps_set) (by decide)
      have hcx6 : g6.get64 .rcx = BitVec.ofNat 64 i := by rw [e6]; reg_read; exact hcx
      have h86 : g6.get64 .r8 = y ||| 1#64 <<< i := by rw [e6]; reg_read
      have h96 : g6.get64 .r9 = 1#64 <<< d := by rw [e6]; reg_read; exact h9
      have hax6 : g6.get64 .rax = qwordAt T 17 := by rw [e6]; reg_read; exact hax
      clear e6
      refine next _ _ _ hg6 h6 hcx6 h86 h96 hax6
        ((hy.or (Bits.one (i := i) (by omega))).congr fun a _ => ?_)
      constructor
      · rintro (⟨a1, a2⟩ | e)
        · exact ⟨a1, a2.imp id fun a3 => ⟨by omega, a3.2⟩⟩
        · rw [e]
          exact ⟨hin.2.1, .inr ⟨by omega, hin.2.2⟩⟩
      · rintro ⟨a1, a2⟩
        by_cases e : a = i
        · exact .inr e
        · exact .inl ⟨a1, a2.imp id fun a3 => ⟨by omega, a3.2⟩⟩
  -- The blocks after it, and the end.
  have tail : ∀ e i g' f' y, i + e = 16 → d < i → Keeps lockRegs g g' →
      Setup p q w R g' m2 B T S2 (k + 4) → g'.get64 .rcx = BitVec.ofNat 64 i →
      g'.get64 .r8 = y → g'.get64 .r9 = 1#64 <<< d → g'.get64 .rax = qwordAt T 17 →
      Bits y (fun a => a < blockCount B ∧ (AncOf B a d ∨ (a < i ∧ AncOf B d a))) →
      Runs ⟨stateOf s g' f' m2, (exe).addrOf (b + 20)⟩ := by
    intro e
    induction e with
    | zero =>
      intro i g' f' y hi hdi hg h' hcx h8 h9 hax hy
      refine cmp_const_step (hQ.code 20 _ rfl) hcx (c := BitVec.ofNat 64 16) rfl
        fun f6 _ hcf => ?_
      rw [toNat_small (by omega), toNat_small (by decide)] at hcf
      refine jb_step _ (hQ.code 21 _ rfl) (hQ.label _ 12 rfl) hcf
        (fun hlt => absurd hlt (by omega)) fun _ => ?_
      refine and_step (hQ.code 22 _ rfl) (reads_reg h8) hax fun f7 => ?_
      refine fin _ _ _ (hg.set (by decide) _)
        (h'.keeps (l := [.rax]) (by keeps_set) (by decide)) (get64_set64_self _ _ _)
        ((hT.frame.and hy).congr fun a _ => ?_)
      constructor
      · rintro ⟨⟨a1, a2⟩, -, a3⟩
        exact ⟨a1, a2, .inr (a3.imp id fun a4 => a4.2)⟩
      · rintro ⟨a1, a2, a3⟩
        exact ⟨⟨a1, a2⟩, a1, (a3.resolve_left hd').imp id fun a4 => ⟨by omega, a4⟩⟩
    | succ e ih =>
      intro i g' f' y hi hdi hg h' hcx h8 h9 hax hy
      refine cmp_const_step (hQ.code 20 _ rfl) hcx (c := BitVec.ofNat 64 16) rfl
        fun f6 _ hcf => ?_
      rw [toNat_small (by omega), toNat_small (by decide)] at hcf
      refine jb_step _ (hQ.code 21 _ rfl) (hQ.label _ 12 rfl) hcf (fun _ => ?_)
        fun hge => absurd (show i < 16 by omega) hge
      exact body i _ _ y (by omega) (by omega) hg h' hcx h8 h9 hax hy
        fun g'' f'' y' a1 a2 a3 a4 a5 a6 a7 =>
          ih (i + 1) _ _ y' (by omega) (by omega) a1 a2 a3 a4 a5 a6 a7
  have init : Bits (qwordAt T d)
      (fun a => a < blockCount B ∧ (AncOf B a d ∨ (a < d ∧ AncOf B d a))) :=
    (hT.entry d hd16).congr fun a _ => ⟨fun h => ⟨h.1, .inl h.2.2⟩, fun h =>
      ⟨h.1, hdc, h.2.resolve_right fun a3 => by
        have := AncOf.le hw hdc h.1 a3.2
        omega⟩⟩
  exact body d _ _ _ (by omega) (Nat.le_refl _) hg05 h5 hcx5 h85 h95 hax5 init
    fun g'' f'' y' a1 a2 a3 a4 a5 a6 a7 =>
      tail (15 - d) (d + 1) _ _ y' (by omega) (by omega) a1 a2 a3 a4 a5 a6 a7

/-- A call of `.Lunvetoed`. -/
theorem call_unvetoed (n : Nat) {i : Nat} (hd' : P[i]? = some (callTo ".Lunvetoed"))
    (hQ : HasAt P unvetoed b) (hI : HasAt P blockIndex bi) (hV : HasAt P viableAncestor bv)
    (hD : HasAt P deepest bd) (hLS : HasAt P lockSet bl)
    (h : Setup p q w R g m B T S (k + 5)) (hT : IsTable B T) (hw : ParentsFirst (tree B))
    (hc : blockCount B ≤ 16) {L : List AC.Lock} (hL : LockTable T L) (hLl : L.length ≤ 18)
    {σ : BitVec 64} (hr : g.get64 .rdx = σ) (hk : 8 * (k + 5) ≤ S.length)
    (done : ∀ g' f' m' S' x d, Keeps lockRegs g g' → Setup p q w R g' m' B T S' (k + 5) →
      SameAbove (k + 5) S S' → g'.get64 .rax = x →
      IsDeepest n B (LockSetAt n B L σ.toNat False) d →
      BlockSet B x (fun a => FrameAt B a ∧ (d = 16 ∨ AncOf B a d ∨ AncOf B d a)) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  call_sub _ hd' (hQ.label _ 0 rfl) h hk fun m' S' h' hS hra =>
    unvetoed_exec n hQ hI hV hD hLS h' hT hw hc hL hLl
      ((get64_set64_ne _ _ (by decide)).trans hr) (by rw [hS.1]; exact hk) hra
      fun g2 f2 m2 S2 x d hg2 h2 hS2 hax hd hx =>
      done _ _ _ _ x d ((((Keeps.refl (.rsp :: lockRegs) g).set (by decide) _).trans hg2).restore
        (h2.rsp.trans h.rsp.symm)) h2 (hS.trans (hS2.mono (Nat.le_succ _))) hax hd hx

end

end GoldilocksAsm
