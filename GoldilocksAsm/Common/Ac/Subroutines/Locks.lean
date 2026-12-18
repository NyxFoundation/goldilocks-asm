module

public import GoldilocksAsm.Common.Ac.Subroutines.Blocks
public import GoldilocksAsm.Common.ConcreteState.Node
import GoldilocksAsm.Common.Ac.BasicSpec

/-! # The subroutines that read the locks

The execution of `.LlockLoad`, `.LlockSet` and `.Lanchor` (`Common/Ac/Program.lean`) in kraken's
semantics, in any program that has them. `LockTable` says which locks a lock table holds; the set of
the blocks the live locks are on and the anchor are read with `liveLocksValue` and `anchorValue`
(`Common/Ac/Basic.lean`). Nothing in this file defines how an instruction executes. -/

public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks
open Kraken (WellFormedLayout)
open Std.ExtHashMap

/-! ## What the subroutines compute -/

/-- The lock table in `T` holds the locks of the list, in this order. -/
structure LockTable (T : List UInt8) (L : List AC.Lock) : Prop where
  length : 9464 ≤ T.length
  count : (qwordAt T 1110).toNat = L.length
  block : ∀ i (h : i < L.length), (qwordAt T (1111 + 4 * i)).toNat = L[i].block
  slot : ∀ i (h : i < L.length), (qwordAt T (1112 + 4 * i)).toNat = L[i].slot
  fast : ∀ i (h : i < L.length), qwordAt T (1113 + 4 * i) = if L[i].fast then 1#64 else 0#64
  expiry : ∀ i (h : i < L.length), (qwordAt T (1114 + 4 * i)).toNat = L[i].expiry

/-- The lock table depends on its own quadwords alone. -/
theorem LockTable.same {T T' : List UInt8} {L : List AC.Lock} (h : LockTable T L)
    (hl : T'.length = T.length) (e : ∀ j, 1110 ≤ j → qwordAt T' j = qwordAt T j) :
    LockTable T' L :=
  ⟨by rw [hl]; exact h.length, by rw [e _ (by omega)]; exact h.count,
    fun i hi => by rw [e _ (by omega)]; exact h.block i hi,
    fun i hi => by rw [e _ (by omega)]; exact h.slot i hi,
    fun i hi => by rw [e _ (by omega)]; exact h.fast i hi,
    fun i hi => by rw [e _ (by omega)]; exact h.expiry i hi⟩

/-- The lock table depends on the quadwords of its eighteen locks alone. -/
theorem LockTable.window {T T' : List UInt8} {L : List AC.Lock} (h : LockTable T L)
    (hLl : L.length ≤ 18) (hl : T'.length = T.length)
    (e : ∀ j, 1110 ≤ j → j < 1183 → qwordAt T' j = qwordAt T j) : LockTable T' L :=
  ⟨by rw [hl]; exact h.length, by rw [e _ (by omega) (by omega)]; exact h.count,
    fun i hi => by rw [e _ (by omega) (by omega)]; exact h.block i hi,
    fun i hi => by rw [e _ (by omega) (by omega)]; exact h.slot i hi,
    fun i hi => by rw [e _ (by omega) (by omega)]; exact h.fast i hi,
    fun i hi => by rw [e _ (by omega) (by omega)]; exact h.expiry i hi⟩

/-- The live lock a lock gives at the slot `s`, if it is live. -/
@[expose] def liveLock {n : Nat} (v : AbsValue n) (s : Nat) (l : AC.Lock) : Option AC.Lock :=
  if inFrame v l.block = true ∧ s ≤ l.expiry then
    (viableAncestorValue v l.block).map fun x => { l with block := x }
  else none

/-- The lock `l` puts the block at index `a` in the set: it is live, on that block, and, when the
fast locks alone count, it is a fast lock of the slot `s − 2` or later. -/
@[expose] def OnLock (n : Nat) (B : List UInt8) (s : Nat) (fastOnly : Prop) (l : AC.Lock)
    (a : Nat) : Prop :=
  ∃ l', liveLock (absValue n B) s l = some l' ∧ (fastOnly → l'.fast = true ∧ s ≤ l'.slot + 2) ∧
    l'.block = blockRoot B a

/-- The block at index `a` is in the set of the blocks the live locks are on. -/
@[expose] def LockSetAt (n : Nat) (B : List UInt8) (L : List AC.Lock) (s : Nat) (fastOnly : Prop)
    (a : Nat) : Prop := ∃ l ∈ L, OnLock n B s fastOnly l a

theorem lockSetAt_iff {n : Nat} {B : List UInt8} {L : List AC.Lock} {s : Nat} {fastOnly : Prop}
    {a : Nat} : LockSetAt n B L s fastOnly a ↔
      ∃ l ∈ liveLocksValue (absValue n B) L s, (fastOnly → l.fast = true ∧ s ≤ l.slot + 2) ∧
        l.block = blockRoot B a := by
  unfold LockSetAt OnLock liveLocksValue
  constructor
  · rintro ⟨l, hl, l', h1, h2⟩
    exact ⟨l', List.mem_filterMap.2 ⟨l, hl, h1⟩, h2⟩
  · rintro ⟨l', hl', h2⟩
    obtain ⟨l, hl, h1⟩ := List.mem_filterMap.1 hl'
    exact ⟨l, hl, l', h1, h2⟩

/-- `d` is the index of the anchor at the slot `s`, or 16 when the anchor is the root of `F` and no
block has it. -/
@[expose] def IsAnchor (n : Nat) (B : List UInt8) (L : List AC.Lock) (s d : Nat) : Prop :=
  (d < blockCount B ∧ blockRoot B d = anchorValue (absValue n B) L s) ∨
    (d = 16 ∧ anchorValue (absValue n B) L s = rootF B ∧
      ∀ i, i < blockCount B → blockRoot B i ≠ rootF B)

section
variable {n : Nat} {B : List UInt8}

/-- The block a live lock is on is a block of the concrete state. -/
theorem liveLock_block (hw : ParentsFirst (tree B)) {s : Nat} {l l' : AC.Lock}
    (h : liveLock (absValue n B) s l = some l') :
    ∃ a, a < blockCount B ∧ blockRoot B a = l'.block := by
  unfold liveLock at h
  by_cases hc : inFrame (absValue n B) l.block = true ∧ s ≤ l.expiry
  · rw [ite_eq_left hc] at h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    unfold viableAncestorValue at hx
    rw [tree_absValue] at hx
    exact mem_tree_root (anc_mem_left (firstAncestor_some _ _ hw _ _ hx).1)
  · rw [ite_eq_right hc] at h; exact nomatch h

theorem IsDeepest.locks {L : List AC.Lock} {s d : Nat} (hc : blockCount B ≤ 16)
    (hw : ParentsFirst (tree B)) (h : IsDeepest n B (LockSetAt n B L s False) d) :
    deepestValue (absValue n B) ((liveLocksValue (absValue n B) L s).map fun l => l.block) =
      rootOption B d := by
  refine h.value hc fun r => ?_
  rw [List.mem_map]
  constructor
  · rintro ⟨l', hl', rfl⟩
    obtain ⟨l, hl, h1⟩ := List.mem_filterMap.1 hl'
    obtain ⟨a, ha, hr⟩ := liveLock_block hw h1
    exact ⟨a, ha, lockSetAt_iff.2 ⟨l', hl', False.elim, hr.symm⟩, hr⟩
  · rintro ⟨a, ha, hp, rfl⟩
    obtain ⟨l, hl, -, hr⟩ := lockSetAt_iff.1 hp
    exact ⟨l, hl, hr⟩

theorem IsDeepest.fastLocks {L : List AC.Lock} {s d : Nat} (hc : blockCount B ≤ 16)
    (hw : ParentsFirst (tree B)) (h : IsDeepest n B (LockSetAt n B L s True) d) :
    deepestValue (absValue n B) (((liveLocksValue (absValue n B) L s).filter fun l =>
      l.fast && decide (s ≤ l.slot + 2)).map fun l => l.block) = rootOption B d := by
  refine h.value hc fun r => ?_
  rw [List.mem_map]
  constructor
  · rintro ⟨l', hl', rfl⟩
    obtain ⟨hl', hp⟩ := List.mem_filter.1 hl'
    rw [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨l, hl, h1⟩ := List.mem_filterMap.1 hl'
    obtain ⟨a, ha, hr⟩ := liveLock_block hw h1
    exact ⟨a, ha, lockSetAt_iff.2 ⟨l', hl', fun _ => hp, hr.symm⟩, hr⟩
  · rintro ⟨a, ha, hp, rfl⟩
    obtain ⟨l, hl, hf, hr⟩ := lockSetAt_iff.1 hp
    exact ⟨l, List.mem_filter.2 ⟨hl, by rw [Bool.and_eq_true, decide_eq_true_eq]; exact hf trivial⟩,
      hr⟩

/-- The ancestors of the anchor, by its index. -/
theorem IsAnchor.above {L : List AC.Lock} {s d : Nat} (hc : blockCount B ≤ 16)
    (h : IsAnchor n B L s d) {a : Nat} :
    anc (tree B) (blockRoot B a) (anchorValue (absValue n B) L s) = true ↔
      d < blockCount B ∧ AncOf B a d := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · rw [← h2]; exact ⟨fun h => ⟨h1, h⟩, fun h => h.2⟩
  · constructor
    · intro h
      rw [h2] at h
      obtain ⟨i, hi, hr⟩ := mem_tree_root (anc_mem h)
      exact absurd hr (h3 i hi)
    · rintro ⟨h4, -⟩; omega

end

/-! ## The execution -/

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {b bi bv bd bl : Nat}
  {s : MachineData} {f : StatusFlags} {p q w : BitVec 64} {R : Mem 64 → Prop} {g : Reg64s}
  {m : Mem 64} {B T S : List UInt8} {k : Nat} {ra : Int64}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

private theorem dbl (x : Nat) :
    BitVec.ofNat 64 x + BitVec.ofNat 64 x = BitVec.ofNat 64 (2 * x) := by
  rw [← BitVec.ofNat_add]; congr 1; omega

private theorem ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by simp

theorem length_lockItems (B : List UInt8) : (lockItems B).length = (qwordAt B 788794).toNat := by
  unfold lockItems; rw [List.length_map, List.length_range]; rfl

theorem getElem_lockItems (B : List UInt8) {i : Nat} (h : i < (lockItems B).length) :
    (lockItems B)[i] =
      { block := (qwordAt B (788795 + 4 * i)).toNat, slot := (qwordAt B (788796 + 4 * i)).toNat
        fast := decide (qwordAt B (788797 + 4 * i) ≠ 0#64)
        expiry := (qwordAt B (788798 + 4 * i)).toNat } := by
  simp only [lockItems, List.getElem_map, List.getElem_range]
  show AC.Lock.mk (qwordAt B (788795 + 4 * i)).toNat (qwordAt B (788795 + 4 * i + 1)).toNat
    (decide (qwordAt B (788795 + 4 * i + 2) ≠ 0#64)) (qwordAt B (788795 + 4 * i + 3)).toNat = _
  rw [show 788795 + 4 * i + 1 = 788796 + 4 * i by omega,
    show 788795 + 4 * i + 2 = 788797 + 4 * i by omega,
    show 788795 + 4 * i + 3 = 788798 + 4 * i by omega]

/-- What `.LlockLoad` has copied after `i` locks. -/
private structure Loaded (B T T' : List UInt8) (i : Nat) : Prop where
  length : T'.length = T.length
  count : qwordAt T' 1110 = qwordAt B 788794
  item : ∀ a, a < i → qwordAt T' (1111 + 4 * a) = qwordAt B (788795 + 4 * a) ∧
    qwordAt T' (1112 + 4 * a) = qwordAt B (788796 + 4 * a) ∧
    qwordAt T' (1113 + 4 * a) = (if qwordAt B (788797 + 4 * a) = 0#64 then 0#64 else 1#64) ∧
    qwordAt T' (1114 + 4 * a) = qwordAt B (788798 + 4 * a)
  before : ∀ j, j < 1110 → qwordAt T' j = qwordAt T j

/-- **`.LlockLoad`**: the lock table gets the locks of the concrete state. -/
theorem lockLoad_exec (hQ : HasAt P lockLoad b) (h : Setup p q w R g m B T S k)
    (hTl : 9464 ≤ T.length) (hL : (qwordAt B 788794).toNat ≤ 16) (hk : 8 * (k + 1) ≤ S.length)
    (hra : qwordAt S k = ra.toBitVec)
    (done : ∀ g' f' m' T', Keeps [.rax, .rcx, .r8, .rsp] g g' →
      Setup p q w R g' m' B T' S (k + 1) → LockTable T' (lockItems B) →
      T'.length = T.length → (∀ j, j < 1110 → qwordAt T' j = qwordAt T j) →
      Runs ⟨stateOf s g' f' m', ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have hBl := h.stateLength
  generalize hc : (qwordAt B 788794).toNat = c at hL
  have loop : ∀ d i g' f' m' T', i + d = c → Keeps [.rax, .rcx, .r8, .rsp] g g' →
      Setup p q w R g' m' B T' S k → g'.get64 .rax = BitVec.ofNat 64 (4 * c) →
      g'.get64 .rcx = BitVec.ofNat 64 (4 * i) → Loaded B T T' i →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 6)⟩ := by
    intro d
    induction d with
    | zero =>
      intro i g' f' m' T' hi hg h' hax hcx hM
      refine label_step (hQ.code 6 _ rfl) (compare_step (hQ.code 7 _ rfl) (reads_reg hcx)
        (reads_reg hax) fun f _ hcf => jae_step _ (hQ.code 8 _ rfl) (hQ.label _ 23 rfl) hcf
        (fun _ => label_step (hQ.code 23 _ rfl) (return_sub (hQ.code 24 _ rfl) h' hk hra
          fun h'' => ?_)) fun hlt => ?_)
      · have hlen : (lockItems B).length = c := (length_lockItems B).trans hc
        refine done _ _ _ _ (hg.set (by decide) _) h''
          ⟨by rw [hM.length]; exact hTl, by rw [hM.count, hlen, hc], fun a ha => ?_,
          fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩ hM.length hM.before <;>
          obtain ⟨q1, q2, q3, q4⟩ := hM.item a (by omega) <;> rw [getElem_lockItems B ha]
        · rw [q1]
        · rw [q2]
        · rw [q3]
          by_cases e : qwordAt B (788797 + 4 * a) = 0#64
          · simp [e]
          · simp [e]
        · rw [q4]
      · rw [toNat_small (by omega), toNat_small (by omega)] at hlt; omega
    | succ d ih =>
      intro i g' f' m' T' hi hg h' hax hcx hM
      have hTl' := hM.length
      refine label_step (hQ.code 6 _ rfl) (compare_step (hQ.code 7 _ rfl) (reads_reg hcx)
        (reads_reg hax) fun f _ hcf => jae_step _ (hQ.code 8 _ rfl) (hQ.label _ 23 rfl) hcf
        (fun hge => ?_) fun _ => ?_)
      · rw [toNat_small (by omega), toNat_small (by omega)] at hge; omega
      generalize hv1 : qwordAt B (788795 + 4 * i) = v1
      generalize hv2 : qwordAt B (788796 + 4 * i) = v2
      generalize hv4 : qwordAt B (788798 + 4 * i) = v4
      generalize hv3 : (if qwordAt B (788797 + 4 * i) = 0#64 then 0#64 else 1#64) = v3
      -- From the flag of the lock on.
      have rest : ∀ g2 f2 m2, Keeps [.r8] g' g2 → Setup p q w R g2 m2 B
          (setQword (setQword T' (1111 + 4 * i) v1) (1112 + 4 * i) v2) S k → g2.get64 .r8 = v3 →
          Runs ⟨stateOf s g2 f2 m2, (exe).addrOf (b + 17)⟩ := by
        intro g2 f2 m2 hg2 h2 h8
        have hT2l : (setQword (setQword T' (1111 + 4 * i) v1) (1112 + 4 * i) v2).length =
            T'.length := by repeat rw [length_setQword _ (by qword_bound)]
        have hcx2 := (hg2 .rcx (by decide)).trans hcx
        refine label_step (hQ.code 17 _ rfl) (store_index_step (1113 + 4 * i) (hQ.code 18 _ rfl)
          h2.table (by omega) h2.tableLe (addr_index (b := 1113) (i := 4 * i) h2.rsi hcx2 rfl) h8
          fun m3 hm3 => ?_)
        have h3 := h2.setTable hm3 (length_setQword _ (by omega))
        have hT3l := length_setQword (j := 1113 + 4 * i) v3
          (B := setQword (setQword T' (1111 + 4 * i) v1) (1112 + 4 * i) v2) (by omega)
        refine mov_step (hQ.code 19 _ rfl) (reads_index (788798 + 4 * i) h3.mem (by omega)
          h3.stateLe (addr_index (b := 788798) (i := 4 * i) h3.rdi hcx2 rfl) hv4) ?_
        have hg3 : Keeps [.r8] g' (g2.set64 .r8 v4) := hg2.set (by decide) _
        have h83 := get64_set64_self g2 .r8 v4
        have h3 := h3.keeps (l := [.r8]) (g' := g2.set64 .r8 v4) (by keeps_set) (by decide)
        generalize g2.set64 .r8 v4 = g3 at hg3 h83 h3 ⊢
        have hcx3 := (hg3 .rcx (by decide)).trans hcx
        refine store_index_step (1114 + 4 * i) (hQ.code 20 _ rfl)
          h3.table (by omega) h3.tableLe (addr_index (b := 1114) (i := 4 * i) h3.rsi hcx3 rfl) h83
          fun m4 hm4 => add_const_step (hQ.code 21 _ rfl) (w := BitVec.ofNat 64 (4 * (i + 1)))
            (by rw [hcx3]; exact (BitVec.ofNat_add (4 * i) 4).symm) fun f =>
            jump_step _ (hQ.code 22 _ rfl) (hQ.label _ 6 rfl) ?_
        have h4 := h3.setTable hm4 (length_setQword _ (by omega))
        refine ih (i + 1) _ _ _ _ (by omega)
          ((hg.trans (hg3.mono (by decide))).set (by decide) _)
          (h4.keeps (l := [.rcx]) (by keeps_set) (by decide))
          ((hg3 .rax (by decide)).trans hax) rfl
          ⟨by rw [length_setQword _ (by omega), hT3l, hT2l, hTl'], ?_, fun a ha => ?_,
            fun j hj => ?_⟩
        · repeat rw [qwordAt_setQword_ne _ (by qword_bound) (by omega)]
          exact hM.count
        · by_cases ea : a = i
          · subst ea
            rw [hv1, hv2, hv3, hv4]
            refine ⟨?_, ?_, ?_, ?_⟩ <;>
              repeat first
                | rw [qwordAt_setQword_self _ (by qword_bound)]
                | rw [qwordAt_setQword_ne _ (by qword_bound) (by omega)]
          · repeat rw [qwordAt_setQword_ne (i := 1111 + 4 * a) _ (by qword_bound) (by omega)]
            repeat rw [qwordAt_setQword_ne (i := 1112 + 4 * a) _ (by qword_bound) (by omega)]
            repeat rw [qwordAt_setQword_ne (i := 1113 + 4 * a) _ (by qword_bound) (by omega)]
            repeat rw [qwordAt_setQword_ne (i := 1114 + 4 * a) _ (by qword_bound) (by omega)]
            exact hM.item a (by omega)
        · repeat rw [qwordAt_setQword_ne _ (by qword_bound) (by omega)]
          exact hM.before j hj
      refine mov_step (hQ.code 9 _ rfl) (reads_index (788795 + 4 * i) h'.mem (by omega) h'.stateLe
        (addr_index (b := 788795) (i := 4 * i) h'.rdi hcx rfl) hv1) ?_
      have h1 := h'.keeps (l := [.r8]) (g' := g'.set64 .r8 v1) (by keeps_set) (by decide)
      refine store_index_step (1111 + 4 * i) (hQ.code 10 _ rfl) h1.table (by omega) h1.tableLe
        (addr_index (b := 1111) (i := 4 * i) h1.rsi hcx rfl) (get64_set64_self _ _ _)
        fun m1 hm1 => ?_
      have h1 := h1.setTable hm1 (length_setQword _ (by omega))
      refine mov_step (hQ.code 11 _ rfl) (reads_index (788796 + 4 * i) h1.mem (by omega) h1.stateLe
        (addr_index (b := 788796) (i := 4 * i) h1.rdi hcx rfl) hv2) ?_
      have h2 := h1.keeps (l := [.r8]) (g' := (g'.set64 .r8 v1).set64 .r8 v2) (by keeps_set)
        (by decide)
      have hT1l := length_setQword (j := 1111 + 4 * i) v1 (B := T') (by omega)
      refine store_index_step (1112 + 4 * i) (hQ.code 12 _ rfl) h2.table (by omega) h2.tableLe
        (addr_index (b := 1112) (i := 4 * i) h2.rsi hcx rfl) (get64_set64_self _ _ _)
        fun m2 hm2 => ?_
      have h2 := h2.setTable hm2 (length_setQword _ (by omega))
      refine clear_step (hQ.code 13 _ rfl) fun f => compare_step (hQ.code 14 _ rfl)
        (reads_index (788797 + 4 * i) h2.mem (by omega) h2.stateLe
        (addr_index (b := 788797) (i := 4 * i) h2.rdi hcx rfl) rfl) (reads_const (v := 0#64) rfl)
        fun f hz _ => jz_step _ (hQ.code 15 _ rfl) (hQ.label _ 17 rfl) hz (fun e => ?_) fun e => ?_
      · refine rest _ _ _ (by keeps_set) (h2.keeps (l := [.r8]) (by keeps_set) (by decide)) ?_
        rw [← hv3, ite_eq_left e, get64_set64_self]
      · refine const_step (hQ.code 16 _ rfl) (c := 1#64) rfl ?_
        refine rest _ _ _ (by keeps_set) (h2.keeps (l := [.r8]) (by keeps_set) (by decide)) ?_
        rw [← hv3, ite_eq_right e, get64_set64_self]
  refine label_step (hQ.code 0 _ rfl) (mov_step (hQ.code 1 _ rfl) (v := BitVec.ofNat 64 c)
    (reads_mem 788794 h.mem (by omega) h.stateLe (addr_of h.rdi rfl) (by rw [← hc, ofNat_toNat]))
    (store_step 1110 (hQ.code 2 _ rfl) h.table (by omega) h.tableLe (addr_of h.rsi rfl)
      (v := BitVec.ofNat 64 c) rfl fun m1 hm1 => add_step (hQ.code 3 _ rfl)
      (v := BitVec.ofNat 64 (2 * c)) (dbl c) fun f => add_step (hQ.code 4 _ rfl)
      (v := BitVec.ofNat 64 (2 * (2 * c))) (dbl _) fun f =>
      clear_step (hQ.code 5 _ rfl) fun f => ?_))
  have h1 := h.setTable hm1 (length_setQword _ (by omega))
  refine loop c 0 _ _ _ _ (Nat.zero_add c) (by keeps_set)
    (h1.keeps (l := [.rax, .rcx]) (by keeps_set) (by decide))
    (by show BitVec.ofNat 64 (2 * (2 * c)) = _; congr 1; omega) rfl
    ⟨length_setQword _ (by omega), ?_, fun a ha => absurd ha (Nat.not_lt_zero a), fun j hj => ?_⟩
  · rw [qwordAt_setQword_self _ (by omega), ← hc, ofNat_toNat]
  · exact qwordAt_setQword_ne _ (by omega) (by omega)

/-- The index of the block a lock is on, and the blocks it puts in the set. -/
private theorem onLock_iff {n : Nat} (hw : ParentsFirst (tree B)) (hc : blockCount B ≤ 16)
    {σ i d : Nat} {F : Prop} {l : AC.Lock} (he : σ ≤ l.expiry)
    (hF : F → l.fast = true ∧ σ ≤ l.slot + 2)
    (hi : i < blockCount B) (hr : blockRoot B i = l.block) (hf : FrameAt B i)
    (hd : IsNewestTo (fun x => i < blockCount B ∧ AncOf B x i ∧ CandidateAt B x) (blockCount B) d)
    {a : Nat} (ha : a < blockCount B) : OnLock n B σ F l a ↔ a = d := by
  have hd' : IsNewestTo (fun x => AncOf B x i ∧ CandidateAt B x) (blockCount B) d := by
    rcases hd with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact .inl ⟨h1, fun x hx hp => h2 x hx ⟨hi, hp⟩⟩
    · exact .inr ⟨h1, h2.2, fun x hx hp => h3 x hx ⟨hi, hp⟩⟩
  have hv := hd'.value (n := n) hc hw
  unfold OnLock liveLock
  rw [← hr, ite_eq_left ⟨inFrame_iff.2 hf, he⟩, hv]
  unfold rootOption
  by_cases hdc : d < blockCount B
  · rw [ite_eq_left hdc]
    constructor
    · rintro ⟨l', h1, -, h3⟩
      cases h1
      exact (blockRoot_inj' hw hdc ha h3).symm
    · rintro rfl
      exact ⟨_, rfl, hF, rfl⟩
  · rw [ite_eq_right hdc]
    constructor
    · rintro ⟨l', h1, -⟩; exact nomatch h1
    · intro e; omega

/-- A lock that has expired, or whose block is not in the tree of the frame, or that does not
count. -/
private theorem onLock_none {n : Nat} {σ a : Nat} {F : Prop} {l : AC.Lock}
    (h : l.expiry < σ ∨ (F ∧ ¬ (l.fast = true ∧ σ ≤ l.slot + 2)) ∨
      inFrame (absValue n B) l.block ≠ true) : ¬ OnLock n B σ F l a := by
  rintro ⟨l', h1, h2, -⟩
  unfold liveLock at h1
  by_cases hc : inFrame (absValue n B) l.block = true ∧ σ ≤ l.expiry
  · rw [ite_eq_left hc] at h1
    obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 h1
    rcases h with h | ⟨hF, h⟩ | h
    · omega
    · exact h (h2 hF)
    · exact h hc.1
  · rw [ite_eq_right hc] at h1; exact nomatch h1

set_option maxHeartbeats 1000000 in
/-- **`.LlockSet`**: the set of the blocks the live locks are on. -/
theorem lockSet_exec (n : Nat) (hQ : HasAt P lockSet b) (hI : HasAt P blockIndex bi)
    (hV : HasAt P viableAncestor bv) (h : Setup p q w R g m B T S (k + 3)) (hT : IsTable B T)
    (hw : ParentsFirst (tree B)) (hc : blockCount B ≤ 16) {L : List AC.Lock} (hL : LockTable T L)
    (hLl : L.length ≤ 18) {σ : BitVec 64} (hr : g.get64 .rdx = σ) {c : BitVec 64}
    (hrc : g.get64 .rcx = c) (hk : 8 * (k + 4) ≤ S.length) (hra : qwordAt S (k + 3) = ra.toBitVec)
    (done : ∀ g' f' m' S' x, Keeps (.rsp :: lockRegs) g g' → Setup p q w R g' m' B T S' (k + 4) →
      SameAbove (k + 3) S S' → g'.get64 .rax = x →
      BlockSet B x (LockSetAt n B L σ.toNat (c ≠ 0#64)) → Runs ⟨stateOf s g' f' m', ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have hBl := h.stateLength
  have hTl := hL.length
  -- What the loop keeps: the two saved registers are on the stack.
  have loop : ∀ e i g' f' m' S' x, i + e = L.length →
      Keeps (.rsp :: .rbx :: .r12 :: lockRegs) g g' → Setup p q w R g' m' B T S' (k + 1) →
      SameAbove (k + 3) S S' → qwordAt S' (k + 2) = g.get64 .rbx →
      qwordAt S' (k + 1) = g.get64 .r12 → g'.get64 .rbx = σ → g'.get64 .r12 = c →
      g'.get64 .r9 = BitVec.ofNat 64 i → g'.get64 .r10 = x →
      (∀ a, a < 16 → (x.getLsbD a = true ↔ a < blockCount B ∧
        ∃ j, ∃ hj : j < L.length, j < i ∧ OnLock n B σ.toNat (c ≠ 0#64) L[j] a)) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 7)⟩ := by
    intro e
    induction e with
    | zero =>
      intro i g' f' m' S' x hi hg h' hS hs1 hs2 hbx h12 h9 h10 hx
      have hSl : S'.length = S.length := hS.1
      refine label_step (hQ.code 7 _ rfl) (compare_step (hQ.code 8 _ rfl) (reads_reg h9)
        (reads_mem 1110 h'.table (by omega) h'.tableLe (addr_of h'.rsi rfl) rfl) fun f _ hcf =>
        jae_step _ (hQ.code 9 _ rfl) (hQ.label _ 39 rfl) hcf (fun _ => ?_) fun hlt => ?_)
      · refine label_step (hQ.code 39 _ rfl) (const_step (hQ.code 40 _ rfl) (c := 65535#64) rfl
          (and_step (hQ.code 41 _ rfl) (x := 65535#64) (reads_reg (v := x)
            ((get64_set64_ne _ _ (by decide)).trans h10)) (get64_set64_self _ _ _) fun f => ?_))
        have hg1 : Keeps (.rsp :: .rbx :: .r12 :: lockRegs) g
            ((g'.set64 .rax 65535#64).set64 .rax (65535#64 &&& x)) :=
          (hg.set (by decide) _).set (by decide) _
        have h1 := h'.keeps (l := [.rax])
          (g' := (g'.set64 .rax 65535#64).set64 .rax (65535#64 &&& x)) (by keeps_set) (by decide)
        have hax1 := get64_set64_self (g'.set64 .rax 65535#64) .rax (65535#64 &&& x)
        generalize (g'.set64 .rax 65535#64).set64 .rax (65535#64 &&& x) = g1 at hg1 h1 hax1 ⊢
        refine pop_step (hQ.code 42 _ rfl) h1.stack (by omega) h1.stackLength h1.rsp hs2
          (pop_step (hQ.code 43 _ rfl) h1.stack (k := k + 2) (by omega) h1.stackLength rfl hs1 ?_)
        have h2 := ((h1.move (k + 2)).keeps (l := [.r12]) (g' := (g1.set64 .rsp
          (w + BitVec.ofNat 64 (8 * (k + 2)))).set64 .r12 (g.get64 .r12)) (by keeps_set)
          (by decide)).move (k + 3) |>.keeps (l := [.rbx]) (g' := (((g1.set64 .rsp
          (w + BitVec.ofNat 64 (8 * (k + 2)))).set64 .r12 (g.get64 .r12)).set64 .rsp
          (w + BitVec.ofNat 64 (8 * (k + 3)))).set64 .rbx (g.get64 .rbx)) (by keeps_set) (by decide)
        refine return_sub (hQ.code 44 _ rfl) h2 (by omega)
          (by rw [hS.2 _ (Nat.le_refl _)]; exact hra) fun h3 => ?_
        refine done _ _ _ _ (65535#64 &&& x) ?_ h3 hS
          (((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
            ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
              (get64_set64_ne _ _ (by decide)))))).trans hax1) fun a ha => ?_
        · intro r hr'
          by_cases e1 : r = .rbx
          · subst e1
            rw [get64_set64_ne _ _ (by decide), get64_set64_self]
          by_cases e2 : r = .r12
          · subst e2
            rw [get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide),
              get64_set64_ne _ _ (by decide), get64_set64_self]
          have e3 : r ≠ .rsp := fun e => hr' (by rw [e]; exact List.mem_cons_self)
          rw [get64_set64_ne _ _ e3, get64_set64_ne _ _ e1, get64_set64_ne _ _ e3,
            get64_set64_ne _ _ e2, get64_set64_ne _ _ e3]
          refine hg1 r fun hm => ?_
          simp only [List.mem_cons, e1, e2, e3, false_or] at hm
          exact hr' (List.mem_cons_of_mem _ hm)
        · have hmask : ∀ a, a < 64 → ((65535#64).getLsbD a = true ↔ a < 16) := by decide
          rw [BitVec.getLsbD_and, Bool.and_eq_true, hmask a ha]
          constructor
          · rintro ⟨h16, hb⟩
            obtain ⟨h1, j, hj, -, h2⟩ := (hx a h16).1 hb
            exact ⟨h1, L[j], List.getElem_mem hj, h2⟩
          · rintro ⟨h1, l, hl, h2⟩
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl
            exact ⟨by omega, (hx a (by omega)).2 ⟨h1, j, hj, by omega, h2⟩⟩
      · rw [toNat_small (by omega), hL.count] at hlt; omega
    | succ e ih =>
      intro i g' f' m' S' x hi hg h' hS hs1 hs2 hbx h12 h9 h10 hx
      have hSl : S'.length = S.length := hS.1
      have hiL : i < L.length := by omega
      refine label_step (hQ.code 7 _ rfl) (compare_step (hQ.code 8 _ rfl) (reads_reg h9)
        (reads_mem 1110 h'.table (by omega) h'.tableLe (addr_of h'.rsi rfl) rfl) fun f _ hcf =>
        jae_step _ (hQ.code 9 _ rfl) (hQ.label _ 39 rfl) hcf (fun hge => ?_) fun _ => ?_)
      · rw [toNat_small (by omega), hL.count] at hge; omega
      -- The end of the turn.
      have next : ∀ g2 f2 m2 S2 y, Keeps [.rax, .rcx, .rdx, .r8, .r10, .r11] g' g2 →
          Setup p q w R g2 m2 B T S2 (k + 1) → SameAbove (k + 1) S' S2 → g2.get64 .r10 = y →
          (∀ a, a < 16 → (y.getLsbD a = true ↔ x.getLsbD a = true ∨
            (a < blockCount B ∧ OnLock n B σ.toNat (c ≠ 0#64) L[i] a))) →
          Runs ⟨stateOf s g2 f2 m2, (exe).addrOf (b + 36)⟩ := by
        intro g2 f2 m2 S2 y hg2 h2 hS2 h102 hy
        refine label_step (hQ.code 36 _ rfl) (inc_step (hQ.code 37 _ rfl)
          (v := BitVec.ofNat 64 (i + 1))
          (by rw [(hg2 .r9 (by decide)).trans h9]; exact ofNat_succ i) fun f =>
          jump_step _ (hQ.code 38 _ rfl) (hQ.label _ 7 rfl) ?_)
        refine ih (i + 1) _ _ _ _ y (by omega)
          ((hg.trans (hg2.mono (by decide))).set (by decide) _)
          (h2.keeps (l := [.r9]) (by keeps_set) (by decide)) (hS.trans (hS2.mono (by omega)))
          ((hS2.2 _ (by omega)).trans hs1) ((hS2.2 _ (Nat.le_refl _)).trans hs2)
          ((hg2 .rbx (by decide)).trans hbx) ((hg2 .r12 (by decide)).trans h12) rfl h102
          fun a ha => ?_
        rw [hy a ha, hx a ha]
        constructor
        · rintro (⟨h1, j, hj, h2, h3⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, j, hj, by omega, h3⟩
          · exact ⟨h1, i, hiL, by omega, h2⟩
        · rintro ⟨h1, j, hj, h2, h3⟩
          by_cases ej : j = i
          · subst ej; exact .inr ⟨h1, h3⟩
          · exact .inl ⟨h1, j, hj, by omega, h3⟩
      -- The lock does not count.
      have skip : ∀ g2 f2 m2 S2, Keeps [.rax, .rcx, .rdx, .r8, .r11] g' g2 →
          Setup p q w R g2 m2 B T S2 (k + 1) → SameAbove (k + 1) S' S2 →
          (∀ a, ¬ OnLock n B σ.toNat (c ≠ 0#64) L[i] a) →
          Runs ⟨stateOf s g2 f2 m2, (exe).addrOf (b + 36)⟩ := fun g2 f2 m2 S2 hg2 h2 hS2 hno =>
        next _ _ _ _ x (hg2.mono (by decide)) h2 hS2 ((hg2 .r10 (by decide)).trans h10)
          fun a _ => ⟨.inl, fun h => h.resolve_right fun h => hno a h.2⟩
      have hb := hL.block i hiL
      have hsl := hL.slot i hiL
      have hfa := hL.fast i hiL
      have hex := hL.expiry i hiL
      -- The lock counts when it is live.
      have take : ∀ g2 f2, Keeps [.rax, .r11] g' g2 → g2.get64 .r11 = BitVec.ofNat 64 (4 * i) →
          σ.toNat ≤ L[i].expiry → (c ≠ 0#64 → L[i].fast = true ∧ σ.toNat ≤ L[i].slot + 2) →
          Runs ⟨stateOf s g2 f2 m', (exe).addrOf (b + 24)⟩ := by
        intro g2 f2 hg2 h11 hlive hfast
        have h2 := h'.keeps hg2 (by decide)
        generalize hrt : qwordAt T (1111 + 4 * i) = rt at hb
        refine label_step (hQ.code 24 _ rfl) (mov_step (hQ.code 25 _ rfl)
          (reads_index (1111 + 4 * i) h2.table (by omega) h2.tableLe
            (addr_index (b := 1111) (i := 4 * i) h2.rsi h11 rfl) hrt) ?_)
        refine call_blockIndex (hQ.code 26 _ rfl) hI
          (h2.keeps (l := [.rdx]) (by keeps_set) (by decide)) (get64_set64_self _ _ _) hc (by omega)
          fun g3 f3 m3 S3 hg3 h3 hS3 hax3 => ?_
        have hS3l : S3.length = S'.length := hS3.1
        have hle := indexOf_le hc rt
        have hg03 : Keeps [.rax, .rcx, .rdx, .r8, .r11] g' g3 :=
          ((hg2.mono (by decide)).set (r := .rdx) (by decide) _).trans (hg3.mono (by decide))
        refine const_step (hQ.code 27 _ rfl) (c := 1#64) rfl (shlx_step (hQ.code 28 _ rfl)
          (x := 1#64) (k := indexOf B rt) rfl
          ((congrArg BitVec.toNat hax3).trans (toNat_small (by omega))) (by omega)
          (test_bits_step (hQ.code 29 _ rfl) (reads_reg (v := 1#64 <<< indexOf B rt) rfl)
          (reads_mem 17 h3.table (by omega) h3.tableLe (addr_of h3.rsi rfl) rfl) fun f hz =>
          jz_step _ (hQ.code 30 _ rfl) (hQ.label _ 36 rfl) hz (fun h0 => ?_) fun h0 => ?_))
        · have hno := (hT.frame.test' (by omega)).1 h0
          refine skip _ _ _ _ ((hg03.set (by decide) _).set (by decide) _)
            (h3.keeps (l := [.rcx]) (by keeps_set) (by decide)) hS3 fun a =>
            onLock_none (.inr (.inr fun hin => hno ?_))
          rw [← hb] at hin
          unfold inFrame at hin
          rw [tree_absValue] at hin
          exact (anc_index_right hc rt).1 hin
        have hin := Classical.not_not.1 (mt (hT.frame.test' (by omega)).2 h0)
        have hroot : blockRoot B (indexOf B rt) = L[i].block := by
          rw [← hb]
          rcases indexTo_spec B rt (blockCount B) with ⟨h1, -⟩ | ⟨-, h2⟩
          · have : indexOf B rt = 16 := h1
            omega
          · exact congrArg BitVec.toNat h2
        refine mov_step (hQ.code 31 _ rfl) (reads_reg (v := BitVec.ofNat 64 (indexOf B rt)) hax3) ?_
        refine call_viableAncestor (hQ.code 32 _ rfl) hV
          (h3.keeps (l := [.rcx, .rdx]) (by keeps_set) (by decide)) hT hle (get64_set64_self _ _ _)
          hc (by omega) fun g4 f4 m4 S4 d hg4 h4 hS4 hax4 hd => ?_
        have hd16 : d ≤ 16 := by rcases hd with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
        have hg04 : Keeps [.rax, .rcx, .rdx, .r8, .r11] g' g4 :=
          (((hg03.set (r := .rcx) (by decide) _).set (r := .rcx) (by decide) _).set (r := .rdx)
            (by decide) _).trans (hg4.mono (by decide))
        refine const_step (hQ.code 33 _ rfl) (c := 1#64) rfl (shlx_step (hQ.code 34 _ rfl)
          (x := 1#64) (k := d) rfl
          ((congrArg BitVec.toNat hax4).trans (toNat_small (by omega))) (by omega)
          (or_step (hQ.code 35 _ rfl) (x := x) (reads_reg (v := 1#64 <<< d) rfl)
            ((hg04 .r10 (by decide)).trans h10) fun f => ?_))
        refine next _ _ _ _ (x ||| 1#64 <<< d) ((((hg04.mono (by decide)).set (by decide) _).set
          (by decide) _).set (by decide) _) (h4.keeps (l := [.rcx, .r10]) (by keeps_set)
          (by decide)) (hS3.trans hS4) (get64_set64_self _ _ _) fun a ha => ?_
        rw [BitVec.getLsbD_or, Bool.or_eq_true, Bits.one (by omega) a (by omega)]
        refine or_congr_right ⟨fun e => ?_, fun h => ?_⟩
        · have hdc : d < blockCount B := by
            rcases hd with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
          exact ⟨by omega, (onLock_iff hw hc hlive hfast hin.1 hroot hin.2 hd (by omega)).2 e⟩
        · exact (onLock_iff hw hc hlive hfast hin.1 hroot hin.2 hd h.1).1 h.2
      refine mov_step (hQ.code 10 _ rfl) (reads_reg h9) (add_step (hQ.code 11 _ rfl)
        (v := BitVec.ofNat 64 (2 * i)) (dbl i) fun f => add_step (hQ.code 12 _ rfl)
        (v := BitVec.ofNat 64 (2 * (2 * i))) (dbl _) fun f => ?_)
      have hg2 : Keeps [.rax, .r11] g' (((g'.set64 .r11 (BitVec.ofNat 64 i)).set64 .r11
          (BitVec.ofNat 64 (2 * i))).set64 .r11 (BitVec.ofNat 64 (2 * (2 * i)))) := by keeps_set
      have h11 : (((g'.set64 .r11 (BitVec.ofNat 64 i)).set64 .r11
          (BitVec.ofNat 64 (2 * i))).set64 .r11 (BitVec.ofNat 64 (2 * (2 * i)))).get64 .r11 =
          BitVec.ofNat 64 (4 * i) := by rw [get64_set64_self]; congr 1; omega
      generalize ((g'.set64 .r11 (BitVec.ofNat 64 i)).set64 .r11 (BitVec.ofNat 64 (2 * i))).set64
        .r11 (BitVec.ofNat 64 (2 * (2 * i))) = g2 at hg2 h11 ⊢
      have h2 := h'.keeps hg2 (by decide)
      have hbx2 := (hg2 .rbx (by decide)).trans hbx
      have h122 := (hg2 .r12 (by decide)).trans h12
      have hσ := σ.isLt
      refine compare_step (hQ.code 13 _ rfl) (reads_index (1114 + 4 * i) h2.table (by omega)
        h2.tableLe (addr_index (b := 1114) (i := 4 * i) h2.rsi h11 rfl) rfl) (reads_reg hbx2)
        fun f _ hcf => jb_step _ (hQ.code 14 _ rfl) (hQ.label _ 36 rfl) hcf (fun hlt => ?_)
        fun hge => ?_
      · rw [hex] at hlt
        exact skip _ _ _ _ (hg2.mono (by decide)) h2 (SameAbove.refl _ _) fun a =>
          onLock_none (.inl hlt)
      rw [hex] at hge
      refine test_step (hQ.code 15 _ rfl) h122 fun f hz => jz_step _ (hQ.code 16 _ rfl)
        (hQ.label _ 24 rfl) hz (fun h0 => take _ _ hg2 h11 (by omega) fun h => absurd h0 h)
        fun hne => ?_
      refine compare_step (hQ.code 17 _ rfl) (reads_index (1113 + 4 * i) h2.table (by omega)
        h2.tableLe (addr_index (b := 1113) (i := 4 * i) h2.rsi h11 rfl) hfa)
        (reads_const (v := 0#64) rfl) fun f hz _ => jz_step _ (hQ.code 18 _ rfl)
        (hQ.label _ 36 rfl) hz (fun h0 => ?_) fun h0 => ?_
      · refine skip _ _ _ _ (hg2.mono (by decide)) h2 (SameAbove.refl _ _) fun a =>
          onLock_none (.inr (.inl ⟨hne, fun h => ?_⟩))
        rw [h.1] at h0
        exact absurd h0 (by decide)
      have hfast : L[i].fast = true := by
        cases hf : L[i].fast with
        | true => rfl
        | false => rw [hf] at h0; exact absurd rfl h0
      generalize hsv : qwordAt T (1112 + 4 * i) = sv at hsl
      have hsvl := sv.isLt
      have hg3 : ∀ y, Keeps [.rax, .r11] g' ((g2.set64 .rax sv).set64 .rax y) := fun y =>
        (hg2.set (by decide) _).set (by decide) _
      have h113 : ∀ y, ((g2.set64 .rax sv).set64 .rax y).get64 .r11 = BitVec.ofNat 64 (4 * i) :=
        fun y => (get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h11)
      refine mov_step (hQ.code 19 _ rfl) (reads_index (1112 + 4 * i) h2.table (by omega)
        h2.tableLe (addr_index (b := 1112) (i := 4 * i) h2.rsi h11 rfl) hsv)
        (add_flags_step (hQ.code 20 _ rfl) (reads_const (v := 2#64) rfl) (x := sv)
          (get64_set64_self _ _ _) rfl fun f hcf => ?_)
      rw [show (2#64).toNat = 2 from rfl] at hcf
      refine jb_step _ (hQ.code 21 _ rfl) (hQ.label _ 24 rfl) hcf (fun hov => take _ _ (hg3 _)
        (h113 _) (by omega) fun _ => ⟨hfast, by omega⟩) fun hno => ?_
      have hsum : (sv + 2#64).toNat = sv.toNat + 2 := by
        rw [BitVec.toNat_add, show (2#64).toNat = 2 from rfl]; omega
      refine compare_step (hQ.code 22 _ rfl) (reads_reg (v := sv + 2#64) (get64_set64_self _ _ _))
        (reads_reg ((get64_set64_ne _ _ (by decide)).trans
          ((get64_set64_ne _ _ (by decide)).trans hbx2))) fun f _ hcf => jb_step _
        (hQ.code 23 _ rfl) (hQ.label _ 36 rfl) hcf (fun hlt => ?_) fun hge2 => ?_
      · rw [hsum] at hlt
        exact skip _ _ _ _ ((hg3 _).mono (by decide)) (h'.keeps (hg3 _) (by decide))
          (SameAbove.refl _ _) fun a => onLock_none (.inr (.inl ⟨hne, fun h => by omega⟩))
      · rw [hsum] at hge2
        exact take _ _ (hg3 _) (h113 _) (by omega) fun _ => ⟨hfast, by omega⟩
  refine label_step (hQ.code 0 _ rfl) (push_step (hQ.code 1 _ rfl) h.stack (k := k + 2) (by omega)
    h.stackLength h.rsp rfl fun m1 hm1 => ?_)
  have h1 := (h.setStack hm1 (length_setQword _ (by omega))).move (k + 2)
  have hl1 : (setQword S (k + 2) (g.get64 .rbx)).length = S.length := length_setQword _ (by omega)
  refine push_step (hQ.code 2 _ rfl) h1.stack (k := k + 1) (by omega) h1.stackLength h1.rsp
    (v := g.get64 .r12) (get64_set64_ne _ _ (by decide)) fun m2 hm2 => ?_
  have h2 := (h1.setStack hm2 (length_setQword _ (by omega))).move (k + 1)
  refine mov_step (hQ.code 3 _ rfl) (reads_reg (v := σ) ((get64_set64_ne _ _ (by decide)).trans
    ((get64_set64_ne _ _ (by decide)).trans hr))) (mov_step (hQ.code 4 _ rfl) (reads_reg (v := c)
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
    ((get64_set64_ne _ _ (by decide)).trans hrc)))) (clear_step (hQ.code 5 _ rfl) fun f =>
    clear_step (hQ.code 6 _ rfl) fun f => ?_))
  refine loop L.length 0 _ _ _ _ 0#64 (Nat.zero_add _) (by unfold lockRegs; keeps_set)
    (h2.keeps (l := [.rbx, .r12, .r10, .r9]) (by keeps_set) (by decide))
    ((SameAbove.set _ (by omega) (by omega)).trans (SameAbove.set _ (by omega) (by omega)))
    ?_ ?_ rfl rfl rfl rfl fun a _ => ?_
  · rw [qwordAt_setQword_ne _ (by omega) (by omega), qwordAt_setQword_self _ (by omega)]
  · exact qwordAt_setQword_self _ (by omega)
  · constructor
    · intro h; exact absurd h (by simp)
    · rintro ⟨-, j, -, h, -⟩; exact absurd h (Nat.not_lt_zero j)

/-- A call of `.LlockSet`. -/
theorem call_lockSet (n : Nat) {i : Nat}
    (hd : P[i]? = some (callTo ".LlockSet"))
    (hQ : HasAt P lockSet b) (hI : HasAt P blockIndex bi)
    (hV : HasAt P viableAncestor bv) (h : Setup p q w R g m B T S (k + 4)) (hT : IsTable B T)
    (hw : ParentsFirst (tree B)) (hc : blockCount B ≤ 16) {L : List AC.Lock} (hL : LockTable T L)
    (hLl : L.length ≤ 18) {σ : BitVec 64} (hr : g.get64 .rdx = σ) {c : BitVec 64}
    (hrc : g.get64 .rcx = c) (hk : 8 * (k + 4) ≤ S.length)
    (done : ∀ g' f' m' S' x, Keeps lockRegs g g' → Setup p q w R g' m' B T S' (k + 4) →
      SameAbove (k + 4) S S' → g'.get64 .rax = x →
      BlockSet B x (LockSetAt n B L σ.toNat (c ≠ 0#64)) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  call_sub _ hd (hQ.label _ 0 rfl) h hk fun m' S' h' hS hra =>
    lockSet_exec n hQ hI hV h' hT hw hc hL hLl (σ := σ) (c := c)
      ((get64_set64_ne _ _ (by decide)).trans hr) ((get64_set64_ne _ _ (by decide)).trans hrc)
      (by rw [hS.1]; exact hk) hra fun g2 f2 m2 S2 x hg2 h2 hS2 hax hx =>
      done _ _ _ _ x ((((Keeps.refl (.rsp :: lockRegs) g).set (by decide) _).trans hg2).restore
        (h2.rsp.trans h.rsp.symm)) h2 (hS.trans (hS2.mono (Nat.le_succ _))) hax hx

/-- **`.Lanchor`**: the index of the anchor. -/
theorem anchor_exec (n : Nat) (hQ : HasAt P anchor b) (hI : HasAt P blockIndex bi)
    (hV : HasAt P viableAncestor bv) (hD : HasAt P deepest bd) (hS : HasAt P lockSet bl)
    (h : Setup p q w R g m B T S (k + 4)) (hT : IsTable B T)
    (hw : ParentsFirst (tree B)) (hc : blockCount B ≤ 16) {L : List AC.Lock} (hL : LockTable T L)
    (hLl : L.length ≤ 18) {σ : BitVec 64} (hr : g.get64 .rdx = σ)
    (hk : 8 * (k + 5) ≤ S.length) (hra : qwordAt S (k + 4) = ra.toBitVec)
    (done : ∀ g' f' m' S' d, Keeps (.rsp :: lockRegs) g g' → Setup p q w R g' m' B T S' (k + 5) →
      SameAbove (k + 4) S S' → g'.get64 .rax = BitVec.ofNat 64 d → IsAnchor n B L σ.toNat d →
      Runs ⟨stateOf s g' f' m', ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have hBl := h.stateLength
  have finish : ∀ g' f' m' S' d, Keeps lockRegs g g' → Setup p q w R g' m' B T S' (k + 4) →
      SameAbove (k + 4) S S' → g'.get64 .rax = BitVec.ofNat 64 d → IsAnchor n B L σ.toNat d →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 9)⟩ := by
    intro g' f' m' S' d hg h' hS' hax hd
    refine label_step (hQ.code 9 _ rfl) (return_sub (hQ.code 10 _ rfl) h'
      (by rw [hS'.1]; exact hk) (by rw [hS'.2 _ (Nat.le_refl _)]; exact hra) fun h'' => ?_)
    exact done _ _ _ _ d ((hg.mono (by decide)).set (by decide) _) h'' hS'
      ((get64_set64_ne _ _ (by decide)).trans hax) hd
  refine label_step (hQ.code 0 _ rfl) (clear_step (hQ.code 1 _ rfl) fun f => ?_)
  refine call_lockSet n (hQ.code 2 _ rfl) hS hI hV
    (h.keeps (l := [.rcx]) (by keeps_set) (by decide)) hT hw hc hL hLl (σ := σ)
    ((get64_set64_ne _ _ (by decide)).trans hr) (c := 0#64) (get64_set64_self _ _ _) (by omega)
    fun g1 f1 m1 S1 x hg1 h1 hS1 hax1 hx => ?_
  have hS1l := hS1.1
  have e0 : ((0#64 : BitVec 64) ≠ 0#64) = False := by simp
  rw [e0] at hx
  refine mov_step (hQ.code 3 _ rfl) (reads_reg hax1) (call_deepest n (hQ.code 4 _ rfl) hD
    (h1.keeps (l := [.rdx]) (by keeps_set) (by decide)) hT hw hx (get64_set64_self _ _ _) hc
    (by omega) fun g2 f2 m2 S2 d hg2 h2 hS2 hax2 hd => ?_)
  have hS2l := hS2.1
  have hg02 : Keeps lockRegs g g2 :=
    (((Keeps.refl _ g).set (r := .rcx) (by decide) _).trans hg1 |>.set (r := .rdx)
      (by decide) _).trans (hg2.mono (by decide))
  have hval := hd.locks hc hw
  have hd16 : d ≤ 16 := by rcases hd with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  refine compare_step (hQ.code 5 _ rfl) (reads_reg hax2) (reads_const (v := BitVec.ofNat 64 16) rfl)
    fun f hz _ => jnz_step _ (hQ.code 6 _ rfl) (hQ.label _ 9 rfl) hz (fun hne => ?_) fun he => ?_
  · have hdc : d < blockCount B := by
      rcases hd with ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd (by rw [h]) hne
      · exact h
    refine finish _ _ _ _ d hg02 h2 (hS1.trans hS2) hax2 (.inl ⟨hdc, ?_⟩)
    unfold anchorValue
    rw [hval, rootOption, ite_eq_left hdc]; rfl
  · have hd' : d = 16 := by
      have := congrArg BitVec.toNat he
      rwa [toNat_small (by omega), toNat_small (by decide)] at this
    have hav : anchorValue (absValue n B) L σ.toNat = rootF B := by
      unfold anchorValue
      rw [hval, rootOption, ite_eq_right (by omega)]; rfl
    refine mov_step (hQ.code 7 _ rfl) (reads_mem 98 h2.mem (by omega) h2.stateLe
      (addr_of h2.rdi rfl) rfl) (call_blockIndex (hQ.code 8 _ rfl) hI
      (h2.keeps (l := [.rdx]) (by keeps_set) (by decide)) (get64_set64_self _ _ _) hc (by omega)
      fun g3 f3 m3 S3 hg3 h3 hS3 hax3 => ?_)
    refine finish _ _ _ _ _ ((hg02.set (by decide) _).trans (hg3.mono (by decide))) h3
      ((hS1.trans hS2).trans hS3) hax3 ?_
    rcases indexTo_spec B (qwordAt B 98) (blockCount B) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inr ⟨h1, hav, fun i hi e => h2 i hi (BitVec.eq_of_toNat_eq e)⟩
    · exact .inl ⟨h1, by rw [hav]; exact congrArg BitVec.toNat h2⟩

/-- A call of `.Lanchor`. -/
theorem call_anchor (n : Nat) {i : Nat}
    (hd : P[i]? = some (callTo ".Lanchor"))
    (hQ : HasAt P anchor b) (hI : HasAt P blockIndex bi)
    (hV : HasAt P viableAncestor bv) (hD : HasAt P deepest bd) (hS : HasAt P lockSet bl)
    (h : Setup p q w R g m B T S (k + 5)) (hT : IsTable B T)
    (hw : ParentsFirst (tree B)) (hc : blockCount B ≤ 16) {L : List AC.Lock} (hL : LockTable T L)
    (hLl : L.length ≤ 18) {σ : BitVec 64} (hr : g.get64 .rdx = σ) (hk : 8 * (k + 5) ≤ S.length)
    (done : ∀ g' f' m' S' d, Keeps lockRegs g g' → Setup p q w R g' m' B T S' (k + 5) →
      SameAbove (k + 5) S S' → g'.get64 .rax = BitVec.ofNat 64 d → IsAnchor n B L σ.toNat d →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  call_sub _ hd (hQ.label _ 0 rfl) h hk fun m' S' h' hS' hra =>
    anchor_exec n hQ hI hV hD hS h' hT hw hc hL hLl (σ := σ)
      ((get64_set64_ne _ _ (by decide)).trans hr) (by rw [hS'.1]; exact hk) hra
      fun g2 f2 m2 S2 d hg2 h2 hS2 hax hd =>
      done _ _ _ _ d ((((Keeps.refl (.rsp :: lockRegs) g).set (by decide) _).trans hg2).restore
        (h2.rsp.trans h.rsp.symm)) h2 (hS'.trans (hS2.mono (Nat.le_succ _))) hax hd

end

end GoldilocksAsm
