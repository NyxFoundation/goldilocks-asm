module

public import GoldilocksAsm.NodeOnTick.Executable
public import GoldilocksAsm.Common.ConcreteState.SigmaPart

/-! # The attestation duty of the FG, in terms of the heights of the record

What the procedure of the attestation duty decides and writes, without the machine. The procedure
looks for the first item of the record with a height; `heightPair_item`, `permits_item` and the
theorems around them say what `FG.Record.createAtt` returns in terms of that item. It writes into
every item with a height; `recordUpdate_eq` says that `recordUpdate` is a new item, when no item has
the height, and then a change of every item with it. `attestValue_some` and `attestValue_none` put
this together with the room in the record, which the procedure counts (`length_recordAttValue`) and
tests in the items with the height of a timeout (`timeouts_recordAttValue`). Nothing here depends on
the machine. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-! ## The first item with a height -/

/-- Some item of the list has the height `j`. -/
def Has (l : List RecordItem) (j : Nat) : Prop := ∃ it ∈ l, it.height = j

instance (l : List RecordItem) (j : Nat) : Decidable (Has l j) :=
  inferInstanceAs (Decidable (∃ it ∈ l, it.height = j))

/-- The first item of the list with the height `j`. -/
abbrev firstItem (l : List RecordItem) (j : Nat) : Option RecordItem :=
  l.find? fun it => decide (it.height = j)

theorem firstItem_none {l : List RecordItem} {j : Nat} (h : ¬ Has l j) : firstItem l j = none :=
  List.find?_eq_none.2 fun it hit e => h ⟨it, hit, of_decide_eq_true e⟩

theorem has_of_firstItem {l : List RecordItem} {j : Nat} {it : RecordItem}
    (h : firstItem l j = some it) : Has l j :=
  by
  have hd := List.find?_some h
  exact ⟨it, List.mem_of_find?_eq_some h, of_decide_eq_true hd⟩

variable {B : List UInt8}

theorem recordItemAt_eq (i : Nat) : recordItemAt i = 788647 + 8 * i := rfl

/-- The search over the items of a concrete state found none with the height `x`. -/
theorem not_has_of_scan {x : BitVec 64}
    (h : ∀ i, i < (qwordAt B recordAt).toNat → qwordAt B (788647 + 8 * i) ≠ x) :
    ¬ Has (recordItems B) x.toNat := by
  rintro ⟨it, hit, e⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hit
  exact h i (List.mem_range.1 hi) (BitVec.eq_of_toNat_eq e)

/-- The search over the items of a concrete state found the item at the index `m`. -/
theorem firstItem_of_scan {x : BitVec 64} {m : Nat} (hm : m < (qwordAt B recordAt).toNat)
    (hlt : ∀ i, i < m → qwordAt B (788647 + 8 * i) ≠ x) (hx : qwordAt B (788647 + 8 * m) = x) :
    firstItem (recordItems B) x.toNat = some (recordItem B m) := by
  unfold firstItem recordItems
  rw [List.find?_map]
  have : (List.range (qwordAt B recordAt).toNat).find?
      ((fun it : RecordItem => decide (it.height = x.toNat)) ∘ recordItem B) = some m := by
    rw [List.find?_range_eq_some]
    refine ⟨decide_eq_true (congrArg BitVec.toNat hx), List.mem_range.2 hm, fun i hi => ?_⟩
    show (!decide ((recordItem B i).height = x.toNat)) = true
    rw [Bool.not_eq_true', decide_eq_false_iff_not]
    exact fun e => hlt i hi (BitVec.eq_of_toNat_eq e)
  rw [this]
  rfl

/-! ## What the record decides, from the first item -/

section
variable {l : List RecordItem} {j T : Nat}

/-- With no item at the height, a target vote. -/
theorem heightPair_new (h : ¬ Has l j) : (recordOfItems l).heightPair j T = some (j, T, false) := by
  have e := firstItem_none h
  unfold firstItem at e
  simp only [FG.Record.heightPair, recordOfItems, e, Option.bind_none, Option.map_none,
    Option.getD_none, Finset.notMem_empty, ne_eq, not_true_eq_false, false_and, reduceCtorEq,
    or_self, ↓reduceIte]

/-- With an item at the height, its `lock`, its `target` and its timeouts decide. -/
theorem heightPair_item {it : RecordItem} (h : firstItem l j = some it) :
    (recordOfItems l).heightPair j T =
      if it.lock ≠ none ∧ it.lock ≠ some T then none
      else if it.target = some T ∨ T ∈ it.timeouts then none
      else if it.target = none then some (j, T, false)
      else some (j, T, true) := by
  unfold firstItem at h
  simp only [FG.Record.heightPair, recordOfItems, h, Option.bind_some, Option.map_some,
    Option.getD_some, List.mem_toFinset]

/-- With no item at the height, the record permits every finality pair. -/
theorem permits_new (h : ¬ Has l j) : (recordOfItems l).permits j T := by
  have e := firstItem_none h
  unfold firstItem at e
  simp only [FG.Record.permits, recordOfItems, e, Option.bind_none, Option.map_none,
    Option.getD_none, true_or, and_self]

/-- With an item at the height, its `target`, its timeouts and its `lock` decide. -/
theorem permits_item {it : RecordItem} (h : firstItem l j = some it) :
    (recordOfItems l).permits j T ↔
      (it.target = none ∨ it.target = some T) ∧ it.timeouts = [] ∧
        (it.lock = none ∨ it.lock = some T) := by
  unfold firstItem at h
  simp only [FG.Record.permits, recordOfItems, h, Option.bind_some, Option.map_some,
    Option.getD_some, List.toFinset_eq_empty_iff]

end

/-- The finality pair when the previous height of the entry is justified. -/
theorem finalityPair_justified {n : Nat} (Λ : FG.Record) {σ : FG.ChainState n}
    (h : σ.previousHeightJustified) :
    Λ.finalityPair σ = if Λ.permits σ.hj σ.J then some (σ.hj, σ.J) else none := by
  unfold FG.Record.finalityPair
  rw [ite_eq_left h]

/-- The finality pair when it is not, and there is no pending pair. -/
theorem finalityPair_none {n : Nat} (Λ : FG.Record) {σ : FG.ChainState n}
    (h : ¬ σ.previousHeightJustified) (hp : σ.pending = []) : Λ.finalityPair σ = none := by
  unfold FG.Record.finalityPair
  rw [ite_eq_right h, hp]
  rfl

/-- The finality pair when it is not, and there is one pending pair. -/
theorem finalityPair_pending {n : Nat} (Λ : FG.Record) {σ : FG.ChainState n}
    (h : ¬ σ.previousHeightJustified) {j T : Nat} (hp : σ.pending = [(j, T)]) :
    Λ.finalityPair σ = if Λ.permits j T then some (j, T) else none := by
  unfold FG.Record.finalityPair
  rw [ite_eq_right h, hp]
  by_cases c : Λ.permits j T
  · simp only [c, decide_true, List.filter_cons_of_pos, List.filter_nil, List.foldl_cons,
      List.foldl_nil, ↓reduceIte]
  · simp only [c, decide_false, Bool.false_eq_true, not_false_eq_true, List.filter_cons_of_neg,
      List.filter_nil, List.foldl_nil, ↓reduceIte]

/-! ## Writing into the record -/

/-- The list with a new item that has nothing but the height `j`, when no item has it. -/
def withHeight (l : List RecordItem) (j : Nat) : List RecordItem :=
  if Has l j then l else l ++ [⟨j, none, none, []⟩]

/-- **An update at a height**: a new item when no item has the height, and then the change of every
item with it. -/
theorem recordUpdate_eq (l : List RecordItem) (j : Nat) (f : RecordItem → RecordItem) :
    recordUpdate l j f = (withHeight l j).map fun it => if it.height = j then f it else it := by
  unfold recordUpdate withHeight
  have c : (l.any fun it => decide (it.height = j)) = true ↔ Has l j := by
    simp only [List.any_eq_true, decide_eq_true_eq, Has]
  by_cases h : Has l j
  · rw [ite_eq_left (c.2 h), ite_eq_left h]
  · rw [ite_eq_right (mt c.1 h), ite_eq_right h, List.map_append]
    have e : (l.map fun it => if it.height = j then f it else it) = l := by
      conv => rhs; rw [← List.map_id l]
      refine List.map_congr_left fun it hit => ?_
      rw [ite_eq_right fun e => h ⟨it, hit, e⟩]; rfl
    rw [e]
    simp only [List.map_cons, List.map_nil, ↓reduceIte]

theorem length_withHeight (l : List RecordItem) (j : Nat) :
    (withHeight l j).length = l.length + if Has l j then 0 else 1 := by
  unfold withHeight
  by_cases h : Has l j
  · simp only [h, ↓reduceIte, Nat.add_zero]
  · simp only [h, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]

theorem length_recordUpdate (l : List RecordItem) (j : Nat) (f : RecordItem → RecordItem) :
    (recordUpdate l j f).length = l.length + if Has l j then 0 else 1 := by
  rw [recordUpdate_eq, List.length_map, length_withHeight]

/-- The heights after an update. -/
theorem has_recordUpdate {l : List RecordItem} {j : Nat} {f : RecordItem → RecordItem}
    (hf : ∀ it, (f it).height = it.height) (i : Nat) :
    Has (recordUpdate l j f) i ↔ Has l i ∨ i = j := by
  rw [recordUpdate_eq]
  have hmap : Has ((withHeight l j).map fun it => if it.height = j then f it else it) i ↔
      Has (withHeight l j) i := by
    constructor
    · rintro ⟨it', hit', e⟩
      obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hit'
      refine ⟨it, hit, ?_⟩
      rw [← e]
      split
      · rw [hf]
      · rfl
    · rintro ⟨it, hit, e⟩
      refine ⟨_, List.mem_map.2 ⟨it, hit, rfl⟩, ?_⟩
      rw [← e]
      split
      · rw [hf]
      · rfl
  rw [hmap]
  unfold withHeight
  by_cases h : Has l j
  · rw [ite_eq_left h]
    exact ⟨.inl, fun x => x.elim id fun e => e ▸ h⟩
  · rw [ite_eq_right h]
    constructor
    · rintro ⟨it, hit, e⟩
      rcases List.mem_append.1 hit with hit | hit
      · exact .inl ⟨it, hit, e⟩
      · rw [List.mem_singleton.1 hit] at e
        exact .inr e.symm
    · rintro (⟨it, hit, e⟩ | e)
      · exact ⟨it, List.mem_append_left _ hit, e⟩
      · exact ⟨_, List.mem_append_right _ List.mem_cons_self, e.symm⟩

/-- What the height pair `(j, T)` changes in an item with its height: one more root of a timeout
when it is a timeout, and else the `target`, when there is none. -/
def pairItem (T : Nat) (timeout : Bool) (it : RecordItem) : RecordItem :=
  if timeout = true then { it with timeouts := it.timeouts ++ [T] }
  else if it.target = none then { it with target := some T } else it

theorem pairItem_height (T : Nat) (timeout : Bool) (it : RecordItem) :
    (pairItem T timeout it).height = it.height := by
  unfold pairItem
  split
  · rfl
  · split <;> rfl

/-- What the finality pair with the root `T` changes in an item with its height: the `lock`. -/
def lockItem (T : Nat) (it : RecordItem) : RecordItem := { it with lock := some T }

/-- The items with the finality pair, if there is one, recorded. -/
def finUpdate (l : List RecordItem) : Option (Nat × Nat) → List RecordItem
  | some p => recordUpdate l p.1 (lockItem p.2)
  | none => l

/-- The record of an attestation, with the two changes named. -/
theorem recordAttValue_eq {n : Nat} (l : List RecordItem) (a : FG.Att n) :
    recordAttValue l a = finUpdate (recordUpdate l a.h (pairItem a.T a.timeout)) a.fin := by
  unfold recordAttValue
  cases a.fin with
  | none => rfl
  | some p => rfl

/-- The number of new items the finality pair needs after the height `h`. -/
def finRoom (l : List RecordItem) (h : Nat) : Option (Nat × Nat) → Nat
  | some p => if Has l p.1 ∨ p.1 = h then 0 else 1
  | none => 0

/-- **The number of heights after an attestation is recorded.** -/
theorem length_recordAttValue {n : Nat} (l : List RecordItem) (a : FG.Att n) :
    (recordAttValue l a).length =
      l.length + (if Has l a.h then 0 else 1) + finRoom l a.h a.fin := by
  rw [recordAttValue_eq]
  cases a.fin with
  | none => exact length_recordUpdate _ _ _
  | some p =>
    show (recordUpdate _ p.1 _).length = _
    rw [length_recordUpdate, length_recordUpdate]
    have e := has_recordUpdate (l := l) (j := a.h) (pairItem_height a.T a.timeout) p.1
    unfold finRoom
    by_cases c : Has l p.1 ∨ p.1 = a.h
    · simp only [c, e.2 c, ↓reduceIte]
    · simp only [c, mt e.1 c, ↓reduceIte]

private theorem mem_withHeight {l : List RecordItem} {j : Nat} {it : RecordItem}
    (hit : it ∈ withHeight l j) : it ∈ l ∨ it = ⟨j, none, none, []⟩ := by
  unfold withHeight at hit
  split at hit
  · exact .inl hit
  · exact (List.mem_append.1 hit).imp_right List.mem_singleton.1

/-- The number of roots of timeouts a height pair leaves in the items, when there is room for
it. -/
theorem timeouts_recordUpdate {l : List RecordItem} {h T : Nat} {timeout : Bool}
    (hl : ∀ it ∈ l, it.timeouts.length ≤ timeoutCapacity)
    (hr : timeout = true → ∀ it ∈ l, it.height = h → it.timeouts.length < timeoutCapacity) :
    ∀ it ∈ recordUpdate l h (pairItem T timeout), it.timeouts.length ≤ timeoutCapacity := by
  have h2 : timeoutCapacity = 2 := rfl
  intro it' hit'
  rw [recordUpdate_eq] at hit'
  obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hit'
  have hle : it.timeouts.length ≤ timeoutCapacity := by
    rcases mem_withHeight hit with hit | rfl
    · exact hl it hit
    · exact Nat.zero_le _
  by_cases e : it.height = h
  · rw [ite_eq_left e]
    unfold pairItem
    by_cases ht : timeout = true
    · rw [ite_eq_left ht]
      show (it.timeouts ++ [T]).length ≤ _
      rw [List.length_append]
      rcases mem_withHeight hit with hit | rfl
      · exact hr ht it hit e
      · exact (by decide : 0 + 1 ≤ timeoutCapacity)
    · rw [ite_eq_right ht]
      split
      · exact hle
      · exact hle
  · rw [ite_eq_right e]
    exact hle

/-- The number of roots of timeouts an attestation leaves in the items, when there is room for
it. -/
theorem timeouts_recordAttValue {n : Nat} {l : List RecordItem} {a : FG.Att n}
    (hl : ∀ it ∈ l, it.timeouts.length ≤ timeoutCapacity)
    (hr : a.timeout = true → ∀ it ∈ l, it.height = a.h → it.timeouts.length < timeoutCapacity) :
    ∀ it ∈ recordAttValue l a, it.timeouts.length ≤ timeoutCapacity := by
  have h1 := timeouts_recordUpdate (T := a.T) hl hr
  rw [recordAttValue_eq]
  cases a.fin with
  | none => exact h1
  | some p =>
    intro it' hit'
    replace hit' : it' ∈ recordUpdate _ p.1 (lockItem p.2) := hit'
    rw [recordUpdate_eq] at hit'
    obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hit'
    have : it.timeouts.length ≤ timeoutCapacity := by
      rcases mem_withHeight hit with hit | rfl
      · exact h1 it hit
      · exact Nat.zero_le _
    split
    · exact this
    · exact this

/-- An item with the height of a timeout and no room for one more root ends with too many. -/
theorem timeouts_full {n : Nat} {l : List RecordItem} {a : FG.Att n} (ht : a.timeout = true)
    {it : RecordItem} (hit : it ∈ l) (hh : it.height = a.h)
    (hf : timeoutCapacity ≤ it.timeouts.length) :
    ∃ it' ∈ recordAttValue l a, it'.height = a.h ∧ timeoutCapacity < it'.timeouts.length := by
  have hhas : Has l a.h := ⟨it, hit, hh⟩
  have h1 : pairItem a.T a.timeout it ∈ recordUpdate l a.h (pairItem a.T a.timeout) := by
    rw [recordUpdate_eq]
    unfold withHeight
    rw [ite_eq_left hhas]
    exact List.mem_map.2 ⟨it, hit, by rw [ite_eq_left hh]⟩
  have h2 : (pairItem a.T a.timeout it).height = a.h := by rw [pairItem_height, hh]
  have h3 : timeoutCapacity < (pairItem a.T a.timeout it).timeouts.length := by
    unfold pairItem
    rw [ite_eq_left ht]
    show _ < (it.timeouts ++ [a.T]).length
    rw [List.length_append, List.length_singleton]
    omega
  rw [recordAttValue_eq]
  cases a.fin with
  | none => exact ⟨_, h1, h2, h3⟩
  | some p =>
    show ∃ it' ∈ recordUpdate _ p.1 (lockItem p.2), _
    rw [recordUpdate_eq]
    refine ⟨_, List.mem_map.2 ⟨pairItem a.T a.timeout it, ?_, rfl⟩, ?_⟩
    · unfold withHeight
      split
      · exact h1
      · exact List.mem_append_left _ h1
    · split
      · exact ⟨h2, h3⟩
      · exact ⟨h2, h3⟩

/-! ## The whole duty -/

/-- The search over the blocks of a concrete state found none with the root `x`. -/
theorem findBlock_none {n : Nat} {x : BitVec 64}
    (h : ∀ i, i < blockCount B → qwordAt B (102 + 49167 * i) ≠ x) :
    ((absValue n B).blocks.find? fun e => e.1 == x.toNat) = none := by
  rw [List.find?_eq_none]
  intro e he hr
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
  exact h i (List.mem_range.1 hi) (BitVec.eq_of_toNat_eq (eq_of_beq hr))

/-- The search over the blocks of a concrete state found the block at the index `m`. -/
theorem findBlock_some {n : Nat} {x : BitVec 64} {m : Nat} (hm : m < blockCount B)
    (hlt : ∀ i, i < m → qwordAt B (102 + 49167 * i) ≠ x) (hx : qwordAt B (102 + 49167 * m) = x) :
    ((absValue n B).blocks.find? fun e => e.1 == x.toNat) =
      some (blockRoot B m, blockParent B m, blockChain n B m) := by
  show List.find? _ ((List.range (blockCount B)).map _) = _
  rw [List.find?_map]
  have : (List.range (blockCount B)).find?
      ((fun e : Nat × Option Nat × FG.ChainState n => e.1 == x.toNat) ∘ fun i =>
        (blockRoot B i, blockParent B i, blockChain n B i)) = some m := by
    rw [List.find?_range_eq_some]
    refine ⟨beq_iff_eq.2 (congrArg BitVec.toNat hx), List.mem_range.2 hm, fun i hi => ?_⟩
    show (!(blockRoot B i == x.toNat)) = true
    rw [Bool.not_eq_true', beq_eq_false_iff_ne]
    exact fun e => hlt i hi (BitVec.eq_of_toNat_eq e)
  rw [this]
  rfl

/-- What the duty does once it has found the entry: the chain state `σ` of the block whose root is
`Th` of the chain state of the source. -/
def Entry {n : Nat} (B : List UInt8) (src : Nat) (σ : FG.ChainState n) : Prop :=
  ∀ self : Fin n, attestValue (absNodeValue n B) self src =
    match (recordOfItems (recordItems B)).createAtt self σ with
    | none => some (absNodeValue n B, none)
    | some (a, _) =>
      if (recordAttValue (recordItems B) a).length ≤ recordCapacity ∧
          (a.timeout = true → ∀ it ∈ recordAttValue (recordItems B) a, it.height = a.h →
            it.timeouts.length ≤ timeoutCapacity) then
        some ({ absNodeValue n B with record := recordAttValue (recordItems B) a }, some a)
      else none

section
variable {n : Nat} {src : BitVec 64}

/-- With no source the duty rejects. -/
theorem attestValue_no_source (h : ∀ i, i < blockCount B → qwordAt B (102 + 49167 * i) ≠ src)
    (self : Fin n) : attestValue (absNodeValue n B) self src.toNat = none := by
  unfold attestValue
  rw [show ((absNodeValue n B).sigma.blocks.find? fun e => e.1 == src.toNat) = none from
    findBlock_none h]

/-- With a source and no entry the duty rejects. -/
theorem attestValue_no_entry {m : Nat} (hm : m < blockCount B)
    (hlt : ∀ i, i < m → qwordAt B (102 + 49167 * i) ≠ src) (hx : qwordAt B (102 + 49167 * m) = src)
    (h : ∀ i, i < blockCount B → qwordAt B (102 + 49167 * i) ≠ qwordAt B (blockAt m + 6))
    (self : Fin n) : attestValue (absNodeValue n B) self src.toNat = none := by
  unfold attestValue
  rw [show ((absNodeValue n B).sigma.blocks.find? fun e => e.1 == src.toNat) = _ from
    findBlock_some hm hlt hx]
  dsimp only
  rw [show ((absNodeValue n B).sigma.blocks.find? fun e => e.1 == (blockChain n B m).Th) = none from
    findBlock_none h]

/-- With a source and an entry the duty is that of the chain state of the entry. -/
theorem entry_of_scan {m e : Nat} (hm : m < blockCount B)
    (hlt : ∀ i, i < m → qwordAt B (102 + 49167 * i) ≠ src) (hx : qwordAt B (102 + 49167 * m) = src)
    (he : e < blockCount B)
    (hlt' : ∀ i, i < e → qwordAt B (102 + 49167 * i) ≠ qwordAt B (blockAt m + 6))
    (hx' : qwordAt B (102 + 49167 * e) = qwordAt B (blockAt m + 6)) :
    Entry B src.toNat (blockChain n B e) := by
  intro self
  unfold attestValue
  rw [show ((absNodeValue n B).sigma.blocks.find? fun e => e.1 == src.toNat) = _ from
    findBlock_some hm hlt hx]
  dsimp only
  rw [show ((absNodeValue n B).sigma.blocks.find? fun e => e.1 == (blockChain n B m).Th) = _ from
    findBlock_some he hlt' hx']
  rfl

end

section
variable {n src : Nat} {σ : FG.ChainState n}

/-- With no height pair there is no attestation. -/
theorem Entry.abstain (h : Entry B src σ)
    (hp : (recordOfItems (recordItems B)).heightPair σ.h σ.Th = none) (self : Fin n) :
    attestValue (absNodeValue n B) self src = some (absNodeValue n B, none) := by
  rw [h self]
  unfold FG.Record.createAtt
  rw [hp]

/-- The attestation, when there is room for it in the record. -/
theorem Entry.signed (h : Entry B src σ) {timeout : Bool}
    (hp : (recordOfItems (recordItems B)).heightPair σ.h σ.Th = some (σ.h, σ.Th, timeout))
    {fin : Option (Nat × Nat)} (hf : (recordOfItems (recordItems B)).finalityPair σ = fin)
    (self : Fin n)
    (hl : ∀ it ∈ recordItems B, it.timeouts.length ≤ timeoutCapacity)
    (hr : timeout = true → ∀ it ∈ recordItems B, it.height = σ.h →
      it.timeouts.length < timeoutCapacity)
    (hroom : (recordItems B).length + (if Has (recordItems B) σ.h then 0 else 1) +
      finRoom (recordItems B) σ.h fin ≤ recordCapacity) :
    attestValue (absNodeValue n B) self src = some
      ({ absNodeValue n B with
        record := recordAttValue (recordItems B) ⟨self, σ.h, σ.Th, timeout, fin⟩ },
        some ⟨self, σ.h, σ.Th, timeout, fin⟩) := by
  rw [h self]
  unfold FG.Record.createAtt
  rw [hp]
  dsimp only
  rw [hf]
  refine ite_eq_left ⟨?_, fun ht it hit _ => ?_⟩
  · rw [length_recordAttValue]; exact hroom
  · exact timeouts_recordAttValue hl hr it hit

/-- A timeout with no room for its root is rejected. -/
theorem Entry.full (h : Entry B src σ)
    (hp : (recordOfItems (recordItems B)).heightPair σ.h σ.Th = some (σ.h, σ.Th, true))
    (self : Fin n) {it : RecordItem} (hit : it ∈ recordItems B) (hh : it.height = σ.h)
    (hf : timeoutCapacity ≤ it.timeouts.length) :
    attestValue (absNodeValue n B) self src = none := by
  rw [h self]
  unfold FG.Record.createAtt
  rw [hp]
  dsimp only
  refine ite_eq_right fun hc => ?_
  obtain ⟨it', hit', hh', hlt⟩ := timeouts_full
    (a := (⟨self, σ.h, σ.Th, true, (recordOfItems (recordItems B)).finalityPair σ⟩ : FG.Att n))
    rfl hit hh hf
  exact absurd (hc.2 rfl it' hit' hh') (Nat.not_le.2 hlt)

/-- An attestation with no room for its heights is rejected. -/
theorem Entry.noRoom (h : Entry B src σ) {timeout : Bool}
    (hp : (recordOfItems (recordItems B)).heightPair σ.h σ.Th = some (σ.h, σ.Th, timeout))
    {fin : Option (Nat × Nat)} (hf : (recordOfItems (recordItems B)).finalityPair σ = fin)
    (self : Fin n)
    (hroom : recordCapacity < (recordItems B).length +
      (if Has (recordItems B) σ.h then 0 else 1) + finRoom (recordItems B) σ.h fin) :
    attestValue (absNodeValue n B) self src = none := by
  rw [h self]
  unfold FG.Record.createAtt
  rw [hp]
  dsimp only
  rw [hf]
  refine ite_eq_right fun hc => ?_
  have := hc.1
  rw [length_recordAttValue] at this
  exact absurd this (Nat.not_le.2 hroom)

end

end GoldilocksAsm
