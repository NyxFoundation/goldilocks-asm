module

public import GoldilocksAsm.NodeOnTick.Executable
public import GoldilocksAsm.OnBlock.ExecutableSpec
public import GoldilocksAsm.Common.ConcreteState.NodeAbstraction
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.Duties

/-! # The attestation duty of the FG on abstract values agrees with the abstract specification

`attestValue` (`NodeOnTick/Executable.lean`) computes the attestation duty of the FG on the abstract
value of a concrete state with all its parts. This file proves `attestValue_absValue`: for a value
whose part of `Σ` is in the abstraction relation with a store and whose heights of the record are in
the abstraction relation with a record, the function rejects exactly in the cases it names, the
attestation it returns is the one `Store.attest` returns, and the heights of the value it returns
are in the abstraction relation with the record `Store.attest` returns.

A record in the abstraction relation with the heights of a concrete state is the record those
heights stand for (`AbsRecord.eq`), `FG.Record.createAtt` does not read `fin` of a chain state
(`createAtt_same`), and writing an attestation into the heights is `FG.Record.recordAtt`
(`AbsRecord.recordAtt`). Nothing here depends on the machine. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-! ## The record the heights stand for -/

/-- A record in the abstraction relation with the heights `l` is the record `l` stands for. -/
theorem AbsRecord.eq {l : List RecordItem} {Λ : FG.Record} (h : AbsRecord l Λ) :
    Λ = recordOfItems l := by
  have key : ∀ j, Λ.target j = (recordOfItems l).target j ∧
      Λ.timeout j = (recordOfItems l).timeout j ∧ Λ.lock j = (recordOfItems l).lock j := by
    intro j
    show _ = (l.find? _).bind _ ∧ _ = ((l.find? _).map _).getD ∅ ∧ _ = (l.find? _).bind _
    cases hf : l.find? (fun it => decide (it.height = j)) with
    | none =>
      have hn : ∀ it ∈ l, it.height ≠ j := fun it hit e =>
        List.find?_eq_none.1 hf it hit (decide_eq_true e)
      obtain ⟨a, b, c⟩ := h.absent j hn
      exact ⟨a, c, b⟩
    | some it =>
      have hd := List.find?_some hf
      have hh : it.height = j := of_decide_eq_true hd
      obtain ⟨a, b, c⟩ := h.held it (List.mem_of_find?_eq_some hf)
      rw [hh] at a b c
      exact ⟨a, c, b⟩
  obtain ⟨tg, tm, lk⟩ := Λ
  have h1 : tg = (recordOfItems l).target := funext fun j => (key j).1
  have h2 : tm = (recordOfItems l).timeout := funext fun j => (key j).2.1
  have h3 : lk = (recordOfItems l).lock := funext fun j => (key j).2.2
  subst h1 h2 h3
  rfl

/-- `FG.Record.createAtt` does not read `fin` of the chain state of the entry. -/
theorem createAtt_same {n : Nat} (Λ : FG.Record) (self : Fin n) {σ τ : FG.ChainState n}
    (h : SameChain σ τ) : Λ.createAtt self τ = Λ.createAtt self σ := by
  rw [← h.1]
  rfl

/-- The record `FG.Record.createAtt` returns is the record with the attestation recorded. -/
theorem createAtt_record {n : Nat} {Λ Λ' : FG.Record} {self : Fin n} {σ : FG.ChainState n}
    {a : FG.Att n} (h : Λ.createAtt self σ = some (a, Λ')) : Λ' = Λ.recordAtt a := by
  unfold FG.Record.createAtt at h
  split at h
  · exact nomatch h
  · cases h
    rfl

/-! ## Writing into the heights -/

/-- **Writing at a height keeps the abstraction relation of the record**, when the record changes
at that height alone, and there as `f` changes an item with what the record has at the height. -/
theorem AbsRecord.update {l : List RecordItem} {Λ Λ' : FG.Record} (h : AbsRecord l Λ) (j : Nat)
    (f : RecordItem → RecordItem) (hf : ∀ it, (f it).height = it.height)
    (hother : ∀ i, i ≠ j →
      Λ'.target i = Λ.target i ∧ Λ'.lock i = Λ.lock i ∧ Λ'.timeout i = Λ.timeout i)
    (hj : ∀ it : RecordItem, it.height = j → Λ.target j = it.target → Λ.lock j = it.lock →
      Λ.timeout j = it.timeouts.toFinset →
      Λ'.target j = (f it).target ∧ Λ'.lock j = (f it).lock ∧
        Λ'.timeout j = (f it).timeouts.toFinset) :
    AbsRecord (recordUpdate l j f) Λ' := by
  unfold recordUpdate
  by_cases c : l.any (fun it => decide (it.height = j)) = true
  · rw [ite_eq_left c]
    constructor
    · intro it' hit'
      obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hit'
      obtain ⟨a, b, c'⟩ := h.held it hit
      by_cases e : it.height = j
      · rw [ite_eq_left e, hf it, e]
        rw [e] at a b c'
        exact hj it e a b c'
      · rw [ite_eq_right e]
        obtain ⟨x, y, z⟩ := hother _ e
        rw [x, y, z]
        exact ⟨a, b, c'⟩
    · intro i hi
      have hij : i ≠ j := by
        rintro rfl
        obtain ⟨it, hit, hd⟩ := List.any_eq_true.1 c
        have e : it.height = i := of_decide_eq_true hd
        exact hi (if it.height = i then f it else it) (List.mem_map.2 ⟨it, hit, rfl⟩)
          (by rw [ite_eq_left e, hf, e])
      obtain ⟨x, y, z⟩ := hother i hij
      rw [x, y, z]
      refine h.absent i fun it hit e => ?_
      have e' : ¬ it.height = j := by rw [e]; exact hij
      exact hi (if it.height = j then f it else it) (List.mem_map.2 ⟨it, hit, rfl⟩)
        (by rw [ite_eq_right e']; exact e)
  · rw [ite_eq_right c]
    have hno : ∀ it ∈ l, it.height ≠ j := fun it hit e =>
      c (List.any_eq_true.2 ⟨it, hit, decide_eq_true e⟩)
    obtain ⟨a0, b0, c0⟩ := h.absent j hno
    constructor
    · intro it hit
      rcases List.mem_append.1 hit with hit | hit
      · obtain ⟨a, b, c'⟩ := h.held it hit
        obtain ⟨x, y, z⟩ := hother _ (hno it hit)
        rw [x, y, z]
        exact ⟨a, b, c'⟩
      · rw [List.mem_singleton.1 hit, hf]
        exact hj ⟨j, none, none, []⟩ rfl a0 b0 (c0.trans List.toFinset_nil.symm)
    · intro i hi
      have hij : i ≠ j := fun e =>
        hi _ (List.mem_append_right _ List.mem_cons_self) (by rw [hf]; exact e.symm)
      obtain ⟨x, y, z⟩ := hother i hij
      rw [x, y, z]
      exact h.absent i fun it hit => hi it (List.mem_append_left _ hit)

/-- **Recording an attestation keeps the abstraction relation of the record**: the heights with
the attestation recorded are in the relation with the record `FG.Record.recordAtt` gives. -/
theorem AbsRecord.recordAtt {n : Nat} {l : List RecordItem} {Λ : FG.Record} (h : AbsRecord l Λ)
    (a : FG.Att n) : AbsRecord (recordAttValue l a) (Λ.recordAtt a) := by
  obtain ⟨val, hh, T, τ, fin⟩ := a
  -- The height pair.
  have h1 : AbsRecord
      (recordUpdate l hh fun it =>
        if τ = true then { it with timeouts := it.timeouts ++ [T] }
        else if it.target = none then { it with target := some T } else it)
      ⟨if (!τ) = true ∧ Λ.target hh = none then Function.update Λ.target hh (some T)
          else Λ.target,
        if τ = true then Function.update Λ.timeout hh (insert T (Λ.timeout hh)) else Λ.timeout,
        Λ.lock⟩ := by
    refine h.update hh _ (fun it => ?_) (fun i hi => ⟨?_, rfl, ?_⟩) (fun it e ht hl hto => ?_)
    · split
      · rfl
      · split <;> rfl
    · show (if (!τ) = true ∧ Λ.target hh = none then Function.update Λ.target hh (some T)
        else Λ.target) i = Λ.target i
      split
      · exact Function.update_of_ne hi _ _
      · rfl
    · show (if τ = true then Function.update Λ.timeout hh (insert T (Λ.timeout hh))
        else Λ.timeout) i = Λ.timeout i
      split
      · exact Function.update_of_ne hi _ _
      · rfl
    · dsimp only
      cases τ with
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, false_and, ↓reduceIte, Function.update_self]
        refine ⟨ht, hl, ?_⟩
        rw [hto]
        ext x
        simp only [Finset.mem_insert, List.mem_toFinset, List.mem_append, List.mem_singleton]
        exact or_comm
      | false =>
        simp only [Bool.not_false, Bool.false_eq_true, true_and, ↓reduceIte]
        by_cases c : it.target = none
        · rw [ite_eq_left (ht.trans c), ite_eq_left c, Function.update_self]
          exact ⟨rfl, hl, hto⟩
        · rw [ite_eq_right (fun hc => c (ht.symm.trans hc)), ite_eq_right c]
          exact ⟨ht, hl, hto⟩
  -- The finality pair.
  cases fin with
  | none => exact h1
  | some p =>
    refine h1.update p.1 _ (fun _ => rfl) (fun i hi => ⟨rfl, ?_, rfl⟩)
      (fun it e ht hl hto => ⟨ht, ?_, hto⟩)
    · exact Function.update_of_ne hi _ _
    · exact Function.update_self _ _ _

/-! ## The blocks of a value and of a store -/

/-- The first block of a value with a root: there is none exactly when the store has no block at the
root; and when there is one, the store has a block at the root, and the chain state of the block of
the value is that of the store at the root, as far as a concrete state keeps it. -/
theorem find_block {P : Params} {ACP : Type} {v : AbsValue P.n} {st : Store P ACP}
    (hv : AbsD v st) (r : Nat) :
    (v.blocks.find? (fun e => e.1 == r) = none ∧ st.blocks r = none) ∨
      ∃ e, v.blocks.find? (fun e => e.1 == r) = some e ∧ st.blocks r ≠ none ∧
        SameChain e.2.2 (st.σ r) := by
  cases hf : v.blocks.find? (fun e => e.1 == r) with
  | none =>
    refine .inl ⟨rfl, ?_⟩
    cases hb : st.blocks r with
    | none => rfl
    | some X =>
      obtain ⟨e, he, her⟩ := (mem_tree v r).1 ((hv.2.1.1 r).1 (by rw [hb]; rfl))
      exact absurd (beq_iff_eq.2 her) (List.find?_eq_none.1 hf e he)
  | some e =>
    have he := List.mem_of_find?_eq_some hf
    have hbeq := List.find?_some hf
    have her : e.1 = r := beq_iff_eq.1 hbeq
    refine .inr ⟨e, rfl, fun hb => ?_, her ▸ hv.2.2.1 e he⟩
    have hs := (hv.2.1.1 r).2 ((mem_tree v r).2 ⟨e, he, her⟩)
    rw [hb] at hs
    exact nomatch hs

/-! ## The function agrees with `Store.attest` -/

/-- **The attestation duty of the FG on abstract values agrees with `Store.attest`.** For a value
`v` whose part of `Σ` is in the abstraction relation with a store `st` and whose heights of the
record are in the abstraction relation with a record `Λ`, every validator `self` and every block
`C`: `attestValue` at the root of `C` rejects exactly when the store has no block at that root, or
none at `Th` of its chain state at that root, or `Store.attest` returns an attestation and, with it
recorded, the heights of the value are more than `recordCapacity`, or the attestation is a timeout
and its height has more roots of timeouts than `timeoutCapacity`; and when it returns a value and an
attestation, the value is `v` with other heights of the record, which are in the abstraction
relation with the record `Store.attest` returns (`Λ` when it returns none), and the attestation is
the one `Store.attest` returns, none when it returns none. -/
theorem attestValue_absValue {P : Params} {ACP : Type} (v : AbsNodeValue P.n) (st : Store P ACP)
    (Λ : FG.Record) (self : Fin P.n) (C : NodeBlock P ACP) (hv : AbsD v.sigma st)
    (hR : AbsRecord v.record Λ) :
    (attestValue v self C.root = none ↔
      st.blocks C.root = none ∨ st.blocks (st.σ C.root).Th = none ∨
        ∃ a Λ', st.attest Λ self C = some (a, Λ') ∧
          (recordCapacity < (recordAttValue v.record a).length ∨
            (a.timeout = true ∧ ∃ it ∈ recordAttValue v.record a,
              it.height = a.h ∧ timeoutCapacity < it.timeouts.length))) ∧
      ∀ v' r, attestValue v self C.root = some (v', r) →
        ∃ l', v' = { v with record := l' } ∧
          AbsRecord l' (match st.attest Λ self C with
            | none => Λ
            | some x => x.2) ∧
          r = (st.attest Λ self C).map Prod.fst := by
  unfold attestValue
  rcases find_block hv C.root with ⟨hf, hb⟩ | ⟨e, hf, hb, hs⟩
  · rw [hf]
    exact ⟨⟨fun _ => .inl hb, fun _ => rfl⟩, fun v' r h => nomatch h⟩
  rw [hf]
  dsimp only
  have hTh : (st.σ C.root).Th = e.2.2.Th := (congrArg FG.ChainState.Th hs.1).symm
  rcases find_block hv e.2.2.Th with ⟨hf2, hb2⟩ | ⟨en, hf2, hb2, hs2⟩
  · rw [hf2]
    exact ⟨⟨fun _ => .inr (.inl (by rw [hTh]; exact hb2)), fun _ => rfl⟩,
      fun v' r h => nomatch h⟩
  rw [hf2]
  dsimp only
  have hcre : st.attest Λ self C = (recordOfItems v.record).createAtt self en.2.2 := by
    show Λ.createAtt self (st.σ (st.σ C.root).Th) = _
    rw [hTh, createAtt_same _ _ hs2, ← hR.eq]
  rw [hcre]
  rw [← hTh] at hb2
  cases hc : (recordOfItems v.record).createAtt self en.2.2 with
  | none =>
    refine ⟨⟨fun h => (nomatch h), fun h => ?_⟩, fun v' r h => ?_⟩
    · rcases h with h | h | ⟨a, Λ', h, -⟩
      · exact absurd h hb
      · exact absurd h hb2
      · exact nomatch h
    · cases h
      exact ⟨v.record, rfl, hR, rfl⟩
  | some x =>
    obtain ⟨a, Λ'⟩ := x
    dsimp only
    have hR' : AbsRecord (recordAttValue v.record a) Λ' := by
      rw [createAtt_record hc, ← hR.eq]
      exact hR.recordAtt a
    by_cases hcap : (recordAttValue v.record a).length ≤ recordCapacity ∧
        (a.timeout = true → ∀ it ∈ recordAttValue v.record a, it.height = a.h →
          it.timeouts.length ≤ timeoutCapacity)
    · rw [ite_eq_left hcap]
      refine ⟨⟨fun h => (nomatch h), fun h => ?_⟩, fun v' r h => ?_⟩
      · rcases h with h | h | ⟨a1, Λ1, h, hcap'⟩
        · exact absurd h hb
        · exact absurd h hb2
        · cases h
          rcases hcap' with h | ⟨ht, it, hit, hh, hlt⟩
          · exact absurd hcap.1 (by omega)
          · exact absurd (hcap.2 ht it hit hh) (by omega)
      · cases h
        exact ⟨_, rfl, hR', rfl⟩
    · rw [ite_eq_right hcap]
      refine ⟨⟨fun _ => .inr (.inr ⟨a, Λ', rfl, ?_⟩), fun _ => rfl⟩, fun v' r h => nomatch h⟩
      by_cases hl : (recordAttValue v.record a).length ≤ recordCapacity
      · by_cases ht : a.timeout = true
        · refine .inr ⟨ht, Classical.byContradiction fun hne => hcap ⟨hl, fun _ it hit hh =>
            Nat.le_of_not_lt fun hlt => hne ⟨it, hit, hh, hlt⟩⟩⟩
        · exact absurd ⟨hl, fun h => absurd h ht⟩ hcap
      · exact .inl (by omega)

end GoldilocksAsm
