module

public import GoldilocksAsm.Attest.Program
public import GoldilocksAsm.Attest.Correctness.ReadBack
import GoldilocksAsm.Common.Machine.Scan
import GoldilocksAsm.Common.Machine.Walk
public import Kraken.X64.ProcSpec
public import Kraken.X64.SysV

/-! # The execution of the attestation duty of the FG

`attest_exec` runs the program `attestProg n` (`Attest/Program.lean`) in kraken's x86-64 semantics
(`step1`), from its entry to the return address, and says what it leaves (`AttestOutcome`): what
`attestValue` (`NodeOnTick/Executable.lean`) says of the abstract value of the concrete state.
Nothing in this file defines how an instruction executes.

The proof goes one instruction at a time, with the rules of `Common/Machine/Steps.lean`, and from
the end of the program to its start: each theorem runs a part from a label on and uses the ones
before it, so that it speaks of the whole rest of the call. The five searches of the program are
`scan_exec` (`Common/Machine/Scan.lean`), the two loops that write the record are `items_exec`, and
a new item is `newHeight_exec`. What the quadwords read and written mean is in
`Attest/Correctness/Model.lean` and `Attest/Correctness/ReadBack.lean`. -/

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

-- The labels and the directives of the program are found by definitional reduction.
set_option maxRecDepth 100000

/-! ## Addresses -/

/-- The address of the quadword `k` of what a register points to. -/
private theorem at_base {r p : BitVec 64} (h : r = p) (k : Nat) :
    r + BitVec.ofNat 64 (8 * k) = p + BitVec.ofNat 64 (8 * k) := by rw [h]

/-- The address `k` quadwords after the quadword `x`. -/
private theorem at_item {r p : BitVec 64} {x : Nat} (h : r = p + BitVec.ofNat 64 (8 * x))
    (k : Nat) : r + BitVec.ofNat 64 (8 * k) = p + BitVec.ofNat 64 (8 * (x + k)) := by
  rw [h, add_qwords]

/-! ## The parts that any program can have -/

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {p : BitVec 64}
  {R : Mem 64 → Prop}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

/-- **A new item of the record** (`newHeight`). -/
private theorem newHeight_exec {i : Nat} (hP : ∀ k, k < 12 → P[i + k]? = newHeight[k]?)
    {s : MachineData} {g : Reg64s} {f : StatusFlags} {m : Mem 64} {X : List UInt8}
    (hX : X.length = stateBytes) (hdi : g.get64 .rdi = p) (hm : m =⋆ Eq (X.At p) ⋆ R) {c : Nat}
    (hc : (qwordAt X recordAt).toNat = c) (hlt : c < recordCapacity) {x : BitVec 64}
    (hx : g.get64 .r9 = x)
    (h : ∀ a y f m, (m =⋆ Eq ((newHeightState X c x).At p) ⋆ R) →
      Runs ⟨stateOf s ((g.set64 .rax a).set64 .r11 y) f m, (exe).addrOf (i + 12)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  have h1 : recordAt = 788646 := rfl
  have h3 : recordCapacity = 4 := rfl
  have h4 : stateBytes = 6310912 := rfl
  have h5 := recordItemAt_eq c
  have e : qwordAt X recordAt = BitVec.ofNat 64 c := by
    rw [← hc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hy : g.get64 .rdi + (0#64 + qwordAt X recordAt * 8#64 + 0#64) * 8#64 +
      BitVec.ofNat 64 6309176 = p + BitVec.ofNat 64 (8 * recordItemAt c) := by
    rw [hdi, e, h5, BitVec.add_assoc]
    refine congrArg (p + ·) ?_
    have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have l1 := length_setQword (B := X) (j := recordAt) (qwordAt X recordAt + 1#64) (by omega)
  have l2 := length_setQword (j := recordItemAt c) x (by rw [l1]; omega)
  have l3 := length_setQword (j := recordItemAt c + 1) 0#64 (by rw [l2, l1]; omega)
  have l4 := length_setQword (j := recordItemAt c + 2) 0#64 (by rw [l3, l2, l1]; omega)
  have l5 := length_setQword (j := recordItemAt c + 3) 0#64 (by rw [l4, l3, l2, l1]; omega)
  have l6 := length_setQword (j := recordItemAt c + 4) 0#64 (by rw [l5, l4, l3, l2, l1]; omega)
  unfold newHeightState sevenWrites at h
  generalize ha : qwordAt X recordAt = a at *
  generalize h1' : setQword X recordAt (a + 1#64) = X1 at *
  generalize h2' : setQword X1 (recordItemAt c) x = X2 at *
  generalize h3' : setQword X2 (recordItemAt c + 1) 0#64 = X3 at *
  generalize h4' : setQword X3 (recordItemAt c + 2) 0#64 = X4 at *
  generalize h5' : setQword X4 (recordItemAt c + 3) 0#64 = X5 at *
  generalize h6' : setQword X5 (recordItemAt c + 4) 0#64 = X6 at *
  refine clear_step (hP 0 (by decide)) fun f1 => ?_
  refine load_step recordAt (hP 1 (by decide)) hm (by omega) (by omega) (at_base hdi recordAt) ?_
  rw [ha]
  refine lea_index_step (hP 2 (by decide)) (v := 0#64 + a * 8#64 + 0#64) rfl ?_
  refine lea_index_step (hP 3 (by decide)) hy ?_
  refine inc_step (hP 4 (by decide)) (v := a + 1#64) rfl fun f2 => ?_
  refine store_step recordAt (hP 5 (by decide)) hm (by omega) (by omega) (at_base hdi recordAt)
    (v := a + 1#64) rfl fun m1 hm1 => ?_
  rw [h1'] at hm1
  refine store_step (recordItemAt c) (hP 6 (by decide)) hm1 (by omega) (by omega)
    (at_item rfl 0) hx fun m2 hm2 => ?_
  rw [h2'] at hm2
  refine store_const_step (recordItemAt c + 1) (hP 7 (by decide)) hm2 (by omega) (by omega)
    (at_item rfl 1) (c := 0#64) rfl fun m3 hm3 => ?_
  rw [h3'] at hm3
  refine store_const_step (recordItemAt c + 2) (hP 8 (by decide)) hm3 (by omega) (by omega)
    (at_item rfl 2) (c := 0#64) rfl fun m4 hm4 => ?_
  rw [h4'] at hm4
  refine store_const_step (recordItemAt c + 3) (hP 9 (by decide)) hm4 (by omega) (by omega)
    (at_item rfl 3) (c := 0#64) rfl fun m5 hm5 => ?_
  rw [h5'] at hm5
  refine store_const_step (recordItemAt c + 4) (hP 10 (by decide)) hm5 (by omega) (by omega)
    (at_item rfl 4) (c := 0#64) rfl fun m6 hm6 => ?_
  rw [h6'] at hm6
  refine store_const_step (recordItemAt c + 5) (hP 11 (by decide)) hm6 (by omega) (by omega)
    (at_item rfl 5) (c := 0#64) rfl fun m7 hm7 => ?_
  exact h _ _ _ _ hm7

/-- The registers in a loop that writes: `rax`, `rsi` and `r11` have changed. -/
private abbrev loopRegs (g : Reg64s) (a b y : BitVec 64) : Reg64s :=
  ((g.set64 .rax a).set64 .rsi b).set64 .r11 y

/-- The address of the item at the index `k` of the record. -/
private abbrev itemAddr (p : BitVec 64) (k : Nat) : BitVec 64 :=
  p + BitVec.ofNat 64 (8 * recordItemAt k)

/-- **The loop that changes every item with a height.** The items of the concrete state `X` at `p`
are looked at in order; `r11` points to the item and `rsi` counts the items left, both set before
the loop, and `r9` holds the height `x`. When the instructions from `i + 3` on change an item with
the height by `f`, and go on to the end of the turn at `next`, the loop changes every item with the
height by `f`. -/
private theorem items_exec {first i next : Nat} {again nextLabel : String}
    (l0 : P[first]? = some (ins (.mov (.reg .rsi) (.mem (at_ .rdi 6309168)))))
    (l1 : P[first + 1]? = some (ins (.lea .r11 (at_ .rdi 6309176)))) (hi : first + 1 + 1 = i)
    (h0 : P[i]? = some (.label again))
    (h1 : P[i + 1]? = some (ins (.cmp (.mem (at_ .r11 0)) (.reg .r9))))
    (h2 : P[i + 1 + 1]? = some (ins (.jcc .nz nextLabel)))
    (n0 : P[next]? = some (.label nextLabel))
    (n1 : P[next + 1]? = some (ins (.add (.reg .r11) (.imm (.int64 64)))))
    (n2 : P[next + 1 + 1]? = some (ins (.dec (.reg .rsi))))
    (n3 : P[next + 1 + 1 + 1]? = some (ins (.jcc .nz again)))
    (hagain : P.findIdx? (·.isLabel again) = some i)
    (hnext : P.findIdx? (·.isLabel nextLabel) = some next)
    {s : MachineData} {g : Reg64s} {f0 : StatusFlags} {m0 : Mem 64} {X : List UInt8}
    {x : BitVec 64} {f : RecordItem → RecordItem} {c : Nat}
    (hX : X.length = stateBytes) (hc : (qwordAt X recordAt).toNat = c) (hc1 : 1 ≤ c)
    (hcc : c ≤ recordCapacity) (hx : g.get64 .r9 = x)
    (hb : ∀ k, k < c → (recordItem X k).timeouts.length ≤ timeoutCapacity ∧
      ((recordItem X k).height = x.toNat →
        (f (recordItem X k)).timeouts.length ≤ timeoutCapacity))
    (hbody : ∀ k a b Y fl m, k < c → (recordItem X k).height = x.toNat →
      recordItem Y k = recordItem X k → Y.length = stateBytes → (m =⋆ Eq (Y.At p) ⋆ R) →
      (∀ Z a' fl' m', ItemSet Y Z k (f (recordItem X k)) → (m' =⋆ Eq (Z.At p) ⋆ R) →
        Runs ⟨stateOf s (loopRegs g a' b (itemAddr p k)) fl' m', (exe).addrOf next⟩) →
      Runs ⟨stateOf s (loopRegs g a b (itemAddr p k)) fl m, (exe).addrOf (i + 3)⟩)
    (hN : ∀ a b y Y fl m, RecordOnly X Y →
      (recordItems Y = (recordItems X).map fun it => if it.height = x.toNat then f it else it) →
      (m =⋆ Eq (Y.At p) ⋆ R) →
      Runs ⟨stateOf s (loopRegs g a b y) fl m, (exe).addrOf (next + 4)⟩)
    (hdi : g.get64 .rdi = p) (hm : m0 =⋆ Eq (X.At p) ⋆ R) :
    Runs ⟨stateOf s g f0 m0, (exe).addrOf first⟩ := by
  have e1 : recordAt = 788646 := rfl
  have e3 : recordCapacity = 4 := rfl
  have e4 : stateBytes = 6310912 := rfl
  have key : ∀ r k, k + (r + 1) = c → ∀ a b Y fl m, b.toNat = r + 1 → ItemsDone X Y x f k →
      (m =⋆ Eq (Y.At p) ⋆ R) →
      Runs ⟨stateOf s (loopRegs g a b (itemAddr p k)) fl m, (exe).addrOf i⟩ := by
    intro r
    induction r with
    | zero =>
      intro k hkc a b Y fl m hb' hD hm
      have e5 := recordItemAt_eq k
      have hl := hD.1.1
      have hit := hD.item (k := k) (by omega)
      have turn : ∀ Z a' fl' m', ItemsDone X Z x f (k + 1) → (m' =⋆ Eq (Z.At p) ⋆ R) →
          Runs ⟨stateOf s (loopRegs g a' b (itemAddr p k)) fl' m', (exe).addrOf next⟩ := by
        intro Z a' fl' m' hD' hm'
        refine label_step n0 (add_const_step n1 (w := itemAddr p (k + 1)) (at_item rfl 8) fun f1 =>
          dec_step n2 (v := b - 1#64) rfl fun f2 hz => ?_)
        refine jnz_step i n3 hagain hz (fun h => absurd ((count_dec hb').2.2 rfl) h) fun _ => ?_
        refine hN a' (b - 1#64) _ Z f2 m' hD'.1 ?_ hm'
        rw [show k + 1 = (qwordAt X recordAt).toNat by omega] at hD'
        exact hD'.finish
      refine label_step h0 (cmp_mem_step (recordItemAt k) h1 hm (by omega) (by omega)
        (at_item rfl 0) hx fun f1 hz _ => jnz_step next h2 hnext hz (fun hne => ?_) fun he => ?_)
      · exact turn Y a f1 m (hD.pass fun e => hne (BitVec.eq_of_toNat_eq (by
          rw [← e, ← hit]; rfl))) hm
      · have he' : (recordItem X k).height = x.toNat := by rw [← hit, ← he]; rfl
        refine hbody k a b Y f1 m (by omega) he' hit hl hm fun Z a' fl' m' hS hm' =>
          turn Z a' fl' m' (hD.change (by omega) (by omega) he' ?_ hS) hm'
        rw [hc]; exact hb
    | succ r ih =>
      intro k hkc a b Y fl m hb' hD hm
      have e5 := recordItemAt_eq k
      have hl := hD.1.1
      have hit := hD.item (k := k) (by omega)
      have turn : ∀ Z a' fl' m', ItemsDone X Z x f (k + 1) → (m' =⋆ Eq (Z.At p) ⋆ R) →
          Runs ⟨stateOf s (loopRegs g a' b (itemAddr p k)) fl' m', (exe).addrOf next⟩ := by
        intro Z a' fl' m' hD' hm'
        refine label_step n0 (add_const_step n1 (w := itemAddr p (k + 1)) (at_item rfl 8) fun f1 =>
          dec_step n2 (v := b - 1#64) rfl fun f2 hz => ?_)
        refine jnz_step i n3 hagain hz (fun _ => ?_)
          fun h => absurd ((count_dec hb').2.1 h) (Nat.succ_ne_zero r)
        exact ih (k + 1) (by omega) a' (b - 1#64) Z f2 m' (count_dec hb').1 hD' hm'
      refine label_step h0 (cmp_mem_step (recordItemAt k) h1 hm (by omega) (by omega)
        (at_item rfl 0) hx fun f1 hz _ => jnz_step next h2 hnext hz (fun hne => ?_) fun he => ?_)
      · exact turn Y a f1 m (hD.pass fun e => hne (BitVec.eq_of_toNat_eq (by
          rw [← e, ← hit]; rfl))) hm
      · have he' : (recordItem X k).height = x.toNat := by rw [← hit, ← he]; rfl
        refine hbody k a b Y f1 m (by omega) he' hit hl hm fun Z a' fl' m' hS hm' =>
          turn Z a' fl' m' (hD.change (by omega) (by omega) he' ?_ hS) hm'
        rw [hc]; exact hb
  obtain ⟨r, rfl⟩ : ∃ r, c = r + 1 := ⟨c - 1, by omega⟩
  subst hi
  refine load_step recordAt l0 hm (by omega) (by omega) (at_base hdi recordAt) ?_
  refine lea_step l1 (v := itemAddr p 0) (at_base hdi (recordItemAt 0)) ?_
  exact key r 0 (Nat.zero_add _) (g.get64 .rax) (qwordAt X recordAt) X f0 m0 hc
    (ItemsDone.start hX) hm

end

/-! ## The program -/

/-- The registers a part of the procedure leaves as they were at the entry. -/
private def Kept (g0 g : Reg64s) : Prop :=
  g.get64 .rsp = g0.get64 .rsp ∧ g.get64 .rdi = g0.get64 .rdi ∧ g.get64 .rcx = g0.get64 .rcx ∧
    g.rbx = g0.rbx ∧ g.rbp = g0.rbp ∧ g.r12 = g0.r12 ∧ g.r13 = g0.r13 ∧ g.r14 = g0.r14 ∧
    g.r15 = g0.r15

/-- The state at the return address: the guarantees of the calling convention, and contents `X` of
the concrete state and `W` of the attestation output such that `Out` holds of `rax` and them. -/
@[expose] public def Returned (t : MachineData) (ra : Int64) (p q : BitVec 64) (R : Mem 64 → Prop)
    (Out : BitVec 64 → List UInt8 → List UInt8 → Prop) (st : MachineState) : Prop :=
  st.pc = ra ∧ st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8 ∧ st.data.df = t.df ∧
    SavedRegs t st.data ∧ ∃ X W : List UInt8, Out st.data.regs.rax.toBitVec X W ∧
      (st.data.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Eq (X.At p) ⋆ (Eq (W.At q) ⋆ R)))

/-- Memory that holds three things and the rest holds them with the first one third. -/
private theorem third {m : Mem 64} {S X Y R : Mem 64 → Prop} (h : m =⋆ S ⋆ (X ⋆ (Y ⋆ R))) :
    m =⋆ X ⋆ (Y ⋆ (S ⋆ R)) := by
  rw [sep_comm_l Y S R, sep_comm_l X S _]; exact h

/-- And with the third one first. -/
private theorem first {m : Mem 64} {S X Y R : Mem 64 → Prop} (h : m =⋆ X ⋆ (Y ⋆ (S ⋆ R))) :
    m =⋆ S ⋆ (X ⋆ (Y ⋆ R)) := by
  rw [sep_comm_l Y S R, sep_comm_l X S _] at h; exact h

section
variable {n : Nat} [WellFormedLayout (attestProg n)] {t : MachineData} {ra : Int64}
  {p q : BitVec 64} {R : Mem 64 → Prop} {Out : BitVec 64 → List UInt8 → List UInt8 → Prop}
  {g : Reg64s} {f : StatusFlags} {m : Mem 64} {X W : List UInt8}

local notation "exe" => Kraken.Program.toExecutable (attestProg n)
local notation "Runs" => Eventually (step1 exe) (Returned t ra p q R Out)
/-- The memory holds the concrete state, the attestation output and the return address. -/
local notation m " holds " X " and " W =>
  (m =⋆ Eq (List.At X p) ⋆ (Eq (List.At W q) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R)))

private theorem return_exec {i : Nat} (hd : (attestProg n)[i]? = some (ins .ret))
    (hK : Kept t.regs g) (hm : m holds X and W) {v : BitVec 64} (hv : g.get64 .rax = v)
    (hO : Out v X W) : Runs ⟨stateOf t g f m, (exe).addrOf i⟩ := by
  obtain ⟨k1, -, -, k2, k3, k4, k5, k6, k7⟩ := hK
  have hm' := first hm
  refine ret_step hd (ra := ra) (R := Eq (X.At p) ⋆ (Eq (W.At q) ⋆ R)) ?_ ?_
  · rw [k1]; exact hm'
  · refine ⟨rfl, ?_, rfl, ⟨k2, k3, k4, k5, k6, k7⟩, X, W, ?_, hm'⟩
    · show g.get64 .rsp + 8#64 = _
      rw [k1]; rfl
    · show Out (g.get64 .rax) X W
      rw [hv]; exact hO

/-- `.LattestReject`. -/
private theorem reject_exec (hK : Kept t.regs g) (hm : m holds X and W) (hO : Out 0#64 X W) :
    Runs ⟨stateOf t g f m, (exe).addrOf 232⟩ :=
  label_step (l := ".LattestReject") rfl (clear_step (a := .rax) rfl fun _ =>
    return_exec rfl hK hm rfl hO)

/-- `.LattestAbstain`. -/
private theorem abstain_exec (hK : Kept t.regs g) (hm : m holds X and W) (hO : Out 1#64 X W) :
    Runs ⟨stateOf t g f m, (exe).addrOf 229⟩ :=
  label_step (l := ".LattestAbstain") rfl (const_step (r := .rax) rfl (c := 1#64) rfl
    (return_exec rfl hK hm rfl hO))

/-- `.LattestDone`. -/
private theorem done_exec (hK : Kept t.regs g) (hm : m holds X and W) (hO : Out 2#64 X W) :
    Runs ⟨stateOf t g f m, (exe).addrOf 226⟩ :=
  label_step (l := ".LattestDone") rfl (const_step (r := .rax) rfl (c := 2#64) rfl
    (return_exec rfl hK hm rfl hO))

omit [WellFormedLayout (attestProg n)] in
/-- The number of heights of a record that has an item. -/
private theorem count_of_has {j c : Nat} (h : Has (recordItems X) j)
    (hc : (recordItems X).length ≤ c) :
    1 ≤ (qwordAt X recordAt).toNat ∧ (qwordAt X recordAt).toNat ≤ c := by
  have hl : (recordItems X).length = (qwordAt X recordAt).toNat := by
    simp only [recordItems, List.length_map, List.length_range]
  obtain ⟨it, hit, -⟩ := h
  have := List.length_pos_of_mem hit
  omega

omit [WellFormedLayout (attestProg n)] in
/-- The two places of the program with `newHeight`. -/
private theorem newHeight_at {i : Nat} (hi : i = 163 ∨ i = 201) (k : Nat) (hk : k < 12) :
    (attestProg n)[i + k]? = newHeight[k]? := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
    k = 10 ∨ k = 11 := by omega
  rcases hi with rfl | rfl <;>
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

omit [WellFormedLayout (attestProg n)] in
/-- What holds of the items with a new one after them. -/
private theorem new_item {l : List RecordItem} {j : Nat} (hhas : ¬ Has l j)
    (hl : l.length < recordCapacity) (hb : ∀ it ∈ l, it.timeouts.length ≤ timeoutCapacity) :
    l ++ [⟨j, none, none, []⟩] = withHeight l j ∧
    (l ++ [(⟨j, none, none, []⟩ : RecordItem)]).length ≤ recordCapacity ∧
    (∀ it ∈ l ++ [(⟨j, none, none, []⟩ : RecordItem)], it.timeouts.length ≤ timeoutCapacity) ∧
    Has (l ++ [⟨j, none, none, []⟩]) j := by
  refine ⟨by unfold withHeight; rw [ite_eq_right hhas], by rw [List.length_append]; exact hl,
    fun it hit => ?_, ⟨_, List.mem_append_right _ List.mem_cons_self, rfl⟩⟩
  rcases List.mem_append.1 hit with hit | hit
  · exact hb it hit
  · rw [List.mem_singleton.1 hit]; exact Nat.zero_le _

/-- The loop that writes the `lock` of the finality pair (`.LattestLocks`), in a record that has an
item with its height. -/
private theorem locks_exec (hK : Kept t.regs g) (hdi : t.regs.get64 .rdi = p)
    (hcx : t.regs.get64 .rcx = q) (hm : m holds X and W) (hX : X.length = stateBytes)
    (hW : W.length = 48) (hl : (recordItems X).length ≤ recordCapacity)
    (hb : ∀ it ∈ recordItems X, it.timeouts.length ≤ timeoutCapacity)
    (h9 : g.get64 .r9 = qwordAt W 4) (hhas : Has (recordItems X) (qwordAt W 4).toNat)
    (hO : ∀ Y, RecordOnly X Y → (recordItems Y = (recordItems X).map fun it =>
      if it.height = (qwordAt W 4).toNat then lockItem (qwordAt W 5).toNat it else it) →
      Out 2#64 Y W) :
    Runs ⟨stateOf t g f m, (exe).addrOf 213⟩ := by
  have e1 : recordAt = 788646 := rfl
  have e3 : recordCapacity = 4 := rfl
  have e4 : stateBytes = 6310912 := rfl
  obtain ⟨c1, c2⟩ := count_of_has hhas hl
  have hdi' : g.get64 .rdi = p := hK.2.1.trans hdi
  have hcx' : g.get64 .rcx = q := hK.2.2.1.trans hcx
  refine label_step (l := ".LattestLocks") rfl ?_
  refine load_step (r := .r10) (a := .rcx) (d := 40) 5 rfl (swap hm) (by omega) (by omega)
    (at_base hcx' 5) ?_
  refine items_exec (first := 215) (i := 217) (next := 222) (again := ".LattestLockSet")
    (nextLabel := ".LattestLockNext") rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (f := lockItem (qwordAt W 5).toNat) (x := qwordAt W 4) hX rfl c1 c2 h9
    (fun k hk => ?_) (fun k a b Y fl m hk he hit hY hm hcont => ?_)
    (fun a b y Y fl m ho hi hm => ?_) hdi' hm
  · have := hb _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)
    exact ⟨this, fun _ => this⟩
  · have e5 := recordItemAt_eq k
    refine store_const_step (recordItemAt k + 3) rfl hm (by omega) (by omega) (at_item rfl 3)
      (c := 1#64) rfl fun m1 hm1 => ?_
    have l1 := length_setQword (B := Y) (j := recordItemAt k + 3) 1#64 (by omega)
    refine store_step (r := .r10) (recordItemAt k + 4) rfl hm1 (by omega) (by omega)
      (at_item rfl 4) (v := qwordAt W 5) rfl fun m2 hm2 => ?_
    refine hcont _ a fl m2 ?_ hm2
    rw [← hit]
    exact itemSet_lock hY (by omega) (qwordAt W 5)
  · exact done_exec hK hm (hO Y ho hi)

/-- **The record of the finality pair**, after that of the height pair. -/
private theorem fin_exec (hK : Kept t.regs g) (hdi : t.regs.get64 .rdi = p)
    (hcx : t.regs.get64 .rcx = q) (hm : m holds X and W) (hX : X.length = stateBytes)
    (hW : W.length = 48) (hl : (recordItems X).length ≤ recordCapacity)
    (hb : ∀ it ∈ recordItems X, it.timeouts.length ≤ timeoutCapacity) {fin : Option (Nat × Nat)}
    (hfin : (qwordAt W 3 &&& 2#64 = 0#64 ∧ fin = none) ∨
      (qwordAt W 3 &&& 2#64 ≠ 0#64 ∧ fin = some ((qwordAt W 4).toNat, (qwordAt W 5).toNat) ∧
        ((g.get64 .rdx = 0#64 ∧ Has (recordItems X) (qwordAt W 4).toNat) ∨
          (g.get64 .rdx = 1#64 ∧ ¬ Has (recordItems X) (qwordAt W 4).toNat ∧
            (recordItems X).length < recordCapacity))))
    (hO : ∀ Y, RecordOnly X Y → recordItems Y = finUpdate (recordItems X) fin → Out 2#64 Y W) :
    Runs ⟨stateOf t g f m, (exe).addrOf 195⟩ := by
  have e1 : recordAt = 788646 := rfl
  have e4 : stateBytes = 6310912 := rfl
  have hdi' : g.get64 .rdi = p := hK.2.1.trans hdi
  have hcx' : g.get64 .rcx = q := hK.2.2.1.trans hcx
  refine load_step (r := .rax) (a := .rcx) (d := 24) 3 rfl (swap hm) (by omega) (by omega)
    (at_base hcx' 3) ?_
  refine test_const_step (a := .rax) (v := 2) rfl (w := qwordAt W 3) rfl fun f1 hz => ?_
  refine jz_step (l := ".LattestDone") 226 rfl rfl hz (fun h0 => ?_) fun h0 => ?_
  · rcases hfin with ⟨-, rfl⟩ | ⟨h1, -⟩
    · exact done_exec hK hm (hO X (RecordOnly.refl hX) rfl)
    · exact absurd h0 h1
  rcases hfin with ⟨h1, -⟩ | ⟨-, rfl, hcase⟩
  · exact absurd h1 h0
  refine load_step (r := .r9) (a := .rcx) (d := 32) 4 rfl (swap hm) (by omega) (by omega)
    (at_base hcx' 4) ?_
  rcases hcase with ⟨hdx, hhas⟩ | ⟨hdx, hhas, hroom⟩
  · refine test_step (a := .rdx) rfl (v := 0#64) hdx fun f2 hz => ?_
    refine jz_step (l := ".LattestLocks") 213 rfl rfl hz (fun _ => ?_) fun h => absurd rfl h
    refine locks_exec hK hdi hcx hm hX hW hl hb rfl hhas fun Y ho hi => hO Y ho ?_
    rw [hi]
    show _ = recordUpdate _ _ _
    rw [recordUpdate_eq]
    unfold withHeight
    rw [ite_eq_left hhas]
  · refine test_step (a := .rdx) rfl (v := 1#64) hdx fun f2 hz => ?_
    refine jz_step (l := ".LattestLocks") 213 rfl rfl hz (fun h => absurd h (by decide))
      fun _ => ?_
    have hc : (recordItems X).length = (qwordAt X recordAt).toNat := by
      simp only [recordItems, List.length_map, List.length_range]
    obtain ⟨o1, hi1⟩ := newHeightState_spec hX (qwordAt W 4) rfl (hc ▸ hroom) hb
    obtain ⟨w1, w2, w3, w4⟩ := new_item hhas hroom hb
    rw [← hi1] at w1 w2 w3 w4
    refine newHeight_exec (i := 201) (x := qwordAt W 4) (newHeight_at (.inr rfl)) hX hdi' hm rfl
      (hc ▸ hroom) rfl
      fun a y f3 m1 hm1 => ?_
    refine locks_exec hK hdi hcx hm1 o1.1 hW w2 w3 rfl w4 fun Y ho hi => hO Y (o1.trans ho) ?_
    rw [hi, w1]
    exact (recordUpdate_eq _ _ _).symm

/-- What the loop for the height pair with the root `T` changes in an item with its height. -/
private def voteChange (T : Nat) (it : RecordItem) : RecordItem :=
  if it.target = none then { it with target := some T }
  else { it with timeouts := it.timeouts ++ [T] }

omit [WellFormedLayout (attestProg n)] in
/-- An item has no `target` exactly when the quadword that says so is 0. -/
private theorem target_none (X : List UInt8) (k : Nat) :
    (recordItem X k).target = none ↔ qwordAt X (recordItemAt k + 1) = 0#64 := by
  show optionAt X (recordItemAt k + 1) = none ↔ _
  unfold optionAt
  by_cases h : qwordAt X (recordItemAt k + 1) = 0#64
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte, reduceCtorEq]

/-- **The loop that writes the height pair** (`.LattestVotes`), in a record that has an item with
its height. -/
private theorem votes_exec (hK : Kept t.regs g) (hdi : t.regs.get64 .rdi = p)
    (hm : m holds X and W) (hX : X.length = stateBytes)
    (hl : (recordItems X).length ≤ recordCapacity)
    (hb : ∀ it ∈ recordItems X, it.timeouts.length ≤ timeoutCapacity) {h T : BitVec 64}
    (h9 : g.get64 .r9 = h) (h10 : g.get64 .r10 = T) (hhas : Has (recordItems X) h.toNat)
    (hroom : ∀ it ∈ recordItems X, it.height = h.toNat → it.target ≠ none →
      it.timeouts.length < timeoutCapacity)
    (hN : ∀ a b y Y f m, RecordOnly X Y → (recordItems Y = (recordItems X).map fun it =>
      if it.height = h.toNat then voteChange T.toNat it else it) → (m holds Y and W) →
      Runs ⟨stateOf t (loopRegs g a b y) f m, (exe).addrOf 195⟩) :
    Runs ⟨stateOf t g f m, (exe).addrOf 175⟩ := by
  have e1 : recordAt = 788646 := rfl
  have e2 : timeoutCapacity = 2 := rfl
  have e3 : recordCapacity = 4 := rfl
  have e4 : stateBytes = 6310912 := rfl
  obtain ⟨c1, c2⟩ := count_of_has hhas hl
  have hdi' : g.get64 .rdi = p := hK.2.1.trans hdi
  have mem : ∀ k, k < (qwordAt X recordAt).toNat → recordItem X k ∈ recordItems X := fun k hk =>
    List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩
  refine label_step (l := ".LattestVotes") rfl ?_
  refine items_exec (first := 176) (i := 178) (next := 191) (again := ".LattestVote")
    (nextLabel := ".LattestVoteNext") rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (f := voteChange T.toNat) (x := h) hX rfl c1 c2 h9
    (fun k hk => ⟨hb _ (mem k hk), fun he => ?_⟩) (fun k a b Y fl m hk he hit hY hm hcont => ?_)
    (fun a b y Y fl m ho hi hm => hN a b y Y fl m ho hi hm) hdi' hm
  · unfold voteChange
    by_cases c : (recordItem X k).target = none
    · rw [ite_eq_left c]; exact hb (recordItem X k) (mem k hk)
    · rw [ite_eq_right c]
      have := hroom _ (mem k hk) he c
      show (_ ++ [_]).length ≤ _
      rw [List.length_append, List.length_singleton]
      omega
  · have e5 := recordItemAt_eq k
    refine cmp_mem_const_step (recordItemAt k + 1) rfl hm (by omega) (by omega) (at_item rfl 1)
      (c := 0#64) rfl fun f1 hz _ => ?_
    refine jnz_step (l := ".LattestVoteTimeout") 186 rfl rfl hz (fun h0 => ?_) fun h0 => ?_
    · -- one more root of a timeout
      have hne : (recordItem X k).target ≠ none := by rw [← hit]; exact mt (target_none Y k).1 h0
      have hlt := hroom _ (mem k hk) he hne
      rw [← hit, length_timeouts] at hlt
      refine label_step (l := ".LattestVoteTimeout") rfl ?_
      refine load_step (r := .rax) (a := .r11) (d := 40) (recordItemAt k + 5) rfl hm (by omega)
        (by omega) (at_item rfl 5) ?_
      generalize hcnt : (qwordAt Y (recordItemAt k + 5)).toNat = c at hlt
      have hq : qwordAt Y (recordItemAt k + 5) = BitVec.ofNat 64 c := by
        rw [← hcnt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      refine store_index_step (r := .r10) (a := .r11) (b := .rax) (d := 48)
        (recordItemAt k + (6 + c)) rfl hm (by omega) (by omega) ?_ (v := T) h10
        fun m1 hm1 => ?_
      · show itemAddr p k + qwordAt Y (recordItemAt k + 5) * 8#64 + BitVec.ofNat 64 48 = _
        rw [hq, ← add_qwords, BitVec.add_assoc]
        refine congrArg (itemAddr p k + ·) ?_
        have : c = 0 ∨ c = 1 := by omega
        rcases this with rfl | rfl <;> decide
      have l1 := length_setQword (B := Y) (j := recordItemAt k + (6 + c)) T (by omega)
      refine inc_step (a := .rax) rfl (v := qwordAt Y (recordItemAt k + 5) + 1#64) rfl
        fun f2 => ?_
      refine store_step (r := .rax) (a := .r11) (d := 40) (recordItemAt k + 5) rfl hm1 (by omega)
        (by omega) (at_item rfl 5) (v := qwordAt Y (recordItemAt k + 5) + 1#64) rfl
        fun m2 hm2 => ?_
      refine hcont _ (qwordAt Y (recordItemAt k + 5) + 1#64) f2 m2 ?_ hm2
      unfold voteChange
      rw [ite_eq_right hne, ← hit]
      exact itemSet_timeout hY (by omega) T hcnt hlt
    · -- the `target`
      have hn : (recordItem X k).target = none := by rw [← hit]; exact (target_none Y k).2 h0
      refine store_const_step (recordItemAt k + 1) rfl hm (by omega) (by omega) (at_item rfl 1)
        (c := 1#64) rfl fun m1 hm1 => ?_
      have l1 := length_setQword (B := Y) (j := recordItemAt k + 1) 1#64 (by omega)
      refine store_step (r := .r10) (recordItemAt k + 2) rfl hm1 (by omega) (by omega)
        (at_item rfl 2) (v := T) h10 fun m2 hm2 => ?_
      refine jump_step (l := ".LattestVoteNext") 191 rfl rfl ?_
      refine hcont _ a f1 m2 ?_ hm2
      unfold voteChange
      rw [ite_eq_left hn, ← hit]
      exact itemSet_target hY (by omega) T

omit [WellFormedLayout (attestProg n)] in
/-- The loop for the height pair changes the items as `recordUpdate` does, when every item with the
height has a `target` exactly when the pair is a timeout. -/
private theorem map_voteChange {l : List RecordItem} {h T : Nat} {timeout : Bool}
    (hv : ∀ it ∈ withHeight l h, it.height = h → (it.target = none ↔ timeout = false)) :
    ((withHeight l h).map fun it => if it.height = h then voteChange T it else it) =
      recordUpdate l h (pairItem T timeout) := by
  rw [recordUpdate_eq]
  refine List.map_congr_left fun it hit => ?_
  by_cases e : it.height = h
  · rw [ite_eq_left e, ite_eq_left e]
    unfold voteChange pairItem
    cases timeout with
    | true =>
      rw [ite_eq_right (mt (hv it hit e).1 (by decide)), ite_eq_left rfl]
    | false =>
      rw [ite_eq_left ((hv it hit e).2 rfl), ite_eq_right (by decide),
        ite_eq_left ((hv it hit e).2 rfl)]
  · rw [ite_eq_right e, ite_eq_right e]

/-- **The record of the attestation** (from `.LattestVotes` on): `X` are the bytes of the concrete
state with an item for the height `h`, a new one if the record `l` had none. -/
private theorem record_exec (hK : Kept t.regs g) (hdi : t.regs.get64 .rdi = p)
    (hcx : t.regs.get64 .rcx = q) (hm : m holds X and W) (hX : X.length = stateBytes)
    (hW : W.length = 48) {l : List RecordItem} {h T : BitVec 64} {timeout : Bool}
    (hi : recordItems X = withHeight l h.toNat) (hhas : Has (recordItems X) h.toNat)
    (hb : ∀ it ∈ l, it.timeouts.length ≤ timeoutCapacity)
    (hv : ∀ it ∈ withHeight l h.toNat, it.height = h.toNat →
      (it.target = none ↔ timeout = false))
    (hr : timeout = true → ∀ it ∈ l, it.height = h.toNat → it.timeouts.length < timeoutCapacity)
    (h9 : g.get64 .r9 = h) (h10 : g.get64 .r10 = T) {fin : Option (Nat × Nat)}
    (hroom : l.length + (if Has l h.toNat then 0 else 1) + finRoom l h.toNat fin ≤ recordCapacity)
    (hfin : (qwordAt W 3 &&& 2#64 = 0#64 ∧ fin = none) ∨
      (qwordAt W 3 &&& 2#64 ≠ 0#64 ∧ fin = some ((qwordAt W 4).toNat, (qwordAt W 5).toNat) ∧
        ((g.get64 .rdx = 0#64 ∧ (Has l (qwordAt W 4).toNat ∨ (qwordAt W 4).toNat = h.toNat)) ∨
          (g.get64 .rdx = 1#64 ∧
            ¬ (Has l (qwordAt W 4).toNat ∨ (qwordAt W 4).toNat = h.toNat)))))
    (hO : ∀ Y, RecordOnly X Y →
      recordItems Y = finUpdate (recordUpdate l h.toNat (pairItem T.toNat timeout)) fin →
      Out 2#64 Y W) :
    Runs ⟨stateOf t g f m, (exe).addrOf 175⟩ := by
  have hbX : ∀ it ∈ recordItems X, it.timeouts.length ≤ timeoutCapacity := by
    rw [hi]
    intro it hit
    unfold withHeight at hit
    split at hit
    · exact hb it hit
    · rcases List.mem_append.1 hit with hit | hit
      · exact hb it hit
      · rw [List.mem_singleton.1 hit]; exact Nat.zero_le _
  have hlX : (recordItems X).length ≤ recordCapacity := by
    rw [hi, length_withHeight]; omega
  refine votes_exec hK hdi hm hX hlX hbX h9 h10 hhas (fun it hit he hne => ?_)
    fun a b y Y f2 m2 ho hiY hm2 => ?_
  · have ht : timeout = true := by
      cases timeout with
      | true => rfl
      | false => exact absurd ((hv it (hi ▸ hit) he).2 rfl) hne
    rw [hi] at hit
    unfold withHeight at hit
    split at hit
    · exact hr ht it hit he
    · rcases List.mem_append.1 hit with hit | hit
      · exact hr ht it hit he
      · rw [List.mem_singleton.1 hit] at hne
        exact absurd rfl hne
  · rw [hi, map_voteChange hv] at hiY
    have hlen : (recordItems Y).length = l.length + if Has l h.toNat then 0 else 1 := by
      rw [hiY, length_recordUpdate]
    have hhasY : ∀ j, Has (recordItems Y) j ↔ Has l j ∨ j = h.toNat := fun j => by
      rw [hiY]; exact has_recordUpdate (pairItem_height _ _) j
    refine fin_exec hK hdi hcx hm2 ho.1 hW (by omega)
      (by rw [hiY]; exact timeouts_recordUpdate hb hr) (fin := fin) ?_
      fun Z hoZ hiZ => hO Z (ho.trans hoZ) (by rw [hiZ, hiY])
    rcases hfin with hf | ⟨h1, rfl, (⟨hd, hc⟩ | ⟨hd, hc⟩)⟩
    · exact .inl hf
    · exact .inr ⟨h1, rfl, .inl ⟨hd, (hhasY _).2 hc⟩⟩
    · refine .inr ⟨h1, rfl, .inr ⟨hd, mt (hhasY _).1 hc, ?_⟩⟩
      have : finRoom l h.toNat (some ((qwordAt W 4).toNat, (qwordAt W 5).toNat)) = 1 :=
        ite_eq_right hc
      omega

omit [WellFormedLayout (attestProg n)] in
/-- The attestation output after its first three quadwords are written. -/
private theorem out_three (hW : W.length = 48) (v h T : BitVec 64) :
    (setQword (setQword (setQword W 0 v) 1 h) 2 T).length = 48 ∧
      itemAt (setQword (setQword (setQword W 0 v) 1 h) 2 T) 0 =
        ⟨v, h, T, qwordAt W 3, qwordAt W 4, qwordAt W 5⟩ := by
  have l1 := length_setQword (B := W) (j := 0) v (by omega)
  have l2 := length_setQword (B := setQword W 0 v) (j := 1) h (by omega)
  have l3 := length_setQword (B := setQword (setQword W 0 v) 1 h) (j := 2) T (by omega)
  have q : ∀ k, 2 < k → qwordAt (setQword (setQword (setQword W 0 v) 1 h) 2 T) k = qwordAt W k :=
    fun k hk => by
      rw [qwordAt_setQword_ne _ (by omega) (by omega), qwordAt_setQword_ne _ (by omega) (by omega),
        qwordAt_setQword_ne _ (by omega) (by omega)]
  have q0 : qwordAt (setQword (setQword (setQword W 0 v) 1 h) 2 T) 0 = v := by
    rw [qwordAt_setQword_ne _ (by omega) (by omega), qwordAt_setQword_ne _ (by omega) (by omega),
      qwordAt_setQword_self _ (by omega)]
  have q1 : qwordAt (setQword (setQword (setQword W 0 v) 1 h) 2 T) 1 = h := by
    rw [qwordAt_setQword_ne _ (by omega) (by omega), qwordAt_setQword_self _ (by omega)]
  have q2 : qwordAt (setQword (setQword (setQword W 0 v) 1 h) 2 T) 2 = T :=
    qwordAt_setQword_self _ (by omega)
  refine ⟨by omega, ?_⟩
  show (⟨qwordAt _ 0, qwordAt _ 1, qwordAt _ 2, qwordAt _ 3, qwordAt _ 4, qwordAt _ 5⟩ : Item) = _
  rw [q0, q1, q2, q 3 (by omega), q 4 (by omega), q 5 (by omega)]

omit [WellFormedLayout (attestProg n)] in
/-- The attestation output after its flags are written. -/
private theorem out_flags (hW : W.length = 48) (u : BitVec 64) :
    (setQword W 3 u).length = 48 ∧
      itemAt (setQword W 3 u) 0 = { itemAt W 0 with flags := u } := by
  have l1 := length_setQword (B := W) (j := 3) u (by omega)
  refine ⟨by omega, ?_⟩
  unfold itemAt
  rw [qwordAt_setQword_ne _ (by omega) (by omega), qwordAt_setQword_ne _ (by omega) (by omega),
    qwordAt_setQword_ne _ (by omega) (by omega), qwordAt_setQword_self _ (by omega),
    qwordAt_setQword_ne _ (by omega) (by omega), qwordAt_setQword_ne _ (by omega) (by omega)]

/-- What `r11` says of the height pair `(h, T)` and the record `l`. -/
private def PairCode (l : List RecordItem) (h : Nat) (c : BitVec 64) (timeout : Bool) : Prop :=
  (c = 0#64 ∧ timeout = false ∧ Has l h ∧ ∀ it ∈ l, it.height = h → it.target = none) ∨
  (c = 1#64 ∧ timeout = false ∧ ¬ Has l h) ∨
  (c = 2#64 ∧ timeout = true ∧ Has l h ∧ ∀ it ∈ l, it.height = h →
    it.target ≠ none ∧ it.timeouts.length < timeoutCapacity)

/-- What `rdx` says of the finality pair `fin`, whose quadwords are `j` and `u`, with the flags
`c` of the attestation output. -/
private def FinCode (l : List RecordItem) (h : Nat) (c j u d : BitVec 64)
    (fin : Option (Nat × Nat)) : Prop :=
  (c = 0#64 ∧ fin = none) ∨
  (c = 2#64 ∧ fin = some (j.toNat, u.toNat) ∧
    ((d = 0#64 ∧ (Has l j.toNat ∨ j.toNat = h)) ∨ (d = 1#64 ∧ ¬ (Has l j.toNat ∨ j.toNat = h))))

/-- **The writes** (from `.LattestWrite` on): the attestation output, and the record. -/
private theorem write_exec (hK : Kept t.regs g) (hdi : t.regs.get64 .rdi = p)
    (hcx : t.regs.get64 .rcx = q) (hm : m holds X and W) (hX : X.length = stateBytes)
    (hW : W.length = 48) {e : Nat} (he : e < blockCapacity) (h8 : g.get64 .r8 = blockAddr p e)
    {v : BitVec 64} (hsi : g.get64 .rsi = v)
    (hb : ∀ it ∈ recordItems X, it.timeouts.length ≤ timeoutCapacity) {timeout : Bool}
    (hp : PairCode (recordItems X) (qwordAt X (blockAt e + 5)).toNat (g.get64 .r11) timeout)
    {fin : Option (Nat × Nat)}
    (hf : FinCode (recordItems X) (qwordAt X (blockAt e + 5)).toNat (qwordAt W 3) (qwordAt W 4)
      (qwordAt W 5) (g.get64 .rdx) fin)
    (hroom : (recordItems X).length +
      (if Has (recordItems X) (qwordAt X (blockAt e + 5)).toNat then 0 else 1) +
      finRoom (recordItems X) (qwordAt X (blockAt e + 5)).toNat fin ≤ recordCapacity)
    (hO : ∀ Y W', RecordOnly X Y →
      recordItems Y = finUpdate (recordUpdate (recordItems X) (qwordAt X (blockAt e + 5)).toNat
        (pairItem (qwordAt X (blockAt e + 6)).toNat timeout)) fin →
      W'.length = 48 →
      itemAt W' 0 = ⟨v, qwordAt X (blockAt e + 5), qwordAt X (blockAt e + 6),
        qwordAt W 3 ||| (if timeout then 1#64 else 0#64), qwordAt W 4, qwordAt W 5⟩ →
      Out 2#64 Y W') :
    Runs ⟨stateOf t g f m, (exe).addrOf 148⟩ := by
  have e1 : recordAt = 788646 := rfl
  have e3 : recordCapacity = 4 := rfl
  have e4 : stateBytes = 6310912 := rfl
  have e5 : blockCapacity = 16 := rfl
  have e6 := blockAt_eq e
  have hdi' : g.get64 .rdi = p := hK.2.1.trans hdi
  have hcx' : g.get64 .rcx = q := hK.2.2.1.trans hcx
  generalize hh : qwordAt X (blockAt e + 5) = h at *
  generalize hT : qwordAt X (blockAt e + 6) = T at *
  obtain ⟨w1, w2⟩ := out_three hW v h T
  have l1 := length_setQword (B := W) (j := 0) v (by omega)
  have l2 := length_setQword (B := setQword W 0 v) (j := 1) h (by omega)
  refine label_step (l := ".LattestWrite") rfl ?_
  refine store_step (r := .rsi) (a := .rcx) (d := 0) 0 rfl (swap hm) (by omega) (by omega)
    (at_base hcx' 0) hsi fun m1 hm1 => ?_
  refine load_step (r := .r9) (a := .r8) (d := 40) (blockAt e + 5) rfl (swap hm1) (by omega)
    (by omega) (at_item h8 5) ?_
  rw [hh]
  refine store_step (r := .r9) (a := .rcx) (d := 8) 1 rfl hm1 (by omega) (by omega)
    (at_base hcx' 1) (v := h) rfl fun m2 hm2 => ?_
  refine load_step (r := .r10) (a := .r8) (d := 48) (blockAt e + 6) rfl (swap hm2) (by omega)
    (by omega) (at_item h8 6) ?_
  rw [hT]
  refine store_step (r := .r10) (a := .rcx) (d := 16) 2 rfl hm2 (by omega) (by omega)
    (at_base hcx' 2) (v := T) rfl fun m3 hm3 => ?_
  replace hm3 := swap hm3
  generalize setQword (setQword (setQword W 0 v) 1 h) 2 T = W3 at *
  have q3 : qwordAt W3 3 = qwordAt W 3 := congrArg Item.flags w2
  have q4 : qwordAt W3 4 = qwordAt W 4 := congrArg Item.f1 w2
  have q5 : qwordAt W3 5 = qwordAt W 5 := congrArg Item.f2 w2
  -- the finality pair, as the last part reads it
  have hfin : ∀ c : BitVec 64, (c = 0#64 ∨ c = 1#64) →
      ((qwordAt W 3 ||| c) &&& 2#64 = 0#64 ∧ fin = none) ∨
      ((qwordAt W 3 ||| c) &&& 2#64 ≠ 0#64 ∧
        fin = some ((qwordAt W 4).toNat, (qwordAt W 5).toNat) ∧
        ((g.get64 .rdx = 0#64 ∧
            (Has (recordItems X) (qwordAt W 4).toNat ∨ (qwordAt W 4).toNat = h.toNat)) ∨
          (g.get64 .rdx = 1#64 ∧
            ¬ (Has (recordItems X) (qwordAt W 4).toNat ∨ (qwordAt W 4).toNat = h.toNat)))) := by
    intro c hc
    rcases hf with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩
    · rw [a1]; exact .inl ⟨by rcases hc with rfl | rfl <;> decide, a2⟩
    · rw [a1]; exact .inr ⟨by rcases hc with rfl | rfl <;> decide, a2, a3⟩
  rcases hp with ⟨hc, rfl, hhas, ht⟩ | ⟨hc, rfl, hhas⟩ | ⟨hc, rfl, hhas, ht⟩
  · -- the `target` of a height the record has
    have hwh : recordItems X = withHeight (recordItems X) h.toNat := by
      unfold withHeight; rw [ite_eq_left hhas]
    refine test_step (a := .r11) rfl (v := 0#64) hc fun f1 hz => ?_
    refine jz_step (l := ".LattestVotes") 175 rfl rfl hz (fun _ => ?_) fun h => absurd rfl h
    refine record_exec hK hdi hcx hm3 hX w1 hwh hhas hb (timeout := false) (fun it hit he => ?_)
      (fun h => absurd h (by decide)) rfl rfl hroom ?_ fun Y ho hi => hO Y W3 ho hi w1 ?_
    · rw [← hwh] at hit
      exact ⟨fun _ => rfl, fun _ => ht it hit he⟩
    · rw [q3, q4, q5]
      have := hfin 0#64 (.inl rfl)
      rw [BitVec.or_zero] at this
      exact this
    · rw [w2]
      show _ = (⟨_, _, _, qwordAt W 3 ||| 0#64, _, _⟩ : Item)
      rw [BitVec.or_zero]
  · -- a new item
    have hlen : (recordItems X).length = (qwordAt X recordAt).toNat := by
      simp only [recordItems, List.length_map, List.length_range]
    have hlt : (recordItems X).length < recordCapacity := by
      rw [ite_eq_right hhas] at hroom; omega
    obtain ⟨o1, hi1⟩ := newHeightState_spec hX h rfl (hlen ▸ hlt) hb
    obtain ⟨n1, n2, n3, n4⟩ := new_item hhas hlt hb
    rw [← hi1] at n1 n4
    refine test_step (a := .r11) rfl (v := 1#64) hc fun f1 hz => ?_
    refine jz_step (l := ".LattestVotes") 175 rfl rfl hz (fun h => absurd h (by decide))
      fun _ => ?_
    refine cmp_const_step (a := .r11) (v := 2) rfl (w := 1#64) hc (c := 2#64) rfl
      fun f2 hz _ => ?_
    refine jnz_step (l := ".LattestNewHeight") 162 rfl rfl hz (fun _ => ?_)
      fun h => absurd h (by decide)
    refine label_step (l := ".LattestNewHeight") rfl ?_
    refine newHeight_exec (i := 163) (x := h) (newHeight_at (.inl rfl)) hX hdi' hm3 rfl
      (hlen ▸ hlt) rfl fun a y f3 m4 hm4 => ?_
    refine record_exec hK hdi hcx hm4 o1.1 w1 n1 n4 hb (timeout := false) (fun it hit he => ?_)
      (fun h => absurd h (by decide)) rfl rfl hroom ?_
      fun Y ho hi => hO Y W3 (o1.trans ho) hi w1 ?_
    · refine ⟨fun _ => rfl, fun _ => ?_⟩
      unfold withHeight at hit
      rw [ite_eq_right hhas] at hit
      rcases List.mem_append.1 hit with hit | hit
      · exact absurd ⟨it, hit, he⟩ hhas
      · rw [List.mem_singleton.1 hit]
    · rw [q3, q4, q5]
      have := hfin 0#64 (.inl rfl)
      rw [BitVec.or_zero] at this
      exact this
    · rw [w2]
      show _ = (⟨_, _, _, qwordAt W 3 ||| 0#64, _, _⟩ : Item)
      rw [BitVec.or_zero]
  · -- a timeout
    have hwh : recordItems X = withHeight (recordItems X) h.toNat := by
      unfold withHeight; rw [ite_eq_left hhas]
    obtain ⟨u1, u2⟩ := out_flags w1 (qwordAt W 3 ||| 1#64)
    refine test_step (a := .r11) rfl (v := 2#64) hc fun f1 hz => ?_
    refine jz_step (l := ".LattestVotes") 175 rfl rfl hz (fun h => absurd h (by decide))
      fun _ => ?_
    refine cmp_const_step (a := .r11) (v := 2) rfl (w := 2#64) hc (c := 2#64) rfl
      fun f2 hz _ => ?_
    refine jnz_step (l := ".LattestNewHeight") 162 rfl rfl hz (fun h => absurd rfl h)
      fun _ => ?_
    refine load_step (r := .rax) (a := .rcx) (d := 24) 3 rfl (swap hm3) (by omega) (by omega)
      (at_base hcx' 3) ?_
    rw [q3]
    refine or_const_step (a := .rax) (v := 1) rfl (w := qwordAt W 3 ||| 1#64) rfl fun f3 => ?_
    refine store_step (r := .rax) (a := .rcx) (d := 24) 3 rfl (swap hm3) (by omega) (by omega)
      (at_base hcx' 3) (v := qwordAt W 3 ||| 1#64) rfl fun m4 hm4 => ?_
    refine jump_step (l := ".LattestVotes") 175 rfl rfl ?_
    refine record_exec hK hdi hcx (swap hm4) hX u1 hwh hhas hb (timeout := true)
      (fun it hit he => ?_) (fun _ it hit he => (ht it hit he).2) rfl rfl hroom ?_
      fun Y ho hi => hO Y _ ho hi u1 ?_
    · rw [← hwh] at hit
      exact ⟨fun h => absurd h (ht it hit he).1, fun h => absurd h (by decide)⟩
    · have r3 : qwordAt (setQword W3 3 (qwordAt W 3 ||| 1#64)) 3 = qwordAt W 3 ||| 1#64 :=
        congrArg Item.flags u2
      have r4 : qwordAt (setQword W3 3 (qwordAt W 3 ||| 1#64)) 4 = qwordAt W3 4 :=
        congrArg Item.f1 u2
      have r5 : qwordAt (setQword W3 3 (qwordAt W 3 ||| 1#64)) 5 = qwordAt W3 5 :=
        congrArg Item.f2 u2
      rw [r3, r4, r5, q4, q5]
      exact hfin 1#64 (.inr rfl)
    · rw [u2, w2]
      rfl

/-- The heights the record needs for the height pair at `h` and the finality pair `fin`. -/
private abbrev heightsNeeded (l : List RecordItem) (h : Nat) (fin : Option (Nat × Nat)) : Nat :=
  l.length + (if Has l h then 0 else 1) + finRoom l h fin

/-- What is left to do at `.LattestFin`, where the height pair is known: for the finality pair
`fin` of the record and the entry at the index `e`, the call is rejected when the record has no room
for the heights, and else the attestation is written and recorded. -/
private def Rest (n : Nat) (X W : List UInt8) (e : Nat) (v : BitVec 64) (timeout : Bool)
    (Out : BitVec 64 → List UInt8 → List UInt8 → Prop) : Prop :=
  ∀ fin, (recordOfItems (recordItems X)).finalityPair (blockChain n X e) = fin →
    (recordCapacity < heightsNeeded (recordItems X) (blockChain n X e).h fin → Out 0#64 X W) ∧
    (heightsNeeded (recordItems X) (blockChain n X e).h fin ≤ recordCapacity →
      ∀ Y W', RecordOnly X Y →
        recordItems Y = finUpdate (recordUpdate (recordItems X) (blockChain n X e).h
          (pairItem (blockChain n X e).Th timeout)) fin →
        W'.length = 48 →
        (∀ hv : v.toNat < n, absItem? n (itemAt W' 0) =
          some ⟨⟨v.toNat, hv⟩, (blockChain n X e).h, (blockChain n X e).Th, timeout, fin⟩) →
        Out 2#64 Y W')

omit [WellFormedLayout (attestProg n)] in
/-- The attestation the six quadwords of the attestation output stand for. -/
private theorem absItem_out {v h T c j u d : BitVec 64} {l : List RecordItem} {k : Nat}
    {fin : Option (Nat × Nat)} (hf : FinCode l k c j u d fin) (timeout : Bool)
    (hv : v.toNat < n) :
    absItem? n ⟨v, h, T, c ||| (if timeout then 1#64 else 0#64), j, u⟩ =
      some ⟨⟨v.toNat, hv⟩, h.toNat, T.toNat, timeout, fin⟩ := by
  unfold absItem?
  rw [dite_eq_left hv]
  rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl, -⟩ <;> cases timeout <;> simp

omit [WellFormedLayout (attestProg n)] in
private theorem count_eq (X : List UInt8) :
    (recordItems X).length = (qwordAt X recordAt).toNat := by
  simp only [recordItems, List.length_map, List.length_range]

omit [WellFormedLayout (attestProg n)] in
/-- `r11` is 1 exactly when the height pair needs a new item. -/
private theorem PairCode.new {l : List RecordItem} {h : Nat} {c : BitVec 64} {timeout : Bool}
    (hp : PairCode l h c timeout) : c = 1#64 ↔ ¬ Has l h := by
  rcases hp with ⟨rfl, -, hh, -⟩ | ⟨rfl, -, hh⟩ | ⟨rfl, -, hh, -⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd hh h⟩
  · exact ⟨fun _ => hh, fun _ => rfl⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd hh h⟩

/-- `.LattestNoFin`: there is no finality pair. -/
private theorem noFin_exec (hK : Kept t.regs g) (hdi : t.regs.get64 .rdi = p)
    (hcx : t.regs.get64 .rcx = q) (hm : m holds X and W) (hX : X.length = stateBytes)
    (hW : W.length = 48) {e : Nat} (he : e < blockCapacity) (h8 : g.get64 .r8 = blockAddr p e)
    {v : BitVec 64} (hsi : g.get64 .rsi = v)
    (hcap : (recordItems X).length ≤ recordCapacity)
    (hb : ∀ it ∈ recordItems X, it.timeouts.length ≤ timeoutCapacity) {timeout : Bool}
    (hp : PairCode (recordItems X) (blockChain n X e).h (g.get64 .r11) timeout)
    (hO : Rest n X W e v timeout Out)
    (hfin : (recordOfItems (recordItems X)).finalityPair (blockChain n X e) = none) :
    Runs ⟨stateOf t g f m, (exe).addrOf 139⟩ := by
  have e1 : recordAt = 788646 := rfl
  have e3 : recordCapacity = 4 := rfl
  have e4 : stateBytes = 6310912 := rfl
  have hdi' : g.get64 .rdi = p := hK.2.1.trans hdi
  have hcx' : g.get64 .rcx = q := hK.2.2.1.trans hcx
  have hc := count_eq X
  obtain ⟨hrej, hacc⟩ := hO none hfin
  have out : heightsNeeded (recordItems X) (blockChain n X e).h none ≤ recordCapacity →
      ∀ f : StatusFlags, Runs ⟨stateOf t g f m, (exe).addrOf 144⟩ := by
    intro hroom f
    have l1 := length_setQword (B := W) (j := 3) 0#64 (by omega)
    have l2 := length_setQword (B := setQword W 3 0#64) (j := 4) 0#64 (by omega)
    have l3 := length_setQword (B := setQword (setQword W 3 0#64) 4 0#64) (j := 5) 0#64 (by omega)
    refine label_step (l := ".LattestNoFinOut") rfl ?_
    refine store_const_step (a := .rcx) (d := 24) 3 rfl (swap hm) (by omega) (by omega)
      (at_base hcx' 3) (c := 0#64) rfl fun m1 hm1 => ?_
    refine store_const_step (a := .rcx) (d := 32) 4 rfl hm1 (by omega) (by omega)
      (at_base hcx' 4) (c := 0#64) rfl fun m2 hm2 => ?_
    refine store_const_step (a := .rcx) (d := 40) 5 rfl hm2 (by omega) (by omega)
      (at_base hcx' 5) (c := 0#64) rfl fun m3 hm3 => ?_
    have q3 : qwordAt (setQword (setQword (setQword W 3 0#64) 4 0#64) 5 0#64) 3 = 0#64 := by
      rw [qwordAt_setQword_ne _ (by omega) (by omega),
        qwordAt_setQword_ne _ (by omega) (by omega), qwordAt_setQword_self _ (by omega)]
    have hf : ∀ j u, FinCode (recordItems X) (blockChain n X e).h
        (qwordAt (setQword (setQword (setQword W 3 0#64) 4 0#64) 5 0#64) 3) j u (g.get64 .rdx)
        none := fun j u => .inl ⟨q3, rfl⟩
    refine write_exec hK hdi hcx (swap hm3) hX (by omega) he h8 hsi hb hp (hf _ _) hroom
      fun Y W' ho hi hl hit => hacc hroom Y W' ho hi hl fun hv => ?_
    rw [hit]
    exact absItem_out (hf _ _) timeout hv
  refine label_step (l := ".LattestNoFin") rfl ?_
  refine cmp_const_step (a := .r11) (v := 1) rfl (w := g.get64 .r11) rfl (c := 1#64) rfl
    fun f1 hz _ => ?_
  refine jnz_step (l := ".LattestNoFinOut") 144 rfl rfl hz (fun h => ?_) fun h => ?_
  · have hhas : Has (recordItems X) (blockChain n X e).h :=
      Classical.byContradiction fun hh => h (hp.new.2 hh)
    refine out ?_ f1
    show _ + (if _ then 0 else 1) + 0 ≤ _
    rw [ite_eq_left hhas]; exact hcap
  · have hhas := hp.new.1 h
    have hn : heightsNeeded (recordItems X) (blockChain n X e).h none =
        (qwordAt X recordAt).toNat + 1 := by
      show _ + (if _ then 0 else 1) + 0 = _
      rw [ite_eq_right hhas, hc]
    refine cmp_mem_const_step (a := .rdi) (d := 6309168) recordAt rfl hm (by omega) (by omega)
      (at_base hdi' recordAt) (c := 4#64) rfl fun f2 _ hlt => ?_
    refine jae_step (l := ".LattestReject") 232 rfl rfl hlt (fun h => ?_) fun h => ?_
    · refine reject_exec hK hm (hrej ?_)
      rw [hn]
      have : ¬ (qwordAt X recordAt).toNat < 4 := h
      omega
    · refine out ?_ f2
      rw [hn]
      have : (qwordAt X recordAt).toNat < 4 := h
      omega

/-- `.LattestRoom`: there is a finality pair, in `r9` and `r10`, and `rdx` is 1 when it needs a new
item and else 0. -/
private theorem room_exec (hK : Kept t.regs g) (hdi : t.regs.get64 .rdi = p)
    (hcx : t.regs.get64 .rcx = q) (hm : m holds X and W) (hX : X.length = stateBytes)
    (hW : W.length = 48) {e : Nat} (he : e < blockCapacity) (h8 : g.get64 .r8 = blockAddr p e)
    {v : BitVec 64} (hsi : g.get64 .rsi = v)
    (hcap : (recordItems X).length ≤ recordCapacity)
    (hb : ∀ it ∈ recordItems X, it.timeouts.length ≤ timeoutCapacity) {timeout : Bool}
    (hp : PairCode (recordItems X) (blockChain n X e).h (g.get64 .r11) timeout)
    (hO : Rest n X W e v timeout Out) {j u : BitVec 64} (h9 : g.get64 .r9 = j)
    (h10 : g.get64 .r10 = u)
    (hfin : (recordOfItems (recordItems X)).finalityPair (blockChain n X e) =
      some (j.toNat, u.toNat))
    (hd : (g.get64 .rdx = 0#64 ∧
        (Has (recordItems X) j.toNat ∨ j.toNat = (blockChain n X e).h)) ∨
      (g.get64 .rdx = 1#64 ∧
        ¬ (Has (recordItems X) j.toNat ∨ j.toNat = (blockChain n X e).h))) :
    Runs ⟨stateOf t g f m, (exe).addrOf 126⟩ := by
  have e1 : recordAt = 788646 := rfl
  have e3 : recordCapacity = 4 := rfl
  have e4 : stateBytes = 6310912 := rfl
  have hdi' : g.get64 .rdi = p := hK.2.1.trans hdi
  have hcx' : g.get64 .rcx = q := hK.2.2.1.trans hcx
  have hc := count_eq X
  obtain ⟨hrej, hacc⟩ := hO _ hfin
  -- the comparison with the capacity, and the writes
  have out : ∀ (a : BitVec 64) (f : StatusFlags), a.toNat =
      heightsNeeded (recordItems X) (blockChain n X e).h (some (j.toNat, u.toNat)) →
      Runs ⟨stateOf t (g.set64 .rax a) f m, (exe).addrOf 132⟩ := by
    intro a f ha
    refine label_step (l := ".LattestRoomChecked") rfl ?_
    refine cmp_const_step (a := .rax) (v := 5) rfl (w := a) rfl (c := 5#64) rfl
      fun f1 _ hlt => ?_
    refine jae_step (l := ".LattestReject") 232 rfl rfl hlt (fun h => ?_) fun h => ?_
    · refine reject_exec hK hm (hrej ?_)
      have : ¬ a.toNat < 5 := h
      omega
    have hroom : heightsNeeded (recordItems X) (blockChain n X e).h (some (j.toNat, u.toNat)) ≤
        recordCapacity := by
      have : a.toNat < 5 := h
      omega
    have l1 := length_setQword (B := W) (j := 3) 2#64 (by omega)
    have l2 := length_setQword (B := setQword W 3 2#64) (j := 4) j (by omega)
    have l3 := length_setQword (B := setQword (setQword W 3 2#64) 4 j) (j := 5) u (by omega)
    refine store_const_step (a := .rcx) (d := 24) 3 rfl (swap hm) (by omega) (by omega)
      (at_base hcx' 3) (c := 2#64) rfl fun m1 hm1 => ?_
    refine store_step (r := .r9) (a := .rcx) (d := 32) 4 rfl hm1 (by omega) (by omega)
      (at_base hcx' 4) (v := j) h9 fun m2 hm2 => ?_
    refine store_step (r := .r10) (a := .rcx) (d := 40) 5 rfl hm2 (by omega) (by omega)
      (at_base hcx' 5) (v := u) h10 fun m3 hm3 => ?_
    refine jump_step (l := ".LattestWrite") 148 rfl rfl ?_
    have q3 : qwordAt (setQword (setQword (setQword W 3 2#64) 4 j) 5 u) 3 = 2#64 := by
      rw [qwordAt_setQword_ne _ (by omega) (by omega),
        qwordAt_setQword_ne _ (by omega) (by omega), qwordAt_setQword_self _ (by omega)]
    have q4 : qwordAt (setQword (setQword (setQword W 3 2#64) 4 j) 5 u) 4 = j := by
      rw [qwordAt_setQword_ne _ (by omega) (by omega), qwordAt_setQword_self _ (by omega)]
    have q5 : qwordAt (setQword (setQword (setQword W 3 2#64) 4 j) 5 u) 5 = u :=
      qwordAt_setQword_self _ (by omega)
    have hf : FinCode (recordItems X) (blockChain n X e).h
        (qwordAt (setQword (setQword (setQword W 3 2#64) 4 j) 5 u) 3)
        (qwordAt (setQword (setQword (setQword W 3 2#64) 4 j) 5 u) 4)
        (qwordAt (setQword (setQword (setQword W 3 2#64) 4 j) 5 u) 5) (g.get64 .rdx)
        (some (j.toNat, u.toNat)) := by
      rw [q3, q4, q5]
      exact .inr ⟨rfl, rfl, hd⟩
    refine write_exec hK hdi hcx (swap hm3) hX (by omega) he h8 hsi hb hp hf hroom
      fun Y W' ho hi hl hit => hacc hroom Y W' ho hi hl fun hv => ?_
    rw [hit]
    exact absItem_out hf timeout hv
  -- the count
  have hdn : (g.get64 .rdx).toNat =
      finRoom (recordItems X) (blockChain n X e).h (some (j.toNat, u.toNat)) := by
    show _ = if _ then 0 else 1
    rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, ite_eq_left h2]; rfl
    · rw [h1, ite_eq_right h2]; rfl
  have hd1 : (g.get64 .rdx).toNat ≤ 1 := by rcases hd with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> decide
  have hsum : (qwordAt X recordAt + g.get64 .rdx).toNat =
      (qwordAt X recordAt).toNat + (g.get64 .rdx).toNat := by
    rw [BitVec.toNat_add]; omega
  refine label_step (l := ".LattestRoom") rfl ?_
  refine load_step (r := .rax) (a := .rdi) (d := 6309168) recordAt rfl hm (by omega) (by omega)
    (at_base hdi' recordAt) ?_
  refine add_step (a := .rax) (b := .rdx) rfl (v := qwordAt X recordAt + g.get64 .rdx) rfl
    fun f1 => ?_
  refine cmp_const_step (a := .r11) (v := 1) rfl (w := g.get64 .r11) rfl (c := 1#64) rfl
    fun f2 hz _ => ?_
  refine jnz_step (l := ".LattestRoomChecked") 132 rfl rfl hz (fun h => ?_) fun h => ?_
  · have hhas : Has (recordItems X) (blockChain n X e).h :=
      Classical.byContradiction fun hh => h (hp.new.2 hh)
    refine out _ f2 ?_
    show _ = _ + (if _ then 0 else 1) + _
    rw [ite_eq_left hhas, hsum, hc, hdn, Nat.add_zero]
  · have hhas := hp.new.1 h
    refine inc_step (a := .rax) rfl (v := qwordAt X recordAt + g.get64 .rdx + 1#64) rfl
      fun f3 => ?_
    refine out _ f3 ?_
    show _ = _ + (if _ then 0 else 1) + _
    rw [ite_eq_right hhas, BitVec.toNat_add, hsum, hc, ← hdn, show (1#64).toNat = 1 from rfl]
    omega

omit [WellFormedLayout (attestProg n)] in
private theorem optionAt_eq {X : List UInt8} {a : Nat} (h : qwordAt X a ≠ 0#64) :
    optionAt X a = some (qwordAt X (a + 1)).toNat := by
  unfold optionAt; rw [ite_eq_right h]

omit [WellFormedLayout (attestProg n)] in
private theorem optionAt_none {X : List UInt8} {a : Nat} (h : qwordAt X a = 0#64) :
    optionAt X a = none := by
  unfold optionAt; rw [ite_eq_left h]

/-- The registers `g'` hold what `g` does where the decision on the finality pair reads it. -/
private def Alike (g0 g g' : Reg64s) : Prop :=
  Kept g0 g' ∧ g'.get64 .r8 = g.get64 .r8 ∧ g'.get64 .rsi = g.get64 .rsi ∧
    g'.get64 .r11 = g.get64 .r11

/-- `.LattestPermit`: the candidate for the finality pair is in `r9` and `r10`. -/
private theorem permit_exec (hK : Kept t.regs g) (hdi : t.regs.get64 .rdi = p)
    (hcx : t.regs.get64 .rcx = q) (hm : m holds X and W) (hX : X.length = stateBytes)
    (hW : W.length = 48) {e : Nat} (he : e < blockCapacity) (h8 : g.get64 .r8 = blockAddr p e)
    {v : BitVec 64} (hsi : g.get64 .rsi = v)
    (hcap : (recordItems X).length ≤ recordCapacity)
    (hb : ∀ it ∈ recordItems X, it.timeouts.length ≤ timeoutCapacity) {timeout : Bool}
    (hp : PairCode (recordItems X) (blockChain n X e).h (g.get64 .r11) timeout)
    (hO : Rest n X W e v timeout Out) {j u : BitVec 64} (h9 : g.get64 .r9 = j)
    (h10 : g.get64 .r10 = u)
    (hfin : (recordOfItems (recordItems X)).finalityPair (blockChain n X e) =
      if (recordOfItems (recordItems X)).permits j.toNat u.toNat then some (j.toNat, u.toNat)
      else none) :
    Runs ⟨stateOf t g f m, (exe).addrOf 95⟩ := by
  have e1 : recordAt = 788646 := rfl
  have e3 : recordCapacity = 4 := rfl
  have e4 : stateBytes = 6310912 := rfl
  have e5 : blockCapacity = 16 := rfl
  have e6 := blockAt_eq e
  have hdi' : g.get64 .rdi = p := hK.2.1.trans hdi
  have hc := count_eq X
  -- no item has the height of the candidate
  have none' : ¬ Has (recordItems X) j.toNat → ∀ g' f, Alike t.regs g g' →
      g'.get64 .r9 = j → g'.get64 .r10 = u → Runs ⟨stateOf t g' f m, (exe).addrOf 106⟩ := by
    rintro hh g' f ⟨hK, r8, rsi, r11⟩ h9 h10
    rw [← r8] at h8
    rw [← rsi] at hsi
    rw [← r11] at hp
    rw [ite_eq_left (permits_new hh)] at hfin
    refine label_step (l := ".LattestLockNone") rfl (clear_step (a := .rdx) rfl fun f1 => ?_)
    refine cmp_mem_step (r := .r9) (a := .r8) (d := 40) (blockAt e + 5) rfl hm (by omega)
      (by omega) (at_item h8 5) (v := j) h9 fun f2 hz _ => ?_
    refine jz_step (l := ".LattestRoom") 126 rfl rfl hz (fun h => ?_) fun h => ?_
    · refine room_exec hK hdi hcx hm hX hW he h8 hsi hcap hb hp hO h9 h10 hfin
        (.inl ⟨rfl, .inr ?_⟩)
      rw [← h]; rfl
    · refine const_step (r := .rdx) (v := 1) rfl (c := 1#64) rfl ?_
      refine jump_step (l := ".LattestRoom") 126 rfl rfl ?_
      refine room_exec hK hdi hcx hm hX hW he h8 hsi hcap hb hp hO h9 h10 hfin
        (.inr ⟨rfl, fun hc => hc.elim hh fun hj => h (BitVec.eq_of_toNat_eq ?_)⟩)
      rw [hj]; rfl
  refine label_step (l := ".LattestPermit") rfl ?_
  refine load_step (r := .rax) (a := .rdi) (d := 6309168) recordAt rfl hm (by omega) (by omega)
    (at_base hdi' recordAt) ?_
  refine test_step (a := .rax) rfl (v := qwordAt X recordAt) rfl fun f1 hz => ?_
  refine jz_step (l := ".LattestLockNone") 106 rfl rfl hz (fun h0 => ?_) fun h0 => ?_
  · refine none' ?_ _ f1 ⟨hK, rfl, rfl, rfl⟩ h9 h10
    refine not_has_of_scan fun i hi => ?_
    rw [h0] at hi
    exact absurd hi (Nat.not_lt_zero i)
  have hc1 : 1 ≤ (qwordAt X recordAt).toNat := by
    rcases Nat.eq_zero_or_pos (qwordAt X recordAt).toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq h) h0
    · exact h
  refine lea_step (r := .rdx) (a := .rdi) (d := 6309176) rfl (at_base hdi' 788647) ?_
  refine scan_exec (i := 100) (found := 112) (again := ".LattestLock")
    (foundLabel := ".LattestLockFound") (a := .rdx) (k := .r9) (stride := 64)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) 788647 8
    (qwordAt X recordAt).toNat rfl (by omega) (by omega) (by omega) hm hc1 rfl rfl
    (fun k a f hk hlt hx => ?_) fun a y f hno => ?_
  case refine_2 =>
    exact none' (not_has_of_scan fun i hi hh => hno i hi (hh.trans h9.symm)) _ f
      ⟨hK, rfl, rfl, rfl⟩ h9 h10
  -- the first item with the height of the candidate; `rdx` points to it
  replace hx : qwordAt X (788647 + 8 * k) = j := hx.trans h9
  have hit := firstItem_of_scan (B := X) hk 
    (fun i hi hh => hlt i hi (hh.trans h9.symm)) hx
  have hhas := has_of_firstItem hit
  have hperm := permits_item (T := u.toNat) hit
  have e7 := recordItemAt_eq k
  have no : ¬ (recordOfItems (recordItems X)).permits j.toNat u.toNat →
      ∀ g' f, Alike t.regs g g' → g'.get64 .r9 = j → g'.get64 .r10 = u →
        Runs ⟨stateOf t g' f m, (exe).addrOf 139⟩ := by
    rintro hn g' f ⟨hK, r8, rsi, r11⟩ h9 h10
    rw [← r8] at h8
    rw [← rsi] at hsi
    rw [← r11] at hp
    rw [ite_eq_right hn] at hfin
    exact noFin_exec hK hdi hcx hm hX hW he h8 hsi hcap hb hp hO hfin
  have yes : (recordOfItems (recordItems X)).permits j.toNat u.toNat →
      ∀ g' f, Alike t.regs g g' → g'.get64 .r9 = j → g'.get64 .r10 = u →
        Runs ⟨stateOf t g' f m, (exe).addrOf 124⟩ := by
    rintro hy g' f ⟨hK, r8, rsi, r11⟩ h9 h10
    rw [← r8] at h8
    rw [← rsi] at hsi
    rw [← r11] at hp
    rw [ite_eq_left hy] at hfin
    refine label_step (l := ".LattestPermitted") rfl (clear_step (a := .rdx) rfl fun f1 => ?_)
    exact room_exec hK hdi hcx hm hX hW he h8 hsi hcap hb hp hO h9 h10 hfin
      (.inl ⟨rfl, .inl hhas⟩)
  -- the timeouts and the `lock`
  have rest : ((recordItem X k).target = none ∨ (recordItem X k).target = some u.toNat) →
      ∀ g' f, Alike t.regs g g' → g'.get64 .r9 = j → g'.get64 .r10 = u →
        g'.get64 .rdx = itemAddr p k →
        Runs ⟨stateOf t g' f m, (exe).addrOf 117⟩ := by
    rintro ht g' f ⟨hK, r8, rsi, r11⟩ h9 h10 hdx
    refine label_step (l := ".LattestPermitTimeout") rfl ?_
    refine cmp_mem_const_step (a := .rdx) (d := 40) (recordItemAt k + 5) rfl hm (by omega)
      (by omega) (at_item hdx 5) (c := 0#64) rfl fun f1 hz _ => ?_
    refine jnz_step (l := ".LattestNoFin") 139 rfl rfl hz (fun h => no (fun hy => ?_) _ f1
      ⟨hK, r8, rsi, r11⟩ h9 h10) fun h => ?_
    · have hnil := (hperm.1 hy).2.1
      have := length_timeouts X k
      rw [hnil] at this
      exact h (BitVec.eq_of_toNat_eq this.symm)
    have hnil : (recordItem X k).timeouts = [] :=
      List.eq_nil_of_length_eq_zero (by rw [length_timeouts, h]; rfl)
    refine cmp_mem_const_step (a := .rdx) (d := 24) (recordItemAt k + 3) rfl hm (by omega)
      (by omega) (at_item hdx 3) (c := 0#64) rfl fun f2 hz _ => ?_
    refine jz_step (l := ".LattestPermitted") 124 rfl rfl hz (fun h3 => ?_) fun h3 => ?_
    · exact yes (hperm.2 ⟨ht, hnil, .inl (optionAt_none h3)⟩) _ f2 ⟨hK, r8, rsi, r11⟩ h9 h10
    have hlk : (recordItem X k).lock = some (qwordAt X (recordItemAt k + 4)).toNat :=
      optionAt_eq h3
    refine cmp_mem_step (r := .r10) (a := .rdx) (d := 32) (recordItemAt k + 4) rfl hm (by omega)
      (by omega) (at_item hdx 4) (v := u) h10 fun f3 hz _ => ?_
    refine jnz_step (l := ".LattestNoFin") 139 rfl rfl hz (fun h4 => no (fun hy => ?_) _ f3
        ⟨hK, r8, rsi, r11⟩ h9 h10)
      fun h4 => ?_
    · rcases (hperm.1 hy).2.2 with hl | hl
      · rw [hlk] at hl; exact nomatch hl
      · rw [hlk] at hl
        exact h4 (BitVec.eq_of_toNat_eq (Option.some.inj hl))
    · exact yes (hperm.2 ⟨ht, hnil, .inr (by rw [hlk, h4])⟩) _ f3 ⟨hK, r8, rsi, r11⟩ h9 h10
  refine label_step (l := ".LattestLockFound") rfl ?_
  refine cmp_mem_const_step (a := .rdx) (d := 8) (recordItemAt k + 1) rfl hm (by omega)
    (by omega) (at_item rfl 1) (c := 0#64) rfl fun f1 hz _ => ?_
  refine jz_step (l := ".LattestPermitTimeout") 117 rfl rfl hz (fun h1 => ?_) fun h1 => ?_
  · exact rest (.inl (optionAt_none h1)) _ f1 ⟨hK, rfl, rfl, rfl⟩ h9 h10 rfl
  have htg : (recordItem X k).target = some (qwordAt X (recordItemAt k + 2)).toNat :=
    optionAt_eq h1
  refine cmp_mem_step (r := .r10) (a := .rdx) (d := 16) (recordItemAt k + 2) rfl hm (by omega)
    (by omega) (at_item rfl 2) (v := u) h10 fun f2 hz _ => ?_
  refine jnz_step (l := ".LattestNoFin") 139 rfl rfl hz (fun h2 => no (fun hy => ?_) _ f2
      ⟨hK, rfl, rfl, rfl⟩ h9 h10)
    fun h2 => ?_
  · rcases (hperm.1 hy).1 with hl | hl
    · rw [htg] at hl; exact nomatch hl
    · rw [htg] at hl
      exact h2 (BitVec.eq_of_toNat_eq (Option.some.inj hl))
  · exact rest (.inr (by rw [htg, h2])) _ f2 ⟨hK, rfl, rfl, rfl⟩ h9 h10 rfl

/-- **The finality pair** (from `.LattestFin` on). -/
private theorem pair_exec (hK : Kept t.regs g) (hdi : t.regs.get64 .rdi = p)
    (hcx : t.regs.get64 .rcx = q) (hm : m holds X and W) (hX : X.length = stateBytes)
    (hW : W.length = 48) {e : Nat} (he : e < blockCapacity) (h8 : g.get64 .r8 = blockAddr p e)
    {v : BitVec 64} (hsi : g.get64 .rsi = v)
    (hcap : (recordItems X).length ≤ recordCapacity)
    (hb : ∀ it ∈ recordItems X, it.timeouts.length ≤ timeoutCapacity) {timeout : Bool}
    (hp : PairCode (recordItems X) (blockChain n X e).h (g.get64 .r11) timeout)
    (hO : Rest n X W e v timeout Out) :
    Runs ⟨stateOf t g f m, (exe).addrOf 78⟩ := by
  have e4 : stateBytes = 6310912 := rfl
  have e5 : blockCapacity = 16 := rfl
  have e6 := blockAt_eq e
  have hprev : (blockChain n X e).previousHeightJustified ↔
      0 < (qwordAt X (blockAt e + 9)).toNat ∧
        (qwordAt X (blockAt e + 9)).toNat + 1 = (qwordAt X (blockAt e + 5)).toNat := Iff.rfl
  -- the pending pair
  have pending : ¬ (blockChain n X e).previousHeightJustified → ∀ g' f, Alike t.regs g g' →
      Runs ⟨stateOf t g' f m, (exe).addrOf 90⟩ := by
    rintro hn g' f ⟨hK, r8, rsi, r11⟩
    rw [← r8] at h8
    rw [← rsi] at hsi
    rw [← r11] at hp
    refine label_step (l := ".LattestPending") rfl ?_
    refine cmp_mem_const_step (a := .r8) (d := 96) (blockAt e + 12) rfl hm (by omega)
      (by omega) (at_item h8 12) (c := 0#64) rfl fun f1 hz _ => ?_
    refine jz_step (l := ".LattestNoFin") 139 rfl rfl hz (fun h => ?_) fun h => ?_
    · refine noFin_exec hK hdi hcx hm hX hW he h8 hsi hcap hb hp hO
        (finalityPair_none _ hn (ite_eq_left h))
    · refine load_step (r := .r9) (a := .r8) (d := 104) (blockAt e + 13) rfl hm (by omega)
        (by omega) (at_item h8 13) ?_
      refine load_step (r := .r10) (a := .r8) (d := 112) (blockAt e + 14) rfl hm (by omega)
        (by omega) (at_item h8 14) ?_
      exact permit_exec hK hdi hcx hm hX hW he h8 hsi hcap hb hp hO rfl rfl
        (finalityPair_pending _ hn (ite_eq_right h))
  refine label_step (l := ".LattestFin") rfl ?_
  refine load_step (r := .r9) (a := .r8) (d := 72) (blockAt e + 9) rfl hm (by omega) (by omega)
    (at_item h8 9) ?_
  refine test_step (a := .r9) rfl (v := qwordAt X (blockAt e + 9)) rfl fun f1 hz => ?_
  refine jz_step (l := ".LattestPending") 90 rfl rfl hz (fun h0 => ?_) fun h0 => ?_
  · refine pending (fun hy => ?_) _ f1 ⟨hK, rfl, rfl, rfl⟩
    have := (hprev.1 hy).1
    rw [h0] at this
    exact absurd this (Nat.lt_irrefl 0)
  have hpos : 0 < (qwordAt X (blockAt e + 9)).toNat := by
    rcases Nat.eq_zero_or_pos (qwordAt X (blockAt e + 9)).toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq h) h0
    · exact h
  refine load_step (r := .rax) (a := .r8) (d := 40) (blockAt e + 5) rfl hm (by omega) (by omega)
    (at_item h8 5) ?_
  refine test_step (a := .rax) rfl (v := qwordAt X (blockAt e + 5)) rfl fun f2 hz => ?_
  refine jz_step (l := ".LattestPending") 90 rfl rfl hz (fun h1 => ?_) fun h1 => ?_
  · refine pending (fun hy => ?_) _ f2 ⟨hK, rfl, rfl, rfl⟩
    have := (hprev.1 hy).2
    rw [h1] at this
    exact absurd this (Nat.succ_ne_zero _)
  obtain ⟨c, hc⟩ : ∃ c, (qwordAt X (blockAt e + 5)).toNat = c + 1 := by
    rcases Nat.eq_zero_or_pos (qwordAt X (blockAt e + 5)).toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq h) h1
    · exact ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
  have hdec := (count_dec hc).1
  refine dec_step (a := .rax) rfl (v := qwordAt X (blockAt e + 5) - 1#64) rfl fun f3 _ => ?_
  refine cmp_step (a := .rax) (b := .r9) rfl (v := qwordAt X (blockAt e + 5) - 1#64)
    (w := qwordAt X (blockAt e + 9)) rfl rfl fun f4 hz _ => ?_
  refine jnz_step (l := ".LattestPending") 90 rfl rfl hz (fun h2 => ?_) fun h2 => ?_
  · refine pending (fun hy => h2 (BitVec.eq_of_toNat_eq ?_)) _ f4 ⟨hK, rfl, rfl, rfl⟩
    have := (hprev.1 hy).2
    rw [hdec]; omega
  have hy : (blockChain n X e).previousHeightJustified := by
    refine hprev.2 ⟨hpos, ?_⟩
    rw [← h2, hdec, hc]
  refine load_step (r := .r10) (a := .r8) (d := 64) (blockAt e + 8) rfl hm (by omega) (by omega)
    (at_item h8 8) ?_
  refine jump_step (l := ".LattestPermit") 95 rfl rfl ?_
  exact permit_exec hK hdi hcx hm hX hW he h8 hsi hcap hb hp hO rfl rfl
    (finalityPair_justified _ hy)

omit [WellFormedLayout (attestProg n)] in
private theorem item_mem {k : Nat} (hk : k < (qwordAt X recordAt).toNat) :
    recordItem X k ∈ recordItems X := List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩

/-- The loop that looks for room for one more root of a timeout (`.LattestTimeoutItem`), in every
item with the height in `r9`. -/
private theorem timeoutRoom_exec (hK : Kept t.regs g) (hdi : t.regs.get64 .rdi = p)
    (hm : m holds X and W) (hX : X.length = stateBytes)
    (hcap : (recordItems X).length ≤ recordCapacity) {h : BitVec 64} (h9 : g.get64 .r9 = h)
    (hc1 : 1 ≤ (qwordAt X recordAt).toNat)
    (hfull : (∃ it ∈ recordItems X, it.height = h.toNat ∧
      timeoutCapacity ≤ it.timeouts.length) → Out 0#64 X W)
    (hnext : (∀ it ∈ recordItems X, it.height = h.toNat →
      it.timeouts.length < timeoutCapacity) →
      ∀ g' f, Alike t.regs g g' → Runs ⟨stateOf t g' f m, (exe).addrOf 78⟩) :
    Runs ⟨stateOf t g f m, (exe).addrOf 67⟩ := by
  have e1 : recordAt = 788646 := rfl
  have e2 : timeoutCapacity = 2 := rfl
  have e3 : recordCapacity = 4 := rfl
  have e4 : stateBytes = 6310912 := rfl
  have hdi' : g.get64 .rdi = p := hK.2.1.trans hdi
  have hc := count_eq X
  have key : ∀ r k, k + (r + 1) = (qwordAt X recordAt).toNat → ∀ (b : BitVec 64) f,
      b.toNat = r + 1 → (∀ i, i < k → (recordItem X i).height = h.toNat →
        (recordItem X i).timeouts.length < timeoutCapacity) →
      Runs ⟨stateOf t ((g.set64 .rax b).set64 .rdx (itemAddr p k)) f m, (exe).addrOf 69⟩ := by
    intro r
    induction r with
    | zero =>
      intro k hk b f hb hlt
      have e5 := recordItemAt_eq k
      have turn : ((recordItem X k).height = h.toNat →
          (recordItem X k).timeouts.length < timeoutCapacity) → ∀ f,
          Runs ⟨stateOf t ((g.set64 .rax b).set64 .rdx (itemAddr p k)) f m,
            (exe).addrOf 74⟩ := by
        intro hok f
        refine label_step (l := ".LattestTimeoutNext") rfl ?_
        refine add_const_step (a := .rdx) (v := 64) rfl (w := itemAddr p (k + 1)) (at_item rfl 8)
          fun f1 => ?_
        refine dec_step (a := .rax) rfl (v := b - 1#64) rfl fun f2 hz => ?_
        refine jnz_step (l := ".LattestTimeoutItem") 69 rfl rfl hz
          (fun h => absurd ((count_dec hb).2.2 rfl) h) fun _ => ?_
        refine hnext ?_ _ f2 ⟨hK, rfl, rfl, rfl⟩
        intro it hit he
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hit
        have hi := List.mem_range.1 hi
        by_cases hik : i < k
        · exact hlt i hik he
        · have : i = k := by omega
          subst this; exact hok he
      refine label_step (l := ".LattestTimeoutItem") rfl ?_
      refine cmp_mem_step (r := .r9) (a := .rdx) (d := 0) (recordItemAt k) rfl hm (by omega)
        (by omega) (at_item rfl 0) (v := h) h9 fun f1 hz _ => ?_
      refine jnz_step (l := ".LattestTimeoutNext") 74 rfl rfl hz
        (fun hne => turn (fun he => absurd (BitVec.eq_of_toNat_eq he) hne) f1) fun he => ?_
      have he' : (recordItem X k).height = h.toNat := congrArg BitVec.toNat he
      refine cmp_mem_const_step (a := .rdx) (d := 40) (recordItemAt k + 5) rfl hm (by omega)
        (by omega) (at_item rfl 5) (c := 2#64) rfl fun f2 _ hlt2 => ?_
      refine jae_step (l := ".LattestReject") 232 rfl rfl hlt2 (fun h2 => ?_) fun h2 => ?_
      · refine reject_exec hK hm (hfull ⟨_, item_mem (by omega), he', ?_⟩)
        rw [length_timeouts]
        exact Nat.not_lt.1 h2
      · refine turn (fun _ => ?_) f2
        rw [length_timeouts]; exact h2
    | succ r ih =>
      intro k hk b f hb hlt
      have e5 := recordItemAt_eq k
      have turn : ((recordItem X k).height = h.toNat →
          (recordItem X k).timeouts.length < timeoutCapacity) → ∀ f,
          Runs ⟨stateOf t ((g.set64 .rax b).set64 .rdx (itemAddr p k)) f m,
            (exe).addrOf 74⟩ := by
        intro hok f
        refine label_step (l := ".LattestTimeoutNext") rfl ?_
        refine add_const_step (a := .rdx) (v := 64) rfl (w := itemAddr p (k + 1)) (at_item rfl 8)
          fun f1 => ?_
        refine dec_step (a := .rax) rfl (v := b - 1#64) rfl fun f2 hz => ?_
        refine jnz_step (l := ".LattestTimeoutItem") 69 rfl rfl hz (fun _ => ?_)
          fun h => absurd ((count_dec hb).2.1 h) (Nat.succ_ne_zero r)
        refine ih (k + 1) (by omega) (b - 1#64) f2 (count_dec hb).1 fun i hi he => ?_
        by_cases hik : i < k
        · exact hlt i hik he
        · have : i = k := by omega
          subst this; exact hok he
      refine label_step (l := ".LattestTimeoutItem") rfl ?_
      refine cmp_mem_step (r := .r9) (a := .rdx) (d := 0) (recordItemAt k) rfl hm (by omega)
        (by omega) (at_item rfl 0) (v := h) h9 fun f1 hz _ => ?_
      refine jnz_step (l := ".LattestTimeoutNext") 74 rfl rfl hz
        (fun hne => turn (fun he => absurd (BitVec.eq_of_toNat_eq he) hne) f1) fun he => ?_
      have he' : (recordItem X k).height = h.toNat := congrArg BitVec.toNat he
      refine cmp_mem_const_step (a := .rdx) (d := 40) (recordItemAt k + 5) rfl hm (by omega)
        (by omega) (at_item rfl 5) (c := 2#64) rfl fun f2 _ hlt2 => ?_
      refine jae_step (l := ".LattestReject") 232 rfl rfl hlt2 (fun h2 => ?_) fun h2 => ?_
      · refine reject_exec hK hm (hfull ⟨_, item_mem (by omega), he', ?_⟩)
        rw [length_timeouts]
        exact Nat.not_lt.1 h2
      · refine turn (fun _ => ?_) f2
        rw [length_timeouts]; exact h2
  obtain ⟨r, hr⟩ : ∃ r, (qwordAt X recordAt).toNat = r + 1 :=
    ⟨(qwordAt X recordAt).toNat - 1, by omega⟩
  refine load_step (r := .rax) (a := .rdi) (d := 6309168) recordAt rfl hm (by omega) (by omega)
    (at_base hdi' recordAt) ?_
  refine lea_step (r := .rdx) (a := .rdi) (d := 6309176) rfl (v := itemAddr p 0)
    (at_base hdi' (recordItemAt 0)) ?_
  exact key r 0 (by omega) _ f hr fun i hi => absurd hi (Nat.not_lt_zero i)

/-- **The height pair** (from `.LattestEntryFound` on), when the items of the record with the same
height have the same `target`. -/
private theorem entry_exec (hK : Kept t.regs g) (hdi : t.regs.get64 .rdi = p)
    (hcx : t.regs.get64 .rcx = q) (hm : m holds X and W) (hX : X.length = stateBytes)
    (hW : W.length = 48) {e : Nat} (he : e < blockCapacity) (h8 : g.get64 .r8 = blockAddr p e)
    {v : BitVec 64} (hsi : g.get64 .rsi = v)
    (hcap : (recordItems X).length ≤ recordCapacity)
    (hb : ∀ it ∈ recordItems X, it.timeouts.length ≤ timeoutCapacity)
    (hsame : ∀ it ∈ recordItems X, ∀ it' ∈ recordItems X, it.height = it'.height →
      it.target = it'.target)
    (habstain : (recordOfItems (recordItems X)).heightPair (blockChain n X e).h
      (blockChain n X e).Th = none → Out 1#64 X W)
    (hfull : (recordOfItems (recordItems X)).heightPair (blockChain n X e).h
        (blockChain n X e).Th = some ((blockChain n X e).h, (blockChain n X e).Th, true) →
      (∃ it ∈ recordItems X, it.height = (blockChain n X e).h ∧
        timeoutCapacity ≤ it.timeouts.length) → Out 0#64 X W)
    (hrest : ∀ timeout, (recordOfItems (recordItems X)).heightPair (blockChain n X e).h
        (blockChain n X e).Th = some ((blockChain n X e).h, (blockChain n X e).Th, timeout) →
      (timeout = true → ∀ it ∈ recordItems X, it.height = (blockChain n X e).h →
        it.timeouts.length < timeoutCapacity) → Rest n X W e v timeout Out) :
    Runs ⟨stateOf t g f m, (exe).addrOf 26⟩ := by
  have e1 : recordAt = 788646 := rfl
  have e2 : timeoutCapacity = 2 := rfl
  have e3 : recordCapacity = 4 := rfl
  have e4 : stateBytes = 6310912 := rfl
  have e5 : blockCapacity = 16 := rfl
  have e6 := blockAt_eq e
  have hdi' : g.get64 .rdi = p := hK.2.1.trans hdi
  have hc := count_eq X
  -- the two quadwords the height pair names
  have hh : (blockChain n X e).h = (qwordAt X (blockAt e + 5)).toNat := rfl
  have hT : (blockChain n X e).Th = (qwordAt X (blockAt e + 6)).toNat := rfl
  -- no item has the height
  have none' : ¬ Has (recordItems X) (blockChain n X e).h → ∀ g' f, Kept t.regs g' →
      g'.get64 .r8 = blockAddr p e → g'.get64 .rsi = v → g'.get64 .r11 = 1#64 →
      Runs ⟨stateOf t g' f m, (exe).addrOf 78⟩ := by
    intro hno g' f hK h8 hsi h11
    exact pair_exec hK hdi hcx hm hX hW he h8 hsi hcap hb (timeout := false)
      (.inr (.inl ⟨h11, rfl, hno⟩)) (hrest false (heightPair_new hno) fun h => absurd h (by decide))
  refine label_step (l := ".LattestEntryFound") rfl ?_
  refine load_step (r := .r9) (a := .r8) (d := 40) (blockAt e + 5) rfl hm (by omega) (by omega)
    (at_item h8 5) ?_
  refine const_step (r := .r11) (v := 1) rfl (c := 1#64) rfl ?_
  refine load_step (r := .rax) (a := .rdi) (d := 6309168) recordAt rfl hm (by omega) (by omega)
    (at_base hdi' recordAt) ?_
  refine test_step (a := .rax) rfl (v := qwordAt X recordAt) rfl fun f1 hz => ?_
  refine jz_step (l := ".LattestFin") 78 rfl rfl hz (fun h0 => ?_) fun h0 => ?_
  · refine none' (hh ▸ not_has_of_scan fun i hi => ?_) _ f1 hK h8 hsi rfl
    rw [h0] at hi
    exact absurd hi (Nat.not_lt_zero i)
  have hc1 : 1 ≤ (qwordAt X recordAt).toNat := by
    rcases Nat.eq_zero_or_pos (qwordAt X recordAt).toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq h) h0
    · exact h
  refine lea_step (r := .rdx) (a := .rdi) (d := 6309176) rfl (at_base hdi' 788647) ?_
  refine scan_exec (i := 33) (found := 40) (again := ".LattestHeight")
    (foundLabel := ".LattestHeightFound") (a := .rdx) (k := .r9) (stride := 64)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) 788647 8
    (qwordAt X recordAt).toNat rfl (by omega) (by omega) (by omega) hm hc1 rfl rfl
    (fun k a f hk hlt hx => ?_) fun a y f hno => ?_
  case refine_2 =>
    refine jump_step (l := ".LattestFin") 78 rfl rfl ?_
    exact none' (hh ▸ not_has_of_scan fun i hi => hno i hi) _ f hK h8 hsi rfl
  -- the first item with the height; `rdx` points to it
  have hit := firstItem_of_scan (B := X) hk (fun i hi => hlt i hi) hx
  replace hit : firstItem (recordItems X) (blockChain n X e).h = some (recordItem X k) := hit
  have hhas := has_of_firstItem hit
  have hpair := heightPair_item (T := (blockChain n X e).Th) hit
  have e7 := recordItemAt_eq k
  have hkh : (recordItem X k).height = (blockChain n X e).h :=
    of_decide_eq_true (List.find?_some hit :)
  refine label_step (l := ".LattestHeightFound") rfl ?_
  refine load_step (r := .r10) (a := .r8) (d := 48) (blockAt e + 6) rfl hm (by omega) (by omega)
    (at_item h8 6) ?_
  -- the room for a timeout, and the end of the height pair
  have room : ¬ ((recordItem X k).lock ≠ none ∧
        (recordItem X k).lock ≠ some (blockChain n X e).Th) →
      ¬ ((recordItem X k).target = some (blockChain n X e).Th ∨
        (blockChain n X e).Th ∈ (recordItem X k).timeouts) →
      ∀ g' f, Kept t.regs g' → g'.get64 .r8 = blockAddr p e → g'.get64 .rsi = v →
      g'.get64 .r9 = qwordAt X (blockAt e + 5) →
      (((recordItem X k).target = none ∧ g'.get64 .r11 = 0#64) ∨
        ((recordItem X k).target ≠ none ∧ g'.get64 .r11 = 2#64)) →
      Runs ⟨stateOf t g' f m, (exe).addrOf 64⟩ := by
    intro hl ht g' f hK h8 hsi h9 h11
    rw [ite_eq_right hl, ite_eq_right ht] at hpair
    refine label_step (l := ".LattestTimeoutRoom") rfl ?_
    refine test_step (a := .r11) rfl (v := g'.get64 .r11) rfl fun f1 hz => ?_
    refine jz_step (l := ".LattestFin") 78 rfl rfl hz (fun h => ?_) fun h => ?_
    · rcases h11 with ⟨htn, -⟩ | ⟨-, h2⟩
      · rw [ite_eq_left htn] at hpair
        refine pair_exec hK hdi hcx hm hX hW he h8 hsi hcap hb (timeout := false)
          (.inl ⟨h, rfl, hhas, fun it hit' hih => ?_⟩)
          (hrest false hpair fun h => absurd h (by decide))
        rw [hsame it hit' _ (item_mem hk) (hih.trans hkh.symm)]
        exact htn
      · rw [h2] at h; exact absurd h (by decide)
    · rcases h11 with ⟨-, h2⟩ | ⟨htn, h2⟩
      · exact absurd h2 h
      rw [ite_eq_right htn] at hpair
      refine timeoutRoom_exec hK hdi hm hX hcap h9 hc1 (fun hf => hfull hpair hf)
        fun hok g'' f2 ha => ?_
      refine pair_exec ha.1 hdi hcx hm hX hW he (ha.2.1.trans h8) (ha.2.2.1.trans hsi) hcap hb
        (timeout := true) (.inr (.inr ⟨ha.2.2.2.trans h2, rfl, hhas, fun it hit' hih =>
          ⟨?_, hok it hit' hih⟩⟩)) (hrest true hpair fun _ => hok)
      rw [hsame it hit' _ (item_mem hk) (hih.trans hkh.symm)]
      exact htn
  -- the roots of the timeouts
  have timeouts : ¬ ((recordItem X k).lock ≠ none ∧
        (recordItem X k).lock ≠ some (blockChain n X e).Th) →
      (recordItem X k).target ≠ some (blockChain n X e).Th →
      ∀ g' f, Kept t.regs g' → g'.get64 .r8 = blockAddr p e → g'.get64 .rsi = v →
      g'.get64 .r9 = qwordAt X (blockAt e + 5) → g'.get64 .r10 = qwordAt X (blockAt e + 6) →
      g'.get64 .rdx = itemAddr p k →
      (((recordItem X k).target = none ∧ g'.get64 .r11 = 0#64) ∨
        ((recordItem X k).target ≠ none ∧ g'.get64 .r11 = 2#64)) →
      Runs ⟨stateOf t g' f m, (exe).addrOf 53⟩ := by
    intro hl ht g' f hK h8 hsi h9 h10 hdx h11
    have hlen := length_timeouts X k
    have hmem : (blockChain n X e).Th ∈ (recordItem X k).timeouts ↔
        ∃ i, i < (qwordAt X (recordItemAt k + 5)).toNat ∧
          qwordAt X (recordItemAt k + 6 + 1 * i) = qwordAt X (blockAt e + 6) := by
      rw [hT]
      simp only [recordItem, List.mem_map, List.mem_range, Nat.one_mul]
      exact exists_congr fun i => and_congr_right fun _ =>
        ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => congrArg BitVec.toNat h⟩
    have hle : (qwordAt X (recordItemAt k + 5)).toNat ≤ timeoutCapacity := by
      rw [← hlen]; exact hb _ (item_mem hk)
    refine label_step (l := ".LattestTimeouts") rfl ?_
    refine load_step (r := .rax) (a := .rdx) (d := 40) (recordItemAt k + 5) rfl hm (by omega)
      (by omega) (at_item hdx 5) ?_
    refine test_step (a := .rax) rfl (v := qwordAt X (recordItemAt k + 5)) rfl fun f1 hz => ?_
    refine jz_step (l := ".LattestTimeoutRoom") 64 rfl rfl hz (fun h0 => ?_) fun h0 => ?_
    · refine room hl (fun h => h.elim ht fun h => ?_) _ f1 hK h8 hsi h9 h11
      obtain ⟨i, hi, -⟩ := hmem.1 h
      rw [h0] at hi
      exact absurd hi (Nat.not_lt_zero i)
    refine add_const_step (a := .rdx) (v := 48) rfl
      (w := p + BitVec.ofNat 64 (8 * (recordItemAt k + 6))) (at_item hdx 6) fun f2 => ?_
    refine scan_exec (i := 58) (found := 229) (again := ".LattestTimeout")
      (foundLabel := ".LattestAbstain") (a := .rdx) (k := .r10) (stride := 8)
      rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (recordItemAt k + 6) 1
      (qwordAt X (recordItemAt k + 5)).toNat rfl (by omega) (by omega) (by omega) hm ?_ rfl rfl
      (fun i a f hi _ hx => ?_) fun a y f hno => ?_
    · rcases Nat.eq_zero_or_pos (qwordAt X (recordItemAt k + 5)).toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq h) h0
      · exact h
    · refine abstain_exec hK hm (habstain ?_)
      rw [hpair, ite_eq_right hl]
      exact ite_eq_left (.inr (hmem.2 ⟨i, hi, hx.trans h10⟩))
    · refine room hl (fun h => h.elim ht fun h => ?_) _ f hK h8 hsi h9 h11
      obtain ⟨i, hi, hx⟩ := hmem.1 h
      exact hno i hi (hx.trans h10.symm)
  -- the `target`
  have target : ¬ ((recordItem X k).lock ≠ none ∧
        (recordItem X k).lock ≠ some (blockChain n X e).Th) →
      ∀ g' f, Kept t.regs g' → g'.get64 .r8 = blockAddr p e → g'.get64 .rsi = v →
      g'.get64 .r9 = qwordAt X (blockAt e + 5) → g'.get64 .r10 = qwordAt X (blockAt e + 6) →
      g'.get64 .rdx = itemAddr p k → Runs ⟨stateOf t g' f m, (exe).addrOf 46⟩ := by
    intro hl g' f hK h8 hsi h9 h10 hdx
    refine label_step (l := ".LattestTarget") rfl (clear_step (a := .r11) rfl fun f1 => ?_)
    refine cmp_mem_const_step (a := .rdx) (d := 8) (recordItemAt k + 1) rfl hm (by omega)
      (by omega) (at_item hdx 1) (c := 0#64) rfl fun f2 hz _ => ?_
    refine jz_step (l := ".LattestTimeouts") 53 rfl rfl hz (fun h1 => ?_) fun h1 => ?_
    · have htn : (recordItem X k).target = none := optionAt_none h1
      exact timeouts hl (by rw [htn]; exact fun h => nomatch h) _ f2 hK h8 hsi h9 h10 hdx
        (.inl ⟨htn, rfl⟩)
    have htg : (recordItem X k).target = some (qwordAt X (recordItemAt k + 2)).toNat :=
      optionAt_eq h1
    refine cmp_mem_step (r := .r10) (a := .rdx) (d := 16) (recordItemAt k + 2) rfl hm (by omega)
      (by omega) (at_item hdx 2) (v := qwordAt X (blockAt e + 6)) h10 fun f3 hz _ => ?_
    refine jz_step (l := ".LattestAbstain") 229 rfl rfl hz (fun h2 => ?_) fun h2 => ?_
    · refine abstain_exec hK hm (habstain ?_)
      rw [hpair, ite_eq_right hl]
      exact ite_eq_left (.inl (by rw [htg, h2, hT]))
    · refine const_step (r := .r11) (v := 2) rfl (c := 2#64) rfl ?_
      refine timeouts hl (fun h => h2 (BitVec.eq_of_toNat_eq ?_)) _ f3 hK h8 hsi h9 h10 hdx
        (.inr ⟨by rw [htg]; exact Option.some_ne_none _, rfl⟩)
      rw [htg] at h
      exact Option.some.inj h
  -- the `lock`
  refine cmp_mem_const_step (a := .rdx) (d := 24) (recordItemAt k + 3) rfl hm (by omega)
    (by omega) (at_item rfl 3) (c := 0#64) rfl fun f2 hz _ => ?_
  refine jz_step (l := ".LattestTarget") 46 rfl rfl hz (fun h3 => ?_) fun h3 => ?_
  · exact target (fun h => h.1 (optionAt_none h3)) _ f2 hK h8 hsi rfl rfl rfl
  have hlk : (recordItem X k).lock = some (qwordAt X (recordItemAt k + 4)).toNat := optionAt_eq h3
  refine cmp_mem_step (r := .r10) (a := .rdx) (d := 32) (recordItemAt k + 4) rfl hm (by omega)
    (by omega) (at_item rfl 4) (v := qwordAt X (blockAt e + 6)) rfl fun f3 hz _ => ?_
  refine jnz_step (l := ".LattestAbstain") 229 rfl rfl hz (fun h4 => ?_) fun h4 => ?_
  · refine abstain_exec hK hm (habstain ?_)
    rw [hpair]
    refine ite_eq_left ⟨by rw [hlk]; exact Option.some_ne_none _, fun h => h4 ?_⟩
    rw [hlk] at h
    exact BitVec.eq_of_toNat_eq (Option.some.inj h)
  · exact target (fun h => h.2 (by rw [hlk, h4, hT])) _ f3 hK h8 hsi rfl rfl rfl

/-- **What the procedure of the attestation duty leaves**, for the concrete state `B`, the validator
`v` and the root `src` of the source, when it returns `c` in `rax` with the bytes `X` of the
concrete state and `W` of the attestation output: `attestValue` at the abstract value of `B`
rejects (0), signs nothing (1), or signs the attestation the attestation output stands for and
leaves the heights of the record `X` holds (2). -/
@[expose] public def AttestOutcome (n : Nat) (B : List UInt8) (v src c : BitVec 64)
    (X W : List UInt8) : Prop :=
  W.length = 8 * itemQwords ∧
  ((c = 0#64 ∧ X = B ∧
      ∀ hv : v.toNat < n, attestValue (absNodeValue n B) ⟨v.toNat, hv⟩ src.toNat = none) ∨
    (c = 1#64 ∧ X = B ∧ ∃ hv : v.toNat < n,
      attestValue (absNodeValue n B) ⟨v.toNat, hv⟩ src.toNat = some (absNodeValue n B, none)) ∨
    (c = 2#64 ∧ RecordOnly B X ∧ (recordItems X).length ≤ recordCapacity ∧
      (∀ it ∈ recordItems X, it.timeouts.length ≤ timeoutCapacity) ∧
      ∃ (hv : v.toNat < n) (a : FG.Att n),
        attestValue (absNodeValue n B) ⟨v.toNat, hv⟩ src.toNat =
          some ({ absNodeValue n B with record := recordItems X }, some a) ∧
        absItem? n (itemAt W 0) = some a))

/-- **The execution of the attestation duty of the FG**, on the concrete state `B` at `p` with the
attestation output `W` at `q`: it returns, with the guarantees of the calling convention, and what
it leaves is `AttestOutcome`. -/
public theorem attest_exec (hn : n < 2 ^ 64) (B W : List UInt8) {v src : BitVec 64}
    (hB : B.length = stateBytes) (hW : W.length = 8 * itemQwords)
    (hc : blockCount B ≤ blockCapacity) (hcap : (recordItems B).length ≤ recordCapacity)
    (hb : ∀ it ∈ recordItems B, it.timeouts.length ≤ timeoutCapacity)
    (hsame : ∀ it ∈ recordItems B, ∀ it' ∈ recordItems B, it.height = it'.height →
      it.target = it'.target)
    (hdi : t.regs.rdi.toBitVec = p) (hsi : t.regs.rsi.toBitVec = v)
    (hdx : t.regs.rdx.toBitVec = src) (hcx : t.regs.rcx.toBitVec = q)
    (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Eq (B.At p) ⋆ (Eq (W.At q) ⋆ R))) :
    Eventually (step1 exe) (Returned t ra p q R (AttestOutcome n B v src))
      ⟨t, (exe).addrOf 0⟩ := by
  have e4 : stateBytes = 6310912 := rfl
  have e5 : blockCapacity = 16 := rfl
  have hm := third hmem
  have hK : Kept t.regs t.regs := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hnn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn
  have hcnt : (qwordAt B 97).toNat = blockCount B := rfl
  show Eventually (step1 exe) _ ⟨stateOf t t.regs t.status t.dmem, _⟩
  refine label_step (l := "attest") rfl ?_
  refine const_step (r := .rax) (v := .ofNat n) rfl (c := BitVec.ofNat 64 n)
    Int64.toBitVec_ofNat' ?_
  refine cmp_step (a := .rsi) (b := .rax) rfl (v := v) (w := BitVec.ofNat 64 n) hsi rfl
    fun f1 _ hlt => ?_
  rw [hnn] at hlt
  refine jae_step (l := ".LattestReject") 232 rfl rfl hlt (fun h => ?_) fun hv => ?_
  · exact reject_exec hK hm ⟨hW, .inl ⟨rfl, rfl, fun hv => absurd hv h⟩⟩
  -- the call is rejected when there is no source or no entry
  have rejected : attestValue (absNodeValue n B) ⟨v.toNat, hv⟩ src.toNat = none → ∀ g f,
      Kept t.regs g →
      Eventually (step1 exe) (Returned t ra p q R (AttestOutcome n B v src))
        ⟨stateOf t g f t.dmem, (exe).addrOf 232⟩ := fun h g f hK =>
    reject_exec hK hm ⟨hW, .inl ⟨rfl, rfl, fun _ => h⟩⟩
  refine load_step (r := .rax) (a := .rdi) (d := 776) 97 rfl hm (by omega) (by omega)
    (at_base hdi 97) ?_
  refine test_step (a := .rax) rfl (v := qwordAt B 97) rfl fun f2 hz => ?_
  refine jz_step (l := ".LattestReject") 232 rfl rfl hz (fun h0 => ?_) fun h0 => ?_
  · refine rejected (attestValue_no_source (fun i hi => ?_) _) _ f2 hK
    rw [← hcnt, h0] at hi
    exact absurd hi (Nat.not_lt_zero i)
  have hc1 : 1 ≤ blockCount B := by
    rcases Nat.eq_zero_or_pos (qwordAt B 97).toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq h) h0
    · exact h
  refine lea_step (r := .r8) (a := .rdi) (d := 816) rfl (at_base hdi 102) ?_
  refine scan_exec (i := 8) (found := 15) (again := ".LattestSource")
    (foundLabel := ".LattestSourceFound") (a := .r8) (k := .rdx) (stride := 393336)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) 102 49167
    (blockCount B) rfl (by omega) (by omega) (by omega) hm hc1 rfl rfl
    (fun k a f hk hlt hx => ?_) fun a y f hno => ?_
  case refine_2 =>
    refine jump_step (l := ".LattestReject") 232 rfl rfl ?_
    exact rejected (attestValue_no_source (fun i hi h => hno i hi (h.trans hdx.symm)) _) _ f hK
  have hlt' : ∀ i, i < k → qwordAt B (102 + 49167 * i) ≠ src :=
    fun i hi h => hlt i hi (h.trans hdx.symm)
  have hx' : qwordAt B (102 + 49167 * k) = src := hx.trans hdx
  have e6 := blockAt_eq k
  refine label_step (l := ".LattestSourceFound") rfl ?_
  refine load_step (r := .rdx) (a := .r8) (d := 48) (blockAt k + 6) rfl hm (by omega) (by omega)
    (at_item rfl 6) ?_
  refine load_step (r := .rax) (a := .rdi) (d := 776) 97 rfl hm (by omega) (by omega)
    (at_base hdi 97) ?_
  refine lea_step (r := .r8) (a := .rdi) (d := 816) rfl (at_base hdi 102) ?_
  refine scan_exec (i := 19) (found := 26) (again := ".LattestEntry")
    (foundLabel := ".LattestEntryFound") (a := .r8) (k := .rdx) (stride := 393336)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) 102 49167
    (blockCount B) rfl (by omega) (by omega) (by omega) hm hc1 rfl rfl
    (fun e a f he helt hex => ?_) fun a y f hno => ?_
  case refine_2 =>
    refine jump_step (l := ".LattestReject") 232 rfl rfl ?_
    exact rejected (attestValue_no_entry hk hlt' hx' (fun i hi => hno i hi) _) _ f hK
  have hent := entry_of_scan (n := n) hk hlt' hx' he (fun i hi => helt i hi) hex
  refine entry_exec hK hdi hcx hm hB hW (e := e) (by omega) rfl hsi hcap hb hsame
    (fun h => ?_) (fun hp hf => ?_) fun timeout hp hr fin hf => ⟨fun hroom => ?_, fun hroom => ?_⟩
  · exact ⟨hW, .inr (.inl ⟨rfl, rfl, hv, hent.abstain h _⟩)⟩
  · obtain ⟨it, hit, hh, hlen⟩ := hf
    exact ⟨hW, .inl ⟨rfl, rfl, fun _ => hent.full hp _ hit hh hlen⟩⟩
  · exact ⟨hW, .inl ⟨rfl, rfl, fun _ => hent.noRoom hp hf _ hroom⟩⟩
  · intro Y W' ho hi hl hit
    have hval := hent.signed hp hf ⟨v.toNat, hv⟩ hb hr hroom
    have hi' : recordItems Y = recordAttValue (recordItems B)
        (⟨⟨v.toNat, hv⟩, (blockChain n B e).h, (blockChain n B e).Th, timeout, fin⟩ :
          FG.Att n) := by rw [hi, recordAttValue_eq]
    refine ⟨hl, .inr (.inr ⟨rfl, ho, ?_, ?_, hv, _, ?_, hit hv⟩)⟩
    · rw [hi', length_recordAttValue]; exact hroom
    · rw [hi']; exact timeouts_recordAttValue hb hr
    · rw [hi']; exact hval

end

end GoldilocksAsm
