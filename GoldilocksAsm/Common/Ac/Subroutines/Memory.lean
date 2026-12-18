module

public import GoldilocksAsm.Common.Machine.Subroutine
public import GoldilocksAsm.Common.ConcreteState.Basic

/-! # The memory and the registers a subroutine of the AC works with

The subroutines the calls of the AC share work with three pieces of memory that do not overlap: the
concrete state, the tables of the call, and the stack below the tables. `Setup` says that the
registers point to them and the memory holds them, and `StateSetup` says it of the concrete state
and the stack alone, for a subroutine that reads no table. `call_sub` and `call_state` make a call:
what they ask for is the run of the subroutine from its first directive, with the return address on
the stack. Nothing in this file defines how an instruction executes. -/

public section

namespace GoldilocksAsm

open Kraken (WellFormedLayout)
open Std.ExtHashMap

/-- The registers a call can write but `rsi`, `rdi` and the stack pointer. `.LlockSet`, and the
subroutines that call it, write all of them. -/
@[expose] def lockRegs : List Reg64 := [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11]

/-- `rdi` points to the concrete state `B`, at `p`; `rsi` to the tables `T`, at `q`; and `rsp` to
the quadword `k` of the stack `S`, at `w`. The tables start with a block table; a call of the AC
that reads the locks or a view has a view table and a lock table after it. -/
structure Setup (p q w : BitVec 64) (R : Mem 64 → Prop) (g : Reg64s) (m : Mem 64)
    (B T S : List UInt8) (k : Nat) : Prop where
  mem : m =⋆ Eq (B.At p) ⋆ (Eq (T.At q) ⋆ (Eq (S.At w) ⋆ R))
  rdi : g.get64 .rdi = p
  rsi : g.get64 .rsi = q
  rsp : g.get64 .rsp = w + BitVec.ofNat 64 (8 * k)
  stateLength : B.length = 6310912
  tableLength : 168 ≤ T.length
  tableLe : T.length ≤ 2 ^ 64
  stackLength : S.length ≤ 2 ^ 64

-- The sizes of a concrete state, of a block table and of all the tables of a call, in bytes.
example : stateBytes = 6310912 ∧ 8 * tableQwords = 168 ∧
    8 * (lockTableAt + lockTableQwords) = 9464 := ⟨rfl, rfl, rfl⟩

namespace Setup

variable {p q w : BitVec 64} {R : Mem 64 → Prop} {g : Reg64s} {m : Mem 64} {B T S : List UInt8}
  {k : Nat}

/-- The memory with the tables first. -/
theorem table (h : Setup p q w R g m B T S k) :
    m =⋆ Eq (T.At q) ⋆ (Eq (B.At p) ⋆ (Eq (S.At w) ⋆ R)) := swap h.mem

/-- The memory with the stack first. -/
theorem stack (h : Setup p q w R g m B T S k) :
    m =⋆ Eq (S.At w) ⋆ (Eq (B.At p) ⋆ (Eq (T.At q) ⋆ R)) := by
  have h1 := h.mem
  rw [sep_comm_l (Eq (T.At q))] at h1
  exact swap h1

theorem stateLe (h : Setup p q w R g m B T S k) : B.length ≤ 2 ^ 64 := by rw [h.stateLength]; decide

/-- Other registers have changed. -/
theorem regs (h : Setup p q w R g m B T S k) {g' : Reg64s} (h1 : g'.get64 .rdi = g.get64 .rdi)
    (h2 : g'.get64 .rsi = g.get64 .rsi) (h3 : g'.get64 .rsp = g.get64 .rsp) :
    Setup p q w R g' m B T S k :=
  { h with rdi := h1.trans h.rdi, rsi := h2.trans h.rsi, rsp := h3.trans h.rsp }

theorem keeps (h : Setup p q w R g m B T S k) {l : List Reg64} {g' : Reg64s} (hk : Keeps l g g')
    (hl : .rdi ∉ l ∧ .rsi ∉ l ∧ .rsp ∉ l) : Setup p q w R g' m B T S k :=
  h.regs (hk _ hl.1) (hk _ hl.2.1) (hk _ hl.2.2)

/-- The concrete state has been written. -/
theorem setState (h : Setup p q w R g m B T S k) {m' : Mem 64} {B' : List UInt8}
    (hm : m' =⋆ Eq (B'.At p) ⋆ (Eq (T.At q) ⋆ (Eq (S.At w) ⋆ R))) (hl : B'.length = B.length) :
    Setup p q w R g m' B' T S k :=
  { h with mem := hm, stateLength := hl.trans h.stateLength }

/-- The tables have been written. -/
theorem setTable (h : Setup p q w R g m B T S k) {m' : Mem 64} {T' : List UInt8}
    (hm : m' =⋆ Eq (T'.At q) ⋆ (Eq (B.At p) ⋆ (Eq (S.At w) ⋆ R))) (hl : T'.length = T.length) :
    Setup p q w R g m' B T' S k :=
  { h with
    mem := swap hm
    tableLength := by rw [hl]; exact h.tableLength
    tableLe := by rw [hl]; exact h.tableLe }

/-- The stack has been written. -/
theorem setStack (h : Setup p q w R g m B T S k) {m' : Mem 64} {S' : List UInt8}
    (hm : m' =⋆ Eq (S'.At w) ⋆ (Eq (B.At p) ⋆ (Eq (T.At q) ⋆ R))) (hl : S'.length = S.length) :
    Setup p q w R g m' B T S' k :=
  { h with
    mem := by rw [sep_comm_l (Eq (T.At q))]; exact swap hm
    stackLength := by rw [hl]; exact h.stackLength }

/-- The stack pointer has moved. -/
theorem move (h : Setup p q w R g m B T S k) (k' : Nat) :
    Setup p q w R (g.set64 .rsp (w + BitVec.ofNat 64 (8 * k'))) m B T S k' :=
  { h with rdi := h.rdi, rsi := h.rsi, rsp := rfl }

/-- A register is back from the stack. -/
theorem pop (h : Setup p q w R g m B T S k) (r : Reg64) (hr : .rdi ≠ r ∧ .rsi ≠ r ∧ .rsp ≠ r)
    (v : BitVec 64) :
    Setup p q w R ((g.set64 .rsp (w + BitVec.ofNat 64 (8 * (k + 1)))).set64 r v) m B T S (k + 1) :=
  (h.move (k + 1)).regs (get64_set64_ne _ _ hr.1) (get64_set64_ne _ _ hr.2.1)
    (get64_set64_ne _ _ hr.2.2)

end Setup

/-- `rdi` points to the concrete state `B`, at `p`, and `rsp` to the quadword `k` of the stack `S`,
at `w`. -/
structure StateSetup (p w : BitVec 64) (R : Mem 64 → Prop) (g : Reg64s) (m : Mem 64)
    (B S : List UInt8) (k : Nat) : Prop where
  mem : m =⋆ Eq (B.At p) ⋆ (Eq (S.At w) ⋆ R)
  rdi : g.get64 .rdi = p
  rsp : g.get64 .rsp = w + BitVec.ofNat 64 (8 * k)
  stateLength : B.length = 6310912
  stackLength : S.length ≤ 2 ^ 64

namespace StateSetup

variable {p q w : BitVec 64} {R : Mem 64 → Prop} {g : Reg64s} {m : Mem 64} {B T S : List UInt8}
  {k : Nat}

/-- The memory with the stack first. -/
theorem stack (h : StateSetup p w R g m B S k) :
    m =⋆ Eq (S.At w) ⋆ (Eq (B.At p) ⋆ R) := swap h.mem

theorem stateLe (h : StateSetup p w R g m B S k) : B.length ≤ 2 ^ 64 := by
  rw [h.stateLength]; decide

/-- Other registers have changed. -/
theorem regs (h : StateSetup p w R g m B S k) {g' : Reg64s} (h1 : g'.get64 .rdi = g.get64 .rdi)
    (h3 : g'.get64 .rsp = g.get64 .rsp) : StateSetup p w R g' m B S k :=
  { h with rdi := h1.trans h.rdi, rsp := h3.trans h.rsp }

theorem keeps (h : StateSetup p w R g m B S k) {l : List Reg64} {g' : Reg64s} (hk : Keeps l g g')
    (hl : .rdi ∉ l ∧ .rsp ∉ l) : StateSetup p w R g' m B S k :=
  h.regs (hk _ hl.1) (hk _ hl.2)

/-- The concrete state has been written. -/
theorem setState (h : StateSetup p w R g m B S k) {m' : Mem 64} {B' : List UInt8}
    (hm : m' =⋆ Eq (B'.At p) ⋆ (Eq (S.At w) ⋆ R)) (hl : B'.length = B.length) :
    StateSetup p w R g m' B' S k :=
  { h with mem := hm, stateLength := hl.trans h.stateLength }

/-- The stack has been written. -/
theorem setStack (h : StateSetup p w R g m B S k) {m' : Mem 64} {S' : List UInt8}
    (hm : m' =⋆ Eq (S'.At w) ⋆ (Eq (B.At p) ⋆ R)) (hl : S'.length = S.length) :
    StateSetup p w R g m' B S' k :=
  { h with mem := swap hm, stackLength := by rw [hl]; exact h.stackLength }

/-- The stack pointer has moved. -/
theorem move (h : StateSetup p w R g m B S k) (k' : Nat) :
    StateSetup p w R (g.set64 .rsp (w + BitVec.ofNat 64 (8 * k'))) m B S k' :=
  { h with rdi := h.rdi, rsp := rfl }

end StateSetup

/-- The concrete state and the stack of a call that also has tables. -/
theorem Setup.state {p q w : BitVec 64} {R : Mem 64 → Prop} {g : Reg64s} {m : Mem 64}
    {B T S : List UInt8} {k : Nat} (h : Setup p q w R g m B T S k) :
    StateSetup p w (Eq (T.At q) ⋆ R) g m B S k where
  mem := by rw [sep_comm_l (Eq (S.At w))]; exact h.mem
  rdi := h.rdi
  rsp := h.rsp
  stateLength := h.stateLength
  stackLength := h.stackLength

/-- The tables are back, when `rsi` points to them. -/
theorem StateSetup.tables {p q w : BitVec 64} {R : Mem 64 → Prop} {g : Reg64s} {m : Mem 64}
    {B T S : List UInt8} {k : Nat} (h : StateSetup p w (Eq (T.At q) ⋆ R) g m B S k)
    (h1 : g.get64 .rsi = q) (h2 : 168 ≤ T.length) (h3 : T.length ≤ 2 ^ 64) :
    Setup p q w R g m B T S k where
  mem := by rw [sep_comm_l (Eq (T.At q))]; exact h.mem
  rdi := h.rdi
  rsi := h1
  rsp := h.rsp
  stateLength := h.stateLength
  tableLength := h2
  tableLe := h3
  stackLength := h.stackLength

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {i : Nat}
  {s : MachineData} {f : StatusFlags} {p q w : BitVec 64} {R : Mem 64 → Prop} {g : Reg64s}
  {m : Mem 64} {B T S : List UInt8} {k : Nat}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

/-- **A call.** The subroutine at the index `n` runs with the return address on the stack. -/
theorem call_sub {l : String} (n : Nat)
    (hd : P[i]? = some (ins (.call (.rel (.sub (.label l) .after_current_instruction)))))
    (hn : P.findIdx? (·.isLabel l) = some n) (h : Setup p q w R g m B T S (k + 1))
    (hk : 8 * (k + 1) ≤ S.length)
    (hrun : ∀ (m' : Mem 64) (S' : List UInt8),
      Setup p q w R (g.set64 .rsp (w + BitVec.ofNat 64 (8 * k))) m' B T S' k →
      SameAbove (k + 1) S S' → qwordAt S' k = ((exe).addrOf (i + 1)).toBitVec →
      Runs ⟨stateOf s (g.set64 .rsp (w + BitVec.ofNat 64 (8 * k))) f m', (exe).addrOf n⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  call_step n hd hn h.stack (by omega) h.stackLength h.rsp fun m' hm' =>
    hrun m' _ ((h.setStack hm' (length_setQword _ (by omega))).move k)
      (SameAbove.set _ (by omega) (Nat.lt_succ_self k)) (qwordAt_setQword_self _ (by omega))

/-- **A return**, with the registers back for the caller. -/
theorem return_sub {ra : Int64} (hd : P[i]? = some (ins .ret)) (h : Setup p q w R g m B T S k)
    (hk : 8 * (k + 1) ≤ S.length) (hra : qwordAt S k = ra.toBitVec)
    (hrun : Setup p q w R (g.set64 .rsp (w + BitVec.ofNat 64 (8 * (k + 1)))) m B T S (k + 1) →
      Runs ⟨stateOf s (g.set64 .rsp (w + BitVec.ofNat 64 (8 * (k + 1)))) f m, ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  return_step hd h.stack (by omega) h.stackLength h.rsp hra (hrun (h.move (k + 1)))

/-- A call of a subroutine that reads no table. -/
theorem call_state {l : String} (n : Nat)
    (hd : P[i]? = some (ins (.call (.rel (.sub (.label l) .after_current_instruction)))))
    (hn : P.findIdx? (·.isLabel l) = some n) (h : StateSetup p w R g m B S (k + 1))
    (hk : 8 * (k + 1) ≤ S.length)
    (hrun : ∀ (m' : Mem 64) (S' : List UInt8),
      StateSetup p w R (g.set64 .rsp (w + BitVec.ofNat 64 (8 * k))) m' B S' k →
      SameAbove (k + 1) S S' → qwordAt S' k = ((exe).addrOf (i + 1)).toBitVec →
      Runs ⟨stateOf s (g.set64 .rsp (w + BitVec.ofNat 64 (8 * k))) f m', (exe).addrOf n⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  call_step n hd hn h.stack (by omega) h.stackLength h.rsp fun m' hm' =>
    hrun m' _ ((h.setStack hm' (length_setQword _ (by omega))).move k)
      (SameAbove.set _ (by omega) (Nat.lt_succ_self k)) (qwordAt_setQword_self _ (by omega))

/-- The return of a subroutine that reads no table. -/
theorem return_state {ra : Int64} (hd : P[i]? = some (ins .ret)) (h : StateSetup p w R g m B S k)
    (hk : 8 * (k + 1) ≤ S.length) (hra : qwordAt S k = ra.toBitVec)
    (hrun : StateSetup p w R (g.set64 .rsp (w + BitVec.ofNat 64 (8 * (k + 1)))) m B S (k + 1) →
      Runs ⟨stateOf s (g.set64 .rsp (w + BitVec.ofNat 64 (8 * (k + 1)))) f m, ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  return_step hd h.stack (by omega) h.stackLength h.rsp hra (hrun (h.move (k + 1)))

/-- The registers of a state get a name, so that what is known of them can be stated apart. -/
theorem regs_named {pc : Int64}
    (h : ∀ g', g' = g → Runs ⟨stateOf s g' f m, pc⟩) : Runs ⟨stateOf s g f m, pc⟩ :=
  h g rfl

/-- `pushq %a`, with the stack of a subroutine. -/
theorem push_sub {a : Reg64} {v : BitVec 64}
    (hd : P[i]? = some (ins (.push (.reg (.low a .W64)))))
    (h : Setup p q w R g m B T S (k + 1)) (hk : 8 * (k + 1) ≤ S.length) (hv : g.get64 a = v)
    (hrun : ∀ g' m' S', Keeps [.rsp] g g' → Setup p q w R g' m' B T S' k →
      SameAbove (k + 1) S S' → qwordAt S' k = v →
      Runs ⟨stateOf s g' f m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  push_step hd h.stack (by omega) h.stackLength h.rsp hv fun m1 hm1 =>
    hrun _ _ _ (by keeps_set) ((h.setStack hm1 (length_setQword _ (by omega))).move k)
      (SameAbove.set _ (by omega) (Nat.lt_succ_self k)) (qwordAt_setQword_self _ (by omega))

/-- `movq %a, d(%rsp)`, with the stack of a subroutine: the quadword `j` above the stack pointer
is written, and no other. -/
theorem store_sub {a : Reg64} {d : Int64} {j : Nat} {v : BitVec 64}
    (hd : P[i]? = some (ins (.mov (.mem (at_ .rsp d)) (.reg (.low a .W64)))))
    (h : Setup p q w R g m B T S k) (hj : d.toBitVec = BitVec.ofNat 64 (8 * j))
    (hk : 8 * (k + j) + 8 ≤ S.length) (hv : g.get64 a = v)
    (hrun : ∀ m' S', Setup p q w R g m' B T S' k → S'.length = S.length →
      qwordAt S' (k + j) = v → (∀ x, x ≠ k + j → qwordAt S' x = qwordAt S x) →
      Runs ⟨stateOf s g f m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  store_step (k + j) hd h.stack hk h.stackLength (addr_add h.rsp hj) hv fun _ hm1 =>
    hrun _ _ (h.setStack hm1 (length_setQword _ hk)) (length_setQword _ hk)
      (qwordAt_setQword_self _ hk) fun _ hx => qwordAt_setQword_ne _ hk hx

end

end GoldilocksAsm
