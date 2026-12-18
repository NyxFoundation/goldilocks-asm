module

public import Kraken.X64.Syntax

/-! # Writing x86-64 assembly inside Lean

The programs of the implementation are values of kraken's `Program` type: lists of directives,
written out constructor by constructor. The two shorthands here keep one instruction on one
line. -/

@[expose] public section

namespace GoldilocksAsm

/-- A 64-bit instruction as a kraken directive. -/
abbrev ins (op : Operation .W64) : Directive := .instr (.regular .W64 .W64 op)

/-- The memory operand `disp(%base)`. -/
abbrev at_ (base : Reg64) (disp : Int64) : AddrExpr := ⟨some (.reg base), none, .int64 disp⟩

end GoldilocksAsm
