module

import GoldilocksAsm.Code
import Kraken.X64.PrintATT

/-! # The executable `emit`

`lake exe emit slotOf` writes to standard output the `.s` of `GoldilocksAsm.slotOfProg` (the same
definition the main theorem `slotOf_spec` is about).

Every instruction and label line is printed by kraken's `Kraken.X64.toATT` (AT&T syntax, which GNU
as assembles). This file adds only lines that carry no instruction: the section, the global symbol
that makes the function callable from C on x86-64 Linux (ELF), its type and size, and the
non-executable-stack note. The output is determined by the program alone (it reads neither the
clock nor the environment), so emitting it any number of times gives the same text. -/

open GoldilocksAsm

/-- The full text of a `.s` that defines the program `prog`, whose first label is `name`, as a
function with the global symbol `name`. -/
def emitFunction (name : String) (prog : Program) : String :=
  String.intercalate "\n"
    [ ".text"
    , s!".globl {name}"
    , s!".type {name}, @function"
    , Kraken.X64.toATT prog
    , s!".size {name}, .-{name}"
    , ".section .note.GNU-stack,\"\",@progbits" ] ++ "\n"

/-- The table of functions that can be emitted: a name and the program it is generated from. -/
def programs : List (String × Program) :=
  [ ("slotOf", slotOfProg) ]

public def main (args : List String) : IO UInt32 := do
  match args with
  | [name] =>
    match programs.lookup name with
    | some prog =>
      IO.print (emitFunction name prog)
      return 0
    | none =>
      IO.eprintln s!"emit: unknown function {name} (available: {", ".intercalate (programs.map (·.1))})"
      return 1
  | _ =>
    IO.eprintln "usage: lake exe emit slotOf"
    return 1
