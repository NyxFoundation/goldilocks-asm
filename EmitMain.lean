module

import GoldilocksAsm.Code
import Kraken.X64.PrintATT

/-! # The executable `emit`

`lake exe emit <n>` writes to standard output the `.s` of `GoldilocksAsm.onAttestationProg n`, the
procedure of the attestation branch for `n` validators (the same definition the theorem
`onAttestation_spec` is about). `n` is a decimal number below `2 ^ 64`, as the theorem assumes.

Every instruction and label line is printed by kraken's `Kraken.X64.toATT` (AT&T syntax, which GNU
as assembles). This file adds only lines that carry no instruction: the section, the global symbol
that makes the function callable from C on x86-64 Linux (ELF), its type and size, and the
non-executable-stack note. The output is determined by `n` alone (it reads neither the clock nor
the environment), so emitting it any number of times gives the same text. -/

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

public def main (args : List String) : IO UInt32 := do
  match args.map String.toNat? with
  | [some n] =>
    if n < 2 ^ 64 then
      IO.print (emitFunction "onAttestation" (onAttestationProg n))
      return 0
    else
      IO.eprintln s!"emit: the number of validators must be below 2^64: {n}"
      return 1
  | _ =>
    IO.eprintln "usage: lake exe emit <n>   (n: the number of validators, a decimal number below 2^64)"
    return 1
