module

import GoldilocksAsm.OnAttestation.Program
import GoldilocksAsm.OnBlock.Program
import GoldilocksAsm.ToFrame.Program
import GoldilocksAsm.NodeOnAttestation.Program
import GoldilocksAsm.Attest.Program
import GoldilocksAsm.AcRestart.Program
import GoldilocksAsm.NodeRestart.Program
import GoldilocksAsm.AcOnTick.Program
import GoldilocksAsm.AcProposal.Program
import GoldilocksAsm.AcToFG.Program
import GoldilocksAsm.AcOnMessage.Program
import GoldilocksAsm.AcOnBlock.Program
import GoldilocksAsm.MkBlock.Program
import GoldilocksAsm.NodeOnBlock.Program
import GoldilocksAsm.NodeOnMessage.Program
import GoldilocksAsm.NodeOnTick.Program
import Kraken.X64.PrintATT

/-! # The executable `emit`

`lake exe emit onAttestation <n>` writes to standard output the `.s` of
`GoldilocksAsm.onAttestationProg n`, the procedure of the attestation handler for `n` validators,
`lake exe emit onBlock <n> <δt>` that of `GoldilocksAsm.onBlockProg n δt`, the procedure of the
block handler for `n` validators and the timeout delay `δt`, `lake exe emit toFrame` that of
`GoldilocksAsm.toFrameProg`, the procedure of the FG frame, which has no parameter,
`lake exe emit nodeOnAttestation <n>` that of `GoldilocksAsm.nodeOnAttestationProg n`, the
procedure of the node handler of an attestation for `n` validators, `lake exe emit attest <n>`
that of `GoldilocksAsm.attestProg n`, the procedure of the attestation duty of the FG for `n`
validators, `lake exe emit acRestart <Δ> <k> <g>` that of `GoldilocksAsm.acRestartProg Δ k g`,
the procedure of the restart of the AC for the parameters `Δ` and `k` of the AC and the genesis
root `g`, and `lake exe emit nodeRestart <Δ> <k> <g>` that of
`GoldilocksAsm.nodeRestartProg Δ k g`, the procedure of the node handler of a restart for the same
parameters. The definitions of `onAttestation`, `onBlock`, `toFrame`, `nodeOnAttestation`,
`acRestart`, `nodeRestart` and `attest` are those the theorems `onAttestation_spec`, `onBlock_spec`,
`toFrame_spec`, `nodeOnAttestation_spec`, `acRestart_spec`, `nodeRestart_spec` and `attest_spec` are
about, and the numbers are decimal numbers in the range those theorems assume: `n` below `2 ^ 64`
for the attestation procedure and for the node handler of an attestation, `n` at most
`validatorLimit` for the attestation duty, and `n` at most `validatorLimit` and `δt` below `2 ^ 64`
for the block procedure. For the restart of the AC and
for the node handler of a restart, `Δ` and `g` are below `2 ^ 64` and `k` is at most
`lockWindowLimit`.

The other nine procedures take the parameters they depend on, in the order `<Δ> <k> <c> <n> <δt> <g>
<committee> <optimistic> <deep>`, without those they do not have: `acOnTick <Δ> <k> <c> <n> <g>
<committee> <optimistic>`, `acProposal <Δ> <k> <n> <committee>`, `acToFG <Δ> <k> <g> <deep>`,
`acOnMessage`, `acOnBlock` and `nodeOnMessage <Δ> <k> <c> <n> <committee> <optimistic>`,
`mkBlock <Δ> <k> <n>`, `nodeOnBlock <Δ> <k> <c> <n> <δt> <committee> <optimistic>`, and `nodeOnTick`
all of them. They write `GoldilocksAsm.acOnTickProg` and so on: the procedures of `ac_on_tick`,
`ac_proposal`, `ac_to_fg`, `ac_on_message`, `ac_on_block`, the block of a proposal, and the node
handlers of a block, of an AC message and of a tick. `k` and `c` are at least 2, as the abstract
specification says, and `k` is at most `lockWindowLimit`; `n` is at most `validatorLimit`;
`optimistic` is 1 or 0; `deep` is a number or `off`; `Δ` is at least 1; and every number is below
`2 ^ 64`. No other procedure is written.

Every instruction and label line is printed by kraken's `Kraken.X64.toATT` (AT&T syntax, which GNU
as assembles). This file adds only lines that carry no instruction: the section, the global symbol
that makes the function callable from C on x86-64 Linux (ELF), its type and size, and the
non-executable-stack note. The output is determined by the arguments alone (it reads neither the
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

/-- How `emit` is called. -/
def usage : String :=
  "usage: lake exe emit onAttestation <n>\n" ++
  "       lake exe emit onBlock <n> <δt>\n" ++
  "       lake exe emit toFrame\n" ++
  "       lake exe emit nodeOnAttestation <n>\n" ++
  "       lake exe emit attest <n>\n" ++
  "       lake exe emit acRestart <Δ> <k> <g>\n" ++
  "       lake exe emit nodeRestart <Δ> <k> <g>\n" ++
  "       lake exe emit acOnTick <Δ> <k> <c> <n> <g> <committee> <optimistic>\n" ++
  "       lake exe emit acProposal <Δ> <k> <n> <committee>\n" ++
  "       lake exe emit acToFG <Δ> <k> <g> <deep>\n" ++
  "       lake exe emit acOnMessage <Δ> <k> <c> <n> <committee> <optimistic>\n" ++
  "       lake exe emit acOnBlock <Δ> <k> <c> <n> <committee> <optimistic>\n" ++
  "       lake exe emit mkBlock <Δ> <k> <n>\n" ++
  "       lake exe emit nodeOnBlock <Δ> <k> <c> <n> <δt> <committee> <optimistic>\n" ++
  "       lake exe emit nodeOnMessage <Δ> <k> <c> <n> <committee> <optimistic>\n" ++
  "       lake exe emit nodeOnTick <Δ> <k> <c> <n> <δt> <g> <committee> <optimistic> <deep>\n" ++
  "  n: the number of validators, a decimal number (below 2^64 for onAttestation " ++
  s!"and nodeOnAttestation, at most {validatorLimit} for the others)\n" ++
  "  δt: the timeout delay, a decimal number below 2^64\n" ++
  "  Δ: the parameter Δ of the AC, a decimal number below 2^64 (at least 1 for the procedures " ++
  "after nodeRestart)\n" ++
  s!"  k: the lock window, a decimal number, at most {lockWindowLimit} (at least 2 for those)\n" ++
  "  g: the genesis root, a decimal number below 2^64\n" ++
  "  c: the fast increment, a decimal number below 2^64, at least 2\n" ++
  "  committee: the size of the committee, a decimal number below 2^64\n" ++
  "  optimistic: whether the optimistic confirmation runs, 1 or 0\n" ++
  "  deep: the depth of deep sources, a decimal number below 2^64, or off"

/-- Writes the `.s` of `prog n`, whose first label is `name`, for the decimal number `n` below
`2 ^ 64`. -/
def emitBelow (name : String) (prog : Nat → Program) (n : String) : IO UInt32 := do
  match n.toNat? with
  | some n =>
    if n < 2 ^ 64 then
      IO.print (emitFunction name (prog n))
      return 0
    else
      IO.eprintln s!"emit: the number of validators must be below 2^64: {n}"
      return 1
  | none =>
    IO.eprintln usage
    return 1

/-- Writes the `.s` of `prog Δ k g`, whose first label is `name`, for the decimal numbers `Δ` and
`g` below `2 ^ 64` and `k` at most `lockWindowLimit`. -/
def emitRestart (name : String) (prog : Nat → Nat → Nat → Program) (Δ k g : String) :
    IO UInt32 := do
  match Δ.toNat?, k.toNat?, g.toNat? with
  | some Δ, some k, some g =>
    if 2 ^ 64 ≤ Δ then
      IO.eprintln s!"emit: Δ must be below 2^64: {Δ}"
      return 1
    else if lockWindowLimit < k then
      IO.eprintln s!"emit: the lock window must be at most {lockWindowLimit}: {k}"
      return 1
    else if g < 2 ^ 64 then
      IO.print (emitFunction name (prog Δ k g))
      return 0
    else
      IO.eprintln s!"emit: the genesis root must be below 2^64: {g}"
      return 1
  | _, _, _ =>
    IO.eprintln usage
    return 1

/-- The parameters of the last nine procedures, each with the test its argument must pass. -/
def parameters : List (String × (Nat → Bool)) :=
  [("Δ", fun x => 1 ≤ x && x < 2 ^ 64), ("k", fun x => 2 ≤ x && x ≤ lockWindowLimit),
    ("c", fun x => 2 ≤ x && x < 2 ^ 64), ("n", fun x => x ≤ validatorLimit),
    ("δt", (· < 2 ^ 64)), ("g", (· < 2 ^ 64)), ("committee", (· < 2 ^ 64)),
    ("optimistic", (· ≤ 1)), ("deep", (· < 2 ^ 64))]

/-- Writes the `.s` of `prog`, whose first label is `name`, for the arguments `args` of the
parameters `names`, in this order: `prog` gets the value of each parameter, and of `deep` none for
`off`. -/
def emitWith (name : String) (names : List String) (prog : (String → Nat) → Option Nat → Program)
    (args : List String) : IO UInt32 := do
  if args.length ≠ names.length then
    IO.eprintln usage
    return 1
  let mut values : List (String × Nat) := []
  for (p, a) in names.zip args do
    if p = "deep" ∧ a = "off" then continue
    match a.toNat? with
    | none =>
      IO.eprintln usage
      return 1
    | some x =>
      if ((parameters.lookup p).map (· x)) ≠ some true then
        IO.eprintln s!"emit: {p} is out of its range: {x}"
        return 1
      values := values ++ [(p, x)]
  IO.print (emitFunction name (prog (fun p => (values.lookup p).getD 0) (values.lookup "deep")))
  return 0

public def main (args : List String) : IO UInt32 := do
  match args with
  | ["onAttestation", n] => emitBelow "onAttestation" onAttestationProg n
  | ["nodeOnAttestation", n] => emitBelow "nodeOnAttestation" nodeOnAttestationProg n
  | ["attest", n] => emitWith "attest" ["n"] (fun v _ => attestProg (v "n")) [n]
  | ["onBlock", n, δt] =>
    match n.toNat?, δt.toNat? with
    | some n, some δt =>
      if validatorLimit < n then
        IO.eprintln s!"emit: the number of validators must be at most {validatorLimit}: {n}"
        return 1
      else if δt < 2 ^ 64 then
        IO.print (emitFunction "onBlock" (onBlockProg n δt))
        return 0
      else
        IO.eprintln s!"emit: the timeout delay must be below 2^64: {δt}"
        return 1
    | _, _ =>
      IO.eprintln usage
      return 1
  | ["acRestart", Δ, k, g] => emitRestart "acRestart" acRestartProg Δ k g
  | ["nodeRestart", Δ, k, g] => emitRestart "nodeRestart" nodeRestartProg Δ k g
  | "acOnTick" :: l =>
    emitWith "acOnTick" ["Δ", "k", "c", "n", "g", "committee", "optimistic"] (fun v _ =>
      acOnTickProg (v "Δ") (v "k") (v "c") (v "n") (v "g") (v "committee") (v "optimistic" == 1)) l
  | "acProposal" :: l =>
    emitWith "acProposal" ["Δ", "k", "n", "committee"] (fun v _ =>
      acProposalProg (v "Δ") (v "k") (v "n") (v "committee")) l
  | "acToFG" :: l =>
    emitWith "acToFG" ["Δ", "k", "g", "deep"] (fun v deep =>
      acToFGProg (v "Δ") (v "k") (v "g") deep) l
  | "acOnMessage" :: l =>
    emitWith "acOnMessage" ["Δ", "k", "c", "n", "committee", "optimistic"] (fun v _ =>
      acOnMessageProg (v "Δ") (v "k") (v "c") (v "n") (v "committee") (v "optimistic" == 1)) l
  | "acOnBlock" :: l =>
    emitWith "acOnBlock" ["Δ", "k", "c", "n", "committee", "optimistic"] (fun v _ =>
      acOnBlockProg (v "Δ") (v "k") (v "c") (v "n") (v "committee") (v "optimistic" == 1)) l
  | "mkBlock" :: l =>
    emitWith "mkBlock" ["Δ", "k", "n"] (fun v _ => mkBlockProg (v "Δ") (v "k") (v "n")) l
  | "nodeOnBlock" :: l =>
    emitWith "nodeOnBlock" ["Δ", "k", "c", "n", "δt", "committee", "optimistic"] (fun v _ =>
      nodeOnBlockProg (v "Δ") (v "k") (v "c") (v "n") (v "δt") (v "committee")
        (v "optimistic" == 1)) l
  | "nodeOnMessage" :: l =>
    emitWith "nodeOnMessage" ["Δ", "k", "c", "n", "committee", "optimistic"] (fun v _ =>
      nodeOnMessageProg (v "Δ") (v "k") (v "c") (v "n") (v "committee") (v "optimistic" == 1)) l
  | "nodeOnTick" :: l =>
    emitWith "nodeOnTick" ["Δ", "k", "c", "n", "δt", "g", "committee", "optimistic", "deep"]
      (fun v deep => nodeOnTickProg (v "Δ") (v "k") (v "c") (v "n") (v "δt") (v "g") (v "committee")
        (v "optimistic" == 1) deep) l
  | ["toFrame"] =>
    IO.print (emitFunction "toFrame" toFrameProg)
    return 0
  | _ =>
    IO.eprintln usage
    return 1
