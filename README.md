# goldilocks-asm

[![CI](https://github.com/NyxFoundation/goldilocks-asm/actions/workflows/ci.yml/badge.svg)](https://github.com/NyxFoundation/goldilocks-asm/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Lean v4.35.0](https://img.shields.io/badge/Lean-v4.35.0-blue.svg)](lean-toolchain)

English | [Japanese](README.ja.md)

A verified concrete implementation of the formal specification of Goldilocks, the latest proposal for Ethereum's
consensus algorithm: written as x86-64 assembly inside Lean, proven to refine that formal specification, and run on
real x86-64 hardware.

> [!WARNING]
> **Work in progress.** Only one function of Goldilocks, `TimeGrid.slotOf`, is implemented and proven so far. The
> rest (blocks, votes, fork choice) is not implemented yet, so this is not a complete implementation of Goldilocks.

## What this is

[verified-consensus](https://github.com/ethlabs-org/verified-consensus) defines Goldilocks in Lean and proves its
properties. Those definitions are mathematics: nothing in them says what a CPU does. This repository adds an x86 layer
underneath, so that the code that actually runs is the object the proofs are about:

- **A semantics, not ours.** What each x86-64 instruction does to registers, flags and memory is defined by [kraken](https://github.com/AeneasVerif/kraken), a Lean framework for verifying assembly programs. The x86 layer defines no semantics of its own.
- **An implementation.** Goldilocks is written as x86-64 assembly inside Lean, as a value of kraken's program type that Lean can reason about.
- **A proof.** A theorem in the form of a kraken procedure specification states that running the assembly in that semantics reaches the return address and yields the value the verified-consensus definition gives.
- **An emitter.** The `.s` file is printed, by kraken's AT&T printer, from the very definition the theorem is about, so no assembly text is written separately by hand.
- **A run on hardware.** The emitted `.s` is assembled and executed on a real x86-64 Linux server, and its results are compared with the Lean definition.

verified-consensus itself is not modified. The x86 layer is a separate Lake package that depends on it, and on
kraken, at pinned commits, so its theorems and its trusted base stay as they are.

## What is proven so far

One function: `TimeGrid.slotOf`, which maps a time `t` to the slot it falls in (`t / slotLen`, and `0` for negative
`t`). The rest of Goldilocks (blocks, votes, fork choice) is not implemented yet.

The implementation, under the System V AMD64 calling convention (`rdi` = `t`, `rsi` = `slotLen`, result in `rax`):

```asm
slotOf:
xorq %rax, %rax
xorq %rdx, %rdx
testq %rdi, %rdi
cmovs %rdx, %rdi
movq $64, %rcx
.Lround:
addq %rdi, %rdi
adcq %rdx, %rdx
addq %rax, %rax
movq %rdx, %r8
subq %rsi, %r8
cmovae %r8, %rdx
sbbq $-1, %rax
decq %rcx
jne .Lround
ret
```

kraken has no division instruction, so the quotient is computed by 64 rounds of shift-and-subtract, after a negative
`t` is replaced by `0`: each round moves the top bit of `rdi` into the remainder `rdx`, doubles the quotient `rax`,
and, if the remainder has reached `slotLen`, subtracts `slotLen` from it and adds 1 to the quotient.

The theorem, `GoldilocksAsm.slotOf_spec` (`GoldilocksAsm/SlotOf.lean`):

```lean
theorem slotOf_spec (G : TimeGrid) (t : Consensus.Time)
    (ht : -2 ^ 63 ≤ t ∧ t < 2 ^ 63) (hlen : G.slotLen < 2 ^ 63)
    (ra : Int64) (R : Mem 64 → Prop) :
    G.slotOf t < 2 ^ 64 ∧
    slotOfProg.toExecutable.ProcSpec (@Labels.label! slotOfProg.toExecutable.labels "slotOf") ra
      (fun s => SysV.Call 0 R ra s ∧
        s.regs.rdi.toBitVec = BitVec.ofInt 64 t ∧ s.regs.rsi.toBitVec = BitVec.ofInt 64 G.slotLen)
      (fun s s' => SysV.Ret 0 R ra s s' ∧ s'.regs.rax.toBitVec = BitVec.ofNat 64 (G.slotOf t))
```

In words: for every time grid (whose `slotLen` is positive by definition) and every `t`, as long as both fit in a
signed 64-bit integer, the code entered at the label `slotOf` under the System V AMD64 convention reaches the return
address `ra` and leaves `G.slotOf t` in `rax`, with the callee-saved registers and the rest of the memory unchanged.
`ProcSpec` is kraken's procedure specification: a condition on the machine state before execution and a condition
relating the states before and after it, over the execution `step1` of kraken's semantics. The only hypotheses are
the range of the inputs and kraken's assumption on where the program is placed (`WellFormedLayout`).

The proof has no `sorry` and depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

What the proof does not cover: kraken's semantics itself (it is written by hand and trusted), the encoding of
instructions into machine code (kraken reasons about assembly before it is assembled and linked), the printer from
instructions to text, and exceptions, interrupts and privilege. The run on hardware is there to test exactly that gap.

## Reproducing it

The package directory is the root of the repository (where `lakefile.toml` is). Lean is v4.35.0, the same as
verified-consensus.

```sh
lake exe cache get
lake build
! grep -rn sorry GoldilocksAsm GoldilocksAsm.lean
lake env lean scripts/Audit.lean
lake exe emit slotOf > slotOf.s
```

`scripts/Audit.lean` prints the axioms of `slotOf_spec` and runs the code in kraken's semantics on concrete inputs.
`lake exe emit slotOf` writes the `.s` (AT&T syntax, for GNU as on x86-64 Linux) to standard output, the same text
every time.

The emitted `.s` has also been assembled and run on a real x86-64 Linux server, on inputs covering negative `t`,
`0`, slot boundaries and their neighbours, and the signed 64-bit extremes; every result matched `TimeGrid.slotOf`
evaluated in Lean. The scripts for that run are tied to one hosting provider and are not part of this repository.
When hardware and semantics disagree, the hardware is taken as correct.

## Layout

| Path | Contents |
|---|---|
| `lakefile.toml`, `GoldilocksAsm/` | The x86 layer: the Lake package `goldilocks-asm` and its library. `Code.lean` (the assembly), `SlotOf.lean` (the theorem and its proof), `Spec.lean` (the reference to the formal specification) |
| `EmitMain.lean`, `scripts/` | The executable `emit` (kraken's printer plus the lines that make a `.s`), and the audit outside the library (`Audit.lean`) |
| `lake-manifest.json` | The pinned dependencies. verified-consensus (the formal specification) is a Git dependency fixed at commit `284753d`, and kraken (the x86-64 semantics and the printer) one fixed at commit `58b530a`; Lake fetches them on the first build, and they are never modified |

## Contributing

Pull requests are welcome. They are not merged on GitHub: an accepted pull request is incorporated into the private
canonical repository and closed when the next release is published. Every commit needs a DCO sign-off
(`Signed-off-by:`). See [CONTRIBUTING.md](CONTRIBUTING.md).

## License

[MIT License](LICENSE). Copyright (c) 2026 Nyx Foundation.
