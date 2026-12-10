# goldilocks-asm

[![CI](https://github.com/NyxFoundation/goldilocks-asm/actions/workflows/ci.yml/badge.svg)](https://github.com/NyxFoundation/goldilocks-asm/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Lean v4.35.0](https://img.shields.io/badge/Lean-v4.35.0-blue.svg)](lean-toolchain)

English | [Japanese](README.ja.md)

A verified concrete implementation of the formal specification of Goldilocks, the latest proposal for Ethereum's
consensus algorithm: written as x86-64 assembly inside Lean, proven to refine that formal specification, and run on
real x86-64 hardware.

> [!WARNING]
> **Work in progress.** One piece of Goldilocks is implemented and proven so far: the attestation branch of the store
> (`Store.onAttestation`), with its refinement (the one-step correspondence and the inclusion of behaviours).
> The rest (blocks, finality, fork choice) is not implemented yet, so this is not a complete implementation of
> Goldilocks.

## What this is

[verified-consensus](https://github.com/ethlabs-org/verified-consensus) defines Goldilocks in Lean and proves its
properties. Those definitions are mathematics: nothing in them says what a CPU does. This repository adds an x86 layer
underneath, so that the code that actually runs is the object the proofs are about:

- **A semantics, not ours.** What each x86-64 instruction does to registers, flags and memory is defined by [kraken](https://github.com/AeneasVerif/kraken), a Lean framework for verifying assembly programs. The x86 layer defines no semantics of its own.
- **An implementation.** Goldilocks is written as x86-64 assembly inside Lean, as a value of kraken's program type that Lean can reason about.
- **A proof.** A theorem in the form of a kraken procedure specification states that running the assembly in that semantics reaches the return address with the result the verified-consensus definition gives.
- **An emitter.** The `.s` file is printed, by kraken's AT&T printer, from the very definition the theorem is about, so no assembly text is written separately by hand.
- **A run on hardware.** The emitted `.s` is assembled and executed on a real x86-64 Linux server, and its results are compared with the Lean definition.

verified-consensus itself is not modified. The x86 layer is a separate Lake package that depends on it, and on
kraken, at pinned commits, so its theorems and its trusted base stay as they are.

## What is proven so far

One piece: the attestation branch of the store, `Store.onAttestation`, which adds an attestation to the pool of the
store unless it is already there. Three things are proven about its implementation, in the next three sections: the
specification of the procedure, the one-step correspondence, and the inclusion of behaviours. Together they say that
the implementation refines the formal specification.

Each proof has no `sorry` and depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

What the proofs do not cover: kraken's semantics itself (it is written by hand and trusted), the encoding of
instructions into machine code (kraken reasons about assembly before it is assembled and linked), the printer from
instructions to text, and exceptions, interrupts and privilege. The run on hardware is there to test exactly that gap.

## The attestation branch

The implementation is the program `onAttestationProg n` (`GoldilocksAsm/Code.lean`), for `n` validators. It works on
a *region*: a block of memory owned by the caller that holds a count followed by 16 items of six 64-bit words (`val`,
`h`, `T`, the flags, and the two values of the finality pair). It is called under the System V AMD64 convention with
the pointer to the region and six words, and returns 1 (accepted) or 0 (rejected) in `rax`.

The program, as emitted for `n` = 4 (`n` appears only in the instruction `movq $4, %rax`):

```asm
onAttestation:
movq 8(%rsp), %r10
andq $3, %r8
xorq %r11, %r11
testq $2, %r8
cmove %r11, %r9
cmove %r11, %r10
movq $4, %rax
cmpq %rax, %rsi
jae .Lreject
movq (%rdi), %r11
lea 8(%rdi), %rax
testq %r11, %r11
je .Labsent
.Lscan:
cmpq %rsi, (%rax)
jne .Lnext
cmpq %rdx, 8(%rax)
jne .Lnext
cmpq %rcx, 16(%rax)
jne .Lnext
cmpq %r8, 24(%rax)
jne .Lnext
cmpq %r9, 32(%rax)
jne .Lnext
cmpq %r10, 40(%rax)
jne .Lnext
movq $1, %rax
ret
.Lnext:
addq $48, %rax
decq %r11
jne .Lscan
.Labsent:
movq (%rdi), %r11
cmpq $16, %r11
je .Lreject
movq %rsi, (%rax)
movq %rdx, 8(%rax)
movq %rcx, 16(%rax)
movq %r8, 24(%rax)
movq %r9, 32(%rax)
movq %r10, 40(%rax)
incq %r11
movq %r11, (%rdi)
movq $1, %rax
ret
.Lreject:
xorq %rax, %rax
ret
```

The six words are first brought to the form in which items are stored: only the two flag bits are kept, and an absent
finality pair becomes two zeros, so that two attestations are equal exactly when their six words are. Then `val` is
compared with `n`, the items are scanned for an equal one, and an attestation that is not there is appended unless
the region is full.

The theorem, `GoldilocksAsm.onAttestation_spec` (`GoldilocksAsm/OnAttestation.lean`):

```lean
theorem onAttestation_spec (P : Params) (hn : P.n < 2 ^ 64) {ACP : Type} (acp₀ : ACP)
    [WellFormedLayout (onAttestationProg P.n)]
    (B : Region) (w : Item) (p : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) :
    (onAttestationProg P.n).toExecutable.ProcSpec
      (@Labels.label! (onAttestationProg P.n).toExecutable.labels "onAttestation") ra
      (fun s =>
        SysV.Call 0 (StackArg w.f2 s.regs.rsp.toBitVec ⋆ (Eq (B.bytes.At p) ⋆ R)) ra s ∧
        Args p w s ∧ Inv P.n B.bytes)
      (fun s s' => ∃ B' : Region,
        SysV.Ret 0 (StackArg w.f2 s.regs.rsp.toBitVec ⋆ (Eq (B'.bytes.At p) ⋆ R)) ra s s' ∧
        Inv P.n B'.bytes ∧
        ((s'.regs.rax.toBitVec = 0#64 ∧ B' = B) ∨
         (s'.regs.rax.toBitVec = 1#64 ∧ ∃ a, decode? P.n w = some a ∧
            atts P.n B'.bytes = (Store.onAttestation (absStore (P := P) acp₀ B.bytes) a).atts)) ∧
        (s'.regs.rax.toBitVec = 0#64 ↔
          (P.n ≤ w.val.toNat ∨
           (count B.bytes = capacity ∧ ∀ a, decode? P.n w = some a → a ∉ atts P.n B.bytes))))
```

In words: for every region contents `B` that satisfy the invariant of the concrete side (`Inv`: the count is at most
the capacity, and every item has `val` below `n` and is in the form in which items are stored) and every six words
`w`, the code entered at the label `onAttestation` reaches the return address `ra`. There it has either rejected
(`rax` is 0) and left the region as it was, or accepted (`rax` is 1), and then the list the region decodes to
(`atts`) is the `atts` of `Store.onAttestation` applied to the store whose `atts` is the list the region decoded to
before (`absStore`) and to the attestation `w` decodes to (`decode?`). It rejects exactly when `val ≥ n`, or the
region is full and the attestation is not in it. The invariant is kept, and the callee-saved registers, the stack
and the memory outside the region are unchanged. The only hypotheses are the calling convention, the ownership of
the region, the invariant, that `n` fits in 64 bits, and `WellFormedLayout`.

`ProcSpec` is kraken's procedure specification: a condition on the machine state before execution and a condition
relating the states before and after it, over the execution `step1` of kraken's semantics. The proof has no `sorry`
and depends only on the three axioms above.

## The one-step correspondence

The refinement relates two systems. The abstract side is the store of the formal specification, moved by
`Store.onAttestation`. The concrete side is a region, moved by a call of the procedure. The definitions and the
theorem (`GoldilocksAsm/Refinement.lean`; `absStore` is in `GoldilocksAsm/Region.lean`):

```lean
def Moves (e : Executable) (x y : MachineState) : Prop :=
  ∀ post : MachineState → Prop, step1 e x post → post y

def Reaches (e : Executable) : Nat → MachineState → MachineState → Prop
  | 0, x, y => x = y
  | k + 1, x, y => ∃ m, Moves e x m ∧ Reaches e k m y

def Transition (n : Nat) [Layout (onAttestationProg n)]
    (B : Region) (w : Item) (B' : Region) (r : BitVec 64) : Prop :=
  ∃ (p : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) (t s' : MachineData) (k : Nat),
    ¬ Kraken.Program.ContainsAddr (onAttestationProg n) ra ∧
    SysV.Call 0 (StackArg w.f2 t.regs.rsp.toBitVec ⋆ (Eq (B.bytes.At p) ⋆ R)) ra t ∧ Args p w t ∧
    Reaches (onAttestationProg n).toExecutable k
      ⟨t, @Labels.label! (onAttestationProg n).toExecutable.labels "onAttestation"⟩ ⟨s', ra⟩ ∧
    s'.dmem.loadBytes p regionBytes = some B'.bytes ∧ s'.regs.rax.toBitVec = r

def absStore {P : Params} {ACP : Type} (acp₀ : ACP) (B : List UInt8) : Store P ACP :=
  { Store.init acp₀ with atts := atts P.n B }

theorem transition_refines (P : Params) (hn : P.n < 2 ^ 64) {ACP : Type} (acp₀ : ACP)
    [WellFormedLayout (onAttestationProg P.n)] (B B' : Region) (w : Item) (r : BitVec 64)
    (hI : Inv P.n B.bytes) (h : Transition P.n B w B' r) :
    Inv P.n B'.bytes ∧
    ((r = 1#64 ∧ ∃ a, decode? P.n w = some a ∧
        absStore (P := P) acp₀ B'.bytes = Store.onAttestation (absStore acp₀ B.bytes) a) ∨
     (r = 0#64 ∧ absStore (P := P) acp₀ B'.bytes = absStore acp₀ B.bytes))
```

`Transition n B w B' r` is the transition relation of the concrete side: a call of the procedure on a region with
contents `B` and the six words `w` can return with the region holding `B'` and the value `r`. It is defined from the
execution `step1` of kraken's semantics alone. `Moves` reads `step1` as a relation between machine states, `Reaches`
is `k` such steps, and a transition is a run from a state that satisfies the calling convention at the label
`onAttestation` to a state at the return address, where the region and `rax` are read. The return address is outside
the code of the procedure, as the caller's code is. `absStore` is the abstraction function: it maps the contents of a
region to the initial store with the list the region decodes to as its `atts`.

The theorem `GoldilocksAsm.transition_refines` says: every transition from a region that satisfies the invariant of
the concrete side keeps the invariant, and either it is accepted (`r` is 1) and the store the region stands for
afterwards is `Store.onAttestation` applied to the store it stood for before, or it is rejected (`r` is 0) and the
region stands for the same store as before. Its hypotheses are among those of `onAttestation_spec`: the invariant,
that `n` fits in 64 bits, and `WellFormedLayout`. It follows from `onAttestation_spec`; the proof has no `sorry` and
depends only on the same three axioms.

## The inclusion of behaviours

The one-step correspondence extends to every finite sequence of calls that starts from a region with no items
(`GoldilocksAsm/Refinement.lean`):

```lean
def Run (n : Nat) [Layout (onAttestationProg n)] (B : Region) :
    List (Item × BitVec 64) → Region → Prop
  | [], B' => B = B'
  | (w, r) :: l, B' => ∃ M, Transition n B w M r ∧ Run n M l B'

def accepted (n : Nat) (l : List (Item × BitVec 64)) : List (FG.Att n) :=
  l.filterMap fun c => if c.2 = 1#64 then decode? n c.1 else none

theorem run_refines (P : Params) (hn : P.n < 2 ^ 64) {ACP : Type} (acp₀ : ACP)
    [WellFormedLayout (onAttestationProg P.n)] (B₀ B : Region) (l : List (Item × BitVec 64))
    (h0 : count B₀.bytes = 0) (h : Run P.n B₀ l B) :
    Store.Reachable acp₀ (absStore (P := P) acp₀ B.bytes) ∧
    absStore (P := P) acp₀ B.bytes = (Store.init acp₀).addAtts (accepted P.n l)
```

`Run n B l B'` is a finite sequence of transitions of the concrete side: the calls `l`, each given by its six words
and the value it returned, lead in order from a region with contents `B` to one with contents `B'`. `accepted n l` is
the list of the accepted inputs of `l`, decoded: the attestations that the words of the calls that returned 1 stand
for.

The theorem `GoldilocksAsm.run_refines` says: whatever the sequence, the store the last region stands for is one the
formal specification allows. It is reachable by the steps of the formal specification from the initial store
(`Store.Reachable acp₀`, of verified-consensus), and it is `Store.addAtts` applied to the initial store and the
accepted inputs. Its hypotheses are among those of `onAttestation_spec`: that `n` fits in 64 bits, and
`WellFormedLayout`; a region with no items satisfies the invariant. It follows from `transition_refines` by induction
on the sequence; the proof has no `sorry` and depends only on the same three axioms.

## Reproducing it

The package directory is the root of the repository (where `lakefile.toml` is). Lean is v4.35.0, the same as
verified-consensus.

```sh
lake exe cache get
lake build
! grep -rn sorry GoldilocksAsm GoldilocksAsm.lean
lake env lean scripts/Audit.lean
lake exe emit 4 > onAttestation.s
```

`scripts/Audit.lean` prints the axioms of `onAttestation_spec`, `transition_refines` and `run_refines`, and runs the
program in kraken's semantics on concrete inputs.
`lake exe emit <n>` writes the `.s` of the procedure for `n` validators (AT&T syntax, for GNU as on x86-64 Linux) to
standard output, the same text every time. This procedure is the only one `emit` writes.

The emitted `.s` has also been assembled and run on a real x86-64 Linux server: a sequence of calls on a region that
starts with no items, covering duplicates, different words that decode to the same attestation, `val ≥ n`, more
attestations than the capacity, attestations already in a full region, attestations with and without a finality
pair, and the 64-bit maximum. Every return value, and the list the final region decodes to, matched the evaluation of
the same sequence by `Store.onAttestation` and `Store.addAtts` in Lean. The scripts for that run are tied to one
hosting provider and are not part of this repository. When hardware and semantics disagree, the hardware is taken as
correct.

## Layout

| Path | Contents |
|---|---|
| `lakefile.toml`, `GoldilocksAsm/` | The x86 layer: the Lake package `goldilocks-asm` and its library. `Code.lean` (the assembly), `Words.lean` (memory as 64-bit words), `Region.lean` (regions, decoding, the invariant, the abstraction function), `OnAttestationExec.lean` (the execution of the attestation procedure in kraken's semantics), `OnAttestation.lean` (its theorem), `Refinement.lean` (the concrete transition relation, the one-step correspondence and the inclusion of behaviours) |
| `EmitMain.lean`, `scripts/` | The executable `emit` (kraken's printer plus the lines that make a `.s`), and the audit outside the library (`Audit.lean`) |
| `lake-manifest.json` | The pinned dependencies. verified-consensus (the formal specification) is a Git dependency fixed at commit `284753d`, and kraken (the x86-64 semantics and the printer) one fixed at commit `58b530a`; Lake fetches them on the first build, and they are never modified |

## Contributing

Pull requests are welcome. They are not merged on GitHub: an accepted pull request is incorporated into the private
canonical repository and closed when the next release is published. Every commit needs a DCO sign-off
(`Signed-off-by:`). See [CONTRIBUTING.md](CONTRIBUTING.md).

## License

[MIT License](LICENSE). Copyright (c) 2026 Nyx Foundation.
