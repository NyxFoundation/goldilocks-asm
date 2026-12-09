import GoldilocksAsm.Machine

/-! # Emitting a `.s`

Turns the assembly inside Lean (a `List Instr`) into the text of a `.s` that GNU as can assemble.
The syntax is Intel syntax (`.intel_syntax noprefix`), which has the same operand order as `Instr`
(`dst` first). The output is determined by the input instruction list alone (it reads neither the
clock nor the environment), so emitting it any number of times gives the same text.

The target is x86-64 Linux (ELF). The function becomes a global symbol callable from C under the
System V AMD64 calling convention. -/

namespace GoldilocksAsm

/-- The name of a register (64-bit). -/
def Reg.name : Reg → String
  | .rax => "rax" | .rcx => "rcx" | .rdx => "rdx" | .rbx => "rbx"
  | .rsp => "rsp" | .rbp => "rbp" | .rsi => "rsi" | .rdi => "rdi"
  | .r8 => "r8" | .r9 => "r9" | .r10 => "r10" | .r11 => "r11"
  | .r12 => "r12" | .r13 => "r13" | .r14 => "r14" | .r15 => "r15"

/-- One instruction in Intel syntax. -/
def Instr.emit : Instr → String
  | .movRR dst src => s!"mov\t{dst.name}, {src.name}"
  | .cqo => "cqo"
  | .idivR src => s!"idiv\t{src.name}"
  | .xorRR dst src => s!"xor\t{dst.name}, {src.name}"
  | .testRR a b => s!"test\t{a.name}, {b.name}"
  | .cmovsRR dst src => s!"cmovs\t{dst.name}, {src.name}"
  | .ret => "ret"

/-- The full text of a `.s` that defines the instruction list `prog` as a function with the global symbol `name`. -/
def emitFunction (name : String) (prog : List Instr) : String :=
  let header :=
    [ "\t.intel_syntax noprefix"
    , "\t.text"
    , s!"\t.globl\t{name}"
    , s!"\t.type\t{name}, @function"
    , s!"{name}:" ]
  let body := prog.map fun i => "\t" ++ i.emit
  let footer :=
    [ s!"\t.size\t{name}, .-{name}"
    , "\t.section\t.note.GNU-stack,\"\",@progbits" ]
  String.intercalate "\n" (header ++ body ++ footer) ++ "\n"

end GoldilocksAsm
