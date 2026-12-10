# goldilocks-asm

[![CI](https://github.com/NyxFoundation/goldilocks-asm/actions/workflows/ci.yml/badge.svg)](https://github.com/NyxFoundation/goldilocks-asm/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Lean v4.35.0](https://img.shields.io/badge/Lean-v4.35.0-blue.svg)](lean-toolchain)

[English](README.md) | 日本語

Ethereum コンセンサスアルゴリズムの最新提案である Goldilocks の形式仕様に対する検証済みの具体実装プロジェクト。
Lean の中に x86-64 アセンブリとして書かれ、形式仕様のリファインメントであることが証明され、x86-64 の実機で動く。

> [!WARNING]
> **開発途中(Work In Progress)。** いま実装され証明されているのは、Goldilocks の関数 1 つ(`TimeGrid.slotOf`)だけである。
> 残り(ブロック、投票、フォーク選択)はまだ実装しておらず、Goldilocks の完全な実装にはなっていない。

## これは何か

[verified-consensus](https://github.com/ethlabs-org/verified-consensus) は Goldilocks を Lean で定義し、その性質を
証明している。ただしその定義は数学であり、CPU が何をするかは述べていない。このリポジトリはその下に x86 の層を足し、
実際に動くコードそのものを証明の対象にする。

- **意味論は自前ではない。** x86-64 の各命令がレジスタ・フラグ・メモリをどう変えるかは、アセンブリのプログラムを検証する Lean の枠組み [kraken](https://github.com/AeneasVerif/kraken) が定義している。x86 の層は自前の意味論を持たない。
- **実装。** Goldilocks を、Lean が推論できる値(kraken のプログラムの型の値)として、Lean の中に x86-64 アセンブリで書いている。
- **証明。** そのアセンブリをこの意味論で実行すると戻り先に達し、verified-consensus の定義が与える値を返すことを、kraken の手続きの仕様の形の定理として述べて証明している。
- **出力。** `.s` ファイルは、定理が対象とする定義そのものから、kraken の AT&T 記法の出力で書き出される。アセンブリの文面を別に手で書いた箇所は無い。
- **実機での実行。** 出力した `.s` を x86-64 の Linux の実機で組み立てて実行し、結果を Lean の定義と照合する。

verified-consensus 自体には手を入れていない。x86 の層は、固定したコミットの verified-consensus と kraken に依存する別の Lake
パッケージなので、verified-consensus の定理とその信頼範囲は変わらない。

## いま証明されていること

関数 1 つ: `TimeGrid.slotOf`。時刻 `t` を、それが属するスロットへ写す(`t / slotLen`。負の `t` では `0`)。
Goldilocks の残り(ブロック、投票、フォーク選択)はまだ実装していない。

実装。呼び出し規約は System V AMD64(`rdi` = `t`、`rsi` = `slotLen`、結果は `rax`):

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

kraken には除算の命令が無いので、負の `t` を `0` に置き換えたうえで、商をシフトと減算の 64 回の反復で求める。
1 回の反復は、`rdi` の最上位ビットを余り `rdx` に移し、商 `rax` を 2 倍にし、余りが `slotLen` に達していれば
余りから `slotLen` を引いて商に 1 を足す。

定理 `GoldilocksAsm.slotOf_spec`(`GoldilocksAsm/SlotOf.lean`):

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

言葉で言うと: すべての time grid(定義により `slotLen` は正)とすべての `t` について、どちらも符号付き 64 ビットに
収まるかぎり、System V AMD64 の呼び出し規約でラベル `slotOf` から入ったコードは戻り先 `ra` に達し、`rax` に
`G.slotOf t` を残す。callee-saved のレジスタと残りのメモリは変わらない。`ProcSpec` は kraken の手続きの仕様で、
実行前の機械の状態についての条件と、実行前と実行後の状態の関係についての条件の組であり、kraken の意味論による
実行 `step1` の上で述べられている。定理の仮定は、入力の範囲と、プログラムの配置についての kraken の仮定
(`WellFormedLayout`)だけである。

証明に `sorry` は無く、依存する公理は `propext`、`Classical.choice`、`Quot.sound` だけである。

証明が覆わないもの: kraken の意味論そのもの(手で書かれたもので、信頼している)、命令の機械語への符号化(kraken は
組み立てとリンクの前のアセンブリを対象にする)、命令から文面への出力、例外・割り込み・特権。実機での実行は、
まさにこの隙間を試すためにある。

## 再現のしかた

パッケージのディレクトリはリポジトリの直下(`lakefile.toml` のある場所)。Lean は verified-consensus と同じ
v4.35.0。

```sh
lake exe cache get
lake build
! grep -rn sorry GoldilocksAsm GoldilocksAsm.lean
lake env lean scripts/Audit.lean
lake exe emit slotOf > slotOf.s
```

`scripts/Audit.lean` は `slotOf_spec` の公理を表示し、具体的な入力でコードを kraken の意味論の上で実行する。
`lake exe emit slotOf` は `.s`(AT&T 記法、x86-64 Linux の GNU as 向け)を標準出力に書く。出力は毎回同じである。

出力した `.s` は、x86-64 の Linux の実機でも組み立てて実行してある。入力は負の `t`、`0`、スロットの境界とその前後、
符号付き 64 ビットの最大値と最小値を含み、すべての結果が Lean で評価した `TimeGrid.slotOf` の値と一致した。
この実行のためのスクリプトは特定の事業者に結び付いているので、このリポジトリには含めていない。
実機と意味論が食い違ったときは、実機を正とする。

## 構成

| パス | 内容 |
|---|---|
| `lakefile.toml`、`GoldilocksAsm/` | x86 の層。Lake パッケージ `goldilocks-asm` とそのライブラリ。`Code.lean`(アセンブリ)、`SlotOf.lean`(定理とその証明)、`Spec.lean`(形式仕様への参照) |
| `EmitMain.lean`、`scripts/` | 実行ファイル `emit`(kraken の出力に、`.s` にするための行を足す)と、ライブラリに含めない監査(`Audit.lean`) |
| `lake-manifest.json` | 固定した依存。verified-consensus(形式仕様)はコミット `284753d` に、kraken(x86-64 の意味論と出力)はコミット `58b530a` に固定した Git の依存で、最初のビルドで Lake が取得する。中身は変更しない |

## コントリビュート

Pull request を歓迎する。Pull request は GitHub 上では merge されない。受け入れられた pull request は非公開の正本の
リポジトリに取り込まれ、次の版の公開時に close される。すべてのコミットに DCO の sign-off(`Signed-off-by:`)が要る。
詳しくは [CONTRIBUTING.md](CONTRIBUTING.md)。

## ライセンス

[MIT License](LICENSE)。Copyright (c) 2026 Nyx Foundation.
