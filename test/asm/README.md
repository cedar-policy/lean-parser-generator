# `asm`: a fixture for long inputs

`asm.lig` is an invented assembly-like language. A file is a list of sections. Most
sections are a dot-directive followed by `{ … }` holding a comma-separated list of
declarations: buffers with an element type and a dimension list (`src : f32 [8, 8]`),
`.consts` declarations with an initial value, grids of rows (`g = [[0, 1], [2, 3]]`), `key = value`
settings with nested `{…}` values, and links (`name : a + b`). The `.code` section is an
unterminated list of entries: labels (`loop:`, one token), `.mark N`, `.align N`, and
instructions `OPCODE [type] operand, …` with no terminator. Operands are registers
(`%g1`, `%v3`, `%v3.1`, `%p0`), addresses (`@0x100`, `@64`, `@src`, `@dst+32`),
decimal/hex/binary/real literals with leading `-`, identifiers, tensor references with
index expressions (`src[%g0, %g1 + 1]`), and register sets (`{%v0, %v1}`). In large
files the `.code` section holds almost every token.

The grammar is 233 lines: 41 terminals (14 carry a `String` or `Nat`), 41 nonterminals
after macro expansion, 104 productions, 172 LR states, no conflict. Both backends are
generated from it: the Lean lexer, parser and `AsmVerified.lean`, and
`rust/src/generated.rs`, whose `!!rust{…}` actions build the AST of `rust/src/ast.rs`.

| file | content |
|---|---|
| `AsmAst.lean`, `rust/src/ast.rs` | the Lean and Rust ASTs |
| `AsmDump.lean`, `rust/src/dump.rs` | the same text dump of an AST, one line per section, declaration and entry |
| `AsmBench.lean` (`lake exe asm-bench`), `rust/src/main.rs` | `--dump FILE…` prints the dump; otherwise the benchmark below |
| `samples/*.asm` | small hand-written inputs |
| `gen_large.py` | writes large inputs (seeded; the outputs go to `large/`, which is ignored) |

## Targets

`asm.AsmAst`, `asm.AsmLexer`, `asm.AsmParser` and `asm.AsmDump` are in the default
`lean_lib «Asm»` and in `Generated`. `asm.AsmVerified` is in `VerifiedSmoke` (default).
`asm-bench` is not a default target. CI builds `asm-bench` and the Rust crate, dumps
`samples/*.asm` with both, and diffs the outputs.

Cold check/compile time of each module, as reported by Lake with 8 jobs after its
dependencies were built: `AsmAst` 0.6 s, `AsmLexer` 3.3 s, `AsmParser` 6.9 s (plus 5.9 s
for its C object), `AsmVerified` 7.3 s. For comparison, `calc.CalcVerified` takes 1.3 s
and `cedar.CedarVerified` 16 s measured the same way. The Rust crate builds cold in
about 4 s (`cargo build --release`).

## Running

```sh
python3 test/asm/gen_large.py --size-mb 100 --out test/asm/large/100mb.asm
lake build asm-bench
cargo build --release --manifest-path test/asm/rust/Cargo.toml

lake exe asm-bench --dump test/asm/samples/*.asm
test/asm/rust/target/release/asm-parser --dump test/asm/samples/*.asm

BENCH_ITERS=3 .lake/build/bin/asm-bench test/asm/large/100mb.asm
BENCH_STREAM=1 BENCH_ITERS=3 .lake/build/bin/asm-bench test/asm/large/100mb.asm
BENCH_ITERS=3 test/asm/rust/target/release/asm-parser test/asm/large/100mb.asm
BENCH_STREAM=1 BENCH_ITERS=3 test/asm/rust/target/release/asm-parser test/asm/large/100mb.asm
```

Both drivers print one line per file: tokens, records, ns/token, MB/s, records/s and
peak RSS (`VmHWM` from `/proc/self/status`). A record is one `.code` entry (instruction,
label, `.mark` or `.align`). The default phase is lex+parse; `BENCH_LEX_ONLY=1` runs
the lexer only, `BENCH_PARSE_ONLY=1` the parser only over tokens made once outside the
timer. The Rust driver also has `BENCH_TRACE=1` (the trace parser, which builds no
values), checks that the trace parser and `parse_values` agree before timing, prints the
maximum LR stack depth, and resets `VmHWM` after that check, so its peak covers the
timed phase. Run one phase per process, since peak RSS is per process.

`BENCH_STREAM=1` makes the Rust driver use the pull-based API, with no token vector:
`--dump` and lex+parse call `parse_values_str`, `BENCH_LEX_ONLY` loops over
`Lexer::next_token`, and `BENCH_TRACE` calls `parse_str` with a sink that counts the
nodes and the stack depth instead of storing them. The check before timing compares
`parse_str` with `parse_values_str`. `BENCH_PARSE_ONLY` has no streaming counterpart
and is rejected. The output line ends with `api=stream`, or `api=slice` without
`BENCH_STREAM`.

`BENCH_STREAM=1` makes the Lean driver call `AsmParser.parseStr` (from
`%option parseStr` in `asm.lig`) on the file contents for `--dump` and lex+parse, so no
token list is built. The token and record counts on the output line come from a loop over
the pull lexer `Lexer.pullAuxF` outside the timer. `BENCH_LEX_ONLY` and `BENCH_PARSE_ONLY` are
rejected with `BENCH_STREAM`. The output line ends with `api=stream`, or `api=list`
without `BENCH_STREAM`. `BENCH_STREAM=1 lake exe asm-bench --dump test/asm/samples/*.asm`
prints the same dump as the list-based driver.

## Measurements

Host: AMD EPYC 9R14, 123 GB RAM, shared with other jobs. Each row is one process on one
core: `nice -n 19 taskset -c 30 bash -c 'ulimit -v 40000000; BENCH_ITERS=N … <exe> <file>'`,
with `N` = 10 at 1 MB and 3 at 10 and 100 MB. Inputs from `gen_large.py --seed 1`:

| input | bytes | tokens (with EOF) | records |
|---|---|---|---|
| 1 MB | 1,000,000 | 275,596 | 47,767 |
| 10 MB | 10,000,002 | 2,746,288 | 477,249 |
| 100 MB | 100,000,020 | 27,368,277 | 4,763,097 |

| backend | input | phase | ns/token | MB/s | records/s | peak RSS (MiB) |
|---|---|---|---|---|---|---|
| Lean | 1 MB | lex+parse | 204.4 | 17.8 | 0.85 M | 65 |
| Lean | 1 MB | lex | 137.7 | 26.3 | 1.26 M | 63 |
| Lean | 1 MB | parse | 73.8 | 49.2 | 2.35 M | 67 |
| Rust | 1 MB | lex+parse | 64.9 | 55.9 | 2.67 M | 23 |
| Rust | 1 MB | lex | 16.4 | 221.6 | 10.58 M | 12 |
| Rust | 1 MB | parse | 48.5 | 74.8 | 3.57 M | 23 |
| Rust | 1 MB | trace | 21.4 | 169.8 | 8.11 M | 26 |
| Lean | 10 MB | lex+parse | 240.0 | 15.2 | 0.72 M | 323 |
| Lean | 10 MB | lex | 158.3 | 23.0 | 1.10 M | 323 |
| Lean | 10 MB | parse | 85.0 | 42.9 | 2.05 M | 389 |
| Rust | 10 MB | lex+parse | 84.9 | 42.9 | 2.05 M | 208 |
| Rust | 10 MB | lex | 16.6 | 219.1 | 10.46 M | 96 |
| Rust | 10 MB | parse | 67.7 | 53.8 | 2.57 M | 208 |
| Rust | 10 MB | trace | 27.7 | 131.6 | 6.28 M | 226 |
| Lean | 100 MB | lex+parse | 261.2 | 14.0 | 0.67 M | 2902 |
| Lean | 100 MB | lex | 163.1 | 22.4 | 1.07 M | 2867 |
| Lean | 100 MB | parse | 88.8 | 41.1 | 1.96 M | 3621 |
| Rust | 100 MB | lex+parse | 81.9 | 44.6 | 2.13 M | 2182 |
| Rust | 100 MB | lex | 16.8 | 217.9 | 10.38 M | 933 |
| Rust | 100 MB | parse | 66.0 | 55.4 | 2.64 M | 2182 |
| Rust | 100 MB | trace | 31.4 | 116.5 | 5.55 M | 2519 |

The maximum LR stack depth was 26 on all three inputs when these rows were measured, before
the left-recursive list macros (#18); it is 16 now (both backends run the same tables).

Per-token cost is not flat from 1 to 10 MB for any phase that parses (Lean +15% to
+17%, Rust +29% to +40%); only the Rust lexer is flat. I think the 1 MB working set fits
in the 32 MiB L3 of one CCD and the 10 MB one does not, but cache misses were not counted
(`perf` is not installed on the host). From 10 to 100 MB the cost is flat within 5% for
Lean lex (+3%), Lean parse (+4%), Rust lex (+1%), Rust parse (−3%) and Rust lex+parse
(−4%). It is not flat for Lean lex+parse (+9%) and the Rust trace parser (+13%). So the
cost is linear in the input size above 10 MB for the phases listed as flat, and not
shown to be for the other two.

Memory per token, from the slope of peak RSS between 10 and 100 MB: Lean lex 108 B (the
`List (Positioned Tok)`, including 3.65 B of source per token), Lean lex+parse 110 B,
Lean parse only 138 B (the caller keeps the tokens), Rust lex 36 B (`Vec<Spanned<Tok>>`
plus source), Rust lex+parse 84 B. The Lean token list is the largest cost: at 100 MB the
lex-only peak is 2867 MiB of the 2902 MiB lex+parse peak, and lexing takes 163 of the
261 ns/token.

### Pull-based API

Same host and inputs, `BENCH_ITERS=3`, all processes on core 30. "slice, HEAD" is the
driver and generated parser before the pull-based API (a commit of #17, before it was squashed); "slice, now" is
`tokenize`, `parse` and `parse_values` as they are now (wrappers over the pull-based
functions); "stream" is `BENCH_STREAM=1`. Each row is the median of 5 processes, run
interleaved (one process of each row in turn, 5 rounds). The spread is (max − min) /
median of ns/token over the 5 processes. MB/s, records/s and peak RSS are medians too.

| input | phase | API | ns/token | spread | MB/s | records/s | peak RSS (MiB) |
|---|---|---|---|---|---|---|---|
| 10 MB | lex+parse | slice, HEAD | 84.2 | 1.5% | 43.3 | 2.06 M | 208 |
| 10 MB | lex+parse | slice, now | 83.8 | 1.5% | 43.5 | 2.07 M | 208 |
| 10 MB | lex+parse | stream | 75.8 | 1.2% | 48.0 | 2.29 M | 124 |
| 10 MB | trace | slice, HEAD | 27.2 | 0.3% | 133.8 | 6.39 M | 226 |
| 10 MB | trace | slice, now | 27.0 | 0.4% | 135.0 | 6.44 M | 226 |
| 10 MB | trace | stream | 28.0 | 2.1% | 130.2 | 6.21 M | 12 |
| 10 MB | lex | slice, HEAD | 16.5 | 1.4% | 220.5 | 10.52 M | 96 |
| 10 MB | lex | slice, now | 17.0 | 0.9% | 214.2 | 10.22 M | 96 |
| 10 MB | lex | stream | 14.4 | 0.4% | 252.6 | 12.05 M | 12 |
| 100 MB | lex+parse | slice, HEAD | 83.4 | 1.0% | 43.8 | 2.09 M | 2182 |
| 100 MB | lex+parse | slice, now | 83.4 | 0.8% | 43.8 | 2.09 M | 2182 |
| 100 MB | lex+parse | stream | 76.7 | 0.7% | 47.6 | 2.27 M | 1347 |
| 100 MB | trace | slice, HEAD | 28.9 | 0.3% | 126.5 | 6.03 M | 2519 |
| 100 MB | trace | slice, now | 28.7 | 2.7% | 127.2 | 6.06 M | 2519 |
| 100 MB | trace | stream | 28.0 | 0.9% | 130.5 | 6.22 M | 98 |
| 100 MB | lex | slice, HEAD | 16.5 | 1.4% | 221.7 | 10.56 M | 933 |
| 100 MB | lex | slice, now | 17.1 | 0.8% | 214.2 | 10.20 M | 933 |
| 100 MB | lex | stream | 14.5 | 0.3% | 252.0 | 12.00 M | 98 |

The wrappers cost nothing measurable for lex+parse and the trace parser: "slice, now" is
within the spread of "slice, HEAD". Lexing alone into a vector is 3–4% slower (17.0
against 16.5 ns/token at 10 MB, 17.1 against 16.5 at 100 MB; the ranges of the 5
processes do not overlap). `next_token` is
`#[inline(always)]`; without it, the old-API lexer was 16–20% slower than HEAD and
lex+parse 2–3% slower, in a run of the same design.

Streaming lex+parse is 8–10% faster than `tokenize` followed by `parse_values` and needs
52 B per token instead of 84 B (slope of peak RSS from 10 to 100 MB), since no token
vector is written and read back. The streaming trace parser is within 4% of the slice
one, which parses tokens made before the timer (+3.7% at 10 MB, −2.4% at 100 MB), so
lexing on the fly costs about what reading the token vector costs; its peak RSS is the
source. Streaming lex-only
is faster than the slice version because it writes no vector. The maximum LR stack depth
was 26 in every row (16 since #18).

### Lean: lexer action table and `parseStr`

Same host and inputs, `BENCH_ITERS` = 10 at 1 MB and 3 at 10 and 100 MB, all processes
on core 30, 5 rounds run interleaved as above; each row is the median of 5 processes and
the spread is (max − min) / median of ns/token. "list, HEAD" is `asm-bench` at a commit
of #17 (before it was squashed) from before the generated lexer read its actions from
`fastActs`; "list, now" is
`tokenize` and `parse` as they are now; "stream" is `BENCH_STREAM=1` (`parseStr`).
The Lean rows of the table above were measured before `fastActs` and agree with "list,
HEAD" within 5%.

| input | phase | API | ns/token | spread | MB/s | records/s | peak RSS (MiB) |
|---|---|---|---|---|---|---|---|
| 1 MB | lex | list, HEAD | 137.8 | 1.1% | 26.3 | 1.26 M | 63 |
| 1 MB | lex | list, now | 121.3 | 0.7% | 29.9 | 1.43 M | 63 |
| 1 MB | parse | list, HEAD | 70.9 | 4.0% | 51.2 | 2.44 M | 67 |
| 1 MB | parse | list, now | 71.3 | 3.6% | 50.9 | 2.43 M | 67 |
| 1 MB | lex+parse | list, HEAD | 205.4 | 1.5% | 17.7 | 0.84 M | 65 |
| 1 MB | lex+parse | list, now | 192.0 | 0.9% | 18.9 | 0.90 M | 65 |
| 1 MB | lex+parse | stream | 195.0 | 0.7% | 18.6 | 0.89 M | 31 |
| 10 MB | lex | list, HEAD | 158.8 | 0.6% | 22.9 | 1.09 M | 323 |
| 10 MB | lex | list, now | 138.0 | 0.9% | 26.4 | 1.26 M | 323 |
| 10 MB | parse | list, HEAD | 86.0 | 1.7% | 42.3 | 2.02 M | 389 |
| 10 MB | parse | list, now | 84.6 | 3.0% | 43.0 | 2.05 M | 389 |
| 10 MB | lex+parse | list, HEAD | 238.9 | 1.0% | 15.2 | 0.73 M | 323 |
| 10 MB | lex+parse | list, now | 207.5 | 0.6% | 17.5 | 0.84 M | 323 |
| 10 MB | lex+parse | stream | 217.6 | 0.6% | 16.7 | 0.80 M | 195 |
| 100 MB | lex | list, HEAD | 163.2 | 0.7% | 22.4 | 1.07 M | 2867 |
| 100 MB | lex | list, now | 142.7 | 0.6% | 25.6 | 1.22 M | 2867 |
| 100 MB | parse | list, HEAD | 85.0 | 2.0% | 43.0 | 2.05 M | 3621 |
| 100 MB | parse | list, now | 85.4 | 2.0% | 42.8 | 2.04 M | 3621 |
| 100 MB | lex+parse | list, HEAD | 259.3 | 0.3% | 14.1 | 0.67 M | 2902 |
| 100 MB | lex+parse | list, now | 241.1 | 0.6% | 15.2 | 0.72 M | 2919 |
| 100 MB | lex+parse | stream | 222.3 | 0.5% | 16.4 | 0.78 M | 1541 |

With `BENCH_STREAM=1`, `asm-bench` counts the tokens and records with the pull lexer,
so no token list raises its peak RSS.

The action table makes lexing 12–13% faster at every size (137.8 → 121.3, 158.8 → 138.0
and 163.2 → 142.7 ns/token). Parsing is unchanged within the spread. Lex+parse is 6.5%,
13% and 7% faster.

`parseStr` is not faster than `tokenize` followed by `parse` at 1 and 10 MB (+1.6% and
+4.9%, outside the spread at 10 MB) and is 7.8% faster at 100 MB (222.3 against 241.1). I
did not find the reason for the change of sign. It uses less memory at every size: from
the slope of peak RSS between 10 and 100 MB, 57 B per token against 111 B for the list
pipeline.

### Lean: packed scan result in the pull lexer

The pull lexer step of `parseStr` (`Lexer.pullAuxF`) scans with `Lexer.DFA.byteScanP`,
which returns the matched rule and the end offset packed into one `Nat`, instead of
`DFA.byteScan`, which returns an `Option (Nat × Nat)` and so allocates a `some` and a pair
per scan. "Before" is commit 5a8ae55 built in its own worktree, "after" the working tree
with the change. Same host and inputs, `BENCH_STREAM=1`, `BENCH_ITERS` = 10 at 1 MB and 3
at 10 and 100 MB, all processes on core 12, 3 rounds run interleaved; each cell is the
median of 3 processes with the min–max range of ns/token.

| input | before ns/token | after ns/token | change | MB/s before → after | peak RSS (MiB) |
|---|---|---|---|---|---|
| 1 MB | 202.8 [201.6–203.0] | 190.3 [190.2–190.6] | −6.2% | 17.9 → 19.1 | 31 |
| 10 MB | 223.6 [223.3–224.9] | 212.3 [211.7–213.3] | −5.1% | 16.3 → 17.2 | 195 |
| 100 MB | 228.1 [227.7–228.3] | 217.9 [217.3–217.9] | −4.5% | 16.0 → 16.8 | 1593 |

Peak RSS did not change. The list pipeline (`tokenize`, `parse`) does not call `pullAuxF`;
in the `asm-bench` binary, the machine code of its functions is the same before and after,
and its rows moved by −2.9% to +1.7% in the same runs. These shifts come from noise or
from the placement of the code in the binary, not from a change of the code.

### Left-recursive list macros

The list macros now expand to left-recursive rules that build an `Array` (Lean) and a
`Vec` (Rust), with room for four elements at the first one; before, they were
right-recursive and built a `List` and a `VecDeque`. On this grammar that changes the
`list(section)` and `separated_list` rules; the `.code` list was already the hand-written
left-recursive `code`. "Before" is commit fc356f7 built in its own worktree, "after" the
working tree with the new macros. Same host and inputs as above, every phase of both
drivers, `BENCH_ITERS` = 10 at 1 MB and 3 at 10 and 100 MB, all processes on core 20, 3
rounds run interleaved (before, after, before, …); each row is the median of 3 processes,
in ns/token, and "ranges overlap" marks the rows where the before and after ranges of the 3
processes overlap. API `list`/`slice` is `tokenize` then `parse` (Lean) or `parse_values`
/ the trace `parse` (Rust); `stream` is `parseStr` (Lean) or the pull-based API (Rust).

| backend | input | phase | API | before | after | change | RSS before (MiB) | RSS after (MiB) |
|---|---|---|---|---|---|---|---|---|
| Lean | 1 MB | lex | list | 122.97 | 122.97 | +0.0% (ranges overlap) | 63 | 63 |
| Lean | 1 MB | lex+parse | list | 191.82 | 193.34 | +0.8% | 65 | 65 |
| Lean | 1 MB | lex+parse | stream | 199.27 | 198.35 | −0.5% (ranges overlap) | 31 | 31 |
| Lean | 1 MB | parse | list | 71.21 | 72.49 | +1.8% | 67 | 67 |
| Rust | 1 MB | lex | slice | 16.83 | 16.78 | −0.3% (ranges overlap) | 12 | 12 |
| Rust | 1 MB | lex | stream | 14.87 | 14.35 | −3.5% | 3 | 3 |
| Rust | 1 MB | lex+parse | slice | 65.34 | 58.85 | −9.9% | 23 | 23 |
| Rust | 1 MB | lex+parse | stream | 56.39 | 49.45 | −12.3% | 14 | 15 |
| Rust | 1 MB | parse | slice | 48.08 | 41.83 | −13.0% | 23 | 23 |
| Rust | 1 MB | trace | slice | 21.12 | 21.83 | +3.3% | 26 | 21 |
| Rust | 1 MB | trace | stream | 28.49 | 27.94 | −1.9% | 3 | 3 |
| Lean | 10 MB | lex | list | 140.61 | 140.83 | +0.2% (ranges overlap) | 323 | 323 |
| Lean | 10 MB | lex+parse | list | 207.86 | 210.73 | +1.4% | 323 | 323 |
| Lean | 10 MB | lex+parse | stream | 220.64 | 217.75 | −1.3% | 195 | 195 |
| Lean | 10 MB | parse | list | 84.45 | 85.96 | +1.8% | 389 | 419 |
| Rust | 10 MB | lex | slice | 17.00 | 16.78 | −1.3% | 96 | 96 |
| Rust | 10 MB | lex | stream | 14.77 | 14.40 | −2.5% | 12 | 12 |
| Rust | 10 MB | lex+parse | slice | 85.09 | 73.12 | −14.1% | 208 | 211 |
| Rust | 10 MB | lex+parse | stream | 75.60 | 64.49 | −14.7% | 124 | 127 |
| Rust | 10 MB | parse | slice | 67.43 | 56.20 | −16.7% | 208 | 211 |
| Rust | 10 MB | trace | slice | 26.97 | 27.17 | +0.8% (ranges overlap) | 225 | 206 |
| Rust | 10 MB | trace | stream | 28.40 | 28.11 | −1.0% | 12 | 12 |
| Lean | 100 MB | lex | list | 144.83 | 144.22 | −0.4% (ranges overlap) | 2867 | 2867 |
| Lean | 100 MB | lex+parse | list | 245.37 | 248.71 | +1.4% | 2919 | 2919 |
| Lean | 100 MB | lex+parse | stream | 225.63 | 221.59 | −1.8% | 1541 | 1593 |
| Lean | 100 MB | parse | list | 84.35 | 87.36 | +3.6% | 3621 | 3657 |
| Rust | 100 MB | lex | slice | 17.02 | 16.95 | −0.4% (ranges overlap) | 933 | 933 |
| Rust | 100 MB | lex | stream | 14.77 | 14.40 | −2.5% | 98 | 98 |
| Rust | 100 MB | lex+parse | slice | 84.89 | 81.87 | −3.5% | 2182 | 2199 |
| Rust | 100 MB | lex+parse | stream | 77.64 | 73.25 | −5.7% | 1346 | 1364 |
| Rust | 100 MB | parse | slice | 68.54 | 65.01 | −5.2% (ranges overlap) | 2182 | 2199 |
| Rust | 100 MB | trace | slice | 29.06 | 25.56 | −12.0% | 2519 | 1796 |
| Rust | 100 MB | trace | stream | 28.90 | 28.01 | −3.1% | 98 | 98 |

- The lexers did not change. The Lean lexer and the Rust slice lexer are within 1.3%
  (the ranges overlap except Rust at 10 MB). The Rust streaming lexer is 2.5–3.5% faster;
  I did not find why.
- Rust parsing with values is 10–17% faster at 1 and 10 MB and 3.5–5.7% faster at 100 MB.
  I did not find why the gain is smaller at 100 MB.
- Lean `parseStr` is 1.3–1.8% faster at 10 and 100 MB; the list pipeline is 0.8–1.4%
  slower in lex+parse and 1.8–3.6% slower in parse only.
- The Rust trace parser builds no values. It does 5.5% more steps at 100 MB (75.4 M
  against 71.5 M nodes, one more reduction per `separated_list`) and its maximum LR stack
  depth falls from 26 to 16. Over a token slice it is 12% faster at 100 MB and its peak
  RSS falls by 723 MiB, but it is 3.3% slower at 1 MB. The RSS drop is larger than the
  node vector it builds, so I think it comes from how that vector was reallocated, not
  from the grammar; I did not check.
- Growing the arrays from capacity 1 instead of 4 was slower: in a separate run, Lean parse
  only at 10 MB was 95.1 ns/token and Rust 60.1. Peak RSS is within 3% except Lean parse
  only at 10 MB (+8%), Lean `parseStr` at 100 MB (+3%), and the Rust trace parser over a
  slice, whose peak falls (above).

## Semantic actions for long lists

Three versions of this grammar were measured, when the list macros were still
right-recursive. They differ only in the rule for the `.code` entries; every other list
(`list(section)`, the `separated_list`s, `option`) used the macros of that time in all
three.

- (a) the then built-in `list(entry)`, which was right-recursive and built `x :: xs` in
  Lean and a `VecDeque` with `push_front` in Rust;
- (b) a left-recursive rule that builds a reversed `List` and reverses it once in the
  section action (`{ e :: xs }`, then `Section.code es.reverse`); in Rust a `Vec` with
  `push`;
- (c) a left-recursive rule with `Array.push` in Lean and `Vec::push` in Rust. This is
  the version in `asm.lig`.

The Rust code of (b) and (c) is identical. The repository has no Rust arena options, so
no arena variant was measured.

At 100 MB, median of three runs for the rows that were repeated (the spread within one
row was at most 3%):

| | (a) `list(entry)` | (b) reversed `List` | (c) `Array.push` |
|---|---|---|---|
| Lean lex+parse ns/token | 285.3 | 264.6 (−7%) | 269.2 (−6%) |
| Lean parse ns/token | 92.7 | 87.5 (−6%) | 85.2 (−8%) |
| Lean lex+parse peak RSS | 2867 MiB | 2867 MiB | 2902 MiB (+1.2%) |
| Lean parse-only peak RSS | 3777 MiB | 3683 MiB | 3621 MiB |
| Rust lex+parse ns/token | 105.7 | 84.0 (−21%) | same code as (b) |
| Rust parse ns/token | 89.5 | 68.0 (−24%) | same code as (b) |
| Rust lex+parse peak RSS | 2424 MiB | 2182 MiB (−242 MiB) | same code as (b) |
| max LR stack depth | 4,763,119 | 26 | 26 |

At 1 MB the three Lean versions are within 3% of each other in every phase, and Rust
(b) is 5–7% faster than (a). The difference grows with the length of the list, because
with (a) every entry stays on the LR stack until the section ends: the depth is the
number of records plus 22. In Lean lex+parse the peak does not change, because the
parser frees the consumed tokens and the stack cells fit in that memory; without that
(parse only) (a) costs 94 MiB more than (b) and 156 MiB more than (c). In Rust, (a)
also keeps the `VecDeque` and each entry's value on the value stack until the end.

`docs/DESIGN.md` (§13, "Abandoned") rejected a left-recursive rewrite of the list rules:
about 3% slower on the Cedar corpus and about 2% faster on a synthetic 2000-element list,
and it said deep right recursion costs memory, not time. On this fixture's list of
4.76 M entries, right recursion costs both: 6–8% of the Lean time and 21–24% of the Rust time
(lex+parse and parse only), on top of the memory.

Following this measurement, the list macros (`list`, `nonempty_list`,
`separated_list`, `separated_nonempty_list`) now expand to version (c): a left-recursive
rule that pushes onto an `Array` in Lean and a `Vec` in Rust. `asm.lig` keeps the
hand-written `code` rule, which is the same expansion as `list(entry)`, so that the list
has a name of its own:

```
code :: Array Entry !!rust{Vec<crate::ast::Entry<'a>>}
  | xs=code e=entry         { xs.push e }
                            !!rust{ let mut xs = xs; xs.push(e); xs }
  |                         { #[] }
                            !!rust{ Vec::new() }
```

`Array.push` updates the array in place, because the accumulator is not shared: Lean
parse-only cost of (c) is within 5% at 10 and 100 MB (85.0 and 88.8 ns/token). A reversed
`List` (b) gives the same Rust code and Lean throughput within the noise, but needs the
`reverse` in the parent action and gives a `List`.

To get (a) back, for example to measure a change that affects deep LR stacks, replace
the `code` rule in `asm.lig` with a right-recursive one:

```
code :: Array Entry !!rust{Vec<crate::ast::Entry<'a>>}
  | e=entry xs=code         { #[e] ++ xs }
                            !!rust{ let mut xs = xs; xs.insert(0, e); xs }
  |                         { #[] }
                            !!rust{ Vec::new() }
```

This keeps every entry on the LR stack until the section ends, like (a), but its
actions are quadratic; to measure (a) itself, build a `List` with `e :: xs` (Lean) and a
`VecDeque` with `push_front` (Rust) and convert once in the `section` action.
