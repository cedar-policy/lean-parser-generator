# Parser regression tests

Each `.lig` fixture generates a verified module and an executable module in one
CLI invocation. Generated modules are committed; do not edit them directly.

| Grammar | Verified | Executable | Lexer (generated) |
|---|---|---|---|
| `calc/calc.lig` | `calc/CalcVerified.lean` | `calc/CalcParser.lean` | `calc/CalcLexer.lean` |
| `imp/imp.lig` | `imp/ImpVerified.lean` | `imp/ImpParser.lean` | — (hand-written) |
| `cedar/cedar.lig` | `cedar/CedarVerified.lean` | `cedar/CedarParser.lean` | `cedar/CedarLexer.lean` |
| `cedarschema/CedarSchema.lig` | `cedarschema/CedarSchemaVerified.lean` | `cedarschema/CedarSchemaParser.lean` | `cedarschema/CedarSchemaLexer.lean` |
| `cedarentities/CedarEntities.lig` | `cedarentities/CedarEntitiesVerified.lean` | `cedarentities/CedarEntitiesParser.lean` | `cedarentities/CedarEntitiesLexer.lean` |
| `c99/c99.lig` | `c99/C99Verified.lean` | `c99/C99Parser.lean` | — (hand-written) |
| `asm/asm.lig` | `asm/AsmVerified.lean` | `asm/AsmParser.lean` | `asm/AsmLexer.lean` |
| `spanuse/SpanUse.lig` | `spanuse/SpanUseVerified.lean` | `spanuse/SpanUseParser.lean` | `spanuse/SpanUseLexer.lean` |
| `rustactions/rustactions.lig` | `rustactions/RustactionsVerified.lean` | `rustactions/RustactionsParser.lean` | `rustactions/RustactionsLexer.lean` |

```sh
lake build parsers         # regenerate parser + lexer modules for stale non-heavy fixtures
lake build heavyParsers    # regenerate the heavy fixtures (c99)
lake build Generated       # compile executable artifacts
lake build VerifiedSmoke   # compile verified smoke tests (calc, asm, spanuse; default)
lake build VerifiedMid     # compile + CACHE non-heavy verified + roundtrip proofs
lake build VerifiedHeavy   # compile + CACHE the heavy *Verified module (c99)
lake build ParserTests     # calc/imp/cedar end-to-end, span/error-message/x_span and
                           # messages-file tests
lake build Asm             # asm fixture: AST, generated lexer and parser, dump (default)
lake build asm-bench       # asm smoke test (--dump) and benchmark; see asm/README.md
```

## Frontend and command line tests

```sh
lake exe lig-bootstrap-test   # the generated .lig parser agrees with the hand-written one
lake exe lig-option-test      # every %option in `optionSpecs` is handled the same by both parsers,
                              # and is named in the README and the VS Code grammar
lake exe cli-test             # exit codes, messages and files written by `leanparsergenerator`
```

Run them from the repository root. `cli-test` runs the `leanparsergenerator` binary next to
it. `lake exe cli-test` does not build the generator, so run `lake build` (or
`lake build leanparsergenerator`) first.
To add an option, add it to `optionSpecs` in `LeanParserGenerator/Frontend/File.lean`,
the VS Code grammar, and the README table; `lig-option-test` fails until all three agree.

## Syntax-error messages

```sh
lake exe cedar-error-demo test/cedar/errors        # the Cedar messages for test/cedar/errors
lake exe cedar-error-demo --check test/cedar/errors/messages.expected test/cedar/errors
lake exe cedarschema-error-demo --check test/cedarschema/errors/messages.expected test/cedarschema/errors
lake exe cedarentities-error-demo --check test/cedarentities/errors/messages.expected test/cedarentities/errors
(cd test/cedar/rust && cargo test --release)       # the Rust messages, against the same file
(cd test/rustactions/rust && cargo test --release) # the Rust error layer against Lean texts
```

`cedar/cedar.messages` is the messages file of the Cedar policy grammar, named by
`%option messages` in `cedar/cedar.lig`. `cedar/errors` holds bad policies, the expected
messages, and a table of the messages of release 0.1.1 and the current ones
(`cedar/errors/README.md`). The Cedar schema and Cedar entities grammars have messages
files too, `cedarschema/CedarSchema.messages` and `cedarentities/CedarEntities.messages`,
with bad inputs, expected messages and a table in `cedarschema/errors` and
`cedarentities/errors`; these two examples are Lean only. The three demonstrations share
`cedar/ErrorDemo.lean`. The Lean tests of the error layer are
`calc/ErrorMessageTest.lean` (diagnosis, templates, groups, default text),
`calc/MessagesFileTest.lean` (the messages-file parser and compiler, `--list-errors` and
`--update-errors`), and the key checks at the end of `calc/ErrorMessageTest.lean` and in
`cedar/MessageKeyTest.lean` (the keys that the generator computes for messages-file
sentences are the keys of the generated parser), all in `ParserTests`.
[`docs/ERROR_MESSAGES.md`](../docs/ERROR_MESSAGES.md) describes the design.

## Roundtrip fixtures

With `%option roundtrip_parser`, the generator writes production-tree helpers to
`*Verified.lean` and the generic certificate theorem to `*ParserRoundtrip.lean`.
Handwritten files define the printable domain and build certificates:

| Fixture | Handwritten domain/printer | Handwritten proof |
|---|---|---|
| calc | `calc/CalcUnparse.lean` | `calc/CalcParserRoundtripProof.lean` |
| IMP | `imp/ImpUnparse.lean` | `imp/ImpParserRoundtripProof.lean` |
| Cedar | `cedar/CedarPrintable.lean` | `cedar/CedarParserRoundtripProof.lean` |

After changing a grammar, run `lake build parsers` first. Then compile the
handwritten proof and update uses of `parseTreeProductionN` if production indices
or RHS shapes changed. Do not edit the generated helpers.

Lake 5.0.0 has no `-j`; bound parallelism with `LAKE_NUM_JOBS` (e.g.
`LAKE_NUM_JOBS=4 lake build VerifiedMid`).

The `parsers` target regenerates a fixture's modules when its grammar, the
generator, or any output is newer/missing. Grammars with a `%lexer` block
(`calc`, `cedar`, `cedarschema`, `cedarentities`, `asm`, `spanuse`, `rustactions`)
generate a lexer module too, in the same invocation.

After a change to the generator, also run `lake build parsers heavyParsers` before
building any other target. Lake reads the source and imports of a module before the
`needs` job of its library rewrites the file, so a single `lake build VerifiedHeavy`
can regenerate `C99Verified.lean` and still finish without checking the new file, and a
regenerated module that imports a new runtime module fails with a missing `.olean`. A
second build, or regenerating first, picks up the new files.

To proof-check the dependent specification (`*Verified`) modules, prefer the
caching `lean_lib`s over `lake env lean test/<g>/<G>Verified.lean`. The non-heavy
specs of calc, imp, cedar, cedarschema, cedarentities and rustactions are rooted in
`VerifiedMid`, asm (7 s) and spanuse are in `VerifiedSmoke`, calc is in both, and the
heavy one (c99) is in
`VerifiedHeavy` (reached through the `heavyParsers` regeneration target). The libraries
cache each checked module to `.olean`, so a rebuild after an unrelated change is a Lake
trace no-op (~0.9 s for Cedar) instead of the full re-check that a per-file
`lake env lean` invocation pays every time (about 17 s for Cedar on 16 cores).
`VerifiedMid` and `VerifiedHeavy` are not default targets, so plain `lake build` stays
cheap. `VerifiedHeavy` is memory-heavy:
build it alone, one worker at a time (`LAKE_NUM_JOBS=1`). The `ParserTestFoo` and position/error-message tests
are rooted in the `ParserTests` `lean_lib`, separate `#guard`-based behavior tests,
not the proof modules.

## Lexers

A grammar is in one of two regimes. Grammars with a `%lexer { … }` block
(`calc`, `cedar`, `cedarschema`, `cedarentities`, `asm`, `spanuse`, `rustactions`) are in the
**generated** regime: the
CLI emits the token type and the tokenizer into the lexer module (e.g.
`calc/CalcLexer.lean`), with the DFA tables validated offline by `native_decide`.
The validator conditions are interval arithmetic over character classes (DESIGN
§9.3), so Cedar's Unicode-wide classes are handled by testing one representative per
boundary cell, not per code point — there is no code-point budget gate. The
emitted `tokenize` runs the fast flat `state × class` scanner
(`Lexer.tokenizeFlatStrPosF`, which reads the rule actions from the emitted
`fastActs` table; `tokenize_eq_flat` proves it equal to `Lexer.tokenizeFlatStrPos`),
whose flat tables are checked against the DFA by
`FooLexer.flatValidated⟨m⟩` (`native_decide`). The parser modules import the lexer
module for the token type.

Grammars without a `%lexer` block (`imp`, `c99`) are in the **hand-written**
regime: the token type and the lexer are ordinary hand-written Lean. IMP's lexer is
a small recursive function in `imp/ParserTestImp.lean`.

## `parseStr` entry points

`asm/asm.lig`, `calc/calc.lig`, `cedar/cedar.lig`, `cedarentities/CedarEntities.lig`
and `spanuse/SpanUse.lig` set `%option parseStr`, so their `*Parser.lean` modules also
define `runStream`/`parseStr : String → …` with their theorems, and their
`*Verified.lean` modules the transfer theorems to `parseStr` and the end-to-end
corollaries (DESIGN §13), including completeness and unambiguity from the string
(`parseStr_complete_lexing`, `parseStr_unambiguous`, `parseStr_*_lexes`,
`parseStr_node_spans`). `PosLexerAgrees` is a theorem of every lexer module
(`posLexerAgrees`), and the dependent specification has spans, so no theorem takes a
hypothesis about spans or the lexer. `spanuse`'s action reads `w_span`; `spanuse/SpanUseVerified.lean` is in
`VerifiedSmoke`. `cedarschema` and `rustactions` do not opt in, and `imp` and `c99` have
no `%lexer` block.

`BENCH_STREAM=1 lake exe asm-bench …` runs `--dump` and the lex+parse phase through
`AsmParser.parseStr` instead of `tokenize` followed by `parse`; see `asm/README.md`.

The Cedar fixture is a structural port of
`cedar-policy-core/src/parser/grammar.lalrpop`: its Lean types mirror the Cedar
CST and its tokenizer mirrors the LALRPOP lexical rules. Source positions,
recoverable `Option` nodes, tolerant error variants, and explicit error-recovery
productions are intentionally omitted.

The cedarentities fixture is the Cedar entity-data syntax from
[RFC 0104](https://github.com/cedar-policy/rfcs/blob/main/text/0104-entity-data-syntax.md).
`cedarentities/CedarEntitiesAst.lean` restates the RFC grammar's tree
(`Entities`, `EntitiesDecl`, `EntitiesNamespace`, `EntityInstance`,
`EntityReference`, `EntityValue`). RFC 0104 leaves `Value` as a TODO ("scoped
down from policy grammar"); this fixture pins it to the value subset the JSON
entity format uses — strings, longs (with an optional leading `-`), booleans,
entity references (`Path::"id"`), sets, records, and extension calls
(`datetime("…")`, `ip("…")`). Entity references and extension calls share the
`Path` prefix, so they are left-factored through one ident spine
(`entity_ref_tail`, `path_value_tail`) to stay LR(1). Records, sets, extension
args, and parent lists allow an optional trailing comma, matching the RFC's
`[',' | ',' KeyValues]`. Annotations are not in RFC 0104 (a listed future
addition), so the `Annotated` wrapper always carries an empty list. Pager
construction is conflict-free; `cedarentities/CedarEntitiesParser.lean` and
`CedarEntitiesVerified.lean` both build, and the verified module proof-checks
(about 4 s).

`test/cedarentities/corpus/` holds a positive/negative corpus:
`corpus/positive/*.cedarentities` must parse and `corpus/negative/*.cedarentities`
must be rejected. `test/cedarentities/CorpusTest.lean` (`lean_exe
cedarentities-corpus-test`) walks both subfolders and fails if any file lands in
the wrong bucket. An empty file is a valid empty entity set, so empty inputs go
under `positive/`.

```sh
lake build cedarentities-corpus-test
lake exe cedarentities-corpus-test
```

The asm fixture (`asm/asm.lig`) is an invented assembly-like language whose files are
dominated by one long, unterminated list of instructions. It has both backends (the Rust
crate is `asm/rust`) and a benchmark over generated inputs of 1 to 100 MB.
`asm/README.md` has the measurements and the advice on semantic actions for long lists.

### Lex+parse performance

The numbers below come from `test/cedar/CedarBench.lean` (`lean_exe cedar-bench`) on the
`cedar-spec/cedar-benchmarking` corpus. They are per-policy averages for
before/after comparison, not absolute figures; DESIGN §9.6 has the full account.

**Flat `state × class` scanner.** The generated lexers' `tokenize` runs the fast
flat scanner (`Lexer.tokenizeFlatStr`: a flat `state × classId → target` table over
a `String.Pos` cursor, `DFA.flatScanStr`, plus `String.extract` lexemes, no
`List Char`). It is built in two steps, both proved sound with the standard axiom
budget:

- `Lexer/StringScan.lean` removes the `List Char` scan (walk the `String` by
  `String.Pos`, `tokenizeStr_eq_tokenize`) — a sound ~1.3x on its own.
- `Lexer/FlatValidator.lean`/`FlatScan.lean`/`FlatTokenize.lean` replace the
  per-character `DState.stepChar` interval search (which was ~87% of lex-only time)
  with two array reads (`classOf` binary search + flat table lookup). The flat
  tables' agreement with the DFA is checked per lexer by `native_decide`
  (`FooLexer.flatValidated⟨m⟩`), and `tokenizeFlatStr_eq_tokenize` proves the emitted
  `tokenize` equals the spec `tokenize`, so `tokenize_sound` transfers unchanged.

Token output is byte-identical (the `cedar-bench` lex-only checksums are unchanged).
Measured over 2000 iterations, per policy:

| Corpus | lex-only `List Char` | `String.Pos` | flat scanner | speedup |
|---|---|---|---|---|
| Cedar `generated/` (22) | 185.3 µs | 143 µs | 66.8 µs/policy | ~2.2x vs `List Char` |

This is the limit of what changing the scan representation gives: a profiler
decomposition attributes the remaining lex-only time to the flat scan (~72%), the
`String.extract` lexeme (~11%), and per-token semantic actions (~18%, user code the
generator cannot speed up). The flat table is `DFA.flatOfDFA` (untrusted); the
derivative-vector `DFA.scan` remains the specification.

**Inline (closure-free) parser engine.** The first step was `Runtime.Exec.runInline` over a `FlatTable` (the raw action/goto/default/lhs/len
arrays read inline) instead of the closure-wrapped `ExecTable` (it is now the intermediate between `Exec.run` and the engine below). Profiling the
parse-only path attributed a measurable share of the time to `ExecTable`'s six `fun`-field indirect
calls per step; reading the arrays inline removes them. The `ExecTable` `Exec.run`
stays the specification: `Runtime.Exec.runInline_eq_run` proves the inline engine
equals it (axioms `propext`/`Quot.sound`, no `native_decide`), so `parse_eq_dependent`
and the parser corollaries transfer with the same axiom budget (DESIGN §13).

Token/AST output is identical. A direct A/B on the Cedar `generated/` corpus (22
policies, `cedar-spec/cedar-benchmarking`, same tables, 0 mismatches) measured
closure 146.9 → inline 130.0 µs/policy (~11.5%).

An `Array` LR stack and input cursor were measured and were not faster than `List`
(the lexer's `List Char` lever does not transfer to the parser).

**Fused-reduce engine.** The generated `run` is now `Runtime.Exec.runFast`
(`Runtime/ExecFast.lean`): a generated stack type `Stk` with one object per cell, a
fused `fuse<p>` per production that matches the operands, builds the value and pushes
the goto cell in one call, and a single tail-recursive loop that reads the token list
directly. `runFast_eq_run` proves it equal to `Exec.run`, with a per-production theorem
`fuseOK<p>` emitted per grammar, and the verified modules' theorems and axioms are
unchanged (DESIGN §13). On the same corpus and machine, per policy:

| | before | after |
|---|---|---|
| parse only | 153 µs | 43 µs |
| lex only | 73 µs | 44 µs |
| lex+parse | 223 µs | 88 µs |

`lake exe cedar-bench <files>` prints these; `BENCH_LEX_ONLY=1` and `BENCH_PARSE_ONLY=1`
run one phase only, which is what to give `perf record`.
