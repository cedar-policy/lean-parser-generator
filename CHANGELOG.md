# Changelog

All notable changes to this project are recorded here. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/). Until 1.0, minor
versions may change the CLI, the `.lig` syntax, and the generated module API.

## [Unreleased]

### Added

- `leanparsergenerator --list-errors <input.lig>` prints the parser states that can reject a
  token, as a template for per-state messages to `errorMessage`. Writes no files.
- the list macro `separated_list_trailing(sep, X)`: zero or more `X` separated by `sep`,
  with an optional trailing `sep`, built as a left-recursive `Array` (`Vec` in Rust). It
  accepts what `separated_list` accepted before this release.
- a streaming parser option, `%option parseStr`. When a `%lexer` block is also present,
  `<Base>Parser` also defines `parseStr : String → …`, which pulls one token at a time from the
  byte lexer instead of building the token list. `<Base>Verified` relates `parseStr` to
  `tokenize`, `parse_eq_dependent` and `parser_sound`. The stream stops at the first error,
  lex or parse. `<Base>Parser` also defines `runStream` and proves `runStream_eq_runSrc`,
  `runStream_eq_lexPos`, `runStream_eq_run`, `parseStr_eq_lexPos` and `parseStr_total`;
  `<Base>Verified` adds `lexPos_eq_of_tokenize`, `parseStr_eq`, `parseStr_eq_dependent`,
  `parseStr_sound` and `parseStr_of_tokenize_error`. Library: `Lexer.lexPos`
  (`Lexer/ByteTokenize.lean`), `Runtime/ExecStream.lean`, `Lexer/BytePull.lean`,
  `Lexer/StreamRun.lean`.
- `PosLexerAgrees` (the positioned byte lexer `lexPos` and `tokenize` succeed on the same
  inputs with the same tokens and spans) is proved for every generated lexer, multi-mode
  lexers included: `<Base>Lexer.posLexerAgrees`, from a Boolean check over every Unicode
  scalar value, `<Base>Lexer.byteUnicodeValidated : Lexer.byteValidAll cbyte = true`
  (`native_decide`, 70 ms for Cedar). Library: `Lexer/ByteUnicode.lean`,
  `Lexer/ByteAgree.lean`.
- End-to-end theorems in `<Base>Verified` for `%option parseStr` and a `%eof` token
  without a value: `parseStr_eq_none_of_tokenize_error` (lexing fails → `parseStr` is
  `none`), `parseStr_eq_none_of_lexPos`, `runStream_ne_ok_of_tokenize_error`,
  `parseStr_sound_tokenize`, the helpers `startProds_end` (`native_decide`: every start
  production has `$` on its right-hand side), `tokenTerm_eq_end`,
  `dependent_ne_parsed_of_no_eof`, `parse_eq_none_of_no_eof` and `no_eof_pad`,
  and, for a lexer with one mode whose rules all stay, `parseStr_sound_tokenization` (an
  accepted `parseStr s` comes with a maximal-munch `Lexer.Tokenization` of `s`, the spec
  tokenizer's tokens and a parse tree) and `tokenize_parse_sound` (the same for `tokenize`
  then `parse`; this one needs no `%eof` condition). Library: `Lexer/LexerSound.lean`,
  `Runtime/ParseEnd.lean`.
- Lexer modules emit `noEofEmit` (no rule emits the `%eof` token) when the `%eof` token
  carries no value, and, for one mode whose
  rules all stay, `stay0`, `textIndep0` and `tokenize_sound`.
- Spans in the verified specification. `Runtime.SpanGrammar` (`Runtime/SpanGrammar.lean`):
  a grammar whose parse trees have positioned tokens and whose actions receive the spans
  of their right-hand-side symbols; `ptSpan`/`ptSem`, `ptSpan_endPos`, `ptSpan_startPos`,
  `allSpanFacts`, and `SpanGrammar.parseCorrect`, `parseComplete`, `unambiguity`, which
  transfer the generic theorems through the derived grammar `SpanGrammar.toGrammar`
  (`ptSem_toGrammar`). The refinement simulation (`Runtime/Refinement.lean`) relates the
  executable parser to it on real spans. `Span.fold`, `Span.listEnd`,
  `Positioned.wordEnd`.
- String-level completeness and unambiguity. Library (`Lexer/Lexing.lean`): `Lexing`
  (a maximal-munch tokenization with its steps), `Lexing.unique`, `tokenize_complete`,
  `tokenize_lexing`, `tokenizeFlatStrPos_complete`; `PosLexing` (the positioned
  tokenization: spans delimit lexemes, skip rules consume the bytes between tokens),
  `tokenizeFlatStrPos_iff_posLexing`, `PosLexing.unique`, `PosLexing.spans_ordered`,
  `lexPos_ok_iff`. Lexer modules (one mode, all rules stay): `tokenize_complete`,
  `Lexes`, `tokenize_iff_lexes`, `lexPos_iff_lexes`, `lexes_unique`. `<Base>Verified`:
  `parseStr_complete`, `parseStr_complete_lexing`, `parseStr_unambiguous`,
  `parseStr_complete_lexes`, `parseStr_unambiguous_lexes`, `parseStr_node_spans`, and,
  with a valueless `%eof` token, `parseStr_sound_lexes`.
- `spanuse.SpanUseVerified`, a grammar whose action reads a span, is in `VerifiedSmoke`.
- Soundness over the whole input. `<Base>Verified` (with `%option parseStr`, a lexer with
  one mode whose rules all stay, and a valueless `%eof` token): `endMarker_last`
  (`native_decide`: `$` is the last symbol of every start production, and no other
  right-hand-side position holds `$` or the start symbol), `word_eq_of_lexes` (a start
  tree whose word begins the stream of `ts`, for `Lexes s ts`, has the word `ts`) and
  `parseStr_sound_exact` (an accepted `parseStr s` gives `tokenize s = .ok ts`,
  `Lexes s ts` and a parse tree over exactly `ts`). Lexer modules: `lexes_eof_last`.
  Library: `Runtime.EndMarkerLast`, `Runtime.parseTree_start_word`,
  `Runtime.start_word_eq` (`Runtime/ParseEnd.lean`), `Lexer.PosLexing.eof_last`,
  `Lexer.modeAct_emit_of_agrees` (`Lexer/Lexing.lean`).
- Node spans as text of the input. Library (`Lexer/SpanText.lean`, new):
  `Lexer.AllNodeText`, `Lexer.NodeText`, `Lexer.allNodeText`,
  `Lexer.PosLexing.allNodeText`; in `Lexer/Lexing.lean`: `Lexer.SpanIn`,
  `Lexer.TokenLexeme`, `Lexer.PosLexing.tokenLexeme`.
- Lexer modules emit `tokenizeByte_toOption`: `tokenizeByte` succeeds exactly when
  `tokenize` does, with the same token values. Library: `Lexer.tokenizeByte_eq_lexPos`
  (`tokenizeByte` is `lexPos` without spans) and `Lexer.tokenizeByte_toOption`.

### Changed

- Breaking: the generated specification is a `Runtime.SpanGrammar` (`spanGrammarInst`);
  `grammarInst` is its derived `Grammar`, with token type `Runtime.Positioned Tok`. Each
  `semanticAction<p>` takes the right-hand-side spans first. `ParserStartTree`,
  `toStream` and the dependent `parse` take positioned tokens. `parse_eq_dependent`,
  `parser_sound`, `parser_complete`, `parser_err_free` and `parser_ne_err` are stated on
  positioned tokens with their real spans (`E.parse input`, not
  `E.parse (input.map (⟨·, Span.dummy⟩))`); the tree value is
  `Runtime.SpanGrammar.ptSem ⟨0⟩ tree`. `parser_unambiguous` takes a start position
  (default byte 0) and also equates the spans. `parseStr_*` theorems state
  `toStream ts` instead of `toStream (ts.map (·.val))`. No generated theorem takes `hspan`.
- Breaking: the span of an empty right-hand side is the empty span at the end of the last
  shifted token (byte 0 at the start), as in the Rust backend, instead of `Span.dummy`.
  This changes `run` results and span values read by actions, not `parse` values of
  span-free grammars.
- Breaking (runtime API): `ExecTable.sem` and `FlatTable.sem` take the stack below the
  popped cells (`Nat → Stack V → List V → V`); generated parsers define
  `sem := Runtime.Exec.spanSem semV` with `semV : Nat → List Span → List V → V`.
  `StackOps` has a new field `endPos` with the law `endPos_eq`; generated stacks define
  `Stk.endPos`, `Stk.withTop` and `Stk.withTop_eq`. `Runtime.Refinement.ExecRefinement` is over a
  `SpanGrammar`, with the new fields `semV` and `sem_agrees`, and `semantic_agrees` takes a
  span list. `Runtime.Refinement.Values` is now `Runtime.SpanGrammar.Values`.
- Breaking: parse-tree constructors of `%option roundtrip_parser` build trees over
  dummy-positioned words (`(w : List Tok).map Positioned.dummy`), their `_sem` lemmas are
  stated for `SpanGrammar.ptSem pe`, and `Certificate.tree` is over
  `(tokens ++ [EOF]).map Positioned.dummy` with `semantics : SpanGrammar.ptSem ⟨0⟩ tree = value`.
- The dependent `parse` is evaluated by `decide +kernel` in tests; plain `decide` does not
  finish on the derived span semantics.
- Breaking: `parseStr_unambiguous` in `<Base>Verified` takes two derivations of `s`,
  `tokenize s = .ok ts₁` with a tree over `ts₁` and `tokenize s = .ok ts₂` with a tree over
  `ts₂`, and gives `ts₁ = ts₂` and equal values. It no longer takes two `Lexer.Lexing`
  derivations and two trees over an unrelated `ts`; `Lexer.Lexing.unique` gives the
  uniqueness of the steps.
- Breaking: `parseStr_node_spans` concludes `Lexer.AllNodeText … s ⟨0⟩ tree` (every leaf
  is its lexeme in `s`, every node's span is a substring of `s` with `SpanFacts`) instead of
  `Lexes s ts ∧ SpanGrammar.AllSpanFacts ⟨0⟩ tree`.
- Breaking: `parseStr_eq`, `parseStr_eq_dependent`, `parseStr_sound` and
  `parseStr_of_tokenize_error` in `<Base>Verified` no longer take `hlex : PosLexerAgrees`.
  A caller that passed `hlex` must drop that argument. `PosLexerAgrees` stays as an
  `abbrev`, with `posLexerAgrees : PosLexerAgrees`.
- A `noEofEmit` proof for a rule that calls a helper falls back to `simp` with every
  `%lexerheader` definition when unfolding the helper alone fails, so a helper that calls
  another helper or branches on a `let` no longer makes the lexer fail to compile
  (`docs/LEXER.md`).
- Breaking: the list macros (`list`, `nonempty_list`, `separated_list`, `separated_nonempty_list`)
  are left-recursive and produce an `Array` in Lean and a `Vec` in Rust, instead of a
  `List` and a `VecDeque`. Grammars whose actions take a macro list as a `List` need
  `.toList` (Lean) or `.into()` (Rust, to a `VecDeque`). The LR stack no longer grows with
  the length of a list.
- Breaking: `separated_list(sep, X)` no longer accepts a trailing separator (`a, b,`), as documented;
  it is `ε` or `separated_nonempty_list(sep, X)`. A grammar that relies on the trailing
  separator, for example one translated from BNFC's `separator`, uses
  `separated_list_trailing(sep, X)` instead.
- Generated Lean lexers read their actions from a table, `fastActs`, with
  `fastActs_agree`, `fastActs_agree_byte` and `tokenize_eq_flat` proving the results
  unchanged (library: `Lexer/FastAct.lean`). Lexing is
  11–15% faster on the benchmarks.

### Removed

- `Runtime.Exec.SpanIndependent`, `SemSpanFree`, `SemSpanFree.of_split`,
  `SpanIndependent.of_run`, `run_erase` and its helpers (`Runtime/ExecStream.lean`),
  `Runtime.Exec.runFast_ok_dummy` (`Runtime/ParseEnd.lean`); in generated modules,
  `semS`, `semSpanFree`, `parse_spanIndependent`, `SpanIndependent`, `spanIndependent`,
  `parse_eq_dependent_spans`, the `hspan` arguments, and the dummy-span form of
  `parse_eq_dependent`. They are not needed now that the specification has spans.
- Lexer modules no longer emit `byteValidated{m}` (`Lexer.byteValidate`, a
  one-character-per-class check of the byte tables, `native_decide`). It does not imply
  that the byte and flat lexers agree, and no theorem used it; `byteUnicodeValidated`
  checks every character. It is removed rather than deprecated because nothing depends on
  it and versions before 1.0 may change the generated module API. `Lexer.byteValidate`
  stays in the library.

### Fixed

- The CLI's `wrote …` lines name the generated module with its module prefix
  (`module MyProject.ExprParser`).
- The language server reported `serverInfo.version` `0.1.0`; it now reports the tool
  version, `0.1.0-alpha.1`.

### Experimental

- Pull-based Rust API is always emitted: `TokenSource`, `SliceSource`, `NodeSink`,
  `StreamError`, `parse_from`, `parse_values_from` and, with a `%lexer`, `Lexer`
  (`next_token`, `finish`), `parse_str` and `parse_values_str`. `tokenize`, `parse`
  and `parse_values` keep their signatures and results. `tokenize` alone is 3–4%
  slower, because it is now a loop over `Lexer::next_token`; lex+parse is unchanged.

## [0.1.0-alpha.1] - 2026-11-27

First alpha release. Requires Lean 4.36.0 and Lake 5.0.0
(`lean-toolchain`). Generated modules use Lean's module system, so a project
that imports them must use the same Lean version.

### Added

- `leanparsergenerator`, which turns a `.lig` grammar with Lean semantic actions
  into an executable parser (`<Base>Parser`), a dependent specification module
  (`<Base>Verified`) with the proofs `parser_sound`, `parser_complete`,
  `parser_err_free`, `parser_ne_err`, `parser_unambiguous` and
  `parse_eq_dependent`, and, with a `%lexer` block, a lexer (`<Base>Lexer`).
- `LeanParserGeneratorRuntime`, a library holding only the runtime and lexer
  code that generated parsers import and link against.
- Source spans on tokens, `x_span` binders in actions, and generated error
  messages (`errorMessage`, `diagnose`).
- A command line of the form `leanparsergenerator [options] <input.lig>` with
  `--out-dir`, `--module-prefix`, `--rust-out`, `--only`, `--help` and `--version`.
  Exit code 0 means success, 1 an error, and 2 LR(1) conflicts (output is still
  written). `.lig` syntax errors are reported as `file:line:col`.
- `--print-grammar bnf|markdown` to render the grammar checked by the proofs.
- A check that the `.lig` file name and the module prefix give valid Lean module names.
- Grammar checks in the generator, shared with the language server: errors for a
  duplicate binder, the EOF token inside a production, a lexer rule that matches
  nothing, a reversed character range and an unknown escape; warnings for a lexer
  rule that matches the empty string and for one that can never win. Messages carry
  `file:line:col`.
- `%option compress_tables`, which shrinks the emitted executable tables.

### Experimental

- Roundtrip proofs (`docs/ROUNDTRIP.md`): `%option roundtrip_lexer`, `roundtrip_parser` and
  `roundtrip_format`. Their output and options may change between releases.
- Rust backend (`%option gen_rust`, `--rust-out`, `--rust-report`). It has no proofs.
- A language server (`lig-language-server`) and a VS Code extension for `.lig` files.
