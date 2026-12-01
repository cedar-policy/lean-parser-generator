# Changelog

All notable changes to this project are recorded here. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/). Until 1.0, minor
versions may change the CLI, the `.lig` syntax, and the generated module API.

## [Unreleased]

### Added

- the list macro `separated_list_trailing(sep, X)`: zero or more `X` separated by `sep`,
  with an optional trailing `sep`, built as a left-recursive `Array` (`Vec` in Rust). It
  accepts what `separated_list` accepted before this release.
- a streaming parser option, `%option parseStr`. When a `%lexer` block is also present,
 `<Base>Parser` also defines `parseStr : String → …`, which pulls one token at a time from the
  byte lexer instead of building the token list. `<Base>Verified` relates `parseStr` to
  `tokenize`, `parse_eq_dependent` and `parser_sound`, under `SpanIndependent` only when an
  action reads a span. The stream stops at the first error, lex or parse.
- `PosLexerAgrees` (the positioned byte lexer `lexPos` and `tokenize` succeed on the same
  inputs with the same tokens and spans) is proved for every generated lexer, multi-mode
  lexers included: `<Base>Lexer.posLexerAgrees`, from a Boolean check over every Unicode
  scalar value, `<Base>Lexer.byteUnicodeValidated : Lexer.byteValidAll cbyte = true`
  (`native_decide`, 70 ms for Cedar). Library: `Lexer/ByteUnicode.lean`,
  `Lexer/ByteAgree.lean`.
- End-to-end theorems in `<Base>Verified` for `%option parseStr`:
  `parseStr_eq_none_of_tokenize_error` (lexing fails → `parseStr` is `none`),
  `runStream_ne_ok_of_tokenize_error` (when spans are ignored), `parseStr_sound_tokenize`,
  and, for a lexer with one mode whose rules all stay, `parseStr_sound_tokenization` (an
  accepted `parseStr s` comes with a maximal-munch `Lexer.Tokenization` of `s`, the spec
  tokenizer's tokens and a parse tree) and `tokenize_parse_sound` (the same for `tokenize`
  then `parse`). Library: `Lexer/LexerSound.lean`, `Runtime/ParseEnd.lean`.
- Lexer modules emit `noEofEmit` (no rule emits the `%eof` token) and, for one mode whose
  rules all stay, `stay0`, `textIndep0` and `tokenize_sound`.
- Lexer modules emit `tokenizeByte_toOption`: `tokenizeByte` succeeds exactly when
  `tokenize` does, with the same token values. Library: `Lexer.tokenizeByte_eq_lexPos`
  (`tokenizeByte` is `lexPos` without spans) and `Lexer.tokenizeByte_toOption`.

### Changed

- Breaking: `parseStr_eq`, `parseStr_eq_dependent`, `parseStr_sound` and
  `parseStr_of_tokenize_error` in `<Base>Verified` no longer take `hlex : PosLexerAgrees`.
  A caller that passed `hlex` must drop that argument. `PosLexerAgrees` stays as an
  `abbrev`, with `posLexerAgrees : PosLexerAgrees`.
- A `noEofEmit` proof for a rule that calls a helper falls back to `simp` with every
  `%lexerheader` definition when unfolding the helper alone fails, so a helper that calls
  another helper or branches on a `let` no longer makes the lexer fail to compile
  (`docs/LEXER.md`).

- The list macros (`list`, `nonempty_list`, `separated_list`, `separated_nonempty_list`)
  are left-recursive and produce an `Array` in Lean and a `Vec` in Rust, instead of a
  `List` and a `VecDeque`. Grammars whose actions take a macro list as a `List` need
  `.toList` (Lean) or `.into()` (Rust, to a `VecDeque`). The LR stack no longer grows with
  the length of a list.
- `separated_list(sep, X)` no longer accepts a trailing separator (`a, b,`), as documented;
  it is `ε` or `separated_nonempty_list(sep, X)`. A grammar that relies on the trailing
  separator, for example one translated from BNFC's `separator`, uses
  `separated_list_trailing(sep, X)` instead.
- Generated Lean lexers read their actions from a table, `fastActs`, with
  `fastActs_agree` and `tokenize_eq_flat` proving the results unchanged. Lexing is
  11–15% faster on the benchmarks.

### Removed

- Lexer modules no longer emit `byteValidated{m}` (`Lexer.byteValidate`, a
  one-character-per-class check of the byte tables, `native_decide`). It does not imply
  that the byte and flat lexers agree, and no theorem used it; `byteUnicodeValidated`
  checks every character. It is removed rather than deprecated because nothing depends on
  it and versions before 1.0 may change the generated module API. `Lexer.byteValidate`
  stays in the library.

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
