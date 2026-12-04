# Changelog

All notable changes to this project are recorded here. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/). Until 1.0, minor
versions may change the CLI, the `.lig` syntax, and the generated module API.

## [0.1.0] - 2026-12-04

The first release without the alpha suffix. Changes since `0.1.0-alpha.2`.

### Added

- `diagnoseStr : String → Except Lexer.LexError (Runtime.Exec.Diagnostic T)` in the
  parser module of every grammar with a `%lexer` block. It runs the generated `tokenize`
  and then `diagnose`, so a lex error and a syntax error can be reported from a string.
  It does not need `%option parseStr`.
- `Lexer.LexError.lineCol source` and `Lexer.LexError.format source`, which give the
  1-based line and column of a lex error and a message of the form
  `1:3: lex error: unexpected character '?'`.

### Changed

- Breaking: the `expected` list of a `ParseError`, and so of `errorMessage`, `diagnose`
  and `diagnoseSpanned`, is computed from the stack right after the last consumed token.
  It keeps the terminals that can be shifted from that stack after the reductions they
  trigger. Before, it was every terminal with a non-error action in the state where the
  parser rejects, which listed `RPAR` for `1 2` at the top level and, after default
  reductions, left out `TIMES` for `1 )`. `--list-errors` still prints the full per-state
  set and says so in its header.
- Breaking: `LexError.pos` is a byte offset in every generated lexer. Before, `tokenize`
  and `tokenizeBare` reported a character offset, while `tokenizeByte`, `lexPos` and
  `parseStr` reported bytes, so the same error had different positions. The two differ
  only when a non-ASCII character comes before the error. The list-based specification
  `Lexer.tokenize` still counts characters.
- The generator warns when the path of a written Lean module does not end in the module
  name as a path (`--out-dir . --module-prefix J` writes `./ExprParser.lean` for
  `J.ExprParser`), because Lake will not find it. One warning per run; the exit code is
  unchanged.
- A grammar without a `%lexer` block gets no "token is never used" warning, because the
  hand-written lexer may emit it. The warning stays for grammars with `%lexer`, and an
  undeclared symbol is still an error.
- Breaking: the generated `diagnose` and `diagnoseSpanned` return
  `Runtime.Exec.Diagnostic <start type>` instead of `Runtime.Exec.Diagnostic VP`, so
  `.ok v` carries the same value as `parse`. `Runtime.Exec.Diagnostic.mapOk` is new.
- Breaking (`.lig`): a token declared twice, a nonterminal given two result types, and a
  second `%header`, `%lexerheader`, `%tokentype`, `%eof`, `%start` or `%lexer` are errors.
  Before, the first two were warnings and gave a module that did not compile or a parser
  that rejected valid input, and a repeated directive replaced the earlier one. A second
  `%option` of the same name is an error too; before, the later value won.
- Generated modules set `autoImplicit false` after the copied `%header`, so an unknown type
  name is reported as an unknown identifier. Code in `%lexerheader` is elaborated with this
  setting too.
- `errorMessage` without a source string gives the token index (`token 2: …`) for every
  error. Before, an error at a token with a span gave `1:1`.
- Each LR(1) conflict is a warning at the `.lig` position of the production the tables do
  not use, with terminal and production names and the items, instead of state and
  terminal numbers.
- Every frontend error has a `.lig` position, except a missing `%%`, `%start` or `%eof`.
  Unknown directives and options suggest the closest name. Macro errors name the wrong
  argument count, an unknown macro, an undeclared argument, or a macro call used as an
  argument. A missing `%%`, `%eof` or `%start` says what to add, and a rule before `%%`
  says that rules start after `%%`.
- New warnings: two alternatives of a rule with the same symbols; a token or nonterminal that no production uses; `%option parseStr` or
  `roundtrip_lexer` without a `%lexer` block; a lexer rule that matches only the empty
  string (one warning instead of two). The warning for a lexer rule that can never win
  gives the line of the rule that shadows it.
- A warning when the `eof` rule of the `%lexer` block is not the `%eof` constructor itself
  (`Tok.EOF` or `.EOF`), for example a call to a helper function. Such a lexer compiles but
  has no `lexes_eof_last`, `word_eq_of_lexes` or `parseStr_sound_exact`.
- The generated modules name the `.lig` in their first comment, and each action is
  preceded by a comment with its `.lig` line.
- `--list-errors` no longer lists the `%eof` token next to "end of input".
- The README lists `diagnoseSpanned` and `terminalName` as stable. The other generated
  names (`run`, `decode`, `sem`, the tables, `tokenizeBare`, `tokenizeByte`) can be named
  by an importer but are not stable.
- Breaking: node spans are exact, in Lean and in Rust. A node whose word is nonempty spans
  from the start of its first token to the end of its last token, also when its leftmost
  children derive the empty word (a left-recursive `list(X)`, or a rule that begins with
  one). Before, such a node started at the end of the previous token. A node whose word is
  empty keeps the span `(pe, pe)` at the end `pe` of the previous token.
  `Runtime.SpanGrammar.SpanFacts`, `allSpanFacts` and `parseStr_node_spans` state the exact
  span, with no disjunction.
- Breaking (runtime API): `Runtime.NodeSpan := Span × Bool` carries a flag that is `true`
  iff the word is empty. `Span.fold` takes a `List NodeSpan` and returns a `NodeSpan`;
  `VP := Runtime.NodeSpan × V`; `SpanGrammar.semR s := Pos → NodeSpan × semT s`; the
  values of `SpanGrammar.parseCorrect`/`parseComplete` are
  `((ptSpan pe t, word.isEmpty), ptSem pe t)`; each generated `Stk` cell has a `Bool`
  field, except the cells of tokens and of nonterminals whose productions all start with
  a token or such a nonterminal, which use the flagless constructors `cUnitN`/`c<i>N`;
  `ptSpan_startPos` states `startPos = wordStart pe word`, `ptSpan_eq` is new, and
  `ptlSpans_head` is removed. The Rust `Entry` and `ValueEntry` have a new field `empty`.

- Breaking (`.lig`): a second `eof` rule in a `%lexer` block, and text after the `eof`
  rule, are errors. Before, they were ignored. A name that is both a `%token` and a rule
  head is an error; before, every reference resolved to the token. A `%token` line ends at
  the end of its line, and a string literal in a `%lexer` pattern must close on its line.
- Text after a directive's argument (`%token A, B`, `%start expr atom`,
  `%option compress_tables yes`, `%tokentype Lang.Tok`) is reported against the directive.
  An empty rule type or `%token <>`, an unclosed `<` in `%token`, and an `enter` of an
  undefined mode are errors at their position.
- `lexes_eof_last`, `word_eq_of_lexes` and `parseStr_sound_exact` are emitted only when
  the `eof` rule of the `%lexer` block emits the `%eof` token.

- Breaking (`.lig`): a `let` name defined twice in a `%lexer` block is an error. The
  closing `}` of an action is found with strings, character literals and comments skipped,
  so `{ x ++ "}" }` works; an action with an unbalanced brace inside a string parses
  differently. A UTF-8 byte order mark at the start of a `.lig` is skipped.
- New warning: a token a production uses and no lexer action mentions. An unknown symbol
  in a rule suggests the closest name, and the unused-token and unused-nonterminal warnings
  are left out when the grammar has an error. A `%token` continued on the next line and a
  directive after `%%` have their own messages.

### Fixed

- A constant action with binders (`a=NUM PLUS b=NUM { 2 }`) did not compile in
  `<Base>Verified`.
- A `%lexer` block without an `eof` rule, with a valueless `%eof` token, gave a lexer
  module that did not compile.
- A nonterminal of function type (`Nat → Nat`) gave a `V` constructor with two arguments,
  which did not compile; such types are now in parentheses, also in the token type.
- A binder named `stk` or `gotoData` was captured by the fused reducers, and a binder that
  is a Lean keyword (`fun`, `from`, `at`) was written unescaped in patterns. Such binders
  are written `«name»`; the action refers to them as `«fun»`.
- A start type written with a space (`List Nat`, `Nat × Nat`) gave `Option List Nat` in
  `parse`, `parseStr` and `<Base>Verified.parse`, which did not compile.
- A `--` comment after the type of a rule became part of the type.

## [0.1.0-alpha.2] - 2026-12-01

Changes since `0.1.0-alpha.1`.

### Added

- `%option parseStr`: `<Base>Parser.parseStr : String → …` parses while pulling tokens from
  the byte lexer, without a token list. It stops at the first error, lex or parse.
- String-level theorems in `<Base>Verified` for `%option parseStr`, with no hypothesis:
  - `parseStr_eq`, `parseStr_eq_dependent`, `parseStr_sound`: `parseStr` agrees with
    `tokenize` followed by `parse`.
  - `parseStr_eq_none_of_tokenize_error`, `runStream_ne_ok_of_tokenize_error`: a lex error
    is never an accept.
  - `parseStr_sound_exact`: an accepted `parseStr s` gives `tokenize s = .ok ts`, the
    positioned tokenization `Lexes s ts`, and a parse tree over exactly `ts`.
  - `parseStr_complete`, `parseStr_complete_lexing`, `parseStr_complete_lexes`: a
    tokenization of `s` plus a parse tree within the fuel make `parseStr` return its value.
  - `parseStr_unambiguous`, `parseStr_unambiguous_lexes`: two derivations of `s` have the
    same tokens and value.
  - `parseStr_node_spans`: every leaf's span is its lexeme in `s`; every node's span is a
    byte range of `s` that ends at the node's last token.
  - Conditions: the theorems that use the `Tokenization`/`Lexes` specification need a
    lexer with one mode whose rules all stay; the soundness and lex-failure theorems need a
    `%eof` token without a value. See `docs/GUARANTEES.md`.
- Lexer modules: `posLexerAgrees` (the positioned byte lexer `lexPos` and `tokenize` give
  the same result, for every lexer, multi-mode included), from the `native_decide` check
  `byteUnicodeValidated` over every Unicode scalar value; `noEofEmit`; `tokenize_complete`,
  `Lexes`, `lexes_unique`, `lexes_eof_last`; `tokenizeByte_toOption`.
- Spans in the verified specification (`Runtime/SpanGrammar.lean`): parse trees over
  positioned tokens, actions that receive the spans of their right-hand side, and the
  generic theorems transferred to them. Grammars whose actions read spans
  (`test/spanuse`) now have all theorems.
- The list macro `separated_list_trailing(sep, X)`: zero or more `X` separated by `sep`,
  with an optional trailing `sep` (BNFC's `separator`).
- `leanparsergenerator --list-errors <input.lig>`: prints the parser states that can reject
  a token, as a template for per-state messages to `errorMessage`.

### Changed

- Breaking: the generated specification is over positioned tokens. `parse_eq_dependent`,
  `parser_sound`, `parser_complete`, `parser_err_free` and `parser_ne_err` are stated for
  the real token spans (`E.parse input`, not `E.parse (input.map (⟨·, Span.dummy⟩))`); a
  tree's value is `Runtime.SpanGrammar.ptSem ⟨0⟩ tree`; `parser_unambiguous` also equates
  spans and returns a conjunction. Each `semanticAction<p>` takes the right-hand-side
  spans first. `%option roundtrip_parser` constructors build trees over
  `Positioned.dummy` words.
- Breaking: the span of an empty right-hand side is the empty span at the end of the last
  shifted token, as in the Rust backend, not `Span.dummy`.
- Breaking (runtime API): `ExecTable.sem`/`FlatTable.sem` take the stack below the popped
  cells; generated parsers define `sem := Runtime.Exec.spanSem semV`; `StackOps` has a new
  field `endPos`.
- Breaking: the list macros are left-recursive and produce `Array` (Lean) / `Vec` (Rust)
  instead of `List` / `VecDeque`. The LR stack no longer grows with the length of a list.
- Breaking: `separated_list(sep, X)` no longer accepts a trailing separator; use
  `separated_list_trailing`.
- Generated lexers read their actions from a table (`fastActs`); lexing is 11–15% faster.
- The CLI's `wrote …` lines give the dotted module name (`module MyProject.ExprParser`).
- Tests evaluate the dependent `parse` with `decide +kernel`; plain `decide` does not finish.

### Removed

- Lexer modules no longer emit `byteValidated{m}`; `byteUnicodeValidated` replaces it.

### Fixed

- The language server reports the tool version (`0.1.0-alpha.1`) instead of `0.1.0`.

### Experimental

- Pull-based Rust API, always emitted: `TokenSource`, `SliceSource`, `NodeSink`,
  `StreamError`, `parse_from`, `parse_values_from` and, with a `%lexer`, `Lexer`
  (`next_token`, `finish`), `parse_str`, `parse_values_str`. `tokenize`, `parse` and
  `parse_values` keep their signatures.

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
