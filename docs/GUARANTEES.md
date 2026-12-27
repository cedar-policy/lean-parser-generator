# Guarantees and trust boundary

This page states what Lean proves about a generated parser, how to read the grammar those proofs are about, and what the proofs assume. The README has the quickstart.

## Proven parser properties

The theorems are about the grammar in the generated specification module (`ExprVerified` in the README example), a `Runtime.SpanGrammar`. Its parse trees have positioned tokens (`Runtime.Positioned Tok`) as leaves, and each production action receives the spans of its right-hand-side symbols. The value of a tree is `Runtime.SpanGrammar.ptSem ⟨0⟩ tree`, and its span is `Runtime.SpanGrammar.ptSpan ⟨0⟩ tree` ([`DESIGN.md`](DESIGN.md) §4.4). The theorems are exported from that module:

```text
parser_sound
parser_err_free
parser_ne_err
parser_complete
parser_unambiguous
parse_eq_dependent
```

The theorems are stated on the positioned tokens `ExprParser.parse` reads, with their real spans. If `ExprParser.parse` returns a value, `parser_sound` gives a parse tree whose word is a prefix of the input padded with EOF, and whose semantics is that value. `parser_err_free` and its inequality form `parser_ne_err` state that `ExprParser.run`, the internal function that `parse` is built on, never returns `.err`, the result that would mean the generated tables are inconsistent.

In the other direction, `parser_complete` says that the parser accepts any input that has a start parse tree (`ParserStartTree`), as long as `2 ^ logNSteps` is at least the size of the tree. The README section "Fuel" shows what this means for the size of the input. The type `ParserStartTree` is rooted at the augmented start symbol `S'`, so its word includes EOF. `parser_unambiguous` says that two start parse trees for the same token word have equal spans and semantics. `parse_eq_dependent` says that `ExprParser` and the dependent specification parser return the same result at the same fuel.

A caller does not have to assemble a validator proof or a refinement witness. The lower-level declarations are still available for proofs that need them.

### What the theorems do not cover

The `.lig` frontend is not verified. The theorems are about the grammar that the frontend emitted into the Lean file. If the frontend misreads the `.lig` file, the proofs hold for the grammar it misread. The generator parses `.lig` files with a hand-written parser. A second parser, generated from `lig.lig`, reads the structure of a `.lig` file (directives, rules, alternatives) and has the proofs that every generated parser has. The Lean code inside `%header`, `%lexer` and the action bodies is still read by a hand-written scanner, so the generated parser covers the structure only. `lig-bootstrap-test` checks that the two parsers give the same result on the `.lig` files in this repository. That is a test on those files, not a proof. To check what the generator read, use the grammar view in the next section. [`DESIGN.md`](DESIGN.md) §15 has the details.

The parser theorems start at tokens, not characters. The generated lexer has its own maximal-munch soundness theorem against its DFA tables, checked with `native_decide` (see [`LEXER.md`](LEXER.md)). For a grammar with `%option parseStr`, a lexer with one mode whose rules all stay in it, and a `%eof` token without a value, the specification module connects the two: `parseStr_sound_tokenization` states that when `parseStr s k = some v`, the input `s` has a maximal-munch tokenization, `tokenize s` returns positioned tokens `ts` whose values are the tokens the specification tokenizer returns, and the EOF-padded stream of `ts` (`toStream ts`) starts with the word of a parse tree with semantics `v`. `parseStr_eq_none_of_tokenize_error` states that `parseStr` returns `none` when `tokenize` fails. For a lexer with one mode whose rules all stay, also when the `%eof` token carries a value, the module proves completeness and unambiguity at the string level: `parseStr_complete_lexing` (a maximal-munch tokenization of `s` and a parse tree over its tokens within the fuel make `parseStr` return the tree's value), `parseStr_unambiguous` (two derivations of `s`, each the tokens `tokenize s` returns and a parse tree over them, have the same tokens and the same value), and the same over positioned tokens with `L.Lexes s ts` (the positioned tokenization, in which each token's span delimits its lexeme in `s`): `parseStr_complete_lexes`, `parseStr_unambiguous_lexes` and `parseStr_node_spans` (every leaf's span is the byte range of its lexeme in `s`, from which a rule's action emits the token, or the leaf is the end-of-input token at the end of `s`; every inner node with a nonempty word spans exactly the byte range of `s` from the start of the lexeme of its first token to the end of the lexeme of its last token, and every node with an empty word has the empty span `(pe, pe)`, where `pe` is the end of the token before the node, byte 0 at the start of `s`; the Rust backend computes the same spans). With a valueless `%eof` token, `parseStr_sound_lexes` gives the positioned tokenization for an accepted `parseStr`. When in addition the `eof` rule of the `%lexer` block emits that token (`eof => { Tok.EOF }`), `parseStr_sound_exact` states that when `parseStr s k = some v`, `tokenize s` returns `ts`, `ts` is the positioned tokenization of `s`, and a parse tree over exactly `ts` has semantics `v`. No theorem takes a hypothesis about spans or the lexer (no `hlex`, no `hspan`), also when an action reads a token span ([`DESIGN.md`](DESIGN.md) §6.1, §13). The other soundness theorems give a tree over a prefix of the token stream padded with EOF: `parser_sound` holds for any token list, and `parseStr_sound`, `parseStr_sound_tokenize`, `parseStr_sound_tokenization`, `parseStr_sound_lexes` and `tokenize_parse_sound` state the same prefix form for the tokens that `tokenize s` returns. `parseStr_sound_exact` adds the per-grammar `native_decide` check `endMarker_last` (`$` is the last symbol of every start production, and no other right-hand-side position holds `$` or the start symbol). Without `%option parseStr` the connection is not emitted, though `tokenize_sound` is emitted in the lexer module when the lexer has one mode whose rules all stay in it. The `lexre` regex frontend is not verified.

## Looking at the grammar that was checked

The generated dependent definitions are precise but hard to read: they are large matches over `Fin` indices. Every specification module therefore exports `verifiedGrammarView` and `verifiedGrammarView_agrees`.

The view records the terminals, nonterminals, semantic type names, `$`, `S'`, the start and EOF mappings, and every production in source order. Each semantic action is rendered in a short form, with a comment that names the generated Lean declaration the grammar uses:

```bnf
[0] expr ::= lhs:expr PLUS rhs:atom    { Ast.add lhs rhs }  -- semanticAction0
```

The view can be read in the generated source, or printed as BNF or Markdown:

```sh
lake exe leanparsergenerator --print-grammar bnf MyProject/Expr.lig
lake exe leanparsergenerator --print-grammar markdown MyProject/Expr.lig
```

Lean does not check the names, binders, type strings and action strings in the view. They are there for reading. Lean checks the shape of the grammar: `verifiedGrammarView_agrees` proves that the view has the same terminals, nonterminals, start symbol and productions as the grammar the theorems are about. To see what an action does, read the `semanticActionN` declaration named in the comment.

## The trust boundary

Pager construction and code emission are not trusted. Their output has to pass Boolean checks for safety, completeness, the grammar view, and structural refinement. If a table is corrupted, or a generated semantic dispatcher disagrees with the dependent action, Lean cannot construct the refinement witness.

The large checks are discharged with `native_decide`. This is what makes Cedar-sized tables practical to check, and it means that Lean's native compiler is trusted to evaluate those checks correctly. Theorems checked by the kernel turn the resulting Boolean equalities into the guarantees above.

The repository contains no `sorry`. I checked the axioms of the six exported theorems on the calc grammar with `#print axioms`:

- `parser_sound`, `parser_err_free`, `parser_ne_err` and `parse_eq_dependent` depend on `propext`, `Quot.sound`, and the `native_decide` axioms of the generated safety and refinement checks.
- `parser_unambiguous` depends on `propext`, `Quot.sound`, and the `native_decide` axiom of the generated completeness check.
- `parser_complete` additionally depends on `Classical.choice` and on the `native_decide` axiom of the generated completeness check.

I also checked `tokenize_sound`, `posLexerAgrees` and the `parseStr_*` theorems on calc and cedar; they depend on `Classical.choice`. Each depends on `propext`, `Classical.choice`, `Quot.sound` and the `native_decide` axioms of the checks it uses: the lexer's `validated0`, `flatValidated0` and `byteUnicodeValidated`, the parser checks above, `startProds_end` for the soundness and lex-failure theorems, and `endMarker_last` for `parseStr_sound_exact`. `parseStr_node_spans` depends on the three standard axioms only.

## The module system

The library and every generated module use Lean's module system. Each file has a `module` header, and imports are `public import`. The generated code separates its public API from its internals:

- A generated parser exposes its value type, `parse`, `diagnose`, `diagnoseSpanned`, `terminalName`, `errorFormat` and `errorMessage`, with a `%lexer` block `diagnoseStr` and `errorMessageStr`, and, with `%option parseStr`, `parseStr`. The error layer is unverified, but its outcome is proved: for every table, input, fuel and span projection `spanOf`, `Runtime.Exec.diagnose` with `spanOf` returns a value, a syntax error, a timeout or an internal error exactly when `Runtime.Exec.run` on the same input and fuel accepts, rejects, times out or fails (`diagnose_run_agrees` in `Runtime/Diagnostic.lean`), so with `parserRunRefines` a syntax error is reported exactly when the parser rejects. The content of the error (the expected terminals, the state after the last shift, the stack cells, the rendered text) is tested, not proved; see [`ERROR_MESSAGES.md`](ERROR_MESSAGES.md). The messages file of `%option messages` is compiled into the parser module only, so it changes no theorem and no specification module. `diagnoseStr`, like `diagnose`, is unverified: it is `tokenize` followed by `diagnose`. It also exposes `run`, because the theorems are stated about it, but `run` is not a stable interface. The LR tables, `decode` and `sem` are internal: a caller that imports the parser can name them (`#check @ExprParser.decode` works), but their bodies are not exposed, and they are not a stable interface. The specification module reaches the bodies with `import all`, which is allowed because both modules are in the same package, and uses them in its refinement proofs.
- A generated lexer exposes the token type, `tokenize` and `tokenizeByte`. Of these, the token type and `tokenize` are listed as stable in the README. The DFA tables and validator certificates are internal in the same sense as the parser tables. `tokenizeByte_toOption` relates `tokenizeByte` to `tokenize`: both succeed on the same inputs, with the same token values.
- The specification module is exposed in full, because its grammar, automaton, dependent types and exported theorems are what proofs use.

`native_decide` runs at the meta phase, so a module that a generated `native_decide` certificate reduces is also imported with `meta import`. This does not change the trust boundary or the axioms listed above. [`DESIGN.md`](DESIGN.md) §16.2 has the full design.
