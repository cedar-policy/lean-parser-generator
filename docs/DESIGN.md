# LeanParserGenerator — Design

LeanParserGenerator generates Pager LR(1) parsers from external `.lig` grammar
files. Its dependent specification backend follows Menhir's a-posteriori validation model: parser
construction is untrusted, generated certificates are checked in Lean, and a
small generic runtime carries the proofs.

The verified core proves soundness, validated Err-freedom, operational
completeness, and semantic unambiguity. Generated refinement witnesses now relate every paired
native executable engine to that dependent specification at matching logarithmic
fuel.

## 1. Architecture and guarantees

```text
.lig grammar
    │
    ▼
untrusted frontend → IR → Pager construction → code generation
                                             │
                    ┌────────────────────────┴───────────────────────┐
                    ▼                                                ▼
          dependent specification module                 parser module
          Grammar + Automaton                            generated value type V
          safety/completeness certificates              Runtime.Exec tables
                    │
                    ▼
          trusted validators + interpreter + theorems
```

The generic runtime proves:

| Guarantee | Assumption | Public theorem |
|---|---|---|
| Parsed results correspond to parse trees with the returned semantics | none | `Runtime.parseCorrect` |
| Internal `.Err` is unreachable on arbitrary inputs | `Safe` | `Runtime.parse_err_free`, `parse_ne_err` |
| A supplied parse tree is followed exactly; timeout obeys the tree-size fuel bound; `.Fail` and `.Err` are impossible on that trace | `Complete` | `Runtime.parseComplete` |
| Two parse trees for one word have equal semantics | `Complete` | `Runtime.unambiguity` |
| Parser execution simulates the dependent interpreter at matching fuel | generated `ExecRefinement`, `Safe` | `Runtime.Refinement.run_refines`, generated `parse_eq_dependent` |
| For a span grammar, the derived semantics of a tree is its span and value; the three theorems above hold over positioned trees | none / `Complete` | `Runtime.SpanGrammar.ptSem_toGrammar`, `SpanGrammar.parseCorrect`, `parseComplete`, `unambiguity` |
| Every node with a nonempty word spans from the start of its first token to the end of its last token; a node with an empty word has the span `(pe, pe)`, where `pe` is the end of the previous token | none | `Runtime.SpanGrammar.allSpanFacts` |

`Safe` and `Complete` are derived from executable Boolean validators:

```lean
theorem safetyValidation :
    safeValidator (A := automatonInst) = true := by native_decide

theorem safety : Safe :=
  safe_of_safeValidator safetyValidation

theorem completenessValidation :
    completeValidator (A := automatonInst) = true := by native_decide

theorem completeness : Complete :=
  complete_of_completeValidator completenessValidation
```

`native_decide` discharges generated certificate and finite refinement-agreement
checks. It trusts compiled Boolean evaluation; the parametric runtime theorems
themselves use no `sorry` and no custom axioms. Of the six parser theorems,
`parser_complete` is the only one that depends on `Classical.choice`. The lexer's
`tokenize_sound` and `posLexerAgrees` and the `parseStr_*` theorems depend on it too
([`GUARANTEES.md`](GUARANTEES.md)).

The validators establish that the emitted automaton satisfies the runtime
properties. They do not prove that the untrusted frontend preserved the author's
intended grammar; semantic correctness is relative to the emitted `Grammar`.

## 2. Trust boundary

**Trusted verified core** (`LeanParserGenerator/Runtime`, excluding `Exec.lean`,
`ExecFast.lean`, `ExecStream.lean` and `Diagnostic.lean`):

- dependent grammar, parse-tree, automaton, and stream interfaces;
- interpreter;
- safety and completeness validators plus their linking theorems;
- soundness, operational safety, completeness, and unambiguity proofs;
- the lexer specification that the string-level theorems are stated against:
  `MatchStep` and `Tokenization` (`Lexer/Spec.lean`), `Lexing`, `PosLexing` and
  `TokenLexeme` (`Lexer/Lexing.lean`), and `AllNodeText` (`Lexer/SpanText.lean`).

**Untrusted implementation:**

- `.lig` frontend and normalized IR;
- nullable/FIRST analysis and Pager construction;
- certificate annotation and code emitters;
- lexer DFA construction and table emission (the emitted tables are validated by
  `native_decide` and the scanner is proved sound, §9.7–9.8 — parallel to the
  parser: construction is untrusted, the checked tables are not; the `lexre`
  frontend stays unverified; the byte tables are checked by `byteUnicodeValidated`,
  and Lean's `String` decoding is trusted as part of the runtime);
- `Runtime/Exec.lean`, `Runtime/ExecFast.lean`, `Runtime/ExecStream.lean`,
  `Lexer/StreamRun.lean`, `Runtime/Diagnostic.lean` and the executable backend.

A malformed automaton certificate or refinement witness fails generated
validation. `Runtime/Exec.lean` remains an implementation rather than part of the
specification; `Runtime.Refinement.run_refines` proves its generated instances
simulate the trusted dependent interpreter.

## 3. Repository layout

```text
LeanParserGenerator/
├─ Runtime/
│  ├─ Alphabet.lean
│  ├─ Grammar.lean
│  ├─ Automaton.lean
│  ├─ Buffer.lean
│  ├─ Interpreter.lean
│  ├─ Correct.lean
│  ├─ Safety.lean
│  ├─ Complete.lean
│  ├─ Validator/Safe.lean
│  ├─ Validator/Complete.lean
│  ├─ Exec.lean                 # native non-dependent engine
│  ├─ ExecFast.lean             # fused-reduce engine runFast, StackOps, FuseOK; runFast_eq_run
│  ├─ ExecStream.lean           # Source, goSrc/runSrc: the LR engine over a pull source = goFast
│  ├─ ParseEnd.lean             # parse consumes ≤ 1 token per step; no accept before `$`
│  ├─ Span.lean                 # source spans on tokens/values, Span.fold, line:col rendering
│  ├─ SpanGrammar.lean          # span grammars: positioned trees, ptSpan/ptSem, derived Grammar
│  ├─ Diagnostic.lean           # Menhir-style syntax-error diagnostics (unverified)
│  ├─ GrammarView.lean          # inspectable grammar view (§12)
│  └─ Refinement.lean           # generic native/dependent simulation, with spans
├─ IR/Grammar.lean
├─ Construct/
│  ├─ Analysis.lean             # nullable and FIRST
│  ├─ LR0.lean                  # item cores and augmentation
│  ├─ LR1.lean                  # canonical LR(1) operations and Pager
│  ├─ Tables.lean               # Pager tables
│  └─ Annotate.lean             # validator certificate
├─ Frontend/
│  ├─ File.lean                 # hand-written .lig parser, prepareGrammar
│  ├─ Macros.lean               # parameterized-rule macros (list, separated_list, …)
│  ├─ Diagnostics.lean          # grammar checks shared by the CLI and the language server
│  ├─ LigLexer.lean, LigParse.lean, lig.lig, Generated/   # bootstrapped .lig parser (§15)
├─ Emit/
│  ├─ Codegen.lean              # parser backend
│  ├─ CodegenVerified.lean      # dependent specification backend
│  ├─ CodegenLexer.lean         # lexer backend
│  ├─ CodegenLexerRoundtrip.lean, CodegenParserRoundtrip.lean   # roundtrip modules
│  ├─ CodegenRust.lean, Rust/   # Rust backend (experimental, no proofs)
│  └─ ErrorList.lean, Builder.lean, Quote.lean
├─ LSP/                         # language server
└─ Lexer/
   ├─ Regex.lean                # regex, CharClass, nullable/deriv, longestMatch
   ├─ Engine.lean               # Tokenizer, Compiled tables, tokenize, tokenizeStr
   ├─ DFA.lean                  # untrusted DFA construction, scan/scanStr, FlatDFA + flatScan
   ├─ Spec.lean                 # bestMatch, MatchStep, Tokenization spec objects
   ├─ Validator.lean            # LexCert certificate and Boolean validate
   ├─ Tokenize.lean             # tokenize_congr unambiguity + tokenize_sound
   ├─ StringScan.lean           # byte-index scanStr/tokenizeStr = List Char spec (bridge)
   ├─ FlatScan.lean             # flat state×class scan = DFA.scan given agreements
   ├─ FlatValidator.lean        # a-posteriori flatValidate → the three agreements
   ├─ FlatTokenize.lean         # tokenizeFlatStr = tokenize (the emitted runtime)
   ├─ FastAct.lean              # FastActs action table, lexemeAt, tokenizeFlatStrPosF = tokenizeFlatStrPos
   ├─ ByteScan.lean, ByteValidator.lean, ByteTokenize.lean   # byte scanner, lexPos, tokenizeByte
   ├─ BytePull.lean             # pullAux/pullAuxF byte pull step, pullSource, PosLexerAgrees
   ├─ ByteUnicode.lean          # byteUnicodeValid → byte agreements for every Char
   ├─ ByteAgree.lean            # byteScan = flatScanStr, lexPosAux = tokenizeFlatStrPosAux
   ├─ LexerSound.lean           # tokenizeFlatStrPos_sound, pullSource_fails_tokens
   ├─ Lexing.lean               # Lexing/PosLexing: completeness and uniqueness of tokenization
   ├─ SpanText.lean             # AllNodeText: node spans of a tree over a PosLexing as text of s
   ├─ Roundtrip.lean            # lexer roundtrip theorem (docs/ROUNDTRIP.md)
   └─ StreamRun.lean            # goStream/runStream (specialized stream engine) = goSrc, runStreamFast
```

The `%lexer { … }` surface syntax is parsed by `Frontend/File.lean` (the
`scanRegex*` functions), the same frontend that reads the rest of the `.lig`.

`Main.lean` is the `leanparsergenerator` CLI. `test/` contains grammars,
hand-written token/AST modules, committed generated modules, and regression tests.

## 4. Verified runtime

### 4.1 Grammar split

The computable grammar signature is separate from semantic types:

```lean
class GrammarSig where
  Terminal : Type
  NonTerminal : Type
  Production : Type
  prodLhs : Production → NonTerminal
  prodRhsRev : Production → List (Symbol Terminal NonTerminal)

class Grammar extends GrammarSig where
  semT : Symbol Terminal NonTerminal → Type
  prodAction : (p : Production) →
    arrowsRight (semT (.NT (prodLhs p))) ((prodRhsRev p).map semT)
  Token : Type
  tokenTerm : Token → Terminal
  tokenSem : (tok : Token) → semT (.T (tokenTerm tok))
```

Validators depend only on `GrammarSig`, so generated validation expressions are
native-computable. The interpreter and semantic theorems depend on `Grammar`.
Productions store the RHS in reverse stack-pop order.

### 4.2 Automaton certificate

`Automaton` supplies action/goto tables and the annotations checked by the two
validators:

- `lastSymb`;
- `pastSymb` and `pastStates` stack-shape summaries;
- LR(1) items and lookaheads;
- nullable and FIRST tables;
- initial-state start nonterminal.

Shift and goto values carry equalities tying target states to incoming symbols.
This makes malformed stack transitions explicit in the type of the table.

### 4.3 Interpreter and streams

The dependent stack is:

```lean
List (Σ state : NonInitState, semT (lastSymb state))
```

`TokenStream` abstracts sequential `head` and `tail`. Proofs use the transparent
`Nat → Token` instance; other stream implementations can use the same runtime.
`parseFix` uses logarithmic fuel: `logN` permits up to `2^logN` steps.

The dependent stack's element type depends on a runtime state through
`semT : Symbol → Type`. Lean therefore cannot compile the generic verified
interpreter after type erasure. Generated dependent specification parsers run by kernel
reduction (`decide +kernel`, §4.4), while their Boolean certificates use `native_decide`.

### 4.4 Span grammars

Generated grammars are `Runtime.SpanGrammar`s (`Runtime/SpanGrammar.lean`). A span grammar
has the fields of `Grammar` except that its tokens are positioned and its actions take
the spans of their right-hand-side symbols first:

```lean
class SpanGrammar extends GrammarSig where
  semT : Symbol Terminal NonTerminal → Type
  prodAction : (p : Production) → List Span →
    arrowsRight (semT (.NT (prodLhs p))) ((prodRhsRev p).map semT)
  Tok : Type
  tokenTerm : Tok → Terminal
  tokenSem : (tok : Tok) → semT (.T (tokenTerm tok))
```

`semT` carries no span. The spans live in the parse tree, whose leaves are
`Positioned Tok`, and are computed by library functions:

- `ptSpan pe t` is the span of a tree whose preceding token ends at `pe`: a leaf's token
  span, or the span of `Span.fold pe` of the children's node spans (`ptlNodeSpans`). A
  node span (`Runtime.NodeSpan := Span × Bool`) is a span and a flag that is `true` iff
  the child's word is empty. `Span.fold` starts the node at the start of its first child
  with a nonempty word (`Span.firstStart`), ends it at the end of its last child
  (`Span.listEnd`), and sets the flag to the conjunction of the children's flags
  (`Span.allEmpty`). `Span.fold pe []` is the empty span `(pe, pe)`. The width of a span
  does not tell whether the word is empty, because a token can have a zero-width span
  (the end-of-input token), so the flag is carried. The Rust backend uses the same
  convention (`prev_end` and `ValueEntry.empty` in `Emit/Rust/Values.lean`).
- A child starts after the word before it: in `ptlNodeSpans`/`ptlSem` the child of the cell
  `cons q t` is evaluated at `wordEnd pe wordQ`, the end of the last token of `q`'s word
  (or `pe` when that word is empty).
- `ptSem pe t` passes each action the spans of its children.

Facts proved once: `ptSpan_endPos` (a node's span ends at `wordEnd pe word`),
`ptSpan_startPos` (it starts at `wordStart pe word`, the start of the first token of its
word, or `pe` when the word is empty), `ptSpan_eq` (both together:
`ptSpan pe t = ⟨wordStart pe word, wordEnd pe word⟩`), `ptSpan_of_nil` (an empty word
gives `(pe, pe)`), and `allSpanFacts` (every node of a tree satisfies `SpanFacts`,
`AllSpanFacts`). `SpanFacts pe word sp` is `sp = ⟨pe, pe⟩` for an empty word and
`sp = ⟨first token's start, last token's end⟩` otherwise. A node whose leftmost children
derive the empty word, such as a left-recursive `list(X)` or a rule that begins with one,
starts at its first token. `Lexer.PosLexing.allNodeText` (`Lexer/SpanText.lean`) combines
these facts with a positioned tokenization of `s`: every node's span delimits a substring
of `s`, and every leaf's span is its lexeme (`AllNodeText`, §6.1), so the span of a node
with a nonempty word is the byte range from the start of its first lexeme to the end of
its last lexeme.

The interpreter is not changed. A span grammar runs on its derived grammar
`SpanGrammar.toGrammar`, whose semantic value for `s` is
`semR s = Pos → NodeSpan × semT s` and whose token type is `Positioned Tok`. An `ε`
subtree needs the position `pe` of the token before it, which its own word does not
determine, so the derived value is a function of that position. `readerAction p`
evaluates the children left to right, each from the end of the previous one, folds their
node spans, and applies the action to their spans (without the flags). The theorem
`ptSem_toGrammar` proves that the derived semantics of a tree is
`fun pe => ((ptSpan pe t, word.isEmpty), ptSem pe t)`, so `parseCorrect`, `parseComplete` and
`unambiguity` transfer without new proofs (`SpanGrammar.parseCorrect`,
`SpanGrammar.parseComplete`, `SpanGrammar.unambiguity`). The value of a parse is the
derived value at byte 0. The derived values are evaluated by `decide +kernel` in the
calculator regression test; the elaborator's `decide` does not finish on them.

## 5. Pager construction

`Construct/LR1.lean` implements Menhir's two-phase Pager design:

1. Build closed LR(1) candidates and transitions.
2. Group states by LR(0) core.
3. Drop candidates subsumed by an existing family member.
4. Repeatedly fuse states satisfying Pager's token-wise weak compatibility
   criterion.
5. Traverse again, redirect each transition candidate to a subsuming family
   member, and number only reachable states.

Compatibility is not transitive, so the growing fused candidate is checked again
against the remaining family. The grammar has no distinguished `error` token;
its generated `$` is an ordinary terminal, so Menhir's special error/stream-end
compatibility predicates are not needed.

Completed items reduce only on their LR(1) lookaheads. The exact final
`Collection.lr1Items` array is consumed both by table construction and certificate
annotation, preventing the executable tables and validator items from drifting.

`nullable` and `firstSets` are computed once in `pagerFrom` and passed into
`lr1Closure`/`lr1Goto`/`lr1Start`. LR(1) closure is called once per (state, symbol)
during both the discovery and numbering traversals — thousands of times on a
large grammar — so recomputing the two fixpoints inside `lr1Closure` (as an earlier
version did) made construction quadratic in the analysis cost. Threading the cached
tables through cut c99 construction from ~25 s to ~3 s with no change to the result.

`numberPager` keeps a `Std.HashMap (List AnnItem) Nat` from each discovered state to
its number, so the dedup lookup for a transition target is O(1). The previous
`states.findIdx? (· == target)` scanned every discovered state comparing full item
lists, which is O(states² × itemsize). The map mirrors `states` exactly — a state is
pushed and inserted together — so state numbering, and therefore the emitted
automaton, is unchanged.

Permanent tests cover:

- an LR(1)-not-LALR grammar requiring split same-core states;
- an ambiguous grammar that must still report a conflict;
- the no-incoming-edge invariant for state 0;
- generated safety/completeness validation and parser behavior.

## 6. Generated backends

One CLI invocation parses and constructs the grammar once, then renders both
modules from a shared `PreparedGrammar`:

```sh
leanparsergenerator Foo.lig
```

Output names come from the `.lig` stem. `--out-dir` and `--module-prefix` move the
modules, and `--only verified|parser|lexer|rust` writes a subset.

### 6.1 Dependent specification module

The dependent specification output contains:

- finite index types for terminals, nonterminals, productions, and states;
- a computable `GrammarSig` and `Automaton`;
- the dependent semantic `Grammar`;
- validator certificates and derived `Safe`/`Complete` properties;
- a kernel-reducible parser entry point.

The grammar is a `SpanGrammar` (`spanGrammarInst`, §4.4), and `grammarInst` is its
derived `Grammar`. Each `semanticAction<p>` takes the list of right-hand-side spans first
and binds the span variables its action names (`x_span := spans.getD i Span.dummy`);
`ParserStartTree word` is a tree over a word of positioned tokens. The parser theorems
are stated on the positioned tokens the executable parser reads:

- `parse_eq_dependent input k : E.parse input k = parse input k` for every
  `input : List (Positioned Tok)`;
- `parser_sound`: the EOF-padded stream of an accepted input (`toStream input`) starts
  with the word of a tree whose value at byte 0, `SpanGrammar.ptSem ⟨0⟩ tree`, is the
  result;
- `parser_complete`: a tree over `word` within the fuel is accepted with that value;
- `parser_unambiguous tree₁ tree₂ pe`: two trees over the same word have the same span
  and value at every `pe`;
- `parser_err_free`, `parser_ne_err`.

With `%option parseStr`, a `%lexer` block and a paired executable module, the
specification module also relates `parseStr` to `tokenize`, the dependent parser and the
lexer specification (§13, "The stream engines"). No theorem takes a hypothesis about
spans or the lexer:

- `abbrev PosLexerAgrees : Prop := Lexer.PosLexerAgrees L.cbyte L.tokenize` and
  `posLexerAgrees : PosLexerAgrees`, from `L.posLexerAgrees` in the lexer module: the
  positioned byte lexer `lexPos` and `tokenize` give the same `toOption` on every input;
- `parseStr_eq s k ts (h : L.tokenize s = .ok ts) : E.parseStr s k = E.parse ts k`;
- `parseStr_eq_dependent … : E.parseStr s k = parse ts k`, the dependent parser on the
  positioned tokens;
- `parseStr_sound …`: an accepted `parseStr` has a parse tree, through `parser_sound`.

With a `%eof` token that carries no value, also:

- `parseStr_eq_none_of_tokenize_error s k e (h : L.tokenize s = .error e) :
  E.parseStr s k = none`, and `parseStr_eq_none_of_lexPos` for a failing `lexPos`;
- `runStream_ne_ok_of_tokenize_error s k e h : ∀ v, E.runStream s k ≠ .ok v`. The result
  can be `.reject` or `.timeout` as well as `.err`: the parser can stop on a syntax error
  before it reaches the lex error;
- `parseStr_sound_tokenize s k p (accepted : E.parseStr s k = some p)`: some `ts` with
  `L.tokenize s = .ok ts`, and a parse tree over a prefix of `ts` (followed by EOF
  padding) with value `p`.

For a lexer with one mode whose rules all `stay`:

- `parseStr_sound_tokenization` (also needs the valueless `%eof` token) adds
  `Lexer.Tokenization L.rules0 s.toList` and `Lexer.tokenize L.lexer s = .ok (ts.map (·.val))`
  to `parseStr_sound_tokenize`, and `tokenize_parse_sound s k ts p h accepted` is the same
  for `L.tokenize s = .ok ts` followed by `E.parse ts k = some p`;
- completeness and unambiguity at the string level, value level (the tokenization is a
  `Lexer.Lexing` with its steps, §9.8): `parseStr_complete s k ts h tree fuel`
  (`E.parseStr s k = some (ptSem ⟨0⟩ tree)` for a tree over the tokens of `tokenize s`),
  `parseStr_complete_lexing` (from a `Lexing` of `s` with steps `steps`: `tokenize s` is
  `ts` with `ts.map (·.val) = Lexer.lexingTokens L.lexer L.lexer.start s.toList steps`,
  and every tree over `ts` within the fuel is accepted), `parseStr_unambiguous s h₁ h₂
  tree₁ tree₂` (two derivations of `s`, each the tokens of `L.tokenize s = .ok tsᵢ` and a
  tree over them, have `ts₁ = ts₂` and the same value). The value-level statement ties the
  tokens to `s` through `tokenize`, not through a `Lexing` alone: a `Lexing` fixes the
  token values but not their spans, and an action that reads a span can give different
  values for different spans. `Lexer.Lexing.unique` states that the steps of `s` are
  unique;
- the same over positioned tokens, where `L.Lexes s ts` is the positioned tokenization of
  `s` (`Lexer.PosLexing`, §9.8: each token's span delimits its lexeme and skip rules
  consume the bytes between tokens): `parseStr_sound_lexes` (with a valueless `%eof`
  token: an accepted `s` has `L.Lexes s ts` and a tree over a prefix of `ts` with the result
  as value), `parseStr_complete_lexes`, `parseStr_unambiguous_lexes` (two derivations of `s`, each a
  positioned tokenization and a tree over it, have the same tokens, and their trees the
  same span and value), and `parseStr_node_spans s ts h tree`
  (`Lexer.AllNodeText (Lexer.modeAct L.lexer L.lexer.start) L.lexer.eofToken s ⟨0⟩ tree`,
  `Lexer/SpanText.lean`: every leaf's span is `[a, b)` for positions `a ≤ b` of `s` and a
  rule's action emits its token from the lexeme `s.extract a b`, or it is the end-of-input
  token at the end of `s` (`Lexer.TokenLexeme`); every inner node's span is `[a, b)` for
  positions `a ≤ b` of `s` (`Lexer.SpanIn`) that satisfy `SpanFacts`: for a nonempty word,
  `a` is the start of the lexeme of its first token and `b` the end of the lexeme of its
  last token; for an empty word, `a = b = pe`, the end of the token before the node);
- with a valueless `%eof` token that the `eof` rule of the `%lexer` block emits, the tree covers the tokens: `word_eq_of_lexes s ts h tree rest hs` (if `L.Lexes s ts` and
  `toStream ts = appList word rest` for a start tree over `word`, then `word = ts`) and
  `parseStr_sound_exact s k p accepted` (an accepted `s` has `L.tokenize s = .ok ts`,
  `L.Lexes s ts` and a tree over exactly `ts` with value `p`). They use the lexer module's
  `L.lexes_eof_last` (the positioned tokenization ends with the `%eof` token at the end of
  `s`, and no other token is the `%eof` token, from `L.noEofEmit`) and `endMarker_last`
  (`native_decide`: `$` is the last symbol of every `S'` production, and no other
  position of a right-hand side holds `$` or `S'`). The library lemma is
  `Runtime.start_word_eq` (`Runtime/ParseEnd.lean`): a start tree's word ends with its only
  `$` token, so a word that begins the stream of a list whose only `$` token is the last
  one is that list. `endMarker_last` holds for every grammar the frontend accepts: `$` and
  `S'` come from the augmentation, and a production that names the `%eof` token is
  rejected.

The other soundness theorems (`parser_sound`, `parseStr_sound`, `parseStr_sound_tokenize`,
`parseStr_sound_tokenization`, `tokenize_parse_sound`, `parseStr_sound_lexes`) give a tree
over a prefix of the EOF-padded token stream (`toStream ts = appList word rest`).
`parser_sound` holds for any token list, without the lexer facts above; `parseStr_sound`,
`parseStr_sound_tokenize`, `parseStr_sound_tokenization`, `parseStr_sound_lexes` and
`tokenize_parse_sound` state the same prefix form for the tokens that `tokenize s` returns.

The theorems that need a valueless `%eof` token use `startProds_end` (every production of `S'` has `$` on its
right-hand side, by `native_decide`), `tokenTerm_eq_end` (only the `%eof` token has
terminal `$`, by a case split on the token type) and the lexer module's `L.noEofEmit`.
They are emitted when the `%eof` token carries no value. The completeness, unambiguity
and node-span theorems need only the one-mode, `stay` condition.

Here `L` is the lexer namespace and `E` the parser namespace. `#print axioms` on these
theorems shows the standard axioms and per-grammar `native_decide` axioms only.

### 6.2 Parser module

The executable output contains:

- a generated sum type `V` covering every semantic value type;
- `abbrev VP := Runtime.NodeSpan × V`, the engine value: each stack cell carries the
  semantic value together with its source span and a flag that is `true` iff its word is
  empty;
- token decoding `decode : Runtime.Positioned Tok → Nat × VP`, attaching each
  token's span;
- semantic actions: `semV : Nat → List Span → List V → V` runs the action of a
  production on the values of its right-hand side and, when the action names
  `x_span`, binds it from the span list (`spans.getD i Span.dummy`). The engine's action
  is `sem := Runtime.Exec.spanSem semV`, which computes the node span in the library:
  `Span.fold (stackEnd rest)` of the popped node spans, where `stackEnd rest` is the end
  of the cell below the popped cells (byte 0 on the empty stack). That is the end of the
  last shifted token, so an empty right-hand side gets the empty span there, as in the
  Rust backend. The fused reduces `fuse<p>` compute the same node span inline from the
  cell offsets and flags (`Span.firstStart` and `Span.allEmpty` unfolded into a chain of
  `cond` on the flags, which stops at the first child with a nonempty word); for an empty
  right-hand side they read the top state and the end of the top cell with one match
  (`Stk.withTop`, with `Stk.withTop_eq`). The cells of tokens and of lead-nonempty
  nonterminals (`Construct.leadNonempty`: every production starts with a token or another
  such nonterminal) have no flag field: they use the constructors `cUnitN`/`c<i>N`, which
  `Stk.toList` maps to the flag `false`. The chains stop at the first such child, whose
  `__b` is the start, and the flag of the node is then `false`. `Stk.ofList` builds the
  flagged constructors only, so a fused reduce declines on a stack it rebuilt; that happens
  only after the slow path. `Construct.leadNonempty` is not trusted: the `fuseOK<p>`
  proofs check each `false` by `rfl` (`cond false x y` and `false && x` reduce). An
  action that never mentions `x_span` binds no span variable, and generated
  `semV`/`fuse<p>` set `linter.unusedVariables false` so that an ignored span is not a
  warning;
- flat Pager action/goto arrays;
- `run : List (Runtime.Positioned Tok) → Runtime.Exec.Result VP` and
  `parse : List (Runtime.Positioned Tok) → Option StartTy`, which drops the node span;
- with `%option parseStr` and a `%lexer` block, `runStream (input : String)
  (logNSteps := 20) : Runtime.Exec.Result VP` and `parseStr (input : String)
  (logNSteps := 20) : Option StartTy`, which pull tokens from the byte lexer as the
  parser needs them (`Lexer.runStreamFast` instantiated with `flat`, `fuse`, `termOf`,
  `L.cbyte` and `L.fastActs`), and five theorems with no lexer or span hypothesis:
  `runStream_eq_runSrc` (the specialized loop equals `runSrc` over
  `pullSource (pullAux L.cbyte input.toUTF8)`), `runStream_eq_lexPos` and
  `parseStr_eq_lexPos` (if `Lexer.lexPos L.cbyte input = .ok ts`, the stream entry
  points equal `run ts` and `parse ts`), `runStream_eq_run` (the same against
  `Runtime.Exec.run table (ts.map decode)`, through `stackLawful` and `fuseOK`), and
  `parseStr_total` (the input lexes to some `ts` and `parseStr` is `parse ts`, or
  the lexer delivers a prefix and fails, and `parseStr` is `none` or `parse` of an
  extension of the prefix). Each proof unfolds the entry points and applies one library
  lemma with `L.fastActs_agree_byte`;
- Menhir-style diagnostics wrappers `terminalName`/`diagnose`/`diagnoseSpanned`/
  `errorMessage` and, with a `%lexer` block, `errorMessageStr`,
  with the `errorFormat` compiled from the messages file of `%option messages`
  ([`ERROR_MESSAGES.md`](ERROR_MESSAGES.md)). `diagnose` recovers the offending token's span
  from `VP` for `line:col` rendering.

Both modules are generated from identical augmented grammar, state graph, and
parse tables. The paired specification module additionally emits a symbol-indexed
encoding into `V` (`refinementEncodeValue s v = .ctor v`), native-checked table/decoder
obligations, per-production semantic-action proofs, `parserRunRefines`, and
`parse_eq_dependent`. The per-production obligation is span-free:
`refinementSemanticAgrees<p> : ∀ spans values, E.semV p spans (values.encode …).reverse =
refinementEncodeValue _ (values.apply (prodAction' p spans))`, closed by `rfl`. The spans
are handled once in the library: `Runtime.Refinement.eraseStack` evaluates each derived
stack value (a function of a position, §4.4) at the end of the erased cell below it,
which is where `spanSem` reads the position of an empty right-hand side.
The generic simulation in `Runtime/Refinement.lean` relates stacks, shifts,
reductions, finite EOF-padded inputs, matching logarithmic fuel, and final parser
results. The sum representation uses no `unsafeCast`.

## 7. Generator invariants

These constraints are not obvious from the emitted APIs and must be preserved:

1. **Augmentation is `S' → S $`.** Consuming `$` makes the accepted start
   language prefix-free and gives completeness the required start behavior. The
   augmented action ignores `$` and returns the `S` value.
2. **State 0 is only `Init`.** Pager state `k + 1` maps to `Ninit ⟨k⟩`; state 0
   has no incoming edge. The disjoint types are required by safety validation.
3. **Dependent tables use reducible `match`-on-`Fin`.** Shift/goto equalities
   close by `rfl` only when `lastSymb` reduces by iota; array lookup is too opaque.
4. **Production contents use one dependent match.** `prodContents` returns the
   `(lhs, rhsRev)` pair and action together through `box`. Separate large matches
   cause quadratic type reduction on Cedar-sized grammars.
5. **Large finite matches have a catch-all.** Lean does not always recognize
   consecutive `Fin` literal arms as exhaustive at large cardinalities.
6. **`grammarInst` extends the emitted `sigInst`.** Their signatures must be
   definitionally equal so validators and interpreter use the same automaton.
7. **Executable tables are flat arrays.** Thousands of generated match arms are
   expensive to elaborate; row-major arrays keep generated modules tractable.

## 8. `.lig` grammar syntax

A grammar is read at build time:

```text
%header {
import calc.CalcAst
open Calc
}
%tokentype Tok
%token PLUS TIMES LPAR RPAR
%token <Int> NUM
%token EOF
%eof EOF
%start expr
%%
expr :: Int
  | e=expr PLUS t=term    { e + t }
  | t=term                { t }
term :: Int
  | t=term TIMES f=factor { t * f }
  | f=factor              { f }
factor :: Int
  | LPAR e=expr RPAR      { e }
  | n=NUM                 { n }
```

- `%header` is copied verbatim into the generated module.
- `%tokentype` names the user's token inductive.
- `%token` declaration order fixes terminal indices; `%token <T>` carries a
  semantic value of type `T`.
- `%unused_token` names declared tokens that no production uses on purpose, such as a
  token that the lexer emits only so that the parser rejects the input. They get no
  "token is never used" warning, and a production that uses one of them gets a warning.
- `%eof` names the token mapped to generated `$`.
- `%start` names the entry nonterminal.
- `%option <name>` sets a code-generation option. The accepted names and their
  values are listed in the README's `%option` table; for example
  `%option module_prefix calc` makes the parser import `calc.CalcLexer`, and
  `%option parseStr` adds the stream engines (§13), and `%option messages <path>` names
  the messages file whose syntax-error and lex-error messages are compiled into the
  parser modules (`docs/ERROR_MESSAGES.md`). Options affect only how the modules are emitted and which
  ones, never the grammar the proofs are about; an unknown name is rejected.
- `name=symbol` binds an RHS value for the Lean semantic action.
- `--` starts a line comment and `/- … -/` is a block comment, outside actions and
  `%header`/`%lexerheader` blocks. `%header`, `%lexerheader`, `%tokentype`, `%eof`,
  `%start` and `%lexer` may appear once each; `%token`, `%unused_token` and `%option` may
  repeat.
- Rule and token constructors must agree with the declarations.
- An optional `%lexer { … }` block defines a tokenizer, so one CLI invocation
  generates the parser and the lexer together (LALRPOP-style). It carries
  `let name = <lexre>` definitions and `| <lexre> [as x] => { <action> } | skip`
  rules (with `enter`/`↓`, `leave`/`↱` mode transitions, `rule <name> { … }` mode
  blocks, and an optional `eof => { … }`; see `docs/LEXER.md` "Modes"), where `<lexre>` is the regex sub-syntax parsed by
  `Frontend/File.lean` into `Lexer.Regex`
  (`"str"`, `'c'`, `_`, `ε`, `[ … ]`/`[^ … ]`, `*`, `+`, `?`, concatenation,
  `|`, grouping, and `let`-name references). Actions are captured verbatim like
  production actions. With only a `.lig` argument, the CLI infers every output from the
  path and its `%option`s: `leanparsergenerator Foo.lig` writes `FooVerified.lean`,
  `FooParser.lean`, `FooLexer.lean` (when a `%lexer` block is present), and
  `FooLexerRoundtrip.lean` (when `%option roundtrip_lexer` is also set) next to the
  input. `--out-dir` and `--module-prefix` override the location and prefix, and
  `--only lexer` writes just the lexer. It builds the DFA and
  validator certificate offline and writes an inspectable `FooLexer.lean` (§9).

The frontend preserves source spans so future `.lig` diagnostics can map errors
from generated Lean back to grammar locations.

### Parameterized-rule macros

A right-hand-side symbol may be a Menhir-style parameterized-rule application, which
`Frontend/Macros.lean` expands (before Pager construction) into a fresh concrete
nonterminal:

```text
top :: Prog
  | items=separated_list(COMMA, item) opt=option(trailer)  { Prog.mk items opt }
```

The built-ins are `list(X)`, `nonempty_list(X)`, `option(X)`,
`separated_list(sep, X)`, `separated_nonempty_list(sep, X)`, and
`separated_list_trailing(sep, X)`. Each distinct
application becomes one auto-named nonterminal (`separated_list_COMMA_item`) with the
usual alternatives and a result type derived from `X`'s declared type
(`Array (…)` / `Option (…)`); `sep` is usually a terminal without a value; if it
carries a value, the value is dropped. Repeated
identical applications share one generated nonterminal.

The list rules are left-recursive and push onto an `Array` (a `Vec` in Rust):
`list(X)` is `L ::= ε { #[] } | xs=L x=X { xs.push x }`, `nonempty_list(X)` starts from
`x=X { (Array.emptyWithCapacity 4).push x }`, and `separated_nonempty_list(sep, X)` has
`xs=L sep x=X`. The first element allocates room for four (`Vec::with_capacity(4)` in
Rust), because most lists in the fixtures are short and growing from capacity 1 cost a
reallocation per list: on the asm fixture's 10 MB input, Lean parse-only went from 95 to
86 ns/token and Rust from 60 to 56, for 7% (Lean) and 9% (Rust) more peak RSS. On the
Cedar corpus (28 files, 49,670 bytes, `cedar-bench`, median of 3 interleaved runs) Lean
lex+parse went from 47.1 to 48.2 ns/byte (+2.5%) and parse only from 24.6 to 25.4
(+3.5%); lex only, which this change does not touch, moved by +1.0%. The Rust
`parse_values` of the Cedar crate went from 17.6 to 18.1 ns/byte (+2.7%); its trace parser
did not change (6.49 ns/byte both). `test/asm/README.md` has the asm measurements.
`separated_list(sep, X)` is `ε { #[] }` or `xs=separated_nonempty_list(sep, X) { xs }`,
so the helper rule is generated too, and a trailing separator is a syntax error.
`separated_list_trailing(sep, X)` accepts one: it is `xs=P { xs }` or `xs=P x=X { xs.push x }`,
where the generated helper `P` is `ε { #[] } | xs=P x=X sep { xs.push x }`. Its language,
`(X sep)* X?`, is the one of BNFC's `separator X sep`, and the one `separated_list` had
before it became left-recursive; grammars translated from BNFC need it. With left
recursion the LR stack stays at a constant depth over a list, and the `Array` is updated in
place, because the accumulator is not shared. Measured on the asm fixture
(`test/asm/README.md`), this is 6–8% faster in Lean and 21–24% faster in Rust than the
earlier right-recursive `x :: xs` / `push_front` expansion on a list of 4.76 M entries.

These are pure surface sugar: the expansion runs before `irOfSurface`, so the IR,
Pager tables, and proofs see only ordinary rules — the trust boundary is unchanged.
Expansion does **not** reduce the automaton's state count (a macro grammar and its
hand-written equivalent produce identical states); it only removes the boilerplate of
hand-writing recursive `list`/`separator` nonterminals, which matters for
list-heavy grammars.

## 9. Lexer

The lexer produces the token type declared by `%tokentype`, with
regular-expression definitions, maximal-munch matching, mode stacks, `skip`, and
an optional `eof => TOKEN` action. It is generated by the offline CLI, parallel to
the parser:

A `%lexer { … }` block in the `.lig` file (§8) is read by `leanparsergenerator`,
which builds the DFA and the validator certificate at generation time
(`Lexer.DFA.build?WithVecs`, ordinary compiled code, like Pager construction) and
writes an inspectable `FooLexer.lean` module: the tokenizer with its DFA tables
and certificate as literal data (a `Lexer.Compiled Tok`), the `native_decide`
validation theorem `FooLexer.validated⟨m⟩`, the maximal-munch soundness corollary
`FooLexer.scanSound⟨m⟩`, the flat `state × class` tables (`FooLexer.cflat`) with
their `native_decide` agreement theorem `FooLexer.flatValidated⟨m⟩`, and a
`FooLexer.tokenize` entry point that runs the fast flat scanner and returns
`List (Runtime.Positioned Tok)` — each token wrapped with its source `Span`
(`Lexer.tokenizeFlatStrPosF` over the action table `fastActs`, proved equal to
`Lexer.tokenizeFlatStrPos` by the emitted `tokenize_eq_flat`; §9.7 step 1, §9.8)
(`Emit/CodegenLexer.lean`). The
bare `List Tok` path stays available as `FooLexer.tokenizeBare`
(`Lexer.tokenizeFlatStr`), used by the roundtrip theorems and the byte path;
`tokenizeFlatStrPos_val` proves the positioned tokens' values are exactly the bare
output, so `tokenize_sound` transfers unchanged. This is the
analogue of the parser's generated
modules — untrusted construction plus emission, with the emitted `native_decide`
the checked boundary.

The DFA construction, scanner, validator, and soundness proofs live in `Lexer/`
and are shared by every generated lexer; only the tables and certificate differ
per grammar. An earlier in-Lean DSL that built the same tables at Lean
*elaboration time* has been removed: there is one path, the CLI, and generated
lexers are written source files, not spliced definitions. `Compiled.ofTokenizer`
(`Lexer/Engine.lean`) still builds the tables at run time, but only as the
cross-check reference used by `test/cedar/CedarBench.lean`, not as a generation
path.

The byte-level lexer was later proved equal to `tokenize` (`PosLexerAgrees`, §9.6.3,
§13), independently of the parser refinement.

### 9.1 Starting point and its cost

The lexer began (`Lexer/Regex.lean`, `Lexer/Engine.lean`, and an in-Lean DSL macro
since removed) as a
live Brzozowski-derivative interpreter. `Tokenizer` holds, per mode, an ordered
list of `Rule`s, each a `Regex` tree and an action. `tokenizeAux` scanned a
`List Char`; at every position `bestMatch` ran `Regex.longestMatch` for every
rule independently, and `longestMatch` took a derivative per character. There was
no offline construction and no table: the automaton was the regex term, walked at
scan time. This subsection records why that was replaced; §9.6 records the
measurements, and the interpreter tokenizer no longer exists.

This is slow, and the slowness is algorithmic, not a constant factor. On Cedar
policies the interpreter lexer measured about 800x slower than the Rust lexer,
while the generated parser was only a small constant factor slower than its Rust
counterpart (the current fused lex+parse is ~1.65x, §9.6.1). The causes of the
interpreter's slowness, in decreasing order of impact:

1. **`longestMatch` scans the whole remaining input.** Its `go` recurses to the
   end of `cs` even after the regex has derived to `never`, so matching a short
   token near the start of an `N`-character input still walks `N` characters. With
   `k` rules this is `O(N² · k)` over a file. This is the dominant term.
2. **No shared automaton across rules.** `bestMatch` re-derived the input against
   all `k` rules at every position; maximal munch was recomputed per rule from
   scratch.
3. **Derivatives are not simplified.** `deriv` builds `cat`/`alt`/`star` nodes
   without collapsing `never`/`epsilon`, so the regex term grows as the scan
   proceeds and `nullable`/`deriv` get slower per step.
4. **`List Char` with per-token `take`/`drop`/`ofList`.** The input is a linked
   list; each token does `O(len)` slicing and rebuilds a `String`.

Rust's lexer is a linear DFA scan, `O(N)` with a small constant. That gap
explains the 800x.

### 9.2 Target: a generated table, mirroring the parser's runtime split

The lexer adopted the *generator + flat-table + generic-runtime* half of the
parser architecture (§1, §6), which is what makes the parser fast:

- An untrusted construction step compiles each mode's rule set to a DFA. Brzozowski
  derivatives move from scan time to build time: derivative classes give the DFA
  states, so the existing `Regex` engine is reused, not discarded.
- An emitter writes a `LexerTables` value: a flat transition `Array` over a
  compressed alphabet (`Char → class id`), per-state accept information recording
  which rule accepts (ties broken by rule order, preserving current semantics),
  and the mode-stack action for each accepting rule.
- A generic `Runtime.Lexer.run` scans a `String` by index against the table,
  tracking the last accepting state for maximal munch, allocating nothing per
  token until it slices the lexeme. This is the lexer analog of
  `Runtime.Exec.run`.

The `.lig` `%lexer` block stays as the surface syntax; it feeds construction
instead of building a `Tokenizer` of live regexes. The table was at one point
built at Lean *elaboration time* inside an in-Lean `lexer` macro; that path was
later replaced by the generated *source file* route the parser backends use
(`Emit/CodegenLexer.lean`, §9), so the DFA and certificate are emitted as literal
data in `FooLexer.lean`.

### 9.3 Where a-posteriori validation does and does not apply

The parser uses untrusted construction plus a validated certificate because LR(1)
construction is hard to prove correct directly, so checking a witness is easier
than verifying the constructor. The lexer takes the same route, for the same
reason and with one structural difference.

The reason: the hard part of `Lexer/DFA.lean` is not the derivative theory, it is
the alphabet partitioning — `classIntervals`, `boundaries`, and the atom grouping
in `transitionsOf`. That code sorts, merges and complements interval lists and
groups atoms by successor vector. Proving it correct means proving all of that
correct. Checking its output does not: the construction already computes the only
certificate needed, namely each state's derivative vector, so annotating the
emitted tables with it is nearly free, and the conditions relating the vectors to
the edges are cheap to check.

The structural difference from the parser: the parser's validators enumerate the
alphabets, because terminals, states and productions are `Finite`. The lexer
cannot do that — its alphabet is the 1.1M Unicode scalar values. Every validation
condition therefore has to be *interval arithmetic* over `CharClass` (containment,
disjointness, coverage) rather than quantification over characters. §9.7 gives the
conditions in that form.

This is also why `CharClass.opaque` has to go before any of it (§9.7). An opaque
`Char → Bool` has no interval structure to check, which is the same reason it
defeats `DecidableEq` and makes the `opaqueWindow` assumption in `classIntervals`
unprovable.

§9.7 has since been carried out (steps 0, 2–5; §9.8): the emitted lexer tables are
validated by `native_decide` and the scanner's maximal-munch soundness is proved,
so the lexer's DFA scan is on the verified path. The token→character *frontend*
(the `lexre` → `Regex` translation) remains unverified; the byte tables are checked by
`byteUnicodeValidated`, and Lean's `String` decoding is trusted as part of the runtime
— see the §2 trust boundary and §9.7's "out of scope".

### 9.4 Properties to establish

The target properties, in the order §9.7 builds them:

- **Language agreement.** The DFA state reached after consuming a prefix accepts
  exactly when some rule's regex matches that prefix, i.e. the tables agree with
  `Regex.matchesFull`.
- **Maximal munch.** Each step consumes the longest prefix accepted by any rule,
  ties broken by rule order: `DFA.scan` agrees with `Regex.longestMatch` minimized
  over rule order. `matchesFull` and `longestMatch` are kept in `Lexer/Regex.lean`
  for exactly this purpose — they are the derivative-based statement of what the
  tables are supposed to compute, not an execution path.
- **Tokenization soundness and completeness.** `Lexer.tokenize` returns a token
  list precisely when a maximal-munch tokenization derivation exists, and returns
  that derivation's tokens (§9.7 step 2).
- **Unambiguity**, which unlike the parser's is a lemma rather than a separate
  obligation: maximal munch is deterministic, so the derivation is unique, and
  uniqueness gives unambiguity without a `Complete`-style hypothesis.
- **Round-trip (token fixed point).** Lex a source to tokens `T₁`, render `T₁`
  back to text, lex that text to `T₂`, and require `T₂ = T₁`. This is a fixed
  point on the *second* lex, not a text-identity round trip, and it is not
  unconditional. Some actions are lossy by design, and the Cedar lexer
  (`test/cedar/CedarLexer.lean`) shows every case:
    - keyword folding: `keywordOrIdentifier` maps `"if"` to `.IF`, dropping the
      surface text;
    - value normalization: `NUMBER value.toNat!` discards leading zeros and the
      original digit string;
    - text stripping: `stripStringQuotes` drops the surrounding quotes;
    - discarded tokens: whitespace and `//` comments `skip`, so they are gone
      after the first lex and cannot round-trip.
  The property therefore needs a defined token→text rendering and holds only up to
  re-lexing equality, and only for tokens whose rendering re-lexes to the same
  token. A correct rendering emits canonical surface text for each token
  constructor (for example, the keyword spelling for `.IF`, a canonical decimal
  for `.NUMBER n`, a re-quoted-and-escaped form for `.STRINGLIT`), and skipped
  tokens are absent from `T₁`. Stating and proving this is a reason
  to keep token payloads carrying enough information to reprint, or to accept the
  documented lossy cases explicitly.

### 9.5 Plan of work

The work was done in this order and is complete (§9.6 for timings, §9.7/§9.8 for
proofs): (1) baseline with `test/cedar/CedarBench.lean`; (2) cheap derivative fixes
keeping the interpreter shape (stop `longestMatch` at `never`, `never`/`epsilon`
smart constructors); (3) build the DFA construction/scan and emit the tables as data
in `FooLexer.lean`, removing the interpreter tokenizer; (4) verify per §9.7 (clear
the blockers, define the `Tokenization` derivation, validator conditions, generic
theorem, per-lexer `native_decide`), then the `String.Pos` runtime and the flat
`state × class` scanner, each carried across a-posteriori without re-proving
soundness. The round-trip rendering (§9.4) was done later as the experimental
`%option roundtrip_lexer` (§16.4, [`ROUNDTRIP.md`](ROUNDTRIP.md)).

### 9.6 Measurements

Corpus: `cedar-spec/cedar-benchmarking/corpus` driven by `test/cedar/CedarBench.lean`.
Native-compiled; per-item
averages for before/after comparison, not absolute figures. Every step below keeps
the token output identical (checksums unchanged).

The lexer went from a live derivative interpreter to a validated flat-table scanner
in four stages, each removing a §9.1 cause:

| Stage | Cedar lex-only | What changed |
|---|---|---|
| Interpreter | ~92,000 us (1 KB file) | whole-input scan + unbounded derivative growth (§9.1 causes 1, 3) |
| Derivative fixes | 755 us/policy | stop `longestMatch` at `never`; `never`/`epsilon` smart constructors |
| DFA (`Compiled.ofTokenizer`) | ~210 us/policy | array-indexed `DFA.scan` shared across rules (§9.1 cause 2, at scan time) |
| `String.Pos` runtime | 143 us/policy | walk the `String` directly, `String.extract` lexemes, no `List Char` (§9.1 cause 4) |
| Flat `state × class` table | **66.8 us/policy** | one `classOf` + one flat table read per char, replacing `stepChar`'s edge-list search |

The tables are emitted as literal data in `FooLexer.lean` (`Emit/CodegenLexer.lean`),
not built at run time; a `.olean` grows by ~876 KB (in line with the parser tables).

The final flat scanner is the current runtime. After the `String.Pos` change a
profiler attributed ~87% of lex-only time to the DFA walk (`DState.stepChar`:
`Array.findSome?` over the state's edges, each a `List`-range `CharClass.mem`);
`Lexer/DFA.lean`'s `FlatDFA` replaces that with a `classOf : Char → classId` (binary
search over sorted class boundaries + a 128-entry ASCII fast path) and a flat
`state × classId → target` array, scanned over `String.Pos` by `DFA.flatScanStr`
(`Lexer/FlatTokenize.lean`'s `tokenizeFlatStr` is the emitted `FooLexer.tokenize`).
Soundness is a-posteriori (§9.7 step 1, §9.8): a Boolean `flatValidate`
(`Lexer/FlatValidator.lean`) checks the flat tables step/accept identically to the
DFA, discharged per lexer by `native_decide`, and `tokenizeFlatStr_eq_tokenize`
proves the emitted tokenize equals the spec `tokenize` (axioms only
`propext`/`Classical.choice`/`Quot.sound`), so `tokenize_sound` transfers unchanged.

Measured effect of the flat scanner vs the `List Char` and `String.Pos` runtimes
(2000 iterations; lex-only checksums identical throughout, so tokens are unchanged):

| Corpus | `List Char` | `String.Pos` | flat | speedup vs `List Char` |
|---|---|---|---|---|
| Cedar `generated/` (22) | 185.3 us/policy | 143 | 66.8 | ~2.2x |

A profiler decomposition of the flat path on Cedar: flat scan ~45 us/policy (~72%,
~29 ns/char), `String.extract` lexeme ~7 us, per-token semantic actions ~11 us
(user code the generator cannot speed up — keyword folding, `String.toNat!`,
token-list building), list building ~0. This is the ceiling for the
scan-representation lever: ~2.2x, sound, tokens identical, not an order of magnitude
because per-token user actions dominate the remainder.

Abandoned along the way, each for the stated reason:
- The `LexRefinement` plan (prove soundness on the fast flat object directly) was dropped once soundness was already proved against `DFA.scan`, leaving the a-posteriori validator as the simpler bridge.
- A linear `classOf` (scan 59 classes per char) regressed on Cedar, so `classOf` is a binary search with an ASCII fast path.
- Building the flat boundaries from complement-resolved `classIntervals` endpoints failed `flatValidate` on the calculator's negated classes, so boundaries are the raw edge-class endpoints (where `CharClass.mem` actually changes).
- A fused `state × 128` direct-ASCII transition table (one read per ASCII char) measured identical to `classOf`+table, so it was not adopted.
- The interim `test/LexerEmitAgreementTest.lean` (compare emitted tables against a run-time rebuild) was removed once the emitted tables are validated directly (§9.7 step 5).
- Against Rust `PolicySet::from_str` the end-to-end lex+parse was ~1.65x on the
  flat scanner with the `redv` engine (§9.6.1), down from ~2.4–2.9x on the pre-flat runtime.
  It is now about 0.75x of the Rust figure recorded there (§9.6.5).
  Cedar's Rust parser fuses lexing and parsing (`logos` DFA + LALRPOP) in one call,
  so there is no Rust lex-only figure to compare against; only the fused unit is
  comparable.

### 9.6.1 Rust comparison (lex+parse as one unit)

Cedar cannot separate lexing from parsing, so the comparison is against the fused
unit on both sides. Rust: the `cedar-benchmarking` `policy_parse` target
(`src/executor.rs`, `bench_policy_parsing`) times `src.parse::<PolicySet>()` — file
read once, 10 warmups, then timed trials with `black_box`. Lean: `CedarBench.lean`'s
`[lex+parse]` (`CedarLexer.tokenize` then `CedarParser.parse`). Both ran on the same
28-file corpus (`cedar-spec/cedar-benchmarking/corpus`: 22 `generated/`, 2
`clauses/`, `tinytodo`, 3 `oopsla/`), native/release, 4000–6000 iterations, all 28
policies accepted on both.

I could not build the `cedar-benchmarking` binary directly against this checkout:
`cedar-policy-generators` has drifted from `cedar` core 4.12.0 (5 × E0599, e.g.
`ExprKind::ExtHasAttr`/`Expr::extended_has_attr` removed from core). That crate is
only used for authorization request generation, not `policy_parse`, so I built a
standalone harness linking only `cedar-policy 4.12.0` that reproduces
`bench_policy_parsing`, recording per-trial time in nanoseconds (the shipped tool
truncates to whole microseconds, which would bias the fast policies; nanosecond
timing is if anything slightly more favorable to Rust).

Per-policy mean over the 28-policy corpus:

| Engine | per-policy mean | notes |
|---|---|---|
| Rust `policy_parse` (lex+parse) | ~117 us | 3 runs: 117.2, 116.3, 116.9 |
| Lean `[lex+parse]`, warm | ~195 us | 5 warm runs: 190.7–201.1 |
| Lean lex-only | ~72 us | matches §9.6 |
| Lean parse-only | ~120 us | `CedarBench` `[parse only]`, full 28-policy corpus |

So Lean lex+parse is **~1.65x slower than Rust** (≈195 vs ≈117 us). The first
Lean iteration paid a ~273 us warm-up cost that the steady state does not; the
warm figure is the fair one. The split is ~72 us lex + ~120 us parse (192 ≈ the
fused 195, so little slack between phases). Two boundaries keep this from being a
pure like-for-like constant factor: the bytes-to-`Char` decode is excluded on the
Lean side (§2), and Rust builds its validated `PolicySet` AST while Lean builds
`CedarAst`, so the parse-side allocation differs.

### 9.6.2 Fused lex+parse: measured, no gain found

Cedar's Rust parser fuses lexing and parsing into one driver (§9.6.1). I measured
whether a fused Lean lexer+parser recovers any of the ~1.65x gap, with a throwaway
harness (since removed) reusing the emitted flat lexer and parser tables so only the
handoff differed. Three fused drivers (log-fuel recursion + `List` stack; imperative
`while` + `List` stack; imperative `while` + `Array` stack) all agreed with the split
path on the 28-file corpus and all ran *slower* (0.95x, 0.88x, 0.47x). Removing the
intermediate `List Tok` recovers nothing here: the list is cheap (§9.6 put list
building at ~0), and each fused loop re-boxes a lookahead per parser step. The `Array`
stack was 2x slower because through `Id.run do`/`let mut` the array reference is not
provably unique, so `push`/`shrink` copy on nearly every step; an in-place
stack needs linearity (`ST` with a unique ref), not pursued once fusion showed no
benefit. Fusion is not made the primary spec anyway — if ever wanted it can be a
library-level equivalence `runFused = runFast (tokenize |>.map decode)`, keeping the
`List Tok` theorems. The one regime not covered is a multi-GB single input file, where the
intermediate `List Tok` is one file-sized allocation; that is a
memory-residency question a 49 KB corpus cannot surface, and fusion there should be
re-measured before committing.

### 9.6.3 A byte-level scanner (implemented and proved)

The `~72 us` Lean lex figure and the `~1.65x` fused gap both *exclude* the
bytes-to-`Char` decode layer (§2, §9.6.1), which is a separate pass over the input
that Rust's `logos` does not pay — `logos` scans UTF-8 bytes directly. The flat
runtime (§9.6, §9.8) scans a `String` by `String.Pos`, i.e. over already-decoded
`Char`s, and the alphabet partition (`Lexer/DFA.lean`) is over Unicode scalar values.
A byte-level scanner moves the DFA alphabet to `UInt8`, scans the `ByteArray`
directly, and folds the decode into the same pass — removing the separate decode and
shrinking the per-char cost (a 256-wide byte table, no `String.Pos` `get`/`next` UTF-8
stepping). This is a structural lever on lex throughput orthogonal to the parser
refinement: the parser theorem still begins at tokens.

The scanner is implemented as a byte-expansion of the already-verified `FlatDFA`,
not a fresh automaton against `Regex` semantics, so the soundness chain
(`FlatDFA = DFA.scan = MatchStep`) is inherited rather than rebuilt. The runtime and
construction are done, and the byte scanner is proved equal to the flat scanner on every
input, given a per-lexer Boolean check over all of Unicode (`byteUnicodeValid`,
`Lexer/ByteUnicode.lean`) that the lexer module discharges by `native_decide`. The
positioned byte lexer `lexPos` is therefore proved equal to `tokenize`
(`PosLexerAgrees`, §13). The details follow.

`Lexer/ByteScan.lean` defines `ByteDFA` (a flat `state × 256` byte-transition table
plus a boundary/intermediate state split — boundary states are the char-DFA states
and the only accepting ones; intermediate states thread the UTF-8 continuation bytes
of a multi-byte code point) and `ByteDFA.byteOfFlat`, which byte-expands a `FlatDFA`
per state per class via `Utf8Ranges.compile` (the standard code-point-interval →
UTF-8 byte-range-sequence construction, so the Unicode catch-all class compiles to 9
sequences, not a million code points). On Cedar's flat DFA this produces 71 byte
states (57 boundary + 14 intermediate), and the byte tokenizer produces byte-for-byte
identical tokens to `CedarLexer.tokenize` on sample policies. Construction is
untrusted, validated a-posteriori.

`Lexer/ByteValidator.lean` proves the byte walk simulates the flat char walk:
`byteScanListGo_consume` shows that from a boundary state, consuming one char's UTF-8
bytes lands on `FlatDFA.step` for that char while passing only through non-accepting
intermediate states (no mid-code-point accept), and `byteScanListGo_eq_flatScanCharGo`
lifts this by induction over the input to show the byte scan and the flat char scan
record the same rule. These are proved with no `sorry` and only the standard axiom
budget, up to `byteScan_rule_eq_flatScanArr`: given the agreements, the byte scan over
`s.toUTF8` records the same rule as the flat scan over `s.toList` (which
`flatScanArr_eq_scan` ties to `DFA.scan`). The abstract byte agreements
(`ByteStepAgree`/`ByteNoMidAccept`, quantified over all `Char`) do not follow from
`byteValidate`: a flat class holds code points with different UTF-8 byte sequences, so
one representative per class does not cover the class. Full code-point enumeration is
too slow (validating `runList = f.step` at every scalar value for every state measured
~250 s of native evaluation on Cedar, 57 states × ~1.1M code points). The check that is
used, `byteUnicodeValid` (`Lexer/ByteUnicode.lean`), walks the UTF-8 prefix tree from each
flat state and stops at any node whose code points lie in one flat class and whose byte
state reaches that class's target uniformly over all continuations; it does not prove
`Utf8Ranges.compile` correct, it checks its output. `agreements_of_byteUnicodeValid`
derives all four agreements from it, and `Lexer/ByteAgree.lean` extends the scan
simulation to the end positions, to scans from any position, and to the tokenizer loop
(§13, "No hypotheses"). On Cedar the check takes 70 ms of `native_decide`
interpretation. The runtime `String.toUTF8`
input is bridged to the `encodeChars` list model by `toUTF8_size_eq`/`toUTF8_getElem_eq`
(via `String.utf8Encode_toList`), the one place `String`/`ByteArray` internals appear.

`Lexer/ByteTokenize.lean` is the runtime byte tokenizer (`CompiledByte` = a
`CompiledFlat` plus per-mode `ByteDFA`; `tokenizeByte` scans `input.toUTF8` by byte
index and slices lexemes with `ByteArray.extract`/`String.fromUTF8!`, reusing the
`needsText` skip). Measured lex-only, byte tokenizer vs the flat `String.Pos`
tokenizer, native/release (the `[byte lex]` phase of `cedar-bench`), tokens
byte-for-byte identical (Cedar 28/28):

| corpus | flat lex | byte lex | speedup |
|---|---|---|---|
| Cedar (28 files) | ~68 us/file | ~58 us/file | ~1.17x |

So folding the UTF-8 decode into the scan removes ~15% of lex time on these ASCII
corpora, where the `String.Pos` cursor's per-char UTF-8 stepping is pure overhead. The
win would be larger on multi-byte input (the byte scanner reads each byte once; the
`String.Pos` path decodes a code point per step).

The emitter (`Emit/CodegenLexer.lean`) now generates the byte scanner into every
lexer: per mode a `ByteDFA` (`FooLexer.cbyte = CompiledByte.ofFlat cflat`) and a
`FooLexer.tokenizeByte` entry point. The proven `FooLexer.tokenize` stays on the flat
`String.Pos` scanner. Every lexer module also emits `FooLexer.byteUnicodeValidated :
Lexer.byteValidAll FooLexer.cbyte = true` (all modes, `native_decide`) and
`FooLexer.posLexerAgrees : Lexer.PosLexerAgrees FooLexer.cbyte FooLexer.tokenize`, which
is what `parseStr` (the stream engine over `lexPos`) uses. `tokenizeByte` is `lexPos`
without the spans (`Lexer.tokenizeByte_eq_lexPos`, by induction on the fuel), so
`FooLexer.tokenizeByte_toOption` gives `(tokenizeByte s).toOption =
(tokenize s).toOption.map (List.map (·.val))` from `posLexerAgrees`. The earlier
one-character-per-class check `byteValidated{m}` (`Lexer.byteValidate`) is no longer
emitted: it does not imply the agreements and no theorem used it.

### 9.6.4 Further lexer optimization candidates

Fusion (§9.6.2) found no gain; the byte scanner (§9.6.3) is the one structural lever
that did, and is implemented. Two smaller lexer-side candidates were tried against the
*measured* hot spots (lex ~72 us: 45 us flat scan, 7 us `String.extract`, 11 us user
actions). Parser-side candidates are recorded separately in §13.

1. **Skip the lexeme copy for fixed-text tokens — done, retained.** `String.extract`
   (~7 us, ~9% of lex) copied the matched bytes for every token, but most tokens
   (`PLUS`, `LBRACE`, punctuation, and — where matched by literal rules — keywords)
   discard the text: the action ignores its `String` argument and emits a constant.
   The emitter now marks each rule text-dependent iff its action binds the lexeme and
   emits (`r.binder.isSome && r.emit.isSome`), recorded as `CompiledFlat.textDep`. The
   runtime (`tokenizeFlatStrAux`) passes `""` for text-independent rules and only
   `String.extract`s for the rest. Soundness: `tokenizeFlatStr_eq_tokenize` gained a
   hypothesis `htext` (a text-independent rule's action is constant in its argument,
   so `""` and the real lexeme give the same `Act`); the proof cases on `needsText`,
   the `false` case rewriting by `htext`. Measured: Cedar lex-only −5.6% (73.7→69.6
   us); tokens identical, `CedarVerified` unchanged.

2. **Reduce `Nat`/`String.Pos` arithmetic in the scan loop — non-optimizing.** At ~29
   ns/char the flat scan is the largest lex cost. `classOf` already routes code points
   `< 128` through an O(1) 128-entry ASCII table and only reaches `bsearch` for
   `n ≥ 128`. The Cedar corpus is 100% ASCII (0 bytes ≥ 128), so the fast
   path is hit on every character and `bsearch` is never entered — there is nothing to
   change. The remaining per-char cost is UTF-8 decode + machine-int arithmetic, which
   only the byte scanner (§9.6.3, deferred) removes.


3. **Unpacked best match in the scan loop — done, retained.** `flatScanStrGo` carried
   the best accepting prefix as `Option (Nat × Nat × s.Pos)`, so every accepting state
   (every character of an identifier or number) allocated a `some` and two pairs that
   the next character freed. `flatScanStrGoU` carries the rule (an `Int`, negative
   for none), the character count and the end position as three loose arguments, and
   allocates only at the exit. The tokenizers then match on `ScanRes`, an inductive
   with one constructor of three fields, instead of the `Option` of nested pairs; that
   removes two more allocations per token. `ScanRes.elim_eq` rewrites the tokenizer's
   `elim` to the `Option` form, and `flatScanStrGoU_eq` proves the loop equal to
   `flatScanStrGo`, so `tokenizeFlatStrAux_eq_single` and `tokenizeFlatStrPosAux_val`
   changed by one `rw` each and `tokenizeFlatStr_eq_tokenize` is untouched. Measured on
   Cedar lex-only: 73 → 50 µs (the loop) → 44 µs (`ScanRes`), tokens identical. The
   same change to the byte scanner (`byteScanGoU`, `byteScan_eq_go`) took
   `tokenizeByte` from 57 to 45 µs, which is now level with the flat scanner, so the
   byte path is no longer faster than `tokenize`.

4. **Lexer actions as a table — done, retained.** The tokenizers called the rule's
   `String → Act Tok` closure on every token, which allocates an `Act` and an `Option`
   per token. Every generated lexer now also emits `fastActs : Lexer.FastActs Tok`,
   one `FastAct` per mode and rule with `emit : Bool`, `trans : Trans` and
   `tok : String → Tok`, and the new loops read the fields directly (§9.8, "Action
   table and pull step"). It makes lexing 12–13% faster on the asm inputs
   (`test/asm/README.md`) and about 11% on the Cedar corpus.

5. **Packed scan result in the pull lexer — done, retained.** The pull step `pullAuxF`
   of the stream path (`parseStr`, `runStream`) called `DFA.byteScan`, which returns
   `Option (Nat × Nat)`, so every scan allocated a `some` and a pair, and the stream
   scans about twice per token (the skipped whitespace and the token). `pullAuxF` now
   calls `DFA.byteScanP`, which returns the rule and the end packed into one `Nat`
   (§9.8, "Action table and pull step"); the value stays a scalar for inputs below 2^47 − 1
   bytes. `byteScanP_eq` proves it equal to the encoding of `byteScan`, and
   `pullAuxF_eq` keeps its statement. Measured on the asm inputs with `BENCH_STREAM`
   against commit 5a8ae55, 3 interleaved rounds: 202.8 → 190.3 ns/token at 1 MB,
   223.6 → 212.3 at 10 MB, 228.1 → 217.9 at 100 MB (−6.2%, −5.1%, −4.5%, ranges
   disjoint), peak RSS unchanged (`test/asm/README.md`). The list path (`tokenize`,
   `run`) does not call `pullAuxF` and is unchanged.

### 9.6.5 Where lex+parse stands

Cedar, 28 files, this machine: lex+parse 223 → 88 µs/policy (lex 73 → 44, parse 153 →
43). The Rust figure in §9.6.1 (117 µs) was measured on another machine, so
the ratio is indicative only. On the same machine the old Lean figure was 223, not
195.
Lexing is now 50–60% of the total. A `perf` profile of Cedar lex-only has the scan loop
at 30%, the per-token allocations and frees at about 40%, and the user actions
(keyword lookup, `String.toNat!`) at 5%.

### 9.7 Verification plan

This is the plan the verification follows; §9.8 records what is implemented (steps
0–5 are all done — step 1, the flat table, is the emitted runtime). It mirrors the
parser's architecture (§1, §6, §11)
rather than only borrowing its tactics: an untrusted construction, a Boolean
validator over an emitted certificate, one generic theorem turning validation into
the properties, and per-lexer `native_decide` to discharge the Boolean. The
differences from the parser are that the alphabet cannot be enumerated (§9.3), the
fuel bound is exact rather than logarithmic, and unambiguity is a lemma rather than
an obligation.

**Step 0 — clear three blockers.** None of the rest is worth starting first.

- Remove `CharClass.opaque`. It makes language agreement unprovable
  (`classIntervals` scans `[0, opaqueWindow)` and *assumes* the predicate is false
  above, which cannot be shown for an arbitrary `Char → Bool`), it merges DFA
  states wrongly (`CharClass.beq` compares opaque classes by name only, so two
  different predicates sharing a name are treated as equal), and it blocks
  `DecidableEq CharClass` and hence the validator. It is not needed: Lean's
  `Char.isWhitespace` resolves to exactly `[(9,10),(13,13),(32,32)]`, so
  `test/cedar/CedarLexer.lean` and `test/cedarschema/CedarSchemaLexer.lean` can use
  an explicit class. Note the separate finding that this exposed: Lean's
  `Char.isWhitespace` is false for U+0085, U+00A0, U+2028 and U+3000, where Rust's
  `char::is_whitespace` is true, so the Cedar fixtures may not match
  `grammar.lalrpop` on Unicode whitespace. That is a fixture-fidelity question to
  settle before differential testing against the Rust parser, independent of this
  plan.
- Make `DFA.build` signal failure. Its loop is
  `while !worklist.isEmpty && steps > 0`; on fuel exhaustion the unprocessed states
  keep `default`, which has no edges and no accept, so the lexer silently rejects
  valid input. It should return `Option DFA`/`Except`. The proof needs "the
  worklist emptied" as a hypothesis regardless.
- Decide the surrogate story. The atom partition covers `[0, maxCodePoint]`
  including `[0xD800, 0xDFFF]`, which contains no valid `Char`; `repOf` dodges the
  gap and `Char.ofNat` maps invalid values to U+FFFD. The theorem must quantify
  over valid scalar values only.

**Step 1 — the flat-table optimization (throughput; now implemented and sound).**
§9.6's `String.Pos` runtime still spent ~87% of lex-only time in the DFA walk
(`DState.stepChar`: `Array.findSome?` over the state's edges, each a `List`-range
`CharClass.mem`). A flat representation — a `classOf : Char → classId` map plus a
flat `state × classId → target` array — replaces that per-character search with two
array reads. The original plan was to do this *before* proving soundness, "in
refinement shape", with a `LexRefinement` tying the fast table to the
derivative-level DFA so the soundness theorem would be about the fast object. That
premise did not hold in the interim (soundness was proved directly against
`DFA.scan`, §9.8), so this became a pure throughput change carried across by an
a-posteriori validator — the parser's route, not a rewrite of the soundness proof.

Implemented in `Lexer/DFA.lean`, `Lexer/FlatScan.lean`, `Lexer/FlatValidator.lean`,
and `Lexer/FlatTokenize.lean`:

- `structure FlatDFA` holds `bounds` (sorted class boundaries, the raw endpoints of
  every edge class of every state), `nClasses`, `nStates`, a 128-entry `ascii`
  fast-path class table, a flat `trans : Array Nat` (`state*nClasses + classId ↦
  target+1`, 0 = dead), and `accept : Array Int` (rule, or −1). `classOf` is a
  binary search (`bsearch`) over `bounds` with the ASCII table for code points < 128.
  `DFA.flatOfDFA` builds it from the derivative-vector DFA (untrusted).
- `DFA.flatScanStr` walks a `String` by `String.Pos` with `FlatDFA.step`/`acceptOf`
  (the same shape as `scanStr`); `tokenizeFlatStr` (`Lexer/FlatTokenize.lean`) is the
  emitted `FooLexer.tokenize`, slicing lexemes with `String.extract`.
- Soundness is a-posteriori. `flatValidate f dfa : Bool` (`Lexer/FlatValidator.lean`)
  checks, per state and per flat class, that the flat step and accept agree with the
  DFA at the class representative, that `CharClass.mem` is constant on each flat class
  (`intervalConst`, no edge-class endpoint strictly inside the class — the interval
  form of the constancy `stepChar_congr` needs), that transition targets are in
  range, and the bounds/ascii shape. `flatScanArr_eq_scan_of_valid`/
  `flatScanStr_eq_scanStr` prove that when `flatValidate = true` the flat scanner
  equals `DFA.scan`/`scanStr`, and `tokenizeFlatStr_eq_tokenize` lifts that to the
  whole tokenizer for a single validated mode with stack-preserving actions. The key
  lemma is `bsearch_spec` (the binary search brackets each code point in its class
  interval). All carry only the `propext`/`Classical.choice`/`Quot.sound` budget; the
  per-lexer `flatValidate = … := by native_decide` adds one `native_decide` axiom, as
  the derivative-vector `validate` already does. So `DFA.scan`/`tokenizeAuxDFA` remain
  the specification, and the fast flat scanner is a verified-equal running object —
  exactly the `LexRefinement` role, discharged by a validator instead of a
  hand-proved constructor. Measured ~2.2x lex-only on Cedar (§9.6), tokens
  identical.

The related `List Char` removal (§9.1 cause 4) is also done: before the flat scanner,
the runtime already walked the `String` by `String.Pos` (`DFA.scanStr`/`tokenizeStr`,
`Lexer/StringScan.lean`), a sound ~1.3x; the flat scanner builds on that
`String.Pos` cursor.

**Step 2 — define the specification object.** The lexer has no analogue of
`ParseTree` yet, and every guarantee has to be stated against one. Because
tokenization is a linear scan with a mode stack, the derivation is a sequence, not
a tree: a `Tokenization` witness that a token list is a valid maximal-munch
tokenization of an input, each step recording the mode, the winning rule index, the
consumed length, and carrying
  * the rule's regex matches the consumed prefix (`matchesFull`),
  * no rule matches a longer prefix,
  * no earlier rule matches the same length (tie-break by rule order),
  * the length is non-zero,
  * the action's emit and mode-stack effect.
Its "size" is the input length, so unlike `ptSize` it needs no fuel bound. The
spec-level `bestMatch` over `longestMatch` belongs here too — it was removed from
`Engine.lean` as an execution path and should come back as a specification-only
definition.

**Step 3 — the validator conditions.** Emit, per mode and per state, the state's
derivative vector `vec : Array Regex`; the construction already computes it, so
this is an annotation, not new work. The conditions, all Boolean and all interval
arithmetic where the alphabet is involved:

| | Condition |
|---|---|
| `V0` | state 0's `vec` is the mode's rule regexes, in rule order |
| `V1` | each state's `accept` is `vec.findIdx? nullable` |
| `V2` | for each edge `(cls, tgt)` of state `s`: `states[tgt].vec = states[s].vec.map (deriv c)` for `c` a representative of `cls` |
| `V3` | for each edge class `cls` of state `s`, each component `r` of `states[s].vec`, and each `k ∈ classesOf r`: `cls ⊆ k` or `cls ∩ k = ∅` |
| `V4` | a state's edge classes are pairwise disjoint, and on the complement of their union every component's derivative is `never` (dead) |
| `V5` | the construction completed — no state left as the `default` placeholder |

`V3` is what replaces quantification over characters: it makes "every component
derives identically across `cls`" true, so checking one representative in `V2` is
sound. The supporting lemma is that if `c₁` and `c₂` agree on membership in every
class in `classesOf r`, then `deriv c₁ r = deriv c₂ r`, by induction on `Regex`.
`V4` is needed because `transitionsOf` drops dead successors, so "no edge" has to
mean "dead", not "unspecified".

**Step 4 — the generic theorem.** Prove once, for any tables satisfying `V0`–`V5`,
that `DFA.scan` returns the maximal-munch winner as defined in step 2, and then that
the tokenization loop returns a token list exactly when a `Tokenization` derivation
exists, with the same tokens. Uniqueness of the derivation follows from determinism
of maximal munch and gives unambiguity. This is the analogue of
`safe_of_safeValidator` composed with `parseCorrect`/`parseComplete`, and like them
it is proved in the library, not per lexer.

**Step 5 — validate the emitted tables, not a rebuild.** Run the validator on the
tables that actually run, discharged per lexer by `native_decide`, exactly as
`CalcVerified.lean` does for `safeValidator` (`safetyValidation`). This subsumes
the former `test/LexerEmitAgreementTest.lean`: once the emitted tables are validated directly,
comparing them against `Compiled.ofTokenizer` is redundant, and
`Compiled.ofTokenizer` becomes purely untrusted scaffolding for the emitter. The
`lexer` command then emits the tables, the certificate, the validation theorem, and
the corollaries, the way the parser backend emits `parser_sound` and friends.

**Out of scope, and stated as such.** The `lexre` → `Regex` frontend stays
unverified, the same boundary as `.lig` for the parser: the theorem is about the
emitted regexes, not the author's intent. Semantic actions are arbitrary Lean
functions and are not constrained. Step 1 moved the scan to a `String.Pos` cursor
over Unicode code points (not UTF-8 byte positions), and `classOf`'s correctness
against the code point is discharged by `flatValidate` (§9.8), so the indexing is
inside the verified boundary; the bytes-to-`Char` decode that produces those code
points remains unverified, as for the `String.Pos` runtime generally.

### 9.8 What is implemented

Steps 0 and 2–5 are done and build; step 1 (the flat-table throughput
optimization) is now also done and is the emitted runtime (see the Step 1 bullet
below). The verified tokenizer is
validated end-to-end for every generated lexer (test/README.md lists them; their
generated modules emit `validated⟨m⟩`/`scanSound⟨m⟩` and
`flatValidated⟨m⟩`, discharged by `native_decide`), with no `sorry` and the same
axiom budget as `parser_complete` (`propext`, `Classical.choice`, `Quot.sound`, and one
`native_decide` axiom per emitted Boolean). The scanner's maximal-munch soundness is stated against the
specification object `MatchStep` (`scan_matchStep` and its converse
`scan_of_matchStep`), and holds for `DFA.scan` — the scanner the emitted lexers
actually run — not only against the derivative-level `fusedScan`; see Step 4
below. The interval-refined `V2`/`V4` (§9.3) make Cedar's
Unicode-wide edge and leading classes tractable — 293 representatives, not 3.3M
code points — so no code-point budget gate is needed.

- **Step 0.** `CharClass` is now the ranges-only structure `⟨neg, rs⟩` with
  `DecidableEq` (`Lexer/Regex.lean`); the opaque predicate and `opaqueWindow` are
  gone, `Regex.asciiWhitespace` was added to replace `Char.isWhitespace` in the Cedar fixtures
  of that time; no current fixture uses it.
  `DFA.build?` returns `Option DFA`, `none` when the worklist did not empty
  (`Lexer/DFA.lean`). `DFA.repOf` documents that the theorem quantifies over valid
  scalar values, so the surrogate gap is never a match position.
- **Step 2.** `Lexer/Spec.lean` defines `bestMatch` (spec-only maximal munch over a
  rule array via `longestMatch`), the relational `MatchStep`, and the
  `Tokenization` sequence witness.
- **Step 3.** `Lexer/Validator.lean` defines the certificate `LexCert` (per-state
  derivative vectors, produced by `DFA.build?WithVecs`) and the Boolean `validate`.
  `V2` is **interval-refined** (§9.3): for each edge it tests one representative per
  *boundary cell* — a maximal sub-interval on which `deriv` is constant across the
  source vector, delimited by the raw endpoints of every class in every component
  (`cellReps`, `splitCells`, `vecEndpoints`), sound via `agreeOn_of_noEndpointBetween`
  + `deriv_congr` and covered by `splitCells_covers`. For Cedar this is 293
  representatives instead of 3.3M code points, so `native_decide` is tractable. `V4`
  (dead-complement coverage) is likewise interval-based and negation-aware
  (`coveredByEdges`/`coversInterval`, sound via `memRanges_of_coversInterval`),
  handling Cedar's `[^"\]`/`[^\n]` rules. Cell refinement replaced an earlier
  point-enumeration `V2` (exact but intractable for Unicode-wide edges) and the plan's
  `V3` edge-class-in-or-out condition (unsound because `transitionsOf` merges atoms
  across regex-class boundaries).
- **Step 4.** The generic theorem `scan_sound` proves that for validated tables
  `DFA.scan dfa cs = fusedScan rules cs 0 none` (the derivative-defined maximal
  munch), from the certificate step lemma `validate_step`; `scan_deterministic` is
  the unambiguity lemma and `tokenize_congr` (`Lexer/Tokenize.lean`) lifts it to the
  whole tokenizer. Soundness is stated against the specification object `MatchStep`
  (`Lexer/Spec.lean`), bridged from `fusedScan`'s derivative bookkeeping by the
  pure-regex fact `matchesFull r cs = nullable (derivs cs r)`: `scan_matchStep`
  (validated `DFA.scan … = some (rule, len)` with `0 < len` ⇒ `MatchStep`), its
  converse `scan_of_matchStep`, and `matchStep_unique` (the winner is unique). These
  lift to the tokenizer as `tokenizeAuxDFA_sound`/`tokenize_sound`: for a single-mode
  lexer whose start mode is validated and whose actions keep the mode stack put, a
  successful `tokenize` implies the input has a maximal-munch `Tokenization`
  derivation. All carry only the `propext`/`Classical.choice`/`Quot.sound` budget.
  Two items are deliberately deferred: the spec-only `bestMatch` is not proved equal
  to `fusedScan` (not needed — `MatchStep` is the spec object, and they differ only
  on the empty-match case, which is not a token), and the multi-mode lift (threading
  the mode stack through `Tokenization`) is the remaining generalization.
- **Step 5.** The CLI lexer backend (`Emit/CodegenLexer.lean`) emits, per mode,
  `⟨name⟩.rules⟨m⟩`, `⟨name⟩.dfa⟨m⟩`, `⟨name⟩.cert⟨m⟩` as data,
  `⟨name⟩.validated⟨m⟩ : Lexer.validate … = true := by native_decide`, and
  `⟨name⟩.scanSound⟨m⟩`. Because `V2`/`V4` are interval-based (§9.3), there is no
  code-point budget gate: every generated lexer (test/README.md lists them) emits
  and discharges the validation and soundness theorems, with the same axiom budget
  as `parser_complete` (`propext`, `Classical.choice`, `Quot.sound`, and one per-lexer
  `native_decide` axiom). This subsumes the intent of
  the former `test/LexerEmitAgreementTest.lean` for the lexers that validate directly.
- **Step 1** (flat-table optimization) is done and is the emitted runtime. The
  derivative-vector `DFA.scan`/`tokenizeAuxDFA` remain the specification; the fast
  `FlatDFA` scanner is a verified-equal running object. `Lexer/FlatValidator.lean`'s
  `flatValidate f dfa : Bool` (discharged per lexer by `native_decide` as
  `FooLexer.flatValidated⟨m⟩`) implies the flat tables step and accept identically to
  the DFA (`StepAgree`/`AcceptAgree`/`StatesInRange`); `flatScanStr_eq_scanStr`
  (`Lexer/FlatScan.lean`) and `tokenizeFlatStr_eq_tokenize` (`Lexer/FlatTokenize.lean`)
  prove the emitted `FooLexer.tokenize := Lexer.tokenizeFlatStr FooLexer.cflat` equals
  the spec `tokenize`, so `tokenize_sound` transfers unchanged. Axioms are the same
  budget (`propext`/`Classical.choice`/`Quot.sound` + one per-lexer `native_decide`
  axiom). Every generated lexer (test/README.md lists them) emits `cflat`,
  `flatValidated⟨m⟩`, and the flat `tokenize`, and compile. Measured ~2.2x lex-only on
  Cedar (145.7 → 66.8 us/policy), tokens identical (§9.6). The `List Char` removal (`Lexer/StringScan.lean`,
  `tokenizeStr_eq_tokenize`) is the `String.Pos` cursor the flat scanner builds on.

- **Byte scanner (§9.6.3).** A `UInt8`/`ByteArray` scanner (`Lexer/ByteScan.lean`,
  `Lexer/ByteTokenize.lean`) is emitted into every lexer as `FooLexer.tokenizeByte`.
  It is ~1.17x faster than the flat scanner on Cedar (tokens identical).
  `FooLexer.byteUnicodeValidated` (`byteValidAll`, every
  mode, `Lexer/ByteUnicode.lean`) checks every `Char`, and from it
  `posLexerAgrees_of_byteValidAll` (`Lexer/ByteAgree.lean`) proves that the positioned
  byte lexer `lexPos` returns what `tokenize` returns, spans included, or both fail
  (§13). `FooLexer.tokenizeByte_toOption` carries this to `tokenizeByte`. `tokenize`
  stays on the flat scanner.

- **Action table and pull step** (`Lexer/FastAct.lean`, `Lexer/BytePull.lean`,
  `Lexer/ByteTokenize.lean`).
  - `FastAct.toAct f s` is `{ emit := bif f.emit then some (f.tok s) else none, trans :=
    f.trans }`, and `FastActs.get fa m r` reads entry `r` of mode `m`, `FastAct.skip`
    (no token, `.stay`) out of range. `FastActs.Agrees fa acts` states that `toAct` of
    every entry equals the closure in `acts`, out-of-range indices included.
    `FastActs.agrees_of_rules` proves it from a `Lexer.Forall₂` over the literal rule
    lists (core Lean 4.36 has no `List.Forall₂`). Each lexer module emits
    `fastActs_agree : FastActs.Agrees fastActs cflat.base.acts` as an explicit
    `Forall₂.cons (fun _ => rfl) …` term, checked by unfolding with no tactic, and
    `fastActs_agree_byte` for `cbyte.flat.base.acts` (the parser module cannot unfold
    `cbyte`).
  - `tokenizeFlatStrPosF cf fa` is `tokenizeFlatStrPos` reading `fa.get mode rule`
    instead of calling the closure; the lexeme is sliced only for emitting rules.
    `tokenizeFlatStrPosF_eq (h : fa.Agrees cf.base.acts)` proves the two equal, and the
    emitted `tokenize := Lexer.tokenizeFlatStrPosF cflat fastActs` comes with
    `tokenize_eq_flat : tokenize input = Lexer.tokenizeFlatStrPos cflat input`.
    `tokenizeBare`, `tokenizeByte`, `cflat`, `cbyte`, `lexer` and `tokenizer` keep their
    definitions, so the roundtrip proofs, which unfold `tokenizeBare`, are unchanged.
  - `lexemeAt input i j` returns `input.extract` at the two byte offsets when both are
    valid positions (`String.Pos.Raw.isValid`, O(1)), with one copy and no UTF-8
    validation, and `String.fromUTF8! (input.toUTF8.extract i j)` otherwise.
    `lexemeAt_eq` proves it equal to the second form.
  - `lexPos cb input` (in `ByteTokenize.lean`) is the positioned reference byte lexer:
    `tokenizeByte` with each token carrying its byte span, the EOF token the zero-width
    span at `bytes.size`, and lex errors reporting a byte offset with `char := none`.
    `lexPosAux_acc` moves the accumulator out.
  - `pullAux cb bytes fuel i stack : Pull Tk` scans from byte `i` until the next emitted
    token and returns it with its byte range and the lexer state after it (`.tok`), the
    EOF token (`.eofTok`), the end of input without one (`.done`), or `.err`.
    `pullAux_spec` states what `lexPosAux` returns from the same state given the pull's
    result (for `.tok`, the token consed onto `lexPosAux` from the new state), and
    `pullAux_fuel_lt` that a `.tok` pull lowers the fuel. `pullAuxF cb fa input bytes` is
    the same step reading `fastActs`, slicing with `lexemeAt` only for emitting rules; `pullAuxF_eq (h : fa.Agrees cb.flat.base.acts)` gives
    `pullAuxF cb fa input input.toUTF8 = pullAux cb input.toUTF8`. `pullAuxF` scans with
    `DFA.byteScanP` (`Lexer/ByteScan.lean`), which runs the walk of `byteScanGoU` but returns
    the result packed into one `Nat` (`0` for no match, `2 + rule + 65536 * end` for a rule
    index below 65536, `1` otherwise), so a scan allocates neither the `some` nor the pair of
    `byteScan`; the value `1` falls back to `byteScan`. `byteScanP_eq` states
    `byteScanP bd bytes i = encodeScan (byteScan bd bytes i)`. The measurements are in
    §9.6.4, item 5.
  - `pullSource pull : Runtime.Exec.Source PullSt Tk` wraps a pull function as a source
    (§13), with state `PullSt` (EOF returned, fuel, position, mode stack) and lex errors
    rendered by `lexMsg` as `"lex error at byte N"`. For `pull := pullAux cb bytes`:
    `pullSource_denotes` (if `lexPosAux` returns `ts`, the source denotes `ts`),
    `lexPosAux_of_denotes` (the converse), and `pullSource_total` (every state denotes
    a list or delivers a prefix and fails, by strong induction on the fuel).
    `pullSource_fails_tokens` (`Lexer/LexerSound.lean`): every token delivered before a
    lex error was emitted by a rule.

- **Lexer soundness from `tokenize`** (`Lexer/LexerSound.lean`).
  `tokenizeFlatStrPos_sound` chains `tokenizeFlatStrPos_val`,
  `tokenizeFlatStr_eq_tokenize` and `tokenize_sound`: for a validated start mode whose
  rules all `stay`, a successful positioned flat tokenization is a maximal-munch
  `Tokenization`, and the spec `tokenize` returns the same token values. The per-rule
  premises are stated over `FastActs` and proved one rule at a time (`AllL`,
  `FastActs.get_of_allL`, `FastActs.textIndep_of_forall₂`). Each single-mode lexer whose
  rules all `stay` emits `FooLexer.stay0`, `FooLexer.textIndep0` and
  `FooLexer.tokenize_sound`; every lexer with a valueless `%eof` token emits
  `FooLexer.noEofEmit` (no rule emits it).
- **Completeness and uniqueness of tokenization** (`Lexer/Lexing.lean`). `Tokenization`
  is a `Prop` without data, so it has nothing to be unique about; `Lexing rules cs steps`
  is the same derivation with its steps `(rule, len)`, each consuming at most the
  remaining input. `Lexing.unique` (the steps are determined by `cs`, from
  `matchStep_unique`), `tokenize_complete` (a `Lexing` makes `tokenize` succeed with
  `lexingTokens`, the tokens the actions emit plus the end-of-input token; the fuel
  `length + 1` covers every step since each consumes at least one character),
  `tokenize_lexing` (the converse, with steps) and `tokenizeFlatStrPos_complete`.
  Over byte positions, `PosLexing rules act eof s p ts` is the positioned tokenization
  of `s` from `p`: a step from `p` to `q` is the maximal-munch winner on `charsFrom p`,
  `q` is `len` characters further, the lexeme is `s.extract p q`, and an emitted token
  has the span `⟨p.offset, q.offset⟩`; a skip step emits nothing, so the bytes between
  two tokens are consumed by skip steps; the end-of-input token has the empty span at
  the end. `tokenizeFlatStrPos_iff_posLexing` (and `…'` with fast actions):
  `tokenizeFlatStrPos cf s = .ok ts ↔ PosLexing … s s.startPos ts`, by one induction per
  direction over the loop, using the scan facts of `tokenizeStrAux_eq`
  (`scanStr_eq_scan_at`, `scanStrGo_pos`, `scanStrGo_pos_le`) and `charsFrom_inj` (two
  positions with the same remaining characters are equal). `PosLexing.unique` and
  `PosLexing.tokenLexeme` (each token's span is `[a, b)` for positions of `s`, and the
  action of a rule emits it from `s.extract a b`, or it is the end-of-input token),
  `PosLexing.eof_last` (the end-of-input token is last, and no action emits it, so no
  other token is it) and
  `PosLexing.spans_ordered` (spans lie in the input, are not reversed, and each ends at
  or before the next starts). `lexPos_ok_iff` carries the result to the byte lexer
  through `PosLexerAgrees`. Each single-mode `stay` lexer emits `FooLexer.tokenize_complete`,
  `FooLexer.Lexes`, `FooLexer.tokenize_iff_lexes`, `FooLexer.lexPos_iff_lexes` and
  `FooLexer.lexes_unique`, and, with a valueless `%eof` token that the `eof` rule emits, `FooLexer.lexes_eof_last`
  (from `PosLexing.eof_last`, `modeAct_emit_of_agrees` and `noEofEmit`).

## 10. Build and validation

```sh
lake build                 # library, CLI, verified smoke regressions (no heavy fixtures)
lake build parsers         # regenerate both backends for every non-heavy fixture
lake build heavyParsers    # regenerate the heavy fixtures (c99)
lake build Generated       # compile executable calc/IMP/Cedar/... modules
lake build VerifiedSmoke   # verified calc, asm and spanuse modules and calc agreement tests (default)
lake build VerifiedMid     # compile + cache the non-heavy *Verified proof modules
lake build VerifiedHeavy   # compile + cache the heavy *Verified module (c99)
lake build ParserTests     # calc/imp/cedar end-to-end, span, error-message, error-list and x_span tests
```

Lake 5.0.0 has no `-j` flag; bound build parallelism with the `LAKE_NUM_JOBS`
environment variable (e.g. `LAKE_NUM_JOBS=4 lake build VerifiedMid`). This matters
for the heavy fixtures: build `VerifiedHeavy` alone (see below).

The paired `*Verified` proof modules are split across two non-default
`lean_lib`s so plain `lake build` never pays their cost: `VerifiedMid` roots the
ones that fit comfortably in memory (calc, imp, cedar, cedarschema, cedarentities,
rustactions; asm and spanuse are in `VerifiedSmoke`),
and `VerifiedHeavy` roots the heavy one (c99), reached only through
the separate `heavyParsers` regeneration target. Building either caches each
module's `native_decide` certificates to `.olean`, so an unchanged rebuild is a
Lake trace no-op (~0.9 s for Cedar) instead of the full re-check that
`lake env lean test/<g>/<G>Verified.lean` pays every time (~20 s for Cedar).
Neither is a default target — plain `lake build` (whose only verified library is
`VerifiedSmoke`) must not pay the Cedar/c99 proof cost. Measured cold vs cached: Cedar
~20 s → 0.9 s.

`c99` was split out for memory, not just time. `c99.C99Verified` checks
cold in ~30 s on 32 cores (~18 min before the changes in the next subsection). Its peak
RSS is 1.8 GB with one Lake job (end of this section). Build the heavy fixture
one worker at a time on a host with enough RAM (or swap):
`LAKE_NUM_JOBS=1 lake build VerifiedHeavy`, or one module at a time.

The end-to-end functional tests are rooted in the `ParserTests` `lean_lib`
(`lake build ParserTests`): `calc`/`imp` acceptance, `test/cedar/ParserTestCedar.lean`
(Cedar lexer and parser), `test/calc/PositionTest.lean` (span folding),
`test/calc/ErrorMessageTest.lean` (diagnostics and `line:col`),
`test/calc/MessagesFileTest.lean` (messages files, `--list-errors` and `--update-errors`), and
`test/spanuse/` (an action reading `x_span`, and a sibling rule ignoring spans that
compiles without a linter warning).

Generated modules are committed for inspection. Lake targets regenerate them
when their `.lig` input or the generator executable is newer. See
[`test/README.md`](../test/README.md).

The default regression set exercises both validators, operational theorem
instantiation, Pager construction, generated parsing, calculator/IMP/Cedar
end-to-end behavior, rejection of a corrupted executable table, and expected
elaboration failure for a mismatched semantic dispatcher.

### Cold proof-compile cost

Caching (`VerifiedMid`/`VerifiedHeavy`, above) removes the repeat cost. The cold cost
of `CedarVerified` fell from 386 s wall (503 s CPU, measured with the profiler on, which
inflates it; the earlier figure was ~230 s) to about 18 s wall (38 s CPU) on a 32-core
machine. C99 fell from the earlier ~18 min figure (not re-measured) to about 32 s. The
costs below come from `lake lean <file> -- -Dtrace.profiler=true`, largest first:

1. `refinementSemanticAgrees` (285 s of 386 s). Each production's `rfl` reduces
   `refinementEncodeValue` at concrete symbols. That function was a `match` over all
   105 symbols whose arms mention `semT'`, itself a 105-arm `match`. Lean's `whnf` of a
   matcher is linear in its arms, and applying the matcher whnf'd `semT'` once per arm,
   so one reduction cost 0.3 s (quadratic in the number of symbols). Now `semT'` and the encoder are projections
   of one table `semTbl : List (Σ T : Type, T → VP)` indexed by `symIdx`, and
   `List.getD` at a literal index reduces in time linear in the index with a small
   constant (285 s → 11 s). The proof is also one theorem per production, so the
   per-production jobs run in parallel (11 s → under 1 s).
   When no executable module is paired, the encoder component is `fun _ => ()`.
2. `items'` (57 s elaboration). About 50k `⟨n, of_decide_eq_true rfl⟩` literals. Items
   are now one packed `Nat` literal per state (count, then `prod | dot | lookahead
   bitmask` fields) decoded once into `itemTable`.
3. `completeValidator` (17 s interpreted `native_decide` on Cedar, 82 s on C99).
   `nonTerminalClosedItemCheck` recomputed FIRST of the suffix and rescanned the
   target item list for every (item, lookahead, terminal). The checks in
   `Runtime/Validator/Complete.lean` are now per item: `futureLookaheads` gathers the
   lookaheads certified for a (state, production, suffix) once, and a lookahead set is
   tested against it with `lookaheadsSubset`. Items with no lookaheads still pass
   vacuously, as before. The linking theorems are re-proved.
4. `actionTable'` (9 s to compile) and `gotoTable'` plus the code arrays (9 s to
   elaborate). Rows are packed `Nat` literals with generic decoders (`packedField`,
   `decodeLA`), which also rebuild the `Shift`/goto equality proofs.

Emitting `Fin` bound proofs as `of_decide_eq_true rfl` instead of `by decide` is
kept. The executable parser modules are byte-identical after these changes; I did not
rerun the throughput benchmark.

The action table (§9.8) and `%option parseStr` (§13) did not change the cold check
time measurably. `time lake env lean <file>` wall time on a shared host, before → after:

| module | before | after |
|---|---|---|
| `CalcLexer` | 1.43 s | 1.41 s |
| `CedarLexer` | 2.31 s | 2.31 s |
| `AsmLexer` | 3.43 s | 3.49 s |
| `CalcParser` | 1.47 s | 1.49 s |
| `CalcVerified` | 2.00 s | 2.04 s |
| `CedarParser` | 13.66 s | 13.52 s |
| `CedarVerified` | 16.78 s | 16.66 s |
| `CedarEntitiesParser` | 3.77 s | 3.78 s |
| `CedarEntitiesVerified` | 4.17 s | 4.13 s |
| `AsmParser` | 6.76 s | 6.83 s |
| `AsmVerified` | 7.64 s | 7.63 s |

The lexer rows add `fastActs`, `fastActs_agree` and `tokenize_eq_flat`; the parser and
verified rows add the stream entry points and their theorems. The differences are within
the noise of the host.

Before #20, the `semS`/`semV` split of `sem` and the span-independence theorems added a
second match over the productions to each parser module (#20 removed both; the parser
modules now have one `semV` match). Same measurement at the time, after → with the
split: `CalcParser` 1.49 → 1.55 s, `CalcVerified` 2.04 → 2.04 s, `CedarParser` 13.52 →
14.4–14.7 s, `CedarVerified` 16.66 → 17.25 s, `CedarEntitiesParser` 3.78 → 4.01 s,
`CedarEntitiesVerified` 4.13 → 4.23 s, `AsmParser` 6.83 → 7.2–7.3 s, `AsmVerified`
7.63 → 7.95 s. The new library modules (`ExecStream`, `FastAct`, `BytePull`,
`StreamRun`, and `ByteTokenize` with `lexPos`) check in 1.5–1.6 s each.
The span-grammar change (§4.4) removed this split again: `sem` is
`Runtime.Exec.spanSem semV`.

Closing `PosLexerAgrees` and the lex-failure case (§13) adds `byteUnicodeValidated`,
`posLexerAgrees`, `noEofEmit` and `tokenize_sound` to each lexer module and the
end-to-end theorems to each verified module. Cold time as reported by Lake under
`taskset -c 0-7`, before → after: `CalcLexer` 0.66 → 0.72 s, `CedarLexer` 1.9 → 2.2 s,
`AsmLexer` 3.7 → 3.0 s, `CedarEntitiesLexer` 0.92 → 1.0 s, `CalcVerified` 1.5 → 1.5 s,
`CedarEntitiesVerified` 5.0 → 4.6 s, `AsmVerified` 8.3 → 8.4 s, `CedarVerified` 17 → 17 s.
The `native_decide` interpretation of `byteUnicodeValidated` is 143 ms for asm, 71 ms for
Cedar, 29 ms for CedarEntities and 8 ms for calc. The new library modules
`ByteUnicode`, `ByteAgree`, `LexerSound` and `ParseEnd` check in 1.5, 0.9, 0.6 and 0.7 s.

Spans in the specification (§4.4) and the string-level completeness and unambiguity
theorems (§6.1) change every verified module: a span grammar instance, actions over span
lists, the span refinement, and seven `parseStr_*` theorems. Cold time as reported by
Lake under `taskset -c 0-7`, before #20 → after: `CalcVerified` 1.3 → 1.4 s,
`AsmVerified` 8.1 → 7.8 s, `CedarVerified` 17 → 17 s, `CedarEntitiesVerified` 3.7 →
3.6 s; `SpanUseVerified` (did not compile before) 0.96 s; `C99Verified` 28 s, peak RSS
1.8 GB with one Lake job.

## 11. Parser refinement against the dependent specification

The dependent interpreter remains the specification; the parser engine is linked
to it rather than replacing its proofs.

`Runtime.Refinement.ExecRefinement` records each generated grammar's semantic encoding,
state/terminal/nonterminal/production numbering, decoder agreement, table
agreement, and semantic-action agreement. Structural obligations are finite
Boolean checks discharged with `native_decide`; semantic obligations are
per-production proofs that reduce by `rfl`.

The generic proof:

1. relates dependent heterogeneous values and stacks to executable `V` cells;
2. proves dependent `pop` agrees with executable `popN` and source-order action
   arguments;
3. simulates shifts, reductions, rejection, goto, and augmented-start acceptance;
4. lifts the simulation through the two structurally identical logarithmic-fuel
   `parseFix` functions;
5. relates complete `parse`/`run` results through `Runtime.Refinement.run_refines`.

Executable finite lists and dependent `NatStream`s both pad exhausted input with
the generated EOF token. Every paired specification module exports
`parserRunRefines` and `parse_eq_dependent`; every fixture's specification module
compiles these generated proofs. The existing `parseCorrect`,
`parseComplete`, `parse_err_free`, and `unambiguity` theorems remain unchanged and
transfer through this equality.

## 12. Inspectable verified grammar

The generated `semT'`, `prodContents'`, `tokenTerm'`, and `tokenSem'` definitions
are authoritative but their `Fin` matches are difficult to audit. Each dependent
specification module therefore also emits a readable `verifiedGrammarView` of
exactly the augmented grammar surrounding those definitions, rather than merely
pretty-printing the untrusted `.lig` parse.

`Runtime.VerifiedGrammarView` records:

- every terminal and nonterminal, including augmented `$` and `S'`, with indices
  and declared semantic type names;
- the augmented start nonterminal, original user start, and EOF token's mapping
  to `$`;
- every production in source order with a readable left-hand side and RHS,
  including the source binder attached to each symbol;
- the compact source action expression and stable `semanticActionN` declaration
  actually reused by `prodContents'`.

The generated `verifiedGrammarViewStructuralCheck` compares candidate metadata
with the emitted `GrammarSig`: terminal/nonterminal bounds, start symbol,
production indices/LHS/RHS, augmentation, EOF, and token-terminal bounds all
agree. `verifiedGrammarView_agrees` discharges that checker with `native_decide`,
checks that the view contains exactly the declared token-constructor names, and
proves by exhaustive token-constructor cases that every entry selected through
generated `tokenName'` agrees with `tokenTerm'`. A corrupted calculator view with
a missing production is a negative regression for the structural checker.

Users can inspect the value directly in generated source, call
`verifiedGrammarView.renderBNF` or `.renderMarkdown`, or render from the same
augmented generation data on demand. BNF keeps the source binders and action
expression compact while naming the generated Lean declaration as a comment:

```bnf
expr ::= e:expr PLUS t:term    { e + t }  -- semanticAction0
```

```sh
leanparsergenerator --print-grammar bnf grammar.lig
leanparsergenerator --print-grammar markdown grammar.lig
```

Normal generation does not print the view. Semantic type, binder, and source
action strings are presentation metadata because Lean cannot generally reflect a
`Type` or function back to trustworthy source text. The actual Lean definitions
remain authoritative: semantic actions have stable generated declarations, and
those declarations—not the strings—are what `prodContents'` uses.

Paired specification modules export direct `parser_sound`, `parser_err_free` /
`parser_ne_err`, `parser_complete`, and `parser_unambiguous` corollaries, so
callers do not assemble refinement or validator witnesses. Existing-repository
and automatic Lake generation workflows are documented in
[`INTEGRATION.md`](INTEGRATION.md). The verified lexer (§9.7–9.8, §13) and `.lig`
language-server diagnostics ([`LANGUAGE_SERVER.md`](LANGUAGE_SERVER.md)) were added later.

## 13. Executable parser throughput: the inline and fused-reduce engines

The generated `ExecTable V` (§6) already stores the action, goto, default-reduce,
`prodLhs`, `prodRhsLen`, and semantic tables as flat `Array` literals — the LR table
lookup is one array read. But the six `ExecTable` fields are `fun` closures over
those arrays (`action := fun st t => actionData.getD (st * numT + t) .error`, and so
on), so each `Exec.step` performs several *indirect closure calls*. I profiled the
parser hot path of a generated parser to find where the time goes:

| Component | share |
|---|---|
| `decode` (`toks.map decode`) | ~8% |
| LR engine (steps, table reads, `popN`, stack) | ~77% |
| semantic actions + `V` allocation (user code) | ~15% |

Two measured facts ruled out the obvious levers. Switching the LR stack and input
cursor from `List` to `Array` did **not** help (within noise of the `List` baseline): `List.getD 0`/`drop 1` are O(1) and the `Array` version pays for
`shrink` and bounds-checked indexing, so the lexer's `List Char` story has no parser
analogue. A flat `while`-loop engine with an explicit step counter — no `Sum`
allocation per step, no logarithmic-fuel double recursion — also measured the same as
the shipped `parseFix`, so the `Sum`/`parseFix` structure is not the
cost either. The one lever that moved the number was **removing the `ExecTable`
closure indirection**: reading the raw arrays inline dropped parse-only time by about 12%.

`Runtime/Exec.lean` therefore adds a closure-free engine and proves it equal to the
closure engine, exactly the lexer's a-posteriori pattern (§9.8 step 1) — the
`ExecTable` `Exec.run` stays the specification the refinement theorem is stated
against, and the inline engine is a verified-equal running object:

- `structure FlatTable V` holds the raw arrays plus the two row widths
  (`actWidth`/`gotoWidth`), no closures. `FlatTable.toExecTable` wraps it in exactly
  the `getD` closures the emitter used to write, so it is *definitionally* the old
  `table`.
- `reduceInline`/`stepInline`/`parseFixInline`/`runInline` read the arrays inline.
  `FlatTable.topState` reads `startState` directly; an earlier version routed through
  `topState f.toExecTable`, which reconstructs the six-closure record on every step
  and made `runInline` 2x *slower* — the fix is the reason to keep a separate
  `topState`.
- `runInline_eq_run : runInline f input n = run f.toExecTable input n` (via
  `stepInline_eq`, `reduceInline_eq`, `parseFixInline_eq`) carries only
  `propext`/`Quot.sound`, no `native_decide`.

The emitter (`Emit/Codegen.lean`) now emits `def flat : FlatTable V := {…arrays…}`,
`def table : ExecTable V := flat.toExecTable`, and `run := Exec.runInline flat …`.
Because `table` is definitionally the same closures as before, every generated
`native_decide` agreement check (`refinementLookaheadCheck_ok`, etc.) and the
`refinementSemanticAgrees` `rfl` proofs are unchanged. The verified emitter
(`Emit/CodegenVerified.lean`) bridges `parserRunRefines` with one line —
`simp only [run, table, runInline_eq_run]` rewrites the emitted `run` to
`Exec.run table` — so `parse_eq_dependent` and the `parser_sound`/`parser_complete`/
`parser_err_free`/`parser_unambiguous` corollaries transfer with the same axioms as
before (no new axioms, no `sorry`); [`GUARANTEES.md`](GUARANTEES.md) lists the axioms of
each theorem.

Measured on Cedar: a direct A/B on the same tables (`Exec.run
CedarParser.table` vs `Exec.runInline CedarParser.flat`, `cedar-spec/cedar-benchmarking/corpus`,
0 output mismatches): the `generated/` corpus (22 policies) 146.9 → 130.0 µs/policy
(~11.5%), the full 28-policy corpus 195.1 → 168.9 (~13.4%), the `oopsla` real-world
set 79.3 → 69.8 (~12%). So the gain is ~11–13% across the corpora.

The remaining ~62 µs engine time was `popN`'s per-reduce args-list allocation, the
`sem : List V → V` dispatch (which forces that list), and per-token `V` payload
construction — the last is user semantic-action code the generator cannot speed up,
the parser analogue of the lexer's irreducible per-token actions (§9.6). The
generated grammars (calc, c99, cedar, cedarschema, cedarentities, imp) emit `flat`.

Abandoned, for the stated reason:
- An `Array` LR stack and `Array` input cursor measured no faster than `List` (the
  `List Char` lexer lever does not transfer), so the stack and input stay `List`.
- Rewriting the grammars' right-recursive list rules to left recursion (the classic
  Bison advice) was measured and rejected at the time: it was ~3% *slower* on the corpus
  and only ~2% faster on a synthetic 2000-element list, with a `List` built in reverse
  and a reverse-once wrapper. The list macros have since become left-recursive with an
  `Array` accumulator and no wrapper (§8, "Parameterized-rule macros"), after the asm
  fixture showed that on long lists right recursion costs time as well as memory.

### The fused-reduce engine (`runFast`; implemented and sound)

The inline engine still allocated, per parser step, a `Result ⊕ (Stack × List)` and
the pair inside it, and per reduce a `popN` argument list (or, in the `redv` engine
that this replaced, an `Option` and a pair). Profiling Cedar parse-only with `perf`
put about half of the time in `lean_alloc_small_object_core`, `lean_dec_ref_cold`,
`mi_free` and `lean_free_object`, so this round counted allocations per step
instead of instructions. `Runtime/ExecFast.lean` holds the engine that generated
parsers now run. `Exec.run` (over `ExecTable`) remains the specification, and
`runFast_eq_run` proves the new engine equal to it.

What changed, each with the allocation it removes:

- **Stack of unboxed cells.** The specification stack is
  `List (Nat × (Span × V))`: a cons, two pairs, a `Span` and a `V` box per cell. The
  generated parser defines `Stk`, one cell constructor per semantic type
  (`cUnit` for `Unit`, `c<i>` for the type of `V.v<i>`), holding the state, the two
  span offsets, the unwrapped value and the tail. A cell is one object. A reduce no
  longer allocates the merged `Span`: the offsets are fields, and a `Span` is rebuilt
  only if the action mentions `x_span`.
- **Lazy decoding.** The old `run` was `runRedv flat (input.map decode)`, a second
  list as long as the input, and `step` re-decoded the lookahead on every step
  (`input.getD 0 eof` builds a pair). The engine reads the `List (Positioned Tok)`
  directly: `termOf : Tok → Nat` for the lookahead, and the `pushTok` operation to
  push a shifted token's cell. `decode` is kept as `decodeWith termOf valOf` for the
  refinement.
- **One tail-recursive loop on a `Nat` fuel.** `goFast fuel stk input` loops with
  `goto`, with no `Sum` or `Prod` per step. `parseFixInline_eq_iter` shows the
  logarithmic-fuel `parseFix n` equals `iterInline (2^n)`, `n` steps one at a time,
  so `runFast` starts with fuel `2^logNSteps` and the timeout semantics are the
  same.
- **Fused reduce.** `fuse<p> : Stk → Stk` matches the top cells of production `p`,
  binds the operands, builds the value, looks up the goto state and returns the new
  stack, in one call. It replaces `redv` (an `Option`, a pair) plus the `Sum`
  around the goto. `fuse` dispatches on `p` through a balanced tree of
  `Runtime.Exec.fuseIf` (about eight comparisons for Cedar's 144 productions, direct
  calls). A `Nat` literal `match` compiles to a chain of comparisons, and an array of
  closures costs `lean_apply_1` plus a bounds check; the tree measured 7 µs/policy
  faster than the array on Cedar parse-only (55 → 48).
- **Decline marker.** A fused reduce declines (shape mismatch, no goto entry, the
  augmented production) by returning `Stk.fail stk` with the original stack inside.
  The engine then reduces through the specification's `reduceInline` on
  `unfail`. Returning `nil` and keeping a second reference to `stk` for the fallback
  made the stack shared at the call, so the matched cells could not be freed or
  reused in place; the marker costs an allocation only on the path that is taken
  once per parse (the augmented production). The failure value is passed to
  `pushGotoWith` as `fun _ => .fail stk`; passing it by value built the marker on
  every reduce and made parse-only 40% slower.
- **Specialization.** `StackOps W T S` is a type class and `goFast` is
  `@[specialize]`, so the generated `run` gets a copy of the loop with direct calls
  to `fuse`, `Stk.top` and `Stk.pushTok`. With `StackOps` as an explicit structure
  argument the same loop went through `lean_apply_1`/`lean_apply_2` closures on
  every step and was 14% slower.

Proof structure. The generator emits, per grammar, `Stk`, `instance stackOps`,
`stackLawful : stackOps.Lawful valOf flat.eof.2` (the cell constructors agree with
`Stk.toList`; all `rfl` or `cases` plus `rfl`), the `fuse<p>`, and one theorem
`fuseOK<p> : FuseOKAt stackOps flat p fuse<p>` per production. `fuse<p>` matches the
cells with nested one-constructor `match`es, so productions share the matcher (and its
splitter) of each `Stk` constructor; one deep pattern per production gave each
production its own splitter, whose cost grows with the number of `Stk` constructors.
`fuseOK<p>` is `unfold`, one `split` per matched cell, `apply fuseOKAt_of_pop`, `rfl`:
the library lemma `fuseOKAt_of_pop` turns "`popN`+`sem` gives this cell over this
tail, and the goto cell is built from it" into the two-part statement (a declined
result carries the original stack; a returned stack is `reduceInline`'s). `fuseOK` is assembled from the `fuseOK<p>` by
`fuseOK_leaf` and `fuseOK_if` along the same tree as `fuse`. The per-production
theorems are independent, so Lean can check them in parallel. `CodegenVerified`
bridges `parserRunRefines` with `runFast_eq_run`, so `parse_eq_dependent` and
the `parser_*` corollaries keep their statements. `#print axioms` for `parser_sound`,
`parser_complete`, `parser_unambiguous`, `parser_err_free` and `parse_eq_dependent` on
Cedar is identical before and after, and so are the `#check` types.

Measured (same machine, `perf`-guided, native release, 2000 iterations, per policy or
kernel; the Cedar corpus is `cedar-spec/cedar-benchmarking/corpus`, 28 files):

| Corpus | phase | before | after |
|---|---|---|---|
| Cedar (28) | parse only | 153 µs | 43 µs |
| Cedar (28) | lex only | 73 µs | 44 µs |
| Cedar (28) | lex+parse | 223 µs | 88 µs |

Cedar parse-only, in the order the changes were made: unboxed stack, lazy decode, the
fuel loop and the fused reduce, with `StackOps` still a structure argument, 153 →
73 µs (then 68 with the `Span` offsets as cell fields); `StackOps` as a type class
with specialization, 54; balanced dispatch tree, 48.5; decline marker, 45; inlining
`termOf` and `pushTok`, 43. The AST construction in the semantic actions remains, and
is user code.

Lexer-side changes made in the same round (§9.6.4 item 3) took Cedar lex-only from 73
to 44 µs.

Proof-check and compile times did not move. `lake env lean` wall time on the
verified modules, before → after: Calc 2.1 → 2.1 s, Imp 3.6 → 3.6 s, Cedar 17.8 →
18.0 s, CedarSchema 10.1 → 10.1 s, CedarEntities 4.4 → 4.4 s, C99 30.2 → 30.4 s. The
executable parser modules compile faster, because the `redv` match over nested stack
shapes and its `fun_cases` proof are gone: `CedarSchemaParser` 17 → 10 s, C99
parser 57 → 25 s (lake job times, 32 cores).

Removed: the `redv` field of `FlatTable`, `reduceRedv`/`stepRedv`/`parseFixRedv`/
`runRedv`, the `redvMatches` obligation, and `emitRedv`. `popNsem` stays, since the
fused-reduce lemma is stated with it.

Abandoned in this round:
- The `Array` stack of §9.6.2 was not retried. A unique in-place array needs the
  linearity argument that §9.6.2 recorded as out of reach, and the cons-cell stack
  with inline fields already allocates one object per cell.
- A `fuse` stored as an array of closures (`fuseArr.getD p`) and dispatched through
  `lean_apply_1`: slower than the tree, see above.

Abandoned in a later round:
- One packed `Array Nat` per grammar for each step, with the default reduction folded
  into the action entry (`error` 0, `shift s` 4s+1, `reduce p` 4p+2, `accept` 3), read
  once per step instead of `defRedData` and then `actionData`. It was implemented with
  an equality lemma to `goFast` and to `goStream`, and it was slower: asm
  `BENCH_PARSE_ONLY` at 10 MB 93.8 → 104.5 ns/token (+11%), Cedar parse-only 156.8 →
  168.1 ns/token (+7%), 5 interleaved rounds, ranges disjoint. `goFast` reads
  `defRedData` first and does not compute the terminal of the lookahead on a
  default-reduction step; the packed loop computes the terminal on every step and then
  decodes the entry, and the two reads it removes are of small arrays that stay in the
  cache. Building the packed table with `Array.ofFn` also added `Classical.choice` to the
  axioms of `parser_sound` and the other parser theorems (through `Array.getElem_ofFn`);
  a `List.range`-based construction does not.
- Building the decline marker of `fuse<p>` (the `.fail` returned when the goto entry is
  missing) from the fields of the matched cells, so that `__stk` is dead in that branch
  and a matched cell can be reused for the goto cell. The generated C is identical to
  before: Lean's code generator replaces a constructor applied to the fields of the
  matched value by that value. The reuse already happens where the layouts agree: 68 of
  the 104 `fuse<p>` of asm and 76 of the 143 of Cedar contain `lean_is_exclusive`, since
  the reset/reuse pass treats the branch where the goto entry exists separately.

Candidates not tried:
- A parser that pulls tokens from the lexer instead of reading a list. It removes the
  `Positioned`, `Span` and cons cell per token (three allocations plus the reverse of
  the accumulator). This is now implemented behind `%option parseStr`; see the next
  subsection.

### The stream engines (`%option parseStr`)

With `%option parseStr`, the parser module of a grammar with a `%lexer` block also
emits `runStream`/`parseStr : String → …` (§6.2), which pull each token from the
byte lexer when the parser needs it, so no token list is built. The list-based `run`,
`parse` and `tokenize` stay as they are. There are two engines, an abstract one that
carries the proofs and a specialized one that runs.

**`goSrc` over an abstract source** (`Runtime/ExecStream.lean`). A
`Source σ T` is a function `next : σ → Step σ T`, where a `Step` is `.tok t sp s'`,
`.done` or `.err e`. `Denotes src s ts` holds when pulling from `s` until `.done` yields
`ts`; `Fails src s ts e` when it yields `ts` and then `.err e`. `goSrc` is `goFast`
(above) with the input list replaced by a lookahead `Option (T × Span)` and a source
state: on a shift it pulls the next token, and `.err e` from the source ends the parse
with `.err e`. `runSrc` pulls the first token and starts `goSrc`. The lemmas:

- `goSrc_eq`: if the lookahead and the source state together denote the list `rest`,
  `goSrc … fuel stk la st = goFast … fuel stk rest`; induction on the fuel.
- `runSrc_eq`: `Denotes src init ts → runSrc … init fuel = goFast … fuel ops.nil ts`.
- `runSrc_eq_run`: with `Lawful` and `FuseOK`, `runSrc … (2 ^ logN)` equals
  `Exec.run f.toExecTable (ts.map (decodeWith term val)) logN`, through
  `runFast_eq_run`.
- `goSrc_err_or_eq`, `runSrc_err_or_eq`: if the source delivers `ts` and then fails with
  `e`, the result is `.err e` or, for every continuation `tail`, `goFast`'s verdict on
  `ts ++ tail`. The second case is a verdict reached before the failing pull.

`indexSource` (a source over `Nat` indices) and `indexSource_denotes` show that a
source can denote any finite list.

**`goStream`, the specialized loop** (`Lexer/StreamRun.lean`). `goStream` is
`@[specialize]`, like `goFast`, and takes the pull function
`pull : Nat → Nat → List Nat → Pull T` as an argument. It keeps the lookahead as loose
arguments `(isEnd, t, a, b)` (end of stream, or token `t` over bytes `[a, b)`) and the
lexer state as `(lf, li, ls, lfin)` (fuel, byte position, mode stack, EOF token
returned), so a pull allocates no `Step`, no `PullSt` and no lookahead pair. The
refinement lemma `goStream_eq_goSrc` states that `goStream` equals `goSrc` over
`pullSource pull` (§9.8) when the loose arguments match the source state, and is
proved once, by induction on the fuel. `runStream f fuse term pull lf0 start fuel`
fetches the first token with `pull lf0 0 [start]`, and `runStream_eq_runSrc` lifts the
lemma to it. `runStreamFast f fuse term cb fa input fuel` instantiates `pull` with
`pullAuxF cb fa input input.toUTF8`. Taking `h : fa.Agrees cb.flat.base.acts`, the
library proves `runStreamFast_eq_runSrc` (to `runSrc` over
`pullSource (pullAux cb input.toUTF8)`), `runStreamFast_eq` and `runStreamFast_eq_run`
(if `lexPos cb input = .ok ts`, the result is `goFast`'s and `Exec.run`'s on `ts`), and
`runStreamFast_total` (the `Denotes`/`Fails` disjunction above). The generated
`runStream` is `Lexer.runStreamFast (ops := stackOps) flat fuse termOf L.cbyte
L.fastActs input (2 ^ logNSteps)`, so the specializer compiles one copy of the loop per
grammar, and each emitted theorem is one application of a library lemma.

The generated parser runs `goStream`, not `goSrc` over `pullSource`, because the
generic version was slower when we measured both; the cause was not established.
`goStream` avoids the per-token `Step`, `PullSt` and lookahead pair by construction.
The two are proved equal, so the choice does not affect the theorems.

**Error order.** `runStream` stops at the first error in input order, which is the
order `goSrc_err_or_eq` describes, and lexes nothing past it. The parser looks one token
ahead, so a lex error in the token after `t` is reported when `t` is shifted. This
differs from `tokenize` followed by `parse` in three ways:

- a syntax error before the first lex error is `.reject` (the list pipeline reports the
  lex error, since `tokenize` runs first);
- a lex error is `.err "lex error at byte N"` (`lexMsg`) with `N` a byte offset, which is
  also what `tokenize`'s `LexError.pos` reports;
- the parser never returns `.err` itself (`parser_ne_err`), so `.err` from `runStream`
  is always a lex error.

It also differs from the Rust `parse_str`, which lexes the rest of the input after a
parse error.

**No hypotheses.** The `*Verified` theorems that relate `parseStr` to `tokenize` and the
dependent parser (§6.1) used to take `PosLexerAgrees` and `SpanIndependent` as arguments.
`PosLexerAgrees` is now a theorem for every generated lexer, multi-mode ones included.
`SpanIndependent` is gone: the dependent specification has spans (§4.4), so the
refinement holds on the real positioned tokens and no theorem compares a run with real
spans to a run with dummy spans.

- `PosLexerAgrees` is `Lexer.PosLexerAgrees L.cbyte L.tokenize`:
  `∀ s, (lexPos L.cbyte s).toOption = (L.tokenize s).toOption`. It relates the byte
  scanner to the flat `String.Pos` scanner `tokenize` runs. It compares `toOption`
  because the error payloads differ (`lexPos` reports `char := none`, `tokenize`
  `char := some c`; the offsets are both byte offsets), so equality of
  the `Except` values would be false on inputs that fail to lex. The lexer module proves
  it as `L.posLexerAgrees`, one application of `Lexer.posLexerAgrees_of_byteValidAll`
  (`Lexer/ByteAgree.lean`) to the Boolean check `L.byteUnicodeValidated :
  Lexer.byteValidAll L.cbyte = true` (`native_decide`). The proof has three layers:
  1. *Byte agreements for every `Char`* (`Lexer/ByteUnicode.lean`,
     `agreements_of_byteUnicodeValid`): `ByteStepAgree`, `ByteNoMidAccept`,
     `ByteAcceptAgree`, `ByteStatesInRange`. `byteValidate` (§9.6.3) checks one character
     per flat class, which does not cover a class, because characters of one class have
     different bytes. `byteUnicodeValid` walks the UTF-8 prefix tree from every flat
     state instead: the 128 one-byte characters, then for each 2-, 3- and 4-byte lead
     byte the continuation bytes, where a node at depth `r` stands for a block of `64^r`
     code points. A node is accepted without descending when none of its code points is
     a scalar value of that length, or when all of them lie in one flat class
     (`FlatDFA.clsOfRange`, sound for sorted boundaries through a `bsearch` lemma) and
     every `r`-byte continuation from the node's byte state ends at that class's target
     through non-accepting states (per-state tables `uniTable` for `r = 1, 2, 3`,
     computed once per byte table). The byte values come from core's
     `String.utf8EncodeChar_eq_cons_cons` and siblings, restated as `Nat` arithmetic
     (`Utf8.enc2`–`enc4`). The construction `byteOfFlat` and `Utf8Ranges.compile` stay
     untrusted.
  2. *One scan from any position* (`byteScan_eq_flatScanStr`): the byte scan from byte
     `p.offset.byteIdx` returns the flat scan from `p`, with the end position as a byte
     offset. The induction consumes one character per flat step
     (`byteScanListGo_consume`); `encodeChars_drop_offset` identifies the bytes from `p`
     with the encoding of `charsFrom p`.
  3. *The loop* (`lexPosAux_toOption_eq`): `lexPosAux` from `p.offset.byteIdx` and
     `tokenizeFlatStrPosAux` from `p` take the same branch at every step, for any mode
     stack, since every mode's byte table is checked against that mode's flat table. The
     scans match, `len = 0` exactly when the byte end does not pass the start
     (`flatScanStr_len_zero_iff`), the lexemes are equal (`fromUTF8_extract_eq`:
     `String.fromUTF8!` of the byte slice `[p, q)` is `String.extract p q`), the spans are
     equal, and so is the EOF token's span. Both loops spend one fuel per token from the
     same starting fuel (`utf8ByteSize + 1`).

  `byteUnicodeValidated` takes 70 ms of `native_decide` interpretation for Cedar (57 flat
  states, 59 classes, 71 byte states).
- Spans. The dependent specification is a span grammar (§4.4); `parse_eq_dependent` holds
  on every positioned token list, and the executable parser computes node spans with
  `Runtime.Exec.spanSem`, the same fold as `SpanGrammar.ptSpan` (both over node spans
  that carry an emptiness flag). The previous design kept
  the dependent side span-free and transferred results to real spans through
  `SpanIndependent`, which was proved only for grammars whose actions read no span; it
  was false for `test/spanuse`, whose theorems took it as the hypothesis `hspan` and
  were vacuous. `SpanIndependent`, `SemSpanFree`, `run_erase`, `runFast_ok_dummy`,
  `parse_eq_dependent_spans` and the `semS`/`semV` split were removed.

**Lex failure.** If the lexer fails and the `%eof` token carries no value, `parseStr` is
`none` (`parseStr_eq_none_of_tokenize_error`). `parseStr_total` gives, in that case, a prefix `ts`
that the pull lexer delivered before the error and, for every continuation `tail`,
`parseStr = none` or `parseStr = E.parse (ts ++ tail) k`. Take `tail` to be `2^k + 1`
copies of the first token. No token of `ts` is the `%eof` token
(`Lexer.pullSource_fails_tokens` with `L.noEofEmit`, one proof per rule; for a rule that
calls a helper, see `docs/LEXER.md`), so the padded
list has no `$` token and more than `2^k` tokens. `Runtime.parse_ne_parsed_of_no_end`
(`Runtime/ParseEnd.lean`) shows that `parse` does not accept it: `parse` reads at most one
token per step (`parseFix_consumed`), and every word a start tree yields contains a `$`
token, because `S' → S $` is the only production of `S'` (`parseTree_has_end`), so by
`parseCorrect` an accepted run would have read past the list. For `runStream` the same
argument gives `runStream_ne_ok_of_tokenize_error`, through the refinement on the padded
positioned list. The result is not always `.err`: a syntax error before the lex error is
`.reject`.

If a rule emits the `%eof` token, the lex-failure theorems are false (the parser can
accept on that token before the lexer reaches the error), and `L.noEofEmit` does not
compile.

`runStream_eq_lexPos`, `runStream_eq_run` and `parseStr_total` in the parser module are
stated over `lexPos` directly.

### `%option compress_tables`: compressed table literals for the executable parser

The generated *executable* parser (`FooParser.lean`) is itself expensive to compile
for large grammars, independent of the proofs. A parser file can be a few
thousand lines yet take many minutes and produce a large `.olean`. The cause is
`actionData`: a single flat `Array Runtime.Exec.Act` literal of `numStates ×
numTerminals` entries. Lean's compiler scales poorly generating C/IR for an array
literal that large; `gotoData` has the same problem.

Most of that literal is repetition: the large majority of action cells are `.error`
and of goto cells are `none`. The `%option compress_tables` directive (set in the `.lig`
before `%%`) exploits this. It does *not* change the tables — `actionData`/`gotoData` are
the same dense arrays with the same values either way. It changes only how they are
*written in source*: instead of one full literal with a cell per entry, it writes just
the non-default cells as `(index, value)` pairs and reconstructs the full array with
`buildDense`:

```lean
def buildDense {α} (n : Nat) (dflt : α) (cells : Array (Nat × α)) : Array α := Id.run do
  let mut a := Array.replicate n dflt
  for (i, v) in cells do a := a.set! i v
  return a
def actionCells : Array (Nat × Runtime.Exec.Act) := #[(2, .shift 4), (5, .shift 5), …]
def actionData : Array Runtime.Exec.Act := buildDense (numStates * numTerminals) .error actionCells
```

`gotoData` is written the same way over the `none` default. Only the ~10 % (action) /
~1 % (goto) non-default cells appear in the literal, so the literal the compiler must
process shrinks ~10–100x. The full array is rebuilt once at module load (`buildDense`),
so `actionData`/`gotoData` still have the *same value* and per-parse reads are still O(1)
`getD` array indexing — there is no runtime penalty.

**The proofs are unchanged, with no added `native_decide` cost.** This is the point of
compressing the *literal* rather than storing a sparse table: `actionData` is still a
dense `Array Act` value — `buildDense (numStates * numTerminals) .error actionCells` evaluates (by the native
compiler, which is what `native_decide` uses) to exactly the array the full literal would
have written. The refinement connects to the executable table only through
`table.action s t = f.actionData.getD (st*w+t) .error`; since `actionData` has the
identical value, `refinementLookaheadCheck` and the other `native_decide` agreement checks
see identical values and stay true, and the runtime `Runtime/Exec.lean` `FlatTable` is
untouched. A sparse *table* — a lookup with an `.error` default evaluated per
`native_decide` entry — would instead trade the executable-side win for a verified-side
cost (a binary search run ~57 000 times inside `native_decide`); compressing only the
source literal avoids that tension.

One interaction to know: `buildDense` is a normal recursive `def`, so code that forces
the *elaborator/kernel* to reduce the array (rather than the native compiler) can hit
`maximum recursion depth`. The generated specification modules do not — their checks are
`native_decide`, which uses compiled evaluation — but a hand-written test that elaborates
the table's type can (the calc `RefinementTest` negative test does, which is why calc, a
tiny grammar with no literal-size problem, is left uncompressed). A grammar that opts in
and has such a test should raise `set_option maxRecDepth` in that test. The option is
meant for large grammars whose table literal is the compile bottleneck; small grammars
gain nothing from it.

Measured (v4.34.0, this machine), full literal vs `%option compress_tables`, executable
backend:

| grammar | full compile | compressed compile | full `.olean` | compressed `.olean` |
|---|---|---|---|---|
| Cedar    | 67 s   | 39 s  | 54.1 MB  | 49.7 MB  |

Cedar's `.olean` shrinks modestly because it is dominated by the `V` sum type and
`sem` dispatch, not the tables; the compile-time win (≈1.7x) comes from the smaller
table literal. Grammars whose `.olean` is dominated by the tables benefit more. Runtime parse throughput is unchanged (Cedar parse-only 23.5 µs
full vs 22.8 µs compressed over the same corpus, within noise). The option is off by
default so existing grammars are byte-for-byte unaffected until they opt in.

Soundness was checked after enabling the option: `CalcVerified` and `CedarVerified`
both compile, and `#print axioms *.parser_sound` reports the unchanged set
(`propext`, `Quot.sound`, and the five safety/refinement `native_decide` certs; no new
axioms, no `Classical.choice`). `CedarVerified` took 147 s with `compress_tables` versus
~147–149 s without — no verified-side regression, because `actionData`/`gotoData` keep the
identical value and the compressed form exists only in the emitted source literal, not in
what `native_decide` evaluates. Note this does not
change the `*Verified` compile cost: that is the per-entry `native_decide` over
the dependent `actionTable'`, which is independent of how the *executable* `actionData`
literal is written.


## 14. Integration

We will need a good user experience for the tool. The `test/` folder shows how it
works today, but that only works because the library is local. A published version
of LPG (LeanParserGenerator) has to provide, for a downstream Lake package:

- a **generator tool** that emits the parser and lexer implementations from a `.lig`
  file, fetched as a build-time executable dependency, and
- a **runtime library** the generated parser and lexer link against directly.

The design must support automatic regeneration and build. Two mechanisms already in
this repository are the template for it:

- **Regenerate-on-stale.** The `parsers` Lake target (see the lakefile) fetches the
  generator executable, compares mtimes of each `.lig`, the generator, and the
  committed outputs, and regenerates only stale fixtures before the library compiles.
  A downstream package copies this target, pointing it at its own grammars. Committing
  the generated modules keeps them reviewable and makes a plain `lake build` enough on
  a clean checkout; a from-scratch checkout regenerates once before the first build.

- **Cache the proofs; do not re-check them.** The dependent-specification modules
  (`*Verified`) carry the expensive `native_decide` certificates — ~20 s for Cedar,
  ~30 s and 1.8 GB for C99 (§10). Re-running `lake env lean` on them every time is the
  wrong workflow. Instead they are rooted in a non-default `lean_lib`
  (`VerifiedMid`/`VerifiedHeavy` here) so Lake caches each certificate to `.olean`
  and an unchanged rebuild is a
  trace no-op (Cedar ~20 s → 0.9 s; §10). A downstream package should
  likewise put its generated `*Verified` modules in a dedicated library so CI checks
  the proofs once per change, not once per invocation, and so the heavy grammars
  (Cedar/C99-scale) stay off the default build path while remaining one
  `lake build` away. This split — executable parser on the default path, proof modules
  in an opt-in cached library — is the intended integration shape.

A published version therefore consists of (a) the generator as a Lake exe dependency,
(b) the runtime as a Lake lib dependency, and (c) a documented pair of Lake targets
(regenerate-on-stale + a cached verified library) that a consumer instantiates for its
own grammars. [`docs/INTEGRATION.md`](./INTEGRATION.md) carries the concrete setup.


## 15. The bootstrapped `.lig` frontend

The generator and the LSP parse `.lig` files with the hand-written `parseLig`. A second
frontend, `parseLigGen`, is split in two. The structure of a `.lig` file — the sequence of
`%`-directives, the rules, and the alternative/element shape of each rule — is parsed by
a parser LPG generates from a `.lig` grammar of its own, `lig.lig`. The embedded-Lean leaves —
`%header`, `%lexerheader`, `%lexer`, the `{ … }` action bodies, the rest-of-line
`:: Type`, and the optional `!!rust{ … }` Rust counterparts of an action or a type — are
read by a hand-written lexer. The leaves are brace-balanced Lean, not a
regular language, so a DFA cannot tokenize them; everything else is context-free and
LR(1), so it does not need to be hand-written. `lig-bootstrap-test` checks that
`parseLig` and `parseLigGen` agree on the repository's `.lig` files (see below).

The pieces:

- `LeanParserGenerator/Frontend/lig.lig` is the grammar for the `.lig` structure, 59
  lines. It uses the hand-written-lexer regime (no `%lexer`): its
  `%header` imports the token type and the `Surface` constructors, and its actions build
  `Frontend.Directive`s and `Frontend.Rule`s.
- `LeanParserGenerator/Frontend/LigLexer.lean` is the hand-written lexer. It turns
  `.lig` text into a `List LigTok`, capturing each embedded-Lean leaf verbatim into one
  string-carrying token with the same balanced-brace and rest-of-line code the old
  scanner used. A `!!rust{ … }` after an action is kept in the same `ACTION` token, and
  one after a rule's type in its `TYPELINE` token, so `lig.lig` and the generated parser
  do not change: the structure of a rule is the same with or without Rust text. It also
  holds `assembleSurface`, which splits the Rust text off those tokens (`splitRust`) and
  folds the parsed directives and rules into a `Surface`, applying the same defaults and
  validation as `parseLig`.
- `LeanParserGenerator/Frontend/Generated/{LigParser,LigVerified}.lean` are generated by
  LPG from `lig.lig` and committed.
- `LeanParserGenerator/Frontend/LigParse.lean` exposes `parseLigGen`: tokenize with
  `LigLexer`, parse with the generated `LigParser`.

I did this for two reasons, in this order. The first is that the hand-written scanner
(`Frontend/File.lean`, ~950 lines of `Cursor` code) is hard to maintain and is where
misparse bugs hide: directive ordering, the rule/alternative/element structure, and
symbol-sequence parsing are all encoded in control flow rather than in a grammar. A
misparse there does not crash — it produces a `Surface` that is not what the file says,
LPG generates a parser for a different grammar than the author meant, and the only place
that shows up is `verifiedGrammarView` (§12), which the author has to read. A declared
grammar plus a focused lexer moves that structure out of control flow and into 59 lines
that state it directly. The second reason is that a generated parser comes with the same
proofs every generated parser gets — `LigVerified` proves `parser_sound`,
`parser_complete`, and `parser_unambiguous` for the `.lig` grammar, with the axioms
[`GUARANTEES.md`](GUARANTEES.md) lists for each theorem (no new axioms, no `sorry`).

That proof is a bonus, not the reason, and I want to be exact about what it does and does
not say. It is not a soundness claim about LPG. We do not make one, and the a-posteriori
architecture already makes a frontend bug unable to produce an unsound *user* parser — a
frontend bug can only produce a parser for a different grammar than intended, never one
that disagrees with its own emitted grammar. What the proof buys is an internal
consistency check: `LigParser` matches the `.lig` grammar written in `lig.lig`, and
`parser_unambiguous` shows that two parse trees of one `.lig` token word have the same
value.

The scope is the structure only. `%header`, `%lexerheader`, `%lexer`, and the `{ … }`
action bodies stay behind the `LigLexer` balanced-brace escape hatch, outside the
generated parser and its proof. So the part of `.lig` most prone to subtle bugs is now a
generated, declared-grammar parser, and the embedded free-text leaves are still
hand-written. This is not "the frontend is verified"; it is "the structural parser is
generated and the leaves are not."

`parseLig`, the hand-written frontend, is retained, and it is still what the generator
and the LSP call. Two reasons. The LSP diagnostics engine (`Frontend/Diagnostics.lean`)
reads `Surface` spans to place error markers, and the generated parser produces
`Span.dummy` because the `LigTok` stream carries no source positions. And a hand-written
frontend that does not depend on the generated `LigParser` avoids a build cycle and is
the known-good fallback for the bootstrap. `parseLigGen` is checked to agree with
`parseLig` up to spans on every `.lig` file in the repository — the fixtures,
and `lig.lig` itself — and on a few inline grammars for the shapes of `!!rust{ … }` the
fixtures do not have (comments and newlines before it, nested braces, empty alternatives),
by `test/lig/BootstrapAgreementTest.lean` (`lake exe
lig-bootstrap-test`). Agreement up to spans is what code generation needs, because
codegen never reads spans: regenerating all the fixture grammars through `parseLigGen`
produces byte-identical output to the committed generated files.

### 15.1 Updating `lig.lig`

Once generated, `LigParser` and `LigVerified` are ordinary Lean modules over the LPG
runtime, so updating the `.lig` grammar is the same self-hosting loop LPG already runs
for the fixtures:

1. Edit `LeanParserGenerator/Frontend/lig.lig`. If the change adds a new token or a new
   leaf shape, also edit `Frontend/LigLexer.lean` — the `LigTok` type, the hand lexer,
   and `assembleSurface`.
2. `lake build parsers` regenerates `Frontend/Generated/{LigParser,LigVerified}.lean`
   (the `parsers` target lists `lig.lig` first). This needs a working generator, which
   is built from the hand-written `parseLig`, so it does not depend on the parser being
   regenerated.
3. `lake exe lig-bootstrap-test` confirms `parseLigGen` still agrees with `parseLig`, and
   `lake build LeanParserGenerator.Frontend.Generated.LigVerified` re-checks the proofs.
4. Commit `lig.lig`, the regenerated `Generated/*.lean`, and any `LigLexer.lean` change
   together.

This is the usual self-hosting-parser-generator situation, the one Menhir also has:
regenerating `LigParser` needs a working LPG, so a generation bug can brick the frontend
until you regenerate from a good `LigParser`. Version control handles it. The generated
modules are committed, so a clean checkout builds without bootstrapping, and the previous
commit is always a good generator to regenerate from. The rule is "always keep a valid
version of the generator," which is routine under version control. If `parseLig` is ever
retired in favor of `parseLigGen`, spans have to be threaded through `LigLexer` and
`lig.lig` first, or the LSP loses precise error locations.


## 16. Other features
### 16.1 Code generation

The emitters build the generated module as `Lean.Syntax` via quotation and pretty-print it, rather
than concatenating source `String`s. The point is that a malformed structural emission fails against
Lean's grammar when the generator runs, not later when the generated file is compiled or its proof
fails. This gives up byte-identical regeneration — the pretty-printer reflows to its own layout — so
it was done only once byte-equality was no longer required. The requirement is that regenerated
grammars still compile and their proofs still check.

`Emit/Quote.lean` holds the infrastructure: `EmitM = StateT (Array String) CommandElabM`,
`renderCmd`/`renderCmds` (via `PrettyPrinter.ppCommand`), and the leaf mechanism below. Emission runs
in `CommandElabM` over an `Init`-only environment, so the generator exe sets `supportInterpreter :=
true` (rendering runs the elaborator and pretty-printer at generator runtime). `Emit/Builder.lean`
still holds string combinators for the parts kept as raw text.

Two subtleties shape the design, both found by experiment:

- Every generated name (def names, types, constructors, binders) is built with `mkIdent`, never
  written literally inside a `` `(…) `` quotation. A literal name carries a macro scope that
  `ppCommand` renders as `sem✝`, which is invalid source. This applies to everything: `V`, `Array`,
  `some`/`none`, the `.shift`/`.reduce` constructors, the grammar binders in `sem` patterns.

- Verbatim embedded-Lean leaves (action bodies, `%type` strings, dependent `Fin` literals and types)
  are not parsed. `runParserCategory` has only the builtin term parsers, so it fails on ordinary
  notation (`+`, `if`, list literals), and the generator cannot know a user `%header`'s notation. Each
  leaf is spliced as a placeholder identifier (`__ligLeaf{n}__`) and, after pretty-printing,
  `substituteLeaves` replaces it with the leaf's exact source text and checks that every recorded leaf
  was emitted — a check the old `%%REDV%%` `String.replace` did not have. So the structure is
  grammar-checked `Syntax` and the opaque user text is copied through untouched. `substituteLeaves`
  makes one pass: it splits the rendered module once on the `__ligLeaf` marker and reassembles the
  segments, reading each placeholder's index and splicing its source. The earlier version called
  `String.replace` once per leaf, each a full scan and rebuild of the whole module — `O(leaves ×
  moduleLength)`, which was the dominant generation cost on large grammars (c99's dependent module has
  ~580 leaves in a ~3.4 MB string; that pass alone took ~205 s). The single pass is `O(moduleLength)`
  and brought it under 1 s.

The split is per-grammar structure to `Syntax`, fixed scaffolding to raw text. The executable backend
(`Emit/Codegen.lean`) puts `V`, `decode`, `sem`, and `redv` on `Syntax`. Its `flat`/`table` record and
the `redvMatches` proof stay raw text. The flat table array literals (`actionData`/`gotoData`, the
compressed `actionCells`/`gotoCells`, `defRedData`/`lhsData`/`lenData`) are also emitted as raw text,
by `emitTable`: they are literals of numbers and fixed nullary/unary constructors (`.shift n`,
`.reduce n`, `.error`, `some n`, `none`), so `Syntax` adds no real check, and routing them through
`ppCommand` is the generator's worst performance cliff. `ppCommand`'s parenthesizer is superlinear in
the size of a single array literal, and these literals reach tens of thousands of elements — c99's two
dense arrays alone cost ~21 s in `ppCommand` (the subsequent `Format.pretty` was ~25 ms). `emitTable`
instead renders the element text directly and lays it out with a greedy width-116 fill that reproduces
`ppCommand`'s array-literal formatting exactly (`#[` on a 2-space-indented line, 4-space continuation,
each line packed to ≤116 columns, closing `]` after the last element), verified byte-for-byte against
the committed fixtures. This is `O(total element text)` and dropped c99's executable emit from ~21 s to
under 1 s.

The verified backend
(`Emit/CodegenVerified.lean`) puts its per-grammar semantic defs on `Syntax` — the named
`semanticAction{n}`s, `prodContents'` and its projections, and `tokenName'`/`tokenTerm'`/`tokenSem'`
— with dependent patterns, signatures, and bodies as leaves. The symbol-type table `semTbl`/`semT'` and
the packed `Nat` tables (`actionRows`, `gotoRows`, `itemRows`) with their decoders are raw text. Its
`Automaton` tables and the fixed refinement/validation proof scripts stay
raw text: proof-carrying dependent Lean whose content is nearly all opaque, so routing it through
`Syntax` would make everything a leaf and check nothing (the same reason the executable `flat` and
`redvMatches` are raw). The stopping point is where `Syntax` stops adding a real check.

One emitter stays string-based despite being pure data: `verifiedGrammarView`. An anonymous structure
instance `{ field := … }` rendered by `ppCommand` daggers its field names (`index✝`), and the record
has nothing (only `Nat`s and `reprStr` strings) that string emission gets wrong — so `Syntax` there is
net-negative.

This was checked on every fixture: all fixtures plus `lig.lig` regenerate through both backends with
zero `✝` daggers, `lake build` is green, and the verified proof modules (calc, imp,
cedarschema via the paired build, and cedar checked directly) discharge their `native_decide`
certificates against the regenerated output. Nothing here moves the trust boundary: emission is
untrusted, and the a-posteriori validator re-checks the output however it was produced (§2).

### 16.2 Module system

The library and the generated code use Lean's module system (`module` header,
`public`/`meta`/`import all` imports, `@[expose] public section`). Every `.lean` file
in the package is a `module` except the executable roots `LeanParserGenerator/LSP/Main.lean`
and `test/cli/CliTest.lean`; a `module` file may only import other modules, so the
whole graph — the library files, `Main`, the LSP server, the generated
parser/lexer/verified/roundtrip modules, and the hand-written test support — is ported
together. The port follows the reference recipe (`module` first; `public import`;
`@[expose] public section` for reasoned-about code, `public section` for programs) and
then tightens visibility where it is worth it.

The two rules that drove almost every decision:

- **`native_decide` and `#guard` run at the meta phase.** Any module they reduce must
  be `meta import`ed, not just `public import`ed. When a module is used both in ordinary
  definitions and by `native_decide`, it is imported *twice* — `public import X` for the
  ordinary use and `meta import X` for the reduction. The generated lexer therefore
  `meta import`s `Lexer.Validator`/`DFA`/`ByteScan`/`ByteTokenize`/`ByteValidator`/
  `FlatTokenize` (its `native_decide` validations reduce the tables) on top of the plain
  `public import`s its `cflat`/`cbyte` definitions need; the verified spec does the same
  for `Runtime.Validator.Safe`/`Complete`, `Runtime.GrammarView`, and the parser module;
  the roundtrip module for the lexer.

- **Def-eq unfolding across modules needs the body.** A `public` definition's body is
  private unless the definition is `@[expose]`d or the client uses `import all`. Proofs
  that unfold a definition by `rfl`/`simp`/`decide` fail otherwise.

Generated-code visibility is deliberate, not uniform:

- **Parser** (`Emit/Codegen.lean`): `public section`, not exposed. Its public API is the
  value type, `run`, and `parse`; the LR tables, `decode`, `sem`, and `redv` are internal
  (their bodies stay in the private scope). A plain `public import CalcParser` gives a
  caller only the API. The paired verified spec, which unfolds `decode`/`sem`/`table` in
  its refinement `rfl` proofs and `native_decide`s over the flat tables, reaches those
  internals with `import all CalcParser` (allowed because both are in this package) plus
  the meta import. The hand-written `RefinementTest`, which compares the executable parser
  to the spec, also `import all`s the parser, because that is exactly the internal-access
  use case `import all` exists for.

- **Lexer** (`Emit/CodegenLexer.lean`): `public section`, not exposed. Public API is the
  token type and `tokenize`/`tokenizeByte`; the DFA/flat/byte tables and validator
  certificates are internal. The lexer's own `native_decide` validation theorems reduce
  those tables through the meta imports (same-file visibility does not need `@[expose]`).

- **Verified spec** (`Emit/CodegenVerified.lean`): `@[expose] public section`. This is the
  dependent specification module: its `Grammar`, automaton, dependent semantic types,
  `verifiedGrammarView`, and the exported corollaries (`parser_sound`, `parser_complete`,
  …) *are* the public API that downstream proofs reference, and the validation/refinement
  proofs unfold them throughout. Exposing it is the right choice, not a fallback.

- **Lexer roundtrip** (`Emit/CodegenLexerRoundtrip.lean`): `@[expose] public section`.
  The module uses `import all FooLexer` because its private bridge lemmas unfold the
  generated action arrays. It publicly imports the handwritten
  `FooLexerRoundtripSupport` renderer and exports only the renderer predicate,
  `render`, and the universal `render_roundtrip` theorem; table-specific lemmas are
  private.

User `%header`/`%lexerheader` text is copied into generated modules, so `Emit.Builder.publicizeImports`
rewrites any bare `import X` in it to `public import X` (an unqualified `import` is rejected inside a
module). This port does not move the trust boundary or change any axiom budget: the generated
`native_decide` certificates still depend only on `propext`, `Classical.choice`, `Quot.sound`, and
their own per-`native_decide` axioms, with no `sorry` and no new custom axioms.

### 16.3 Nice Error Handling

Syntax-error messages follow Menhir's model: the parser reports the LR state and the expected
terminals, and a per-state message function can override the text. See
[ERROR_MESSAGES](./ERROR_MESSAGES.md). A lexer error (`Lexer.LexError`) carries the byte offset
and the offending character; `e.format source` renders it as `line:col: lex error: ...`.

### 16.4 Universal lexer roundtrip

`%option roundtrip_lexer` emits `FooLexerRoundtrip.lean`. The handwritten
`FooLexerRoundtripSupport.lean` module supplies `renderTok : Tok → String`; the import
name is inferred from the lexer import. The current implementation accepts one lexer mode,
requires every action to stay in that mode, uses one space as the separator, and checks that
the winning space rule consumes one character and skips it. Unsupported lexers fail
generation rather than receiving a weaker theorem.

The generated public boundary is:

```lean
abbrev RoundtrippableTok : Tok → Prop :=
  Lexer.RoundtrippableTok FooLexer.lexer FooLexerRoundtripSupport.renderTok ' '

def render (ts : List Tok) : String :=
  Lexer.render FooLexerRoundtripSupport.renderTok " " ts

theorem render_roundtrip (ts : List Tok)
    (h : Lexer.Forall RoundtrippableTok ts) :
    FooLexer.tokenizeBare (render ts) = .ok (ts ++ [Tok.EOF])
```

This theorem is universal over lists, not a `native_decide` check over a fixed list.
`RoundtrippableTok t` is a decidable structural predicate. It says that `renderTok t` is
nonempty, wins a complete start-mode scan, emits exactly `t`, stays in the mode, dies on
the separator, and begins with a character on which the separator scan dies. It excludes
well-typed payloads that cannot be produced again by the chosen renderer. Concrete token
facts can be discharged with `native_decide`; general value-token facts are handwritten
lemmas about the user's renderer and action.

The generic proof is in `Lexer/Roundtrip.lean`. `scan_lit_sep_indep` makes token scans
independent of the suffix. `peel_emit` emits one token and `peel_skip` consumes its
separator. `hpeel_of_roundtrippable` combines them, including the EOF suffix case.
`tokenize_render_fold_pred` performs a position-aware induction and tracks enough fuel for
both steps. `tokenizeFlatStr_render` then uses `tokenizeFlatStr_eq_tokenize` to transfer the
result to the flat string runtime used by `tokenizeBare`.

The generated module proves the flat-runtime premises with private finite proofs over the
emitted action table. It contains no per-token examples, reachability witnesses, constructor
coverage claim, fixed token list, `guarantees` string, or `#eval`.

### 16.5 Parser roundtrip certificates

`%option roundtrip_parser <unparse>` works with generated or handwritten lexers. It adds
source-order `parseTreeToken*`, `parseTreeProductionN`, and
`parseTreeProductionN_sem` helpers to `FooVerified.lean`. The helpers hide terminal indices
and the reversed dependent `ParseTreeList`. `FooParserRoundtrip.lean` defines
`Certificate tokens value`, computes sufficient logarithmic fuel from its tree, and proves
`parse_certificate` by applying the existing `parser_complete` theorem. The input word is
`(tokens ++ [EOF]).map Positioned.dummy`, matching the augmented start production. No corpus is generated.

The user supplies `FooUnparse.lean` with the named token function and a separate proof
module. That proof selects productions with the generated helpers and constructs a
certificate for every value in its printable domain. The generator cannot infer this mapping
from arbitrary Lean semantic actions. A restricted printable type may map to the parser result
type, as `CedarPrintable.PrintablePolicies.toPolicies` does.

The workflow after a grammar edit is: regenerate first, then compile the handwritten proof.
Production indices or RHS shapes may have changed, so Lean reports exactly which certificate
branches need updating. The current examples are:

- calc: every `Int` has a token-level certificate; `PrintableInt` adds the lexer obligation;
- IMP: `PrintableCom` enforces the grammar's right-shaped sequence and covers all `AExp` and
  `BExp` values with parenthesized printers;
- Cedar: `PrintablePolicies` contains permit/forbid policies with scope-variable lists and
  converts to `Policies`; its proof composes the parser certificate with the universal lexer
  theorem.

`%option roundtrip_format <renderTok>` additionally emits `format`, `relex`, and
`fullRoundtrip` definitions. A handwritten full theorem supplies both a parser certificate and
a proof that every emitted token satisfies the lexer's `RoundtrippableTok` predicate.
