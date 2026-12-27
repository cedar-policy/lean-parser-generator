# Lexer

A `%lexer { … }` block in a `.lig` file defines a generated lexer. The block contains named regular expressions, ordered rules, optional mode transitions, `skip` actions, and an optional `eof` action, which comes last and at most once. The lexer uses longest-match semantics; an equal-length tie goes to the earlier rule.

The CLI builds the DFAs and validation certificates at generation time and writes them as data in `FooLexer.lean`. The generated module exports:

- `Tok`, from `%tokentype` and `%token`;
- `FooLexer.tokenize : String → Except Lexer.LexError (List (Runtime.Positioned Tok))`;
- `FooLexer.tokenizeBare : String → Except Lexer.LexError (List Tok)`;
- one `validatedN` and `scanSoundN` theorem per lexer mode;
- the flat runtime tables and `flatValidatedN` agreement theorems;
- `fastActs`, the rule actions as a table, with `fastActs_agree` and `fastActs_agree_byte` proving it agrees with the rule list, and `tokenize_eq_flat : tokenize input = Lexer.tokenizeFlatStrPos cflat input`.

The parser module of a grammar with a `%lexer` block also has `diagnoseStr` and `errorMessageStr`. `diagnoseStr` runs `tokenize` and then `diagnose`, and returns a lex error as `.error`. `errorMessageStr` renders a lex error or a syntax error as a message (see [`docs/ERROR_MESSAGES.md`](ERROR_MESSAGES.md), "The Lean API").

A lexing error is a `Lexer.LexError` with `pos`, a byte offset into the input, and `char`, the offending character or `none` at the end of input. `tokenize`, `tokenizeBare`, `tokenizeByte` and `lexPos` report the same `pos`, also when the input has non-ASCII characters before the error, and `parseStr` returns `none` for the same inputs. The byte lexers set `char := none` for any error, so `e.format source` takes the character from `source` at `pos`. `e.lineCol source` returns the 1-based line and column, and `e.format source` returns `line:col: lex error: unexpected character 'c'` or `... unexpected end of input`; `c` is escaped as in a character literal by `Lexer.escapeChar`, so a single quote gives `'\''`. The list-based specification `Lexer.tokenize`, used in proofs and tests and not by generated lexers, counts characters in `pos`; the two agree on ASCII input.

`tokenize` returns byte spans and runs `Lexer.tokenizeFlatStrPosF` over `fastActs`. `tokenizeBare` runs the same flat scanner without positions and is used by the byte runtime and roundtrip proofs. `Lexer.tokenizeFlatStrPos_val` proves that erasing positions from `tokenize` gives the `tokenizeBare` result.

The generated tables are untrusted output. Lean checks the emitted validator certificates. `Lexer.scan_sound` connects each validated DFA to the regular-expression specification, and `Lexer.tokenizeFlatStr_eq_tokenize` connects the flat string runtime to the specification tokenizer for eligible single-mode lexers.

## Syntax

A rule has the form:

```text
| regex => action
| regex as text => action
```

An action is either `skip` or a Lean expression producing a token. A regex can use quoted strings, character literals (`'c'`), character classes (`[…]`, `[^ …]`), `_` (any character), `ε` (the empty string), a `let`-bound name, sequencing, alternation `|`, grouping, and the postfix operators `*`, `+` and `?`. For example:

```text
%tokentype Tok
%token <Nat> NUM
%token PLUS EOF
%eof EOF
%lexer {
  let digit = ['0'-'9']
  | digit+ as s          => { Tok.NUM s.toNat! }
  | "+"                  => { Tok.PLUS }
  | (' ' | '\t' | '\n')+ => skip
  eof => { Tok.EOF }
}
```

### Modes

A lexer can have several modes, for example to skip nested comments. Without modes the rules form one mode. With modes, each mode is a `rule <name> { … }` block holding its rules, and the first block is the start mode. The `let` definitions come before the first block, and the `eof` rule after the last one. After a rule's action, `enter <mode>` (or `↓ <mode>`) pushes a mode and `leave` (or `↱`) pops the current one; without either, the lexer stays in its mode:

```text
%lexer {
  let digit = ['0'-'9']
  rule main {
    | digit+ as s => { Tok.NUM s.toNat! }
    | "+"         => { Tok.PLUS }
    | ' '+        => skip
    | "/*"        => skip enter comment
  }
  rule comment {
    | "*/"        => skip leave
    | "/*"        => skip enter comment
    | _           => skip
  }
  eof => { Tok.EOF }
}
```

Entering a mode that has no `rule` block is a generation error. At the end of the input the lexer must be back in the start mode with no mode pushed: an unterminated comment, or a `leave` in the start mode, makes `tokenize` return a `LexError` at the end of the input.

### Comments

`--` starts a comment that runs to the end of the line, and `/- … -/` is a block comment. Both are allowed between directives, inside the `%lexer` block, between the parts of grammar rules, and after the type of a rule. Inside an action or a `%header` block the text is Lean code and is copied as it is.

### Escapes

Quoted strings and character literals accept `\n`, `\t`, `\r`, `\0`, `\\`, `\"`, `\'` and `\u` followed by up to four hex digits. A code point above `U+FFFF` is written as the character itself. A backslash before punctuation stands for that character, so `'\.'` is a dot. A backslash before any other letter or digit is an error. In particular there are no regex shorthand classes: `\d` is not a digit class, so write `['0'-'9']`.

The unused-token warnings (a token that no production uses, or that a production uses and no lexer action emits) apply only to a grammar with a `%lexer` block. Without one the lexer is hand-written and the generator cannot know which tokens it emits, so it gives no such warning. `%token` must still declare every constructor of the token type.

### Checks on rules

The generator checks the rules of every mode and reports the results with the position of the rule:

- A character range with its bounds reversed (`['9'-'0']`) is an error.
- A rule whose pattern matches no string is an error.
- A rule that matches only the empty string (`""`) is a warning: it never has an effect.
- A rule that matches the empty string is a warning. The lexer never emits a token for an empty match: when the longest match at a position is empty, `tokenize` returns a `LexError`. So only the non-empty strings that such a rule matches have an effect, and it behaves like the same pattern with `+`.
- A rule that can never win is a warning. Rules are tried by longest match and a tie goes to the earlier rule, so a rule whose strings are all matched by an earlier rule is never used. A keyword rule (`"if"`) placed after an identifier rule (`['a'-'z']+`) is the usual case. The warning gives the line of the earlier rule when one rule alone shadows it.

`%lexerheader { … }` contains helpers used only by lexer actions. It is copied into `FooLexer.lean` after the token type is declared.

## Universal lexer roundtrip

`%option roundtrip_lexer` generates `FooLexerRoundtrip.lean`. The user supplies `FooLexerRoundtripSupport.lean` beside the generated lexer. That module imports `FooLexer` and defines:

```lean
namespace FooLexerRoundtripSupport

def renderTok : Tok → String := ...

end FooLexerRoundtripSupport
```

The generator imports this module by convention. A lexer imported as `MyProject.FooLexer` uses `MyProject.FooLexerRoundtripSupport`.

The generated module exports a renderer and one theorem:

```lean
abbrev RoundtrippableTok : Tok → Prop :=
  Lexer.RoundtrippableTok FooLexer.lexer
    FooLexerRoundtripSupport.renderTok ' '

def render (ts : List Tok) : String :=
  Lexer.render FooLexerRoundtripSupport.renderTok " " ts

theorem render_roundtrip (ts : List Tok)
    (h : Lexer.Forall RoundtrippableTok ts) :
    FooLexer.tokenizeBare (render ts) = .ok (ts ++ [Tok.EOF])
```

This is quantified over arbitrary token lists. It is not a theorem about a finite corpus or one generated list of tokens.

### `RoundtrippableTok`

`RoundtrippableTok t` is the local, decidable condition needed by the list theorem. It checks the following facts about `renderTok t`:

1. The rendered string is nonempty.
2. The start-mode DFA consumes the whole rendered string as one winning match.
3. The winning action emits exactly `t` and stays in the start mode.
4. A space stops the token scan, and the first character of the token stops the space skip scan.

The generated proof combines these facts with `Lexer.peel_emit`, `Lexer.peel_skip`, and a position-aware induction over the list. The flat-runtime premises (`flatValidated`, a nonempty start DFA, action mode stability, and text-independent action equality) are discharged in private generated lemmas.

For a fixed token, the condition is normally a finite check:

```lean
example : FooLexerRoundtrip.RoundtrippableTok Tok.PLUS := by
  native_decide
```

Value-carrying tokens may need a user lemma. For example, a numeric action must show that parsing the decimal rendering returns the original number. A string renderer must show that quoting and escaping produce a lexeme accepted by the string rule and that the action recovers the original payload. These proofs belong in the support module or another handwritten module, not in generated output.

The predicate excludes values that the token type admits but the renderer cannot reproduce. For example, a keyword-folding lexer must not treat an identifier payload containing a reserved word as roundtrippable. It also excludes `EOF`, whose renderer is normally empty; the theorem appends EOF itself.

### Current restrictions

Roundtrip generation currently rejects a lexer unless:

- it has exactly one mode;
- every action uses `.stay`;
- the winning rule on the separator `" "` consumes one character, skips it, and stays;
- the `eof` action is a token constructor such as `Tok.EOF`.

The fixed separator is one space. Push/pop mode roundtrips need a list predicate that tracks the mode stack and are not generated yet.

The generated module does not state constructor coverage or synthesize reachability witnesses. Those are separate lexer properties. It also emits no `#eval` summaries or generated examples.

## Byte runtime

`FooLexer.tokenizeByte` is the byte-oriented path. Its tables are derived from the validated flat character tables. `byteUnicodeValidated` (`Lexer.byteValidAll`, all modes) checks their agreement at every character, and `posLexerAgrees` proves from it that `Lexer.lexPos cbyte`, the positioned byte lexer that `parseStr` pulls from, returns what `tokenize` returns (tokens and spans), or both fail. `tokenizeByte` is `lexPos` without the spans (`Lexer.tokenizeByte_eq_lexPos`), and `tokenizeByte_toOption` states `(tokenizeByte s).toOption = (tokenize s).toOption.map (List.map (·.val))`. This path is separate from the current roundtrip theorem, which is stated about `tokenizeBare`.

A lexer module also emits `noEofEmit` (no rule emits the `%eof` token) when that token carries no value, and, for one mode whose rules all stay:

- `tokenize_sound`: if `tokenize` succeeds with `ts`, the input has a maximal-munch tokenization (`Lexer.Tokenization`) and the spec `Lexer.tokenize lexer` returns the token values of `ts`;
- `tokenize_complete`: if the input has a maximal-munch `Lexer.Lexing` with steps `steps` (each step a rule and a length, `Lexer/Lexing.lean`), `tokenize` succeeds and its token values are `Lexer.lexingTokens lexer lexer.start input.toList steps`. `Lexer.Lexing.unique` states that the steps are determined by the input;
- `Lexes s ts`, the positioned tokenization of `s` (`Lexer.PosLexing`): each token's span `⟨p.offset, q.offset⟩` delimits its lexeme `s.extract p q`, the maximal-munch match at `p`; a rule whose action emits nothing (a skip) consumes the bytes between two tokens; the end-of-input token has the empty span at the end. `Lexer.PosLexing.spans_ordered` states that the spans lie in the input and that each ends at or before the next starts;
- `tokenize_iff_lexes : tokenize s = .ok ts ↔ Lexes s ts`, `lexPos_iff_lexes` (the same for the byte lexer `lexPos`, through `posLexerAgrees`), and `lexes_unique`;
- `lexes_eof_last`, when the `%eof` token carries no value and the `eof` rule emits it (`eof => { Tok.EOF }` or `eof => { .EOF }`): `Lexes s ts` gives `ts = ts0 ++ [⟨EOF, Span.point s.endPos.offset⟩]` with no `EOF` in `ts0` (from `noEofEmit`). The verified module uses it to show that an accepting parse tree covers all of `ts`. Any other form of the `eof` action, such as a call to a helper function, compiles but omits `lexes_eof_last` and the theorems built on it, and the generator warns.

`noEofEmit` is one proof per rule. A constructor application is closed by `nofun`. For a rule whose action calls a helper `h` (for example keyword folding), the proof tries two tactics in order:

1. `unfold h`, split on every `match`/`if`, and close each branch by `contradiction`. Each branch must then be a constructor application. This covers Cedar's `keywordOrIdentifier`.
2. `simp [h, d₁, …, dₙ]`, where `d₁ … dₙ` are the names after `def`/`abbrev` in `%lexerheader`, then split and close each branch by `simp_all`. This covers a helper that calls another `%lexerheader` helper, or that branches on a `let`-bound value.

The second tactic only runs when the first fails, so it adds no check time to the fixture lexers. If both fail, the generated lexer does not compile. That is the case for a helper whose result comes from a lookup in a table (`List.lookup`, `Option.getD` over a list of tokens), from a `partial def`, or from a definition outside `%lexerheader`. It is also the case when a rule can emit the `%eof` token, where the lex-failure theorems are false.

I looked for a decidable check on the rule actions that would replace these proofs, and did not find one. The property is `∀ s : String, tok s ≠ EOF`, a statement about every string, and a helper is an arbitrary Lean function given as source text, not data the generator or `native_decide` can evaluate on all inputs. A check on the action text could only accept the shapes the two tactics above already prove. I also tried `grind` on a scratch copy of Cedar's helper and on nested and table-lookup helpers. `grind [h, d₁, …, dₙ]` failed on the Cedar-shaped helper, the nested helper and the `Option.getD` lookup. `unfold h; grind` proved the Cedar-shaped helper, in 57 ms against 28 ms for the split proof, and adds nothing the second tactic does not cover, so it is not used.
