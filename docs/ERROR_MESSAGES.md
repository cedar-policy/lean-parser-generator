# Syntax-error messages (Menhir-style)

Generated parsers produce syntax-error messages that list the terminals the
parser expected, following Menhir's declarative error-reporting model.

## Background: how Menhir does it

Menhir's [incremental API](https://gallium.inria.fr/~fpottier/menhir/manual.html)
exposes the **LR automaton state** at the point of an error. Its workflow
(F. Pottier, *Reachability and error diagnosis in LR(1) parsers*, 2016) is:

1. `menhir --list-errors` enumerates every state in which an error can occur,
   each shown with the set of terminals that would have been accepted there
   (`[ SEMI OR EOF ]`), producing a `.messages` template.
2. You edit the template, writing one message per error state.
3. `menhir --compile-errors` turns it into a `message : int -> string` function.
4. At runtime, on error the application reads the state number and calls
   `message state`.

## How this project does it

Our executable engine already surfaces the same primitive: `Runtime.Exec.run`
returns `Result.reject state terminal`, carrying the LR state and the offending
lookahead. The layer built on top lives in
[`LeanParserGenerator/Runtime/Diagnostic.lean`](../LeanParserGenerator/Runtime/Diagnostic.lean):

- `expectedAt tbl numTerminals state` — the terminals with an action in `state`
  (Menhir's `[ … ]` lookahead set). This is the static superset, used by `--list-errors`.
- `canShiftAfter tbl states t fuel` — whether terminal `t` leads to a shift or accept
  from a stack with the given states, after the reductions it triggers. It reads only the
  tables, so no semantic action runs.
- `ParseError { state, lookahead, position, expected }` — the structured error.
- `diagnose` — runs the parser and, on rejection, fills in the position and the
  expected set. `expected` lists the terminals that could follow the last consumed token:
  it takes the stack right after that token's shift and keeps every terminal for which
  `canShiftAfter` holds. `errorMessage`, `diagnose` and `diagnoseSpanned` give the same
  list. The set is not read from the state where the parser rejects, because default
  reductions may have run since the last shift. In the grammar `expr: expr PLUS term | term`,
  `term: term TIMES atom | atom`, `atom: NUM | LPAR expr RPAR`, the tokens `NUM RPAR` make
  the parser reduce `NUM` to `atom`, `term` and `expr` before it rejects the `RPAR`, and the
  state that rejects it has no action on `TIMES`. The list still has `PLUS`, `TIMES` and
  end of input, as they could follow the `NUM`. The list can hold terminals that have no
  action in the rejecting state, and can omit terminals that do. If the stack after the last
  shift cannot be found, `diagnose` falls back to the terminals of `expectedAt` for the
  rejecting state that pass `canShiftAfter` from the stack of the rejecting step.
- `diagnoseSpanned spanOf` — like `diagnose`, but also recovers the offending
  token's source `Span` (via a `spanOf : V → Option Span` projection), so the
  error can be rendered as `line:col`.
- `ParseError.format terminalName messages` — renders a message from the token
  index, where `messages : Nat → Option String` is the analog of a compiled
  `.messages` file and overrides the auto-generated text.
- `ParseError.formatWithSource span source terminalName messages` — renders
  `line:col` from the offending token's span against the source string.

This layer is *unverified* (like the executable engine), but it is proved
**consistent** with the executable parser `Runtime.Exec.run`: `diagnose_run_agrees` shows
`diagnose` classifies accept/reject/timeout exactly as `run`,
which each `*Verified` module relates to the dependent parser (`parserRunRefines`; for
`parse`, `parse_eq_dependent`), so a
syntax error is reported exactly when the parser rejects the input.

## Using it from a generated parser

The engine runs at `VP := Span × V`: every token carries a source span (the
generated lexer emits `List (Runtime.Positioned Tok)`, and a hand-written lexer
wraps its tokens the same way — `Runtime.Span.dummy` when there are no real
positions). Every generated parser module emits, alongside `parse`:

```lean
def terminalName (t : Nat) : String            -- readable terminal names
def diagnose (input : List (Runtime.Positioned Tok)) (logNSteps := 20)
  : Runtime.Exec.Diagnostic StartTy                -- StartTy: the type of the %start rule
def diagnoseSpanned (input : List (Runtime.Positioned Tok)) (logNSteps := 20)
  : Runtime.Exec.Diagnostic StartTy × Option Runtime.Span
def errorMessage (input : List (Runtime.Positioned Tok)) (source : String := "")
  (messages := fun _ => none) (logNSteps := 20) : Option String
```

`diagnose` and `diagnoseSpanned` return `.ok v` with the same value `v` as `parse`, so
one call gives the value or the error. `errorMessage` renders `line:col` when given the
source string; without it (or with an empty string), the location is the token index. Example (from `test/calc/ErrorMessageTest.lean`,
where `spannedBad` is `1 1` with byte spans and the second `1` is at byte 2):

```lean
open Calc CalcParser Runtime

#eval errorMessage spannedBad "1 1"
-- some "1:3: unexpected NUM;
--       expected one of: PLUS, TIMES, DIV, end of input (in parser state 2)"
```

State 2 has an action on `RPAR` (a reduce), so `expectedAt` contains it. At the top level
the stack has no `(`, so the reductions end in a state with no shift on `RPAR`, and the
run-time list leaves it out. Inside parentheses (`( 1 1`) `RPAR` is listed.

Without a source string the location is the token index instead of `line:col`:

```lean
#eval errorMessage (dummy [.NUM 1, .PLUS])
-- some "token 2: unexpected end of input;
--       expected one of: LPAR, NUM (in parser state 6)"
```

`diagnose`/`diagnoseSpanned` return the structured `ParseError` (and, for the
spanned variant, the offending `Span`) if you want to build your own message.

With `%option parseStr`, `parseStr` returns `none` for a lex error, a syntax error and a
timeout alike. To report the error, call the lexer's `tokenize` on the string: `.error e`
is the lex error, with the byte offset `e.pos`; `e.format source` renders it as
`line:col: lex error: unexpected character 'c'`. Otherwise call `errorMessage tokens
source` or `diagnose tokens`, which by `parseStr_eq` agree with `parseStr`.

## From a string

With a `%lexer` block, the parser module also has

```lean
def diagnoseStr (input : String) (logNSteps := 20)
  : Except Lexer.LexError (Runtime.Exec.Diagnostic StartTy)
```

It is `(Lexer.tokenize input).map diagnose`, using the generated `tokenize`. It does not need
`%option parseStr`. A grammar without a `%lexer` block has no `diagnoseStr`, because there is
no generated `tokenize` to call. `parseStr` returns `none` for every failure, so
`diagnoseStr` is the way to tell the failures apart:

```lean
def report (source : String) : String :=
  match CalcParser.diagnoseStr source with
  | .error le => le.format source                       -- lex error
  | .ok (.error pe) => pe.format CalcParser.terminalName -- syntax error
  | .ok .timeout => "out of fuel"
  | .ok (.internal msg) => msg
  | .ok (.ok v) => s!"ok: {v}"

#eval report "1 + ?"  -- "1:5: lex error: unexpected character '?'"
```

`le.pos` is a byte offset, and `le.format source` gives `line:col`. The `ParseError` from
`diagnoseStr` has the offending token index and the expected terminals, but no span, so
`pe.format` gives the token index. For `line:col` of a syntax error, call `tokenize` and then
`errorMessage` with the source:

```lean
match CalcLexer.tokenize source with
| .error le => le.format source
| .ok ts => (CalcParser.errorMessage ts source).getD "ok"
```

## Custom per-state messages

To attach hand-written messages (Menhir's `.messages` step), first list the
error states with `leanparsergenerator --list-errors <input.lig>`. It writes no files.
The library function behind it is `Emit.renderErrorList`
(`LeanParserGenerator/Emit/ErrorList.lean`).

For `leanparsergenerator --list-errors test/calc/calc.lig` this prints:

```text
# Syntax-error states for this grammar (9 state(s) can reject).
...
## State 6
## expected one of: LPAR, NUM
## rejects: PLUS, TIMES, RPAR, DIV, end of input
<YOUR SYNTAX ERROR MESSAGE HERE>
```

`## expected one of:` is the static set for the state. The list in a run-time message is
computed from the stack after the last consumed token, so it can differ from the static
set of the rejecting state: it drops terminals that cannot be shifted from that stack and
adds terminals that default reductions hid. `--list-errors` has no stack, so it prints the
static set.

The state numbers match the generated parser, so you supply them directly:

```lean
def messages : Nat → Option String
  | 6 => some "expected an operand (a number or '(') after '+'"
  | _ => none

#eval errorMessage input (messages := messages)
```

## Tests

- `test/calc/ErrorMessageTest.lean` — `terminalName`/`diagnose`/`diagnoseSpanned`/
  `errorMessage` behavior, the custom per-state message override, span-based
  `line:col` rendering, and agreement with `parse`.
- `test/calc/ErrorListTest.lean` — the error-state enumerator (`Emit.errorStates`,
  `Emit.renderErrorList`) on a one-rule grammar.
- `Runtime/Diagnostic.lean` — the `diagnose_run_agrees` consistency theorem is
  checked whenever the module compiles.

`ErrorMessageTest` and `ErrorListTest` are rooted in the `ParserTests` library: `lake build ParserTests`.
