/-
 Copyright Cedar Contributors

 Licensed under the Apache License, Version 2.0 (the "License");
 you may not use this file except in compliance with the License.
 You may obtain a copy of the License at

      https://www.apache.org/licenses/LICENSE-2.0

 Unless required by applicable law or agreed to in writing, software
 distributed under the License is distributed on an "AS IS" BASIS,
 WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 See the License for the specific language governing permissions and
 limitations under the License.
-/

module
/-
`test/calc/ErrorMessageTest.lean` — Menhir-style syntax-error diagnostics emitted
into the generated parser (`terminalName`/`errorFormat`/`diagnose`/`diagnoseSpanned`/
`errorMessage`/`errorMessageStr`), including span-based `line:col` rendering and message
templates rendered by `ParseError.render`. The engine runs at `VP := Span × V`; tokens
carry spans, so `errorMessage` can locate the error in the source. At the end, `checkKeys`
(`test/calc/MessagesFileTest.lean`) checks that the keys that the generator computes for
messages-file sentences are the keys of `CalcParser`.
-/
public import calc.CalcParser
public import calc.MessagesFileTest
meta import calc.CalcParser
meta import calc.MessagesFileTest

public section

open Calc CalcParser Runtime

/-- Attach dummy spans (position tests use real spans below). -/
private def dummy (toks : List Tok) : List (Positioned Tok) :=
  toks.map Positioned.dummy

/-- Attach an explicit byte span to a token. -/
private def tokAt (t : Tok) (a b : Nat) : Positioned Tok := ⟨t, ⟨⟨a⟩, ⟨b⟩⟩⟩

/-- The tokens of the source `"1 1"`, with their spans. -/
private def spannedBad : List (Positioned Tok) :=
  [tokAt (.NUM 1) 0 1, tokAt (.NUM 1) 2 3, tokAt .EOF 3 3]

/-! ### Classification agrees with `parse` -/

/-- `(tokens, parses?)`: `diagnose` is `.ok`/`.error` exactly when `parse`
    succeeds/fails, and `errorMessage` is `none`/`some` accordingly. -/
private def classCases : List (List Tok × Bool) :=
  [ ([.NUM 1, .PLUS, .NUM 2], true),
    ([.NUM 1, .PLUS], false),
    ([.NUM 1, .NUM 2], false) ]

private def classOk : (List Tok × Bool) → Bool
  | (toks, parses) =>
    let input := dummy toks
    let diagOk := match diagnose input with | .ok _ => parses | .error _ => !parses | _ => false
    let msgOk := (errorMessage input).isSome == !parses
    let parseOk := (parse input).isSome == parses
    diagOk && msgOk && parseOk

#guard classCases.all classOk

/-! ### The offending position and expected set -/

-- `1 +`: PLUS with no operand; error at the padded EOF (index 2). A NUM (5) or
-- LPAR (2) can start an operand; PLUS (0) cannot appear here.
#guard match diagnose (dummy [.NUM 1, .PLUS]) with
  | .error e => e.position == 2 && e.expected.contains 5 && e.expected.contains 2
      && !e.expected.contains 0
  | _ => false

-- `1 1`: a second NUM where an operator or EOF was expected.
#guard match diagnose (dummy [.NUM 1, .NUM 2]) with
  | .error e => e.lookahead == 5 && e.expected.contains 0 && e.expected.contains 7
  | _ => false

/-! ### The expected list keeps only terminals that can be shifted

State 2 (after `1`) has a reduce action on `RPAR`. At the top level the reductions end in a
state with no shift on `RPAR`, so it is not listed. Inside parentheses it is. -/

-- Terminal indices as in `terminalName`: PLUS 0, LPAR 2, RPAR 3, NUM 5, end of input 7.
-- The display names of the punctuation are derived from the lexer's string literals.
private def expectedNames {V : Type} : Runtime.Exec.Diagnostic V → List String
  | .error e => e.expected.map errorFormat.displayName
  | _ => []

#guard expectedNames (diagnose (dummy [.NUM 1, .NUM 2]))
  == ["`+`", "`*`", "`/`", "end of input"]
#guard expectedNames (diagnose (dummy [.LPAR, .NUM 1, .NUM 2]))
  == ["`+`", "`*`", "`)`", "`/`"]

/-! ### The expected list is taken after the last shift

After `1`, a `)` at the top level makes the parser reduce to `factor`, `term` and `expr`
before it rejects the `)`. The state that rejects it accepts `PLUS` and the end of input but
not `TIMES` or `DIV`, which could still follow the `1`. The expected list is computed from the
stack right after the `1`, so it has all four. -/

#guard expectedNames (diagnose (dummy [.NUM 1, .RPAR]))
  == ["`+`", "`*`", "`/`", "end of input"]
#guard expectedNames (diagnoseSpanned (dummy [.NUM 1, .RPAR])).1
  == ["`+`", "`*`", "`/`", "end of input"]
#guard errorMessage (dummy [.NUM 1, .RPAR])
  == some "token 1: syntax error: unexpected `)`; expected `+`, `*`, `/` or end of input"

-- Inside parentheses the same position also accepts `)`.
#guard expectedNames (diagnose (dummy [.LPAR, .NUM 1, .PLUS, .PLUS]))
  == ["`(`", "NUM"]

-- Nothing consumed: the start state.
#guard expectedNames (diagnose (dummy [.PLUS])) == ["`(`", "NUM"]

-- `diagnose`, `diagnoseSpanned` and `errorMessage` agree.
#guard (match diagnoseSpanned (dummy [.NUM 1, .NUM 2]) with
  | (d, _) => expectedNames d) == expectedNames (diagnose (dummy [.NUM 1, .NUM 2]))

-- `diagnoseSpanned` and `diagnose` give the same error, and its span.
#guard match diagnoseSpanned spannedBad, diagnose spannedBad with
  | (.error e, sp), .error e' => e == e' && sp == e.span
  | _, _ => false

/-! ### terminalName and the display names -/

#guard terminalName 5 == "NUM"
#guard terminalName 7 == "end of input"
#guard terminalName 0 == "PLUS"
#guard (List.range 8).map errorFormat.displayName
  == ["`+`", "`*`", "`(`", "`)`", "`/`", "NUM", "end of input", "end of input"]

/-! ### The state after the last shift

After `1`, a `)` makes the parser reduce by default before it rejects the `)`, so the
rejecting state differs from the state right after the shift of `1`, which is the key of
custom messages. -/

#guard match diagnose (dummy [.NUM 1, .RPAR]), table.action table.startState 5 with
  | .error e, .shift k => e.shiftState == k && e.shiftState != e.state
  | _, _ => false

-- Nothing consumed: the key is the start state and the stack is empty.
#guard match diagnose (dummy [.PLUS]) with
  | .error e => e.shiftState == table.startState && e.stack.isEmpty
  | _ => false

-- One token consumed: the stack after the last shift has one cell, the key on top.
#guard match diagnose (dummy [.NUM 1, .NUM 2]) with
  | .error e => e.stack.length == 1 && e.stack.map (·.1) == [e.shiftState]
  | _ => false

/-! ### Rendered messages -/

-- Auto-generated message names the offending token and lists expectations.
#guard errorMessage (dummy [.NUM 1, .NUM 2])
  == some "token 1: syntax error: unexpected NUM; expected `+`, `*`, `/` or end of input"

-- A custom message for the state after the last shift replaces the default text
-- (Menhir `.messages`); the location prefix stays.
#guard match diagnose (dummy [.NUM 1, .PLUS]) with
  | .error e =>
    errorMessage (dummy [.NUM 1, .PLUS]) (messages := fun st =>
      if st == e.shiftState then some "operand expected after '+'" else none)
      == some "token 2: syntax error: operand expected after '+'"
  | _ => false

/-! ### Span-based line:col rendering

`1 1` over the source `"1 1"`: the offending second `1` is at byte 2, which is
line 1, column 3. `errorMessage` given the source renders that location. -/

#guard errorMessage spannedBad "1 1"
  == some "1:3: syntax error: unexpected NUM `1`; expected `+`, `*`, `/` or end of input"

-- The error carries the second token's span.
#guard match diagnose spannedBad with
  | .error e => e.span == some ⟨⟨2⟩, ⟨3⟩⟩
  | _ => false

-- Without the source, the location is the token index, also for a token with a span.
#guard match errorMessage spannedBad with
  | some msg => msg.startsWith "token 1: syntax error: unexpected NUM;"
  | none => false

/-! ### Message templates

`$0` is the source text of the top cell of the stack after the last shift, `$1` the next
one (here beyond the stack, so empty), `$found` the offending token, `$expected` the grouped
expected list, and `$$` a dollar sign. A `$` before another character, and an unknown
`$name`, are copied. -/

private def operatorGroup : Runtime.Exec.ErrorFormat :=
  { errorFormat with groups := #[("an operator", #[0, 1, 4])] }

#guard match diagnose spannedBad with
  | .error e =>
    e.render operatorGroup "1 1" (fun st => if st == e.shiftState then
        some "after $0[$1]: got $found, wanted $expected ($$5, $ alone, $other)" else none)
      == "1:3: syntax error: after 1[]: got NUM `1`, wanted an operator or end of input ($5, $ alone, $other)"
  | _ => false

-- The groups also apply to the default text; a group whose terminals are not all
-- expected does not apply.
#guard match diagnose spannedBad with
  | .error e =>
    e.render { operatorGroup with groups := #[("a paren", #[2, 3])] ++ operatorGroup.groups }
        "1 1" (fun _ => none)
      == "1:3: syntax error: unexpected NUM `1`; expected an operator or end of input"
  | _ => false

-- A conditional line `$if T text` gives `text` when the terminal `T` is expected and is
-- dropped otherwise; a line that starts with `$if` but has no terminal index is kept.
#guard match diagnose spannedBad with
  | .error e =>
    e.render errorFormat "1 1"
        (fun _ => some "missing operator after $0\n$if 0 try `+`\n$if 2 try `(`\n$if x kept")
      == "1:3: syntax error: missing operator after 1\ntry `+`\n$if x kept"
  | _ => false

-- With the messages of `errorFormat` stored in the format itself.
#guard match diagnose spannedBad with
  | .error e =>
    e.render { errorFormat with messages := #[(e.shiftState, "missing operator after $0")] } "1 1"
      == "1:3: syntax error: missing operator after 1"
  | _ => false

/-! ### `diagnose` returns the start symbol's value -/

#guard match diagnose (dummy [.NUM 1, .PLUS, .NUM 2]) with
  | .ok v => v == 3
  | _ => false
#guard match diagnoseSpanned (dummy [.NUM 1, .PLUS, .NUM 2]) with
  | (.ok v, none) => v == 3
  | _ => false

/-! ### `diagnoseStr` lexes a string and diagnoses it -/

#guard match diagnoseStr "1 + 2" with
  | .ok (.ok v) => v == 3
  | _ => false

-- A syntax error gives the same expected list as `diagnose` on the tokens.
#guard match diagnoseStr "1 2", CalcLexer.tokenize "1 2" with
  | .ok (.error e), .ok ts => match diagnose ts with
    | .error e' => e.expected == e'.expected && e.lookahead == e'.lookahead
    | _ => false
  | _, _ => false

-- A lex error is the outer `Except` and `format` locates it.
#guard match diagnoseStr "1 + ?" with
  | .error e => e.format "1 + ?" == "1:5: lex error: unexpected character '?'"
  | _ => false

-- The lexed tokens carry spans, so the error has one.
#guard match diagnoseStr "1 2" with
  | .ok (.error e) => e.span == some ⟨⟨2⟩, ⟨3⟩⟩
  | _ => false

/-! ### `errorMessageStr` renders lex and syntax errors of a string -/

#guard errorMessageStr "1 + ?" == some "1:5: lex error: unexpected character '?'"
-- The character is escaped as in a character literal.
#guard errorMessageStr "1 + '" == some "1:5: lex error: unexpected character '\\''"
#guard errorMessageStr "1 + \\" == some "1:5: lex error: unexpected character '\\\\'"
#guard errorMessageStr "1 + \x01" == some "1:5: lex error: unexpected character '\\u{1}'"
#guard errorMessageStr "1 2"
  == some "1:3: syntax error: unexpected NUM `2`; expected `+`, `*`, `/` or end of input"
#guard errorMessageStr "1 +"
  == some "1:4: syntax error: unexpected end of input; expected `(` or NUM"
#guard errorMessageStr "1 + 2" == none

/-! ### The keys of messages-file sentences are the keys of `CalcParser` -/

#eval do
  let (s, p) ← prepareLig "test/calc/calc.lig"
  checkKeys "calc" s p CalcParser.flat CalcParser.table

#eval IO.println "All error-message tests passed."
