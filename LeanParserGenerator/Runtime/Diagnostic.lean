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
Menhir-style syntax-error reporting for the executable parser engine.

Menhir's declarative error scheme (see the Menhir manual, §11 "Error handling",
and F. Pottier, *Reachability and error diagnosis in LR(1) parsers*, 2016)
works like this: when the automaton enters an error, the state number is exposed
to the application, which maps it to a message. `menhir --list-errors`
enumerates every error state together with the set of terminals that *would*
have been accepted there (the `[ SEMI OR EOF ]` shown in a `.messages` file), and
`menhir --compile-errors` turns a hand-edited `.messages` file into a
`message : int -> string` function.

Our executable engine (`Runtime.Exec`) already surfaces the same primitive
information: `Result.reject state terminal` carries the LR state and the
offending lookahead terminal. This module builds the Menhir-style layer on top:

* `expectedAt` — the terminals accepted in a state (Menhir's lookahead set).
* `ParseError` — the rejecting state, the offending terminal and its span, the token
  position, the expected set, and the stack right after the last shift together with
  its top state `shiftState`. Custom messages are keyed by `shiftState`, so the
  default reductions that run between the last shift and the rejection do not change
  which message applies.
* `diagnose` — run the parser and, on rejection, produce a `ParseError`.
* `ErrorFormat` — the display names of the terminals, the message templates keyed by
  `shiftState`, and the groups of the expected list of one grammar.
* `ParseError.render` — the message `LOC: syntax error: unexpected FOUND; expected
  LIST`, or `LOC: syntax error: MESSAGE` with the placeholders of a template
  (`$0`, `$1`, …, `$found`, `$expected`, `$$`) expanded.

Like `Runtime.Exec` itself, this layer is **unverified** in the sense that it is
not part of the trusted specification. It is, however, proved *consistent* with
the executable engine: `diagnose_run_agrees` shows the accept/reject/timeout
classification of `diagnose` is exactly that of the executable `Runtime.Exec.run`,
which each `*Verified` module relates to the dependent parser (`parserRunRefines`;
for `parse`, `parse_eq_dependent`), so an error is only ever reported when `run`
rejects.
-/
public import LeanParserGenerator.Runtime.Exec
public import LeanParserGenerator.Runtime.Span


@[expose] public section

namespace Runtime.Exec

variable {V : Type}

/-- The terminals with a non-`error` action in `state`: what the parser would
    have accepted there. This is the analog of the `[ … ]` expected-token set
    that `menhir --list-errors` records for each error state. It is the static
    superset of the terminals that can follow in that state; `diagnose` does not use it
    except as a fallback (`rejectExpected`). -/
def expectedAt (tbl : ExecTable V) (numTerminals state : Nat) : List Nat :=
  (List.range numTerminals).filter (fun t => tbl.action state t != Act.error)

/-- Can the parser, in a stack whose states are `states` (top first), take a `shift` or
    `accept` on terminal `t` after zero or more reductions? Only the states are used:
    each reduce pops `prodRhsLen` states and pushes the `goto` state, and no semantic
    action runs. A missing `goto` is the accept of the augmented start production.
    `fuel` bounds the number of reductions, and running out of it counts as `true`, so
    a terminal is never dropped by mistake. -/
def canShiftAfter (tbl : ExecTable V) (states : List Nat) (t : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    let s := states.headD tbl.startState
    let reduceBy (p : Nat) : Bool :=
      let rest := states.drop (tbl.prodRhsLen p)
      match tbl.goto (rest.headD tbl.startState) (tbl.prodLhs p) with
      | some s' => canShiftAfter tbl (s' :: rest) t fuel
      | none => true
    match tbl.defaultReduce s with
    | some p => reduceBy p
    | none =>
      match tbl.action s t with
      | .shift _ => true
      | .accept => true
      | .reduce p => reduceBy p
      | .error => false

/-- A structured syntax error, mirroring the data Menhir exposes at an error
    state via its incremental API. -/
structure ParseError where
  /-- The LR automaton state in which the error occurred. -/
  state : Nat
  /-- The terminal index of the unexpected lookahead token. -/
  lookahead : Nat
  /-- The number of input tokens consumed before the error (0-based index of the
      offending token; equal to the input length when the error is at EOF). -/
  position : Nat
  /-- The terminals that can follow the last consumed token: those that lead to a shift
      or accept from the stack right after that token's shift, after the reductions they
      trigger (`canShiftAfter`). It can hold terminals with no action in `state`, because
      default reductions may have run between that shift and the rejection. -/
  expected : List Nat
  /-- The state right after the shift of the last consumed token, or the start state when
      no token was consumed. Custom messages are looked up by this state. It differs from
      `state` when default reductions ran between that shift and the rejection. When the
      stack after the last shift cannot be recovered (fuel), it is `state`. -/
  shiftState : Nat
  /-- The source span of the offending token, `none` when the input has no token at the
      error position or the engine values carry no span. -/
  span : Option Span
  /-- The cells of the stack right after the last shift, top first, each with its state
      and the span of its word (`Span.dummy` when the engine values carry no span). The
      start state is not a cell, so the list is empty when no token was consumed. When the
      stack after the last shift cannot be recovered, these are the cells of the stack
      that the rejecting step was handed. -/
  stack : List (Nat × Span)
  deriving Repr, Inhabited, DecidableEq

/-- The outcome of a diagnosed parse. -/
inductive Diagnostic (V : Type) where
  /-- Accepted with the start symbol's value. -/
  | ok : V → Diagnostic V
  /-- Rejected with a structured syntax error. -/
  | error : ParseError → Diagnostic V
  /-- Ran out of fuel. -/
  | timeout : Diagnostic V
  /-- Internal table inconsistency (unreachable for validated generator output). -/
  | internal : String → Diagnostic V
  deriving Repr, Inhabited

/-- Map the accepted value. A value that `f` rejects (`none`) becomes `.internal`. The
    generated `diagnose` uses this to return the start symbol's value instead of the
    engine's value type. -/
def Diagnostic.mapOk {W : Type} (f : V → Option W) : Diagnostic V → Diagnostic W
  | .ok v => match f v with
    | some w => .ok w
    | none => .internal "the parser accepted with a value that is not of the start symbol's type"
  | .error e => .error e
  | .timeout => .timeout
  | .internal e => .internal e

/-! ### Position-tracking runner

`Runtime.Exec.run` discards the remaining input when it stops, so it cannot say
*where* an error occurred. `parseFixD`/`runD` are a thin re-derivation that keep
the remaining input alongside the result. The single `step` primitive is reused
unchanged, so the classification cannot drift (see `diagnose_run_agrees`). -/

/-- Like `Runtime.Exec.parseFix`, but every terminal outcome also carries the
    remaining input at the point it was produced. Note that `step` only consumes
    input on a `shift`, and a `shift` always yields a continuation, so for every
    terminal (`.inl`) outcome the relevant remaining input is exactly `step`'s
    `input` argument. -/
def parseFixD (tbl : ExecTable V) (stk : Stack V) (input : List (Nat × V)) :
    Nat → (Result V × List (Nat × V) × Stack V) ⊕ (Stack V × List (Nat × V))
  | 0 =>
    match step tbl stk input with
    | .inl r => .inl (r, input, stk)
    | .inr x => .inr x
  | logN + 1 =>
    match parseFixD tbl stk input logN with
    | .inl r => .inl r
    | .inr (stk', input') => parseFixD tbl stk' input' logN

/-- Run the parser, keeping the remaining input and the stack handed to the last
    `step` at the point it stopped. -/
def runD (tbl : ExecTable V) (input : List (Nat × V)) (logNSteps : Nat := 20) :
    Result V × List (Nat × V) × Stack V :=
  match parseFixD tbl [] input logNSteps with
  | .inl (r, rem, stk) => (r, rem, stk)
  | .inr (stk, rem) => (.timeout, rem, stk)

/-- The stack right after the shift that consumed the `position`-th token, found by
    running `step` again from the stack `stk` and remaining input `input`. `origLen` is
    the length of the whole input. It is `[]` for `position = 0`. `none` when the run
    stops first or runs out of `fuel`; the caller then falls back to the stack of the
    rejecting step. A shift is a step that removes a token from `input`, so a shift of
    the end marker (which `input` does not hold) is not seen. -/
def stackAfterShifts (tbl : ExecTable V) (origLen position : Nat) :
    Stack V → List (Nat × V) → Nat → Option (Stack V)
  | _, _, 0 => none
  | stk, input, fuel + 1 =>
    match step tbl stk input with
    | .inl _ => none
    | .inr (stk', input') =>
      if input'.length < input.length && origLen - input'.length == position then some stk'
      else stackAfterShifts tbl origLen position stk' input' fuel

/-- The terminals the parser accepts from the stack `stk`, whatever the stack's top state
    holds in its action row: those `t` for which `canShiftAfter` reaches a shift or an
    accept. -/
def expectedFrom (tbl : ExecTable V) (numTerminals : Nat) (stk : Stack V) : List Nat :=
  let states := stk.map (·.1)
  let fuel := 4 * (states.length + tbl.numStates + 1)
  (List.range numTerminals).filter (canShiftAfter tbl states · fuel)

/-- Returns the stack right after the shift of the `position`-th token of `input`: `[]`
    when `position` is 0, otherwise the result of `stackAfterShifts` with fuel
    `2 ^ (logNSteps + 1)`. `none` when that stack cannot be recovered. -/
def lastShiftStack (tbl : ExecTable V) (input : List (Nat × V)) (logNSteps position : Nat) :
    Option (Stack V) :=
  if position == 0 then some []
  else stackAfterShifts tbl input.length position [] input (2 ^ (logNSteps + 1))

/-- Computes the expected terminals at a rejection in state `s`, when the rejecting step was
    handed the stack `stk` and the stack after the last shift is `shifted`. The default
    reductions that ran after the last shift may have moved the parser to a state that
    accepts fewer terminals than the one right after that shift (a state that shifts `TIMES`
    but reduces by default on everything else reduces `term` to `expr` before it sees a
    `)`, and `expr` accepts no `TIMES`). So the set is `expectedFrom` the stack after the
    last shift, over all terminals. When that stack is not known (`shifted = none`), it is
    `expectedAt` for `s` filtered by `canShiftAfter` from `stk`. -/
def expectedOf (tbl : ExecTable V) (numTerminals : Nat) (shifted : Option (Stack V))
    (stk : Stack V) (s : Nat) : List Nat :=
  match shifted with
  | some stk0 => expectedFrom tbl numTerminals stk0
  | none =>
    let states := stk.map (·.1)
    let fuel := 4 * (states.length + tbl.numStates + 1)
    (expectedAt tbl numTerminals s).filter (canShiftAfter tbl states · fuel)

/-- Computes the expected terminals at a rejection in state `s` after `position` tokens,
    when the rejecting step was handed the stack `stk`: `expectedOf` over the stack after
    the last shift (`lastShiftStack`). -/
def rejectExpected (tbl : ExecTable V) (numTerminals : Nat) (input : List (Nat × V))
    (logNSteps position : Nat) (stk : Stack V) (s : Nat) : List Nat :=
  expectedOf tbl numTerminals (lastShiftStack tbl input logNSteps position) stk s

/-- Returns the offending token's source span, if the error is at a real token (not EOF).
    `rem` is the remaining input at the rejection point; its head is the offending
    token, whose engine value carries the span via `spanOf`. -/
def offendingSpan (spanOf : V → Option Span) (rem : List (Nat × V)) : Option Span :=
  match rem with
  | (_, v) :: _ => spanOf v
  | [] => none

/-- Builds the `ParseError` of a rejection in state `s` on terminal `t`, with remaining
    input `rem`, when the rejecting step was handed the stack `stk`. The expected list,
    `shiftState` and `stack` all come from the stack after the last shift, or, when it
    cannot be recovered, from `stk` and `s`. -/
def mkParseError (tbl : ExecTable V) (numTerminals : Nat) (input : List (Nat × V))
    (logNSteps : Nat) (spanOf : V → Option Span) (s t : Nat) (rem : List (Nat × V))
    (stk : Stack V) : ParseError :=
  let position := input.length - rem.length
  let shifted := lastShiftStack tbl input logNSteps position
  let (key, cells) : Nat × Stack V := match shifted with
    | some stk0 => (match stk0 with | (st, _) :: _ => st | [] => tbl.startState, stk0)
    | none => (s, stk)
  { state := s, lookahead := t, position,
    expected := expectedOf tbl numTerminals shifted stk s,
    shiftState := key,
    span := offendingSpan spanOf rem,
    stack := cells.map fun (st, v) => (st, (spanOf v).getD Span.dummy) }

/-- Runs the parser and, on rejection, returns the structured syntax error: the offending
    position, the expected terminals, the state after the last shift and the stack after
    the last shift. `numTerminals` is the width of the action table (the augmented
    terminal count). `spanOf` projects the source span out of an engine value; with the
    default `fun _ => none`, `span` is `none` and the stack cells carry `Span.dummy`. -/
def diagnose (tbl : ExecTable V) (numTerminals : Nat) (input : List (Nat × V))
    (logNSteps : Nat := 20) (spanOf : V → Option Span := fun _ => none) : Diagnostic V :=
  match runD tbl input logNSteps with
  | (.ok v, _) => .ok v
  | (.reject s t, rem, stk) => .error (mkParseError tbl numTerminals input logNSteps spanOf s t rem stk)
  | (.timeout, _) => .timeout
  | (.err e, _) => .internal e

/-! ### Span-aware diagnosis

The generated executable engine runs at `V = NodeSpan × V'` (a stack value carries its
source span and an emptiness flag). `spanOf` projects the span out of an engine value, so a
rejection can report *where* in the source the offending token is, not just its token index.
For a bare engine (no spans) pass `fun _ => none`. -/

/-- Runs `diagnose` with `spanOf` and also returns the offending token's `Span` (the
    `span` field of the error, `none` when the input is accepted or the run stops
    otherwise), so the error can be rendered as `line:col` against the source.
    Classification is identical to `diagnose`/`run`. -/
def diagnoseSpanned (tbl : ExecTable V) (numTerminals : Nat) (spanOf : V → Option Span)
    (input : List (Nat × V)) (logNSteps : Nat := 20) :
    Diagnostic V × Option Span :=
  let d := diagnose tbl numTerminals input logNSteps spanOf
  match d with
  | .error e => (d, e.span)
  | _ => (d, none)

/-! ### Rendering

A message is rendered from a `ParseError` and an `ErrorFormat`, which holds the display
name of each terminal, the custom message templates keyed by `shiftState`, and the groups of
the expected list. The default text is
`LOC: syntax error: unexpected FOUND; expected LIST`, and a custom message gives
`LOC: syntax error: MESSAGE`. -/

/-- The data that renders syntax errors of one grammar. -/
structure ErrorFormat where
  /-- The display name of each terminal, indexed by terminal (including the end marker). -/
  display : Array String
  /-- The custom message templates, as `(shiftState, template)` pairs. -/
  messages : Array (Nat × String) := #[]
  /-- The groups of the expected list, in order of application, as `(label, terminals)`
      pairs: a group replaces its terminals by its label when they are all expected. -/
  groups : Array (String × Array Nat) := #[]
  /-- The messages of lex errors, as `(key, message)` pairs. The key of a lex error is the
      character at its position, the first character of the token that cannot be read, or
      `none` for an error at the end of the input. -/
  lexMessages : Array (Option Char × String) := #[]
  deriving Repr, Inhabited

/-- Returns the display name of terminal `t`, or `terminal t` when `t` has none. -/
def ErrorFormat.displayName (fmt : ErrorFormat) (t : Nat) : String :=
  fmt.display[t]?.getD s!"terminal {t}"

/-- Returns the message template for the state `key`, by a linear search of
    `fmt.messages`. -/
def ErrorFormat.message (fmt : ErrorFormat) (key : Nat) : Option String :=
  (fmt.messages.find? (·.1 == key)).map (·.2)

/-- Returns the message of the lex errors with the key `c` (a character, or `none` for the
    end of the input), by a linear search of `fmt.lexMessages`. -/
def ErrorFormat.lexMessage (fmt : ErrorFormat) (c : Option Char) : Option String :=
  (fmt.lexMessages.find? (·.1 == c)).map (·.2)

/-- Returns the items of the expected list for the expected terminals `expected`. The
    groups are tried in order; a group applies when all its terminals are expected and not
    covered by a group applied earlier, and then covers them. The items are the labels of
    the applied groups in order, then the display names of the remaining terminals in
    index order, with `end of input` last. Duplicate items are dropped. -/
def ErrorFormat.expectedItems (fmt : ErrorFormat) (expected : List Nat) : List String :=
  let (labels, rest) := fmt.groups.foldl (init := (([] : List String), expected))
    fun (labels, rest) (label, ts) =>
      if !ts.isEmpty && ts.all (rest.contains ·) then
        (labels ++ [label], rest.filter (fun t => !ts.contains t))
      else (labels, rest)
  let names := rest.map fmt.displayName
  let (eoi, others) := names.partition (· == "end of input")
  (labels ++ others ++ eoi).eraseDups

/-- Joins `items` as `a`, `a or b`, or `a, b or c`. -/
def joinOr : List String → String
  | [] => ""
  | [a] => a
  | items =>
    ", ".intercalate items.dropLast ++ " or " ++ items.getLastD ""

/-- Returns the text of `source` covered by `sp`, or `""` when `source` is empty. -/
def spanText (source : String) (sp : Span) : String :=
  if source.isEmpty then "" else String.Pos.Raw.extract source sp.startPos sp.endPos

/-- Returns the description of the offending token: its display name, followed by its
    source text in backquotes when that text is not empty and the display name is not
    already that text in backquotes (`` identifier `foo` ``, `` `}` ``, `end of input`). -/
def ParseError.found (e : ParseError) (fmt : ErrorFormat) (source : String) : String :=
  let name := fmt.displayName e.lookahead
  let text := match e.span with
    | some sp => spanText source sp
    | none => ""
  if text.isEmpty || name == "`" ++ text ++ "`" then name
  else s!"{name} `{text}`"

/-- Returns the location of the error: `line:col` of the offending token's span in
    `source` when both are known, otherwise `token N` with `N` the token position. -/
def ParseError.location (e : ParseError) (source : String) : String :=
  match e.span with
  | some sp =>
    if source.isEmpty then s!"token {e.position}"
    else let (line, col) := sp.lineCol source; s!"{line}:{col}"
  | none => s!"token {e.position}"

/-- A piece of a message template: literal text, or a placeholder with its name (the digits
    of `$0`, `$1`, …, or the name of `$name`, a letter followed by letters, digits and `_`). -/
inductive TemplatePiece where
  | text (s : String)
  | placeholder (name : String)

/-- Splits a message template into literal text and placeholders. `$$` is the text `$`, and
    so is a `$` that is not followed by a letter, a digit or `$`. -/
def templatePieces (template : String) : List TemplatePiece :=
  let isNameChar (c : Char) : Bool := c.isAlphanum || c == '_'
  -- `fuel` bounds the number of calls; each call consumes at least one character.
  let rec go : Nat → List Char → List TemplatePiece → List TemplatePiece
    | 0, _, acc => acc.reverse
    | _, [], acc => acc.reverse
    | fuel + 1, '$' :: '$' :: rest, acc => go fuel rest (.text "$" :: acc)
    | fuel + 1, '$' :: c :: rest, acc =>
      if c.isDigit || c.isAlpha then
        let name := (c :: rest).takeWhile (if c.isDigit then Char.isDigit else isNameChar)
        go fuel ((c :: rest).drop name.length) (.placeholder (String.ofList name) :: acc)
      else go fuel (c :: rest) (.text "$" :: acc)
    | fuel + 1, c :: rest, acc => go fuel rest (.text (String.singleton c) :: acc)
  go template.length template.toList []

/-- Expands the placeholders of a message template. `$0`, `$1`, … are the source text of
    the cells of `e.stack`, counted from the top (empty for a cell beyond the stack, or when
    `source` is empty); `$found` is `e.found`; `$expected` is the expected list joined by
    `joinOr`; `$$` is `$`. A `$` that is not followed by a letter, a digit or `$`, and a
    `$name` with any other name, are copied unchanged. -/
def ParseError.expandTemplate (e : ParseError) (fmt : ErrorFormat) (source template : String) :
    String :=
  String.join <| (templatePieces template).map fun
    | .text t => t
    | .placeholder p =>
      match p.toNat? with
      | some i => match e.stack[i]? with
        | some (_, sp) => spanText source sp
        | none => ""
      | none =>
        if p == "found" then e.found fmt source
        else if p == "expected" then joinOr (fmt.expectedItems e.expected)
        else "$" ++ p

/-- Selects the lines of the message template `template` for `e`. A line `$if T text`,
    where `T` is a terminal index in decimal, is replaced by `text` when `T` is one of the
    expected terminals of `e`, and is dropped otherwise. Every other line is kept. -/
def ParseError.selectLines (e : ParseError) (template : String) : String :=
  let keep (line : String) : Option String :=
    if line.startsWith "$if " then
      let rest := (line.drop 4).toString
      let digits := rest.toList.takeWhile Char.isDigit
      let after := (rest.drop digits.length).toString
      if digits.isEmpty || !after.startsWith " " then some line
      else if e.expected.contains (String.ofList digits).toNat! then some (after.drop 1).toString
      else none
    else some line
  "\n".intercalate ((template.splitOn "\n").filterMap keep)

/-- Renders a syntax error. When `messages e.shiftState` is a template, the text is
    `LOC: syntax error: MESSAGE`, where MESSAGE is the template with its lines selected by
    `selectLines` and its placeholders expanded (`expandTemplate`); otherwise it is `LOC: syntax error: unexpected FOUND; expected LIST`,
    without `; expected LIST` when nothing is expected. LOC is `e.location source`, FOUND is
    `e.found fmt source`, and LIST is the expected items of `fmt` joined by `joinOr`. -/
def ParseError.render (e : ParseError) (fmt : ErrorFormat) (source : String)
    (messages : Nat → Option String := fmt.message) : String :=
  let loc := e.location source
  match messages e.shiftState with
  | some msg => s!"{loc}: syntax error: {e.expandTemplate fmt source (e.selectLines msg)}"
  | none =>
    let items := fmt.expectedItems e.expected
    let found := e.found fmt source
    if items.isEmpty then s!"{loc}: syntax error: unexpected {found}"
    else s!"{loc}: syntax error: unexpected {found}; expected {joinOr items}"

/-- Builds the `ErrorFormat` whose display names are `terminalName t` for the terminals
    of `e` (its lookahead and its expected terminals), with no messages and no groups. -/
def ErrorFormat.ofTerminalName (e : ParseError) (terminalName : Nat → String) : ErrorFormat :=
  let top := (e.lookahead :: e.expected).foldl max 0
  { display := (Array.range (top + 1)).map terminalName }

/-- Renders a parse error with `render`, with the span `span`, the display names
    `terminalName`, and the custom messages `stateMessage` keyed by `shiftState`. The
    location is `line:col` when `span` and a non-empty `source` are known, otherwise the
    token index (`token N`). -/
def ParseError.formatWithSource (e : ParseError) (span : Option Span) (source : String)
    (terminalName : Nat → String)
    (stateMessage : Nat → Option String := fun _ => none) : String :=
  let e := { e with span }
  e.render (ErrorFormat.ofTerminalName e terminalName) source stateMessage

/-- Renders a parse error with `render` and no source, so the location is the token index.
    `terminalName` names a terminal index; `stateMessage` supplies custom messages keyed by
    `shiftState`. -/
def ParseError.format (e : ParseError) (terminalName : Nat → String)
    (stateMessage : Nat → Option String := fun _ => none) : String :=
  e.render (ErrorFormat.ofTerminalName e terminalName) "" stateMessage

/-! ### Consistency with the executable engine

The diagnostic runner reuses `step`, so its result agrees with `Runtime.Exec.run`
by construction. We make that precise: erasing the extra remaining-input payload
turns `parseFixD` back into `parseFix`, hence `runD` agrees with `run`. This
guarantees a syntax error is reported exactly when `run` rejects. -/

theorem parseFixD_toResult (tbl : ExecTable V) :
    ∀ (stk : Stack V) (input : List (Nat × V)) (logN : Nat),
      Sum.map Prod.fst id (parseFixD tbl stk input logN)
        = parseFix tbl stk input logN := by
  intro stk input logN
  induction logN generalizing stk input with
  | zero =>
    simp only [parseFixD, parseFix]
    cases step tbl stk input <;> rfl
  | succ n ih =>
    have hEq := ih stk input
    cases hD : parseFixD tbl stk input n with
    | inl r =>
      have hF : parseFix tbl stk input n = .inl r.1 := by
        rw [← hEq, hD]; rfl
      simp only [parseFixD, parseFix, hD, hF]
      rfl
    | inr p =>
      have hF : parseFix tbl stk input n = .inr p := by
        rw [← hEq, hD]; rfl
      simp only [parseFixD, parseFix, hD, hF]
      exact ih p.1 p.2

/-- The result component of `runD` is exactly `Runtime.Exec.run`. -/
theorem runD_fst_eq_run (tbl : ExecTable V) (input : List (Nat × V)) (logN : Nat) :
    (runD tbl input logN).1 = run tbl input logN := by
  have h := parseFixD_toResult tbl [] input logN
  unfold runD run
  cases hD : parseFixD tbl [] input logN with
  | inl r =>
    have : parseFix tbl [] input logN = .inl r.1 := by rw [← h, hD]; rfl
    rw [this]
  | inr p =>
    have : parseFix tbl [] input logN = .inr p := by rw [← h, hD]; rfl
    rw [this]

/-- For every span projection `spanOf`, `diagnose` classifies accept/reject/timeout
    exactly as the executable `run`: it yields `.ok`/`.error`/`.timeout`/`.internal` iff `run` yields
    `.ok`/`.reject`/`.timeout`/`.err`. In particular a `ParseError` is produced
    precisely when `run` rejects. -/
theorem diagnose_run_agrees (tbl : ExecTable V) (numTerminals : Nat)
    (input : List (Nat × V)) (logN : Nat) :
    ∀ spanOf : V → Option Span,
    (match diagnose tbl numTerminals input logN spanOf with
      | .ok _ => 0 | .error _ => 1 | .timeout => 2 | .internal _ => 3)
      = (match run tbl input logN with
          | .ok _ => 0 | .reject _ _ => 1 | .timeout => 2 | .err _ => 3) := by
  intro spanOf
  have h := runD_fst_eq_run tbl input logN
  unfold diagnose
  cases hD : runD tbl input logN with
  | mk r rem =>
    have hr : r = run tbl input logN := by
      have hh := runD_fst_eq_run tbl input logN
      rw [hD] at hh
      exact hh
    rw [← hr]
    cases r <;> rfl

end Runtime.Exec
