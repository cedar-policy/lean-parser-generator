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
* `ParseError` — state, offending terminal, token position, and expected set.
* `diagnose` — run the parser and, on rejection, produce a `ParseError`.
* `ParseError.format` — a human-readable message, with an optional
  `state → message` override (the analog of a compiled `.messages` file).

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

/-- The expected terminals at a rejection in state `s` after `position` tokens, when the
    rejecting step was handed the stack `stk`. The default reductions that ran after the
    last shift may have moved the parser to a state that accepts fewer terminals than the
    one right after that shift (a state that shifts `TIMES` but reduces by default on
    everything else reduces `term` to `expr` before it sees a `)`, and `expr` accepts no
    `TIMES`). So the set is computed from the stack right after the last shift, over all
    terminals. When that stack cannot be recovered, it is `expectedAt` for `s` filtered by
    `canShiftAfter` from `stk`. -/
def rejectExpected (tbl : ExecTable V) (numTerminals : Nat) (input : List (Nat × V))
    (logNSteps position : Nat) (stk : Stack V) (s : Nat) : List Nat :=
  if position == 0 then expectedFrom tbl numTerminals []
  else
    match stackAfterShifts tbl input.length position [] input (2 ^ (logNSteps + 1)) with
    | some stk0 => expectedFrom tbl numTerminals stk0
    | none =>
      let states := stk.map (·.1)
      let fuel := 4 * (states.length + tbl.numStates + 1)
      (expectedAt tbl numTerminals s).filter (canShiftAfter tbl states · fuel)

/-- Diagnose a parse: on rejection, compute the offending position and the set of
    expected terminals. `numTerminals` is the width of the action table (the
    augmented terminal count). -/
def diagnose (tbl : ExecTable V) (numTerminals : Nat) (input : List (Nat × V))
    (logNSteps : Nat := 20) : Diagnostic V :=
  let origLen := input.length
  match runD tbl input logNSteps with
  | (.ok v, _) => .ok v
  | (.reject s t, rem, stk) =>
    .error { state := s, lookahead := t, position := origLen - rem.length,
             expected := rejectExpected tbl numTerminals input logNSteps
               (origLen - rem.length) stk s }
  | (.timeout, _) => .timeout
  | (.err e, _) => .internal e

/-! ### Span-aware diagnosis

The generated executable engine runs at `V = NodeSpan × V'` (a stack value carries its
source span and an emptiness flag). `spanOf` projects the span out of an engine value, so a rejection
can report *where* in the source the offending token is, not just its token index.
For a bare engine (no spans) pass `fun _ => none`. -/

/-- The offending token's source span, if the error is at a real token (not EOF).
    `rem` is the remaining input at the rejection point; its head is the offending
    token, whose engine value carries the span via `spanOf`. -/
def offendingSpan (spanOf : V → Option Span) (rem : List (Nat × V)) : Option Span :=
  match rem with
  | (_, v) :: _ => spanOf v
  | [] => none

/-- Like `diagnose`, but also recovers the offending token's `Span` (via `spanOf`)
    so the error can be rendered as `line:col` against the source. Classification
    is identical to `diagnose`/`run`. -/
def diagnoseSpanned (tbl : ExecTable V) (numTerminals : Nat) (spanOf : V → Option Span)
    (input : List (Nat × V)) (logNSteps : Nat := 20) :
    Diagnostic V × Option Span :=
  let origLen := input.length
  match runD tbl input logNSteps with
  | (.ok v, _) => (.ok v, none)
  | (.reject s t, rem, stk) =>
    (.error { state := s, lookahead := t, position := origLen - rem.length,
              expected := rejectExpected tbl numTerminals input logNSteps
                (origLen - rem.length) stk s },
     offendingSpan spanOf rem)
  | (.timeout, _) => (.timeout, none)
  | (.err e, _) => (.internal e, none)

/-- Render a parse error as `line:col: unexpected TOKEN; expected …`, computing
    line:col from the offending token's span against the original `source`. When
    the error is at EOF (no span), or `source` is empty, the location is the token
    index (`token N`). Unverified. -/
def ParseError.formatWithSource (e : ParseError) (span : Option Span) (source : String)
    (terminalName : Nat → String)
    (stateMessage : Nat → Option String := fun _ => none) : String :=
  match stateMessage e.state with
  | some msg => msg
  | none =>
    let expected := e.expected.map terminalName
    let expectedStr :=
      if expected.isEmpty then ""
      else "; expected one of: " ++ ", ".intercalate expected
    let loc :=
      match span with
      | some sp =>
        if source.isEmpty then s!"token {e.position}"
        else let (line, col) := sp.lineCol source; s!"{line}:{col}"
      | none => s!"token {e.position}"
    s!"{loc}: unexpected {terminalName e.lookahead}{expectedStr} (in parser state {e.state})"

/-! ### Rendering -/

/-- A human-readable message for a `ParseError`. `terminalName` names a terminal
    index; `stateMessage` optionally supplies a custom, per-state message (the
    analog of a Menhir `.messages` entry / compiled `message : int → string`),
    which takes precedence over the auto-generated one. -/
def ParseError.format (e : ParseError) (terminalName : Nat → String)
    (stateMessage : Nat → Option String := fun _ => none) : String :=
  match stateMessage e.state with
  | some msg => msg
  | none =>
    let expected := e.expected.map terminalName
    let expectedStr :=
      if expected.isEmpty then ""
      else "; expected one of: " ++ ", ".intercalate expected
    s!"syntax error at token {e.position}: unexpected {terminalName e.lookahead}{expectedStr} (in parser state {e.state})"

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

/-- `diagnose` classifies accept/reject/timeout exactly as the executable `run`:
    it yields `.ok`/`.error`/`.timeout`/`.internal` iff `run` yields
    `.ok`/`.reject`/`.timeout`/`.err`. In particular a `ParseError` is produced
    precisely when `run` rejects. -/
theorem diagnose_run_agrees (tbl : ExecTable V) (numTerminals : Nat)
    (input : List (Nat × V)) (logN : Nat) :
    (match diagnose tbl numTerminals input logN with
      | .ok _ => 0 | .error _ => 1 | .timeout => 2 | .internal _ => 3)
      = (match run tbl input logN with
          | .ok _ => 0 | .reject _ _ => 1 | .timeout => 2 | .err _ => 3) := by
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
