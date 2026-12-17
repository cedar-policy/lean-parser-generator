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
This module implements diagnostics for language servers, so that editing a `.lig`
file reports precise errors.

See also `LeanParserGenerator/LSP/Server.lean` for the server implementation.
The functionality in this module is independent of the LSP details, so it can be
unit-tested without any LSP plumbing:

    collectDiagnostics : String → Array LigDiagnostic

One difference from the code generation path is that this module uses the
untrusted parser (`Frontend.parseLig`). It allows more flexible error reporting
for rejected inputs. As the error reporting in LPG improves, we may switch to the
generated verified parser everywhere; maintaining the untrusted parser is
cumbersome.

Every diagnostic carries a half-open byte range into the
source, a severity, and a human-readable message. Byte ranges are derived from
the source `Span`s that the frontend already threads through `Surface`, or, for
scanner errors, from the `… at byte N` offset embedded in the parser's message.

The server layer converts byte ranges to LSP line/character positions with
`byteToLineCol` below (UTF-16 code units, per the LSP specification).
-/
public import LeanParserGenerator.Frontend.File
public import LeanParserGenerator.Frontend.Extend
public import LeanParserGenerator.Emit.Codegen
public import LeanParserGenerator.Emit.CodegenLexer
public import LeanParserGenerator.Lexer.DFA


@[expose] public section

namespace Frontend

/-- Severity of a `.lig` diagnostic. Mirrors the LSP severities the server
    emits; kept independent of `Lean.Lsp` so the engine stays pure and testable. -/
inductive DiagSeverity where
  | error
  | warning
  | information
  deriving Repr, DecidableEq, Inhabited

/-- A single diagnostic over a half-open byte range `[startByte, endByte)` of the
    `.lig` source. -/
structure LigDiagnostic where
  startByte : Nat
  endByte : Nat
  severity : DiagSeverity
  message : String
  deriving Repr, Inhabited

namespace LigDiagnostic

/-- Build a diagnostic from a source `Span`. -/
def ofSpan (sp : Span) (severity : DiagSeverity) (message : String) : LigDiagnostic :=
  { startByte := sp.startPos.byteIdx, endByte := sp.endPos.byteIdx, severity, message }

end LigDiagnostic

/-! ### Byte-offset → LSP position conversion -/

/-- The UTF-16 code-unit width of a character: astral-plane code points
    (`> 0xFFFF`) occupy a surrogate pair. -/
def utf16Width (c : Char) : Nat :=
  if c.val.toNat ≥ 0x10000 then 2 else 1

/-- Convert a byte offset into a zero-based `(line, character)` position, where
    `character` is measured in UTF-16 code units as the LSP specification
    requires. Offsets past the end clamp to the final position. -/
def byteToLineCol (text : String) (target : Nat) : Nat × Nat := Id.run do
  let mut line := 0
  let mut col := 0
  let mut b := 0
  for c in text.toList do
    if b ≥ target then
      return (line, col)
    if c == '\n' then
      line := line + 1
      col := 0
    else
      col := col + utf16Width c
    b := b + (String.singleton c).utf8ByteSize
  return (line, col)

/-! ### Scanner-error offset extraction -/

/-- Parse the leading run of decimal digits of a string, if any. -/
def leadingNat? (s : String) : Option Nat :=
  let digits := s.takeWhile Char.isDigit
  if digits.isEmpty then none else digits.toNat?

/-- The frontend's scanner errors embed a byte offset as `… at byte N`. Recover
    that offset so the diagnostic can be placed precisely. Returns `none` for
    structural errors that carry no offset (e.g. a missing `%%`). -/
def extractByteOffset (msg : String) : Option Nat :=
  let parts := msg.splitOn "byte "
  match parts.reverse with
  | tail :: _ :: _ => leadingNat? tail
  | _ => none

/-! ### Lexer rule checks -/

/-- Does the class match no character? A positive class is empty when every range is
    reversed. A negated class is empty when its valid ranges cover every code point. -/
def classIsEmpty (k : Lexer.CharClass) : Bool :=
  let valid := k.rs.filter (fun r => r.1 ≤ r.2)
  if !k.neg then valid.isEmpty
  else
    -- Walk the ranges in order of their lower bound and track the first code point
    -- that is not yet covered.
    let sorted := valid.toArray.qsort (fun a b => a.1 < b.1)
    let next := sorted.foldl (fun next r => if r.1 ≤ next then max next (r.2 + 1) else next) 0
    next > Lexer.DFA.maxCodePoint

/-- Does the regex match no string at all? -/
def regexIsEmptyLang : Lexer.Regex → Bool
  | .never => true
  | .epsilon => false
  | .cls k => classIsEmpty k
  | .cat a b => regexIsEmptyLang a || regexIsEmptyLang b
  | .alt a b => regexIsEmptyLang a && regexIsEmptyLang b
  | .star _ => false

/-- Does the regex match at most the empty string? -/
def regexAtMostEmpty : Lexer.Regex → Bool
  | .never => true
  | .epsilon => true
  | .cls k => classIsEmpty k
  | .cat a b => (regexAtMostEmpty a && regexAtMostEmpty b) || regexIsEmptyLang a || regexIsEmptyLang b
  | .alt a b => regexAtMostEmpty a && regexAtMostEmpty b
  | .star r => regexAtMostEmpty r

/-- Does the regex match the empty string and nothing else? -/
def regexOnlyEmpty (r : Lexer.Regex) : Bool :=
  Lexer.Regex.nullable r && regexAtMostEmpty r

/-- The checks on the `%lexer` block that need no DFA:
    * a rule that enters a mode that is not defined is an error;
    * a rule whose pattern matches nothing is an error;
    * a rule that matches only the empty string is a warning: it never has an effect;
    * a rule that matches the empty string is a warning, because the lexer never emits
      a token for an empty match (a zero-length longest match is a lexing error). -/
def lexerRuleDiagnostics (s : Surface) : Array LigDiagnostic := Id.run do
  let some spec := s.lexer | return #[]
  let mut ds : Array LigDiagnostic := #[]
  let modeNames := (spec.modes.map (·.name)).toList
  for mode in spec.modes do
    for r in mode.rules do
      if let .push m := r.trans then
        unless modeNames.contains m do
          ds := ds.push (LigDiagnostic.ofSpan r.span .error
            s!"this lexer rule enters the mode `{m}`, which is not defined.{didYouMean m modeNames id} The modes are {", ".intercalate modeNames}")
      if regexIsEmptyLang r.regex then
        ds := ds.push (LigDiagnostic.ofSpan r.span .error
          "this lexer rule can never match: its pattern matches no string")
      else if regexOnlyEmpty r.regex then
        ds := ds.push (LigDiagnostic.ofSpan r.span .warning
          "this lexer rule matches only the empty string, so it never has an effect: the lexer never emits a token for an empty match")
      else if Lexer.Regex.nullable r.regex then
        ds := ds.push (LigDiagnostic.ofSpan r.span .warning
          "this lexer rule matches the empty string. The lexer never emits a token for an empty match, so only the non-empty strings it matches have an effect")
  return ds

/-- Lexer rules that can never win. Rule `i` of a mode wins in a DFA state when it is
    the lowest-numbered rule that accepts there, so a rule that wins in no state other
    than the start state matches only strings that an earlier rule matches too. A
    common cause is a keyword rule placed after the identifier rule. -/
def deadLexerRuleDiagnostics (s : Surface) : Array LigDiagnostic := Id.run do
  let some spec := s.lexer | return #[]
  let mut ds : Array LigDiagnostic := #[]
  for mode in spec.modes do
    let regexes := mode.rules.map (·.regex)
    -- A rule with an empty language is already reported as an error.
    if regexes.any regexIsEmptyLang then continue
    let some dfa := Lexer.DFA.build? regexes | continue
    let mut wins : Array Bool := Array.replicate mode.rules.size false
    for h : i in [1:dfa.states.size] do
      if let some k := dfa.states[i].accept then
        wins := wins.set! k true
    for h : k in [0:mode.rules.size] do
      let r := mode.rules[k]
      -- A rule that matches only the empty string is reported by `lexerRuleDiagnostics`.
      if !wins[k]! && !regexOnlyEmpty r.regex then
        -- The first earlier rule that shadows this one on its own, if there is one.
        let shadow? := (List.range k).find? fun j =>
          match Lexer.DFA.build? #[regexes[j]!, r.regex] with
          | some d2 => (List.range d2.states.size).all fun i => i == 0 || d2.states[i]!.accept != some 1
          | none => false
        let which := match shadow? with
          | some j => match s.lineRef (mode.rules[j]!).span with
            | some l => s!"the earlier rule on {l}"
            | none => "an earlier rule of the same mode"
          | none => "earlier rules of the same mode"
        ds := ds.push (LigDiagnostic.ofSpan r.span .warning
          s!"this lexer rule can never win: every string it matches is also matched by {which}, which is used instead. Move this rule before it")
  return ds

/-! ### Semantic checks over a parsed `Surface`

These reuse the spans the frontend already records, so a problem is highlighted
at the exact grammar symbol, token, or rule that caused it. -/

/-- Is `name` a declared token or a rule head (nonterminal)? -/
def knownSymbol (s : Surface) (name : String) : Bool :=
  (s.termIdx name).isSome || (s.ntIdx name).isSome

/-- Collect semantic diagnostics from a successfully parsed `Surface`. -/
def semanticDiagnostics (s : Surface) : Array LigDiagnostic := Id.run do
  let mut ds : Array LigDiagnostic := #[]

  -- Start symbol must be a rule head.
  if (s.ntIdx s.start).isNone then
    ds := ds.push (LigDiagnostic.ofSpan s.startSpan .error
      s!"start symbol `{s.start}` is not a rule head (no `{s.start} :: …` rule)")

  -- Duplicate `%token` declarations. The generated token type would get two
  -- constructors of the same name.
  let mut seenTok : Array String := #[]
  for t in s.tokens do
    if seenTok.contains t.name then
      ds := ds.push (LigDiagnostic.ofSpan t.span .error
        s!"token `{t.name}` is declared more than once")
    else
      seenTok := seenTok.push t.name

  -- A rule head that is also a token. Every reference to the name resolves to the token,
  -- so the rules of the nonterminal are never used.
  let mut reportedHead : Array String := #[]
  for r in s.rules do
    if let some t := s.tokens.find? (·.name == r.lhs) then
      unless reportedHead.contains r.lhs do
        reportedHead := reportedHead.push r.lhs
        let line := match s.lineRef t.span with
          | some l => s!" on {l}"
          | none => ""
        ds := ds.push (LigDiagnostic.ofSpan r.span .error
          s!"`{r.lhs}` is declared as a token{line} and is also a rule head; rename one of them")

  -- Conflicting result types for the same nonterminal across its rules. The parser
  -- would wrap the alternatives in different value constructors.
  let mut ntTy : Array (String × String) := #[]
  for r in s.rules do
    match ntTy.find? (·.1 == r.lhs) with
    | some (_, ty0) =>
      if ty0 != r.ty then
        ds := ds.push (LigDiagnostic.ofSpan r.span .error
          s!"nonterminal `{r.lhs}` is given two result types: `{ty0}` and `{r.ty}`. Give every rule for `{r.lhs}` the same type")
    | none => ntTy := ntTy.push (r.lhs, r.ty)

  -- Options that have no effect without a `%lexer` block.
  if s.lexer.isNone then
    for (nm, sp) in s.optionSpans do
      if nm == "parseStr" || nm == "roundtrip_lexer" then
        ds := ds.push (LigDiagnostic.ofSpan sp .warning
          s!"`%option {nm}` has no effect without a `%lexer` block, so it is ignored")

  -- Two alternatives of one rule with the same symbols. The parser gets a reduce/reduce
  -- conflict for each lookahead, which hides the cause.
  for r in s.rules do
    let mut seenAlts : Array String := #[]
    for alt in r.alts do
      let key := " ".intercalate (alt.elems.toList.map (·.sym))
      if seenAlts.contains key then
        let sp := match alt.elems[0]? with
          | some e => e.span
          | none => if alt.actionSpan == Span.dummy then r.span else alt.actionSpan
        let shown := if key.isEmpty then "the empty alternative" else s!"`{key}`"
        ds := ds.push (LigDiagnostic.ofSpan sp .warning
          s!"this alternative of `{r.lhs}` repeats an earlier one with the same symbols ({shown}). Remove one of them")
      else
        seenAlts := seenAlts.push key

  -- A binder name used twice in one alternative.
  for r in s.rules do
    for alt in r.alts do
      let mut seen : Array String := #[]
      for e in alt.elems do
        if let some b := e.binder then
          if seen.contains b then
            ds := ds.push (LigDiagnostic.ofSpan e.span .error
              s!"binder `{b}` is used more than once in this alternative of `{r.lhs}`")
          else
            seen := seen.push b

  -- Per-element checks: undefined symbols and misuse of the EOF token.
  for r in s.rules do
    for alt in r.alts do
      for e in alt.elems do
        if !knownSymbol s e.sym then
          let msg := match Frontend.Macros.parseApp? e.sym with
            | some app =>
              s!"unknown macro `{app.name}` in `{e.sym}`.{didYouMean app.name Frontend.Macros.macroNames id} The macros are {", ".intercalate Frontend.Macros.macroNames}"
            | none =>
              let known := (s.tokens.map (·.name)).toList ++ (s.rules.map (·.lhs)).toList
              s!"symbol `{e.sym}` in rule `{r.lhs}` is neither a declared token nor a nonterminal.{didYouMean e.sym known id}"
          ds := ds.push (LigDiagnostic.ofSpan e.span .error msg)
        else if e.sym == s.eof then
          ds := ds.push (LigDiagnostic.ofSpan e.span .error
            s!"the end-of-input token `{e.sym}` must not appear inside a production")

  -- Nonterminals and tokens that no production uses (the start symbol and the
  -- `%eof` token aside). The parser never reaches such a nonterminal, and it rejects
  -- every input that contains such a token.
  let mut used : Array String := #[]
  for r in s.rules do
    for alt in r.alts do
      for e in alt.elems do
        unless used.contains e.sym do used := used.push e.sym
  -- When the grammar has an error, a typo in a symbol also makes its target look unused,
  -- so these warnings are left out until the errors are fixed.
  let hasError := ds.any (fun d => d.severity == .error)
  for r in s.rules do
    if !hasError && r.lhs != s.start && !s.replacedStarts.contains r.lhs && !used.contains r.lhs then
      -- Only report the first defining rule of the nonterminal.
      if (s.rules.find? (·.lhs == r.lhs)).map (·.span) == some r.span then
        ds := ds.push (LigDiagnostic.ofSpan r.span .warning
          s!"nonterminal `{r.lhs}` is never used: no production refers to it and it is not the start symbol, so the parser never reaches it")
  -- Without a `%lexer` block the lexer is hand-written, so the generator cannot know
  -- which tokens it emits and the unused-token warning is skipped.
  let mut reportedTok : Array String := #[]
  for t in s.tokens do
    if s.lexer.isSome && !hasError && t.name != s.eof && !used.contains t.name && !reportedTok.contains t.name then
      reportedTok := reportedTok.push t.name
      ds := ds.push (LigDiagnostic.ofSpan t.span .warning
        s!"token `{t.name}` is never used: no production refers to it, so the parser rejects every input that contains it")
  -- With a `%lexer` block: a token that a production uses and that no lexer action
  -- mentions. The check is textual, so the warning can be wrong when a helper function
  -- builds the token.
  if let some spec := s.lexer then
    let texts := (spec.modes.toList.flatMap (fun m => m.rules.toList.filterMap (·.emit)))
      ++ spec.eof.toList ++ [s.lexerHeader]
    let words := texts.flatMap (fun t =>
      (t.split (fun ch => !(Cursor.isIdentCont ch))).toList.map (·.toString))
    let mut reportedLex : Array String := #[]
    for t in s.tokens do
      if !hasError && t.name != s.eof && used.contains t.name && !words.contains t.name
          && !reportedLex.contains t.name then
        reportedLex := reportedLex.push t.name
        ds := ds.push (LigDiagnostic.ofSpan t.span .warning
          s!"token `{t.name}` is used by the grammar, but no lexer action or `%lexerheader` mentions it, so the lexer never produces it and no input can match the productions that use it")
  -- The theorems `lexes_eof_last`, `word_eq_of_lexes` and `parseStr_sound_exact` are emitted
  -- only when the `eof` rule is written as the `%eof` constructor itself (`Tok.EOF` or
  -- `.EOF`). The check is textual, so an action that builds the token through a helper
  -- function silently loses them unless the user is told.
  if let some spec := s.lexer then
    if let some action := spec.eof then
      if !hasError && (Emit.eofCtor s).isSome && !Emit.isEofAction s.tokenType s.eof action then
        ds := ds.push (LigDiagnostic.ofSpan s.eofSpan .warning
          s!"the `eof` rule of the `%lexer` block is `{action.trimAscii.toString}`, not the constructor `{s.tokenType}.{s.eof}`, so `lexes_eof_last`, `word_eq_of_lexes` and `parseStr_sound_exact` are not generated. Write the rule as `eof => \{ {s.tokenType}.{s.eof} }` to get them")
  return ds ++ lexerRuleDiagnostics s ++ deadLexerRuleDiagnostics s

/-! ### Top-level entry point -/

/-- A file of the `%extends` chain of a document, as the language server found it: its path
    and its text, or the reason it could not be read. -/
structure BaseFile where
  path : String
  text : Except String String

/-- The byte range of the first line that holds `%extends`, or `(0, 0)` when there is none.
    A problem in a base file is shown there, because the document is the only file that the
    diagnostics belong to. -/
def extendsLineRange (input : String) : Nat × Nat := Id.run do
  let mut start := 0
  for line in input.splitOn "\n" do
    let len := line.utf8ByteSize
    if (line.trimAscii.toString).startsWith "%extends" then return (start, start + len)
    start := start + len + 1
  return (0, 0)

/-- Move a diagnostic that is in another file of the chain to the `%extends` line of the
    document, and start its message with the file, line and column. -/
def relocateDiagnostic (surface : Surface) (input : String) (d : LigDiagnostic) : LigDiagnostic :=
  match surface.originAt? d.startByte with
  | some o =>
    if o.offset == 0 then d
    else
      let (line, col) := byteToLineCol o.text (d.startByte - o.offset)
      let (s, e) := extendsLineRange input
      { d with startByte := s, endByte := e, message := s!"{o.path}:{line + 1}:{col + 1}: {d.message}" }
  | none => d

/-- Run the checks on a grammar whose `origin` is set. Shared by `collectDiagnostics` and
    `collectDiagnosticsWith`. -/
def diagnoseSurface (input : String) (surface0 : Surface) : Array LigDiagnostic :=
  Id.run do
    -- Expand parameterized-rule macros first, so the semantic checks (undefined
    -- symbols, unused nonterminals, LR conflicts) run on the same grammar the
    -- generator sees. Otherwise a `list(x)` element would be falsely reported as an
    -- undefined symbol.
    let surface ← match Frontend.Macros.expandMacros surface0 with
      | .error msg =>
          let off := (extractByteOffset msg).getD 0
          let msg := match msg.splitOn " at byte " with
            | m :: _ :: _ => m
            | _ => msg
          return #[relocateDiagnostic surface0 input
            { startByte := off, endByte := off, severity := .error, message := s!"macro expansion error: {msg}" }]
      | .ok s => pure s
    let mut ds := semanticDiagnostics surface
    -- Only attempt Pager construction when symbols resolve; otherwise
    -- `prepareGrammar` would just re-report the symbol error without a span.
    let hasSymbolError := ds.any (fun d => d.severity == .error)
    unless hasSymbolError do
      match Emit.prepareGrammar surface with
      | .error msg =>
        ds := ds.push { startByte := 0, endByte := 0, severity := .error, message := msg }
      | .ok prepared =>
        for conflict in prepared.tables.conflicts do
          let (sp, msg) := Emit.conflictReport surface prepared conflict
          ds := ds.push (LigDiagnostic.ofSpan sp .warning s!"LR(1) conflict: {msg}")
    return ds.map (relocateDiagnostic surface input)

/-- A parse or merge error as a diagnostic on `input`, at the offset it carries. -/
def errorDiagnostic (input msg : String) : LigDiagnostic :=
  let off := (extractByteOffset msg).getD 0
  -- Highlight from the offset to the end of its line (byte-accurate).
  let endByte : Nat := Id.run do
    let mut b := 0
    let mut endB := off
    let mut started := false
    for c in input.toList do
      if b ≥ off then started := true
      if started then
        if c == '\n' then return endB
        endB := endB + (String.singleton c).utf8ByteSize
      b := b + (String.singleton c).utf8ByteSize
    return endB
  { startByte := off, endByte := max (off + 1) (min endByte input.utf8ByteSize),
    severity := .error, message := msg }

/-- The merged grammar of a document and the files it extends. `bases` is the `%extends` chain,
    nearest base first, as the server read it. The error is a diagnostic for the document. -/
def mergeChain (input ownPath : String) (surface0 : Surface) (bases : List BaseFile) :
    Except LigDiagnostic Surface := do
  let (es, ee) := extendsLineRange input
  let atExtends (msg : String) : LigDiagnostic :=
    { startByte := es, endByte := ee, severity := .error, message := msg }
  -- Parse the bases, farthest first.
  let mut acc : Option Surface := none
  for b in bases.reverse do
    let text ← match b.text with
      | .ok t => pure t
      | .error e => throw (atExtends s!"cannot read the base `{b.path}`: {e}")
    let parsed ← match parseLig text with
      | .ok sf => pure { sf with origin := some { path := b.path, text } }
      | .error e =>
        let (line, col) := byteToLineCol text ((extractByteOffset e).getD 0)
        throw (atExtends s!"{b.path}:{line + 1}:{col + 1}: {e}")
    match acc with
    | none => acc := some parsed
    | some base =>
      match extendSurface base parsed with
      | .ok m => acc := some m
      | .error e => throw (atExtends s!"{b.path}: extension error: {e}")
  let own := { surface0 with origin := some { path := ownPath, text := input } }
  match acc with
  | none => throw (atExtends "the base of this grammar was not read")
  | some base =>
    match extendSurface base own with
    | .ok m => return m
    | .error e => throw (errorDiagnostic input s!"extension error: {e}")

/-- Analyze a `.lig` document and return all diagnostics.

1. Run the frontend parser. A parse failure yields a single error diagnostic,
   located at the embedded `at byte N` offset when present.
2. On a successful parse, run the semantic checks above.
3. If the grammar is free of symbol errors, run grammar preparation / Pager
   construction and surface any LR(1) conflicts as warnings.

`bases` is the chain of files that the document extends (`%extends`), nearest base first,
read by the caller; `ownPath` names the document in messages. The checks then run on the
merged grammar. A diagnostic about an item of a base file is shown on the `%extends` line,
with the base file, line and column at the start of its message. Without `bases`, a
document with `%extends` is checked for syntax only. -/
def collectDiagnosticsWith (input : String) (ownPath : String := "") (bases : List BaseFile := []) :
    Array LigDiagnostic :=
  match parseLig input with
  | .error msg => #[errorDiagnostic input msg]
  | .ok surface0 =>
    if surface0.extendsPath.isSome then
      if bases.isEmpty then
        -- The server reads one file. An extension needs its base to resolve symbols, so
        -- only its syntax is checked here.
        #[LigDiagnostic.ofSpan Span.dummy .warning
          "this grammar has `%extends`: the base file was not read, so only the syntax of this file is checked. Run `leanparsergenerator --print-grammar bnf` to check the merged grammar"]
      else
        match mergeChain input ownPath surface0 bases with
        | .error d => #[d]
        | .ok merged => diagnoseSurface input merged
    else
      diagnoseSurface input { surface0 with origin := some { path := "", text := input } }

/-- `collectDiagnosticsWith` for a document that extends nothing, or that is checked alone. -/
def collectDiagnostics (input : String) : Array LigDiagnostic :=
  collectDiagnosticsWith input

end Frontend
