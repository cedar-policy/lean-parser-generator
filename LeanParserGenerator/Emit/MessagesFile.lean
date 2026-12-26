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
The messages file of a grammar: its syntax, its parser, and its compiler into the
`Runtime.Exec.ErrorFormat` that the emitters write into the generated parsers.

A messages file is named by `%option messages <path>` in the `.lig`. It is line based:

* A line that starts with `#` is a comment. A line that starts with `##` is a generated
  comment: `--update-errors` rewrites it, and the compiler reads only its `## state N`
  form.
* `%name TOKEN text` sets the display name of a terminal to `text`; on the `%eof` token it
  sets the display name of the end of input.
* `%group nonterminal text` replaces, in an expected list, the terminals of FIRST of the
  nonterminal by `text`, when they are all expected. `%group { S1 S2 … } text` does the
  same for the union of the symbols `S1`, `S2`, …: a terminal stands for itself and a
  nonterminal for its FIRST set.
* An *entry* is one or more sentence lines `> T1 T2 …` (terminal names; the end of input
  is implicit after the last one, and the `%eof` token name may be written as the last
  word), interleaved with comments and blank lines, then the message: the following lines
  up to a blank line or the end of the file. The message
  `<YOUR SYNTAX ERROR MESSAGE HERE>` counts as no message. A message line
  `$if TERMINAL text` is a conditional line: the parser shows `text` only when `TERMINAL`
  is one of the expected terminals of the error.
* A *lex entry* has example lines `>> TEXT` instead of sentence lines: `TEXT` is an input
  (the rest of the line, without its leading and trailing blanks) that the lexer of the
  grammar rejects. Its message has no placeholder and no conditional line.

The compiler runs each sentence through `Runtime.Exec.diagnose` on the parse tables of the
generator (`execTableOf`), which hold the same actions as the tables of the generated
parsers. The state right after the last shift of the rejection is the *key* of the entry,
and the generated parser shows the entry's message for every syntax error with that key.

The compiler runs each example of a lex entry through `Lexer.tokenizeStr` on DFAs built from
the `%lexer` block (`compiledLexer`). The key of a lex error is the character at its
position, which is the first character of the token that cannot be read, or the end of the
input; the generated parser shows the entry's message for every lex error with the key of
the example.
-/
public import LeanParserGenerator.Emit.Codegen
public import LeanParserGenerator.Construct.Analysis
public import LeanParserGenerator.Runtime.Diagnostic
public import LeanParserGenerator.Lexer.Engine


@[expose] public section

namespace Emit

open Frontend

/-! ### Syntax -/

/-- A sentence line `> T1 T2 …` of a messages file. -/
structure MessageSentence where
  /-- The 1-based line of the sentence in the file. -/
  line : Nat
  /-- The terminal names of the sentence, in order. -/
  words : List String
  /-- The line and the state of the `## state N` comment that follows the sentence. -/
  stateComment : Option (Nat × Nat) := none
  /-- The user comment lines (starting with one `#`) that follow the sentence, verbatim. -/
  comments : Array String := #[]
  /-- The text of an example line `>> TEXT`, which makes the sentence an example of a lex
      error; `words` is then empty. -/
  lex : Option String := none
  deriving Repr, Inhabited

/-- An entry of a messages file: its sentences and its message. -/
structure MessageEntry where
  sentences : Array MessageSentence
  /-- The lines of the message, each with its 1-based line number. -/
  messageLines : Array (Nat × String)
  deriving Repr, Inhabited

/-- Returns the message of `e`, its lines joined by newlines. -/
def MessageEntry.message (e : MessageEntry) : String :=
  "\n".intercalate (e.messageLines.toList.map (·.2))

/-- The message that `--list-errors` writes for an entry to fill in. It counts as no
    message. -/
def messagePlaceholder : String := "<YOUR SYNTAX ERROR MESSAGE HERE>"

/-- One item of a messages file, in file order. Generated comments (`##`) outside an entry
    are not kept. -/
inductive MessagesItem where
  /-- `%name TOKEN text` at a line. -/
  | name (line : Nat) (token text : String)
  /-- `%group nonterminal text` at a line (`braced` is `false`, and `members` is the
      nonterminal), or `%group { S1 S2 … } text` (`braced` is `true`, and `members` are
      the symbols between the braces). -/
  | group (line : Nat) (members : List String) (braced : Bool) (text : String)
  /-- A user comment line outside an entry, verbatim. -/
  | comment (text : String)
  /-- A blank line outside an entry. -/
  | blank
  /-- An entry. -/
  | entry (e : MessageEntry)
  deriving Repr, Inhabited

/-- A parsed messages file. -/
structure MessagesFile where
  items : Array MessagesItem
  deriving Repr, Inhabited

/-- Returns the entries of `f` in file order. -/
def MessagesFile.entries (f : MessagesFile) : Array MessageEntry :=
  f.items.filterMap fun | .entry e => some e | _ => none

/-- Splits `s` at runs of spaces and tabs, dropping empty words. -/
def messageWords (s : String) : List String :=
  ((s.split (fun c => c == ' ' || c == '\t')).toList.map (·.toString)).filter (!·.isEmpty)

/-- Returns the state `N` of a generated comment line `## state N`, or `none`. -/
def messagesStateComment (line : String) : Option Nat :=
  match messageWords ((line.drop 2).toString) with
  | ["state", n] => n.toNat?
  | _ => none

/-- Parses a directive line `%name TOKEN text`, `%group nonterminal text` or
    `%group { S1 S2 … } text` at line `ln`. The error is the line and the reason: an
    unknown directive, a missing symbol or text, a `{` without its `}`, or no symbol
    between the braces. -/
def parseMessagesDirective (ln : Nat) (line : String) : Except (Nat × String) MessagesItem := do
  let body := (line.drop 1).toString
  let kw := String.ofList (body.toList.takeWhile (fun c => c != ' ' && c != '\t'))
  let rest := (body.drop kw.length).toString.trimAscii.toString
  let usage := if kw == "name" then "`%name TOKEN text`"
    else "`%group nonterminal text` or `%group { SYMBOL … } text`"
  if kw != "name" && kw != "group" then
    throw (ln, s!"unknown directive `%{kw}`; the directives are `%name` and `%group`")
  if kw == "group" && rest.startsWith "{" then
    let inner := String.ofList ((rest.drop 1).toString.toList.takeWhile (· != '}'))
    let after := ((rest.drop 1).toString.drop inner.length).toString
    unless after.startsWith "}" do
      throw (ln, s!"the `\{` of `%group` has no `}`, as in {usage}")
    let members := messageWords inner
    let text := (after.drop 1).toString.trimAscii.toString
    if members.isEmpty then
      throw (ln, s!"`%group \{ … }` needs at least one symbol between the braces, as in {usage}")
    if text.isEmpty then
      throw (ln, s!"`%group` needs a symbol and a text, as in {usage}")
    return .group ln members true text
  let arg := String.ofList (rest.toList.takeWhile (fun c => c != ' ' && c != '\t'))
  let text := (rest.drop arg.length).toString.trimAscii.toString
  if arg.isEmpty || text.isEmpty then
    throw (ln, s!"`%{kw}` needs a symbol and a text, as in {usage}")
  if kw == "name" then return .name ln arg text else return .group ln [arg] false text

/-- The state of `parseMessagesFile` between lines. -/
inductive MessagesParseMode where
  | top
  /-- In an entry, before its message. -/
  | sentences (ss : Array MessageSentence)
  /-- In the message of an entry. -/
  | message (ss : Array MessageSentence) (msg : Array (Nat × String))

/-- Parses the text of a messages file. The error is the 1-based line and the reason: an
    unknown directive, a directive without its symbol or text, a sentence line without a
    terminal, an example line without a text, a message line that follows no sentence
    line, or an entry without a message. -/
def parseMessagesFile (text : String) : Except (Nat × String) MessagesFile := do
  let lines := (text.splitOn "\n").map fun l =>
    if l.endsWith "\r" then (l.dropEnd 1).toString else l
  -- A final newline does not give a last, empty line.
  let lines := if lines.getLast? == some "" then lines.dropLast else lines
  let mut items : Array MessagesItem := #[]
  let mut mode := MessagesParseMode.top
  let mut ln := 0
  for line in lines do
    ln := ln + 1
    let blank := line.trimAscii.isEmpty
    let sentence : Unit → Except (Nat × String) MessageSentence := fun _ =>
      if line.startsWith ">>" then
        let text := (line.drop 2).toString.trimAscii.toString
        if text.isEmpty then .error (ln, "an example line `>>` needs a text")
        else .ok { line := ln, words := [], lex := some text }
      else match messageWords ((line.drop 1).toString) with
      | [] => .error (ln, "a sentence line `>` needs at least one terminal")
      | ws => .ok { line := ln, words := ws }
    match mode with
    | .top =>
      if blank then items := items.push .blank
      else if line.startsWith "##" then pure ()
      else if line.startsWith "#" then items := items.push (.comment line)
      else if line.startsWith "%" then items := items.push (← parseMessagesDirective ln line)
      else if line.startsWith ">" then mode := .sentences #[← sentence ()]
      else throw (ln, "a message must follow at least one sentence line `> …`")
    | .sentences ss =>
      if blank then pure ()
      else if line.startsWith ">" then mode := .sentences (ss.push (← sentence ()))
      else if line.startsWith "##" then
        match messagesStateComment line, ss.back? with
        | some n, some last => mode := .sentences (ss.pop.push { last with stateComment := some (ln, n) })
        | _, _ => pure ()
      else if line.startsWith "#" then
        match ss.back? with
        | some last => mode := .sentences (ss.pop.push { last with comments := last.comments.push line })
        | none => pure ()
      else mode := .message ss #[(ln, line)]
    | .message ss msg =>
      if blank then
        items := items.push (.entry { sentences := ss, messageLines := msg }) |>.push .blank
        mode := .top
      else mode := .message ss (msg.push (ln, line))
  match mode with
  | .top => pure ()
  | .sentences ss =>
    throw ((ss[0]?.map (·.line)).getD ln, "the entry has no message after its sentences")
  | .message ss msg => items := items.push (.entry { sentences := ss, messageLines := msg })
  return { items }

/-! ### The parse tables as an engine table -/

/-- Returns the parse tables of `prepared` as an engine table over values of type `Unit`:
    the same actions, gotos, default reductions and production shapes that the generated
    parsers hold, with state 0 as the start state and the source grammar's terminal count
    as the end marker. A shift, reduce or error cell maps to the same engine action; the
    acceptance is the reduce of the augmented production, which has no goto. -/
def execTableOf (prepared : PreparedGrammar) : Runtime.Exec.ExecTable Unit :=
  let t := prepared.tables
  let g := prepared.augmented
  { numStates := t.numStates
    startState := 0
    eof := (prepared.source.numTerminals, ())
    action := fun s a => match (t.action.getD s #[]).getD a .error with
      | .shift j => .shift j
      | .reduce p => .reduce p
      | .error => .error
    goto := fun s n => (t.goto.getD s #[]).getD n none
    defaultReduce := fun s => t.defaultReduce.getD s none
    prodLhs := fun p => (g.prods.getD p default).lhs
    prodRhsLen := fun p => (g.prods.getD p default).rhs.length
    sem := fun _ _ _ => () }

/-! ### Sentences -/

/-- Maps the words of a sentence to terminal indices. The `%eof` token name is allowed only
    as the last word and is dropped; the second component is `true` when it was written.
    The error names an unknown terminal or a misplaced `%eof` name. -/
def sentenceTerminals (s : Surface) (ws : List String) : Except String (List Nat × Bool) := do
  let (ws, explicitEnd) :=
    if ws.getLast? == some s.eof then (ws.dropLast, true) else (ws, false)
  let ts ← ws.mapM fun w => do
    if w == s.eof then
      throw s!"`{w}` (the end of input) can only be the last word of a sentence"
    match s.termIdx w with
    | some t => pure t
    | none =>
      throw s!"unknown terminal `{w}`.{didYouMean w (s.tokens.toList.map (·.name)) id}"
  return (ts, explicitEnd)

/-- Runs the parser of `prepared` on the sentence `ws` followed by the end of input, and
    returns its syntax error. The error case is the reason the sentence is not a valid
    sentence: an unknown terminal, a misplaced `%eof` name, acceptance, running out of
    fuel, or a rejection before the last word of the sentence. When the `%eof` name is the
    last word, the rejection must be at the end of input; otherwise it must be at the last
    terminal or at the end of input. -/
def sentenceKey (s : Surface) (prepared : PreparedGrammar) (ws : List String) :
    Except String Runtime.Exec.ParseError := do
  let (ts, explicitEnd) ← sentenceTerminals s ws
  let input := ts.map (·, ())
  match Runtime.Exec.diagnose (execTableOf prepared) prepared.augmented.numTerminals input with
  | .ok _ => throw "the parser accepts this sentence; a sentence must end in a syntax error"
  | .timeout => throw "the parser runs out of fuel on this sentence"
  | .internal m => throw s!"internal parser error on this sentence: {m}"
  | .error e =>
    let last := if explicitEnd then ts.length else ts.length - 1
    if e.position < last then
      throw s!"the parser rejects this sentence at its word {e.position + 1} `{ws.getD e.position ""}`, before its last word"
    return e

/-! ### Lex errors -/

/-- Builds the lexer of the `%lexer` block of `s` over tokens of type `Unit`: one DFA per
    mode, built from the rules of the mode by `Lexer.DFA.build?WithVecs` as for the
    generated lexer module, and actions that emit nothing and move the mode stack as the
    rules do. The tokens do not decide where tokenization stops, so `Lexer.tokenizeStr` on
    this lexer stops where the generated lexer does. The error is a missing `%lexer` block, a DFA construction out
    of fuel, or a rule that enters an unknown mode. -/
def compiledLexer (s : Surface) : Except String (Lexer.Compiled Unit) := do
  let some spec := s.lexer | throw "the grammar has no `%lexer` block, so it has no lex errors"
  let modeIdx (m : String) : Option Nat := spec.modes.findIdx? (·.name == m)
  let mut dfas : Array Lexer.DFA := #[]
  let mut acts : Array (Array (String → Lexer.Act Unit)) := #[]
  for mode in spec.modes do
    let some (dfa, _) := Lexer.DFA.build?WithVecs (mode.rules.map (·.regex))
      | throw s!"the DFA construction for the lexer mode `{mode.name}` ran out of fuel"
    dfas := dfas.push dfa
    acts := acts.push (← mode.rules.mapM fun r => do
      let trans ← match r.trans with
        | .stay => pure Lexer.Trans.stay
        | .pop => pure Lexer.Trans.pop
        | .push m => match modeIdx m with
          | some i => pure (Lexer.Trans.push i)
          | none => throw s!"a lexer rule enters the unknown mode `{m}`"
      pure fun (_ : String) => ({ trans } : Lexer.Act Unit))
  return { dfas, acts, start := 0, eofToken := none }

/-- Returns the key of the lex error of the example `text`: the character at the position of
    the error, or `none` at the end of the input. The error case is an example that the
    lexer `lexer` reads without error. -/
def lexKey (lexer : Lexer.Compiled Unit) (text : String) : Except String (Option Char) :=
  match Lexer.tokenizeStr lexer text with
  | .ok _ => .error "the lexer reads this example without error; an example line `>>` must end in a lex error"
  | .error e => .ok (e.charAt? text)

/-- Returns the description of the lex-error key `c`: `the character 'c'`, with `c` written by
    `Lexer.escapeChar`, or `the end of the input`. -/
def lexKeyText : Option Char → String
  | some c => s!"the character '{Lexer.escapeChar c}'"
  | none => "the end of the input"

/-! ### Compilation -/

/-- The severity of a diagnostic on a messages file. -/
inductive MessageSeverity where
  | error
  | warning
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A diagnostic on a messages file: its 1-based line, its severity and its text. -/
structure MessageDiag where
  line : Nat
  severity : MessageSeverity
  text : String
  deriving Repr, BEq, Inhabited

/-- Builds a diagnostic at `line`. -/
def mkDiag (line : Nat) (severity : MessageSeverity) (text : String) : MessageDiag :=
  { line, severity, text }

/-- Compiles the `%name` and `%group` directives of `file`: the display names start from
    `derivedDisplayNames`, and each group holds, in index order and without duplicates, the
    terminals of its members: a terminal stands for itself (the `%eof` token name for the
    end marker), and a nonterminal for its FIRST set in the source grammar. The result has
    no message. The diagnostics are the errors for an unknown terminal, nonterminal or group
    member and for a second directive on the same symbol, and a warning for a group that
    never applies: a group without terminals, or a group that contains every terminal of a
    group before it (that group is tried first, and it applies whenever the later one would,
    so the later one always finds some of its terminals covered). -/
def compileDirectives (s : Surface) (prepared : PreparedGrammar) (file : MessagesFile) :
    Runtime.Exec.ErrorFormat × Array MessageDiag := Id.run do
  let eofIdx := prepared.source.numTerminals
  let mut display := derivedDisplayNames s eofIdx
  let mut groups : Array (String × Array Nat) := #[]
  -- The terminals of each group compiled so far, with its line.
  let mut groupLines : Array (Array Nat × Nat) := #[]
  let mut named : Array (String × Nat) := #[]
  let mut grouped : Array (String × Nat) := #[]
  let mut diags : Array MessageDiag := #[]
  let first := Construct.firstSets prepared.source
  for item in file.items do
    match item with
    | .name line tok text =>
      if let some (_, l) := named.find? (·.1 == tok) then
        diags := diags.push (mkDiag line .error s!"second `%name` for `{tok}`; the first is at line {l}")
        continue
      named := named.push (tok, line)
      if tok == s.eof then
        if let some t := s.termIdx tok then display := display.set! t text
        display := display.set! eofIdx text
      else match s.termIdx tok with
        | some t => display := display.set! t text
        | none => diags := diags.push (mkDiag line .error
            s!"unknown terminal `{tok}`.{didYouMean tok (s.tokens.toList.map (·.name)) id}")
    | .group line members braced text =>
      if !braced then
        let nt := members.headD ""
        if let some (_, l) := grouped.find? (·.1 == nt) then
          diags := diags.push (mkDiag line .error s!"second `%group` for `{nt}`; the first is at line {l}")
          continue
        grouped := grouped.push (nt, line)
      let mut ts : Array Nat := #[]
      let mut known := true
      for m in members do
        let asTerminal := if !braced then none
          else if m == s.eof then some eofIdx else s.termIdx m
        match asTerminal, s.ntIdx m with
        | some t, _ => ts := ts.push t
        | none, some n => ts := ts ++ (first.getD n []).toArray
        | none, none =>
          known := false
          if braced then
            let names := s.tokens.toList.map (·.name) ++ s.ntNames.toList
            diags := diags.push (mkDiag line .error
              s!"unknown terminal or nonterminal `{m}`.{didYouMean m names id}")
          else
            diags := diags.push (mkDiag line .error
              s!"unknown nonterminal `{m}`.{didYouMean m s.ntNames.toList id}")
      unless known do continue
      ts := (ts.qsort (· < ·)).toList.eraseDups.toArray
      if ts.isEmpty then
        diags := diags.push (mkDiag line .warning
          "this group has no terminal, so it never applies")
      else if let some (_, l) := groupLines.find? (fun (p, _) => p.all (ts.contains ·)) then
        diags := diags.push (mkDiag line .warning
          s!"this group never applies: it contains every terminal of the group at line {l}, which is tried first")
      groups := groups.push (text, ts)
      unless ts.isEmpty do groupLines := groupLines.push (ts, line)
    | _ => pure ()
  return ({ display, groups }, diags)

/-- Splits a message line `$if NAME text` into `NAME` and `text`, or returns `none` when
    the line does not start with `$if` followed by a blank or the end of the line. `NAME`
    or `text` is empty when the line has no name or no text after it. -/
def conditionalLine? (line : String) : Option (String × String) :=
  if line == "$if" || line.startsWith "$if " || line.startsWith "$if\t" then
    let rest := (line.drop 3).toString.trimAsciiStart.toString
    let name := String.ofList (rest.toList.takeWhile (fun c => c != ' ' && c != '\t'))
    some (name, (rest.drop name.length).toString.trimAscii.toString)
  else none

/-- Compiles a messages file for the grammar `s` with the tables `prepared`. Each sentence
    is checked by `sentenceKey`, and the message of an entry is stored under the key of
    each of its sentences. A conditional line `$if NAME text` of a message is compiled to
    `$if T text`, with `T` the index of the terminal `NAME` (the end marker for the `%eof`
    token name). Errors: the errors of `compileDirectives`, a sentence that
    `sentenceKey` rejects, two entries with sentences of the same key, an unknown
    `$name` placeholder, a `$if` that does not start its line, and a conditional line
    without a text or with an unknown terminal. Warnings: two sentences of one entry with the same key, a
    `## state N` comment that differs from the key of its sentence, and a `$i` with `i` at
    least the depth of the stack of the entry's first sentence. An entry whose message is
    `messagePlaceholder` gives no message and its placeholders are not checked.

    The message of a lex entry is stored under the key that `lexKey` gives for each of its
    examples, with `$$` replaced by `$`. Errors: an entry with both sentences and examples, a
    grammar without a lexer, an example that `lexKey` rejects, two entries with examples of
    the same key, and a placeholder or a conditional line in the message. Warning: two
    examples of one entry with the same key.

    The result is `.error` with every diagnostic, sorted by line, when there is an error, and
    the compiled data with the warnings otherwise. -/
def compileMessages (s : Surface) (prepared : PreparedGrammar) (file : MessagesFile) :
    Except (Array MessageDiag) (Runtime.Exec.ErrorFormat × Array MessageDiag) := Id.run do
  let (base, directiveDiags) := compileDirectives s prepared file
  let mut diags := directiveDiags
  let mut messages : Array (Nat × String) := #[]
  -- The key of every sentence seen so far, with its line and the index of its entry.
  let mut keys : Array (Nat × Nat × Nat) := #[]
  let mut lexMessages : Array (Option Char × String) := #[]
  -- The key of every example seen so far, with its line and the index of its entry.
  let mut lexKeys : Array (Option Char × Nat × Nat) := #[]
  let lexer := if file.entries.any (·.sentences.any (·.lex.isSome)) then compiledLexer s
    else .error ""
  let mut entryIdx := 0
  for e in file.entries do
    entryIdx := entryIdx + 1
    let msg := e.message
    let isPlaceholder := msg.trimAscii.toString == messagePlaceholder
    let firstLine := (e.sentences[0]?.map (·.line)).getD 0
    let numLex := (e.sentences.filter (·.lex.isSome)).size
    if numLex > 0 && numLex < e.sentences.size then
      diags := diags.push (mkDiag firstLine .error "an entry has either sentence lines `>` or example lines `>>`, not both")
      continue
    if numLex > 0 then
      if let .error why := lexer then
        diags := diags.push (mkDiag firstLine .error why)
        continue
      let .ok lexer := lexer | continue
      let mut entryKeys : Array (Option Char) := #[]
      for sn in e.sentences do
        match lexKey lexer (sn.lex.getD "") with
        | .error why => diags := diags.push (mkDiag sn.line .error why)
        | .ok k =>
          match lexKeys.find? (·.1 == k) with
          | some (_, l, j) =>
            if j == entryIdx then
              diags := diags.push (mkDiag sn.line .warning s!"this example stops at {lexKeyText k}, like the example at line {l} of the same entry; one of them can be removed")
            else
              diags := diags.push (mkDiag sn.line .error s!"this example stops at {lexKeyText k}, like the example at line {l} of another entry; the two entries would give the same message, so merge them")
          | none =>
            lexKeys := lexKeys.push (k, sn.line, entryIdx)
            entryKeys := entryKeys.push k
      if isPlaceholder then continue
      let mut text : Array String := #[]
      for (ln, line) in e.messageLines do
        let pieces := Runtime.Exec.templatePieces line
        if (conditionalLine? line).isSome then
          diags := diags.push (mkDiag ln .error "a lex-error message has no conditional line `$if`")
        else if pieces.any (fun | .placeholder _ => true | _ => false) then
          diags := diags.push (mkDiag ln .error "a lex-error message has no placeholder; write `$$` for `$`")
        text := text.push (String.join (pieces.map fun | .text t => t | .placeholder _ => ""))
      for k in entryKeys do lexMessages := lexMessages.push (k, "\n".intercalate text.toList)
      continue
    let mut firstDepth : Option (Nat × Nat) := none
    let mut entryKeys : Array Nat := #[]
    for sn in e.sentences do
      match sentenceKey s prepared sn.words with
      | .error why => diags := diags.push (mkDiag sn.line .error why)
      | .ok pe =>
        let k := pe.shiftState
        if firstDepth.isNone then firstDepth := some (sn.line, pe.stack.length)
        if let some (cl, n) := sn.stateComment then
          if n != k then
            diags := diags.push (mkDiag cl .warning s!"the comment `## state {n}` is out of date: the sentence at line {sn.line} reaches state {k}; run `leanparsergenerator --update-errors` to refresh the comments")
        match keys.find? (·.1 == k) with
        | some (_, l, j) =>
          if j == entryIdx then
            diags := diags.push (mkDiag sn.line .warning s!"this sentence reaches state {k}, like the sentence at line {l} of the same entry; one of them can be removed")
          else
            diags := diags.push (mkDiag sn.line .error s!"this sentence reaches state {k}, like the sentence at line {l} of another entry; the two entries would give the same message, so merge them")
        | none =>
          keys := keys.push (k, sn.line, entryIdx)
          entryKeys := entryKeys.push k
    if isPlaceholder then continue
    let mut compiledLines : Array String := #[]
    for (ln, line) in e.messageLines do
      let mut text := line
      if let some (name, rest) := conditionalLine? line then
        text := rest
        let idx := if name == s.eof then some prepared.source.numTerminals else s.termIdx name
        if name.isEmpty || rest.isEmpty then
          diags := diags.push (mkDiag ln .error "a conditional line needs a terminal and a text, as in `$if TERMINAL text`")
        else match idx with
          | some t => compiledLines := compiledLines.push s!"$if {t} {rest}"
          | none => diags := diags.push (mkDiag ln .error
              s!"unknown terminal `{name}` after `$if`.{didYouMean name (s.tokens.toList.map (·.name)) id}")
      else compiledLines := compiledLines.push line
      for p in (Runtime.Exec.templatePieces text).filterMap (fun | .placeholder p => some p | _ => none) do
        match p.toNat? with
        | some i =>
          if let some (sl, depth) := firstDepth then
            if i ≥ depth then
              diags := diags.push (mkDiag ln .warning s!"`${i}` refers to a stack cell that the sentence at line {sl} does not have (its stack has {depth} cell(s)); it expands to the empty text")
        | none =>
          if p == "if" then
            diags := diags.push (mkDiag ln .error "`$if` can only start a message line, as in `$if TERMINAL text`")
          else unless p == "found" || p == "expected" do
            diags := diags.push (mkDiag ln .error s!"unknown placeholder `${p}`; the placeholders are `$0`, `$1`, …, `$found`, `$expected` and `$$`")
    let compiled := "\n".intercalate compiledLines.toList
    for k in entryKeys do messages := messages.push (k, compiled)
  let sorted := diags.qsort (fun a b => a.line < b.line)
  if sorted.any (·.severity == .error) then return .error sorted
  return .ok ({ base with messages, lexMessages }, sorted)

end Emit
