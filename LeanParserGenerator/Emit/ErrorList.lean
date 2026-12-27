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
The error states of a grammar, with one example sentence each, and the messages files of
`--list-errors` and `--update-errors`.

A syntax error is keyed by the state right after the last shift (state 0 when no token
was shifted); the generated parsers look up custom messages by that key. `findSentences`
searches for one sentence per key: a breadth-first search over the stacks reached by
shifts, run with the engine (`Runtime.Exec.step`) on the parse tables of the generator
(`execTableOf`). It keeps distinct stacks and enqueues at most `searchWidth` stacks with
the same top two states (`searchDepth`), so it visits at most `searchWidth` times the
square of the number of states. The first stack
with top state `k` from which some terminal is rejected gives the sentence of `k`: the
terminals shifted to reach it, then the end of input when it is rejected, otherwise the
rejected terminal with the smallest index. Every sentence is checked again from the start
by `sentenceKey`, and it is kept only when its key is `k`. A shift target that the search
does not reach is listed without a sentence.

`renderErrorList` writes a complete messages file with one entry per key, and
`renderUpdatedMessages` rewrites an existing one with its generated comments recomputed and
an entry appended for each key that no entry covers.

Both also write a lex entry for each character listed by `lexTemplateChars`: a character
that starts a token of the start mode of the lexer but does not form a token alone, so that
an input where it is the last character is a lex error at it. A lex error at any other
character, or at the end of the input in a pushed mode, is not listed.
-/
public import LeanParserGenerator.Emit.Codegen
public import LeanParserGenerator.Emit.MessagesFile
import Std.Data.HashSet
import Std.Data.HashMap


@[expose] public section

namespace Emit

open Frontend Construct IR

/-- Returns the states reachable from state `0` by `shift` and `goto` edges. Uses a fuel
    bound equal to the state count (each state is enqueued at most once). -/
def reachableStates (tables : Tables) : Array Bool := Id.run do
  let n := tables.numStates
  let mut seen : Array Bool := Array.replicate n false
  if n = 0 then return seen
  seen := seen.set! 0 true
  let mut frontier : Array Nat := #[0]
  let mut fuel := n
  while !frontier.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let mut next : Array Nat := #[]
    for s in frontier do
      for a in tables.action.getD s #[] do
        match a with
        | .shift s' => if s' < n && !(seen.getD s' false) then
            seen := seen.set! s' true; next := next.push s'
        | _ => pure ()
      for g in tables.goto.getD s #[] do
        match g with
        | some s' => if s' < n && !(seen.getD s' false) then
            seen := seen.set! s' true; next := next.push s'
        | none => pure ()
    frontier := next
  return seen

/-- The number of stacks with the same top `searchDepth` states that the sentence search
    enqueues. -/
def searchWidth : Nat := 8

/-- The number of states at the top of a stack that the sentence search counts stacks by:
    it enqueues at most `searchWidth` stacks with the same top `searchDepth` states. -/
def searchDepth : Nat := 2

/-- The outcome of reading one terminal from a stack. -/
inductive Advance where
  /-- The terminal was shifted; the stack right after the shift. -/
  | shifted (stk : Runtime.Exec.Stack Unit)
  /-- The terminal was rejected. -/
  | rejected
  /-- The parser accepted, failed or ran out of fuel first. -/
  | other

/-- Runs `step` from the stack `stk` with the input `input` (one terminal, or none for the
    end of input) until the terminal is shifted, the parser stops, or `fuel` steps have
    run. -/
def advanceOn (tbl : Runtime.Exec.ExecTable Unit) :
    Runtime.Exec.Stack Unit → List (Nat × Unit) → Nat → Advance
  | _, _, 0 => .other
  | stk, input, fuel + 1 =>
    match Runtime.Exec.step tbl stk input with
    | .inl (.reject _ _) => .rejected
    | .inl _ => .other
    | .inr (stk', input') =>
      if input'.length < input.length then .shifted stk'
      else advanceOn tbl stk' input' fuel

/-- A sentence found for a key: its words and the syntax error that `sentenceKey` gives
    for them. -/
structure KeySentence where
  key : Nat
  words : List String
  error : Runtime.Exec.ParseError
  deriving Repr, Inhabited

/-- The result of the sentence search: the sentences in key order, and the keys without
    a sentence. -/
structure ErrorListing where
  sentences : Array KeySentence
  missing : Array Nat
  deriving Repr, Inhabited

/-- Returns the number of keys of a listing, with or without a sentence. -/
def ErrorListing.numKeys (l : ErrorListing) : Nat := l.sentences.size + l.missing.size

/-- Searches for one sentence per key, as described in the module documentation. The
    `%eof` token is not read as an input terminal, since it is the end of input. -/
def findSentences (s : Surface) (prepared : PreparedGrammar) : ErrorListing := Id.run do
  let tbl := execTableOf prepared
  let n := prepared.tables.numStates
  let numT := prepared.source.numTerminals
  let eofTok := s.termIdx s.eof
  let terminals := (List.range numT).filter (eofTok != some ·)
  let fuelFor (stk : Runtime.Exec.Stack Unit) : Nat := 4 * (stk.length + n + 1)
  let mut queue : Array (Runtime.Exec.Stack Unit × List Nat) := #[([], [])]
  let mut seen : Std.HashSet (List Nat) := ({} : Std.HashSet (List Nat)).insert []
  let mut count : Array Nat := (Array.replicate n 0).set! 0 1
  let mut ctxCount : Std.HashMap (List Nat) Nat := {}
  -- For each state, the shifted terminals and the offending terminal (`none` for the end
  -- of input) of the first stack with that top that rejects something.
  let mut found : Array (Option (List Nat × Option Nat)) := Array.replicate n none
  let mut head := 0
  while h : head < queue.size do
    let (stk, pre) := queue[head]
    head := head + 1
    let top := Runtime.Exec.topState tbl stk
    let mut offending : Option (Option Nat) :=
      match advanceOn tbl stk [] (fuelFor stk) with
      | .rejected => some none
      | _ => none
    for t in terminals do
      match advanceOn tbl stk [(t, ())] (fuelFor stk) with
      | .shifted stk' =>
        let states := stk'.map (·.1)
        let top' := Runtime.Exec.topState tbl stk'
        let ctx := states.take searchDepth
        if !seen.contains states && ctxCount.getD ctx 0 < searchWidth then
          seen := seen.insert states
          ctxCount := ctxCount.insert ctx (ctxCount.getD ctx 0 + 1)
          count := count.modify top' (· + 1)
          queue := queue.push (stk', t :: pre)
      | .rejected => if offending.isNone then offending := some (some t)
      | .other => pure ()
    if let some off := offending then
      if (found.getD top none).isNone then found := found.set! top (some (pre.reverse, off))
  -- The shift targets on input terminals of reachable states, and state 0.
  let reach := reachableStates prepared.tables
  let mut target : Array Bool := (Array.replicate n false).set! 0 true
  for st in [0:n] do
    if reach.getD st false then
      let row := prepared.tables.action.getD st #[]
      for t in terminals do
        match row.getD t .error with
        | .shift j => if j < n then target := target.set! j true
        | _ => pure ()
  let name (t : Nat) : String := (s.tokens[t]?.map (·.name)).getD s!"terminal {t}"
  let mut sentences : Array KeySentence := #[]
  let mut missing : Array Nat := #[]
  for k in [0:n] do
    match found.getD k none with
    | some (pre, off) =>
      let words := pre.map name ++ [match off with | some t => name t | none => s.eof]
      match sentenceKey s prepared words with
      | .ok e => if e.shiftState == k then sentences := sentences.push { key := k, words, error := e }
                 else missing := missing.push k
      | .error _ => missing := missing.push k
    | none => if target.getD k false && count.getD k 0 == 0 then missing := missing.push k
  return { sentences, missing }

/-- Returns the kernel items of state `k` of `prepared`, rendered by `renderItem`: the
    items with the dot after the first symbol, and the augmented start item in state 0. -/
def kernelItems (prepared : PreparedGrammar) (k : Nat) : List String :=
  let g := prepared.augmented
  ((prepared.collection.states.getD k []).filter (fun it => it.dot > 0 || it.prod == prepared.augProd))
    |>.map (fun it => renderItem g it.prod it.dot)

/-- Returns the symbol on the edges into each state of `prepared` (the accessing symbol),
    `none` for state 0. -/
def accessingSymbols (prepared : PreparedGrammar) : Array (Option Sym) := Id.run do
  let mut acc : Array (Option Sym) := Array.replicate prepared.tables.numStates none
  for edges in prepared.collection.trans do
    for (sym, j) in edges do
      if j < acc.size then acc := acc.set! j (some sym)
  return acc

/-- Returns the generated comment lines (`##`) of a sentence with the syntax error `e`:
    the sentence in display names, the key, the kernel items of the key, the accessing
    symbols of the cells of the stack after the last shift with their placeholder index,
    and the grouped expected list. -/
def sentenceComments (s : Surface) (prepared : PreparedGrammar) (fmt : Runtime.Exec.ErrorFormat)
    (acc : Array (Option Sym)) (words : List String) (e : Runtime.Exec.ParseError) :
    List String :=
  let sample := words.map fun w =>
    if w == s.eof then fmt.displayName prepared.source.numTerminals
    else match s.termIdx w with
      | some t => fmt.displayName t
      | none => w
  let symName (st : Nat) : String :=
    match acc.getD st none with
    | some sym => prepared.augmented.symName sym
    | none => "?"
  let cells := (e.stack.zipIdx.map fun ((st, _), i) => s!"${i} = {symName st}").reverse
  let stackLine := if cells.isEmpty then "## stack: empty" else s!"## stack: {", ".intercalate cells}"
  let items := fmt.expectedItems e.expected
  let expected := if items.isEmpty then "nothing" else Runtime.Exec.joinOr items
  [s!"## sample: {" ".intercalate sample}", s!"## state {e.shiftState}"] ++
    (kernelItems prepared e.shiftState).map (s!"## item: {·}") ++
    [stackLine, s!"## expected: {expected}"]

/-- The largest number of characters of a transition of the start state of the lexer that
    `lexTemplateChars` lists. -/
def lexTemplateWidth : Nat := 32

/-- Returns, in code-point order, the characters `c` that move the start state of the DFA of
    the start mode of `lexer` to a non-accepting state, on a transition whose class has at
    most `lexTemplateWidth` characters, and for which `lexKey` gives the key `c` on the
    one-character input `c`. Blanks and control characters are left out, since an example
    line cannot end with them. -/
def lexTemplateChars (lexer : Lexer.Compiled Unit) : Array Char := Id.run do
  let some dfa := lexer.dfas[lexer.start]? | return #[]
  let some st := dfa.states[0]? | return #[]
  let mut out : Array Char := #[]
  for tr in st.trans do
    if ((dfa.states[tr.target]?).bind (·.accept)).isSome then continue
    let ivs := Lexer.DFA.classIntervals tr.cls
    if ivs.foldl (fun n (lo, hi) => n + (hi + 1 - lo)) 0 > lexTemplateWidth then continue
    for (lo, hi) in ivs do
      for n in [lo:hi + 1] do
        let c := Char.ofNat n
        if c.toNat != n || n ≤ 0x20 || (0x7f ≤ n && n ≤ 0x9f) then continue
        if st.stepChar c == some tr.target && (lexKey lexer (String.singleton c)).toOption == some (some c) then
          out := out.push c
  return out.qsort (·.toNat < ·.toNat)

/-- Returns the template lex entry of the character `c`: its example, its generated comment
    and `messagePlaceholder`. -/
def lexTemplateEntry (c : Char) : List String :=
  [s!">> {c}", s!"## lex error at {lexKeyText (some c)}", messagePlaceholder]

/-- Returns the header of a messages file written by `--list-errors` or
    `--update-errors`, as generated comment lines. -/
def messagesHeader (listing : ErrorListing) : List String := [
  s!"## {listing.numKeys} error state(s), {listing.missing.size} of them without a sentence.",
  "## An entry is one or more sentences (`>` and terminal names; the end of input follows",
  "## the last one), then the message that the generated parser shows for every syntax",
  "## error in the state of the sentence, the state right after its last shift. An entry",
  s!"## whose message is {messagePlaceholder} gives the default message.",
  "## In a message, `$0`, `$1`, ... are the source text of the stack cells (`$0` is the last",
  "## token), `$found` is the offending token, `$expected` the expected list, `$$` is `$`.",
  "## A message line `$if T text` shows `text` only when the terminal `T` is expected.",
  "## A lex entry has example lines `>> TEXT` instead of sentences; its message is shown",
  "## for every lex error at the character where the lexer stops on TEXT.",
  "## Lines that start with `##` are rewritten by `leanparsergenerator --update-errors`.",
  ""]

/-- Returns the template entry of a key: its sentence, its generated comments and
    `messagePlaceholder`. -/
def templateEntry (s : Surface) (prepared : PreparedGrammar) (msgs : Runtime.Exec.ErrorFormat)
    (acc : Array (Option Sym)) (ks : KeySentence) : List String :=
  [s!"> {" ".intercalate ks.words}"] ++ sentenceComments s prepared msgs acc ks.words ks.error ++
    [messagePlaceholder]

/-- Returns the comment lines of a key without a sentence: the key and its kernel items. -/
def missingComments (prepared : PreparedGrammar) (k : Nat) : List String :=
  [s!"## no sentence found for state {k}"] ++ (kernelItems prepared k).map (s!"## item: {·}")

/-- Renders the messages file of `--list-errors`: the header, one template entry per key
    with a sentence, the comments of each key without a sentence, and one template lex
    entry per character of `lexTemplateChars`. `msgs` gives the display names and the
    groups (by default, those derived from the `.lig`). -/
def renderErrorList (s : Surface) (prepared : PreparedGrammar)
    (msgs : Runtime.Exec.ErrorFormat := derivedErrorFormat s prepared.source.numTerminals) :
    String := Id.run do
  let listing := findSentences s prepared
  let acc := accessingSymbols prepared
  let mut lines : Array String := (messagesHeader listing).toArray
  for ks in listing.sentences do
    lines := lines ++ (templateEntry s prepared msgs acc ks).toArray |>.push ""
  for k in listing.missing do
    lines := lines ++ (missingComments prepared k).toArray |>.push ""
  if let .ok lexer := compiledLexer s then
    for c in lexTemplateChars lexer do
      lines := lines ++ (lexTemplateEntry c).toArray |>.push ""
  while lines.back? == some "" do lines := lines.pop
  return "\n".intercalate lines.toList ++ "\n"

/-- The counts that `--update-errors` reports. -/
structure UpdateStats where
  /-- The entries of the file. -/
  entries : Nat
  /-- The template entries appended for keys that no entry covers. -/
  appended : Nat
  /-- The sentences that `sentenceKey` rejects and the examples that `lexKey` rejects; each
      gets a `## error:` comment. -/
  failing : Nat
  /-- The keys without a sentence. -/
  missing : Nat
  deriving Repr, Inhabited

/-- Renders the messages file `file` for `--update-errors`. The directives, the user
    comments, the sentences and the messages are kept in order; the generated comments
    of each sentence are recomputed, and a sentence that `sentenceKey` rejects gets a
    `## error: REASON` comment instead; the same holds for the examples of lex entries, whose
    generated comment is the key of the example. A template entry is appended for every key
    with a sentence that no sentence of `file` reaches, and a template lex entry for every
    character of `lexTemplateChars` that is the key of no example of `file`. -/
def renderUpdatedMessages (s : Surface) (prepared : PreparedGrammar) (msgs : Runtime.Exec.ErrorFormat)
    (file : MessagesFile) : String × UpdateStats := Id.run do
  let listing := findSentences s prepared
  let acc := accessingSymbols prepared
  let mut lines : Array String := (messagesHeader listing).toArray
  let mut covered : Array Nat := #[]
  let mut lexCovered : Array (Option Char) := #[]
  let lexer := compiledLexer s
  let mut failing := 0
  let mut entries := 0
  let items := file.items
  -- Drop the blank lines at the start, which follow the header.
  let items := items.toList.dropWhile (fun | .blank => true | _ => false)
  -- An entry ends at a blank line, so one is written after it unless the next item is one.
  let mut needBlank := false
  for item in items do
    if needBlank && !(match item with | .blank => true | _ => false) then lines := lines.push ""
    needBlank := false
    match item with
    | .name _ tok text => lines := lines.push s!"%name {tok} {text}"
    | .group _ members braced text =>
      let syms := " ".intercalate members
      lines := lines.push (if braced then s!"%group \{ {syms} } {text}" else s!"%group {syms} {text}")
    | .comment text => lines := lines.push text
    | .blank => lines := lines.push ""
    | .entry e =>
      entries := entries + 1
      for sn in e.sentences do
        if let some text := sn.lex then
          lines := lines.push s!">> {text}"
          match lexer >>= (lexKey · text) with
          | .ok k =>
            lexCovered := lexCovered.push k
            lines := lines.push s!"## lex error at {lexKeyText k}"
          | .error why =>
            failing := failing + 1
            lines := lines.push s!"## error: {why}"
          lines := lines ++ sn.comments
          continue
        lines := lines.push s!"> {" ".intercalate sn.words}"
        match sentenceKey s prepared sn.words with
        | .ok pe =>
          covered := covered.push pe.shiftState
          lines := lines ++ (sentenceComments s prepared msgs acc sn.words pe).toArray
        | .error why =>
          failing := failing + 1
          lines := lines.push s!"## error: {why}"
        lines := lines ++ sn.comments
      lines := lines ++ e.messageLines.map (·.2)
      needBlank := true
  let mut appended := 0
  for ks in listing.sentences do
    unless covered.contains ks.key do
      if lines.back? != some "" then lines := lines.push ""
      lines := lines ++ (templateEntry s prepared msgs acc ks).toArray
      appended := appended + 1
  if let .ok lexer := lexer then
    for c in lexTemplateChars lexer do
      unless lexCovered.contains (some c) do
        if lines.back? != some "" then lines := lines.push ""
        lines := lines ++ (lexTemplateEntry c).toArray
        appended := appended + 1
  -- No blank line at the end, besides the final newline.
  while lines.back? == some "" do lines := lines.pop
  return ("\n".intercalate lines.toList ++ "\n",
    { entries, appended, failing, missing := listing.missing.size })

end Emit
