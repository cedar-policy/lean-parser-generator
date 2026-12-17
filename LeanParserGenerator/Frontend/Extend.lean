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
public import LeanParserGenerator.Frontend.File
/-
Grammar extension: `%extends`, `%extend` and `%lexer extend`.

A `.lig` file with `%extends "base.lig"` adds to the grammar of `base.lig`. The merge
happens on the `Surface`, before macro expansion, so everything after it (macros, Pager,
the emitters and the proofs) sees one ordinary grammar. `extendSurface base ext` is that
merge, for one extension and one base that is already merged. A chain of extensions is
merged from the root: the loader merges the base first.

The merge is additive:

- Tokens: the tokens of the base, then those of the extension, and the `%eof` token last,
  as in a grammar written by hand. A name that is already declared is an error.
- Rules: each rule of the base keeps its alternatives, followed by the alternatives that
  `%extend N` adds to it. Rules that the extension defines (without `%extend`) come after
  the rules of the base. A name that the base already defines is an error without
  `%extend`, and `%extend` of a name that the base does not define is an error.
- `%eof`: the base's. The extension cannot give one. `%tokentype`: the base's; the
  extension may repeat it. `%start`: the extension's if it gives one, and then the start
  symbol of the base is not reported as an unused nonterminal.
- `%header`: the imports of both, base first and without repeats, at the top, then the
  other lines of the base header and of the extension header. `%lexerheader`: the base's,
  then the extension's.
- `%lexer extend { … }`: the extension is scanned with the `let`s of the base in scope.
  In a mode that both define, the rules of the extension come before the rules of the base,
  so they win a tie of the longest match. Modes that only the extension names are
  added after those of the base. `let` names must be new, and `eof` can be given once.
  The base needs a `%lexer` block.
- `%option`: not inherited. The options of the extension file are the options of the merged
  grammar.

Spans: the spans of a grammar are offsets in one byte space that its files share. The
extension keeps its offsets, from 0 to the length of its text, and `extendSurface` moves the
base (and the files it extends) past the end of that text. `Surface.originAt?` finds the file
of a span, so a conflict, a diagnostic or a `/- file:line -/` comment of a base item names the
base file and the line in it. `origin` is the extension file, the one given to the generator,
and `baseOrigins` has the others.
-/

@[expose] public section

namespace Frontend

/-- ` at byte N` for a span, or nothing for the placeholder span. -/
def atSpan (sp : Span) : String :=
  if sp.startPos.byteIdx == 0 && sp.endPos.byteIdx == 0 then "" else s!" at byte {sp.startPos.byteIdx}"

/-- Move every span of a lexer block, and of its modes and rules, by `n` bytes. -/
def LexerSpec.shiftSpans (n : Nat) (l : LexerSpec) : LexerSpec :=
  { l with
    span := l.span.shift n
    modes := l.modes.map fun m =>
      { m with span := m.span.shift n, rules := m.rules.map fun r => { r with span := r.span.shift n } } }

/-- Move every span of a grammar, and the offsets of its files, by `n` bytes. -/
def Surface.shiftSpans (n : Nat) (s : Surface) : Surface :=
  let shiftOrigin (o : LigOrigin) : LigOrigin := { o with offset := o.offset + n }
  { s with
    tokens := s.tokens.map fun t => { t with span := t.span.shift n }
    rules := s.rules.map fun r =>
      { r with
        span := r.span.shift n
        alts := r.alts.map fun a =>
          { a with
            actionSpan := a.actionSpan.shift n
            elems := a.elems.map fun e => { e with span := e.span.shift n } } }
    lexer := s.lexer.map (LexerSpec.shiftSpans n)
    startSpan := s.startSpan.shift n
    eofSpan := s.eofSpan.shift n
    optionSpans := s.optionSpans.map fun (name, sp) => (name, sp.shift n)
    origin := s.origin.map shiftOrigin
    baseOrigins := s.baseOrigins.map shiftOrigin }

/-- The `import` lines of a `%header` and its other lines. -/
def splitImports (header : String) : List String × List String :=
  (header.splitOn "\n").partition fun l =>
    let t := l.trimAscii.toString
    t.startsWith "import " || t.startsWith "public import " || t.startsWith "meta import "

/-- Concatenate two headers: the imports of both come first, then the rest of each. An empty
    extension header leaves the base header as it is. -/
def mergeHeaders (base ext : String) : String :=
  if ext.trimAscii.isEmpty then base
  else
    let (bi, br) := splitImports base
    let (ei, er) := splitImports ext
    let imports := (bi ++ ei.filter fun l => !bi.any (·.trimAscii.toString == l.trimAscii.toString))
      |>.filter fun l => !l.trimAscii.isEmpty
    let rest := (br ++ er).dropWhile (·.trimAscii.isEmpty)
    "\n" ++ "\n".intercalate imports ++ "\n" ++ "\n".intercalate rest

/-- Scan `%lexer extend { text }` with the `let`s of the base in scope. `off` is the byte
    offset of `text` in the extension file, and `fileText` the text of that file, if known. -/
def scanLexerExtension (base : LexerSpec) (text : String) (off : Nat) (fileText : String) :
    Except String LexerSpec :=
  let blockSpan : Span := ⟨⟨off⟩, ⟨off + text.utf8ByteSize⟩⟩
  let innerCur : Cursor := { input := text, pos := ⟨0⟩ }
  let (result, stop) := (scanLexerBlockBody blockSpan fileText base.lets).run innerCur
  match result with
  | .ok spec => .ok (spec.shifted off)
  | .error e =>
    let e := match e.splitOn " at byte " with
      | msg :: _ :: _ => msg
      | _ => e
    .error s!"in %lexer extend block: {e} at byte {off + stop.pos.byteIdx}"

/-- Add the lexer of an extension to the lexer of its base. -/
def mergeLexer (base ext : LexerSpec) : Except String LexerSpec := do
  if base.eof.isSome && ext.eof.isSome then
    throw "the `%lexer extend` block has an `eof` rule, and the base lexer has one too; an extension cannot replace it"
  let merged := base.modes.map fun m =>
    match ext.modes.find? (·.name == m.name) with
    | some e => { m with rules := e.rules ++ m.rules }
    | none => m
  let fresh := ext.modes.filter fun e => !base.modes.any (·.name == e.name)
  return { base with
    modes := merged ++ fresh
    eof := base.eof <|> ext.eof
    rustFns := base.rustFns ++ ext.rustFns
    lets := base.lets ++ ext.lets }

/-- Merge the extension `ext` into the grammar `base`. `base` must not have an `%extends`
    left, which means that the loader merged it first. -/
def extendSurface (base ext : Surface) : Except String Surface := do
  if !ext.eof.isEmpty then
    throw s!"`%eof {ext.eof}` in an extension: the end-of-input token is the one of the base grammar (`%eof {base.eof}`). Remove this line{atSpan ext.eofSpan}"
  if !ext.tokenType.isEmpty && ext.tokenType != base.tokenType then
    throw s!"`%tokentype {ext.tokenType}` differs from the base grammar's `%tokentype {base.tokenType}`. An extension uses the token type of its base; remove this line"
  -- The base moves past the end of the extension's text, so that no span is in two files.
  let base := base.shiftSpans (ext.origin.map (·.text.utf8ByteSize + 1) |>.getD 0)
  -- Tokens.
  let mut names : Array String := base.tokens.map (·.name)
  for t in ext.tokens do
    if names.contains t.name then
      throw s!"token `{t.name}` is already declared by the base grammar or earlier in this file. An extension can only add tokens{atSpan t.span}"
    names := names.push t.name
  -- Rules.
  let mut rules : Array Rule := base.rules
  let mut fresh : Array Rule := #[]
  for r in ext.rules do
    if r.extend then
      match rules.findIdx? (·.lhs == r.lhs) with
      | some i => rules := rules.modify i fun b => { b with alts := b.alts ++ r.alts }
      | none =>
        throw s!"`%extend {r.lhs}`: the base grammar has no rule `{r.lhs}`. Define a new rule with `{r.lhs} :: <type>` instead{atSpan r.span}"
    else
      if rules.any (·.lhs == r.lhs) || fresh.any (·.lhs == r.lhs) then
        throw s!"rule `{r.lhs}` is already defined by the base grammar or earlier in this file. Write `%extend {r.lhs}` to add alternatives to it{atSpan r.span}"
      fresh := fresh.push r
  -- Lexer.
  let lexer ← match ext.lexerExtend, base.lexer with
    | none, none => pure none
    | none, some b => pure (some b)
    | some _, none =>
      throw "`%lexer extend` needs the base grammar to have a `%lexer` block"
    | some (text, off), some b =>
      let spec ← scanLexerExtension b text off (ext.origin.map (·.text) |>.getD "")
      pure (some (← mergeLexer b spec))
  let baseTokens := base.tokens
  let start := if ext.start.isEmpty then base.start else ext.start
  return {
    header := mergeHeaders base.header ext.header
    lexerHeader :=
      if ext.lexerHeader.trimAscii.isEmpty then base.lexerHeader
      else base.lexerHeader ++ "\n" ++ ext.lexerHeader
    tokenType := base.tokenType
    tokens := (baseTokens.filter (·.name != base.eof)) ++ ext.tokens ++ baseTokens.filter (·.name == base.eof)
    eof := base.eof
    start := start
    rules := rules ++ fresh
    lexer := lexer
    options := ext.options
    startSpan := if ext.start.isEmpty then base.startSpan else ext.startSpan
    eofSpan := base.eofSpan
    optionSpans := ext.optionSpans
    origin := ext.origin
    baseOrigins := ext.baseOrigins ++ base.origin.toArray ++ base.baseOrigins
    extendsPath := none
    lexerExtend := none
    replacedStarts :=
      base.replacedStarts ++ (if start != base.start then #[base.start] else #[]) }

end Frontend
