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
Hand-written lexer for the `.lig` structural language, the escape hatch half of
the bootstrap (DESIGN §15).

The `.lig` grammar-file language is context-free in its *structure* (the sequence
of `%`-directives, the rule/alternative/element shape), but its leaves are
brace-balanced embedded Lean: `%header { … }`, `%lexer { … }`, `{ action }`
bodies, and the rest-of-line `:: Type` annotation. A regular DFA cannot balance
braces, so those leaves cannot be tokens of a generated DFA lexer. This module is
the hand-written lexer that turns `.lig` text into a flat `List LigTok`, capturing
each embedded-Lean leaf verbatim into a single string-carrying token using the
same balanced-brace / rest-of-line logic the old monolithic scanner used. The
*structure* over that token stream is then parsed by the generated `LigParser`
(`lig.lig`), so the hand-written control flow is replaced by a declared grammar.

`LigTok` is the hand-written token type the generated parser imports (the
hand-written-lexer regime, like `imp`). Value-carrying tokens carry the
captured `String`.
-/


@[expose] public section

namespace Frontend

/-- Tokens of the `.lig` structural language. Directive keywords are nullary;
    the embedded-Lean leaves (`HEADER`, `LEXERHEADER`, `LEXER`, `ACTION`,
    `TYPELINE`) and identifiers carry their captured text. -/
inductive LigTok where
  /-- `%header { … }` — interior captured verbatim. -/
  | HEADER : String → LigTok
  /-- `%lexerheader { … }` — interior captured verbatim. -/
  | LEXERHEADER : String → LigTok
  /-- `%lexer { … }` — interior captured verbatim (parsed later by
      `scanLexerBlockBody`). -/
  | LEXER : String → LigTok
  /-- `%tokentype` keyword. -/
  | KW_TOKENTYPE
  /-- `%token` keyword. -/
  | KW_TOKEN
  /-- `%unused_token` keyword. -/
  | KW_UNUSED_TOKEN
  /-- `%eof` keyword. -/
  | KW_EOF
  /-- `%start` keyword. -/
  | KW_START
  /-- `%option` keyword. -/
  | KW_OPTION
  /-- `%%` separator. -/
  | PCTPCT
  /-- `::` rule-head separator. -/
  | DCOLON
  /-- `|` alternative separator. -/
  | PIPE
  /-- `=` binder separator. -/
  | EQ
  /-- A `<Type>` token-value annotation on `%token`; interior captured verbatim. -/
  | TYVAL : String → LigTok
  /-- The rest-of-line Lean type after `::`; captured verbatim, trimmed. -/
  | TYPELINE : String → LigTok
  /-- A `{ … }` production action; interior captured verbatim, trimmed. -/
  | ACTION : String → LigTok
  /-- An identifier or parameterized symbol (`list(x)` captured whole). -/
  | IDENT : String → LigTok
  /-- End of input. -/
  | EOF
  deriving Repr, Inhabited, DecidableEq

namespace LigLexer

open Frontend (Cursor)

/-- Where the lexer is in the file, which decides how the next chunk is read:
    directives vs. rules, and (inside rules) whether the next token after `::`
    is the rest-of-line type. -/
inductive Phase where
  /-- Before `%%`: the directive section. -/
  | directives
  /-- After `%%`, at a position where a rule head or the next alternative starts. -/
  | rules
  /-- Just consumed `::`; the next chunk is the rest-of-line type. -/
  | afterDColon
  deriving BEq

/-- Skip whitespace and `--`/`/- -/` comments. Mirrors `Frontend.skipWs`. -/
partial def skipWs (c : Cursor) : Cursor :=
  if c.atEnd then c
  else
    let ch := c.peek
    if ch == ' ' || ch == '\t' || ch == '\n' || ch == '\r' then skipWs c.next
    else if ch == '-' && c.next.peek == '-' then
      skipWs (Id.run do
        let mut cur := c.next.next
        while !cur.atEnd && cur.peek != '\n' do cur := cur.next
        return cur)
    else if ch == '/' && c.next.peek == '-' then
      skipWs (Id.run do
        let mut cur := c.next.next
        while !cur.atEnd && !(cur.peek == '-' && cur.next.peek == '/') do cur := cur.next
        if !cur.atEnd then cur := cur.next.next
        return cur)
    else c

/-- Capture a balanced `o … cl` block, returning the interior and the cursor past
    the closing delimiter. Assumes the cursor is at the opening delimiter. -/
def captureBalanced (c : Cursor) (o cl : Char) : Except String (String × Cursor) :=
  if c.peek != o then .error s!"expected '{o}' at byte {c.pos.byteIdx}"
  else Id.run do
    let afterOpen := c.next
    let interiorStart := afterOpen.pos
    let mut cur := afterOpen
    let mut depth := 1
    let mut prev := o
    while !cur.atEnd && depth > 0 do
      let ch := cur.peek
      match (if o == '{' then cur.skipActionAtom prev else none) with
      | some c' => prev := ' '; cur := c'
      | none =>
        prev := ch
        if ch == o then depth := depth + 1; cur := cur.next
        else if ch == cl then
          depth := depth - 1
          if depth == 0 then break else cur := cur.next
        else cur := cur.next
    if depth != 0 then
      return .error s!"unterminated '{o}…{cl}' block: the '{o}' here has no matching '{cl}' at byte {c.pos.byteIdx}"
    let interior := interiorStart.extract c.input cur.pos
    return .ok (interior, cur.next)

/-- Take the longest run satisfying `p`. -/
def takeWhile (c : Cursor) (p : Char → Bool) : String × Cursor := Id.run do
  let startPos := c.pos
  let mut cur := c
  while !cur.atEnd && p cur.peek do cur := cur.next
  return (startPos.extract c.input cur.pos, cur)

/-- Read a symbol name, optionally followed by a balanced `( … )` argument list
    (`list(x)`), returned as one string. Mirrors `Frontend.scanSymbolWithArgs`. -/
def scanSymbol (c : Cursor) : Except String (String × Cursor) := Id.run do
  let (nm, c1) := takeWhile c Cursor.isIdentCont
  if c1.peek == '(' then
    let mut cur := c1
    let mut depth := 0
    let mut out := nm
    repeat
      if cur.atEnd then return .error s!"unterminated `(` after `{nm}`: add the closing `)` at byte {c1.pos.byteIdx}"
      let ch := cur.peek
      out := out.push ch
      if ch == '(' then depth := depth + 1
      else if ch == ')' then depth := depth - 1
      cur := cur.next
      if depth == 0 then break
    return .ok (out, cur)
  else
    return .ok (nm, c1)

/-- Tokenize `.lig` source into `LigTok`s, ending with `EOF`. The phase state
    picks the right capture for the next chunk (directive keyword and its block,
    the rest-of-line type after `::`, an action body, or a symbol). -/
partial def tokenize (input : String) : Except String (List LigTok) := do
  let mut cur : Cursor := { input := input, pos := Cursor.start input }
  let mut toks : Array LigTok := #[]
  let mut phase : Phase := .directives
  repeat
    cur := skipWs cur
    if cur.atEnd then break
    let ch := cur.peek
    if phase == .afterDColon then
      -- rest-of-line type
      let (line, c1) := takeWhile cur (· != '\n')
      toks := toks.push (.TYPELINE (stripLineComment line).trimAscii.toString)
      cur := c1
      phase := .rules
    else if ch == '%' then
      if cur.next.peek == '%' then
        toks := toks.push .PCTPCT; cur := cur.next.next; phase := .rules
      else
        let (kw, c1) := takeWhile cur.next Cursor.isIdentCont
        match kw with
        | "header" =>
          match captureBalanced (skipWs c1) '{' '}' with
          | .error e => throw e
          | .ok (interior, c2) => toks := toks.push (.HEADER interior); cur := c2
        | "lexerheader" =>
          match captureBalanced (skipWs c1) '{' '}' with
          | .error e => throw e
          | .ok (interior, c2) => toks := toks.push (.LEXERHEADER interior); cur := c2
        | "lexer" =>
          match captureBalanced (skipWs c1) '{' '}' with
          | .error e => throw e
          | .ok (interior, c2) => toks := toks.push (.LEXER interior); cur := c2
        | "tokentype" => toks := toks.push .KW_TOKENTYPE; cur := c1
        | "token" => toks := toks.push .KW_TOKEN; cur := c1
        | "unused_token" => toks := toks.push .KW_UNUSED_TOKEN; cur := c1
        | "eof" => toks := toks.push .KW_EOF; cur := c1
        | "start" => toks := toks.push .KW_START; cur := c1
        | "option" => toks := toks.push .KW_OPTION; cur := c1
        | other => throw (unknownDirectiveMessage other ++ s!" at byte {cur.pos.byteIdx}")
    else if ch == ':' && cur.next.peek == ':' then
      toks := toks.push .DCOLON; cur := cur.next.next; phase := .afterDColon
    else if ch == '|' then
      toks := toks.push .PIPE; cur := cur.next
    else if ch == '=' then
      toks := toks.push .EQ; cur := cur.next
    else if ch == '<' then
      match captureBalanced cur '<' '>' with
      | .error _ =>
        throw s!"the `<` of this `%token` has no matching `>` on its line at byte {cur.pos.byteIdx}"
      | .ok (interior, c1) =>
        if interior.contains '\n' then
          throw s!"the `<` of this `%token` has no matching `>` on its line at byte {cur.pos.byteIdx}"
        toks := toks.push (.TYVAL interior.trimAscii.toString); cur := c1
    else if ch == '{' then
      match captureBalanced cur '{' '}' with
      | .error e => throw e
      | .ok (interior, c1) =>
        -- An optional Rust action `!!rust{ … }` is kept in the same token, after the marker;
        -- `assembleSurface` splits it off.
        let c2 := skipWs c1
        if c2.startsWith rustMarker then
          match captureBalanced (skipWs (c2.skip rustMarker)) '{' '}' with
          | .error e => throw ("in `!!rust{…}`: " ++ e)
          | .ok (rustBody, c3) =>
            toks := toks.push (.ACTION (interior.trimAscii.toString ++ rustMarker ++ "{" ++ rustBody ++ "}"))
            cur := c3
        else
          toks := toks.push (.ACTION interior.trimAscii.toString); cur := c1
    else if (match toks.toList.reverse with
        | .IDENT n :: .KW_OPTION :: _ => (findOption? n).any (·.value == .path)
        | _ => false : Bool) then
      -- The value of a path option (`%option gen_rust`) is a run of non-whitespace.
      let (path, c1) := takeWhile cur (fun c => !(c == ' ' || c == '\t' || c == '\n' || c == '\r'))
      toks := toks.push (.IDENT path); cur := c1
    else if (match toks.toList.reverse with
        | .IDENT n :: .KW_OPTION :: _ => (findOption? n).any (·.value == .modulePath)
        | _ => false : Bool) then
      -- The value of a module path option (`%option module_prefix`) is a dotted name.
      let (path, c1) := takeWhile cur (fun c => Cursor.isIdentCont c || c == '.')
      toks := toks.push (.IDENT path); cur := c1
    else if Cursor.isIdentStart ch then
      match scanSymbol cur with
      | .error e => throw e
      | .ok (sym, c1) => toks := toks.push (.IDENT sym); cur := c1
    else
      throw s!"unexpected character '{ch}' at byte {cur.pos.byteIdx}"
  toks := toks.push .EOF
  return toks.toList

end LigLexer

/-! ### Surface assembly

The generated `LigParser`'s actions cannot easily reproduce the imperative
post-processing of the old `parseLig` (defaulting `%tokentype`, validating that
`%eof` names a declared token, parsing the `%lexer` interior with
`scanLexerBlockBody`). So the grammar builds a flat list of `Directive`s and a
list of `Rule`s, and this pure `assembleSurface` helper folds them into a
`Surface` exactly as `parseLig` did — the one place the two frontends must agree
on defaults and validation. -/

/-- A single parsed directive, before assembly into `Surface`. Mirrors the cases
    of the directive `match` in the old `parseLig`. -/
inductive Directive where
  | header : String → Directive
  | lexerHeader : String → Directive
  | tokenType : String → Directive
  | tokens : Array TokenDecl → Directive
  | unusedTokens : Array String → Directive
  | eof : String → Directive
  | start : String → Directive
  | option : String → Option String → Directive
  | lexer : String → Directive
  deriving Repr, Inhabited

/-- Fold parsed directives + rules into a `Surface`, applying the same defaults
    and validation as the old `parseLig`. Kept in sync with `parseLig`. -/
def assembleSurface (directives : Array Directive) (rules : Array Rule) :
    Except String Surface := do
  -- The bootstrap lexer leaves `!!rust{…}` inside the type and action texts.
  let rules := rules.map fun r =>
    let (ty, rustTy) := splitRust r.ty
    { r with ty := ty, rustTy := rustTy, alts := r.alts.map fun a =>
        let (act, rust) := splitRust a.action
        { a with action := act, rustAction := rust } }
  let mut header := ""
  let mut lexerHeader := ""
  let mut tokens : Array TokenDecl := #[]
  let mut eof : Option String := none
  let mut start : Option String := none
  let mut tokenType := "Tok"
  let mut lexer : Option LexerSpec := none
  let mut options : Options := {}
  let mut unusedTokens : Array (String × Span) := #[]
  let mut seenOnce : Array String := #[]
  for d in directives do
    let kw? : Option String := match d with
      | .header _ => some "header" | .lexerHeader _ => some "lexerheader"
      | .tokenType _ => some "tokentype" | .eof _ => some "eof" | .start _ => some "start"
      | .lexer _ => some "lexer" | _ => none
    if let some kw := kw? then
      if seenOnce.contains kw then throw (repeatedDirectiveMessage kw 0)
      seenOnce := seenOnce.push kw
    match d with
    | .header h => header := h
    | .lexerHeader h => lexerHeader := h
    | .tokenType nm => tokenType := nm
    | .tokens ds => tokens := tokens ++ ds
    | .unusedTokens ns => unusedTokens := unusedTokens ++ ns.map (·, Span.dummy)
    | .eof nm => eof := some nm
    | .start nm => start := some nm
    | .option nm val =>
      match applyOption options nm val with
      | .ok o => options := o
      | .error e => throw e
    | .lexer interior =>
      let innerCur : Cursor := { input := interior, pos := ⟨0⟩ }
      match (scanLexerBlockBody Span.dummy).run innerCur |>.1 with
      | .error e => throw s!"in %lexer block: {e}"
      | .ok spec => lexer := some spec
  let some eofName := eof | throw "missing `%eof` directive: add a line such as `%eof EOF`, with `EOF` declared by a `%token EOF` line"
  let some startName := start | throw "missing `%start` directive: add a line such as `%start expr`, with a rule `expr :: T` after `%%`"
  unless tokens.any (·.name == eofName) do
    throw s!"`%eof {eofName}` names a terminal that was not declared with `%token`"
  if rules.isEmpty then throw "no grammar rules found after `%%`"
  -- The checks of `parseLig` on the text of a type.
  if let some t := tokens.find? (fun t => t.hasVal && t.ty.isEmpty) then
    throw s!"`%token <>` needs a payload type between `<` and `>`; write `%token {t.name}` for a token without a value"
  if let some r := rules.find? (·.ty.isEmpty) then
    throw s!"rule `{r.lhs}` needs a result type after `::`, as in `{r.lhs} :: Nat` (`Unit` for a rule without a value)"
  return { header := header, lexerHeader := lexerHeader, tokenType := tokenType,
           tokens := tokens, eof := eofName, start := startName, rules := rules,
           lexer := lexer, options := options, unusedTokens := unusedTokens }

/-- Result of parsing a `.lig` file: the assembled `Surface`, or an assembly
    error. A single-token alias so it drops into the generated `Option _` result
    type without a parenthesization quirk. -/
abbrev LigResult := Except String Surface

end Frontend

