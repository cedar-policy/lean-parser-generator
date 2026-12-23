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
public import Lean
public import LeanParserGenerator.Lexer.Regex
/-
The untrusted `.lig` grammar-file parser.

A `.lig` file is the input to the build-time code generator (the Menhir model: a
separate tool reads the grammar file and *writes* a `.lean` file, which `lake`
then compiles). This module parses the text into a `Surface` grammar; the
emitter (`Emit/Codegen.lean`) turns that into Lean source.

The parser is built from **hand-assembled `Lean.Parser` combinators** run
programmatically (via `ParserFn.run` over the file string) — no
`declare_syntax_cat`/global-syntax registration. Action bodies and type
annotations are captured as **verbatim source** (balanced `{ … }` / `< … >`),
never elaborated: type-checking happens only on the generated `.lean`.

Every `Surface` node carries the originating `.lig` source span (`Span`). Nothing
consumes spans yet, but they are threaded through from the start so a future
`.lig` language server can resurface generated-`.lean` diagnostics at the right
`.lig` location (see docs/DESIGN.md §9.2).

Nothing here is trusted: a bug yields a generated parser that the (future)
validator refuses to certify, or that fails to type-check.

Grammar-file syntax (Menhir/`.vy`-like):

```
%header {
import Test.Generated.CalcAst
open Calc
}
%token PLUS TIMES LPAR RPAR
%token <Int> NUM
%eof EOF
%start expr
%%
expr :: Int
  | e=expr PLUS t=term    { e + t }
  | t=term                { t }
term :: Int
  | t=term TIMES f=factor { t * f }
  | f=factor              { f }
factor :: Int
  | LPAR e=expr RPAR      { e }
  | n=NUM                 { n }
```
-/


@[expose] public section

namespace Frontend

/-- A half-open source span in the `.lig` file, as raw byte offsets. Carried on
    every `Surface` node for future `.lig` LSP diagnostics (DESIGN §9.2). -/
structure Span where
  startPos : String.Pos.Raw
  endPos : String.Pos.Raw
  deriving Repr, Inhabited, DecidableEq

/-- The empty/placeholder span (byte 0..0). -/
def Span.dummy : Span := ⟨⟨0⟩, ⟨0⟩⟩

/-- Whether a span is the placeholder, which has no position. -/
def Span.isDummy (sp : Span) : Bool := sp.startPos.byteIdx == 0 && sp.endPos.byteIdx == 0

/-- A terminal declaration: its name and its semantic Lean type (`"Unit"` for a
    valueless token). -/
structure TokenDecl where
  name : String
  /-- Lean type carried by this terminal; `"Unit"` if valueless. -/
  ty : String
  /-- Whether the token carries a value (i.e. it was declared `%token <T> …`). -/
  hasVal : Bool
  /-- Span of this token's name in the `.lig` source. -/
  span : Span := Span.dummy
  deriving Repr, Inhabited

/-- One RHS element of a production: an optional binder name and the symbol. -/
structure Elem where
  binder : Option String
  sym : String
  span : Span := Span.dummy
  deriving Repr, Inhabited

/-- One alternative of a rule: its RHS elements and the action term (verbatim,
    without the surrounding braces). -/
structure Alt where
  elems : Array Elem
  action : String
  /-- Span of the action body (between the braces) in the `.lig` source. -/
  actionSpan : Span := Span.dummy
  /-- The Rust action, from `!!rust{ … }` after the Lean action, verbatim. The Rust
      backend pastes it into the reduction of this alternative (docs/RUST_PARSER.md). -/
  rustAction : Option String := none
  deriving Repr, Inhabited

/-- One rule: an LHS nonterminal, its declared Lean type, and its alternatives. -/
structure Rule where
  lhs : String
  ty : String
  alts : Array Alt
  span : Span := Span.dummy
  /-- The Rust type of the rule's value, from `!!rust{ … }` after the Lean type. -/
  rustTy : Option String := none
  /-- True for `%extend N` in an extension file: `alts` are added to the rule `N` of the
      base grammar, and `ty` is empty. `extendSurface` removes these rules. -/
  extend : Bool := false
  deriving Repr, Inhabited

/-! ### Lexer surface (the `%lexer { … }` block)

The `.lig` file may carry a lexer definition, so one CLI invocation generates the
tokenizer alongside the parser (LALRPOP-style). Patterns are `Lexer.Regex` values
(the frontend parses the `lexre` sub-grammar into them); actions are captured
verbatim like production actions and reference `%header` Lean code. This mirrors
the ocamllex-style regex surface, scanned into data rather than elaborated. -/

/-- How a matched lexer rule moves the mode stack. `stay` is the common case;
    `push`/`pop` give ocamllex-style recursive modes. -/
inductive LexerTrans where
  /-- Stay in the current mode. -/
  | stay
  /-- Push a mode by name (resolved to an index at codegen). -/
  | push (mode : String)
  /-- Pop the current mode. -/
  | pop
  deriving Repr, Inhabited, DecidableEq

/-- One lexer rule: a pattern, an optional binder for the matched text, an action
    (verbatim Lean token expression, or `skip` = emit nothing), and a mode
    transition. -/
structure LexerRule where
  /-- The pattern this rule matches. -/
  regex : Lexer.Regex
  /-- Binder name for the matched text in the action, if any (`… as x`). -/
  binder : Option String
  /-- The action: `none` means `skip` (emit nothing); `some expr` emits the token
      that verbatim Lean expression computes. -/
  emit : Option String
  /-- The mode-stack transition. -/
  trans : LexerTrans
  span : Span := Span.dummy
  deriving Repr, Inhabited

/-- One named lexer mode: a name and its ordered rule list. Single-mode lexers have
    exactly one mode. -/
structure LexerMode where
  name : String
  rules : Array LexerRule
  span : Span := Span.dummy
  deriving Repr, Inhabited

/-- A parsed `%lexer { … }` block. Modes are in source order (the first is the
    start mode); `eof` is the optional token expression emitted at end of input. -/
structure LexerSpec where
  /-- The lexer modes, in source order (first = start). -/
  modes : Array LexerMode
  /-- The verbatim token expression to emit at end of input, if any (`eof => …`). -/
  eof : Option String := none
  /-- `rust <LeanName> => <rust::path>`: the Rust counterpart of a Lean function used in a
      lexer action. Read only by the Rust backend (docs/RUST_PARSER.md). -/
  rustFns : Array (String × String) := #[]
  /-- The `let` definitions of the block, in order. An extension block is scanned with the
      `let`s of its base in scope, and `extendSurface` appends its own. -/
  lets : Array (String × Lexer.Regex) := #[]
  span : Span := Span.dummy
  deriving Repr, Inhabited

/-- Move every span in the lexer block by `off` bytes. The block is scanned as a string
    of its own, so its spans start at 0 until they are shifted into file offsets. -/
def LexerSpec.shifted (spec : LexerSpec) (off : Nat) : LexerSpec :=
  let shift (sp : Span) : Span := ⟨⟨sp.startPos.byteIdx + off⟩, ⟨sp.endPos.byteIdx + off⟩⟩
  { spec with
    modes := spec.modes.map fun m =>
      { m with span := shift m.span, rules := m.rules.map fun r => { r with span := shift r.span } } }

/-- Code-generation options set by `%option <name>` directives in the `.lig`. These
    affect only *how* the modules are emitted (and which ones), never the grammar the
    proofs are about. Unknown option names are rejected by the parser. -/
structure Options where
  /-- The generated Rust file, relative to the `.lig`'s directory. Set by
      `%option gen_rust rust/src/generated.rs`; the default invocation then also writes
      it (docs/RUST_PARSER.md). -/
  genRust : Option String := none
  /-- When true, the executable parser writes its `actionData`/`gotoData` arrays in
      compressed source form: only the non-default cells (`.error` for actions,
      `none` for goto) are spelled out as `(index, value)` pairs, and a `buildDense`
      call fills the rest. The arrays still hold the same dense values at runtime —
      this changes only how they are *written*, not what they are — so the generated
      specification module and its `native_decide` refinement checks are unchanged;
      only the size of the emitted literal (and thus the executable parser's compile
      time / `.olean`) shrinks. Set by `%option compress_tables`. Defaults to
      `false`. -/
  compressTables : Bool := false
  /-- When true, and the grammar has a `%lexer` block, the generator also emits
      `<Base>LexerRoundtrip.lean`. The handwritten
      `<Base>LexerRoundtripSupport.lean` module supplies `renderTok`; the generated
      `render_roundtrip` theorem covers arbitrary lists whose elements satisfy the
      decidable structural `RoundtrippableTok` predicate. The current backend
      accepts only one-mode, `.stay` lexers with a skipped space separator. Set by
      `%option roundtrip_lexer`. Ignored without a `%lexer` block. Defaults to
      `false`. -/
  roundtripLexer : Bool := false
  /-- `%option parseStr`: emit the pull-based `runStream`/`parseStr` and their theorems.
      Ignored without a `%lexer` block; does not affect the Rust backend. -/
  parseStr : Bool := false
  /-- When set to a token-generator function name, the generator emits
      `<Base>ParserRoundtrip.lean` and parse-tree helpers in `<Base>Verified.lean`.
      The named `<StartTy> → List <Tok>` function comes from handwritten
      `<Base>Unparse.lean`. The generated `parse_certificate` theorem proves any
      supplied start-tree certificate; a separate handwritten proof constructs
      certificates for its printable domain. Generated and handwritten lexers are
      both supported. `none` emits no parser roundtrip module or tree helpers. -/
  roundtripParser : Option String := none
  /-- When set alongside `roundtrip_parser`, names a token renderer
      `renderTok : <Tok> → String` imported from the handwritten
      `<Base>Unparse` module. The parser roundtrip module then also defines
      `format`, `relex`, and `fullRoundtrip`. It does not prove that the renderer
      or unparser is complete; those properties belong in handwritten universal
      theorems. Without this option, only `parseRoundtrip` is emitted. -/
  roundtripFormat : Option String := none
  /-- The dotted module prefix under which the generated modules live, e.g. `calc`
      so the parser imports its lexer as `calc.CalcLexer` and a caller imports
      `calc.CalcParser`. Set by `%option module_prefix calc`. When empty (the
      default) the modules are top-level: the parser imports the bare `FooLexer` and
      the emitted module names carry no prefix. -/
  modulePrefix : String := ""
  deriving Repr, Inhabited, BEq

/-- What follows `%option <name>` in a `.lig`. -/
inductive OptionValue where
  /-- Nothing: the option is a flag. -/
  | flag
  /-- A Lean identifier (the name of a function). -/
  | ident
  /-- A dotted module path. -/
  | modulePath
  /-- A file path: a run of non-whitespace characters. -/
  | path
  deriving Repr, BEq, DecidableEq

/-- One `%option`. `optionSpecs` is the single place that defines which options exist,
    what value each takes, and how it changes `Options`. Both `.lig` parsers, the
    unknown-option message and the consistency tests read it. -/
structure OptionSpec where
  name : String
  value : OptionValue
  /-- For an option with a value: what the value is, and an example use. They are
      used in the message for a missing value. -/
  valueDescription : String := ""
  example_ : String := ""
  /-- Set the option. The string is the value, and is empty for a flag. -/
  set : Options → String → Options

/-- Every `%option` the frontend accepts. -/
def optionSpecs : List OptionSpec := [
  { name := "compress_tables", value := .flag,
    set := fun o _ => { o with compressTables := true } },
  { name := "roundtrip_lexer", value := .flag,
    set := fun o _ => { o with roundtripLexer := true } },
  { name := "parseStr", value := .flag,
    set := fun o _ => { o with parseStr := true } },
  { name := "roundtrip_parser", value := .ident,
    valueDescription := "a token-generator function name",
    example_ := "roundtrip_parser unparsePolicies",
    set := fun o v => { o with roundtripParser := some v } },
  { name := "roundtrip_format", value := .ident,
    valueDescription := "a token renderer function name",
    example_ := "roundtrip_format renderTok",
    set := fun o v => { o with roundtripFormat := some v } },
  { name := "module_prefix", value := .modulePath,
    valueDescription := "a module path",
    example_ := "module_prefix calc",
    set := fun o v => { o with modulePrefix := v } },
  { name := "gen_rust", value := .path,
    valueDescription := "a file path",
    example_ := "gen_rust rust/src/generated.rs",
    set := fun o v => { o with genRust := some v } }
]

/-- The `%option` names the frontend accepts. -/
def knownOptions : List String := optionSpecs.map (·.name)

/-- The spec of an option name, if it exists. -/
def findOption? (name : String) : Option OptionSpec :=
  optionSpecs.find? (·.name == name)

/-- The Levenshtein distance between two strings, counted in characters. -/
def editDistance (a b : String) : Nat := Id.run do
  let bs := b.toList.toArray
  let mut prev : Array Nat := Array.range (bs.size + 1)
  for ca in a.toList do
    let mut cur : Array Nat := #[prev[0]! + 1]
    for h : j in [0:bs.size] do
      let cost := if ca == bs[j] then 0 else 1
      cur := cur.push (min (min (prev[j + 1]! + 1) (cur[j]! + 1)) (prev[j]! + cost))
    prev := cur
  return prev[bs.size]!

/-- The candidate closest to `name` by `editDistance`, when it is at most 2 edits away. -/
def closestName? (name : String) (candidates : List String) : Option String :=
  let scored := candidates.map fun c => (editDistance name c, c)
  match scored.foldl (fun best x => match best with
      | none => some x
      | some b => if x.1 < b.1 then some x else some b) none with
  | some (d, c) => if d ≤ 2 then some c else none
  | none => none

/-- ` Did you mean `x`?` for the closest candidate, or the empty string. -/
def didYouMean (name : String) (candidates : List String) (render : String → String) : String :=
  match closestName? name candidates with
  | some c => s!" Did you mean `{render c}`?"
  | none => ""

/-- The `unknown %option` message, listing the accepted names. -/
def unknownOptionMessage (name : String) : String :=
  s!"unknown `%option {name}`.{didYouMean name knownOptions (s!"%option {·}")} The options are {", ".intercalate knownOptions}"

/-- The `.lig` directives, without the `%`. -/
def knownDirectives : List String :=
  ["header", "lexerheader", "tokentype", "token", "eof", "start", "option", "lexer"]

/-- The message for `%<name>` when `name` is not a directive. -/
def unknownDirectiveMessage (name : String) : String :=
  s!"unknown directive `%{name}`.{didYouMean name knownDirectives (s!"%{·}")} The directives are {", ".intercalate (knownDirectives.map (s!"%{·}"))}"

/-- The message for an option written without the value it needs. -/
def missingOptionValueMessage (spec : OptionSpec) : String :=
  s!"`%option {spec.name}` needs {spec.valueDescription} (e.g. `%option {spec.example_}`)"

/-- Apply `%option <name> [<value>]` to `o`. Both `.lig` parsers call this, so they
    accept and reject the same options with the same messages. -/
def applyOption (o : Options) (name : String) (val : Option String) : Except String Options :=
  match findOption? name with
  | none => .error (unknownOptionMessage name)
  | some spec =>
    match spec.value, val with
    | .flag, none => .ok (spec.set o "")
    | .flag, some v => .error s!"`%option {name}` takes no value (got `{v}`)"
    | _, some v => .ok (spec.set o v)
    | _, none => .error (missingOptionValueMessage spec)

/-- Where a `.lig` came from: its path, as given on the command line, and its text.
    `offset` is the position of the file in the byte space that the spans of a grammar
    share. A grammar of one file has offset 0. When a file extends another, the extension
    keeps its offsets and the base is moved past its end, so the spans of both files are
    different numbers and `Surface.originAt?` tells them apart. -/
structure LigOrigin where
  path : String
  text : String
  offset : Nat := 0
  deriving Inhabited

instance : Repr LigOrigin where
  reprPrec o _ := s!"<origin {o.path}>"

/-- The 1-based line that contains byte `b` of `text`. -/
def lineOfByte (text : String) (b : Nat) : Nat := Id.run do
  let mut line := 1
  let mut pos := 0
  for c in text.toList do
    if pos ≥ b then return line
    if c == '\n' then line := line + 1
    pos := pos + c.utf8Size
  return line

/-- A parsed `.lig` file. -/
structure Surface where
  /-- Verbatim Lean header (imports / opens / aux defs), copied into every
      generated module (parser backends and, if present, the lexer). -/
  header : String
  /-- Verbatim Lean header copied only into the generated lexer module: lexer-only
      helpers (e.g. keyword-folding functions) that the `%lexer` actions call. In
      the generated regime the lexer module owns these; the parser modules import
      the lexer module and so do not need them. -/
  lexerHeader : String := ""
  /-- The name of the user's token inductive type (from `%tokentype`; default
      `"Tok"`). Its constructors must be named exactly like the `%token`s:
      valueless tokens are nullary, value-carrying ones take one argument of the
      declared type (Menhir's `%token <T> NAME` ⇒ constructor `NAME : T → Tok`). -/
  tokenType : String
  /-- Terminal declarations, in declaration order (fixes terminal indices). -/
  tokens : Array TokenDecl
  /-- The end-of-input terminal's name. -/
  eof : String
  /-- The start nonterminal's name. -/
  start : String
  /-- The grammar rules, in source order. -/
  rules : Array Rule
  /-- The optional `%lexer { … }` block, generating a tokenizer alongside the
      parser. `none` when the `.lig` declares no lexer. -/
  lexer : Option LexerSpec := none
  /-- Code-generation options from `%option` directives. -/
  options : Options := {}
  /-- Span of the `%start` argument. -/
  startSpan : Span := Span.dummy
  /-- Span of the `%eof` argument. -/
  eofSpan : Span := Span.dummy
  /-- The span of each `%option` name, in source order. -/
  optionSpans : Array (String × Span) := #[]
  /-- The `.lig` path and text, when known. The emitters use them to name the source
      and its lines in comments of the generated modules. -/
  origin : Option LigOrigin := none
  /-- The files that the `%extends` chain merged into this grammar, nearest base first.
      Their offsets are past the end of `origin`, so no span belongs to two files. -/
  baseOrigins : Array LigOrigin := #[]
  /-- `%extends "<path>"`: the file this one extends. The path is as written, relative to
      this file. `extendSurface` clears it when it merges the base in. A file with
      this field set has an empty `eof`, and possibly an empty `start` and `tokenType`,
      which are inherited. -/
  extendsPath : Option String := none
  /-- `%lexer extend { … }`: the text of the block and the byte offset of that text in the
      file. The text is scanned by `extendSurface`, since it can use the `let`s of the base. -/
  lexerExtend : Option (String × Nat) := none
  /-- The start symbols of base grammars that an extension replaced with its own `%start`.
      They are not reported as unused nonterminals. -/
  replacedStarts : Array String := #[]
  deriving Repr, Inhabited

/-- Move a span by `n` bytes. The placeholder stays the placeholder. -/
def Span.shift (n : Nat) (sp : Span) : Span :=
  if sp.isDummy then sp else ⟨⟨sp.startPos.byteIdx + n⟩, ⟨sp.endPos.byteIdx + n⟩⟩

namespace Surface

/-- The file that a byte offset of the shared span space falls in: the one with the greatest
    offset that is not past it. -/
def originAt? (s : Surface) (b : Nat) : Option LigOrigin :=
  (s.origin.toArray ++ s.baseOrigins).foldl (init := none) fun best o =>
    if o.offset ≤ b then
      match best with
      | some p => if p.offset ≤ o.offset then some o else best
      | none => some o
    else best

/-- The file and the byte offset inside it of the start of a span, when the file is known
    and the span is not the placeholder. -/
def locate? (s : Surface) (sp : Span) : Option (LigOrigin × Nat) :=
  if sp.isDummy then none
  else (s.originAt? sp.startPos.byteIdx).map fun o => (o, sp.startPos.byteIdx - o.offset)

/-- The 1-based line of a span's start in the text of its file, when the text is known and
    the span is not the placeholder. -/
def lineOf (s : Surface) (sp : Span) : Option Nat :=
  (s.locate? sp).map fun (o, b) => lineOfByte o.text b

/-- `line N` for a span, followed by the path when the span is in a file other than the one
    that was given to the generator. Messages use it to point at another item. -/
def lineRef (s : Surface) (sp : Span) : Option String :=
  match s.locate? sp, s.lineOf sp with
  | some (o, _), some l =>
    match s.origin with
    | some root => if o.path == root.path || o.path.isEmpty then some s!"line {l}" else some s!"line {l} of {o.path}"
    | none => some s!"line {l}"
  | _, _ => none

/-- The path of the file that was given to the generator, when it is known and not empty. -/
def sourcePath? (s : Surface) : Option String :=
  s.origin.bind fun o => if o.path.isEmpty then none else some o.path

/-- A block comment `/- <path>:<line> -/ ` naming the file and `.lig` line of a span, or the
    empty string when it is not known. Generated code puts it before user text (actions)
    so that a Lean error there can be traced back to the `.lig`. The path is the one of the
    file that has the span, which is a base file for an item of the base grammar. -/
def locComment (s : Surface) (sp : Span) : String :=
  match s.locate? sp, s.lineOf sp with
  | some (o, _), some l => if o.path.isEmpty then "" else s!"/- {o.path}:{l} -/ "
  | _, _ => ""

/-- Terminal index (declaration order) of a name, if it is a declared token. -/
def termIdx (s : Surface) (name : String) : Option Nat :=
  s.tokens.findIdx? (fun (t : TokenDecl) => t.name == name)

/-- Nonterminal names in first-appearance order among the rule heads. -/
def ntNames (s : Surface) : Array String := Id.run do
  let mut acc : Array String := #[]
  for r in s.rules do
    unless acc.contains r.lhs do acc := acc.push r.lhs
  return acc

/-- Nonterminal index (first-appearance order) of a name. -/
def ntIdx (s : Surface) (name : String) : Option Nat :=
  s.ntNames.findIdx? (· == name)

end Surface

/-! ### Scanner

We parse `.lig` with a small character cursor over the input `String`, tracking a
`String.Pos.Raw` position. `Lean.Parser`'s registered term machinery is awkward to
run standalone and — more importantly — we want action bodies and type
annotations captured as **verbatim source** with balanced-brace handling, which a
direct scanner does precisely. Identifiers and structure are tokenized with the
same character classes Lean uses. -/

/-- Scanner state: the input and the current byte position. -/
structure Cursor where
  input : String
  pos : String.Pos.Raw
  deriving Inhabited

namespace Cursor

/-- Are we at (or past) the end of input? -/
def atEnd (c : Cursor) : Bool := c.pos.atEnd c.input

/-- The character at the cursor (or `'\u0000'` at end). -/
def peek (c : Cursor) : Char := if c.atEnd then default else c.pos.get c.input

/-- Advance one character. -/
def next (c : Cursor) : Cursor := { c with pos := c.pos.next c.input }

/-- Does the input continue with `p` at the cursor? -/
def startsWith (c : Cursor) (p : String) : Bool :=
  (p.toList.foldl (fun (acc : Option Cursor) ch =>
    match acc with
    | some cur => if !cur.atEnd && cur.peek == ch then some cur.next else none
    | none => none) (some c)).isSome

/-- Skip `p`, which the input is known to continue with. -/
def skip (c : Cursor) (p : String) : Cursor :=
  p.toList.foldl (fun cur _ => cur.next) c

/-- The position where scanning a `.lig` file starts: after a UTF-8 byte order mark, which
    some editors add, if there is one. -/
def start (input : String) : String.Pos.Raw :=
  if input.startsWith "\uFEFF" then ⟨3⟩ else ⟨0⟩

/-- Is `ch` a `.lig` identifier character? (Letters, digits, `_`, and `'`; we also
    allow `.` so qualified names like `Ast.Foo` scan as one token in symbol
    position — though grammar symbols are normally simple.) -/
def isIdentCont (ch : Char) : Bool :=
  ch.isAlphanum || ch == '_' || ch == '\''

/-- The run of identifier characters at the cursor. -/
def identAt (c : Cursor) : String := Id.run do
  let mut cur := c
  while !cur.atEnd && isIdentCont cur.peek do cur := cur.next
  return c.pos.extract c.input cur.pos

/-- Is `ch` a valid identifier-start character? -/
def isIdentStart (ch : Char) : Bool := ch.isAlpha || ch == '_'

/-- Skip the rest of a block comment (nesting allowed). `depth` is the number of open
    comments. Returns the cursor past the last closing delimiter, or the end of input. -/
partial def skipBlockComment (c : Cursor) (depth : Nat) : Cursor :=
  if c.atEnd then c
  else if c.peek == '-' && c.next.peek == '/' then
    if depth <= 1 then c.next.next else skipBlockComment c.next.next (depth - 1)
  else if c.peek == '/' && c.next.peek == '-' then skipBlockComment c.next.next (depth + 1)
  else skipBlockComment c.next depth

/-- Skip the body of a `"…"` string literal after its opening quote, honoring `\`
    escapes. Returns `none` when the input ends first. -/
partial def skipStringBody (c : Cursor) : Option Cursor :=
  if c.atEnd then none
  else if c.peek == '"' then some c.next
  else if c.peek == '\\' then skipStringBody c.next.next
  else skipStringBody c.next

/-- If the cursor is at a string literal, a character literal or a comment of the embedded
    Lean text of an action, return the cursor past it. `prev` is the character before the
    cursor, so that a `'` that follows an identifier character (`x'`, a Rust lifetime
    `<'a>`) is not taken as a character literal. A `{` or `}` inside these does not count
    when matching the braces of an action. -/
def skipActionAtom (c : Cursor) (prev : Char) : Option Cursor :=
  let ch := c.peek
  if ch == '"' then skipStringBody c.next
  else if ch == '-' && c.next.peek == '-' then
    some (Id.run do
      let mut cur := c.next.next
      while !cur.atEnd && cur.peek != '\n' do cur := cur.next
      return cur)
  else if ch == '/' && c.next.peek == '-' then some (skipBlockComment c.next.next 1)
  else if ch == '\'' && !isIdentCont prev then
    if c.next.peek == '\\' then
      -- an escaped character literal: the closing quote is within the next few characters
      let rec go (cur : Cursor) (fuel : Nat) : Option Cursor :=
        match fuel with
        | 0 => none
        | fuel + 1 =>
          if cur.atEnd || cur.peek == '\n' then none
          else if cur.peek == '\'' then some cur.next
          else go cur.next fuel
      go c.next.next.next 8
    else if !c.next.atEnd && c.next.next.peek == '\'' then some c.next.next.next
    else none
  else none

end Cursor

/-- A scanning step: transforms a cursor, possibly failing with a message. -/
abbrev ScanM := StateM Cursor

/-- Skip spaces, tabs, newlines, and `--` line comments and `/- … -/` block
    comments. -/
partial def skipWs : ScanM Unit := do
  let c ← get
  if c.atEnd then return
  let ch := c.peek
  if ch == ' ' || ch == '\t' || ch == '\n' || ch == '\r' then
    set c.next; skipWs
  else if ch == '-' then
    let c2 := c.next
    if c2.peek == '-' then
      let mut cur := c2.next
      while !cur.atEnd && cur.peek != '\n' do cur := cur.next
      set cur; skipWs
    else
      return
  else if ch == '/' then
    let c2 := c.next
    if c2.peek == '-' then
      let mut cur := c2.next
      while !cur.atEnd && !(cur.peek == '-' && cur.next.peek == '/') do
        cur := cur.next
      if !cur.atEnd then cur := cur.next.next
      set cur; skipWs
    else
      return
  else
    return

/-- Take the longest run of characters satisfying `p`, returning it and its span.
    Assumes the cursor is positioned at the run's start. -/
def takeWhile (p : Char → Bool) : ScanM (String × Span) := do
  let c ← get
  let startPos := c.pos
  let mut cur := c
  while !cur.atEnd && p cur.peek do cur := cur.next
  set cur
  let s := startPos.extract c.input cur.pos
  return (s, ⟨startPos, cur.pos⟩)

/-- Scan an identifier (must start with an ident-start char). Fails if none. -/
def scanIdent : ScanM (Except String (String × Span)) := do
  skipWs
  let c ← get
  if c.atEnd || !Cursor.isIdentStart c.peek then
    return .error s!"expected identifier at byte {c.pos.byteIdx}"
  let (s, sp) ← takeWhile Cursor.isIdentCont
  return .ok (s, sp)

/-- Scan a dotted module path (`calc`, `My.Project`). Like `scanIdent` but also
    accepts `.` between components. Used for `%option module_prefix`. -/
def scanModulePath : ScanM (Except String (String × Span)) := do
  skipWs
  let c ← get
  if c.atEnd || !Cursor.isIdentStart c.peek then
    return .error s!"expected a module path at byte {c.pos.byteIdx}"
  let (s, sp) ← takeWhile (fun ch => Cursor.isIdentCont ch || ch == '.')
  return .ok (s, sp)

/-- Scan a file path: a run of non-whitespace characters. Used for `%option gen_rust`. -/
def scanPathWord : ScanM (Except String (String × Span)) := do
  skipWs
  let c ← get
  -- A `%` here is the next directive, so the path is missing.
  if c.atEnd || c.peek == '%' then return .error s!"expected a file path at byte {c.pos.byteIdx}"
  let (s, sp) ← takeWhile (fun ch => !(ch == ' ' || ch == '\t' || ch == '\n' || ch == '\r'))
  if s.isEmpty then return .error s!"expected a file path at byte {c.pos.byteIdx}"
  return .ok (s, sp)

/-- Scan a path in double quotes (`%extends "base.lig"`) on one line. -/
def scanQuotedPath : ScanM (Except String (String × Span)) := do
  skipWs
  let c ← get
  if c.peek != '"' then
    return .error s!"expected a quoted path, as in `%extends \"base.lig\"` at byte {c.pos.byteIdx}"
  set c.next
  let (s, sp) ← takeWhile (fun ch => ch != '\n' && ch != '"')
  let c2 ← get
  if c2.peek != '"' || s.isEmpty then
    return .error s!"the path of `%extends` is empty or has no closing `\"` at byte {c.pos.byteIdx}"
  set c2.next
  return .ok (s, sp)

/-- Peek the next non-whitespace character without consuming it. -/
def peekTok : ScanM Char := do
  skipWs
  return (← get).peek

/-- Capture a verbatim block delimited by `o`/`cl` characters, honoring nesting,
    returning the interior text (without the outer delimiters) and its span.
    Assumes the cursor is at (whitespace before) the opening delimiter. -/
def captureBalanced (o cl : Char) : ScanM (Except String (String × Span)) := do
  skipWs
  let c ← get
  if c.peek != o then
    return .error s!"expected '{o}' at byte {c.pos.byteIdx}"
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
  let interiorEnd := cur.pos
  let interior := interiorStart.extract c.input interiorEnd
  set cur.next  -- consume the closing delimiter
  return .ok (interior, ⟨interiorStart, interiorEnd⟩)

/-- Consume the rest of the current line (verbatim), returning it trimmed of the
    trailing newline, plus its span. -/
def restOfLine : ScanM (String × Span) := do
  let c ← get
  let startPos := c.pos
  let mut cur := c
  while !cur.atEnd && cur.peek != '\n' do cur := cur.next
  set cur
  let s := startPos.extract c.input cur.pos
  return (s, ⟨startPos, cur.pos⟩)

/-- The text before a `--` line comment. The type after `::` is the rest of its line, so
    a comment there must not become part of the type. -/
def stripLineComment (line : String) : String :=
  (line.splitOn "--").headD line

/-! ### Top-level `.lig` parser

The whole parser runs in `ScanM = StateM Cursor`, threading an error through an
`Except` return where needed. We drive it to completion and read the final state. -/

/-- Read `%` followed by a directive keyword; returns the keyword (without `%`).
    Assumes `peekTok = '%'`. -/
def scanDirectiveKw : ScanM (Except String String) := do
  skipWs
  let c ← get
  if c.peek != '%' then
    return .error s!"expected '%' directive at byte {c.pos.byteIdx}"
  set c.next
  match ← scanIdent with
  | .error e => return .error e
  | .ok (kw, _) => return .ok kw

/-- Skip spaces and tabs, staying on the current line. -/
def skipBlanks : ScanM Unit := do
  let mut cur ← get
  while !cur.atEnd && (cur.peek == ' ' || cur.peek == '\t') do cur := cur.next
  set cur

/-- The text from the cursor to the end of its line, with its byte offset, when it holds
    something other than spaces, tabs and a comment. A directive takes its arguments on
    one line, so such text is a mistake in the directive. -/
def trailingText (c : Cursor) : Option (String × Nat) :=
  let (_, c) := skipBlanks.run c
  if c.atEnd || c.peek == '\n' || c.peek == '\r' || c.startsWith "--" || c.startsWith "/-" then none
  else
    let (line, _) := restOfLine.run c |>.1
    some ((stripLineComment line).trimAscii.toString, c.pos.byteIdx)

/-- Scan one `%token` body: an optional `<Type>` then one or more names, on one line. The
    cursor is just after `%token`. -/
def scanTokenDecls : ScanM (Except String (Array TokenDecl)) := do
  let kwEnd := (← get).pos.byteIdx
  skipWs
  let c ← get
  let mut ty := "Unit"
  let mut hasVal := false
  if c.peek == '<' then
    match ← captureBalanced '<' '>' with
    | .error _ =>
      return .error s!"the `<` of this `%token` has no matching `>` on its line at byte {c.pos.byteIdx}"
    | .ok (t, _) =>
      if t.contains '\n' then
        return .error s!"the `<` of this `%token` has no matching `>` on its line at byte {c.pos.byteIdx}"
      if t.trimAscii.isEmpty then
        return .error s!"`%token <>` needs a payload type between `<` and `>`; write `%token NAME` for a token without a value at byte {c.pos.byteIdx}"
      ty := t.trimAscii.toString; hasVal := true
  let mut decls : Array TokenDecl := #[]
  let mut go := true
  while go do
    skipBlanks
    let cc ← get
    if cc.atEnd || !Cursor.isIdentStart cc.peek then
      go := false
    else
      match ← scanIdent with
      | .error e => return .error e
      | .ok (nm, sp) => decls := decls.push { name := nm, ty := ty, hasVal := hasVal, span := sp }
  if decls.isEmpty then
    return .error s!"`%token` needs at least one token name, as in `%token PLUS MINUS` or `%token <Nat> NUM` at byte {kwEnd}"
  if let some (text, pos) := trailingText (← get) then
    if text.startsWith "," then
      return .error s!"`%token` names are separated by spaces, not commas at byte {pos}"
    return .error s!"unexpected `{text}` in `%token`. A `%token` line has an optional `<Type>` and then token names at byte {pos}"
  return .ok decls

/-- Read a symbol name, optionally followed by a parenthesized macro-argument list,
    e.g. `list(brace)` or `separated_list(COMMA, expr)`. The whole application is
    returned as one string; `Frontend.Macros` expands it into a concrete nonterminal
    before grammar preparation. Balanced parentheses are consumed verbatim, so a nested
    application (`list(option(x))`) is scanned here and rejected by the semantic checks. -/
def scanSymbolWithArgs : ScanM (Except String (String × Span)) := do
  match ← scanIdent with
  | .error e => return .error e
  | .ok (nm, sp) =>
    let c ← get
    if c.peek == '(' then
      -- consume a balanced parenthesized argument list verbatim into the symbol name
      let startPos := sp.startPos
      let mut cur := c
      let mut depth := 0
      let mut out := nm
      let mut endPos := c.pos
      repeat
        if cur.atEnd then return .error s!"unterminated `(` after `{nm}`: add the closing `)` at byte {c.pos.byteIdx}"
        let ch := cur.peek
        out := out.push ch
        if ch == '(' then depth := depth + 1
        else if ch == ')' then depth := depth - 1
        cur := cur.next
        endPos := cur.pos
        if depth == 0 then break
      set cur
      return .ok (out, ⟨startPos, endPos⟩)
    else
      return .ok (nm, sp)

/-- The marker that introduces a Rust counterpart: `!!rust{ … }`. -/
def rustMarker : String := "!!rust"

/-- Split `text!!rust{rust}` into `text` and `rust`. The braces after the marker
    are removed; `rust` is verbatim and trimmed. Text without a marker is returned
    unchanged. -/
def splitRust (text : String) : String × Option String :=
  match text.splitOn (rustMarker ++ "{") with
  | [only] => (only.trimAscii.toString, none)
  | before :: rest =>
    let body := (rustMarker ++ "{").intercalate rest
    let body := if body.endsWith "}" then (body.dropEnd 1).toString else body
    (before.trimAscii.toString, some body.trimAscii.toString)
  | [] => (text, none)

/-- Scan one production alternative starting just after a `|`. Reads elements
    until the `{`, then captures the balanced action body. -/
def scanAlt : ScanM (Except String Alt) := do
  let altStart := (← get).pos
  let mut elems : Array Elem := #[]
  let mut go := true
  while go do
    skipWs
    let c ← get
    if c.atEnd then
      return .error s!"unexpected end of input in this alternative: expected `\{` to start its action at byte {altStart.byteIdx}"
    if c.peek == '{' then
      go := false
    else if c.peek == '|' || c.peek == '%' then
      return .error s!"expected `\{` to start action at byte {c.pos.byteIdx}"
    else
      match ← scanSymbolWithArgs with
      | .error e => return .error e
      | .ok (first, sp1) =>
        skipWs
        let c2 ← get
        if c2.peek == '=' then
          set c2.next
          skipWs
          match ← scanSymbolWithArgs with
          | .error e => return .error e
          | .ok (symName, sp2) =>
            elems := elems.push { binder := some first, sym := symName, span := ⟨sp1.startPos, sp2.endPos⟩ }
        else
          elems := elems.push { binder := none, sym := first, span := sp1 }
  match ← captureBalanced '{' '}' with
  | .error e => return .error e
  | .ok (act, sp) =>
    -- An optional Rust action: `!!rust{ … }`.
    skipWs
    let c ← get
    if c.startsWith rustMarker then
      set (c.skip rustMarker)
      match ← captureBalanced '{' '}' with
      | .error e => return .error ("in `!!rust{…}`: " ++ e)
      | .ok (rustBody, _) =>
        return .ok { elems := elems, action := act.trimAscii.toString, actionSpan := sp,
                     rustAction := some rustBody.trimAscii.toString }
    return .ok { elems := elems, action := act.trimAscii.toString, actionSpan := sp }

/-- Scan the `|`-alternatives that follow a rule head. -/
def scanAlts : ScanM (Except String (Array Alt)) := do
  let mut alts : Array Alt := #[]
  let mut go := true
  while go do
    skipWs
    let cc ← get
    if cc.peek == '|' then
      set cc.next
      match ← scanAlt with
      | .error e => return .error e
      | .ok a => alts := alts.push a
    else
      go := false
  return .ok alts

/-- Scan a rule: a head `NT :: Type`, then one or more `|`-alternatives. -/
def scanRule : ScanM (Except String Rule) := do
  match ← scanIdent with
  | .error e => return .error s!"expected rule head: {e}"
  | .ok (lhs, sp) =>
    skipWs
    let c ← get
    if !(c.peek == ':' && c.next.peek == ':') then
      return .error s!"expected `::` after rule head `{lhs}` at byte {c.pos.byteIdx}"
    set c.next.next
    let tyPos := (← get).pos.byteIdx
    let (tyStr, _) ← restOfLine
    let (ty, rustTy) := splitRust (stripLineComment tyStr)
    if ty.isEmpty then
      return .error s!"rule `{lhs}` needs a result type after `::`, as in `{lhs} :: Nat` (`Unit` for a rule without a value) at byte {tyPos}"
    match ← scanAlts with
    | .error e => return .error e
    | .ok alts =>
      if alts.isEmpty then
        return .error s!"rule `{lhs}` has no alternatives: write at least one `| … \{ action }` after the `::` line at byte {sp.startPos.byteIdx}"
      return .ok { lhs := lhs, ty := ty, alts := alts, span := sp, rustTy := rustTy }

/-- Scan `%extend N` and its `|`-alternatives. The cursor is at the `%`. -/
def scanExtendRule : ScanM (Except String Rule) := do
  let c ← get
  set c.next
  match ← scanIdent with
  | .error e => return .error e
  | .ok _ =>
    match ← scanIdent with
    | .error e => return .error s!"expected the name of the nonterminal after `%extend`: {e}"
    | .ok (lhs, sp) =>
      match ← scanAlts with
      | .error e => return .error e
      | .ok alts =>
        if alts.isEmpty then
          return .error s!"`%extend {lhs}` has no alternatives: write at least one `| … \{ action }` after it at byte {sp.startPos.byteIdx}"
        return .ok { lhs := lhs, ty := "", alts := alts, span := sp, extend := true }

/-! ### Lexer block scanner (`%lexer { … }`)

Parses the ocamllex-style `lexre` regex sub-grammar into the hand-written scanner,
producing `Lexer.Regex` values. Precedence (tight → loose): postfix `* + ?` >
concatenation > alternation `|`. Atoms: `"str"`, `'c'`, `_` (any), `ε` (epsilon),
`( re )`, `[ … ]` / `[^ … ]` character classes, and a bare identifier that
references a `let`-bound definition. -/

/-- Decode a backslash escape (the cursor is just past the `\`). Returns the
    character and advances. Supports `n t r \ " ' 0` and `\uXXXX`. -/
def scanEscape : ScanM (Except String Char) := do
  let c ← get
  if c.atEnd then return .error "unterminated escape"
  let ch := c.peek
  set c.next
  match ch with
  | 'n' => return .ok '\n'
  | 't' => return .ok '\t'
  | 'r' => return .ok '\r'
  | '0' => return .ok (Char.ofNat 0)
  | '\\' => return .ok '\\'
  | '"' => return .ok '"'
  | '\'' => return .ok '\''
  | 'u' =>
      -- \u followed by one to four hex digits
      let mut cur ← get
      let mut n := 0
      let mut count := 0
      while count < 4 && !cur.atEnd && cur.peek.isDigit || (count < 4 && !cur.atEnd && "abcdefABCDEF".contains cur.peek) do
        let d := cur.peek
        let v := if d.isDigit then d.toNat - '0'.toNat
                 else (d.toLower.toNat - 'a'.toNat) + 10
        n := n * 16 + v
        cur := cur.next
        count := count + 1
      set cur
      if count == 0 then return .error "malformed \\u escape"
      return .ok (Char.ofNat n)
  | other =>
      -- A backslash before a letter or digit that is not an escape is almost always a
      -- regex shorthand such as `\d`, which would otherwise silently mean the letter.
      if other.toNat < 128 && other.isAlphanum then
        return .error s!"unknown escape `\\{other}`. The escapes are \\n \\t \\r \\0 \\\\ \\\" \\' and \\uXXXX, and a backslash before other punctuation stands for that character. There are no shorthand classes: write a class such as ['0'-'9']"
      return .ok other

/-- Scan a `'c'` character literal (cursor at the opening quote). -/
def scanCharLit : ScanM (Except String Char) := do
  skipWs
  let c ← get
  if c.peek != '\'' then return .error s!"expected char literal at byte {c.pos.byteIdx}"
  set c.next
  let c1 ← get
  if c1.atEnd then return .error "unterminated char literal"
  let result ←
    if c1.peek == '\\' then
      set c1.next
      match ← scanEscape with
      | .error e => return .error e
      | .ok ch => pure ch
    else
      set c1.next
      pure c1.peek
  let c2 ← get
  if c2.peek != '\'' then return .error s!"unterminated char literal at byte {c2.pos.byteIdx}"
  set c2.next
  return .ok result

/-- Scan a `"…"` string literal into its decoded characters (cursor at the opening
    quote). -/
def scanStrLit : ScanM (Except String String) := do
  skipWs
  let c ← get
  if c.peek != '"' then return .error s!"expected string literal at byte {c.pos.byteIdx}"
  set c.next
  let mut out : String := ""
  let mut cur ← get
  while !cur.atEnd && cur.peek != '"' && cur.peek != '\n' do
    if cur.peek == '\\' then
      set cur.next
      match ← scanEscape with
      | .error e => return .error e
      | .ok ch => out := out.push ch
      cur ← get
    else
      out := out.push cur.peek
      cur := cur.next
      set cur
  cur ← get
  if cur.atEnd || cur.peek == '\n' then
    -- Report the opening quote, not the end of the line or of the block.
    set c
    return .error s!"unterminated string literal: the `\"` here has no closing `\"` at byte {c.pos.byteIdx}"
  set cur.next  -- consume closing quote
  return .ok out

/-- A character-class item: a single char `'a'` or a range `'a'-'z'`, as a
    `(lo, hi)` code-point pair. -/
def scanClsItem : ScanM (Except String (Nat × Nat)) := do
  match ← scanCharLit with
  | .error e => return .error e
  | .ok lo =>
    skipWs
    let c ← get
    if c.peek == '-' then
      set c.next
      match ← scanCharLit with
      | .error e => return .error e
      | .ok hi =>
        if lo.toNat > hi.toNat then
          return .error s!"empty character range {repr lo}-{repr hi}: the lower bound is greater than the upper bound"
        return .ok (lo.toNat, hi.toNat)
    else
      return .ok (lo.toNat, lo.toNat)

/-- Lexer-definition environment: `let`-bound names to their regexes. -/
abbrev LexDefs := Array (String × Lexer.Regex)

/-- Look up a `let`-bound regex name. -/
def LexDefs.find? (ds : LexDefs) (name : String) : Option Lexer.Regex :=
  (Array.find? (fun p => p.1 == name) ds).map (·.2)

mutual
/-- Parse an alternation `re | re | …` (loosest). -/
partial def scanRegexAlt (ds : LexDefs) : ScanM (Except String Lexer.Regex) := do
  match ← scanRegexCat ds with
  | .error e => return .error e
  | .ok first =>
    let mut acc := first
    repeat
      let ch ← peekTok
      if ch == '|' then
        let c ← get; set c.next
        match ← scanRegexCat ds with
        | .error e => return .error e
        | .ok r => acc := .alt acc r
      else
        break
    return .ok acc

/-- Parse a concatenation `re re …` (tighter than `|`). Stops at `|`, `)`, `=>`,
    `as`, `}`, `|`-rule-start, or end. -/
partial def scanRegexCat (ds : LexDefs) : ScanM (Except String Lexer.Regex) := do
  match ← scanRegexPostfix ds with
  | .error e => return .error e
  | .ok first =>
    let mut acc := first
    repeat
      skipWs
      let c ← get
      let ch := c.peek
      -- Concatenation continues only if another atom can start here.
      if c.atEnd || ch == '|' || ch == ')' || ch == '}' || ch == '=' then
        break
      -- `as` keyword terminates the pattern.
      if ch == 'a' && c.next.peek == 's' && !Cursor.isIdentCont c.next.next.peek then
        break
      if ch == '"' || ch == '\'' || ch == '_' || ch == '(' || ch == '[' || ch == 'ε'
         || Cursor.isIdentStart ch then
        match ← scanRegexPostfix ds with
        | .error e => return .error e
        | .ok r => acc := .cat acc r
      else
        break
    return .ok acc

/-- Parse postfix `* + ?` applied to an atom. -/
partial def scanRegexPostfix (ds : LexDefs) : ScanM (Except String Lexer.Regex) := do
  match ← scanRegexAtom ds with
  | .error e => return .error e
  | .ok atom =>
    let mut acc := atom
    repeat
      skipWs
      let c ← get
      let ch := c.peek
      if ch == '*' then set c.next; acc := .star acc
      else if ch == '+' then set c.next; acc := Lexer.Regex.plus acc
      else if ch == '?' then set c.next; acc := Lexer.Regex.opt acc
      else break
    return .ok acc

/-- Parse a single atom. -/
partial def scanRegexAtom (ds : LexDefs) : ScanM (Except String Lexer.Regex) := do
  skipWs
  let c ← get
  let ch := c.peek
  if ch == '"' then
    match ← scanStrLit with
    | .error e => return .error e
    | .ok s => return .ok (Lexer.Regex.str s)
  else if ch == '\'' then
    match ← scanCharLit with
    | .error e => return .error e
    | .ok ch => return .ok (Lexer.Regex.char ch)
  else if ch == '_' && !Cursor.isIdentCont c.next.peek then
    set c.next; return .ok Lexer.Regex.any
  else if ch == 'ε' then
    set c.next; return .ok Lexer.Regex.epsilon
  else if ch == '(' then
    set c.next
    match ← scanRegexAlt ds with
    | .error e => return .error e
    | .ok r =>
      skipWs
      let c2 ← get
      if c2.peek != ')' then return .error s!"expected `)` at byte {c2.pos.byteIdx}"
      set c2.next
      return .ok r
  else if ch == '[' then
    set c.next
    skipWs
    let mut neg := false
    let c1 ← get
    if c1.peek == '^' then neg := true; set c1.next
    let mut items : Array (Nat × Nat) := #[]
    repeat
      skipWs
      let cc ← get
      if cc.peek == ']' then set cc.next; break
      if cc.atEnd then
        set c
        return .error s!"unterminated character class: the `[` here has no closing `]` at byte {c.pos.byteIdx}"
      match ← scanClsItem with
      | .error e => return .error e
      | .ok it => items := items.push it
    return .ok (.cls (.ranges neg items.toList))
  else if Cursor.isIdentStart ch then
    match ← scanIdent with
    | .error e => return .error e
    | .ok (nm, _) =>
      match ds.find? nm with
      | some r => return .ok r
      | none => return .error s!"unknown lexer definition `{nm}` (not introduced by `let`)"
  else
    return .error s!"expected a regex atom at byte {c.pos.byteIdx}"
end

/-- The message for a word other than `enter`/`leave` after a lexer rule's action. -/
def unexpectedAfterActionMessage (kw : String) : String :=
  let hint := if kw == "let" then "`let` definitions must come before the first rule. " else ""
  s!"unexpected `{kw}` after a lexer action. {hint}After an action only `enter <mode>` or `leave` may follow"

/-- Scan an optional mode transition after a rule's action: `enter <mode>` /
    `↓ <mode>` (push), or `leave` / `↱` (pop). Returns `stay` when none is
    present. Assumes the cursor is positioned after the action. -/
def scanLexerTrans : ScanM (Except String LexerTrans) := do
  skipWs
  let c ← get
  let ch := c.peek
  if ch == '↓' then
    set c.next
    match ← scanIdent with
    | .error e => return .error e
    | .ok (m, _) => return .ok (.push m)
  else if ch == '↱' then
    set c.next; return .ok .pop
  else if ch == 'e' && c.next.peek == 'n' then
    -- `enter <mode>`
    match ← scanIdent with
    | .error _ => return .ok .stay
    | .ok (kw, _) =>
      if kw == "enter" then
        match ← scanIdent with
        | .error e => return .error e
        | .ok (m, _) => return .ok (.push m)
      else return .error (unexpectedAfterActionMessage kw)
  else if ch == 'l' && c.next.peek == 'e' then
    match ← scanIdent with
    | .error _ => return .ok .stay
    | .ok (kw, _) =>
      if kw == "leave" then return .ok .pop
      else return .error (unexpectedAfterActionMessage kw)
  else
    return .ok .stay

/-- Scan one lexer rule starting just after a `|`: `<lexre> [as x] => { <action> }
    [transition]`. The action body is captured verbatim between braces (like a
    production action); the emit is `skip` or a token expression. A trailing
    `enter m` / `↓ m` / `leave` / `↱` moves the mode stack. -/
def scanLexerRule (ds : LexDefs) : ScanM (Except String LexerRule) := do
  let startPos := (← get).pos
  match ← scanRegexAlt ds with
  | .error e => return .error e
  | .ok regex =>
    skipWs
    let c ← get
    -- optional `as <binder>`
    let mut binder : Option String := none
    if c.peek == 'a' && c.next.peek == 's' && !Cursor.isIdentCont c.next.next.peek then
      set c.next.next
      match ← scanIdent with
      | .error e => return .error e
      | .ok (b, _) => binder := some b
    skipWs
    let c2 ← get
    if !(c2.peek == '=' && c2.next.peek == '>') then
      return .error s!"expected `=>` in lexer rule at byte {c2.pos.byteIdx}"
    set c2.next.next
    -- action: `skip` keyword, or a `{ verbatim }` token expression
    skipWs
    let c3 ← get
    let mut emit : Option String := none
    let mut endPos := c3.pos
    if c3.peek == 's' && c3.next.peek == 'k' then
      match ← scanIdent with
      | .error e => return .error e
      | .ok (kw, sp) =>
        if kw != "skip" then return .error s!"expected `skip` or `\{action}`, got `{kw}`"
        emit := none; endPos := sp.endPos
    else
      match ← captureBalanced '{' '}' with
      | .error e => return .error e
      | .ok (act, sp) => emit := some act.trimAscii.toString; endPos := sp.endPos
    match ← scanLexerTrans with
    | .error e => return .error e
    | .ok trans =>
      return .ok { regex := regex, binder := binder, emit := emit, trans := trans,
                   span := ⟨startPos, endPos⟩ }

/-- Scan a `rule <name> { | rule … }` mode block (cursor at `rule`). -/
def scanLexerModeBlock (ds : LexDefs) : ScanM (Except String LexerMode) := do
  let startPos := (← get).pos
  match ← scanIdent with
  | .error e => return .error e
  | .ok (kw, _) =>
    if kw != "rule" then return .error s!"expected `rule`, got `{kw}`"
    match ← scanIdent with
    | .error e => return .error e
    | .ok (modeName, _) =>
      skipWs
      let c ← get
      if c.peek != '{' then return .error s!"expected `\{` after `rule {modeName}`"
      set c.next
      let mut rules : Array LexerRule := #[]
      repeat
        skipWs
        let cc ← get
        if cc.peek == '}' then set cc.next; break
        if cc.peek != '|' then return .error s!"expected `|` or `}` in mode `{modeName}` at byte {cc.pos.byteIdx}"
        set cc.next
        match ← scanLexerRule ds with
        | .error e => return .error e
        | .ok r => rules := rules.push r
      let endPos := (← get).pos
      return .ok { name := modeName, rules := rules, span := ⟨startPos, endPos⟩ }

/-- Parse the interior of a `%lexer { … }` block. Supports `let name = <lexre>`
    definitions, then either `rule <mode> { … }` blocks (multi-mode) or a flat list
    of `| …` rules (single mode), followed by an optional `eof => { … }` clause, which
    comes last and at most once. `fileText` is the whole `.lig` text, used to name the line
    of the first `eof` rule when there are two. -/
partial def scanLexerBlockBody (blockSpan : Span) (fileText : String := "")
    (baseDefs : LexDefs := #[]) : ScanM (Except String LexerSpec) := do
  let mut ds : LexDefs := baseDefs
  let mut rustFns : Array (String × String) := #[]
  let mut letAt : Array (String × Nat) := #[]
  -- 1. `let` definitions and `rust` declarations
  repeat
    skipWs
    let c ← get
    if c.peek == 'r' && c.next.peek == 'u' && c.next.next.peek == 's'
       && c.next.next.next.peek == 't' && c.next.next.next.next.peek == ' ' then
      -- `rust <LeanName> => <rust::path>`
      set c.next.next.next.next
      let (line, _) ← restOfLine
      match line.splitOn "=>" with
      | [lhs, rhs] =>
        let lean := lhs.trimAscii.toString
        let path := rhs.trimAscii.toString
        if lean.isEmpty || path.isEmpty || lean.any Char.isWhitespace then
          return .error s!"expected `rust <LeanName> => <rust::path>`, got `rust {line.trimAscii.toString}`"
        rustFns := rustFns.push (lean, path)
      | _ => return .error s!"expected `rust <LeanName> => <rust::path>`, got `rust {line.trimAscii.toString}`"
    else if c.peek == 'l' && c.next.peek == 'e' && c.next.next.peek == 't'
       && !Cursor.isIdentCont c.next.next.next.peek then
      -- `let name = <lexre>`
      let _ := c.next.next.next
      set c.next.next.next
      match ← scanIdent with
      | .error e => return .error e
      | .ok (nm, _) =>
        if baseDefs.any (·.1 == nm) then
          set c
          return .error s!"`{nm}` is already defined by the base grammar; an extension cannot define a `let` name that the base defines"
        if let some (_, first) := letAt.find? (·.1 == nm) then
          set c
          let line := if fileText.isEmpty then "" else
            s!" on line {lineOfByte fileText (blockSpan.startPos.byteIdx + first)}"
          return .error s!"`{nm}` is already defined{line}; the `%lexer` block cannot define a `let` name twice"
        letAt := letAt.push (nm, c.pos.byteIdx)
        skipWs
        let ceq ← get
        if ceq.peek != '=' then return .error s!"expected `=` after `let {nm}`"
        set ceq.next
        -- Parse the definition body from the rest of the line, so a following
        -- `| rule` is not swallowed as an alternation.
        let (bodyStr, _) ← restOfLine
        let bodyCur : Cursor := { input := bodyStr.trimAscii.toString, pos := ⟨0⟩ }
        match (scanRegexAlt ds).run bodyCur |>.1 with
        | .error e => return .error s!"in `let {nm}`: {e}"
        | .ok r => ds := ds.push (nm, r)
    else
      break
  -- 2. modes: either `rule …` blocks, or a flat `| …` rule list (one implicit mode)
  let mut modes : Array LexerMode := #[]
  skipWs
  let c ← get
  if c.peek == 'r' && c.next.peek == 'u' then
    -- multi-mode: one or more `rule <name> { … }`
    repeat
      skipWs
      let cc ← get
      if cc.atEnd || cc.peek == 'e' then break  -- `eof` or end
      if cc.peek != 'r' then break
      match ← scanLexerModeBlock ds with
      | .error e => return .error e
      | .ok m => modes := modes.push m
  else if c.peek == '|' then
    -- single implicit mode: flat rule list
    let mut rules : Array LexerRule := #[]
    repeat
      skipWs
      let cc ← get
      if cc.peek != '|' then break
      set cc.next
      match ← scanLexerRule ds with
      | .error e => return .error e
      | .ok r => rules := rules.push r
    modes := #[{ name := "main", rules := rules }]
  -- 3. optional `eof => { … }`
  skipWs
  let mut eof : Option String := none
  let mut eofAt : Option Nat := none
  repeat
    let ce ← get
    if !(ce.peek == 'e' && ce.next.peek == 'o') then break
    match ← scanIdent with
    | .error e => return .error e
    | .ok (kw, _) =>
      if kw != "eof" then
        set ce
        return .error s!"expected `eof`, got `{kw}`"
      if let some first := eofAt then
        set ce
        let line := if fileText.isEmpty then "" else
          s!" (the first is on line {lineOfByte fileText (blockSpan.startPos.byteIdx + first)})"
        return .error s!"the `%lexer` block has more than one `eof` rule{line}; remove one of them"
      eofAt := some ce.pos.byteIdx
      skipWs
      let carr ← get
      if !(carr.peek == '=' && carr.next.peek == '>') then
        return .error "expected `=>` after `eof`"
      set carr.next.next
      match ← captureBalanced '{' '}' with
      | .error e => return .error e
      | .ok (act, _) => eof := some act.trimAscii.toString
      skipWs
  if modes.isEmpty then return .error "empty `%lexer` block: no rules or modes"
  let cend ← get
  unless cend.atEnd do
    return .error (if eofAt.isSome then
      "unexpected text after the `eof` rule. The `eof` rule comes last in the `%lexer` block"
      else "unexpected text in the `%lexer` block: expected a `| pattern => action` rule, a `rule <mode> { … }` block or the `eof` rule")
  return .ok { modes := modes, eof := eof, rustFns := rustFns, lets := ds.extract baseDefs.size ds.size,
               span := blockSpan }

/-- The directives that may appear at most once. `%token` and `%option` may repeat. -/
def onceDirectives : List String :=
  ["header", "lexerheader", "tokentype", "eof", "start", "lexer", "extends"]

/-- The message for a second occurrence of a directive in `onceDirectives`. -/
def repeatedDirectiveMessage (kw : String) (firstLine : Nat) : String :=
  let first := if firstLine == 0 then "" else s!" (the first is on line {firstLine})"
  s!"`%{kw}` is given more than once{first}; remove one of them"

/-- The errors on how `%extends` and `%lexer` can be combined, checked by both `.lig`
    parsers. `isExt`: the file has `%extends`; `lexer`, `lexerExtend`: which lexer blocks it has. -/
def checkExtensionDirectives (isExt lexer lexerExtend : Bool) : Option String :=
  if lexerExtend && !isExt then
    some "`%lexer extend` needs `%extends \"<base file>\"`: without a base there is no lexer to extend"
  else if lexer && isExt then
    some "a file with `%extends` cannot have a plain `%lexer` block; write `%lexer extend { … }` to add rules to the lexer of the base"
  else none

/-- Parse the whole `.lig` text into a `Surface`. -/
partial def parseLig (input : String) (_fileName : String := "<lig>") :
    Except String Surface := do
  let run {α} (m : ScanM (Except String α)) (c : Cursor) : Except String (α × Cursor) :=
    let (r, c') := m.run c
    r.map (·, c')
  let mut cur : Cursor := { input := input, pos := Cursor.start input }
  let mut header := ""
  let mut lexerHeader := ""
  let mut tokens : Array TokenDecl := #[]
  let mut eof : Option String := none
  let mut start : Option String := none
  let mut tokenType := "Tok"
  let mut sawTokenType := false
  let mut lexer : Option LexerSpec := none
  let mut extendsPath : Option String := none
  let mut lexerExtend : Option (String × Nat) := none
  let mut options : Options := {}
  let mut startSpan := Span.dummy
  let mut eofSpan := Span.dummy
  let mut optionSpans : Array (String × Span) := #[]
  -- The directives that may appear once, with the byte offset of the first occurrence.
  let mut seenOnce : Array (String × Nat) := #[]
  let mut sawSep := false
  let mut lastKw := ""
  repeat
    let (_, c1) := skipWs.run cur; cur := c1
    if cur.atEnd then break
    if cur.peek != '%' then
      if Cursor.isIdentStart cur.peek then
        let id := cur.identAt
        let rest := (⟨cur.pos.byteIdx + id.utf8ByteSize⟩ : String.Pos.Raw).extract input input.rawEndPos
        if rest.trimAsciiStart.toString.startsWith "::" then
          throw s!"expected a %-directive or `%%`. Rules start after a `%%` line: add `%%` before `{id}` at byte {cur.pos.byteIdx}"
      if lastKw == "token" && Cursor.isIdentStart cur.peek then
        throw s!"expected a %-directive or `%%`. The names of a `%token` go on its own line: start another `%token` line for `{cur.identAt}` at byte {cur.pos.byteIdx}"
      throw s!"expected a %-directive or `%%` at byte {cur.pos.byteIdx}"
    if cur.next.peek == '%' then
      cur := cur.next.next; sawSep := true; break
    let kwPos := cur.pos.byteIdx
    let (kw, c2) ← run scanDirectiveKw cur; cur := c2
    lastKw := kw
    if onceDirectives.contains kw then
      if let some (_, first) := seenOnce.find? (·.1 == kw) then
        throw (repeatedDirectiveMessage kw (lineOfByte input first) ++ s!" at byte {kwPos}")
      seenOnce := seenOnce.push (kw, kwPos)
    match kw with
    | "header" =>
      let (h, c3) ← run (captureBalanced '{' '}') cur; cur := c3
      header := h.1
    | "lexerheader" =>
      let (h, c3) ← run (captureBalanced '{' '}') cur; cur := c3
      lexerHeader := h.1
    | "tokentype" =>
      let (nm, c3) ← run scanIdent cur; cur := c3
      if let some (t, pos) := trailingText cur then
        if t.startsWith "." && pos == nm.2.endPos.byteIdx then
          let full := nm.1 ++ (t.takeWhile (fun (ch : Char) => Cursor.isIdentCont ch || ch == '.')).toString
          let last := (full.splitOn ".").getLastD full
          throw s!"`%tokentype` takes a name without a namespace (got `{full}`). Open the namespace in `%header` and write `%tokentype {last}` at byte {nm.2.startPos.byteIdx}"
        throw s!"`%tokentype` takes one name; remove `{t}` at byte {pos}"
      tokenType := nm.1; sawTokenType := true
    | "token" =>
      let (ds, c3) ← run scanTokenDecls cur; cur := c3
      tokens := tokens ++ ds
    | "eof" =>
      let (nm, c3) ← run scanIdent cur; cur := c3
      if let some (t, pos) := trailingText cur then
        throw s!"`%eof` takes one token name; remove `{t}` at byte {pos}"
      eof := some nm.1; eofSpan := nm.2
    | "start" =>
      let (nm, c3) ← run scanIdent cur; cur := c3
      if let some (t, pos) := trailingText cur then
        if t.startsWith "::" then
          throw s!"`%start` takes one nonterminal name. Its type goes on the rule, as in `{nm.1} {t}` at byte {pos}"
        throw s!"`%start` takes one nonterminal name; remove `{t}` at byte {pos}"
      start := some nm.1; startSpan := nm.2
    | "option" =>
      let (nm, c3) ← run scanIdent cur; cur := c3
      let at_ := s!" at byte {nm.2.startPos.byteIdx}"
      let some spec := findOption? nm.1
        | throw (unknownOptionMessage nm.1 ++ at_)
      if let some (_, first) := optionSpans.find? (·.1 == nm.1) then
        throw (repeatedDirectiveMessage s!"option {nm.1}" (lineOfByte input first.startPos.byteIdx) ++ at_)
      optionSpans := optionSpans.push (nm.1, nm.2)
      let val : Option String ←
        match spec.value with
        | .flag => pure none
        | kind =>
          let scan := match kind with
            | .modulePath => scanModulePath
            | .path => scanPathWord
            | _ => scanIdent
          match run scan cur with
          | .error _ => throw (missingOptionValueMessage spec ++ at_)
          | .ok (v, c4) =>
            cur := c4
            if let some (t, pos) := trailingText cur then
              if pos == v.2.endPos.byteIdx then
                let word := (t.takeWhile (fun (ch : Char) => !ch.isWhitespace)).toString
                throw s!"`{v.1}{word}` is not {spec.valueDescription}, the value of `%option {nm.1}` at byte {v.2.startPos.byteIdx}"
              throw s!"`%option {nm.1}` takes one value; remove `{t}` at byte {pos}"
            pure (some v.1)
      -- A flag takes no value: text after it is reported by `applyOption`.
      let val := match spec.value, trailingText cur with
        | .flag, some (t, _) => some t
        | _, _ => val
      match applyOption options nm.1 val with
      | .ok o => options := o
      | .error e => throw (e ++ at_)
    | "extends" =>
      let (p, c3) ← run scanQuotedPath cur; cur := c3
      if let some (t, pos) := trailingText cur then
        throw s!"`%extends` takes one quoted path; remove `{t}` at byte {pos}"
      extendsPath := some p.1
    | "lexer" =>
      let (_, c2) := skipWs.run cur
      if c2.startsWith "extend" && !Cursor.isIdentCont (c2.skip "extend").peek then
        let (blk, c3) ← run (captureBalanced '{' '}') (c2.skip "extend"); cur := c3
        lexerExtend := some (blk.1, blk.2.startPos.byteIdx)
      else
        let (blk, c3) ← run (captureBalanced '{' '}') cur; cur := c3
        let (interior, blockSpan) := blk
        -- Parse the block interior with a fresh cursor over its text.
        let innerCur : Cursor := { input := interior, pos := ⟨0⟩ }
        let off := blockSpan.startPos.byteIdx
        let (result, stop) := (scanLexerBlockBody blockSpan input).run innerCur
        match result with
        | .error e =>
            -- Offsets inside the block start at 0, so the message's own `at byte N` is not
            -- an offset in the file. Drop it and report where the scan stopped instead.
            let e := match e.splitOn " at byte " with
              | msg :: _ :: _ => msg
              | _ => e
            throw s!"in %lexer block: {e} at byte {off + stop.pos.byteIdx}"
        | .ok spec => lexer := some (spec.shifted off)
    | other => throw (unknownDirectiveMessage other ++ s!" at byte {kwPos}")
  unless sawSep do throw "missing `%%` line: the directives come first, then a line with `%%`, then the rules"
  let isExt := extendsPath.isSome
  if let some e := checkExtensionDirectives isExt lexer.isSome lexerExtend.isSome then throw e
  -- An extension inherits `%eof`, `%start` and `%tokentype` from its base.
  let eofName ← match eof with
    | some n => pure n
    | none =>
      if isExt then pure ""
      else throw "missing `%eof` directive: add a line such as `%eof EOF`, with `EOF` declared by a `%token EOF` line"
  let startName ← match start with
    | some n => pure n
    | none =>
      if isExt then pure ""
      else throw "missing `%start` directive: add a line such as `%start expr`, with a rule `expr :: T` after `%%`"
  if !isExt then
    unless tokens.any (·.name == eofName) do
      throw s!"`%eof {eofName}` names a terminal that was not declared with `%token` at byte {eofSpan.startPos.byteIdx}"
  let mut rules : Array Rule := #[]
  repeat
    let (_, c1) := skipWs.run cur; cur := c1
    if cur.atEnd then break
    if cur.peek == '%' then
      let word := cur.next.identAt
      if word == "extend" then
        if !isExt then
          throw s!"`%extend` needs `%extends \"<base file>\"` before `%%` at byte {cur.pos.byteIdx}"
        let (r, c2) ← run scanExtendRule cur; cur := c2
        rules := rules.push r
        continue
      throw s!"`%{word}` comes after `%%`: all directives go before `%%`, and only rules follow it at byte {cur.pos.byteIdx}"
    let (r, c2) ← run scanRule cur; cur := c2
    rules := rules.push r
  if rules.isEmpty && !isExt then throw "no grammar rules found after `%%`"
  return { header := header, lexerHeader := lexerHeader, tokenType := if isExt && !sawTokenType then "" else tokenType,
           tokens := tokens, eof := eofName, start := startName, rules := rules, lexer := lexer, options := options,
           startSpan, eofSpan, optionSpans, extendsPath, lexerExtend }

end Frontend
