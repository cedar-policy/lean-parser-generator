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
`test/calc/MessagesFileTest.lean`: tests of the messages-file workflow on the calculator
grammar and a one-rule grammar. They cover the parser and the compiler of messages files
(`Emit.parseMessagesFile`, `Emit.compileMessages`), with each error and warning at its line,
for syntax-error entries and for lex entries; the sentence search behind `--list-errors`
(`Emit.findSentences`), the characters it lists for lex errors (`Emit.lexTemplateChars`)
and the template it renders (`Emit.renderErrorList`); and `--update-errors`
(`Emit.renderUpdatedMessages`).

The module also defines `checkKeys`, run on the calculator by `test/calc/ErrorMessageTest.lean`
and on Cedar by `test/cedar/MessageKeyTest.lean`. It checks that the keys that the generator
computes for the sentences of a messages file are the keys of the generated parser: the
generator computes them with `Emit.sentenceKey` on the engine table `Emit.execTableOf`, built
from its own parse tables, and the generated parser looks messages up by the key that its
`diagnose` computes on its emitted `table`. This module imports no generated parser, so that
the tests of two grammars can import it.

Run with:  `lake env lean test/calc/MessagesFileTest.lean`
-/
public import LeanParserGenerator.Emit.ErrorList
public import LeanParserGenerator.Frontend.File
-- `#guard` evaluates at the meta phase, so the frontend and the compiler are also
-- `meta`-imported.
meta import LeanParserGenerator.Emit.ErrorList
meta import LeanParserGenerator.Frontend.File


public section

open Frontend Emit

/-- The calculator grammar with its lexer. The terminals are PLUS 0, TIMES 1, LPAR 2,
    RPAR 3, DIV 4, NUM 5, EOF 6, and the end marker is 7. -/
def calcGrammar : String :=
"%tokentype Tok
%token PLUS TIMES LPAR RPAR DIV
%token <Int> NUM
%token EOF
%eof EOF
%lexer {
  | ['0'-'9']+ as s => { Tok.NUM (String.toInt! s) }
  | \"+\" => { Tok.PLUS }
  | \"*\" => { Tok.TIMES }
  | \"/\" => { Tok.DIV }
  | \"(\" => { Tok.LPAR }
  | \")\" => { Tok.RPAR }
  | (' ' | '\\t' | '\\n')+ => skip
  eof => { Tok.EOF }
}
%start expr
%%
expr :: Int
  | e=expr PLUS t=term    { e + t }
  | t=term                { t }
term :: Int
  | t=term TIMES f=factor { t * f }
  | t=term DIV f=factor  { t / f }
  | f=factor              { f }
factor :: Int
  | LPAR e=expr RPAR      { e }
  | n=NUM                 { n }
"

/-- The parsed grammar and its tables, as the generator builds them. -/
def prepared? (text : String) : Option (Surface × PreparedGrammar) :=
  match parseLig text with
  | .ok s => match prepareGrammar s with
    | .ok p => some (s, p)
    | .error _ => none
  | .error _ => none

/-- The calculator grammar and its tables. -/
def calc? : Option (Surface × PreparedGrammar) := prepared? calcGrammar

/-- Parses and compiles the messages file `text` for the calculator grammar. A parse error
    is returned as a one-element array of errors. -/
def compileText (text : String) :
    Except (Array MessageDiag) (Runtime.Exec.ErrorFormat × Array MessageDiag) :=
  match calc? with
  | none => .error #[mkDiag 0 .error "the grammar does not parse"]
  | some (s, p) => match parseMessagesFile text with
    | .error (line, msg) => .error #[mkDiag line .error msg]
    | .ok f => compileMessages s p f

/-- Whether `text` contains `sub`. -/
def has (text sub : String) : Bool := (text.splitOn sub).length > 1

/-- The diagnostics of a file that does not compile. -/
def errorsOf (text : String) : Array MessageDiag :=
  match compileText text with
  | .error ds => ds
  | .ok _ => #[]

/-- The warnings of a file that compiles. -/
def warningsOf (text : String) : Array MessageDiag :=
  match compileText text with
  | .ok (_, ws) => ws
  | .error _ => #[mkDiag 0 .error "the file does not compile"]

/-- Whether the diagnostics `ds` are exactly one diagnostic, of severity `sev`, at `line`,
    whose text contains `sub`. -/
def oneDiag (ds : Array MessageDiag) (line : Nat) (sev : MessageSeverity) (sub : String) : Bool :=
  ds.size == 1 && ds.all (fun d => d.line == line && d.severity == sev && has d.text sub)

#guard calc?.isSome

/-! ### A valid file -/

def validFile : String :=
"# A user comment.
%name NUM number
%name EOF the end of the input
%group factor an operand
%group { PLUS TIMES DIV } an operator
%group { NUM RPAR DIV } a number, `)` or `/`

> EOF
## state 0
expected an expression at the start

> NUM LPAR

the number $0 cannot be followed by $found

> NUM PLUS EOF
> NUM TIMES EOF
an operand must follow `$0`;
expected $expected
$if NUM for example a number

> LPAR NUM RPAR LPAR
<YOUR SYNTAX ERROR MESSAGE HERE>
"

def valid : Runtime.Exec.ErrorFormat :=
  match compileText validFile with
  | .ok (m, _) => m
  | .error _ => default

#guard (match compileText validFile with | .ok (_, ws) => ws.isEmpty | .error _ => false)

-- One message per key; the entry with two sentences gives two keys, and the entry with
-- the placeholder text gives none.
#guard valid.messages.map (·.1) == #[0, 5, 6, 8]
#guard valid.messages[0]? == some (0, "expected an expression at the start")
#guard valid.messages[1]? == some (5, "the number $0 cannot be followed by $found")
-- The terminal of a conditional line is compiled to its index (NUM is 5).
#guard valid.messages[2]? ==
  some (6, "an operand must follow `$0`;\nexpected $expected\n$if 5 for example a number")
#guard valid.messages[2]?.map (·.2) == valid.messages[3]?.map (·.2)

-- `%name` overrides the derived names; on the `%eof` token it also names the end marker.
#guard valid.display.size == 8
#guard valid.display[5]? == some "number"
#guard valid.display[6]? == some "the end of the input"
#guard valid.display[7]? == some "the end of the input"
#guard valid.display[0]? == some "`+`"

-- A group holds FIRST of its nonterminal, in index order; a group of a set of symbols holds
-- the terminals and FIRST of the nonterminals of the set, in index order, without
-- duplicates. A terminal may be in several groups.
#guard valid.groups ==
  #[("an operand", #[2, 5]), ("an operator", #[0, 1, 4]), ("a number, `)` or `/`", #[3, 4, 5])]
#guard (match compileText "%group { factor RPAR NUM } x\n" with
  | .ok (m, ws) => ws.isEmpty && m.groups == #[("x", #[2, 3, 5])]
  | .error _ => false)

-- The parsed file keeps the directives, the comment and the entries in order.
#guard (match parseMessagesFile validFile with
  | .ok f => f.entries.size == 4 &&
      (f.entries.map (·.sentences.size)) == #[1, 1, 2, 1] &&
      (f.entries[0]?.bind (·.sentences[0]?)).bind (·.stateComment) == some (9, 0) &&
      (match f.items[0]? with | some (MessagesItem.comment c) => c == "# A user comment." | _ => false)
  | .error _ => false)

/-! ### Errors -/

#guard oneDiag (errorsOf "\n> NUM FOO\nmsg\n") 2 .error "unknown terminal `FOO`"
#guard oneDiag (errorsOf "%name FOO foo\n") 1 .error "unknown terminal `FOO`"
#guard oneDiag (errorsOf "%group exp an expression\n") 1 .error "unknown nonterminal `exp`. Did you mean `expr`?"
#guard oneDiag (errorsOf "%name NUM a\n%name NUM b\n") 2 .error "second `%name` for `NUM`; the first is at line 1"
#guard oneDiag (errorsOf "%group expr a\n%group expr b\n") 2 .error "second `%group` for `expr`"
#guard oneDiag (errorsOf "%group { PLUS FOO } x\n") 1 .error "unknown terminal or nonterminal `FOO`"
#guard oneDiag (errorsOf "%group { PLUS factr } x\n") 1 .error "Did you mean `factor`?"
#guard oneDiag (errorsOf "%group { PLUS x\n") 1 .error "has no `}`"
#guard oneDiag (errorsOf "%group { } x\n") 1 .error "at least one symbol"
#guard oneDiag (errorsOf "%group { PLUS }\n") 1 .error "needs a symbol and a text"
-- Conditional lines.
#guard oneDiag (errorsOf "> EOF\nm\n$if FOO t\n") 3 .error "unknown terminal `FOO` after `$if`"
#guard oneDiag (errorsOf "> EOF\nm\n$if NUM\n") 3 .error "needs a terminal and a text"
#guard oneDiag (errorsOf "> EOF\nm and $if NUM t\n") 2 .error "`$if` can only start a message line"
-- A sentence that the parser accepts.
#guard oneDiag (errorsOf "> NUM\nmsg\n") 1 .error "accepts this sentence"
-- A sentence rejected at its first word, before its last one.
#guard oneDiag (errorsOf "> RPAR NUM\nmsg\n") 1 .error "at its word 1 `RPAR`, before its last word"
-- With the `%eof` name written, the rejection must be at the end of input.
#guard oneDiag (errorsOf "> RPAR EOF\nmsg\n") 1 .error "before its last word"
#guard oneDiag (errorsOf "> EOF NUM\nmsg\n") 1 .error "can only be the last word"
-- Two entries with one key (state 6).
#guard oneDiag (errorsOf "> NUM PLUS EOF\nm1\n\n> NUM PLUS RPAR\nm2\n") 4 .error "like the sentence at line 1 of another entry"
#guard oneDiag (errorsOf "> EOF\nbad $foo here\n") 2 .error "unknown placeholder `$foo`"
-- The error case carries the warnings too, sorted by line.
#guard (errorsOf "> EOF\n## state 3\nbad $foo\n").map (·.line) == #[2, 3]

/-! ### Warnings -/

-- A group that contains every terminal of an earlier group never applies; so does a
-- group with the same terminals as an earlier one.
#guard oneDiag (warningsOf "%group { PLUS } a\n%group { PLUS TIMES } b\n") 2 .warning "never applies"
#guard oneDiag (warningsOf "%group factor a\n%group expr b\n") 2 .warning "group at line 1"
-- A group may be a subset of an earlier one.
#guard (warningsOf "%group { PLUS TIMES } a\n%group { PLUS } b\n").isEmpty
-- The `%eof` name in a conditional line is the end of input.
#guard (match compileText "> NUM PLUS EOF\nm\n$if EOF t\n" with
  | .ok (m, ws) => ws.isEmpty && m.messages == #[(6, "m\n$if 7 t")]
  | .error _ => false)

#guard oneDiag (warningsOf "> NUM PLUS EOF\n> NUM PLUS RPAR\nm\n") 2 .warning "of the same entry"
#guard oneDiag (warningsOf "> EOF\n## state 3\nm\n") 2 .warning "`## state 3` is out of date"
-- The stack after `NUM PLUS` has two cells, so `$2` is beyond it.
#guard oneDiag (warningsOf "> NUM PLUS EOF\nx $1\ny $2\n") 3 .warning "`$2` refers to a stack cell"
-- `$found`, `$expected`, `$$` and a lone `$` are accepted.
#guard (warningsOf "> EOF\n$found $expected $$ costs $ 5\n").isEmpty

/-! ### The placeholder text -/

#guard (match compileText "> EOF\n<YOUR SYNTAX ERROR MESSAGE HERE>\n" with
  | .ok (m, ws) => m.messages.isEmpty && ws.isEmpty
  | .error _ => false)

/-! ### Lex entries -/

-- The calculator lexer stops at `$` and at `@`, which start no token. The message of a lex
-- entry is stored under the key of each example, with `$$` replaced by `$`.
#guard (match compileText ">> 1 $ 2\n>> @\nno $$ or @ here\n" with
  | .ok (m, ws) => ws.isEmpty && m.messages.isEmpty &&
      m.lexMessages == #[(some '$', "no $ or @ here"), (some '@', "no $ or @ here")]
  | .error _ => false)
#guard oneDiag (errorsOf ">> 1 + 2\nm\n") 1 .error "reads this example without error"
#guard oneDiag (errorsOf "> EOF\n>> $\nm\n") 1 .error "not both"
#guard oneDiag (errorsOf ">> $\nm\n\n>> 1 $\nm2\n") 4 .error "like the example at line 1 of another entry"
#guard oneDiag (errorsOf ">> $\nbad $found\n") 2 .error "no placeholder"
#guard oneDiag (errorsOf ">> $\nm\n$if NUM t\n") 3 .error "no conditional line"
#guard oneDiag (warningsOf ">> $\n>> 1 $\nm\n") 2 .warning "of the same entry"
#guard (match compileText ">> $\n<YOUR SYNTAX ERROR MESSAGE HERE>\n" with
  | .ok (m, ws) => m.lexMessages.isEmpty && ws.isEmpty
  | .error _ => false)

/-! ### Syntax errors in the file -/

def parseErrorLine (text : String) : Option Nat :=
  match parseMessagesFile text with
  | .error (line, _) => some line
  | .ok _ => none

#guard parseErrorLine "# c\n>\nmsg\n" == some 2
#guard parseErrorLine "hello\n" == some 1
#guard parseErrorLine "\n> EOF\n## state 0\n" == some 2
#guard parseErrorLine "%foo x y\n" == some 1
#guard parseErrorLine "%name NUM\n" == some 1
#guard parseErrorLine ">>\nm\n" == some 1
-- Blank lines may separate the sentences from the message.
#guard parseErrorLine "> EOF\n\n> NUM PLUS EOF\n\nmsg\n" == none

/-! ### The sentence search and `--list-errors` -/

/-- A tiny grammar: `s → A`. -/
def tinyGrammar : String :=
"%tokentype Tok
%token A
%token EOF
%eof EOF
%start s
%%
s :: Nat
  | A { 0 }
"

/-- The sentence search on a grammar; empty when the grammar does not parse. -/
def listingOf (text : String) : ErrorListing :=
  match prepared? text with
  | some (s, p) => findSentences s p
  | none => default

/-- The template of `--list-errors` for a grammar. -/
def renderOf (text : String) : String :=
  match prepared? text with
  | some (s, p) => renderErrorList s p
  | none => ""

/-- Whether every listed sentence has the key it is listed under, when `sentenceKey`
    runs it again. -/
def sentencesCheck (text : String) : Bool :=
  match prepared? text with
  | some (s, p) => (findSentences s p).sentences.all fun ks =>
      match sentenceKey s p ks.words with
      | .ok e => e.shiftState == ks.key
      | .error _ => false
  | none => false

/-- Checks that the `--list-errors` template of `s` parses back, has one entry per listed
    sentence and per character of `lexTemplateChars`, and compiles with no diagnostic and
    no message. -/
def templateCompiles (s : Surface) (p : PreparedGrammar) : Bool :=
  let lexChars := match compiledLexer s with
    | .ok l => (lexTemplateChars l).size
    | .error _ => 0
  match parseMessagesFile (renderErrorList s p) with
  | .ok f =>
    f.entries.size == (findSentences s p).sentences.size + lexChars &&
    (match compileMessages s p f with
      | .ok (m, ws) => m.messages.isEmpty && m.lexMessages.isEmpty && ws.isEmpty
      | .error _ => false)
  | .error _ => false

/-- Checks `templateCompiles` on the grammar `text`. -/
def templateRoundtrip (text : String) : Bool :=
  match prepared? text with
  | some (s, p) => templateCompiles s p
  | none => false

-- The tiny grammar: state 0 rejects the end of input, and the state after `A` rejects `A`.
#guard (listingOf tinyGrammar).missing.isEmpty
#guard (listingOf tinyGrammar).sentences.map (·.key) == #[0, 1]
#guard (listingOf tinyGrammar).sentences.map (·.words) == #[["EOF"], ["A", "A"]]
#guard sentencesCheck tinyGrammar
#guard templateRoundtrip tinyGrammar

-- The calculator: every key has a sentence, each sentence reaches its key, and the
-- shortest sentences are found.
#guard (listingOf calcGrammar).missing.isEmpty
#guard (listingOf calcGrammar).sentences.size == 7
#guard (listingOf calcGrammar).sentences.any (·.words == ["NUM", "PLUS", "EOF"])
#guard (listingOf calcGrammar).sentences.any (·.words == ["LPAR", "NUM", "RPAR", "LPAR"])
#guard sentencesCheck calcGrammar
#guard templateRoundtrip calcGrammar

-- The template: the header counts, a sentence, the generated comments and the placeholder.
#guard has (renderOf calcGrammar) "## 7 error state(s), 0 of them without a sentence."
#guard has (renderOf calcGrammar) "> NUM PLUS EOF\n## sample: NUM `+` end of input\n## state 6\n## item: expr ::= expr PLUS . term\n## stack: $1 = expr, $0 = PLUS\n## expected: `(` or NUM\n<YOUR SYNTAX ERROR MESSAGE HERE>\n"
#guard has (renderOf tinyGrammar) "> EOF\n## sample: end of input\n## state 0\n## item: S' ::= . s $\n## stack: empty\n## expected: A\n"

-- A lexer with the rule `"&&"`: `&` starts a token but is no token alone, so it is listed
-- for lex errors; `a` and the blank are not.
def ampGrammar : String :=
"%tokentype Tok
%token A AND
%token EOF
%eof EOF
%lexer {
  | \"a\" => { Tok.A }
  | \"&&\" => { Tok.AND }
  | ' '+ => skip
  eof => { Tok.EOF }
}
%start s
%%
s :: Nat
  | A AND A { 0 }
"

#guard (match prepared? ampGrammar with
  | some (s, _) => (compiledLexer s).toOption.map lexTemplateChars == some #['&']
  | none => false)
#guard (match prepared? calcGrammar with
  | some (s, _) => (compiledLexer s).toOption.map lexTemplateChars == some #[]
  | none => false)
#guard has (renderOf ampGrammar) "\n>> &\n## lex error at the character '&'\n<YOUR SYNTAX ERROR MESSAGE HERE>\n"
#guard templateRoundtrip ampGrammar

/-! ### `--update-errors` -/

/-- The output of `--update-errors` on the messages file `file` of the calculator. -/
def updated (file : String) : String × UpdateStats :=
  match calc?, parseMessagesFile file with
  | some (s, p), .ok f => renderUpdatedMessages s p (compileDirectives s p f).1 f
  | _, _ => ("", default)

def oldFile : String :=
"%name NUM number
# kept comment

> NUM PLUS EOF
## state 99
## stale comment
# a user comment on the sentence
a term must follow `+`

> RPAR NUM
broken
"

-- Directives, user comments, sentences and messages are kept; the `##` lines are
-- recomputed; a failing sentence gets `## error:`; the other keys get template entries
-- (the header names the placeholder once).
#guard has (updated oldFile).1 "%name NUM number\n# kept comment\n\n> NUM PLUS EOF\n## sample: number `+` end of input\n## state 6\n"
#guard has (updated oldFile).1 "## expected: `(` or number\n# a user comment on the sentence\na term must follow `+`\n\n"
#guard !has (updated oldFile).1 "## state 99"
#guard !has (updated oldFile).1 "stale comment"
#guard has (updated oldFile).1 "> RPAR NUM\n## error: the parser rejects this sentence at its word 1 `RPAR`, before its last word\nbroken\n"
#guard (updated oldFile).2.entries == 2
#guard (updated oldFile).2.failing == 1
#guard (updated oldFile).2.appended == 6
#guard ((updated oldFile).1.splitOn "<YOUR SYNTAX ERROR MESSAGE HERE>").length == 8
-- The output parses back, and running the update again gives the same text.
#guard (match parseMessagesFile (updated oldFile).1 with
  | .ok f => f.entries.size == 8
  | .error _ => false)
#guard (updated (updated oldFile).1).1 == (updated oldFile).1

/-- The output of `--update-errors` on the messages file `file` of `ampGrammar`. -/
def updatedAmp (file : String) : String × UpdateStats :=
  match prepared? ampGrammar, parseMessagesFile file with
  | some (s, p), .ok f => renderUpdatedMessages s p (compileDirectives s p f).1 f
  | _, _ => ("", default)

-- The comment of an example is recomputed, an example that the lexer reads gets
-- `## error:`, and no template is appended for `&`, which an example covers.
#guard has (updatedAmp ">> a &\n## stale\nm\n\n>> a\nn\n").1
  ">> a &\n## lex error at the character '&'\nm\n\n>> a\n## error: the lexer reads this example without error"
#guard !has (updatedAmp ">> a &\nm\n").1 ">> &\n"
#guard (updatedAmp ">> a &\nm\n\n>> a\nn\n").2.failing == 1

/-! ### Agreement of the keys with a generated parser -/

/-- Parses the `.lig` file at `path`, expands its macros and builds its tables, as the
    generator does. Throws on a parse, macro or table error. -/
def prepareLig (path : String) : IO (Surface × PreparedGrammar) := do
  let text ← IO.FS.readFile path
  let s ← match parseLig text with
    | .ok s => pure s
    | .error e => throw (IO.userError s!"{path}: {e}")
  let s ← match Frontend.Macros.expandMacros s with
    | .ok s => pure s
    | .error e => throw (IO.userError s!"{path}: {e}")
  match prepareGrammar s with
  | .ok p => pure (s, p)
  | .error e => throw (IO.userError s!"{path}: {e}")

/-- Checks that the emitted table `emitted`, whose flat form `flat` gives the row widths,
    has the states, end marker, actions, gotos, default reductions and production shapes of
    `execTableOf prepared`, that every key has a sentence and the `--list-errors` template
    compiles (`templateCompiles`), and that every sentence that `findSentences` lists has its
    key when `Runtime.Exec.diagnose` runs it on the states of `emitted`. Throws a description of
    the first difference. -/
def checkKeys {V : Type} (name : String) (s : Surface) (prepared : PreparedGrammar)
    (flat : Runtime.Exec.FlatTable V) (emitted : Runtime.Exec.ExecTable V) : IO Unit := do
  let gen := execTableOf prepared
  let fail (what : String) : IO Unit := throw (IO.userError s!"{name}: {what}")
  unless gen.numStates == emitted.numStates do fail "the numbers of states differ"
  unless gen.startState == emitted.startState do fail "the start states differ"
  unless gen.eof.1 == emitted.eof.1 do fail "the end markers differ"
  unless prepared.source.numTerminals + 1 == flat.actWidth do fail "the action widths differ"
  for st in [0:gen.numStates] do
    for t in [0:flat.actWidth] do
      unless gen.action st t == emitted.action st t do
        fail s!"the actions of state {st} on terminal {t} differ"
    for n in [0:flat.gotoWidth] do
      unless gen.goto st n == emitted.goto st n do
        fail s!"the gotos of state {st} on nonterminal {n} differ"
    unless gen.defaultReduce st == emitted.defaultReduce st do
      fail s!"the default reductions of state {st} differ"
  for p in [0:flat.lhsData.size] do
    unless gen.prodLhs p == emitted.prodLhs p && gen.prodRhsLen p == emitted.prodRhsLen p do
      fail s!"the shapes of production {p} differ"
  -- The same tables over `Unit` values, so that `diagnose` runs on the emitted states
  -- without semantic values.
  let states : Runtime.Exec.ExecTable Unit :=
    { numStates := emitted.numStates, startState := emitted.startState,
      eof := (emitted.eof.1, ()), action := emitted.action, goto := emitted.goto,
      defaultReduce := emitted.defaultReduce, prodLhs := emitted.prodLhs,
      prodRhsLen := emitted.prodRhsLen, sem := fun _ _ _ => () }
  let listing := findSentences s prepared
  unless listing.missing.isEmpty do fail "some key has no sentence"
  unless templateCompiles s prepared do fail "the `--list-errors` template does not compile cleanly"
  for ks in listing.sentences do
    let ts ← match sentenceTerminals s ks.words with
      | .ok (ts, _) => pure ts
      | .error e => throw (IO.userError s!"{name}: {e}")
    match Runtime.Exec.diagnose states flat.actWidth (ts.map (·, ())) with
    | .error e =>
      unless e.shiftState == ks.key do
        fail s!"the sentence {ks.words} has key {e.shiftState}, listed as {ks.key}"
    | _ => fail s!"the sentence {ks.words} does not end in a syntax error"
  IO.println s!"{name}: tables agree, {listing.sentences.size} sentences have their keys"

#eval IO.println "All messages-file tests passed."
