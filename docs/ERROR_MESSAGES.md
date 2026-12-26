# Syntax-error messages

A generated parser reports a syntax error with its location, the offending token and the
terminals it expected, or with a message that the grammar author wrote for the situation in
a *messages file*. The file can also give messages for lex errors. The design follows
Menhir's error reporting (F. Pottier, *Reachability and error diagnosis in LR(1) parsers*,
2016); the file format is our own. For the Cedar policy `permit(principal, action,
resource) when { };`, release 0.1.1 printed the state number 86 and 28 token names; the
message is now

```text
2:8: syntax error: expected an expression in the body of `when { ... }`; found `}`
```

## Definitions

The tables use *default reductions*: a state whose only action is one reduction reduces
without reading the lookahead. After a token is shifted, the parser may reduce several times
before it rejects the next token, and the *rejecting state* is then a state of another rule,
shared by many contexts. The tables are those of the verified pipeline and are not changed
for error reporting, so messages are keyed as follows.

The *stack after the last shift* of a syntax error is the parse stack right after the shift
of the last token consumed before the error, or the stack with only the start state when no
token was consumed. The *key* of the error is the state on top of that stack. In the Cedar
grammar, after `permit(principal, action, resource)` and the end of input, the key is the
state reached by shifting `)` (37) and the rejecting state is 43, reached by reducing the
empty list of conditions.

The *expected terminals* are the terminals `t` that the parser shifts or accepts from the
stack after the last shift, after the reductions that `t` triggers. They are computed from
the tables alone (`Runtime.Exec.canShiftAfter`).

A *sentence* is a list of terminals that the parser rejects, read as the input followed by
the end of input. Its key is the key of its syntax error.

The *display name* of a terminal is, in order of precedence: its `%name` in the messages
file; the literal in backquotes (`` `}` ``) when the `%lexer` block has exactly one rule for
the terminal, with a string-literal pattern and a bare constructor as action
(`"}" => { Tok.RBRACE }`); the token name of the `.lig`. The end of input is
`end of input`.

A *group* is a label for a set of terminals: `%group N label` takes FIRST(`N`), and
`%group { S1 S2 … } label` takes the union of the terminals `Si` and of FIRST(`Si`) for the
nonterminals `Si`. An expected list is rendered by trying the groups in file order; a group
*applies* when all its terminals are expected and none is covered by a group applied before
it, and its terminals are then replaced by its label. A group for a smaller set, written
after a group for a larger one, therefore applies where only the smaller set is expected.

## The default text

Without a message for the key, a syntax error is rendered as

```text
LOC: syntax error: unexpected FOUND; expected LIST
```

LOC is `line:col` of the offending token when the source text is known, and `token N`
otherwise, with `N` the number of tokens consumed. FOUND is the display name of the
offending token followed by its source text in backquotes, unless the display name is that
text: `` identifier `foo` ``, `` `}` ``, `end of input`. LIST is the labels of the applied
groups, then the display names of the other expected terminals in index order, with
`end of input` last, joined as `a`, `a or b`, `a, b or c`; it is left out, with its `;`,
when no terminal is expected. On `test/calc/calc.lig`:

```text
1:3: syntax error: unexpected NUM `2`; expected `+`, `*`, `/` or end of input
```

A lex error is rendered by `Lexer.LexError.format` as
`LINE:COL: lex error: unexpected character 'c'`, with the character escaped as in a Rust
character literal (`'\''`, `'\\'`, `'\n'`, `'\u{1b}'`).

## The messages file

A grammar names its messages file with `%option messages <path>`, relative to the directory
of the `.lig`. The path starts with a name, not with `.` or `/`, which the bootstrap frontend
does not read. The generator reads and checks the file at every generation and compiles it
into the generated Lean parser module and Rust file. In this repository the `genTargets`
entry of the grammar lists the file in `inputs`, so `lake build parsers` regenerates the
grammar when the file changes.

The file is line based:

- `#` starts a comment. `##` starts a generated comment, rewritten by `--update-errors`;
  only its form `## state N`, the key of the sentence before it, is read.
- `%name TOKEN text` sets the display name of `TOKEN` (of the end of input for the `%eof`
  token).
- `%group N text` and `%group { S1 S2 … } text` declare groups. The `%eof` token name
  stands for the end of input.
- An *entry* is one or more sentence lines `> T1 T2 …` (terminal names; the `%eof` token
  name may end the sentence), then the message: the following lines up to a blank line.
  The message `<YOUR SYNTAX ERROR MESSAGE HERE>` counts as none.
- A *lex entry* is one or more example lines `>> TEXT`, then the message.

The generator runs each sentence through the parse tables, with the engine code of the
generated parsers, and attaches the message to the key of the sentence. The keys are
recomputed at every generation, so a grammar edit that renumbers the states cannot attach a
message to the wrong state. Sentences are written in terminal names because the token of a
lexer rule can be computed by Lean code that the generator does not run.

An excerpt of `test/cedar/cedar.messages`:

```text
%name IDENTIFIER identifier
%group expr an expression
%group rel_op a comparison operator

> PERMIT LPAREN RPAREN WHEN LBRACE RBRACE
## sample: `permit` `(` `)` `when` `{` `}`
## state 86
## stack: $8 = list_policy, $7 = list_annotation, $6 = any_ident, $5 = LPAREN, $4 = variable_def_list, $3 = RPAREN, $2 = list_cond, $1 = any_ident, $0 = LBRACE
## expected: an expression
expected an expression in the body of `$1 { ... }`; found $found
```

### Placeholders and conditional lines

A message is a template, rendered as `LOC: syntax error: MESSAGE`:

- `$0`, `$1`, … are the source text of the cells of the stack after the last shift,
  counted from the top (`$0` is the last consumed token). A missing cell, a cell with an
  empty word, and every cell when no source text is given, expand to the empty text.
- `$found` and `$expected` are FOUND and LIST of the default text; `$$` is `$`.

In the entry above `$1` is the condition keyword, so `unless { }` gets
``expected an expression in the body of `unless { ... }`; found `}` ``.

A key is shared by every context that reaches its state. A line `$if TERMINAL text` is
shown as `text` only when `TERMINAL` is expected, which selects contexts. In Cedar, the
state after `forbid` is reached at the start of a policy, where `(` is expected, and, after
a policy without its `;`, as the keyword of a condition of that policy, where `{` is
expected. The entry

```text
unexpected $found after `$0`; expected $expected
$if LBRACE hint: if `$0` starts a new policy, end the policy before it with `;`
```

gives the hint only in the second case:

```text
4:7: syntax error: unexpected `(` after `forbid`; expected `{`
hint: if `forbid` starts a new policy, end the policy before it with `;`
```

### Lex entries

The *key* of a lex error is the character at its position, or the end of the input. The
lexer reports an error at the start of a token that no rule of the current mode reads, or
at the end of the input in a mode other than the start mode. The generator lexes each
example with DFAs built from the `%lexer` block and attaches the message to the key of the
example's lex error. A lex message is plain text, rendered as `LINE:COL: lex error:
MESSAGE`. From `cedar.messages`:

```text
>> "alice
## lex error at the character '"'
unterminated string literal
hint: a string literal ends at the next `"` that is not escaped by `\`
```

### Checks

The generator stops with an error (exit code 1, nothing written) on: an unreadable file or
line; an unknown terminal, nonterminal or symbol, with a suggestion of a close name; a
second `%name` or `%group N` for the same symbol; a sentence that the parser accepts, that
runs out of fuel or that is rejected before its last terminal; an example that lexes
without error; two entries with the same key; an unknown placeholder; a malformed `$if`
line; and a placeholder or `$if` line in a lex entry. It warns about a group that can never
apply, two sentences of one entry with the same key, an out-of-date `## state N` comment,
and a `$i` beyond the depth of the stack. A key without an entry is not reported at
generation; `--update-errors` counts these.

## Listing and updating the error states

`leanparsergenerator --list-errors g.lig` prints to stdout a messages file with one entry
for every key, using the `%name` and `%group` lines of the grammar's messages file. For
`test/calc/calc.lig`:

```text
> NUM PLUS EOF
## sample: NUM `+` end of input
## state 6
## item: expr ::= expr PLUS . term
## stack: $1 = expr, $0 = PLUS
## expected: `(` or NUM
<YOUR SYNTAX ERROR MESSAGE HERE>
```

The sentences are found by a breadth-first search over the stacks after a shift, run with
`Runtime.Exec.step` on the generator's tables and keeping at most 8 stacks per pair of top
two states. The first stack with top state `k` that rejects some terminal gives the sentence
of `k`, and the sentence is kept only if `Runtime.Exec.diagnose` gives it the key `k` when
run from the start. A key that the search does not reach is listed as
`## no sentence found for state K`; this happens on no grammar under `test/`. The listing
also has a lex entry for every character on which the start state of the lexer's start mode
moves to a state that accepts no rule (on Cedar: `"`, `&`, `?`, `|`). Characters that start
no token, such as `'` and `#` in Cedar, are not listed.

`leanparsergenerator --update-errors g.lig` prints the grammar's messages file with its
`##` comments recomputed, a `## error: REASON` comment under every sentence or example that
no longer gives an error, and a template entry for every key without an entry, and prints
the counts on stderr. After a grammar change: run it, read the `## error:` lines and the new
templates, edit the file, and regenerate. Neither command writes files.

## The Lean API

The runtime layer is
[`LeanParserGenerator/Runtime/Diagnostic.lean`](../LeanParserGenerator/Runtime/Diagnostic.lean),
namespace `Runtime.Exec`. A `ParseError` has the rejecting `state`, the `lookahead`
terminal, the `position` (tokens consumed), the `expected` terminals, the key `shiftState`,
the `span` of the offending token, and the `stack` after the last shift (top first, each
cell a state and the span of its word). When that stack cannot be recovered within the
fuel, `shiftState` is the rejecting state and `stack` the stack of the rejecting step.
`ErrorFormat` holds the compiled display names, messages and groups of a grammar, and
`ParseError.render e fmt source` produces the text.

Every generated parser module defines, besides `parse`:

```lean
def errorFormat : Runtime.Exec.ErrorFormat           -- compiled from the messages file
def terminalName : Nat → String                       -- declared token names
def diagnose (input : List (Runtime.Positioned Tok)) (logNSteps : Nat := 20) :
    Runtime.Exec.Diagnostic StartTy                    -- StartTy: the type of the %start rule
def diagnoseSpanned (input : List (Runtime.Positioned Tok)) (logNSteps : Nat := 20) :
    Runtime.Exec.Diagnostic StartTy × Option Runtime.Span
def errorMessage (input : List (Runtime.Positioned Tok)) (source : String := "")
    (messages : Nat → Option String := errorFormat.message) (logNSteps : Nat := 20) :
    Option String
-- with a %lexer block:
def diagnoseStr (input : String) (logNSteps : Nat := 20) :
    Except Lexer.LexError (Runtime.Exec.Diagnostic StartTy)
def errorMessageStr (input : String) (logNSteps : Nat := 20) : Option String
```

`diagnose` returns `.ok v` with the value of `parse`, `.error e`, `.timeout` or
`.internal msg`. `errorMessage` returns `none` when the input parses or the fuel runs out.
`errorMessageStr` lexes the string with the generated `tokenize` and returns `none` when it
parses, and otherwise the lex error or the syntax error rendered with the source and the
messages file; `parseStr` returns `none` for both kinds of error, so `errorMessageStr`
tells them apart.

```lean
#eval CedarParser.errorMessageStr "@id(42)\npermit(principal, action, resource);"
-- some "1:5: syntax error: the value of the annotation `@id` must be a string literal,
--       as in `@id(\"...\")`; found integer `42`"
```

## The Rust API

A generated Rust file holds the same compiled data as static arrays and the functions
`terminal_display`, `message_template`, `diagnose_from`, `diagnose`, `render_error`,
`error_message`, and, with a `%lexer` block, `format_lex_error` and `error_message_str`
([`USING_RUST_GENERATOR.md`](USING_RUST_GENERATOR.md) gives their signatures and an
example). `ParseError` and the parse functions are unchanged, so a successful parse runs the
same code. After an error, `diagnose_from` reads a fresh token source again up to the
offending token, keeping only states and spans, and returns a `Diagnosis` with the key, the
cells, the span and the expected terminals; a caller of `parse_str` passes a new `Lexer`
over the same text and keeps no tokens. The texts equal the Lean texts, except that Rust
writes `line:col` where Lean writes `token N` for a token slice without the end-of-input
token, and has no timeout text, since it has no fuel.

## Guarantee

For every table, terminal count, input, fuel `logN` and span projection `spanOf`,
`diagnose tbl numTerminals input logN spanOf` returns `.ok`, `.error`, `.timeout` or
`.internal` exactly when `Runtime.Exec.run tbl input logN` returns `.ok`, `.reject`,
`.timeout` or `.err` (`diagnose_run_agrees`, `Runtime/Diagnostic.lean`). With
`parserRunRefines` of each `*Verified` module, a syntax error is reported exactly when the
parser rejects the input.

The content of a `ParseError` is tested, not proved: that `expected` is the set of
terminals accepted after the last consumed token, that `shiftState`, `stack` and `span`
are those of the stack after the last shift, that the generator's keys are those of the
emitted tables, and that the Rust `Diagnosis` equals the Lean `ParseError`. The messages
file changes no table, no `run` or `step`, and nothing in the `*Verified` modules.

## Limitations

A state reached in many contexts, such as the state after an identifier, cannot have a
message that is right in all of them; a conditional line separates contexts only when they
expect different terminals. The key of a lex error is its character only, so two tokens that
start with the same character and fail differently share a message (in Cedar, a string
without its closing `"` and one with a `\` before a line break), and in a lexer with several
modes an entry applies in every mode. A finer lex key needs a new field of
`Lexer.LexError`, which is in the statements of the lexer theorems. The Rust lexer also
fails when a Rust action returns `None`, which the Lean lexer cannot; a lex entry for the
first character of such a token applies in Rust only.

## Examples

[`test/cedar/errors`](../test/cedar/errors/README.md) holds 41 Cedar policies with one
mistake each, with their 0.1.1 and current messages; the Lean and Rust messages are equal.
[`test/cedarschema/errors`](../test/cedarschema/errors/README.md) and
[`test/cedarentities/errors`](../test/cedarentities/errors/README.md) hold 20 Cedar
schemas and 20 entity files (Lean only), with the default and current messages. Some rows:

| Input | Before | Current message |
| --- | --- | --- |
| `@id(42)` `permit(principal, action, resource);` | `1:5: unexpected NUMBER; expected one of: STRINGLIT (in parser state 31)` | ``1:5: syntax error: the value of the annotation `@id` must be a string literal, as in `@id("...")`; found integer `42` `` |
| `permit(principal action, resource);` | `1:18: unexpected ACTION; expected one of: IN, IS, COMMA, COLON, RPAREN, EQ, NEQ, LT, LEQ, GEQ, GT, SINGLE_EQ (in parser state 34)` | ``1:18: syntax error: unexpected `action`; expected a comparison operator, `is`, `,`, `:` or `)` `` |
| `entity User {` `name: ,` `};` | ``2:9: syntax error: unexpected `,`; expected NAMESPACE, ENTITY, IN, TYPE, SET, APPLIESTO, PRINCIPAL, ACTION, RESOURCE, CONTEXT, ATTRIBUTES, TAGS, LONG, STRING, BOOL, ENUM, IDENTIFIER or `{` `` | ``2:9: syntax error: expected the type of the attribute `name` after `:`; found `,` `` |
| `instance User::alice;` | ``1:21: syntax error: unexpected `;`; expected `::` `` | ``1:21: syntax error: expected `::` after `alice`; found `;` `` ``hint: an entity id is a string literal: if `alice` is the id, write it `"alice"` `` |

## Tests

- `test/calc/ErrorMessageTest.lean`: the Lean API on the calculator: expected lists after
  default reductions, keys, stack cells and spans, placeholders, conditional lines, groups,
  the default text, and lex-error escaping; and the key check below on the calculator.
- `test/calc/MessagesFileTest.lean`: the messages-file parser and compiler, every error and
  warning, the sentence search, `--list-errors` and `--update-errors`.
- `test/cedar/MessageKeyTest.lean`, `test/cedarschema/MessageKeyTest.lean`,
  `test/cedarentities/MessageKeyTest.lean`: the generator's tables equal the emitted tables,
  every key has a sentence, the `--list-errors` template compiles, and every sentence has
  its key under the emitted tables.
- `lake exe cedar-error-demo --check test/cedar/errors/messages.expected test/cedar/errors`,
  and `cedarschema-error-demo`, `cedarentities-error-demo` on their directories: the Lean
  messages of the examples. CI runs the three.
- `test/cedar/rust/tests/error_messages.rs` and `test/rustactions/rust/tests/error_messages.rs`:
  the Rust messages against the Lean ones, and `diagnose_from` over a new `Lexer` against
  `diagnose` over the tokens.
- `test/cli/CliTest.lean`: the two commands and the generator's checks on a messages file.

The Lean tests are in the `ParserTests` library.
