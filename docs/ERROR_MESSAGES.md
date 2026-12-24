# Syntax-error messages

A generated parser reports a syntax error with its location, the offending token, and the
terminals it expected there, or with a message written by the grammar author for the
situation. This document describes how those messages are computed, the messages file in
which the author writes them, the commands that maintain that file, the Lean and Rust API,
and what is proved about it. The design follows Menhir's error reporting (F. Pottier,
*Reachability and error diagnosis in LR(1) parsers*, 2016); the file format is our own.

## The problem

An LR parser detects a syntax error when the action table has no entry for the state on
top of the stack and the lookahead terminal. The state number alone does not make a
message: a user needs the location, the token that was found, what could have come instead,
and, for frequent mistakes, an explanation in the terms of the language. For the Cedar
policy `permit(principal, action, resource) when { };`, written on two lines, the parser of
release 0.1.1 printed the state number 86 and a list of 28 token names; the message we want
is

```text
2:8: syntax error: expected an expression in the body of `when { ... }`; found `}`
```

Two properties of the parser shape the solution. First, the tables use *default
reductions*: a state whose only action is one reduction reduces without looking at the
lookahead. After a token is shifted, the parser may therefore reduce several times before it
finds that the next token is wrong, and the state that rejects it is a state of a different
rule, shared by many contexts. Second, the tables and the automaton construction are fixed
by the verified pipeline and are not changed for error reporting.

## Definitions

We define the *stack after the last shift* of a syntax error as the parse stack right after
the shift of the last token that the parser consumed before the error. When no token was
consumed, it is the stack that holds only the start state.

The *key* of a syntax error is the state on top of the stack after the last shift (the start
state when no token was consumed). Messages are looked up by the key. The key differs from
the *rejecting state*, the state in which the action table has no entry for the lookahead,
when default reductions ran between the shift and the rejection. For example, in the Cedar
grammar, after `permit(principal, action, resource)` and the end of input, the key is the
state reached by shifting `)` (state 37), and the rejecting state is a state reached after
the reduction of the empty list of conditions (state 43).

The *expected terminals* of a syntax error are the terminals `t` such that, from the stack
after the last shift, the parser shifts or accepts `t` after the reductions that `t`
triggers. They are computed from the tables alone (`Runtime.Exec.canShiftAfter`); no
semantic action runs.

A *sentence* is a list of terminals that the parser rejects, read as the input followed by
the end of input. The key of a sentence is the key of its syntax error.

The *display name* of a terminal is the text that stands for it in a message. It is, in
order of precedence: the name given by `%name` in the messages file; otherwise, when the
`%lexer` block has exactly one rule for the terminal whose pattern is a string literal and
whose action is a bare constructor of that terminal (`"}" => { Tok.RBRACE }`), that literal
in backquotes (`` `}` ``); otherwise the token name declared in the `.lig`. The end of input
is `end of input`.

A *group* is a pair of a set of terminals and a label, declared in the messages file by
`%group N label`, whose terminals are FIRST(`N`) for a nonterminal `N`, or by
`%group { S1 S2 … } label`, whose terminals are the union over the symbols `Si` of `Si`
itself when `Si` is a terminal and of FIRST(`Si`) when it is a nonterminal. When an
expected list is rendered, the groups are tried in file order, and a group *applies* when
every one of its terminals is expected and not covered by a group applied before it. The
terminals of an applied group are then *covered*, and they are replaced by its label. A
terminal may belong to several groups. Of two groups with a common terminal, at most one
applies to a given list, the first in file order whose terminals are all expected; so a
group for a smaller set, written after a group for a larger one, applies where only the
smaller set is expected. For example, the Cedar messages file has three operator groups:
all the operators that can follow an expression, the member access `.`
included; the same set without `has`, `like` and `is`, which cannot follow an operand of
`in` or of a comparison; and the same set without the comparison operators either, which
cannot follow `e has a`. The call `(` and the index `[` can also follow an expression but
are not operators, so each of the three groups holds them too, and its label is
`` an operator, `(`, `[` ``: the list ``expected an operator, `(`, `[` or `}` `` names them
after the operators.

## The default text

Without a message for the key, a syntax error is rendered as

```text
LOC: syntax error: unexpected FOUND; expected LIST
```

or `LOC: syntax error: unexpected FOUND` when no terminal is expected. LOC is the 1-based
`line:col` of the offending token when the source text is known, and `token N` otherwise,
with `N` the number of tokens consumed before the error. FOUND is the display name of the
offending token followed by its source text in backquotes, unless the display name is
already that text in backquotes: `` identifier `foo` ``, `` `}` ``, `end of input`. LIST is
the labels of the applied groups in file order, then the display names of the other
expected terminals in index order, with `end of input` last and duplicates dropped, joined
as `a`, `a or b`, or `a, b or c`. On the calculator grammar of `test/calc/calc.lig`:

```text
1:3: syntax error: unexpected NUM `2`; expected `+`, `*`, `/` or end of input
```

A lex error is rendered by `Lexer.LexError.format` as
`LINE:COL: lex error: unexpected character 'c'`, so that a caller can print both kinds the
same way. The character is escaped as in a Rust character literal (`Lexer.escapeChar`):
`\'` for the single quote, `\\` for the backslash, `\n`, `\r` and `\t`, and `\u{X}` (`X`
the code point in lowercase hexadecimal) for the other control characters, U+0000 to
U+001F and U+007F to U+009F. A single quote is therefore reported as
`unexpected character '\''`.

## The messages file

A grammar names its messages file with `%option messages <path>`, where the path is
relative to the directory of the `.lig` file. The path must start with a name, not with
`.` or `/`, because the bootstrap frontend of the generator does not read a path that
starts with either. The generator reads the file at every
generation, checks it, and compiles its display names, groups and messages into the
generated Lean parser module and the generated Rust file. In this repository, `lake build
parsers` regenerates the outputs of a grammar when its messages file is newer than them; the
`genTargets` entry of the grammar in `lakefile.lean` lists the file in `inputs`.

The file is line based.

- A line that starts with `#` is a comment. A line that starts with `##` is a generated
  comment: `--update-errors` rewrites it, and the compiler reads only its `## state N`
  form, which records the key of the sentence before it.
- `%name TOKEN text` sets the display name of the terminal `TOKEN` to `text`, the rest of
  the line. On the `%eof` token it sets the display name of the end of input.
- `%group nonterminal text` declares a group with the label `text` and the terminals of
  FIRST of the nonterminal. `%group { S1 S2 … } text` declares a group with the label
  `text` and the terminals of the symbols between the braces, each a terminal name (the
  `%eof` token name stands for the end of input) or a nonterminal name (for its FIRST
  set).
- An *entry* is one or more sentence lines, then the message. A sentence line is `>`
  followed by terminal names separated by blanks; the `%eof` token name may be written as
  its last word, to say that the error is at the end of input. Comments and blank lines may
  separate the sentences and the message. The message is the lines that follow, up to a
  blank line or the end of the file, joined with newlines. Every line of the message is
  text, including lines that start with `#`, `%` or `>`.
- A message equal to `<YOUR SYNTAX ERROR MESSAGE HERE>` counts as no message: the entry is
  checked but gives the default text.
- A line of a message of the form `$if TERMINAL text` is a *conditional line*. It is shown
  as `text` when the terminal `TERMINAL` is one of the expected terminals of the error,
  and it is left out otherwise. The `%eof` token name stands for the end of input.

The generator runs every sentence through the parse tables, with the same engine code as the
generated parsers, and attaches the message of the entry to the key of each of its
sentences. A sentence is written in terminal names, not in source text, so its key does not
depend on the lexer, and an edit of the grammar that changes the states cannot attach a
message to the wrong state: the keys are recomputed at every generation.

An excerpt of `test/cedar/cedar.messages`, the messages file of the Cedar policy grammar:

```text
%name IDENTIFIER identifier
%name STRINGLIT string literal
%group expr an expression
%group { rel_op HAS LIKE IS OR AND PLUS MINUS STAR SLASH PERCENT DOT LPAREN LBRACKET } an operator, `(`, `[`
%group rel_op a comparison operator

> PERMIT LPAREN RPAREN WHEN LBRACE RBRACE
## sample: `permit` `(` `)` `when` `{` `}`
## state 86
## stack: $8 = list_policy, $7 = list_annotation, $6 = any_ident, $5 = LPAREN, $4 = variable_def_list, $3 = RPAREN, $2 = list_cond, $1 = any_ident, $0 = LBRACE
## expected: an expression
expected an expression in the body of `$1 { ... }`; found $found
```

### Placeholders

A message is a template. When it is rendered:

- `$0`, `$1`, … expand to the source text of the cells of the stack after the last shift,
  counted from the top: `$0` is the last consumed token, `$1` the symbol before it. A cell
  beyond the stack, a cell whose word is empty, and every cell when no source text is given,
  expand to the empty text.
- `$found` expands to FOUND of the default text.
- `$expected` expands to LIST of the default text, with the groups applied.
- `$$` is a `$`. A `$` that is not followed by a letter, a digit or `$` is copied.

In the entry above, `$1` is the cell of `any_ident`, the condition keyword, so the policy
`permit(principal, action, resource) unless { };` gets the message
``expected an expression in the body of `unless { ... }`; found `}` ``. The `## stack:`
comment that `--list-errors` writes names the symbol of each cell with its placeholder.

The rendered text of an entry is `LOC: syntax error: MESSAGE`, with the location of the
default text. The conditional lines are selected before the placeholders are expanded, so
the text of a conditional line may contain placeholders.

### Conditional lines

A key is shared by every context in which the parser reaches its state, and a part of a
message can be right in only some of them. A conditional line selects those contexts by
an expected terminal. In the Cedar grammar, the state after `permit` is reached at the
start of a policy, where `(` is expected, and where a condition keyword is expected, where
`{` is expected: after a policy whose `;` is missing, the parser reads `forbid` or
`permit` as the keyword of a condition of that policy. The entry of `cedar.messages` for
these states is

```text
unexpected $found after `$0`; expected $expected
$if LBRACE hint: if `$0` starts a new policy, end the policy before it with `;`
```

so the policy `permit(principal, action, resource) when { true } forbid(principal,
action, resource);` gets the hint and `permit principal, action, resource;` does not:

```text
1:57: syntax error: unexpected `(` after `forbid`; expected `{`
hint: if `forbid` starts a new policy, end the policy before it with `;`
1:8: syntax error: unexpected `principal` after `permit`; expected `(`
```

The generator compiles `$if TERMINAL` to `$if T`, with `T` the index of the terminal, in
the template stored in the parser module; the Lean `ParseError.selectLines` and the Rust
`select_lines` read that form.

### Checks

The generator reports the following errors and stops (exit code 1, nothing written): the
file cannot be read; a line does not parse; a terminal of a sentence or of `%name` is
unknown, or a nonterminal of `%group`, or a symbol of `%group { … }`, is unknown (with a
suggestion of a close name); a `{` of `%group` without its `}`, or with no symbol before
it; a second `%name` for the same terminal, or a second `%group N` for the same
nonterminal; a sentence that the parser accepts, that
runs out of fuel, or that it rejects before its last terminal; two entries with sentences of
the same key (the two entries would give the same message); a placeholder `$name` other than
`$found` and `$expected`; a `$if` that does not start its line; a conditional line without
a text or with an unknown terminal.

It reports the following warnings and goes on: a group that never applies, because it has
no terminal or because it contains every terminal of a group before it (that group is
tried first and applies whenever the later one would); two sentences of one entry with the
same key;
a `## state N` comment that differs from the key of its sentence (the comments are out of
date); a `$i` with `i` at least the depth of the stack after the last shift of the entry's
first sentence. Error and warning lines have the form `error: PATH:LINE: TEXT` and
`warning: PATH:LINE: TEXT`.

A key with no entry is not reported at generation, because most grammars give messages
only for the frequent mistakes. `--update-errors` counts these keys.

## Listing and updating the error states

`leanparsergenerator --list-errors g.lig` prints a complete messages file for the grammar to
stdout: a header, then one entry for every key, with a sentence, comments on the state and
the placeholder message. It uses the `%name` and `%group` lines of the messages file when
the grammar names one. It writes no files. For `test/calc/calc.lig` it prints, after the
header:

```text
> NUM PLUS EOF
## sample: NUM `+` end of input
## state 6
## item: expr ::= expr PLUS . term
## stack: $1 = expr, $0 = PLUS
## expected: `(` or NUM
<YOUR SYNTAX ERROR MESSAGE HERE>
```

The comments give the sentence in display names (`## sample:`), its key, the LR(0) items of
the key state, the symbols of the stack after the last shift with their placeholders, and
the expected list of that stack.

The sentences are found by a breadth-first search over the stacks after a shift, advanced
one terminal at a time with the engine's `Runtime.Exec.step` on the generator's tables. The
search keeps at most 4 stacks for every pair of top two states. The first stack found with
top state `k` from which some terminal is rejected gives the sentence of key `k`. Each
sentence is then run from the start by `Runtime.Exec.diagnose` and kept only if its key is
`k`. A key state that the bounded search does not reach is listed as
`## no sentence found for state K`; on the Cedar policy grammar (98 keys) and the C99
grammar (161 keys) every key has a sentence.

`leanparsergenerator --update-errors g.lig` reads the messages file of the grammar and
prints it to stdout with its `##` comments recomputed, a `## error: REASON` comment under
every sentence that no longer ends in a syntax error at its last terminal, and a template
entry appended for every key that no entry covers. It writes no files and prints the counts
on stderr. On the Cedar grammar:

```text
test/cedar/cedar.messages: 22 entry(ies) kept, 28 template entry(ies) appended for the error states without an entry, 0 sentence(s) with an error (see the `## error:` lines), 0 error state(s) without a sentence
```

The workflow after a grammar change is: run `--update-errors`, read the `## error:` lines
and the new template entries, edit the file, and regenerate.

## The Lean API

The runtime layer is in
[`LeanParserGenerator/Runtime/Diagnostic.lean`](../LeanParserGenerator/Runtime/Diagnostic.lean),
in the namespace `Runtime.Exec`.

`ParseError` holds the data of a syntax error:

- `state`: the rejecting state;
- `lookahead`: the terminal index of the offending token;
- `position`: the number of tokens consumed before the offending token;
- `expected`: the expected terminals, in index order;
- `shiftState`: the key;
- `span`: the source span of the offending token, `none` when the input has no token at
  that position or the engine values carry no span;
- `stack`: the cells of the stack after the last shift, top first, each with its state and
  the span of its word. The start state is not a cell.

When the stack after the last shift cannot be recovered within the fuel, `shiftState` is the
rejecting state and `stack` is the stack of the rejecting step.

`diagnose tbl numTerminals input logNSteps spanOf` runs the parser and returns a
`Diagnostic V`: `.ok v` with the start value, `.error e` with a `ParseError`, `.timeout`, or
`.internal msg`. `spanOf : V → Option Span` (default `fun _ => none`) gives the span of a
token value. `diagnoseSpanned tbl numTerminals spanOf input logNSteps` returns the same
result paired with the span of the offending token.

`ErrorFormat` holds the rendering data of one grammar: `display` (the display name of every
terminal), `messages` (pairs of a key and a template) and `groups` (pairs of a label and the
terminals of the group, in file order). `ParseError.render e fmt source messages` renders
`e` as described above, with the templates `messages` (default: `fmt.message`, a lookup of
`fmt.messages` by key). `ParseError.format e terminalName` and
`ParseError.formatWithSource e span source terminalName` render with the display names
`terminalName` and no groups.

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
```

and, with a `%lexer` block,

```lean
def diagnoseStr (input : String) (logNSteps : Nat := 20) :
    Except Lexer.LexError (Runtime.Exec.Diagnostic StartTy)
def errorMessageStr (input : String) (logNSteps : Nat := 20) : Option String
```

`diagnose` and `diagnoseSpanned` return `.ok v` with the value `v` of `parse`. `errorMessage`
returns `none` when the input parses or the parser runs out of fuel; give it the source text
to get `line:col` and the text of the placeholders. `errorMessageStr` lexes the string with
the generated `tokenize` and returns `none` when it parses, the lex error rendered by
`LexError.format`, or the syntax error rendered by `ParseError.render` with the source; it
returns `syntax error: the parser ran out of fuel` for a timeout. Without a messages file,
`errorFormat` has the derived display names and no messages or groups. The display name of
terminal `t` is `errorFormat.displayName t`, and the template of key `k` is
`errorFormat.message k`.

```lean
#eval CedarParser.errorMessageStr "@id(42)\npermit(principal, action, resource);"
-- some "1:5: syntax error: the value of the annotation `@id` must be a string literal,
--       as in `@id(\"...\")`; found integer `42`"
```

`parseStr` (with `%option parseStr`) returns `none` for a lex error, a syntax error and a
timeout alike; `errorMessageStr` on the same string reports which one it is.

## The Rust API

A generated Rust file (see [`USING_RUST_GENERATOR.md`](USING_RUST_GENERATOR.md)) contains
the same display names, templates and groups as static arrays (`DISPLAY`, `MESSAGES`,
`GROUPS`) and the functions:

```rust
pub fn terminal_display(t: u16) -> &'static str;
pub fn message_template(state: usize) -> Option<&'static str>;
pub struct Cell { pub state: u16, pub start: u32, pub end: u32 }
pub struct Diagnosis {
    pub token: usize, pub state: usize, pub shift_state: usize, pub term: u16,
    pub start: u32, pub end: u32, pub expected: Vec<u16>, pub stack: Vec<Cell>,
}
pub fn diagnose_from<T: Terminal, S: TokenSource<T>>(source: &mut S, err: &ParseError)
    -> Result<Diagnosis, S::Error>;
pub fn diagnose<T: Terminal>(tokens: &[Spanned<T>], err: &ParseError) -> Diagnosis;
pub fn render_error(src: &str, d: &Diagnosis) -> String;
pub fn error_message<T: Terminal>(src: &str, tokens: &[Spanned<T>], err: &ParseError) -> String;
// with a %lexer block:
pub fn format_lex_error(src: &str, e: &LexError) -> String;
pub fn error_message_str(src: &str) -> Option<String>;
```

`ParseError { token, state, term }` and the parse functions are those of a file without
error messages, so a successful parse runs the same code. `diagnose_from` reads a fresh
token source from its first token and runs the parser again, keeping only states and spans,
until `err.token` tokens are shifted; that stack gives the key, the cells and the expected
terminals, the latter computed as in Lean, and the next token gives the span. The source
must deliver the same tokens as the one whose parse returned `err`, up to and including the
offending token; for the generated lexer, a new `Lexer` over the same text does. So a
caller of `parse_from` or `parse_str` does not need to keep the tokens: after
`parse_str(src, …)` returns `Err(StreamError::Parse(err))`,
`render_error(src, &diagnose_from(&mut Lexer::new(src), &err)?)` is the message, and the
source is read only up to the offending token. A token source that cannot be read a second
time (for example one over a pipe) has to be recorded by the caller. `diagnose` is
`diagnose_from` over a token slice. This work runs only after an error. `render_error` and `error_message_str` produce the same
texts as `ParseError.render` and `errorMessageStr` in Lean, with two exceptions: for a token
slice that does not end with the end-of-input token, Rust renders `line:col` where Lean
renders `token N` (the generated lexers always emit that token), and the Rust parser has no
fuel, so it has no timeout text.

## Guarantee

We prove that the diagnostic runner agrees with the executable parser on the outcome. For
every table `tbl`, terminal count, input, fuel `logN` and span projection `spanOf`,
`diagnose tbl numTerminals input logN spanOf` returns `.ok`, `.error`, `.timeout` or
`.internal` exactly when `Runtime.Exec.run tbl input logN` returns `.ok`, `.reject`,
`.timeout` or `.err` (`diagnose_run_agrees`, in `Runtime/Diagnostic.lean`). Each `*Verified`
module relates `run` to the dependent parser (`parserRunRefines`, and `parse_eq_dependent`
for `parse`), so a syntax error is reported exactly when the parser rejects the input.

The content of a `ParseError` is tested, not proved: that `expected` is the set of
terminals the parser accepts after the last consumed token, that `shiftState`, `stack` and
`span` are those of the stack after the last shift, and that the Rust `Diagnosis` equals the
Lean `ParseError`. The tests are listed below. The theorems that the expected list is
complete and that the parser rejects only at the first token that cannot extend a valid
prefix are not proved.

The messages file does not change the tables, `run`, `step`, or the success path of `parse`,
`parseStr` and `runStream`, and its data is in the parser module, not in the `*Verified`
module, so it does not change the statements or the check of the theorems.

## Limitations

The key is the state after the last shift, so a message can depend on the last consumed
token and on the states below it only as far as the key state determines them. States that
are reached in many contexts, such as the state after an identifier or a string literal,
cannot have a message that is right in all of them. A message for such a state can still
be general, as the Cedar entry for the states after `permit` and `forbid`, which uses
`$found`, `$0` and `$expected`, and a conditional line for the part that is right in only
some contexts. The Cedar entry for the states after an operand (a name, a literal, a closing
bracket) is the default text written with `$found` and `$expected`, plus a conditional line
on `then` and one on `else`, which describe the form of an `if` expression. A conditional line selects contexts by an expected terminal
of the error, so two contexts with the same key and the same expected terminals cannot get
different text.

The sentences are written in terminal names. A sample in source text is shown by the
`## sample:` comment, but the generator does not lex source text, because the token of a
lexer rule can be computed by Lean code that the generator does not run (Cedar's keywords
come from `keywordOrIdentifier`).

## The Cedar example

[`test/cedar/errors`](../test/cedar/errors/README.md) holds 38 Cedar policies with one
mistake each, the messages of release 0.1.1 and the current ones, and the commands that check
that the Lean and the Rust messages are equal. Four rows of its table:

| Input | 0.1.1 message | Current message |
| --- | --- | --- |
| `permit(principal, action, resource)` `when { };` | `2:8: unexpected RBRACE; expected one of: TRUE, FALSE, IF, PERMIT, FORBID, WHEN, UNLESS, IN, HAS, LIKE, IS, THEN, ELSE, PRINCIPAL, ACTION, RESOURCE, CONTEXT, PRINCIPAL_SLOT, RESOURCE_SLOT, OTHER_SLOT, IDENTIFIER, NUMBER, STRINGLIT, LPAREN, LBRACE, LBRACKET, MINUS, BANG (in parser state 86)` | ``2:8: syntax error: expected an expression in the body of `when { ... }`; found `}` `` |
| `@id(42)` `permit(principal, action, resource);` | `1:5: unexpected NUMBER; expected one of: STRINGLIT (in parser state 31)` | ``1:5: syntax error: the value of the annotation `@id` must be a string literal, as in `@id("...")`; found integer `42` `` |
| `permit(principal action, resource);` | `1:18: unexpected ACTION; expected one of: IN, IS, COMMA, COLON, RPAREN, EQ, NEQ, LT, LEQ, GEQ, GT, SINGLE_EQ (in parser state 34)` | ``1:18: syntax error: unexpected `action`; expected a comparison operator, `is`, `,`, `:` or `)` `` |
| `permit(principal, action, resource)` `when { if context.weekend { false } else { true } };` | `2:27: unexpected LBRACE; expected one of: IN, HAS, LIKE, IS, THEN, DOT, LPAREN, LBRACKET, EQ, NEQ, LT, LEQ, GEQ, GT, OR, AND, PLUS, MINUS, STAR, SLASH, PERCENT, SINGLE_EQ (in parser state 106)` | ``2:27: syntax error: unexpected `{`; expected an operator, `(`, `[` or `then` `` ``hint: an `if` expression is written `if CONDITION then EXPR else EXPR` `` |

The first two use an entry of `cedar.messages` with the placeholders `$1` and `$found`. The
last two use the entry for the states after an operand, whose text is the default text, with
the display names of `%name` and the groups `a comparison operator` and `` an operator, `(`, `[` ``; in the
fourth, `then` is expected, so the conditional line on `then` adds the hint.

## Tests

- `test/calc/ErrorMessageTest.lean`: `diagnose`, `diagnoseSpanned`, `errorMessage` and
  `errorMessageStr` on the calculator, the expected list after default reductions, the key,
  the stack cells and spans, templates with every placeholder and with conditional lines,
  groups, the default text, and the escaping of the character of a lex error.
- `test/calc/MessagesFileTest.lean`: the parser and the compiler of messages files, the
  terminals of each kind of group, conditional lines, each error and warning at its line,
  the sentence search, the `--list-errors` template, and `--update-errors` and its
  idempotence.
- The key checks at the end of `test/calc/ErrorMessageTest.lean` and in
  `test/cedar/MessageKeyTest.lean`: the engine table on which the generator computes the key
  of each sentence equals the emitted `table` of the generated parser (states, end marker,
  actions, gotos, default reductions and production shapes), every key has a sentence, the
  `--list-errors` template compiles with no diagnostic, and every `--list-errors` sentence
  has its listed key under the emitted table.
- `lake exe cedar-error-demo --check test/cedar/errors/messages.expected test/cedar/errors`:
  the Lean messages of the Cedar example.
- `test/cedar/rust/tests/error_messages.rs`: the Rust messages of the Cedar example, against
  the same `messages.expected`, and, for every syntax error among them, the diagnosis of
  `diagnose_from` over a new `Lexer` after `parse_str` against that of `diagnose` over the
  token vector.
- `test/rustactions/rust/tests/error_messages.rs`: the Rust `error_message_str` and
  `diagnose` against texts and diagnoses computed by Lean.
- `test/cli/CliTest.lean`: `--list-errors`, `--update-errors` and the checks of the
  generator on messages files.
- `diagnose_run_agrees` is checked whenever `Runtime/Diagnostic.lean` compiles.

The Lean tests are rooted in the `ParserTests` library: `lake build ParserTests`.
