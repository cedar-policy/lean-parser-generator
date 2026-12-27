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
The Rust backend (prototype). See docs/RUST_PARSER.md.

From the same `Surface` and `PreparedGrammar` that the Lean backends consume, this
renders one `.rs` file holding a byte-level DFA lexer and an LR(1) table-driven
parser. The tables are the Lean ones (`Construct.Tables`, `Lexer.ByteDFA`) written
as `static` arrays, with one change of representation: the byte DFA's columns are
merged into equivalence classes.

The parser has no semantic actions. It returns a postorder concrete-syntax trace
(`Vec<Node>`: one node per shifted token and one per reduction). The lexer is
`Emit/Rust/Lexer.lean`.

The syntax-error layer (`renderErrorLayer`) holds the display names, message templates
and groups of the messages file as `static` arrays, and renders a syntax error with the
same text as the Lean parser module. It replays the parse of the token slice after an
error, so the parse functions do no extra work for it.
-/
public import LeanParserGenerator.Emit.Codegen
public import LeanParserGenerator.Emit.Rust.Lexer
public import LeanParserGenerator.Emit.Rust.Values


@[expose] public section

namespace Emit.Rust

open Frontend Lexer Construct

/-- Render the parser tables and the LR driver. -/
def renderParser (prepared : PreparedGrammar) : String := Id.run do
  let g := prepared.augmented
  let tables := prepared.tables
  let numT := g.numTerminals
  let numN := g.numNonterminals
  let numP := g.prods.size
  let numStates := tables.numStates
  -- Action cell: 0 error; `(target << 1) | 1` shift; `(prod + 1) << 1` reduce.
  let actCell (a : Act) : Nat :=
    match a with | .error => 0 | .shift j => (j <<< 1) ||| 1 | .reduce p => (p + 1) <<< 1
  let mut act : Array Nat := #[]
  for st in [0:numStates] do
    for t in [0:numT] do
      act := act.push (actCell ((tables.action.getD st #[]).getD t .error))
  let noGoto := 65535
  let mut gotoE : Array Nat := #[]
  for st in [0:numStates] do
    for n in [0:numN] do
      gotoE := gotoE.push (((tables.goto.getD st #[]).getD n none).getD noGoto)
  let defRed := (List.range numStates).toArray.map fun st =>
    (tables.defaultReduce.getD st none).getD noGoto
  let lhs := g.prods.map (·.lhs)
  let len := g.prods.map (·.rhs.length)
  -- The index of the first right-hand-side symbol that is not nullable (the length when
  -- every symbol is nullable). A reduce tests the emptiness flag of the children before it.
  let nul := Construct.nullable g
  let firstNN := g.prods.map fun p =>
    (p.rhs.findIdx? (fun s => !Construct.symNullable nul s)).getD p.rhs.length
  let actMax := act.foldl max 0
  let nonterms := g.nontermNames
  let termNames := g.termNames
  return String.intercalate "\n\n" [
    s!"pub const NUM_TERMINALS: usize = {numT};\npub const NUM_NONTERMINALS: usize = {numN};\n" ++
    s!"pub const NUM_PRODUCTIONS: usize = {numP};\npub const NUM_STATES: usize = {numStates};\n" ++
    s!"const NONE: usize = {noGoto};\nconst AUG_PROD: usize = {prepared.augProd};",
    "static TERM_NAMES: [&str; " ++ toString numT ++ "] = [\n" ++
      packLines (termNames.map reprStr) ++ "\n];",
    "static NONTERM_NAMES: [&str; " ++ toString numN ++ "] = [\n" ++
      packLines (nonterms.map reprStr) ++ "\n];",
    "pub fn term_name(t: u16) -> &'static str {\n    TERM_NAMES[t as usize]\n}",
    "pub fn nonterm_name(n: usize) -> &'static str {\n    NONTERM_NAMES[n]\n}",
    "/// The left-hand side nonterminal of production `p`.\npub fn prod_lhs(p: usize) -> usize {\n    LHS[p] as usize\n}",
    "/// The number of right-hand side symbols of production `p`.\npub fn prod_len(p: usize) -> usize {\n    RHS_LEN[p] as usize\n}",
    "/// `ACTION[state * NUM_TERMINALS + terminal]`: 0 error, `(target << 1) | 1` shift,\n" ++
      "/// `(production + 1) << 1` reduce.\n" ++
      staticArr "ACTION" (uintTy actMax) (act.map toString),
    "/// `GOTO[state * NUM_NONTERMINALS + nonterminal]`; `NONE` when absent.\n" ++
      staticArr "GOTO" "u16" (gotoE.map toString),
    "/// The production a state reduces regardless of lookahead, or `NONE`.\n" ++
      staticArr "DEFAULT_REDUCE" "u16" (defRed.map toString),
    staticArr "LHS" (uintTy numN) (lhs.map toString),
    staticArr "RHS_LEN" "u8" (len.map toString),
    "/// The index of the first right-hand-side symbol of production `p` that is not\n" ++
      "/// nullable, or `RHS_LEN[p]` when every symbol is nullable.\n" ++
      staticArr "FIRST_NONNULLABLE" "u8" (firstNN.map toString),
    String.intercalate "\n" [
      "/// A node of the postorder trace: a shifted token or a reduction.",
      "#[derive(Clone, Copy, Debug, PartialEq, Eq)]",
      "pub struct Node {",
      "    /// A terminal index, or `PROD_FLAG | production`.",
      "    pub kind: u16,",
      "    pub start: u32,",
      "    pub end: u32,",
      "}",
      "",
      "pub const PROD_FLAG: u16 = 0x8000;",
      "",
      "/// Receives the trace nodes of `parse_from`, in postorder.",
      "pub trait NodeSink {",
      "    fn push(&mut self, node: Node);",
      "}",
      "",
      "impl NodeSink for Vec<Node> {",
      "    #[inline(always)]",
      "    fn push(&mut self, node: Node) {",
      "        Vec::push(self, node)",
      "    }",
      "}",
      "",
      "/// A parse stack entry: the state, the start of the symbol's span, and whether the",
      "/// symbol's word (its tokens) is empty.",
      "#[derive(Clone, Copy, Debug, PartialEq, Eq)]",
      "pub struct Entry {",
      "    pub state: u16,",
      "    pub start: u32,",
      "    pub empty: bool,",
      "}",
      "",
      "#[derive(Clone, Copy, Debug, PartialEq, Eq)]",
      "pub struct ParseError {",
      "    /// Index of the offending token.",
      "    pub token: usize,",
      "    pub state: usize,",
      "    pub term: u16,",
      "}",
      "",
      "/// The error of a pull-based parse: the token source's or the parser's.",
      "#[derive(Clone, Copy, Debug, PartialEq, Eq)]",
      "pub enum StreamError<E> {",
      "    Lex(E),",
      "    Parse(ParseError),",
      "}",
      "",
      "/// Parses `source` up to its end-of-input token, stopping at its first error; clears `stack`, not `nodes`.",
      "pub fn parse_from<T: Terminal, S: TokenSource<T>, N: NodeSink>(",
      "    source: &mut S,",
      "    stack: &mut Vec<Entry>,",
      "    nodes: &mut N,",
      ") -> Result<(), StreamError<S::Error>> {",
      "    stack.clear();",
      "    stack.push(Entry { state: 0, start: 0, empty: true });",
      "    let mut ti = 0usize;",
      "    let mut prev_end = 0u32;",
      "    // The state of the top entry, kept in a local so a step does not read it back",
      "    // from the stack.",
      "    let mut state = 0usize;",
      "    loop {",
      "        let dr = DEFAULT_REDUCE[state] as usize;",
      "        let prod = if dr != NONE {",
      "            dr",
      "        } else {",
      "            let (term, tstart, tend) = match source.peek().map_err(StreamError::Lex)? {",
      "                Some(t) => (t.tok.term(), t.start, t.end),",
      "                None => (EOF, prev_end, prev_end),",
      "            };",
      "            let a = ACTION[state * NUM_TERMINALS + term as usize] as usize;",
      "            if a == 0 {",
      "                return Err(StreamError::Parse(ParseError { token: ti, state, term }));",
      "            }",
      "            if a & 1 == 1 {",
      "                stack.push(Entry { state: (a >> 1) as u16, start: tstart, empty: false });",
      "                state = a >> 1;",
      "                nodes.push(Node { kind: term, start: tstart, end: tend });",
      "                prev_end = tend;",
      "                source.bump();",
      "                ti += 1;",
      "                continue;",
      "            }",
      "            (a >> 1) - 1",
      "        };",
      "        let n = RHS_LEN[prod] as usize;",
      "        if n >= stack.len() {",
      "            return Err(StreamError::Parse(ParseError { token: ti, state, term: u16::MAX }));",
      "        }",
      "        let base = stack.len() - n;",
      "        // The node starts at its first child with a nonempty word; an empty word starts",
      "        // (and ends) at `prev_end`. Only the children before `FIRST_NONNULLABLE[prod]`",
      "        // are tested: they are nullable, and that child's word is never empty.",
      "        let k = FIRST_NONNULLABLE[prod] as usize;",
      "        let (start, empty) = match stack[base..base + k].iter().find(|e| !e.empty) {",
      "            Some(e) => (e.start, false),",
      "            None if k < n => (stack[base + k].start, false),",
      "            None => (prev_end, true),",
      "        };",
      "        stack.truncate(base);",
      "        let top = stack[base - 1].state as usize;",
      "        let g = GOTO[top * NUM_NONTERMINALS + LHS[prod] as usize] as usize;",
      "        nodes.push(Node { kind: PROD_FLAG | prod as u16, start, end: prev_end });",
      "        if g == NONE {",
      "            return if prod == AUG_PROD {",
      "                Ok(())",
      "            } else {",
      "                Err(StreamError::Parse(ParseError { token: ti, state, term: u16::MAX }))",
      "            };",
      "        }",
      "        stack.push(Entry { state: g as u16, start, empty });",
      "        state = g;",
      "    }",
      "}",
      "",
      "/// Parse `tokens` (ending with the end-of-input terminal). `stack` and `nodes` are",
      "/// scratch/output buffers and are cleared first. On success `nodes` is the postorder",
      "/// trace and its last node is the augmented start production.",
      "pub fn parse<T: Terminal>(",
      "    tokens: &[Spanned<T>],",
      "    stack: &mut Vec<Entry>,",
      "    nodes: &mut Vec<Node>,",
      ") -> Result<(), ParseError> {",
      "    nodes.clear();",
      "    match parse_from(&mut SliceSource::new(tokens), stack, nodes) {",
      "        Ok(()) => Ok(()),",
      "        Err(StreamError::Parse(e)) => Err(e),",
      "        Err(StreamError::Lex(x)) => match x {},",
      "    }",
      "}" ] ]

/-- Renders the syntax-error layer of the Rust parser: the display names, message templates
    and groups of `msgs` as `static` arrays, `diagnose_from`, which replays the parse of a
    fresh token source up to the last shift before an error, `diagnose`, which does so over a
    token slice, and the functions that render a syntax error
    with the text of the Lean `ParseError.render`. `numT` is the width of the action table;
    the display array is cut or padded (with `terminal N`) to it. With `hasLexer`, it also
    renders `format_lex_error` (the text of the Lean `LexError.format`) and
    `error_message_str`. -/
def renderErrorLayer (msgs : Runtime.Exec.ErrorFormat) (numT : Nat) (hasLexer : Bool) : String :=
  let display := (Array.range numT).map fun t => msgs.display[t]?.getD s!"terminal {t}"
  let messages := msgs.messages.map fun (k, m) => s!"({k}, {rustStr m})"
  let groups := msgs.groups.map fun (l, ts) =>
    s!"({rustStr l}, &[{", ".intercalate (ts.toList.map toString)}])"
  let dataArr (name ty : String) (elems : Array String) : String :=
    if elems.isEmpty then s!"static {name}: [{ty}; 0] = [];"
    else staticArr name ty elems
  let core := String.intercalate "\n\n" [
    "/// The display name of each terminal in syntax-error messages, indexed by terminal.\n" ++
      dataArr "DISPLAY" "&str" (display.map rustStr),
    "/// The message templates, as pairs of a state after the last shift and its template.\n" ++
      dataArr "MESSAGES" "(u16, &str)" messages,
    "/// The groups of the expected list, in order of application, as pairs of a label and\n" ++
      "/// the terminals it replaces.\n" ++
      dataArr "GROUPS" "(&str, &[u16])" groups,
    String.intercalate "\n" [
      "/// Returns the display name of terminal `t` in syntax-error messages.",
      "pub fn terminal_display(t: u16) -> &'static str {",
      "    DISPLAY[t as usize]",
      "}",
      "",
      "/// Returns the message template for the state `state` after the last shift, if the",
      "/// messages file gives one.",
      "pub fn message_template(state: usize) -> Option<&'static str> {",
      "    MESSAGES.iter().find(|m| m.0 as usize == state).map(|m| m.1)",
      "}",
      "",
      "/// A cell of the parse stack after the last shift: its state and the byte span of its",
      "/// word. A cell whose word is empty has the span `(e, e)`, where `e` is the end of the",
      "/// last token shifted before it.",
      "#[derive(Clone, Copy, Debug, PartialEq, Eq)]",
      "pub struct Cell {",
      "    pub state: u16,",
      "    pub start: u32,",
      "    pub end: u32,",
      "}",
      "",
      "/// The data a syntax-error message is rendered from, computed by `diagnose_from` or",
      "/// `diagnose`.",
      "#[derive(Clone, Debug, PartialEq, Eq)]",
      "pub struct Diagnosis {",
      "    /// The index of the offending token, as in `ParseError`.",
      "    pub token: usize,",
      "    /// The state that rejected the offending token, as in `ParseError`.",
      "    pub state: usize,",
      "    /// The state right after the shift of the last consumed token, 0 when no token was",
      "    /// consumed. Message templates are looked up by this state.",
      "    pub shift_state: usize,",
      "    /// The terminal of the offending token.",
      "    pub term: u16,",
      "    /// The start of the byte span of the offending token; when the token source has no",
      "    /// token at `token`, the span is the point at the end of the last token.",
      "    pub start: u32,",
      "    /// The end of the byte span of the offending token.",
      "    pub end: u32,",
      "    /// The terminals that the parser accepts after the last consumed token, after the",
      "    /// reductions they trigger, in index order.",
      "    pub expected: Vec<u16>,",
      "    /// The cells of the stack right after the last shift, top first. The start state at",
      "    /// the bottom of the stack is not a cell, so the stack is empty when no token was",
      "    /// consumed.",
      "    pub stack: Vec<Cell>,",
      "}",
      "",
      "/// Checks whether the parser, from a stack whose states are `states` (bottom first,",
      "/// without the start state), shifts or accepts terminal `t` after zero or more",
      "/// reductions. Only the states are used. `fuel` bounds the number of reductions, and",
      "/// running out of it counts as `true`.",
      "fn can_shift_after(states: &[u16], t: u16, mut fuel: usize) -> bool {",
      "    let mut states = states.to_vec();",
      "    loop {",
      "        if fuel == 0 {",
      "            return true;",
      "        }",
      "        fuel -= 1;",
      "        let s = states.last().map_or(0, |&s| s as usize);",
      "        let dr = DEFAULT_REDUCE[s] as usize;",
      "        let prod = if dr != NONE {",
      "            dr",
      "        } else {",
      "            let a = ACTION[s * NUM_TERMINALS + t as usize] as usize;",
      "            if a == 0 {",
      "                return false;",
      "            }",
      "            if a & 1 == 1 {",
      "                return true;",
      "            }",
      "            (a >> 1) - 1",
      "        };",
      "        let keep = states.len().saturating_sub(RHS_LEN[prod] as usize);",
      "        states.truncate(keep);",
      "        let top = states.last().map_or(0, |&s| s as usize);",
      "        let g = GOTO[top * NUM_NONTERMINALS + LHS[prod] as usize] as usize;",
      "        if g == NONE {",
      "            return true;",
      "        }",
      "        states.push(g as u16);",
      "    }",
      "}",
      "",
      "/// Computes the diagnosis of the syntax error `err` of a parse by `parse_from` or",
      "/// `parse_values_from`. It reads `source` from its first token and runs the parser again,",
      "/// keeping only states and spans, until `err.token` tokens are shifted; the stack at that",
      "/// point gives `shift_state`, `stack` and the expected terminals, and the token at index",
      "/// `err.token` gives the span. `source` must be a fresh source that delivers the same",
      "/// tokens as the source whose parse returned `err`, at least up to and including the",
      "/// offending token, for example a new `Lexer` over the same text. It is read up to the",
      "/// offending token and not past it, so no token vector is built. Returns the error of",
      "/// `source` if reading it fails. The work is done only on the error path: the parse",
      "/// functions do not record anything for it.",
      "pub fn diagnose_from<T: Terminal, S: TokenSource<T>>(",
      "    source: &mut S,",
      "    err: &ParseError,",
      ") -> Result<Diagnosis, S::Error> {",
      "    // The stack without the start entry, bottom first, with the emptiness of each word.",
      "    let mut stack: Vec<(Cell, bool)> = Vec::new();",
      "    let mut shifted = 0usize;",
      "    // The end of the last token read from `source`.",
      "    let mut last_end = 0u32;",
      "    while shifted < err.token {",
      "        let state = stack.last().map_or(0, |c| c.0.state as usize);",
      "        let dr = DEFAULT_REDUCE[state] as usize;",
      "        let prod = if dr != NONE {",
      "            dr",
      "        } else {",
      "            let (term, start, end) = match source.peek()? {",
      "                Some(t) => (t.tok.term(), t.start, t.end),",
      "                None => break,",
      "            };",
      "            let a = ACTION[state * NUM_TERMINALS + term as usize] as usize;",
      "            if a == 0 {",
      "                break;",
      "            }",
      "            if a & 1 == 1 {",
      "                stack.push((Cell { state: (a >> 1) as u16, start, end }, false));",
      "                last_end = end;",
      "                source.bump();",
      "                shifted += 1;",
      "                continue;",
      "            }",
      "            (a >> 1) - 1",
      "        };",
      "        let n = RHS_LEN[prod] as usize;",
      "        if n > stack.len() {",
      "            break;",
      "        }",
      "        let base = stack.len() - n;",
      "        // An empty right-hand side is at the end of the cell below (byte 0 at the bottom).",
      "        let below_end = if base == 0 { 0 } else { stack[base - 1].0.end };",
      "        let kids = &stack[base..];",
      "        let start = match kids.iter().find(|c| !c.1) {",
      "            Some(c) => c.0.start,",
      "            None => kids.last().map_or(below_end, |c| c.0.start),",
      "        };",
      "        let end = kids.last().map_or(below_end, |c| c.0.end);",
      "        let empty = kids.iter().all(|c| c.1);",
      "        stack.truncate(base);",
      "        let top = stack.last().map_or(0, |c| c.0.state as usize);",
      "        let g = GOTO[top * NUM_NONTERMINALS + LHS[prod] as usize] as usize;",
      "        if g == NONE {",
      "            break;",
      "        }",
      "        stack.push((Cell { state: g as u16, start, end }, empty));",
      "    }",
      "    let states: Vec<u16> = stack.iter().map(|c| c.0.state).collect();",
      "    let fuel = 4 * (states.len() + NUM_STATES + 1);",
      "    let expected = (0..NUM_TERMINALS as u16)",
      "        .filter(|&t| can_shift_after(&states, t, fuel))",
      "        .collect();",
      "    // When the run above stopped early, skip to the offending token. Its span is the",
      "    // point at the end of the last token when `source` has no token at `err.token`.",
      "    let mut at = shifted;",
      "    let (start, end) = loop {",
      "        match source.peek()? {",
      "            Some(t) if at == err.token => break (t.start, t.end),",
      "            Some(t) => last_end = t.end,",
      "            None => break (last_end, last_end),",
      "        }",
      "        source.bump();",
      "        at += 1;",
      "    };",
      "    Ok(Diagnosis {",
      "        token: err.token,",
      "        state: err.state,",
      "        shift_state: states.last().map_or(0, |&s| s as usize),",
      "        term: err.term,",
      "        start,",
      "        end,",
      "        expected,",
      "        stack: stack.iter().rev().map(|c| c.0).collect(),",
      "    })",
      "}",
      "",
      "/// Computes the diagnosis of the syntax error `err` of a parse of `tokens`:",
      "/// `diagnose_from` over the slice. `tokens` must be the slice whose parse returned `err`.",
      "pub fn diagnose<T: Terminal>(tokens: &[Spanned<T>], err: &ParseError) -> Diagnosis {",
      "    match diagnose_from(&mut SliceSource::new(tokens), err) {",
      "        Ok(d) => d,",
      "        Err(x) => match x {},",
      "    }",
      "}",
      "",
      "/// Returns the 1-based line and column of the byte offset `byte` in `src`, counting",
      "/// columns in characters. An offset past the end gives the position after the last",
      "/// character.",
      "fn line_col(src: &str, byte: usize) -> (usize, usize) {",
      "    let mut line = 1;",
      "    let mut col = 1;",
      "    for (i, c) in src.char_indices() {",
      "        if i >= byte {",
      "            break;",
      "        }",
      "        if c == '\\n' {",
      "            line += 1;",
      "            col = 1;",
      "        } else {",
      "            col += 1;",
      "        }",
      "    }",
      "    (line, col)",
      "}",
      "",
      "/// Returns the display name of terminal `t`, or `terminal t` when `t` has none.",
      "fn display_name(t: u16) -> String {",
      "    match DISPLAY.get(t as usize) {",
      "        Some(name) => (*name).to_string(),",
      "        None => format!(\"terminal {}\", t),",
      "    }",
      "}",
      "",
      "/// Returns the text of `src` between the byte offsets `start` and `end`, or `\"\"` when",
      "/// `src` is empty.",
      "fn span_text(src: &str, start: u32, end: u32) -> &str {",
      "    if src.is_empty() {",
      "        \"\"",
      "    } else {",
      "        src.get(start as usize..end as usize).unwrap_or(\"\")",
      "    }",
      "}",
      "",
      "/// Returns the items of the expected list for the terminals `expected`. The groups are",
      "/// tried in order; a group applies when all its terminals are expected and not covered",
      "/// by a group applied earlier, and then covers them. The items are the labels of the",
      "/// applied groups in order, then the display names of the remaining terminals in index",
      "/// order, with `end of input` last. Duplicate items are dropped.",
      "fn expected_items(expected: &[u16]) -> Vec<String> {",
      "    let mut rest: Vec<u16> = expected.to_vec();",
      "    let mut labels: Vec<String> = Vec::new();",
      "    for (label, ts) in GROUPS.iter() {",
      "        if !ts.is_empty() && ts.iter().all(|t| rest.contains(t)) {",
      "            labels.push(label.to_string());",
      "            rest.retain(|t| !ts.contains(t));",
      "        }",
      "    }",
      "    let (eoi, others): (Vec<String>, Vec<String>) =",
      "        rest.iter().map(|&t| display_name(t)).partition(|n| n == \"end of input\");",
      "    let mut items: Vec<String> = Vec::new();",
      "    for item in labels.into_iter().chain(others).chain(eoi) {",
      "        if !items.contains(&item) {",
      "            items.push(item);",
      "        }",
      "    }",
      "    items",
      "}",
      "",
      "/// Joins `items` as `a`, `a or b`, or `a, b or c`.",
      "fn join_or(items: &[String]) -> String {",
      "    match items.len() {",
      "        0 => String::new(),",
      "        1 => items[0].clone(),",
      "        n => format!(\"{} or {}\", items[..n - 1].join(\", \"), items[n - 1]),",
      "    }",
      "}",
      "",
      "/// Returns the description of the offending token: its display name, followed by its",
      "/// source text in backquotes when that text is not empty and the display name is not",
      "/// already that text in backquotes.",
      "fn found_text(src: &str, d: &Diagnosis) -> String {",
      "    let name = display_name(d.term);",
      "    let text = span_text(src, d.start, d.end);",
      "    if text.is_empty() || name == format!(\"`{}`\", text) {",
      "        name",
      "    } else {",
      "        format!(\"{} `{}`\", name, text)",
      "    }",
      "}",
      "",
      "/// Expands the placeholders of a message template. `$0`, `$1`, … are the source text of",
      "/// the cells of `d.stack`, counted from the top (empty for a cell beyond the stack, or",
      "/// when `src` is empty); `$found` is the description of the offending token; `$expected`",
      "/// is the expected list; `$$` is `$`. A `$` that is not followed by a letter, a digit or",
      "/// `$`, and a `$name` with any other name, are copied unchanged.",
      "fn expand_template(src: &str, d: &Diagnosis, template: &str) -> String {",
      "    let cs: Vec<char> = template.chars().collect();",
      "    let mut out = String::new();",
      "    let mut i = 0;",
      "    while i < cs.len() {",
      "        if cs[i] != '$' || i + 1 >= cs.len() {",
      "            out.push(cs[i]);",
      "            i += 1;",
      "            continue;",
      "        }",
      "        let c = cs[i + 1];",
      "        if c == '$' {",
      "            out.push('$');",
      "            i += 2;",
      "        } else if c.is_ascii_digit() {",
      "            let mut j = i + 1;",
      "            while j < cs.len() && cs[j].is_ascii_digit() {",
      "                j += 1;",
      "            }",
      "            let digits: String = cs[i + 1..j].iter().collect();",
      "            if let Some(cell) = digits.parse::<usize>().ok().and_then(|k| d.stack.get(k)) {",
      "                out.push_str(span_text(src, cell.start, cell.end));",
      "            }",
      "            i = j;",
      "        } else if c.is_ascii_alphabetic() {",
      "            let mut j = i + 1;",
      "            while j < cs.len() && (cs[j].is_ascii_alphanumeric() || cs[j] == '_') {",
      "                j += 1;",
      "            }",
      "            let name: String = cs[i + 1..j].iter().collect();",
      "            match name.as_str() {",
      "                \"found\" => out.push_str(&found_text(src, d)),",
      "                \"expected\" => out.push_str(&join_or(&expected_items(&d.expected))),",
      "                _ => {",
      "                    out.push('$');",
      "                    out.push_str(&name);",
      "                }",
      "            }",
      "            i = j;",
      "        } else {",
      "            out.push('$');",
      "            i += 1;",
      "        }",
      "    }",
      "    out",
      "}",
      "",
      "/// Selects the lines of the message template `template` for `d`. A line `$if T text`,",
      "/// where `T` is a terminal index in decimal, is replaced by `text` when `T` is one of",
      "/// the expected terminals of `d`, and is dropped otherwise. Every other line is kept.",
      "fn select_lines(d: &Diagnosis, template: &str) -> String {",
      "    let mut lines: Vec<&str> = Vec::new();",
      "    for line in template.split('\\n') {",
      "        if let Some(rest) = line.strip_prefix(\"$if \") {",
      "            let n = rest.bytes().take_while(|b| b.is_ascii_digit()).count();",
      "            let after = &rest[n..];",
      "            if n > 0 && after.starts_with(' ') {",
      "                if rest[..n].parse::<u16>().map_or(false, |t| d.expected.contains(&t)) {",
      "                    lines.push(&after[1..]);",
      "                }",
      "                continue;",
      "            }",
      "        }",
      "        lines.push(line);",
      "    }",
      "    lines.join(\"\\n\")",
      "}",
      "",
      "/// Renders the syntax error `d` of a parse of `src`. When `message_template` gives a",
      "/// template for `d.shift_state`, the text is `LOC: syntax error: MESSAGE`, where MESSAGE",
      "/// is the template with its lines selected by `select_lines` and its placeholders",
      "/// expanded; otherwise it is",
      "/// `LOC: syntax error: unexpected FOUND; expected LIST`, without `; expected LIST` when",
      "/// nothing is expected. LOC is the 1-based `line:col` of the offending token (columns in",
      "/// characters), or `token N` when `src` is empty.",
      "pub fn render_error(src: &str, d: &Diagnosis) -> String {",
      "    let loc = if src.is_empty() {",
      "        format!(\"token {}\", d.token)",
      "    } else {",
      "        let (line, col) = line_col(src, d.start as usize);",
      "        format!(\"{}:{}\", line, col)",
      "    };",
      "    match message_template(d.shift_state) {",
      "        Some(m) => format!(\"{}: syntax error: {}\", loc, expand_template(src, d, &select_lines(d, m))),",
      "        None => {",
      "            let items = expected_items(&d.expected);",
      "            let found = found_text(src, d);",
      "            if items.is_empty() {",
      "                format!(\"{}: syntax error: unexpected {}\", loc, found)",
      "            } else {",
      "                format!(\"{}: syntax error: unexpected {}; expected {}\", loc, found, join_or(&items))",
      "            }",
      "        }",
      "    }",
      "}",
      "",
      "/// Returns the message of the syntax error `err` of a parse of `tokens`, the tokens of",
      "/// `src`: `render_error` of `diagnose`.",
      "pub fn error_message<T: Terminal>(src: &str, tokens: &[Spanned<T>], err: &ParseError) -> String {",
      "    render_error(src, &diagnose(tokens, err))",
      "}" ] ]
  let lexKey : Option Char → String
    | some c => s!"Some('\\u\{{String.ofList (Nat.toDigits 16 c.toNat)}}')"
    | none => "None"
  let lexMessagesPart : String := if msgs.lexMessages.isEmpty then "" else
    "/// The messages of lex errors, as pairs of the character at the error (`None` at the end\n" ++
    "/// of the input) and its message.\n" ++
    staticArr "LEX_MESSAGES" "(Option<char>, &str)"
      (msgs.lexMessages.map fun (c, m) => s!"({lexKey c}, {rustStr m})") ++ "\n\n"
  let lexerPart := if !hasLexer then "" else "\n\n" ++ String.intercalate "\n" [
      "/// Returns the text of the character `c` between single quotes in a message: `\\'`,",
      "/// `\\\\`, `\\n`, `\\r` and `\\t` for the single quote, the backslash, the line feed, the",
      "/// carriage return and the tab; `\\u{X}`, with `X` the code point in lowercase",
      "/// hexadecimal, for the other characters below U+0020 and for U+007F to U+009F; and `c`",
      "/// itself otherwise.",
      "fn escape_char(c: char) -> String {",
      "    match c {",
      "        '\\'' => \"\\\\'\".to_string(),",
      "        '\\\\' => \"\\\\\\\\\".to_string(),",
      "        '\\n' => \"\\\\n\".to_string(),",
      "        '\\r' => \"\\\\r\".to_string(),",
      "        '\\t' => \"\\\\t\".to_string(),",
      "        c if (c as u32) < 0x20 || (0x7f..=0x9f).contains(&(c as u32)) => {",
      "            format!(\"\\\\u{{{:x}}}\", c as u32)",
      "        }",
      "        c => c.to_string(),",
      "    }",
      "}",
      "",
      lexMessagesPart ++
      "/// Renders the lex error `e` of `src` as `LINE:COL: lex error: unexpected character 'c'`,",
      "/// with `c` written by `escape_char`, or `LINE:COL: lex error: unexpected end of input`",
      if msgs.lexMessages.isEmpty then "/// when the error is at the end."
      else "/// when the error is at the end; or as `LINE:COL: lex error: MESSAGE` when `LEX_MESSAGES`\n/// has a message for `e.ch`.",
      "pub fn format_lex_error(src: &str, e: &LexError) -> String {",
      "    let (line, col) = line_col(src, e.byte_pos);" ++
      (if msgs.lexMessages.isEmpty then "" else
        "\n    if let Some(m) = LEX_MESSAGES.iter().find(|m| m.0 == e.ch) {" ++
        "\n        return format!(\"{}:{}: lex error: {}\", line, col, m.1);\n    }"),
      "    match e.ch {",
      "        Some(c) => format!(\"{}:{}: lex error: unexpected character '{}'\", line, col, escape_char(c)),",
      "        None => format!(\"{}:{}: lex error: unexpected end of input\", line, col),",
      "    }",
      "}",
      "",
      "/// Returns the error message of `src`, or `None` when it parses. `src` is tokenized",
      "/// first, so a lex error anywhere in `src` is reported (by `format_lex_error`) over a",
      "/// syntax error; a syntax error is rendered by `error_message`.",
      "pub fn error_message_str(src: &str) -> Option<String> {",
      "    let mut tokens = Vec::new();",
      "    if let Err(e) = tokenize(src, &mut tokens) {",
      "        return Some(format_lex_error(src, &e));",
      "    }",
      "    let mut stack = Vec::new();",
      "    let mut nodes = Vec::new();",
      "    match parse(&tokens, &mut stack, &mut nodes) {",
      "        Ok(()) => None,",
      "        Err(err) if err.term == u16::MAX => {",
      "            Some(format!(\"internal parser error: inconsistent tables in state {}\", err.state))",
      "        }",
      "        Err(err) => Some(error_message(src, &tokens, &err)),",
      "    }",
      "}" ]
  core ++ lexerPart

/-- The Rust source for a grammar's lexer (if it has a `%lexer` block) and parser.
    `messages` is the compiled messages file of the grammar; with `none`, the error layer
    uses the display names derived from the `.lig` and has no message and no group. -/
def generateRustFrom (s : Surface) (prepared : PreparedGrammar) (source : String := "")
    (messages : Option Runtime.Exec.ErrorFormat := none) :
    Except String String := do
  let g := prepared.augmented
  let msgs := messages.getD (derivedErrorFormat s prepared.source.numTerminals)
  let augEof := g.numTerminals - 1
  if g.prods.size ≥ 0x8000 then throw "too many productions for the Rust node encoding"
  -- With a `%lexer` block the lexer owns `Tok`; without one, the caller supplies tokens
  -- by implementing `Terminal` (`Kind` is the plain terminal index).
  let lexer ← match s.lexer with
    | some spec => renderLexer s augEof spec
    | none => pure ""
  let parser := renderParser prepared
  -- With a lexer: lex and parse in one pass, reporting a lex error over a parse error.
  let parser := if s.lexer.isNone then parser else parser ++ "\n\n" ++ String.intercalate "\n" [
    "/// Lexes and parses `src` without a token vector; a lex error anywhere wins over a parse error.",
    "pub fn parse_str<N: NodeSink>(",
    "    src: &str,",
    "    stack: &mut Vec<Entry>,",
    "    nodes: &mut N,",
    ") -> Result<(), StreamError<LexError>> {",
    "    let mut lexer = Lexer::new(src);",
    "    match parse_from(&mut lexer, stack, nodes) {",
    "        Err(StreamError::Parse(p)) => match lexer.finish() {",
    "            Err(e) => Err(StreamError::Lex(e)),",
    "            Ok(()) => Err(StreamError::Parse(p)),",
    "        },",
    "        r => r,",
    "    }",
    "}" ]
  let parser := parser ++ "\n\n" ++ renderErrorLayer msgs g.numTerminals s.lexer.isSome
  -- With Rust actions in the `.lig`: the value stacks and `parse_values`.
  let values ← if hasRustActions s then do
      let plan ← planValues s
      let tokLt ← if s.lexer.isSome then do pure (← renderTok s augEof).1 else pure ""
      renderValueParser s plan (if s.lexer.isSome then "Tok" else "Kind") tokLt
    else pure ""
  -- Terminal constants. The `%eof` token's own declaration slot is unused (it is
  -- renamed to the augmented end terminal).
  let mut consts : Array String := #[]
  for (t, i) in s.tokens.zipIdx do
    let idx := if t.name == s.eof then augEof else i
    consts := consts.push s!"    pub const {t.name}: u16 = {idx};"
  let header := String.intercalate "\n" [
    "// Generated by LeanParserGenerator from a .lig grammar. DO NOT EDIT." ++
      (if source.isEmpty then "" else s!"\n// Source: {source}"),
    "// Backend: rust (prototype; see docs/RUST_PARSER.md).",
    "#![allow(dead_code)]" ]
  let common := String.intercalate "\n\n" [
    s!"pub const EOF: u16 = {augEof};",
    "/// The terminal index of a token, as the parser reads it.\n" ++
      "pub trait Terminal {\n    fn term(&self) -> u16;\n}",
    "/// A token with its byte span in the source.\n" ++
      "#[derive(Clone, Debug, PartialEq, Eq)]\n" ++
      "pub struct Spanned<T> {\n    pub tok: T,\n    pub start: u32,\n    pub end: u32,\n}",
    String.intercalate "\n" [
      "/// A pull-based token stream for `parse_from`.",
      "pub trait TokenSource<T> {",
      "    type Error;",
      "    /// The current token, not consumed; `None` past the last token.",
      "    fn peek(&mut self) -> Result<Option<&Spanned<T>>, Self::Error>;",
      "    /// Consume the current token.",
      "    fn bump(&mut self);",
      "}",
      "",
      "/// A `TokenSource` over a token slice.",
      "pub struct SliceSource<'s, T> {",
      "    tokens: &'s [Spanned<T>],",
      "    pos: usize,",
      "}",
      "",
      "impl<'s, T> SliceSource<'s, T> {",
      "    pub fn new(tokens: &'s [Spanned<T>]) -> Self {",
      "        SliceSource { tokens, pos: 0 }",
      "    }",
      "}",
      "",
      "impl<'s, T> TokenSource<T> for SliceSource<'s, T> {",
      "    type Error = std::convert::Infallible;",
      "    #[inline(always)]",
      "    fn peek(&mut self) -> Result<Option<&Spanned<T>>, Self::Error> {",
      "        Ok(self.tokens.get(self.pos))",
      "    }",
      "    #[inline(always)]",
      "    fn bump(&mut self) {",
      "        self.pos += 1;",
      "    }",
      "}" ],
    "/// Terminal indices by token name.\npub mod term {\n" ++
      "\n".intercalate consts.toList ++ "\n}" ] ++ "\n"
  let kind := if s.lexer.isSome then [] else [
    "/// A token that is only its terminal index, for grammars without a lexer.\n" ++
    "#[derive(Clone, Copy, Debug, PartialEq, Eq)]\n" ++
    "pub struct Kind(pub u16);\n\n" ++
    "impl Terminal for Kind {\n    fn term(&self) -> u16 {\n        self.0\n    }\n}"]
  return String.intercalate "\n\n" (
    [header, common] ++ kind ++ (if lexer.isEmpty then [] else [lexer]) ++ [parser ++ "\n"] ++ (if values.isEmpty then [] else [values]))

end Emit.Rust
