# Item streaming for list-shaped grammars (design draft)

Status: draft for discussion, nothing implemented. The idea is sub-entry points that
define items. The goal is higher throughput and bounded memory on inputs that are
mostly one long list, such as the `.code` section of `test/asm`, and a design that also
allows parsing one list in parallel chunks (§7).

## 1. What the measurements say

All numbers: `test/asm`, input from `gen_large.py --seed 1`, `BENCH_STREAM=1
BENCH_ITERS=3`, one process on one core (`taskset -c 20`), HEAD fc356f7. These numbers predate the
left-recursive list macros (§9); §5.1 has the measurements of the fold and cursor
prototypes on the current macros.

To bound the gain, I replaced the action of `code ::= code entry` so that it drops the
entry instead of pushing it (Rust: `std::hint::black_box(&e); drop(e); xs`; Lean:
`fuse26` and `semV 26` return `xs`). This is what an item sink that discards its items
costs: every entry is still built, then freed right away.

| backend | input | variant | ns/token | MB/s | peak RSS |
|---|---|---|---|---|---|
| Rust | 10 MB | `parse_values_str` (AST kept) | 76.3, 76.6 | 47.7 | 124 MiB |
| Rust | 10 MB | entries dropped | 45.3 to 45.9 | 80.0 | 12 MiB |
| Rust | 100 MB | entries dropped | 45.2 | 80.8 | 98 MiB |
| Rust | 10 MB | trace parser (`parse_str`, no values) | 28.2, 30.3 | 120 to 129 | 12 MiB |
| Lean | 10 MB | `parseStr` (AST kept) | 221.1, 222.8, 222.0 | 16.4 | 195 MiB |
| Lean | 10 MB | entries dropped | 177.6 to 179.6 | 20.4 | 35 MiB |

Rust is 40% faster and Lean 20% faster. In both, peak RSS falls to about the size of the
source. I think the time saved is mostly cache misses: a freed entry's memory is reused
for the next entry while it is still in cache, while a kept AST grows past the cache. I
did not count misses. In Rust, the remaining 15 to 17 ns/token above the trace parser is
building and freeing the values. A real
sink adds its own cost on top of these numbers.

## 2. Automaton facts this relies on

For a left-recursive list `L ::= L I | ε` in any LR automaton: if `L` is entered from
state `s` and `q = goto(s, L)`, then reducing `L ::= L I` pops back to `s` and pushes
`goto(s, L) = q` again. So between two items the stack is the same cells up to the value
in the `L` cell. I call `q` the loop state of `L` in context `s`.

On `asm.lig` (computed from `ACTION` and `GOTO` in `rust/src/generated.rs`): `code` has one context, `goto(13, code) = 27`. State 27 shifts
`D_MARK`, `D_ALIGN`, `OPCODE` and `LBL`, which are `FIRST(entry)`, and reduces
`section ::= D_CODE code` (production 12) on the section directives and EOF. No other
state shifts any of these four terminals. Section 7 uses that.

With a right-recursive rule (`L ::= I L | ε`, which `list(X)` was before #18) there is no loop state: the stack grows
by one cell per item and the `L` reductions run at the end of the list, last item first.

## 3. Proposal

The user marks a list nonterminal `L` as itemized. In the item-streaming parser:

- every reduction of a production of `L` passes each `I` argument, in order, to a sink,
  with its span, and produces `empty_L` instead of running the `.lig` action;
- every other action runs unchanged, so the parent of `L` gets `empty_L`. On asm,
  `section ::= D_CODE es=code { Section.code es }` gives `Section.code #[]`;
- the tables, the lexer, and accept/reject are the same as `parseStr`/`parse_values_str`.

`empty_L` is the value of the `ε` alternative of `L` when it has one with no arguments
(`#[]` / `Vec::new()` for `code`). Otherwise, for example for a
`separated_nonempty_list`-shaped `L ::= L SEP I | I`, the user supplies it.

A list must be left-recursive to be itemized: every production of `L` is either
`L ::= L α` or has no `L` on its right-hand side, and contains `I` exactly once, with
the other symbols terminals. The generator rejects right-recursive lists with a message
that shows the left-recursive form, which `test/asm/README.md` already recommends for
long lists. The built-in list macros are left-recursive (§9), so a macro list can be itemized too.

Nesting works by marking several lists. If asm's top level were `sections ::= sections
section | ε` and both `sections` and `code` were itemized, the sink would receive the
entries of a `.code` section, then `Section.code #[]`, then the next section. Items
arrive in reduction order, which is input order, with an inner list's items before its
enclosing item.

Items arrive one token late: an entry is reduced when the token after it is seen, since
asm instructions have no terminator. Items reduced before a syntax error have already
been given to the sink, so the sink sees a prefix of the input that the parser
eventually rejects. The final result tells the caller whether to discard them.

### Why the value is replaced by a constant

I considered two other designs.

- **Begin/end events with no enclosing value** (an earlier draft). This changes the
  action interface, since `Section.code es` has no `es` to read. The hollow value keeps
  every `.lig` action as it is.
- **Overridable fold actions**, where `L`'s cell holds a user accumulator updated by a
  user step function. This is more general, but the parent action then receives the
  accumulator type instead of `Array Entry`, and the `L` value differs between two
  points of the list. The constant `empty_L` is what makes the stack at every item
  boundary identical (§2), which is what §7 needs.

### 3.1 Begin events

When the base production of an itemized `L` reduces (the production with no `L` on its
right-hand side), the sink first receives `begin_L(pos)`, then that production's items
if it has any. For `code ::= ε` this happens right after `D_CODE` is shifted, before the
first entry. `pos` is the end offset of the last shifted token, or 0 at the start of the
input. Both backends know it without looking ahead: the Rust loop keeps `prev_end`, and
in Lean it is the `e` field of the top cell. A begin event carries no values from before
the list. A grammar that needs them, for a section name for example, factors the header
into its own nonterminal.

With `sections` and `code` both itemized, the asm sink receives `begin_sections`, the
other sections, `begin_code`, the entries, `Section.code #[]`, and so on. Every list gets
one begin event, including an empty one. An end event is not needed: the enclosing
item, or the final result, closes the list.

## 4. Rust API

Generated per grammar, with one method per itemized list:

```rust
pub trait ItemSink<'a> {
    fn begin_code(&mut self, pos: u32);
    fn code(&mut self, item: crate::ast::Entry<'a>, span: Span);
}
pub fn parse_items_from<'a, S: TokenSource<Tok<'a>>, K: ItemSink<'a>>(
    source: &mut S, stacks: &mut Stacks<'a>, sink: &mut K,
) -> Result<crate::ast::Program<'a>, StreamError<S::Error>>;
pub fn parse_items_str<'a, K: ItemSink<'a>>(
    src: &'a str, stacks: &mut Stacks<'a>, sink: &mut K,
) -> Result<crate::ast::Program<'a>, StreamError<LexError>>;
```

The body is `parse_values_from` with the actions of `L`'s productions replaced by
`sink.code(e, e_span)` and a push of `empty_L`. The trait is generic, so each sink gets a
monomorphized copy and the call is inlined. `parse_values_from` stays as it is. The
generated file then holds two copies of the action `match`; merging them into one
function generic over a mode is possible later if code size matters.

## 5. Lean API

```lean
class ItemSink (σ : Type) where
  beginCode : σ → Nat → σ
  code : σ → Entry → Runtime.Span → σ

def parseItems [ItemSink σ] (input : String) (init : σ) (logNSteps : Nat := 20) :
    Runtime.Exec.Result VP × σ
```

The engine is `goStream` with one more loose argument `acc : σ`, `@[specialize]` on the
sink instance, so the sink is not called through `lean_apply`. The reduce of an itemized
production goes to a generated `@[inline]` function in continuation-passing style,
`(acc, stk) ↦ k (ItemSink.code acc e sp) (pushGoto … empty_L tl)`, so no pair is
allocated per item. Other productions use `fuse` as now. The accumulator is returned on
reject too: it holds the items of the prefix before the error.

The sink is a pure fold. Processing items in `IO` as they arrive would need a monadic
engine or a resumable cursor (`next : Cursor → Step Item Cursor`, Menhir's incremental
API). Both are possible later; the cursor costs one allocation per item.

### 5.1 Resumable cursor

`goItems` is a tail-recursive loop whose state is its loose arguments: fuel, stack,
lookahead (`isEnd`, `t`, `a`, `b`) and lexer state (`lf`, `li`, `ls`, `lfin`). A cursor
is a structure holding those fields and the input bytes. `Cursor.next : Cursor → Event`
runs the same loop, but where `goItems` would call the sink, it returns
`.item it sp c'` or `.begin l pos c'` with the cursor saved at that point. When the run
ends it returns `.done r`. A consumer in `IO` loops over `next`, and the loop terminates
because the fuel stored in the cursor decreases between two events. The fold version is
then a loop over the cursor, or stays a separate specialized loop if that is faster.

Cost: one `Cursor` and one `Event` allocation per item, about 6 tokens on asm. Proof:
`iterate (next c)` equals `goItems` with the list sink, by induction on the fuel, the same
shape as `goStream_eq_goSrc`.

In Rust, the cursor is a struct holding `Stacks`, the token source, `ti` and `prev_end`,
and implementing `Iterator<Item = Event<'a>>`. `Event` is a generated enum with one item
variant and one begin variant per itemized list. `next` runs the loop until the next
event. The hot loop is unchanged, but its locals are reloaded from the struct once per
event. The final result is read from the struct after `None`.

**Measured.** Prototypes for the `code` list of asm, patched by hand against the generated
parsers: the Lean `goItems` (fold) and `goCur` plus a driver loop (cursor), and the Rust
`parse_items_fold_from` with an `FnMut` sink and an `ItemCursor` implementing `Iterator`.
"ast" is `parseStr` / `parse_values_str` followed by the same work over the returned AST.
The per-entry work is the same in all three (count the entry and its operands), and all
three give the same total on the samples and the 1, 10 and 100 MB inputs. Five rounds,
interleaved, one process per row and round on core 20; medians in ns/token, the range
over the 5 processes, and the change against the fold.

| backend | input | variant | ns/token | range | vs fold | peak RSS (MiB) |
|---|---|---|---|---|---|---|
| Rust | 1 MB | ast | 51.6 | 50.8–52.2 | +28.3% | 16 |
| Rust | 1 MB | fold | 40.2 | 39.9–40.3 | | 3 |
| Rust | 1 MB | cursor | 42.4 | 42.0–43.6 | +5.4% | 3 |
| Rust | 10 MB | ast | 68.4 | 67.9–68.7 | +70.5% | 127 |
| Rust | 10 MB | fold | 40.1 | 40.0–40.2 | | 12 |
| Rust | 10 MB | cursor | 42.2 | 41.9–42.3 | +5.2% | 12 |
| Rust | 100 MB | ast | 72.8 | 72.4–73.0 | +80.6% | 1364 |
| Rust | 100 MB | fold | 40.3 | 40.1–42.4 | | 98 |
| Rust | 100 MB | cursor | 42.2 | 41.9–43.6 | +4.8% | 98 |
| Lean | 1 MB | ast | 199.2 | 198.0–200.0 | +9.0% | 31 |
| Lean | 1 MB | fold | 182.7 | 181.7–183.6 | | 17 |
| Lean | 1 MB | cursor | 191.2 | 190.7–191.9 | +4.6% | 17 |
| Lean | 10 MB | ast | 217.5 | 217.1–218.8 | +17.7% | 195 |
| Lean | 10 MB | fold | 184.8 | 182.8–186.2 | | 35 |
| Lean | 10 MB | cursor | 191.1 | 190.2–192.1 | +3.4% | 35 |
| Lean | 100 MB | ast | 221.6 | 221.3–223.5 | +20.1% | 1593 |
| Lean | 100 MB | fold | 184.4 | 182.9–185.8 | | 207 |
| Lean | 100 MB | cursor | 192.6 | 192.0–195.6 | +4.4% | 207 |

The cursor costs 3–5% over the fold in both backends at every size, and the ranges do not
overlap. Its peak RSS is the fold's. The fold takes 15–17% less time than building the AST
in Lean at 10 and 100 MB, and 41–45% less in Rust.

The prototypes are not in the repository. They patch `AsmParser` and `generated.rs`
directly: production 26 is hard-coded, and there are no begin events and no proofs.

### 5.2 What the cursor makes incremental, and what it does not

"Incremental parsing" covers three different things. The cursor gives the first. It is
also the base the other two would build on.

1. **Suspend and resume** (Menhir's incremental API). The consumer drives the parser
   instead of the parser calling a sink:
   - it can stop early, after the first N entries or at the first entry that matches a
     condition, by dropping the cursor; the fold always runs to the end of the input;
   - it can run effects (`IO`) between items at its own pace; the Lean fold is pure;
   - in Lean a cursor is an immutable value, so it can be kept and resumed more than once,
     for example one cursor per item boundary as a checkpoint. Resuming a cursor that is
     still referenced elsewhere makes the engine copy the stack cells it would otherwise
     reuse in place, so the second resume costs more than the first; not measured. The
     Rust `ItemCursor` owns mutable `Stacks`, so a Rust checkpoint needs `Clone` on the
     cursor (and on the values on the stacks).

   Cost: 3–5% over the fold (§5.1).

2. **Input that arrives in pieces** (push-style input, a `NeedMore` result). The cursor
   does not give this. It suspends when an item is reduced, not when the input runs out:
   the pull lexer `Lexer.pullAuxF` (`Lexer/BytePull.lean`) reads from a `ByteArray` that
   holds the whole input. Chunked input needs a resumable lexer that, at the end of a
   buffer, keeps the DFA state, the start of the current token and the last accepting
   position, because the token may continue into the next chunk. The statement to prove is
   `tokenize (a ++ b) = resume (resume init a) b`. The cursor would get one more event,
   `needInput c`, returned when the lexer suspends; the parser state is already in the
   cursor. In Rust the tokens borrow `&'a str` slices of the source, so a token that spans
   two chunks needs an owned copy or a source that keeps the chunks alive.

3. **Re-parsing after an edit** (Wagner and Graham's incremental LR, tree-sitter). The
   cursor does not give this either, but with item streaming it comes close. Because the
   `L` value is the constant `empty_L`, the stack at every item boundary of `L` is the same
   (§2). After an edit inside item `k`, the parser can resume from the checkpoint saved at
   the boundary before item `k`, and stop at the first later boundary where it is back at
   the loop state and the new token stream agrees with the old one, shifted by the length
   of the edit. The items between are replaced, the rest are kept with shifted spans. The
   check is the one of §7 (stack back at the base, lexer resynchronized), so the
   correctness argument is the same. Not prototyped or measured.

## 6. What is proved

Plan, in stages. Each stage is useful without the next.

1. **Same control.** The hollow table `fH` has the same `actionData`, `gotoData`,
   `lenData`, `lhsData` and `defRedData` as `flat`, and differs only in `sem`. A generic
   lemma: two runs over tables that differ only in `sem` take the same steps and give
   the same `.reject s t`, `.timeout`, `.err`, or `.ok`. So `parseItems` accepts exactly
   when `parseStr` does, and rejects at the same state and token. `run_erase`, removed
   when the specification gained spans (#20), was the special case of tables that differ
   only in spans.
2. **The stream is a writer run.** Define the writer table `fW` over `List Item × V`:
   production `p` concatenates the writers of its arguments, appends its items if it is
   an `L` production, and computes `semH p`. Generic theorem: `parseItems input init =
   (r, items.foldl emit init)`, where `(items, r)` is `Exec.run fW` split. Per grammar,
   the generator emits `FuseOK`-style proofs for the few itemized productions, the same
   shape as `fuseOK<p>`. The invariant of the simulation is that `acc` is the fold of
   the concatenated writers of the stack cells, bottom to top. It holds because a reduce
   concatenates the writers of a contiguous run of top cells in order.
3. **Tree characterization.** The validators read only `GrammarSig` (Runtime/Grammar.lean),
   so a dependent `Grammar` with the writer semantics reuses `safety` and `completeness`
   unchanged. With the per-production refinement proofs for `fW` (the `rfl` proofs that
   `CodegenVerified` already emits for `flat`), the target statement is: if `parse ts =
   some v`, there is one parse tree `t` with `v = ⟦t⟧`, the items are the hollow values
   of the `I`-children of the `L`-nodes of `t` in left-to-right order, and the returned
   value is `t`'s hollow semantics. This needs nothing grammar-specific beyond the
   emitted refinement.

I do not plan to state "full value = hollow value with the items plugged back in",
because writing `plug` requires knowing how each action uses `es`, which the generator
does not know. Instead, CI checks that a sink collecting the items and a dump of the
hollow value reproduce `--dump` on the asm samples and large inputs.

## 7. Parallel parsing of one list

This is the reason for the constant `empty_L`. Take a list `L` with loop state `q` in
context `s`. Cut the input at byte offsets `b_1 < … < b_k` inside the list.

- **Stack.** At every item boundary the sequential stack is the same `P ++ [(s, …),
  (q, empty_L)]`, where `P` is the stack below. A chunk can therefore be parsed from
  the two-cell base `[s, (q, empty_L)]`. It never pops below `s`: the only reduce that
  pops the `q` cell is `L ::= L I`, which needs `s` for its goto, and the chunk stops
  before any reduce that would pop `s` (production 12 on asm).
- **Chunk run.** Chunk `i` lexes and parses from `b_i`. It stops when its next token
  starts at or after `b_{i+1}` and the stack is back at the base, and it passes when the
  action of `q` on that token is a shift. Its items go to its own sink.
- **Lexer.** Chunk `i` lexes from `b_i` in the start mode. It agrees with the sequential
  lexer when the sequential lexer has a lexeme boundary at `b_i`, or at least resumes
  the same token sequence. Chunk `i-1` checks this: its last lexeme must end exactly
  where chunk `i`'s first lexeme starts.
- **Result.** Chunk 0 is the sequential parse up to `b_1`, ending with `P ++ [s, q]`. If
  every chunk passes, the sequential parse from `P ++ [s, q]` continues from `b_k` to
  the end, and the item list is the concatenation of the chunks' lists. If a chunk fails
  (the cut fell outside the list, or the lexer did not resynchronize), the parse
  restarts sequentially from the last chunk that passed. The cut points are untrusted
  heuristics. Correctness comes from the checks, by determinism of the automaton and of
  the lexer, and is provable as a lemma about `goFast` on stacks with a common prefix.

A generator-side check finds the cut points. A terminal is a *sync terminal* of `L` if
the only states that shift it are loop states of `L`. On asm, `OPCODE`, `LBL`, `D_MARK`
and `D_ALIGN` are sync terminals of `code` (§2), so any occurrence of one of them in a
valid input starts an entry. For asm, a cut at a line start before an uppercase letter,
`.mark` or `.align` always works lexically. Comments stop before `\n`, strings exclude
`\n`, and whitespace cannot extend into a letter. That is an argument about this lexer,
not a proof, so the runtime check above stays.

Item sinks must then be combinable: each chunk folds from `init`, and the results are
combined in order. For a `List`/`Array` sink this is concatenation. For a general sink,
the user supplies the combine and its associativity.

The expected speedup is up to the number of cores, minus the sequential prefix and
suffix and the cost of finding cuts. I have not measured it.

## 8. Generator changes

- Syntax: a way to mark `L`, and optionally its `empty_L` (Lean and `!!rust{…}`). See
  open question 1. A new `%option` goes through `optionSpecs` (`Frontend/File.lean`)
  and needs no `lig.lig` change. A new directive means regenerating `LigParser`.
- Checks (`Frontend/Diagnostics.lean`, so the language server reports them too): `L`
  is left-recursive in the sense of §3, `I` occurs exactly once per production, and
  `empty_L` exists. Report the sync terminals.
- Lean: `Emit/Codegen.lean` emits `ItemSink`, the itemized reduces and `parseItems`.
  New engine `goItems` in `Lexer/StreamRun.lean` beside `goStream`. Stage-1 and stage-2
  lemmas in `Runtime/ExecStream.lean` or a new `Runtime/ExecItems.lean`.
  `Emit/CodegenVerified.lean` gets the stage-3 refinement.
- Rust: `Emit/Rust/Values.lean` emits `ItemSink`, `parse_items_from` and
  `parse_items_str`, and, if the cursor is chosen, `Event` and the cursor struct. The
  prototype's cursor is the loop of `parse_values_from` moved into a function that takes
  `ti` and `prev_end` by reference and returns `Step::Item` or `Step::Done`; the
  generator can emit it the same way.
- Lean cursor (if chosen): `Cur`, `Ev`, `goCur` and `Cur.next` beside `goItems`, and the
  lemma that iterating `next` equals `goItems` with the list sink.
- asm: make `code` itemized and add `BENCH_ITEMS=1` to both drivers, plus the
  collect-and-dump agreement check in CI.

## 9. Decisions and open questions

Decided:

1. The list is marked: `%items code`. A standalone sub-entry parser (`%start entry`) is a
   separate feature, not part of this one.
2. Begin events are emitted (§3.1).
3. `list(X)` and the other list macros are left-recursive and produce `Array`/`Vec`
   (implemented, see `Frontend/Macros.lean` and the CHANGELOG). `separated_list(sep, X)`
   is `ε` or `separated_nonempty_list(sep, X)` and no longer accepts a trailing
   separator.
4. Proof stage 3 (§6) is deferred. The first change proves stages 1 and 2.

Open:

- How to name a macro instance in `%items` (`%items list(entry)`?) if the user does not
  write the list by hand.
- Lean sink: pure fold, cursor (§5.1), or both. Measured: the cursor costs 3–5% over
  the fold in both backends, with the same peak RSS. If both are generated, the fold can
  stay a separate loop, since a fold written as a loop over the cursor would pay that cost.
- Whether to design chunked input (§5.2, item 2) and edit re-parsing (§5.2, item 3) now, or
  after the first change.
