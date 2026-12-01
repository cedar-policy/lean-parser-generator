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
This module implements the code generator for the verified parser code. This is
*not* verified code: the generator is untrusted, but the generated code can be
verified.

It emits a dependent `Grammar` and `Automaton`, validation proofs, derived `Safe`
and `Complete` properties, and a specification-level `parse` entry.
The semantic types in the grammar are verbatim user-specified code snippets: any
error from the user will be printed in the output of the code generator.

The generated parsing tables are dependently typed: the type of each action
depends on the state index. The action, goto, and item tables are emitted as packed
`Nat` literals with generic decoders that rebuild the dependent values (including the
`Shift`/goto equality proofs) at evaluation time; the validators and refinement checks
evaluate these decoders, so a wrong table is rejected. The symbol-to-type map `semT'`
is a table lookup (`emitSemTable`) rather than a `match`, which keeps `whnf` of the
refinement's encoder cheap. `Fin` supplies the generated `Numbered → Alphabet`
instances.
-/
public import LeanParserGenerator.Frontend.File
public import LeanParserGenerator.Construct.Annotate
public import LeanParserGenerator.Emit.Codegen
public import LeanParserGenerator.Emit.CodegenLexer
public import LeanParserGenerator.Runtime.GrammarView


@[expose] public section

namespace Emit

open Frontend Construct IR
open Emit.Builder
open Lean Emit.Quote

/-! ### Semantic-type lookups (the user's actual Lean types)

Unlike the (executable) parser backend, the dependent `semT` uses each symbol's declared
Lean type directly. Valueless terminals get `Unit`. -/

/-- The Lean type of terminal index `i` (from the surface `%token` declarations);
    `Unit` for a valueless token. -/
def termTy (s : Surface) (i : Nat) : String :=
  match s.tokens[i]? with
  | some t => if t.hasVal then t.ty else "Unit"
  | none => "Unit"

/-- The Lean type of nonterminal index `i` (its rule's `%type`). -/
def nontermTy (s : Surface) (ntNames : Array String) (i : Nat) : String :=
  match ntNames[i]? with
  | some nm =>
    match s.rules.find? (·.lhs == nm) with
    | some r => r.ty
    | none => "Unit"
  | none => "Unit"

/-! ### Emitting the dependent `Grammar` instance -/

/-- Render a grammar symbol in the IR (`IR.Sym`) as a `Symbol` literal over the
    augmented `Fin` index types.
    Uses `⟨i, of_decide_eq_true rfl⟩` (a proof term, not the `by decide` tactic) so the
    `Fin` bound proof is discharged cheaply at scale --- ~54k such literals in Cedar,
    where the tactic overhead per call dominated proof-module compile time. -/
def symLit (sym : IR.Sym) : String :=
  match sym with
  | .term i => s!"Symbol.T ⟨{i}, of_decide_eq_true rfl⟩"
  | .nonterm i => s!"Symbol.NT ⟨{i}, of_decide_eq_true rfl⟩"

/-- Stable generated declaration name for a production's semantic action. -/
def semanticActionName (production : Nat) : String := s!"semanticAction{production}"

/-- Build the presentation view from the same augmented IR consumed by the
    dependent grammar emitter. Compilation of the generated agreement theorem is
    what promotes this untrusted metadata to an inspectable verified view. -/
def buildVerifiedGrammarView (s : Surface) (g' : IR.Grammar) (augProd : Nat) :
    Runtime.VerifiedGrammarView :=
  let realStart := (s.ntIdx s.start).getD 0
  let eofTerminal := g'.numTerminals - 1
  let terminals := (List.range g'.numTerminals).map fun index =>
    let name := g'.termNames[index]?.getD s!"t{index}"
    let semanticType := if index == eofTerminal then "Unit" else termTy s index
    ({ index, name, semanticType } : Runtime.VerifiedTerminalView)
  let nonterminals := (List.range g'.numNonterminals).map fun index =>
    let name := g'.nontermNames[index]?.getD s!"N{index}"
    let semanticType := if index == g'.start then nontermTy s s.ntNames realStart
      else nontermTy s s.ntNames index
    ({ index, name, semanticType } : Runtime.VerifiedNonterminalView)
  let surfaceAlts := s.rules.toList.flatMap (·.alts.toList)
  let productions := (List.range g'.prods.size).map (λ index =>
    let production := g'.prods[index]!
    let rhs := production.rhs.map
      (λ symbol => match symbol with
      | .term terminal => Runtime.VerifiedGrammarSymbol.terminal terminal
      | .nonterm nonterminal => Runtime.VerifiedGrammarSymbol.nonterminal nonterminal)
    let (rhsBinders, actionSource) := match surfaceAlts[index]? with
      | some alternative =>
          (alternative.elems.toList.map (·.binder),
            alternative.action.trimAscii.toString)
      | none => if index == augProd then ([some "x", none], "x")
          else (List.replicate rhs.length none, "()")
    Runtime.VerifiedProductionView.mk index production.lhs rhs rhsBinders actionSource
      (semanticActionName index))
  let tokenMappings := s.tokens.toList.map fun token =>
    let terminal := if token.name == s.eof then eofTerminal else (s.termIdx token.name).getD 0
    ({ token := token.name, terminal } : Runtime.VerifiedTokenMappingView)
  { terminals
    nonterminals
    productions
    tokenMappings
    userStartNonterminal := realStart
    startNonterminal := g'.start
    eofToken := s.eof
    eofTerminal
    augmentedTerminal := eofTerminal
    augmentedNonterminal := g'.start
    augmentedProduction := augProd }

def emitViewList (entries : List String) : String :=
  if entries.isEmpty then "[]" else "[\n" ++ ",\n".intercalate entries ++ "\n  ]"

/-- Emit the inspectable grammar-view value stored in each specification module.
    Kept as string emission: it is pure metadata (no dependent types, no escaping
    beyond `strLit`), and rendering an anonymous structure instance through
    `ppCommand` daggers the field names (`index✝`), which is invalid source. So
    `Syntax` would not help here — there is nothing to grammar-check that the
    string form gets wrong, and the field-name hygiene actively breaks it. -/
def emitVerifiedGrammarView (view : Runtime.VerifiedGrammarView) : String :=
  let terminals := view.terminals.map fun terminal =>
    "    { index := " ++ toString terminal.index ++
      ", name := " ++ strLit terminal.name ++
      ", semanticType := " ++ strLit terminal.semanticType ++ " }"
  let nonterminals := view.nonterminals.map fun nonterminal =>
    "    { index := " ++ toString nonterminal.index ++
      ", name := " ++ strLit nonterminal.name ++
      ", semanticType := " ++ strLit nonterminal.semanticType ++ " }"
  let productions := view.productions.map fun production =>
    let rhs := production.rhs.map fun symbol => match symbol with
      | .terminal index => s!".terminal {index}"
      | .nonterminal index => s!".nonterminal {index}"
    let rhsBinders := production.rhsBinders.map fun binder => match binder with
      | some value => "some " ++ strLit value
      | none => "none"
    "    { index := " ++ toString production.index ++
      ", lhs := " ++ toString production.lhs ++
      ", rhs := " ++ listLit rhs ++
      ", rhsBinders := " ++ listLit rhsBinders ++
      ", actionSource := " ++ strLit production.actionSource ++
      ", semanticAction := " ++ strLit production.semanticAction ++ " }"
  let tokenMappings := view.tokenMappings.map fun mapping =>
    "    { token := " ++ strLit mapping.token ++
      ", terminal := " ++ toString mapping.terminal ++ " }"
  lines [
    "def verifiedGrammarView : Runtime.VerifiedGrammarView :=",
    "  { terminals := " ++ emitViewList terminals,
    "    nonterminals := " ++ emitViewList nonterminals,
    "    productions := " ++ emitViewList productions,
    "    tokenMappings := " ++ emitViewList tokenMappings,
    s!"    userStartNonterminal := {view.userStartNonterminal}",
    s!"    startNonterminal := {view.startNonterminal}",
    s!"    eofToken := {strLit view.eofToken}",
    s!"    eofTerminal := {view.eofTerminal}",
    s!"    augmentedTerminal := {view.augmentedTerminal}",
    s!"    augmentedNonterminal := {view.augmentedNonterminal}",
    "    augmentedProduction := " ++ toString view.augmentedProduction ++ " }"]

/-- Emit `semTbl`, `symIdx`, and `semT'`: the semantic type of every grammar symbol,
    read off one table indexed by symbol number (terminals first, then nonterminals).

    Each table entry pairs the symbol's declared Lean type with its encoder into the
    executable parser's value type `V` (or into `Unit` when no executable module is
    paired with this specification). Both `semT'` and the refinement's
    `refinementEncodeValue` project from the same entry, so the encoder's argument
    type is `semT' s` by definition, with no cast.

    A `match` over every symbol is avoided because `whnf` of an n-arm matcher is
    linear in n and the refinement's encoder mentions `semT'` once per arm, so each
    reduction at a concrete symbol was quadratic (0.3 s on Cedar). `List.getD` at a
    literal index is linear with a small constant. -/
def emitSemTable (s : Surface) (g' : IR.Grammar) (ntNames : Array String)
    (execModule : Option String) : String :=
  let numT' := g'.numTerminals
  let numN' := g'.numNonterminals
  let e := collectTypes s
  let realStart := (s.ntIdx s.start).getD 0
  let target := match execModule with
    | some m => s!"{m}.V"
    | none => "Unit"
  let enc := fun (ty : String) => match execModule with
    | some _ => s!"fun v => .{e.ctorFor ty} v"
    | none => "fun _ => ()"
  -- The ascription fixes the expected type: a bare user type name such as `And` can
  -- otherwise be ambiguous with a root-namespace `Prop` connective.
  let entry := fun (ty : String) => s!"⟨({ty} : Type), {enc ty}⟩"
  let termEntries := (List.range numT').map fun i =>
    entry (if i == numT' - 1 then "Unit" else termTy s i)
  let ntEntries := (List.range numN').map fun i =>
    entry (if i == g'.start then nontermTy s ntNames realStart else nontermTy s ntNames i)
  lines [
    s!"def semTbl : List (Σ T : Type, T → {target}) := [",
    ",\n".intercalate ((termEntries ++ ntEntries).map ("  " ++ ·)) ++ "]",
    "",
    s!"def semDefault : Σ T : Type, T → {target} := {entry "Unit"}",
    "",
    "def symIdx : Symbol Terminal NonTerminal → Nat",
    "  | .T t => t.val",
    s!"  | .NT n => {numT'} + n.val",
    "",
    "abbrev semT' (s : Symbol Terminal NonTerminal) : Type :=",
    "  (semTbl.getD (symIdx s) semDefault).1" ]

/-- Emit the dependent grammar defs: `box`, the named `semanticAction{n}`s, and
    `prodContents'` with its projections (the symbol → semantic type map `semT'` is
    `emitSemTable`). The `def`/`abbrev`/match skeleton is real `Syntax`; the
    dependent patterns, signatures, and action bodies (which the generator does not
    parse) are leaves. -/
def emitGrammar
    (s : Surface)
    (g' : IR.Grammar)
    (augProd : Nat)
    (ntNames : Array String)
    (_eofIdx : Nat) : EmitM (Array (TSyntax `command)) := do
  let numT' := g'.numTerminals   -- includes augmented `$`
  let nP' := g'.prods.size
  let pairTy := "NonTerminal × List (Symbol Terminal NonTerminal)"
  let sigmaTy := s!"(pr : {pairTy}) × (List Runtime.Span → arrowsRight (semT' (.NT pr.1)) (pr.2.map semT'))"
  let boxSigLeaf ← freshLeaf s!"(pr : {pairTy}) → (act : List Runtime.Span → arrowsRight (semT' (.NT pr.1)) (pr.2.map semT')) → ({sigmaTy})"
  let boxBodyLeaf ← freshLeaf "fun pr act => ⟨pr, act⟩"
  let boxDef ← `(command| def $(mkIdent `box) : $boxSigLeaf := $boxBodyLeaf)
  let mut cmds : Array (TSyntax `command) := #[boxDef]
  -- prodContents' match arms and the action defs.
  let eofTermIdx' := numT' - 1
  let elemTyOf := fun (e : Elem) =>
    match s.termIdx e.sym with
    | some ti => if ti == eofTermIdx' then "Unit" else termTy s ti
    | none => match s.ntIdx e.sym with
              | some ni => nontermTy s ntNames ni
              | none => "Unit"
  let mut surfAlts : Array (String × Array Elem) := #[]
  for r in s.rules do
    for alt in r.alts do
      surfAlts := surfAlts.push (alt.action, alt.elems)
  let mut prodArms : Array (TSyntax `Lean.Parser.Term.matchAltExpr) := #[]
  let symLitStr := fun (sym : IR.Sym) => symLit sym
  for pi in [0:nP'] do
    let prod := g'.prods[pi]!
    let lhsLit := s!"(⟨{prod.lhs}, of_decide_eq_true rfl⟩ : NonTerminal)"
    let rev := prod.rhs.reverse
    let rhsLit := "[" ++ ", ".intercalate (rev.map symLitStr) ++ "]"
    let pairLit := s!"({lhsLit}, {rhsLit})"
    let actionName := semanticActionName pi
    let actionExpr : String := Id.run do
      if h : pi < surfAlts.size then
        let (action, elems) := surfAlts[pi]
        let revElems := elems.reverse
        let binders := (revElems.map (fun e =>
          let nm := match e.binder with | some b => b | none => "_"
          s!"({nm} : {elemTyOf e})")).toList
        let lam := if binders.isEmpty then "" else "fun " ++ " ".intercalate binders ++ " => "
        let lhsTy :=
          let realStart := (s.ntIdx s.start).getD 0
          if prod.lhs == g'.start then nontermTy s ntNames realStart
          else nontermTy s ntNames prod.lhs
        -- The action receives the right-hand-side spans first; it binds the span
        -- variables it names (`x_span := __spans.getD i …`), as the executable `semV`.
        let lets := Emit.spanLets elems action "__spans"
        let spanLam := if lets.isEmpty then "fun (_ : List Runtime.Span) => "
          else s!"fun (__spans : List Runtime.Span) => {lets}"
        if binders.isEmpty then
          -- Empty RHS: ascribe to the LHS type so a bare literal action (e.g. `{ 1 }`)
          -- sees its real `OfNat`, not the stuck `arrowsRight (semT' NT) []` match.
          return s!"{spanLam}(({action}) : {lhsTy})"
        else
          return s!"{spanLam}{lam}({action})"
      else if pi == augProd then
        return "fun (_ : List Runtime.Span) (_ : Unit) x => x"
      else
        return "fun (_ : List Runtime.Span) => ()"
    let actNameId := mkIdent (Name.mkSimple actionName)
    let actSigLeaf ← freshLeaf s!"List Runtime.Span → arrowsRight (semT' (.NT {lhsLit})) ({rhsLit}.map semT')"
    let actBodyLeaf ← freshLeaf actionExpr
    cmds := cmds.push (← `(command| def $actNameId : $actSigLeaf := $actBodyLeaf))
    let prodPat ← freshLeaf s!"⟨{pi}, _⟩"
    let prodRhs ← freshLeaf s!"box {pairLit} {actionName}"
    prodArms := prodArms.push (← `(Lean.Parser.Term.matchAltExpr| | $prodPat => $prodRhs))
  let lastPat ← freshLeaf s!"⟨n+{nP'}, h⟩"
  let lastRhs ← freshLeaf "absurd h (by omega)"
  prodArms := prodArms.push (← `(Lean.Parser.Term.matchAltExpr| | $lastPat => $lastRhs))
  let prodContentsSigLeaf ← freshLeaf s!"Production → {sigmaTy}"
  let prodContentsDef ← `(command| def $(mkIdent `prodContents') : $prodContentsSigLeaf $prodArms:matchAlt*)
  cmds := cmds.push prodContentsDef
  -- prodLhs'/prodRhsRev'/prodAction' are fixed projections; leaf their bodies.
  let prodLhsSig ← freshLeaf "Production → NonTerminal"
  let prodLhsBody ← freshLeaf "fun p => (prodContents' p).1.1"
  cmds := cmds.push (← `(command| def $(mkIdent `prodLhs') : $prodLhsSig := $prodLhsBody))
  let prodRhsSig ← freshLeaf "Production → List (Symbol Terminal NonTerminal)"
  let prodRhsBody ← freshLeaf "fun p => (prodContents' p).1.2"
  cmds := cmds.push (← `(command| def $(mkIdent `prodRhsRev') : $prodRhsSig := $prodRhsBody))
  let prodActSig ← freshLeaf "(p : Production) → List Runtime.Span → arrowsRight (semT' (.NT (prodLhs' p))) ((prodRhsRev' p).map semT')"
  let prodActBody ← freshLeaf "fun p => (prodContents' p).2"
  cmds := cmds.push (← `(command| def $(mkIdent `prodAction') : $prodActSig := $prodActBody))
  return cmds

/-- Emit standalone `tokenTerm'`/`tokenSem'` defs over the user's token type.
    `tokenTerm'` returns the terminal `Fin` index; `tokenSem'` the carried value
    (or `()` for valueless / eof). The eof token maps to the augmented `$` index.
    Note `tokenSem'`'s dependent return type `semT' (.T (tokenTerm' tok))` must
    reduce, which it does since `tokenTerm'` and `semT'` are concrete defs. -/
def emitToken (s : Surface) (eofIdx : Nat) : EmitM (Array (TSyntax `command)) := do
  let tokTyLeaf ← freshLeaf s.tokenType
  let stringId := mkIdent `String
  let terminalId := mkIdent `Terminal
  let mut nameArms : Array (TSyntax `Lean.Parser.Term.matchAltExpr) := #[]
  for t in s.tokens do
    let ctor := mkIdent (Name.mkSimple t.name)
    let nameLit := Syntax.mkStrLit t.name
    if t.hasVal then
      nameArms := nameArms.push (← `(Lean.Parser.Term.matchAltExpr| | .$ctor:ident _ => $nameLit))
    else
      nameArms := nameArms.push (← `(Lean.Parser.Term.matchAltExpr| | .$ctor:ident => $nameLit))
  let nameDef ← `(command| def $(mkIdent `tokenName') : $tokTyLeaf → $stringId $nameArms:matchAlt*)
  let mut termArms : Array (TSyntax `Lean.Parser.Term.matchAltExpr) := #[]
  for (t, i) in s.tokens.zipIdx do
    let idx := if t.name == s.eof then eofIdx else i
    let ctor := mkIdent (Name.mkSimple t.name)
    let finLeaf ← freshLeaf s!"⟨{idx}, of_decide_eq_true rfl⟩"
    if t.hasVal then
      termArms := termArms.push (← `(Lean.Parser.Term.matchAltExpr| | .$ctor:ident _ => $finLeaf))
    else
      termArms := termArms.push (← `(Lean.Parser.Term.matchAltExpr| | .$ctor:ident => $finLeaf))
  let termDef ← `(command| def $(mkIdent `tokenTerm') : $tokTyLeaf → $terminalId $termArms:matchAlt*)
  let semRetLeaf ← freshLeaf "semT' (.T (tokenTerm' tok))"
  let tokBinder := mkIdent `tok
  let mut semArms : Array (TSyntax `Lean.Parser.Term.matchAltExpr) := #[]
  for t in s.tokens do
    let ctor := mkIdent (Name.mkSimple t.name)
    if t.hasVal && t.name != s.eof then
      let x := mkIdent `x
      semArms := semArms.push (← `(Lean.Parser.Term.matchAltExpr| | .$ctor:ident $x => $x))
    else if t.hasVal then
      semArms := semArms.push (← `(Lean.Parser.Term.matchAltExpr| | .$ctor:ident _ => ()))
    else
      semArms := semArms.push (← `(Lean.Parser.Term.matchAltExpr| | .$ctor:ident => ()))
  let semDef ← `(command| def $(mkIdent `tokenSem') : ($tokBinder : $tokTyLeaf) → $semRetLeaf $semArms:matchAlt*)
  return #[nameDef, termDef, semDef]

/-! ### Emitting the dependent `Automaton` instance -/

/-- Number of bits needed to store every value in `0 … n`. -/
def bitWidth (n : Nat) : Nat := Nat.log2 n + 1

/-- Pack `fields` into one natural number, `width` bits per field, field 0 lowest. -/
def packFields (width : Nat) (fields : List Nat) : Nat :=
  (fields.zipIdx.foldl (fun acc (v, i) => acc ||| (v <<< (width * i))) 0)

/-- Emit automaton tables and certificate annotations.

    LR state 0 is represented only by `Init`; state `k + 1` is represented by
    `Ninit ⟨k⟩`. Keeping the initial and non-initial types disjoint is required by
    validation. Reducible `lastSymb'` makes shift/goto equalities `rfl`. -/
def emitAutomaton (g' : IR.Grammar) (tables : Tables) (ann : Annotations)
    (nul : Array Bool) (fst : Array (List Nat)) : EmitM String := do
  let numStates := tables.numStates
  let numNI := numStates - 1
  let numT' := g'.numTerminals
  let numN' := g'.numNonterminals
  let stateMember := fun (si : Nat) =>
    if si == 0 then "(match s with | .Init _ => true | _ => false)"
    else s!"(match s with | .Ninit ⟨{si-1}, _⟩ => true | _ => false)"
  let mut L : Array String := #[]
  -- Reducibility makes generated shift/goto equality proofs `rfl`.
  L := L.push "abbrev lastSymb' : NonInitState → Symbol Terminal NonTerminal"
  L := L.push "  | s => match s with"
  for k in [0:numNI] do
    let symStr := match ann.lastSymb[k+1]! with
      | some sym => symLit sym
      | none => "Symbol.NT ⟨0, of_decide_eq_true rfl⟩"
    L := L.push s!"    | ⟨{k}, _⟩ => {symStr}"
  L := L.push "    | _ => Symbol.NT ⟨0, of_decide_eq_true rfl⟩"
  L := L.push ""
  L := L.push "def startNt' : InitState → NonTerminal"
  L := L.push s!"  | _ => ⟨{g'.start}, of_decide_eq_true rfl⟩"
  L := L.push ""
  L := L.push "abbrev St := State InitState NonInitState"
  L := L.push ""
  -- `actionTable'`, `gotoTable'` and `items'` are packed `Nat` tables with generic
  -- decoders instead of one `match` arm per cell. A row is one literal holding
  -- fixed-width bit fields, so the elaborator sees one numeral per state. The
  -- decoders rebuild the dependent values, including the `Shift`/goto equality
  -- proofs. The tables are untrusted: the validators and refinement checks
  -- evaluate the decoders, so a wrong table is rejected. On Cedar the old forms cost
  -- 5 s (goto), 4 s (code arrays), 57 s (items) and 9 s (compiling `actionTable'`).
  --
  -- Action cell encoding: `0` = Fail, `2*p+1` = Reduce production p,
  -- `2*s+2` = Shift state s. Field `numT'` of an action row is the state's
  -- default reduction: `0` = none, `p+1` = reduce p.
  let actCode := fun (st : Nat) (t : Nat) =>
    match (tables.action.getD st #[]).getD t Act.error with
    | .shift j => 2 * (j - 1) + 2
    | .reduce p => 2 * p + 1
    | .error => 0
  let defCode := fun (st : Nat) =>
    match tables.defaultReduce.getD st none with
    | some p => p + 1
    | none => 0
  let actRowFields := fun (st : Nat) =>
    (List.range numT').map (actCode st) ++ [defCode st]
  let actWidth := bitWidth (((List.range numStates).map fun st =>
    (actRowFields st).foldl max 0).foldl max 0)
  let actRows := (List.range numStates).map fun st => packFields actWidth (actRowFields st)
  let gotoCode := fun (st : Nat) (n : Nat) =>
    match (tables.goto.getD st #[]).getD n none with
    | some j => j  -- `j` is a Pager state number ≥ 1, i.e. target index `j-1`, plus one
    | none => 0
  let gotoRowFields := fun (st : Nat) => (List.range numN').map (gotoCode st)
  let gotoWidth := bitWidth (((List.range numStates).map fun st =>
    (gotoRowFields st).foldl max 0).foldl max 0)
  let gotoRows := (List.range numStates).map fun st => packFields gotoWidth (gotoRowFields st)
  let natArray := fun (name : String) (xs : List Nat) =>
    s!"def {name} : Array Nat :=\n  #[" ++ ",\n    ".intercalate (xs.map toString) ++ "]"
  L := L.push "/-- Read the `width`-bit field number `i` of a packed table row. -/"
  L := L.push "def packedField (row width i : Nat) : Nat := (row >>> (width * i)) % (1 <<< width)"
  L := L.push ""
  L := L.push "def stateRow : St → Nat"
  L := L.push "  | .Init _ => 0"
  L := L.push "  | .Ninit s => s.val + 1"
  L := L.push ""
  L := L.push s!"def decodeLA (term : Terminal) (code : Nat) : LookaheadAction NonInitState lastSymb' term :="
  L := L.push "  if code = 0 then LookaheadAction.Fail"
  L := L.push "  else if code % 2 = 1 then"
  L := L.push s!"    (if hp : (code - 1) / 2 < {g'.prods.size} then LookaheadAction.Reduce ⟨(code - 1) / 2, hp⟩ else LookaheadAction.Fail)"
  L := L.push "  else"
  L := L.push s!"    (if hs : (code - 2) / 2 < {numNI} then"
  L := L.push "      (if h : Symbol.T term = lastSymb' ⟨(code - 2) / 2, hs⟩ then LookaheadAction.Shift ⟨(code - 2) / 2, hs⟩ h else LookaheadAction.Fail)"
  L := L.push "     else LookaheadAction.Fail)"
  L := L.push ""
  L := L.push (natArray "actionRows" actRows)
  L := L.push ""
  L := L.push "def actionTable' (s : St) : Action NonInitState lastSymb' :="
  L := L.push "  let row := actionRows.getD (stateRow s) 0"
  L := L.push s!"  match packedField row {actWidth} {numT'} with"
  L := L.push s!"  | 0 => Action.Lookahead (fun term => decodeLA term (packedField row {actWidth} term.val))"
  L := L.push s!"  | p + 1 =>"
  L := L.push s!"    if hp : p < {g'.prods.size} then Action.DefaultReduce ⟨p, hp⟩"
  L := L.push "    else Action.Lookahead (fun _ => LookaheadAction.Fail)"
  L := L.push ""
  L := L.push (natArray "gotoRows" gotoRows)
  L := L.push ""
  L := L.push "def gotoTable' (s : St) (nt : NonTerminal) :"
  L := L.push "    Option { s : NonInitState // Symbol.NT nt = lastSymb' s } :="
  L := L.push s!"  match packedField (gotoRows.getD (stateRow s) 0) {gotoWidth} nt.val with"
  L := L.push "  | 0 => none"
  L := L.push "  | c + 1 =>"
  L := L.push s!"    if hs : c < {numNI} then"
  L := L.push "      (if h : Symbol.NT nt = lastSymb' ⟨c, hs⟩ then some ⟨⟨c, hs⟩, h⟩ else none)"
  L := L.push "    else none"
  L := L.push ""
  for (setL, k) in ann.stateSets.zipIdx do
    L := L.push s!"def stateSet{k} : St → Bool"
    let checks := setL.map stateMember
    let body := if checks.isEmpty then "false" else " || ".intercalate checks
    L := L.push s!"  | s => {body}"
  L := L.push "def pastSymb' : NonInitState → List (Symbol Terminal NonTerminal)"
  L := L.push "  | s => match s with"
  for k in [0:numNI] do
    let lits := listLit ((ann.pastSymb[k+1]!).map symLit)
    L := L.push s!"    | ⟨{k}, _⟩ => {lits}"
  L := L.push "    | _ => []"
  L := L.push "def pastStates' : NonInitState → List (St → Bool)"
  L := L.push "  | s => match s with"
  for k in [0:numNI] do
    let refs := listLit ((ann.pastStates[k+1]!).map (fun i => s!"stateSet{i}"))
    L := L.push s!"    | ⟨{k}, _⟩ => {refs}"
  L := L.push "    | _ => []"
  -- Items: one literal per state. Field 0 is the item count; field `i+1` is item
  -- `i`, laid out as `prod | dot << prodWidth | lookahead-bitmask << (prodWidth + dotWidth)`.
  -- Every field uses the same stride. Lookaheads decode in ascending terminal order.
  -- `itemTable` decodes each row once; the validators read `items'` many times.
  let allItems := (List.range numStates).map fun st => ann.items[st]!
  let prodWidth := bitWidth g'.prods.size
  let dotWidth := bitWidth ((allItems.map fun its => (its.map (·.dot)).foldl max 0).foldl max 0)
  let itemStride := max (prodWidth + dotWidth + numT')
    (bitWidth ((allItems.map List.length).foldl max 0))
  let packItem := fun (it : AnnItem) =>
    it.prod ||| (it.dot <<< prodWidth) |||
      ((it.lookaheads.foldl (fun m t => m ||| (1 <<< t)) 0) <<< (prodWidth + dotWidth))
  let itemRows := allItems.map fun its =>
    packFields itemStride (its.length :: its.map packItem)
  L := L.push (natArray "itemRows" itemRows)
  L := L.push ""
  L := L.push "def decodeItems (row : Nat) : List Item :="
  L := L.push s!"  (List.range (packedField row {itemStride} 0)).map fun i =>"
  L := L.push s!"    let item := packedField row {itemStride} (i + 1)"
  L := L.push s!"    ⟨Fin.ofNat {g'.prods.size} (item % (1 <<< {prodWidth})),"
  L := L.push s!"     (item >>> {prodWidth}) % (1 <<< {dotWidth}),"
  L := L.push s!"     (List.range {numT'}).filterMap fun t =>"
  L := L.push s!"       if ((item >>> {prodWidth + dotWidth}) >>> t) % 2 = 1 then some (Fin.ofNat {numT'} t) else none⟩"
  L := L.push ""
  L := L.push "def itemTable : Array (List Item) := itemRows.map decodeItems"
  L := L.push ""
  L := L.push "def items' (s : St) : List Item := itemTable.getD (stateRow s) []"
  L := L.push "def nullableNt' : NonTerminal → Bool"
  L := L.push "  | nt => match nt with"
  for i in [0:numN'] do
    L := L.push s!"    | ⟨{i}, _⟩ => {nul.getD i false}"
  L := L.push "    | _ => false"
  L := L.push "def firstNt' : NonTerminal → List Terminal"
  L := L.push "  | nt => match nt with"
  for i in [0:numN'] do
    let lits := listLit ((fst.getD i []).map (fun t => s!"⟨{t}, of_decide_eq_true rfl⟩"))
    L := L.push s!"    | ⟨{i}, _⟩ => {lits}"
  L := L.push "    | _ => []"
  return "\n".intercalate L.toList

/-! ### Inspectable grammar agreement -/

/-- Emit checked structural and token-mapping agreement for the readable view. -/
def emitVerifiedGrammarViewAgreement (s : Surface) (eofTerminal numTerminals numNonterminals numProductions : Nat) : String :=
  let tokenNames := listLit (s.tokens.toList.map fun token =>
    strLit token.name)
  lines [
    "def verifiedGrammarViewStructuralCheck (candidate : Runtime.VerifiedGrammarView) : Bool :=",
    "  (@Runtime.VerifiedGrammarView.structurallyAgrees sigInst",
    s!"    (Runtime.instNumberedFin {numTerminals})",
    s!"    (Runtime.instNumberedFin {numNonterminals})",
    s!"    (Runtime.instNumberedFin {numProductions})) candidate",
    "    (startNt' (⟨0, of_decide_eq_true rfl⟩ : InitState))",
    s!"    (⟨{eofTerminal}, of_decide_eq_true rfl⟩ : Terminal)",
    "",
    "theorem verifiedGrammarView_agrees :",
    "    verifiedGrammarViewStructuralCheck verifiedGrammarView = true ∧",
    s!"    verifiedGrammarView.tokenMappings.map (·.token) = {tokenNames} ∧",
    s!"    (∀ token : {s.tokenType},",
    "      verifiedGrammarView.tokenTerminal (tokenName' token) =",
    "        some (tokenTerm' token).val) := by",
    "  constructor",
    "  · native_decide",
    "  · constructor",
    "    · native_decide",
    "    · intro token",
    "      cases token <;> rfl" ]

/-! ### Executable refinement obligations -/

/-- Emit the per-grammar obligations consumed by `Runtime.Refinement`. Structural
    table agreement is checked natively; semantic actions reduce definitionally. -/
def emitRefinement (s : Surface) (g' : IR.Grammar) (execModule : String) : String := Id.run do
  let numP := g'.prods.size
  let realStart := (s.ntIdx s.start).getD 0
  let encode := #[
    s!"def refinementEncodeValue (s : Symbol Terminal NonTerminal) (v : semT' s) : {execModule}.V :=",
    "  (semTbl.getD (symIdx s) semDefault).2 v"]
  let valuesPattern := fun (length : Nat) =>
    (List.range length).foldr (fun _ rest => s!".cons _ ({rest})") ".nil"
  -- One theorem per production so Lean checks them as parallel jobs;
  -- `refinementSemanticAgrees` only dispatches. One theorem with an `rfl` arm per
  -- production ran sequentially (Cedar: 11 s).
  let mut semantic : Array String := #[]
  for p in [0:numP] do
    let prod := s!"(⟨{p}, of_decide_eq_true rfl⟩ : Production)"
    semantic := semantic ++ #[
      s!"theorem refinementSemanticAgrees{p} :",
      s!"    ∀ (spans : List Runtime.Span) (values : Runtime.SpanGrammar.Values (SG := spanGrammarInst) (prodRhsRev' {prod})),",
      s!"      {execModule}.semV {p} spans (values.encode refinementEncodeValue).reverse =",
      s!"        refinementEncodeValue (.NT (prodLhs' {prod}))",
      s!"          (values.apply (prodAction' {prod} spans))",
      s!"  | _, {valuesPattern (g'.prods[p]!).rhs.length} => rfl",
      ""]
  semantic := semantic ++ #[
    "theorem refinementSemanticAgrees :",
    "    ∀ (production : Production) (spans : List Runtime.Span)",
    "      (values : Runtime.SpanGrammar.Values (SG := spanGrammarInst) (prodRhsRev' production)),",
    s!"      {execModule}.semV production.val spans (values.encode refinementEncodeValue).reverse =",
    "        refinementEncodeValue (.NT (prodLhs' production))",
    "          (values.apply (prodAction' production spans))"]
  for p in [0:numP] do
    semantic := semantic.push s!"  | ⟨{p}, _⟩, spans, values => refinementSemanticAgrees{p} spans values"
  semantic := semantic.push s!"  | ⟨n + {numP}, h⟩, _, _ => absurd h (by omega)"

  let fixed := lines [
    s!"def refinementStateIndex : St → Nat",
    "  | .Init _ => 0",
    "  | .Ninit state => state.val + 1",
    "",
    "def refinementTerminalIndex (terminal : Terminal) : Nat := terminal.val",
    "def refinementNonterminalIndex (nonterminal : NonTerminal) : Nat := nonterminal.val",
    "def refinementProductionIndex (production : Production) : Nat := production.val",
    "",
    "def refinementDefault : St → Option Nat",
    "  | state => match actionTable' state with",
    "    | .DefaultReduce production => some production.val",
    "    | .Lookahead _ => none",
    "",
    "def refinementLookahead (state : St) (terminal : Terminal) : Runtime.Exec.Act :=",
    "  match actionTable' state with",
    "  | .DefaultReduce production => .reduce production.val",
    "  | .Lookahead actions => match actions terminal with",
    "    | .Shift target _ => .shift (target.val + 1)",
    "    | .Reduce production => .reduce production.val",
    "    | .Fail => .error",
    "",
    "def refinementGoto (state : St) (nonterminal : NonTerminal) : Option Nat :=",
    "  (gotoTable' state nonterminal).map fun target => target.1.val + 1",
    "",
    "def refinementDefaultCheck : Bool :=",
    "  (Finite.all (α := St)).all fun state =>",
    s!"    decide ({execModule}.table.defaultReduce (refinementStateIndex state) = refinementDefault state)",
    "",
    "theorem refinementDefaultCheck_ok : refinementDefaultCheck = true := by native_decide",
    "",
    "theorem refinementDefaultAgrees (state : St) :",
    s!"    {execModule}.table.defaultReduce (refinementStateIndex state) = refinementDefault state := by",
    "  exact of_decide_eq_true ((List.all_eq_true.mp refinementDefaultCheck_ok) state (Finite.mem_all state))",
    "",
    "def refinementLookaheadCheck : Bool :=",
    "  (Finite.all (α := St)).all fun state => match actionTable' state with",
    "    | .DefaultReduce _ => true",
    "    | .Lookahead _ => (Finite.all (α := Terminal)).all fun terminal =>",
    s!"      decide ({execModule}.table.action (refinementStateIndex state) terminal.val =",
    "        refinementLookahead state terminal)",
    "",
    "theorem refinementLookaheadCheck_ok : refinementLookaheadCheck = true := by native_decide",
    "",
    "theorem refinementLookaheadAgrees (state : St)",
    "    (actions : (terminal : Terminal) → LookaheadAction NonInitState lastSymb' terminal)",
    "    (haction : actionTable' state = .Lookahead actions) (terminal : Terminal) :",
    s!"    {execModule}.table.action (refinementStateIndex state) terminal.val =",
    "      refinementLookahead state terminal := by",
    "  have states := (List.all_eq_true.mp refinementLookaheadCheck_ok) state (Finite.mem_all state)",
    "  rw [haction] at states",
    "  exact of_decide_eq_true ((List.all_eq_true.mp states) terminal (Finite.mem_all terminal))",
    "",
    "def refinementGotoCheck : Bool :=",
    "  (Finite.all (α := St)).all fun state =>",
    "    (Finite.all (α := NonTerminal)).all fun nonterminal =>",
    s!"      decide ({execModule}.table.goto (refinementStateIndex state) nonterminal.val =",
    "        refinementGoto state nonterminal)",
    "",
    "theorem refinementGotoCheck_ok : refinementGotoCheck = true := by native_decide",
    "",
    "theorem refinementGotoAgrees (state : St) (nonterminal : NonTerminal) :",
    s!"    {execModule}.table.goto (refinementStateIndex state) nonterminal.val =",
    "      refinementGoto state nonterminal := by",
    "  have states := (List.all_eq_true.mp refinementGotoCheck_ok) state (Finite.mem_all state)",
    "  exact of_decide_eq_true ((List.all_eq_true.mp states) nonterminal (Finite.mem_all nonterminal))",
    "",
    "def refinementProductionCheck : Bool :=",
    "  (Finite.all (α := Production)).all fun production =>",
    s!"    decide ({execModule}.table.prodLhs production.val = (prodLhs' production).val) &&",
    s!"    decide ({execModule}.table.prodRhsLen production.val = (prodRhsRev' production).length)",
    "",
    "theorem refinementProductionCheck_ok : refinementProductionCheck = true := by native_decide",
    "",
    s!"def refinementStructuralCheck (candidate : Runtime.Exec.ExecTable {execModule}.VP) : Bool :=",
    "  decide (candidate.startState = 0) &&",
    "  ((Finite.all (α := St)).all fun state =>",
    "    decide (candidate.defaultReduce (refinementStateIndex state) = refinementDefault state) &&",
    "    (match actionTable' state with",
    "     | .DefaultReduce _ => true",
    "     | .Lookahead _ => (Finite.all (α := Terminal)).all fun terminal =>",
    "       decide (candidate.action (refinementStateIndex state) terminal.val =",
    "         refinementLookahead state terminal))) &&",
    "  ((Finite.all (α := St)).all fun state =>",
    "    (Finite.all (α := NonTerminal)).all fun nonterminal =>",
    "      decide (candidate.goto (refinementStateIndex state) nonterminal.val =",
    "        refinementGoto state nonterminal)) &&",
    "  ((Finite.all (α := Production)).all fun production =>",
    "    decide (candidate.prodLhs production.val = (prodLhs' production).val) &&",
    "    decide (candidate.prodRhsLen production.val = (prodRhsRev' production).length))",
    "",
    s!"theorem refinementStructuralCheck_ok : refinementStructuralCheck {execModule}.table = true := by",
    "  native_decide",
    "",
    "theorem refinementProductionLhsAgrees (production : Production) :",
    s!"    {execModule}.table.prodLhs production.val = (prodLhs' production).val := by",
    "  have checked := (List.all_eq_true.mp refinementProductionCheck_ok) production (Finite.mem_all production)",
    "  simp only [Bool.and_eq_true] at checked",
    "  exact of_decide_eq_true checked.1",
    "",
    "theorem refinementProductionLengthAgrees (production : Production) :",
    s!"    {execModule}.table.prodRhsLen production.val = (prodRhsRev' production).length := by",
    "  have checked := (List.all_eq_true.mp refinementProductionCheck_ok) production (Finite.mem_all production)",
    "  simp only [Bool.and_eq_true] at checked",
    "  exact of_decide_eq_true checked.2",
    "",
    s!"theorem refinementDecodeAgrees (token : Runtime.Positioned {s.tokenType}) :",
    s!"    {execModule}.decode token =",
    "      (refinementTerminalIndex (tokenTerm' token.val),",
    "        (token.span, refinementEncodeValue (.T (tokenTerm' token.val)) (tokenSem' token.val))) := by",
    "  obtain ⟨token, span⟩ := token",
    "  cases token <;> rfl",
    "",
    "def executableRefinement : Runtime.Refinement.ExecRefinement (SG := spanGrammarInst)",
    (s!"    (A := automatonInst) {execModule}.V := " ++ "{"),
    s!"  table := {execModule}.table",
    s!"  semV := {execModule}.semV",
    s!"  decode := {execModule}.decode",
    s!"  eof := ⟨.{s.eof}, Runtime.Span.dummy⟩",
    "  encodeValue := refinementEncodeValue",
    "  stateIndex := refinementStateIndex",
    "  terminalIndex := refinementTerminalIndex",
    "  nonterminalIndex := refinementNonterminalIndex",
    "  productionIndex := refinementProductionIndex",
    "  start_agrees := by intro init; rfl",
    s!"  eof_agrees := by rfl",
    "  decode_agrees := refinementDecodeAgrees",
    "  default_agrees := by",
    "    intro state",
    "    have actionDef : @Automaton.actionTable sigInst automatonInst state = actionTable' state := rfl",
    "    rw [actionDef, refinementDefaultAgrees]",
    "    cases h : actionTable' state <;>",
    "      simp [refinementDefault, h, refinementProductionIndex]",
    "  lookahead_agrees := by",
    "    intro state actions haction terminal",
    "    have actionDef : @Automaton.actionTable sigInst automatonInst state = actionTable' state := rfl",
    "    have hactionConcrete : actionTable' state = .Lookahead actions := by",
    "      rw [← actionDef]",
    "      exact haction",
    "    rw [show refinementTerminalIndex terminal = terminal.val from rfl]",
    "    rw [refinementLookaheadAgrees state actions hactionConcrete terminal]",
    "    simp [refinementLookahead, hactionConcrete, refinementStateIndex,",
    "      refinementProductionIndex]",
    "    cases actions terminal <;> rfl",
    "  goto_agrees := by",
    "    intro state nonterminal",
    "    have gotoDef : @Automaton.gotoTable sigInst automatonInst state nonterminal =",
    "        gotoTable' state nonterminal := rfl",
    "    rw [gotoDef]",
    "    rw [show refinementNonterminalIndex nonterminal = nonterminal.val from rfl]",
    "    rw [refinementGotoAgrees]",
    "    unfold refinementGoto",
    "    cases gotoTable' state nonterminal <;> rfl",
    "  production_lhs_agrees := by",
    "    intro production",
    "    have lhsDef : grammarInst.prodLhs production = prodLhs' production := rfl",
    "    simpa [refinementProductionIndex, refinementNonterminalIndex, lhsDef] using",
    "      refinementProductionLhsAgrees production",
    "  production_length_agrees := by",
    "    intro production",
    "    have rhsDef : grammarInst.prodRhsRev production = prodRhsRev' production := rfl",
    "    simpa [refinementProductionIndex, rhsDef] using",
    "      refinementProductionLengthAgrees production",
    "  sem_agrees := by rfl",
    "  semantic_agrees := by",
    "    intro production spans values",
    "    change Runtime.SpanGrammar.Values (SG := spanGrammarInst) (prodRhsRev' production) at values",
    s!"    change {execModule}.semV production.val spans (values.encode refinementEncodeValue).reverse =",
    "      refinementEncodeValue (.NT (prodLhs' production))",
    "        (values.apply (prodAction' production spans))",
    "    exact refinementSemanticAgrees production spans values",
    "}",
    "",
    "theorem parserRunRefines (input : List grammarInst.Token) (logNSteps : Nat) :",
    "    Runtime.Refinement.ResultRel executableRefinement",
    "      (⟨0, of_decide_eq_true rfl⟩ : InitState)",
    "      (Runtime.parse (⟨0, of_decide_eq_true rfl⟩ : InitState)",
    "        (Runtime.Refinement.listStream executableRefinement input) logNSteps)",
    s!"      ({execModule}.run input logNSteps) := by",
    s!"  have hrun : {execModule}.run input logNSteps",
    s!"      = Runtime.Exec.run {execModule}.table (input.map executableRefinement.decode) logNSteps := by",
    s!"    simp only [{execModule}.run]",
    s!"    rw [Runtime.Exec.runFast_eq_run {execModule}.stackOps {execModule}.flat {execModule}.fuse",
    s!"      {execModule}.termOf {execModule}.valOf {execModule}.stackLawful {execModule}.fuseOK]",
    "    rfl",
    "  rw [hrun]",
    "  exact Runtime.Refinement.run_refines executableRefinement safety",
    "    (⟨0, of_decide_eq_true rfl⟩ : InitState) input logNSteps",
    "",
    "/-- **Refinement.** The executable parser returns the value the dependent parser returns, on",
    "    the same positioned tokens. -/",
    "theorem parse_eq_dependent (input : List grammarInst.Token) (logNSteps : Nat) :",
    s!"    {execModule}.parse input logNSteps = parse input logNSteps := by",
    "  have related := parserRunRefines input logNSteps",
    s!"  unfold {execModule}.parse parse",
    "  have streamEq : Runtime.Refinement.listStream executableRefinement input = toStream input := rfl",
    "  rw [← streamEq]",
    "  generalize hDep : Runtime.parse (⟨0, of_decide_eq_true rfl⟩ : InitState)",
    "    (Runtime.Refinement.listStream executableRefinement input) logNSteps = dependent",
    "    at related ⊢",
    s!"  generalize hExec : {execModule}.run input logNSteps = executable at related ⊢",
    "  cases related <;> rfl",
    "",
    "abbrev ParserStartTree (word : List grammarInst.Token) :=",
    "  Grammar.ParseTree (G := grammarInst)",
    "    (.NT (startNt' (⟨0, of_decide_eq_true rfl⟩ : InitState))) word",
    "",
    "/-- **Soundness.** If `parse` accepts `input`, the EOF-padded stream of `input`",
    "    (`toStream input`) starts with the word of a parse tree whose value, at the start of the",
    "    input, is the result. -/",
    "theorem parser_sound (input : List grammarInst.Token) (logNSteps : Nat)",
    s!"    (semantic : {nontermTy s s.ntNames realStart})",
    s!"    (accepted : {execModule}.parse input logNSteps = some semantic) :",
    "    ∃ (word : List grammarInst.Token) (tree : ParserStartTree word)",
    "      (rest : Runtime.NatStream grammarInst.Token),",
    "      toStream input = Runtime.NatStream.appList word rest ∧",
    "      SpanGrammar.ptSem ⟨0⟩ tree = semantic := by",
    "  rw [parse_eq_dependent] at accepted",
    "  unfold parse at accepted",
    "  have sound := SpanGrammar.parseCorrect (SG := spanGrammarInst) (A := automatonInst)",
    "    (S := Runtime.NatStream grammarInst.Token)",
    "    (⟨0, of_decide_eq_true rfl⟩ : InitState) (toStream input) logNSteps",
    "  generalize hResult : Runtime.parse (⟨0, of_decide_eq_true rfl⟩ : InitState)",
    "    (toStream input) logNSteps = result at accepted sound",
    "  cases result with",
    "  | Fail state token => cases accepted",
    "  | Timeout => cases accepted",
    "  | Err message => cases accepted",
    "  | Parsed value rest =>",
    "      have valueEq : (value ⟨0⟩).2 = semantic := Option.some.inj accepted",
    "      obtain ⟨word, tree, inputEq, semanticEq⟩ := sound",
    "      refine ⟨word, tree, rest, inputEq, ?_⟩",
    "      rw [← valueEq, semanticEq]",
    "",
    "/-- **Error freedom.** The executable parser's `run` never returns `.err` (the result of",
    "    inconsistent tables), on every token list and fuel. -/",
    "theorem parser_err_free (input : List grammarInst.Token) (logNSteps : Nat) :",
    s!"    Runtime.Exec.ResultErrFree ({execModule}.run input logNSteps) := by",
    "  have related := parserRunRefines input logNSteps",
    "  change Runtime.Refinement.ResultRel executableRefinement",
    "    (⟨0, of_decide_eq_true rfl⟩ : InitState)",
    "    (Runtime.parse (⟨0, of_decide_eq_true rfl⟩ : InitState) (toStream input) logNSteps)",
    s!"    ({execModule}.run input logNSteps) at related",
    "  have dependentFree := Runtime.parse_err_free (G := grammarInst) (A := automatonInst)",
    "    safety (⟨0, of_decide_eq_true rfl⟩ : InitState) (toStream input) logNSteps",
    "  generalize hDependent : Runtime.parse (⟨0, of_decide_eq_true rfl⟩ : InitState)",
    "    (toStream input) logNSteps = dependent at related dependentFree",
    s!"  generalize hParser : {execModule}.run input logNSteps = result at related ⊢",
    "  cases related with",
    "  | fail state token => trivial",
    "  | parsed value stream => trivial",
    "  | timeout => trivial",
    "  | error message => exact dependentFree",
    "",
    "/-- `parser_err_free` as an inequality: `run` is not `.err message` for any `message`. -/",
    "theorem parser_ne_err (input : List grammarInst.Token) (logNSteps : Nat)",
    "    (message : String) :",
    s!"    {execModule}.run input logNSteps ≠ .err message := by",
    "  intro isError",
    "  have errorFree := parser_err_free input logNSteps",
    "  rw [isError] at errorFree",
    "  exact errorFree",
    "",
    "/-- The EOF-padded stream of `input` is `input` followed by the stream of `[]`. -/",
    "theorem toStream_eq_appList (input : List grammarInst.Token) :",
    "    toStream input = Runtime.AppStream.appList input (toStream []) := by",
    "  funext index",
    "  induction input generalizing index with",
    "  | nil => rfl",
    "  | cons token input ih =>",
    "      cases index with",
    "      | zero => rfl",
    "      | succ index => exact ih index",
    "",
    "/-- **Completeness.** The word of a parse tree is accepted, with the tree's value, when the",
    "    fuel covers the tree's size. -/",
    "theorem parser_complete {word : List grammarInst.Token}",
    "    (tree : ParserStartTree word) (logNSteps : Nat)",
    "    (fuel : Grammar.ptSize tree ≤ 2 ^ logNSteps) :",
    s!"    {execModule}.parse word logNSteps = some (SpanGrammar.ptSem ⟨0⟩ tree) := by",
    "  rw [parse_eq_dependent]",
    "  unfold parse",
    "  have complete := SpanGrammar.parseComplete (SG := spanGrammarInst) (A := automatonInst)",
    "    (S := Runtime.NatStream grammarInst.Token) completeness",
    "    (⟨0, of_decide_eq_true rfl⟩ : InitState) logNSteps (toStream []) tree",
    "  rw [← toStream_eq_appList] at complete",
    "  generalize hResult : Runtime.parse (⟨0, of_decide_eq_true rfl⟩ : InitState)",
    "    (toStream word) logNSteps = result at complete ⊢",
    "  cases result with",
    "  | Fail state token => exact complete.elim",
    "  | Err message => exact complete.elim",
    "  | Timeout => omega",
    "  | Parsed semantic rest =>",
    "      have h0 := complete.1 ⟨0⟩",
    "      show some (semantic ⟨0⟩).2 = _",
    "      rw [h0]",
    "",
    "/-- **Unambiguity.** Two parse trees over the same positioned word have the same span and",
    "    value (at every start position `pe`). -/",
    "theorem parser_unambiguous {word : List grammarInst.Token}",
    "    (tree1 tree2 : ParserStartTree word) (pe : String.Pos.Raw := ⟨0⟩) :",
    "    SpanGrammar.ptSpan pe tree1 = SpanGrammar.ptSpan pe tree2 ∧",
    "      SpanGrammar.ptSem pe tree1 = SpanGrammar.ptSem pe tree2 := by",
    s!"  letI : Inhabited {s.tokenType} := ⟨.{s.eof}⟩",
    "  exact SpanGrammar.unambiguity (SG := spanGrammarInst) (A := automatonInst)",
    "    completeness (⟨0, of_decide_eq_true rfl⟩ : InitState) tree1 tree2 pe"

  ]
  paras [lines encode.toList, lines semantic.toList, fixed]

/-- Emit token leaves and one source-order parse-tree constructor per production,
    with a `ptSem` equation for each production. These helpers hide terminal and
    production `Fin` witnesses plus the reversed `ParseTreeList` representation
    from handwritten certificates. They build trees over dummy-positioned words
    (`(w : List Tok).map Positioned.dummy`), the words a token generator produces: a
    production constructor takes its children over `wordᵢ.map Positioned.dummy` and
    returns a tree over `(word₀ ++ … ++ wordₙ).map Positioned.dummy`. A terminal leaf
    takes its span as an argument (`Span.dummy` by default). They are generated only
    when `%option roundtrip_parser` is enabled. -/
def emitParseTreeConstructors (s : Surface) (g' : IR.Grammar) (_augProd : Nat) : String :=
  if s.options.roundtripParser.isNone then "" else
  let eofTerm := g'.numTerminals - 1
  let tokTy := s.tokenType
  let posTy := s!"Runtime.Positioned {tokTy}"
  let tokenBlocks := s.tokens.toList.zipIdx.map fun (decl, index) =>
    let term := if decl.name == s.eof then eofTerm else index
    let args := (if decl.hasVal then s!"\n    (value : {decl.ty})" else "") ++
      "\n    (span : Runtime.Span := Runtime.Span.dummy)"
    let token := if decl.hasVal then s!"⟨{tokTy}.{decl.name} value, span⟩" else s!"⟨{tokTy}.{decl.name}, span⟩"
    s!"/-- Terminal parse tree for `{decl.name}` with its concrete grammar index. -/\n" ++
    s!"noncomputable def parseTreeToken{decl.name}{args} :\n" ++
    s!"    Grammar.ParseTree (G := grammarInst)\n" ++
    s!"      (.T (⟨{term}, of_decide_eq_true rfl⟩ : Terminal)) [({token} : {posTy})] :=\n" ++
    s!"  Runtime.castPT (G := grammarInst) (by with_unfolding_all rfl)\n" ++
    s!"    (.terminal (G := grammarInst) ({token}))"
  let blocks := (List.range g'.prods.size).map fun pi => Id.run do
    let prod := g'.prods[pi]!
    let production := s!"(⟨{pi}, of_decide_eq_true rfl⟩ : Production)"
    let mut args : List String := []
    let mut callArgs : List String := []
    -- `words`: the source-level words (`List Tok`); `posWords`: the words of the
    -- children of the inner tree, as `ParseTreeList.cons` builds them.
    let mut words : List String := []
    let mut posWords : List String := []
    let mut trees : List String := []
    let mut semantics : List String := []
    for (sym, i) in prod.rhs.zipIdx do
      let before := s!"([] : List ({posTy}))" ++ String.join (posWords.map (" ++ " ++ ·))
      let pe := s!"(Runtime.Positioned.wordEnd pe ({before}))"
      match sym with
      | .nonterm nt =>
          let word := s!"word{i}"
          let tree := s!"tree{i}"
          args := args ++ ["{" ++ word ++ " : List " ++ tokTy ++ "}",
            s!"({tree} : Grammar.ParseTree (G := grammarInst)\n      (.NT (⟨{nt}, of_decide_eq_true rfl⟩ : NonTerminal)) ({word}.map Runtime.Positioned.dummy))"]
          words := words ++ [word]
          posWords := posWords ++ [s!"{word}.map Runtime.Positioned.dummy"]
          trees := trees ++ [tree]
          callArgs := callArgs ++ [tree]
          semantics := semantics ++ [s!"SpanGrammar.ptSem {pe} {tree}"]
      | .term term =>
          let tokenName := if term == eofTerm then s.eof else (s.tokens[term]!).name
          let tokenDecl := if term == eofTerm then none else s.tokens[term]?
          let value := s!"value{i}"
          match tokenDecl with
          | some decl =>
              if decl.hasVal then
                args := args ++ [s!"({value} : {decl.ty})"]
                callArgs := callArgs ++ [value]
                semantics := semantics ++ [value]
              else semantics := semantics ++ ["()"]
          | none => semantics := semantics ++ ["()"]
          let token := match tokenDecl with
            | some decl =>
                if decl.hasVal then s!"{tokTy}.{tokenName} {value}"
                else s!"{tokTy}.{tokenName}"
            | none => s!"{tokTy}.{tokenName}"
          let tokenTree := s!"parseTreeToken{tokenName}" ++
            (match tokenDecl with
             | some decl => if decl.hasVal then s!" {value}" else ""
             | none => "")
          words := words ++ [s!"[{token}]"]
          posWords := posWords ++ [s!"[Runtime.Positioned.dummy ({token})]"]
          trees := trees ++ [s!"({tokenTree})"]
    let word := if words.isEmpty then s!"([] : List {tokTy})" else String.intercalate " ++ " words
    let treeList := trees.foldl (fun rest tree => s!".cons ({rest}) ({tree})") ".nil"
    let argsText := if args.isEmpty then "" else "\n    " ++ String.intercalate "\n    " args
    let semArgsText := "\n    " ++ String.intercalate "\n    " (args ++ ["(pe : String.Pos.Raw)"])
    let call := if callArgs.isEmpty then s!"parseTreeProduction{pi}"
      else s!"parseTreeProduction{pi} " ++ String.intercalate " " callArgs
    let actionArgs := semantics.reverse.map fun value => "(" ++ value ++ ")"
    let spansArg := s!"(SpanGrammar.ptlSpans (SG := spanGrammarInst) pe ({treeList}))"
    let action := String.intercalate " " ([s!"semanticAction{pi}", spansArg] ++ actionArgs)
    let reductions := String.intercalate ", " <|
      ["SpanGrammar.ptSem_castWord", "SpanGrammar.ptSem_nonTerminal"] ++
      List.replicate prod.rhs.length "SpanGrammar.ptlSem_cons" ++
      ["SpanGrammar.ptlSem_nil"]
    return s!"/-- Parse-tree constructor for production {pi}, in source RHS order. -/\n" ++
    s!"noncomputable def parseTreeProduction{pi}{argsText} :\n" ++
    s!"    Grammar.ParseTree (G := grammarInst)\n" ++
    s!"      (.NT (⟨{prod.lhs}, of_decide_eq_true rfl⟩ : NonTerminal))\n" ++
    s!"      (({word}).map Runtime.Positioned.dummy) :=\n" ++
    s!"  SpanGrammar.castWord (SG := spanGrammarInst) (by simp)\n" ++
    s!"    (.nonTerminal (G := grammarInst) {production} ({treeList}))\n\n" ++
    s!"@[simp] theorem parseTreeProduction{pi}_sem{semArgsText} :\n" ++
    s!"    SpanGrammar.ptSem pe ({call}) = {action} := by\n" ++
    s!"  unfold parseTreeProduction{pi}\n" ++
    s!"  erw [{reductions}]\n" ++
    s!"  with_unfolding_all rfl"
  String.intercalate "\n\n" tokenBlocks ++ "\n\n" ++
    String.intercalate "\n\n" blocks ++ "\n"

/-- The `%option parseStr` theorems moving the `parse` results to the executable parser `E`'s
    `parseStr`, over the lexer namespace `l`. `PosLexerAgrees` is a theorem of the lexer
    module. `eofCtor`: the end-of-input token constructor, when the lexer module proves that no
    rule emits it (`noEofEmit`); then the lex-failure case is closed. `tokSound`: the lexer
    module proves `tokenize_sound` (one mode whose rules all stay). -/
def emitStreamTransfer (tokenType startTy E l : String) (eofIdx : Nat)
    (eofCtor : Option String) (tokSound : Bool) : String :=
  let posToks := s!"List (Runtime.Positioned {tokenType})"
  let hp := lines [
    s!"  have hp : Lexer.lexPos {l}.cbyte s = .ok ts := lexPos_eq_of_tokenize s ts h" ]
  let startSemR := "SpanGrammar.semR (SG := spanGrammarInst) (.NT (startNt' (⟨0, of_decide_eq_true rfl⟩ : InitState)))"
  let base := lines [
    s!"/-- `lexPos` and `{l}.tokenize` succeed on the same inputs with the same tokens. Proved as",
    "    `posLexerAgrees`. -/",
    s!"abbrev PosLexerAgrees : Prop := Lexer.PosLexerAgrees {l}.cbyte {l}.tokenize",
    "",
    s!"theorem posLexerAgrees : PosLexerAgrees := {l}.posLexerAgrees",
    "",
    "/-- When `tokenize` lexes `s` to `ts`, the positioned byte lexer `lexPos` returns `ts` too. -/",
    s!"theorem lexPos_eq_of_tokenize (s : String) (ts : {posToks}) (h : {l}.tokenize s = .ok ts) :",
    s!"    Lexer.lexPos {l}.cbyte s = .ok ts := by",
    "  have hagree := posLexerAgrees s",
    "  rw [h] at hagree",
    "  revert hagree",
    s!"  cases Lexer.lexPos {l}.cbyte s with",
    "  | error e => intro hc; simp [Except.toOption] at hc",
    "  | ok v => intro hc; simp [Except.toOption] at hc; rw [hc]",
    "",
    "/-- When `tokenize` lexes `s` to `ts`, `parseStr` on `s` is `parse` on `ts`. -/",
    s!"theorem parseStr_eq (s : String) (k : Nat) (ts : {posToks})",
    s!"    (h : {l}.tokenize s = .ok ts) : {E}.parseStr s k = {E}.parse ts k := by",
    hp,
    s!"  exact {E}.parseStr_eq_lexPos s k ts hp",
    "",
    "/-- When `tokenize` lexes `s` to `ts`, `parseStr` on `s` is the dependent `parse` on `ts`. -/",
    "theorem parseStr_eq_dependent (s : String)",
    s!"    (k : Nat) (ts : {posToks}) (h : {l}.tokenize s = .ok ts) :",
    s!"    {E}.parseStr s k = parse ts k := by",
    "  rw [parseStr_eq s k ts h, parse_eq_dependent]",
    "",
    "/-- **Soundness of `parseStr`.** When `tokenize` lexes `s` to `ts` and `parseStr` accepts `s`",
    "    with value `p`, the EOF-padded stream of `ts` (`toStream ts`) starts with the word of a",
    "    parse tree whose value is `p`. -/",
    "theorem parseStr_sound (s : String)",
    s!"    (k : Nat) (ts : {posToks}) (h : {l}.tokenize s = .ok ts) (p : {startTy})",
    s!"    (accepted : {E}.parseStr s k = some p) :",
    "    ∃ (word : List grammarInst.Token) (tree : ParserStartTree word)",
    "      (rest : Runtime.NatStream grammarInst.Token),",
    "      toStream ts = Runtime.NatStream.appList word rest ∧",
    "      SpanGrammar.ptSem ⟨0⟩ tree = p := by",
    "  rw [parseStr_eq s k ts h] at accepted",
    "  exact parser_sound ts k p accepted",
    "",
    "/-- When `tokenize` fails, the byte lexer delivers a prefix `ts` and fails, and `parseStr`",
    "    is `none` or `parse` of an extension of `ts`. -/",
    "theorem parseStr_of_tokenize_error (s : String) (k : Nat)",
    s!"    (e : Lexer.LexError) (h : {l}.tokenize s = .error e) :",
    s!"    ∃ ts e', Runtime.Exec.Fails (Lexer.pullSource (Lexer.pullAux {l}.cbyte s.toUTF8))",
    s!"        ⟨false, s.toUTF8.size + 1, 0, [{l}.cbyte.flat.base.start]⟩ ts e' ∧",
    s!"      ∀ tail, {E}.parseStr s k = none ∨ {E}.parseStr s k = {E}.parse (ts ++ tail) k := by",
    s!"  rcases {E}.parseStr_total s k with ⟨ts, hD, _⟩ | hF",
    "  · exfalso",
    s!"    have hp : Lexer.lexPos {l}.cbyte s = .ok ts :=",
    s!"      Lexer.lexPosAux_of_denotes {l}.cbyte s.toUTF8 _ _ _ ts hD",
    "    have hagree := posLexerAgrees s",
    "    rw [hp, h] at hagree",
    "    simp [Except.toOption] at hagree",
    "  · exact hF" ]
  let failBlock := match eofCtor with
    | none => ""
    | some eof => "\n\n" ++ lines [
    "/-- Every production of the start symbol has the end marker `$` on its right-hand side. -/",
    "theorem startProds_end : ∀ p : Production,",
    "    prodLhs' p = startNt' (⟨0, of_decide_eq_true rfl⟩ : InitState) →",
    s!"      Symbol.T (⟨{eofIdx}, of_decide_eq_true rfl⟩ : Terminal) ∈ prodRhsRev' p := by",
    "  native_decide",
    "",
    s!"/-- Only the `{eof}` token has the terminal of the end marker `$`. -/",
    s!"theorem tokenTerm_eq_end (t : {tokenType})",
    s!"    (h : tokenTerm' t = (⟨{eofIdx}, of_decide_eq_true rfl⟩ : Terminal)) : t = .{eof} := by",
    "  cases t <;> first | rfl | exact absurd (congrArg Fin.val h) (Nat.ne_of_beq_eq_false rfl)",
    "",
    s!"/-- The dependent parser does not accept a token list with no `{eof}` that is longer than",
    "    `2^k`: it has not reached the end marker. -/",
    s!"theorem dependent_ne_parsed_of_no_eof (input : {posToks}) (k : Nat)",
    s!"    (hin : ∀ t ∈ input, t.val ≠ .{eof}) (hlen : 2 ^ k < input.length)",
    s!"    (r : {startSemR})",
    "    (rest : Runtime.NatStream grammarInst.Token) :",
    "    Runtime.parse (S := Runtime.NatStream _) (⟨0, of_decide_eq_true rfl⟩ : InitState)",
    "      (toStream input) k ≠ .Parsed r rest :=",
    "  Runtime.parse_ne_parsed_of_no_end (G := grammarInst) (A := automatonInst) _ _",
    s!"    startProds_end input ⟨.{eof}, Runtime.Span.dummy⟩ rfl",
    "    (fun t ht he => hin t ht (tokenTerm_eq_end t.val he)) k hlen r rest",
    "",
    s!"/-- `dependent_ne_parsed_of_no_eof` for the dependent `parse`: it returns `none`. -/",
    s!"theorem parse_eq_none_of_no_eof (input : {posToks}) (k : Nat)",
    s!"    (hin : ∀ t ∈ input, t.val ≠ .{eof}) (hlen : 2 ^ k < input.length) : parse input k = none := by",
    "  unfold parse",
    "  cases hp : Runtime.parse (S := Runtime.NatStream _) (⟨0, of_decide_eq_true rfl⟩ : InitState)",
    "      (toStream input) k with",
    "  | Parsed r rest => exact absurd hp (dependent_ne_parsed_of_no_eof input k hin hlen r rest)",
    "  | _ => rfl",
    "",
    s!"/-- A token list `t0 :: ts` with no `{eof}`, padded with `2^k + 1` copies of `t0`, has no",
    s!"    `{eof}` and is longer than `2^k`. -/",
    s!"theorem no_eof_pad (t0 : Runtime.Positioned {tokenType}) (ts : {posToks})",
    s!"    (hts : ∀ t ∈ t0 :: ts, t.val ≠ .{eof}) (k : Nat) :",
    s!"    (∀ t ∈ t0 :: ts ++ List.replicate (2 ^ k + 1) t0, t.val ≠ .{eof}) ∧",
    "      2 ^ k < (t0 :: ts ++ List.replicate (2 ^ k + 1) t0).length := by",
    "  constructor",
    "  · intro x hx",
    "    rcases List.mem_append.mp hx with hx | hx",
    "    · exact hts x hx",
    "    · rw [List.eq_of_mem_replicate hx]; exact hts t0 (List.mem_cons_self ..)",
    "  · simp only [List.length_append, List.length_replicate, List.length_cons]",
    "    omega",
    "",
    "/-- **Lex failure.** When the positioned byte lexer fails, `parseStr` is `none`. -/",
    "theorem parseStr_eq_none_of_lexPos (s : String) (k : Nat)",
    s!"    (h : ∀ ts, Lexer.lexPos {l}.cbyte s ≠ .ok ts) : {E}.parseStr s k = none := by",
    s!"  rcases {E}.parseStr_total s k with ⟨ts, hD, _⟩ | ⟨ts, e, hF, hr⟩",
    s!"  · exact absurd (Lexer.lexPosAux_of_denotes {l}.cbyte s.toUTF8 _ _ _ ts hD) (h ts)",
    s!"  · have htoks : ∀ t ∈ ts, t.val ≠ .{eof} :=",
    s!"      Lexer.pullSource_fails_tokens {l}.cbyte {l}.fastActs {l}.fastActs_agree_byte",
    s!"        (fun t => t ≠ .{eof}) {l}.noEofEmit s.toUTF8 _ ts e hF",
    "    cases ts with",
    "    | nil =>",
    "      cases hF with",
    "      | err hn =>",
    s!"        unfold {E}.parseStr",
    s!"        rw [{E}.runStream_eq_runSrc]",
    "        unfold Runtime.Exec.runSrc",
    "        rw [hn]",
    "    | cons t0 rest =>",
    "      rcases hr (List.replicate (2 ^ k + 1) t0) with h1 | h1",
    "      · exact h1",
    "      · rw [h1, parse_eq_dependent]",
    "        obtain ⟨hin, hlen⟩ := no_eof_pad t0 rest htoks k",
    "        exact parse_eq_none_of_no_eof _ k hin hlen",
    "",
    "/-- **Lex failure.** When `tokenize` fails, `parseStr` is `none`. -/",
    "theorem parseStr_eq_none_of_tokenize_error (s : String) (k : Nat)",
    s!"    (e : Lexer.LexError) (h : {l}.tokenize s = .error e) : {E}.parseStr s k = none :=",
    "  parseStr_eq_none_of_lexPos s k (fun ts hts => by",
    "    have hagree := posLexerAgrees s",
    "    rw [hts, h] at hagree",
    "    simp [Except.toOption] at hagree)",
    "",
    "/-- **Lex failure, stream engine.** When `tokenize` fails, `runStream` does not accept. It may",
    "    reject or run out of steps before it reaches the lex error, so the result need not be",
    "    `.err`. -/",
    s!"theorem runStream_ne_ok_of_tokenize_error (s : String) (k : Nat) (e : Lexer.LexError)",
    s!"    (h : {l}.tokenize s = .error e) : ∀ v, {E}.runStream s k ≠ .ok v := by",
    "  intro v hok",
    s!"  have hlex : ∀ ts, Lexer.lexPos {l}.cbyte s ≠ .ok ts := fun ts hts => by",
    "    have hagree := posLexerAgrees s",
    "    rw [hts, h] at hagree",
    "    simp [Except.toOption] at hagree",
    s!"  unfold {E}.runStream at hok",
    s!"  rcases Lexer.runStreamFast_total (ops := {E}.stackOps) {E}.flat {E}.fuse {E}.termOf {l}.cbyte",
    s!"      {l}.fastActs {l}.fastActs_agree_byte s (2 ^ k) with ⟨ts, hD, _⟩ | ⟨ts, e', hF, hr⟩",
    s!"  · exact hlex ts (Lexer.lexPosAux_of_denotes {l}.cbyte s.toUTF8 _ _ _ ts hD)",
    s!"  · have htoks : ∀ t ∈ ts, t.val ≠ .{eof} :=",
    s!"      Lexer.pullSource_fails_tokens {l}.cbyte {l}.fastActs {l}.fastActs_agree_byte",
    s!"        (fun t => t ≠ .{eof}) {l}.noEofEmit s.toUTF8 _ ts e' hF",
    "    cases ts with",
    "    | nil =>",
    "      cases hF with",
    "      | err hn =>",
    s!"        rw [Lexer.runStreamFast_eq_runSrc (ops := {E}.stackOps) {E}.flat {E}.fuse {E}.termOf",
    s!"          {l}.cbyte {l}.fastActs {l}.fastActs_agree_byte] at hok",
    "        unfold Runtime.Exec.runSrc at hok",
    "        rw [hn] at hok",
    "        cases hok",
    "    | cons t0 rest =>",
    "      rcases hr (List.replicate (2 ^ k + 1) t0) with h1 | h1",
    "      · rw [h1] at hok; cases hok",
    "      · rw [h1] at hok",
    "        obtain ⟨hin, hlen⟩ := no_eof_pad t0 rest htoks k",
    "        have related := parserRunRefines (t0 :: rest ++ List.replicate (2 ^ k + 1) t0) k",
    s!"        have hw : {E}.run (t0 :: rest ++ List.replicate (2 ^ k + 1) t0) k = .ok v := hok",
    "        rw [hw] at related",
    "        generalize hdep : Runtime.parse (⟨0, of_decide_eq_true rfl⟩ : InitState)",
    "          (Runtime.Refinement.listStream executableRefinement",
    "            (t0 :: rest ++ List.replicate (2 ^ k + 1) t0)) k = dep at related",
    "        cases related with",
    "        | parsed value stream =>",
    "          exact dependent_ne_parsed_of_no_eof _ k hin hlen value stream hdep",
    "",
    "/-- **End to end.** If `parseStr` accepts `s` with value `p`, then `tokenize` lexes `s` to",
    "    `ts`, and the EOF-padded stream of `ts` (`toStream ts`) starts with the word of a parse",
    "    tree whose value is `p`. -/",
    s!"theorem parseStr_sound_tokenize (s : String) (k : Nat) (p : {startTy})",
    s!"    (accepted : {E}.parseStr s k = some p) :",
    s!"    ∃ ts, {l}.tokenize s = .ok ts ∧",
    "      ∃ (word : List grammarInst.Token) (tree : ParserStartTree word)",
    "        (rest : Runtime.NatStream grammarInst.Token),",
    "        toStream ts = Runtime.NatStream.appList word rest ∧",
    "        SpanGrammar.ptSem ⟨0⟩ tree = p := by",
    s!"  cases ht : {l}.tokenize s with",
    "  | error e =>",
    "    rw [parseStr_eq_none_of_tokenize_error s k e ht] at accepted",
    "    cases accepted",
    "  | ok ts => exact ⟨ts, rfl, parseStr_sound s k ts ht p accepted⟩" ] ++
    (if !tokSound then "" else "\n\n" ++ lines [
    "/-- **End to end, with the lexer specification.** If `parseStr` accepts `s` with value `p`,",
    "    then `s` has a maximal-munch tokenization (`Lexer.Tokenization`), the spec tokenizer",
    "    returns the token values of `ts = tokenize s`, and the EOF-padded stream of `ts`",
    "    (`toStream ts`) starts with the word of a parse tree whose value is `p`. -/",
    s!"theorem parseStr_sound_tokenization (s : String) (k : Nat) (p : {startTy})",
    s!"    (accepted : {E}.parseStr s k = some p) :",
    s!"    ∃ ts, {l}.tokenize s = .ok ts ∧ Lexer.Tokenization {l}.rules0 s.toList ∧",
    s!"      Lexer.tokenize {l}.lexer s = .ok (ts.map (·.val)) ∧",
    "      ∃ (word : List grammarInst.Token) (tree : ParserStartTree word)",
    "        (rest : Runtime.NatStream grammarInst.Token),",
    "        toStream ts = Runtime.NatStream.appList word rest ∧",
    "        SpanGrammar.ptSem ⟨0⟩ tree = p := by",
    "  obtain ⟨ts, ht, hp⟩ := parseStr_sound_tokenize s k p accepted",
    s!"  obtain ⟨htok, hspec⟩ := {l}.tokenize_sound ht",
    "  exact ⟨ts, ht, htok, hspec, hp⟩"])
  let tokParse := if !tokSound then "" else "\n\n" ++ lines [
    "/-- **`tokenize` then `parse`.** If `tokenize` lexes `s` to `ts` and `parse` accepts `ts` with",
    "    value `p`, then `s` has a maximal-munch tokenization, the spec tokenizer returns the token",
    "    values of `ts`, and the EOF-padded stream of `ts` (`toStream ts`) starts with the word of",
    "    a parse tree whose value is `p`. -/",
    s!"theorem tokenize_parse_sound (s : String) (k : Nat) (ts : {posToks}) (p : {startTy})",
    s!"    (h : {l}.tokenize s = .ok ts) (accepted : {E}.parse ts k = some p) :",
    s!"    Lexer.Tokenization {l}.rules0 s.toList ∧ Lexer.tokenize {l}.lexer s = .ok (ts.map (·.val)) ∧",
    "      ∃ (word : List grammarInst.Token) (tree : ParserStartTree word)",
    "        (rest : Runtime.NatStream grammarInst.Token),",
    "        toStream ts = Runtime.NatStream.appList word rest ∧",
    "        SpanGrammar.ptSem ⟨0⟩ tree = p := by",
    s!"  obtain ⟨htok, hspec⟩ := {l}.tokenize_sound h",
    "  exact ⟨htok, hspec, parser_sound ts k p accepted⟩",
    "",
    "/-- **Completeness.** If `tokenize` lexes `s` to `ts` and a start parse tree has word",
    "    exactly `ts`, within the fuel, `parseStr` returns the tree's value. -/",
    s!"theorem parseStr_complete (s : String) (k : Nat) (ts : {posToks})",
    s!"    (h : {l}.tokenize s = .ok ts) (tree : ParserStartTree ts)",
    "    (fuel : Grammar.ptSize tree ≤ 2 ^ k) :",
    s!"    {E}.parseStr s k = some (SpanGrammar.ptSem ⟨0⟩ tree) := by",
    "  rw [parseStr_eq s k ts h]",
    "  exact parser_complete tree k fuel",
    "",
    "/-- **Completeness from a tokenization (value level).** A maximal-munch `Lexer.Lexing` of `s`",
    "    gives the tokens `ts` of `tokenize s`, whose values are the tokens of its steps, and",
    "    `parseStr` accepts every parse tree over `ts` within the fuel, with the tree's value. -/",
    s!"theorem parseStr_complete_lexing (s : String) (k : Nat) (steps : List (Nat × Nat))",
    s!"    (hsteps : Lexer.Lexing {l}.rules0 s.toList steps) :",
    s!"    ∃ ts, {l}.tokenize s = .ok ts ∧",
    s!"      ts.map (·.val) = Lexer.lexingTokens {l}.lexer {l}.lexer.start s.toList steps ∧",
    "      ∀ tree : ParserStartTree ts, Grammar.ptSize tree ≤ 2 ^ k →",
    s!"        {E}.parseStr s k = some (SpanGrammar.ptSem ⟨0⟩ tree) := by",
    s!"  obtain ⟨ts, ht, hv⟩ := {l}.tokenize_complete hsteps",
    "  exact ⟨ts, ht, hv, fun tree fuel => parseStr_complete s k ts ht tree fuel⟩",
    "",
    "/-- **Unambiguity (value level).** Two derivations of `s`, each the tokens `tokenize` returns",
    "    for `s` and a parse tree over them, have the same tokens and the same value. -/",
    s!"theorem parseStr_unambiguous (s : String) \{ts₁ ts₂ : {posToks}}",
    s!"    (h₁ : {l}.tokenize s = .ok ts₁) (h₂ : {l}.tokenize s = .ok ts₂)",
    "    (tree₁ : ParserStartTree ts₁) (tree₂ : ParserStartTree ts₂) :",
    "    ts₁ = ts₂ ∧ SpanGrammar.ptSem ⟨0⟩ tree₁ = SpanGrammar.ptSem ⟨0⟩ tree₂ := by",
    "  rw [h₁] at h₂",
    "  cases h₂",
    "  exact ⟨rfl, (parser_unambiguous tree₁ tree₂).2⟩",
    "",
    "/-- **Completeness over positioned tokens.** If `ts` is the positioned tokenization of `s`",
    s!"    (`{l}.Lexes`) and a start parse tree has word exactly `ts`, within the fuel, `parseStr`",
    "    returns the tree's value. -/",
    s!"theorem parseStr_complete_lexes (s : String) (k : Nat) (ts : {posToks})",
    s!"    (h : {l}.Lexes s ts) (tree : ParserStartTree ts) (fuel : Grammar.ptSize tree ≤ 2 ^ k) :",
    s!"    {E}.parseStr s k = some (SpanGrammar.ptSem ⟨0⟩ tree) :=",
    s!"  parseStr_complete s k ts (({l}.tokenize_iff_lexes s ts).mpr h) tree fuel",
    "",
    "/-- **Unambiguity over positioned tokens.** Two derivations of `s`, each a positioned",
    "    tokenization and a parse tree over it, have the same tokens, and their trees have the",
    "    same span and value. -/",
    s!"theorem parseStr_unambiguous_lexes (s : String) \{ts₁ ts₂ : {posToks}}",
    s!"    (h₁ : {l}.Lexes s ts₁) (h₂ : {l}.Lexes s ts₂)",
    "    (tree₁ : ParserStartTree ts₁) (tree₂ : ParserStartTree ts₂) :",
    "    ts₁ = ts₂ ∧ SpanGrammar.ptSpan ⟨0⟩ tree₁ = SpanGrammar.ptSpan ⟨0⟩ tree₂ ∧",
    "      SpanGrammar.ptSem ⟨0⟩ tree₁ = SpanGrammar.ptSem ⟨0⟩ tree₂ := by",
    s!"  have he := {l}.lexes_unique h₁ h₂",
    "  subst he",
    "  exact ⟨rfl, parser_unambiguous tree₁ tree₂⟩",
    "",
    "/-- **Node spans as text of `s`.** In a parse tree over the positioned tokenization `ts` of",
    s!"    `s` (`{l}.Lexes`), every leaf's span is `[a, b)` for positions `a ≤ b` of `s`, and a rule's",
    "    action emits the leaf's token from the lexeme `s.extract a b` (or the leaf is the",
    "    end-of-input token at the end of `s`). Every inner node's span is `[a, b)` for positions",
    "    `a ≤ b` of `s`, where `b` is the end of the node's word (the end `pe` of the token before",
    "    the node when the word is empty) and `a` is `pe` or the start of the first token of the",
    "    word (`Lexer.AllNodeText`). The theorem does not state which of the two `a` is. -/",
    s!"theorem parseStr_node_spans (s : String) (ts : {posToks}) (h : {l}.Lexes s ts)",
    "    (tree : ParserStartTree ts) :",
    s!"    Lexer.AllNodeText (Lexer.modeAct {l}.lexer {l}.lexer.start) {l}.lexer.eofToken s ⟨0⟩ tree :=",
    "  Lexer.PosLexing.allNodeText h tree" ]
  let eofC := eofCtor.getD "EOF"
  let lexesSound := if tokSound && eofCtor.isSome then "\n\n" ++ lines [
    "/-- **End to end over positioned tokens.** If `parseStr` accepts `s` with value `p`, then",
    s!"    `s` has a positioned tokenization `ts` (`{l}.Lexes`), and the EOF-padded stream of `ts`",
    "    (`toStream ts`) starts with the word of a parse tree whose value is `p`. -/",
    s!"theorem parseStr_sound_lexes (s : String) (k : Nat) (p : {startTy})",
    s!"    (accepted : {E}.parseStr s k = some p) :",
    s!"    ∃ ts, {l}.Lexes s ts ∧",
    "      ∃ (word : List grammarInst.Token) (tree : ParserStartTree word)",
    "        (rest : Runtime.NatStream grammarInst.Token),",
    "        toStream ts = Runtime.NatStream.appList word rest ∧",
    "        SpanGrammar.ptSem ⟨0⟩ tree = p := by",
    "  obtain ⟨ts, ht, hp⟩ := parseStr_sound_tokenize s k p accepted",
    s!"  exact ⟨ts, ({l}.tokenize_iff_lexes s ts).mp ht, hp⟩",
    "",
    "/-- The end marker `$` is the last symbol of every production of the start symbol, and no",
    "    other position of a right-hand side holds `$` or the start symbol. -/",
    "theorem endMarker_last : ∀ p : Production,",
    "    (prodLhs' p = startNt' (⟨0, of_decide_eq_true rfl⟩ : InitState) →",
    s!"      (prodRhsRev' p).head? = some (Symbol.T (⟨{eofIdx}, of_decide_eq_true rfl⟩ : Terminal)) ∧",
    s!"      ∀ x ∈ (prodRhsRev' p).tail, x ≠ Symbol.T (⟨{eofIdx}, of_decide_eq_true rfl⟩ : Terminal) ∧",
    "        x ≠ Symbol.NT (startNt' (⟨0, of_decide_eq_true rfl⟩ : InitState))) ∧",
    "    (prodLhs' p ≠ startNt' (⟨0, of_decide_eq_true rfl⟩ : InitState) →",
    s!"      ∀ x ∈ prodRhsRev' p, x ≠ Symbol.T (⟨{eofIdx}, of_decide_eq_true rfl⟩ : Terminal) ∧",
    "        x ≠ Symbol.NT (startNt' (⟨0, of_decide_eq_true rfl⟩ : InitState))) := by",
    "  native_decide",
    "",
    s!"/-- **The tree covers the tokens.** If `ts` is the positioned tokenization of `s`",
    s!"    (`{l}.Lexes`), the word of a start tree that begins the stream of `ts` is `ts`: the lexer",
    s!"    emits `{eofC}` only as its last token (`{l}.lexes_eof_last`), and a start tree's word ends",
    "    with its only `$` token (`endMarker_last`). -/",
    s!"theorem word_eq_of_lexes (s : String) (ts : {posToks}) (h : {l}.Lexes s ts)",
    "    {word : List grammarInst.Token} (tree : ParserStartTree word)",
    "    (rest : Runtime.NatStream grammarInst.Token)",
    "    (hs : toStream ts = Runtime.NatStream.appList word rest) : word = ts := by",
    s!"  obtain ⟨ts0, rfl, hno⟩ := {l}.lexes_eof_last h",
    "  exact Runtime.start_word_eq (G := grammarInst) (A := automatonInst) _ _ endMarker_last _ ts0 _",
    "    rfl (fun t ht he => hno t ht (tokenTerm_eq_end t.val he)) tree rest hs",
    "",
    "/-- **End to end, over the whole input.** If `parseStr` accepts `s` with value `p`, then",
    s!"    `tokenize` lexes `s` to `ts`, `ts` is the positioned tokenization of `s` (`{l}.Lexes`),",
    "    and a parse tree over exactly `ts` has the value `p`. -/",
    s!"theorem parseStr_sound_exact (s : String) (k : Nat) (p : {startTy})",
    s!"    (accepted : {E}.parseStr s k = some p) :",
    s!"    ∃ ts, {l}.tokenize s = .ok ts ∧ {l}.Lexes s ts ∧",
    "      ∃ tree : ParserStartTree ts, SpanGrammar.ptSem ⟨0⟩ tree = p := by",
    "  obtain ⟨ts, ht, word, tree, rest, hs, hp⟩ := parseStr_sound_tokenize s k p accepted",
    s!"  have hl := ({l}.tokenize_iff_lexes s ts).mp ht",
    "  obtain rfl := word_eq_of_lexes s ts hl tree rest hs",
    "  exact ⟨word, ht, hl, tree, hp⟩" ] else ""
  base ++ failBlock ++ tokParse ++ lexesSound

/-- Render the dependent specification from shared prepared construction data. -/
def generateVerifiedFrom (s : Surface) (prepared : PreparedGrammar)
    (moduleName : String := "CalcVerified")
    (executable : Option (String × String) := none)
    (lexerModule : Option String := none) : IO (Except String String) := do
  let g := prepared.source
  let g' := prepared.augmented
  let augProd := prepared.augProd
  let col := prepared.collection
  let tables := prepared.tables
  let ann := Construct.annotate g' col
  let nul := Construct.nullable g'
  let fst := Construct.firstSets g'
  let ntNames := s.ntNames
  let eofIdx := g.numTerminals
  let numT' := g'.numTerminals
  let numN' := g'.numNonterminals
  let nP' := g'.prods.size
  let numStates := tables.numStates
  let grammarView := buildVerifiedGrammarView s g' augProd
  -- `GrammarSig` excludes `semT`, so both validators remain computable and their
  -- per-grammar validation proofs can be discharged by `native_decide`.
  -- `grammarInst` is built *from* `sigInst`, making
  -- `grammarInst.toGrammarSig` definitionally equal to `sigInst`; the interpreter
  -- and validator therefore refer to the same automaton signature.
  let sigWiring := lines [
    "@[instance_reducible] def sigInst : GrammarSig where",
    "  Terminal := Terminal",
    "  NonTerminal := NonTerminal",
    "  Production := Production",
    "  prodLhs := prodLhs'",
    "  prodRhsRev := prodRhsRev'" ]
  -- The span grammar: actions receive the right-hand-side spans. The verified
  -- interpreter runs on its derived grammar `grammarInst`, whose tokens are positioned
  -- (`Runtime.SpanGrammar.toGrammar`).
  let grammarWiring := lines [
    "instance spanGrammarInst : SpanGrammar := { sigInst with",
    "  semT := semT'",
    "  prodAction := prodAction'",
    "  Tok := " ++ s.tokenType,
    "  tokenTerm := tokenTerm'",
    "  tokenSem := tokenSem' }",
    "",
    "instance grammarInst : Grammar := SpanGrammar.toGrammar (SG := spanGrammarInst)" ]
  let autWiring := lines [
    "instance automatonInst : Automaton (G := sigInst) where",
    "  InitState := InitState",
    "  NonInitState := NonInitState",
    "  lastSymb := lastSymb'",
    "  startNt := startNt'",
    "  actionTable := actionTable'",
    "  gotoTable := gotoTable'",
    "  pastSymb := pastSymb'",
    "  pastStates := pastStates'",
    "  items := items'",
    "  nullableNt := nullableNt'",
    "  firstNt := firstNt'" ]
  -- `native_decide` trusts compiled Boolean evaluation; invalid certificates fail
  -- to elaborate, and the linking theorems derive `Safe` and `Complete`.
  let validationProofs := lines [

    "theorem safetyValidation : safeValidator (A := automatonInst) = true := by native_decide",
    "",
    "theorem safety : Safe := safe_of_safeValidator safetyValidation",
    "",
    "theorem completenessValidation : completeValidator (A := automatonInst) = true := by native_decide",
    "",
    "theorem completeness : Complete := complete_of_completeValidator completenessValidation" ]
  let startTy := (s.rules.find? (·.lhs == s.start)).map (·.ty) |>.getD "Unit"
  -- `parse` returns the value of the start symbol at the start of the input (byte 0):
  -- the derived value `r` maps a position to a span and a value.
  let parseEntry := lines [
    s!"def toStream (input : List (Runtime.Positioned {s.tokenType})) : Runtime.NatStream (Runtime.Positioned {s.tokenType}) :=",
    s!"  fun n => input.getD n ⟨.{s.eof}, Runtime.Span.dummy⟩",
    s!"def parse (input : List (Runtime.Positioned {s.tokenType})) (logNSteps : Nat := 40) : Option {startTy} :=",
    "  match Runtime.parse (S := Runtime.NatStream _) (⟨0, of_decide_eq_true rfl⟩ : InitState) (toStream input) logNSteps with",
    "  | .Parsed r _ => some (r ⟨0⟩).2",
    "  | _ => none" ]
  let refinementImports := match executable with
    | some (importName, _) =>
        -- The refinement witness unfolds the parser's `decode`/`sem`/`table` in
        -- `rfl` proofs and `native_decide`s over the flat tables. The parser keeps
        -- those internal (`public section`, not exposed), so the spec reaches them
        -- via `import all` (def-eq access, same package) and `meta import`
        -- (meta-phase reduction). Both are needed (module system).
        "public import LeanParserGenerator.Runtime.Refinement\npublic import LeanParserGenerator.Runtime.Span\npublic import " ++ importName
          ++ "\nimport all " ++ importName
          ++ "\nmeta import " ++ importName
    | none => ""
  -- `%option parseStr`: the lexer namespace, when there is also an executable parser.
  let streamLexer : Option String := match executable, lexerModule with
    | some _, some m => if s.options.parseStr then some ((m.splitOn ".").getLastD m) else none
    | _, _ => none
  let refinementImports := refinementImports ++ (if streamLexer.isSome then
    "\npublic import LeanParserGenerator.Lexer.StreamRun\npublic import LeanParserGenerator.Lexer.LexerSound\npublic import LeanParserGenerator.Lexer.SpanText\npublic import LeanParserGenerator.Runtime.ParseEnd" else "")
  let refinementProof := match executable with
    | some (_, execModule) => emitRefinement s g' execModule ++
        (match streamLexer with
         | some l => "\n\n" ++ emitStreamTransfer s.tokenType startTy execModule l
             eofIdx
             ((Emit.eofCtor s).map (fun _ => s.eof))
             (s.lexer.any Emit.singleModeStay)
         | none => "")
    | none => ""
  -- Assembled inside `EmitM`: the per-grammar semantic defs (`semT'`, actions,
  -- `prodContents'`, the `token*'`s) and the `Nat` code tables build as `Syntax`;
  -- the dependent automaton matches and fixed proof scaffolding stay raw text.
  -- See DESIGN §16.1.
  Quote.emitModule do
    let tokenCmds ← emitToken s eofIdx
    let tokenStr ← Quote.renderCmds tokenCmds
    let semTableStr := emitSemTable s g' ntNames (executable.map (·.2))
    let grammarCmds ← emitGrammar s g' augProd ntNames eofIdx
    let grammarStr ← Quote.renderCmds grammarCmds
    let automatonStr ← emitAutomaton g' tables ann nul fst
    let parseTreeConstructors := emitParseTreeConstructors s g' augProd
    let parts : List String := [
      "module",
      "-- Generated by LeanParserGenerator (dependent specification backend). DO NOT EDIT.",
      "public import LeanParserGenerator.Runtime.Interpreter",
      "public import LeanParserGenerator.Runtime.Validator.Safe",
      "public import LeanParserGenerator.Runtime.Validator.Complete",
      "public import LeanParserGenerator.Runtime.Safety",
      "public import LeanParserGenerator.Runtime.Correct",
      "public import LeanParserGenerator.Runtime.Complete",
      "public import LeanParserGenerator.Runtime.GrammarView",
      "public import LeanParserGenerator.Runtime.SpanGrammar",
      -- `native_decide` reduces the validators, the grammar view, and the flat
      -- parser tables at the meta phase, so those modules are also `meta`-imported
      -- (the plain imports above keep them available to ordinary generated defs).
      "meta import LeanParserGenerator.Runtime.Validator.Safe",
      "meta import LeanParserGenerator.Runtime.Validator.Complete",
      "meta import LeanParserGenerator.Runtime.GrammarView",
      refinementImports,
      (match lexerModule with
       | some m => s!"public import {m}"
       | none => ""),
      Builder.publicizeImports s.header,
      -- The dependent spec is reasoned about throughout (validation/refinement
      -- proofs unfold the grammar, automaton, and semantic defs), so expose the
      -- whole module (module system, docs/DESIGN.md §16.2).
      "@[expose] public section",
      "open Runtime",
      "set_option maxRecDepth 1000000",
      "set_option maxHeartbeats 40000000",
      -- A dependent action receives the right-hand-side spans and may ignore them or
      -- some of its values, as the executable `semV` does.
      "set_option linter.unusedVariables false",
      "namespace " ++ moduleName,
      s!"abbrev Terminal := Fin {numT'}",
      s!"abbrev NonTerminal := Fin {numN'}",
      s!"abbrev Production := Fin {nP'}",
      s!"abbrev InitState := Fin 1",
      s!"-- Non-initial states are Pager states 1 … {numStates-1} (state 0 is only ever `Init`).",
      s!"abbrev NonInitState := Fin {numStates - 1}",
      emitVerifiedGrammarView grammarView,
      semTableStr,
      grammarStr,
      tokenStr,
      sigWiring,
      grammarWiring ++ (if parseTreeConstructors.isEmpty then ""
        else "\n\n" ++ parseTreeConstructors),
      automatonStr,
      autWiring,
      emitVerifiedGrammarViewAgreement s eofIdx numT' numN' nP',
      validationProofs,
      parseEntry,
      refinementProof,
      "end " ++ moduleName,
      ""
    ]
    return paras parts

/-- Generate the dependent specification, including grammar preparation. -/
def generateVerified (s : Surface) (moduleName : String := "CalcVerified") :
    IO (Except String String) := do
  match prepareGrammar s with
  | .error e => return .error e
  | .ok prepared => generateVerifiedFrom s prepared moduleName

/-- Render verified and executable modules from one prepared Pager construction. -/
def generateBothFrom (s : Surface) (prepared : PreparedGrammar)
    (verifiedModule executableModule : String) (executableImport : Option String := none)
    (lexerModule : Option String := none) :
    IO (Except String (String × String)) := do
  let importName := executableImport.getD executableModule
  match ← generateVerifiedFrom s prepared verifiedModule (some (importName, executableModule)) lexerModule with
  | .error e => return .error e
  | .ok verified =>
    match ← generateFrom s prepared executableModule lexerModule with
    | .error e => return .error e
    | .ok executable => return .ok (verified, executable)

/-- Prepare a grammar once and generate both parser backends. -/
def generateBoth (s : Surface) (verifiedModule executableModule : String)
    (executableImport : Option String := none)
    (lexerModule : Option String := none) : IO (Except String (String × String)) := do
  match prepareGrammar s with
  | .error e => return .error e
  | .ok prepared => generateBothFrom s prepared verifiedModule executableModule executableImport lexerModule

end Emit
