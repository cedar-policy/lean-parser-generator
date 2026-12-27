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
Untrusted parser-backend source emitter.

A parsed `.lig` becomes a self-contained module targeting `Runtime.Exec`:
Pager tables, a generated universal semantic-value sum `V`, token decoding,
wrapped semantic actions, and a runnable `parse` entry. Generated modules are
committed and compiled as ordinary Lean source.
-/
public import LeanParserGenerator.Frontend.File
public import LeanParserGenerator.Frontend.Macros
public import LeanParserGenerator.Construct.Tables
public import LeanParserGenerator.Emit.Builder
public import LeanParserGenerator.Emit.Quote
public import LeanParserGenerator.Emit.CodegenLexer
public import LeanParserGenerator.Runtime.Diagnostic


@[expose] public section

namespace Emit

open Frontend Construct IR
open Emit.Builder
open Lean Emit.Quote

/-! ### Surface → IR grammar -/

/-- Build the untrusted `IR.Grammar` from a parsed surface: terminals are the
    `%token`s in declaration order, nonterminals the rule heads in first-
    appearance order, productions the alternatives in source order. -/
def irOfSurface (s : Surface) : Except String IR.Grammar := do
  let numT := s.tokens.size
  let ntNames := s.ntNames
  let numN := ntNames.size
  let some startI := s.ntIdx s.start
    | throw s!"start symbol `{s.start}` is not a rule head"
  let mut prods : Array IR.Prod := #[]
  for r in s.rules do
    let some lhsI := s.ntIdx r.lhs | throw s!"unknown nonterminal `{r.lhs}`"
    for alt in r.alts do
      let mut syms : Array IR.Sym := #[]
      for e in alt.elems do
        match s.termIdx e.sym with
        | some ti => syms := syms.push (.term ti)
        | none =>
          match s.ntIdx e.sym with
          | some ni => syms := syms.push (.nonterm ni)
          | none => throw s!"symbol `{e.sym}` in rule `{r.lhs}` is neither a declared token nor a nonterminal"
      prods := prods.push { lhs := lhsI, rhs := syms.toList }
  return {
    numTerminals := numT
    numNonterminals := numN
    prods := prods
    start := startI
    termNames := s.tokens.map (·.name)
    nontermNames := ntNames
  }

/-! ### String helpers

    Literal/join rendering shared with the verified emitter lives in `Emit.Builder`. -/

/-! ### Value-type synthesis

The executable engine stores one value type `V` on its stack. We synthesize `V`
as a sum with one constructor per distinct semantic Lean type occurring among the
nonterminals and value-carrying terminals, including `unit : Unit → V` for
valueless symbols. `TyEnv` maps a type string to its constructor name. -/

/-- The synthesized value type: the distinct semantic types (in first-appearance
    order) and a lookup from a type string to its constructor name. -/
structure TyEnv where
  /-- Distinct non-`Unit` semantic type strings, in first-appearance order. -/
  types : Array String
  deriving Inhabited

namespace TyEnv

/-- Constructor name for a semantic type; `Unit` uses `unit`. -/
def ctorFor (e : TyEnv) (ty : String) : String :=
  if ty == "Unit" then "unit"
  else match e.types.findIdx? (· == ty) with
    | some i => s!"v{i}"
    | none => "unit"  -- unreachable for well-formed input

end TyEnv

/-- `from <path>` for the `.lig` a module is generated from, for the header comment. -/
def generatedFrom (s : Surface) : String :=
  match s.sourcePath? with
  | some p => s!"from {p}"
  | none => "from a .lig grammar"

/-- Collect the distinct semantic types from a surface (nonterminal `%type`s and
    value-carrying `%token`s). `"Unit"` uses the dedicated `unit` constructor. -/
def collectTypes (s : Surface) : TyEnv := Id.run do
  let mut acc : Array String := #[]
  for r in s.rules do
    if r.ty != "Unit" && !acc.contains r.ty then acc := acc.push r.ty
  for t in s.tokens do
    if t.hasVal && t.ty != "Unit" && !acc.contains t.ty then acc := acc.push t.ty
  return { types := acc }

/-- The semantic type string of a grammar symbol name (terminal or nonterminal),
    for pattern/wrapping purposes. -/
def symTy (s : Surface) (name : String) : String :=
  match s.tokens.find? (·.name == name) with
  | some t => t.ty
  | none =>
    match s.rules.find? (·.lhs == name) with
    | some r => r.ty
    | none => "Unit"

/-! ### Emission -/

/-- Emit the `V` inductive definition (`inductive V | unit : Unit → V | vN : ty → V …`).
    The semantic type of each constructor is a verbatim leaf. -/
def emitValueType (e : TyEnv) : EmitM (TSyntax `command) := do
  let vId := mkIdent `V
  let unitId := mkIdent `unit
  let unitTy := mkIdent `Unit
  let mut ctors : Array (TSyntax `Lean.Parser.Command.ctor) :=
    #[← `(Lean.Parser.Command.ctor| | $unitId:ident : $unitTy → $vId)]
  for (ty, i) in e.types.zipIdx do
    let cn := mkIdent (Name.mkSimple s!"v{i}")
    -- A function type such as `Nat → Nat` must be in parentheses, or it would add a
    -- constructor argument.
    let tyLeaf ← freshLeaf (parenTy ty)
    ctors := ctors.push (← `(Lean.Parser.Command.ctor| | $cn:ident : $tyLeaf → $vId))
  `(command| inductive $vId where $ctors* deriving $(mkIdent `Inhabited):ident)

/-- Emit the token decoders `termOf : <Tok> → Nat`, `valOf : <Tok> → V`, and
    `decode : Positioned <Tok> → Nat × VP`, which pairs them with the token's span.
    Each `%token` name is a constructor of the user's token type; value-carrying
    ones bind one argument. The engine calls `termOf` and `valOf` separately, so
    that reading a lookahead allocates nothing.

    The `%eof` token maps to the **augmented** end terminal `$` at index
    `augEofIdx` (= the un-augmented terminal count), NOT its declaration index —
    the LR tables reduce/accept on `$`. Grammars therefore must not reference the
    eof token inside a production; the input list ends with it and it acts as `$`.
    Other tokens map to their declaration indices. -/
def emitDecoder (s : Surface) (e : TyEnv) (augEofIdx : Nat) :
    EmitM (Array (TSyntax `command)) := do
  let termId := mkIdent `termOf
  let valId := mkIdent `valOf
  let decodeId := mkIdent `decode
  let natId := mkIdent `Nat
  let vpId := mkIdent `VP
  let vId := mkIdent `V
  let tokTyLeaf ← freshLeaf s.tokenType
  let mut termArms : Array (TSyntax `Lean.Parser.Term.matchAltExpr) := #[]
  let mut valArms : Array (TSyntax `Lean.Parser.Term.matchAltExpr) := #[]
  for (t, i) in s.tokens.zipIdx do
    let idx := if t.name == s.eof then augEofIdx else i
    let idxLit := Syntax.mkNumLit (toString idx)
    let ctor := mkIdent (Name.mkSimple t.name)
    if t.hasVal then
      let valCtor := mkIdent (Name.mkSimple (e.ctorFor t.ty))
      let x := mkIdent `x
      termArms := termArms.push (← `(Lean.Parser.Term.matchAltExpr| | .$ctor:ident _ => $idxLit))
      valArms := valArms.push (← `(Lean.Parser.Term.matchAltExpr|
        | .$ctor:ident $x => .$valCtor:ident $x))
    else
      termArms := termArms.push (← `(Lean.Parser.Term.matchAltExpr| | .$ctor:ident => $idxLit))
      valArms := valArms.push (← `(Lean.Parser.Term.matchAltExpr|
        | .$ctor:ident => .$(mkIdent `unit):ident ()))
  let posTy ← `($(mkIdent `Runtime.Positioned) $tokTyLeaf)
  let termCmd ← `(command| def $termId : $tokTyLeaf → $natId $termArms:matchAlt*)
  let valCmd ← `(command| def $valId : $tokTyLeaf → $vId $valArms:matchAlt*)
  let decodeCmd ← `(command| def $decodeId : $posTy → $natId × $vpId :=
    $(mkIdent `Runtime.Exec.decodeWith) $termId $valId)
  return #[termCmd, valCmd, decodeCmd]

/-- The span variable name of right-hand-side element `i`: the user's `<binder>_span`
    when bound, else `__s<i>`. -/
def spanVarName (elem : Frontend.Elem) (i : Nat) : String :=
  match elem.binder with
  | some nm => s!"{nm}_span"
  | none => s!"__s{i}"

/-- The `let` bindings of the span variables an action names, read from the list of
    right-hand-side spans `spans` (source order). Empty when the action reads no span. -/
def spanLets (elems : Array Frontend.Elem) (action spans : String) : String :=
  elems.zipIdx.foldl (fun acc (elem, i) =>
    let name := spanVarName elem i
    if (action.splitOn name).length > 1 then
      acc ++ s!"let {name} : Runtime.Span := {spans}.getD {i} Runtime.Span.dummy; "
    else acc) ""

/-- Emit the semantic-action dispatcher `semV : Nat → List Span → List V → V` and
    `sem := Runtime.Exec.spanSem semV`.

    Productions are numbered in surface order; the final production (index
    `augProd`) is the augmented `S' → S $` and returns the start value while
    ignoring the end marker.
    For each original production we emit an arm that pattern-matches the popped
    argument values (left-to-right RHS order), unwrapping bound elements to their
    typed values, then wraps the user's verbatim action body in the LHS type's
    constructor. An action that names `<binder>_span` (or `__s<i>`) reads it from the
    span list `__spans`. The node span is not computed here: `Runtime.Exec.spanSem`
    folds it from the argument node spans (`Span.fold`), which carry the flags that mark
    an empty word. -/
def emitSem (s : Surface) (e : TyEnv) (augProd : Nat) :
    EmitM (Array (TSyntax `command)) := do
  let natId := mkIdent `Nat
  let vId := mkIdent `V
  let spanTy ← `($(mkIdent `List) $(mkIdent `Runtime.Span))
  let listV ← `($(mkIdent `List) $vId)
  let valPat := fun (alt : Frontend.Alt) =>
    let cells := alt.elems.map (fun elem =>
      match elem.binder with
      | some nm => s!".{e.ctorFor (symTy s elem.sym)} {binderName nm}"
      | none => "_")
    "[" ++ joinWith ", " cells.toList ++ "]"
  let mut arms : Array (TSyntax `Lean.Parser.Term.matchAltExpr) := #[]
  let mut p := 0
  for r in s.rules do
    let lhsCtor := e.ctorFor r.ty
    for alt in r.alts do
      let lets := spanLets alt.elems alt.action "__spans"
      let spansPat := if lets.isEmpty then "_" else "__spans"
      let pLit := Syntax.mkNumLit (toString p)
      let spLeaf ← freshLeaf spansPat
      let patLeaf ← freshLeaf (valPat alt)
      let bodyLeaf ← freshLeaf s!"{lets}.{lhsCtor} ({s.locComment alt.actionSpan}{alt.action})"
      arms := arms.push (← `(Lean.Parser.Term.matchAltExpr| | $pLit, $spLeaf, $patLeaf => $bodyLeaf))
      p := p + 1
  let augLit := Syntax.mkNumLit (toString augProd)
  let augLeaf ← freshLeaf "[x, _]"
  let augBody ← freshLeaf "x"
  arms := arms.push (← `(Lean.Parser.Term.matchAltExpr| | $augLit, _, $augLeaf => $augBody))
  let fallLeaf ← freshLeaf ".unit ()"
  arms := arms.push (← `(Lean.Parser.Term.matchAltExpr| | _, _, _ => $fallLeaf))
  let semV ← `(command| def $(mkIdent `semV) : $natId → $spanTy → $listV → $vId $arms:matchAlt*)
  let semSig ← freshLeaf "Nat → Runtime.Exec.Stack VP → List VP → VP"
  let semBody ← freshLeaf "Runtime.Exec.spanSem semV"
  let semDef ← `(command| def $(mkIdent `sem) : $semSig := $semBody)
  return #[semV, semDef]

/-- The `Stk` cell constructor for a `V` constructor: `cUnit` for `unit`, `c<i>` for
    `v<i>`. -/
def cellFor (ctor : String) : String :=
  if ctor == "unit" then "cUnit" else "c" ++ String.ofList (ctor.toList.drop 1)

/-- The flagless `Stk` cell constructor for a `V` constructor: `cUnitN` for `unit`,
    `c<i>N` for `v<i>`. It holds the cell of a token or of a lead-nonempty nonterminal
    (`Construct.leadNonempty`), whose word is never empty. -/
def cellForN (ctor : String) : String := cellFor ctor ++ "N"

/-- The `V` constructors (`unit` first, then `e.types` order) that need a flagless cell:
    those of the tokens, as `Stk.pushTok` uses them, and of the rules whose left-hand side
    is lead-nonempty in `lead`. -/
def solidCtors (s : Surface) (e : TyEnv) (g' : IR.Grammar) (lead : Array Bool) :
    List String := Id.run do
  let mut used : Array String := #[]
  for t in s.tokens do
    used := used.push (if t.hasVal && e.ctorFor t.ty != "unit" then e.ctorFor t.ty else "unit")
  let mut p := 0
  for r in s.rules do
    for _ in r.alts do
      if lead.getD (g'.prods.getD p default).lhs false then
        used := used.push (e.ctorFor r.ty)
      p := p + 1
  let all := "unit" :: (e.types.toList.zipIdx.map fun (_, i) => s!"v{i}")
  return all.filter used.contains

/-- Emit the generated parser stack `Stk` and its `Runtime.Exec.StackOps`.

    `Stk` has one cell constructor per semantic type: `cUnit` for `Unit` (no value
    field) and `c<i>` for the type of `V.v<i>`. A cell holds the state, the span
    offsets, the flag that is `true` iff the cell's word is empty, and the unwrapped
    value, so a stack cell is one allocation instead of a cons, three pairs, a `Span`
    and a `V` box. For each `V` constructor in `solid` there is also a flagless cell
    constructor (`cUnitN`, `c<i>N`) for the cells of tokens and of lead-nonempty
    nonterminals; `Stk.toList` gives it the flag `false`. `Stk.pushTok` and the fused
    reduces of a lead-nonempty left-hand side build the flagless cells; `Stk.ofList`
    builds the flagged ones only. `Stk.toList` maps a stack to the
    specification stack `List (Nat × VP)`. Returns `(defs, lawful)`: `lawful`
    mentions `flat` and goes after it. -/
def emitStack (s : Surface) (e : TyEnv) (solid : List String) : String × String :=
  let tyCtors : List (String × String × String) :=
    e.types.toList.zipIdx.map (fun (ty, i) => (s!"c{i}", s!"v{i}", ty))
  -- The flagless constructors: `(name, V constructor, type)`, `type` empty for `cUnitN`.
  let nCtors : List (String × String × String) :=
    solid.map (fun v => (cellForN v, v,
      if v == "unit" then "" else (e.types.getD (String.ofList (v.toList.drop 1)).toNat! "")))
  let nDecls := nCtors.map (fun (c, _, ty) =>
    if ty.isEmpty then s!"  | {c} (st : Nat) (b e : String.Pos.Raw) (tl : Stk)"
    else s!"  | {c} (st : Nat) (b e : String.Pos.Raw) (x : {ty}) (tl : Stk)")
  let nToList := nCtors.map (fun (c, v, ty) =>
    if ty.isEmpty then s!"  | .{c} st b e tl => (st, ((⟨b, e⟩, false), .unit ())) :: tl.toList"
    else s!"  | .{c} st b e x tl => (st, ((⟨b, e⟩, false), .{v} x)) :: tl.toList")
  let nTop := nCtors.map (fun (c, _, ty) =>
    if ty.isEmpty then s!"  | .{c} st _ _ _ => st" else s!"  | .{c} st _ _ _ _ => st")
  let nEnd := nCtors.map (fun (c, _, ty) =>
    if ty.isEmpty then s!"  | .{c} _ _ e _ => e" else s!"  | .{c} _ _ e _ _ => e")
  let nWithTop := nCtors.map (fun (c, _, ty) =>
    if ty.isEmpty then s!"  | .{c} st _ e _ => k st e" else s!"  | .{c} st _ e _ _ => k st e")
  let nAccept := nCtors.map (fun (c, v, ty) =>
    if ty.isEmpty then s!"  | .{c} _ b e _ => .ok ((⟨b, e⟩, false), .unit ())"
    else s!"  | .{c} _ b e x _ => .ok ((⟨b, e⟩, false), .{v} x)")
  let ctorDecls := tyCtors.map (fun (c, _, ty) =>
    s!"  | {c} (st : Nat) (b e : String.Pos.Raw) (z : Bool) (x : {ty}) (tl : Stk)")
  let toListArms := tyCtors.map (fun (c, v, _) =>
    s!"  | .{c} st b e z x tl => (st, ((⟨b, e⟩, z), .{v} x)) :: tl.toList")
  let ofListArms := tyCtors.map (fun (c, v, _) =>
    s!"  | (st, ((sp, z), .{v} x)) :: tl => .{c} st sp.startPos sp.endPos z x (Stk.ofList tl)")
  let topArms := tyCtors.map (fun (c, _, _) => s!"  | .{c} st _ _ _ _ _ => st")
  let endArms := tyCtors.map (fun (c, _, _) => s!"  | .{c} _ _ e _ _ _ => e")
  let withTopArms := tyCtors.map (fun (c, _, _) => s!"  | .{c} st _ e _ _ _ => k st e")
  let acceptArms := tyCtors.map (fun (c, v, _) =>
    s!"  | .{c} _ b e z x _ => .ok ((⟨b, e⟩, z), .{v} x)")
  let pushArms := s.tokens.toList.map (fun t =>
    if t.hasVal && e.ctorFor t.ty != "unit" then
      s!"  | ⟨.{t.name} x, sp⟩ => .{cellForN (e.ctorFor t.ty)} st sp.startPos sp.endPos x tl"
    else if t.hasVal then
      s!"  | ⟨.{t.name} _, sp⟩ => .cUnitN st sp.startPos sp.endPos tl"
    else
      s!"  | ⟨.{t.name}, sp⟩ => .cUnitN st sp.startPos sp.endPos tl")
  let defs := paras [
    lines ([
      "/-- The parser stack: one cell constructor per semantic type (`cUnit` for `Unit`),",
      "    each holding the state, the span offsets, the flag that is `true` iff the cell's",
      "    word is empty, and the unwrapped value. The cells of tokens and of nonterminals",
      "    whose word is never empty use the flagless constructors (`cUnitN`, `c<i>N`). -/",
      "inductive Stk where",
      "  | nil",
      "  | fail (orig : Stk)",
      "  | cUnit (st : Nat) (b e : String.Pos.Raw) (z : Bool) (tl : Stk)"] ++ ctorDecls ++ nDecls),
    lines ([
      "/-- The specification stack this stack represents. -/",
      "def Stk.toList : Stk → Runtime.Exec.Stack VP",
      "  | .nil => []",
      "  | .fail _ => []",
      "  | .cUnit st b e z tl => (st, ((⟨b, e⟩, z), .unit ())) :: tl.toList"] ++ toListArms ++
      nToList),
    lines ([
      "def Stk.ofList : Runtime.Exec.Stack VP → Stk",
      "  | [] => .nil",
      "  | (st, ((sp, z), .unit _)) :: tl => .cUnit st sp.startPos sp.endPos z (Stk.ofList tl)"] ++
      ofListArms),
    lines ([
      "theorem Stk.toList_ofList (l : Runtime.Exec.Stack VP) : (Stk.ofList l).toList = l := by",
      "  induction l with",
      "  | nil => rfl",
      "  | cons hd tl ih =>",
      "    obtain ⟨st, ⟨sp, z⟩, v⟩ := hd",
      "    cases v <;> exact congrArg (List.cons _) ih"]),
    lines ([
      "@[inline] def Stk.top (start : Nat) : Stk → Nat",
      "  | .nil => start",
      "  | .fail _ => start",
      "  | .cUnit st _ _ _ _ => st"] ++ topArms ++ nTop),
    lines ([
      "/-- The end of the span of the top cell, byte 0 when empty (`Runtime.Exec.stackEnd`). -/",
      "@[inline] def Stk.endPos : Stk → String.Pos.Raw",
      "  | .nil => ⟨0⟩",
      "  | .fail _ => ⟨0⟩",
      "  | .cUnit _ _ e _ _ => e"] ++ endArms ++ nEnd),
    lines ([
      "/-- The top state and the end of the top cell, read with one match on the stack (an",
      "    empty right-hand side needs both). -/",
      "@[inline] def Stk.withTop (start : Nat) (s : Stk) (k : Nat → String.Pos.Raw → Stk) : Stk :=",
      "  match s with",
      "  | .nil => k start ⟨0⟩",
      "  | .fail _ => k start ⟨0⟩",
      "  | .cUnit st _ e _ _ => k st e"] ++ withTopArms ++ nWithTop),
    lines ([
      "theorem Stk.withTop_eq (start : Nat) (s : Stk) (k : Nat → String.Pos.Raw → Stk) :",
      "    Stk.withTop start s k = k (Stk.top start s) (Stk.endPos s) := by",
      "  cases s <;> rfl"]),
    lines ([
      "@[inline] def Stk.isFail : Stk → Bool",
      "  | .fail _ => true",
      "  | _ => false"]),
    lines ([
      "@[inline] def Stk.unfail : Stk → Stk",
      "  | .fail s => s",
      "  | s => s"]),
    lines ([
      "def Stk.accept : Stk → Runtime.Exec.Result VP",
      "  | .nil => .err \"accept on empty stack\"",
      "  | .fail _ => .err \"accept on empty stack\"",
      "  | .cUnit _ b e z _ => .ok ((⟨b, e⟩, z), .unit ())"] ++ acceptArms ++ nAccept),
    lines ([
      s!"@[inline] def Stk.pushTok (st : Nat) (tok : Runtime.Positioned {s.tokenType}) (tl : Stk) : Stk :=",
      "  match tok with"] ++ pushArms),
    lines ([
      "instance stackOps : Runtime.Exec.StackOps V " ++ s.tokenType ++ " Stk where",
      "  nil := .nil",
      "  fail := Stk.fail",
      "  isFail := Stk.isFail",
      "  unfail := Stk.unfail",
      "  top := Stk.top",
      "  pushTok := Stk.pushTok",
      s!"  pushEof := fun st tl => Stk.pushTok st ⟨.{s.eof}, Runtime.Span.dummy⟩ tl",
      "  accept := Stk.accept",
      "  toList := Stk.toList",
      "  ofList := Stk.ofList",
      "  endPos := Stk.endPos"])]
  let lawful := lines [
    "theorem stackLawful : stackOps.Lawful valOf flat.eof.2 where",
    "  toList_nil := rfl",
    "  isFail_fail := fun _ => rfl",
    "  unfail_fail := fun _ => rfl",
    "  top_eq := by intro start s; cases s <;> rfl",
    "  pushTok_eq := by intro st tok s; obtain ⟨v, sp⟩ := tok; cases v <;> rfl",
    "  pushEof_eq := by intro st s; rfl",
    "  accept_eq := by intro s; cases s <;> rfl",
    "  toList_ofList := Stk.toList_ofList",
    "  endPos_eq := by intro s; cases s <;> rfl"]
  (defs, lawful)

/-- Emit the fused reduces: one `fuse<p> : Stk V → Stk V` per production (as
    `Syntax`), and as raw text the dispatcher `fuse : Nat → Stk V → Stk V`, one
    correctness theorem per production, and their combination `fuseOK`.

    `fuse<p> stk` reduces by production `p` in one call. It matches the top RHS cells
    of the stack (the last RHS symbol is on top), binds and unwraps the operands,
    builds the semantic value, and pushes the goto cell with `pushGoto`, all without
    an intermediate `List` or `Option`. It returns `Stk.nil` when the stack shape
    does not match or the goto entry is missing; the augmented production uses
    `fuseNone`, which always returns `Stk.nil`. The engine then reduces through
    `reduceInline` (`Runtime/ExecFast.lean`).

    The cells are matched by nested `match`es with one constructor and a wildcard
    each, not by one deep pattern. Lean reuses a matcher of the same type, so the
    productions that match the same constructor share its matcher, and `split` in
    `fuseOK<p>` builds each shared matcher's splitter once. With a deep pattern every
    production has its own matcher and splitter, and the splitter's cost grows with
    the number of `Stk` constructors. The compiled code is the same in both forms.

    `fuse` reads the per-production function from an array. A `Nat`-literal `match`
    with one arm per production compiles to a chain of comparisons, one per earlier
    arm, so the array read is cheaper at run time. It also keeps the proofs per
    production: each `fuseOK<p>` unfolds only `fuse<p>`, and Lean elaborates them in
    parallel. The local names `__stk`, `__tail`, `__t<k>`, `__st` and `__top` start with `__`,
    and the goto table is read as `_root_.<ns>.gotoData`, so that grammar binders do not
    capture them; a binder that is a Lean keyword is written `«name»` (`binderName`).

    Returns `(defs, dispatch, proofs)`: `dispatch` goes before `flat`, `proofs`
    after it. -/
def emitFuse (s : Surface) (e : TyEnv) (g' : IR.Grammar) (lead : Array Bool)
    (startState augProd : Nat) (ns : String) :
    EmitM (Array (TSyntax `command) × String × String) := do
  -- The goto table by its full name, so that a grammar binder named `gotoData` does not
  -- capture it.
  let gotoRef := s!"_root_.{ns}.gotoData"
  -- Span name for element `i` (original left-to-right index), matching `emitSem`.
  let spanName := fun (elem : Frontend.Elem) (i : Nat) =>
    match elem.binder with
    | some nm => s!"{nm}_span"
    | none => s!"__s{i}"
  -- A cell carries its span as two offsets `<span>__b`/`<span>__e` and, unless it is
  -- flagless, the flag `<span>__z` (`true` iff its word is empty). The production span
  -- starts where the first symbol with a nonempty word starts (the last symbol when all
  -- are empty) and ends where the last symbol ends; the flag is the conjunction of the
  -- flags. These are `Span.firstStart` and `Span.allEmpty` unfolded on the matched cells,
  -- as `Runtime.Exec.spanSem` computes them. A flagless child has the flag `false`, so
  -- both chains stop at the first flagless child: the start is that child's `__b` and the
  -- flag is `false` (`cond false x y` and `false && x` reduce by `rfl`). `flagless[i]`
  -- tells whether child `i` is flagless. An empty RHS gets the empty span at the end of the
  -- top cell (`__e`, bound to `Stk.endPos __tail`), flagged as empty. Returns the start,
  -- the end and the flag.
  let foldSpan := fun (elems : Array Frontend.Elem) (flagless : Array Bool) =>
    if elems.size == 0 then ("__e", "__e", "true")
    else
      let names := (elems.zipIdx.map fun (el, i) => spanName el i).toList
      let last := names.getLast!
      let k := (flagless.findIdx? id).getD (names.length - 1)
      let start := ((names.take k).reverse).foldl
        (fun acc nm => s!"(_root_.cond {nm}__z {acc} {nm}__b)") s!"{names.getD k last}__b"
      let flag :=
        if flagless.any id then
          (names.take k).foldr (fun nm acc => s!"({nm}__z && {acc})") "false"
        else names.foldr (fun nm acc => s!"({nm}__z && {acc})") "true"
      (start, s!"{last}__e", flag)
  let numN := g'.numNonterminals
  let mut cmds : Array (TSyntax `command) := #[]
  let mut proofs : Array String := #[]
  let mut names : Array String := #[]
  let mut oks : Array String := #[]
  let mut p := 0
  for r in s.rules do
    let lhsCtor := e.ctorFor r.ty
    for alt in r.alts do
      let lhs := (g'.prods.getD p default).lhs
      let rhs := (g'.prods.getD p default).rhs
      if rhs.length != alt.elems.size then
        throwError s!"internal error: production {p} has {rhs.length} symbols, its alternative {alt.elems.size} elements"
      -- A child is flagless when it is a token or a lead-nonempty nonterminal.
      let flagless : Array Bool := rhs.toArray.map fun
        | .term _ => true
        | .nonterm j => lead.getD j false
      let lhsLead := lead.getD lhs false
      if lhsLead && !(flagless.getD 0 false) then
        throwError s!"internal error: production {p} of a lead-nonempty nonterminal does not start with a flagless symbol"
      -- Left-to-right: the first RHS element is the innermost cell, the last the top.
      -- Each cell is matched with the constructor of its symbol's semantic type;
      -- `heads[i]` is the pattern of element `i` without its tail field.
      let mut heads : Array String := #[]
      -- An action may name `<binder>_span`; rebuild it from the offsets. The
      -- compiler drops the `let` when the action does not use it.
      let mut lets := ""
      for (elem, i) in alt.elems.zipIdx do
        let sn := spanName elem i
        let ctor := e.ctorFor (symTy s elem.sym)
        let (cell, z) :=
          if flagless.getD i false then (cellForN ctor, "") else (cellFor ctor, s!" {sn}__z")
        match elem.binder with
        | some nm =>
          lets := lets ++ s!"let {sn} : Runtime.Span := ⟨{sn}__b, {sn}__e⟩; "
          if ctor == "unit" then
            heads := heads.push s!".{cell} _ {sn}__b {sn}__e{z}"
            lets := lets ++ s!"let {binderName nm} : Unit := (); "
          else
            heads := heads.push s!".{cell} _ {sn}__b {sn}__e{z} {binderName nm}"
        | none =>
          if ctor == "unit" then
            heads := heads.push s!".{cell} _ {sn}__b {sn}__e{z}"
          else
            heads := heads.push s!".{cell} _ {sn}__b {sn}__e{z} _"
      let (spB, spE, spZ) := foldSpan alt.elems flagless
      -- A lead-nonempty left-hand side gets the flagless cell; its flag `spZ` is `false`.
      let (lhsCell, spanArgs) :=
        if lhsLead then (cellForN lhsCtor, s!"{spB} {spE}")
        else (cellFor lhsCtor, s!"{spB} {spE} {spZ}")
      let mk :=
        if lhsCtor == "unit" then s!"(fun __st => .{lhsCell} __st {spanArgs} __tail)"
        else s!"(fun __st => .{lhsCell} __st {spanArgs} ({s.locComment alt.actionSpan}{alt.action}) __tail)"
      let failv := if alt.elems.isEmpty then "(fun _ => .fail __tail)" else "(fun _ => .fail __stk)"
      let push :=
        lets ++
        s!"Runtime.Exec.pushGotoWith {gotoRef} {numN} {lhs} (Stk.top {startState} __tail) " ++
        s!"{mk} {failv}"
      -- An empty right-hand side reads the top state and the end of the top cell with one
      -- match (`Stk.withTop`).
      let pushEps :=
        s!"Stk.withTop {startState} __tail (fun __top __e => {lets}" ++
        s!"Runtime.Exec.pushGotoWith {gotoRef} {numN} {lhs} __top {mk} {failv})"
      -- One single-constructor `match` per cell, top cell first, each declining with
      -- `.fail __stk`. Level `k` matches element `n - 1 - k` and binds its tail as
      -- `__t<k+1>`, the innermost as `__tail`.
      let n := alt.elems.size
      let nested := Id.run do
        let mut arms := s!"{push}"
        for k' in [0:n] do
          let k := n - 1 - k'
          let ind := String.ofList (List.replicate (4 + 2 * k) ' ')
          let tl := if k + 1 == n then "__tail" else s!"__t{k + 1}"
          let head := heads.getD (n - 1 - k) ""
          let inner := s!"{ind}| {head} {tl} => {arms}\n{ind}| _ => .fail __stk"
          arms := if k == 0 then inner else s!"(match __t{k} with\n{inner})"
        return arms
      let body :=
        if alt.elems.isEmpty then
          s!"fun __tail => {pushEps}"
        else
          s!"fun __stk => match __stk with\n{nested}"
      let name := s!"fuse{p}"
      let sigLeaf ← freshLeaf "Stk → Stk"
      let bodyLeaf ← freshLeaf body
      cmds := cmds.push (← `(command| def $(mkIdent (Name.mkSimple name)) : $sigLeaf := $bodyLeaf))
      names := names.push name
      oks := oks.push s!"fuseOK{p}"
      -- `apply` unifies the lemma's conclusion with the goal first, which fixes the
      -- stack, the cell, and `mk`; the remaining goals are closed by `rfl` (`hred`) or
      -- `fun _ => rfl` (`hmk`, `hmkf`). `dsimp only` removes the action's `let`s.
      let close := fun (ind : String) => [
        if alt.elems.isEmpty then s!"{ind}  apply Runtime.Exec.fuseOKAt_of_eps stackLawful flat {p}"
        else s!"{ind}  apply Runtime.Exec.fuseOKAt_of_pop stackLawful flat {p}",
        s!"{ind}  all_goals first | exact fun _ => rfl | rfl"]
      -- One `split` per nested `match`, the next one in its first goal; the second goal
      -- of each is a decline.
      let ind := fun (k : Nat) => String.ofList (List.replicate (2 + 2 * k) ' ')
      let splits :=
        ["  split"] ++ ((List.range (n - 1)).map fun k => s!"{ind k}· split") ++
        [s!"{ind (n - 1)}· try dsimp only"] ++ close (ind (n - 1)) ++
        ((List.range n).reverse.map fun k => s!"{ind k}· exact ⟨fun _ => rfl, fun h => by cases h⟩")
      let proof :=
        if alt.elems.isEmpty then
          lines ([
            s!"theorem fuseOK{p} : Runtime.Exec.FuseOKAt stackOps flat {p} fuse{p} := by",
            "  intro stk",
            s!"  simp only [fuse{p}, Stk.withTop_eq]",
            "  · try dsimp only"] ++ close "  ")
        else
          lines ([
            s!"theorem fuseOK{p} : Runtime.Exec.FuseOKAt stackOps flat {p} fuse{p} := by",
            "  intro stk",
            s!"  unfold fuse{p}"] ++ splits)
      proofs := proofs.push proof
      p := p + 1
  -- A balanced tree of `fuseIf` over the leaves `fuseLeaf p fuse<p>`; the production
  -- index is below `names.size` for every real production. The augmented production
  -- and out-of-range indices reach the empty tree and decline.
  let rec tree (lo hi : Nat) (fuel : Nat) : String × String :=
    match fuel with
    | 0 => ("(Runtime.Exec.fuseLeaf stackOps 0 (Runtime.Exec.fuseNone stackOps))", "")
    | fuel + 1 =>
      if hi ≤ lo then
        (s!"(fun _ => Runtime.Exec.fuseNone stackOps)", "fun _ => Runtime.Exec.fuseOKAt_none stackLawful flat _")
      else if hi = lo + 1 then
        (s!"(Runtime.Exec.fuseLeaf stackOps {lo} fuse{lo})",
         s!"(Runtime.Exec.fuseOK_leaf stackLawful fuseOK{lo})")
      else
        let mid := (lo + hi) / 2
        let (a, pa) := tree lo mid fuel
        let (b, pb) := tree mid hi fuel
        (s!"(Runtime.Exec.fuseIf {mid} {a} {b})", s!"(Runtime.Exec.fuseOK_if {pa} {pb})")
  let (treeTerm, treeProof) := tree 0 names.size (names.size + 1)
  let _ := augProd
  let dispatch := lines [
    "def fuse : Nat → Stk → Stk :=",
    "  " ++ treeTerm ]
  let combine := lines [
    "theorem fuseOK : Runtime.Exec.FuseOK stackOps flat fuse :=",
    "  " ++ treeProof ]
  return (cmds, dispatch, paras (proofs.toList ++ [combine]))

/-- Emit the flat parser tables (action/goto/defRed/lhs/len) for the augmented
    grammar.

    They are **flat `Array` literals** (row-major, indexed `st * width + col`)
    rather than nested `match` functions: a match with thousands of arms blows up
    Lean's elaborator on large grammars (Cedar has ~213 states), whereas an array
    literal elaborates cheaply and indexes in O(1). Returns `(prefix, defs, tail)`:
    a raw `buildDense` prefix (only when compressing, since it precedes the data
    defs that call it), the data-array defs as `Syntax`, and the raw `flat`/`table`
    record tail. -/
def emitTable (g' : IR.Grammar) (tables : Tables) (startState : Nat)
    (eofToken : String) (compressTables : Bool := false) :
    EmitM (String × String × String) := do
  let numStates := tables.numStates
  let numT := g'.numTerminals
  let numN := g'.numNonterminals
  let nP := g'.prods.size
  -- The data arrays are literals of numbers and fixed nullary/unary constructors.
  -- They were previously emitted as `Syntax` and pretty-printed with `ppCommand`,
  -- whose parenthesizer is superlinear on a single array literal with tens of
  -- thousands of elements — the dominant cost of generating a large uncompressed
  -- parser (≈21 s for c99). Rendering the element text directly and laying it out
  -- with a greedy fill reproduces Lean's array-literal formatting exactly (verified
  -- byte-for-byte against the committed fixtures) at `O(total element text)`.
  let actStr (a : Act) : String :=
    match a with
    | .shift j => s!".shift {j}"
    | .reduce p => s!".reduce {p}"
    | .error => ".error"
  let optNatStr (o : Option Nat) : String :=
    match o with
    | none => "none"
    | some n => s!"some {n}"
  -- Greedy width-116 fill of `def name : ty := #[e₀, e₁, …]`, matching the layout
  -- `ppCommand` produces: `#[` opens on a 2-space-indented line, continuation lines
  -- are indented 4 spaces, each line packs as many comma-separated elements as fit
  -- within 116 columns, and the closing `]` follows the last element.
  let width := 116
  let arrDefRaw (name typeStr : String) (elems : Array String) : String := Id.run do
    let header := s!"def {name} : Array {typeStr} :="
    if elems.isEmpty then
      return header ++ "\n  #[]"
    let mut lines : Array String := #[]
    let mut cur := "  #["
    let mut lineHasElem := false
    for h : k in [0:elems.size] do
      let e := elems[k]
      let isLast := k + 1 == elems.size
      let sep := if isLast then "" else ","
      if !lineHasElem then
        cur := cur ++ e ++ sep
        lineHasElem := true
      else
        let candidate := cur ++ " " ++ e ++ sep
        if candidate.length ≤ width then
          cur := candidate
        else
          lines := lines.push cur
          cur := "    " ++ e ++ sep
    cur := cur ++ "]"
    lines := lines.push cur
    return header ++ "\n" ++ "\n".intercalate lines.toList
  let mut actElems : Array String := #[]
  for st in [0:numStates] do
    let row := tables.action.getD st #[]
    for t in [0:numT] do
      actElems := actElems.push (actStr (row.getD t Act.error))
  let mut gotoElems : Array String := #[]
  for st in [0:numStates] do
    let row := tables.goto.getD st #[]
    for n in [0:numN] do
      gotoElems := gotoElems.push (optNatStr (row.getD n none))
  let mut drElems : Array String := #[]
  for st in [0:numStates] do
    drElems := drElems.push (optNatStr (tables.defaultReduce.getD st none))
  let mut lhsElems : Array String := #[]
  let mut lenElems : Array String := #[]
  for p in [0:nP] do
    let prod := g'.prods.getD p default
    lhsElems := lhsElems.push (toString prod.lhs)
    lenElems := lenElems.push (toString prod.rhs.length)
  let optNatTy := "(Option Nat)"
  let natTy := "Nat"
  let tailDefs : Array String := #[
    arrDefRaw "defRedData" optNatTy drElems,
    arrDefRaw "lhsData" natTy lhsElems,
    arrDefRaw "lenData" natTy lenElems ]
  let dataStr : String ←
    if compressTables then
      -- Non-default `(index, value)` pairs; `buildDense` (raw tail) fills the rest.
      let mut actPairs : Array String := #[]
      for st in [0:numStates] do
        let row := tables.action.getD st #[]
        for t in [0:numT] do
          let i := st * numT + t
          match row.getD t Act.error with
          | .error => pure ()
          | a => actPairs := actPairs.push s!"({i}, {actStr a})"
      let mut gotoPairs : Array String := #[]
      for st in [0:numStates] do
        let row := tables.goto.getD st #[]
        for n in [0:numN] do
          let i := st * numN + n
          match row.getD n none with
          | none => pure ()
          | some j => gotoPairs := gotoPairs.push s!"({i}, some {j})"
      let actCellTy := "(Nat × Runtime.Exec.Act)"
      let gotoCellTy := "(Nat × Option Nat)"
      let actSz := actElems.size
      let gotoSz := gotoElems.size
      let defs : Array String := #[
        arrDefRaw "actionCells" actCellTy actPairs,
        s!"def actionData : Array Runtime.Exec.Act :=\n  buildDense {actSz} .error actionCells",
        arrDefRaw "gotoCells" gotoCellTy gotoPairs,
        s!"def gotoData : Array (Option Nat) :=\n  buildDense {gotoSz} none gotoCells" ]
        ++ tailDefs
      pure ("\n\n".intercalate defs.toList)
    else
      let defs : Array String := #[
        arrDefRaw "actionData" "Runtime.Exec.Act" actElems,
        arrDefRaw "gotoData" optNatTy gotoElems ]
        ++ tailDefs
      pure ("\n\n".intercalate defs.toList)
  -- `buildDense` (only when compressing) and the fixed `flat`/`table` record are
  -- generator-authored boilerplate over the `Runtime.Exec` API; kept as raw text.
  let buildDenseDef :=
    "def buildDense {α : Type} (n : Nat) (dflt : α) (cells : Array (Nat × α)) : Array α := Id.run do\n" ++
    "  let mut a : Array α := Array.replicate n dflt\n" ++
    "  for (i, v) in cells do a := a.set! i v\n" ++
    "  return a"
  let tableDef := lines [
    "def flat : Runtime.Exec.FlatTable VP := {",
    s!"  numStates := {numStates}",
    s!"  startState := {startState}",
    s!"  eof := decode ⟨.{eofToken}, Runtime.Span.dummy⟩",
    s!"  actWidth := {numT}",
    s!"  gotoWidth := {numN}",
    "  actionData := actionData",
    "  gotoData := gotoData",
    "  defRedData := defRedData",
    "  lhsData := lhsData",
    "  lenData := lenData",
    "  sem := sem",
    "}",
    "",
    "def table : Runtime.Exec.ExecTable VP := flat.toExecTable" ]
  -- Return: raw prefix (buildDense, when compressing — it must precede the data
  -- defs that call it), the data-array defs as raw text, and the raw flat/table tail.
  let prefixRaw := if compressTables then buildDenseDef else ""
  return (prefixRaw, dataStr, tableDef)

/-- Returns the characters of the string that `r` matches when `r` is a concatenation of
    single-character classes (a string literal), and `none` otherwise. -/
def regexLiteral? : Lexer.Regex → Option (List Char)
  | .epsilon => some []
  | .cls ⟨false, [(lo, hi)]⟩ => if lo == hi then some [Char.ofNat lo] else none
  | .cat a b => do
    let x ← regexLiteral? a
    let y ← regexLiteral? b
    pure (x ++ y)
  | _ => none

/-- Returns the constructor name `C` when the token expression `e` is a bare constructor
    `Tok.C` or `.C` of the token type `tokTy`, with no argument, and `none` otherwise. -/
def bareCtor? (tokTy e : String) : Option String :=
  let e := e.trimAscii.toString
  if isCtorExpr tokTy e && headIdent e == e then
    let name := (e.splitOn ".").getLastD ""
    if name.isEmpty then none else some name
  else none

/-- Returns the display names derived from the `%lexer` block of `s`, indexed by terminal
    up to and including the end marker `eofIdx`. A lexer rule, in any mode, whose pattern
    is a non-empty string literal and whose action is a bare constructor of a declared
    token gives that literal to the token. A token with exactly one such literal is named
    by the literal in backquotes; a token with none or with two different literals keeps
    its declared name. The `%eof` token and the end marker are named `end of input`. -/
def derivedDisplayNames (s : Surface) (eofIdx : Nat) : Array String :=
  let rules : List LexerRule := match s.lexer with
    | some spec => spec.modes.toList.flatMap (fun (m : LexerMode) => m.rules.toList)
    | none => []
  let literals : List (String × String) := rules.filterMap fun r => do
    let e ← r.emit
    let c ← bareCtor? s.tokenType e
    let cs ← regexLiteral? r.regex
    if cs.isEmpty then none else pure (c, String.ofList cs)
  (Array.range (eofIdx + 1)).map fun i =>
    match s.tokens[i]? with
    | none => "end of input"
    | some tok =>
      if tok.name == s.eof then "end of input"
      else
        match (literals.filter (·.1 == tok.name)).map (·.2) |>.eraseDups with
        | [lit] => "`" ++ lit ++ "`"
        | _ => tok.name

/-- Returns the error format of `s` when no messages file is given: the derived display
    names (`derivedDisplayNames`), no message and no group. -/
def derivedErrorFormat (s : Surface) (eofIdx : Nat) : Runtime.Exec.ErrorFormat :=
  { display := derivedDisplayNames s eofIdx }

/-- Emits the syntax-error API of a parser module over `Runtime.Exec`: `errorFormat` (the
    data of `msgs`), `terminalName` (the declared token names), `diagnose`,
    `diagnoseSpanned`, and `errorMessage`. The engine runs at
    `VP := Runtime.NodeSpan × V`, so `diagnose` projects each token's span with
    `fun ((sp, _), _) => some sp`, and `errorMessage` renders `line:col` when given the
    source string. `augNumT` is the augmented terminal count (action-table width); `eofIdx`
    is the end-of-input terminal index. With a `%lexer` block (`lexerNs` is the lexer
    module's namespace), `diagnoseStr` lexes a string with `tokenize` and diagnoses it, and
    `errorMessageStr` renders the lex error or the syntax error of a string. The field
    `lexMessages` of `errorFormat`, and its use by `errorMessageStr`, are emitted only when
    `msgs` has lex-error messages. -/
def emitDiagnostics (s : Surface) (msgs : Runtime.Exec.ErrorFormat) (augNumT eofIdx : Nat)
    (startTy startCtor : String) (singleCtor : Bool) (lexerNs : Option String := none) :
    String :=
  -- The start symbol's value in an accepted engine value. With one value constructor a
  -- second arm would be redundant.
  let startOf :=
    if singleCtor then s!"(fun (_, .{startCtor} r) => some r)"
    else s!"(fun | (_, .{startCtor} r) => some r | _ => none)"
  let nameArms := String.intercalate "\n" <|
    (List.range s.tokens.size).map (fun i =>
      s!"  | {i} => \"{(s.tokens[i]!).name}\"") ++
    [s!"  | {eofIdx} => \"end of input\"",
     "  | n => s!\"terminal {n}\""]
  let arrLit (items : List String) : String :=
    if items.isEmpty then "#[]" else "#[\n    " ++ ",\n    ".intercalate items ++ "]"
  let displayLit := arrLit (msgs.display.toList.map String.quote)
  let messagesLit := arrLit (msgs.messages.toList.map fun (k, m) => s!"({k}, {m.quote})")
  let groupsLit := arrLit (msgs.groups.toList.map fun (l, ts) =>
    s!"({l.quote}, #[{", ".intercalate (ts.toList.map toString)}])")
  let lexKey : Option Char → String
    | some c => s!"some (Char.ofNat {c.toNat})"
    | none => "none"
  let lexMessagesLines := if msgs.lexMessages.isEmpty then [] else
    [s!"  lexMessages := {arrLit (msgs.lexMessages.toList.map fun (c, m) => s!"({lexKey c}, {m.quote})")}"]
  let formatLex := if msgs.lexMessages.isEmpty then "le.format input"
    else "le.format input errorFormat.lexMessage"
  let lexerDefs := match lexerNs with
    | some l => "\n\n" ++ lines [
        "/-- Lex `input` with the generated lexer, then diagnose the tokens. A lex error is the",
        "    outer `Except`; `LexError.format input` renders it with `line:col`. -/",
        "def diagnoseStr (input : String) (logNSteps : Nat := 20) :",
        s!"    Except Lexer.LexError (Runtime.Exec.Diagnostic {parenTy startTy}) :=",
        s!"  ({l}.tokenize input).map (diagnose · logNSteps)",
        "",
        "/-- Returns the error message of `input`, or `none` when it parses: the lex error",
        "    rendered by `LexError.format`, or the syntax error rendered by `errorMessage` with",
        "    the source. A run out of fuel and an internal error give a fixed text. -/",
        "def errorMessageStr (input : String) (logNSteps : Nat := 20) : Option String :=",
        "  match diagnoseStr input logNSteps with",
        s!"  | .error le => some ({formatLex})",
        "  | .ok (.ok _) => none",
        "  | .ok (.error e) => some (e.render errorFormat input)",
        "  | .ok .timeout => some \"syntax error: the parser ran out of fuel\"",
        "  | .ok (.internal m) => some s!\"internal parser error: {m}\"" ]
    | none => ""
  lines ([
    if msgs.lexMessages.isEmpty then lines [
      "/-- The data that renders the syntax errors of this grammar: the display name of each",
      "    terminal, the message templates keyed by the state after the last shift, and the",
      "    groups of the expected list. -/"]
    else lines [
      "/-- The data that renders the syntax and lex errors of this grammar: the display name",
      "    of each terminal, the message templates keyed by the state after the last shift,",
      "    the groups of the expected list, and the messages of lex errors keyed by the",
      "    offending character. -/"],
    "def errorFormat : Runtime.Exec.ErrorFormat where",
    s!"  display := {displayLit}",
    s!"  messages := {messagesLit}",
    s!"  groups := {groupsLit}"] ++ lexMessagesLines ++ [
    "",
    "/-- The declared name of a terminal index (EOF is \"end of input\"). -/",
    "def terminalName : Nat → String",
    nameArms,
    "",
    "/-- Diagnose a parse: the start symbol's value, or on rejection the offending token",
    "    index and span, the expected terminals and the stack after the last shift. -/",
    s!"def diagnose (input : List (Runtime.Positioned {s.tokenType})) (logNSteps : Nat := 20) :",
    s!"    Runtime.Exec.Diagnostic {parenTy startTy} :=",
    s!"  (Runtime.Exec.diagnose table {augNumT} (input.map decode) logNSteps",
    "    (fun ((sp, _), _) => some sp)).mapOk " ++ startOf,
    "",
    "/-- Diagnose, also returning the offending token's source span for line:col. -/",
    s!"def diagnoseSpanned (input : List (Runtime.Positioned {s.tokenType})) (logNSteps : Nat := 20) :",
    s!"    Runtime.Exec.Diagnostic {parenTy startTy} × Option Runtime.Span :=",
    s!"  let (d, sp) := Runtime.Exec.diagnoseSpanned table {augNumT} (fun ((sp, _), _) => some sp) (input.map decode) logNSteps",
    s!"  (d.mapOk {startOf}, sp)",
    "",
    "/-- A human-readable syntax-error message, or `none` when the input parses.",
    "    Pass `source` to render `line:col`; `messages` gives the template for the state",
    "    after the last shift. -/",
    s!"def errorMessage (input : List (Runtime.Positioned {s.tokenType})) (source : String := \"\")",
    "    (messages : Nat → Option String := errorFormat.message) (logNSteps : Nat := 20) :",
    "    Option String :=",
    "  match diagnose input logNSteps with",
    "  | .error e => some (e.render errorFormat source messages)",
    "  | _ => none" ]) ++ lexerDefs

/-- Shared untrusted construction result consumed by both emitters. -/
structure PreparedGrammar where
  source : IR.Grammar
  augmented : IR.Grammar
  augProd : Nat
  collection : Collection
  tables : Tables

/-- Parse-independent grammar preparation: normalize and construct Pager tables once. -/
def prepareGrammar (s : Surface) : Except String PreparedGrammar := do
  let s ← Frontend.Macros.expandMacros s
  let source ← irOfSurface s
  let (augmented, augProd, collection, tables) := Construct.pager source
  return { source, augmented, augProd, collection, tables }

/-- An LR item `A ::= α . β` of the augmented grammar, with symbol names. -/
def renderItem (g : IR.Grammar) (prod dot : Nat) : String :=
  match g.prods[prod]? with
  | none => s!"production {prod}"
  | some p =>
    let names := p.rhs.map g.symName
    let parts := names.take dot ++ ["."] ++ names.drop dot
    s!"{g.symName (.nonterm p.lhs)} ::= {" ".intercalate parts}"

/-- The span of production `p` in the `.lig`: its first element, or its action when the
    right-hand side is empty. Productions are the alternatives in source order. -/
def prodSpan (s : Surface) (p : Nat) : Span :=
  match (s.rules.toList.flatMap (·.alts.toList))[p]? with
  | some alt => match alt.elems[0]? with
    | some e => e.span
    | none => alt.actionSpan
  | none => Span.dummy

/-- A conflict with terminal and production names and the items involved, and the
    `.lig` span of the production that the written table does not use. -/
def conflictReport (s : Surface) (prepared : PreparedGrammar) (c : Construct.Conflict) :
    Span × String :=
  let g := prepared.augmented
  let termName :=
    if c.term == prepared.source.numTerminals then "end of input"
    else (s.tokens[c.term]?.map (·.name)).getD s!"terminal {c.term}"
  let completed (p : Nat) : String :=
    renderItem g p ((g.prods[p]?.map (·.rhs.length)).getD 0)
  match c.kind with
  | .shiftReduce p =>
    let items := prepared.collection.lr1Items.getD c.state []
    let shifts := items.filter (fun it => Construct.Item.next g ⟨it.prod, it.dot⟩ == some (.term c.term))
      |>.map (fun it => renderItem g it.prod it.dot) |>.eraseDups
    (prodSpan s p,
      s!"shift/reduce conflict on {termName} in state {c.state}: shift ({"; ".intercalate shifts}) or reduce ({completed p}). The tables keep the shift")
  | .reduceReduce kept dropped =>
    (prodSpan s dropped,
      s!"reduce/reduce conflict on {termName} in state {c.state}: reduce ({completed kept}) or reduce ({completed dropped}). The tables keep the first{if completed kept == completed dropped then ". The two productions are identical: one alternative of the rule is written twice" else ""}")

/-- The `%option parseStr` entry points `runStream`/`parseStr` over the lexer namespace `l`,
    and their theorems relating them to `runSrc`, `run`, `parse` and `Exec.run`. -/
def emitStreamEntry (tokenType startTy startCtor l : String) : String :=
  let src := s!"(Lexer.pullSource (Lexer.pullAux {l}.cbyte input.toUTF8))\n" ++
    s!"        ⟨false, input.toUTF8.size + 1, 0, [{l}.cbyte.flat.base.start]⟩"
  let args := s!"(ops := stackOps) flat fuse termOf {l}.cbyte {l}.fastActs"
  lines [
    "def runStream (input : String) (logNSteps : Nat := 20) : Runtime.Exec.Result VP :=",
    s!"  Lexer.runStreamFast {args} input (2 ^ logNSteps)",
    "",
    s!"def parseStr (input : String) (logNSteps : Nat := 20) : Option {parenTy startTy} :=",
    "  match runStream input logNSteps with",
    s!"  | .ok (_, .{startCtor} r) => some r",
    "  | _ => none",
    "",
    "theorem runStream_eq_runSrc (input : String) (k : Nat) :",
    "    runStream input k =",
    "      Runtime.Exec.runSrc (ops := stackOps) flat fuse termOf",
    s!"        {src} (2 ^ k) := by",
    "  unfold runStream",
    s!"  exact Lexer.runStreamFast_eq_runSrc {args} {l}.fastActs_agree_byte input (2 ^ k)",
    "",
    s!"theorem runStream_eq_lexPos (input : String) (k : Nat) (ts : List (Runtime.Positioned {tokenType}))",
    s!"    (h : Lexer.lexPos {l}.cbyte input = .ok ts) : runStream input k = run ts k := by",
    "  unfold runStream run Runtime.Exec.runFast",
    s!"  exact Lexer.runStreamFast_eq {args} {l}.fastActs_agree_byte input ts h (2 ^ k)",
    "",
    s!"theorem parseStr_eq_lexPos (input : String) (k : Nat) (ts : List (Runtime.Positioned {tokenType}))",
    s!"    (h : Lexer.lexPos {l}.cbyte input = .ok ts) : parseStr input k = parse ts k := by",
    "  unfold parseStr parse",
    "  rw [runStream_eq_lexPos input k ts h]",
    "",
    s!"theorem runStream_eq_run (input : String) (k : Nat) (ts : List (Runtime.Positioned {tokenType}))",
    s!"    (h : Lexer.lexPos {l}.cbyte input = .ok ts) :",
    "    runStream input k = Runtime.Exec.run table (ts.map decode) k := by",
    "  unfold runStream",
    s!"  exact Lexer.runStreamFast_eq_run {args} stackLawful fuseOK {l}.fastActs_agree_byte input ts h k",
    "",
    "/-- Either the input lexes to `ts` and `parseStr` is `parse ts`, or the lexer delivers a",
    "    prefix `ts` and fails, and `parseStr` is `none` or `parse` of an extension of `ts`. -/",
    "theorem parseStr_total (input : String) (k : Nat) :",
    s!"    (∃ ts, Runtime.Exec.Denotes {src} ts ∧",
    "      parseStr input k = parse ts k) ∨",
    s!"    (∃ ts e, Runtime.Exec.Fails {src} ts e ∧",
    "      ∀ tail, parseStr input k = none ∨ parseStr input k = parse (ts ++ tail) k) := by",
    s!"  have h := Lexer.runStreamFast_total {args} {l}.fastActs_agree_byte input (2 ^ k)",
    "  unfold parseStr parse runStream run Runtime.Exec.runFast",
    "  rcases h with ⟨ts, hD, hr⟩ | ⟨ts, e, hF, hr⟩",
    "  · exact Or.inl ⟨ts, hD, by rw [hr]⟩",
    "  · refine Or.inr ⟨ts, e, hF, fun tail => ?_⟩",
    "    rcases hr tail with h | h",
    "    · left; rw [h]",
    "    · right; rw [h]" ]

/-- Render the parser backend from shared prepared construction data.

    When `lexerModule` is `some M`, the token type is defined by the generated
    lexer module `M` (the `%lexer` regime), so an `import M` is emitted and the
    shared `%header` is expected not to redeclare the token type. When `none`, the
    token type is hand-written and pulled in by `%header` (the lexerless regime). -/
def generateFrom (s : Surface) (prepared : PreparedGrammar)
    (moduleName : String := "Generated") (lexerModule : Option String := none)
    (messages : Option Runtime.Exec.ErrorFormat := none) :
    IO (Except String String) := do
  let g := prepared.source
  let g' := prepared.augmented
  let augProd := prepared.augProd
  let tables := prepared.tables
  let e := collectTypes s
  let some _startNt := s.ntIdx s.start
    | return .error s!"start `{s.start}` not a rule head"
  let startState := 0
  let startTy := (s.rules.find? (·.lhs == s.start)).map (·.ty) |>.getD "Unit"
  let startCtor := e.ctorFor startTy
  -- C symbol prefix so a compiled/FFI caller can link `run`/`parse` without Lean's
  -- module-name mangling.
  let exportPrefix :=
    String.ofList (moduleName.toList.map (fun c =>
      if c.isAlphanum then c.toLower else '_'))
  -- The module is assembled inside `EmitM`: the per-grammar, leaf-bearing
  -- definitions (`V`, the decoders, `sem`, the `fuse<p>`, the flat table arrays) are built as
  -- `Lean.Syntax` and pretty-printed, so a malformed emission fails against Lean's
  -- grammar here; the fixed scaffolding (imports, `%header`, options, `flat`
  -- record, `fuse` dispatch and `fuseOK<p>` proofs, entry points, namespace) stays as raw text.
  Quote.emitModule do
    let valueTypeCmd ← emitValueType e
    let decodeCmds ← emitDecoder s e g.numTerminals
    let semCmds ← emitSem s e augProd
    let lead := Construct.leadNonempty g'
    let (fuseCmds, fuseDispatch, fuseProofs) ← emitFuse s e g' lead startState augProd moduleName
    let (stackDefs, stackLawful) := emitStack s e (solidCtors s e g' lead)
    let (tablePrefix, dataStr, tableTail) ← emitTable g' tables startState s.eof s.options.compressTables
    let valueTypeStr ← Quote.renderCmd valueTypeCmd
    let mut decodeStrs : Array String := #[]
    for (c, i) in decodeCmds.zipIdx do
      let str ← Quote.renderCmd c
      -- `termOf` (the first decoder) is inlined into the engine loop.
      decodeStrs := decodeStrs.push (if i == 0 then "@[inline] " ++ str else str)
    let semStr ← Quote.renderCmds semCmds
    let fuseStr ← Quote.renderCmds fuseCmds
    let importLine := match lexerModule with
      | some m => s!"public import {m}"
      | none => ""
    -- `%option parseStr` with a `%lexer` block: the lexer module's namespace.
    let streamLexer : Option String := match lexerModule with
      | some m => if s.options.parseStr then some ((m.splitOn ".").getLastD m) else none
      | none => none
    let header := paras [
      s!"module",
      s!"-- Generated by LeanParserGenerator {generatedFrom s}. DO NOT EDIT.",
      s!"-- Module: {moduleName}. Backend: parser.",
      "public import LeanParserGenerator.Runtime.Exec",
      "public import LeanParserGenerator.Runtime.ExecFast",
      "public import LeanParserGenerator.Runtime.Span",
      "public import LeanParserGenerator.Runtime.Diagnostic",
      importLine ++ (if streamLexer.isSome then
        "\npublic import LeanParserGenerator.Lexer.StreamRun" else ""),
      Builder.publicizeImports s.header,
      -- Without auto-bound implicits, an unknown name in a type (for example a missing
      -- `open` in `%header`) is reported as an unknown identifier.
      "set_option autoImplicit false",
      "-- Raised limits for the generated parse-table literals.\n"
        ++ "set_option maxRecDepth 1000000\n"
        ++ "set_option maxHeartbeats 40000000",
      -- The parser's public API is its value type, `run`, and `parse`. The parse
      -- tables, the decoders, `sem`, and `fuse` are implementation detail: `public
      -- section` (not `@[expose]`) keeps their bodies in the private scope. The
      -- paired verified spec reaches them for its refinement proofs via `import
      -- all` (same package) and `native_decide` via `meta import` (module system,
      -- docs/DESIGN.md §16.2).
      "public section",
      "namespace " ++ moduleName ]
    -- The executable engine runs at `VP := Runtime.NodeSpan × V`: each stack value carries
    -- its source span and a flag that is `true` iff its word is empty, alongside the
    -- semantic value `V`. `decode` attaches each token's
    -- span; `sem`/`fuse<p>` bind `<x>_span` per RHS symbol and fold the production
    -- span (Menhir's start..end). `V` and the dependent refinement stay value-only.
    -- Generated `sem`/`fuse<p>` bind spans an action may ignore, so silence the
    -- package-wide unused-variable linter here.
    let vpAbbrev := lines [
      "abbrev VP := Runtime.NodeSpan × V",
      "",
      "set_option linter.unusedVariables false" ]
    let entry := lines [
      s!"@[export {exportPrefix}_run]",
      s!"def run (input : List (Runtime.Positioned {s.tokenType})) (logNSteps : Nat := 20) : Runtime.Exec.Result VP :=",
      "  Runtime.Exec.runFast (ops := stackOps) flat fuse termOf input logNSteps",
      "",
      s!"@[export {exportPrefix}_parse]",
      s!"def parse (input : List (Runtime.Positioned {s.tokenType})) (logNSteps : Nat := 20) : Option {parenTy startTy} :=",
      "  match run input logNSteps with",
      s!"  | .ok (_, .{startCtor} r) => some r",
      s!"  | _ => none" ]
    let streamEntry := match streamLexer with
      | some l => emitStreamEntry s.tokenType startTy startCtor l
      | none => ""
    -- Menhir-style diagnostics over the positioned engine: terminalName / diagnose
    -- / diagnoseSpanned / errorMessage. EOF terminal index is `g.numTerminals`; the
    -- augmented action-table width is `g.numTerminals + 1`.
    let msgs := messages.getD (derivedErrorFormat s g.numTerminals)
    let diagnosticsStr := emitDiagnostics s msgs (g.numTerminals + 1) g.numTerminals startTy startCtor
      e.types.isEmpty (lexerModule.map fun m => (m.splitOn ".").getLastD m)
    -- Order: data arrays and their `buildDense` prefix, then the `fuse<p>` (read
    -- `gotoData`) and their dispatch, then `flat`/`table`, then the `fuseOK<p>`
    -- proofs (mention `flat`).
    let body := (if tablePrefix.isEmpty then [] else [tablePrefix]) ++
      [stackDefs, dataStr, fuseStr, fuseDispatch, tableTail, stackLawful, fuseProofs]
    return paras <|
      [header, valueTypeStr, vpAbbrev] ++ decodeStrs.toList ++ [semStr] ++ body ++
      [entry] ++ (if streamEntry.isEmpty then [] else [streamEntry]) ++
      [diagnosticsStr, "end " ++ moduleName, ""]

/-- Generate the parser backend, including grammar preparation. -/
def generate (s : Surface) (moduleName : String := "Generated") : IO (Except String String) := do
  match prepareGrammar s with
  | .error e => return .error e
  | .ok prepared => generateFrom s prepared moduleName

end Emit
