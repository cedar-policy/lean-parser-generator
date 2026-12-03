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
The offline lexer backend.

Given a `.lig` `%lexer { … }` block (parsed into `Frontend.LexerSpec`), this
renders an inspectable `FooLexer.lean` module: the tokenizer with its DFA tables
and validator certificate as literal data, the a-posteriori validation theorem
(`native_decide`), the maximal-munch soundness corollary, and a `tokenize` entry
point. The DFA and certificate are built here, at generation time, by ordinary
compiled code (`Lexer.DFA.build?WithVecs`) — the same place Pager construction runs
for the parser — so no elaboration-time macro is involved and the emitted source is
what a reader audits.

This mirrors the parser backends (`Emit/Codegen.lean`, `Emit/CodegenVerified.lean`):
untrusted construction + emission, with the emitted `native_decide` validation the
checked boundary (docs/DESIGN.md §9.7).
-/
public import LeanParserGenerator.Frontend.File
public import LeanParserGenerator.Lexer.Validator
public import LeanParserGenerator.Emit.Builder


@[expose] public section

namespace Emit

open Frontend Lexer

/-! ### String renderers for the compiled data

These produce Lean source text (not `Syntax`), mirroring the constructors so the
generated module reads like hand-written data. -/

/-- A `(lo, hi)` pair. -/
def rangeStr (r : Nat × Nat) : String := s!"({r.1}, {r.2})"

/-- A `CharClass` as source (ranges-only, per docs/DESIGN.md §9.7 step 0). -/
def charClassStr (k : CharClass) : String :=
  let elems := String.intercalate ", " (k.rs.map rangeStr)
  s!"(Lexer.CharClass.ranges {k.neg} [{elems}])"

/-- A `Regex` as source. -/
partial def regexStr : Regex → String
  | .never => "Lexer.Regex.never"
  | .epsilon => "Lexer.Regex.epsilon"
  | .cls k => s!"(Lexer.Regex.cls {charClassStr k})"
  | .cat a b => s!"(Lexer.Regex.cat {regexStr a} {regexStr b})"
  | .alt a b => s!"(Lexer.Regex.alt {regexStr a} {regexStr b})"
  | .star a => s!"(Lexer.Regex.star {regexStr a})"

/-- A `DTrans` as source. -/
def dtransStr (t : DTrans) : String :=
  s!"(Lexer.DTrans.mk {charClassStr t.cls} {t.target})"

/-- A `DState` as source. -/
def dstateStr (s : DState) : String :=
  let trans := String.intercalate ", " (s.trans.toList.map dtransStr)
  let accept := match s.accept with
    | none => "none"
    | some r => s!"(some {r})"
  s!"(Lexer.DState.mk #[{trans}] {accept})"

/-- A `DFA` as source. -/
def dfaStr (d : DFA) : String :=
  let states := String.intercalate ",\n    " (d.states.toList.map dstateStr)
  s!"(Lexer.DFA.mk #[\n    {states}])"

/-- A `LexCert` as source. -/
def certStr (vecs : Array (Array Regex)) : String :=
  let vs := vecs.toList.map fun vec =>
    let rs := String.intercalate ", " (vec.toList.map regexStr)
    s!"#[{rs}]"
  s!"(Lexer.LexCert.mk #[\n    {String.intercalate ",\n    " vs}])"

/-! ### Token type

In the generated regime the lexer module owns the token type: it is emitted from
the `%token` declarations (the single source of truth), and the parser modules
import this module for it (docs/DESIGN.md §8, §9). -/

/-- Render `inductive <tokenType>` from the `%token` declarations: valueless tokens
    are nullary, `%token <T> NAME` becomes `NAME : T → <tokenType>`. Derives the
    instances the parser codegen and runtime need. -/
def tokInductiveStr (tokTy : String) (tokens : Array TokenDecl) : String :=
  let ctors := tokens.toList.map fun t =>
    if t.hasVal then s!"  | {t.name} : {Builder.parenTy t.ty} → {tokTy}"
    else s!"  | {t.name}"
  s!"inductive {tokTy} where\n" ++
  String.intercalate "\n" ctors ++ "\n" ++
  s!"  deriving Repr, BEq, Inhabited, DecidableEq\n"

/-! ### Action closures -/

/-- Render a `LexerTrans` as a `Lexer.Trans` source term, resolving mode names to
    indices via `modeIdx`. -/
def transStr (modeIdx : String → Option Nat) : LexerTrans → Except String String
  | .stay => .ok "Lexer.Trans.stay"
  | .pop => .ok "Lexer.Trans.pop"
  | .push m =>
      match modeIdx m with
      | some i => .ok s!"(Lexer.Trans.push {i})"
      | none => .error s!"lexer rule enters unknown mode `{m}`"

/-- Render a rule's action closure `String → Lexer.Act Tok`. -/
def actionStr (tokTy : String) (modeIdx : String → Option Nat)
    (r : LexerRule) : Except String String := do
  let tr ← transStr modeIdx r.trans
  let body := match r.emit with
    | none => s!"(Lexer.Act.mk none {tr})"
    | some e => s!"(Lexer.Act.mk (some ({e})) {tr})"
  -- Bind the matched text if the rule uses it; otherwise ignore it.
  let binder := match r.binder with
    | some x => if r.emit.isSome then Builder.binderName x else "_"
    | none => "_"
  return s!"(fun ({binder} : String) => ({body} : Lexer.Act {tokTy}))"

/-- Render a rule's `Lexer.FastAct` entry. The token expression is the same text `actionStr`
    wraps, so `fastActs_agree` holds by unfolding. -/
def fastActStr (modeIdx : String → Option Nat) (r : LexerRule) : Except String String := do
  let tr ← transStr modeIdx r.trans
  match r.emit with
  | none => return s!"⟨false, {tr}, fun _ => default⟩"
  | some e =>
    let binder := (r.binder.map Builder.binderName).getD "_"
    return s!"⟨true, {tr}, fun ({binder} : String) => ({e})⟩"

/-! ### Per-rule proofs -/

/-- Whether a token expression is a constructor application of the token type, by its text:
    `Tok.NAME …` or `.NAME …`. -/
def isCtorExpr (tokTy e : String) : Bool :=
  let e := e.trimAscii.toString
  let e := if e.startsWith "(" then (e.drop 1).trimAscii.toString else e
  e.startsWith (tokTy ++ ".") || e.startsWith "."

/-- The leading identifier of a token expression (the helper it calls), if any. -/
def headIdent (e : String) : String :=
  let e := e.trimAscii.toString
  let e := if e.startsWith "(" then (e.drop 1).trimAscii.toString else e
  (e.takeWhile (fun c => c.isAlphanum || c == '_' || c == '.' || c == '\'')).toString

/-- The proof that a rule's `FastAct` never emits the end-of-input token `eofTok`:
    `f.emit = true → ∀ s, f.tok s ≠ eofTok`. A constructor application other than `eofTok`
    is distinct from it by `nofun`. A call to a helper is first unfolded and split on its
    branches, each of which must be a constructor application. If that fails, the proof
    rewrites with the helper and every `def` of `%lexerheader` (`helpers`), splits, and closes
    each branch with `simp_all`; this covers a helper that calls another header helper or
    branches on a `let`. -/
def noEofProof (tokTy : String) (helpers : List String) (r : LexerRule) : String :=
  match r.emit with
  | none => "(by intro h; cases h)"
  | some e =>
    if isCtorExpr tokTy e then "(fun _ _ => nofun)"
    else
      let h := headIdent e
      let names := ", ".intercalate (h :: helpers.filter (· != h))
      s!"(fun _ _ h => by first | (dsimp only at h; unfold {h} at h; (repeat' split at h) <;> contradiction) | (dsimp only at h; set_option linter.unusedSimpArgs false in simp [{names}] at h; (repeat' split at h) <;> simp_all))"

/-- Whether every rule of a single-mode lexer stays in its mode. -/
def singleModeStay (spec : LexerSpec) : Bool :=
  spec.modes.size == 1 && spec.modes.all fun m => m.rules.all fun r =>
    match r.trans with
    | .stay => true
    | _ => false

/-- The end-of-input token constructor, when the grammar declares a valueless `%eof` token. -/
def eofCtor (surface : Surface) : Option String :=
  if surface.eof.isEmpty then none
  else match surface.tokens.find? (·.name == surface.eof) with
    | some t => if t.hasVal then none else some s!"{surface.tokenType}.{surface.eof}"
    | none => none

/-- Whether a lexer `eof` action is the constructor `ctor` of the token type: `Tok.EOF`
    or `.EOF`, possibly in parentheses. -/
def isEofAction (tokTy ctor action : String) : Bool :=
  let rec strip (fuel : Nat) (e : String) : String :=
    let e := e.trimAscii.toString
    match fuel with
    | 0 => e
    | fuel + 1 =>
      if e.startsWith "(" && e.endsWith ")" then strip fuel ((e.drop 1).dropEnd 1).toString else e
  let e := strip 8 action
  e == s!"{tokTy}.{ctor}" || e == s!".{ctor}"

/-- The end-of-input token constructor, when the grammar declares a valueless `%eof` token
    and the `eof` rule of the `%lexer` block emits it. Then the lexer emits it exactly once,
    as its last token (`lexes_eof_last`). -/
def eofLastCtor (surface : Surface) : Option String :=
  match eofCtor surface, surface.lexer.bind (·.eof) with
  | some c, some action => if isEofAction surface.tokenType surface.eof action then some c else none
  | _, _ => none

/-! ### Module assembly -/

/-- Generate the `FooLexer.lean` source from a `.lig` surface with a `%lexer`
    block. `moduleName` is used only for the leading comment. Fails if the surface
    has no lexer, if DFA construction runs out of fuel, or if a rule enters an
    unknown mode. -/
def generateLexerFrom (surface : Surface) (moduleName : String) :
    Except String String := do
  let some spec := surface.lexer
    | .error "no `%lexer` block in the grammar; nothing to generate"
  let tokTy := surface.tokenType
  let modeNames := spec.modes.map (·.name)
  let modeIdx : String → Option Nat := fun s => modeNames.findIdx? (· == s)
  -- Build each mode's DFA + certificate now (generation time).
  let mut modeData : Array (LexerMode × DFA × Array (Array Regex)) := #[]
  for mode in spec.modes do
    let regexes := mode.rules.map (·.regex)
    match DFA.build?WithVecs regexes with
    | some (dfa, vecs) => modeData := modeData.push (mode, dfa, vecs)
    | none => .error s!"DFA construction for mode `{mode.name}` ran out of fuel"
  -- Render the tokenizer (rule regexes + action closures), per mode.
  let mut modeStrs : Array String := #[]
  for mode in spec.modes do
    let mut ruleStrs : Array String := #[]
    for r in mode.rules do
      let act ← actionStr tokTy modeIdx r
      ruleStrs := ruleStrs.push
        s!"    {surface.locComment r.span}(Lexer.Rule.mk {regexStr r.regex} {act})"
    modeStrs := modeStrs.push ("[\n" ++ String.intercalate ",\n" ruleStrs.toList ++ "]")
  let mut fastStrs : Array String := #[]
  for mode in spec.modes do
    let mut entries : Array String := #[]
    for r in mode.rules do
      entries := entries.push ("    " ++ surface.locComment r.span ++ (← fastActStr modeIdx r))
    fastStrs := fastStrs.push ("  #[\n" ++ String.intercalate ",\n" entries.toList ++ "]")
  let fastActsVal := "#[\n" ++ String.intercalate ",\n" fastStrs.toList ++ "]"
  -- One `Lexer.Forall₂.cons` per rule inside one per mode.
  let agreeTerm := spec.modes.foldr (init := "Lexer.Forall₂.nil") fun mode accM =>
    let inner := mode.rules.foldr (init := "Lexer.Forall₂.nil") fun _ acc =>
      s!"(Lexer.Forall₂.cons (fun _ => rfl) {acc})"
    s!"(Lexer.Forall₂.cons\n    {inner}\n    {accM})"
  let eofStr := match spec.eof with
    | none => "none"
    | some e => s!"(some ({e}))"
  let tokenizerVal :=
    "{ modes := #[\n" ++ String.intercalate ",\n" modeStrs.toList ++ "]\n" ++
    s!"  , start := 0\n  , eofToken := {eofStr} }"
  let mut proofBlocks : Array String := #[]
  for h : m in [0:modeData.size] do
    let (mode, dfa, vecs) := modeData[m]
    let rulesStr := String.intercalate ", " (mode.rules.toList.map (fun r => regexStr r.regex))
    let block :=
      s!"def {moduleName}.rules{m} : Array Lexer.Regex := #[{rulesStr}]\n\n" ++
      s!"def {moduleName}.dfa{m} : Lexer.DFA :=\n  {dfaStr dfa}\n\n" ++
      s!"def {moduleName}.cert{m} : Lexer.LexCert :=\n  {certStr vecs}\n\n"
    let proofs :=
      s!"theorem {moduleName}.validated{m} :\n" ++
      s!"    Lexer.validate {moduleName}.rules{m} {moduleName}.dfa{m} {moduleName}.cert{m} = true := by\n" ++
      s!"  native_decide\n\n" ++
      s!"theorem {moduleName}.scanSound{m} (cs : List Char) :\n" ++
      s!"    Lexer.DFA.scan {moduleName}.dfa{m} cs = Lexer.fusedScan {moduleName}.rules{m} cs 0 none :=\n" ++
      s!"  Lexer.scan_sound {moduleName}.validated{m} cs\n\n"
    proofBlocks := proofBlocks.push (block ++ proofs)
  let header := surface.header
  let dfaRefs := String.intercalate ", " ((List.range modeData.size).map (fun m => s!"{moduleName}.dfa{m}"))
  let flatRefs := String.intercalate ", "
    ((List.range modeData.size).map (fun m => s!"Lexer.DFA.flatOfDFA {moduleName}.dfa{m}"))
  let textDepRefs := String.intercalate ", " (spec.modes.toList.map (fun mode =>
    let flags := mode.rules.toList.map (fun r =>
      if r.binder.isSome && r.emit.isSome then "true" else "false")
    "#[" ++ String.intercalate ", " flags ++ "]"))
  -- Per-mode a-posteriori validation of the flat tables against the DFAs, so
  -- `tokenizeFlatStr` (the emitted `tokenize`) is provably equal to the spec
  -- `tokenize`. Discharged by `native_decide` like the derivative-vector validator.
  let flatProofs := String.intercalate "" ((List.range modeData.size).map (fun m =>
    s!"theorem {moduleName}.flatValidated{m} :\n" ++
    s!"    Lexer.flatValidate ({moduleName}.cflat.flats.getD {m} default)\n" ++
    s!"      ({moduleName}.cflat.base.dfas.getD {m} default) = true := by native_decide\n\n"))
  let lexerHeaderBlock := if surface.lexerHeader.isEmpty then "" else surface.lexerHeader ++ "\n\n"
  -- Full-Unicode agreement of the byte tables with the flat tables, in every mode, and from it
  -- `lexPos` = `tokenize` (docs/DESIGN.md §13).
  let posAgree :=
    s!"theorem {moduleName}.byteUnicodeValidated : Lexer.byteValidAll {moduleName}.cbyte = true := by\n" ++
    s!"  native_decide\n\n" ++
    s!"/-- The positioned byte lexer `lexPos` and `tokenize` succeed on the same inputs with the\n" ++
    s!"    same tokens and spans (`Lexer.posLexerAgrees_of_byteValidAll`). -/\n" ++
    s!"theorem {moduleName}.posLexerAgrees : Lexer.PosLexerAgrees {moduleName}.cbyte {moduleName}.tokenize := by\n" ++
    s!"  intro s\n" ++
    s!"  rw [{moduleName}.tokenize_eq_flat]\n" ++
    s!"  exact Lexer.posLexerAgrees_of_byteValidAll {moduleName}.cbyte {moduleName}.byteUnicodeValidated s\n\n" ++
    s!"/-- `tokenizeByte` succeeds exactly when `tokenize` does, with its token values. -/\n" ++
    s!"theorem {moduleName}.tokenizeByte_toOption (s : String) :\n" ++
    s!"    ({moduleName}.tokenizeByte s).toOption = ({moduleName}.tokenize s).toOption.map (List.map (·.val)) :=\n" ++
    s!"  Lexer.tokenizeByte_toOption {moduleName}.cbyte {moduleName}.posLexerAgrees s\n\n"
  -- No rule emits the end-of-input token: one proof per rule.
  let helpers := Builder.headerDefs surface.lexerHeader
  let noEof := match eofCtor surface with
    | none => ""
    | some eofTok =>
      let chain := spec.modes.foldr (init := "Lexer.AllL.nil") fun mode accM =>
        let inner := mode.rules.foldr (init := "Lexer.AllL.nil") fun r acc =>
          s!"(Lexer.AllL.cons {noEofProof tokTy helpers r} {acc})"
        s!"(Lexer.AllL.cons\n    {inner}\n    {accM})"
      s!"/-- No rule emits the end-of-input token `{eofTok}`. -/\n" ++
      s!"theorem {moduleName}.noEofEmit :\n" ++
      s!"    ∀ m r, ({moduleName}.fastActs.get m r).emit = true → ∀ s, ({moduleName}.fastActs.get m r).tok s ≠ {eofTok} :=\n" ++
      s!"  Lexer.FastActs.get_of_allL {moduleName}.fastActs\n" ++
      s!"    (fun f => f.emit = true → ∀ s, f.tok s ≠ {eofTok}) (by intro h; cases h)\n" ++
      s!"    {chain}\n\n"
  -- Maximal-munch soundness of `tokenize`, for one mode whose rules all stay.
  let soundBlock := if !singleModeStay spec then "" else
    let mode := spec.modes[0]!
    let stayChain := mode.rules.foldr (init := "Lexer.AllL.nil") fun _ acc =>
      s!"(Lexer.AllL.cons rfl {acc})"
    let textChain := mode.rules.foldr (init := "Lexer.Forall₂.nil") fun r acc =>
      let pf := if r.binder.isSome && r.emit.isSome then "nofun" else "(fun _ _ => rfl)"
      s!"(Lexer.Forall₂.cons {pf} {acc})"
    s!"theorem {moduleName}.stay0 : ∀ r, ({moduleName}.fastActs.get 0 r).trans = Lexer.Trans.stay :=\n" ++
    s!"  Lexer.FastActs.get_of_allL {moduleName}.fastActs (fun f => f.trans = Lexer.Trans.stay) rfl\n" ++
    s!"    (Lexer.AllL.cons {stayChain} Lexer.AllL.nil) 0\n\n" ++
    s!"theorem {moduleName}.textIndep0 : ∀ r, {moduleName}.cflat.needsText 0 r = false →\n" ++
    s!"    ∀ s, ({moduleName}.fastActs.get 0 r).toAct s = ({moduleName}.fastActs.get 0 r).toAct \"\" :=\n" ++
    s!"  Lexer.FastActs.textIndep_of_forall₂ {moduleName}.fastActs ({moduleName}.cflat.textDep.getD 0 #[]) 0\n" ++
    s!"    {textChain}\n\n" ++
    s!"/-- If `tokenize` succeeds with `ts`, the input has a maximal-munch tokenization\n" ++
    s!"    (`Lexer.Tokenization`), and the spec tokenizer `Lexer.tokenize` returns the token values\n" ++
    s!"    of `ts`. -/\n" ++
    s!"theorem {moduleName}.tokenize_sound \{input : String} \{ts : List (Runtime.Positioned {tokTy})}\n" ++
    s!"    (h : {moduleName}.tokenize input = .ok ts) :\n" ++
    s!"    Lexer.Tokenization {moduleName}.rules0 input.toList ∧\n" ++
    s!"      Lexer.tokenize {moduleName}.lexer input = .ok (ts.map (·.val)) :=\n" ++
    s!"  Lexer.tokenizeFlatStrPos_sound {moduleName}.cflat {moduleName}.fastActs {moduleName}.fastActs_agree\n" ++
    s!"    {moduleName}.validated0 rfl {moduleName}.flatValidated0 (by decide) {moduleName}.stay0\n" ++
    s!"    {moduleName}.textIndep0 (by rw [← {moduleName}.tokenize_eq_flat]; exact h)\n\n" ++
    s!"/-- **Completeness.** A maximal-munch `Lexer.Lexing` of the input makes `tokenize` succeed,\n" ++
    s!"    and the token values are the tokens of its steps. -/\n" ++
    s!"theorem {moduleName}.tokenize_complete \{input : String} \{steps : List (Nat × Nat)}\n" ++
    s!"    (h : Lexer.Lexing {moduleName}.rules0 input.toList steps) :\n" ++
    s!"    ∃ ts, {moduleName}.tokenize input = .ok ts ∧\n" ++
    s!"      ts.map (·.val) = Lexer.lexingTokens {moduleName}.lexer {moduleName}.lexer.start input.toList steps := by\n" ++
    s!"  rw [{moduleName}.tokenize_eq_flat]\n" ++
    s!"  exact Lexer.tokenizeFlatStrPos_complete {moduleName}.cflat {moduleName}.fastActs {moduleName}.fastActs_agree\n" ++
    s!"    {moduleName}.validated0 rfl {moduleName}.flatValidated0 (by decide) {moduleName}.stay0\n" ++
    s!"    {moduleName}.textIndep0 h\n\n" ++
    s!"/-- The positioned maximal-munch tokenization of `s` by this lexer (`Lexer.PosLexing`): each\n" ++
    s!"    token's span delimits its lexeme, and skip rules consume the bytes between tokens. -/\n" ++
    s!"abbrev {moduleName}.Lexes (s : String) (ts : List (Runtime.Positioned {tokTy})) : Prop :=\n" ++
    s!"  Lexer.PosLexing {moduleName}.rules0 (Lexer.modeAct {moduleName}.lexer {moduleName}.lexer.start)\n" ++
    s!"    {moduleName}.lexer.eofToken s s.startPos ts\n\n" ++
    s!"/-- `tokenize` computes the positioned tokenization. -/\n" ++
    s!"theorem {moduleName}.tokenize_iff_lexes (s : String) (ts : List (Runtime.Positioned {tokTy})) :\n" ++
    s!"    {moduleName}.tokenize s = .ok ts ↔ {moduleName}.Lexes s ts := by\n" ++
    s!"  rw [{moduleName}.tokenize_eq_flat]\n" ++
    s!"  exact Lexer.tokenizeFlatStrPos_iff_posLexing' {moduleName}.cflat {moduleName}.fastActs\n" ++
    s!"    {moduleName}.fastActs_agree {moduleName}.validated0 rfl {moduleName}.flatValidated0 (by decide)\n" ++
    s!"    {moduleName}.stay0 {moduleName}.textIndep0 s ts\n\n" ++
    s!"/-- The byte lexer `lexPos` computes the positioned tokenization. -/\n" ++
    s!"theorem {moduleName}.lexPos_iff_lexes (s : String) (ts : List (Runtime.Positioned {tokTy})) :\n" ++
    s!"    Lexer.lexPos {moduleName}.cbyte s = .ok ts ↔ {moduleName}.Lexes s ts :=\n" ++
    s!"  (Lexer.lexPos_ok_iff {moduleName}.posLexerAgrees s ts).trans ({moduleName}.tokenize_iff_lexes s ts)\n\n" ++
    s!"/-- The positioned tokenization of a string is unique. -/\n" ++
    s!"theorem {moduleName}.lexes_unique \{s : String} \{ts₁ ts₂ : List (Runtime.Positioned {tokTy})}\n" ++
    s!"    (h₁ : {moduleName}.Lexes s ts₁) (h₂ : {moduleName}.Lexes s ts₂) : ts₁ = ts₂ :=\n" ++
    s!"  Lexer.PosLexing.unique h₁ h₂\n\n" ++
    (match eofLastCtor surface with
    | none => ""
    | some eofTok =>
      s!"/-- **The end-of-input token is last.** The positioned tokenization of `s` ends with\n" ++
      s!"    `{eofTok}` at the end of `s`, and no other token is `{eofTok}` (`noEofEmit`). -/\n" ++
      s!"theorem {moduleName}.lexes_eof_last \{s : String} \{ts : List (Runtime.Positioned {tokTy})}\n" ++
      s!"    (h : {moduleName}.Lexes s ts) :\n" ++
      s!"    ∃ ts0, ts = ts0 ++ [⟨{eofTok}, Runtime.Span.point s.endPos.offset⟩] ∧\n" ++
      s!"      ∀ t ∈ ts0, t.val ≠ {eofTok} :=\n" ++
      s!"  Lexer.PosLexing.eof_last (eof := {eofTok}) (fun t => t ≠ {eofTok})\n" ++
      s!"    (Lexer.modeAct_emit_of_agrees {moduleName}.lexer {moduleName}.fastActs {moduleName}.fastActs_agree\n" ++
      s!"      _ {moduleName}.noEofEmit _) h\n\n")
  let out :=
    s!"module\n" ++
    s!"-- Generated by LeanParserGenerator from the `%lexer` block of {surface.sourcePath?.getD "a .lig grammar"}. DO NOT EDIT.\n" ++
    s!"-- Module: {moduleName}\n" ++
    "public import LeanParserGenerator.Lexer.Engine\n" ++
    "public import LeanParserGenerator.Lexer.Validator\n" ++
    "public import LeanParserGenerator.Lexer.StringScan\n" ++
    "public import LeanParserGenerator.Lexer.FlatTokenize\n" ++
    "public import LeanParserGenerator.Lexer.ByteTokenize\n" ++
    "public import LeanParserGenerator.Lexer.ByteValidator\n" ++
    "public import LeanParserGenerator.Lexer.DFA\n" ++
    "public import LeanParserGenerator.Lexer.ByteScan\n" ++
    "public import LeanParserGenerator.Lexer.FastAct\n" ++
    "public import LeanParserGenerator.Lexer.ByteAgree\n" ++
    "public import LeanParserGenerator.Lexer.LexerSound\n" ++
    "public import LeanParserGenerator.Lexer.Lexing\n" ++
    -- `native_decide` evaluates the DFA/flat/byte tables and the validators at the
    -- meta phase, so the modules it reduces are also `meta`-imported. The plain
    -- `public import`s above keep them available to the ordinary `cflat`/`cbyte`
    -- definitions (module system: a module used in both phases is imported twice).
    "meta import LeanParserGenerator.Lexer.Validator\n" ++
    "meta import LeanParserGenerator.Lexer.ByteTokenize\n" ++
    "meta import LeanParserGenerator.Lexer.ByteValidator\n" ++
    "meta import LeanParserGenerator.Lexer.DFA\n" ++
    "meta import LeanParserGenerator.Lexer.ByteScan\n" ++
    "meta import LeanParserGenerator.Lexer.FlatTokenize\n" ++
    "meta import LeanParserGenerator.Lexer.ByteAgree\n\n" ++
    Builder.publicizeImports header ++ "\n\n" ++
    -- Without auto-bound implicits, an unknown name in a type (for example in a
    -- `%token <T>` declaration) is reported as an unknown identifier.
    "set_option autoImplicit false\n" ++
    -- Large lexers (many-rule lexers) need a raised heartbeat/recursion budget for
    -- the `native_decide` validations and the big literal certificate to elaborate.
    -- Emitting these unconditionally is harmless for small lexers and removes the
    -- previously hand-added set_options that regeneration used to drop.
    "set_option maxHeartbeats 4000000\n" ++
    "set_option maxRecDepth 1000000\n" ++
    -- A lexer action may leave an `as` binding unused.
    "set_option linter.unusedVariables false\n\n" ++
    -- The lexer's public API is the token type and `tokenize`/`tokenizeByte`. The
    -- DFA/flat/byte tables and validator certificates are implementation detail;
    -- `public section` (not `@[expose]`) keeps their bodies in the private scope.
    -- The lexer's own `native_decide` validations reduce them via the `meta`
    -- imports above; downstream consumers use only the public API (module system).
    "public section\n\n" ++
    -- The lexer module owns the token type (generated from `%token`).
    tokInductiveStr tokTy surface.tokens ++ "\n" ++
    -- Lexer-only helpers (keyword folding, string stripping, …).
    lexerHeaderBlock ++
    String.intercalate "" proofBlocks.toList ++
    s!"def {moduleName}.tokenizer : Lexer.Tokenizer {tokTy} :=\n  {tokenizerVal}\n\n" ++
    s!"def {moduleName}.lexer : Lexer.Compiled {tokTy} :=\n" ++
    s!"  \{ dfas := #[{dfaRefs}]\n" ++
    s!"  , acts := ({moduleName}.tokenizer).modes.map (fun rules => (rules.map (·.act)).toArray)\n" ++
    s!"  , start := ({moduleName}.tokenizer).start\n" ++
    s!"  , eofToken := ({moduleName}.tokenizer).eofToken }\n\n" ++
    s!"def {moduleName}.cflat : Lexer.CompiledFlat {tokTy} :=\n" ++
    s!"  \{ base := {moduleName}.lexer\n" ++
    s!"  , flats := #[{flatRefs}]\n" ++
    s!"  , textDep := #[{textDepRefs}] }\n\n" ++
    flatProofs ++
    s!"def {moduleName}.fastActs : Lexer.FastActs {tokTy} :=\n{fastActsVal}\n\n" ++
    s!"theorem {moduleName}.fastActs_agree :\n" ++
    s!"    Lexer.FastActs.Agrees {moduleName}.fastActs {moduleName}.cflat.base.acts :=\n" ++
    s!"  Lexer.FastActs.agrees_of_rules {moduleName}.tokenizer.modes {moduleName}.fastActs\n" ++
    s!"    {agreeTerm}\n\n" ++
    s!"def {moduleName}.tokenize (input : String) : Except Lexer.LexError (List (Runtime.Positioned {tokTy})) :=\n" ++
    s!"  Lexer.tokenizeFlatStrPosF {moduleName}.cflat {moduleName}.fastActs input\n\n" ++
    s!"theorem {moduleName}.tokenize_eq_flat (input : String) :\n" ++
    s!"    {moduleName}.tokenize input = Lexer.tokenizeFlatStrPos {moduleName}.cflat input :=\n" ++
    s!"  Lexer.tokenizeFlatStrPosF_eq _ _ {moduleName}.fastActs_agree input\n\n" ++
    s!"def {moduleName}.tokenizeBare (input : String) : Except Lexer.LexError (List {tokTy}) :=\n" ++
    s!"  Lexer.tokenizeFlatStr {moduleName}.cflat input\n\n" ++
    s!"def {moduleName}.cbyte : Lexer.CompiledByte {tokTy} :=\n" ++
    s!"  Lexer.CompiledByte.ofFlat {moduleName}.cflat\n\n" ++
    s!"theorem {moduleName}.fastActs_agree_byte :\n" ++
    s!"    Lexer.FastActs.Agrees {moduleName}.fastActs {moduleName}.cbyte.flat.base.acts :=\n" ++
    s!"  {moduleName}.fastActs_agree\n\n" ++
    s!"def {moduleName}.tokenizeByte (input : String) : Except Lexer.LexError (List {tokTy}) :=\n" ++
    s!"  Lexer.tokenizeByte {moduleName}.cbyte input\n\n" ++
    ((posAgree ++ noEof ++ soundBlock).dropEnd 1).toString
  return out

end Emit
