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

/-!
# Menhir-style parameterized-rule macros

The `.lig` surface allows a handful of built-in parameterized rules, written as
`macro(arg, …)` in any right-hand-side symbol position:

* `list(X)`                          — zero or more `X`, producing `Array <ty X>`
* `nonempty_list(X)`                 — one or more `X`, producing `Array <ty X>`
* `separated_list(sep, X)`           — zero or more `X` separated by terminal `sep`
* `separated_nonempty_list(sep, X)`  — one or more, separated by `sep`
* `separated_list_trailing(sep, X)`  — zero or more `X` separated by `sep`, with an
                                       optional trailing `sep` (BNFC's `separator`)
* `option(X)`                        — zero or one `X`, producing `Option <ty X>`

The list rules are left-recursive and push onto an `Array` (a `Vec` in Rust), so the LR
stack does not grow with the length of a list. `separated_list(sep, X)` is `ε` or
`separated_nonempty_list(sep, X)`, which it adds as a second rule.
`separated_list_trailing(sep, X)` is `P` or `P X`, where `P` is zero or more `X sep`; `P`
is a second rule, `separated_list_trailing_prefix(sep, X)`, which cannot be written in a
grammar.

They are pure sugar: `expandMacros` rewrites each distinct application into a fresh
concrete nonterminal with ordinary alternatives, then replaces the invocation with
that nonterminal's name. Nothing downstream (IR, Pager, the proofs) sees macros, so
this does not change the trust boundary — it only makes list-heavy grammars (e.g. a
grammar that would hand-write ~30 `*_list` nonterminals) readable.

The element type is taken from the referenced rule's declared `::` type, or from the
token's payload type. `separated_*` takes the separator as its first argument. It is
usually a terminal without a value; if it carries a value, the value is dropped, so the
separator never affects the result type.
-/


@[expose] public section

namespace Frontend.Macros

open Frontend

/-- A parsed macro application `name(arg0, arg1, …)`. -/
structure App where
  name : String
  args : Array String
  deriving Repr, Inhabited

/-- Split `s` at top-level commas (respecting nested parentheses). -/
def splitArgs (s : String) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut depth := 0
  let mut cur := ""
  for ch in s.toList do
    if ch == '(' then depth := depth + 1; cur := cur.push ch
    else if ch == ')' then depth := depth - 1; cur := cur.push ch
    else if ch == ',' && depth == 0 then out := out.push cur.trimAscii.toString; cur := ""
    else cur := cur.push ch
  let last := cur.trimAscii.toString
  if last.length > 0 then out := out.push last
  return out

/-- Parse `sym` as a macro application `name(args)`, if it has that shape. -/
def parseApp? (sym : String) : Option App := Id.run do
  let cs := sym.toList
  if cs.isEmpty || cs.getLast! != ')' then return none
  -- find the first '('
  let mut i := 0
  let mut found := false
  for c in cs do
    if c == '(' then found := true; break
    i := i + 1
  if !found then return none
  let name := (String.ofList (cs.take i)).trimAscii.toString
  let inner := String.ofList (cs.drop (i + 1) |>.dropLast)  -- between first '(' and last ')'
  if name.isEmpty then return none
  return some { name := name, args := splitArgs inner }

/-- The macros a grammar can use. -/
def macroNames : List String :=
  ["list", "nonempty_list", "option", "separated_list", "separated_nonempty_list",
   "separated_list_trailing"]

/-- The set of recognized macro names. -/
def isMacroName (n : String) : Bool := macroNames.contains n

/-- The parameters of each macro, for the message about a wrong number of arguments. -/
def macroParams (n : String) : List String :=
  if n == "list" || n == "nonempty_list" || n == "option" then ["X"] else ["sep", "X"]

/-- A filesystem/identifier-safe mangling of an application into a fresh
    nonterminal name: `list(brace)` ⇒ `list_brace`, `separated_list(COMMA, expr)`
    ⇒ `separated_list_COMMA_expr`. -/
def mangle (sym : String) : String :=
  (sym.toList.map (fun c => if c == '(' || c == ',' || c == ' ' then '_'
                            else if c == ')' then ' ' else c)
    |> String.ofList).trimAscii.toString.replace " " "" |>.replace "__" "_"

/-- Look up an element's declared Lean type by name: a nonterminal rule's `::` type,
    or a terminal token's payload type (`Unit` for a valueless token). -/
def tyOf (s : Surface) (nm : String) : Option String :=
  match s.rules.find? (·.lhs == nm) with
  | some r => some r.ty
  | none =>
    match s.tokens.find? (·.name == nm) with
    | some t => some (if t.hasVal then t.ty else "Unit")
    | none => none

/-- The application a macro's expansion refers to, which is expanded too:
    `separated_list(sep, X)` uses `separated_nonempty_list(sep, X)`, and
    `separated_list_trailing(sep, X)` uses the internal
    `separated_list_trailing_prefix(sep, X)` (zero or more `X sep`). -/
def helperOf? (app : App) : Option String :=
  match app.name, app.args.toList with
  | "separated_list", [sep, x] => some s!"separated_nonempty_list({sep}, {x})"
  | "separated_list_trailing", [sep, x] => some s!"separated_list_trailing_prefix({sep}, {x})"
  | _, _ => none

/-- Build the alternatives for a macro application, given the mangled self name and
    resolved element type. Returns the rule type and its alternatives, or an error.
    Lists are left-recursive (`xs x`) and push onto an `Array`. -/
def synth (self : String) (app : App) (elemTy : String) (span : Span := Span.dummy)
    : Except String (String × Array Alt) := do
  -- The elements and actions of the new rule carry the span of the application, so a
  -- diagnostic about them points at the place where the macro is used.
  let mk (elems : Array (Option String × String)) (action : String) : Alt :=
    { elems := elems.map (fun (b, sy) => { binder := b, sym := sy, span := span }),
      action := action, actionSpan := span }
  match app.name, app.args.toList with
  | "list", [x] =>
    .ok (s!"Array ({elemTy})", #[
      mk #[] "#[]",
      mk #[(some "xs", self), (some "x", x)] "xs.push x"])
  | "nonempty_list", [x] =>
    .ok (s!"Array ({elemTy})", #[
      mk #[(some "x", x)] "(Array.emptyWithCapacity 4).push x",
      mk #[(some "xs", self), (some "x", x)] "xs.push x"])
  | "option", [x] =>
    .ok (s!"Option ({elemTy})", #[
      mk #[] "none",
      mk #[(some "x", x)] "some x"])
  | "separated_nonempty_list", [sep, x] =>
    .ok (s!"Array ({elemTy})", #[
      mk #[(some "x", x)] "(Array.emptyWithCapacity 4).push x",
      mk #[(some "xs", self), (none, sep), (some "x", x)] "xs.push x"])
  | "separated_list", [_, _] =>
    match helperOf? app with
    | some h =>
      .ok (s!"Array ({elemTy})", #[
        mk #[] "#[]",
        mk #[(some "xs", mangle h)] "xs"])
    | none => .error s!"unsupported macro application `separated_list` in `{self}`"
  | "separated_list_trailing", [_, x] =>
    match helperOf? app with
    | some h =>
      .ok (s!"Array ({elemTy})", #[
        mk #[(some "xs", mangle h)] "xs",
        mk #[(some "xs", mangle h), (some "x", x)] "xs.push x"])
    | none => .error s!"unsupported macro application `separated_list_trailing` in `{self}`"
  | "separated_list_trailing_prefix", [sep, x] =>
    .ok (s!"Array ({elemTy})", #[
      mk #[] "#[]",
      mk #[(some "xs", self), (some "x", x), (none, sep)] "xs.push x"])
  | n, args =>
    if isMacroName n then
      let ps := macroParams n
      .error s!"`{n}` takes {ps.length} argument{if ps.length == 1 then "" else "s"} ({", ".intercalate ps}), got {args.length}"
    else .error s!"unsupported macro application `{n}` in `{self}`"

/-- The Rust type of a token's payload, for the Rust defaults of macro rules. -/
def tokenRustTy (ty : String) : Option String :=
  match ty.trimAscii.toString with
  | "String" => some "&'a str"
  | "Nat" => some "u64"
  | "Int" => some "i64"
  | "Bool" => some "bool"
  | "Char" => some "char"
  | "Unit" => some "()"
  | _ => none

/-- The Rust type of a macro element: the `!!rust{type}` of the rule it names, a token's
    payload type, or the type of a nested macro application. -/
partial def rustOfElem (s : Surface) (arg : String) : Option String :=
  match parseApp? arg with
  | some inner =>
    if isMacroName inner.name then
      (rustOfElem s inner.args.back!).map fun r =>
        if inner.name == "option" then s!"Option<{r}>" else s!"Vec<{r}>"
    else none
  | none =>
    match s.rules.find? (·.lhs == arg) with
    | some r => r.rustTy.map (·.trimAscii.toString)
    | none => (s.tokens.find? (·.name == arg)).bind fun t =>
        tokenRustTy (if t.hasVal then t.ty else "Unit")

/-- The Rust type and actions of a macro rule, matching the alternatives of `synth`. Lists
    are `Vec`s: the expansion is left-recursive (`xs x`), and `push` is amortized O(1). -/
def synthRust (app : App) (elemRust : String) : Option (String × Array String) :=
  let push := "{ let mut xs = xs; xs.push(x); xs }"
  let one := "{ let mut xs = Vec::with_capacity(4); xs.push(x); xs }"
  match app.name, app.args.toList with
  | "list", [_] => some (s!"Vec<{elemRust}>", #["Vec::new()", push])
  | "nonempty_list", [_] => some (s!"Vec<{elemRust}>", #[one, push])
  | "option", [_] => some (s!"Option<{elemRust}>", #["None", "Some(x)"])
  | "separated_nonempty_list", [_, _] => some (s!"Vec<{elemRust}>", #[one, push])
  | "separated_list", [_, _] => some (s!"Vec<{elemRust}>", #["Vec::new()", "xs"])
  | "separated_list_trailing", [_, _] => some (s!"Vec<{elemRust}>", #["xs", push])
  | "separated_list_trailing_prefix", [_, _] => some (s!"Vec<{elemRust}>", #["Vec::new()", push])
  | _, _ => none

/-- Expand all parameterized-rule applications in a surface grammar into concrete
    nonterminals. Idempotent on macro-free grammars. -/
def expandMacros (s : Surface) : Except String Surface := do
  -- 1. Collect every distinct macro application appearing in any rule element, keyed by
  --    its mangled name (`list(x)` and `list( x )` are one rule), plus the helper rules
  --    that some expansions refer to (`separated_list` uses `separated_nonempty_list`).
  let mut apps : Array (String × App × Span) := #[]   -- (originalSym, parsed, first use)
  for r in s.rules do
    for a in r.alts do
      for e in a.elems do
        if let some app := parseApp? e.sym then
          if isMacroName app.name && !(apps.any (mangle ·.1 == mangle e.sym)) then
            apps := apps.push (e.sym, app, e.span)
            if let some h := helperOf? app then
              if !(apps.any (mangle ·.1 == mangle h)) then
                if let some happ := parseApp? h then apps := apps.push (h, happ, e.span)
  if apps.isEmpty then return s
  -- 2. Synthesize a fresh rule for each application. Errors carry the byte offset of
  --    the first use, as `… at byte N`.
  let mut newRules : Array Rule := #[]
  for (orig, app, span) in apps do
    let at_ := s!" at byte {span.startPos.byteIdx}"
    let withPos {α} (r : Except String α) : Except String α :=
      match r with
      | .error e => .error (e ++ at_)
      | .ok v => .ok v
    let ps := macroParams app.name
    -- `separated_list_trailing_prefix` is internal and always has two arguments.
    if isMacroName app.name && app.args.size != ps.length then
      throw s!"`{app.name}` takes {ps.length} argument{if ps.length == 1 then "" else "s"} ({", ".intercalate ps}), got {app.args.size}{at_}"
    -- The arguments are single symbols. A macro call inside a macro call is not expanded.
    for arg in app.args do
      if let some inner := parseApp? arg then
        if isMacroName inner.name then
          throw s!"the argument `{arg}` of `{app.name}` is another macro call. The arguments of a macro must each be a token or a nonterminal. Define a rule for `{arg}`, for example `x :: T | v={arg} \{ v }`, and write `x` here{at_}"
    let self := mangle orig
    -- the element is the LAST argument for list/option, the last for separated_* too
    let elemArg := app.args.back!
    -- element type: the referenced rule's declared type, or the token's payload type.
    let notDeclared (arg : String) : String :=
      let hint := if arg.any (· == ' ') then " (macro arguments are separated by `,`)" else ""
      s!"macro argument `{arg}` in `{orig}` is neither a declared token nor a nonterminal{hint}"
    -- The separator too must be a declared symbol.
    for arg in app.args.pop do
      if (parseApp? arg).isNone && (tyOf s arg).isNone then throw (notDeclared arg ++ at_)
    let elemTy ← withPos <|
      match tyOf s elemArg with
      | some t => .ok t
      | none => .error (notDeclared elemArg)
    let (ruleTy, alts) ← withPos (synth self app elemTy span)
    -- With Rust actions in the grammar, a macro rule gets a Rust counterpart too.
    let rust? := if s.rules.any (·.rustTy.isSome) then
        (rustOfElem s elemArg).bind (synthRust app)
      else none
    let rule : Rule :=
      match rust? with
      | some (rty, acts) =>
        let withRust := (alts.zip acts).map (fun (a, act) => { a with rustAction := some act })
        { lhs := self, ty := ruleTy, alts := withRust, rustTy := some rty, span := span }
      | none => { lhs := self, ty := ruleTy, alts := alts, span := span }
    newRules := newRules.push rule
  -- 3. Rewrite invocations to the mangled names throughout all rule elements.
  let rewriteElem := fun (e : Elem) =>
    if (parseApp? e.sym).isSome && isMacroName ((parseApp? e.sym).get!).name
    then { e with sym := mangle e.sym } else e
  let rewriteAlt := fun (a : Alt) => { a with elems := a.elems.map rewriteElem }
  let rewriteRule := fun (r : Rule) => { r with alts := r.alts.map rewriteAlt }
  let baseRules := s.rules.map rewriteRule
  return { s with rules := baseRules ++ newRules }

end Frontend.Macros
