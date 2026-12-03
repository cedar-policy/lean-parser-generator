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
Shared string-literal/join combinators for the two emitters.

Both backends still build some source as `String`s (the parts not moved onto
`Syntax`). This module gives them one definition of "a Lean list/array/def literal"
instead of an open-coded `"[" ++ … ++ "]"` in each, which is easy to get wrong on
the empty-list case or spacing. Everything here is a pure `String → …` function.
-/


@[expose] public section

namespace Emit.Builder

/-- A Lean string literal for `value` (`reprStr` gives a `"…"` with standard escapes). -/
def strLit (value : String) : String := reprStr value

/-- Join fragments with a single separator. -/
def joinWith (sep : String) (parts : List String) : String := sep.intercalate parts

/-- Comma-join fragments (`a, b, c`), the inside of a list/array literal. -/
def commaSep (parts : List String) : String := ", ".intercalate parts

/-- Join fragments as consecutive lines (one `\n` between). -/
def lines (parts : List String) : String := "\n".intercalate parts

/-- Join fragments as blank-line-separated blocks (one blank line between). -/
def paras (parts : List String) : String := "\n\n".intercalate parts

/-- A Lean list literal `[a, b, c]` from already-rendered element strings. -/
def listLit (elems : List String) : String := "[" ++ commaSep elems ++ "]"

/-- Rewrite bare `import X` lines in a copied user header block to `public import X`
    so the block is valid inside a generated module file (module system:
    every import in a `module` file must be `public`/`meta`, and unqualified
    `import` is rejected). Lines that are already `public import`/`meta import`,
    blank lines, comments, and non-import lines (e.g. `open`) are left untouched. -/
def publicizeImports (header : String) : String :=
  let rewrite (ln : String) : String :=
    let cs := ln.toList
    let ws := cs.takeWhile (fun c => c == ' ' || c == '\t')
    let rest := cs.drop ws.length
    let restStr := String.ofList rest
    if restStr.startsWith "import " then
      String.ofList ws ++ "public " ++ restStr
    else ln
  "\n".intercalate ((header.splitOn "\n").map rewrite)

/-- Names defined with `def` (or `abbrev`) in header text. -/
def headerDefs (header : String) : List String :=
  let ws := (header.replace "\n" " ").splitOn " " |>.filter (!·.isEmpty)
  let rec go : List String → List String
    | "def" :: n :: rest | "abbrev" :: n :: rest => n :: go rest
    | _ :: rest => go rest
    | [] => []
  go ws

/-- A type as a function argument: a type written with spaces or symbols, such as
    `List String` or `Nat × Nat`, in parentheses, and a name as it is. -/
def parenTy (ty : String) : String :=
  let ty := ty.trimAscii.toString
  if ty.all (fun c => c.isAlphanum || c == '_' || c == '.' || c == '\'') then ty else s!"({ty})"

/-- Identifier-like tokens of Lean and its `Lean` package, taken from
    `Lean.Parser.getTokenTable` under `import Lean` (the long `builtin_*`, `declare_*` and
    `register_*` command names are left out). A binder with one of these names must be
    written `«name»` in generated code. -/
def leanKeywords : List String := [
  "Prop", "Sort", "StateRefT", "Type", "abbrev", "add_decl_doc", "assert_not_exists",
  "assert_not_imported", "at", "attribute", "aux_def", "axiom", "bif", "binder_predicate",
  "break", "by", "by_elab", "calc", "catch", "class", "coinductive", "continue", "dbg_trace",
  "decreasing_by", "def", "deriving", "do", "dsimproc", "elab", "elab_rules", "else", "end",
  "example", "exists", "export", "extends", "finally", "for", "forall", "from", "fun",
  "generalizing", "have", "haveI", "hiding", "idbg", "if", "import", "in", "include",
  "inductive", "infix", "infixl", "infixr", "initialize", "instance", "leading_parser", "let",
  "letI", "let_fun", "local", "macro", "macro_rules", "match", "matches", "meta", "mut",
  "mutual", "namespace", "nofun", "nomatch", "noncomputable", "nonrec", "notation", "omit",
  "opaque", "open", "partial", "postfix", "prefix", "private", "protected", "public",
  "renaming", "repeat", "return", "scoped", "section", "set_option", "show", "simproc",
  "structure", "suffices", "syntax", "termination_by", "then", "theorem",
  "trailing_parser", "try", "universe", "unless", "unsafe", "until", "using", "variable",
  "where", "while", "with"]

/-- A `.lig` binder name as a Lean identifier: `«name»` when the name is a Lean keyword,
    else the name. -/
def binderName (nm : String) : String :=
  if leanKeywords.contains nm then s!"«{nm}»" else nm

end Emit.Builder
