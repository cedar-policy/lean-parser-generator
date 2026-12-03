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
public import rustactions.RustactionsLexer
public import rustactions.RustactionsParser
meta import rustactions.RustactionsLexer
meta import rustactions.RustactionsParser

public section

open RustActions Runtime

/-! Node spans of `marked` statements, whose `list(tag)` child derives the empty word when no
    tag is present. `samples/spans.expected` lists, per `marked` statement of
    `samples/spans.rast`, the spans of the node, of its list and of its expression. The Rust
    side (`rust/src/main.rs`) checks the same file. -/

private def showSpan (sp : Span) : String := s!"{sp.startPos.byteIdx}..{sp.endPos.byteIdx}"

/-- One line per `marked` statement, in the format of `samples/spans.expected`. -/
def renderMarked (p : Program) : String :=
  String.join <| p.stmts.filterMap fun
    | .marked n l e => some s!"node={showSpan n} list={showSpan l} expr={showSpan e}\n"
    | _ => none

#guard ((RustactionsLexer.tokenize (include_str "samples/spans.rast")).toOption.bind
    RustactionsParser.parse).map renderMarked = some (include_str "samples/spans.expected")

#eval IO.println "rustactions (node span) tests passed."

/-! ### `diagnoseStr` without `%option parseStr` -/

open RustactionsParser in
#guard match diagnoseStr "print 1;" with
  | .ok (.ok _) => true
  | _ => false

-- A syntax error gives the same expected list as `diagnose` on the tokens.
open RustactionsParser in
#guard match diagnoseStr "print ;", RustactionsLexer.tokenize "print ;" with
  | .ok (.error e), .ok ts => match diagnose ts with
    | .error e' => e.expected == e'.expected && e.lookahead == e'.lookahead
    | _ => false
  | _, _ => false

-- A lex error after a non-ASCII comment: `é` is two bytes, so `?` is at byte 6, line 2, column 2.
open RustactionsParser in
#guard match diagnoseStr "# é\n ?" with
  | .error e => e.pos == 6 && e.format "# é\n ?" == "2:2: lex error: unexpected character '?'"
  | _ => false
