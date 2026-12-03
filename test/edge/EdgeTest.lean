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
public import edge.EdgeLexer
public import edge.EdgeParser
public import edge.EdgeVerified
meta import edge.EdgeLexer
meta import edge.EdgeParser

/-! The `edge` grammar (`test/edge/Edge.lig`) has a nonterminal of type `Nat → Nat`, binders
    named `stk`, `gotoData` and `fun`, a lexer binder named `in`, and no `eof` rule. Building
    `EdgeLexer`, `EdgeParser` and `EdgeVerified` is the check that the generated code
    compiles; the guards check that the parser computes the folds. -/

public section

-- `1 + 2 + 3`: `rest` builds `fun x => x + 2 + 3`, applied to `1`.
#guard EdgeParser.parseStr "1 + 2 + 3" = some 6
#guard EdgeParser.parseStr "7" = some 7
#guard EdgeParser.parseStr "1 +" = none

-- Without an `eof` rule the lexer emits no `EOF` token.
#guard (EdgeLexer.tokenize "1 + 2").toOption.map (·.map (·.val)) =
  some [.NUM 1, .PLUS, .NUM 2]

-- `parseStr` is sound over `tokenize` for this lexer too.
example := @EdgeVerified.parseStr_sound

#eval IO.println "edge (function types, keyword binders, no eof rule) tests passed."
