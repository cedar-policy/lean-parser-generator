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
public import calc.CalcVerified
meta import calc.CalcVerified
import all calc.CalcParser


public section

open Calc CalcVerified Runtime

/-! Regression checks for the generated parser refinement witness.

    The executable parser and the dependent spec both run over `Runtime.Positioned Tok`;
    the refinement holds on the real spans. `pos` wraps a bare token list with dummy
    spans. -/

private def pos (ts : List Tok) : List (Runtime.Positioned Tok) :=
  ts.map (fun t => ⟨t, Runtime.Span.dummy⟩)

example (input : List (Runtime.Positioned Tok)) (logNSteps : Nat) :
    CalcParser.parse input logNSteps = CalcVerified.parse input logNSteps :=
  parse_eq_dependent input logNSteps

example : CalcParser.parse (pos [.NUM 7]) 20 = CalcVerified.parse (pos [.NUM 7]) 20 :=
  parse_eq_dependent _ 20


/-! Parser-facing guarantees require no manual refinement/safety/completeness arguments. -/

example (input : List (Runtime.Positioned Tok)) (logNSteps : Nat) (semantic : Int)
    (accepted : CalcParser.parse input logNSteps = some semantic) :
    ∃ (word : List (Runtime.Positioned Tok)) (tree : CalcVerified.ParserStartTree word)
      (rest : Runtime.NatStream (Runtime.Positioned Tok)),
      CalcVerified.toStream input = Runtime.NatStream.appList word rest ∧
      Runtime.SpanGrammar.ptSem ⟨0⟩ tree = semantic :=
  CalcVerified.parser_sound input logNSteps semantic accepted

example (input : List (Runtime.Positioned Tok)) (logNSteps : Nat) :
    Runtime.Exec.ResultErrFree (CalcParser.run input logNSteps) :=
  CalcVerified.parser_err_free input logNSteps

example (input : List (Runtime.Positioned Tok)) (logNSteps : Nat) (message : String) :
    CalcParser.run input logNSteps ≠ .err message :=
  CalcVerified.parser_ne_err input logNSteps message

example {word : List (Runtime.Positioned Tok)} (tree : CalcVerified.ParserStartTree word)
    (logNSteps : Nat) (fuel : Runtime.Grammar.ptSize tree ≤ 2 ^ logNSteps) :
    CalcParser.parse word logNSteps = some (Runtime.SpanGrammar.ptSem ⟨0⟩ tree) :=
  CalcVerified.parser_complete tree logNSteps fuel

example {word : List (Runtime.Positioned Tok)} (tree1 tree2 : CalcVerified.ParserStartTree word) :
    Runtime.SpanGrammar.ptSem ⟨0⟩ tree1 = Runtime.SpanGrammar.ptSem ⟨0⟩ tree2 :=
  (CalcVerified.parser_unambiguous tree1 tree2).2
namespace CalcRefinementNegative

/-- A parser whose action table rejects every lookahead cannot refine the verified calculator. -/
def badActionTable : Runtime.Exec.ExecTable CalcParser.VP :=
  { CalcParser.table with action := fun _ _ => .error }

example : CalcVerified.refinementStructuralCheck badActionTable = false := by
  native_decide

/-- A wrong semantic dispatcher cannot reuse the generated refinement proof. -/
def badSemanticTable : Runtime.Exec.ExecTable CalcParser.VP :=
  { CalcParser.table with sem := fun _ _ _ => ((Runtime.Span.dummy, true), .unit ()) }

/--
error: Type mismatch
  __src✝.sem_agrees
has type
  __src✝.table.sem = Exec.spanSem __src✝.semV
but is expected to have type
  badSemanticTable.sem = Exec.spanSem __src✝.semV
-/
#guard_msgs in
def badSemanticRefinement : Runtime.Refinement.ExecRefinement
    (SG := CalcVerified.spanGrammarInst) (A := CalcVerified.automatonInst) CalcParser.V :=
  { CalcVerified.executableRefinement with table := badSemanticTable }

end CalcRefinementNegative
