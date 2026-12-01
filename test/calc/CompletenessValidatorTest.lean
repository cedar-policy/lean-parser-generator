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


public section

open Calc CalcVerified Runtime Runtime.Grammar

/-!
Regression checks for the generated verified calculator.

Importing `CalcVerified` elaborates both generated validation proofs:
`CalcVerified.safetyValidation` and `CalcVerified.completenessValidation`, then
derives `safety : Safe` and `completeness : Complete`. The examples below also
exercise the explicit-EOF augmented production and its semantic action by kernel
reduction. They use `decide +kernel`: the elaborator's reduction (plain `decide`) does not
finish on the derived span semantics (`Runtime.SpanGrammar.toGrammar`), whose values are
functions of a position.
-/

example : parse ([.NUM 2, .PLUS, .NUM 3, .TIMES, .NUM 4, .EOF].map Positioned.dummy) = some 14 := by
  decide +kernel

example : parse ([.NUM 2, .PLUS, .EOF].map Positioned.dummy) = none := by
  decide +kernel

/-!
Operational completeness and unambiguity specialize to the generated calculator.
These are compile-time checks that `Runtime.SpanGrammar.parseComplete` /
`Runtime.SpanGrammar.unambiguity` apply with the generated `completeness` certificate;
they need no hand constructed parse trees.
-/

/-- Unambiguity of the calculator: any two parse trees of one positioned token list agree
    on their span and semantic value. Instantiates `Runtime.SpanGrammar.unambiguity` with
    the generated `completeness` proof. -/
theorem calc_unambiguity (init : automatonInst.InitState)
    {word : List (Positioned Tok)}
    (t1 t2 : ParseTree (G := grammarInst) (.NT (automatonInst.startNt init)) word)
    (pe : String.Pos.Raw) :
    SpanGrammar.ptSpan pe t1 = SpanGrammar.ptSpan pe t2 ∧
      SpanGrammar.ptSem pe t1 = SpanGrammar.ptSem pe t2 := by
  haveI : Inhabited Tok := ⟨.EOF⟩
  exact SpanGrammar.unambiguity (SG := spanGrammarInst) (A := automatonInst) completeness init t1 t2 pe

/-- Operational completeness of the calculator: `Runtime.SpanGrammar.parseComplete`
    applies with the generated `completeness` proof. The result type (Parsed ⇒ the
    derived value is the tree's span and value, exact rest, `ptSize ≤ 2^logN`;
    Timeout ⇒ `2^logN < ptSize`; Fail/Err impossible) is inferred from `parseComplete`. -/
example (init : automatonInst.InitState) (logN : Nat)
    {word : List (Positioned Tok)} (bufEnd : NatStream (Positioned Tok))
    (tree : ParseTree (G := grammarInst) (.NT (automatonInst.startNt init)) word) :=
  SpanGrammar.parseComplete (SG := spanGrammarInst) (A := automatonInst) completeness init logN bufEnd tree
