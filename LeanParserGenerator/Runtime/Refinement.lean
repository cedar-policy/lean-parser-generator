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
The executable parser refines the verified interpreter (docs/DESIGN.md §6.2).

The dependent side is a `SpanGrammar` run on its derived grammar `toGrammar`, whose stack
cells hold functions `Pos → NodeSpan × semT s` (`SpanGrammar.semR`). The executable stack
holds `(state, ((span, empty), value))` cells, where `empty` is `true` iff the cell's word
is empty. `eraseStack` evaluates each dependent cell at the end of the
erased cell below it (`Exec.stackEnd`, byte 0 at the bottom), which is the position from
which the executable engine computes the span of an empty right-hand side
(`Exec.spanSem`). One step of each engine preserves this relation (`step_refines`), and so
does a whole run (`run_refines`).

The per-grammar obligations are table agreement (checked by `native_decide` in generated
code) and one span-free equation per production (`semantic_agrees`): the generated
executable action `semV p spans` agrees with the dependent action `prodAction p spans` for
every span list.
-/
public import LeanParserGenerator.Runtime.Exec
public import LeanParserGenerator.Runtime.Safety
public import LeanParserGenerator.Runtime.SpanGrammar


@[expose] public section

namespace Runtime.Refinement

open Runtime Grammar SpanGrammar

variable [SG : SpanGrammar] [A : Automaton (G := SG.toGrammarSig)]
variable {W : Type}

attribute [local instance] SpanGrammar.toGrammar

set_option linter.unusedSectionVars false

/-- Encode a heterogeneous value list into executable values, top first. -/
def _root_.Runtime.SpanGrammar.Values.encode (encodeValue : (symbol : SpanGrammar.Sym) → SG.semT symbol → W) :
    {symbols : List SpanGrammar.Sym} → Values symbols → List W
  | [], .nil => []
  | symbol :: _, .cons value rest => encodeValue symbol value :: rest.encode encodeValue

/-- Per-grammar evidence connecting a dependent automaton to an executable table. -/
structure ExecRefinement (W : Type) where
  table : Exec.ExecTable (NodeSpan × W)
  /-- The generated executable action; `table.sem` is `Exec.spanSem semV`. -/
  semV : Nat → List Span → List W → W
  decode : Positioned SG.Tok → Nat × (NodeSpan × W)
  eof : Positioned SG.Tok
  encodeValue : (symbol : SpanGrammar.Sym) → SG.semT symbol → W
  stateIndex : AState → Nat
  terminalIndex : SG.Terminal → Nat
  nonterminalIndex : SG.NonTerminal → Nat
  productionIndex : SG.Production → Nat
  start_agrees : ∀ init, table.startState = stateIndex (.Init init)
  eof_agrees : table.eof = decode eof
  decode_agrees : ∀ token : Positioned SG.Tok,
    decode token =
      (terminalIndex (SG.tokenTerm token.val),
        ((token.span, false), encodeValue (.T (SG.tokenTerm token.val)) (SG.tokenSem token.val)))
  default_agrees : ∀ state,
    table.defaultReduce (stateIndex state) =
      match A.actionTable state with
      | .DefaultReduce production => some (productionIndex production)
      | .Lookahead _ => none
  lookahead_agrees : ∀ state actions,
    A.actionTable state = .Lookahead actions → ∀ terminal,
      table.action (stateIndex state) (terminalIndex terminal) =
        match actions terminal with
        | .Shift target _ => .shift (stateIndex (.Ninit target))
        | .Reduce production => .reduce (productionIndex production)
        | .Fail => .error
  goto_agrees : ∀ state nonterminal,
    table.goto (stateIndex state) (nonterminalIndex nonterminal) =
      (A.gotoTable state nonterminal).map fun target => stateIndex (.Ninit target.1)
  production_lhs_agrees : ∀ production,
    table.prodLhs (productionIndex production) =
      nonterminalIndex (SG.prodLhs production)
  production_length_agrees : ∀ production,
    table.prodRhsLen (productionIndex production) = (SG.prodRhsRev production).length
  sem_agrees : table.sem = Exec.spanSem semV
  semantic_agrees : ∀ production (spans : List Span) (values : Values (SG.prodRhsRev production)),
    semV (productionIndex production) spans (values.encode encodeValue).reverse =
      encodeValue (.NT (SG.prodLhs production)) (values.apply (SG.prodAction production spans))

/-- A finite token list viewed as the verified runtime's total EOF-padded stream. -/
def listStream (refinement : ExecRefinement W) (input : List (Positioned SG.Tok)) :
    NatStream (Positioned SG.Tok) :=
  fun index => input.getD index refinement.eof

/-- Encode a node span and a value into an executable cell value. -/
def ExecRefinement.encodeCell (refinement : ExecRefinement W) (symbol : SpanGrammar.Sym)
    (cell : NodeSpan × SG.semT symbol) : NodeSpan × W :=
  (cell.1, refinement.encodeValue symbol cell.2)

/-- Erase the dependent parser stack into executable state/value cells. Each cell is
    evaluated at the end of the erased cell below it. -/
def eraseStack (refinement : ExecRefinement W) : Runtime.Stack → Exec.Stack (NodeSpan × W)
  | [] => []
  | ⟨state, value⟩ :: rest =>
      (refinement.stateIndex (.Ninit state),
        refinement.encodeCell (A.lastSymb state)
          ((value : semR (A.lastSymb state)) (Exec.stackEnd (eraseStack refinement rest)))) ::
        eraseStack refinement rest

private theorem encode_cast (refinement : ExecRefinement W) {left right : SpanGrammar.Sym}
    (equality : left = right) (value : semR left) (pe : Pos) :
    refinement.encodeCell right ((castSem (G := SG.toGrammar) equality value : semR right) pe) =
      refinement.encodeCell left (value pe) := by
  subst right
  rfl

namespace RValsR

/-- Apply a curried derived action to a derived value list. -/
def applyFn {B : Type} : {symbols : List SpanGrammar.Sym} →
    RVals symbols → arrowsRight B (symbols.map semR) → B
  | [], .nil, action => action
  | s :: _, .cons value rest, action =>
      have action' : semR s → arrowsRight B _ := action
      applyFn rest (action' value)

theorem applyFn_collect {B : Type} : {symbols : List SpanGrammar.Sym} →
    (r : RVals symbols) → (k : RVals symbols → B) → applyFn r (collect symbols k) = k r
  | [], .nil, _ => rfl
  | _ :: _, .cons x rest, k => applyFn_collect rest (fun r => k (.cons x r))

/-- The executable cells of a derived value list evaluated from `pe`, in source order. -/
def cells (refinement : ExecRefinement W) :
    {symbols : List SpanGrammar.Sym} → RVals symbols → Pos → List (NodeSpan × W)
  | _, .nil, _ => []
  | s :: _, .cons x rest, pe =>
      cells refinement rest pe ++ [refinement.encodeCell s (x (rest.endPos pe))]

theorem cells_fst (refinement : ExecRefinement W) : {symbols : List SpanGrammar.Sym} →
    (r : RVals symbols) → (pe : Pos) → (cells refinement r pe).map Prod.fst = r.nodeSpans pe
  | _, .nil, _ => rfl
  | _ :: _, .cons x rest, pe => by
      simp only [cells, List.map_append, cells_fst refinement rest pe, RVals.nodeSpans]
      rfl

theorem cells_snd (refinement : ExecRefinement W) : {symbols : List SpanGrammar.Sym} →
    (r : RVals symbols) → (pe : Pos) →
      (cells refinement r pe).map Prod.snd = ((RVals.eval r pe).encode refinement.encodeValue).reverse
  | _, .nil, _ => rfl
  | _ :: _, .cons x rest, pe => by
      simp only [cells, List.map_append, cells_snd refinement rest pe, RVals.eval, Values.encode,
        List.reverse_cons]
      rfl

end RValsR

private inductive Pops : (symbols : List SpanGrammar.Sym) → Runtime.Stack →
    Runtime.Stack → RVals symbols → Prop
  | nil (stack : Runtime.Stack) : Pops [] stack stack .nil
  | cons {symbol : SpanGrammar.Sym} {symbols : List SpanGrammar.Sym}
      {state : A.NonInitState} {value : semR (A.lastSymb state)}
      {stack rest : Runtime.Stack} {values : RVals symbols}
      (head : A.lastSymb state = symbol) (tail : Pops symbols stack rest values) :
      Pops (symbol :: symbols) (⟨state, value⟩ :: stack) rest
        (.cons (castSem (G := SG.toGrammar) head value) values)

private theorem pop_of_pops {Result : Type} {symbols : List SpanGrammar.Sym}
    {stack rest : Runtime.Stack} {values : RVals symbols}
    (pops : Pops symbols stack rest values)
    (action : arrowsRight Result (symbols.map semR)) :
    Runtime.pop symbols stack action = some (rest, RValsR.applyFn values action) := by
  induction pops generalizing Result with
  | nil => rfl
  | @cons symbol symbols state value stack rest values head tail ih =>
      simp only [Runtime.pop]
      split
      next equality =>
        have : equality = head := Subsingleton.elim _ _
        subst equality
        exact ih (action (castSem head value))
      next mismatch => exact (mismatch head).elim

private theorem stackEnd_of_pops (refinement : ExecRefinement W) {symbols : List SpanGrammar.Sym}
    {stack rest : Runtime.Stack} {values : RVals symbols}
    (pops : Pops symbols stack rest values) :
    Exec.stackEnd (eraseStack refinement stack) =
      values.endPos (Exec.stackEnd (eraseStack refinement rest)) := by
  induction pops with
  | nil => rfl
  | @cons symbol symbols state value stack rest values head tail ih =>
      show (refinement.encodeCell (A.lastSymb state)
          ((value : semR (A.lastSymb state)) (Exec.stackEnd (eraseStack refinement stack)))).1.1.endPos = _
      rw [ih]
      show _ = ((castSem (G := SG.toGrammar) head value : semR symbol)
        (values.endPos (Exec.stackEnd (eraseStack refinement rest)))).1.1.endPos
      subst head
      rfl

private theorem Exec.popNGo_of_pops (refinement : ExecRefinement W) {symbols : List SpanGrammar.Sym}
    {stack rest : Runtime.Stack} {values : RVals symbols}
    (pops : Pops symbols stack rest values) (accumulator : List (NodeSpan × W)) :
    Exec.popN.go symbols.length (eraseStack refinement stack) accumulator =
      some (RValsR.cells refinement values (Exec.stackEnd (eraseStack refinement rest)) ++ accumulator,
        eraseStack refinement rest) := by
  induction pops generalizing accumulator with
  | nil => rfl
  | @cons symbol symbols state value stack rest values head tail ih =>
      simp only [List.length_cons, eraseStack, Exec.popN.go]
      rw [ih]
      rw [stackEnd_of_pops refinement tail]
      simp only [RValsR.cells, List.append_assoc, List.singleton_append]
      rw [encode_cast refinement head]

private theorem Exec.popN_of_pops (refinement : ExecRefinement W) {symbols : List SpanGrammar.Sym}
    {stack rest : Runtime.Stack} {values : RVals symbols}
    (pops : Pops symbols stack rest values) :
    Exec.popN symbols.length (eraseStack refinement stack) =
      some (RValsR.cells refinement values (Exec.stackEnd (eraseStack refinement rest)),
        eraseStack refinement rest) := by
  unfold Exec.popN
  simpa using popNGo_of_pops refinement pops []

private theorem pops_of_prefix : ∀ (symbols : List SpanGrammar.Sym) (stack : Runtime.Stack),
    Prefix symbols (symbStackOfStack stack) →
      ∃ (rest : Runtime.Stack) (values : RVals symbols), Pops symbols stack rest values := by
  intro symbols
  induction symbols with
  | nil =>
      intro stack _
      exact ⟨stack, .nil, .nil stack⟩
  | cons symbol symbols ih =>
      intro stack hPrefix
      cases stack with
      | nil => exact (by cases hPrefix)
      | cons cell stack =>
          obtain ⟨state, value⟩ := cell
          obtain ⟨head, tail⟩ := hPrefix.cons_inv
          obtain ⟨rest, values, pops⟩ := ih stack tail
          exact ⟨rest, .cons (castSem head.symm value) values, .cons head.symm pops⟩

private theorem top_state_agrees (refinement : ExecRefinement W) (init : A.InitState)
    (stack : Runtime.Stack) :
    Exec.topState refinement.table (eraseStack refinement stack) =
      refinement.stateIndex (stateOfStack init stack) := by
  cases stack with
  | nil => exact refinement.start_agrees init
  | cons cell _ => cases cell; rfl

/-- The executable value of the semantic action of `production` on popped values. -/
private theorem sem_of_pops (refinement : ExecRefinement W) (production : SG.Production)
    {stack rest : Runtime.Stack} {values : RVals (SG.prodRhsRev production)}
    (pops : Pops (SG.prodRhsRev production) stack rest values) :
    refinement.table.sem (refinement.productionIndex production) (eraseStack refinement rest)
        (RValsR.cells refinement values (Exec.stackEnd (eraseStack refinement rest))) =
      refinement.encodeCell (.NT (SG.prodLhs production))
        ((RValsR.applyFn values (Grammar.prodAction production) : semR _)
          (Exec.stackEnd (eraseStack refinement rest))) := by
  have _ := pops
  rw [refinement.sem_agrees]
  show _ = refinement.encodeCell _ ((RValsR.applyFn values (readerAction production) : semR _) _)
  have hc : (RValsR.applyFn values (readerAction production) : semR _) = fun pe =>
      (Span.fold pe (values.nodeSpans pe),
        (values.eval pe).apply (SG.prodAction production ((values.nodeSpans pe).map Prod.fst))) := by
    unfold readerAction
    refine (RValsR.applyFn_collect values _).trans ?_
    funext pe
    rw [RVals.run_eq]
  rw [hc]
  unfold Exec.spanSem
  simp only [RValsR.cells_fst, RValsR.cells_snd]
  rw [refinement.semantic_agrees]
  rfl

private def eraseReductionResult (refinement : ExecRefinement W) (init : A.InitState) :
    StepResult (NatStream (Positioned SG.Tok)) init → Exec.Result (NodeSpan × W) ⊕ Exec.Stack (NodeSpan × W)
  | .Fail state token =>
      .inl (.reject (refinement.stateIndex state) (refinement.terminalIndex (SG.tokenTerm token.val)))
  | .Accept value _ =>
      .inl (.ok (refinement.encodeCell (.NT (A.startNt init)) ((value : semR _) ⟨0⟩)))
  | .Progress stack _ => .inr (eraseStack refinement stack)
  | .Err message => .inl (.err message)

private theorem reduce_agrees (refinement : ExecRefinement W)
    (init : A.InitState) (stack : Runtime.Stack) (input : List (Positioned SG.Tok))
    (production : SG.Production) (invariant : StackInvariant init stack)
    (valid : ValidForReduce (stateOfStack init stack) production) :
    Exec.reduce refinement.table (refinement.productionIndex production) (eraseStack refinement stack) =
      eraseReductionResult refinement init
        (Runtime.reduceStep init stack production (listStream refinement input)) := by
  have hPrefix := valid.1.trans invariant.symbs
  obtain ⟨rest, values, pops⟩ := pops_of_prefix _ _ hPrefix
  have dependentPop := pop_of_pops pops (Grammar.prodAction production)
  have executablePop := Exec.popN_of_pops refinement pops
  obtain ⟨safeRest, safeValue, safePop, _, stateValid⟩ :=
    pop_safe init (SG.prodRhsRev production) stack (Grammar.prodAction production)
      (headStates (stateOfStack init stack)) invariant hPrefix invariant.states
  rw [dependentPop] at safePop
  have pairEq := Option.some.inj safePop
  have restEq : rest = safeRest := congrArg Prod.fst pairEq
  subst safeRest
  have hsem := sem_of_pops refinement production pops
  unfold Exec.reduce Runtime.reduceStep
  rw [refinement.production_length_agrees, executablePop]
  simp only
  rw [hsem, refinement.production_lhs_agrees, dependentPop]
  simp only
  rw [top_state_agrees refinement init rest, refinement.goto_agrees]
  cases gotoResult : A.gotoTable (stateOfStack init rest) (SG.prodLhs production) with
  | some target =>
      obtain ⟨target, equality⟩ := target
      simp only [Option.map_some, eraseReductionResult, eraseStack]
      rw [encode_cast refinement equality]
  | none =>
      have missing := valid.2 (stateOfStack init rest) stateValid
      rw [gotoResult] at missing
      simp only [Option.map_none]
      cases rest with
      | nil =>
          have startEq : SG.prodLhs production = A.startNt init := by
            simpa only [stateOfStack] using missing
          simp only [startEq, eraseReductionResult]
          congr 2
          exact (encode_cast refinement
            (congrArg (fun nt => (Symbol.NT nt : SpanGrammar.Sym)) startEq)
            (RValsR.applyFn values (Grammar.prodAction production)) ⟨0⟩).symm
      | cons cell tail =>
          obtain ⟨state, value⟩ := cell
          exact missing.elim

/-- Relation between one dependent result and one executable result/configuration. -/
inductive StepRel (refinement : ExecRefinement W) (init : A.InitState) :
    (input : List (Positioned SG.Tok)) → StepResult (NatStream (Positioned SG.Tok)) init →
      Exec.Result (NodeSpan × W) ⊕ (Exec.Stack (NodeSpan × W) × List (Nat × (NodeSpan × W))) → Prop
  | fail (input : List (Positioned SG.Tok)) (state : AState) (token : Positioned SG.Tok) :
      StepRel refinement init input (.Fail state token)
        (.inl (.reject (refinement.stateIndex state) (refinement.terminalIndex (SG.tokenTerm token.val))))
  | accept (input : List (Positioned SG.Tok)) (value : semR (.NT (A.startNt init)))
      (stream : NatStream (Positioned SG.Tok)) :
      StepRel refinement init input (.Accept value stream)
        (.inl (.ok (refinement.encodeCell (.NT (A.startNt init)) ((value : semR _) ⟨0⟩))))
  | same (input : List (Positioned SG.Tok)) (stack : Runtime.Stack) :
      StepRel refinement init input (.Progress stack (listStream refinement input))
        (.inr (eraseStack refinement stack, input.map refinement.decode))
  | shift (input : List (Positioned SG.Tok)) (stack : Runtime.Stack) :
      StepRel refinement init input (.Progress stack (listStream refinement (input.drop 1)))
        (.inr (eraseStack refinement stack, (input.drop 1).map refinement.decode))
  | error (input : List (Positioned SG.Tok)) (message : String) :
      StepRel refinement init input (.Err message) (.inl (.err message))

private def liftReduction (refinement : ExecRefinement W) (input : List (Positioned SG.Tok)) :
    Exec.Result (NodeSpan × W) ⊕ Exec.Stack (NodeSpan × W) →
      Exec.Result (NodeSpan × W) ⊕ (Exec.Stack (NodeSpan × W) × List (Nat × (NodeSpan × W)))
  | .inl result => .inl result
  | .inr stack => .inr (stack, input.map refinement.decode)

private theorem reduceStep_preserves_stream (init : A.InitState)
    (stack : Runtime.Stack) (production : SG.Production) (stream : NatStream (Positioned SG.Tok)) :
    match Runtime.reduceStep init stack production stream with
    | .Progress _ next => next = stream
    | .Accept _ next => next = stream
    | _ => True := by
  unfold Runtime.reduceStep
  cases hpop : Runtime.pop (SG.prodRhsRev production) stack (Grammar.prodAction production) with
  | none => simp
  | some popped =>
      obtain ⟨rest, value⟩ := popped
      simp only
      cases hgoto : A.gotoTable (stateOfStack init rest) (SG.prodLhs production) with
      | some target => simp only
      | none =>
          simp only
          cases rest with
          | nil =>
              by_cases start : SG.prodLhs production = A.startNt init
              · simp [start]
              · simp [start]
          | cons _ _ => simp only

private theorem reduction_related (refinement : ExecRefinement W)
    (init : A.InitState) (stack : Runtime.Stack) (input : List (Positioned SG.Tok))
    (production : SG.Production) (invariant : StackInvariant init stack)
    (valid : ValidForReduce (stateOfStack init stack) production) :
    StepRel refinement init input
      (Runtime.reduceStep init stack production (listStream refinement input))
      (liftReduction refinement input
        (Exec.reduce refinement.table (refinement.productionIndex production)
          (eraseStack refinement stack))) := by
  have agreement := reduce_agrees refinement init stack input production invariant valid
  rw [agreement]
  have streamAgreement := reduceStep_preserves_stream init stack production
    (listStream refinement input)
  cases result : Runtime.reduceStep init stack production (listStream refinement input) with
  | Fail state token =>
      simp only [eraseReductionResult, liftReduction]
      exact .fail input state token
  | Accept value stream =>
      simp only [eraseReductionResult, liftReduction]
      exact .accept input value stream
  | Progress next stream =>
      rw [result] at streamAgreement
      subst stream
      simp only [eraseReductionResult, liftReduction]
      exact .same input next
  | Err message =>
      simp only [eraseReductionResult, liftReduction]
      exact .error input message

private theorem listStream_head (refinement : ExecRefinement W) (input : List (Positioned SG.Tok)) :
    TokenStream.head (listStream refinement input) = input.getD 0 refinement.eof := by
  rfl

private theorem listStream_tail (refinement : ExecRefinement W) (input : List (Positioned SG.Tok)) :
    TokenStream.tail (listStream refinement input) = listStream refinement (input.drop 1) := by
  funext index
  cases input <;> rfl

private theorem decoded_head (refinement : ExecRefinement W) (input : List (Positioned SG.Tok)) :
    (input.map refinement.decode).getD 0 refinement.table.eof =
      (refinement.terminalIndex (Grammar.tokenTerm (input.getD 0 refinement.eof)),
        refinement.encodeCell (.T (Grammar.tokenTerm (input.getD 0 refinement.eof)))
          ((Grammar.tokenSem (input.getD 0 refinement.eof) : semR _) ⟨0⟩)) := by
  cases input with
  | nil =>
      rw [refinement.eof_agrees]
      change refinement.decode refinement.eof = _
      exact refinement.decode_agrees refinement.eof
  | cons token rest => exact refinement.decode_agrees token

private theorem decoded_tail (refinement : ExecRefinement W) (input : List (Positioned SG.Tok)) :
    (input.map refinement.decode).drop 1 = (input.drop 1).map refinement.decode := by
  cases input <;> rfl

/-- One executable parser step simulates the dependent step on an EOF-padded finite list. -/
theorem step_refines (refinement : ExecRefinement W) (hSafe : Safe) (init : A.InitState)
    (stack : Runtime.Stack) (input : List (Positioned SG.Tok)) (invariant : StackInvariant init stack) :
    StepRel refinement init input
      (Runtime.step init stack (listStream refinement input))
      (Exec.step refinement.table (eraseStack refinement stack) (input.map refinement.decode)) := by
  let current := stateOfStack init stack
  have top := top_state_agrees refinement init stack
  cases actionEq : A.actionTable current with
  | DefaultReduce production =>
      have defaultEq := refinement.default_agrees current
      rw [actionEq] at defaultEq
      have valid := hSafe.2.2.2.2 current
      rw [actionEq] at valid
      unfold Runtime.step Exec.step
      rw [show stateOfStack init stack = current from rfl, actionEq, top]
      simp only
      rw [defaultEq]
      simp only
      have related := reduction_related refinement init stack input production invariant valid
      unfold liftReduction at related
      cases reduction : Exec.reduce refinement.table (refinement.productionIndex production)
          (eraseStack refinement stack) with
      | inl result =>
          rw [reduction] at related
          simp only at related ⊢
          exact related
      | inr next =>
          rw [reduction] at related
          simp only at related ⊢
          exact related
  | Lookahead actions =>
      have defaultEq := refinement.default_agrees current
      rw [actionEq] at defaultEq
      let token := input.getD 0 refinement.eof
      have executableAction := refinement.lookahead_agrees current actions actionEq (Grammar.tokenTerm token)
      have headEq := decoded_head refinement input
      cases lookEq : actions (Grammar.tokenTerm token) with
      | Shift target equality =>
          have encoded := encode_cast refinement equality (Grammar.tokenSem token)
            (Exec.stackEnd (eraseStack refinement stack))
          unfold Runtime.step Exec.step
          rw [show stateOfStack init stack = current from rfl, actionEq,
            listStream_head, top]
          simp only
          rw [defaultEq, headEq, executableAction]
          rw [lookEq]
          rw [listStream_tail, decoded_tail]
          have related := StepRel.shift (refinement := refinement) (init := init) input
            (⟨target, castSem equality (Grammar.tokenSem token)⟩ :: stack)
          simp only [eraseStack] at related
          rw [encoded] at related
          exact related
      | Reduce production =>
          have valid := hSafe.2.2.2.2 current
          rw [actionEq] at valid
          have validProduction := valid (Grammar.tokenTerm token)
          rw [lookEq] at validProduction
          unfold Runtime.step Exec.step
          rw [show stateOfStack init stack = current from rfl, actionEq,
            listStream_head, top]
          simp only
          rw [defaultEq, headEq, executableAction]
          rw [lookEq]
          simp only
          have related := reduction_related refinement init stack input production invariant
            validProduction
          unfold liftReduction at related
          cases reduction : Exec.reduce refinement.table (refinement.productionIndex production)
              (eraseStack refinement stack) with
          | inl result =>
              rw [reduction] at related
              simp only at related ⊢
              exact related
          | inr next =>
              rw [reduction] at related
              simp only at related ⊢
              exact related
      | Fail =>
          unfold Runtime.step Exec.step
          rw [show stateOfStack init stack = current from rfl, actionEq,
            listStream_head, top]
          simp only
          rw [defaultEq, headEq, executableAction]
          rw [lookEq]
          exact .fail input current token

/-- Relation used after iteration has consumed an unknown finite prefix. -/
inductive FixRel (refinement : ExecRefinement W) (init : A.InitState) :
    StepResult (NatStream (Positioned SG.Tok)) init →
      Exec.Result (NodeSpan × W) ⊕ (Exec.Stack (NodeSpan × W) × List (Nat × (NodeSpan × W))) → Prop
  | fail (state : AState) (token : Positioned SG.Tok) :
      FixRel refinement init (.Fail state token)
        (.inl (.reject (refinement.stateIndex state) (refinement.terminalIndex (SG.tokenTerm token.val))))
  | accept (value : semR (.NT (A.startNt init))) (stream : NatStream (Positioned SG.Tok)) :
      FixRel refinement init (.Accept value stream)
        (.inl (.ok (refinement.encodeCell (.NT (A.startNt init)) ((value : semR _) ⟨0⟩))))
  | progress (input : List (Positioned SG.Tok)) (stack : Runtime.Stack) :
      FixRel refinement init (.Progress stack (listStream refinement input))
        (.inr (eraseStack refinement stack, input.map refinement.decode))
  | error (message : String) :
      FixRel refinement init (.Err message) (.inl (.err message))

private theorem fixRel_of_stepRel (refinement : ExecRefinement W) (init : A.InitState)
    {input : List (Positioned SG.Tok)} {dependent executable}
    (related : StepRel refinement init input dependent executable) :
    FixRel refinement init dependent executable := by
  cases related with
  | fail state token => exact .fail state token
  | accept value stream => exact .accept value stream
  | same stack => exact .progress input stack
  | shift stack => exact .progress (input.drop 1) stack
  | error message => exact .error message

/-- Matching logarithmic fuel preserves the parser configuration relation. -/
theorem parseFix_refines (refinement : ExecRefinement W) (hSafe : Safe) (init : A.InitState) :
    ∀ (logN : Nat) (stack : Runtime.Stack) (input : List (Positioned SG.Tok)),
      StackInvariant init stack →
      FixRel refinement init
        (Runtime.parseFix init stack (listStream refinement input) logN)
        (Exec.parseFix refinement.table (eraseStack refinement stack) (input.map refinement.decode) logN) := by
  intro logN
  induction logN with
  | zero =>
      intro stack input invariant
      exact fixRel_of_stepRel refinement init (step_refines refinement hSafe init stack input invariant)
  | succ logN ih =>
      intro stack input invariant
      have first := ih stack input invariant
      have firstSafe := parseFix_safe hSafe init logN stack (listStream refinement input) invariant
      generalize hDep : Runtime.parseFix init stack (listStream refinement input) logN = dep
        at first firstSafe ⊢
      generalize hExec : Exec.parseFix refinement.table (eraseStack refinement stack)
        (input.map refinement.decode) logN = exec at first ⊢
      cases first with
      | fail state token =>
          simp only [Runtime.parseFix, Exec.parseFix, hDep, hExec]
          exact .fail state token
      | accept value stream =>
          simp only [Runtime.parseFix, Exec.parseFix, hDep, hExec]
          exact .accept value stream
      | error message =>
          simp only [Runtime.parseFix, Exec.parseFix, hDep, hExec]
          exact .error message
      | progress suffix next =>
          have nextInvariant : StackInvariant init next := by
            simpa only [StepResultInvariant] using firstSafe
          simpa only [Runtime.parseFix, Exec.parseFix, hDep, hExec] using
            ih next suffix nextInvariant

/-- Relation between complete dependent and executable parser results. An accepted
    derived value `value` corresponds to the executable cell `value ⟨0⟩`: the span and
    value of the start symbol at the start of the input. -/
inductive ResultRel (refinement : ExecRefinement W) (init : A.InitState) :
    ParseResult (NatStream (Positioned SG.Tok)) init → Exec.Result (NodeSpan × W) → Prop
  | fail (state : AState) (token : Positioned SG.Tok) :
      ResultRel refinement init (.Fail state token)
        (.reject (refinement.stateIndex state) (refinement.terminalIndex (SG.tokenTerm token.val)))
  | parsed (value : semR (.NT (A.startNt init))) (stream : NatStream (Positioned SG.Tok)) :
      ResultRel refinement init (.Parsed value stream)
        (.ok (refinement.encodeCell (.NT (A.startNt init)) ((value : semR _) ⟨0⟩)))
  | timeout : ResultRel refinement init .Timeout .timeout
  | error (message : String) : ResultRel refinement init (.Err message) (.err message)

/-- The executable runner refines the dependent parser at the same logarithmic fuel. -/
theorem run_refines (refinement : ExecRefinement W) (hSafe : Safe) (init : A.InitState)
    (input : List (Positioned SG.Tok)) (logN : Nat) :
    ResultRel refinement init
      (Runtime.parse init (listStream refinement input) logN)
      (Exec.run refinement.table (input.map refinement.decode) logN) := by
  have related := parseFix_refines refinement hSafe init logN [] input (stackInvariant_nil init)
  simp only [eraseStack] at related
  unfold Runtime.parse Exec.run
  generalize hDep : Runtime.parseFix init [] (listStream refinement input) logN = dep
    at related ⊢
  generalize hExec : Exec.parseFix refinement.table [] (input.map refinement.decode) logN = exec
    at related ⊢
  cases related with
  | fail state token => exact .fail state token
  | accept value stream => exact .parsed value stream
  | progress suffix stack => exact .timeout
  | error message => exact .error message

end Runtime.Refinement
