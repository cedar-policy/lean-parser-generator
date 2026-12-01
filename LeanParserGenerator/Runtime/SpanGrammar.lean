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
Grammars whose semantic actions receive the source spans of their right-hand-side
symbols (docs/DESIGN.md §6.2).

A `SpanGrammar` is a `Grammar` whose tokens are positioned (`Positioned Tok`) and whose
production actions take, before the curried semantic values, the list of the spans of
the right-hand-side symbols in source order. The semantic types (`semT`) carry no span.

Spans live in the parse tree and in the interpreter:

  * a leaf is a positioned token, so it carries its span;
  * the span of a node is `Span.fold pe (spans of its children)` (`ptSpan`), where `pe`
    is the end of the token before the node (`Positioned.wordEnd` of the preceding
    word, byte 0 at the start of the input). For an empty right-hand side this is the
    empty span `(pe, pe)`, the convention of the Rust backend;
  * `ptSem pe tree` passes each production action the spans of the children.

The verified interpreter (`Runtime.Interpreter`) and its theorems (`parseCorrect`,
`parseComplete`, `unambiguity`) are stated for a `Grammar`. A `SpanGrammar` is run on the
derived grammar `toGrammar`, whose semantic value for a symbol `s` is a function
`semR s = Pos → Span × semT s`: given the end `pe` of the token before the symbol, it
returns the symbol's span and value. The function is what an `ε` subtree needs, since its
span is the point `pe`, which its own word does not determine. `ptSem_toGrammar` proves
that the derived semantics is `fun pe => (ptSpan pe t, ptSem pe t)`, so the generic
theorems transfer without being proved again (`parseCorrect`, `parseComplete`,
`unambiguity` below).
-/
public import LeanParserGenerator.Runtime.Grammar
public import LeanParserGenerator.Runtime.Span
public import LeanParserGenerator.Runtime.Correct
public import LeanParserGenerator.Runtime.Complete


@[expose] public section

namespace Runtime

/-- A grammar whose actions receive the spans of their right-hand-side symbols and whose
    tokens are positioned. `prodAction p spans` is curried over the reversed right-hand
    side, like `Grammar.prodAction`; `spans` lists the spans of the right-hand-side
    symbols in source order (an action reads the span of symbol `i` as
    `spans.getD i Span.dummy`). -/
class SpanGrammar extends GrammarSig where
  /-- The semantic-value type of each symbol. It carries no span. -/
  semT : Symbol Terminal NonTerminal → Type
  /-- The semantic action of a production, given the spans of its right-hand side in
      source order. -/
  prodAction : (p : Production) → List Span →
    arrowsRight (semT (.NT (prodLhs p))) ((prodRhsRev p).map semT)
  /-- The token type, without positions. The parse tree's tokens are `Positioned Tok`. -/
  Tok : Type
  tokenTerm : Tok → Terminal
  tokenSem : (tok : Tok) → semT (.T (tokenTerm tok))

namespace SpanGrammar

variable [SG : SpanGrammar]

/-- Byte offsets into the input. -/
abbrev Pos := String.Pos.Raw

/-- The symbol type of the ambient span grammar. -/
abbrev Sym := GrammarSig.Sym (G := SG.toGrammarSig)

/-- The semantic value of a symbol in the derived grammar: given the end of the token
    before the symbol, its span and its value. -/
def semR (s : Sym) : Type := Pos → Span × SG.semT s

/-- A heterogeneous list of derived values, indexed by symbols (top of stack first, as
    the right-hand side is stored reversed). -/
inductive RVals : List Sym → Type
  | nil : RVals []
  | cons {s : Sym} {ss : List Sym} (x : semR s) (rest : RVals ss) : RVals (s :: ss)

/-- Build a curried function over `syms` from a function of the whole value list. -/
def collect {B : Type} : (syms : List Sym) → (RVals syms → B) → arrowsRight B (syms.map semR)
  | [], k => k .nil
  | _ :: ss, k => fun x => collect ss (fun r => k (.cons x r))

namespace RVals

/-- The end of the last symbol of a value list evaluated from `pe` (`pe` itself when the
    list is empty). The list is reversed, so the earlier symbols are in `rest`. -/
def endPos : {syms : List Sym} → RVals syms → Pos → Pos
  | _, .nil, pe => pe
  | _, .cons x rest, pe => (x (rest.endPos pe)).1.endPos

/-- The spans of a value list evaluated from `pe`, in source order. -/
def spans : {syms : List Sym} → RVals syms → Pos → List Span
  | _, .nil, _ => []
  | _, .cons x rest, pe => rest.spans pe ++ [(x (rest.endPos pe)).1]

/-- Feed the values of a value list evaluated from `pe` to a curried action. -/
def apply {A : Type} : {syms : List Sym} → RVals syms → Pos →
    arrowsRight A (syms.map SG.semT) → A
  | _, .nil, _, act => act
  | s :: _, .cons x rest, pe, act =>
      have act' : SG.semT s → arrowsRight A _ := act
      rest.apply pe (act' (x (rest.endPos pe)).2)

end RVals

/-- A heterogeneous list of span-free semantic values indexed by symbols (top first). -/
inductive Values : List Sym → Type
  | nil : Values []
  | cons {symbol : Sym} {symbols : List Sym}
      (value : SG.semT symbol) (rest : Values symbols) : Values (symbol :: symbols)

/-- Apply a curried action to a heterogeneous value list. -/
def Values.apply {Result : Type} : {symbols : List Sym} →
    Values symbols → arrowsRight Result (symbols.map SG.semT) → Result
  | [], .nil, action => action
  | s :: _, .cons value rest, action =>
      have action' : SG.semT s → arrowsRight Result _ := action
      rest.apply (action' value)

namespace RVals

/-- The span-free values of a derived value list evaluated from `pe`, top first. -/
def eval : {syms : List Sym} → RVals syms → Pos → Values syms
  | _, .nil, _ => .nil
  | _, .cons x rest, pe => .cons (x (rest.endPos pe)).2 (eval rest pe)

/-- Evaluate a derived value list from `pe` in one pass, applying each value once: the end
    position, the spans in source order, and the values. -/
def run : {syms : List Sym} → RVals syms → Pos → Pos × List Span × Values syms
  | _, .nil, pe => (pe, [], .nil)
  | _, .cons x rest, pe =>
      match rest.run pe with
      | (e, sps, vs) =>
        match x e with
        | (sp, v) => (sp.endPos, sps ++ [sp], .cons v vs)

theorem run_eq : {syms : List Sym} → (r : RVals syms) → (pe : Pos) →
    r.run pe = (r.endPos pe, r.spans pe, r.eval pe)
  | _, .nil, _ => rfl
  | _, .cons x rest, pe => by
      simp only [run, run_eq rest pe, endPos, spans, eval]

theorem apply_eval {Result : Type} : {syms : List Sym} →
    (r : RVals syms) → (pe : Pos) → (act : arrowsRight Result (syms.map SG.semT)) →
      r.apply pe act = (r.eval pe).apply act
  | _, .nil, _, _ => rfl
  | _ :: _, .cons _ rest, pe, _ => apply_eval rest pe _

end RVals

/-- The derived action of a production: evaluate the children left to right, each from
    the end of the previous one, and return the folded span and the action's value. Each
    child is evaluated once (`RVals.run`). -/
def readerAction (p : SG.Production) :
    arrowsRight (semR (.NT (SG.prodLhs p))) ((SG.prodRhsRev p).map semR) :=
  collect _ fun r pe =>
    match r.run pe with
    | (_, sp, vs) => (Span.fold pe sp, vs.apply (SG.prodAction p sp))

/-- The derived `Grammar` the verified interpreter runs on: positioned tokens, and
    semantic values `semR s`. -/
@[reducible] def toGrammar : Grammar := { SG.toGrammarSig with
  semT := semR
  prodAction := readerAction
  Token := Positioned SG.Tok
  tokenTerm := fun t => SG.tokenTerm t.val
  tokenSem := fun t _ => (t.span, SG.tokenSem t.val) }

attribute [local instance] toGrammar

/-- Parse trees of a span grammar: the parse trees of `toGrammar`, whose leaves are
    positioned tokens. -/
abbrev ParseTree := Grammar.ParseTree (G := SG.toGrammar)
abbrev ParseTreeList := Grammar.ParseTreeList (G := SG.toGrammar)

/-- The end of the last token of `w`, or `pe` when `w` is empty. -/
abbrev wordEnd (pe : Pos) (w : List (Positioned SG.Tok)) : Pos := Positioned.wordEnd pe w

mutual
/-- The span of a parse tree whose preceding token ends at `pe`: a leaf's token span, or
    `Span.fold pe` of the children's spans. -/
def ptSpan (pe : Pos) : {head : Sym} → {word : List (Positioned SG.Tok)} →
    ParseTree head word → Span
  | _, _, .terminal tok => tok.span
  | _, _, .nonTerminal _ ptl => Span.fold pe (ptlSpans pe ptl)

/-- The spans of a parse-tree list, in source order. Each child starts after the end of
    the word before it. -/
def ptlSpans (pe : Pos) : {heads : List Sym} → {word : List (Positioned SG.Tok)} →
    ParseTreeList heads word → List Span
  | _, _, .nil => []
  | _, _, .cons (wordQ := wq) q t => ptlSpans pe q ++ [ptSpan (wordEnd pe wq) t]
end

mutual
/-- The semantic value of a parse tree whose preceding token ends at `pe`. Each action
    receives the spans of its children (`ptlSpans`). -/
def ptSem (pe : Pos) : {head : Sym} → {word : List (Positioned SG.Tok)} →
    ParseTree head word → SG.semT head
  | _, _, .terminal tok => SG.tokenSem tok.val
  | _, _, .nonTerminal p ptl => ptlSem pe ptl (SG.prodAction p (ptlSpans pe ptl))

/-- Fold a parse-tree list through a curried action. -/
def ptlSem (pe : Pos) : {A : Type} → {heads : List Sym} → {word : List (Positioned SG.Tok)} →
    ParseTreeList heads word → arrowsRight A (heads.map SG.semT) → A
  | _, _, _, .nil, act => act
  | A, _ :: _, _, .cons (headSymT := hT) (wordQ := wq) q t, act =>
      have act' : SG.semT hT → arrowsRight A _ := act
      ptlSem pe q (act' (ptSem (wordEnd pe wq) t))
end

@[simp] theorem ptSpan_terminal (pe : Pos) (tok : Positioned SG.Tok) :
    ptSpan pe (Grammar.ParseTree.terminal (G := SG.toGrammar) tok) = tok.span := by
  rw [ptSpan.eq_def]

@[simp] theorem ptSpan_nonTerminal (pe : Pos) (p : SG.Production)
    {word : List (Positioned SG.Tok)} (ptl : ParseTreeList (SG.prodRhsRev p) word) :
    ptSpan pe (Grammar.ParseTree.nonTerminal (G := SG.toGrammar) p ptl) =
      Span.fold pe (ptlSpans pe ptl) := by
  rw [ptSpan.eq_def]

@[simp] theorem ptlSpans_nil (pe : Pos) :
    ptlSpans pe (Grammar.ParseTreeList.nil (G := SG.toGrammar)) = [] := by
  rw [ptlSpans.eq_def]

@[simp] theorem ptlSpans_cons (pe : Pos) {headSymsQ : List Sym}
    {wordQ : List (Positioned SG.Tok)} (q : ParseTreeList headSymsQ wordQ)
    {headSymT : Sym} {wordT : List (Positioned SG.Tok)} (t : ParseTree headSymT wordT) :
    ptlSpans pe (Grammar.ParseTreeList.cons (G := SG.toGrammar) q t) =
      ptlSpans pe q ++ [ptSpan (wordEnd pe wordQ) t] := by
  rw [ptlSpans.eq_def]

@[simp] theorem ptSem_terminal (pe : Pos) (tok : Positioned SG.Tok) :
    ptSem pe (Grammar.ParseTree.terminal (G := SG.toGrammar) tok) = SG.tokenSem tok.val := by
  rw [ptSem.eq_def]

@[simp] theorem ptSem_nonTerminal (pe : Pos) (p : SG.Production)
    {word : List (Positioned SG.Tok)} (ptl : ParseTreeList (SG.prodRhsRev p) word) :
    ptSem pe (Grammar.ParseTree.nonTerminal (G := SG.toGrammar) p ptl) =
      ptlSem pe ptl (SG.prodAction p (ptlSpans pe ptl)) := by
  rw [ptSem.eq_def]

@[simp] theorem ptlSem_nil (pe : Pos) {A : Type} (act : arrowsRight A ([].map SG.semT)) :
    ptlSem pe (Grammar.ParseTreeList.nil (G := SG.toGrammar)) act = act := by
  rw [ptlSem.eq_def]

@[simp] theorem ptlSem_cons (pe : Pos) {A : Type} {headSymsQ : List Sym}
    {wordQ : List (Positioned SG.Tok)} (q : ParseTreeList headSymsQ wordQ)
    {headSymT : Sym} {wordT : List (Positioned SG.Tok)} (t : ParseTree headSymT wordT)
    (act : arrowsRight A ((headSymT :: headSymsQ).map SG.semT)) :
    ptlSem pe (Grammar.ParseTreeList.cons (G := SG.toGrammar) q t) act =
      ptlSem pe q (act (ptSem (wordEnd pe wordQ) t)) := by
  rw [ptlSem.eq_def]

/-- Cast a parse tree along an equality of words. -/
def castWord {head : Sym} {w w' : List (Positioned SG.Tok)} (h : w = w') (t : ParseTree head w) :
    ParseTree head w' := h ▸ t

@[simp] theorem ptSem_castWord (pe : Pos) {head : Sym} {w w' : List (Positioned SG.Tok)}
    (h : w = w') (t : ParseTree head w) : ptSem pe (castWord h t) = ptSem pe t := by
  subst h; rfl

@[simp] theorem ptSpan_castWord (pe : Pos) {head : Sym} {w w' : List (Positioned SG.Tok)}
    (h : w = w') (t : ParseTree head w) : ptSpan pe (castWord h t) = ptSpan pe t := by
  subst h; rfl

/-! ### Node spans -/

mutual
/-- **A node's span ends where its word ends**: at the end of its last token, or at `pe`
    when its word is empty. -/
theorem ptSpan_endPos (pe : Pos) : {head : Sym} → {word : List (Positioned SG.Tok)} →
    (t : ParseTree head word) → (ptSpan pe t).endPos = wordEnd pe word
  | _, _, .terminal tok => rfl
  | _, _, .nonTerminal _ ptl => by
      rw [ptSpan_nonTerminal, Span.fold_endPos]
      exact ptlSpans_listEnd pe ptl

theorem ptlSpans_listEnd (pe : Pos) : {heads : List Sym} → {word : List (Positioned SG.Tok)} →
    (ptl : ParseTreeList heads word) → Span.listEnd pe (ptlSpans pe ptl) = wordEnd pe word
  | _, _, .nil => rfl
  | _, _, .cons (wordQ := wq) (wordT := wt) q t => by
      rw [ptlSpans_cons, Span.listEnd_append, ptlSpans_listEnd pe q]
      show (ptSpan (wordEnd pe wq) t).endPos = wordEnd pe (wq ++ wt)
      rw [ptSpan_endPos (wordEnd pe wq) t]
      exact (Positioned.wordEnd_append pe wq wt).symm
end

mutual
/-- **A node's span starts at its first token or at `pe`.** The span starts at `pe`, or the
    word is nonempty and the span starts at the start of its first token. (`ptSpan` takes
    `pe` when the word is empty or the leftmost children derive the empty word; the theorem
    does not state which case applies.) -/
theorem ptSpan_startPos (pe : Pos) : {head : Sym} → {word : List (Positioned SG.Tok)} →
    (t : ParseTree head word) →
      (ptSpan pe t).startPos = pe ∨ (∃ tok rest, word = tok :: rest ∧ (ptSpan pe t).startPos = tok.span.startPos)
  | _, _, .terminal tok => .inr ⟨tok, [], rfl, rfl⟩
  | _, _, .nonTerminal _ ptl => by
      rw [ptSpan_nonTerminal]
      exact ptlSpans_head pe ptl

theorem ptlSpans_head (pe : Pos) : {heads : List Sym} → {word : List (Positioned SG.Tok)} →
    (ptl : ParseTreeList heads word) →
      (Span.fold pe (ptlSpans pe ptl)).startPos = pe ∨
        (∃ tok rest, word = tok :: rest ∧ (Span.fold pe (ptlSpans pe ptl)).startPos = tok.span.startPos)
  | _, _, .nil => .inl rfl
  | _, _, .cons (wordQ := wq) (wordT := wt) q t => by
      rw [ptlSpans_cons]
      cases hq : ptlSpans pe q with
      | cons s rest =>
          have ih := ptlSpans_head pe q
          rw [hq] at ih
          rcases ih with h | ⟨tok, r, hw, h⟩
          · exact .inl h
          · exact .inr ⟨tok, r ++ wt, by rw [hw]; rfl, h⟩
      | nil =>
          -- The earlier children have no span, so `q` is `nil`.
          cases q with
          | nil =>
              have ht := ptSpan_startPos pe t
              rcases ht with h | ⟨tok, r, hw, h⟩
              · exact .inl h
              · exact .inr ⟨tok, r, by rw [hw]; rfl, h⟩
          | cons q' t' => simp at hq
end

/-- A tree with an empty word has the empty span at `pe`. -/
theorem ptSpan_of_nil (pe : Pos) {head : Sym} (t : ParseTree head []) :
    ptSpan pe t = ⟨pe, pe⟩ := by
  have he := ptSpan_endPos pe t
  have hs := ptSpan_startPos pe t
  rcases hs with hs | ⟨_, _, hw, _⟩
  · cases h : ptSpan pe t
    rw [h] at he hs
    simp only at he hs
    rw [he, hs]
    rfl
  · cases hw

/-- The span facts of one node whose preceding token ends at `pe`: its span ends at the end
    of its word (at `pe` when the word is empty), and starts at `pe` or at the start of the
    first token of its word. -/
def SpanFacts (pe : Pos) (word : List (Positioned SG.Tok)) (sp : Span) : Prop :=
  sp.endPos = wordEnd pe word ∧
    (sp.startPos = pe ∨ ∃ tok rest, word = tok :: rest ∧ sp.startPos = tok.span.startPos)

mutual
/-- Every node of a tree satisfies `SpanFacts`, each at the end of the word before it. -/
def AllSpanFacts (pe : Pos) : {head : Sym} → {word : List (Positioned SG.Tok)} →
    ParseTree head word → Prop
  | _, _, .terminal tok => SpanFacts pe [tok] tok.span
  | _, _, .nonTerminal (word := w) _ ptl =>
      SpanFacts pe w (Span.fold pe (ptlSpans pe ptl)) ∧ AllSpanFactsL pe ptl

/-- Every node of a parse-tree list satisfies `SpanFacts`. -/
def AllSpanFactsL (pe : Pos) : {heads : List Sym} → {word : List (Positioned SG.Tok)} →
    ParseTreeList heads word → Prop
  | _, _, .nil => True
  | _, _, .cons (wordQ := wq) q t => AllSpanFactsL pe q ∧ AllSpanFacts (wordEnd pe wq) t
end

mutual
/-- **Every node's span is the span of its word.** In every tree, each node's span ends at
    the end of its last token (at the end `pe` of the token before it, when its word is
    empty), and starts at `pe` or at the start of its first token (`SpanFacts`). The parser
    takes `pe` when the word is empty or the leftmost children derive the empty word (the
    Rust convention); `SpanFacts` does not state which case applies. -/
theorem allSpanFacts (pe : Pos) : {head : Sym} → {word : List (Positioned SG.Tok)} →
    (t : ParseTree head word) → AllSpanFacts pe t
  | _, _, .terminal tok => by
      rw [AllSpanFacts.eq_def]
      exact ⟨rfl, .inr ⟨tok, [], rfl, rfl⟩⟩
  | _, _, .nonTerminal p ptl => by
      rw [AllSpanFacts.eq_def]
      refine ⟨⟨?_, ?_⟩, allSpanFactsL pe ptl⟩
      · have := ptSpan_endPos pe (Grammar.ParseTree.nonTerminal (G := SG.toGrammar) p ptl)
        rw [ptSpan_nonTerminal] at this
        exact this
      · have := ptSpan_startPos pe (Grammar.ParseTree.nonTerminal (G := SG.toGrammar) p ptl)
        rw [ptSpan_nonTerminal] at this
        exact this

theorem allSpanFactsL (pe : Pos) : {heads : List Sym} → {word : List (Positioned SG.Tok)} →
    (ptl : ParseTreeList heads word) → AllSpanFactsL pe ptl
  | _, _, .nil => by rw [AllSpanFactsL.eq_def]; trivial
  | _, _, .cons (wordQ := wq) q t => by
      rw [AllSpanFactsL.eq_def]
      exact ⟨allSpanFactsL pe q, allSpanFacts (wordEnd pe wq) t⟩
end

/-! ### The derived semantics -/

/-- The derived values of the children of a parse-tree list. -/
def ptlRVals : {heads : List Sym} → {word : List (Positioned SG.Tok)} →
    ParseTreeList heads word → RVals heads
  | _, _, .nil => .nil
  | _, _, .cons q t => .cons (Grammar.ptSem (G := SG.toGrammar) t) (ptlRVals q)

theorem ptlSem_collect {B : Type} : {heads : List Sym} → {word : List (Positioned SG.Tok)} →
    (ptl : ParseTreeList heads word) → (k : RVals heads → B) →
      Grammar.ptlSem (G := SG.toGrammar) ptl (collect heads k) = k (ptlRVals ptl)
  | _, _, .nil, k => by rw [Grammar.ptlSem.eq_def]; rfl
  | _ :: _, _, .cons q t, k => by
      rw [Grammar.ptlSem.eq_def]
      exact ptlSem_collect q (fun r => k (.cons (Grammar.ptSem (G := SG.toGrammar) t) r))

mutual
/-- **The derived semantics of a tree** is its span and its value: the verified
    interpreter run on `toGrammar` computes `ptSpan` and `ptSem`. -/
theorem ptSem_toGrammar : {head : Sym} → {word : List (Positioned SG.Tok)} →
    (t : ParseTree head word) →
      Grammar.ptSem (G := SG.toGrammar) t = fun pe => (ptSpan pe t, ptSem pe t)
  | _, _, .terminal tok => by
      funext pe
      rw [Grammar.ptSem.eq_def]
      simp only [ptSpan_terminal, ptSem_terminal]
      rfl
  | _, _, .nonTerminal p ptl => by
      funext pe
      rw [Grammar.ptSem.eq_def]
      simp only
      show Grammar.ptlSem (G := SG.toGrammar) ptl (readerAction p) pe = _
      unfold readerAction
      refine (congrFun (ptlSem_collect ptl _) pe).trans ?_
      obtain ⟨hs, _, ha⟩ := ptlRVals_spec ptl pe
      simp only [RVals.run_eq, ← RVals.apply_eval, hs, ha, ptSpan_nonTerminal, ptSem_nonTerminal]

theorem ptlRVals_spec : {heads : List Sym} → {word : List (Positioned SG.Tok)} →
    (ptl : ParseTreeList heads word) → (pe : Pos) →
      (ptlRVals ptl).spans pe = ptlSpans pe ptl ∧
      (ptlRVals ptl).endPos pe = wordEnd pe word ∧
      (∀ {A : Type} (act : arrowsRight A (heads.map SG.semT)),
        (ptlRVals ptl).apply pe act = ptlSem pe ptl act)
  | _, _, .nil, pe => ⟨rfl, rfl, fun act => by rw [ptlSem_nil]; rfl⟩
  | _ :: _, _, .cons (wordQ := wq) (wordT := wt) q t, pe => by
      obtain ⟨hs, he, ha⟩ := ptlRVals_spec q pe
      have ht := ptSem_toGrammar t
      refine ⟨?_, ?_, ?_⟩
      · show (ptlRVals q).spans pe ++ [(Grammar.ptSem (G := SG.toGrammar) t ((ptlRVals q).endPos pe)).1] = _
        rw [hs, he, ht, ptlSpans_cons]
      · show (Grammar.ptSem (G := SG.toGrammar) t ((ptlRVals q).endPos pe)).1.endPos = _
        rw [he, ht]
        simp only
        rw [ptSpan_endPos]
        exact (Positioned.wordEnd_append pe wq wt).symm
      · intro A act
        show (ptlRVals q).apply pe (act (Grammar.ptSem (G := SG.toGrammar) t ((ptlRVals q).endPos pe)).2) = _
        rw [ha, he, ht, ptlSem_cons]
end

theorem ptSem_toGrammar_apply {head : Sym} {word : List (Positioned SG.Tok)}
    (t : ParseTree head word) (pe : Pos) :
    Grammar.ptSem (G := SG.toGrammar) t pe = (ptSpan pe t, ptSem pe t) := by
  rw [ptSem_toGrammar]

/-! ### The generic theorems for span grammars -/

variable [A : Automaton (G := SG.toGrammarSig)]

/-- **Soundness.** If the verified interpreter accepts with the derived value `F`, the
    consumed prefix has a parse tree whose span and value at every `pe` are `F pe`. -/
theorem parseCorrect {S : Type} [AppStream S (Positioned SG.Tok)] (init : A.InitState)
    (s : S) (logN : Nat) :
    match Runtime.parse (G := SG.toGrammar) (S := S) init s logN with
    | .Parsed sem s' =>
        ∃ (word : List (Positioned SG.Tok)) (pt : ParseTree (.NT (A.startNt init)) word),
          s = AppStream.appList word s' ∧ ∀ pe, sem pe = (ptSpan pe pt, ptSem pe pt)
    | _ => True := by
  have h := Runtime.parseCorrect (G := SG.toGrammar) (S := S) init s logN
  revert h
  cases Runtime.parse (G := SG.toGrammar) (S := S) init s logN with
  | Parsed sem s' =>
      intro h
      obtain ⟨word, pt, hs, hsem⟩ := h
      refine ⟨word, pt, hs, fun pe => ?_⟩
      rw [← hsem, ptSem_toGrammar_apply]
  | _ => intro _; trivial

/-- **Completeness.** A parse tree of the start symbol is accepted with fuel at least its
    size, and the derived value is its span and value. -/
theorem parseComplete {S : Type} [AppStream S (Positioned SG.Tok)] (hComplete : Complete)
    (init : A.InitState) (logN : Nat) {word : List (Positioned SG.Tok)} (bufEnd : S)
    (tree : ParseTree (.NT (A.startNt init)) word) :
    match Runtime.parse (G := SG.toGrammar) (S := S) init (AppStream.appList word bufEnd) logN with
    | .Parsed sem rest =>
        (∀ pe, sem pe = (ptSpan pe tree, ptSem pe tree)) ∧ rest = bufEnd ∧
          Grammar.ptSize tree ≤ 2 ^ logN
    | .Timeout => 2 ^ logN < Grammar.ptSize tree
    | .Fail _ _ => False
    | .Err _ => False := by
  have h := Runtime.parseComplete (G := SG.toGrammar) (S := S) hComplete init logN bufEnd tree
  revert h
  cases Runtime.parse (G := SG.toGrammar) (S := S) init (AppStream.appList word bufEnd) logN with
  | Parsed sem rest =>
      intro h
      obtain ⟨hsem, hrest, hsize⟩ := h
      exact ⟨fun pe => by rw [hsem, ptSem_toGrammar_apply], hrest, hsize⟩
  | _ => intro h; exact h

/-- **Unambiguity.** Two parse trees of the start symbol over the same word have the
    same span and value. -/
theorem unambiguity (hComplete : Complete) [Inhabited SG.Tok] (init : A.InitState)
    {word : List (Positioned SG.Tok)} (tree1 tree2 : ParseTree (.NT (A.startNt init)) word)
    (pe : Pos) :
    ptSpan pe tree1 = ptSpan pe tree2 ∧ ptSem pe tree1 = ptSem pe tree2 := by
  letI : Inhabited (Positioned SG.Tok) := ⟨Positioned.dummy default⟩
  have h := Runtime.unambiguity (G := SG.toGrammar) hComplete init tree1 tree2
  rw [ptSem_toGrammar, ptSem_toGrammar] at h
  have := congrFun h pe
  simp only [Prod.mk.injEq] at this
  exact this

end SpanGrammar

end Runtime
