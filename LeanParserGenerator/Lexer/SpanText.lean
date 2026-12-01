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
The spans of a parse tree over a positioned tokenization, as text of the input
(docs/DESIGN.md §4.4, §6.1).

`SpanGrammar.allSpanFacts` relates each node's span to the tokens of its word, and
`PosLexing` relates each token to its lexeme in the input `s`. This file combines the two.
`AllNodeText act eof s pe t`: every leaf of `t` is a token with its lexeme in `s`
(`TokenLexeme`), and every inner node's span delimits a substring of `s` (`SpanIn`) and
satisfies `SpanFacts`. So the substring ends at the end of the node's word (at the end `pe`
of the token before the node when the word is empty), and starts at `pe` or at the start of
the lexeme of its first token. `SpanFacts` does not state which of the two applies; the
parser takes `pe` for an empty word or leftmost children that derive the empty word (the
Rust convention).

`PosLexing.allNodeText`: every tree over a `PosLexing` of `s` from `p` has
`AllNodeText … p.offset`.
-/
public import LeanParserGenerator.Lexer.Lexing
public import LeanParserGenerator.Runtime.SpanGrammar


@[expose] public section

namespace Lexer

open Runtime

/-! ### Ordered tokens -/

section Chain

variable {α : Type}

/-- The tokens of `w` start at or after `pe`, each starts before it ends, and each ends at or
    before the next one starts. -/
def Chain (pe : String.Pos.Raw) (w : List (Positioned α)) : Prop :=
  (∀ x ∈ w, pe ≤ x.span.startPos ∧ x.span.startPos ≤ x.span.endPos) ∧
    w.Pairwise (fun a b => a.span.endPos ≤ b.span.startPos)

/-- The end of a word is `pe` or the end of one of its tokens. -/
theorem wordEnd_cases (pe : String.Pos.Raw) :
    ∀ w : List (Positioned α), Positioned.wordEnd pe w = pe ∨
      ∃ y ∈ w, Positioned.wordEnd pe w = y.span.endPos
  | [] => .inl rfl
  | x :: w => by
      have hc : Positioned.wordEnd pe (x :: w) = Positioned.wordEnd x.span.endPos w := rfl
      rw [hc]
      rcases wordEnd_cases x.span.endPos w with h | ⟨y, hy, h⟩
      · exact .inr ⟨x, List.mem_cons_self, h⟩
      · exact .inr ⟨y, List.mem_cons_of_mem _ hy, h⟩

theorem Chain.wordEnd_ge {pe : String.Pos.Raw} :
    ∀ {w : List (Positioned α)}, Chain pe w →
      pe ≤ Positioned.wordEnd pe w ∧ ∀ x ∈ w, x.span.startPos ≤ Positioned.wordEnd pe w
  | [], _ => ⟨String.Pos.Raw.le_refl, fun _ h => by cases h⟩
  | x :: w, ⟨hx, hp⟩ => by
      have hc : Positioned.wordEnd pe (x :: w) = Positioned.wordEnd x.span.endPos w := rfl
      rw [hc]
      have hx0 := hx x List.mem_cons_self
      rw [List.pairwise_cons] at hp
      have ih := Chain.wordEnd_ge (pe := x.span.endPos) (w := w)
        ⟨fun y hy => ⟨hp.1 y hy, (hx y (List.mem_cons_of_mem _ hy)).2⟩, hp.2⟩
      have hxe : x.span.startPos ≤ Positioned.wordEnd x.span.endPos w :=
        String.Pos.Raw.le_trans hx0.2 ih.1
      refine ⟨String.Pos.Raw.le_trans hx0.1 hxe, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hxe
      · exact ih.2 y hy

theorem Chain.append {pe : String.Pos.Raw} {a b : List (Positioned α)} (h : Chain pe (a ++ b)) :
    Chain pe a ∧ Chain (Positioned.wordEnd pe a) b := by
  obtain ⟨hx, hp⟩ := h
  rw [List.pairwise_append] at hp
  refine ⟨⟨fun x h => hx x (List.mem_append_left _ h), hp.1⟩, ⟨fun x h => ?_, hp.2.1⟩⟩
  refine ⟨?_, (hx x (List.mem_append_right _ h)).2⟩
  rcases wordEnd_cases pe a with he | ⟨y, hy, he⟩
  · rw [he]; exact (hx x (List.mem_append_right _ h)).1
  · rw [he]; exact hp.2.2 y hy x h

end Chain

/-! ### Node spans as text -/

/-- `x` is the offset of a position of `s`. -/
abbrev PosIn (s : String) (x : String.Pos.Raw) : Prop := ∃ a : s.Pos, a.offset = x

theorem posIn_wordEnd {α : Type} {s : String} {pe : String.Pos.Raw} (hpe : PosIn s pe)
    {w : List (Positioned α)} (hw : ∀ x ∈ w, PosIn s x.span.endPos) :
    PosIn s (Positioned.wordEnd pe w) := by
  rcases wordEnd_cases pe w with he | ⟨y, hy, he⟩
  · rw [he]; exact hpe
  · rw [he]; exact hw y hy

variable [SG : SpanGrammar]

attribute [local instance] SpanGrammar.toGrammar

open SpanGrammar (ParseTree ParseTreeList ptSpan ptlSpans wordEnd SpanFacts)

/-- The text facts of one node with span `sp` and word `word`, after the token that ends at
    `pe`: `sp` delimits a substring of `s` (`SpanIn`), and `SpanFacts`: the substring ends at
    the end of the last token of `word` (at `pe` when `word` is empty), and starts at `pe` or
    at the start of the first token of `word`. -/
def NodeText (s : String) (pe : String.Pos.Raw) (word : List (Positioned SG.Tok)) (sp : Span) :
    Prop :=
  SpanIn s sp ∧ SpanFacts pe word sp

mutual
/-- Every leaf of a tree is a token with its lexeme in `s` (`TokenLexeme`), and every inner
    node satisfies `NodeText`, each at the end of the word before it. -/
def AllNodeText (act : Nat → String → Act SG.Tok) (eof : Option SG.Tok) (s : String)
    (pe : String.Pos.Raw) : {head : SpanGrammar.Sym} → {word : List (Positioned SG.Tok)} →
    ParseTree head word → Prop
  | _, _, .terminal tok => TokenLexeme act eof s tok
  | _, _, .nonTerminal (word := w) _ ptl =>
      NodeText s pe w (Span.fold pe (ptlSpans pe ptl)) ∧ AllNodeTextL act eof s pe ptl

/-- Every node of a parse-tree list satisfies `AllNodeText`. -/
def AllNodeTextL (act : Nat → String → Act SG.Tok) (eof : Option SG.Tok) (s : String)
    (pe : String.Pos.Raw) : {heads : List SpanGrammar.Sym} → {word : List (Positioned SG.Tok)} →
    ParseTreeList heads word → Prop
  | _, _, .nil => True
  | _, _, .cons (wordQ := wq) q t =>
      AllNodeTextL act eof s pe q ∧ AllNodeText act eof s (wordEnd pe wq) t
end

/-- `SpanFacts` of a node over ordered tokens of `s` give a substring of `s`. -/
theorem nodeText_of_spanFacts {act : Nat → String → Act SG.Tok} {eof : Option SG.Tok}
    {s : String} {pe : String.Pos.Raw} (hpe : PosIn s pe) {w : List (Positioned SG.Tok)}
    (hw : ∀ x ∈ w, TokenLexeme act eof s x) (hc : Chain pe w) {sp : Span}
    (hf : SpanFacts pe w sp) : NodeText s pe w sp := by
  refine ⟨?_, hf⟩
  obtain ⟨hend, hstart⟩ := hf
  have hge := Chain.wordEnd_ge hc
  obtain ⟨b, hb⟩ := posIn_wordEnd hpe (fun x hx => let ⟨_, b, _, hb, _⟩ := hw x hx; ⟨b, hb⟩)
  rcases hstart with hs | ⟨tok, rest, rfl, hs⟩
  · obtain ⟨a, ha⟩ := hpe
    refine ⟨a, b, by rw [ha, hs], by rw [hb, hend], ?_⟩
    show a.offset ≤ b.offset
    rw [ha, hb]; exact hge.1
  · obtain ⟨a, _, ha, _⟩ := hw tok List.mem_cons_self
    refine ⟨a, b, by rw [ha, hs], by rw [hb, hend], ?_⟩
    show a.offset ≤ b.offset
    rw [ha, hb]; exact hge.2 tok List.mem_cons_self

mutual
/-- **Node spans as text.** In a tree whose word is ordered tokens of `s` with their lexemes,
    after the position `pe` of `s`, every node satisfies `AllNodeText`. -/
theorem allNodeText {act : Nat → String → Act SG.Tok} {eof : Option SG.Tok} {s : String} :
    (pe : String.Pos.Raw) → PosIn s pe → {head : SpanGrammar.Sym} →
    {word : List (Positioned SG.Tok)} → (t : ParseTree head word) →
    (∀ x ∈ word, TokenLexeme act eof s x) → Chain pe word → AllNodeText act eof s pe t
  | _, _, _, _, .terminal tok, hw, _ => by
      rw [AllNodeText.eq_def]
      exact hw tok List.mem_cons_self
  | pe, hpe, _, _, .nonTerminal p ptl, hw, hc => by
      rw [AllNodeText.eq_def]
      have hf := (SpanGrammar.allSpanFacts pe (Grammar.ParseTree.nonTerminal (G := SG.toGrammar) p ptl))
      rw [SpanGrammar.AllSpanFacts.eq_def] at hf
      exact ⟨nodeText_of_spanFacts hpe hw hc hf.1, allNodeTextL pe hpe ptl hw hc⟩

theorem allNodeTextL {act : Nat → String → Act SG.Tok} {eof : Option SG.Tok} {s : String} :
    (pe : String.Pos.Raw) → PosIn s pe → {heads : List SpanGrammar.Sym} →
    {word : List (Positioned SG.Tok)} → (ptl : ParseTreeList heads word) →
    (∀ x ∈ word, TokenLexeme act eof s x) → Chain pe word → AllNodeTextL act eof s pe ptl
  | _, _, _, _, .nil, _, _ => by rw [AllNodeTextL.eq_def]; trivial
  | pe, hpe, _, _, .cons (wordQ := wq) (wordT := wt) q t, hw, hc => by
      rw [AllNodeTextL.eq_def]
      have hc' := Chain.append hc
      exact ⟨allNodeTextL pe hpe q (fun x hx => hw x (List.mem_append_left _ hx)) hc'.1,
        allNodeText (wordEnd pe wq)
          (posIn_wordEnd hpe (fun x hx =>
            let ⟨_, b, _, hb, _⟩ := hw x (List.mem_append_left _ hx); ⟨b, hb⟩))
          t (fun x hx => hw x (List.mem_append_right _ hx)) hc'.2⟩
end

/-- **Node spans of a tree over a positioned tokenization.** Every tree whose word is the
    `PosLexing` of `s` from `p` satisfies `AllNodeText` at `p`. -/
theorem PosLexing.allNodeText {rules : Array Regex} {act : Nat → String → Act SG.Tok}
    {eof : Option SG.Tok} {s : String} {p : s.Pos} {ts : List (Positioned SG.Tok)}
    (h : PosLexing rules act eof s p ts) {head : SpanGrammar.Sym} (t : ParseTree head ts) :
    AllNodeText act eof s p.offset t := by
  obtain ⟨hall, hpair⟩ := PosLexing.spans_ordered h
  exact Lexer.allNodeText p.offset ⟨p, rfl⟩ t (PosLexing.tokenLexeme h)
    ⟨fun x hx => ⟨(hall x hx).1, (hall x hx).2.1⟩, hpair⟩

end Lexer
