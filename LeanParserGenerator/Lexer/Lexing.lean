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
Completeness and uniqueness of single-mode maximal-munch tokenization, at the level of
characters and at the level of byte positions (docs/DESIGN.md §9.8).

`Lexer.Tokenization` (`Lexer/Spec.lean`) is a `Prop` with no data, so it has nothing to be
unique about. This file adds two derivations that carry their data:

  * `Lexing rules cs steps`: `cs` splits into maximal-munch steps `(rule, len)`. Each step
    consumes at most the remaining input. `Lexing.unique`: the steps are determined by
    `cs` (from `matchStep_unique`). `lexingTokens` is the token list the actions emit.
    `tokenize_complete`: a `Lexing` of the input makes `tokenize` succeed with
    `lexingTokens`. `tokenize_lexing` is the converse with data.
  * `PosLexing rules act eof s p ts`: the same over byte positions of a `String`. Each
    step goes from `p` to `q`, its lexeme is `s.extract p q`, and an emitted token has the
    span `⟨p.offset, q.offset⟩`. A step whose action emits nothing is a skip, so the bytes
    between two consecutive tokens are consumed by skip steps. The end-of-input token has
    the empty span at the end. `tokenizeFlatStrPos_posLexing` and
    `posLexing_tokenizeFlatStrPos`: the positioned flat tokenizer computes exactly the
    `PosLexing` of its input. `PosLexing.unique` and `PosLexing.spans_ordered` follow.

All theorems are for one validated mode whose actions keep the mode stack put, the
condition of `tokenize_sound`.
-/
public import LeanParserGenerator.Lexer.LexerSound
public import LeanParserGenerator.Lexer.FlatTokenize
public import LeanParserGenerator.Lexer.FlatScan


@[expose] public section

namespace Lexer

variable {Tok : Type}

/-! ### Character-level derivations with steps -/

/-- A maximal-munch tokenization of `cs` by `rules`, with its steps `(rule, len)`. Each step
    is the maximal-munch winner at its position (`MatchStep`) and consumes at most the
    remaining input. -/
inductive Lexing (rules : Array Regex) : List Char → List (Nat × Nat) → Prop
  | nil : Lexing rules [] []
  | cons {cs : List Char} {rule len : Nat} {steps : List (Nat × Nat)} :
      MatchStep rules cs rule len → len ≤ cs.length →
      Lexing rules (cs.drop len) steps → Lexing rules cs ((rule, len) :: steps)

/-- A `Lexing` is a `Tokenization`. -/
theorem Lexing.tokenization {rules : Array Regex} {cs : List Char} {steps : List (Nat × Nat)}
    (h : Lexing rules cs steps) : Tokenization rules cs := by
  induction h with
  | nil => exact .nil
  | cons hms _ _ ih => exact .cons hms ih

/-- **Uniqueness of the maximal-munch tokenization.** The steps of a `Lexing` of `cs` are
    determined by `cs`. -/
theorem Lexing.unique {rules : Array Regex} {cs : List Char} {s₁ s₂ : List (Nat × Nat)}
    (h₁ : Lexing rules cs s₁) (h₂ : Lexing rules cs s₂) : s₁ = s₂ := by
  induction h₁ generalizing s₂ with
  | nil =>
      cases h₂ with
      | nil => rfl
      | cons hms hle _ => exact absurd (Nat.lt_of_lt_of_le hms.lenPos hle) (by simp)
  | cons hms₁ hle₁ _ ih =>
      cases h₂ with
      | nil => exact absurd (Nat.lt_of_lt_of_le hms₁.lenPos hle₁) (by simp)
      | cons hms₂ hle₂ t₂ =>
          obtain ⟨hr, hl⟩ := matchStep_unique hms₁ hms₂ hle₁ hle₂
          subst hr hl
          rw [ih t₂]

/-- The tokens emitted by the steps of a single-mode run in mode `m` (no end-of-input
    token). -/
def lexingTokensAux (c : Compiled Tok) (m : Nat) : List Char → List (Nat × Nat) → List Tok
  | _, [] => []
  | cs, (rule, len) :: steps =>
      (match (((c.acts.getD m #[]).getD rule (fun _ => {})) (String.ofList (cs.take len))).emit with
       | some tok => [tok]
       | none => []) ++ lexingTokensAux c m (cs.drop len) steps

/-- The tokens of a `Lexing` of `cs` in mode `m`, followed by the end-of-input token. -/
def lexingTokens (c : Compiled Tok) (m : Nat) (cs : List Char) (steps : List (Nat × Nat)) :
    List Tok :=
  lexingTokensAux c m cs steps ++ c.eofToken.toList

/-- The loop of `tokenize` follows a `Lexing`, with enough fuel. -/
theorem tokenizeAuxDFA_of_lexing {rules : Array Regex} {dfa : DFA} {cert : LexCert}
    (hval : validate rules dfa cert = true) (c : Compiled Tok) (m : Nat)
    (hdfa : c.dfas.getD m default = dfa)
    (hstay : ∀ (s : String) (rule : Nat),
      (((c.acts.getD m #[]).getD rule (fun _ => {})) s).trans = Trans.stay)
    {cs : List Char} {steps : List (Nat × Nat)} (h : Lexing rules cs steps) :
    ∀ (fuel pos : Nat) (acc : List Tok), cs.length < fuel →
      tokenizeAuxDFA c fuel cs pos [m] acc =
        .ok (acc.reverse ++ lexingTokensAux c m cs steps ++ c.eofToken.toList) := by
  induction h with
  | nil =>
      intro fuel pos acc hf
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
      simp only [tokenizeAuxDFA, lexingTokensAux, List.append_nil]
      cases c.eofToken with
      | none => simp
      | some tok => simp
  | @cons cs rule len steps hms hle _ ih =>
      intro fuel pos acc hf
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      obtain ⟨ch, cs', rfl⟩ : ∃ ch cs', cs = ch :: cs' := by
        cases cs with
        | nil => exact absurd (Nat.lt_of_lt_of_le hms.lenPos hle) (by simp)
        | cons ch cs' => exact ⟨ch, cs', rfl⟩
      have hscan : DFA.scan dfa (ch :: cs') = some (rule, len) := scan_of_matchStep hval hms hle
      have hlen0 : len ≠ 0 := Nat.pos_iff_ne_zero.mp hms.lenPos
      rw [tokenizeAuxDFA_cons]
      simp only [List.headD_cons, hdfa, hscan, hlen0, ite_false]
      have htr := hstay (String.ofList ((ch :: cs').take len)) rule
      simp only [htr]
      have hf' : ((ch :: cs').drop len).length < f := by
        simp only [List.length_drop, List.length_cons] at hf ⊢; have := hms.lenPos; omega
      rw [ih f (pos + len) _ hf']
      simp only [lexingTokensAux]
      cases (((c.acts.getD m #[]).getD rule (fun _ => {})) (String.ofList ((ch :: cs').take len))).emit with
      | none => simp
      | some tok => simp

/-- **Completeness of `tokenize` (single mode).** If the start mode is validated for
    `rules`, its actions keep the mode stack put, and `input` has a maximal-munch `Lexing`
    with steps `steps`, then `tokenize` succeeds with the tokens of those steps. -/
theorem tokenize_complete {rules : Array Regex} {dfa : DFA} {cert : LexCert}
    (hval : validate rules dfa cert = true) (c : Compiled Tok)
    (hdfa : c.dfas.getD c.start default = dfa)
    (hstay : ∀ (s : String) (rule : Nat),
      (((c.acts.getD c.start #[]).getD rule (fun _ => {})) s).trans = Trans.stay)
    {input : String} {steps : List (Nat × Nat)} (h : Lexing rules input.toList steps) :
    tokenize c input = .ok (lexingTokens c c.start input.toList steps) := by
  simp only [tokenize]
  rw [tokenizeAuxDFA_of_lexing hval c c.start hdfa hstay h _ 0 [] (by omega)]
  simp [lexingTokens]

/-- The loop of `tokenize` succeeds only along a `Lexing`. -/
theorem lexing_of_tokenizeAuxDFA {rules : Array Regex} {dfa : DFA} {cert : LexCert}
    (hval : validate rules dfa cert = true) (c : Compiled Tok) (m : Nat)
    (hdfa : c.dfas.getD m default = dfa)
    (hstay : ∀ (s : String) (rule : Nat),
      (((c.acts.getD m #[]).getD rule (fun _ => {})) s).trans = Trans.stay) :
    ∀ (fuel : Nat) (cs : List Char) (pos : Nat) (acc toks : List Tok),
      tokenizeAuxDFA c fuel cs pos [m] acc = .ok toks →
      ∃ steps, Lexing rules cs steps ∧
        toks = acc.reverse ++ lexingTokensAux c m cs steps ++ c.eofToken.toList
  | 0, _, _, _, _, h => by simp [tokenizeAuxDFA] at h
  | _ + 1, [], _, acc, toks, h => by
      refine ⟨[], .nil, ?_⟩
      simp only [tokenizeAuxDFA] at h
      cases he : c.eofToken with
      | none => rw [he] at h; simp at h; simp [h, lexingTokensAux]
      | some tok => rw [he] at h; simp at h; simp [← h, lexingTokensAux]
  | fuel + 1, ch :: cs, pos, acc, toks, h => by
      rw [tokenizeAuxDFA_cons] at h
      simp only [List.headD_cons, hdfa] at h
      cases hscan : DFA.scan dfa (ch :: cs) with
      | none => rw [hscan] at h; simp at h
      | some p =>
          obtain ⟨rule, len⟩ := p
          rw [hscan] at h
          by_cases hlen : len = 0
          · simp [hlen] at h
          · have hms : MatchStep rules (ch :: cs) rule len :=
              scan_matchStep hval hscan (Nat.pos_of_ne_zero hlen)
            have hle : len ≤ (ch :: cs).length := scan_len_le dfa _ rule len hscan
            simp only [hlen, ite_false, hstay (String.ofList ((ch :: cs).take len)) rule] at h
            obtain ⟨steps, hl, ht⟩ := lexing_of_tokenizeAuxDFA hval c m hdfa hstay fuel _ _ _ toks h
            refine ⟨(rule, len) :: steps, .cons hms hle hl, ?_⟩
            rw [ht]
            simp only [lexingTokensAux]
            cases (((c.acts.getD m #[]).getD rule (fun _ => {})) (String.ofList ((ch :: cs).take len))).emit with
            | none => simp
            | some tok => simp

/-- **Soundness of `tokenize` with steps.** A successful `tokenize` gives a `Lexing` of the
    input whose tokens are the result. -/
theorem tokenize_lexing {rules : Array Regex} {dfa : DFA} {cert : LexCert}
    (hval : validate rules dfa cert = true) (c : Compiled Tok)
    (hdfa : c.dfas.getD c.start default = dfa)
    (hstay : ∀ (s : String) (rule : Nat),
      (((c.acts.getD c.start #[]).getD rule (fun _ => {})) s).trans = Trans.stay)
    {input : String} {toks : List Tok} (h : tokenize c input = .ok toks) :
    ∃ steps, Lexing rules input.toList steps ∧ toks = lexingTokens c c.start input.toList steps := by
  simp only [tokenize] at h
  obtain ⟨steps, hl, ht⟩ := lexing_of_tokenizeAuxDFA hval c c.start hdfa hstay _ _ _ _ _ h
  exact ⟨steps, hl, by simpa [lexingTokens] using ht⟩

/-! ### The flat positioned tokenizer, at the level of values -/

/-- **Completeness of the positioned flat tokenizer.** A `Lexing` of the input makes
    `tokenizeFlatStrPos` succeed, and the token values are the tokens of the steps. The
    hypotheses are those of `tokenizeFlatStrPos_sound`. -/
theorem tokenizeFlatStrPos_complete [Inhabited Tok] (cf : CompiledFlat Tok) (fa : FastActs Tok)
    (hagree : fa.Agrees cf.base.acts) {rules : Array Regex} {dfa : DFA} {cert : LexCert}
    (hval : validate rules dfa cert = true) (hdfa : cf.base.dfas.getD cf.base.start default = dfa)
    (hflat : flatValidate (cf.flats.getD cf.base.start default) dfa = true)
    (hpos : 0 < dfa.states.size)
    (hstay : ∀ r, (fa.get cf.base.start r).trans = .stay)
    (htext : ∀ r, cf.needsText cf.base.start r = false →
      ∀ s, (fa.get cf.base.start r).toAct s = (fa.get cf.base.start r).toAct "")
    {input : String} {steps : List (Nat × Nat)} (h : Lexing rules input.toList steps) :
    ∃ ts, tokenizeFlatStrPos cf input = .ok ts ∧
      ts.map (·.val) = lexingTokens cf.base cf.base.start input.toList steps := by
  have hstay' : ∀ (s : String) (rule : Nat),
      (((cf.base.acts.getD cf.base.start #[]).getD rule (fun _ => {})) s).trans = Trans.stay := by
    intro s rule
    rw [hagree]
    exact hstay rule
  have htext' : ∀ (rule : Nat), cf.needsText cf.base.start rule = false →
      ∀ (s : String), ((cf.base.acts.getD cf.base.start #[]).getD rule (fun _ => {})) s
        = ((cf.base.acts.getD cf.base.start #[]).getD rule (fun _ => {})) "" := by
    intro rule hr s
    rw [hagree, hagree]
    exact htext rule hr s
  have hspec := tokenize_complete hval cf.base hdfa hstay' h
  have hbare : tokenizeFlatStr cf input = .ok (lexingTokens cf.base cf.base.start input.toList steps) := by
    rw [tokenizeFlatStr_eq_tokenize cf (by rw [hdfa]; exact hflat) (by rw [hdfa]; exact hpos)
      hstay' htext' input]
    exact hspec
  rw [← tokenizeFlatStrPos_val] at hbare
  cases hp : tokenizeFlatStrPos cf input with
  | error e => rw [hp] at hbare; cases hbare
  | ok ts =>
      rw [hp] at hbare
      exact ⟨ts, rfl, by simpa [Except.map] using hbare⟩

/-! ### Derivations over byte positions -/

open String in
/-- Two positions with the same remaining characters are equal. -/
theorem charsFrom_inj {s : String} {p q : s.Pos} (h : charsFrom p = charsFrom q) : p = q := by
  have h1 : (s.sliceFrom p).copy = (s.sliceFrom q).copy := String.toList_inj.mp h
  have h2 := congrArg String.utf8ByteSize h1
  rw [Slice.utf8ByteSize_copy, Slice.utf8ByteSize_copy, utf8ByteSize_sliceFrom,
    utf8ByteSize_sliceFrom] at h2
  have hp : p.offset.byteIdx ≤ s.utf8ByteSize := by simp
  have hq : q.offset.byteIdx ≤ s.utf8ByteSize := by simp
  apply String.Pos.ext
  apply String.Pos.Raw.ext
  omega

/-- The action of rule `rule` in mode `m` of a compiled lexer. -/
abbrev modeAct (c : Compiled Tok) (m : Nat) (rule : Nat) : String → Act Tok :=
  (c.acts.getD m #[]).getD rule (fun _ => {})

/-- The token an action emits for the lexeme `[p, q)`, with the span `⟨p.offset, q.offset⟩`;
    nothing for a skip. -/
def emitAt {s : String} (a : Act Tok) (p q : s.Pos) : List (Runtime.Positioned Tok) :=
  match a.emit with
  | some t => [⟨t, ⟨p.offset, q.offset⟩⟩]
  | none => []

/-- The positioned maximal-munch tokenization of `s` from position `p`, for one mode with
    rules `rules` and actions `act`, ending with the end-of-input token `eof` (if any) at the
    empty span at the end of `s`. A step from `p` to `q` is the maximal-munch winner
    `(rule, len)` on the characters at `p`; `q` is the position `len` characters further, its
    lexeme is `s.extract p q`, and the token it emits, if any, has the span
    `⟨p.offset, q.offset⟩`. -/
inductive PosLexing (rules : Array Regex) (act : Nat → String → Act Tok) (eof : Option Tok)
    (s : String) : s.Pos → List (Runtime.Positioned Tok) → Prop
  | done : PosLexing rules act eof s s.endPos
      (eof.toList.map fun t => ⟨t, Runtime.Span.point s.endPos.offset⟩)
  | step {p q : s.Pos} {rule len : Nat} {rest : List (Runtime.Positioned Tok)} :
      MatchStep rules (charsFrom p) rule len → len ≤ (charsFrom p).length →
      p ≤ q → charsFrom q = (charsFrom p).drop len →
      PosLexing rules act eof s q rest →
      PosLexing rules act eof s p (emitAt (act rule (s.extract p q)) p q ++ rest)

/-- **Uniqueness.** The positioned tokenization of `s` from `p` is determined by `s` and `p`. -/
theorem PosLexing.unique {rules : Array Regex} {act : Nat → String → Act Tok} {eof : Option Tok}
    {s : String} {p : s.Pos} {ts₁ ts₂ : List (Runtime.Positioned Tok)}
    (h₁ : PosLexing rules act eof s p ts₁) (h₂ : PosLexing rules act eof s p ts₂) : ts₁ = ts₂ := by
  induction h₁ generalizing ts₂ with
  | done =>
      cases h₂ with
      | done => rfl
      | step hms hle _ _ _ =>
          rw [charsFrom_endPos] at hle
          exact absurd (Nat.lt_of_lt_of_le hms.lenPos hle) (by simp)
  | @step p q rule len rest hms₁ hle₁ _ hq₁ _ ih =>
      cases h₂ with
      | done =>
          rw [charsFrom_endPos] at hle₁
          exact absurd (Nat.lt_of_lt_of_le hms₁.lenPos hle₁) (by simp)
      | @step _ q₂ rule₂ len₂ rest₂ hms₂ hle₂ _ hq₂ t₂ =>
          obtain ⟨hr, hl⟩ := matchStep_unique hms₁ hms₂ hle₁ hle₂
          subst hr hl
          have hq : q = q₂ := charsFrom_inj (hq₁.trans hq₂.symm)
          subst hq
          rw [ih t₂]

/-- **Spans are ordered.** In a positioned tokenization from `p`, every token's span starts
    at or after `p` and does not end before it starts, and each token ends at or before the
    next one starts. -/
theorem PosLexing.spans_ordered {rules : Array Regex} {act : Nat → String → Act Tok}
    {eof : Option Tok} {s : String} {p : s.Pos} {ts : List (Runtime.Positioned Tok)}
    (h : PosLexing rules act eof s p ts) :
    (∀ t ∈ ts, p.offset ≤ t.span.startPos ∧ t.span.startPos ≤ t.span.endPos ∧
        t.span.endPos ≤ s.endPos.offset) ∧
      ts.Pairwise (fun a b => a.span.endPos ≤ b.span.startPos) := by
  induction h with
  | done =>
      cases eof with
      | none => simp
      | some t =>
          refine ⟨?_, by simp⟩
          intro x hx
          simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at hx
          subst hx
          exact ⟨String.Pos.Raw.le_refl, String.Pos.Raw.le_refl, String.Pos.Raw.le_refl⟩
  | @step p q rule len rest _ _ hpq _ _ ih =>
      obtain ⟨hall, hpair⟩ := ih
      have hpq' : p.offset ≤ q.offset := hpq
      have hqe : q.offset ≤ s.endPos.offset := String.Pos.le_endPos q
      unfold emitAt
      cases (act rule (s.extract p q)).emit with
      | none =>
          refine ⟨fun t ht => ?_, hpair⟩
          obtain ⟨h1, h2, h3⟩ := hall t ht
          exact ⟨String.Pos.Raw.le_trans hpq' h1, h2, h3⟩
      | some tok =>
          refine ⟨?_, ?_⟩
          · intro t ht
            rcases List.mem_cons.mp ht with ht | ht
            · subst ht; exact ⟨String.Pos.Raw.le_refl, hpq', hqe⟩
            · obtain ⟨h1, h2, h3⟩ := hall t ht
              exact ⟨String.Pos.Raw.le_trans hpq' h1, h2, h3⟩
          · exact List.Pairwise.cons (fun t ht => (hall t ht).1) hpair

/-- The span `sp` delimits a substring of `s`: its ends are positions `a ≤ b` of `s`. The
    substring is `s.extract a b`. -/
def SpanIn (s : String) (sp : Runtime.Span) : Prop :=
  ∃ a b : s.Pos, a.offset = sp.startPos ∧ b.offset = sp.endPos ∧ a ≤ b

/-- The token `t` and its lexeme in `s`: the span of `t` is `[a, b)` for positions `a ≤ b` of
    `s`, and either the action of some rule on the lexeme `s.extract a b` emits `t`, or `t` is
    the end-of-input token `eof` at the empty span at the end of `s`. -/
def TokenLexeme (act : Nat → String → Act Tok) (eof : Option Tok) (s : String)
    (t : Runtime.Positioned Tok) : Prop :=
  ∃ a b : s.Pos, a.offset = t.span.startPos ∧ b.offset = t.span.endPos ∧ a ≤ b ∧
    ((∃ rule, (act rule (s.extract a b)).emit = some t.val) ∨
      (a = s.endPos ∧ b = s.endPos ∧ eof = some t.val))

theorem TokenLexeme.spanIn {act : Nat → String → Act Tok} {eof : Option Tok} {s : String}
    {t : Runtime.Positioned Tok} (h : TokenLexeme act eof s t) : SpanIn s t.span :=
  let ⟨a, b, ha, hb, hab, _⟩ := h
  ⟨a, b, ha, hb, hab⟩

/-- **Every token is its lexeme.** Each token of a positioned tokenization has the span of
    its lexeme, which its rule's action emits it from (or it is the end-of-input token). -/
theorem PosLexing.tokenLexeme {rules : Array Regex} {act : Nat → String → Act Tok}
    {eof : Option Tok} {s : String} {p : s.Pos} {ts : List (Runtime.Positioned Tok)}
    (h : PosLexing rules act eof s p ts) : ∀ t ∈ ts, TokenLexeme act eof s t := by
  induction h with
  | done =>
      intro t ht
      cases eof with
      | none => cases ht
      | some e =>
          simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at ht
          subst ht
          exact ⟨s.endPos, s.endPos, rfl, rfl, String.Pos.le_refl _, .inr ⟨rfl, rfl, rfl⟩⟩
  | @step p q rule len rest _ _ hpq _ _ ih =>
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · unfold emitAt at ht
        cases he : (act rule (s.extract p q)).emit with
        | none => rw [he] at ht; cases ht
        | some tok =>
            rw [he, List.mem_singleton] at ht
            subst ht
            exact ⟨p, q, rfl, rfl, hpq, .inl ⟨rule, he⟩⟩
      · exact ih t ht

/-- **The end-of-input token is last, and only there.** In a positioned tokenization ending
    with `eof`, every other token satisfies `P` when every token an action emits does. -/
theorem PosLexing.eof_last {rules : Array Regex} {act : Nat → String → Act Tok} {eof : Tok}
    {s : String} {p : s.Pos} {ts : List (Runtime.Positioned Tok)} (P : Tok → Prop)
    (hact : ∀ rule lexeme t, (act rule lexeme).emit = some t → P t)
    (h : PosLexing rules act (some eof) s p ts) :
    ∃ ts0, ts = ts0 ++ [⟨eof, Runtime.Span.point s.endPos.offset⟩] ∧ ∀ t ∈ ts0, P t.val := by
  induction h with
  | done => exact ⟨[], rfl, fun _ ht => by cases ht⟩
  | @step p q rule len rest _ _ _ _ _ ih =>
      obtain ⟨ts0, hts, hP⟩ := ih
      refine ⟨emitAt (act rule (s.extract p q)) p q ++ ts0, by rw [hts, List.append_assoc], ?_⟩
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · unfold emitAt at ht
        cases he : (act rule (s.extract p q)).emit with
        | none => rw [he] at ht; cases ht
        | some tok =>
            rw [he, List.mem_singleton] at ht
            subst ht
            exact hact rule _ tok he
      · exact hP t ht

/-- A property of every token a fast action table emits holds of every token the closure
    actions it agrees with emit. -/
theorem modeAct_emit_of_agrees [Inhabited Tok] (c : Compiled Tok) (fa : FastActs Tok)
    (hagree : fa.Agrees c.acts) (P : Tok → Prop)
    (hP : ∀ m r, (fa.get m r).emit = true → ∀ s, P ((fa.get m r).tok s)) (m : Nat) :
    ∀ rule lexeme t, (modeAct c m rule lexeme).emit = some t → P t := by
  intro rule lexeme t he
  have hd : modeAct c m rule lexeme = (fa.get m rule).toAct lexeme := hagree m rule lexeme
  rw [hd] at he
  simp only [FastAct.toAct] at he
  cases hf : (fa.get m rule).emit with
  | false => rw [hf] at he; cases he
  | true =>
      rw [hf] at he
      simp only [Bool.cond_true, Option.some.injEq] at he
      rw [← he]
      exact hP m rule hf lexeme

/-- The lexeme the flat loop passes to an action is the extract, up to the text
    independence of the action. -/
private theorem matched_eq [Inhabited Tok] (cf : CompiledFlat Tok) (m : Nat)
    (htext : ∀ (rule : Nat), cf.needsText m rule = false →
      ∀ (s : String), modeAct cf.base m rule s = modeAct cf.base m rule "")
    (s : String) (rule : Nat) (p q : s.Pos) :
    ((cf.base.acts.getD m #[]).getD rule (fun _ => {}))
        (bif cf.needsText m rule then s.extract p q else "") =
      ((cf.base.acts.getD m #[]).getD rule (fun _ => {})) (s.extract p q) := by
  cases hn : cf.needsText m rule with
  | true => rfl
  | false =>
      simp only [Bool.cond_false]
      exact (htext rule hn (s.extract p q)).symm

/-- One scan step of the flat loop, read off the derivative scanner. -/
private theorem scan_facts (dfa : DFA) (s : String) (p : s.Pos) (rule len : Nat) (q : s.Pos)
    (hsc : DFA.scanStr dfa p = some (rule, len, q)) :
    DFA.scan dfa (charsFrom p) = some (rule, len) ∧
      charsFrom q = (charsFrom p).drop len ∧ p ≤ q := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← scanStr_eq_scan_at, hsc]; rfl
  · apply scanStrGo_pos dfa (charsFrom p) (s.utf8ByteSize + 1) 0 p 0 none
      (by have := charsFrom_length_le_byteSize p; omega) rfl (by intro rb lb pb hb; simp at hb)
      rule len q
    rw [DFA.scanStr] at hsc; exact hsc
  · apply scanStrGo_pos_le dfa p (s.utf8ByteSize + 1) 0 p 0 none
      (String.Pos.le_refl _) (by intro rb lb pb hb; simp at hb) rule len q
    rw [DFA.scanStr] at hsc; exact hsc

section FlatPos

variable [Inhabited Tok] (cf : CompiledFlat Tok) (m : Nat) {rules : Array Regex} {cert : LexCert}
  (hval : validate rules (cf.base.dfas.getD m default) cert = true)
  (hflat : flatValidate (cf.flats.getD m default) (cf.base.dfas.getD m default) = true)
  (hstartm : 0 < (cf.base.dfas.getD m default).states.size)
  (hstay : ∀ (s : String) (rule : Nat),
    (((cf.base.acts.getD m #[]).getD rule (fun _ => {})) s).trans = Trans.stay)
  (htext : ∀ (rule : Nat), cf.needsText m rule = false →
      ∀ (s : String), modeAct cf.base m rule s = modeAct cf.base m rule "")
include hval hflat hstartm hstay htext

/-- **Soundness of the flat positioned loop.** A successful run from `p` in mode `m` is the
    positioned tokenization from `p`, after the accumulator. -/
theorem posLexing_of_tokenizeFlatStrPosAux (s : String) :
    ∀ (fuel : Nat) (p : s.Pos) (cpos : Nat) (acc ts : List (Runtime.Positioned Tok)),
      tokenizeFlatStrPosAux cf s fuel p cpos [m] acc = .ok ts →
      ∃ rest, PosLexing rules (modeAct cf.base m) cf.base.eofToken s p rest ∧
        ts = acc.reverse ++ rest := by
  obtain ⟨hstep, hacc, hrange⟩ := agreements_of_flatValidate _ _ hflat
  intro fuel
  induction fuel with
  | zero => intro p cpos acc ts h; simp [tokenizeFlatStrPosAux] at h
  | succ fuel ih =>
    intro p cpos acc ts h
    unfold tokenizeFlatStrPosAux at h
    by_cases hend : p = s.endPos
    · subst hend
      simp only [dite_true] at h
      refine ⟨_, .done, ?_⟩
      cases he : cf.base.eofToken with
      | none => rw [he] at h; simp at h; simp [h]
      | some tok => rw [he] at h; simp at h; simp [← h]
    · simp only [hend, dite_false] at h
      rw [DFA.ScanRes.elim_eq] at h
      have hR : (DFA.flatScanStrR (cf.flats.getD m default) p).toOption
          = DFA.flatScanStr (cf.flats.getD m default) p := rfl
      simp only [List.headD_cons] at h
      rw [hR, flatScanStr_eq_scanStr (cf.flats.getD m default) (cf.base.dfas.getD m default)
        hstep hacc hrange hstartm p] at h
      cases hsc : DFA.scanStr (cf.base.dfas.getD m default) p with
      | none => rw [hsc] at h; simp at h
      | some res =>
        obtain ⟨rule, len, q⟩ := res
        rw [hsc] at h
        by_cases hlen : len = 0
        · simp [hlen] at h
        · simp only [hlen, ite_false] at h
          rw [matched_eq cf m htext s rule p q] at h
          simp only [hstay (s.extract p q) rule] at h
          obtain ⟨hscan, hdrop, hpq⟩ := scan_facts _ s p rule len q hsc
          have hms : MatchStep rules (charsFrom p) rule len :=
            scan_matchStep hval hscan (Nat.pos_of_ne_zero hlen)
          have hle : len ≤ (charsFrom p).length := scan_len_le _ _ rule len hscan
          obtain ⟨rest, hl, hts⟩ := ih q _ _ ts h
          refine ⟨_, .step hms hle hpq hdrop hl, ?_⟩
          rw [hts]
          unfold emitAt
          cases (modeAct cf.base m rule (s.extract p q)).emit with
          | none => simp
          | some tok => simp

/-- **Completeness of the flat positioned loop.** From `p`, with enough fuel, the loop
    returns the positioned tokenization from `p` after the accumulator. -/
theorem tokenizeFlatStrPosAux_of_posLexing (s : String) {p : s.Pos}
    {rest : List (Runtime.Positioned Tok)}
    (hl : PosLexing rules (modeAct cf.base m) cf.base.eofToken s p rest) :
    ∀ (fuel cpos : Nat) (acc : List (Runtime.Positioned Tok)), (charsFrom p).length < fuel →
      tokenizeFlatStrPosAux cf s fuel p cpos [m] acc = .ok (acc.reverse ++ rest) := by
  obtain ⟨hstep, hacc, hrange⟩ := agreements_of_flatValidate _ _ hflat
  induction hl with
  | done =>
      intro fuel cpos acc hf
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      unfold tokenizeFlatStrPosAux
      simp only [dite_true]
      cases cf.base.eofToken with
      | none => simp
      | some tok => simp
  | @step p q rule len rest hms hle hpq hdrop _ ih =>
      intro fuel cpos acc hf
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have hne : p ≠ s.endPos := by
        intro he
        subst he
        rw [charsFrom_endPos] at hle
        exact absurd (Nat.lt_of_lt_of_le hms.lenPos hle) (by simp)
      have hscan : DFA.scan (cf.base.dfas.getD m default) (charsFrom p) = some (rule, len) :=
        scan_of_matchStep hval hms hle
      have hproj := scanStr_eq_scan_at (cf.base.dfas.getD m default) p
      rw [hscan] at hproj
      obtain ⟨q', hsc⟩ : ∃ q', DFA.scanStr (cf.base.dfas.getD m default) p = some (rule, len, q') := by
        cases h : DFA.scanStr (cf.base.dfas.getD m default) p with
        | none => rw [h] at hproj; cases hproj
        | some res =>
            obtain ⟨r, l, q'⟩ := res
            rw [h] at hproj
            simp only [projRL, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hproj
            obtain ⟨rfl, rfl⟩ := hproj
            exact ⟨q', rfl⟩
      obtain ⟨_, hdrop', _⟩ := scan_facts _ s p rule len q' hsc
      have hq : q' = q := charsFrom_inj (hdrop'.trans hdrop.symm)
      subst hq
      unfold tokenizeFlatStrPosAux
      simp only [hne, dite_false, List.headD_cons]
      rw [DFA.ScanRes.elim_eq]
      have hR : (DFA.flatScanStrR (cf.flats.getD m default) p).toOption
          = DFA.flatScanStr (cf.flats.getD m default) p := rfl
      rw [hR, flatScanStr_eq_scanStr (cf.flats.getD m default) (cf.base.dfas.getD m default)
        hstep hacc hrange hstartm p, hsc]
      have hlen0 : len ≠ 0 := Nat.pos_iff_ne_zero.mp hms.lenPos
      simp only [hlen0, ite_false]
      rw [matched_eq cf m htext s rule p q']
      simp only [hstay (s.extract p q') rule]
      have hf' : (charsFrom q').length < f := by
        rw [hdrop, List.length_drop]
        have := hms.lenPos
        have hcf : (charsFrom p).length < f + 1 := hf
        omega
      rw [ih f _ _ hf']
      unfold emitAt
      cases (modeAct cf.base m rule (s.extract p q')).emit with
      | none => simp
      | some tok => simp

end FlatPos

/-- **The positioned flat tokenizer computes the positioned tokenization** (single start
    mode, validated, actions that keep the stack put): `tokenizeFlatStrPos cf s = .ok ts` if
    and only if `ts` is the `PosLexing` of `s` from its start. -/
theorem tokenizeFlatStrPos_iff_posLexing [Inhabited Tok] (cf : CompiledFlat Tok)
    {rules : Array Regex} {cert : LexCert}
    (hval : validate rules (cf.base.dfas.getD cf.base.start default) cert = true)
    (hflat : flatValidate (cf.flats.getD cf.base.start default)
      (cf.base.dfas.getD cf.base.start default) = true)
    (hstartm : 0 < (cf.base.dfas.getD cf.base.start default).states.size)
    (hstay : ∀ (s : String) (rule : Nat),
      (((cf.base.acts.getD cf.base.start #[]).getD rule (fun _ => {})) s).trans = Trans.stay)
    (htext : ∀ (rule : Nat), cf.needsText cf.base.start rule = false →
      ∀ (s : String), modeAct cf.base cf.base.start rule s = modeAct cf.base cf.base.start rule "")
    (s : String) (ts : List (Runtime.Positioned Tok)) :
    tokenizeFlatStrPos cf s = .ok ts ↔
      PosLexing rules (modeAct cf.base cf.base.start) cf.base.eofToken s s.startPos ts := by
  constructor
  · intro h
    obtain ⟨rest, hl, hts⟩ := posLexing_of_tokenizeFlatStrPosAux cf cf.base.start hval hflat hstartm
      hstay htext s _ _ _ _ ts h
    simp only [List.reverse_nil, List.nil_append] at hts
    rw [hts]; exact hl
  · intro hl
    have := tokenizeFlatStrPosAux_of_posLexing cf cf.base.start hval hflat hstartm hstay htext s hl
      (s.utf8ByteSize + 1) 0 [] (by have := charsFrom_length_le_byteSize s.startPos; omega)
    simpa [tokenizeFlatStrPos] using this

/-- `tokenizeFlatStrPos_iff_posLexing` with the hypotheses of `tokenizeFlatStrPos_sound`
    (fast actions that agree with the spec actions). -/
theorem tokenizeFlatStrPos_iff_posLexing' [Inhabited Tok] (cf : CompiledFlat Tok)
    (fa : FastActs Tok) (hagree : fa.Agrees cf.base.acts) {rules : Array Regex} {dfa : DFA}
    {cert : LexCert}
    (hval : validate rules dfa cert = true) (hdfa : cf.base.dfas.getD cf.base.start default = dfa)
    (hflat : flatValidate (cf.flats.getD cf.base.start default) dfa = true)
    (hpos : 0 < dfa.states.size)
    (hstay : ∀ r, (fa.get cf.base.start r).trans = .stay)
    (htext : ∀ r, cf.needsText cf.base.start r = false →
      ∀ s, (fa.get cf.base.start r).toAct s = (fa.get cf.base.start r).toAct "")
    (s : String) (ts : List (Runtime.Positioned Tok)) :
    tokenizeFlatStrPos cf s = .ok ts ↔
      PosLexing rules (modeAct cf.base cf.base.start) cf.base.eofToken s s.startPos ts := by
  subst hdfa
  refine tokenizeFlatStrPos_iff_posLexing cf hval hflat hpos (fun s rule => ?_)
    (fun rule hr s => ?_) s ts
  · rw [hagree]; exact hstay rule
  · show ((cf.base.acts.getD cf.base.start #[]).getD rule (fun _ => {})) s =
      ((cf.base.acts.getD cf.base.start #[]).getD rule (fun _ => {})) ""
    rw [hagree, hagree]; exact htext rule hr s

/-- The positioned byte lexer computes the same tokenization as `tokenize`, when they
    agree (`PosLexerAgrees`): `lexPos cb s = .ok ts ↔ tokenize s = .ok ts`. -/
theorem lexPos_ok_iff {cb : CompiledByte Tok}
    {tokenize : String → Except LexError (List (Runtime.Positioned Tok))}
    (h : PosLexerAgrees cb tokenize) (s : String) (ts : List (Runtime.Positioned Tok)) :
    lexPos cb s = .ok ts ↔ tokenize s = .ok ts := by
  have hs := h s
  constructor
  · intro hl
    rw [hl] at hs
    revert hs
    cases tokenize s with
    | error e => intro hc; simp [Except.toOption] at hc
    | ok v => intro hc; simp [Except.toOption] at hc; rw [hc]
  · intro ht
    rw [ht] at hs
    revert hs
    cases lexPos cb s with
    | error e => intro hc; simp [Except.toOption] at hc
    | ok v => intro hc; simp [Except.toOption] at hc; rw [hc]

end Lexer
