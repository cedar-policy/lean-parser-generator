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
Facts about a generated lexer that the end-to-end theorems use, stated over its `FastActs`
table so that the generator can discharge them one rule at a time.

* `tokenizeFlatStrPos_sound`: a successful positioned flat tokenization is a maximal-munch
  `Tokenization` of the input, and the spec `tokenize` returns the same token values. For a
  lexer with one validated start mode whose rules all `stay`. It chains
  `tokenizeFlatStrPos_val`, `tokenizeFlatStr_eq_tokenize` and `tokenize_sound`.
* `pullSource_fails_tokens`: every token the pull lexer delivers before a lex error comes from
  a rule's action. With `noEof` (no rule emits the EOF token), none of them is the EOF token.

The per-rule premises are lists of proofs: `AllL P l` (every element of `l` satisfies `P`),
from which `FastActs.get_of_allL` reads off `P (fa.get m r)` at every index.
-/
public import LeanParserGenerator.Lexer.FastAct
public import LeanParserGenerator.Lexer.BytePull
public import LeanParserGenerator.Lexer.Tokenize


@[expose] public section

namespace Lexer

variable {Tok : Type}

/-! ### Properties of every action -/

/-- Every element of a list satisfies `P`. One constructor per element, so a generated
    proof is a chain of per-element proofs. -/
inductive AllL {α : Type} (P : α → Prop) : List α → Prop where
  | nil : AllL P []
  | cons {a : α} {l : List α} : P a → AllL P l → AllL P (a :: l)

theorem AllL.getD {α : Type} {P : α → Prop} {d : α} (hd : P d) :
    ∀ {l : List α}, AllL P l → ∀ i, P (l.toArray.getD i d)
  | [], .nil, i => by simpa [Array.getD_eq_getD_getElem?] using hd
  | _ :: _, .cons ha hl, i => by
    cases i with
    | zero => simpa [Array.getD_eq_getD_getElem?] using ha
    | succ i => simpa [Array.getD_eq_getD_getElem?] using AllL.getD hd hl i

/-- `P` holds at every index of `fa`, given a proof per entry and one for the missing entry. -/
theorem FastActs.get_of_allL [Inhabited Tok] (fa : FastActs Tok) (P : FastAct Tok → Prop)
    (hskip : P FastAct.skip)
    (h : AllL (fun row : Array (FastAct Tok) => AllL P row.toList) fa.toList) :
    ∀ m r, P (fa.get m r) := by
  intro m r
  rcases fa with ⟨rows⟩
  unfold FastActs.get
  have hrow : AllL P ((rows.toArray.getD m #[]).toList) :=
    AllL.getD (P := fun row : Array (FastAct Tok) => AllL P row.toList) (d := #[]) AllL.nil h m
  have := AllL.getD (d := FastAct.skip) hskip hrow r
  simpa using this

/-- The rule at index `r` of mode `m` ignores its lexeme whenever the `textDep` flag is
    `false`. Read off a chain over the flags and the entries of one mode. -/
theorem FastActs.textIndep_of_forall₂ [Inhabited Tok] (fa : FastActs Tok) (flags : Array Bool)
    (m : Nat)
    (h : Forall₂ (fun (b : Bool) (f : FastAct Tok) => b = false → ∀ s, f.toAct s = f.toAct "")
      flags.toList (fa.getD m #[]).toList) :
    ∀ r, flags.getD r true = false → ∀ s, (fa.get m r).toAct s = (fa.get m r).toAct "" := by
  unfold FastActs.get
  generalize fa.getD m #[] = row at h ⊢
  rcases flags with ⟨flags⟩
  rcases row with ⟨row⟩
  simp only at h
  induction h with
  | nil => intro r hr; simp [Array.getD_eq_getD_getElem?] at hr
  | @cons b f bs fs hbf _ ih =>
    intro r hr s
    cases r with
    | zero => simp [Array.getD_eq_getD_getElem?] at hr ⊢; exact hbf hr s
    | succ r =>
      have := ih r (by simpa [Array.getD_eq_getD_getElem?] using hr) s
      simpa [Array.getD_eq_getD_getElem?] using this

/-! ### Tokenization soundness of the positioned flat lexer -/

/-- **Positioned flat tokenizer soundness.** For a lexer whose start mode is validated (spec
    DFA by `validate`, flat table by `flatValidate`) and whose start-mode rules all `stay`, a
    successful `tokenizeFlatStrPos` is a maximal-munch `Tokenization` of the input, and the
    spec `tokenize` returns the same token values. -/
theorem tokenizeFlatStrPos_sound [Inhabited Tok] (cf : CompiledFlat Tok) (fa : FastActs Tok)
    (hagree : fa.Agrees cf.base.acts) {rules : Array Regex} {dfa : DFA} {cert : LexCert}
    (hval : validate rules dfa cert = true) (hdfa : cf.base.dfas.getD cf.base.start default = dfa)
    (hflat : flatValidate (cf.flats.getD cf.base.start default) dfa = true)
    (hpos : 0 < dfa.states.size)
    (hstay : ∀ r, (fa.get cf.base.start r).trans = .stay)
    (htext : ∀ r, cf.needsText cf.base.start r = false →
      ∀ s, (fa.get cf.base.start r).toAct s = (fa.get cf.base.start r).toAct "")
    {input : String} {ts : List (Runtime.Positioned Tok)}
    (h : tokenizeFlatStrPos cf input = .ok ts) :
    Tokenization rules input.toList ∧ tokenize cf.base input = .ok (ts.map (·.val)) := by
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
  have hbare : tokenizeFlatStr cf input = .ok (ts.map (·.val)) := by
    rw [← tokenizeFlatStrPos_val, h]; rfl
  have hspec : tokenize cf.base input = .ok (ts.map (·.val)) := by
    rw [← tokenizeFlatStr_eq_tokenize cf (by rw [hdfa]; exact hflat) (by rw [hdfa]; exact hpos)
      hstay' htext' input]
    exact hbare
  exact ⟨tokenize_sound hval cf.base hdfa hstay' hspec, hspec⟩

/-! ### Tokens the pull lexer delivers -/

/-- A token `pullAux` delivers was emitted by some rule's action. -/
theorem pullAux_tok_emit (cb : CompiledByte Tok) (bytes : ByteArray) :
    ∀ (fuel i : Nat) (stack : List Nat) (t : Tok) (a b f' : Nat) (s' : List Nat),
      pullAux cb bytes fuel i stack = .tok t a b f' s' →
      ∃ m r s, (((cb.flat.base.acts.getD m #[]).getD r (fun _ => {})) s).emit = some t := by
  intro fuel
  induction fuel with
  | zero => intro i stack t a b f' s' h; simp [pullAux] at h
  | succ fuel ih =>
    intro i stack t a b f' s'
    unfold pullAux
    by_cases hi : i ≥ bytes.size
    · simp only [hi, ite_true]
      rcases stack with _ | ⟨x, _ | ⟨c, r⟩⟩
      · intro h; cases h
      · cases cb.flat.base.eofToken <;> intro h <;> cases h
      · intro h; cases h
    · simp only [hi, ite_false]
      cases DFA.byteScan (cb.bytes.getD (stack.headD cb.flat.base.start) default) bytes i with
      | none => intro h; cases h
      | some res =>
        obtain ⟨rule, endi⟩ := res
        by_cases he : endi ≤ i
        · simp only [he, ite_true]; intro h; cases h
        · simp only [he, ite_false]
          cases hem : (((cb.flat.base.acts.getD (stack.headD cb.flat.base.start) #[]).getD rule
              (fun _ => {})) (bif cb.flat.needsText (stack.headD cb.flat.base.start) rule then
                String.fromUTF8! (bytes.extract i endi) else "")).emit with
          | none => intro h; exact ih _ _ _ _ _ _ _ h
          | some tok =>
            intro h
            simp only [Pull.tok.injEq] at h
            obtain ⟨rfl, -⟩ := h
            exact ⟨_, _, _, hem⟩

/-- Every token delivered before a lex error was emitted by a rule; under `hP` it satisfies
    `P`. -/
theorem pullSource_fails_tokens [Inhabited Tok] (cb : CompiledByte Tok) (fa : FastActs Tok)
    (hagree : fa.Agrees cb.flat.base.acts) (P : Tok → Prop)
    (hP : ∀ m r, (fa.get m r).emit = true → ∀ s, P ((fa.get m r).tok s)) (bytes : ByteArray) :
    ∀ (st : PullSt) (ts : List (Runtime.Positioned Tok)) (e : String),
      Runtime.Exec.Fails (pullSource (pullAux cb bytes)) st ts e → ∀ t ∈ ts, P t.val := by
  intro st ts e hF
  induction hF with
  | err _ => intro t ht; cases ht
  | @tok s s' t sp ts' e hn hF' ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [pullSource] at hn
      split at hn
      · cases hn
      · cases hpa : pullAux cb bytes s.fuel s.pos s.stack with
        | err e' => rw [hpa] at hn; cases hn
        | done => rw [hpa] at hn; cases hn
        | tok t0 a b lf ls =>
          rw [hpa] at hn
          simp only [Runtime.Exec.Step.tok.injEq] at hn
          obtain ⟨rfl, -, -⟩ := hn
          obtain ⟨m, r, s0, hem⟩ := pullAux_tok_emit cb bytes _ _ _ _ _ _ _ _ hpa
          rw [hagree] at hem
          simp only [FastAct.toAct] at hem
          cases hf : (fa.get m r).emit with
          | false => rw [hf] at hem; cases hem
          | true =>
            rw [hf] at hem
            simp only [Bool.cond_true, Option.some.injEq] at hem
            rw [← hem]
            exact hP m r hf s0
        | eofTok t0 n =>
          -- after the EOF token the source is done, so it cannot fail
          rw [hpa] at hn
          simp only [Runtime.Exec.Step.tok.injEq] at hn
          obtain ⟨-, -, rfl⟩ := hn
          exfalso
          cases hF' with
          | err h => simp [pullSource] at h
          | tok h _ => simp [pullSource] at h
    · exact ih x hx

end Lexer
