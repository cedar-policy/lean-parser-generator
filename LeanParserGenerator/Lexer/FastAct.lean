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
public import LeanParserGenerator.Lexer.Engine
public import LeanParserGenerator.Lexer.FlatTokenize

/-!
Lexer actions as a data table, and the positioned flat tokenizer that reads it.

A generated lexer's actions are closures `String → Act Tok`; calling one allocates an `Act` and
an `Option` per token. `FastActs` holds, per mode and rule, whether the rule emits, its mode
transition and the token function, so a loop reads two fields and calls `tok` only on emit.
`FastActs.Agrees fa acts` says the table describes the closures `acts`; under it,
`tokenizeFlatStrPosF` equals `tokenizeFlatStrPos` (`tokenizeFlatStrPosF_eq`).

`lexemeAt input i j` is the lexeme over bytes `[i, j)`: `String.extract` (one copy, no UTF-8
validation) when both offsets are valid positions, and `String.fromUTF8!` of the byte slice
otherwise. `lexemeAt_eq` proves it equal to the latter.
-/

@[expose] public section

namespace Lexer

variable {Tok : Type}

/-- One rule's action as data: whether it emits, its mode transition, and the token it emits
    from the lexeme. -/
structure FastAct (Tok : Type) where
  emit : Bool
  trans : Trans
  tok : String → Tok

/-- The action of a missing rule: emit nothing, stay. -/
def FastAct.skip [Inhabited Tok] : FastAct Tok := ⟨false, .stay, fun _ => default⟩

/-- The closure action this entry describes. -/
def FastAct.toAct (f : FastAct Tok) (s : String) : Act Tok :=
  { emit := bif f.emit then some (f.tok s) else none, trans := f.trans }

/-- Per mode, per rule actions as data. -/
abbrev FastActs (Tok : Type) := Array (Array (FastAct Tok))

@[inline] def FastActs.get [Inhabited Tok] (fa : FastActs Tok) (m r : Nat) : FastAct Tok :=
  (fa.getD m #[]).getD r FastAct.skip

/-- The table `fa` describes the closure actions `acts`, at every index (out of range on both
    sides is `⟨none, .stay⟩`). -/
def FastActs.Agrees [Inhabited Tok] (fa : FastActs Tok) (acts : Array (Array (String → Act Tok))) :
    Prop :=
  ∀ m r s, (acts.getD m #[]).getD r (fun _ => {}) s = (fa.get m r).toAct s

/-- Two lists related pointwise by `R` (core Lean has no `List.Forall₂`). -/
inductive Forall₂ {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Forall₂ R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → Forall₂ R as bs → Forall₂ R (a :: as) (b :: bs)

theorem FastActs.rules_getD [Inhabited Tok] :
    ∀ (rules : List (Rule Tok)) (fs : List (FastAct Tok)),
      Forall₂ (fun r f => ∀ s, r.act s = f.toAct s) rules fs →
      ∀ r s, ((rules.map (·.act)).toArray.getD r (fun _ => {})) s =
        (fs.toArray.getD r FastAct.skip).toAct s := by
  intro rules fs h
  induction h with
  | nil => intro r s; simp [Array.getD_eq_getD_getElem?]; rfl
  | @cons a b as bs hab _ ih =>
    intro r s
    cases r with
    | zero => simp [Array.getD_eq_getD_getElem?, hab]
    | succ r =>
      have := ih r s
      simpa [Array.getD_eq_getD_getElem?] using this

theorem FastActs.agrees_of_rules [Inhabited Tok] (modes : Array (List (Rule Tok)))
    (fa : FastActs Tok)
    (h : Forall₂ (fun rules fs => Forall₂ (fun r f => ∀ s, r.act s = f.toAct s)
      rules fs.toList) modes.toList fa.toList) :
    fa.Agrees (modes.map fun rules => (rules.map (·.act)).toArray) := by
  rcases modes with ⟨modes⟩
  rcases fa with ⟨fa⟩
  change Forall₂ _ modes fa at h
  intro m r s
  simp only [FastActs.get]
  induction h generalizing m with
  | nil => simp [Array.getD_eq_getD_getElem?]; rfl
  | @cons a b as bs hab _ ih =>
    cases m with
    | zero =>
      have := FastActs.rules_getD a b.toList hab r s
      simpa [Array.getD_eq_getD_getElem?] using this
    | succ m =>
      have := ih m
      simpa [Array.getD_eq_getD_getElem?] using this

/-- The lexeme over bytes `[i, j)` of `input`. -/
def lexemeAt (input : String) (i j : Nat) : String :=
  if hi : String.Pos.Raw.isValid input ⟨i⟩ then
    if hj : String.Pos.Raw.isValid input ⟨j⟩ then
      input.extract ⟨⟨i⟩, String.Pos.Raw.isValid_eq_true_iff.mp hi⟩
        ⟨⟨j⟩, String.Pos.Raw.isValid_eq_true_iff.mp hj⟩
    else String.fromUTF8! (input.toUTF8.extract i j)
  else String.fromUTF8! (input.toUTF8.extract i j)

theorem lexemeAt_eq (input : String) (i j : Nat) :
    lexemeAt input i j = String.fromUTF8! (input.toUTF8.extract i j) := by
  unfold lexemeAt
  split
  · split
    · rename_i hi hj
      let e := input.extract ⟨⟨i⟩, String.Pos.Raw.isValid_eq_true_iff.mp hi⟩
        ⟨⟨j⟩, String.Pos.Raw.isValid_eq_true_iff.mp hj⟩
      have hv : (input.toUTF8.extract i j).IsValidUTF8 := by
        have := e.isValidUTF8
        simpa [e, String.toByteArray_extract] using this
      simp only [String.fromUTF8!, hv, dite_true]
      apply String.toByteArray_inj.1
      simp [String.toByteArray_extract]
    · rfl
  · rfl

/-! ### Positioned flat tokenizer over `FastActs` -/

/-- `tokenizeFlatStrPosAux` with the action read from `fa` instead of `cf.base.acts`. -/
def tokenizeFlatStrPosAuxF [Inhabited Tok] (cf : CompiledFlat Tok) (fa : FastActs Tok)
    (input : String) :
    Nat → input.Pos → Nat → List Nat → List (Runtime.Positioned Tok) →
      Except LexError (List (Runtime.Positioned Tok))
  | 0, _, cpos, _, _ => .error { pos := cpos, char := none }
  | fuel + 1, p, cpos, stack, acc =>
      if hend : p = input.endPos then
        match stack with
        | [_] =>
            match cf.base.eofToken with
            | some tok =>
                .ok ({ val := tok, span := Runtime.Span.point input.endPos.offset } :: acc).reverse
            | none => .ok acc.reverse
        | _ => .error { pos := cpos, char := none }
      else
        let mode := stack.headD cf.base.start
        let flat := cf.flats.getD mode default
        (DFA.flatScanStrR flat p).elim (fun rule len endPos =>
            if len = 0 then .error { pos := cpos, char := some (p.get hend) }
            else
              let f := fa.get mode rule
              let acc := if f.emit then
                  let matched := bif cf.needsText mode rule then input.extract p endPos else ""
                  { val := f.tok matched, span := ⟨p.offset, endPos.offset⟩ } :: acc
                else acc
              let stack := match f.trans with
                | .stay => stack
                | .push m => m :: stack
                | .pop => stack.tail
              tokenizeFlatStrPosAuxF cf fa input fuel endPos (cpos + len) stack acc)
          (.error { pos := cpos, char := some (p.get hend) })

/-- `tokenizeFlatStrPos` over `FastActs`. -/
def tokenizeFlatStrPosF [Inhabited Tok] (cf : CompiledFlat Tok) (fa : FastActs Tok)
    (input : String) : Except LexError (List (Runtime.Positioned Tok)) :=
  tokenizeFlatStrPosAuxF cf fa input (input.utf8ByteSize + 1) input.startPos 0 [cf.base.start] []

theorem tokenizeFlatStrPosAuxF_eq [Inhabited Tok] (cf : CompiledFlat Tok) (fa : FastActs Tok)
    (h : fa.Agrees cf.base.acts) (input : String) :
    ∀ (fuel : Nat) (p : input.Pos) (cpos : Nat) (stack : List Nat)
      (acc : List (Runtime.Positioned Tok)),
      tokenizeFlatStrPosAuxF cf fa input fuel p cpos stack acc =
        tokenizeFlatStrPosAux cf input fuel p cpos stack acc := by
  intro fuel
  induction fuel with
  | zero => intro p cpos stack acc; rfl
  | succ fuel ih =>
    intro p cpos stack acc
    unfold tokenizeFlatStrPosAuxF tokenizeFlatStrPosAux
    by_cases hend : p = input.endPos
    · simp only [hend, dite_true]; rfl
    · simp only [hend, dite_false]
      cases DFA.flatScanStrR (cf.flats.getD (stack.headD cf.base.start) default) p with
      | miss => rfl
      | hit rule len endPos =>
        simp only [DFA.ScanRes.elim]
        by_cases hlen : len = 0
        · simp only [hlen, ite_true]
        · simp only [hlen, ite_false]
          rw [h]
          simp only [FastAct.toAct]
          cases (fa.get (stack.headD cf.base.start) rule).emit <;> simp only [ih] <;> rfl

/-- The fast positioned tokenizer equals `tokenizeFlatStrPos` when `fa` describes the actions. -/
theorem tokenizeFlatStrPosF_eq [Inhabited Tok] (cf : CompiledFlat Tok) (fa : FastActs Tok)
    (h : fa.Agrees cf.base.acts) (input : String) :
    tokenizeFlatStrPosF cf fa input = tokenizeFlatStrPos cf input :=
  tokenizeFlatStrPosAuxF_eq cf fa h input _ _ _ _ _

end Lexer
