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
The runtime byte tokenizer over `String.toUTF8`.

`Lexer/ByteScan.lean` gives the `ByteDFA` and `DFA.byteScan`. This file wraps a
`CompiledFlat` with per-mode `ByteDFA`s (`CompiledByte`) and runs the tokenizer over
`input.toUTF8` by byte index, slicing lexemes with `ByteArray.extract` +
`String.fromUTF8!`. It is the fast runtime path; `Lexer/ByteAgree.lean` proves the
positioned form `lexPos` equal to the positioned flat tokenizer.
-/
public import LeanParserGenerator.Lexer.ByteScan
public import LeanParserGenerator.Lexer.FlatTokenize


@[expose] public section

namespace Lexer

variable {Tok : Type}

/-- Per-mode byte tables plus the shared `CompiledFlat` base (for actions, start,
    eof, and the `needsText` lexeme-skip flags). -/
structure CompiledByte (Tok : Type) where
  /-- The flat compilation (base + flat tables + textDep). -/
  flat : CompiledFlat Tok
  /-- One byte table per mode, index-aligned with `flat.base.dfas`. -/
  bytes : Array ByteDFA

/-- Build a `CompiledByte` by byte-expanding each mode's flat table (untrusted). -/
def CompiledByte.ofFlat (cf : CompiledFlat Tok) : CompiledByte Tok :=
  { flat := cf, bytes := cf.flats.map ByteDFA.byteOfFlat }

/-- The byte tokenization loop over `bytes` (= `input.toUTF8`) by byte index.
    Mirrors `tokenizeFlatStrAux` but scans with `DFA.byteScan` and slices lexemes by
    byte range. `cpos` counts bytes for error reporting. -/
def tokenizeByteAux (cb : CompiledByte Tok) (bytes : ByteArray) :
    Nat → Nat → Nat → List Nat → List Tok → Except LexError (List Tok)
  | 0, _, cpos, _, _ => .error { pos := cpos, char := none }
  | fuel + 1, i, cpos, stack, acc =>
      if i ≥ bytes.size then
        match stack with
        | [_] =>
            match cb.flat.base.eofToken with
            | some tok => .ok (tok :: acc).reverse
            | none => .ok acc.reverse
        | _ => .error { pos := cpos, char := none }
      else
        let mode := stack.headD cb.flat.base.start
        let bdfa := cb.bytes.getD mode default
        match DFA.byteScan bdfa bytes i with
        | some (rule, endi) =>
            if endi ≤ i then .error { pos := cpos, char := none }
            else
              let matched :=
                bif cb.flat.needsText mode rule then
                  String.fromUTF8! (bytes.extract i endi)
                else ""
              let act := (cb.flat.base.acts.getD mode #[]).getD rule (fun _ => {})
              let a := act matched
              let acc := match a.emit with | some tok => tok :: acc | none => acc
              let stack := match a.trans with
                | .stay => stack | .push m => m :: stack | .pop => stack.tail
              tokenizeByteAux cb bytes fuel endi (endi) stack acc
        | none => .error { pos := cpos, char := none }

/-- The byte tokenizer entry point: scan `input.toUTF8` from byte 0. Fuel is the byte
    count (each token consumes ≥ 1 byte). -/
def tokenizeByte (cb : CompiledByte Tok) (input : String) : Except LexError (List Tok) :=
  let bytes := input.toUTF8
  tokenizeByteAux cb bytes (bytes.size + 1) 0 0 [cb.flat.base.start] []

/-! ### Positioned byte tokenizer -/

/-- `tokenizeByteAux` with positioned tokens: each emitted token carries its byte span, and the
    EOF token gets the zero-width span at the end of input. -/
def lexPosAux (cb : CompiledByte Tok) (bytes : ByteArray) :
    Nat → Nat → Nat → List Nat → List (Runtime.Positioned Tok) →
      Except LexError (List (Runtime.Positioned Tok))
  | 0, _, cpos, _, _ => .error { pos := cpos, char := none }
  | fuel + 1, i, cpos, stack, acc =>
      if i ≥ bytes.size then
        match stack with
        | [_] =>
            match cb.flat.base.eofToken with
            | some tok =>
                .ok (⟨tok, ⟨⟨bytes.size⟩, ⟨bytes.size⟩⟩⟩ :: acc).reverse
            | none => .ok acc.reverse
        | _ => .error { pos := cpos, char := none }
      else
        let mode := stack.headD cb.flat.base.start
        let bdfa := cb.bytes.getD mode default
        match DFA.byteScan bdfa bytes i with
        | some (rule, endi) =>
            if endi ≤ i then .error { pos := cpos, char := none }
            else
              let matched :=
                bif cb.flat.needsText mode rule then
                  String.fromUTF8! (bytes.extract i endi)
                else ""
              let act := (cb.flat.base.acts.getD mode #[]).getD rule (fun _ => {})
              let a := act matched
              let acc := match a.emit with
                | some tok => ⟨tok, ⟨⟨i⟩, ⟨endi⟩⟩⟩ :: acc | none => acc
              let stack := match a.trans with
                | .stay => stack | .push m => m :: stack | .pop => stack.tail
              lexPosAux cb bytes fuel endi endi stack acc
        | none => .error { pos := cpos, char := none }

/-- The positioned byte tokenizer entry point. Lex errors report a byte offset. -/
def lexPos (cb : CompiledByte Tok) (input : String) :
    Except LexError (List (Runtime.Positioned Tok)) :=
  let bytes := input.toUTF8
  lexPosAux cb bytes (bytes.size + 1) 0 0 [cb.flat.base.start] []

theorem lexPosAux_acc (cb : CompiledByte Tok) (bytes : ByteArray) :
    ∀ (fuel i cpos : Nat) (stack : List Nat) (acc : List (Runtime.Positioned Tok)),
      lexPosAux cb bytes fuel i cpos stack acc =
        (lexPosAux cb bytes fuel i cpos stack []).map (fun l => acc.reverse ++ l) := by
  intro fuel
  induction fuel with
  | zero => intro i cpos stack acc; rfl
  | succ fuel ih =>
    intro i cpos stack acc
    unfold lexPosAux
    by_cases hi : i ≥ bytes.size
    · simp only [hi, ite_true]
      rcases stack with _ | ⟨a, _ | ⟨c, t⟩⟩
      · rfl
      · cases cb.flat.base.eofToken with
        | none => simp [Except.map]
        | some tok => simp [Except.map]
      · rfl
    · simp only [hi, ite_false]
      cases hs : DFA.byteScan (cb.bytes.getD (stack.headD cb.flat.base.start) default) bytes i with
      | none => rfl
      | some r =>
        obtain ⟨rule, endi⟩ := r
        by_cases he : endi ≤ i
        · simp only [he, ite_true]; rfl
        · simp only [he, ite_false]
          cases hem : (((cb.flat.base.acts.getD (stack.headD cb.flat.base.start) #[]).getD rule
              (fun _ => {})) _).emit with
          | none => exact ih _ _ _ _
          | some tok =>
            simp only []
            rw [ih _ _ _ (⟨tok, _⟩ :: acc), ih _ _ _ [⟨tok, _⟩]]
            cases lexPosAux cb bytes fuel endi endi _ [] <;> simp [Except.map]

/-! ### The bare byte tokenizer is `lexPos` without spans -/

theorem tokenizeByteAux_eq_lexPosAux (cb : CompiledByte Tok) (bytes : ByteArray) :
    ∀ (fuel i cpos : Nat) (stack : List Nat) (acc : List (Runtime.Positioned Tok)),
      tokenizeByteAux cb bytes fuel i cpos stack (acc.map (·.val)) =
        (lexPosAux cb bytes fuel i cpos stack acc).map (List.map (·.val)) := by
  intro fuel
  induction fuel with
  | zero => intro i cpos stack acc; rfl
  | succ fuel ih =>
    intro i cpos stack acc
    unfold tokenizeByteAux lexPosAux
    by_cases hi : i ≥ bytes.size
    · simp only [hi, ite_true]
      rcases stack with _ | ⟨a, _ | ⟨c, t⟩⟩
      · rfl
      · cases cb.flat.base.eofToken with
        | none => simp [Except.map, List.map_reverse]
        | some tok => simp [Except.map, List.map_reverse]
      · rfl
    · simp only [hi, ite_false]
      cases hs : DFA.byteScan (cb.bytes.getD (stack.headD cb.flat.base.start) default) bytes i with
      | none => rfl
      | some r =>
        obtain ⟨rule, endi⟩ := r
        by_cases he : endi ≤ i
        · simp only [he, ite_true]; rfl
        · simp only [he, ite_false]
          cases hem : (((cb.flat.base.acts.getD (stack.headD cb.flat.base.start) #[]).getD rule
              (fun _ => {})) _).emit with
          | none => exact ih _ _ _ _
          | some tok => exact ih _ _ _ (⟨tok, _⟩ :: acc)

/-- `tokenizeByte` returns the token values of `lexPos`, and the same error. -/
theorem tokenizeByte_eq_lexPos (cb : CompiledByte Tok) (input : String) :
    tokenizeByte cb input = (lexPos cb input).map (List.map (·.val)) :=
  tokenizeByteAux_eq_lexPosAux cb input.toUTF8 _ 0 0 _ []

end Lexer
