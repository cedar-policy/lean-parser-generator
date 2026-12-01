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
The positioned byte lexer `lexPos` equals the positioned flat lexer `tokenizeFlatStrPos`.

`Lexer/ByteUnicode.lean` proves the byte tables agree with the flat tables on every
character. This file lifts that to

* one scan: `byteScan bd s.toUTF8 p.offset.byteIdx` is `flatScanStr f p` with the end
  position written as a byte offset (`byteScan_eq_flatScanStr`), from any position `p`;
* the tokenizer loop: `lexPosAux` from byte `p.offset.byteIdx` and `tokenizeFlatStrPosAux`
  from `p` return the same tokens with the same spans, or both fail
  (`lexPosAux_toOption_eq`). The lexemes agree because both are the bytes `[p, q)` of the
  input (`String.fromUTF8!` of the byte slice and `String.extract p q`).

The loop simulation holds for any mode stack: every mode's byte table is checked against that
mode's flat table (`byteValidAll`). So `posLexerAgrees_of_byteValidAll` gives
`PosLexerAgrees cb (tokenizeFlatStrPos cb.flat)` for multi-mode lexers too.
-/
public import LeanParserGenerator.Lexer.ByteUnicode
public import LeanParserGenerator.Lexer.BytePull
public import LeanParserGenerator.Lexer.StringScan


@[expose] public section

namespace Lexer

open DFA
open FlatDFA

/-! ### Byte offsets of positions -/

theorem encodeChars_append (a b : List Char) :
    encodeChars (a ++ b) = encodeChars a ++ encodeChars b := by
  simp [encodeChars]

theorem encodeChars_length (t : String) : (encodeChars t.toList).length = t.utf8ByteSize := by
  rw [← toUTF8_size_eq]
  simp

theorem extract_start_utf8ByteSize (s : String) (p : s.Pos) :
    (s.extract s.startPos p).utf8ByteSize = p.offset.byteIdx := by
  rw [← String.size_toByteArray, String.toByteArray_extract]
  simp only [ByteArray.size_extract, String.offset_startPos, String.Pos.Raw.byteIdx_zero]
  have := p.isValid.le_rawEndPos
  simp only [String.Pos.Raw.le_iff, String.byteIdx_rawEndPos] at this
  rw [String.size_toByteArray]
  omega

/-- The UTF-8 bytes from position `p` on are the encoding of the characters from `p` on. -/
theorem encodeChars_drop_offset (s : String) (p : s.Pos) :
    (encodeChars s.toList).drop p.offset.byteIdx = encodeChars (charsFrom p) := by
  have hsplit := sliceFrom_copy_split s s.startPos p (by simp [String.Pos.le_iff, String.Pos.Raw.le_iff])
  have hl : s.toList = (s.extract s.startPos p).toList ++ charsFrom p := by
    rw [← charsFrom_startPos, charsFrom, hsplit, String.toList_append]; rfl
  have hlen := encodeChars_length (s.extract s.startPos p)
  rw [extract_start_utf8ByteSize] at hlen
  rw [hl, encodeChars_append, List.drop_append, hlen, Nat.sub_self, List.drop_zero,
    List.drop_eq_nil_of_le (by omega), List.nil_append]

theorem offset_le_size (s : String) (p : s.Pos) : p.offset.byteIdx ≤ s.toUTF8.size := by
  simp

theorem eq_endPos_iff_offset (s : String) (p : s.Pos) :
    p = s.endPos ↔ p.offset.byteIdx = s.toUTF8.size := by
  constructor
  · intro h; subst h; simp
  · intro h
    apply String.Pos.ext
    apply String.Pos.Raw.ext
    simpa using h

/-! ### One scan -/

/-- A flat scan result `(rule, len, q)` with the end written as a byte offset. -/
@[inline] def endProj {s : String} (x : Nat × Nat × s.Pos) : Nat × Nat := (x.1, x.2.2.offset.byteIdx)

/-- The byte walk over the bytes from `p` and the flat walk from `p` record the same rule and
    the same end, the latter as a byte offset. By induction on the flat fuel, one character
    per step (`byteScanListGo_consume`). -/
theorem byteScanListGo_eq_flatScanStrGo {s : String} (bd : ByteDFA) (f : FlatDFA)
    (hstepA : ByteStepAgree bd f) (haccA : ByteAcceptAgree bd f)
    (hnomid : ByteNoMidAccept bd f) (hrange : ByteStatesInRange f) :
    ∀ (fuelF sid : Nat) (p : s.Pos) (n fuelB : Nat) (bestF : Option (Nat × Nat × s.Pos)),
      sid < f.nStates →
      (encodeChars (charsFrom p)).length < fuelB → (charsFrom p).length < fuelF →
      byteScanListGo bd fuelB sid p.offset.byteIdx (encodeChars (charsFrom p)) (bestF.map endProj)
        = (DFA.flatScanStrGo f fuelF sid p n bestF).map endProj := by
  intro fuelF
  induction fuelF with
  | zero => intro _ _ _ _ _ _ _ h; omega
  | succ fuelF ih =>
    intro sid p n fuelB bestF hsid hfB hfF
    have hacc := haccA sid hsid
    rw [DFA.flatScanStrGo]
    by_cases hend : p = s.endPos
    · subst hend
      rw [charsFrom_endPos, encodeChars_nil]
      obtain ⟨nB, rfl⟩ : ∃ nB, fuelB = nB + 1 := ⟨fuelB - 1, by
        rw [charsFrom_endPos] at hfB; simp at hfB; omega⟩
      simp only [byteScanListGo, dite_true]
      rw [hacc]; cases f.acceptOf sid <;> rfl
    · simp only [hend, dite_false]
      have hcf := charsFrom_next p hend
      rw [hcf, encodeChars_cons]
      rw [hcf, encodeChars_cons, List.length_append] at hfB
      rw [hcf, List.length_cons] at hfF
      rw [byteScanListGo_consume bd f sid (p.get hend) (hstepA sid hsid _)
        (fun k hk0 hk mid hmid => hnomid sid hsid _ k hk0 hk mid hmid) _ _ _ _ (by omega)]
      have hoff : (p.next hend).offset.byteIdx
          = p.offset.byteIdx + (String.utf8EncodeChar (p.get hend)).length := by
        rw [String.length_utf8EncodeChar]; exact String.Pos.byteIdx_offset_next p hend
      rw [hacc, ← hoff]
      cases hst : FlatDFA.step f sid (p.get hend) with
      | none => cases f.acceptOf sid <;> rfl
      | some next =>
        have hn := hrange sid hsid _ next hst
        cases f.acceptOf sid with
        | none => exact ih next (p.next hend) (n + 1) _ bestF hn (by omega) (by omega)
        | some r => exact ih next (p.next hend) (n + 1) _ (some (r, n, p)) hn (by omega) (by omega)

/-- **One scan.** With the agreements, the byte scan from byte `p.offset.byteIdx` returns the
    flat scan from `p`, with the end as a byte offset. -/
theorem byteScan_eq_flatScanStr {s : String} (bd : ByteDFA) (f : FlatDFA)
    (hstepA : ByteStepAgree bd f) (haccA : ByteAcceptAgree bd f)
    (hnomid : ByteNoMidAccept bd f) (hrange : ByteStatesInRange f) (hpos : 0 < f.nStates)
    (p : s.Pos) :
    DFA.byteScan bd s.toUTF8 p.offset.byteIdx = (DFA.flatScanStr f p).map endProj := by
  rw [DFA.byteScan_eq_go, byteScanGo_eq_listGo, encodeChars_drop_offset, DFA.flatScanStr_eq_go]
  have hlen : (encodeChars (charsFrom p)).length = s.toUTF8.size - p.offset.byteIdx := by
    rw [← encodeChars_drop_offset, List.length_drop, ← toUTF8_size_eq]
  have := byteScanListGo_eq_flatScanStrGo bd f hstepA haccA hnomid hrange
    (s.utf8ByteSize + 1) 0 p 0 (s.toUTF8.size + 1 - p.offset.byteIdx) none hpos
    (by have := offset_le_size s p; omega)
    (by have := charsFrom_length_le_byteSize p; omega)
  simpa using this

/-! ### Properties of the flat scan result -/

theorem flatScanStrGo_pos {s : String} (f : FlatDFA) (cs0 : List Char) :
    ∀ (fuel sid : Nat) (p : s.Pos) (n : Nat) (best : Option (Nat × Nat × s.Pos)),
      charsFrom p = cs0.drop n →
      (∀ rb lb pb, best = some (rb, lb, pb) → charsFrom pb = cs0.drop lb) →
      ∀ rule len p', DFA.flatScanStrGo f fuel sid p n best = some (rule, len, p') →
        charsFrom p' = cs0.drop len := by
  intro fuel
  induction fuel with
  | zero => intro sid p n best _ hbest rule len p' h; exact hbest rule len p' h
  | succ fuel ih =>
      intro sid p n best hp hbest rule len p' heq
      rw [DFA.flatScanStrGo] at heq
      have hb2 : ∀ rb lb pb,
          (match FlatDFA.acceptOf f sid with | some rule => some (rule, n, p) | none => best)
            = some (rb, lb, pb) → charsFrom pb = cs0.drop lb := by
        intro rb lb pb hbeq
        cases hacc : FlatDFA.acceptOf f sid with
        | none => rw [hacc] at hbeq; exact hbest rb lb pb hbeq
        | some r2 =>
            rw [hacc] at hbeq
            simp only [Option.some.injEq, Prod.mk.injEq] at hbeq
            obtain ⟨_, hl, hpb⟩ := hbeq; rw [← hpb, ← hl]; exact hp
      by_cases hend : p = s.endPos
      · rw [dite_eq_left hend] at heq
        exact hb2 rule len p' heq
      · simp only [hend, dite_false] at heq
        have hcf := charsFrom_next p hend
        have hpnext : charsFrom (p.next hend) = cs0.drop (n + 1) := by
          have h1 : cs0.drop n = p.get hend :: charsFrom (p.next hend) := by rw [← hp, hcf]
          rw [List.drop_add_one_eq_tail_drop, h1]; simp
        cases hstep : FlatDFA.step f sid (p.get hend) with
        | none => rw [hstep] at heq; exact hb2 rule len p' heq
        | some next =>
            rw [hstep] at heq
            exact ih next (p.next hend) (n + 1) _ hpnext hb2 rule len p' heq

theorem flatScanStrGo_pos_le {s : String} (f : FlatDFA) (p0 : s.Pos) :
    ∀ (fuel sid : Nat) (p : s.Pos) (n : Nat) (best : Option (Nat × Nat × s.Pos)),
      p0 ≤ p →
      (∀ rb lb pb, best = some (rb, lb, pb) → p0 ≤ pb) →
      ∀ rule len p', DFA.flatScanStrGo f fuel sid p n best = some (rule, len, p') → p0 ≤ p' := by
  intro fuel
  induction fuel with
  | zero => intro sid p n best _ hbest rule len p' heq; exact hbest rule len p' heq
  | succ fuel ih =>
      intro sid p n best hp0 hbest rule len p' heq
      rw [DFA.flatScanStrGo] at heq
      have hb2 : ∀ rb lb pb,
          (match FlatDFA.acceptOf f sid with | some rule => some (rule, n, p) | none => best)
            = some (rb, lb, pb) → p0 ≤ pb := by
        intro rb lb pb hbeq
        cases hacc : FlatDFA.acceptOf f sid with
        | none => rw [hacc] at hbeq; exact hbest rb lb pb hbeq
        | some r2 =>
            rw [hacc] at hbeq
            simp only [Option.some.injEq, Prod.mk.injEq] at hbeq
            obtain ⟨_, _, hpb⟩ := hbeq; rw [← hpb]; exact hp0
      by_cases hend : p = s.endPos
      · rw [dite_eq_left hend] at heq
        exact hb2 rule len p' heq
      · simp only [hend, dite_false] at heq
        have hp0next : p0 ≤ p.next hend :=
          String.Pos.le_trans hp0 (String.Pos.le_of_lt String.Pos.lt_next)
        cases hstep : FlatDFA.step f sid (p.get hend) with
        | none => rw [hstep] at heq; exact hb2 rule len p' heq
        | some next =>
            rw [hstep] at heq
            exact ih next (p.next hend) (n + 1) _ hp0next hb2 rule len p' heq

/-- A flat scan from `p` that ends at `q` after `len` characters: `p ≤ q`, and the characters
    from `q` are those from `p` without the first `len`. -/
theorem flatScanStr_spec {s : String} (f : FlatDFA) (p : s.Pos) (rule len : Nat) (q : s.Pos)
    (h : DFA.flatScanStr f p = some (rule, len, q)) :
    p ≤ q ∧ charsFrom q = (charsFrom p).drop len := by
  rw [DFA.flatScanStr_eq_go] at h
  exact ⟨flatScanStrGo_pos_le f p _ 0 p 0 none (String.Pos.le_refl _) (by simp) rule len q h,
    flatScanStrGo_pos f (charsFrom p) _ 0 p 0 none (by simp) (by simp) rule len q h⟩

theorem extract_eq_empty_offset {s : String} (p q : s.Pos) (h : (s.extract p q).toList = []) :
    q.offset.byteIdx ≤ p.offset.byteIdx := by
  have h1 : (s.extract p q).utf8ByteSize = 0 := by
    rw [String.utf8ByteSize_eq_zero_iff]; exact String.toList_eq_nil_iff.mp h
  rw [← String.size_toByteArray, String.toByteArray_extract, ByteArray.size_extract] at h1
  have := q.isValid.le_rawEndPos
  simp only [String.Pos.Raw.le_iff, String.byteIdx_rawEndPos] at this
  rw [String.size_toByteArray] at h1
  omega

/-- The flat scan matched nothing (`len = 0`) exactly when its end does not pass `p`. -/
theorem flatScanStr_len_zero_iff {s : String} (f : FlatDFA) (p : s.Pos) (hend : p ≠ s.endPos)
    (rule len : Nat) (q : s.Pos) (h : DFA.flatScanStr f p = some (rule, len, q)) :
    len = 0 ↔ q.offset.byteIdx ≤ p.offset.byteIdx := by
  obtain ⟨hpq, hq⟩ := flatScanStr_spec f p rule len q h
  have hsplit : charsFrom p = (s.extract p q).toList ++ charsFrom q := by
    rw [charsFrom, sliceFrom_copy_split s p q hpq, String.toList_append]; rfl
  constructor
  · intro h0
    subst h0
    rw [List.drop_zero] at hq
    rw [hq] at hsplit
    have : (s.extract p q).toList = [] := by
      have := congrArg List.length hsplit
      rw [List.length_append] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    exact extract_eq_empty_offset p q this
  · intro hle
    have hpq' : p.offset.byteIdx ≤ q.offset.byteIdx := by
      simpa [String.Pos.le_iff, String.Pos.Raw.le_iff] using hpq
    have hqp : q = p := by
      apply String.Pos.ext; apply String.Pos.Raw.ext; omega
    subst hqp
    have hcf := charsFrom_next q hend
    have := congrArg List.length hq
    rw [List.length_drop, hcf] at this
    simp at this
    omega

/-- The lexeme of the byte lexer is the lexeme of the flat lexer. -/
theorem fromUTF8_extract_eq {s : String} (p q : s.Pos) :
    String.fromUTF8! (s.toUTF8.extract p.offset.byteIdx q.offset.byteIdx) = s.extract p q := by
  have hv : (s.toUTF8.extract p.offset.byteIdx q.offset.byteIdx).IsValidUTF8 := by
    have := (s.extract p q).isValidUTF8
    simpa [String.toByteArray_extract, String.toUTF8_eq_toByteArray] using this
  simp only [String.fromUTF8!, hv, dite_true]
  apply String.toByteArray_inj.1
  simp [String.toByteArray_extract, String.toUTF8_eq_toByteArray]

/-! ### The tokenizer loop -/

/-- The byte scan of `bd` returns the flat scan of `f` from every position. -/
def ScanAgree (bd : ByteDFA) (f : FlatDFA) : Prop :=
  ∀ (s : String) (p : s.Pos),
    DFA.byteScan bd s.toUTF8 p.offset.byteIdx = (DFA.flatScanStr f p).map endProj

theorem scanAgree_of_byteUnicodeValid (bd : ByteDFA) (f : FlatDFA)
    (h : byteUnicodeValid bd f = true) : ScanAgree bd f := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := agreements_of_byteUnicodeValid bd f h
  intro s p
  exact byteScan_eq_flatScanStr bd f h1 h3 h2 h4 h5 p

/-- The empty tables (a mode index past the end of both arrays) both scan nothing. -/
theorem scanAgree_default : ScanAgree default default := by
  intro s p
  have hle := offset_le_size s p
  have hb : DFA.byteScan (default : ByteDFA) s.toUTF8 p.offset.byteIdx = none := by
    have hd : (default : ByteDFA) = { nStates := 0, nBoundary := 0, trans := #[], accept := #[] } :=
      rfl
    unfold DFA.byteScan
    obtain ⟨k, hk⟩ : ∃ k, s.toUTF8.size + 1 - p.offset.byteIdx = k + 1 :=
      ⟨s.toUTF8.size - p.offset.byteIdx, by omega⟩
    rw [hk, DFA.byteScanGoU, hd]
    simp only [ByteDFA.step]
    split <;> simp
  have hf : DFA.flatScanStr (default : FlatDFA) p = none := by
    have hd : (default : FlatDFA) =
      { bounds := #[], nClasses := 0, nStates := 0, ascii := #[], trans := #[], accept := #[] } := rfl
    unfold DFA.flatScanStr DFA.flatScanStrR
    rw [DFA.flatScanStrGoU, hd]
    simp only [FlatDFA.step]
    split <;> simp [DFA.packBest] <;> rfl
  rw [hb, hf]; rfl

/-- Every mode's byte table passes `byteUnicodeValid` against that mode's flat table. -/
def byteValidAll {Tok : Type} (cb : CompiledByte Tok) : Bool :=
  cb.bytes.size == cb.flat.flats.size &&
  (List.range cb.flat.flats.size).all (fun m =>
    byteUnicodeValid (cb.bytes.getD m default) (cb.flat.flats.getD m default))

theorem scanAgree_of_byteValidAll {Tok : Type} (cb : CompiledByte Tok)
    (h : byteValidAll cb = true) :
    ∀ m, ScanAgree (cb.bytes.getD m default) (cb.flat.flats.getD m default) := by
  unfold byteValidAll at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨hsz, hall⟩ := h
  intro m
  by_cases hm : m < cb.flat.flats.size
  · exact scanAgree_of_byteUnicodeValid _ _ (hall m hm)
  · have e1 : cb.bytes.getD m default = default := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl
    have e2 : cb.flat.flats.getD m default = default := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl
    rw [e1, e2]
    exact scanAgree_default

variable {Tok : Type}

/-- **The tokenizer loop.** With every mode's scans in agreement, `lexPosAux` from byte
    `p.offset.byteIdx` and `tokenizeFlatStrPosAux` from `p` return the same token list, or
    both fail (the error payloads differ). By induction on the fuel, which both loops spend
    one per token. -/
theorem lexPosAux_toOption_eq (cb : CompiledByte Tok)
    (hscan : ∀ m, ScanAgree (cb.bytes.getD m default) (cb.flat.flats.getD m default))
    (s : String) :
    ∀ (fuel : Nat) (p : s.Pos) (cpos cpos' : Nat) (stack : List Nat)
      (acc : List (Runtime.Positioned Tok)),
      (lexPosAux cb s.toUTF8 fuel p.offset.byteIdx cpos stack acc).toOption =
        (tokenizeFlatStrPosAux cb.flat s fuel p cpos' stack acc).toOption := by
  intro fuel
  induction fuel with
  | zero => intro p cpos cpos' stack acc; rfl
  | succ fuel ih =>
    intro p cpos cpos' stack acc
    unfold lexPosAux tokenizeFlatStrPosAux
    by_cases hend : p = s.endPos
    · have hi : p.offset.byteIdx ≥ s.toUTF8.size := by
        rw [(eq_endPos_iff_offset s p).1 hend]; exact Nat.le_refl _
      simp only [hi, ite_true]
      rw [dite_eq_left hend]
      rcases stack with _ | ⟨a, _ | ⟨b, t⟩⟩
      · rfl
      · cases cb.flat.base.eofToken with
        | none => rfl
        | some tok =>
          simp only [Except.toOption]
          congr
      · rfl
    · have hi : ¬ p.offset.byteIdx ≥ s.toUTF8.size := by
        have h1 := offset_le_size s p
        have h2 : p.offset.byteIdx ≠ s.toUTF8.size := fun h => hend ((eq_endPos_iff_offset s p).2 h)
        omega
      simp only [hi, ite_false]
      rw [dite_eq_right hend, DFA.ScanRes.elim_eq]
      have hR : (DFA.flatScanStrR (cb.flat.flats.getD (stack.headD cb.flat.base.start) default) p).toOption
          = DFA.flatScanStr (cb.flat.flats.getD (stack.headD cb.flat.base.start) default) p := rfl
      rw [hR, hscan (stack.headD cb.flat.base.start) s p]
      cases hsc : DFA.flatScanStr (cb.flat.flats.getD (stack.headD cb.flat.base.start) default) p with
      | none => rfl
      | some res =>
        obtain ⟨rule, len, q⟩ := res
        have hz := flatScanStr_len_zero_iff _ p hend rule len q hsc
        simp only [Option.map_some, endProj]
        by_cases hlen : len = 0
        · have hle : q.offset.byteIdx ≤ p.offset.byteIdx := hz.1 hlen
          simp only [hle, ite_true, hlen]
          rfl
        · have hle : ¬ q.offset.byteIdx ≤ p.offset.byteIdx := fun h => hlen (hz.2 h)
          simp only [hle, ite_false, hlen]
          rw [fromUTF8_extract_eq p q]
          cases (((cb.flat.base.acts.getD (stack.headD cb.flat.base.start) #[]).getD rule
              (fun _ => {})) (bif cb.flat.needsText (stack.headD cb.flat.base.start) rule then
                s.extract p q else "")).emit with
          | none => exact ih q _ _ _ _
          | some tok => exact ih q _ _ _ _

/-- `lexPos` and the positioned flat tokenizer agree, given the per-mode scan agreements. -/
theorem posLexerAgrees_of_scanAgree (cb : CompiledByte Tok)
    (hscan : ∀ m, ScanAgree (cb.bytes.getD m default) (cb.flat.flats.getD m default)) :
    PosLexerAgrees cb (tokenizeFlatStrPos cb.flat) := by
  intro s
  unfold lexPos tokenizeFlatStrPos
  have hsz : s.toUTF8.size = s.utf8ByteSize := by simp
  have := lexPosAux_toOption_eq cb hscan s (s.toUTF8.size + 1) s.startPos 0 0
    [cb.flat.base.start] []
  rw [hsz] at this
  simpa using this

/-- **`PosLexerAgrees` from the Boolean check.** If every mode's byte table passes
    `byteUnicodeValid` against its flat table (`byteValidAll`, per lexer by `native_decide`),
    the positioned byte lexer and the positioned flat lexer succeed on the same inputs with
    the same tokens and spans. No restriction on modes or actions. -/
theorem posLexerAgrees_of_byteValidAll (cb : CompiledByte Tok) (h : byteValidAll cb = true) :
    PosLexerAgrees cb (tokenizeFlatStrPos cb.flat) :=
  posLexerAgrees_of_scanAgree cb (scanAgree_of_byteValidAll cb h)

/-- **`tokenizeByte` from `PosLexerAgrees`.** The bare byte tokenizer succeeds exactly when
    `tokenize` does, with the token values of `tokenize`. -/
theorem tokenizeByte_toOption (cb : CompiledByte Tok)
    {tokenize : String → Except LexError (List (Runtime.Positioned Tok))}
    (h : PosLexerAgrees cb tokenize) (s : String) :
    (tokenizeByte cb s).toOption = ((tokenize s).toOption).map (List.map (·.val)) := by
  rw [tokenizeByte_eq_lexPos, ← h s]
  cases lexPos cb s <;> rfl

end Lexer
