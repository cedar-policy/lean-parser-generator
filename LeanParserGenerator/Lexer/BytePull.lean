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
public import LeanParserGenerator.Lexer.ByteTokenize
public import LeanParserGenerator.Lexer.FastAct
public import LeanParserGenerator.Runtime.ExecStream

/-!
The byte lexer one token at a time, as a pull source for `Runtime.Exec.goSrc`.

`pullAux` is the body of `lexPosAux` cut at each emitted token: it scans, skipping the rules
whose action emits nothing, until the next token, and returns it with the lexer state after it
(the remaining fuel, the position and the mode stack). `pullAux_spec` states what it returns in
terms of `lexPosAux` from the same state. `pullAuxF` is the same step over `FastActs`,
`lexemeAt` and the packed scan `DFA.byteScanP`; `pullAuxF_eq` proves it equal to `pullAux`.

`pullSource pull` is the `Source` over `PullSt` built from a pull function. For
`pull = pullAux cb bytes`: `pullSource_denotes` (if `lexPosAux` returns `ts`, the source denotes
`ts`), its converse `lexPosAux_of_denotes`, and `pullSource_total` (every start state either
denotes a list or delivers a prefix and then an error).
-/

@[expose] public section

namespace Lexer

open Runtime Runtime.Exec

variable {Tk : Type}

/-- The result of one pull. -/
inductive Pull (Tk : Type) where
  | err (e : LexError)
  /-- The next token `t` over bytes `[s, e)`, then the state `(fuel, e, stack)`. -/
  | tok (t : Tk) (s e : Nat) (fuel : Nat) (stack : List Nat)
  /-- The EOF token; nothing follows it. -/
  | eofTok (t : Tk) (n : Nat)
  /-- End of input with no EOF token. -/
  | done

/-- Scan from byte `i` with mode stack `stack` until the next emitted token. -/
def pullAux (cb : CompiledByte Tk) (bytes : ByteArray) :
    Nat → Nat → List Nat → Pull Tk
  | 0, i, _ => .err { pos := i, char := none }
  | fuel + 1, i, stack =>
      if i ≥ bytes.size then
        match stack with
        | [_] =>
            match cb.flat.base.eofToken with
            | some tok => .eofTok tok bytes.size
            | none => .done
        | _ => .err { pos := i, char := none }
      else
        let mode := stack.headD cb.flat.base.start
        let bdfa := cb.bytes.getD mode default
        match DFA.byteScan bdfa bytes i with
        | some (rule, endi) =>
            if endi ≤ i then .err { pos := i, char := none }
            else
              let matched :=
                bif cb.flat.needsText mode rule then
                  String.fromUTF8! (bytes.extract i endi)
                else ""
              let act := (cb.flat.base.acts.getD mode #[]).getD rule (fun _ => {})
              let a := act matched
              let stack' := match a.trans with
                | .stay => stack | .push m => m :: stack | .pop => stack.tail
              match a.emit with
              | some tok => .tok tok i endi fuel stack'
              | none => pullAux cb bytes fuel endi stack'
        | none => .err { pos := i, char := none }

/-- `pullAux` over `FastActs`, slicing the lexeme of `input` with `lexemeAt`, only on emit.
    The scan uses `DFA.byteScanP`, whose result is one `Nat` instead of an `Option` of a pair. -/
def pullAuxF [Inhabited Tk] (cb : CompiledByte Tk) (fa : FastActs Tk) (input : String)
    (bytes : ByteArray) : Nat → Nat → List Nat → Pull Tk
  | 0, i, _ => .err { pos := i, char := none }
  | fuel + 1, i, stack =>
      if i ≥ bytes.size then
        match stack with
        | [_] =>
            match cb.flat.base.eofToken with
            | some tok => .eofTok tok bytes.size
            | none => .done
        | _ => .err { pos := i, char := none }
      else
        let mode := stack.headD cb.flat.base.start
        let bdfa := cb.bytes.getD mode default
        let hit := fun (rule endi : Nat) =>
          if endi ≤ i then Pull.err { pos := i, char := none }
          else
            let f := fa.get mode rule
            let stack' := match f.trans with
              | .stay => stack | .push m => m :: stack | .pop => stack.tail
            if f.emit then
              let matched :=
                bif cb.flat.needsText mode rule then lexemeAt input i endi else ""
              .tok (f.tok matched) i endi fuel stack'
            else pullAuxF cb fa input bytes fuel endi stack'
        -- The packed scan result avoids the `some` and the pair of `byteScan`; the value 1
        -- (a rule index of at least `scanPackK`) falls back to `byteScan`.
        let w := DFA.byteScanP bdfa bytes i
        if w = 0 then .err { pos := i, char := none }
        else if w = 1 then
          match DFA.byteScan bdfa bytes i with
          | some (rule, endi) => hit rule endi
          | none => .err { pos := i, char := none }
        else hit ((w - 2) % DFA.scanPackK) ((w - 2) / DFA.scanPackK)

/-- Lex errors travel in `Result.err`, which the verified parser never returns. -/
def lexMsg (e : LexError) : String := s!"lex error at byte {e.pos}"

/-- What `pullAux` returns, in terms of the reference lexer from the same state (`cpos = i`). -/
def PullSpec (cb : CompiledByte Tk) (bytes : ByteArray) :
    Pull Tk → Except LexError (List (Positioned Tk)) → Prop
  | .err e, l => l = .error e
  | .tok t a b fuel' stack', l =>
      l = (lexPosAux cb bytes fuel' b b stack' []).map (fun r => ⟨t, ⟨⟨a⟩, ⟨b⟩⟩⟩ :: r)
  | .eofTok t n, l => l = .ok [⟨t, ⟨⟨n⟩, ⟨n⟩⟩⟩]
  | .done, l => l = .ok []

theorem pullAux_spec (cb : CompiledByte Tk) (bytes : ByteArray) :
    ∀ (fuel i : Nat) (stack : List Nat),
      PullSpec cb bytes (pullAux cb bytes fuel i stack) (lexPosAux cb bytes fuel i i stack []) := by
  intro fuel
  induction fuel with
  | zero => intro i stack; rfl
  | succ fuel ih =>
    intro i stack
    unfold pullAux lexPosAux
    by_cases hi : i ≥ bytes.size
    · simp only [hi, ite_true]
      rcases stack with _ | ⟨a, _ | ⟨c, t⟩⟩
      · rfl
      · cases cb.flat.base.eofToken with
        | none => rfl
        | some tok => rfl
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
          | none => exact ih _ _
          | some tok =>
            show _ = _
            rw [lexPosAux_acc]
            simp [Except.map]
            rfl

theorem pullAux_fuel_lt (cb : CompiledByte Tk) (bytes : ByteArray) :
    ∀ (fuel i : Nat) (stack : List Nat) (t : Tk) (a b f' : Nat) (s' : List Nat),
      pullAux cb bytes fuel i stack = .tok t a b f' s' → f' < fuel := by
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
      cases hs : DFA.byteScan (cb.bytes.getD (stack.headD cb.flat.base.start) default) bytes i with
      | none => intro h; cases h
      | some r =>
        obtain ⟨rule, endi⟩ := r
        by_cases he : endi ≤ i
        · simp only [he, ite_true]; intro h; cases h
        · simp only [he, ite_false]
          cases hem : (((cb.flat.base.acts.getD (stack.headD cb.flat.base.start) #[]).getD rule
              (fun _ => {})) _).emit with
          | none =>
            intro h
            have := ih _ _ _ _ _ _ _ h
            omega
          | some tok =>
            intro h
            cases h
            omega

/-- The fast step equals `pullAux` when `fa` describes the actions. -/
theorem pullAuxF_eq [Inhabited Tk] (cb : CompiledByte Tk) (fa : FastActs Tk)
    (h : fa.Agrees cb.flat.base.acts) (input : String) :
    pullAuxF cb fa input input.toUTF8 = pullAux cb input.toUTF8 := by
  funext fuel
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext i stack
    unfold pullAuxF pullAux
    by_cases hi : i ≥ input.toUTF8.size
    · simp only [hi, ite_true]
    · simp only [hi, ite_false]
      rw [DFA.byteScanP_eq]
      cases DFA.byteScan (cb.bytes.getD (stack.headD cb.flat.base.start) default) input.toUTF8 i with
      | none => rfl
      | some r =>
        obtain ⟨rule, endi⟩ := r
        simp only [DFA.encodeScan_some_ne_zero, ite_false]
        by_cases hr : rule < DFA.scanPackK
        · have h1 : DFA.encodeScan (some (rule, endi)) ≠ 1 := by
            simp only [DFA.encodeScan, hr, ite_true]; omega
          simp only [h1, ite_false, DFA.encodeScan_rule rule endi hr,
            DFA.encodeScan_end rule endi hr]
          by_cases he : endi ≤ i
          · simp only [he, ite_true]
          · simp only [he, ite_false]
            rw [h]
            simp only [FastAct.toAct, lexemeAt_eq, ih]
            cases (fa.get (stack.headD cb.flat.base.start) rule).emit <;> rfl
        · have h1 : DFA.encodeScan (some (rule, endi)) = 1 := by
            simp only [DFA.encodeScan, hr, ite_false]
          simp only [h1, ite_true]
          by_cases he : endi ≤ i
          · simp only [he, ite_true]
          · simp only [he, ite_false]
            rw [h]
            simp only [FastAct.toAct, lexemeAt_eq, ih]
            cases (fa.get (stack.headD cb.flat.base.start) rule).emit <;> rfl

/-! ### Pull source -/

/-- Pull state: whether the EOF token was returned, then the lexer's fuel, position and mode
    stack. -/
structure PullSt where
  fin : Bool
  fuel : Nat
  pos : Nat
  stack : List Nat

/-- The pull source of a pull function. -/
def pullSource (pull : Nat → Nat → List Nat → Pull Tk) : Source PullSt Tk where
  next st :=
    if st.fin then .done
    else match pull st.fuel st.pos st.stack with
      | .err e => .err (lexMsg e)
      | .tok t a b lf' ls' => .tok t ⟨⟨a⟩, ⟨b⟩⟩ ⟨false, lf', b, ls'⟩
      | .eofTok t n => .tok t ⟨⟨n⟩, ⟨n⟩⟩ ⟨true, st.fuel, st.pos, st.stack⟩
      | .done => .done

theorem pullSource_fin (pull : Nat → Nat → List Nat → Pull Tk) (st : PullSt)
    (h : st.fin = true) : (pullSource pull).next st = .done := by
  simp [pullSource, h]

/-- If the reference lexer returns `ts` from a state, the pull source denotes `ts`. -/
theorem pullSource_denotes (cb : CompiledByte Tk) (bytes : ByteArray) :
    ∀ (n : Nat) (lf li : Nat) (ls : List Nat) (ts : List (Positioned Tk)), ts.length = n →
      lexPosAux cb bytes lf li li ls [] = .ok ts →
      Denotes (pullSource (pullAux cb bytes)) ⟨false, lf, li, ls⟩ ts := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro lf li ls ts hn hlex
    have hp := pullAux_spec cb bytes lf li ls
    cases hpa : pullAux cb bytes lf li ls with
    | err e =>
      rw [hpa] at hp
      simp only [PullSpec] at hp
      rw [hp] at hlex; cases hlex
    | tok t a b lf' ls' =>
      rw [hpa] at hp
      simp only [PullSpec] at hp
      rw [hp] at hlex
      cases hin : lexPosAux cb bytes lf' b b ls' [] with
      | error e => rw [hin] at hlex; cases hlex
      | ok tail =>
        rw [hin] at hlex
        simp only [Except.map, Except.ok.injEq] at hlex
        subst hlex
        refine Denotes.tok (s' := ⟨false, lf', b, ls'⟩) (by simp [pullSource, hpa]) ?_
        exact ih tail.length (by simp at hn; omega) lf' b ls' tail rfl hin
    | eofTok t m =>
      rw [hpa] at hp
      simp only [PullSpec] at hp
      rw [hp] at hlex
      simp only [Except.ok.injEq] at hlex
      subst hlex
      have hn : (pullSource (pullAux cb bytes)).next ⟨false, lf, li, ls⟩ =
          .tok t ⟨⟨m⟩, ⟨m⟩⟩ ⟨true, lf, li, ls⟩ := by simp [pullSource, hpa]
      exact Denotes.tok hn (Denotes.done (pullSource_fin _ _ rfl))
    | done =>
      rw [hpa] at hp
      simp only [PullSpec] at hp
      rw [hp] at hlex
      simp only [Except.ok.injEq] at hlex
      subst hlex
      exact Denotes.done (by simp [pullSource, hpa])

/-- Conversely, the list the pull source denotes is what the reference lexer returns. -/
theorem lexPosAux_of_denotes (cb : CompiledByte Tk) (bytes : ByteArray) (lf li : Nat)
    (ls : List Nat) (ts : List (Positioned Tk))
    (hD : Denotes (pullSource (pullAux cb bytes)) ⟨false, lf, li, ls⟩ ts) :
    lexPosAux cb bytes lf li li ls [] = .ok ts := by
  suffices H : ∀ st ts, Denotes (pullSource (pullAux cb bytes)) st ts → st.fin = false →
      lexPosAux cb bytes st.fuel st.pos st.pos st.stack [] = .ok ts from H _ _ hD rfl
  intro st ts hD hfin
  induction hD with
  | @done s hn =>
    have hp := pullAux_spec cb bytes s.fuel s.pos s.stack
    simp only [pullSource, hfin, Bool.false_eq_true, ite_false] at hn
    cases hpa : pullAux cb bytes s.fuel s.pos s.stack with
    | done => rw [hpa] at hp; exact hp
    | err e => rw [hpa] at hn; cases hn
    | tok t a b lf' ls' => rw [hpa] at hn; cases hn
    | eofTok t n => rw [hpa] at hn; cases hn
  | @tok s s' t sp ts' hn hD' ih =>
    have hp := pullAux_spec cb bytes s.fuel s.pos s.stack
    simp only [pullSource, hfin, Bool.false_eq_true, ite_false] at hn
    cases hpa : pullAux cb bytes s.fuel s.pos s.stack with
    | done => rw [hpa] at hn; cases hn
    | err e => rw [hpa] at hn; cases hn
    | tok t0 a b lf' ls' =>
      rw [hpa] at hn hp
      simp only [Step.tok.injEq] at hn
      obtain ⟨rfl, rfl, rfl⟩ := hn
      rw [hp, ih rfl]
      rfl
    | eofTok t0 n =>
      rw [hpa] at hn hp
      simp only [Step.tok.injEq] at hn
      obtain ⟨rfl, rfl, rfl⟩ := hn
      cases hD' with
      | done _ => exact hp
      | tok hn' _ => simp [pullSource] at hn'

/-- Every pull state either denotes a list or delivers a prefix and then an error. -/
theorem pullSource_total (cb : CompiledByte Tk) (bytes : ByteArray) :
    ∀ (lf li : Nat) (ls : List Nat),
      (∃ ts, Denotes (pullSource (pullAux cb bytes)) ⟨false, lf, li, ls⟩ ts) ∨
      (∃ ts e, Fails (pullSource (pullAux cb bytes)) ⟨false, lf, li, ls⟩ ts e) := by
  intro lf
  induction lf using Nat.strongRecOn with
  | _ lf ih =>
    intro li ls
    cases hpa : pullAux cb bytes lf li ls with
    | err e => exact Or.inr ⟨[], lexMsg e, Fails.err (by simp [pullSource, hpa])⟩
    | tok t a b lf' ls' =>
      have hlt := pullAux_fuel_lt cb bytes lf li ls t a b lf' ls' hpa
      have hn : (pullSource (pullAux cb bytes)).next ⟨false, lf, li, ls⟩ =
          .tok t ⟨⟨a⟩, ⟨b⟩⟩ ⟨false, lf', b, ls'⟩ := by simp [pullSource, hpa]
      rcases ih lf' hlt b ls' with ⟨ts, h⟩ | ⟨ts, e, h⟩
      · exact Or.inl ⟨_, Denotes.tok hn h⟩
      · exact Or.inr ⟨_, e, Fails.tok hn h⟩
    | eofTok t n =>
      have hn : (pullSource (pullAux cb bytes)).next ⟨false, lf, li, ls⟩ =
          .tok t ⟨⟨n⟩, ⟨n⟩⟩ ⟨true, lf, li, ls⟩ := by simp [pullSource, hpa]
      exact Or.inl ⟨_, Denotes.tok hn (Denotes.done (pullSource_fin _ _ rfl))⟩
    | done => exact Or.inl ⟨[], Denotes.done (by simp [pullSource, hpa])⟩

/-- The positioned byte lexer `lexPos` and a tokenizer agree on which inputs lex and on the
    tokens. Stated on `toOption` because the error payloads differ (`lexPos` reports a byte
    offset and no character). `posLexerAgrees_of_byteValidAll` (`Lexer/ByteAgree.lean`)
    proves it for `tokenizeFlatStrPos cb.flat` from a Boolean check. -/
def PosLexerAgrees (cb : CompiledByte Tk)
    (tokenize : String → Except LexError (List (Positioned Tk))) : Prop :=
  ∀ s, (lexPos cb s).toOption = (tokenize s).toOption

end Lexer
