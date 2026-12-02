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
public import LeanParserGenerator.Lexer.BytePull
public import LeanParserGenerator.Runtime.ExecStream

/-!
The stream engine specialized to the byte pull lexer.

`goStream` is `Runtime.Exec.goSrc` over `pullSource pull` with the source state passed as loose
arguments (fuel, position, mode stack, EOF flag) and the lookahead as `(isEnd, t, a, b)`, so a
step allocates no `Option`, pair or `PullSt`. It is `@[specialize]`, so each call site with a
concrete `pull` gets its own copy. `goStream_eq_goSrc` and `runStream_eq_runSrc` prove it equal
to `goSrc`/`runSrc` by induction on fuel, with no lexer reasoning.

`runStreamFast` instantiates `pull` with `pullAuxF` over a generated `FastActs` table. Given
`fa.Agrees cb.flat.base.acts`, it equals `runSrc` over `pullSource (pullAux cb bytes)`
(`runStreamFast_eq_runSrc`), hence `goFast` on the list `lexPos` returns (`runStreamFast_eq`),
`Exec.run` on the decoded list (`runStreamFast_eq_run`), and on every input either the latter or
a lex error after a delivered prefix (`runStreamFast_total`).
-/

@[expose] public section

namespace Lexer

open Runtime Runtime.Exec

variable {W T S : Type}

/-- The stream engine. The lookahead is `(isEnd, t, a, b)`: the stream is exhausted (`isEnd`),
    or the next token `t` over bytes `[a, b)`. The lexer state is `(lf, li, ls)` (fuel, position,
    mode stack) and `lfin` (the EOF token was returned). -/
@[specialize] def goStream [ops : StackOps W T S] [Inhabited T] (f : FlatTable (NodeSpan × W))
    (fuse : Nat → S → S) (term : T → Nat) (pull : Nat → Nat → List Nat → Pull T) :
    Nat → S → Bool → T → Nat → Nat → Nat → Nat → List Nat → Bool → Result (NodeSpan × W)
  | 0, _, _, _, _, _, _, _, _, _ => .timeout
  | fuel + 1, stk, isEnd, t, a, b, lf, li, ls, lfin =>
    let s := ops.top f.startState stk
    match f.defRedData.getD s none with
    | some p =>
      reduceFast (ops := ops) f fuse p stk
        (fun stk' => goStream f fuse term pull fuel stk' isEnd t a b lf li ls lfin)
    | none =>
      let tm := if isEnd then f.eof.1 else term t
      match f.actionData.getD (s * f.actWidth + tm) .error with
      | .shift s' =>
        if isEnd then
          goStream f fuse term pull fuel (ops.pushEof s' stk) isEnd t a b lf li ls lfin
        else
          let stk' := ops.pushTok s' ⟨t, ⟨⟨a⟩, ⟨b⟩⟩⟩ stk
          if lfin then goStream f fuse term pull fuel stk' true default 0 0 lf li ls lfin
          else
            match pull lf li ls with
            | .err e => .err (lexMsg e)
            | .tok t' a' b' lf' ls' => goStream f fuse term pull fuel stk' false t' a' b' lf' b' ls' false
            | .eofTok t' n => goStream f fuse term pull fuel stk' false t' n n lf li ls true
            | .done => goStream f fuse term pull fuel stk' true default 0 0 lf li ls false
      | .reduce p =>
        reduceFast (ops := ops) f fuse p stk
          (fun stk' => goStream f fuse term pull fuel stk' isEnd t a b lf li ls lfin)
      | .accept => ops.accept stk
      | .error => .reject s tm

/-- Fetch the first token with `pull lf0 0 [start]`, then run `goStream`. -/
@[inline] def runStream [ops : StackOps W T S] [Inhabited T] (f : FlatTable (NodeSpan × W))
    (fuse : Nat → S → S) (term : T → Nat) (pull : Nat → Nat → List Nat → Pull T)
    (lf0 start : Nat) (fuel : Nat) : Result (NodeSpan × W) :=
  match pull lf0 0 [start] with
  | .err e => .err (lexMsg e)
  | .tok t a b lf' ls' => goStream f fuse term pull fuel ops.nil false t a b lf' b ls' false
  | .eofTok t n => goStream f fuse term pull fuel ops.nil false t n n lf0 0 [] true
  | .done => goStream f fuse term pull fuel ops.nil true default 0 0 lf0 0 [] false

theorem goStream_eq_goSrc [ops : StackOps W T S] [Inhabited T]
    (f : FlatTable (NodeSpan × W)) (fuse : Nat → S → S) (term : T → Nat)
    (pull : Nat → Nat → List Nat → Pull T) :
    ∀ (fuel : Nat) (stk : S) (isEnd : Bool) (t : T) (a b lf li : Nat) (ls : List Nat)
      (lfin : Bool) (st : PullSt),
      st.fin = lfin → (isEnd = false → lfin = false → st = ⟨false, lf, li, ls⟩) →
      goStream f fuse term pull fuel stk isEnd t a b lf li ls lfin =
        goSrc f fuse term (pullSource pull) fuel stk
          (if isEnd then none else some (t, ⟨⟨a⟩, ⟨b⟩⟩)) st
  | 0, stk, isEnd, t, a, b, lf, li, ls, lfin, st, _, _ => by simp [goStream, goSrc]
  | fuel + 1, stk, isEnd, t, a, b, lf, li, ls, lfin, st, hf, hs => by
    have ih := goStream_eq_goSrc f fuse term pull fuel
    cases isEnd with
    | true =>
      have ih' : ∀ stk', goStream f fuse term pull fuel stk' true t a b lf li ls lfin =
          goSrc f fuse term (pullSource pull) fuel stk' none st :=
        fun stk' => ih stk' true t a b lf li ls lfin st hf hs
      simp only [goStream, goSrc, ih', ite_true]
      try rfl
    | false =>
      have ih' : ∀ stk', goStream f fuse term pull fuel stk' false t a b lf li ls lfin =
          goSrc f fuse term (pullSource pull) fuel stk' (some (t, ⟨⟨a⟩, ⟨b⟩⟩)) st :=
        fun stk' => ih stk' false t a b lf li ls lfin st hf hs
      simp only [goStream, goSrc, ih', Bool.false_eq_true, ite_false]
      cases hd : f.defRedData.getD (ops.top f.startState stk) none with
      | some p => rfl
      | none =>
        simp only
        cases hact : f.actionData.getD (ops.top f.startState stk * f.actWidth + term t) .error with
        | shift s' =>
          simp only
          by_cases hl : lfin = true
          · have hfin : st.fin = true := by rw [hf, hl]
            simp only [hl, ite_true, pullSource_fin pull st hfin]
            exact ih _ true default 0 0 lf li ls true st hfin (fun h => by cases h)
          · have hl' : lfin = false := by simpa using hl
            have hst := hs rfl hl'
            simp only [hl', Bool.false_eq_true, ite_false]
            subst hst
            simp only [pullSource, Bool.false_eq_true, ite_false]
            cases hpa : pull lf li ls with
            | err e => rfl
            | tok t' a' b' lf' ls' =>
              exact ih _ false t' a' b' lf' b' ls' false ⟨false, lf', b', ls'⟩ rfl (fun _ _ => rfl)
            | eofTok t' n =>
              exact ih _ false t' n n lf li ls true ⟨true, lf, li, ls⟩ rfl (fun _ h => by cases h)
            | done =>
              exact ih _ true default 0 0 lf li ls false ⟨false, lf, li, ls⟩ rfl (fun h => by cases h)
        | reduce p => simp only
        | accept => simp only
        | error => simp only

/-- `runStream` is `runSrc` over `pullSource pull`. -/
theorem runStream_eq_runSrc [ops : StackOps W T S] [Inhabited T]
    (f : FlatTable (NodeSpan × W)) (fuse : Nat → S → S) (term : T → Nat)
    (pull : Nat → Nat → List Nat → Pull T) (lf0 start : Nat) (fuel : Nat) :
    runStream f fuse term pull lf0 start fuel =
      runSrc f fuse term (pullSource pull) ⟨false, lf0, 0, [start]⟩ fuel := by
  unfold runStream runSrc
  simp only [pullSource, Bool.false_eq_true, ite_false]
  cases hpa : pull lf0 0 [start] with
  | err e => rfl
  | tok t a b lf' ls' =>
    exact goStream_eq_goSrc f fuse term pull fuel _ false t a b lf' b ls' false
      ⟨false, lf', b, ls'⟩ rfl (fun _ _ => rfl)
  | eofTok t n =>
    exact goStream_eq_goSrc f fuse term pull fuel _ false t n n _ 0 [] true
      ⟨true, lf0, 0, [start]⟩ rfl (fun _ h => by cases h)
  | done =>
    exact goStream_eq_goSrc f fuse term pull fuel _ true default 0 0 _ 0 [] false
      ⟨false, lf0, 0, [start]⟩ rfl (fun h => by cases h)

/-! ### Fast instance -/

/-- The stream engine over `input`, pulling with `pullAuxF` over the action table `fa`. -/
@[inline] def runStreamFast [ops : StackOps W T S] [Inhabited T] (f : FlatTable (NodeSpan × W))
    (fuse : Nat → S → S) (term : T → Nat) (cb : CompiledByte T) (fa : FastActs T)
    (input : String) (fuel : Nat) : Result (NodeSpan × W) :=
  let bytes := input.toUTF8
  runStream f fuse term (pullAuxF cb fa input bytes) (bytes.size + 1) cb.flat.base.start fuel

section Fast

variable [ops : StackOps W T S] [Inhabited T] (f : FlatTable (NodeSpan × W)) (fuse : Nat → S → S)
  (term : T → Nat) (cb : CompiledByte T) (fa : FastActs T)

theorem runStreamFast_eq_runSrc (h : fa.Agrees cb.flat.base.acts) (input : String)
    (fuel : Nat) :
    runStreamFast f fuse term cb fa input fuel =
      runSrc f fuse term (pullSource (pullAux cb input.toUTF8))
        ⟨false, input.toUTF8.size + 1, 0, [cb.flat.base.start]⟩ fuel := by
  unfold runStreamFast
  simp only []
  rw [pullAuxF_eq cb fa h input]
  exact runStream_eq_runSrc f fuse term _ _ _ fuel

/-- When `lexPos` lexes the whole input to `ts`, the stream engine returns what `goFast`
    returns on `ts`. -/
theorem runStreamFast_eq (h : fa.Agrees cb.flat.base.acts) (input : String)
    (ts : List (Positioned T)) (hlex : lexPos cb input = .ok ts) (fuel : Nat) :
    runStreamFast f fuse term cb fa input fuel = goFast f fuse term fuel ops.nil ts := by
  rw [runStreamFast_eq_runSrc f fuse term cb fa h]
  exact runSrc_eq f fuse term _ _ ts
    (pullSource_denotes cb input.toUTF8 ts.length _ 0 _ ts rfl hlex) fuel

/-- Through `runFast_eq_run`: the stream engine returns what `Exec.run` returns on the decoded
    list `lexPos` produces. -/
theorem runStreamFast_eq_run {val : T → W} (hl : ops.Lawful val f.eof.2)
    (hfuse : FuseOK ops f fuse) (h : fa.Agrees cb.flat.base.acts) (input : String)
    (ts : List (Positioned T)) (hlex : lexPos cb input = .ok ts) (logN : Nat) :
    runStreamFast f fuse term cb fa input (2 ^ logN) =
      run f.toExecTable (ts.map (decodeWith term val)) logN := by
  rw [runStreamFast_eq_runSrc f fuse term cb fa h]
  exact runSrc_eq_run f fuse term _ hl hfuse _ ts
    (pullSource_denotes cb input.toUTF8 ts.length _ 0 _ ts rfl hlex) logN

/-- For every input, either the pull source denotes a list `ts` and the stream engine returns
    `goFast`'s verdict on `ts`, or the source delivers a prefix `ts` and then fails with `e`, and
    for every continuation `tail` the engine returns `.err e` or `goFast`'s verdict on
    `ts ++ tail`. -/
theorem runStreamFast_total (h : fa.Agrees cb.flat.base.acts) (input : String) (fuel : Nat) :
    (∃ ts, Denotes (pullSource (pullAux cb input.toUTF8))
        ⟨false, input.toUTF8.size + 1, 0, [cb.flat.base.start]⟩ ts ∧
      runStreamFast f fuse term cb fa input fuel = goFast f fuse term fuel ops.nil ts) ∨
    (∃ ts e, Fails (pullSource (pullAux cb input.toUTF8))
        ⟨false, input.toUTF8.size + 1, 0, [cb.flat.base.start]⟩ ts e ∧
      ∀ tail, runStreamFast f fuse term cb fa input fuel = .err e ∨
        runStreamFast f fuse term cb fa input fuel = goFast f fuse term fuel ops.nil (ts ++ tail)) := by
  rw [runStreamFast_eq_runSrc f fuse term cb fa h]
  rcases pullSource_total cb input.toUTF8 (input.toUTF8.size + 1) 0 [cb.flat.base.start] with
    ⟨ts, hD⟩ | ⟨ts, e, hF⟩
  · exact Or.inl ⟨ts, hD, runSrc_eq f fuse term _ _ ts hD fuel⟩
  · exact Or.inr ⟨ts, e, hF, fun tail => runSrc_err_or_eq f fuse term _ _ e ts hF tail fuel⟩

end Fast

end Lexer
