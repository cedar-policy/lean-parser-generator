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
public import LeanParserGenerator.Runtime.ExecFast
public import LeanParserGenerator.Runtime.Span

/-!
The LR engine over an abstract pull token source.

A `Source` is a step function on a state `σ`. `Denotes src s ts` says that pulling from `s`
until `.done` yields exactly `ts`; `Fails src s ts e` says that it yields `ts` and then
`.err e`. A source that never reaches `.done` or `.err` from `s` satisfies neither.

`goSrc` is `goFast` with its input list replaced by one token of lookahead and the source state
after that token. The next token is pulled right after each shift, so no token list exists. A
source error is returned as `Result.err`.

* `goSrc_eq`, `runSrc_eq`, `runSrc_eq_run`: if the source denotes the token list, `goSrc`
  returns what `goFast` returns on that list (and, by `runFast_eq_run`, what `Exec.run` returns
  on the decoded list).
* `goSrc_err_or_eq`, `runSrc_err_or_eq`: if the source delivers `ts` and then fails with `e`,
  the engine returns `.err e` or the verdict of `goFast` on `ts ++ tail`, for every `tail`.
-/

@[expose] public section

namespace Runtime.Exec

/-! ### Sources -/

/-- One pull: a token with its span and the state after it, the end of the stream, or a failure. -/
inductive Step (σ T : Type) where
  | tok (t : T) (sp : Span) (s' : σ)
  | done
  | err (e : String)

/-- A pull source over states `σ`. -/
structure Source (σ T : Type) where
  next : σ → Step σ T

section Sources

variable {σ T : Type}

/-- Pulling from `s` until `.done` yields `ts`. -/
inductive Denotes (src : Source σ T) : σ → List (Positioned T) → Prop where
  | done {s : σ} : src.next s = .done → Denotes src s []
  | tok {s s' : σ} {t : T} {sp : Span} {ts : List (Positioned T)} :
      src.next s = .tok t sp s' → Denotes src s' ts → Denotes src s (⟨t, sp⟩ :: ts)

/-- Pulling from `s` yields `ts`, then fails with `e`. -/
inductive Fails (src : Source σ T) : σ → List (Positioned T) → String → Prop where
  | err {s : σ} {e : String} : src.next s = .err e → Fails src s [] e
  | tok {s s' : σ} {t : T} {sp : Span} {ts : List (Positioned T)} {e : String} :
      src.next s = .tok t sp s' → Fails src s' ts e → Fails src s (⟨t, sp⟩ :: ts) e

theorem Denotes.nil_iff {src : Source σ T} {s : σ} :
    Denotes src s [] ↔ src.next s = .done :=
  ⟨fun h => by cases h with | done h => exact h, Denotes.done⟩

theorem Denotes.cons_iff {src : Source σ T} {s : σ} {x : Positioned T}
    {xs : List (Positioned T)} :
    Denotes src s (x :: xs) ↔ ∃ s', src.next s = .tok x.val x.span s' ∧ Denotes src s' xs := by
  constructor
  · intro h
    cases h with
    | tok h h' => exact ⟨_, h, h'⟩
  · rintro ⟨s', h, h'⟩
    cases x
    exact Denotes.tok h h'

/-- The indexed source over `n` tokens `⟨tokOf i, spanOf i⟩`; the state is the next index. -/
def indexSource (n : Nat) (tokOf : Nat → T) (spanOf : Nat → Span) : Source Nat T where
  next i := if i < n then .tok (tokOf i) (spanOf i) (i + 1) else .done

/-- The tokens `i, …, n-1` of an indexed source, as a list. -/
def idxList (n : Nat) (tokOf : Nat → T) (spanOf : Nat → Span) (i : Nat) :
    List (Positioned T) :=
  if i < n then ⟨tokOf i, spanOf i⟩ :: idxList n tokOf spanOf (i + 1) else []
termination_by n - i

theorem idxList_of_lt (n : Nat) (tokOf : Nat → T) (spanOf : Nat → Span) (i : Nat) (h : i < n) :
    idxList n tokOf spanOf i = ⟨tokOf i, spanOf i⟩ :: idxList n tokOf spanOf (i + 1) := by
  rw [idxList]; simp [h]

theorem idxList_of_ge (n : Nat) (tokOf : Nat → T) (spanOf : Nat → Span) (i : Nat) (h : ¬ i < n) :
    idxList n tokOf spanOf i = [] := by
  rw [idxList]; simp [h]

/-- The indexed source denotes the list of its remaining tokens. -/
theorem indexSource_denotes (n : Nat) (tokOf : Nat → T) (spanOf : Nat → Span) :
    ∀ k i, i + k = n → Denotes (indexSource n tokOf spanOf) i (idxList n tokOf spanOf i)
  | 0, i, h => by
    rw [idxList_of_ge _ _ _ _ (by omega)]
    exact Denotes.done (by simp [indexSource]; omega)
  | k + 1, i, h => by
    have hi : i < n := by omega
    rw [idxList_of_lt _ _ _ _ hi]
    exact Denotes.tok (by simp [indexSource, hi]) (indexSource_denotes n tokOf spanOf k (i + 1) (by omega))

end Sources

/-! ### Engine -/

variable {W T S σ : Type}

@[specialize] def goSrc [ops : StackOps W T S] (f : FlatTable (NodeSpan × W))
    (fuse : Nat → S → S) (term : T → Nat) (src : Source σ T) :
    Nat → S → Option (T × Span) → σ → Result (NodeSpan × W)
  | 0, _, _, _ => .timeout
  | fuel + 1, stk, la, st =>
    let s := ops.top f.startState stk
    match f.defRedData.getD s none with
    | some p =>
      reduceFast (ops := ops) f fuse p stk (fun stk' => goSrc f fuse term src fuel stk' la st)
    | none =>
      let t := match la with
        | none => f.eof.1
        | some (t, _) => term t
      match f.actionData.getD (s * f.actWidth + t) .error with
      | .shift s' =>
        match la with
        | none => goSrc f fuse term src fuel (ops.pushEof s' stk) none st
        | some (t, sp) =>
          let stk' := ops.pushTok s' ⟨t, sp⟩ stk
          match src.next st with
          | .tok t' sp' st' => goSrc f fuse term src fuel stk' (some (t', sp')) st'
          | .done => goSrc f fuse term src fuel stk' none st
          | .err e => .err e
      | .reduce p =>
        reduceFast (ops := ops) f fuse p stk (fun stk' => goSrc f fuse term src fuel stk' la st)
      | .accept => ops.accept stk
      | .error => .reject s t

/-- Pull the first token, then run `goSrc`. -/
@[inline] def runSrc [ops : StackOps W T S] (f : FlatTable (NodeSpan × W))
    (fuse : Nat → S → S) (term : T → Nat) (src : Source σ T) (init : σ) (fuel : Nat) :
    Result (NodeSpan × W) :=
  match src.next init with
  | .tok t sp st => goSrc f fuse term src fuel ops.nil (some (t, sp)) st
  | .done => goSrc f fuse term src fuel ops.nil none init
  | .err e => .err e

/-! ### Agreement with `goFast` -/

section Proofs

variable [ops : StackOps W T S] (f : FlatTable (NodeSpan × W)) (fuse : Nat → S → S) (term : T → Nat)
  (src : Source σ T)

theorem goSrc_eq : ∀ (fuel : Nat) (stk : S) (la : Option (T × Span)) (st : σ)
    (rest : List (Positioned T)),
    (la = none ∧ rest = [] ∨
     ∃ t sp tail, la = some (t, sp) ∧ rest = ⟨t, sp⟩ :: tail ∧ Denotes src st tail) →
    goSrc f fuse term src fuel stk la st = goFast f fuse term fuel stk rest
  | 0, stk, la, st, rest, _ => by simp [goSrc, goFast]
  | fuel + 1, stk, la, st, rest, hR => by
    have ih := goSrc_eq fuel
    rcases hR with ⟨rfl, rfl⟩ | ⟨t, sp, tail, rfl, rfl, hD⟩
    · have ih' : ∀ stk', goSrc f fuse term src fuel stk' none st = goFast f fuse term fuel stk' [] :=
        fun stk' => ih stk' none st [] (Or.inl ⟨rfl, rfl⟩)
      simp only [goSrc, goFast, ih']
      try rfl
    · have ih' : ∀ stk', goSrc f fuse term src fuel stk' (some (t, sp)) st =
          goFast f fuse term fuel stk' (⟨t, sp⟩ :: tail) :=
        fun stk' => ih stk' _ st _ (Or.inr ⟨t, sp, tail, rfl, rfl, hD⟩)
      simp only [goSrc, goFast, ih']
      cases hd : f.defRedData.getD (ops.top f.startState stk) none with
      | some p => rfl
      | none =>
        simp only []
        cases hact : f.actionData.getD (ops.top f.startState stk * f.actWidth + term t) .error with
        | shift s' =>
          simp only []
          cases tail with
          | nil =>
            have hn := Denotes.nil_iff.mp hD
            simp only [hn]
            exact ih _ none st [] (Or.inl ⟨rfl, rfl⟩)
          | cons x xs =>
            obtain ⟨s', hn, hD'⟩ := Denotes.cons_iff.mp hD
            simp only [hn]
            exact ih _ (some (x.val, x.span)) s' (x :: xs) (Or.inr ⟨_, _, _, rfl, rfl, hD'⟩)
        | reduce p => rfl
        | accept => rfl
        | error => rfl

/-- The stream engine equals `goFast` on the list the source denotes. -/
theorem runSrc_eq (init : σ) (ts : List (Positioned T)) (hD : Denotes src init ts) (fuel : Nat) :
    runSrc f fuse term src init fuel = goFast f fuse term fuel ops.nil ts := by
  unfold runSrc
  cases hD with
  | done h =>
    simp only [h]
    exact goSrc_eq f fuse term src fuel _ none init [] (Or.inl ⟨rfl, rfl⟩)
  | tok h hD' =>
    simp only [h]
    exact goSrc_eq f fuse term src fuel _ _ _ _ (Or.inr ⟨_, _, _, rfl, rfl, hD'⟩)

/-- Through `runFast_eq_run`: the stream engine returns what `Exec.run` returns on the decoded
    token list. -/
theorem runSrc_eq_run {val : T → W} (hl : ops.Lawful val f.eof.2) (hfuse : FuseOK ops f fuse)
    (init : σ) (ts : List (Positioned T)) (hD : Denotes src init ts) (logN : Nat) :
    runSrc f fuse term src init (2 ^ logN) =
      run f.toExecTable (ts.map (decodeWith term val)) logN := by
  rw [runSrc_eq f fuse term src init ts hD, ← runFast_eq_run ops f fuse term val hl hfuse]
  rfl

theorem reduceFast_err_or (e : String) (p : Nat) (stk : S) (k k' : S → Result (NodeSpan × W))
    (hk : ∀ s, k s = .err e ∨ k s = k' s) :
    reduceFast (ops := ops) f fuse p stk k = .err e ∨
    reduceFast (ops := ops) f fuse p stk k = reduceFast (ops := ops) f fuse p stk k' := by
  unfold reduceFast
  dsimp only
  by_cases hf : ops.isFail (fuse p stk) = true
  · simp only [hf, ite_true]
    cases reduceInline f p (ops.toList (ops.unfail (fuse p stk))) with
    | inl x => exact Or.inr rfl
    | inr l => exact hk _
  · simp only [hf]
    exact hk _

/-- The source delivers the prefix `ts` and then fails with `e`. The engine either returns
    `.err e`, or it never read past the prefix, and then its verdict is `goFast`'s on the prefix
    followed by any continuation `tail`. -/
theorem goSrc_err_or_eq (e : String) : ∀ (fuel : Nat) (stk : S) (t : T) (sp : Span) (st : σ)
    (ts tail : List (Positioned T)), Fails src st ts e →
    goSrc f fuse term src fuel stk (some (t, sp)) st = .err e ∨
    goSrc f fuse term src fuel stk (some (t, sp)) st =
      goFast f fuse term fuel stk (⟨t, sp⟩ :: (ts ++ tail))
  | 0, stk, t, sp, st, ts, tail, _ => Or.inr (by simp [goSrc, goFast])
  | fuel + 1, stk, t, sp, st, ts, tail, hF => by
    have ih := goSrc_err_or_eq e fuel
    have hk : ∀ stk', goSrc f fuse term src fuel stk' (some (t, sp)) st = .err e ∨
        goSrc f fuse term src fuel stk' (some (t, sp)) st =
          goFast f fuse term fuel stk' (⟨t, sp⟩ :: (ts ++ tail)) :=
      fun stk' => ih stk' t sp st ts tail hF
    unfold goSrc goFast
    cases hd : f.defRedData.getD (ops.top f.startState stk) none with
    | some p =>
      simp only [hd]
      exact reduceFast_err_or f fuse e p stk _ _ hk
    | none =>
      simp only [hd]
      cases hact : f.actionData.getD (ops.top f.startState stk * f.actWidth + term t) .error with
      | shift s' =>
        cases hF with
        | err hn => simp only [hn, true_or]
        | @tok _ s'' t' sp' ts' _ hn hF' =>
          simp only [hn]
          have := ih (ops.pushTok s' ⟨t, sp⟩ stk) t' sp' s'' ts' tail hF'
          simpa using this
      | reduce p =>
        exact reduceFast_err_or f fuse e p stk _ _ hk
      | accept => simp only [or_true]
      | error => simp only [or_true]

/-- The same from `runSrc`: the verdict is `.err e` or `goFast`'s on any continuation of `ts`. -/
theorem runSrc_err_or_eq (init : σ) (e : String) (ts : List (Positioned T))
    (hF : Fails src init ts e) (tail : List (Positioned T)) (fuel : Nat) :
    runSrc f fuse term src init fuel = .err e ∨
    runSrc f fuse term src init fuel = goFast f fuse term fuel ops.nil (ts ++ tail) := by
  unfold runSrc
  cases hF with
  | err h => simp only [h, true_or]
  | @tok _ s' t sp ts' _ h hF' =>
    simp only [h]
    exact goSrc_err_or_eq f fuse term src e fuel _ t sp s' ts' tail hF'

end Proofs

end Runtime.Exec
