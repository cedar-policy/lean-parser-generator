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
The parser does not accept before it has read the end marker.

The augmented start production is `S' → S $`, so every word a start tree yields contains a
`$` token (`parseTree_has_end`, given that every start production has `$` on its right-hand
side, a decidable fact about the grammar). `parse` consumes at most one token per step
(`parseFix_consumed`), so with `2^logN` steps it reads at most `2^logN` tokens. Together with
`parseCorrect` (the consumed prefix is the yield of a start tree):

`parse_ne_parsed_of_no_end`: on the stream `l` followed by end tokens, where no token of `l`
is an end token and `l` is longer than `2^logN`, `parse` does not return `Parsed`.

This is what closes the lex-failure case of the stream parser: the tokens it has read before
a lex error contain no EOF token, and it can be given any continuation of them.
-/
public import LeanParserGenerator.Runtime.Correct
public import LeanParserGenerator.Runtime.ExecStream


@[expose] public section

set_option linter.unusedSectionVars false

namespace Runtime

open Grammar

variable [G : Grammar] [A : Automaton]

/-! ### Every start word contains the end marker -/

mutual
theorem parseTree_terminal_mem {e : G.Terminal} :
    ∀ {sym : Sym} {w : List G.Token}, ParseTree sym w → sym = .T e → ∃ t ∈ w, G.tokenTerm t = e
  | _, _, .terminal tok, h => ⟨tok, List.mem_singleton.2 rfl, by cases h; rfl⟩
  | _, _, .nonTerminal _ _, h => by cases h

theorem parseTreeList_has {e : G.Terminal} :
    ∀ {syms : List Sym} {w : List G.Token}, ParseTreeList syms w → (.T e) ∈ syms →
      ∃ t ∈ w, G.tokenTerm t = e
  | _, _, .nil, h => by cases h
  | _, _, .cons q t, h => by
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨x, hx, he⟩ := parseTree_terminal_mem t h.symm
      exact ⟨x, List.mem_append_right _ hx, he⟩
    · obtain ⟨x, hx, he⟩ := parseTreeList_has q h
      exact ⟨x, List.mem_append_left _ hx, he⟩
end

theorem parseTree_nt_has (e : G.Terminal) (n : G.NonTerminal)
    (hend : ∀ p : G.Production, G.prodLhs p = n → (.T e) ∈ G.prodRhsRev p) :
    ∀ {sym : Sym} {w : List G.Token}, ParseTree sym w → sym = .NT n → ∃ t ∈ w, G.tokenTerm t = e
  | _, _, .terminal _, h => by cases h
  | _, _, .nonTerminal p l, h => by
    have hp : G.prodLhs p = n := by cases h; rfl
    exact parseTreeList_has l (hend p hp)

/-- If every production of the start symbol has the terminal `e` on its right-hand side, the
    yield of a start tree contains a token of terminal `e`. -/
theorem parseTree_has_end (init : A.InitState) (e : G.Terminal)
    (hend : ∀ p : G.Production, G.prodLhs p = A.startNt init → (.T e) ∈ G.prodRhsRev p)
    {w : List G.Token} (pt : ParseTree (.NT (A.startNt init)) w) : ∃ t ∈ w, G.tokenTerm t = e :=
  parseTree_nt_has e _ hend pt rfl

/-! ### Consumption -/

variable {S : Type} [TokenStream S G.Token]

/-- `s` with `j` tokens consumed. -/
def advance : Nat → S → S
  | 0, s => s
  | j + 1, s => advance j (TokenStream.tail s)

theorem advance_add : ∀ (a b : Nat) (s : S), advance b (advance a s) = advance (a + b) s
  | 0, b, s => by simp [advance]
  | a + 1, b, s => by
    rw [advance, advance_add a b, show a + 1 + b = (a + b) + 1 by omega, advance]

/-- `s'` is `s` with at most `k` tokens consumed. -/
def Consumed (s s' : S) (k : Nat) : Prop := ∃ j, j ≤ k ∧ s' = advance j s

theorem reduceStep_accept_stream (init : A.InitState) (stk : Stack) (prod : G.Production) (s : S)
    (sem : G.semT (.NT (A.startNt init))) (s' : S)
    (h : reduceStep init stk prod s = .Accept sem s') : s' = s := by
  unfold reduceStep at h
  repeat' split at h
  all_goals (cases h <;> rfl)

theorem reduceStep_progress_stream (init : A.InitState) (stk : Stack) (prod : G.Production)
    (s : S) (stk' : Stack) (s' : S)
    (h : reduceStep init stk prod s = .Progress stk' s') : s' = s := by
  unfold reduceStep at h
  repeat' split at h
  all_goals (cases h <;> rfl)

theorem step_consumed (init : A.InitState) (stk : Stack) (s : S) :
    match step init stk s with
    | .Accept _ s' => Consumed s s' 1
    | .Progress _ s' => Consumed s s' 1
    | _ => True := by
  have r0 : ∀ prod, match reduceStep init stk prod s with
      | .Accept _ s' => Consumed s s' 1
      | .Progress _ s' => Consumed s s' 1
      | _ => True := by
    intro prod
    cases hr : reduceStep init stk prod s with
    | Accept sem s' => exact ⟨0, Nat.zero_le _, reduceStep_accept_stream init stk prod s sem s' hr⟩
    | Progress stk' s' =>
      exact ⟨0, Nat.zero_le _, reduceStep_progress_stream init stk prod s stk' s' hr⟩
    | Fail _ _ => trivial
    | Err _ => trivial
  cases haction : A.actionTable (stateOfStack init stk) with
  | DefaultReduce prod =>
    have hstep : step (S := S) init stk s = reduceStep init stk prod s := by
      unfold step; rw [haction]
    rw [hstep]; exact r0 prod
  | Lookahead awt =>
    cases hawt : awt (G.tokenTerm (TokenStream.head s)) with
    | Shift stateNew e =>
      have hstep : step (S := S) init stk s
          = .Progress (⟨stateNew, castSem e (G.tokenSem (TokenStream.head s))⟩ :: stk)
              (TokenStream.tail s) := by
        unfold step; rw [haction]; simp only [hawt]
      rw [hstep]
      exact ⟨1, Nat.le_refl _, rfl⟩
    | Reduce prod =>
      have hstep : step (S := S) init stk s = reduceStep init stk prod s := by
        unfold step; rw [haction]; simp only [hawt]
      rw [hstep]; exact r0 prod
    | Fail =>
      have hstep : step (S := S) init stk s
          = .Fail (stateOfStack init stk) (TokenStream.head s) := by
        unfold step; rw [haction]; simp only [hawt]
      rw [hstep]; trivial

theorem Consumed.trans {s s' s'' : S} {a b : Nat} (h1 : Consumed s s' a) (h2 : Consumed s' s'' b) :
    Consumed s s'' (a + b) := by
  obtain ⟨j1, hj1, rfl⟩ := h1
  obtain ⟨j2, hj2, rfl⟩ := h2
  exact ⟨j1 + j2, by omega, advance_add j1 j2 s⟩

theorem Consumed.mono {s s' : S} {a b : Nat} (h : Consumed s s' a) (hab : a ≤ b) :
    Consumed s s' b := by
  obtain ⟨j, hj, rfl⟩ := h
  exact ⟨j, by omega, rfl⟩

/-- `parseFix` with `logN` consumes at most `2^logN` tokens. -/
theorem parseFix_consumed (init : A.InitState) (logN : Nat) :
    ∀ (stk : Stack) (s : S),
      match parseFix init stk s logN with
      | .Accept _ s' => Consumed s s' (2 ^ logN)
      | .Progress _ s' => Consumed s s' (2 ^ logN)
      | _ => True := by
  induction logN with
  | zero => intro stk s; exact step_consumed init stk s
  | succ n ih =>
    intro stk s
    have h1 := ih stk s
    simp only [parseFix]
    cases hpf : parseFix init stk s n with
    | Accept sem s' =>
      rw [hpf] at h1
      exact h1.mono (by rw [Nat.pow_succ]; omega)
    | Progress stk' s' =>
      rw [hpf] at h1
      have h2 := ih stk' s'
      dsimp only
      cases hpf2 : parseFix init stk' s' n with
      | Accept sem s'' =>
        rw [hpf2] at h2
        exact (h1.trans h2).mono (by rw [Nat.pow_succ]; omega)
      | Progress stk'' s'' =>
        rw [hpf2] at h2
        exact (h1.trans h2).mono (by rw [Nat.pow_succ]; omega)
      | Fail _ _ => trivial
      | Err _ => trivial
    | Fail _ _ => trivial
    | Err _ => trivial

theorem parse_consumed (init : A.InitState) (s : S) (logN : Nat)
    (sem : G.semT (.NT (A.startNt init))) (s' : S)
    (h : parse init s logN = .Parsed sem s') : Consumed s s' (2 ^ logN) := by
  unfold parse at h
  have := parseFix_consumed init logN [] s
  revert this h
  cases parseFix init [] s logN with
  | Accept sem0 s0 => intro h hc; simp only [ParseResult.Parsed.injEq] at h; rw [← h.2]; exact hc
  | Progress _ _ => intro h; cases h
  | Fail _ _ => intro h; cases h
  | Err _ => intro h; cases h

/-! ### Streams of a list followed by end tokens -/

theorem list_getD_lt {T : Type} (l : List T) (d : T) (i : Nat) (h : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem list_getD_ge {T : Type} (l : List T) (d : T) (i : Nat) (h : l.length ≤ i) :
    l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

theorem NatStream.advance_eq [G' : Grammar] (s : NatStream G'.Token) (j : Nat) :
    advance (G := G') j s = fun n => s (n + j) := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    rw [advance, ih]
    funext n
    show s (n + j + 1) = s (n + (j + 1))
    rw [Nat.add_assoc]

theorem NatStream.appList_lt {T : Type} :
    ∀ (w : List T) (r : NatStream T) (n : Nat) (h : n < w.length),
      NatStream.appList w r n = w[n]
  | [], _, _, h => by simp at h
  | t :: ts, r, 0, _ => rfl
  | t :: ts, r, n + 1, h => by
    simp only [NatStream.appList, List.getElem_cons_succ]
    exact NatStream.appList_lt ts r n (by simpa using h)

theorem NatStream.appList_length {T : Type} :
    ∀ (w : List T) (r : NatStream T), NatStream.appList w r w.length = r 0
  | [], _ => rfl
  | t :: ts, r => by
    simp only [NatStream.appList, List.length_cons]
    exact NatStream.appList_length ts r

/-- **No acceptance before the end marker.** On the stream of `l` followed by `pad` forever,
    where `pad` has terminal `e`, no token of `l` does, and `l` has more than `2^logN` tokens,
    `parse` does not accept. -/
theorem parse_ne_parsed_of_no_end (init : A.InitState) (e : G.Terminal)
    (hend : ∀ p : G.Production, G.prodLhs p = A.startNt init → (.T e) ∈ G.prodRhsRev p)
    (l : List G.Token) (pad : G.Token) (hpad : G.tokenTerm pad = e)
    (hl : ∀ t ∈ l, G.tokenTerm t ≠ e) (logN : Nat) (hlen : 2 ^ logN < l.length)
    (sem : G.semT (.NT (A.startNt init))) (rest : NatStream G.Token) :
    parse (S := NatStream G.Token) init (fun n => l.getD n pad) logN ≠ .Parsed sem rest := by
  intro h
  have hc := parse_consumed init _ logN sem rest h
  have hsound := parseCorrect (S := NatStream G.Token) init (fun n => l.getD n pad) logN
  rw [h] at hsound
  obtain ⟨word, pt, hs, _⟩ := hsound
  obtain ⟨j, hj, hrest⟩ := hc
  replace hrest : rest = fun n => l.getD (n + j) pad := by
    rw [hrest]; exact NatStream.advance_eq (G' := G) (fun n => l.getD n pad) j
  obtain ⟨t, ht, hte⟩ := parseTree_has_end init e hend pt
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  -- the end token of the word sits past `l`
  have hi' : l.length ≤ i := by
    apply Nat.le_of_not_lt
    intro hlt
    have hpos := congrFun hs i
    change l.getD i pad = AppStream.appList word rest i at hpos
    change l.getD i pad = NatStream.appList word rest i at hpos
    rw [NatStream.appList_lt word rest i hi] at hpos
    have := hl (l.getD i pad) (by rw [list_getD_lt _ _ _ (by omega)]; exact List.getElem_mem _)
    rw [hpos] at this
    exact this hte
  -- position `word.length` of the stream is both `pad` and `l[j]`
  have hw := congrFun hs word.length
  change l.getD word.length pad = NatStream.appList word rest word.length at hw
  rw [NatStream.appList_length, hrest] at hw
  simp only [Nat.zero_add] at hw
  rw [list_getD_ge _ _ _ (by omega)] at hw
  have := hl (l.getD j pad) (by rw [list_getD_lt _ _ _ (by omega)]; exact List.getElem_mem _)
  rw [← hw] at this
  exact this hpad

end Runtime

namespace Runtime.Exec

variable {W T S : Type}

/-- Whether the engine accepts does not depend on token spans: if `runFast` accepts `L`, it
    accepts `L` with every span replaced by `Span.dummy`. Needs `SemSpanFree` (through
    `run_erase`). -/
theorem runFast_ok_dummy (ops : StackOps W T S) (f : FlatTable (Span × W)) (fuse : Nat → S → S)
    (term : T → Nat) (val : T → W) (hl : ops.Lawful val f.eof.2) (hfuse : FuseOK ops f fuse)
    (hsem : SemSpanFree f.toExecTable.sem) (L : List (Positioned T)) (k : Nat) (v : Span × W)
    (h : runFast (ops := ops) f fuse term L k = .ok v) :
    ∃ w, runFast (ops := ops) f fuse term (L.map fun t => ⟨t.val, Span.dummy⟩) k = .ok w := by
  rw [runFast_eq_run ops f fuse term val hl hfuse] at h ⊢
  have he := run_erase f.toExecTable hsem (i1 := L.map (decodeWith term val))
    (i2 := (L.map fun t => ⟨t.val, Span.dummy⟩).map (decodeWith term val))
    (by simp [List.map_map, Function.comp_def, eraseCell, decodeWith]) k
  rw [h] at he
  cases hr : run f.toExecTable ((L.map fun t => ⟨t.val, Span.dummy⟩).map (decodeWith term val)) k with
  | ok w => exact ⟨w, rfl⟩
  | reject _ _ => rw [hr] at he; simp [Result.eraseSpan] at he
  | timeout => rw [hr] at he; simp [Result.eraseSpan] at he
  | err _ => rw [hr] at he; simp [Result.eraseSpan] at he

end Runtime.Exec
