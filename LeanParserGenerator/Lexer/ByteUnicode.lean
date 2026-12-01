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
The byte agreements of `Lexer/ByteValidator.lean` for every Unicode scalar value.

`byteValidate` checks the byte tables at one representative character per flat class. That
does not cover a class: two characters of one class have different UTF-8 bytes, and the byte
tables are not built per class. This file gives a Boolean check, `byteUnicodeValid bd f`,
and proves that it implies `ByteStepAgree`, `ByteNoMidAccept`, `ByteAcceptAgree` and
`ByteStatesInRange` (`agreements_of_byteUnicodeValid`), that is, for every `Char`.

The check walks, from every flat state, the tree of UTF-8 byte prefixes: the 128 one-byte
characters, then for `k = 2, 3, 4` every lead byte and below it every continuation byte. A
node at depth `r` (`r` continuation bytes still to read) stands for the code points
`[base * 64^r, (base + 1) * 64^r)`. A node is accepted without descending when

* none of its code points is a `k`-byte scalar value (outside `[min_k, max_k]`, or a
  surrogate), or
* all of its code points lie in one flat class `i` (`FlatDFA.clsOfRange`, which needs the
  sorted class boundaries) and every sequence of `r` continuation bytes from the node's byte
  state ends at the flat target of class `i`, through non-accepting states. The second half
  is read from per-state tables `uniTable` (one per depth `1, 2, 3`) computed once per byte
  table.

Otherwise the check descends into the 64 continuation bytes, down to single code points. The
byte value of each position comes from `String.utf8EncodeChar_eq_cons_cons` and its
siblings in core (`utf8Enc2` to `utf8Enc4` below restate them as `Nat` arithmetic).

Cost: for a flat table whose non-ASCII classes are few, almost every lead byte is accepted
by the second rule, so the check does `O(states * (128 + 56 + 64 * (boundary nodes)))` table
reads plus `O(byte states * 64 * 3)` for the tables.
-/
public import LeanParserGenerator.Lexer.ByteValidator


@[expose] public section

namespace Lexer

open DFA
open FlatDFA

/-! ### UTF-8 bytes as `Nat` arithmetic -/

namespace Utf8

/-- The continuation byte carrying the low six bits of `x`. -/
def cont (x : Nat) : UInt8 := UInt8.ofNat (0x80 + x % 64)

/-- The `r` continuation bytes of code point `v`, most significant first:
    `[cont (v / 64^(r-1)), …, cont (v / 64), cont v]`. -/
def conts : Nat → Nat → List UInt8
  | 0, _ => []
  | r + 1, v => cont (v / 64 ^ r) :: conts r v

@[simp] theorem conts_length (r v : Nat) : (conts r v).length = r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [conts, ih]

theorem byte_mask_or (b : UInt8) (j : Nat) (h : UInt8) (hh : h.toNat % 2^j = 0)
    (mask : UInt8) (hmask : mask.toNat = 2^j - 1) :
    (b &&& mask ||| h).toNat = h.toNat + b.toNat % 2^j := by
  rw [UInt8.toNat_or, UInt8.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod]
  have : b.toNat % 2^j < 2^j := Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨a, ha⟩ : ∃ a, h.toNat = 2^j * a :=
    ⟨h.toNat / 2^j, by have := Nat.div_add_mod h.toNat (2^j); omega⟩
  rw [ha, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt this]

theorem toNat_val (c : Char) : c.val.toNat = c.toNat := rfl

theorem cont_eq (v : UInt32) (k : Nat) (hk : k < 32) :
    (v >>> UInt32.ofNat k).toUInt8 &&& 0x3f ||| 0x80 = cont (v.toNat / 2^k) := by
  apply UInt8.toNat_inj.1
  rw [byte_mask_or _ 6 _ (by decide) _ (by decide)]
  simp only [cont, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, UInt8.toNat_ofNat',
    Nat.shiftRight_eq_div_pow, UInt32.toNat_ofNat', UInt8.reduceToNat]
  rw [Nat.mod_eq_of_lt (a := k) (by omega), Nat.mod_eq_of_lt (a := k) (by omega)]
  omega

theorem cont0_eq (v : UInt32) : v.toUInt8 &&& 0x3f ||| 0x80 = cont v.toNat := by
  apply UInt8.toNat_inj.1
  rw [byte_mask_or _ 6 _ (by decide) _ (by decide)]
  simp only [cont, UInt32.toNat_toUInt8, UInt8.toNat_ofNat', UInt8.reduceToNat]
  omega

theorem toNat_le_max (c : Char) : c.toNat ≤ 0x10ffff := by
  have := c.valid
  simp only [UInt32.isValidChar, Nat.isValidChar, toNat_val] at this
  omega

theorem not_surrogate (c : Char) : c.toNat < 0xD800 ∨ 0xDFFF < c.toNat := by
  have := c.valid
  simp only [UInt32.isValidChar, Nat.isValidChar, toNat_val] at this
  omega

theorem enc1 (c : Char) (hc : c.utf8Size = 1) :
    String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by
  rw [String.utf8EncodeChar_eq_singleton hc]
  rfl

theorem enc2 (c : Char) (hc : c.utf8Size = 2) :
    String.utf8EncodeChar c = UInt8.ofNat (0xC0 + c.toNat / 64 ^ 1) :: conts 1 c.toNat := by
  rw [String.utf8EncodeChar_eq_cons_cons hc]
  have hv := Char.utf8Size_eq_two_iff.1 hc
  simp only [UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le, UInt32.reduceToNat, toNat_val] at hv
  simp only [conts, Nat.pow_zero, Nat.div_one, List.cons.injEq, and_true]
  constructor
  · apply UInt8.toNat_inj.1
    rw [byte_mask_or _ 5 _ (by decide) _ (by decide)]
    simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, UInt8.toNat_ofNat',
      Nat.shiftRight_eq_div_pow, UInt32.reduceToNat, toNat_val, UInt8.reduceToNat, Nat.reduceMod,
      Nat.reducePow]
    omega
  · rw [cont0_eq]; rfl

theorem enc3 (c : Char) (hc : c.utf8Size = 3) :
    String.utf8EncodeChar c = UInt8.ofNat (0xE0 + c.toNat / 64 ^ 2) :: conts 2 c.toNat := by
  rw [String.utf8EncodeChar_eq_cons_cons_cons hc]
  have hv := Char.utf8Size_eq_three_iff.1 hc
  simp only [UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le, UInt32.reduceToNat, toNat_val] at hv
  simp only [conts, Nat.pow_zero, Nat.div_one, Nat.pow_one, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_⟩
  · apply UInt8.toNat_inj.1
    rw [byte_mask_or _ 4 _ (by decide) _ (by decide)]
    simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, UInt8.toNat_ofNat',
      Nat.shiftRight_eq_div_pow, UInt32.reduceToNat, toNat_val, UInt8.reduceToNat, Nat.reduceMod,
      Nat.reducePow]
    omega
  · have := cont_eq c.val 6 (by omega)
    rw [← toNat_val, ← this]; rfl
  · rw [cont0_eq]; rfl

theorem enc4 (c : Char) (hc : c.utf8Size = 4) :
    String.utf8EncodeChar c = UInt8.ofNat (0xF0 + c.toNat / 64 ^ 3) :: conts 3 c.toNat := by
  rw [String.utf8EncodeChar_eq_cons_cons_cons_cons hc]
  have hmax := toNat_le_max c
  simp only [conts, Nat.pow_zero, Nat.div_one, Nat.pow_one, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply UInt8.toNat_inj.1
    rw [byte_mask_or _ 3 _ (by decide) _ (by decide)]
    simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, UInt8.toNat_ofNat',
      Nat.shiftRight_eq_div_pow, UInt32.reduceToNat, toNat_val, UInt8.reduceToNat, Nat.reduceMod,
      Nat.reducePow]
    omega
  · have := cont_eq c.val 12 (by omega)
    rw [← toNat_val, ← this]; rfl
  · have := cont_eq c.val 6 (by omega)
    rw [← toNat_val, ← this]; rfl
  · rw [cont0_eq]; rfl

end Utf8

/-! ### Class of a code-point range -/

namespace FlatDFA

/-- The flat target from state `sid` on class `ci`. `step f sid c = stepCls f sid (classOf f c)`. -/
@[inline] def stepCls (f : FlatDFA) (sid ci : Nat) : Option Nat :=
  let t := f.trans.getD (sid * f.nClasses + ci) 0
  if t == 0 then none else some (t - 1)

theorem step_eq_stepCls (f : FlatDFA) (sid : Nat) (c : Char) :
    f.step sid c = f.stepCls sid (f.classOf c) := rfl

/-- The class boundaries are sorted, start at `0` and end above the largest code point. -/
def boundsOK (f : FlatDFA) : Bool :=
  2 ≤ f.bounds.size && f.bounds.getD 0 0 == 0 && 0x10ffff < f.bounds.getD (f.bounds.size - 1) 0 &&
  (List.range (f.bounds.size - 1)).all (fun i => f.bounds.getD i 0 ≤ f.bounds.getD (i + 1) 0)

/-- `some i` when the code points `[lo, hi]` are all in class `i`. -/
def clsOfRange (f : FlatDFA) (lo hi : Nat) : Option Nat :=
  let i := f.classOfNat lo
  if f.bounds.getD i 0 ≤ lo && hi < f.bounds.getD (i + 1) 0 && i + 1 < f.bounds.size then some i
  else none

theorem bounds_mono (f : FlatDFA)
    (h : (List.range (f.bounds.size - 1)).all
      (fun i => f.bounds.getD i 0 ≤ f.bounds.getD (i + 1) 0) = true) :
    ∀ a b, a ≤ b → b < f.bounds.size → f.bounds.getD a 0 ≤ f.bounds.getD b 0 := by
  intro a b hab hb
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ b ih =>
    by_cases hab' : a = b + 1
    · subst hab'; exact Nat.le_refl _
    · have h1 := ih (by omega) (by omega)
      have h2 := (List.all_eq_true.mp h) b (by simp; omega)
      simp only [decide_eq_true_eq] at h2
      omega

theorem bsearch_spec (bounds : Array Nat) (n : Nat) :
    ∀ lo hi, lo < hi → bounds.getD lo 0 ≤ n → n < bounds.getD hi 0 →
      lo ≤ bsearch bounds n lo hi ∧ bsearch bounds n lo hi < hi ∧
      bounds.getD (bsearch bounds n lo hi) 0 ≤ n ∧ n < bounds.getD (bsearch bounds n lo hi + 1) 0 := by
  intro lo hi
  induction lo, hi using bsearch.induct bounds n with
  | case1 lo hi hlt mid hmid ih =>
    intro _ hlo hhi
    have hm : mid = (lo + hi) / 2 := rfl
    have e : bsearch bounds n lo hi = bsearch bounds n mid hi := by
      rw [bsearch]; simp only [hlt, ite_true]; exact ite_eq_left hmid
    rw [e]
    have := ih (by omega) hmid hhi
    omega
  | case2 lo hi hlt mid hmid ih =>
    intro _ hlo _
    have hm : mid = (lo + hi) / 2 := rfl
    have e : bsearch bounds n lo hi = bsearch bounds n lo mid := by
      rw [bsearch]; simp only [hlt, ite_true]; exact ite_eq_right hmid
    rw [e]
    have := ih (by omega) hlo (by omega)
    omega
  | case3 lo hi hlt =>
    intro hlh hlo hhi
    rw [bsearch]; simp only [hlt, ite_false]
    have : hi = lo + 1 := by omega
    subst this
    exact ⟨Nat.le_refl _, by omega, hlo, hhi⟩

theorem classOfNat_eq (f : FlatDFA) (hb : f.boundsOK = true) (n i : Nat) (hn : n ≤ 0x10ffff)
    (hi1 : f.bounds.getD i 0 ≤ n) (hi2 : n < f.bounds.getD (i + 1) 0) (hi3 : i + 1 < f.bounds.size) :
    f.classOfNat n = i := by
  unfold boundsOK at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
  obtain ⟨⟨⟨hsz, h0⟩, hlast⟩, hsort⟩ := hb
  have hmono := bounds_mono f hsort
  have := bsearch_spec f.bounds n 0 (f.bounds.size - 1) (by omega) (by omega) (by omega)
  unfold classOfNat
  generalize bsearch f.bounds n 0 (f.bounds.size - 1) = r at this ⊢
  obtain ⟨_, hr2, hr3, hr4⟩ := this
  rcases Nat.lt_trichotomy r i with h | h | h
  · have := hmono (r + 1) i (by omega) (by omega); omega
  · exact h
  · have := hmono (i + 1) r (by omega) (by omega); omega

theorem clsOfRange_spec (f : FlatDFA) (hb : f.boundsOK = true) (lo hi i : Nat)
    (h : f.clsOfRange lo hi = some i) :
    ∀ n, lo ≤ n → n ≤ hi → n ≤ 0x10ffff → f.classOfNat n = i := by
  intro n h1 h2 h3
  unfold clsOfRange at h
  simp only at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact classOfNat_eq f hb n _ h3 (by omega) (by omega) hc.2
  · cases h

theorem classOf_of_ge (f : FlatDFA) (c : Char) (h : 128 ≤ c.toNat) :
    f.classOf c = f.classOfNat c.toNat := by
  unfold classOf
  simp only
  rw [ite_eq_right (by omega)]

end FlatDFA

/-! ### Byte tables uniform over continuation bytes -/

theorem ByteDFA.runList_cons (bd : ByteDFA) (s : Nat) (b : UInt8) (bs : List UInt8) :
    bd.runList s (b :: bs) = (bd.step s b).bind (fun n => bd.runList n bs) := by
  simp only [ByteDFA.runList]
  cases bd.step s b <;> rfl

/-- Every sequence of `r` continuation bytes from byte state `q` ends at `v`, and the states
    strictly inside the sequence do not accept. -/
def UniSpec (bd : ByteDFA) (r q : Nat) (v : Option Nat) : Prop :=
  ∀ x, bd.runList q (Utf8.conts r x) = v ∧
    ∀ j, 0 < j → j < r → ∀ m, bd.runList q ((Utf8.conts r x).take j) = some m → bd.acceptOf m = none

/-- The result of one continuation byte `b` from `q`, given the uniform results `prev` one
    level down. `mid`: the state after `b` is inside the character, so it must not accept. -/
def uniChild (bd : ByteDFA) (prev : Nat → Option (Option Nat)) (mid : Bool) (q : Nat)
    (b : UInt8) : Option (Option Nat) :=
  match bd.step q b with
  | none => some none
  | some q' => if mid && (bd.acceptOf q').isSome then none else prev q'

/-- `some v` when every continuation byte from `q` gives the same uniform result `v`. -/
def uniStep (bd : ByteDFA) (prev : Nat → Option (Option Nat)) (mid : Bool) (q : Nat) :
    Option (Option Nat) :=
  let v := uniChild bd prev mid q 0x80
  if v.isSome && (List.range 64).all (fun t => uniChild bd prev mid q (UInt8.ofNat (0x80 + t)) == v)
  then v else none

/-- `uniStep` at every byte state. -/
def uniTable (bd : ByteDFA) (prev : Nat → Option (Option Nat)) (mid : Bool) :
    Array (Option (Option Nat)) :=
  Array.ofFn (n := bd.nStates) (fun q => uniStep bd prev mid q.val)

theorem uniStep_spec (bd : ByteDFA) (prev : Nat → Option (Option Nat)) (r : Nat)
    (hprev : ∀ q v, prev q = some v → UniSpec bd r q v) (q : Nat) (v : Option Nat)
    (h : uniStep bd prev (decide (1 ≤ r)) q = some v) : UniSpec bd (r + 1) q v := by
  unfold uniStep at h
  simp only at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hc
    obtain ⟨_, hall⟩ := hc
    intro x
    have hb : Utf8.cont (x / 64 ^ r) = UInt8.ofNat (0x80 + (x / 64 ^ r) % 64) := rfl
    have hch := hall ((x / 64 ^ r) % 64) (Nat.mod_lt _ (by decide))
    rw [← hb, h] at hch
    simp only [Utf8.conts]
    unfold uniChild at hch
    cases hs : bd.step q (Utf8.cont (x / 64 ^ r)) with
    | none =>
      rw [hs] at hch
      simp only [Option.some.injEq] at hch
      refine ⟨by rw [ByteDFA.runList_cons, hs]; exact hch.symm.trans rfl |>.symm ▸ rfl, ?_⟩
      intro j hj _ m hm
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      simp only [List.take_succ_cons, ByteDFA.runList_cons, hs, Option.bind_none] at hm
      cases hm
    | some q' =>
      rw [hs] at hch
      simp only at hch
      split at hch
      · cases hch
      · rename_i hmid
        have hsp := hprev q' v hch x
        refine ⟨by rw [ByteDFA.runList_cons, hs]; exact hsp.1, ?_⟩
        intro j hj hjr m hm
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        simp only [List.take_succ_cons, ByteDFA.runList_cons, hs, Option.bind_some] at hm
        cases j' with
        | zero =>
          simp only [List.take_zero, ByteDFA.runList, Option.some.injEq] at hm
          subst hm
          have hr : 1 ≤ r := by omega
          simp only [hr, decide_true, Bool.true_and] at hmid
          cases ha : bd.acceptOf q' with
          | none => rfl
          | some a => rw [ha] at hmid; simp at hmid
        | succ j'' => exact hsp.2 (j'' + 1) (by omega) (by omega) m hm
  · cases h

theorem uniTable_spec (bd : ByteDFA) (prev : Nat → Option (Option Nat)) (r : Nat)
    (hprev : ∀ q v, prev q = some v → UniSpec bd r q v) :
    ∀ q v, (uniTable bd prev (decide (1 ≤ r))).getD q none = some v → UniSpec bd (r + 1) q v := by
  intro q v h
  unfold uniTable at h
  rw [Array.getD_eq_getD_getElem?] at h
  by_cases hq : q < bd.nStates
  · rw [Array.getElem?_ofFn] at h
    simp only [hq, dite_true, Option.getD_some] at h
    exact uniStep_spec bd prev r hprev q v h
  · rw [Array.getElem?_ofFn] at h
    simp only [hq, dite_false, Option.getD_none] at h
    cases h

/-- Uniform results at depth `0..3`, from three tables. -/
def uniLook (t1 t2 t3 : Array (Option (Option Nat))) : Nat → Nat → Option (Option Nat)
  | 0, s => some (some s)
  | 1, s => t1.getD s none
  | 2, s => t2.getD s none
  | 3, s => t3.getD s none
  | _, _ => none

/-- The three uniform-result tables of `bd`, computed once per byte table. -/
structure UniTables where
  t1 : Array (Option (Option Nat))
  t2 : Array (Option (Option Nat))
  t3 : Array (Option (Option Nat))

/-- The tables of `bd` at depths `1, 2, 3`. -/
def ByteDFA.uniTables (bd : ByteDFA) : UniTables :=
  let t1 := uniTable bd (uniLook #[] #[] #[] 0) false
  let t2 := uniTable bd (uniLook t1 #[] #[] 1) true
  let t3 := uniTable bd (uniLook t1 t2 #[] 2) true
  ⟨t1, t2, t3⟩

/-- Look up a uniform result at depth `r`. -/
def UniTables.look (u : UniTables) : Nat → Nat → Option (Option Nat) := uniLook u.t1 u.t2 u.t3

theorem uniTables_spec (bd : ByteDFA) :
    ∀ r q v, bd.uniTables.look r q = some v → UniSpec bd r q v := by
  have h0 : ∀ q v, uniLook #[] #[] #[] 0 q = some v → UniSpec bd 0 q v := by
    intro q v h
    simp only [uniLook, Option.some.injEq] at h
    subst h
    intro x
    exact ⟨rfl, fun j hj hj' => by omega⟩
  have h1 : ∀ q v, (uniTable bd (uniLook #[] #[] #[] 0) false).getD q none = some v →
      UniSpec bd 1 q v := uniTable_spec bd _ 0 h0
  have h1' : ∀ q v, uniLook (uniTable bd (uniLook #[] #[] #[] 0) false) #[] #[] 1 q = some v →
      UniSpec bd 1 q v := fun q v h => h1 q v h
  have h2 : ∀ q v, (uniTable bd (uniLook (uniTable bd (uniLook #[] #[] #[] 0) false) #[] #[] 1)
      true).getD q none = some v → UniSpec bd 2 q v := uniTable_spec bd _ 1 h1'
  have h2' : ∀ q v, uniLook (uniTable bd (uniLook #[] #[] #[] 0) false)
      (uniTable bd (uniLook (uniTable bd (uniLook #[] #[] #[] 0) false) #[] #[] 1) true) #[] 2 q
        = some v → UniSpec bd 2 q v := fun q v h => h2 q v h
  have h3 : ∀ q v, (uniTable bd (uniLook (uniTable bd (uniLook #[] #[] #[] 0) false)
      (uniTable bd (uniLook (uniTable bd (uniLook #[] #[] #[] 0) false) #[] #[] 1) true) #[] 2)
      true).getD q none = some v → UniSpec bd 3 q v := uniTable_spec bd _ 2 h2'
  intro r q v h
  unfold UniTables.look ByteDFA.uniTables at h
  match r, h with
  | 0, h => exact h0 q v h
  | 1, h => exact h1 q v h
  | 2, h => exact h2 q v h
  | 3, h => exact h3 q v h
  | n + 4, h => simp [uniLook] at h

/-! ### The prefix-tree check -/

/-- A node of the UTF-8 prefix tree, from flat state `sid`: `r` continuation bytes remain,
    `q` is the byte state after the prefix (`none`: dead), and the node covers the code points
    `[base * 64^r, (base + 1) * 64^r)`. Only the scalar values in `[lo0, hi0]` (the code points
    encoded with the current length) are checked. `mid`: `q` is inside a character, so it
    must not accept. -/
def nodeOK (f : FlatDFA) (bd : ByteDFA) (look : Nat → Nat → Option (Option Nat))
    (sid lo0 hi0 : Nat) : (r : Nat) → (mid : Bool) → (q : Option Nat) → (base : Nat) → Bool
  | r, mid, q, base =>
    let lo := base * 64 ^ r
    let hi := lo + 64 ^ r - 1
    if hi < lo0 || hi0 < lo || (0xD800 ≤ lo && hi ≤ 0xDFFF) then true
    else
      (!mid || q.all (fun m => (bd.acceptOf m).isNone)) &&
      ((128 ≤ lo && match f.clsOfRange lo hi with
        | none => false
        | some i => match q with
          | none => f.stepCls sid i == none
          | some s => look r s == some (f.stepCls sid i)) ||
       match r with
       | 0 => q == f.step sid (Char.ofNat lo)
       | r' + 1 => (List.range 64).all (fun t =>
           nodeOK f bd look sid lo0 hi0 r' (r' != 0)
             (q.bind (fun s => bd.step s (UInt8.ofNat (0x80 + t)))) (base * 64 + t)))

/-- All characters from flat state `sid`: the ASCII bytes, then the prefix trees under each
    lead byte of a 2-, 3- and 4-byte encoding. -/
def sidOK (f : FlatDFA) (bd : ByteDFA) (look : Nat → Nat → Option (Option Nat)) (sid : Nat) :
    Bool :=
  (List.range 128).all (fun t => bd.step sid (UInt8.ofNat t) == f.step sid (Char.ofNat t)) &&
  (List.range 32).all (fun t =>
    nodeOK f bd look sid 0x80 0x7FF 1 true (bd.step sid (UInt8.ofNat (0xC0 + t))) t) &&
  (List.range 16).all (fun t =>
    nodeOK f bd look sid 0x800 0xFFFF 2 true (bd.step sid (UInt8.ofNat (0xE0 + t))) t) &&
  (List.range 8).all (fun t =>
    nodeOK f bd look sid 0x10000 0x10FFFF 3 true (bd.step sid (UInt8.ofNat (0xF0 + t))) t)

/-- The full-Unicode byte validator. When `true` (per lexer, `native_decide`), the byte
    tables agree with the flat tables on every character (`agreements_of_byteUnicodeValid`). -/
def byteUnicodeValid (bd : ByteDFA) (f : FlatDFA) : Bool :=
  0 < f.nStates && f.boundsOK &&
  f.trans.all (fun t => t == 0 || t - 1 < f.nStates) &&
  (List.range f.nStates).all (fun sid => bd.acceptOf sid == f.acceptOf sid) &&
  (let u := bd.uniTables
   (List.range f.nStates).all (fun sid => sidOK f bd u.look sid))

/-! ### Soundness of the check -/

/-- What a node guarantees for one character `c` it covers. -/
def NodeSpec (f : FlatDFA) (bd : ByteDFA) (sid r : Nat) (mid : Bool) (q : Option Nat)
    (c : Char) : Prop :=
  q.bind (fun s => bd.runList s (Utf8.conts r c.toNat)) = f.step sid c ∧
  (mid = true → ∀ m, q = some m → bd.acceptOf m = none) ∧
  ∀ j, 0 < j → j < r → ∀ m,
    q.bind (fun s => bd.runList s ((Utf8.conts r c.toNat).take j)) = some m → bd.acceptOf m = none

theorem div_pow_succ (x r : Nat) : x / 64 ^ (r + 1) = x / 64 ^ r / 64 := by
  rw [Nat.pow_succ, Nat.div_div_eq_div_mul]

theorem nodeOK_spec (f : FlatDFA) (bd : ByteDFA) (look : Nat → Nat → Option (Option Nat))
    (hlook : ∀ r q v, look r q = some v → UniSpec bd r q v) (hb : f.boundsOK = true)
    (sid lo0 hi0 : Nat) :
    ∀ r mid q base, nodeOK f bd look sid lo0 hi0 r mid q base = true →
      ∀ c : Char, c.toNat / 64 ^ r = base → lo0 ≤ c.toNat → c.toNat ≤ hi0 →
        NodeSpec f bd sid r mid q c := by
  intro r
  induction r with
  | zero =>
    intro mid q base h c hc h0 h1
    simp only [Nat.pow_zero, Nat.div_one] at hc
    subst hc
    have hs := Utf8.not_surrogate c
    unfold nodeOK at h
    simp only [Nat.pow_zero, Nat.mul_one] at h
    rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]; omega)] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hmid, hrest⟩ := h
    refine ⟨?_, ?_, fun j hj hj' => by omega⟩
    · simp only [Utf8.conts]
      have hq : q.bind (fun s => bd.runList s []) = q := by cases q <;> rfl
      rw [hq]
      rcases hrest with hsc | hleaf
      · simp only [decide_eq_true_eq] at hsc
        obtain ⟨h128, hcls⟩ := hsc
        split at hcls
        · cases hcls
        · rename_i i hi
          have hci : f.classOf c = i := by
            rw [FlatDFA.classOf_of_ge f c h128]
            exact FlatDFA.clsOfRange_spec f hb _ _ i hi c.toNat (by omega) (by omega)
              (Utf8.toNat_le_max c)
          rw [FlatDFA.step_eq_stepCls, hci]
          cases q with
          | none => exact (by simpa using hcls : f.stepCls sid i = none).symm
          | some s =>
            simp only [beq_iff_eq] at hcls
            have := (hlook 0 s _ hcls c.toNat).1
            simpa [Utf8.conts, ByteDFA.runList] using this
      · simp only [beq_iff_eq, Char.ofNat_toNat] at hleaf
        exact hleaf
    · intro hm m hqm
      rcases hmid with hm' | hm'
      · rw [hm] at hm'; cases hm'
      · subst hqm
        simpa using hm'
  | succ r ih =>
    intro mid q base h c hc h0 h1
    have hs := Utf8.not_surrogate c
    have hP : 0 < 64 ^ (r + 1) := Nat.pow_pos (by decide)
    have hlo : base * 64 ^ (r + 1) ≤ c.toNat := by
      rw [← hc]; exact Nat.div_mul_le_self _ _
    have hhi : c.toNat < base * 64 ^ (r + 1) + 64 ^ (r + 1) := by
      rw [← hc]; exact Nat.lt_div_mul_add hP
    unfold nodeOK at h
    rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]; omega)] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hmid, hrest⟩ := h
    have hmidspec : mid = true → ∀ m, q = some m → bd.acceptOf m = none := by
      intro hm m hqm
      rcases hmid with hm' | hm'
      · rw [hm] at hm'; cases hm'
      · subst hqm
        simpa using hm'
    rcases hrest with hsc | hdesc
    · -- uniform shortcut
      simp only [decide_eq_true_eq] at hsc
      obtain ⟨h128, hcls⟩ := hsc
      split at hcls
      · cases hcls
      · rename_i i hi
        have hci : f.classOf c = i := by
          rw [FlatDFA.classOf_of_ge f c (by omega)]
          exact FlatDFA.clsOfRange_spec f hb _ _ i hi c.toNat hlo (by omega)
            (Utf8.toNat_le_max c)
        refine ⟨?_, hmidspec, ?_⟩
        · rw [FlatDFA.step_eq_stepCls, hci]
          cases q with
          | none => exact (by simpa using hcls : f.stepCls sid i = none).symm
          | some s =>
            simp only [beq_iff_eq] at hcls
            exact (hlook _ s _ hcls c.toNat).1
        · intro j hj hjr m hm
          cases q with
          | none => cases hm
          | some s =>
            simp only [beq_iff_eq] at hcls
            exact (hlook _ s _ hcls c.toNat).2 j hj hjr m hm
    · -- descend into the continuation byte of `c`
      simp only [List.all_eq_true, List.mem_range] at hdesc
      have ht : (c.toNat / 64 ^ r) % 64 < 64 := Nat.mod_lt _ (by decide)
      have hch := hdesc _ ht
      have hbase : c.toNat / 64 ^ r = base * 64 + (c.toNat / 64 ^ r) % 64 := by
        rw [div_pow_succ] at hc
        have := Nat.div_add_mod (c.toNat / 64 ^ r) 64
        omega
      have hsp := ih _ _ _ hch c hbase h0 h1
      have hb' : Utf8.cont (c.toNat / 64 ^ r) = UInt8.ofNat (0x80 + (c.toNat / 64 ^ r) % 64) := rfl
      have hbind : ∀ (l : List UInt8), q.bind (fun s => bd.runList s (Utf8.cont (c.toNat / 64 ^ r) :: l))
          = (q.bind (fun s => bd.step s (UInt8.ofNat (0x80 + (c.toNat / 64 ^ r) % 64)))).bind
              (fun s => bd.runList s l) := by
        intro l
        rw [hb']
        cases q with
        | none => rfl
        | some s => simp only [Option.bind_some, ByteDFA.runList_cons]
      refine ⟨?_, hmidspec, ?_⟩
      · simp only [Utf8.conts]
        rw [hbind]
        exact hsp.1
      · intro j hj hjr m hm
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        simp only [Utf8.conts, List.take_succ_cons] at hm
        rw [hbind] at hm
        cases j' with
        | zero =>
          simp only [List.take_zero] at hm
          have hq' : ∀ (o : Option Nat), o.bind (fun s => bd.runList s []) = o := by
            intro o; cases o <;> rfl
          rw [hq'] at hm
          have hr : (r != 0) = true := by simp; omega
          exact hsp.2.1 hr m hm
        | succ j'' => exact hsp.2.2 (j'' + 1) (by omega) (by omega) m hm

/-- The four agreements on every character follow from `byteUnicodeValid`. -/
theorem agreements_of_byteUnicodeValid (bd : ByteDFA) (f : FlatDFA)
    (h : byteUnicodeValid bd f = true) :
    ByteStepAgree bd f ∧ ByteNoMidAccept bd f ∧ ByteAcceptAgree bd f ∧ ByteStatesInRange f ∧
      0 < f.nStates := by
  unfold byteUnicodeValid at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hpos, hb⟩, htrans⟩, hacc⟩, hsid⟩ := h
  have hlook := uniTables_spec bd
  -- the per-character facts, for each encoding length
  have key : ∀ sid, sid < f.nStates → ∀ c : Char,
      bd.runList sid (String.utf8EncodeChar c) = FlatDFA.step f sid c ∧
      ∀ k, 0 < k → k < (String.utf8EncodeChar c).length →
        ∀ mid, bd.runList sid ((String.utf8EncodeChar c).take k) = some mid →
          bd.acceptOf mid = none := by
    intro sid hsl c
    have hs := hsid sid hsl
    unfold sidOK at hs
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hs
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hs
    -- a lead byte followed by a node
    have lead : ∀ (r : Nat) (b : UInt8) (lo0 hi0 : Nat),
        nodeOK f bd bd.uniTables.look sid lo0 hi0 r true (bd.step sid b) (c.toNat / 64 ^ r) = true →
        lo0 ≤ c.toNat → c.toNat ≤ hi0 →
        bd.runList sid (b :: Utf8.conts r c.toNat) = FlatDFA.step f sid c ∧
        ∀ k, 0 < k → k < r + 1 →
          ∀ mid, bd.runList sid ((b :: Utf8.conts r c.toNat).take k) = some mid →
            bd.acceptOf mid = none := by
      intro r b lo0 hi0 hn hl hh
      have hsp := nodeOK_spec f bd _ hlook hb sid lo0 hi0 r true _ _ hn c rfl hl hh
      refine ⟨by rw [ByteDFA.runList_cons]; exact hsp.1, ?_⟩
      intro k hk hkr m hm
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [List.take_succ_cons, ByteDFA.runList_cons] at hm
      cases k' with
      | zero =>
        simp only [List.take_zero] at hm
        have hq' : ∀ (o : Option Nat), o.bind (fun s => bd.runList s []) = o := by
          intro o; cases o <;> rfl
        rw [hq'] at hm
        exact hsp.2.1 rfl m hm
      | succ k'' => exact hsp.2.2 (k'' + 1) (by omega) (by omega) m hm
    rcases Char.utf8Size_eq c with hk | hk | hk | hk
    · rw [Utf8.enc1 c hk]
      have hv := Char.utf8Size_eq_one_iff.1 hk
      simp only [UInt32.le_iff_toNat_le, UInt32.reduceToNat, Utf8.toNat_val] at hv
      have := h1 c.toNat (by omega)
      rw [Char.ofNat_toNat] at this
      refine ⟨?_, fun k hk hk' => by simp at hk'; omega⟩
      rw [ByteDFA.runList_cons]
      rw [this]
      cases FlatDFA.step f sid c <;> rfl
    · rw [Utf8.enc2 c hk]
      have hv := Char.utf8Size_eq_two_iff.1 hk
      simp only [UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le, UInt32.reduceToNat,
        Utf8.toNat_val] at hv
      have := lead 1 _ 0x80 0x7FF (h2 _ (by omega)) (by omega) (by omega)
      simpa using this
    · rw [Utf8.enc3 c hk]
      have hv := Char.utf8Size_eq_three_iff.1 hk
      simp only [UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le, UInt32.reduceToNat,
        Utf8.toNat_val] at hv
      have := lead 2 _ 0x800 0xFFFF (h3 _ (by omega)) (by omega) (by omega)
      simpa using this
    · rw [Utf8.enc4 c hk]
      have hv := Char.utf8Size_eq_four_iff.1 hk
      simp only [UInt32.lt_iff_toNat_lt, UInt32.reduceToNat, Utf8.toNat_val] at hv
      have hmax := Utf8.toNat_le_max c
      have := lead 3 _ 0x10000 0x10FFFF (h4 _ (by omega)) (by omega) (by omega)
      simpa using this
  refine ⟨fun sid hs c => (key sid hs c).1, fun sid hs c k hk hk' mid hm => (key sid hs c).2 k hk hk' mid hm,
    fun sid hs => hacc sid hs, ?_, hpos⟩
  intro sid _ c next hn
  unfold FlatDFA.step at hn
  simp only at hn
  split at hn
  · cases hn
  · rename_i ht
    simp only [Option.some.injEq] at hn
    subst hn
    rw [Array.getD_eq_getD_getElem?] at ht ⊢
    cases hget : f.trans[sid * f.nClasses + f.classOf c]? with
    | none => rw [hget] at ht; simp at ht
    | some t =>
      rw [hget] at ht
      simp only [Option.getD_some, beq_iff_eq] at ht ⊢
      have hmem : t ∈ f.trans := by
        rw [Array.getElem?_eq_some_iff] at hget
        obtain ⟨hi, hget⟩ := hget
        rw [← hget]; exact Array.getElem_mem hi
      have := (Array.all_eq_true_iff_forall_mem.mp htrans) t hmem
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      omega

end Lexer
