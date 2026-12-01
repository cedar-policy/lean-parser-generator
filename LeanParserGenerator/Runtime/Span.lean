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
Source spans on tokens and semantic values.

A `Span` is a half-open byte range into the parsed input (the string the generated
lexer tokenized), kept as two `String.Pos.Raw` offsets. It is two machine words
with no allocation, because it rides on every stack cell and every token in the
executable parser (docs/DESIGN.md lexer and parser sections).

This is distinct from `Frontend.Span`, which denotes byte offsets into the `.lig`
grammar file. `Runtime.Span` is about the end user's input being parsed.

Line/column is not stored; it is computed from the source string at error-render
time (unverified), so nothing here costs anything unless position rendering is used.
-/


@[expose] public section

namespace Runtime

/-- A half-open byte range into the parsed input. Two `String.Pos.Raw` offsets;
    line/column is derived from the source on demand, never stored. -/
structure Span where
  /-- Byte offset of the first character of the span. -/
  startPos : String.Pos.Raw
  /-- Byte offset one past the last character of the span. -/
  endPos : String.Pos.Raw
  deriving Repr, Inhabited, DecidableEq

/-- The empty/placeholder span (byte 0..0), for callers with no real positions
    (e.g. a hand-built token list). -/
@[reducible] def Span.dummy : Span := ⟨⟨0⟩, ⟨0⟩⟩

/-- The span covering both `a` and `b`, assuming `a` precedes `b`: it starts where
    `a` starts and ends where `b` ends. Used to fold a production's RHS span from
    its first and last symbols (Menhir's `$startpos`/`$endpos` of the whole rule). -/
@[reducible] def Span.merge (a b : Span) : Span := ⟨a.startPos, b.endPos⟩

/-- A zero-width span at a byte offset, for an empty production reducing at the
    current input point (Menhir's "between the previous and next tokens"). -/
@[reducible] def Span.point (p : String.Pos.Raw) : Span := ⟨p, p⟩

/-- The end of the last span of `l`, or `pe` when `l` is empty. -/
def Span.listEnd (pe : String.Pos.Raw) : List Span → String.Pos.Raw
  | [] => pe
  | s :: rest => Span.listEnd s.endPos rest

/-- The span of a node from the spans of its right-hand-side symbols, in source order.
    This is the convention of the Rust backend: an empty right-hand side gives the empty
    span `(pe, pe)` at `pe`, the end of the last token shifted before the reduction (byte 0
    when no token was shifted); otherwise the span runs from the start of the first symbol
    to the end of the last. -/
def Span.fold (pe : String.Pos.Raw) : List Span → Span
  | [] => ⟨pe, pe⟩
  | s :: rest => ⟨s.startPos, Span.listEnd s.endPos rest⟩

theorem Span.listEnd_append (pe : String.Pos.Raw) (a b : List Span) :
    Span.listEnd pe (a ++ b) = Span.listEnd (Span.listEnd pe a) b := by
  induction a generalizing pe with
  | nil => rfl
  | cons s rest ih => exact ih s.endPos

theorem Span.fold_endPos (pe : String.Pos.Raw) (l : List Span) :
    (Span.fold pe l).endPos = Span.listEnd pe l := by
  cases l <;> rfl

/-- A value paired with its source span. The generated lexer emits
    `List (Positioned Tok)`; a caller that does not need positions drops them with
    `·.val`. -/
structure Positioned (α : Type) where
  /-- The underlying value (a token, for the lexer output). -/
  val : α
  /-- Its source span. -/
  span : Span
  deriving Repr, Inhabited

/-- Wrap a value with the dummy span, for a caller with no real positions. -/
@[reducible] def Positioned.dummy (x : α) : Positioned α := Positioned.mk x Span.dummy

/-- The end of the last token of `w`, or `pe` when `w` is empty. -/
def Positioned.wordEnd (pe : String.Pos.Raw) (w : List (Positioned α)) : String.Pos.Raw :=
  Span.listEnd pe (w.map (·.span))

theorem Positioned.wordEnd_append (pe : String.Pos.Raw) (a b : List (Positioned α)) :
    Positioned.wordEnd pe (a ++ b) = Positioned.wordEnd (Positioned.wordEnd pe a) b := by
  simp only [Positioned.wordEnd, List.map_append, Span.listEnd_append]

@[simp] theorem Positioned.wordEnd_nil (pe : String.Pos.Raw) :
    Positioned.wordEnd pe ([] : List (Positioned α)) = pe := rfl

@[simp] theorem Positioned.wordEnd_singleton (pe : String.Pos.Raw) (t : Positioned α) :
    Positioned.wordEnd pe [t] = t.span.endPos := rfl

/-- Convert a byte offset into a 1-based `(line, column)` in `source`, counting
    characters. Offsets past the end clamp to the final position. Unverified;
    used only for human-readable error rendering. -/
def lineColOf (source : String) (byte : Nat) : Nat × Nat := Id.run do
  let mut line := 1
  let mut col := 1
  let mut b := 0
  for c in source.toList do
    if b ≥ byte then
      return (line, col)
    if c == '\n' then
      line := line + 1
      col := 1
    else
      col := col + 1
    b := b + (String.singleton c).utf8ByteSize
  return (line, col)

/-- Render `span`'s start as `line:col` against `source` (1-based). -/
def Span.lineCol (span : Span) (source : String) : Nat × Nat :=
  lineColOf source span.startPos.byteIdx

end Runtime
