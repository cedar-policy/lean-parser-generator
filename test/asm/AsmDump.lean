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
public import asm.AsmAst

/-! A text dump of an `Asm.Program`, one line per section, declaration and code entry.
`rust/src/dump.rs` prints the same text for the Rust AST. -/

@[expose] public section

namespace Asm

def sepBy (sep : String) (xs : Array String) : String := sep.intercalate xs.toList

def natList (xs : Array Nat) : String := "[" ++ sepBy "," (xs.map toString) ++ "]"

partial def Lit.render : Lit → String
  | .dec n => s!"d{n}"
  | .hex s => s!"h{s}"
  | .bin s => s!"b{s}"
  | .real s => s!"r{s}"
  | .neg l => s!"-({l.render})"

partial def Ix.render : Ix → String
  | .reg r => r
  | .var x => x
  | .lit n => toString n
  | .add a b => s!"({a.render}+{b.render})"
  | .mul a b => s!"({a.render}*{b.render})"

def Operand.render : Operand → String
  | .greg r => s!"G({r})"
  | .vreg r => s!"V({r})"
  | .vpair r => s!"VP({r})"
  | .preg r => s!"P({r})"
  | .addr a => s!"A({a})"
  | .symAddr x k => s!"SA({x}+{k})"
  | .imm l => s!"I({l.render})"
  | .sym x => s!"S({x})"
  | .tensor x ixs => s!"T({x}[{sepBy ";" (ixs.map Ix.render)}])"
  | .regSet rs => s!"R\{{sepBy ";" rs}}"

def Entry.render : Entry → String
  | .label l => s!"  label {l}"
  | .mark n => s!"  mark {n}"
  | .align n => s!"  align {n}"
  | .instr i =>
    s!"  instr {i.op} {i.ty.getD "-"}" ++
      (if i.args.isEmpty then "" else " " ++ sepBy ", " (i.args.map Operand.render))

partial def Value.render : Value → String
  | .num n => toString n
  | .neg n => s!"-{n}"
  | .hex s => s
  | .real s => s
  | .str s => s
  | .id x => x
  | .list vs => "{" ++ sepBy "," (vs.map Value.render) ++ "}"

def BufDecl.render (b : BufDecl) : String :=
  s!"  buf {b.name} {b.ty} {natList b.dims} {b.place.getD "-"}"

def Section.lines : Section → List String
  | .arch x => [s!"arch {x}"]
  | .unit n => [s!"unit {n}"]
  | .entry x => [s!"entry {x}"]
  | .buffers bs => "buffers" :: (bs.map BufDecl.render).toList
  | .params bs => "params" :: (bs.map BufDecl.render).toList
  | .temps bs => "temps" :: (bs.map BufDecl.render).toList
  | .consts cs => "consts" :: (cs.map fun c =>
      s!"  const {c.name} {c.ty} {natList c.dims} {c.init.render}").toList
  | .layout gs => "layout" :: (gs.map fun g =>
      s!"  grid {g.name} [{sepBy "," (g.rows.map natList)}]").toList
  | .groups rs => "groups" :: (rs.map fun r => s!"  row {natList r}").toList
  | .settings ss => "settings" :: (ss.map fun s => s!"  kv {s.key} {s.value.render}").toList
  | .links ls => "links" :: (ls.map fun l => s!"  link {l.name} {sepBy "+" l.members}").toList
  | .code es => "code" :: (es.map Entry.render).toList

def render (p : Program) : String :=
  String.join ((p.toList.flatMap Section.lines).map (· ++ "\n"))

/-- The number of code entries: the "records" of the benchmark. -/
def Program.records (p : Program) : Nat :=
  p.foldl (fun acc s => match s with
    | .code es => acc + es.size
    | _ => acc) 0

end Asm
