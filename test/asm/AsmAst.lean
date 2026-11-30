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
The abstract syntax of the `asm` fixture: an invented assembly-like language with
declaration sections and one long, unterminated code section.
-/


@[expose] public section

namespace Asm

inductive Lit where
  | dec : Nat → Lit
  | hex : String → Lit
  | bin : String → Lit
  | real : String → Lit
  | neg : Lit → Lit
  deriving Inhabited

inductive Ix where
  | reg : String → Ix
  | var : String → Ix
  | lit : Nat → Ix
  | add : Ix → Ix → Ix
  | mul : Ix → Ix → Ix
  deriving Inhabited

inductive Operand where
  | greg : String → Operand
  | vreg : String → Operand
  | vpair : String → Operand
  | preg : String → Operand
  | addr : String → Operand
  | symAddr : String → Nat → Operand
  | imm : Lit → Operand
  | sym : String → Operand
  | tensor : String → Array Ix → Operand
  | regSet : Array String → Operand
  deriving Inhabited

structure Instr where
  op : String
  ty : Option String
  args : Array Operand
  deriving Inhabited

inductive Entry where
  | label : String → Entry
  | mark : Nat → Entry
  | align : Nat → Entry
  | instr : Instr → Entry
  deriving Inhabited

inductive Value where
  | num : Nat → Value
  | neg : Nat → Value
  | hex : String → Value
  | real : String → Value
  | str : String → Value
  | id : String → Value
  | list : Array Value → Value
  deriving Inhabited

structure BufDecl where
  name : String
  ty : String
  dims : Array Nat
  place : Option String
  deriving Inhabited

structure ConstDecl where
  name : String
  ty : String
  dims : Array Nat
  init : Value
  deriving Inhabited

structure Grid where
  name : String
  rows : Array (Array Nat)
  deriving Inhabited

structure Setting where
  key : String
  value : Value
  deriving Inhabited

structure Link where
  name : String
  members : Array String
  deriving Inhabited

inductive Section where
  | arch : String → Section
  | unit : Nat → Section
  | entry : String → Section
  | buffers : Array BufDecl → Section
  | params : Array BufDecl → Section
  | temps : Array BufDecl → Section
  | consts : Array ConstDecl → Section
  | layout : Array Grid → Section
  | groups : Array (Array Nat) → Section
  | settings : Array Setting → Section
  | links : Array Link → Section
  | code : Array Entry → Section
  deriving Inhabited

abbrev Program := Array Section

end Asm
