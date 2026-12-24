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
`test/cedar/CedarErrorDemo.lean`: prints the error message of the generated Cedar parser
for every `.cedar` file of a directory (`test/cedar/errors`).

  lake exe cedar-error-demo DIR
  lake exe cedar-error-demo --check EXPECTED DIR

The output is, for every file in name order, a line `== NAME ==` followed by the text of
`CedarParser.errorMessageStr` on the file, or `ok` when the file parses. With `--check`, the
output is compared with the file EXPECTED instead of printed. The Rust binary
`test/cedar/rust/src/bin/error_demo.rs` prints the same text.
-/
public import cedar.CedarParser

public section

namespace CedarErrorDemo

/-- Renders the demo output for the `.cedar` files of `dir`, in name order. -/
def render (dir : System.FilePath) : IO String := do
  let entries ← dir.readDir
  let names := entries.filterMap (fun e =>
    if e.path.extension == some "cedar" then some e.fileName else none)
  let mut out := ""
  for name in names.qsort (· < ·) do
    let src ← IO.FS.readFile (dir / name)
    let msg := (CedarParser.errorMessageStr src).getD "ok"
    out := out ++ s!"== {name} ==\n{msg}\n"
  return out

/-- Returns the first line number (from 1) at which `a` and `b` differ, with both lines
    (the empty string past the end of a text), or `none` when they are equal. -/
def firstDifference (a b : String) : Option (Nat × String × String) :=
  let la := (a.splitOn "\n").toArray
  let lb := (b.splitOn "\n").toArray
  let n := max la.size lb.size
  (List.range n).findSome? fun i =>
    let x := la.getD i ""
    let y := lb.getD i ""
    if x == y then none else some (i + 1, x, y)

end CedarErrorDemo

/-- Runs the demo: prints the messages for a directory, or checks them against a file. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [dir] =>
    IO.print (← CedarErrorDemo.render dir)
    return 0
  | ["--check", expected, dir] =>
    let out ← CedarErrorDemo.render dir
    let exp ← IO.FS.readFile expected
    match CedarErrorDemo.firstDifference exp out with
    | none =>
      IO.println s!"cedar-error-demo: the messages are equal to {expected}"
      return 0
    | some (line, e, o) =>
      IO.eprintln s!"cedar-error-demo: line {line} differs from {expected}"
      IO.eprintln s!"  expected: {e}"
      IO.eprintln s!"  actual:   {o}"
      return 1
  | _ =>
    IO.eprintln "usage: cedar-error-demo DIR | cedar-error-demo --check EXPECTED DIR"
    return 2
