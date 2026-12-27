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
`test/cedar/ErrorDemo.lean`: the shared code of the error demonstrations of the Cedar
examples (`cedar-error-demo`, `cedarschema-error-demo` and `cedarentities-error-demo`).

  lake exe NAME DIR
  lake exe NAME --check EXPECTED DIR

The output is, for every file of DIR with the extension of the grammar, in name order, a
line `== FILE ==` followed by the error message of the generated parser on the file, or `ok`
when the file parses. With `--check`, the output is compared with the file EXPECTED instead
of printed.
-/

public section

namespace ErrorDemo

/-- Renders the demo output for the files of `dir` with the extension `ext`, in name order,
    with `message` giving the error message of a file's text. -/
def render (ext : String) (message : String → Option String) (dir : System.FilePath) :
    IO String := do
  let entries ← dir.readDir
  let names := entries.filterMap (fun e =>
    if e.path.extension == some ext then some e.fileName else none)
  let mut out := ""
  for name in names.qsort (· < ·) do
    let src ← IO.FS.readFile (dir / name)
    let msg := (message src).getD "ok"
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

/-- Runs the demo `exe` on the command line `args`: prints the messages for a directory, or
    checks them against a file. Returns the exit code: 0, 1 when the messages differ from
    the file, and 2 for a bad command line. -/
def run (exe ext : String) (message : String → Option String) (args : List String) :
    IO UInt32 := do
  match args with
  | [dir] =>
    IO.print (← render ext message dir)
    return 0
  | ["--check", expected, dir] =>
    let out ← render ext message dir
    let exp ← IO.FS.readFile expected
    match firstDifference exp out with
    | none =>
      IO.println s!"{exe}: the messages are equal to {expected}"
      return 0
    | some (line, e, o) =>
      IO.eprintln s!"{exe}: line {line} differs from {expected}"
      IO.eprintln s!"  expected: {e}"
      IO.eprintln s!"  actual:   {o}"
      return 1
  | _ =>
    IO.eprintln s!"usage: {exe} DIR | {exe} --check EXPECTED DIR"
    return 2

end ErrorDemo
