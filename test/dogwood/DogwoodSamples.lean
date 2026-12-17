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

import dogwood.DogwoodParser
import dogwood.DogwoodLexer

/-!
Runs the parser of `dogwood.lig` (an extension of the Cedar grammar) on the files of
`test/dogwood/samples`, from the repository root:

* every file in `accept/` must parse, and every file in `reject/` must fail to lex or parse;
* a file whose name starts with `cedar_` is a Cedar policy: the extension must return the same
  syntax tree as the Cedar parser itself. The Cedar parser is `cedar-dump`, a separate executable
  next to this one, because the token types of the two lexers have the same name and cannot be
  imported into one module.

Exits with 1 if a check fails.
-/

def check (name : String) (ok : Bool) : IO Bool := do
  IO.println s!"{if ok then "OK  " else "FAIL"} {name}"
  return ok

def samples (dir : System.FilePath) : IO (Array System.FilePath) := do
  let entries ← dir.readDir
  return (entries.map (·.path)).qsort (·.toString < ·.toString)

/-- The syntax tree that the `cedar-dump` executable prints for a file, as text. -/
def cedarTree (dump : System.FilePath) (file : System.FilePath) : IO (Option String) := do
  let out ← IO.Process.output { cmd := dump.toString, args := #[file.toString] }
  return if out.exitCode == 0 then some out.stdout else none

def main (args : List String) : IO UInt32 := do
  let root := args.headD "test/dogwood/samples"
  let dump := (← IO.appPath).withFileName "cedar-dump"
  let mut failed := 0
  for f in ← samples (root ++ "/accept") do
    let src ← IO.FS.readFile f
    let ext := DogwoodParser.parseStr src 30
    let ok ← check s!"accept {f.fileName.getD ""}" ext.isSome
    unless ok do failed := failed + 1
    if (f.fileName.getD "").startsWith "cedar_" then
      let base ← cedarTree dump f
      let ok ← check s!"same tree as Cedar {f.fileName.getD ""}"
        (base.isSome && (ext.map fun p => reprStr p ++ "\n") == base)
      unless ok do failed := failed + 1
  for f in ← samples (root ++ "/reject") do
    let src ← IO.FS.readFile f
    let ok ← check s!"reject {f.fileName.getD ""}" (DogwoodParser.parseStr src 30).isNone
    unless ok do failed := failed + 1
  if failed == 0 then
    IO.println "dogwood samples: all checks passed"
    return 0
  else
    IO.eprintln s!"dogwood samples: {failed} check(s) failed"
    return 1
