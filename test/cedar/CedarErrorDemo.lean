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
`test/cedar/CedarErrorDemo.lean`: prints the error message of the generated Cedar parser for
every `.cedar` file of a directory (`test/cedar/errors`), or checks the messages against a
file (`ErrorDemo.run` in `test/cedar/ErrorDemo.lean`).

  lake exe cedar-error-demo DIR
  lake exe cedar-error-demo --check EXPECTED DIR

The Rust binary `test/cedar/rust/src/bin/error_demo.rs` prints the same text.
-/
public import cedar.ErrorDemo
public import cedar.CedarParser

/-- Runs the demo on the command line `args`. -/
public def main (args : List String) : IO UInt32 :=
  ErrorDemo.run "cedar-error-demo" "cedar" CedarParser.errorMessageStr args
