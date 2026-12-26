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
`test/cedarschema/CedarSchemaErrorDemo.lean`: prints the error message of the generated
Cedar schema parser for every `.cedarschema` file of a directory
(`test/cedarschema/errors`), or checks the messages against a file (`ErrorDemo.run` in
`test/cedar/ErrorDemo.lean`).

  lake exe cedarschema-error-demo DIR
  lake exe cedarschema-error-demo --check EXPECTED DIR
-/
public import cedar.ErrorDemo
public import cedarschema.CedarSchemaParser

/-- Runs the demo on the command line `args`. -/
public def main (args : List String) : IO UInt32 :=
  ErrorDemo.run "cedarschema-error-demo" "cedarschema" CedarSchemaParser.errorMessageStr args
