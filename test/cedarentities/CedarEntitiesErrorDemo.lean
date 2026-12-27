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
`test/cedarentities/CedarEntitiesErrorDemo.lean`: prints the error message of the generated
Cedar entities parser for every `.cedarentities` file of a directory
(`test/cedarentities/errors`), or checks the messages against a file (`ErrorDemo.run` in
`test/cedar/ErrorDemo.lean`).

  lake exe cedarentities-error-demo DIR
  lake exe cedarentities-error-demo --check EXPECTED DIR
-/
public import cedar.ErrorDemo
public import cedarentities.CedarEntitiesParser

/-- Runs the demo on the command line `args`. -/
public def main (args : List String) : IO UInt32 :=
  ErrorDemo.run "cedarentities-error-demo" "cedarentities" CedarEntitiesParser.errorMessageStr args
