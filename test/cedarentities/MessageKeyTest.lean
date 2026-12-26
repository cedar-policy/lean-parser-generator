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
`test/cedarentities/MessageKeyTest.lean`: checks that the keys that the generator computes for the
sentences of a messages file for `test/cedarentities/CedarEntities.lig` are the keys of the generated parser
`CedarEntitiesParser`, and that every key has a sentence whose `--list-errors` template compiles
(`checkKeys` in `test/calc/MessagesFileTest.lean`).

Run with:  `lake env lean test/cedarentities/MessageKeyTest.lean` (from the repository root).
-/
public import calc.MessagesFileTest
public import cedarentities.CedarEntitiesParser
meta import calc.MessagesFileTest
meta import cedarentities.CedarEntitiesParser

public section

#eval do
  let (s, p) ← prepareLig "test/cedarentities/CedarEntities.lig"
  checkKeys "cedarentities" s p CedarEntitiesParser.flat CedarEntitiesParser.table
