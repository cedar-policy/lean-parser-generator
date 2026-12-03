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
`test/cedar/LexErrorTest.lean`: every generated lexer entry point reports `LexError.pos`
as a byte offset, also when non-ASCII characters come before the error, and
`LexError.lineCol` and `LexError.format` use that offset.

The Cedar lexer accepts any character inside comments and strings, so the inputs below
put `é` (two bytes) in front of a character that no rule matches.
-/
public import cedar.CedarLexer
public import cedar.CedarParser
meta import cedar.CedarLexer
meta import cedar.CedarParser

public section

open Lexer Cedar

/-- The error position of `tokenize`, `tokenizeBare`, `tokenizeByte` and `lexPos`. -/
private def posOf (input : String) : List (Option Nat) :=
  [ match CedarLexer.tokenize input with | .error e => some e.pos | .ok _ => none
  , match CedarLexer.tokenizeBare input with | .error e => some e.pos | .ok _ => none
  , match CedarLexer.tokenizeByte input with | .error e => some e.pos | .ok _ => none
  , match lexPos CedarLexer.cbyte input with | .error e => some e.pos | .ok _ => none ]

-- Comment `// é\n` is 6 bytes (5 characters), then a space, then `?` at byte 7.
#guard posOf "// é\n ?" == [some 7, some 7, some 7, some 7]
-- String `"é"` is 4 bytes (3 characters), then a space, then `?` at byte 5.
#guard posOf "\"é\" ?" == [some 5, some 5, some 5, some 5]
-- Three two-byte characters in the comment: `?` is at byte 10, not 7.
#guard posOf "// ééé\n#" == [some 10, some 10, some 10, some 10]
-- ASCII input is unchanged.
#guard posOf "permit ?" == [some 7, some 7, some 7, some 7]

-- `parseStr` returns `none` for the inputs above.
#guard (CedarParser.parseStr "// é\n ?").isNone
#guard (CedarParser.parseStr "\"é\" ?").isNone

private def errOf (input : String) : Option LexError :=
  match CedarLexer.tokenize input with | .error e => some e | .ok _ => none

private def errOfByte (input : String) : Option LexError :=
  match lexPos CedarLexer.cbyte input with | .error e => some e | .ok _ => none

-- `lineCol` counts characters, not bytes, within the line.
#guard (errOf "// é\n ?").map (·.lineCol "// é\n ?") == some (2, 2)
#guard (errOf "\"é\" ?").map (·.lineCol "\"é\" ?") == some (1, 5)
#guard (errOf "// é\n\"é\" ?").map (·.lineCol "// é\n\"é\" ?") == some (2, 5)
-- `format` reads the character from the source when the byte lexer did not record it.
#guard (errOf "// é\n ?").map (·.format "// é\n ?") == some "2:2: lex error: unexpected character '?'"
#guard (errOfByte "// é\n ?").map (·.format "// é\n ?") == some "2:2: lex error: unexpected character '?'"
#guard (errOfByte "\"é\" ?").map (·.format "\"é\" ?") == some "1:5: lex error: unexpected character '?'"
