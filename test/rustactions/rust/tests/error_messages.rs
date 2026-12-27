// Copyright Cedar Contributors
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//      https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

//! Checks that the syntax-error layer of the generated Rust parser gives the same results
//! as the generated Lean parser `RustactionsParser`. The expected strings and diagnoses
//! were printed by the Lean `errorMessageStr` and `diagnoseStr` on the same inputs.

#[allow(dead_code)]
#[path = "../src/ast.rs"]
mod ast;
#[path = "../src/generated.rs"]
mod generated;

use generated::*;

/// Inputs and the text of the Lean `RustactionsParser.errorMessageStr` on them.
const MESSAGES: [(&str, Option<&str>); 13] = [
    ("let x = 1 $ 2;", Some("1:11: lex error: unexpected character '$'")),
    ("let x = 'a';", Some("1:9: lex error: unexpected character '\\''")),
    ("let x = \\;", Some("1:9: lex error: unexpected character '\\\\'")),
    ("let x = \u{1};", Some("1:9: lex error: unexpected character '\\u{1}'")),
    (
        "let x = ;",
        Some("1:9: syntax error: unexpected `;`; expected `if`, `-`, `(`, IDENT, STR or NUM"),
    ),
    (
        "let x = 1",
        Some("1:10: syntax error: unexpected end of input; expected `+`, `-`, `*` or `;`"),
    ),
    (
        ")",
        Some("1:1: syntax error: unexpected `)`; expected `let`, `print`, `=`, `!` or end of input"),
    ),
    (
        "print \"é\";\nprint (1, 2;",
        Some("2:12: syntax error: unexpected `;`; expected `+`, `-`, `*`, `)` or `,`"),
    ),
    (
        "!a !b = ;",
        Some("1:9: syntax error: unexpected `;`; expected `if`, `-`, `(`, IDENT, STR or NUM"),
    ),
    (
        "let x = f(1, 2,;",
        Some("1:16: syntax error: unexpected `;`; expected `if`, `-`, `(`, `)`, IDENT, STR or NUM"),
    ),
    (
        "print 1; print 2 3;",
        Some("1:18: syntax error: unexpected NUM `3`; expected `+`, `-`, `*` or `;`"),
    ),
    ("print \"unterminated", Some("1:7: lex error: unexpected character '\"'")),
    ("", None),
];

#[test]
fn error_message_str_matches_lean() {
    for (src, expected) in MESSAGES {
        assert_eq!(error_message_str(src).as_deref(), expected, "input {:?}", src);
    }
}

/// Inputs and the Lean `diagnoseStr` error on them: token position, rejecting state, state
/// after the last shift, terminal, expected terminals, and stack cells (state, start, end).
#[allow(clippy::type_complexity)]
const DIAGNOSES: [(&str, usize, usize, usize, u16, &[u16], &[(u16, u32, u32)]); 4] = [
    ("= ;", 1, 20, 20, 11, &[2, 6, 8, 15, 16, 17], &[(20, 0, 1), (6, 0, 0)]),
    (
        "let x = f(1, 2,;",
        9,
        43,
        51,
        11,
        &[2, 6, 8, 9, 15, 16, 17],
        &[(51, 14, 15), (48, 13, 14), (43, 10, 12), (32, 9, 10), (17, 8, 9), (25, 6, 7), (9, 4, 5), (3, 0, 3)],
    ),
    (
        "print 1 + (2 * 3",
        7,
        13,
        15,
        19,
        &[5, 6, 7, 9, 10],
        &[(15, 15, 16), (29, 13, 14), (13, 11, 12), (19, 10, 11), (27, 8, 9), (12, 6, 7), (4, 0, 5)],
    ),
    (")", 0, 0, 0, 9, &[0, 1, 12, 14, 19], &[]),
];

#[test]
fn diagnose_matches_lean() {
    for (src, token, state, shift_state, term, expected, stack) in DIAGNOSES {
        let mut tokens = Vec::new();
        tokenize(src, &mut tokens).unwrap();
        let mut entries = Vec::new();
        let mut nodes = Vec::new();
        let err = parse(&tokens, &mut entries, &mut nodes).unwrap_err();
        let d = diagnose(&tokens, &err);
        assert_eq!((d.token, d.state, d.shift_state, d.term), (token, state, shift_state, term), "input {:?}", src);
        assert_eq!(d.expected, expected, "input {:?}", src);
        let cells: Vec<(u16, u32, u32)> = d.stack.iter().map(|c| (c.state, c.start, c.end)).collect();
        assert_eq!(cells, stack, "input {:?}", src);
    }
}
