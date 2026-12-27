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

//! Checks that the Rust syntax-error messages for the policies in `test/cedar/errors` are
//! the committed `messages.expected`, which is also checked against the Lean messages by
//! `lake exe cedar-error-demo --check`.

use std::path::Path;

#[test]
fn error_messages_match_expected() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../errors");
    let actual = cedar_rust_parser::render_error_demo(&root).expect("read test/cedar/errors");
    let expected = std::fs::read_to_string(root.join("messages.expected"))
        .expect("read test/cedar/errors/messages.expected");
    for (i, (e, a)) in expected.lines().zip(actual.lines()).enumerate() {
        assert_eq!(e, a, "line {} of messages.expected differs", i + 1);
    }
    assert_eq!(expected, actual);
}

/// Checks that a syntax error of the streaming `parse_str`, which builds no token vector,
/// is diagnosed by `diagnose_from` over a new `Lexer` of the same text exactly as
/// `diagnose` diagnoses it over the token vector, for every policy in `test/cedar/errors`
/// that lexes and is rejected by the parser.
#[test]
fn diagnose_from_lexer_matches_diagnose() {
    use cedar_rust_parser::generated::{
        diagnose, diagnose_from, error_message_str, parse, parse_str, render_error, tokenize,
        Lexer, StreamError,
    };
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../errors");
    let mut checked = 0;
    for entry in std::fs::read_dir(&root).expect("read test/cedar/errors") {
        let path = entry.expect("read test/cedar/errors").path();
        if path.extension().map_or(true, |e| e != "cedar") {
            continue;
        }
        let src = std::fs::read_to_string(&path).expect("read a .cedar file");
        let mut tokens = Vec::new();
        if tokenize(&src, &mut tokens).is_err() {
            continue;
        }
        let (mut stack, mut nodes) = (Vec::new(), Vec::new());
        let Err(err) = parse(&tokens, &mut stack, &mut nodes) else { continue };
        let mut trace = Vec::new();
        let stream_err = match parse_str(&src, &mut stack, &mut trace) {
            Err(StreamError::Parse(e)) => e,
            other => panic!("{}: parse_str returned {:?}", path.display(), other),
        };
        assert_eq!(stream_err, err, "{}", path.display());
        let d = diagnose_from(&mut Lexer::new(&src), &stream_err).expect("the text lexes");
        assert_eq!(d, diagnose(&tokens, &err), "{}", path.display());
        assert_eq!(Some(render_error(&src, &d)), error_message_str(&src), "{}", path.display());
        checked += 1;
    }
    assert!(checked >= 20, "only {} syntax errors checked", checked);
}
