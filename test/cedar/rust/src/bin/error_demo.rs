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

//! Prints the syntax-error messages of the generated Cedar parser for the `.cedar` files
//! of a directory: `error_demo DIR`. The output is that of the Lean executable
//! `cedar-error-demo`; `tests/error_messages.rs` compares it with
//! `test/cedar/errors/messages.expected`.

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [dir] = args.as_slice() else {
        eprintln!("usage: error_demo DIR");
        std::process::exit(2);
    };
    let out = cedar_rust_parser::render_error_demo(std::path::Path::new(dir))
        .unwrap_or_else(|e| panic!("{dir}: {e}"));
    print!("{out}");
}
