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

/-
`test/cli/CliTest.lean` — runs the `leanparsergenerator` binary on good and bad command
lines and checks the exit code, the messages, and the files written.

The binary is the one next to this executable, so build both first:

    lake build leanparsergenerator cli-test
    lake exe cli-test

Run from the repository root. Each case works in a fresh temporary directory.
-/

structure Res where
  code : UInt32
  out : String
  err : String

private def contains (hay needle : String) : Bool := (hay.splitOn needle).length > 1

/-- A grammar with a `%lexer` block. -/
private def lexerGrammar : String :=
"%tokentype Tok
%token <Nat> NUM
%token PLUS
%token EOF
%eof EOF
%lexer {
  let digit = ['0'-'9']
  | digit+ as s => { Tok.NUM s.toNat! }
  | \"+\"         => { Tok.PLUS }
  | (' ')+      => skip
  eof => { Tok.EOF }
}
%start expr
%%
expr :: Nat
  | l=expr PLUS r=NUM { l + r }
  | v=NUM             { v }
"

/-- The same grammar without a lexer: the tokens come from handwritten code. -/
private def noLexerGrammar : String :=
"%tokentype Tok
%token <Nat> NUM
%token PLUS
%token EOF
%eof EOF
%start expr
%%
expr :: Nat
  | l=expr PLUS r=NUM { l + r }
  | v=NUM             { v }
"

/-- A grammar with a reduce/reduce conflict. -/
private def conflictGrammar : String :=
"%tokentype Tok
%token A
%token EOF
%eof EOF
%start s
%%
s :: Nat
  | A { 1 }
  | A { 2 }
"

/-- A grammar whose syntax error is on line 3. -/
private def badOptionGrammar : String :=
"%tokentype Tok
%token EOF
%option bogus
%eof EOF
"

/-- A grammar around the given lexer rules. The rules start on line 8. -/
private def withLexerRules (rules : String) : String :=
  "%tokentype Tok\n%token <Nat> NUM\n%token ID\n%token KW\n%token EOF\n%eof EOF\n%lexer {\n" ++
  rules ++ "  eof => { Tok.EOF }\n}\n%start e\n%%\ne :: Nat\n  | v=NUM { v }\n  | ID { 0 }\n  | KW { 1 }\n"

private def numRule : String := "  | ['0'-'9']+ as s => { Tok.NUM s.toNat! }\n"

/-- A grammar around the given productions. The first rule head is on line 8. -/
private def withProductions (rules : String) : String :=
  "%tokentype Tok\n%token <Nat> NUM\n%token PLUS\n%token EOF\n%eof EOF\n%start e\n%%\n" ++ rules

/-- The version declared in `lakefile.lean`. -/
private def lakefileVersion : IO String := do
  let t ← IO.FS.readFile "lakefile.lean"
  match t.splitOn "version := v!\"" with
  | _ :: rest :: _ => return (rest.splitOn "\"").head!
  | _ => throw (IO.userError "no `version := v!\"…\"` in lakefile.lean")

-- The test is one long `do` block; the elaborator needs a deeper recursion limit for it.
set_option maxRecDepth 4096 in
def main : IO UInt32 := do
  let some dir := (← IO.appPath).parent
    | IO.eprintln "cannot find the directory of this executable"; return 1
  let bin := (dir / "leanparsergenerator").toString
  unless ← System.FilePath.pathExists bin do
    IO.eprintln s!"{bin} does not exist; run `lake build leanparsergenerator` first"
    return 1
  let failed ← IO.mkRef (0 : Nat)
  let check (name : String) (ok : Bool) (detail : String := "") : IO Unit := do
    if ok then IO.println s!"OK   {name}"
    else
      failed.modify (· + 1)
      IO.println s!"FAIL {name}{if detail.isEmpty then "" else "\n  " ++ detail}"
  let tmp ← IO.FS.createTempDir
  let counter ← IO.mkRef (0 : Nat)
  -- Run the binary in a fresh directory containing the given files.
  let run (cwd : System.FilePath) (args : List String) : IO Res := do
    let o ← IO.Process.output { cmd := bin, args := args.toArray, cwd := some cwd }
    return { code := o.exitCode, out := o.stdout, err := o.stderr }
  let fresh (files : List (String × String)) : IO System.FilePath := do
    counter.modify (· + 1)
    let d := tmp / s!"case{← counter.get}"
    IO.FS.createDirAll d
    for (n, c) in files do
      if let some parent := (d / n).parent then IO.FS.createDirAll parent
      IO.FS.writeFile (d / n) c
    return d
  let has (d : System.FilePath) (n : String) : IO Bool := System.FilePath.pathExists (d / n)

  -- Information flags.
  let d ← fresh []
  let r ← run d ["--help"]
  check "--help exits 0 and prints usage on stdout" (r.code == 0 && r.out.startsWith "usage:" && r.err.isEmpty)
  check "--help lists the exit codes" (contains r.out "LR(1) conflicts")
  let r ← run d ["-h"]
  check "-h is --help" (r.code == 0 && r.out.startsWith "usage:")
  let r ← run d ["--version"]
  let v ← lakefileVersion
  check "--version prints the version in lakefile.lean" (r.code == 0 && contains r.out v) s!"expected {v}, got {r.out}"

  -- Usage errors: exit 1, one `error:` line, and a pointer to --help.
  let usageErr (name : String) (args : List String) (msg : String) : IO Unit := do
    let d ← fresh [("a.lig", lexerGrammar)]
    let r ← run d args
    check name (r.code == 1 && contains r.err s!"error: {msg}" && contains r.err "--help" && r.out.isEmpty)
      s!"code {r.code}, stderr: {r.err}"
  usageErr "no arguments" [] "missing input file"
  usageErr "unknown option" ["--bogus", "a.lig"] "unknown option `--bogus`"
  usageErr "two input files" ["a.lig", "b.lig"] "expected one input file"
  usageErr "--only with an unknown output" ["--only", "foo", "a.lig"] "unknown output `foo`"
  usageErr "--print-grammar with an unknown format" ["--print-grammar", "xml", "a.lig"] "unknown format `xml`"
  usageErr "a flag without its value" ["a.lig", "--out-dir"] "`--out-dir` needs a value"
  usageErr "-v without --rust-report" ["-v", "a.lig"] "`-v` is only meaningful with `--rust-report`"
  usageErr "--print-grammar with --rust-report" ["--print-grammar", "bnf", "--rust-report", "a.lig"] "`--print-grammar` and `--rust-report` cannot be combined"
  usageErr "--list-errors with --print-grammar" ["--list-errors", "--print-grammar", "bnf", "a.lig"] "only one of `--print-grammar`, `--list-errors` and `--rust-report` can be given"

  -- Input errors: exit 1 and no uncaught exception.
  let d ← fresh [("sub/x", "")]
  let r ← run d ["missing.lig"]
  check "a missing file" (r.code == 1 && contains r.err "error: cannot read `missing.lig`" && !contains r.err "uncaught") r.err
  let r ← run d ["sub"]
  check "a directory as input" (r.code == 1 && contains r.err "it is a directory") r.err
  let d ← fresh [("bad.lig", badOptionGrammar)]
  let r ← run d ["bad.lig"]
  check "a syntax error is reported as file:line:col" (r.code == 1 && contains r.err "bad.lig:3:" && !contains r.err "at byte") r.err
  check "a syntax error writes nothing" (!(← has d "BadParser.lean"))

  -- Default generation.
  let d ← fresh [("expr.lig", lexerGrammar)]
  let r ← run d ["expr.lig"]
  check "generation succeeds" (r.code == 0 && r.err.isEmpty) r.err
  check "it writes the verified, parser and lexer modules next to the .lig"
    ((← has d "ExprVerified.lean") && (← has d "ExprParser.lean") && (← has d "ExprLexer.lean"))
  check "it reports each file on stdout" (contains r.out "wrote ExprParser.lean" && contains r.out "wrote ExprLexer.lean")
  check "it writes no Rust without an option" (!(← has d "expr.rs"))
  let parserText ← IO.FS.readFile (d / "ExprParser.lean")
  check "the parser imports a top-level lexer" (contains parserText "public import ExprLexer")

  let d ← fresh [("expr.lig", noLexerGrammar)]
  let r ← run d ["expr.lig"]
  check "without a %lexer block no lexer module is written"
    (r.code == 0 && (← has d "ExprParser.lean") && !(← has d "ExprLexer.lean"))

  -- Flags.
  let d ← fresh [("expr.lig", lexerGrammar)]
  let r ← run d ["--out-dir", "gen/out", "--module-prefix", "Foo.Bar", "expr.lig"]
  check "--out-dir and --module-prefix" (r.code == 0 && (← has d "gen/out/ExprParser.lean") && !(← has d "ExprParser.lean")) r.err
  check "a layout mismatch warns once, with the expected path, and keeps the exit code"
    (contains r.err "warning: gen/out/ExprLexer.lean holds the module `Foo.Bar.ExprLexer`" &&
      contains r.err "`Foo/Bar/ExprLexer.lean`" && contains r.err "The other 2 Lean file(s)" &&
      contains r.err "`srcDir`" && (r.err.splitOn "warning:").length == 2) r.err
  let p ← IO.FS.readFile (d / "gen/out/ExprParser.lean")
  check "--module-prefix qualifies the lexer import" (contains p "public import Foo.Bar.ExprLexer")
  let d ← fresh [("expr.lig", lexerGrammar)]
  let r ← run d ["--out-dir", "MyProject/Generated", "--module-prefix", "MyProject.Generated", "expr.lig"]
  check "a matching layout prints no warning" (r.code == 0 && r.err.isEmpty) r.err
  let d ← fresh [("expr.lig", lexerGrammar)]
  let r ← run d ["--out-dir", "src/MyProject/Generated", "--module-prefix", "MyProject.Generated", "expr.lig"]
  check "a layout under a srcDir prints no warning" (r.code == 0 && r.err.isEmpty) r.err
  let d ← fresh [("expr.lig", lexerGrammar)]
  let r ← run d ["--out-dir", ".", "--module-prefix", "J", "expr.lig"]
  check "--out-dir . with a prefix warns and writes the files"
    (r.code == 0 && (← has d "ExprParser.lean") && contains r.err "warning: ./ExprLexer.lean holds the module `J.ExprLexer`") r.err
  let d ← fresh [("Foo/expr.lig", lexerGrammar)]
  let r ← run (d / "Foo") ["--module-prefix", "Foo", "expr.lig"]
  check "running inside the module directory prints no layout warning"
    (r.code == 0 && (← has d "Foo/ExprLexer.lean") && r.err.isEmpty) r.err
  let d ← fresh [("Foo/expr.lig", lexerGrammar)]
  let r ← run (d / "Foo") ["--module-prefix", "Foo", "./expr.lig"]
  check "./expr.lig inside the module directory prints no layout warning"
    (r.code == 0 && (← has d "Foo/ExprLexer.lean") && r.err.isEmpty) r.err
  let d ← fresh [("Foo/expr.lig", lexerGrammar)]
  let r ← run (d / "Foo") ["--module-prefix", "Foo", "--out-dir", ".", "expr.lig"]
  check "--out-dir . inside the module directory prints no layout warning"
    (r.code == 0 && (← has d "Foo/ExprLexer.lean") && r.err.isEmpty) r.err
  let d ← fresh [("Foo/expr.lig", lexerGrammar)]
  let r ← run (d / "Foo") ["--module-prefix", "Foo", "../Foo/expr.lig"]
  check "a path through .. into the module directory prints no layout warning"
    (r.code == 0 && (← has d "Foo/ExprLexer.lean") && r.err.isEmpty) r.err
  let d ← fresh [("Bar/expr.lig", lexerGrammar)]
  let r ← run (d / "Bar") ["--module-prefix", "Foo", "expr.lig"]
  check "running inside a directory with another name warns"
    (r.code == 0 && contains r.err "holds the module `Foo.ExprLexer`") r.err
  let d ← fresh [("expr.lig", lexerGrammar)]
  let r ← run d ["expr.lig"]
  check "no prefix and no --out-dir prints no layout warning" (r.code == 0 && r.err.isEmpty) r.err
  let d ← fresh [("expr.lig", lexerGrammar)]
  let r ← run d ["--out-dir=o", "--module-prefix=Baz", "expr.lig"]
  check "--flag=value form" (r.code == 0 && (← has d "o/ExprParser.lean"))
  let d ← fresh [("expr.lig", lexerGrammar)]
  let r ← run d ["--only", "parser", "expr.lig"]
  check "--only parser writes only the parser"
    (r.code == 0 && (← has d "ExprParser.lean") && !(← has d "ExprVerified.lean") && !(← has d "ExprLexer.lean"))
  let d ← fresh [("expr.lig", lexerGrammar)]
  let r ← run d ["--only", "lexer", "--only", "verified", "expr.lig"]
  check "--only can be repeated"
    (r.code == 0 && (← has d "ExprLexer.lean") && (← has d "ExprVerified.lean") && !(← has d "ExprParser.lean"))
  let d ← fresh [("expr.lig", noLexerGrammar)]
  let r ← run d ["--only", "lexer", "expr.lig"]
  check "--only lexer needs a %lexer block" (r.code == 1 && contains r.err "needs a `%lexer` block") r.err
  let d ← fresh [("expr.lig", lexerGrammar)]
  let r ← run d ["--only", "rust", "expr.lig"]
  check "--only rust needs an output path" (r.code == 1 && contains r.err "no Rust output path") r.err
  let r ← run d ["--only", "rust", "--rust-out", "r/x.rs", "expr.lig"]
  check "--only rust --rust-out writes only the Rust file"
    (r.code == 0 && (← has d "r/x.rs") && !(← has d "ExprParser.lean")) r.err
  let rs ← IO.FS.readFile (d / "r/x.rs")
  check "the Rust file says where it came from" (contains rs "Generated by LeanParserGenerator")

  -- The Rust path from `%option gen_rust` is relative to the .lig.
  let d ← fresh [("sub/expr.lig", "%option gen_rust rust/gen.rs\n" ++ lexerGrammar)]
  let r ← run d ["sub/expr.lig"]
  check "%option gen_rust is relative to the .lig" (r.code == 0 && (← has d "sub/rust/gen.rs") && (← has d "sub/ExprParser.lean")) r.err

  -- The `wrote` lines name the module with its prefix.
  let d ← fresh [("expr.lig", "%option module_prefix MyProject\n" ++ lexerGrammar)]
  let r ← run d ["expr.lig"]
  check "wrote lines give the dotted module name"
    (r.code == 0 && contains r.out "(module MyProject.ExprParser)" && contains r.out "(module MyProject.ExprLexer)") r.out
  check "a prefix with the .lig in the current directory warns" (contains r.err "holds the module `MyProject.ExprLexer`") r.err

  -- Grammar inspection writes no files.
  let d ← fresh [("expr.lig", lexerGrammar)]
  let r ← run d ["--print-grammar", "bnf", "expr.lig"]
  check "--print-grammar bnf prints productions and writes nothing"
    (r.code == 0 && contains r.out "expr" && contains r.out "PLUS" && !(← has d "ExprParser.lean")) r.err
  let r ← run d ["--print-grammar", "markdown", "expr.lig"]
  check "--print-grammar markdown" (r.code == 0 && r.out.length > 0 && !(← has d "ExprParser.lean")) r.err
  let r ← run d ["--list-errors", "expr.lig"]
  check "--list-errors prints the error states and writes nothing"
    (r.code == 0 && contains r.out "## State " && contains r.out "## expected one of:" &&
      contains r.out "can be shorter" &&
      contains r.out "<YOUR SYNTAX ERROR MESSAGE HERE>" && !(← has d "ExprParser.lean")) r.err

  -- A `.lig` file name has to give valid module names.
  for bad in ["my-grammar.lig", "two words.lig", "1calc.lig", "calc.v2.lig", ".lig", "ünï.lig"] do
    let d ← fresh [(bad, lexerGrammar)]
    let r ← run d [bad]
    let written := (← (d.readDir)).size
    check s!"file name `{bad}` is rejected"
      (r.code == 1 && contains r.err "cannot infer module names from the file name" && r.out.isEmpty && written == 1)
      s!"code {r.code}, stderr: {r.err}, {written} files"
  let d ← fresh [("my-grammar.lig", lexerGrammar)]
  let r ← run d ["my-grammar.lig"]
  check "the error suggests a valid file name" (contains r.err "for example to `my_grammar.lig`") r.err
  for good in ["my_grammar.lig", "_x.lig", "Calc2.lig"] do
    let d ← fresh [(good, lexerGrammar)]
    let r ← run d [good]
    check s!"file name `{good}` is accepted" (r.code == 0) r.err
  let d ← fresh [("my-grammar.lig", lexerGrammar)]
  let r ← run d ["--only", "rust", "--rust-out", "x.rs", "my-grammar.lig"]
  check "--only rust does not need a valid file name" (r.code == 0 && (← has d "x.rs")) r.err
  for bad in ["Foo Bar", "Foo..Bar", ".Foo", "Foo.", "1Foo"] do
    let d ← fresh [("expr.lig", lexerGrammar)]
    let r ← run d ["--module-prefix", bad, "expr.lig"]
    check s!"module prefix `{bad}` is rejected"
      (r.code == 1 && contains r.err "invalid module prefix" && !(← has d "ExprParser.lean")) r.err
  let d ← fresh [("expr.lig", "%option module_prefix Foo.\n" ++ lexerGrammar)]
  let r ← run d ["expr.lig"]
  check "a bad %option module_prefix is rejected" (r.code == 1 && contains r.err "invalid module prefix" && contains r.err "%option module_prefix") r.err

  -- Grammar checks. Errors stop the generation and write nothing. Warnings are printed
  -- and the generation goes on. Every message carries file:line:col.
  let checkError (name : String) (src : String) (needle : String) (loc : String) : IO Unit := do
    let d ← fresh [("g.lig", src)]
    let r ← run d ["g.lig"]
    check name
      (r.code == 1 && contains r.err needle && contains r.err s!"g.lig:{loc}" && !(← has d "GParser.lean"))
      s!"code {r.code}, stderr: {r.err}"
  let checkWarning (name : String) (src : String) (needle : String) (loc : String) : IO Unit := do
    let d ← fresh [("g.lig", src)]
    let r ← run d ["g.lig"]
    check name
      (r.code == 0 && contains r.err s!"warning: g.lig:{loc}" && contains r.err needle && (← has d "GParser.lean"))
      s!"code {r.code}, stderr: {r.err}"
  checkError "a duplicate binder" (withProductions "e :: Nat\n  | v=NUM PLUS v=NUM { v }\n")
    "binder `v` is used more than once" "9:"
  checkError "the EOF token in a production" (withProductions "e :: Nat\n  | v=NUM EOF { v }\n")
    "end-of-input token `EOF` must not appear inside a production" "9:"
  checkError "an undefined symbol" (withProductions "e :: Nat\n  | v=NUM { v }\n  | l=e PLUS r=zzz { l }\n")
    "symbol `zzz` in rule `e` is neither a declared token nor a nonterminal" "10:"
  checkError "a reversed character range" (withLexerRules "  | ['9'-'0']+ => { Tok.ID }\n")
    "empty character range" "8:"
  checkError "a regex shorthand escape" (withLexerRules "  | '\\d'+ => { Tok.ID }\n")
    "unknown escape `\\d`" "8:"
  checkError "a pattern that matches nothing"
    (withLexerRules (numRule ++ "  | [^ '\\u0000'-'" ++ String.singleton (Char.ofNat 0x10FFFF) ++ "'] => { Tok.ID }\n"))
    "can never match" "9:"
  checkWarning "a lexer rule that matches the empty string"
    (withLexerRules "  | ['0'-'9']* as s => { Tok.NUM s.length }\n") "matches the empty string" "8:"
  checkWarning "a keyword rule after the identifier rule"
    (withLexerRules (numRule ++ "  | ['a'-'z']+ => { Tok.ID }\n  | \"if\" => { Tok.KW }\n"))
    "can never win" "10:"
  -- Rules in a good order, and a backslash before punctuation, give no diagnostics.
  let d ← fresh [("g.lig", withLexerRules (numRule ++ "  | \"if\" => { Tok.KW }\n  | ['a'-'z']+ => { Tok.ID }\n  | '\\.' => { Tok.ID }\n"))]
  let r ← run d ["g.lig"]
  check "a lexer with its rules in a good order gives no diagnostics" (r.code == 0 && r.err.isEmpty) r.err
  -- All errors are reported, not only the first.
  let d ← fresh [("g.lig", withProductions "e :: Nat\n  | v=NUM PLUS v=NUM { v }\n  | v=NUM EOF { v }\n")]
  let r ← run d ["g.lig"]
  check "all errors are reported" (r.code == 1 && contains r.err "used more than once" && contains r.err "end-of-input token") r.err

  -- Declarations that give a generated module that does not compile, or a parser that
  -- rejects valid input, are errors.
  checkError "a token declared twice" (withProductions "e :: Nat\n  | v=NUM { v }\n" |>.replace "%token PLUS\n" "%token PLUS\n%token PLUS\n")
    "token `PLUS` is declared more than once" "4:"
  checkError "a nonterminal given two result types"
    (withProductions "e :: Nat\n  | v=a { v }\na :: Nat\n  | v=NUM { v }\na :: Int\n  | PLUS { 0 }\n")
    "nonterminal `a` is given two result types" "12:"
  checkError "a repeated %start" (withProductions "e :: Nat\n  | v=NUM { v }\n" |>.replace "%start e\n" "%start e\n%start e\n")
    "`%start` is given more than once (the first is on line 6)" "7:1"
  checkError "a repeated %eof" (withProductions "e :: Nat\n  | v=NUM { v }\n" |>.replace "%eof EOF\n" "%eof EOF\n%eof PLUS\n")
    "`%eof` is given more than once" "6:1"
  -- Every message of the frontend has a position.
  checkError "an unknown directive suggests the closest one"
    (withProductions "e :: Nat\n  | v=NUM { v }\n" |>.replace "%token PLUS\n" "%tokens PLUS\n")
    "unknown directive `%tokens`. Did you mean `%token`? The directives are %header" "3:1"
  checkError "an unknown option suggests the closest one"
    ("%option parse_str\n" ++ lexerGrammar) "Did you mean `%option parseStr`?" "1:9"
  checkError "an unterminated action" (withProductions "e :: Nat\n  | v=NUM { v\n")
    "unterminated '{…}' block" "9:11"
  checkError "an alternative without an action" (withProductions "e :: Nat\n  | v=NUM\n")
    "expected `{` to start its action" "9:4"
  checkError "a start symbol that is not a rule head" (withProductions "x :: Nat\n  | v=NUM { v }\n")
    "start symbol `e` is not a rule head" "6:8"
  checkError "an undeclared %eof token" (withProductions "e :: Nat\n  | v=NUM { v }\n" |>.replace "%eof EOF\n" "%eof EOFF\n")
    "`%eof EOFF` names a terminal that was not declared" "5:6"
  checkError "a rule without alternatives" (withProductions "e :: Nat\n  | v=NUM { v }\nz :: Nat\n")
    "rule `z` has no alternatives" "10:1"
  checkError "a macro with the wrong number of arguments" (withProductions "e :: Array Nat\n  | xs=separated_list(NUM) { xs }\n")
    "`separated_list` takes 2 arguments (sep, X), got 1" "9:5"
  checkError "a macro argument that is not declared" (withProductions "e :: Array Nat\n  | xs=separated_list(PLUS, NUMS) { xs }\n")
    "macro argument `NUMS` in `separated_list(PLUS, NUMS)` is neither a declared token nor a nonterminal" "9:5"
  checkError "an unknown macro" (withProductions "e :: Array Nat\n  | xs=separated_lst(PLUS, NUM) { xs }\n")
    "unknown macro `separated_lst` in `separated_lst(PLUS, NUM)`. Did you mean `separated_list`?" "9:5"
  checkError "a `let` after the lexer rules" (withLexerRules (numRule ++ "  let x = 'a'\n"))
    "`let` definitions must come before the first rule" "9:"
  checkError "a rule without a result type" (withProductions "e ::\n  | v=NUM PLUS { v }\n")
    "rule `e` needs a result type after `::`" "8:5"
  checkError "a token with an empty payload type"
    (withProductions "e :: Nat\n  | v=NUM PLUS { v }\n" |>.replace "%token <Nat> NUM\n" "%token <> NUM\n")
    "`%token <>` needs a payload type" "2:8"
  checkError "a name that is a token and a rule head"
    (withProductions "e :: Nat\n  | v=NUM PLUS { v }\nNUM :: Nat\n  | PLUS { 0 }\n")
    "`NUM` is declared as a token on line 2 and is also a rule head" "10:1"
  checkError "a lexer rule that enters an unknown mode"
    (withLexerRules (numRule ++ "  | \"if\" => { Tok.KW } enter foo\n"))
    "this lexer rule enters the mode `foo`, which is not defined" "9:"
  checkError "a %token without names"
    (withProductions "e :: Nat\n  | v=NUM PLUS { v }\n" |>.replace "%token PLUS\n" "%token PLUS\n%token\n")
    "`%token` needs at least one token name" "4:7"
  checkError "a %token with an unclosed `<`"
    (withProductions "e :: Nat\n  | v=NUM PLUS { v }\n" |>.replace "%token <Nat> NUM\n" "%token <Nat NUM\n")
    "the `<` of this `%token` has no matching `>` on its line" "2:8"
  checkError "a value after a flag option" ("%option compress_tables yes\n" ++ lexerGrammar)
    "`%option compress_tables` takes no value (got `yes`)" "1:9"
  checkError "an invalid module path" ("%option module_prefix my.pkg-x\n" ++ lexerGrammar)
    "`my.pkg-x` is not a module path, the value of `%option module_prefix`" "1:23"
  checkError "two names after %start"
    (withProductions "e :: Nat\n  | v=NUM PLUS { v }\n" |>.replace "%start e\n" "%start e x\n")
    "`%start` takes one nonterminal name; remove `x`" "6:10"
  checkError "%token names separated by commas"
    (withProductions "e :: Nat\n  | v=NUM PLUS { v }\n" |>.replace "%token PLUS\n" "%token PLUS, MINUS\n")
    "`%token` names are separated by spaces, not commas" "3:12"
  checkError "a qualified %tokentype" ("%tokentype Lang.Tok\n" ++ (lexerGrammar.replace "%tokentype Tok\n" ""))
    "`%tokentype` takes a name without a namespace (got `Lang.Tok`)" "1:12"
  checkError "text after the %eof token"
    (withProductions "e :: Nat\n  | v=NUM PLUS { v }\n" |>.replace "%eof EOF\n" "%eof EOF;\n")
    "`%eof` takes one token name; remove `;`" "5:9"
  checkError "two eof rules in the lexer"
    (withLexerRules numRule |>.replace "  eof => { Tok.EOF }\n" "  eof => { Tok.EOF }\n  eof => { Tok.KW }\n")
    "more than one `eof` rule (the first is on line 9)" "10:3"
  checkError "an unterminated string in the lexer"
    (withLexerRules (numRule ++ "  | \"if => { Tok.KW }\n"))
    "unterminated string literal" "9:5"
  -- A comment after a directive's argument is allowed.
  let d ← fresh [("g.lig", withProductions "e :: Nat\n  | v=NUM PLUS { v }\n"
    |>.replace "%start e\n" "%start e -- the start\n" |>.replace "%token PLUS\n" "%token PLUS -- one token\n")]
  let r ← run d ["g.lig"]
  check "a comment after a directive's argument" (r.code == 0 && r.err.isEmpty) r.err

  -- Unused declarations and options without effect are warnings.
  checkWarning "an unused token" (withLexerRules numRule |>.replace "%token KW\n" "%token KW\n%token PLUS\n")
    "token `PLUS` is never used" "5:8"
  let d ← fresh [("g.lig", withProductions "e :: Nat\n  | v=NUM { v }\n")]
  let r ← run d ["g.lig"]
  check "an unused token without a %lexer block is not warned about"
    (r.code == 0 && !contains r.err "never used") r.err
  let d ← fresh [("g.lig", withProductions "e :: Nat\n  | v=NUM PLUZ { v }\n")]
  let r ← run d ["g.lig"]
  check "an unknown symbol is an error without a %lexer block"
    (r.code == 1 && contains r.err "neither a declared token nor a nonterminal") r.err
  checkWarning "an unused nonterminal" (withProductions "e :: Nat\n  | v=NUM PLUS { v }\nz :: Nat\n  | v=NUM { v }\n")
    "nonterminal `z` is never used" "10:1"
  checkWarning "%option parseStr without a %lexer block" ("%option parseStr\n" ++ noLexerGrammar)
    "`%option parseStr` has no effect without a `%lexer` block" "1:9"
  checkWarning "a dead lexer rule names the rule that shadows it"
    (withLexerRules (numRule ++ "  | ['a'-'z']+ => { Tok.ID }\n  | \"if\" => { Tok.KW }\n"))
    "also matched by the earlier rule on line 9" "10:"
  let d ← fresh [("g.lig", withLexerRules (numRule ++ "  | 'a' => { Tok.ID }\n  | 'b' => { Tok.KW }\n  | \"\" => skip\n"))]
  let r ← run d ["g.lig"]
  check "a rule that matches only the empty string gets one warning"
    (r.code == 0 && contains r.err "g.lig:11:" && contains r.err "matches only the empty string" &&
      (r.err.splitOn "warning:").length == 2) r.err

  -- The generated modules name the .lig, the .lig line of each action, and turn off
  -- auto-bound implicits after the header.
  let d ← fresh [("expr.lig", lexerGrammar)]
  let r ← run d ["expr.lig"]
  let p ← IO.FS.readFile (d / "ExprParser.lean")
  let v ← IO.FS.readFile (d / "ExprVerified.lean")
  let l ← IO.FS.readFile (d / "ExprLexer.lean")
  check "the generated modules name the .lig" (r.code == 0 &&
    contains p "Generated by LeanParserGenerator from expr.lig." &&
    contains v "Generated by LeanParserGenerator from expr.lig " &&
    contains l "Generated by LeanParserGenerator from the `%lexer` block of expr.lig.")
  let r ← run d [(d / "expr.lig").toString]
  let pa ← IO.FS.readFile (d / "ExprParser.lean")
  check "an absolute .lig path under the working directory is written relative to it"
    (r.code == 0 && contains pa "Generated by LeanParserGenerator from expr.lig." && !contains pa (d.toString)) r.err
  check "actions are preceded by their .lig line"
    (contains p "/- expr.lig:16 -/ l + r" && contains v "/- expr.lig:16 -/ l + r" &&
      contains l "/- expr.lig:8 -/ (Lexer.Rule.mk")
  check "the generated modules set autoImplicit false"
    (contains p "set_option autoImplicit false" && contains v "set_option autoImplicit false" &&
      contains l "set_option autoImplicit false")
  -- A start type with a space is put in parentheses.
  let d ← fresh [("expr.lig", lexerGrammar.replace "expr :: Nat\n  | l=expr PLUS r=NUM { l + r }\n  | v=NUM             { v }\n"
    "expr :: List Nat\n  | l=expr PLUS r=NUM { l ++ [r] }\n  | v=NUM             { [v] }\n")]
  let r ← run d ["expr.lig"]
  let p ← IO.FS.readFile (d / "ExprParser.lean")
  let v ← IO.FS.readFile (d / "ExprVerified.lean")
  check "a compound start type is parenthesized"
    (r.code == 0 && contains p ": Option (List Nat) :=" && contains p "Runtime.Exec.Diagnostic (List Nat) :=" &&
      contains v ": Option (List Nat) :=") r.err
  -- A function type is put in parentheses in `V`, a binder that is a Lean keyword is
  -- written `«…»`, and the fused reducers do not use names that a binder can capture.
  let d ← fresh [("g.lig", withProductions
    "e :: Nat\n  | stk=NUM gotoData=r { gotoData stk }\nr :: Nat → Nat\n  | PLUS fun=NUM { fun x => x + «fun» }\n")]
  let r ← run d ["g.lig"]
  let p ← IO.FS.readFile (d / "GParser.lean")
  let v ← IO.FS.readFile (d / "GVerified.lean")
  check "function types, keyword binders and binders named like the reducer's locals"
    (r.code == 0 && contains p ": (Nat → Nat) → V" && contains p ".v0 «fun»]" &&
      contains p "fun __stk => match __stk with" && contains p "_root_.GParser.gotoData" &&
      !contains p "fun stk =>" && contains v "(«fun» : Nat)") r.err
  -- `lexes_eof_last` and the theorems built on it need an `eof` rule that emits the
  -- `%eof` token.
  let d ← fresh [("expr.lig", "%option parseStr\n" ++ lexerGrammar.replace "  eof => { Tok.EOF }\n" "")]
  let r ← run d ["expr.lig"]
  let l ← IO.FS.readFile (d / "ExprLexer.lean")
  let v ← IO.FS.readFile (d / "ExprVerified.lean")
  let d2 ← fresh [("expr.lig", "%option parseStr\n" ++ lexerGrammar)]
  let r2 ← run d2 ["expr.lig"]
  let l2 ← IO.FS.readFile (d2 / "ExprLexer.lean")
  let v2 ← IO.FS.readFile (d2 / "ExprVerified.lean")
  check "a lexer without an eof rule gets no lexes_eof_last"
    (r.code == 0 && r2.code == 0 && !contains l "lexes_eof_last" && !contains v "parseStr_sound_exact" &&
      contains v "parseStr_sound_lexes" && contains l2 "lexes_eof_last" &&
      contains v2 "parseStr_sound_exact") (r.err ++ r2.err)
  -- A comment after the type of a rule is not part of the type.
  let d ← fresh [("expr.lig", lexerGrammar.replace "expr :: Nat\n" "expr :: Nat -- the sum\n")]
  let r ← run d ["--print-grammar", "bnf", "expr.lig"]
  check "a comment after a rule type is dropped"
    (r.code == 0 && contains r.out "expr : Nat\n" && !contains r.out "the sum") r.out
  -- `--list-errors` does not list the `%eof` token next to "end of input".
  let d ← fresh [("expr.lig", lexerGrammar)]
  let r ← run d ["--list-errors", "expr.lig"]
  check "--list-errors does not list the %eof token" (r.code == 0 && !contains r.out "EOF") r.out

  -- A `}` or `{` inside a string, a character literal or a comment does not end an action.
  let braceSrc := (withProductions
    "e :: Nat\n  | v=NUM PLUS { let c := '}'\n    -- a } in a comment\n    c.toNat + (\"{\".length) + (\"}\").length + v }\n")
  let d ← fresh [("g.lig", braceSrc)]
  let r ← run d ["g.lig"]
  check "braces in a string, a character literal and a comment inside an action"
    (r.code == 0 && (← has d "GParser.lean") && contains (← IO.FS.readFile (d / "GParser.lean")) "c.toNat + (\"{\".length)") r.err
  let d ← fresh [("g.lig", lexerGrammar.replace "{ Tok.PLUS }" "{ let _s := \"}\"; Tok.PLUS }")]
  let r ← run d ["g.lig"]
  check "a brace in a string inside a lexer action"
    (r.code == 0 && contains (← IO.FS.readFile (d / "GLexer.lean")) "let _s := \"}\"") r.err
  -- A constant action with binders is ascribed to the nonterminal's type.
  let d ← fresh [("g.lig", withProductions "e :: Nat\n  | PLUS { 0 }\n  | a=NUM PLUS b=NUM { 2 }\n")]
  let r ← run d ["g.lig"]
  check "a constant action with binders is ascribed to the result type"
    (r.code == 0 && contains (← IO.FS.readFile (d / "GVerified.lean")) "2) : Nat)") r.err
  -- A byte order mark at the start of the file is skipped.
  let d ← fresh [("g.lig", "\uFEFF" ++ lexerGrammar)]
  let r ← run d ["g.lig"]
  check "a byte order mark is skipped" (r.code == 0 && (← has d "GParser.lean")) r.err
  checkWarning "an eof action that is not the %eof constructor"
    (lexerGrammar.replace "eof => { Tok.EOF }" "eof => { mkEof }")
    "the `eof` rule of the `%lexer` block is `mkEof`, not the constructor `Tok.EOF`, so `lexes_eof_last`" "5:"
  for (name, act) in [("Tok.EOF", "Tok.EOF"), (".EOF", ".EOF"), ("a parenthesized Tok.EOF", "(Tok.EOF)")] do
    let d ← fresh [("g.lig", lexerGrammar.replace "eof => { Tok.EOF }" s!"eof => \{ {act} }")]
    let r ← run d ["g.lig"]
    check s!"the eof action {name} prints no warning" (r.code == 0 && r.err.isEmpty) r.err
  let d ← fresh [("g.lig", lexerGrammar.replace "  eof => { Tok.EOF }\n" "")]
  let r ← run d ["g.lig"]
  check "a lexer without an eof rule prints no eof-action warning"
    (r.code == 0 && !contains r.err "`eof` rule of the `%lexer` block is") r.err
  checkWarning "a token that no lexer action mentions"
    (lexerGrammar.replace "{ Tok.PLUS }" "{ Tok.NUM 0 }")
    "token `PLUS` is used by the grammar, but no lexer action" "3:8"
  checkError "a repeated let in the lexer"
    (lexerGrammar.replace "  let digit = ['0'-'9']\n" "  let digit = ['0'-'9']\n  let digit = ['0'-'7']\n")
    "`digit` is already defined on line 7" "8:3"
  checkError "names of a %token on the next line"
    (withProductions "e :: Nat\n  | v=NUM PLUS { v }\n" |>.replace "%token PLUS\n" "%token PLUS\n  MINUS\n")
    "The names of a `%token` go on its own line: start another `%token` line for `MINUS`" "4:3"
  checkError "a directive after %%" (withProductions "%token MINUS\ne :: Nat\n  | v=NUM PLUS { v }\n")
    "`%token` comes after `%%`" "8:1"
  let d ← fresh [("g.lig", withProductions "e :: Nat\n  | v=NUM PLUZ { v }\n")]
  let r ← run d ["g.lig"]
  check "an unknown symbol suggests a name and leaves out the unused warning"
    (r.code == 1 && contains r.err "symbol `PLUZ` in rule `e` is neither a declared token nor a nonterminal. Did you mean `PLUS`?" &&
      !contains r.err "never used") r.err

  checkError "a macro call nested in a macro call"
    (withProductions "e :: Nat\n  | v=NUM PLUS list(option(NUM)) { v }\n")
    "the argument `option(NUM)` of `list` is another macro call" "9:16"
  checkError "an unknown argument of a known macro"
    (withProductions "e :: Nat\n  | v=NUM PLUS list(NUN) { v }\n")
    "macro argument `NUN` in `list(NUN)` is neither a declared token nor a nonterminal" "9:16"
  checkError "an unterminated parenthesis in a macro call"
    (withProductions "e :: Nat\n  | v=NUM PLUS list(NUM { v }\n")
    "unterminated `(` after `list`: add the closing `)`" "9:20"
  checkError "a repeated %option" (lexerGrammar.replace "%start expr\n" "%option parseStr\n%option parseStr\n%start expr\n")
    "`%option parseStr` is given more than once (the first is on line 13)" "14:9"
  checkError "a rule before %%" (lexerGrammar.replace "%%\n" "")
    "Rules start after a `%%` line: add `%%` before `expr`" "14:1"
  checkError "no %eof" (withProductions "e :: Nat\n  | v=NUM { v }\n" |>.replace "%eof EOF\n" "")
    "missing `%eof` directive: add a line such as `%eof EOF`" ""
  let d ← fresh [("g.lig", withProductions "e :: Nat\n  | v=NUM PLUS v2=NUM { v }\n  | v=NUM PLUS v2=NUM { v2 }\n  | v=NUM { v }\n")]
  let r ← run d ["g.lig"]
  check "a repeated alternative is named, and the conflict says the productions are identical"
    (r.code == 2 && contains r.err "warning: g.lig:10:5: this alternative of `e` repeats an earlier one with the same symbols (`NUM PLUS NUM`)" &&
      contains r.err "The two productions are identical") r.err
  let d ← fresh [("g.lig", lexerGrammar.replace "| digit+ as s => { Tok.NUM s.toNat! }" "| digit+ as s => { Tok.NUM 0 }")]
  let r ← run d ["g.lig"]
  check "an unused `as` binding in a lexer action" (r.code == 0 && (← has d "GLexer.lean") &&
    contains (← IO.FS.readFile (d / "GLexer.lean")) "set_option linter.unusedVariables false") r.err

  -- LR(1) conflicts: exit 2, with the output still written.
  let d ← fresh [("c.lig", conflictGrammar)]
  let r ← run d ["c.lig"]
  check "LR(1) conflicts exit 2 and are listed on stderr" (r.code == 2 && contains r.err "conflict") r.err
  check "a conflict names the terminal and the items, at the .lig position of the production"
    (contains r.err "warning: c.lig:9:5: reduce/reduce conflict on end of input" &&
      contains r.err "reduce (s ::= A .)" && contains r.err "completenessValidation") r.err
  check "LR(1) conflicts still write the output" ((← has d "CParser.lean") && (← has d "CVerified.lean"))

  -- Extensions (`%extends`, `%extend`, `%lexer extend`).
  let extHead := "%extends \"base.lig\"\n"
  let extMinus := "%token MINUS\n%lexer extend {\n  | \"-\" => { Tok.MINUS }\n}\n%%\n%extend expr\n  | l=expr MINUS r=NUM { l - r }\n"
  let d ← fresh [("base.lig", lexerGrammar), ("ext.lig", extHead ++ extMinus)]
  let r ← run d ["ext.lig"]
  check "an extension generates from its base" (r.code == 0 && r.err.isEmpty && (← has d "ExtParser.lean") && (← has d "ExtLexer.lean") && !(← has d "BaseParser.lean")) r.err
  let r ← run d ["--print-grammar", "bnf", "ext.lig"]
  check "the merged grammar has the base alternatives, then the extension's, and the new token"
    (r.code == 0 && contains r.out "MINUS" && contains r.out "PLUS" && contains r.out "expr")
    r.out
  let ligLexer ← IO.FS.readFile (d / "ExtLexer.lean")
  check "the extension rule is in the generated lexer" (contains ligLexer "MINUS")
  -- The base is found relative to the extension file, not the working directory.
  let d ← fresh [("base.lig", lexerGrammar), ("sub/ext.lig", "%extends \"../base.lig\"\n" ++ extMinus)]
  let r ← run d ["sub/ext.lig"]
  check "the base path is relative to the extension file" (r.code == 0 && (← has d "sub/ExtParser.lean")) r.err
  -- A chain: an extension of an extension.
  let d ← fresh [("base.lig", lexerGrammar), ("mid.lig", extHead ++ extMinus),
    ("top.lig", "%extends \"mid.lig\"\n%token STAR\n%lexer extend {\n  | \"*\" => { Tok.STAR }\n}\n%%\n%extend expr\n  | l=expr STAR r=NUM { l * r }\n")]
  let r ← run d ["--print-grammar", "bnf", "top.lig"]
  check "a chain of extensions merges the base first" (r.code == 0 && contains r.out "MINUS" && contains r.out "STAR") r.err
  -- A new start symbol replaces the base's, and the base start rule is not reported as unused.
  let d ← fresh [("base.lig", lexerGrammar),
    ("ext.lig", extHead ++ "%start top\n%%\ntop :: Nat\n  | v=NUM { v }\n")]
  let r ← run d ["ext.lig"]
  check "a replaced base start symbol is not reported as unused"
    (r.code == 0 && !contains r.err "nonterminal `expr` is never used") r.err
  -- The options of the base are not inherited.
  let d ← fresh [("base.lig", "%option module_prefix Foo\n" ++ lexerGrammar), ("ext.lig", extHead ++ extMinus)]
  let r ← run d ["ext.lig"]
  let p ← IO.FS.readFile (d / "ExtParser.lean")
  check "%option module_prefix of the base does not apply to the extension"
    (r.code == 0 && contains p "public import ExtLexer" && !contains p "Foo.ExtLexer") r.err
  -- Only additive extensions.
  let extErr (name : String) (files : List (String × String)) (msg : String) : IO Unit := do
    let d ← fresh files
    let r ← run d ["ext.lig"]
    check name (r.code == 1 && contains r.err msg && r.out.isEmpty && !(← has d "ExtParser.lean"))
      s!"code {r.code}, stderr: {r.err}"
  extErr "an extension cannot redeclare a token"
    [("base.lig", lexerGrammar), ("ext.lig", extHead ++ "%token PLUS\n%%\n%extend expr\n  | NUM { 0 }\n")]
    "ext.lig:2:8: extension error: token `PLUS` is already declared"
  extErr "an extension cannot redefine a rule without %extend"
    [("base.lig", lexerGrammar), ("ext.lig", extHead ++ "%%\nexpr :: Nat\n  | NUM { 0 }\n")]
    "rule `expr` is already defined by the base grammar or earlier in this file. Write `%extend expr`"
  extErr "%extend of a rule that the base does not have"
    [("base.lig", lexerGrammar), ("ext.lig", extHead ++ "%%\n%extend nosuch\n  | NUM { 0 }\n")]
    "the base grammar has no rule `nosuch`"
  extErr "an extension cannot redefine %eof"
    [("base.lig", lexerGrammar), ("ext.lig", extHead ++ "%token DONE\n%eof DONE\n%%\n%extend expr\n  | NUM { 0 }\n")]
    "`%eof DONE` in an extension"
  extErr "an extension cannot change %tokentype"
    [("base.lig", lexerGrammar), ("ext.lig", extHead ++ "%tokentype Other\n%%\n%extend expr\n  | NUM { 0 }\n")]
    "`%tokentype Other` differs from the base grammar's"
  extErr "%extend needs %extends"
    [("ext.lig", noLexerGrammar ++ "%extend expr\n  | NUM { 0 }\n")]
    "`%extend` needs `%extends"
  extErr "%lexer extend needs a base with a lexer"
    [("base.lig", noLexerGrammar), ("ext.lig", extHead ++ "%lexer extend {\n  | \"-\" => { Tok.PLUS }\n}\n%%\n%extend expr\n  | NUM { 0 }\n")]
    "needs the base grammar to have a `%lexer` block"
  extErr "a plain %lexer block next to %extends"
    [("base.lig", lexerGrammar), ("ext.lig", extHead ++ "%lexer {\n  | \"-\" => { Tok.PLUS }\n}\n%%\n%extend expr\n  | NUM { 0 }\n")]
    "cannot have a plain `%lexer` block"
  extErr "a `let` of the base cannot be defined again in a lexer extension"
    [("base.lig", lexerGrammar), ("ext.lig", extHead ++ "%lexer extend {\n  let digit = ['0'-'9']\n  | \"-\" => { Tok.PLUS }\n}\n%%\n%extend expr\n  | NUM { 0 }\n")]
    "`digit` is already defined by the base grammar"
  extErr "a missing base file" [("ext.lig", extHead ++ "%%\n%extend expr\n  | NUM { 0 }\n")]
    "cannot read `base.lig`: no such file"
  extErr "an error in the base is reported in the base file"
    [("base.lig", badOptionGrammar), ("ext.lig", extHead ++ "%%\n%extend expr\n  | NUM { 0 }\n")]
    "base.lig:3:"
  extErr "a cycle of %extends"
    [("base.lig", "%extends \"ext.lig\"\n%%\n%extend expr\n  | NUM { 0 }\n"),
     ("ext.lig", extHead ++ "%%\n%extend expr\n  | NUM { 0 }\n")]
    "`%extends` forms a cycle"

  -- Spans in several files: an item of a base grammar is located in the base file.
  let spanBase := "%tokentype Tok\n%token A B\n%token EOF\n%eof EOF\n%start s\n%%\ns :: Nat\n  | x=t { x }\n  | x=t B { x }\nt :: Nat\n  | A { 1 }\n"
  let spanExt := "%extends \"base.lig\"\n%%\n%extend s\n  | A B B { 2 }\n"
  let d ← fresh [("base.lig", spanBase), ("ext.lig", spanExt)]
  let r ← run d ["ext.lig"]
  check "a conflict whose production is in the base is reported at the base file and line"
    (r.code == 2 && contains r.err "base.lig:11:5: shift/reduce conflict on B") r.err
  let p ← IO.FS.readFile (d / "ExtParser.lean")
  check "an action of the base is commented with the base file and its line"
    (contains p "/- base.lig:8 -/" && contains p "/- base.lig:11 -/") p
  check "an action of the extension is commented with the extension file and its line"
    (contains p "/- ext.lig:4 -/") p
  -- A chain: the item of the first base is located in the first base.
  let d ← fresh [("base.lig", spanBase), ("mid.lig", "%extends \"base.lig\"\n%%\n%extend s\n  | A B B { 2 }\n"),
    ("top.lig", "%extends \"mid.lig\"\n%token C\n%%\n%extend s\n  | C { 3 }\n")]
  let r ← run d ["top.lig"]
  check "a chain locates each item in the file that has it"
    (contains r.err "base.lig:11:5: shift/reduce conflict on B") r.err
  let p ← IO.FS.readFile (d / "TopParser.lean")
  check "the comments of a chain name base, middle and top files"
    (contains p "/- base.lig:8 -/" && contains p "/- mid.lig:4 -/" && contains p "/- top.lig:5 -/") p

  IO.FS.removeDirAll tmp
  let n ← failed.get
  if n == 0 then
    IO.println "cli test: all checks passed"
    return 0
  else
    IO.eprintln s!"cli test FAILED: {n} check(s)"
    return 1
