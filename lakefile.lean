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

import Lake
open Lake DSL

/-- Package-wide linter configuration.

`linter.unusedVariables` flags dead binders across the package.
`warn.classDefReducibility` is disabled because alphabet instances intentionally
expose semireducible class-field projections.

The `weak.` prefix is required because linter options are registered after Lake
startup. -/
package «LeanParserGenerator» where
  -- Keep equal to `toolVersion` in LeanParserGenerator/Version.lean (`cli-test` checks it).
  version := v!"0.2.0"
  description := "A generator of validated LR(1) parsers in Lean"
  keywords := #["parser", "parser-generator", "lr1", "verification"]
  homepage := "https://github.com/cedar-policy/lean-parser-generator"
  license := "Apache-2.0"
  licenseFiles := #["LICENSE", "NOTICE"]
  leanOptions := #[
    ⟨`weak.linter.unusedVariables, true⟩,
    ⟨`weak.warn.classDefReducibility, false⟩
  ]

/-- The runtime that generated parsers and lexers import and link against. It
    holds only `LeanParserGenerator.Runtime.*` and `LeanParserGenerator.Lexer.*`,
    none of the generator (frontend, Pager construction, emit, LSP, bootstrap).

    A downstream that only runs a generated parser should build and link this
    library, not `LeanParserGenerator`. Linking `LeanParserGenerator:static`
    compiles the whole generator to native code, including the bootstrap
    `Frontend.Generated.LigVerified`, which a generated parser never calls. -/
@[default_target]
lean_lib «LeanParserGeneratorRuntime» where
  globs := #[.one `LeanParserGenerator.Runtime,
    .submodules `LeanParserGenerator.Runtime,
    .submodules `LeanParserGenerator.Lexer]

/-- The whole package: the runtime above plus the generator itself (frontend,
    construction, emit, LSP, bootstrap). `import LeanParserGenerator` and the
    `leanparsergenerator` executable pull this. -/
@[default_target]
lean_lib «LeanParserGenerator» where
  globs := #[.one `LeanParserGenerator, .submodules `LeanParserGenerator]

@[default_target]
lean_exe «leanparsergenerator» where
  root := `Main
  -- The interpreter is required for our code generation.
  supportInterpreter := true


/-- Describes the targets of code generation (testing our generator itself). -/
structure GenTarget where
  /-- The `.lig` input file, relative to the package directory. -/
  lig : String
  /-- The generated files this target produces, relative to the package directory,
      used only for the staleness (mtime) check. Their names are what the CLI
      infers from `lig` and the grammar's `%option`s. -/
  outputs : Array String
  /-- When set, the CLI arguments to pass instead of the single `lig` argument.
      Used for the bootstrap, whose outputs live in a `Generated/` directory under a
      dotted module prefix that cannot be recovered by path inference. -/
  explicitArgs : Option (Array String) := none
  /-- Further input files, relative to the package directory, that the generator reads
      (the messages file named by `%option messages`). An output older than one of them
      is stale. -/
  inputs : Array String := #[]

/-- Committed generated outputs. Each grammar produces two backends;
    output names and modules are inferred from the `.lig` stem and its `%option`s
    (`module_prefix`, `roundtrip_lexer`), so a normal target is just the input. -/
def genTargets : Array GenTarget := #[
  -- The parser generator bootstraps itself by generating the parser for `.lig` files.
  -- Regenerating this needs a working generator; the committed `LigParser`/`LigVerified` keep a
  -- clean checkout building without bootstrapping. Its outputs live in
  -- `Generated/` under a dotted module prefix, so it passes `--out-dir` and `--module-prefix`.
  { lig := "LeanParserGenerator/Frontend/lig.lig"
    outputs := #["LeanParserGenerator/Frontend/Generated/LigVerified.lean",
      "LeanParserGenerator/Frontend/Generated/LigParser.lean"]
    explicitArgs := some #["--out-dir", "LeanParserGenerator/Frontend/Generated",
      "--module-prefix", "LeanParserGenerator.Frontend.Generated",
      "LeanParserGenerator/Frontend/lig.lig"] },
  -- Below are examples for testing.
  -- LIG
  { lig := "test/calc/calc.lig"
    outputs := #["test/calc/CalcVerified.lean", "test/calc/CalcParser.lean",
      "test/calc/CalcLexer.lean", "test/calc/CalcLexerRoundtrip.lean",
      "test/calc/CalcParserRoundtrip.lean"] },
  -- IMP
  { lig := "test/imp/imp.lig"
    outputs := #["test/imp/ImpVerified.lean", "test/imp/ImpParser.lean",
      "test/imp/ImpParserRoundtrip.lean"] },
  -- Cedar policies
  { lig := "test/cedar/cedar.lig"
    outputs := #["test/cedar/CedarVerified.lean", "test/cedar/CedarParser.lean",
      "test/cedar/CedarLexer.lean", "test/cedar/CedarLexerRoundtrip.lean",
      "test/cedar/CedarParserRoundtrip.lean", "test/cedar/rust/src/generated.rs"]
    inputs := #["test/cedar/cedar.messages"] },
  -- Cedar schema
  { lig := "test/cedarschema/CedarSchema.lig"
    outputs := #["test/cedarschema/CedarSchemaVerified.lean",
      "test/cedarschema/CedarSchemaParser.lean", "test/cedarschema/CedarSchemaLexer.lean",
      "test/cedarschema/CedarSchemaLexerRoundtrip.lean",
      "test/cedarschema/CedarSchemaParserRoundtrip.lean"]
    inputs := #["test/cedarschema/CedarSchema.messages"] },
  -- Cedar entities
  { lig := "test/cedarentities/CedarEntities.lig"
    outputs := #["test/cedarentities/CedarEntitiesVerified.lean",
      "test/cedarentities/CedarEntitiesParser.lean",
      "test/cedarentities/CedarEntitiesLexer.lean",
      "test/cedarentities/CedarEntitiesLexerRoundtrip.lean"]
    inputs := #["test/cedarentities/CedarEntities.messages"] },
  { lig := "test/rustactions/rustactions.lig"
    outputs := #["test/rustactions/RustactionsVerified.lean", "test/rustactions/RustactionsParser.lean",
      "test/rustactions/RustactionsLexer.lean", "test/rustactions/rust/src/generated.rs"] },
  { lig := "test/spanuse/SpanUse.lig"
    outputs := #["test/spanuse/SpanUseVerified.lean", "test/spanuse/SpanUseParser.lean",
      "test/spanuse/SpanUseLexer.lean", "test/spanuse/SpanUseLexerRoundtrip.lean"] },
  -- Grammar shapes that the generated modules must compile (`EdgeTest`).
  { lig := "test/edge/Edge.lig"
    outputs := #["test/edge/EdgeVerified.lean", "test/edge/EdgeParser.lean",
      "test/edge/EdgeLexer.lean"] },
  { lig := "test/asm/asm.lig"
    outputs := #["test/asm/AsmVerified.lean", "test/asm/AsmParser.lean",
      "test/asm/AsmLexer.lean", "test/asm/rust/src/generated.rs"] }
]

/-- The heaviest fixtures (`c99`) -/
def heavyGenTargets : Array GenTarget := #[
  { lig := "test/c99/c99.lig"
    outputs := #["test/c99/C99Verified.lean", "test/c99/C99Parser.lean"] },
]

/-- Regenerate one grammar (inferring outputs from its `.lig` and `%option`s, or
    using explicit CLI flags for the bootstrap) if any output is stale. -/
def regenSpec (dir : System.FilePath) (exeFile : System.FilePath)
    (spec : GenTarget) : IO Unit := do
  let ligPath := dir / spec.lig
  -- Regenerate when any expected output is missing or older than the input, one of the
  -- further inputs, or the generator executable.
  let mut regenerate := false
  let ligMtime := (← ligPath.metadata).modified
  let exeMtime := (← exeFile.metadata).modified
  let mut inputMtimes := #[ligMtime, exeMtime]
  for inp in spec.inputs do
    inputMtimes := inputMtimes.push (← (dir / inp).metadata).modified
  for out in spec.outputs do
    let outPath := dir / out
    if !(← System.FilePath.pathExists outPath) then
      regenerate := true
    else
      let outMtime := (← outPath.metadata).modified
      if inputMtimes.any (outMtime < ·) then
        regenerate := true
  if regenerate then
    let args := spec.explicitArgs.getD #[spec.lig]
    let output ← IO.Process.output { cmd := exeFile.toString, args := args, cwd := dir }
    if output.exitCode != 0 && output.exitCode != 2 then
      error s!"leanparsergenerator failed on {spec.lig}:\n{output.stderr}"
    else
      IO.print output.stdout
      unless output.stderr.isEmpty do IO.eprint output.stderr

/-- Regenerate every non-heavy grammar. -/
target parsers (pkg : NPackage __name__) : Unit := do
  let exeJob ← «leanparsergenerator».fetch
  exeJob.bindM fun exeFile => do
    Job.async do
      for spec in genTargets do
        regenSpec pkg.dir exeFile spec

/-- Regenerate the heavy fixtures (`c99`); opt-in, not needed by default targets. -/
target heavyParsers (pkg : NPackage __name__) : Unit := do
  let exeJob ← «leanparsergenerator».fetch
  exeJob.bindM fun exeFile => do
    Job.async do
      for spec in heavyGenTargets do
        regenSpec pkg.dir exeFile spec

/-- Executable generated parsers and their hand-written token/AST modules. -/
lean_lib «Generated» where
  srcDir := "test"
  roots := #[`calc.CalcAst, `calc.CalcParser, `calc.CalcLexer, `imp.ImpAst, `imp.ImpParser,
    `cedar.CedarAst, `cedar.CedarLexer, `cedar.CedarParser, `cedar.ErrorDemo,
    `cedarschema.CedarSchemaAst, `cedarschema.CedarSchemaLexer, `cedarschema.CedarSchemaParser,
    `cedarschema.ParserTestCedarSchema,
    `cedarentities.CedarEntitiesAst, `cedarentities.CedarEntitiesLexer, `cedarentities.CedarEntitiesParser,
    `asm.AsmAst, `asm.AsmLexer, `asm.AsmParser, `asm.AsmDump,
  ]
  needs := #[parsers]

@[default_target]
lean_lib «VerifiedSmoke» where
  srcDir := "test"
  roots := #[
    `calc.CalcAst, `calc.CalcLexer, `calc.CalcParser, `calc.CalcVerified,
    `calc.CompletenessValidatorTest, `calc.RefinementTest, `calc.GrammarViewTest,
    `calc.CalcLexerRoundtripSupport, `calc.CalcLexerRoundtrip,
    `calc.CalcUnparse, `calc.CalcParserRoundtrip, `calc.CalcParserRoundtripProof,
    `asm.AsmAst, `asm.AsmLexer, `asm.AsmParser, `asm.AsmVerified,
    -- A grammar whose actions read spans (`w_span`).
    `spanuse.SpanUseLexer, `spanuse.SpanUseParser, `spanuse.SpanUseVerified,
    `spanuse.SpanUseLexerRoundtripSupport, `spanuse.SpanUseLexerRoundtrip,
    -- Function-typed nonterminals, binders that are Lean keywords, no `eof` rule.
    `edge.EdgeLexer, `edge.EdgeParser, `edge.EdgeVerified,
  ]
  needs := #[parsers]

/-- Verified modules and their roundtrip proofs, without the C99 example. -/
lean_lib «VerifiedMid» where
  srcDir := "test"
  roots := #[
    -- Calc
    `calc.CalcAst, `calc.CalcLexer, `calc.CalcParser, `calc.CalcVerified,
    `calc.CalcLexerRoundtripSupport, `calc.CalcLexerRoundtrip,
    `calc.CalcUnparse, `calc.CalcParserRoundtrip, `calc.CalcParserRoundtripProof,
    -- Imp
    `imp.ImpAst, `imp.ImpParser, `imp.ImpVerified, `imp.ImpUnparse,
    `imp.ImpParserRoundtrip, `imp.ImpParserRoundtripProof,
    -- Cedar
    `cedar.CedarAst, `cedar.CedarLexer, `cedar.CedarParser, `cedar.CedarVerified,
    `cedar.CedarLexerRoundtripSupport, `cedar.CedarLexerRoundtrip,
    `cedar.CedarUnparse, `cedar.CedarPrintable,
    `cedar.CedarParserRoundtrip, `cedar.CedarParserRoundtripProof,
    -- Cedar schema
    `cedarschema.CedarSchemaAst, `cedarschema.CedarSchemaLexer,
    `cedarschema.CedarSchemaParser, `cedarschema.CedarSchemaVerified,
    `cedarschema.CedarSchemaLexerRoundtripSupport,
    `cedarschema.CedarSchemaLexerRoundtrip, `cedarschema.CedarSchemaUnparse,
    `cedarschema.CedarSchemaParserRoundtrip,
    -- Cedar entities
    `cedarentities.CedarEntitiesAst, `cedarentities.CedarEntitiesLexer,
    `cedarentities.CedarEntitiesParser, `cedarentities.CedarEntitiesVerified,
    `cedarentities.CedarEntitiesLexerRoundtripSupport,
    `cedarentities.CedarEntitiesLexerRoundtrip,
    -- Rust actions (the Lean side)
    `rustactions.RustactionsAst, `rustactions.RustactionsLexer,
    `rustactions.RustactionsParser, `rustactions.RustactionsVerified,
  ]
  needs := #[parsers]

/-- The heaviest verified fixtures (`c99` only currently) -/
lean_lib «VerifiedHeavy» where
  srcDir := "test"
  roots := #[
    `c99.C99Ast, `c99.C99Parser, `c99.C99Verified,
  ]
  needs := #[heavyParsers]

/-- The `rustactions` fixture (Rust actions, `!!rust{…}`): its Lean AST and the generated Lean
    lexer and parser, so that the Lean side of the grammar is compiled. The Rust side is
    `test/rustactions/rust`, built in CI. -/
@[default_target]
lean_lib «RustActions» where
  srcDir := "test"
  roots := #[`rustactions.RustactionsAst, `rustactions.RustactionsLexer, `rustactions.RustactionsParser]
  needs := #[parsers]

/-- The `asm` fixture (long unterminated lists, Lean and Rust backends): its Lean AST, the
    generated Lean lexer and parser, and the text dump. The Rust side is `test/asm/rust`. -/
@[default_target]
lean_lib «Asm» where
  srcDir := "test"
  roots := #[`asm.AsmAst, `asm.AsmLexer, `asm.AsmParser, `asm.AsmDump]
  needs := #[parsers]

/-- `asm` smoke test (`--dump`) and throughput benchmark -/
lean_exe «asm-bench» where
  srcDir := "test"
  root := `asm.AsmBench
  needs := #[parsers]

/-- Throughput benchmark exe -/
lean_exe «cedar-bench» where
  srcDir := "test"
  root := `cedar.CedarBench
  needs := #[parsers]

/-- Prints the syntax-error messages of the Cedar parser for the policies in
    `test/cedar/errors`, or checks them against `messages.expected` (`--check`). -/
lean_exe «cedar-error-demo» where
  srcDir := "test"
  root := `cedar.CedarErrorDemo
  needs := #[parsers]

/-- Prints the syntax-error messages of the Cedar schema parser for the schemas in
    `test/cedarschema/errors`, or checks them against `messages.expected` (`--check`). -/
lean_exe «cedarschema-error-demo» where
  srcDir := "test"
  root := `cedarschema.CedarSchemaErrorDemo
  needs := #[parsers]

/-- Prints the syntax-error messages of the Cedar entities parser for the entity files in
    `test/cedarentities/errors`, or checks them against `messages.expected` (`--check`). -/
lean_exe «cedarentities-error-demo» where
  srcDir := "test"
  root := `cedarentities.CedarEntitiesErrorDemo
  needs := #[parsers]

/-- Cedar entities corpus test -/
lean_exe «cedarentities-corpus-test» where
  srcDir := "test"
  root := `cedarentities.CorpusTest
  needs := #[parsers]

lean_exe «lig-bootstrap-test» where
  srcDir := "test"
  root := `lig.BootstrapAgreementTest

/-- Checks that both `.lig` parsers handle every `%option` in `optionSpecs` the same
    way, and that the README and the VS Code grammar name each one. Run from the
    repository root. -/
lean_exe «lig-option-test» where
  srcDir := "test"
  root := `lig.OptionTest

/-- Runs the `leanparsergenerator` binary on bad and good command lines and checks the
    exit codes, messages, and files written. Run from the repository root, after
    building `leanparsergenerator`. -/
lean_exe «cli-test» where
  srcDir := "test"
  root := `cli.CliTest

/-- End-to-end functional parser tests (calc, imp, cedar, spanuse, rustactions) and the error-state
    enumerator test. No verified modules; kept out of the heavy path. Builds the
    `#guard`/`native_decide` checks. -/
lean_lib «ParserTests» where
  srcDir := "test"
  roots := #[`calc.CalcAst, `calc.CalcLexer, `calc.CalcParser, `calc.ParserTestCalc,
    `calc.PositionTest, `calc.ErrorMessageTest, `calc.MessagesFileTest,
    `cedar.CedarAst, `cedar.CedarLexer, `cedar.CedarParser, `cedar.ParserTestCedar, `cedar.LexErrorTest,
    `cedar.MessageKeyTest, `cedarschema.MessageKeyTest, `cedarentities.MessageKeyTest,
    `spanuse.SpanUseLexer, `spanuse.SpanUseParser, `spanuse.SpanUseTest,
    `edge.EdgeLexer, `edge.EdgeParser, `edge.EdgeVerified, `edge.EdgeTest,
    `imp.ImpAst, `imp.ImpParser, `imp.ParserTestImp,
    `rustactions.RustactionsAst, `rustactions.RustactionsLexer, `rustactions.RustactionsParser,
    `rustactions.RustactionsSpanTest]
  needs := #[parsers]

/-- LSP / Language server targets -/

@[default_target]
lean_exe «lig-language-server» where
  root := `LeanParserGenerator.LSP.Main

@[default_target]
lean_lib «LspDiagnosticsTest» where
  srcDir := "test"
  roots := #[`lsp.DiagnosticsTest]
