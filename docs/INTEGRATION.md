# Integrating LeanParserGenerator into an existing repository

This guide assumes an existing Lake package named `MyProject`. The generated
**parser** is the module application code calls; the paired **dependent
specification module** contains validation, refinement, and parser-facing proof
corollaries.

## 1. Add the dependency

For local development, with a clone of `cedar-policy/lean-parser-generator` next to the
package:

```lean
-- lakefile.lean
import Lake
open Lake DSL

package MyProject where

require LeanParserGenerator from "../lean-parser-generator"
```

For a Git dependency, pin an immutable revision rather than relying on a moving
branch:

```lean
require LeanParserGenerator from git "https://github.com/cedar-policy/lean-parser-generator" @ "<commit-hash>"
```

Use the same Lean toolchain as LeanParserGenerator, then run `lake update`.

## 2. Define the AST

The AST is an ordinary handwritten Lean definition. For example,
`MyProject/ExprAst.lean`:

```lean
module

@[expose] public section

namespace MyProject

inductive Expr where
  | number : Nat → Expr
  | add : Expr → Expr → Expr
  deriving Repr, BEq

end MyProject
```

Generated modules use Lean's module system, so every module they import must
itself be a `module`. That is why the file starts with `module` and exposes its
declarations with `@[expose] public section`. The token type is generated from
the `%token` declarations (§3), unless you hand-write the lexer. In that case you
also write the token type in this module, for example:

```lean
inductive Tok where
  | NUM : Nat → Tok
  | PLUS
  | EOF
  deriving Repr, BEq, Inhabited
```

Its constructor names and payload types must agree with the `.lig` `%token`
declarations, and the EOF constructor must agree with `%eof`. Declare every
constructor of the token type with `%token`, including those no production uses.
Without a `%lexer` block the generator cannot know which constructors your lexer
emits, so it gives no warning for a declared token that no production refers to.
A symbol in a production that is neither a declared token nor a nonterminal is still
an error.

## 3. Choose a lexer regime

There are two regimes.

**Generated (recommended).** Put a `%lexer { … }` block in the `.lig` (§4). The
generator emits the token type and the tokenizer into `ExprLexer.lean`, and the
parser modules import it. You write no token type and no lexer by hand.

**Hand-written.** Omit the `%lexer` block. Then you hand-write the token type
(next to the AST) and a lexer — any ordinary Lean function producing the
token list the parser consumes — and `%header` imports them. Use this when the
token stream comes from an existing lexer or a non-regular tokenizer.

The examples below use the generated regime.

## 4. Define the `.lig` grammar

Create `grammar/Expr.lig`:

```text
%header {
import MyProject.ExprAst
open MyProject
}
%tokentype Tok
%token <Nat> NUM
%token PLUS
%token EOF
%eof EOF
%lexer {
  let digit = ['0'-'9']
  | digit+ as s          => { Tok.NUM s.toNat! }
  | "+"                  => { Tok.PLUS }
  | (' ' | '\t' | '\n')+ => skip
  eof => { Tok.EOF }
}
%start expr
%%
expr :: Expr
  | lhs=expr PLUS rhs=atom { Expr.add lhs rhs }
  | value=atom             { value }
atom :: Expr
  | value=NUM              { Expr.number value }
```

`%header` is copied into every generated module (parser backends and the lexer). It
must import every type and declaration used by token payloads, nonterminal types,
and semantic actions. Do not define types or functions in it: generated modules are Lean `module`s,
so a declaration in `%header` is private to each of them, and the actions fail with
`Unknown identifier`. Put them in a separate `module` file that `%header` imports. `%lexerheader { … }` (optional) is copied only into the lexer
module — put lexer-only helpers (keyword folding, string stripping) there. The
`%token` declarations are the single source of truth for the token type: the
generated `ExprLexer` module defines `inductive Tok` from them. Bindings such as
`lhs=expr` become Lean variables in the action.

## 5. Generate and import the modules

Generate the lexer and both parser backends together so they share one prepared
grammar and table set. With just the `.lig` as argument, the CLI infers every
output from its stem and writes the modules next to it. Put the `.lig` where you want
the generated modules and set `%option module_prefix` to their dotted prefix:

```text
%option module_prefix MyProject.Generated
```

with `grammar/Expr.lig` moved to `MyProject/Generated/Expr.lig`, then:

```sh
lake exe leanparsergenerator MyProject/Generated/Expr.lig
```

This writes `MyProject/Generated/ExprVerified.lean`, `ExprParser.lean`, and
`ExprLexer.lean` (the `%lexer` block owns the token type; the parser modules
import it as `MyProject.Generated.ExprLexer`). The base
name is the `.lig` stem, so name the file in the CamelCase you want for the modules.

Alternatively, when the generated files must live apart from the `.lig`, name the
output directory and the module prefix on the command line. Both override the
`.lig`'s location and `%option module_prefix`:

```sh
lake exe leanparsergenerator \
  --out-dir MyProject/Generated \
  --module-prefix MyProject.Generated \
  grammar/Expr.lig
```

Lake reads the module `MyProject.Generated.ExprParser` from
`MyProject/Generated/ExprParser.lean` under the package's source root, so the output
directory must end in the module prefix written as a path. The generator checks the
paths it writes. When one does not end in its module name as a path (for example
`--out-dir . --module-prefix J` writes `./ExprParser.lean` for `J.ExprParser`), it
prints one warning to stderr that names the path Lake expects and says how many other
files of the run are affected. The exit code stays 0. Fix it by moving the files or by
changing `--out-dir` or the prefix. Ignore the warning when the package sets `srcDir`
or `roots` so that the source root is not where the written path suggests (a path such
as `src/MyProject/Generated/ExprParser.lean` already matches), or when you copy the
files later.

This writes the same three modules into `MyProject/Generated/`. Run
`leanparsergenerator --help` for the other flags: `--only` limits the output to some
of the modules, and `--rust-out` writes the Rust parser. The exit code is 0 on
success, 1 on any error, and 2 when Pager reports LR(1) conflicts (the files are
still written). Generated files should not be edited manually.

Application code (here `MyProject/App.lean`, the `App` root of the Lake target in
§7) normally imports the lexer and parser only:

```lean
import MyProject.Generated.ExprLexer
import MyProject.Generated.ExprParser

namespace MyProject

def parseExpr (source : String) : Except Lexer.LexError (Option Expr) := do
  let tokens ← ExprLexer.tokenize source
  pure (ExprParser.parse tokens)

end MyProject
```

`parse` returns `none` both for a rejected input and for an input that needs more
fuel than the default allows. Use `ExprParser.diagnose` to tell them apart, and
see the "Fuel" section of the README for how large an input the default
accepts and how to size `logNSteps`. `ExprParser.run` is internal: its result
carries the parser's internal value type.

## 6. Use the generated guarantees

Import the paired specification module in proof-oriented code:

```lean
import MyProject.Generated.ExprVerified
```

It exports theorems stated about `ExprParser` (the ones about `run` are about the
internal function that `parse` is built on):

- `parser_sound`: a successful `ExprParser.parse` result has a `ParserStartTree`
  over a prefix of the EOF-padded input, with the returned semantics;
- `parser_err_free`: `ExprParser.run` satisfies `Runtime.Exec.ResultErrFree`;
- `parser_ne_err`: `ExprParser.run` cannot equal `.err message`;
- `parser_complete`: a supplied `ParserStartTree` is accepted whenever
  `Grammar.ptSize tree ≤ 2 ^ logNSteps`;
- `parser_unambiguous`: two start parse trees for one token word have equal
  spans and semantics;
- `parse_eq_dependent`: the parser equals the dependent specification parser at
  matching logarithmic fuel.

`ParserStartTree` is rooted at the augmented start symbol `S'`; its token word
therefore includes the grammar's EOF token. Most callers use `parser_sound` and
never construct this dependent tree explicitly.

## 7. Automate generation with Lake

The following target was built with Lake 5.0.0 and Lean 4.36.0. It builds the
generator, compares the modification times of the grammar, the generator and the
outputs, and regenerates the modules before the library jobs that depend on them:

```lean
import Lake
open Lake DSL

package MyProject where

require LeanParserGenerator from "../lean-parser-generator"

target generatedExprParser (pkg : NPackage __name__) : Unit := do
  let some generator ← findLeanExe? `leanparsergenerator
    | error "LeanParserGenerator executable target not found"
  let exeJob ← generator.fetch
  exeJob.bindM fun exeFile => do
    Job.async do
      let ligPath := pkg.dir / "grammar/Expr.lig"
      let verifiedPath := pkg.dir / "MyProject/Generated/ExprVerified.lean"
      let parserPath := pkg.dir / "MyProject/Generated/ExprParser.lean"
      let lexerPath := pkg.dir / "MyProject/Generated/ExprLexer.lean"

      if let some outputDir := verifiedPath.parent then
        IO.FS.createDirAll outputDir

      let regenerate ← do
        if !(← System.FilePath.pathExists verifiedPath) ||
            !(← System.FilePath.pathExists parserPath) ||
            !(← System.FilePath.pathExists lexerPath) then
          pure true
        else
          let inputTime := (← ligPath.metadata).modified
          let generatorTime := (← exeFile.metadata).modified
          let verifiedTime := (← verifiedPath.metadata).modified
          let parserTime := (← parserPath.metadata).modified
          let lexerTime := (← lexerPath.metadata).modified
          pure (verifiedTime < inputTime || verifiedTime < generatorTime ||
            parserTime < inputTime || parserTime < generatorTime ||
            lexerTime < inputTime || lexerTime < generatorTime)

      if regenerate then
        -- The outputs live in `MyProject/Generated/`, apart from the `.lig` in
        -- `grammar/`. If instead the `.lig` sits with its outputs and carries
        -- `%option module_prefix MyProject.Generated`, this is just
        -- `args := #[ligPath.toString]`.
        let output ← IO.Process.output {
          cmd := exeFile.toString
          args := #["--out-dir", "MyProject/Generated",
            "--module-prefix", "MyProject.Generated", ligPath.toString]
          cwd := pkg.dir }
        if output.exitCode != 0 then
          error s!"parser generation failed:\n{output.stderr}"
        IO.print output.stdout
        -- Warnings (unused tokens, dead lexer rules, ignored options) go to stderr.
        unless output.stderr.isEmpty do IO.eprint output.stderr

@[default_target]
lean_lib MyProject where
  roots := #[`MyProject.ExprAst, `MyProject.Generated.ExprLexer,
    `MyProject.Generated.ExprParser,
    `MyProject.App]
  needs := #[generatedExprParser]

-- The dependent-specification module carries the expensive `native_decide`
-- certificates. Keep it OFF the default path in its own non-default library so a
-- plain `lake build` does not re-check the proofs, and so Lake caches each
-- certificate to `.olean` — an unchanged `lake build MyProjectVerified` is then a
-- trace no-op instead of a full re-check. For Cedar the difference is about 20 s
-- cold against 1 s cached; this repository's `VerifiedMid`/`VerifiedHeavy` targets
-- are the same pattern (DESIGN §10, §14).
lean_lib MyProjectVerified where
  roots := #[`MyProject.ExprAst, `MyProject.Generated.ExprLexer,
    `MyProject.Generated.ExprParser,
    `MyProject.Generated.ExprVerified]
  needs := #[generatedExprParser]
```

Build the executable parser with `lake build` (fast, on the default path) and
re-check the proofs with `lake build MyProjectVerified` (cached).

Run the proof check separately from the general build, for example as a CI job
that runs when the `.lig` file or the generator version changes, and before a
release. Checking `ExprVerified` from scratch takes tens of seconds for a
Cedar-sized grammar. DESIGN §10 measures about 20 s for Cedar and about 30 s for
C99 on a 32-core machine, down from about 4 min and 18 min before the
optimizations it describes. The parser does not import `ExprVerified`, so the
default build succeeds with or without it. This also means that the default build
does not show that the proofs hold. Only the separate job does.

### First build and CI

Lake discovers Lean modules before it runs library jobs. If the generated files
are committed, which is useful for review, plain `lake build` is enough and the
target refreshes stale outputs.

If generated files are not committed, bootstrap them before the first module
discovery:

```sh
lake build generatedExprParser
lake build
```

Use the same two commands in a clean CI checkout, and also after moving the
`LeanParserGenerator` dependency to a new revision, even when the generated files are
committed. Lake reads the source and imports of each module before the
`generatedExprParser` job rewrites them. If the new generator emits modules that import
a runtime module the old ones did not, a single `lake build` fails with a missing
`.olean`, and a module whose content changed can be left unchecked until the next
build. Building the generation target first avoids both. Later `lake build` calls
regenerate the modules whenever the `.lig` file or the generator executable is
newer. Exit code `2` means that Pager reported LR(1) conflicts after writing the
outputs. The example treats it as a build failure, so a conflicted parser is never
compiled. Any other nonzero exit code also fails the build before stale parser
code is compiled.

For several grammars, put their paths/module names in an array and run the same
mtime-and-process block for each entry, as demonstrated by this repository's
`parsers` target.

## 8. Linking the Lean static libraries (FFI)

A Lake build of a downstream package builds only the modules it imports, so an
application that imports `MyProject.Generated.ExprParser` already pulls just the
`LeanParserGenerator.Runtime.*` and `LeanParserGenerator.Lexer.*` closure, not
the generator.

The one case that needs care is linking the Lean static archives into a native
(e.g. Rust FFI) build by naming targets explicitly. The package exposes two
libraries:

- `LeanParserGeneratorRuntime` — only `Runtime.*` and `Lexer.*`, the code a
  generated parser and lexer call at run time. This is what to link.
- `LeanParserGenerator` — the whole package, including the generator frontend,
  Pager construction, emit, LSP, and the bootstrap
  `Frontend.Generated.LigVerified`. A generated parser never calls any of it.

Link the runtime library:

```sh
lake build MyProject:static LeanParserGeneratorRuntime:static
```

`LeanParserGeneratorRuntime:static` produces
`libLeanParserGenerator_LeanParserGeneratorRuntime.a`, which contains only the
runtime and lexer objects. Naming `LeanParserGenerator:static` instead compiles
the entire generator to native code and archives the generator-only modules,
which the parser does not use. Generating the parser still needs the full
package, but that is the `leanparsergenerator` executable, which a separate Lake
target fetches (section 7) — not the link step.
