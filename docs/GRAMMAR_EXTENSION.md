# Extending a grammar

A `.lig` file can add to the grammar of another `.lig` file. This is the Menhir idea of splitting a grammar over files that are joined before any analysis (Menhir manual, section 5.1), with one base and additive changes only. The merge is done on the parsed `Surface`, before macro expansion. Macros, the Pager construction, the emitters and the proofs see one ordinary grammar, so the merged grammar is verified exactly like a grammar written in one file.

The use case is a language that extends another one. `test/dogwood/dogwood.lig` extends the Cedar grammar `test/cedar/cedar.lig`, which it reads unchanged, with raw-text `def` declarations, `temporal { … }` blocks and a `guardrails` tag. The base AST has to leave room for the extension's values, because a Lean `inductive` cannot be extended afterwards. `test/cedar/CedarAst.lean` has two constructors for this, `Primary.ext` and `Policy.macroDef`, which the Cedar grammar never produces. `lake exe dogwood-samples` parses the samples of `test/dogwood/samples` and checks that a Cedar policy gets the same syntax tree from the extension as from the Cedar parser.

## Syntax

```
%extends "cedar.lig"            -- the base file, relative to this file

%option module_prefix dogwood   -- options are not inherited
%token <String> RAW_CHUNK       -- new tokens only
%lexer extend {                 -- same syntax as `%lexer { … }`
  rule main {                   -- rules of the mode `main` go before those of the base
    | "temporal" ws* "{" => { Tok.TEMPORAL_OPEN } enter raw
  }
  rule raw { … }                -- a new mode
}
%%
%extend cond                    -- more alternatives for a rule of the base
  | kind=any_ident TEMPORAL_OPEN body=raw_items RAW_RBRACE { … }
raw_items :: String             -- a new rule: the usual syntax
  | { "" }
```

`%extends` takes one base, and the base can extend another file (a chain). Two independent extensions cannot be combined. The base is read relative to the directory of the extending file. A cycle is an error.

## The merge

- Tokens: the tokens of the base, then the new ones, and the `%eof` token last. A name that is already declared is an error.
- Rules: each rule of the base keeps its alternatives and gets those of `%extend N` after them. New rules come after the rules of the base. A new rule with the name of a rule of the base is an error (write `%extend`), and so is `%extend` of a name that the base does not define.
- `%eof` is the base's, and giving one in the extension is an error. `%tokentype` is the base's, and giving a different one is an error. `%start` in the extension replaces the base's. The start rule of the base is then not reported as an unused nonterminal.
- `%header`: the `import` lines of both, base first without repeats, at the top, then the other lines of the base and of the extension. `%lexerheader`: the base's followed by the extension's.
- `%lexer extend` needs a base with a `%lexer` block, and a file with `%extends` cannot have a plain `%lexer` block. The block is scanned with the `let`s of the base in scope, and it cannot define a `let` name that the base defines. In a mode that both define, the rules of the extension come first, so they win a tie of the longest match. Modes that are new are added after the modes of the base. The unnamed mode of a flat rule list is called `main`. At most one of the two lexers has an `eof` rule.
- `%option` is not inherited. The options of the extension file apply to the merged grammar.
- Generated modules are named after the extension file (`ext.lig` gives `ExtParser`), and the base file generates nothing.

`leanparsergenerator --print-grammar bnf ext.lig` prints the merged grammar.

## Where an item is reported

A position in a merged grammar names the file that has the item. An LR(1) conflict, a diagnostic and a macro expansion error print `file:line:col` with the path of the base file for a production of the base, and the generated modules put `/- file:line -/` before each action with the file of that action. The file that was given to the generator is named as it was given, and the base files by their paths relative to the working directory when they are under it.

Internally the spans of a grammar are offsets in one byte space that its files share. The extension keeps the offsets of its own text, and `extendSurface` moves the base past the end of that text. `Surface.originAt?` finds the file of an offset, and `Surface.locate?` gives the file and the offset in it.

The language server checks the merged grammar too (`docs/LANGUAGE_SERVER.md`). It shows a diagnostic about a base item on the `%extends` line of the open document.

## Limits of this version

- Lean backend only. `%option gen_rust` and the Rust-only syntax of the base are not tested with `%extends`.
- `%option roundtrip_lexer` supports one mode only, so an extension that adds modes cannot use it.
- There is no `-I` search path. A path in `%extends` is relative to its file.
- The proof that the merged grammar accepts every word of the base grammar is not part of this. A library lemma for it would state that the productions of the base are a subset of the merged ones with the same tokens and nonterminals, and that the start symbol is unchanged. It would then need a language-inclusion theorem for LR(1) grammars under adding productions, which does not hold in general, because new productions can add conflicts and a replaced `%start` changes the language. For the additive case with the same start symbol, every derivation of the base is a derivation of the merged grammar. The lexer needs a separate statement: the extension rules must not change the tokens of any input that the base lexer accepts.
