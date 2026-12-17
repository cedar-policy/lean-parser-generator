# Extending a grammar

A `.lig` file can add to the grammar of another `.lig` file. This is the Menhir idea of splitting a grammar over files that are joined before any analysis (Menhir manual, section 5.1), with one base and additive changes only. The merge is done on the parsed `Surface`, before macro expansion. Macros, the Pager construction, the emitters and the proofs see one ordinary grammar, so the merged grammar is verified exactly like a grammar written in one file.

The use case is a language that extends another one, such as `test/cedarext/ext.lig`, which extends the Cedar grammar `test/cedarext/cedar.lig` with raw-text macro definitions and a `temporal { … }` marker.

## Syntax

```
%extends "cedar.lig"            -- the base file, relative to this file

%option module_prefix cedarext  -- options are not inherited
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

## Limits of this version

- Spans are single-file. The spans of the base are cleared and the merged grammar has the extension file as its origin. Diagnostics and `/- file:line -/` comments for base items therefore have no position. The language server checks only the syntax of a file with `%extends`.
- Lean backend only. `%option gen_rust` and the Rust-only syntax of the base are not tested with `%extends`.
- `%option roundtrip_lexer` supports one mode only, so an extension that adds modes cannot use it.
- There is no `-I` search path. A path in `%extends` is relative to its file.
- The proof that the merged grammar accepts every word of the base grammar is not part of this. A library lemma for it would state that the productions of the base are a subset of the merged ones with the same tokens and nonterminals, and that the start symbol is unchanged. It would then need a language-inclusion theorem for LR(1) grammars under adding productions, which does not hold in general, because new productions can add conflicts and a replaced `%start` changes the language. For the additive case with the same start symbol, every derivation of the base is a derivation of the merged grammar. The lexer needs a separate statement: the extension rules must not change the tokens of any input that the base lexer accepts.
