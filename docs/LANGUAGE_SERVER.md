# `.lig` Language Server

`lig-language-server` is a small [Language Server Protocol](https://microsoft.github.io/language-server-protocol/)
server that provides live diagnostics for `.lig` grammar files. It uses the same
frontend parser and Pager construction as the generator, so it reports the errors
that make the generator fail, and it also reports warnings.

## Building

```sh
lake build lig-language-server
```

The executable is produced at `.lake/build/bin/lig-language-server`. It speaks
LSP over **stdio** (standard `Content-Length`-framed JSON-RPC).

## What it checks

The analysis lives in `LeanParserGenerator/Frontend/Diagnostics.lean`
(`Frontend.collectDiagnostics : String → Array LigDiagnostic`) and is a pure
function of the document text. It reports:

| Severity | Diagnostic |
|---|---|
| error | scanner / parser errors (placed at the `at byte N` offset) |
| error | a symbol in a production that is neither a declared token nor a nonterminal |
| error | the start symbol is not a rule head |
| error | the `%eof` token used inside a production |
| error | a binder name used twice in one alternative |
| error | a lexer rule whose pattern matches no string |
| error | a `%token` declared more than once |
| error | a name in `%unused_token` that is not a declared token |
| error | a nonterminal given two different result types |
| error | a macro with the wrong number of arguments, an unknown macro, or an undeclared macro argument |
| warning | a lexer rule that matches the empty string, or only the empty string |
| warning | a lexer rule that can never win (shadowed by an earlier rule) |
| warning | LR(1) (Pager) conflicts in the constructed automaton, at the production the tables do not use |
| warning | a token or nonterminal that no production uses, except the tokens named by `%unused_token` |
| warning | a token named by `%unused_token` that a production uses |
| warning | `%option parseStr` or `roundtrip_lexer` without a `%lexer` block |

The checks of the messages file named by `%option messages` read that file and run the
parser on its sentences, so they are reported by the CLI when it generates the parsers,
not by the language server (`docs/ERROR_MESSAGES.md`).

Each diagnostic carries a precise source range: byte offsets from the `Surface`
spans the frontend already threads through, converted to LSP line/character
positions (UTF-16 code units) by `Frontend.byteToLineCol`.

## Protocol support

Document synchronization is **full** (`TextDocumentSyncKind.Full`).

| Message | Behavior |
|---|---|
| `initialize` | advertises full text sync + open/close, returns `serverInfo` |
| `initialized` | ignored |
| `textDocument/didOpen` | stores the document and publishes diagnostics |
| `textDocument/didChange` | updates the document and re-publishes diagnostics |
| `textDocument/didClose` | drops the document and clears its diagnostics |
| `shutdown` / `exit` | orderly shutdown (exit code 0 after a `shutdown`) |
| any other request | replies `methodNotFound` so clients never hang |

## Editor configuration (example)

Any LSP client can launch the server. For a Neovim client you might register a
server whose command is the built binary and whose `filetypes` include `lig`.
For VS Code, the extension in [`editors/vscode`](../editors/vscode/README.md) runs the
server and adds syntax highlighting.

## Tests

- `lake build LspDiagnosticsTest` — compiles `test/lsp/DiagnosticsTest.lean`,
  whose `#guard`s exercise the engine (position conversion, offset extraction,
  and every diagnostic category).
- `python3 test/lsp_driver.py` — an end-to-end stdio session that runs
  `initialize`, `didOpen` (bad grammar), `didChange` (fixed grammar),
  `shutdown`, and `exit`, printing the framed responses and published
  diagnostics.
