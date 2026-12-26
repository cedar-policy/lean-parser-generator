# Syntax errors in Cedar policies

This directory holds Cedar policies with one mistake each, almost all of them syntax or
lexical errors, and the messages that the parser generated from `test/cedar/cedar.lig`
gives for them. The messages come from `test/cedar/cedar.messages`, which `cedar.lig` names
with `%option messages cedar.messages` and which the generator compiles into `test/cedar/CedarParser.lean` and
`test/cedar/rust/src/generated.rs`. The format of that file and the API are described in
[docs/ERROR_MESSAGES.md](../../../docs/ERROR_MESSAGES.md).

`messages.expected` is the output of the Lean demonstration on this directory: for every
`.cedar` file in name order, a line `== NAME ==` and the message, or `ok` when the file
parses. The Lean and the Rust demonstrations print the same text, and both are checked
against `messages.expected`:

```sh
# Lean: print the messages, or compare them with messages.expected (exit code 1 on a difference)
lake exe cedar-error-demo test/cedar/errors
lake exe cedar-error-demo --check test/cedar/errors/messages.expected test/cedar/errors

# Rust: print the messages, or compare them with messages.expected
(cd test/cedar/rust && cargo run --release --bin error_demo ../errors)
(cd test/cedar/rust && cargo test --release --test error_messages)
```

After a change to `cedar.lig` or `cedar.messages`, run `lake build parsers`, then
`lake exe cedar-error-demo test/cedar/errors > test/cedar/errors/messages.expected` and
review the difference.

Two of the files, `33` and `34`, are accepted by `cedar.lig`, which describes Cedar's
concrete syntax tree; Cedar rejects them only when it converts that tree to an abstract
syntax tree. Their line in `messages.expected` is `ok`.

## Messages before and after

The table below shows the files `01` to `21`, the message of release 0.1.1
(`CedarParser.errorMessage` on the tokens of `CedarLexer.tokenize`, with the source, at
commit `0befbc9`), and the current message of `CedarParser.errorMessageStr`, which is also
the text of the Rust `generated::error_message_str`.

Most messages come from an entry of `cedar.messages`. The messages of `03`, `04`, `07`, `11`
and `20` are the default text, because the state after the last shift is the state after
an identifier, a keyword, a literal or a closing bracket, which the parser reaches in many
contexts. The entry of `cedar.messages` for these states keeps the default text and adds a
conditional line for `then` and one for `else`, so `11` and `20` get a hint about the form
of an `if` expression: `then` is expected only after the condition of an `if`, and `else`
only after its `then` branch. Their expected lists are shortened by the groups of
`cedar.messages`: `a comparison operator` stands for the comparison operators and `in`, and
`` an operator, `(`, `[` `` for the operators that can follow an expression at that point,
including the member access `.`, followed by the call `(` and the index `[`, which are not
operators.

The message of `19` is a lex error. It comes from a lex entry of `cedar.messages`, whose
key is the character where the lexer stops, here the single quote that starts the token
`'alice'`. The default text of a lex error escapes the character as in a character literal,
and the entry writes the single quote `'\''` in the same way. The files `28`, `29`, `39`,
`40` and `41` also end in lex errors with a message of `cedar.messages`: an unterminated
string literal (`28`, `41`), a `#` comment (`29`), and the operators `&` and `|` written
for `&&` and `||` (`39`, `40`).

The messages of `01` and `21` come from one entry, for the states after `permit` and after
`forbid`. The parser reaches these states wherever it shifts `permit` or `forbid`: at the
start of a policy, as in `21`, where `(` is expected, and also where a condition keyword is
expected, as in `01`, where the missing `;` makes the parser read `forbid` as the keyword of
a second condition of the first policy, so that `{` is expected. The hint of the entry is
on a conditional line `$if LBRACE ...`, so it is printed only when `{` is expected: in `01`
and not in `21`.

| File | Input | 0.1.1 message | Current message |
| --- | --- | --- | --- |
| `01-missing-semicolon.cedar` | <code>permit(principal, action == Action::"view", resource)<br>when { resource.public }<br><br>forbid(principal, action, resource)<br>unless { principal.verified };</code> | <code>4:7: unexpected LPAREN; expected one of: LBRACE (in parser state 51)</code> | <code>4:7: syntax error: unexpected `(` after `forbid`; expected `{`<br>hint: if `forbid` starts a new policy, end the policy before it with `;`</code> |
| `02-missing-semicolon-at-end.cedar` | <code>permit(principal == User::"alice", action, resource)</code> | <code>2:1: unexpected end of input; expected one of: TRUE, FALSE, IF, PERMIT, FORBID, WHEN, UNLESS, IN, HAS, LIKE, IS, THEN, ELSE, PRINCIPAL, ACTION, RESOURCE, CONTEXT, IDENTIFIER, SEMICOLON (in parser state 43)</code> | <code>2:1: syntax error: expected `;` at the end of the policy, or a condition `when { ... }` or `unless { ... }`; found end of input</code> |
| `03-scope-missing-comma.cedar` | <code>permit(principal action, resource);</code> | <code>1:18: unexpected ACTION; expected one of: IN, IS, COMMA, COLON, RPAREN, EQ, NEQ, LT, LEQ, GEQ, GT, SINGLE_EQ (in parser state 34)</code> | <code>1:18: syntax error: unexpected `action`; expected a comparison operator, `is`, `,`, `:` or `)`</code> |
| `04-scope-missing-paren.cedar` | <code>permit(principal, action, resource<br>when { principal.active };</code> | <code>2:1: unexpected WHEN; expected one of: IN, IS, COMMA, COLON, RPAREN, EQ, NEQ, LT, LEQ, GEQ, GT, SINGLE_EQ (in parser state 34)</code> | <code>2:1: syntax error: unexpected `when`; expected a comparison operator, `is`, `,`, `:` or `)`</code> |
| `05-scope-not-a-variable.cedar` | <code>permit(principal, action, "photos");</code> | <code>1:27: unexpected STRINGLIT; expected one of: TRUE, FALSE, IF, PERMIT, FORBID, WHEN, UNLESS, IN, HAS, LIKE, IS, THEN, ELSE, PRINCIPAL, ACTION, RESOURCE, CONTEXT, IDENTIFIER, RPAREN (in parser state 39)</code> | <code>1:27: syntax error: expected a scope variable (`principal`, `action` or `resource`) or `)` after `,`; found string literal `"photos"`</code> |
| `06-empty-when.cedar` | <code>permit(principal, action, resource)<br>when { };</code> | <code>2:8: unexpected RBRACE; expected one of: TRUE, FALSE, IF, PERMIT, FORBID, WHEN, UNLESS, IN, HAS, LIKE, IS, THEN, ELSE, PRINCIPAL, ACTION, RESOURCE, CONTEXT, PRINCIPAL_SLOT, RESOURCE_SLOT, OTHER_SLOT, IDENTIFIER, NUMBER, STRINGLIT, LPAREN, LBRACE, LBRACKET, MINUS, BANG (in parser state 86)</code> | <code>2:8: syntax error: expected an expression in the body of `when { ... }`; found `}`</code> |
| `07-unterminated-unless.cedar` | <code>forbid(principal, action, resource)<br>unless { principal in Group::"admins" ;</code> | <code>2:39: unexpected SEMICOLON; expected one of: IN, DOT, LPAREN, RBRACE, LBRACKET, EQ, NEQ, LT, LEQ, GEQ, GT, OR, AND, PLUS, MINUS, STAR, SLASH, PERCENT, SINGLE_EQ (in parser state 106)</code> | <code>2:39: syntax error: unexpected `;`; expected an operator, `(`, `[` or `}`</code> |
| `08-missing-right-operand.cedar` | <code>permit(principal, action, resource)<br>when { resource.size &gt; };</code> | <code>2:24: unexpected RBRACE; expected one of: TRUE, FALSE, IF, PERMIT, FORBID, WHEN, UNLESS, IN, HAS, LIKE, IS, THEN, ELSE, PRINCIPAL, ACTION, RESOURCE, CONTEXT, PRINCIPAL_SLOT, RESOURCE_SLOT, OTHER_SLOT, IDENTIFIER, NUMBER, STRINGLIT, LPAREN, LBRACE, LBRACKET, MINUS, BANG (in parser state 128)</code> | <code>2:24: syntax error: expected an expression after `&gt;`; found `}`</code> |
| `09-trailing-and.cedar` | <code>permit(principal, action, resource)<br>when {<br>  principal.active &amp;&amp;<br>  resource.owner == principal &amp;&amp;<br>};</code> | <code>5:1: unexpected RBRACE; expected one of: TRUE, FALSE, IF, PERMIT, FORBID, WHEN, UNLESS, IN, HAS, LIKE, IS, THEN, ELSE, PRINCIPAL, ACTION, RESOURCE, CONTEXT, PRINCIPAL_SLOT, RESOURCE_SLOT, OTHER_SLOT, IDENTIFIER, NUMBER, STRINGLIT, LPAREN, LBRACE, LBRACKET, MINUS, BANG (in parser state 123)</code> | <code>5:1: syntax error: expected an expression after `&amp;&amp;`; found `}`</code> |
| `10-arithmetic-no-operand.cedar` | <code>permit(principal, action, resource)<br>when { context.count + &lt; 10 };</code> | <code>2:24: unexpected LT; expected one of: TRUE, FALSE, IF, PERMIT, FORBID, WHEN, UNLESS, IN, HAS, LIKE, IS, THEN, ELSE, PRINCIPAL, ACTION, RESOURCE, CONTEXT, PRINCIPAL_SLOT, RESOURCE_SLOT, OTHER_SLOT, IDENTIFIER, NUMBER, STRINGLIT, LPAREN, LBRACE, LBRACKET, MINUS, BANG (in parser state 96)</code> | <code>2:24: syntax error: expected an expression after `+`; found `&lt;`</code> |
| `11-if-without-else.cedar` | <code>permit(principal, action, resource)<br>when { if principal.admin then true };</code> | <code>2:37: unexpected RBRACE; expected one of: IN, HAS, LIKE, IS, ELSE, DOT, COLONCOLON, LPAREN, LBRACKET, EQ, NEQ, LT, LEQ, GEQ, GT, OR, AND, PLUS, MINUS, STAR, SLASH, PERCENT, SINGLE_EQ (in parser state 182)</code> | <code>2:37: syntax error: unexpected `}`; expected an operator, `(`, `[`, `else` or `::`<br>hint: an `if` expression needs an `else` branch: `if CONDITION then EXPR else EXPR`</code> |
| `12-dot-without-attribute.cedar` | <code>permit(principal, action, resource)<br>when { principal. == "alice" };</code> | <code>2:19: unexpected EQ; expected one of: TRUE, FALSE, IF, PERMIT, FORBID, WHEN, UNLESS, IN, HAS, LIKE, IS, THEN, ELSE, PRINCIPAL, ACTION, RESOURCE, CONTEXT, IDENTIFIER (in parser state 135)</code> | <code>2:19: syntax error: expected an attribute or method name after `.`; found `==`</code> |
| `13-has-without-attribute.cedar` | <code>permit(principal, action, resource)<br>when { resource has };</code> | <code>2:21: unexpected RBRACE; expected one of: TRUE, FALSE, IF, PERMIT, FORBID, WHEN, UNLESS, IN, HAS, LIKE, IS, THEN, ELSE, PRINCIPAL, ACTION, RESOURCE, CONTEXT, PRINCIPAL_SLOT, RESOURCE_SLOT, OTHER_SLOT, IDENTIFIER, NUMBER, STRINGLIT, LPAREN, LBRACE, LBRACKET, MINUS, BANG (in parser state 124)</code> | <code>2:21: syntax error: expected an attribute name after `has`, as in `resource has name` or `resource has "name"`; found `}`</code> |
| `14-unterminated-set.cedar` | <code>permit(principal, action, resource)<br>when { action in [Action::"read", Action::"list", };</code> | <code>2:51: unexpected RBRACE; expected one of: TRUE, FALSE, IF, PERMIT, FORBID, WHEN, UNLESS, IN, HAS, LIKE, IS, THEN, ELSE, PRINCIPAL, ACTION, RESOURCE, CONTEXT, PRINCIPAL_SLOT, RESOURCE_SLOT, OTHER_SLOT, IDENTIFIER, NUMBER, STRINGLIT, LPAREN, LBRACE, LBRACKET, RBRACKET, MINUS, BANG (in parser state 142)</code> | <code>2:51: syntax error: expected an expression or `]` after `,`; found `}`</code> |
| `15-record-missing-value.cedar` | <code>permit(principal, action, resource)<br>when { context.request == { method: , path: "/" } };</code> | <code>2:37: unexpected COMMA; expected one of: TRUE, FALSE, IF, PERMIT, FORBID, WHEN, UNLESS, IN, HAS, LIKE, IS, THEN, ELSE, PRINCIPAL, ACTION, RESOURCE, CONTEXT, PRINCIPAL_SLOT, RESOURCE_SLOT, OTHER_SLOT, IDENTIFIER, NUMBER, STRINGLIT, LPAREN, LBRACE, LBRACKET, MINUS, BANG (in parser state 147)</code> | <code>2:37: syntax error: expected the value of the record attribute `method` after `:`; found `,`</code> |
| `16-path-without-name.cedar` | <code>permit(principal == User::, action, resource);</code> | <code>1:27: unexpected COMMA; expected one of: TRUE, FALSE, IF, PERMIT, FORBID, WHEN, UNLESS, IN, HAS, LIKE, IS, THEN, ELSE, PRINCIPAL, ACTION, RESOURCE, CONTEXT, IDENTIFIER, STRINGLIT, LBRACE (in parser state 114)</code> | <code>1:27: syntax error: expected a name, an entity id string or `{` after `User::`; found `,`</code> |
| `17-annotation-without-name.cedar` | <code>@("read-only")<br>permit(principal, action, resource);</code> | <code>1:2: unexpected LPAREN; expected one of: TRUE, FALSE, IF, PERMIT, FORBID, WHEN, UNLESS, IN, HAS, LIKE, IS, THEN, ELSE, PRINCIPAL, ACTION, RESOURCE, CONTEXT, IDENTIFIER (in parser state 6)</code> | <code>1:2: syntax error: expected the name of an annotation after `@`; found `(`</code> |
| `18-annotation-bad-argument.cedar` | <code>@id(42)<br>permit(principal, action, resource);</code> | <code>1:5: unexpected NUMBER; expected one of: STRINGLIT (in parser state 31)</code> | <code>1:5: syntax error: the value of the annotation `@id` must be a string literal, as in `@id("...")`; found integer `42`</code> |
| `19-single-quoted-string.cedar` | <code>permit(principal, action, resource)<br>when { resource.owner == 'alice' };</code> | <code>2:26: lex error: unexpected character '''</code> | <code>2:26: lex error: unexpected character '\''<br>hint: a string literal is written between double quotes, as in `"alice"`</code> |
| `20-if-without-then.cedar` | <code>permit(principal, action, resource)<br>when { if context.weekend { false } else { true } };</code> | <code>2:27: unexpected LBRACE; expected one of: IN, HAS, LIKE, IS, THEN, DOT, LPAREN, LBRACKET, EQ, NEQ, LT, LEQ, GEQ, GT, OR, AND, PLUS, MINUS, STAR, SLASH, PERCENT, SINGLE_EQ (in parser state 106)</code> | <code>2:27: syntax error: unexpected `{`; expected an operator, `(`, `[` or `then`<br>hint: an `if` expression is written `if CONDITION then EXPR else EXPR`</code> |
| `21-scope-without-parentheses.cedar` | <code>permit principal == User::"alice", action, resource;</code> | <code>1:8: unexpected PRINCIPAL; expected one of: LPAREN (in parser state 7)</code> | <code>1:8: syntax error: unexpected `principal` after `permit`; expected `(`</code> |
