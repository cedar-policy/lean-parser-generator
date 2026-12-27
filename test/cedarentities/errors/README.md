# Syntax errors in Cedar entity files

This directory holds Cedar entity files with one mistake each and the messages that the
parser generated from `test/cedarentities/CedarEntities.lig` gives for them. The messages
come from `test/cedarentities/CedarEntities.messages`, which `CedarEntities.lig` names with
`%option messages CedarEntities.messages` and which the generator compiles into
`test/cedarentities/CedarEntitiesParser.lean`. The format of that file and the API are
described in [docs/ERROR_MESSAGES.md](../../../docs/ERROR_MESSAGES.md). The example is Lean
only.

`messages.expected` is the output of the demonstration on this directory: for every
`.cedarentities` file in name order, a line `== NAME ==` and the message of
`CedarEntitiesParser.errorMessageStr`, or `ok` when the file parses.

```sh
# Print the messages, or compare them with messages.expected (exit code 1 on a difference)
lake exe cedarentities-error-demo test/cedarentities/errors
lake exe cedarentities-error-demo --check test/cedarentities/errors/messages.expected test/cedarentities/errors
```

After a change to `CedarEntities.lig` or `CedarEntities.messages`, run `lake build parsers`,
then
`lake exe cedarentities-error-demo test/cedarentities/errors > test/cedarentities/errors/messages.expected`
and review the difference.

## Messages before and after

The table below shows every file, the default text (the message of
`CedarEntitiesParser.errorMessageStr` when `CedarEntities.lig` names no messages file, with
the same generator), and the current message.

The messages of `01`, `02` and `10` come from one entry, for the states after the entity
reference of an instance, after its parents, after its attributes and after its tags. The
state after the entity reference is also reached after a parent in a list `[ ... ]`, where
`]` is expected and `;` is not. The entry keeps the default text and has two conditional
lines, one on `;` (`01`, `02`) and one on `]` (`10`). The messages of `03` and `14` come
from the entry for the states after a value, which is followed by `,` or by the bracket that
closes its record, set or argument list. The message of `13` is the default text with a hint
about the two forms of a value that starts with a name. The messages of `17`, `18` and `19`
are lex errors with a message of a lex entry; in `18`, the default text names the `"` that
starts the unterminated string literal.

| File | Input | Default text | Current message |
| --- | --- | --- | --- |
| `01-missing-semicolon.cedarentities` | <code>instance User::"alice" in UserGroup::"admins"<br>instance User::"bob";</code> | <code>2:1: syntax error: unexpected INSTANCE `instance`; expected TAGS, `{`, `;` or `=`</code> | <code>2:1: syntax error: unexpected `instance`; expected `tags`, `{`, `;` or `=`<br>hint: an instance ends with `;`</code> |
| `02-missing-semicolon-after-record.cedarentities` | <code>instance User::"alice" { age: 25 }<br>instance User::"bob";</code> | <code>2:1: syntax error: unexpected INSTANCE `instance`; expected TAGS or `;`</code> | <code>2:1: syntax error: unexpected `instance`; expected `tags` or `;`<br>hint: an instance ends with `;`</code> |
| `03-missing-comma-between-attributes.cedarentities` | <code>instance User::"alice" {<br>  age: 25<br>  name: "alice"<br>};</code> | <code>3:3: syntax error: unexpected IDENTIFIER `name`; expected `}` or `,`</code> | <code>3:3: syntax error: unexpected identifier `name` after a value; expected `}` or `,`</code> |
| `04-missing-closing-brace.cedarentities` | <code>instance User::"alice" {<br>  age: 25,<br>;</code> | <code>3:1: syntax error: unexpected `;`; expected `}`, IDENTIFIER or STRINGLIT</code> | <code>3:1: syntax error: expected another attribute or `}` after `,`; found `;`</code> |
| `05-missing-colon.cedarentities` | <code>instance User::"alice" { age 25 };</code> | <code>1:30: syntax error: unexpected NUMBER `25`; expected `:`</code> | <code>1:30: syntax error: expected `:` after the attribute name `age`; found integer `25`</code> |
| `06-missing-value.cedarentities` | <code>instance User::"alice" { age: , name: "alice" };</code> | <code>1:31: syntax error: unexpected `,`; expected TRUE, FALSE, `{`, `[`, `-`, IDENTIFIER, NUMBER or STRINGLIT</code> | <code>1:31: syntax error: expected the value of the attribute `age` after `:`; found `,`</code> |
| `07-entity-id-not-a-string.cedarentities` | <code>instance User::alice;</code> | <code>1:21: syntax error: unexpected `;`; expected `::`</code> | <code>1:21: syntax error: expected `::` after `alice`; found `;`<br>hint: an entity id is a string literal: if `alice` is the id, write it `"alice"`</code> |
| `08-entity-reference-without-id.cedarentities` | <code>instance User;</code> | <code>1:14: syntax error: unexpected `;`; expected `::`</code> | <code>1:14: syntax error: expected `::` and the entity id after the entity type `User`, as in `User::"id"`; found `;`</code> |
| `09-parent-not-an-entity-reference.cedarentities` | <code>instance User::"alice" in "admins";</code> | <code>1:27: syntax error: unexpected STRINGLIT `"admins"`; expected `[` or IDENTIFIER</code> | <code>1:27: syntax error: expected a parent entity reference, or a list `[ ... ]` of them, after `in`; found string literal `"admins"`</code> |
| `10-parents-missing-closing-bracket.cedarentities` | <code>instance User::"alice" in [UserGroup::"a", UserGroup::"b";</code> | <code>1:58: syntax error: unexpected `;`; expected `]` or `,`</code> | <code>1:58: syntax error: unexpected `;`; expected `]` or `,`<br>hint: the list of parents ends with `]`</code> |
| `11-keyword-misspelled.cedarentities` | <code>instnace User::"alice";</code> | <code>1:1: syntax error: unexpected IDENTIFIER `instnace`; expected NAMESPACE, INSTANCE or end of input</code> | <code>1:1: syntax error: expected a declaration, which starts with `instance` or `namespace`, or the end of input; found identifier `instnace`</code> |
| `12-namespace-missing-brace.cedarentities` | <code>namespace PhotoApp<br>instance User::"alice";</code> | <code>2:1: syntax error: unexpected INSTANCE `instance`; expected `{` or `::`</code> | <code>2:1: syntax error: unexpected `instance` after the namespace name; expected `{` or `::`</code> |
| `13-value-entity-reference-without-id.cedarentities` | <code>instance Photo::"p.jpg" { owner: User };</code> | <code>1:39: syntax error: unexpected `}`; expected `(` or `::`</code> | <code>1:39: syntax error: unexpected `}` after `User`; expected `(` or `::`<br>hint: a value that starts with a name is an entity reference, as in `User::"alice"`, or a call of an extension function, as in `ip("10.0.0.1")`</code> |
| `14-set-missing-closing-bracket.cedarentities` | <code>instance User::"alice" { emails: ["a@example.com", "b@example.com" };</code> | <code>1:68: syntax error: unexpected `}`; expected `]` or `,`</code> | <code>1:68: syntax error: unexpected `}` after a value; expected `]` or `,`</code> |
| `15-negative-not-a-number.cedarentities` | <code>instance User::"alice" { balance: -x };</code> | <code>1:36: syntax error: unexpected IDENTIFIER `x`; expected NUMBER</code> | <code>1:36: syntax error: expected an integer after `-`; found identifier `x`</code> |
| `16-tags-without-record.cedarentities` | <code>instance User::"alice" tags;</code> | <code>1:28: syntax error: unexpected `;`; expected `{`</code> | <code>1:28: syntax error: expected a record `{ ... }` of tags after `tags`; found `;`</code> |
| `17-single-quoted-string.cedarentities` | <code>instance User::'alice';</code> | <code>1:16: lex error: unexpected character '\''</code> | <code>1:16: lex error: unexpected character '\''<br>hint: a string literal is written between double quotes, as in `"alice"`</code> |
| `18-unterminated-string.cedarentities` | <code>instance User::"alice;</code> | <code>1:16: lex error: unexpected character '"'</code> | <code>1:16: lex error: unterminated string literal<br>hint: a string literal ends at the next `"` that is not escaped by `\`</code> |
| `19-single-slash-comment.cedarentities` | <code>/ the administrators<br>instance User::"admin";</code> | <code>1:1: lex error: unexpected character '/'</code> | <code>1:1: lex error: unexpected character '/'<br>hint: a comment starts with `//` and ends at the end of the line</code> |
| `20-colon-instead-of-double-colon.cedarentities` | <code>instance User:"alice";</code> | <code>1:14: syntax error: unexpected `:`; expected `::`</code> | <code>1:14: syntax error: expected `::` and the entity id after the entity type `User`, as in `User::"id"`; found `:`</code> |
