# Syntax errors in Cedar schemas

This directory holds Cedar schemas with one mistake each and the messages that the parser
generated from `test/cedarschema/CedarSchema.lig` gives for them. The messages come from
`test/cedarschema/CedarSchema.messages`, which `CedarSchema.lig` names with `%option messages
CedarSchema.messages` and which the generator compiles into
`test/cedarschema/CedarSchemaParser.lean`. The format of that file and the API are described
in [docs/ERROR_MESSAGES.md](../../../docs/ERROR_MESSAGES.md). The example is Lean only.

`messages.expected` is the output of the demonstration on this directory: for every
`.cedarschema` file in name order, a line `== NAME ==` and the message of
`CedarSchemaParser.errorMessageStr`, or `ok` when the file parses.

```sh
# Print the messages, or compare them with messages.expected (exit code 1 on a difference)
lake exe cedarschema-error-demo test/cedarschema/errors
lake exe cedarschema-error-demo --check test/cedarschema/errors/messages.expected test/cedarschema/errors
```

After a change to `CedarSchema.lig` or `CedarSchema.messages`, run `lake build parsers`, then
`lake exe cedarschema-error-demo test/cedarschema/errors > test/cedarschema/errors/messages.expected`
and review the difference.

## Messages before and after

The table below shows every file, the default text (the message of
`CedarSchemaParser.errorMessageStr` when `CedarSchema.lig` names no messages file, with the
same generator), and the current message.

In the grammar, every keyword is also an identifier, so the states after an identifier, a
keyword or a string literal are reached in many contexts. The messages of `03`, `05`, `07`,
`09` and `15` are in these states, and those of `01`, `02` and `14` are in the states at the
end of a declaration. The entries of `CedarSchema.messages` for these states keep the
default text and add a hint on a conditional line: on `;` (`01`, `02`, `14`), on the `>` of a
set type (`05`), and on the `?` of an optional attribute (`07`). The messages of `03`, `09`
and `15` are the default text with the display names of `%name`. In `10`, the group `a
declaration` of `CedarSchema.messages` stands for `@`, `entity`, `action` and `type`. The
other groups, `an attribute declaration`, `a type`, `an identifier` and `a string literal`,
do not appear in these messages, because every state where an identifier can start the
next token has an entry with its own text; they shorten the `## expected:` comments of the
messages file. The messages of `18` and `19` are lex errors with a message of a lex entry.

| File | Input | Default text | Current message |
| --- | --- | --- | --- |
| `01-missing-semicolon.cedarschema` | <code>entity User in [Group]<br>entity Group;</code> | <code>2:1: syntax error: unexpected ENTITY `entity`; expected TAGS, `;`, `{` or `=`</code> | <code>2:1: syntax error: unexpected `entity`; expected `tags`, `;`, `{` or `=`<br>hint: a declaration ends with `;`</code> |
| `02-missing-semicolon-after-attributes.cedarschema` | <code>entity User {<br>  name: String,<br>}<br>entity Group;</code> | <code>4:1: syntax error: unexpected ENTITY `entity`; expected TAGS or `;`</code> | <code>4:1: syntax error: unexpected `entity`; expected `tags` or `;`<br>hint: a declaration ends with `;`</code> |
| `03-missing-comma-between-attributes.cedarschema` | <code>entity User {<br>  name: String<br>  age: Long,<br>};</code> | <code>3:3: syntax error: unexpected IDENTIFIER `age`; expected `,`, `::` or `}`</code> | <code>3:3: syntax error: unexpected identifier `age`; expected `,`, `::` or `}`</code> |
| `04-missing-closing-brace.cedarschema` | <code>entity User {<br>  name: String,<br>  age: Long,<br>;</code> | <code>4:1: syntax error: unexpected `;`; expected NAMESPACE, ENTITY, IN, TYPE, SET, APPLIESTO, PRINCIPAL, ACTION, RESOURCE, CONTEXT, ATTRIBUTES, TAGS, LONG, STRING, BOOL, ENUM, IDENTIFIER, STRINGLIT, `}` or `@`</code> | <code>4:1: syntax error: expected an attribute declaration or `}` after `,`; found `;`</code> |
| `05-set-missing-closing-angle.cedarschema` | <code>entity User {<br>  emails: Set&lt;String,<br>};</code> | <code>2:21: syntax error: unexpected `,`; expected `::` or `&gt;`</code> | <code>2:21: syntax error: unexpected `,`; expected `::` or `&gt;`<br>hint: a set type is written `Set&lt;TYPE&gt;`</code> |
| `06-missing-attribute-type.cedarschema` | <code>entity User {<br>  name: ,<br>};</code> | <code>2:9: syntax error: unexpected `,`; expected NAMESPACE, ENTITY, IN, TYPE, SET, APPLIESTO, PRINCIPAL, ACTION, RESOURCE, CONTEXT, ATTRIBUTES, TAGS, LONG, STRING, BOOL, ENUM, IDENTIFIER or `{`</code> | <code>2:9: syntax error: expected the type of the attribute `name` after `:`; found `,`</code> |
| `07-equals-instead-of-colon.cedarschema` | <code>entity User {<br>  name = String,<br>};</code> | <code>2:8: syntax error: unexpected `=`; expected `:` or `?`</code> | <code>2:8: syntax error: unexpected `=`; expected `:` or `?`<br>hint: an attribute is declared as `NAME: TYPE`, or `NAME?: TYPE` when it is optional</code> |
| `08-namespace-without-name.cedarschema` | <code>namespace {<br>  entity User;<br>}</code> | <code>1:11: syntax error: unexpected `{`; expected NAMESPACE, ENTITY, IN, TYPE, SET, APPLIESTO, PRINCIPAL, ACTION, RESOURCE, CONTEXT, ATTRIBUTES, TAGS, LONG, STRING, BOOL, ENUM or IDENTIFIER</code> | <code>1:11: syntax error: expected the name of the namespace after `namespace`; found `{`</code> |
| `09-namespace-missing-brace.cedarschema` | <code>namespace PhotoApp<br>entity User;</code> | <code>2:1: syntax error: unexpected ENTITY `entity`; expected `::` or `{`</code> | <code>2:1: syntax error: unexpected `entity`; expected `::` or `{`</code> |
| `10-declaration-keyword-misspelled.cedarschema` | <code>entities User;</code> | <code>1:1: syntax error: unexpected IDENTIFIER `entities`; expected NAMESPACE, ENTITY, TYPE, ACTION, `@` or end of input</code> | <code>1:1: syntax error: unexpected identifier `entities`; expected a declaration, `namespace` or end of input<br>hint: a declaration starts with `entity`, `action` or `type`, possibly after annotations such as `@doc("...")`</code> |
| `11-enum-of-identifiers.cedarschema` | <code>entity Color enum [Red, Green];</code> | <code>1:20: syntax error: unexpected IDENTIFIER `Red`; expected STRINGLIT</code> | <code>1:20: syntax error: the values of an enumerated entity type are string literals, as in `enum ["a", "b"]`; found identifier `Red`</code> |
| `12-applies-to-wrong-key.cedarschema` | <code>action view appliesTo {<br>  user: User,<br>  resource: Photo,<br>};</code> | <code>2:3: syntax error: unexpected IDENTIFIER `user`; expected PRINCIPAL, RESOURCE or CONTEXT</code> | <code>2:3: syntax error: expected `principal`, `resource` or `context` in `appliesTo { ... }`; found identifier `user`</code> |
| `13-applies-to-missing-colon.cedarschema` | <code>action view appliesTo {<br>  principal [User],<br>  resource: Photo,<br>};</code> | <code>2:13: syntax error: unexpected `[`; expected `:`</code> | <code>2:13: syntax error: expected `:` after `principal`; found `[`</code> |
| `14-action-missing-semicolon.cedarschema` | <code>action view appliesTo { principal: User, resource: Photo }<br>action edit;</code> | <code>2:1: syntax error: unexpected ACTION `action`; expected ATTRIBUTES or `;`</code> | <code>2:1: syntax error: unexpected `action`; expected `attributes` or `;`<br>hint: a declaration ends with `;`</code> |
| `15-type-missing-equals.cedarschema` | <code>type Name String;</code> | <code>1:11: syntax error: unexpected STRING `String`; expected `=`</code> | <code>1:11: syntax error: unexpected `String`; expected `=`</code> |
| `16-annotation-value-not-a-string.cedarschema` | <code>@doc(42)<br>entity User;</code> | <code>1:6: syntax error: unexpected NUMBER `42`; expected STRINGLIT</code> | <code>1:6: syntax error: the value of the annotation `@doc` must be a string literal, as in `@doc("...")`; found integer `42`</code> |
| `17-trailing-comma-in-entity-names.cedarschema` | <code>entity User, ;</code> | <code>1:14: syntax error: unexpected `;`; expected NAMESPACE, ENTITY, IN, TYPE, SET, APPLIESTO, PRINCIPAL, ACTION, RESOURCE, CONTEXT, ATTRIBUTES, TAGS, LONG, STRING, BOOL, ENUM or IDENTIFIER</code> | <code>1:14: syntax error: expected the name of an entity type after `,`; found `;`</code> |
| `18-unterminated-string.cedarschema` | <code>action "view appliesTo { principal: User, resource: Photo };</code> | <code>1:8: lex error: unexpected character '"'</code> | <code>1:8: lex error: unterminated string literal<br>hint: a string literal ends at the next `"` that is not escaped by `\`</code> |
| `19-hash-comment.cedarschema` | <code># the users of the application<br>entity User;</code> | <code>1:1: lex error: unexpected character '#'</code> | <code>1:1: lex error: unexpected character '#'<br>hint: a comment starts with `//` and ends at the end of the line</code> |
| `20-context-entity-list.cedarschema` | <code>action view appliesTo {<br>  principal: User,<br>  context: [Session],<br>};</code> | <code>3:12: syntax error: unexpected `[`; expected NAMESPACE, ENTITY, IN, TYPE, SET, APPLIESTO, PRINCIPAL, ACTION, RESOURCE, CONTEXT, ATTRIBUTES, TAGS, LONG, STRING, BOOL, ENUM, IDENTIFIER or `{`</code> | <code>3:12: syntax error: expected the type of the context after `context:`, a record type `{ ... }` or the name of one; found `[`</code> |
