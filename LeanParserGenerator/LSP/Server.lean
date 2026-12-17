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

module
/-
A Language Server Protocol server providing live diagnostics for `.lig` grammar
files.

It is a small, self-contained stdio server built directly on Lean's own LSP
primitives (`Lean.Data.Lsp`, `Lean.Data.JsonRpc`, `Lean.Data.Lsp.Communication`
for `Content-Length` framing). It keeps an in-memory copy of every open document
and, on open/change, runs `Frontend.collectDiagnostics` and publishes the results
via `textDocument/publishDiagnostics`.

Document synchronization is *full* (`TextDocumentSyncKind.full`): the client
sends the whole document text on every change, which is the simplest correct
mode and is plenty for grammar files.

Supported messages:

  • `initialize`                     → advertise full text sync + open/close
  • `initialized`                    → ignored
  • `textDocument/didOpen`           → store + publish diagnostics
  • `textDocument/didChange`         → update + publish diagnostics
  • `textDocument/didClose`          → drop + clear diagnostics
  • `shutdown` / `exit`              → orderly shutdown
  • any other request                → `methodNotFound` (so clients never hang)

The analysis itself lives in `Frontend/Diagnostics.lean` and is a pure function,
so it is unit-tested independently of this transport layer.
-/
public import Lean.Data.Lsp
public import Lean.Data.JsonRpc
public import LeanParserGenerator.Frontend.Diagnostics
public import LeanParserGenerator.Version


@[expose] public section

open Lean
open Lean.Lsp
open Lean.JsonRpc


namespace LeanParserGenerator.LSP

/-- Server state: the text of every open document plus lifecycle flags. -/
structure ServerState where
  /-- Latest text for each open document URI (association list). -/
  docs : List (DocumentUri × String) := []
  /-- Whether a `shutdown` request has been received. -/
  shutdownReceived : Bool := false

/-- Decode notification/request parameters into a typed payload. -/
def parseParams (α) [FromJson α] (params? : Option Json.Structured) : Except String α :=
  let j : Json := match params? with
    | some s => Json.Structured.toJson s
    | none => Json.null
  fromJson? j

/-- Map an engine severity to its LSP counterpart. -/
def toLspSeverity : Frontend.DiagSeverity → DiagnosticSeverity
  | .error => .error
  | .warning => .warning
  | .information => .information

/-- Convert one engine diagnostic to an LSP diagnostic, resolving byte offsets to
    line/character positions against the current document text. -/
def toLspDiagnostic (text : String) (d : Frontend.LigDiagnostic) : Diagnostic :=
  let (sl, sc) := Frontend.byteToLineCol text d.startByte
  let (el, ec) := Frontend.byteToLineCol text d.endByte
  { range := { start := ⟨sl, sc⟩, «end» := ⟨el, ec⟩ }
    severity? := some (toLspSeverity d.severity)
    source? := "lig"
    message := d.message }

/-- The file path of a `file://` URI, if it is one. -/
def uriPath? (uri : DocumentUri) : Option String :=
  (System.Uri.fileUriToPath? uri).map (·.toString)

/-- A path as the key that identifies a file: the real path when the file exists. -/
def fileKey (path : String) : IO String := do
  try pure (← IO.FS.realPath path).toString catch _ => pure path

/-- The files that the document at `path` extends, nearest base first. A file that is open
    in the editor is read from the server's copy and not from the disk, so unsaved edits of
    a base show up. The chain ends at the first file that cannot be read, which is listed
    with the reason, or at a file that was already seen (a cycle). -/
partial def loadBases (docs : List (DocumentUri × String)) (path text : String)
    (seen : List String) : IO (List Frontend.BaseFile) := do
  let some rel := (Frontend.parseLig text).toOption.bind (·.extendsPath) | return []
  let basePath :=
    if (System.FilePath.mk rel).isAbsolute then rel
    else match (System.FilePath.mk path).parent with
      | some dir => (dir / rel).toString
      | none => rel
  let key ← fileKey basePath
  if seen.contains key then
    return [{ path := basePath, text := .error "`%extends` forms a cycle" }]
  let mut open? : Option String := none
  for (u, t) in docs do
    if let some p := uriPath? u then
      if (← fileKey p) == key then open? := some t
  let content : Except String String ← match open? with
    | some t => pure (.ok t)
    | none =>
      try pure (.ok (← IO.FS.readFile basePath))
      catch e => pure (.error (toString e))
  match content with
  | .error e => return [{ path := basePath, text := .error e }]
  | .ok t => return { path := basePath, text := .ok t } :: (← loadBases docs basePath t (key :: seen))

/-- Analyze `text` and publish diagnostics for `uri`. The files that a grammar extends are
    read, so the checks run on the merged grammar. -/
def publishDiagnostics (out : IO.FS.Stream) (docs : List (DocumentUri × String))
    (uri : DocumentUri) (text : String) : IO Unit := do
  let path := (uriPath? uri).getD ""
  let bases ← if path.isEmpty then pure [] else do
    let own ← fileKey path
    loadBases docs path text [own]
  let diagnostics := (Frontend.collectDiagnosticsWith text path bases).map (toLspDiagnostic text)
  let params : PublishDiagnosticsParams := { uri, diagnostics }
  out.writeLspNotification { method := "textDocument/publishDiagnostics", param := params }

/-- Publish diagnostics again for every open document, other than `except`, that has `%extends`,
    because the edit of another document can change the file that it extends. -/
def republishExtensions (out : IO.FS.Stream) (docs : List (DocumentUri × String))
    (except : DocumentUri) : IO Unit := do
  for (u, t) in docs do
    if u != except && (t.splitOn "%extends").length > 1 then
      publishDiagnostics out docs u t

/-- Clear diagnostics for `uri` (publish an empty set). -/
def clearDiagnostics (out : IO.FS.Stream) (uri : DocumentUri) : IO Unit := do
  let params : PublishDiagnosticsParams := { uri, diagnostics := #[] }
  out.writeLspNotification { method := "textDocument/publishDiagnostics", param := params }

/-- The `initialize` result: advertise full document sync and open/close events. -/
def initializeResult : Json :=
  Json.mkObj [
    ("capabilities", Json.mkObj [
      ("textDocumentSync", Json.mkObj [
        ("openClose", Json.bool true),
        ("change", Json.num (1 : Nat))  -- TextDocumentSyncKind.Full
      ])
    ]),
    ("serverInfo", Json.mkObj [
      ("name", Json.str "lig-language-server"),
      ("version", Json.str LeanParserGenerator.toolVersion)
    ])
  ]

/-- Store (replacing any prior copy) the text of a document. -/
def upsertDoc (st : ServerState) (uri : DocumentUri) (text : String) : ServerState :=
  { st with docs := (uri, text) :: st.docs.filter (·.1 != uri) }

/-- The full text carried by the last content change of a `didChange`, if any.
    With full sync every change is a `fullChange` carrying the whole document. -/
def latestChangeText? (changes : Array TextDocumentContentChangeEvent) : Option String :=
  changes.back?.map fun
    | .fullChange t => t
    | .rangeChange _ t => t

/-- Handle a single incoming message. Returns `false` to stop the loop (`exit`). -/
def handleMessage (out : IO.FS.Stream) (stRef : IO.Ref ServerState) : JsonRpc.Message → IO Bool
  | .request id "initialize" _ => do
    out.writeLspMessage (.response id initializeResult)
    return true
  | .request id "shutdown" _ => do
    stRef.modify fun s => { s with shutdownReceived := true }
    out.writeLspMessage (.response id Json.null)
    return true
  | .request id method _ => do
    out.writeLspMessage (.responseError id ErrorCode.methodNotFound s!"method not supported: {method}" none)
    return true
  | .notification "initialized" _ => return true
  | .notification "exit" _ => return false
  | .notification "textDocument/didOpen" params? => do
    match parseParams DidOpenTextDocumentParams params? with
    | .ok p =>
      let uri := p.textDocument.uri
      let text := p.textDocument.text
      stRef.modify (upsertDoc · uri text)
      publishDiagnostics out (← stRef.get).docs uri text
      republishExtensions out (← stRef.get).docs uri
    | .error _ => pure ()
    return true
  | .notification "textDocument/didChange" params? => do
    match parseParams DidChangeTextDocumentParams params? with
    | .ok p =>
      let uri := p.textDocument.uri
      match latestChangeText? p.contentChanges with
      | some text =>
        stRef.modify (upsertDoc · uri text)
        publishDiagnostics out (← stRef.get).docs uri text
        republishExtensions out (← stRef.get).docs uri
      | none => pure ()
    | .error _ => pure ()
    return true
  | .notification "textDocument/didClose" params? => do
    match parseParams DidCloseTextDocumentParams params? with
    | .ok p =>
      let uri := p.textDocument.uri
      stRef.modify fun s => { s with docs := s.docs.filter (·.1 != uri) }
      clearDiagnostics out uri
      republishExtensions out (← stRef.get).docs uri
    | .error _ => pure ()
    return true
  | .notification _ _ => return true
  | .response _ _ => return true
  | .responseError _ _ _ _ => return true

/-- Read and dispatch messages until the stream closes or an `exit` arrives. -/
partial def serve (inp out : IO.FS.Stream) (stRef : IO.Ref ServerState) : IO Unit := do
  let msg? ← (do return some (← inp.readLspMessage)) <|> pure none
  match msg? with
  | none => return ()  -- stream closed
  | some msg =>
    let continue? ← handleMessage out stRef msg
    if continue? then serve inp out stRef else return ()

/-- Entry point: run the `.lig` language server over stdio. -/
def main (_args : List String) : IO UInt32 := do
  let inp ← IO.getStdin
  let out ← IO.getStdout
  let stRef ← IO.mkRef ({} : ServerState)
  serve inp out stRef
  let st ← stRef.get
  return (if st.shutdownReceived then 0 else 1)

end LeanParserGenerator.LSP
