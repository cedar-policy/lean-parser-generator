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
public import asm.AsmLexer
public import asm.AsmParser
public import asm.AsmDump

/-! The `asm` fixture's smoke test (`--dump`) and benchmark driver. -/

public section

namespace AsmBench

open Asm

/-- Peak resident set size in kB (`VmHWM` in `/proc/self/status`), 0 if absent. -/
def peakRssKB : IO Nat := do
  let status ← IO.FS.readFile "/proc/self/status"
  for line in status.splitOn "\n" do
    if line.startsWith "VmHWM:" then
      return (String.ofList (line.toList.filter Char.isDigit)).toNat!
  return 0

@[noinline] def lexOnce {T} (tokenize : String → Except Lexer.LexError (List (Runtime.Positioned T)))
    (s : String) : Nat :=
  match tokenize s with
  | .ok ts => ts.length
  | .error _ => 0

@[noinline] def parseOnce {T} (parse : List (Runtime.Positioned T) → Option Program)
    (ts : List (Runtime.Positioned T)) : Nat :=
  match parse ts with
  | some _ => 1
  | none => 0

@[noinline] def lexParseOnce {T}
    (tokenize : String → Except Lexer.LexError (List (Runtime.Positioned T)))
    (parse : List (Runtime.Positioned T) → Option Program) (s : String) : Nat :=
  match tokenize s with
  | .ok ts => match parse ts with
    | some _ => 1
    | none => 0
  | .error _ => 0

@[noinline] def streamOnce (parseStream : String → Option Program) (s : String) : Nat :=
  match parseStream s with
  | some _ => 1
  | none => 0

/-- `--dump f…` prints `Asm.render` per file. Otherwise, per file, it times `BENCH_ITERS`
    (default 3) runs of lex+parse, or of lex only (`BENCH_LEX_ONLY`), or of parse only over
    tokens made once (`BENCH_PARSE_ONLY`), and prints one line. A record is a code entry.
    `BENCH_STREAM` makes `--dump` and lex+parse call `parseStream` on the file contents. -/
def run {T} (tokenize : String → Except Lexer.LexError (List (Runtime.Positioned T)))
    (parse : List (Runtime.Positioned T) → Option Program)
    (parseStream : String → Option Program) (countStream : String → Option (Nat × Nat))
    (isRecord : T → Bool) (args : List String) : IO UInt32 := do
  let stream := (← IO.getEnv "BENCH_STREAM").isSome
  let api := if stream then "stream" else "list"
  if args.head? == some "--dump" then
    for p in args.drop 1 do
      let s ← IO.FS.readFile p
      if stream then
        match parseStream s with
        | none => IO.println s!"{p}: parse error"; return 1
        | some prog => IO.print s!"== {p.splitOn "/" |>.getLast!}\n{render prog}"
        continue
      match tokenize s with
      | .error e => IO.println s!"{p}: lex error at {e.pos}"; return 1
      | .ok ts => match parse ts with
        | none => IO.println s!"{p}: parse error"; return 1
        | some prog => IO.print s!"== {p.splitOn "/" |>.getLast!}\n{render prog}"
    return 0
  let iters := (← IO.getEnv "BENCH_ITERS").bind (·.toNat?) |>.getD 3
  let lexOnly := (← IO.getEnv "BENCH_LEX_ONLY").isSome
  let parseOnly := (← IO.getEnv "BENCH_PARSE_ONLY").isSome
  if stream && (lexOnly || parseOnly) then
    IO.println "BENCH_STREAM cannot be combined with BENCH_LEX_ONLY or BENCH_PARSE_ONLY"
    return 1
  let phase := if lexOnly then "lex" else if parseOnly then "parse" else "lex+parse"
  for p in args do
    let s ← IO.FS.readFile p
    -- In stream mode the counts come from the pull lexer, so no token list raises the peak RSS.
    let (ntoks, nrec) := if stream then (countStream s).getD (0, 0) else
      match tokenize s with
      | .ok ts => (ts.length, ts.foldl (fun n t => if isRecord t.val then n + 1 else n) 0)
      | .error _ => (0, 0)
    if ntoks == 0 then
      IO.println s!"{p}: lex error"; return 1
    let mut acc := 0
    let t0 ← IO.monoNanosNow
    if lexOnly then
      for _ in [0:iters] do acc := acc + lexOnce tokenize s
    else if parseOnly then
      let ts := (tokenize s).toOption.getD []
      if (parse ts).map Program.records != some nrec then
        IO.println s!"{p}: parse error or record mismatch"; return 1
      let t1 ← IO.monoNanosNow
      for _ in [0:iters] do acc := acc + parseOnce parse ts
      let t2 ← IO.monoNanosNow
      report p phase api s ntoks nrec iters acc (t2 - t1)
      continue
    else if stream then
      for _ in [0:iters] do acc := acc + streamOnce parseStream s
    else
      for _ in [0:iters] do acc := acc + lexParseOnce tokenize parse s
    let t1 ← IO.monoNanosNow
    report p phase api s ntoks nrec iters acc (t1 - t0)
  return 0
where
  report (p phase api : String) (s : String) (ntoks nrec iters acc : Nat) (ns : Nat) :
      IO Unit := do
    let per := ns.toFloat / iters.toFloat
    let bytes := s.utf8ByteSize
    let rss ← peakRssKB
    IO.println s!"{p} phase={phase} bytes={bytes} tokens={ntoks} records={nrec} iters={iters} acc={acc} ns/token={per / ntoks.toFloat} MB/s={bytes.toFloat / per * 1000.0} records/s={nrec.toFloat / per * 1.0e9} peak_rss_kB={rss} api={api}"

end AsmBench

def isRecord : Tok → Bool
  | .OPCODE _ | .LBL _ | .D_MARK | .D_ALIGN => true
  | _ => false

/-- Tokens and records of `s`, pulled one at a time; `none` on a lex error. -/
def countStream (s : String) : Option (Nat × Nat) :=
  let bytes := s.toUTF8
  let rec go : Nat → Nat → List Nat → Nat → Nat → Nat → Option (Nat × Nat)
    | 0, _, _, _, _, _ => none
    | n + 1, fuel, stack, i, nt, nr =>
      match Lexer.pullAuxF AsmLexer.cbyte AsmLexer.fastActs s bytes fuel i stack with
      | .tok t _ e fuel' stack' => go n fuel' stack' e (nt + 1) (if isRecord t then nr + 1 else nr)
      | .eofTok _ _ => some (nt + 1, nr)
      | .done => some (nt, nr)
      | .err _ => none
  go (bytes.size + 2) (bytes.size + 1) [AsmLexer.cbyte.flat.base.start] 0 0 0

def main (args : List String) : IO UInt32 :=
  AsmBench.run AsmLexer.tokenize (AsmParser.parse · 40) (AsmParser.parseStream · 40) countStream
    isRecord args
