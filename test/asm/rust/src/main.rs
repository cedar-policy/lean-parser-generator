//! Smoke test and benchmark of the `asm` grammar's Rust parser.
//!
//! `asm-parser --dump FILE…` prints the AST dump of each file.
//! Without `--dump`, per file it checks that the trace `parse` and `parse_values` agree,
//! then times `BENCH_ITERS` (default 3) runs of lex+parse, or of lex only (`BENCH_LEX_ONLY`),
//! parse only (`BENCH_PARSE_ONLY`, `parse_values`) or the trace parser only (`BENCH_TRACE`),
//! and prints one line. A record is a code entry.
//! With `BENCH_STREAM=1` every phase uses the pull-based API and no token vector:
//! `--dump` and lex+parse use `parse_values_str`, lex a `Lexer::next_token` loop, and the
//! trace `parse_str` with a sink that counts nodes; `BENCH_PARSE_ONLY` is rejected.
mod ast;
mod dump;
mod generated;

use std::time::Instant;

fn peak_rss_kb() -> u64 {
    let status = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
    status
        .lines()
        .find(|l| l.starts_with("VmHWM:"))
        .and_then(|l| l.split_whitespace().nth(1))
        .and_then(|n| n.parse().ok())
        .unwrap_or(0)
}

extern "C" {
    fn malloc_trim(pad: usize) -> i32;
}

// Returns freed heap pages to the OS, then resets `VmHWM` to the current RSS
// (writing 5 to `clear_refs`).
fn reset_peak_rss() {
    unsafe { malloc_trim(0) };
    let _ = std::fs::write("/proc/self/clear_refs", "5");
}

fn iters() -> usize {
    std::env::var("BENCH_ITERS").ok().and_then(|s| s.parse().ok()).unwrap_or(3)
}

// Counts trace nodes and tracks the LR stack depth they imply.
struct DepthSink {
    count: usize,
    depth: usize,
    max: usize,
}

impl DepthSink {
    fn new() -> Self {
        DepthSink { count: 0, depth: 1, max: 1 }
    }
}

impl generated::NodeSink for DepthSink {
    #[inline(always)]
    fn push(&mut self, n: generated::Node) {
        use generated::*;
        self.count += 1;
        if n.kind & PROD_FLAG != 0 {
            self.depth = self.depth + 1 - prod_len((n.kind & !PROD_FLAG) as usize);
        } else {
            self.depth += 1;
        }
        self.max = self.max.max(self.depth);
    }
}

#[allow(clippy::too_many_arguments)]
fn report(
    path: &str,
    phase: &str,
    api: &str,
    bytes: usize,
    ntoks: usize,
    nrec: usize,
    n: usize,
    acc: usize,
    t: std::time::Duration,
    max_depth: usize,
) {
    let per = t.as_nanos() as f64 / n as f64;
    println!(
        "{path} phase={phase} bytes={bytes} tokens={ntoks} records={nrec} iters={n} acc={acc} ns/token={} MB/s={} records/s={} peak_rss_kB={} max_depth={max_depth} api={api}",
        per / ntoks as f64,
        bytes as f64 / per * 1000.0,
        nrec as f64 / per * 1e9,
        peak_rss_kb()
    );
}

fn run_stream(path: &str, dump: bool) -> bool {
    use generated::*;
    let src = std::fs::read_to_string(path).unwrap();
    let mut stacks = Stacks::new();
    if dump {
        return match parse_values_str(&src, &mut stacks) {
            Ok(p) => {
                let name = path.rsplit('/').next().unwrap();
                print!("== {name}\n{}", dump::render(&p));
                true
            }
            Err(StreamError::Lex(e)) => {
                println!("{path}: lex error {e:?}");
                false
            }
            Err(StreamError::Parse(e)) => {
                println!("{path}: parse error {e:?}");
                false
            }
        };
    }
    let (mut ntoks, mut nrec) = (0usize, 0usize);
    let mut lexer = Lexer::new(&src);
    loop {
        match lexer.next_token() {
            Ok(Some(t)) => {
                ntoks += 1;
                if matches!(t.tok, Tok::OPCODE(_) | Tok::LBL(_) | Tok::D_MARK | Tok::D_ALIGN) {
                    nrec += 1;
                }
            }
            Ok(None) => break,
            Err(e) => {
                println!("{path}: lex error {e:?}");
                return false;
            }
        }
    }
    let max_depth = {
        let (mut stack, mut sink) = (Vec::new(), DepthSink::new());
        let trace = parse_str(&src, &mut stack, &mut sink);
        let values = parse_values_str(&src, &mut stacks);
        match (trace, values) {
            (Ok(()), Ok(p)) if dump::records(&p) == nrec => {}
            (a, b) => {
                println!("{path}: failed or mismatch: {a:?} {:?}", b.map(|p| dump::records(&p)));
                return false;
            }
        }
        sink.max
    };
    stacks = Stacks::new();
    let lex_only = std::env::var_os("BENCH_LEX_ONLY").is_some();
    let trace_only = std::env::var_os("BENCH_TRACE").is_some();
    let n = iters();
    let mut acc = 0usize;
    reset_peak_rss();
    let (phase, t) = if lex_only {
        let t0 = Instant::now();
        for _ in 0..n {
            let mut lexer = Lexer::new(&src);
            while lexer.next_token().unwrap().is_some() {
                acc += 1;
            }
        }
        ("lex", t0.elapsed())
    } else if trace_only {
        let mut stack = Vec::new();
        let t0 = Instant::now();
        for _ in 0..n {
            let mut sink = DepthSink::new();
            parse_str(&src, &mut stack, &mut sink).unwrap();
            acc += sink.count;
        }
        ("trace", t0.elapsed())
    } else {
        let t0 = Instant::now();
        for _ in 0..n {
            acc += parse_values_str(&src, &mut stacks).map(|p| p.len()).unwrap_or(0);
        }
        ("lex+parse", t0.elapsed())
    };
    report(path, phase, "stream", src.len(), ntoks, nrec, n, acc, t, max_depth);
    true
}

fn run(path: &str, dump: bool) -> bool {
    use generated::*;
    let src = std::fs::read_to_string(path).unwrap();
    let mut toks = Vec::new();
    if let Err(e) = tokenize(&src, &mut toks) {
        println!("{path}: lex error {e:?}");
        return false;
    }
    let mut stacks = Stacks::new();
    if dump {
        return match parse_values(&toks, &mut stacks) {
            Ok(p) => {
                let name = path.rsplit('/').next().unwrap();
                print!("== {name}\n{}", dump::render(&p));
                true
            }
            Err(e) => {
                println!("{path}: parse error {e:?}");
                false
            }
        };
    }
    let ntoks = toks.len();
    let nrec = toks
        .iter()
        .filter(|t| matches!(t.tok, Tok::OPCODE(_) | Tok::LBL(_) | Tok::D_MARK | Tok::D_ALIGN))
        .count();
    // `parse` (the trace) and `parse_values` are separate copies of the LR loop.
    let max_depth = {
        let (mut stack, mut nodes) = (Vec::new(), Vec::new());
        let trace = parse(&toks, &mut stack, &mut nodes);
        let values = parse_values(&toks, &mut stacks);
        match (trace, values) {
            (Ok(()), Ok(p)) if dump::records(&p) == nrec => {}
            (a, b) => {
                println!("{path}: failed or mismatch: {a:?} {:?}", b.map(|p| dump::records(&p)));
                return false;
            }
        }
        let (mut d, mut max) = (1usize, 1usize);
        for n in &nodes {
            if n.kind & PROD_FLAG != 0 {
                d = d + 1 - prod_len((n.kind & !PROD_FLAG) as usize);
            } else {
                d += 1;
            }
            max = max.max(d);
        }
        max
    };
    stacks = Stacks::new();
    let lex_only = std::env::var_os("BENCH_LEX_ONLY").is_some();
    let parse_only = std::env::var_os("BENCH_PARSE_ONLY").is_some();
    let trace_only = std::env::var_os("BENCH_TRACE").is_some();
    let n = iters();
    let mut acc = 0usize;
    reset_peak_rss();
    let (phase, t) = if lex_only {
        let t0 = Instant::now();
        for _ in 0..n {
            toks.clear();
            tokenize(&src, &mut toks).unwrap();
            acc += toks.len();
        }
        ("lex", t0.elapsed())
    } else if parse_only {
        let t0 = Instant::now();
        for _ in 0..n {
            acc += parse_values(&toks, &mut stacks).map(|p| p.len()).unwrap_or(0);
        }
        ("parse", t0.elapsed())
    } else if trace_only {
        let (mut stack, mut nodes) = (Vec::new(), Vec::new());
        let t0 = Instant::now();
        for _ in 0..n {
            parse(&toks, &mut stack, &mut nodes).unwrap();
            acc += nodes.len();
        }
        ("trace", t0.elapsed())
    } else {
        let t0 = Instant::now();
        for _ in 0..n {
            toks.clear();
            tokenize(&src, &mut toks).unwrap();
            acc += parse_values(&toks, &mut stacks).map(|p| p.len()).unwrap_or(0);
        }
        ("lex+parse", t0.elapsed())
    };
    report(path, phase, "slice", src.len(), ntoks, nrec, n, acc, t, max_depth);
    true
}

fn main() {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let dump = args.first().map(|a| a == "--dump").unwrap_or(false);
    if dump {
        args.remove(0);
    }
    let stream = std::env::var_os("BENCH_STREAM").is_some();
    if stream && std::env::var_os("BENCH_PARSE_ONLY").is_some() {
        eprintln!("BENCH_PARSE_ONLY has no streaming counterpart; unset BENCH_STREAM");
        std::process::exit(1);
    }
    let mut failed = false;
    for path in &args {
        failed |= !if stream { run_stream(path, dump) } else { run(path, dump) };
    }
    if failed {
        std::process::exit(1);
    }
}
