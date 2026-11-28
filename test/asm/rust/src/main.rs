//! Smoke test and benchmark of the `asm` grammar's Rust parser.
//!
//! `asm-parser --dump FILE…` prints the AST dump of each file.
//! Without `--dump`, per file it checks that the trace `parse` and `parse_values` agree,
//! then times `BENCH_ITERS` (default 3) runs of lex+parse, or of lex only (`BENCH_LEX_ONLY`),
//! parse only (`BENCH_PARSE_ONLY`, `parse_values`) or the trace parser only (`BENCH_TRACE`),
//! and prints one line. A record is a code entry.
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
    let per = t.as_nanos() as f64 / n as f64;
    let bytes = src.len();
    println!(
        "{path} phase={phase} bytes={bytes} tokens={ntoks} records={nrec} iters={n} acc={acc} ns/token={} MB/s={} records/s={} peak_rss_kB={} max_depth={max_depth}",
        per / ntoks as f64,
        bytes as f64 / per * 1000.0,
        nrec as f64 / per * 1e9,
        peak_rss_kb()
    );
    true
}

fn main() {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let dump = args.first().map(|a| a == "--dump").unwrap_or(false);
    if dump {
        args.remove(0);
    }
    let mut failed = false;
    for path in &args {
        failed |= !run(path, dump);
    }
    if failed {
        std::process::exit(1);
    }
}
