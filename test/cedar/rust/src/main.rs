// Copyright Cedar Contributors
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//      https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

//! Throughput benchmark over a corpus of Cedar policy files, mirroring
//! `test/cedar/CedarBench.lean`: one "policy" is one file.
//! `BENCH_ITERS` sets the iteration count (default 2000). `BENCH_LEX_ONLY` or
//! `BENCH_PARSE_ONLY` (any value) runs only that phase. After each phase line, a
//! `cedar-rust phase=…` line gives the corpus totals: tokens, ns/token, ns/byte, MB/s
//! and the peak RSS. `BENCH_PER_FILE` (any value) instead times each file alone,
//! `BENCH_ITERS` runs per phase, and prints one `perfile` line per file and phase.

use cedar_rust_parser::generated::{self, Spanned, Tok};
use cedar_rust_parser::Parser;
use std::hint::black_box;
use std::time::Instant;

/// Returns the peak resident set size in kB (`VmHWM` in `/proc/self/status`), 0 if absent.
fn peak_rss_kb() -> u64 {
    let status = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
    status
        .lines()
        .find(|l| l.starts_with("VmHWM:"))
        .and_then(|l| l.split_whitespace().nth(1))
        .and_then(|n| n.parse().ok())
        .unwrap_or(0)
}

/// Times each file alone, `iters` runs per phase, and prints one line per file and phase:
/// phase, bytes, tokens, ns/token, ns/byte, then the path.
fn per_file(paths: &[String], sources: &[String], iters: usize, lex: bool, parse: bool) {
    let phases: &[&str] = if lex {
        &["lex"]
    } else if parse {
        &["parse", "parse_values"]
    } else {
        &[
            "lex+parse",
            "lex",
            "parse",
            "lex+parse_values",
            "parse_values",
        ]
    };
    let mut p = Parser::new();
    let mut tk: Vec<Spanned<Tok>> = Vec::new();
    let mut stacks = generated::Stacks::new();
    for ph in phases {
        for (path, s) in paths.iter().zip(sources) {
            let mut ts = Vec::new();
            let _ = generated::tokenize(s, &mut ts);
            let ntoks = ts.len();
            let t = Instant::now();
            let mut acc = 0usize;
            for _ in 0..iters {
                match *ph {
                    "lex" => {
                        tk.clear();
                        let _ = black_box(generated::tokenize(black_box(s), &mut tk));
                        acc += tk.len();
                    }
                    "parse" => {
                        let _ =
                            black_box(generated::parse(black_box(&ts), &mut p.stack, &mut p.nodes));
                        acc += p.nodes.len();
                    }
                    "lex+parse_values" => {
                        tk.clear();
                        if generated::tokenize(black_box(s), &mut tk).is_ok() {
                            if let Ok(v) = generated::parse_values(&tk, &mut stacks) {
                                acc += v.policies.len();
                            }
                        }
                    }
                    "parse_values" => {
                        if let Ok(v) =
                            black_box(generated::parse_values(black_box(&ts), &mut stacks))
                        {
                            acc += v.policies.len();
                        }
                    }
                    _ => {
                        black_box(p.parse(black_box(s), &mut tk).is_ok());
                        acc += p.nodes.len();
                    }
                }
            }
            let per = t.elapsed().as_nanos() as f64 / iters as f64;
            println!(
                "perfile phase={ph} bytes={} tokens={ntoks} ns/token={} ns/byte={} acc={acc} file={path}",
                s.len(),
                per / ntoks as f64,
                per / s.len() as f64
            );
        }
    }
}

fn main() {
    let paths: Vec<String> = std::env::args().skip(1).collect();
    let sources: Vec<String> = paths
        .iter()
        .map(|p| std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{p}: {e}")))
        .collect();
    let total_bytes: usize = sources.iter().map(|s| s.len()).sum();
    println!("corpus: {} policies, {} bytes", sources.len(), total_bytes);

    let mut p = Parser::new();
    let mut tk: Vec<Spanned<Tok>> = Vec::new();
    let ok = sources
        .iter()
        .filter(|s| p.parse(s, &mut tk).is_ok())
        .count();
    println!("parsed OK: {}/{}", ok, sources.len());
    let iters: usize = std::env::var("BENCH_ITERS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(2000);
    let total_toks: usize = sources
        .iter()
        .map(|s| {
            let mut v = Vec::new();
            let _ = generated::tokenize(s, &mut v);
            v.len()
        })
        .sum();
    if std::env::var("BENCH_PER_FILE").is_ok() {
        per_file(
            &paths,
            &sources,
            iters,
            std::env::var("BENCH_LEX_ONLY").is_ok(),
            std::env::var("BENCH_PARSE_ONLY").is_ok(),
        );
        return;
    }
    let total = (iters * sources.len()) as f64;
    let report = |name: &str, ns: f64, acc: usize| {
        let per = ns / 1000.0 / total;
        let mbs = (total_bytes * iters) as f64 / (ns / 1e9) / 1e6;
        println!("[{name}] per policy: {per:.3} us, {mbs:.1} MB/s (acc={acc})");
        let phase = match name {
            "lex+parse, reused buffers" => "lex+parse",
            "lex+parse, fresh buffers" => "lex+parse-fresh",
            "lex only" => "lex",
            "parse only" => "parse",
            "lex+parse_values (CST built and dropped)" => "lex+parse_values",
            _ => "parse_values",
        };
        let per_iter = ns / iters as f64;
        println!(
            "cedar-rust phase={phase} iters={iters} bytes={total_bytes} tokens={total_toks} ns/token={} ns/byte={} MB/s={} peak_rss_kB={}",
            per_iter / total_toks as f64,
            per_iter / total_bytes as f64,
            total_bytes as f64 / per_iter * 1000.0,
            peak_rss_kb()
        );
    };

    // `BENCH_LEX_ONLY=1`: only the lexer, for profiling.
    if std::env::var("BENCH_LEX_ONLY").is_ok() {
        let mut toks: Vec<Spanned<Tok>> = Vec::new();
        let t = Instant::now();
        let mut acc = 0usize;
        for _ in 0..iters {
            for s in &sources {
                toks.clear();
                let _ = black_box(generated::tokenize(black_box(s), &mut toks));
                acc += toks.len();
            }
        }
        report("lex only", t.elapsed().as_nanos() as f64, acc);
        return;
    }
    let parse_only = std::env::var("BENCH_PARSE_ONLY").is_ok();

    // lex + parse, reusing buffers
    if !parse_only {
        let t = Instant::now();
        let mut acc = 0usize;
        for _ in 0..iters {
            for s in &sources {
                black_box(p.parse(black_box(s), &mut tk).is_ok());
                acc += p.nodes.len();
            }
        }
        report(
            "lex+parse, reused buffers",
            t.elapsed().as_nanos() as f64,
            acc,
        );

        // lex + parse, fresh allocations per policy
        let t = Instant::now();
        let mut acc = 0usize;
        for _ in 0..iters {
            for s in &sources {
                let mut q = Parser::new();
                let mut qt = Vec::new();
                black_box(q.parse(black_box(s), &mut qt).is_ok());
                acc += q.nodes.len();
            }
        }
        report(
            "lex+parse, fresh buffers",
            t.elapsed().as_nanos() as f64,
            acc,
        );

        // lex only
        let mut toks: Vec<Spanned<Tok>> = Vec::new();
        let t = Instant::now();
        let mut acc = 0usize;
        for _ in 0..iters {
            for s in &sources {
                toks.clear();
                let _ = black_box(generated::tokenize(black_box(s), &mut toks));
                acc += toks.len();
            }
        }
        report("lex only", t.elapsed().as_nanos() as f64, acc);
    }

    // parse only, from pre-lexed tokens
    let lexed: Vec<Vec<Spanned<Tok>>> = sources
        .iter()
        .map(|s| {
            let mut v = Vec::new();
            let _ = generated::tokenize(s, &mut v);
            v
        })
        .collect();
    let t = Instant::now();
    let mut acc = 0usize;
    for _ in 0..iters {
        for ts in &lexed {
            let _ = black_box(generated::parse(black_box(ts), &mut p.stack, &mut p.nodes));
            acc += p.nodes.len();
        }
    }
    report("parse only", t.elapsed().as_nanos() as f64, acc);

    // The Rust actions of `cedar.lig`: lex + parse_values, building and dropping the CST.
    let mut stacks = generated::Stacks::new();
    if !parse_only {
        let mut toks: Vec<Spanned<Tok>> = Vec::new();
        let t = Instant::now();
        let mut acc = 0usize;
        for _ in 0..iters {
            for s in &sources {
                toks.clear();
                if generated::tokenize(black_box(s), &mut toks).is_ok() {
                    if let Ok(policies) = generated::parse_values(&toks, &mut stacks) {
                        acc += policies.policies.len();
                    }
                }
            }
        }
        report(
            "lex+parse_values (CST built and dropped)",
            t.elapsed().as_nanos() as f64,
            acc,
        );
    }

    let t = Instant::now();
    let mut acc = 0usize;
    for _ in 0..iters {
        for ts in &lexed {
            if let Ok(policies) = black_box(generated::parse_values(black_box(ts), &mut stacks)) {
                acc += policies.policies.len();
            }
        }
    }
    report("parse_values only", t.elapsed().as_nanos() as f64, acc);
}
