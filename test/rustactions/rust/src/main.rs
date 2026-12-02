//! Smoke test of the Rust actions in `rustactions.lig`: parses each file argument with
//! `parse_values` and exits with an error unless every file parses. For a file `X.rast` with
//! a sibling `X.expected`, it also renders the spans of every `marked` statement and compares
//! them with that file, and checks that each node and list span is a node span of the trace.
mod ast;
mod generated;
use generated::*;

fn render(stmts: &std::collections::VecDeque<ast::Stmt<'_>>) -> (String, Vec<Span>) {
    let mut out = String::new();
    let mut spans = Vec::new();
    for s in stmts {
        if let ast::Stmt::Marked(n, l, e) = s {
            out.push_str(&format!(
                "node={}..{} list={}..{} expr={}..{}\n",
                n.start, n.end, l.start, l.end, e.start, e.end
            ));
            spans.push(*n);
            spans.push(*l);
        }
    }
    (out, spans)
}

fn main() {
    let mut failed = false;
    for path in std::env::args().skip(1) {
        let src = std::fs::read_to_string(&path).unwrap();
        let mut toks = Vec::new();
        let mut stacks = Stacks::new();
        let ok = tokenize(&src, &mut toks).is_ok() && {
            // `parse` (the trace) and `parse_values` are separate copies of the LR loop: they
            // must agree.
            let (mut stack, mut nodes) = (Vec::new(), Vec::new());
            let trace = parse(&toks, &mut stack, &mut nodes);
            let values = parse_values(&toks, &mut stacks);
            match (trace, values) {
                (Ok(()), Ok(p)) => {
                    println!("{path}: {} statements", p.stmts.len());
                    let expected = std::path::Path::new(&path).with_extension("expected");
                    match std::fs::read_to_string(&expected) {
                        Err(_) => true,
                        Ok(want) => {
                            let (got, spans) = render(&p.stmts);
                            let in_trace = spans.iter().all(|sp| {
                                nodes.iter().any(|n| {
                                    n.kind & PROD_FLAG != 0
                                        && n.start == sp.start
                                        && n.end == sp.end
                                })
                            });
                            if got != want {
                                println!("{path}: spans differ from {}:\n{got}", expected.display());
                                false
                            } else if !in_trace {
                                println!("{path}: a value span is not a node span of the trace");
                                false
                            } else {
                                true
                            }
                        }
                    }
                }
                (a, b) => {
                    println!("{path}: failed or mismatch: {a:?} {:?}", b.err());
                    false
                }
            }
        };
        failed |= !ok;
    }
    if failed {
        std::process::exit(1);
    }
}
