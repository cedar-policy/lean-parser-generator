//! The text dump of `AsmDump.lean`, byte for byte, for the Rust AST.

use crate::ast::*;
use std::fmt::Write;

fn join<I: IntoIterator<Item = String>>(sep: &str, xs: I) -> String {
    xs.into_iter().collect::<Vec<_>>().join(sep)
}

fn nat_list<'b, I: IntoIterator<Item = &'b u64>>(xs: I) -> String {
    format!("[{}]", join(",", xs.into_iter().map(|n| n.to_string())))
}

fn lit(l: &Lit) -> String {
    match l {
        Lit::Dec(n) => format!("d{n}"),
        Lit::Hex(s) => format!("h{s}"),
        Lit::Bin(s) => format!("b{s}"),
        Lit::Real(s) => format!("r{s}"),
        Lit::Neg(l) => format!("-({})", lit(l)),
    }
}

fn ix(i: &Ix) -> String {
    match i {
        Ix::Reg(r) | Ix::Var(r) => r.to_string(),
        Ix::Lit(n) => n.to_string(),
        Ix::Add(a, b) => format!("({}+{})", ix(a), ix(b)),
        Ix::Mul(a, b) => format!("({}*{})", ix(a), ix(b)),
    }
}

fn operand(o: &Operand) -> String {
    match o {
        Operand::GReg(r) => format!("G({r})"),
        Operand::VReg(r) => format!("V({r})"),
        Operand::VPair(r) => format!("VP({r})"),
        Operand::PReg(r) => format!("P({r})"),
        Operand::Addr(a) => format!("A({a})"),
        Operand::SymAddr(x, k) => format!("SA({x}+{k})"),
        Operand::Imm(l) => format!("I({})", lit(l)),
        Operand::Sym(x) => format!("S({x})"),
        Operand::Tensor(x, ixs) => format!("T({x}[{}])", join(";", ixs.iter().map(ix))),
        Operand::RegSet(rs) => format!("R{{{}}}", join(";", rs.iter().map(|r| r.to_string()))),
    }
}

fn entry(out: &mut String, e: &Entry) {
    match e {
        Entry::Label(l) => writeln!(out, "  label {l}"),
        Entry::Mark(n) => writeln!(out, "  mark {n}"),
        Entry::Align(n) => writeln!(out, "  align {n}"),
        Entry::Instr(i) => {
            write!(out, "  instr {} {}", i.op, i.ty.unwrap_or("-")).unwrap();
            if !i.args.is_empty() {
                write!(out, " {}", join(", ", i.args.iter().map(operand))).unwrap();
            }
            writeln!(out)
        }
    }
    .unwrap();
}

fn value(v: &Value) -> String {
    match v {
        Value::Num(n) => n.to_string(),
        Value::Neg(n) => format!("-{n}"),
        Value::Hex(s) | Value::Real(s) | Value::Str(s) | Value::Id(s) => s.to_string(),
        Value::List(vs) => format!("{{{}}}", join(",", vs.iter().map(value))),
    }
}

fn bufs(out: &mut String, head: &str, bs: &std::collections::VecDeque<BufDecl>) {
    writeln!(out, "{head}").unwrap();
    for b in bs {
        writeln!(out, "  buf {} {} {} {}", b.name, b.ty, nat_list(&b.dims), b.place.unwrap_or("-")).unwrap();
    }
}

pub fn render(p: &Program) -> String {
    let mut out = String::new();
    for s in p {
        match s {
            Section::Arch(x) => writeln!(out, "arch {x}").unwrap(),
            Section::Unit(n) => writeln!(out, "unit {n}").unwrap(),
            Section::Entry(x) => writeln!(out, "entry {x}").unwrap(),
            Section::Buffers(bs) => bufs(&mut out, "buffers", bs),
            Section::Params(bs) => bufs(&mut out, "params", bs),
            Section::Temps(bs) => bufs(&mut out, "temps", bs),
            Section::Consts(cs) => {
                writeln!(out, "consts").unwrap();
                for c in cs {
                    writeln!(out, "  const {} {} {} {}", c.name, c.ty, nat_list(&c.dims), value(&c.init)).unwrap();
                }
            }
            Section::Layout(gs) => {
                writeln!(out, "layout").unwrap();
                for g in gs {
                    writeln!(out, "  grid {} [{}]", g.name, join(",", g.rows.iter().map(nat_list))).unwrap();
                }
            }
            Section::Groups(rs) => {
                writeln!(out, "groups").unwrap();
                for r in rs {
                    writeln!(out, "  row {}", nat_list(r)).unwrap();
                }
            }
            Section::Settings(ss) => {
                writeln!(out, "settings").unwrap();
                for s in ss {
                    writeln!(out, "  kv {} {}", s.key, value(&s.value)).unwrap();
                }
            }
            Section::Links(ls) => {
                writeln!(out, "links").unwrap();
                for l in ls {
                    writeln!(out, "  link {} {}", l.name, join("+", l.members.iter().map(|m| m.to_string()))).unwrap();
                }
            }
            Section::CodeVec(es) => {
                writeln!(out, "code").unwrap();
                es.iter().for_each(|e| entry(&mut out, e));
            }
        }
    }
    out
}

pub fn records(p: &Program) -> usize {
    p.iter()
        .map(|s| match s {
            Section::CodeVec(es) => es.len(),
            _ => 0,
        })
        .sum()
}
