//! The hand-written AST of the Rust actions in the `asm` grammar. It borrows its strings
//! from the source text.



#[derive(Debug, Clone, PartialEq)]
pub enum Lit<'a> {
    Dec(u64),
    Hex(&'a str),
    Bin(&'a str),
    Real(&'a str),
    Neg(Box<Lit<'a>>),
}

#[derive(Debug, Clone, PartialEq)]
pub enum Ix<'a> {
    Reg(&'a str),
    Var(&'a str),
    Lit(u64),
    Add(Box<Ix<'a>>, Box<Ix<'a>>),
    Mul(Box<Ix<'a>>, Box<Ix<'a>>),
}

#[derive(Debug, Clone, PartialEq)]
pub enum Operand<'a> {
    GReg(&'a str),
    VReg(&'a str),
    VPair(&'a str),
    PReg(&'a str),
    Addr(&'a str),
    SymAddr(&'a str, u64),
    Imm(Lit<'a>),
    Sym(&'a str),
    Tensor(&'a str, Vec<Ix<'a>>),
    RegSet(Vec<&'a str>),
}

#[derive(Debug, Clone, PartialEq)]
pub struct Instr<'a> {
    pub op: &'a str,
    pub ty: Option<&'a str>,
    pub args: Vec<Operand<'a>>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Entry<'a> {
    Label(&'a str),
    Mark(u64),
    Align(u64),
    Instr(Instr<'a>),
}

#[derive(Debug, Clone, PartialEq)]
pub enum Value<'a> {
    Num(u64),
    Neg(u64),
    Hex(&'a str),
    Real(&'a str),
    Str(&'a str),
    Id(&'a str),
    List(Vec<Value<'a>>),
}

#[derive(Debug, Clone, PartialEq)]
pub struct BufDecl<'a> {
    pub name: &'a str,
    pub ty: &'a str,
    pub dims: Vec<u64>,
    pub place: Option<&'a str>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct ConstDecl<'a> {
    pub name: &'a str,
    pub ty: &'a str,
    pub dims: Vec<u64>,
    pub init: Value<'a>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Grid<'a> {
    pub name: &'a str,
    pub rows: Vec<Vec<u64>>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Setting<'a> {
    pub key: &'a str,
    pub value: Value<'a>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Link<'a> {
    pub name: &'a str,
    pub members: Vec<&'a str>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Section<'a> {
    Arch(&'a str),
    Unit(u64),
    Entry(&'a str),
    Buffers(Vec<BufDecl<'a>>),
    Params(Vec<BufDecl<'a>>),
    Temps(Vec<BufDecl<'a>>),
    Consts(Vec<ConstDecl<'a>>),
    Layout(Vec<Grid<'a>>),
    Groups(Vec<Vec<u64>>),
    Settings(Vec<Setting<'a>>),
    Links(Vec<Link<'a>>),
    CodeVec(Vec<Entry<'a>>),
}

pub type Program<'a> = Vec<Section<'a>>;
