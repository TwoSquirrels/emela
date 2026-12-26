//! Sinking of reads: a field, element, head or tail that only one branch uses is read in that
//! branch.
//!
//! A `match` reads what a pattern binds before it evaluates the guard. Where the guard is false,
//! a binding that only the body of the arm uses was read for nothing, and reference counting
//! (which runs later) gives the read a `dup` and that path a `drop`:
//!
//! ```text
//! l = field t Node.left          if heavy {
//! if heavy {                       l = field t Node.left
//!   … l …                 =>       … l …
//! } else {}                      } else {}
//! ```
//!
//! # Contract
//!
//! ```text
//! Rule ID: LIR sink
//! Theory: partial dead code elimination, for reads of immutable values
//! Equation: let x = read b in S; if c { e } else { e' } -> S; if c { let x = read b in e } else { e' }
//!           when x is used in e only (the same for an arm of a `switch`)
//! Preconditions: the module is at Stage::ClosuresConverted; the read is a `field`, `tuple_get`,
//!                `list_head`, `list_tail` or `as_error`; S is pure ([`Sink::crosses`]).
//! Postconditions: the read is the first statement of the innermost branch it can reach. No
//!                 statement is added or removed.
//! Preserves: evaluation order, effects, failures, defects, suspension points and the releases of
//!            `with`: the read does nothing observable, and the tests that make it valid still
//!            come before it.
//! Deopt: a read that several branches use stays (it is not copied), and so does one that would
//!        move past a call or an allocation, or into a loop or a `protect`, or that does not pay
//!        ([`Sink::pays`]).
//! Budget: none; a read only moves inwards.
//! Measures: [`Stats::sunk_reads`] and [`Stats::sink_deopts`] (reads used by one branch only that
//!           stayed).
//! ```

use rustc_hash::FxHashMap;

use super::Stats;
use crate::heap::view_base;
use crate::ir::{
    Function, Module, Operand, PrimOp, SeqId, Stmt, StmtId, SwitchOn, Term, Value, VarId,
};
use crate::repr::Repr;

/// Moves the reads of every function into the branches that use them.
pub(crate) fn run(m: &mut Module) -> Stats {
    let mut stats = Stats::default();
    for (_, f) in m.functions.iter_mut() {
        let Some(body) = f.body else {
            continue;
        };
        let mut sink = Sink {
            f,
            order: Vec::new(),
            parents: FxHashMap::default(),
            uses: FxHashMap::default(),
        };
        sink.scan(body);
        // An outer sequence comes before the ones nested in it, so a read that moved is seen again
        // with the reads of the sequence it moved to.
        for seq in std::mem::take(&mut sink.order) {
            sink.seq(seq, &mut stats);
        }
    }
    stats
}

struct Sink<'a> {
    f: &'a mut Function,
    /// Every sequence, an outer one before the ones nested in it.
    order: Vec<SeqId>,
    /// The sequence and the statement each nested sequence belongs to.
    parents: FxHashMap<SeqId, (SeqId, StmtId)>,
    /// The sequences that use each variable, once per use.
    uses: FxHashMap<VarId, Vec<SeqId>>,
}

impl Sink<'_> {
    fn scan(&mut self, id: SeqId) {
        self.order.push(id);
        let mut used = Vec::new();
        let mut nested = Vec::new();
        let seq = &self.f.seqs[id];
        for &s in &seq.stmts {
            let stmt = &self.f.stmts[s];
            stmt_uses(stmt, &mut used);
            nested.extend(children(stmt).into_iter().map(|c| (c, s)));
        }
        term_uses(&seq.term, &mut used);
        for v in used {
            self.uses.entry(v).or_default().push(id);
        }
        for (child, s) in nested {
            self.parents.insert(child, (id, s));
            self.scan(child);
        }
    }

    /// Moves the reads of one sequence until none moves: a read that moved can free the read it was
    /// made from, or make its base used in the branch.
    fn seq(&mut self, id: SeqId, stats: &mut Stats) {
        loop {
            let (mut moved, mut kept) = (0, 0);
            for i in (0..self.f.seqs[id].stmts.len()).rev() {
                let s = self.f.seqs[id].stmts[i];
                let Some((dst, base)) = self.read(s) else {
                    continue;
                };
                let path = self.path(id, dst);
                if !path.iter().any(|&(s, _)| self.branches(s)) {
                    continue;
                }
                let to = self.destination(id, i, base, &path);
                let Some(to) = to.filter(|&to| self.pays(dst, base, to)) else {
                    kept += 1;
                    continue;
                };
                self.f.seqs[id].stmts.remove(i);
                self.f.seqs[to].stmts.insert(0, s);
                let uses = self.uses.get_mut(&base).expect("the read uses its base");
                let used = uses.iter_mut().find(|u| **u == id);
                *used.expect("the read uses its base here") = to;
                moved += 1;
            }
            stats.sunk_reads += moved;
            if moved == 0 {
                stats.sink_deopts += kept;
                return;
            }
        }
    }

    /// Whether moving a read to `to` saves more than a load. A reference has a `dup`, and a `drop`
    /// on every other path. A number has neither, so it moves only where `base` is used anyway:
    /// otherwise `base` would live longer, and need a `drop` on every path, for the number alone.
    fn pays(&self, dst: VarId, base: VarId, to: SeqId) -> bool {
        self.f.vars[dst].repr == Repr::Ref
            || self.uses[&base].iter().any(|&at| {
                let outer = |id: &SeqId| self.parents.get(id).map(|&(parent, _)| parent);
                std::iter::successors(Some(at), outer).any(|id| id == to)
            })
    }

    /// The variable a read defines and the one it reads from.
    fn read(&self, s: StmtId) -> Option<(VarId, VarId)> {
        match &self.f.stmts[s] {
            Stmt::Let {
                dst: Some(dst),
                value:
                    value @ (Value::Field { .. }
                    | Value::TupleGet { .. }
                    | Value::ListHead(_)
                    | Value::ListTail(_)
                    | Value::AsError { .. }),
                ..
            } => Some((*dst, view_base(self.f, value)?)),
            _ => None,
        }
    }

    /// The statements around every use of `v`, with the sequence of each that has the uses, from
    /// `from` inwards. Empty when a use is in `from` itself or the uses part there.
    fn path(&self, from: SeqId, v: VarId) -> Vec<(StmtId, SeqId)> {
        let mut common: Option<Vec<(StmtId, SeqId)>> = None;
        for &at in self.uses.get(&v).into_iter().flatten() {
            let mut path = Vec::new();
            let mut cur = at;
            while cur != from {
                let (parent, s) = self.parents[&cur];
                path.push((s, cur));
                cur = parent;
            }
            path.reverse();
            match &mut common {
                None => common = Some(path),
                Some(c) => {
                    let same = c.iter().zip(&path).take_while(|(a, b)| a == b).count();
                    c.truncate(same);
                }
            }
        }
        common.unwrap_or_default()
    }

    fn branches(&self, s: StmtId) -> bool {
        matches!(self.f.stmts[s], Stmt::If { .. } | Stmt::Switch { .. })
    }

    /// The innermost branch on `path` that a read of `base`, statement `i` of `from`, can move to.
    fn destination(
        &self,
        from: SeqId,
        i: usize,
        base: VarId,
        path: &[(StmtId, SeqId)],
    ) -> Option<SeqId> {
        let mut found = None;
        let (mut seq, mut start) = (from, i + 1);
        for &(s, inner) in path {
            let between = self.f.seqs[seq].stmts[start..].iter();
            let mut between = between.take_while(|&&t| t != s);
            if !between.all(|&t| self.crosses(t, base, false)) {
                break;
            }
            match &self.f.stmts[s] {
                Stmt::If { .. } | Stmt::Switch { .. } => found = Some(inner),
                Stmt::Block { .. } => {}
                _ => break,
            }
            (seq, start) = (inner, 0);
        }
        found
    }

    /// Whether a read of `base` may move past the statement: it is pure, so that `base` does not
    /// stay alive during a call or an allocation, and does not give `base` away, which would then
    /// need a `dup`.
    ///
    /// A branch of an `if` or `switch` that does not end with `yield` leaves for good, so the read
    /// does not pass it. `all` is whether such branches count too: one can end at the end of a
    /// block that is crossed as a whole.
    fn crosses(&self, s: StmtId, base: VarId, all: bool) -> bool {
        let stmt = &self.f.stmts[s];
        let all = match stmt {
            Stmt::Let { value, .. } => return is_simple(value),
            Stmt::If { .. } | Stmt::Switch { .. } => all,
            Stmt::Block { .. } => true,
            _ => return false,
        };
        children(stmt).into_iter().all(|c| {
            let seq = &self.f.seqs[c];
            let leaves = !all && !matches!(seq.term, Term::Yield(_));
            let mut given = Vec::new();
            term_uses(&seq.term, &mut given);
            leaves
                || !given.contains(&base) && seq.stmts.iter().all(|&s| self.crosses(s, base, all))
        })
    }
}

/// Whether the value is a constant, a read, or a calculation without a defect.
fn is_simple(v: &Value) -> bool {
    match v {
        Value::Const(_)
        | Value::Field { .. }
        | Value::Tag(_)
        | Value::TupleGet { .. }
        | Value::ListIsEmpty(_)
        | Value::ListHead(_)
        | Value::ListTail(_)
        | Value::EnvGet { .. }
        | Value::EvLookup { .. }
        | Value::IsError { .. }
        | Value::AsError { .. } => true,
        // A constructor without fields is static.
        Value::Make { args, .. } => args.is_empty(),
        Value::Prim { op, .. } => !matches!(op, PrimOp::Div | PrimOp::Rem),
        _ => false,
    }
}

/// The sequences nested in a statement.
fn children(s: &Stmt) -> Vec<SeqId> {
    match s {
        Stmt::If { then, else_, .. } => vec![*then, *else_],
        Stmt::Switch { cases, default, .. } => {
            cases.iter().map(|c| c.body).chain(*default).collect()
        }
        Stmt::Loop { body, .. } | Stmt::Block { body, .. } => vec![*body],
        Stmt::Protect { body, cleanup, .. } => vec![*body, *cleanup],
        Stmt::Let { .. } | Stmt::Dup(_) | Stmt::Drop(_) => Vec::new(),
    }
}

/// The variables a statement uses, not the ones of the sequences nested in it.
fn stmt_uses(s: &Stmt, used: &mut Vec<VarId>) {
    match s {
        Stmt::Let { value, .. } => value.for_each_var(|v| used.push(v)),
        Stmt::If { cond, .. } => used.extend(operand_var(cond)),
        Stmt::Switch { on, .. } => {
            let (SwitchOn::Tag(v) | SwitchOn::Lit(v)) = on;
            used.push(*v);
        }
        Stmt::Loop { inits, .. } => used.extend(inits.iter().filter_map(operand_var)),
        Stmt::Block { .. } | Stmt::Protect { .. } => {}
        Stmt::Dup(v) | Stmt::Drop(v) => used.push(*v),
    }
}

fn term_uses(t: &Term, used: &mut Vec<VarId>) {
    match t {
        Term::Yield(v) | Term::Return(v) | Term::Break { value: v, .. } => {
            used.extend(v.iter().filter_map(operand_var));
        }
        Term::Fail(v) | Term::Defect(v, _) => used.extend(operand_var(v)),
        Term::Recur(args) => used.extend(args.iter().filter_map(operand_var)),
        Term::Unwind | Term::Unreachable => {}
    }
}

fn operand_var(o: &Operand) -> Option<VarId> {
    match o {
        Operand::Var(v) => Some(*v),
        Operand::Const(_) => None,
    }
}
