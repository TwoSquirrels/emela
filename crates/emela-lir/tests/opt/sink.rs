//! Tests for the sinking of reads into the branch that uses them (`emela_lir::opt::sink`).
//!
//! Programs are lowered with the Core IR optimisations off, so that the shape of each `match` is
//! the one written, and given to `opt::run_mid_with` with only this pass on. Every result must
//! pass the verifier, and once more after reference counting.
//!
//! That the programs still do the same is tested where they run:
//! `emela-codegen-c/tests/programs/guard_reads.emel`.

use crate::support;

use emela_core::{Module as CoreModule, Roots, TypeId, monomorphize_from};
use emela_lir::opt::{self, LirRules, Options, Stats};
use emela_lir::{
    Const, FnBuilder, Module, Term, Value, convert_closures, dump, dump_function, from_core,
    to_heap_with_options, verify,
};
use support::try_lower_with_opt;

const TREE: &str = "\
enum Tree {
  Leaf,
  Node(size: Int, left: Tree, right: Tree),
}

fn use2(a: Tree, b: Tree) -> Int { 1 }
fn ask(n: Int) -> Bool { n > 0 }
";

fn flow(src: &str) -> Module {
    let src = format!("{TREE}{src}");
    let core = try_lower_with_opt(
        &[("main.emel", &src)],
        Roots::All,
        emela_core::core_sources(),
        emela_core::bundled_files(),
        false,
    )
    .unwrap_or_else(|e| panic!("{e:#?}"));
    // Those of the bundled modules have a qualified name.
    let own = core.functions.iter().filter(|(_, f)| !f.name.contains('.'));
    let roots: Vec<_> = own.map(|(id, _)| id).collect();
    let (core, _) = monomorphize_from(&core, &roots);
    from_core(core).unwrap_or_else(|errors| panic!("conversion errors: {errors:#?}"))
}

fn only_sink(on: bool) -> Options {
    let mut rules = LirRules::none();
    rules.sink = on;
    Options { rules }
}

fn check(m: &Module) {
    if let Err(errors) = verify(m) {
        let lines: Vec<String> = errors.iter().map(ToString::to_string).collect();
        panic!("invalid LIR:\n{}\n{}", lines.join("\n"), dump(m));
    }
}

fn function(m: &Module) -> String {
    let (_, f) = m.functions.iter().find(|(_, f)| f.name == "f").unwrap();
    dump_function(m, f)
}

/// The function `f` of the program after the pass, with what the pass counted in the module.
fn sunk(src: &str) -> (String, Stats) {
    let mut m = flow(src);
    check_heap(m.clone());
    convert_closures(&mut m);
    let stats = opt::run_mid_with(&mut m, only_sink(true));
    check(&m);
    (function(&m), stats)
}

fn check_heap(mut m: Module) -> String {
    to_heap_with_options(&mut m, true, only_sink(true));
    check(&m);
    function(&m)
}

/// The text of `dump` before the first line with `mark`, and from there on.
fn split<'a>(dump: &'a str, mark: &str) -> (&'a str, &'a str) {
    let at = dump
        .find(mark)
        .unwrap_or_else(|| panic!("no {mark}:\n{dump}"));
    dump.split_at(at)
}

/// Checks that `read` is made once, after the first line with `mark`.
#[track_caller]
fn assert_after(dump: &str, mark: &str, read: &str) {
    let (before, after) = split(dump, mark);
    assert!(!before.contains(read), "{read} is before {mark}:\n{dump}");
    assert_eq!(after.matches(read).count(), 1, "{read}:\n{dump}");
}

/// Checks that `read` is made once, before the first line with `mark`.
#[track_caller]
fn assert_before(dump: &str, mark: &str, read: &str) {
    let (before, after) = split(dump, mark);
    assert_eq!(before.matches(read).count(), 1, "{read}:\n{dump}");
    assert!(!after.contains(read), "{read} is after {mark}:\n{dump}");
}

const GUARDED: &str = "\
fn f(t: Tree, heavy: Bool) -> Int {
  t match {
    Node(size:, left:, right:) where heavy -> use2(left, right) + size
    _ -> 0
  }
}
";

/// What only the body uses is read in the body, and the other path has no `dup` and no `drop`
/// for it.
#[test]
fn a_guard_that_fails_reads_nothing() {
    let (flow, stats) = sunk(GUARDED);
    for read in ["Node.size", "Node.left", "Node.right"] {
        assert_after(&flow, "if heavy", read);
    }
    assert_eq!((stats.sunk_reads, stats.sink_deopts), (3, 0));
    insta::assert_snapshot!(check_heap(self::flow(GUARDED)));
}

/// The flag switches the pass off, and `--no-opt` does.
#[test]
fn the_flag_switches_it_off() {
    let mut m = flow(GUARDED);
    convert_closures(&mut m);
    let before = dump(&m);
    let stats = opt::run_mid_with(&mut m, only_sink(false));
    assert_eq!((stats.sunk_reads, stats.sink_deopts), (0, 0));
    assert_eq!(opt::run_mid(&mut m, false).sunk_reads, 0);
    assert_eq!(dump(&m), before);
}

/// What the guard uses stays in front of it.
#[test]
fn a_binding_of_the_guard_stays() {
    let (flow, _) = sunk(
        "\
fn f(t: Tree) -> Int {
  t match {
    Node(size:, left:, right:) where size > 3 -> use2(left, right)
    _ -> 0
  }
}
",
    );
    assert_before(&flow, ">[i32] 3", "Node.size");
    assert_after(&flow, ">[i32] 3", "Node.left");
    assert_after(&flow, ">[i32] 3", "Node.right");
}

#[test]
fn tuples_and_lists() {
    let (flow, stats) = sunk(
        "\
fn f(p: (Tree, List[Tree]), a: Bool) -> Int {
  p match {
    (t, [x, ..rest]) where a -> use2(t, x) + List.length(rest)
    _ -> 0
  }
}
",
    );
    for read in ["tuple_get p%0#0", "list_head", "list_tail"] {
        assert_after(&flow, "if a%1", read);
    }
    assert_eq!(stats.sink_deopts, 0);
}

/// A read moves through the tests of a nested pattern, with the reads made from it.
#[test]
fn nested_patterns() {
    let (flow, _) = sunk(
        "\
fn f(t: Tree, a: Bool) -> Int {
  t match {
    Node(left: Node(left: x, ..), right: Node(right: y, ..), ..) where a -> use2(x, y)
    _ -> 0
  }
}
",
    );
    let (before, after) = split(&flow, "if a%1");
    // The two that are tested, and then the two that are bound.
    assert_eq!(before.matches("= field").count(), 2, "{flow}");
    assert_eq!(after.matches("= field").count(), 2, "{flow}");
}

/// The reads of a later arm move past the guards before it. One that two arms use stays: it is not
/// copied.
#[test]
fn several_arms() {
    let (flow, stats) = sunk(
        "\
fn f(t: Tree, u: Tree, a: Bool, b: Bool) -> Int {
  t match {
    Node(left:, size:, ..) where a -> use2(left, u) + size
    Node(right:, size:, ..) where b -> use2(right, u) + size
    _ -> 0
  }
}
",
    );
    let (first, second) = split(&flow, "if b%3");
    assert_after(first, "if a%2", "Node.left");
    assert_before(&flow, "if a%2", "Node.size");
    assert!(second.contains("Node.right"), "{flow}");
    assert_eq!(stats.sunk_reads, 2);
}

#[test]
fn the_guard_of_an_escape() {
    let (flow, _) = sunk(
        "\
error Bad(code: Int, tree: Tree)
fn bad(n: Int) -> Int fails Bad { fail Bad(code: n, tree: Leaf) }
fn f(n: Int, a: Bool) -> Int {
  bad(n) escape {
    Bad(tree:, ..) where a -> use2(tree, tree)
    Bad(code:, ..) -> code
  }
}
",
    );
    assert_after(&flow, "if a%1", "Bad.tree");
}

/// A read does not move past a call, a defect or the releases of a `with`.
#[test]
fn only_pure_statements_are_crossed() {
    for (guard, mark) in [
        ("ask(n)", "call ask"),
        ("10 / n > 1", "/[i32]"),
        ("with Shut { (use Gate).open() }", "protect"),
    ] {
        let (flow, stats) = sunk(&format!(
            "\
effect Gate {{ fn open() -> Bool }}
handler Shut: Gate {{
  init {{ Self }}
  release {{ dbg(\"released\") }}
  fn open() {{ False }}
}}
fn f(t: Tree, n: Int) -> Int {{
  t match {{
    Node(left:, right:, ..) where {guard} -> use2(left, right)
    _ -> 0
  }}
}}
"
        ));
        assert_before(&flow, mark, "Node.left");
        assert_eq!((stats.sunk_reads, stats.sink_deopts), (0, 2), "{flow}");
    }
}

/// `&&` is an `if` that gives a value.
#[test]
fn a_pure_branch_is_crossed() {
    let (flow, _) = sunk(
        "\
fn f(t: Tree, a: Bool, n: Int) -> Int {
  t match {
    Node(left:, right:, ..) where a && n > 3 -> use2(left, right)
    _ -> 0
  }
}
",
    );
    assert_after(&flow, ">[i32] 3", "Node.left");
}

/// A statement that takes the base would need a `dup` if the base were read after it.
#[test]
fn a_branch_that_gives_the_base_is_not_crossed() {
    let program = |other: &str| {
        format!(
            "\
fn f(t: Tree, u: Tree, a: Bool, b: Bool) -> Int {{
  t match {{
    Node(left:, ..) -> {{
      kept = if a {{ {other} }} else {{ u }}
      if b {{ use2(left, kept) }} else {{ use2(kept, kept) }}
    }}
    _ -> 0
  }}
}}
"
        )
    };
    let (flow, _) = sunk(&program("t"));
    assert_before(&flow, "if a%2", "Node.left");
    let (flow, _) = sunk(&program("Leaf"));
    assert_after(&flow, "if b%3", "Node.left");
}

/// A number alone is no reason to keep its base for longer.
#[test]
fn a_number_moves_only_with_its_base() {
    let (flow, stats) = sunk(
        "\
fn f(t: Tree, a: Bool) -> Int {
  t match {
    Node(size:, ..) where a -> size
    _ -> 0
  }
}
",
    );
    assert_before(&flow, "if a%1", "Node.size");
    assert_eq!((stats.sunk_reads, stats.sink_deopts), (0, 1));
}

/// A read does not move into a loop, where every turn would make it.
#[test]
fn a_loop_is_not_entered() {
    let mut core = CoreModule::new();
    let list = core.list(TypeId::INT);
    let mut b = FnBuilder::new(&core, "f");
    b.set_ret(TypeId::INT);
    let xs = b.param("xs", list);
    let head = b.assign("head", TypeId::INT, Value::ListHead(xs));
    let tail = b.assign("tail", list, Value::ListTail(xs));
    let i = b.var("i", TypeId::INT);
    let out = b.var("out", TypeId::INT);
    b.loop_(Some(out), vec![(i, head.into())], |b| {
        let r = b.var("r", TypeId::INT);
        b.if_(
            Some(r),
            i,
            |b| b.term(Term::Recur(vec![Const::Int(0).into()])),
            |b| {
                let next = b.assign("next", TypeId::INT, Value::ListHead(tail));
                b.term(Term::Yield(Some(next.into())));
            },
        );
        b.term(Term::Yield(Some(r.into())));
    });
    b.term(Term::Return(Some(out.into())));
    let f = b.finish();
    let mut m = Module::new(core);
    m.add(f);
    convert_closures(&mut m);
    let before = dump(&m);
    let stats = opt::run_mid_with(&mut m, only_sink(true));
    assert_eq!((stats.sunk_reads, stats.sink_deopts), (0, 1), "{before}");
    assert_eq!(dump(&m), before);
}
