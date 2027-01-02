#!/usr/bin/env python3
"""Builds every implementation, checks that the outputs agree, and measures them in random order.

    ./run.py                      all problems, 5 rounds
    ./run.py --rounds 3 n-body    a quick look at one problem
"""
import argparse, json, os, platform, random, shutil, statistics, subprocess, sys, tempfile, time
from datetime import datetime
from pathlib import Path

ROOT = Path(__file__).resolve().parent
BUILD = ROOT / "build"
LAUNCH = BUILD / "launch"
CC = os.environ.get("EMELA_CC", "").strip() or "cc"
WASMTIME = os.environ.get("EMELA_WASMTIME") or "wasmtime"
# The flags `emela build --target native` gives the C compiler (CC_FLAGS of emela-driver).
C_FLAGS = ["-std=c11", "-O2", "-ffp-contract=off", "-fno-strict-aliasing", "-pthread"]
CPU_FLAG = "-mcpu=native" if platform.machine() in ("arm64", "aarch64") else "-march=native"
C_FAST_FLAGS = ["-std=c11", "-O3", CPU_FLAG]

SIZES = {
    "n-body": [500_000, 1_000_000, 2_000_000],
    "fannkuch-redux": [8, 9, 10],
    "binary-trees": [12, 14, 16],
}
# Programs that do nothing, measured for their startup. The problems open `Process`, which alone makes
# JS load more modules, so their startup is that of `empty-process` in the languages that have it.
STARTUP = ["empty", "empty-process"]
# Builds known to fail: `--bmf` leaves them out instead of stopping.
# n-body needs the external function `sqrt`, which the wasm target does not have.
KNOWN_FAILURES = {("n-body", "emela-wasm")}
LANGS = ["c", "c-fast", "js", "emela-native", "emela-js", "emela-wasm"]


def has_source(problem, lang):
    main = {"c": "c/main.c", "c-fast": "c/main.c", "js": "js/main.mjs"}.get(lang, "emela/src/main.emel")
    return (ROOT / "problems" / problem / main).exists()


def build(problem, lang, alloc_stats=False):
    """Returns (command, seconds, bytes, error). The command lacks the size."""
    src, out = ROOT / "problems" / problem, BUILD / problem / (lang + "-alloc-stats" * alloc_stats)
    shutil.rmtree(out, ignore_errors=True)
    out.mkdir(parents=True)
    if lang == "js":
        return ["node", str(src / "js/main.mjs")], None, None, None
    env = dict(os.environ)
    if alloc_stats:
        env["EMELA_CC_ARGS"] = env.get("EMELA_CC_ARGS", "") + " -DEMELA_ALLOC_STATS"
    if lang in ("c", "c-fast"):
        flags = C_FLAGS if lang == "c" else C_FAST_FLAGS
        artifact = out / "main"
        build_cmd, run = [CC, *flags, str(src / "c/main.c"), "-o", str(artifact), "-lm"], [str(artifact)]
    else:
        target = lang.removeprefix("emela-")
        build_cmd = ["emela", "build", "--target", target, "--out-dir", str(out), str(src / "emela")]
        artifact = out / {"native": "main", "js": "main.mjs", "wasm": "main.wasm"}[target]
        run = {"native": [], "js": ["node"], "wasm": [WASMTIME, "run", "-S", "p3=y"]}[target] + [str(artifact)]
    start = time.perf_counter()
    done = subprocess.run(build_cmd, capture_output=True, text=True, env=env)
    seconds = time.perf_counter() - start
    if done.returncode != 0:
        return None, seconds, None, (done.stderr or done.stdout).strip().splitlines()[0]
    # The JS target also writes the runtime and the host modules that `main.mjs` imports.
    files = out.rglob("*.mjs") if lang == "emela-js" else [artifact]
    return run, seconds, sum(f.stat().st_size for f in files), None


def build_launcher():
    BUILD.mkdir(exist_ok=True)
    subprocess.run([CC, "-O2", str(ROOT / "launch.c"), "-o", str(LAUNCH)], check=True)


def run_once(command):
    """Returns (stdout, wall seconds, CPU seconds, peak bytes)."""
    with tempfile.TemporaryFile() as out, tempfile.NamedTemporaryFile() as usage:
        code = subprocess.run([str(LAUNCH), usage.name, *command], stdout=out).returncode
        if code != 0:
            sys.exit(f"exit code {code}: {' '.join(command)}")
        out.seek(0)
        wall, cpu, peak = usage.read().split()
        return out.read().decode(), float(wall), float(cpu), int(peak)


def count_allocations(problem, sizes):
    """Returns the number of objects the native program allocates at each size, which does not vary."""
    command, _, _, error = build(problem, "emela-native", alloc_stats=True)
    if error:
        sys.exit(f"{problem} with allocation statistics: {error}")
    counts = {}
    for n in sizes:
        done = subprocess.run([*command, str(n)], capture_output=True, text=True, check=True)
        parts = done.stderr.split("emela-alloc-total ")
        counts[n] = int(parts[1].splitlines()[0]) if len(parts) > 1 else 0
    return counts


def version(*command):
    done = subprocess.run(command, capture_output=True, text=True)
    return (done.stdout or done.stderr).strip().splitlines()[0]


def cpu():
    if sys.platform == "darwin":
        return version("sysctl", "-n", "machdep.cpu.brand_string")
    for line in Path("/proc/cpuinfo").read_text().splitlines():
        if line.startswith("model name"):
            return line.split(":", 1)[1].strip()
    return platform.machine()


def summarize(samples):
    walls = [s[0] for s in samples]
    q = statistics.quantiles(walls, n=4) if len(walls) > 1 else [walls[0]] * 3
    return {"median": statistics.median(walls), "min": min(walls), "q1": q[0], "q3": q[2],
            "cpu": statistics.median(s[1] for s in samples),
            "peak": statistics.median(s[2] for s in samples), "samples": walls}


def ratio(data, by_lang, lang, control):
    """The ratio of the medians after subtracting the startup of each. None if there is no control,
    or if either ends within its startup."""
    def net(l):
        empty, process = (data["problems"][p]["runs"]["0"] for p in STARTUP)
        return by_lang[l]["median"] - (process.get(l) or empty[l])["median"]

    if control not in by_lang or min(net(lang), net(control)) <= 0:
        return None
    return net(lang) / net(control)


def report(data):
    lines = ["# " + data["date"], ""]
    lines += [f"- {k}: {v}" for k, v in data["env"].items()]
    lines += [f"- rounds: {data['rounds']}", "",
              "`vs C` and `vs JS` are ratios of the medians after subtracting the startup of each: that of "
              "`empty-process` for Emela, and of `empty` for the others."]
    for problem, p in data["problems"].items():
        lines += ["", f"## {problem}", "",
                  "| | size | median ms | q1–q3 | vs C | vs JS | peak MB | allocations |",
                  "|---|---|---|---|---|---|---|---|"]
        for size, by_lang in p["runs"].items():
            for lang, s in by_lang.items():
                ratios = [None if problem in STARTUP else ratio(data, by_lang, lang, c) for c in ("c", "js")]
                vs_c, vs_js = ("" if r is None else f"{r:.2f}" for r in ratios)
                lines.append(f"| {lang} | {size} | {s['median'] * 1e3:.1f} | {s['q1'] * 1e3:.1f}–{s['q3'] * 1e3:.1f} "
                             f"| {vs_c} | {vs_js} | {s['peak'] / 1e6:.1f} | {s.get('allocations', '')} |")
        lines += ["", "| | build s | artifact KB |", "|---|---|---|"]
        for lang, b in p["builds"].items():
            if b["error"]:
                lines.append(f"| {lang} | not built: {b['error']} | |")
            elif b["seconds"] is not None:
                lines.append(f"| {lang} | {b['seconds']:.2f} | {b['bytes'] / 1e3:.1f} |")
    return "\n".join(lines) + "\n"


def latency(s):
    """Bencher's `latency` is in nanoseconds."""
    return {"median": s["median"] * 1e9, "min": s["min"] * 1e9, "p25": s["q1"] * 1e9, "p75": s["q3"] * 1e9}


def bmf(data):
    """The results in the Bencher Metric Format v1 (https://bencher.dev/bmf.json)."""
    out = {}
    for problem, p in data["problems"].items():
        for lang, b in p["builds"].items():
            if lang == "c-fast" or b["error"]:
                continue
            emela = lang.startswith("emela-")
            by_size = {}
            # What does not depend on the size has no parameter. `build-time` is in seconds.
            if emela:
                by_size[None] = {"build-time": {"value": b["seconds"]}, "artifact-size": {"value": b["bytes"]}}
            for size, by_lang in p["runs"].items():
                s = by_lang[lang]
                measures = by_size.setdefault(None if problem in STARTUP else int(size), {})
                measures |= {"latency": latency(s), "peak-memory": {"value": s["peak"]}}
                if "allocations" in s:
                    measures["allocations"] = {"value": s["allocations"]}
                if emela and problem not in STARTUP:
                    for control in ("c", "js"):
                        if (r := ratio(data, by_lang, lang, control)) is not None:
                            measures[f"vs-{control}"] = {"value": r}
            out[f"{problem}/{lang}"] = [
                {"measures": m} if n is None else {"parameters": {"size": n}, "measures": m}
                for n, m in by_size.items()]
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("problems", nargs="*", metavar="problem", help=", ".join(SIZES))
    ap.add_argument("--rounds", type=int, default=5)
    ap.add_argument("--sizes", type=int, default=3, help="how many of the sizes, from the smallest")
    ap.add_argument("--no-c-fast", action="store_true", help="leave out `c-fast`")
    ap.add_argument("--bmf", type=Path, metavar="FILE",
                    help="also write the results for Bencher; an unexpected build error is then fatal")
    args = ap.parse_args()
    problems = args.problems or list(SIZES)
    if unknown := [p for p in problems if p not in SIZES]:
        ap.error(f"unknown problem: {', '.join(unknown)}")
    if args.rounds < 1 or not 1 <= args.sizes <= 3:
        ap.error("--rounds is at least 1 and --sizes is 1 to 3")

    env = {"cpu": cpu(), "os": f"{platform.system()} {platform.release()}", "emela": version("emela", "--version"),
           "cc": version(CC, "--version"), "node": version("node", "--version"),
           "wasmtime": version(WASMTIME, "--version"), "c flags": " ".join(C_FLAGS),
           "c-fast flags": " ".join(C_FAST_FLAGS), "EMELA_CC_ARGS": os.environ.get("EMELA_CC_ARGS", "")}
    data = {"date": datetime.now().strftime("%Y-%m-%d %H:%M"), "env": env, "rounds": args.rounds, "problems": {}}

    langs = [l for l in LANGS if not (args.no_c_fast and l == "c-fast")]
    sizes = {**{p: [0] for p in STARTUP}, **{p: SIZES[p][: args.sizes] for p in problems}}
    build_launcher()
    jobs = []
    for problem in sizes:
        builds = {}
        for lang in langs:
            if not has_source(problem, lang):
                continue
            command, seconds, size, error = build(problem, lang)
            builds[lang] = {"seconds": seconds, "bytes": size, "error": error}
            if error:
                print(f"{problem} {lang}: {error}", file=sys.stderr)
                if args.bmf and (problem, lang) not in KNOWN_FAILURES:
                    sys.exit(1)
                continue
            jobs += [(problem, n, lang, [*command, str(n)]) for n in sizes[problem]]
        data["problems"][problem] = {"builds": builds}

    # One unmeasured run of each: checks the outputs against the first language, and warms the file cache.
    expected = {}
    for problem, n, lang, command in jobs:
        text = run_once(command)[0]
        first, first_text = expected.setdefault((problem, n), (lang, text))
        if text != first_text:
            sys.exit(f"{problem} {n}: the output of {lang} differs from that of {first}")
    print("outputs agree", file=sys.stderr)
    allocations = {p: count_allocations(p, sizes[p]) for p in problems
                   if not data["problems"][p]["builds"]["emela-native"]["error"]}

    samples = {}
    for i in range(args.rounds):
        random.shuffle(jobs)
        for problem, n, lang, command in jobs:
            samples.setdefault((problem, n, lang), []).append(run_once(command)[1:])
        print(f"round {i + 1}/{args.rounds}", file=sys.stderr)

    for problem, p in data["problems"].items():
        p["runs"] = {
            str(n): {l: summarize(samples[problem, n, l]) for l in langs if (problem, n, l) in samples}
            for n in sizes[problem]}
        for n, count in allocations.get(problem, {}).items():
            p["runs"][str(n)]["emela-native"]["allocations"] = count

    results = ROOT / "results"
    results.mkdir(exist_ok=True)
    name = datetime.now().strftime("%Y%m%d-%H%M%S")
    (results / f"{name}.json").write_text(json.dumps(data, indent=1) + "\n")
    (results / f"{name}.md").write_text(report(data))
    print(results / f"{name}.md")
    if args.bmf:
        args.bmf.write_text(json.dumps(bmf(data), indent=1) + "\n")


if __name__ == "__main__":
    main()
