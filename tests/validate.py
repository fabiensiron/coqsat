#!/usr/bin/env python3
"""End-to-end checks and small deterministic DIMACS benchmarks.

Usage: python3 tests/validate.py ./coqsat [--reference /path/to/picosat]
                                        [--runs N] [--plot timings.svg]
The reference solver is optional; without it, larger instances are timed but
their UNSAT answers cannot be independently cross-checked.
"""
import argparse
import hashlib
import itertools
import platform
import random
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from xml.sax.saxutils import escape


def dimacs(n, clauses):
    return f"p cnf {n} {len(clauses)}\n" + "".join(
        " ".join(map(str, clause)) + " 0\n" for clause in clauses
    )


def exhaustive(n, clauses):
    for values in itertools.product((False, True), repeat=n):
        if all(any(values[abs(lit) - 1] == (lit > 0) for lit in clause)
               for clause in clauses):
            return True
    return False


def read_answer(output, n, clauses):
    lines = output.splitlines()
    if lines == ["s UNSATISFIABLE"]:
        return False
    assert len(lines) == 2 and lines[0] == "s SATISFIABLE", lines
    literals = list(map(int, lines[1].split()[1:]))
    assert lines[1].split()[0] == "v" and literals[-1] == 0
    assert len(literals) == n + 1
    assert [abs(x) for x in literals[:-1]] == list(range(1, n + 1))
    values = [x > 0 for x in literals[:-1]]
    assert all(any(values[abs(lit) - 1] == (lit > 0) for lit in clause)
               for clause in clauses), lines
    return True


def timed_process(solver, filename, timeout=15):
    start = time.perf_counter()
    result = subprocess.run([str(solver), str(filename)], text=True,
                            capture_output=True, timeout=timeout)
    return result, time.perf_counter() - start


def run_coqsat(solver, filename, n, clauses, timeout=15):
    result, seconds = timed_process(solver, filename, timeout)
    assert result.returncode == 0, result.stderr
    return read_answer(result.stdout, n, clauses), seconds


def run(solver, n, clauses, timeout=15):
    text = dimacs(n, clauses)
    with tempfile.TemporaryDirectory() as folder:
        filename = Path(folder) / "case.cnf"
        filename.write_text(text)
        answer, seconds = run_coqsat(solver, filename, n, clauses, timeout)
    return answer, seconds, text


def invalid_inputs(solver):
    samples = (
        "", "1 0\n", "p cnf 1 1\n1\n", "p cnf 1 0\n1 0\n",
        "p cnf 1 1\n2 0\n", "p cnf 1 1\nx 0\n",
        "p cnf 1 1\n0\np cnf 1 0\n", "p cnf 1 1\n0x1 0\n",
        "p cnf 1000001 0\n",
    )
    with tempfile.TemporaryDirectory() as folder:
        filename = Path(folder) / "invalid.cnf"
        for sample in samples:
            filename.write_text(sample)
            result = subprocess.run([str(solver), str(filename)], text=True,
                                    capture_output=True, timeout=15)
            assert result.returncode != 0 and "UNSATISFIABLE" not in result.stdout, sample


def pigeonhole(pigeons, holes):
    cell = lambda p, h: p * holes + h + 1
    clauses = [[cell(p, h) for h in range(holes)] for p in range(pigeons)]
    clauses += [[-cell(p, h), -cell(q, h)]
                for h in range(holes) for p in range(pigeons) for q in range(p + 1, pigeons)]
    return pigeons * holes, clauses


def chain(n):
    # Propagates every variable; contradictory final unit makes the second case UNSAT.
    clauses = [[1]] + [[-i, i + 1] for i in range(1, n)]
    return n, clauses


def run_reference(reference, filename):
    result, seconds = timed_process(reference, filename)
    assert result.returncode in (10, 20), (result.returncode, result.stderr)
    if result.returncode == 10:
        assert "s SATISFIABLE" in result.stdout
    else:
        assert "s UNSATISFIABLE" in result.stdout
    return result.returncode == 10, seconds


def benchmark(solver, reference, label, n, clauses, runs):
    text = dimacs(n, clauses)
    solver_times, reference_times = [], []
    with tempfile.TemporaryDirectory() as folder:
        filename = Path(folder) / "case.cnf"
        filename.write_text(text)
        answer = None
        for _ in range(runs):
            current, seconds = run_coqsat(solver, filename, n, clauses)
            assert answer is None or current == answer, (label, "inconsistent solver answers")
            answer = current
            solver_times.append(seconds * 1000)
            if reference is not None:
                expected, seconds = run_reference(reference, filename)
                assert answer == expected, (label, "reference disagrees")
                reference_times.append(seconds * 1000)

    solver_ms = statistics.median(solver_times)
    reference_ms = statistics.median(reference_times) if reference_times else None
    comparison = "reference=not checked"
    if reference_ms is not None:
        comparison = f"reference={reference_ms:.3f} ms (agrees)"
    print(f"{label}: vars={n} clauses={len(clauses)} "
          f"sha256={hashlib.sha256(text.encode()).hexdigest()} "
          f"{'SAT' if answer else 'UNSAT'} solver={solver_ms:.3f} ms "
          f"{comparison}", flush=True)
    if runs > 1:
        samples = ", ".join(f"{ms:.3f}" for ms in solver_times)
        paired = ", ".join(f"{ms:.3f}" for ms in reference_times)
        print(f"  runs (ms): solver=[{samples}]"
              + (f" reference=[{paired}]" if reference_times else ""), flush=True)
    return label, solver_ms, reference_ms


def write_plot(path, timings, solver, reference):
    # A horizontal grouped bar chart with a common linear scale, as plain SVG.
    scale_max = max(ms for _, first, second in timings
                    for ms in (first, second) if ms is not None)
    left, width, top, row_height = 140, 440, 82, 58
    height = top + len(timings) * row_height + 22
    svg = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="690" height="{height}" '
        f'viewBox="0 0 690 {height}">',
        '<rect width="100%" height="100%" fill="white"/>',
        '<g font-family="sans-serif" font-size="13" fill="#202124">',
        '<text x="16" y="24" font-size="17">Median wall-clock time (ms)</text>',
        f'<text x="16" y="47" fill="#2263a7">Solver: {escape(solver.name)}</text>',
    ]
    if reference is not None:
        svg.append(f'<text x="320" y="47" fill="#a04b14">'
                   f'Reference: {escape(reference.name)}</text>')
    for tick in range(5):
        x = left + width * tick / 4
        svg.append(f'<line x1="{x}" x2="{x}" y1="{top - 5}" y2="{height - 22}" '
                   'stroke="#ddd"/>')
        svg.append(f'<text x="{x}" y="{height - 6}" text-anchor="middle">'
                   f'{scale_max * tick / 4:.2f}</text>')
    for i, (label, solver_ms, reference_ms) in enumerate(timings):
        y = top + i * row_height
        svg.append(f'<text x="16" y="{y + 15}">{escape(label)}</text>')
        for ms, offset, color in ((solver_ms, 0, "#2263a7"),
                                  (reference_ms, 20, "#a04b14")):
            if ms is None:
                continue
            pixels = width * ms / scale_max if scale_max else 0
            svg.append(f'<rect x="{left}" y="{y + offset}" width="{pixels:.2f}" '
                       f'height="15" fill="{color}"/>')
            svg.append(f'<text x="{left + pixels + 5:.2f}" y="{y + offset + 12}">'
                       f'{ms:.3f} ms</text>')
    path.write_text("\n".join([*svg, "</g>", "</svg>"]) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solver", type=Path)
    parser.add_argument("--reference", type=Path)
    parser.add_argument("--runs", type=int, default=1, help="timed runs per benchmark (default: 1)")
    parser.add_argument("--plot", type=Path, help="write a timing chart as SVG")
    args = parser.parse_args()
    if args.runs < 1:
        parser.error("--runs must be at least 1")
    solver = args.solver.resolve()
    reference = args.reference.resolve() if args.reference else None
    print(f"Python {platform.python_version()}; solver {solver}; "
          f"reference {reference or 'none'}", flush=True)

    invalid_inputs(solver)
    cases = [
        (0, []), (0, [[]]), (3, [[1], [-1, 2], [-2, 3]]),
        (3, [[1, 2], [-1, 3], [-1, -3]]), (1, [[1, 1], [-1, 1]]),
        (2, [[1], [-1]]), (4, []),
    ]
    rng = random.Random(20261128)
    literals = [-3, -2, -1, 1, 2, 3]
    for _ in range(100):
        cases.append((3, [[rng.choice(literals) for _ in range(rng.randrange(4))]
                          for _ in range(rng.randrange(7))]))
    for n, clauses in cases:
        actual, _, text = run(solver, n, clauses)
        assert actual == exhaustive(n, clauses), text
    print(f"{len(cases)} tiny instances match exhaustive enumeration; "
          "SAT models validate; malformed inputs fail", flush=True)

    benchmarks = [
        ("chain-40-sat", *chain(40)),
        ("chain-40-unsat", 40, chain(40)[1] + [[-40]]),
        ("php-4-3", *pigeonhole(4, 3)),
        ("php-5-4", *pigeonhole(5, 4)),
        ("php-4-4", *pigeonhole(4, 4)),
    ]
    print(f"Median of {args.runs} timed run(s) per benchmark (includes process startup).")
    timings = [benchmark(solver, reference, label, n, clauses, args.runs)
               for label, n, clauses in benchmarks]
    if args.plot is not None:
        write_plot(args.plot, timings, solver, reference)
        print(f"Timing chart: {args.plot}")


if __name__ == "__main__":
    try:
        main()
    except (AssertionError, OSError, subprocess.TimeoutExpired) as error:
        print(f"validation failed: {error}", file=sys.stderr)
        sys.exit(1)
