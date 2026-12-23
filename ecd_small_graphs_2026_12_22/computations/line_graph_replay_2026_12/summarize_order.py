#!/usr/bin/env python3
"""Compare bounded Lean checks with the supplied per-graph line-graph data."""

import csv
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def rows(filename):
    with filename.open(encoding="ascii", newline="") as stream:
        yield from csv.DictReader(stream, delimiter="\t")


def graphs(filename):
    with filename.open(encoding="ascii") as stream:
        for record in stream:
            yield record.rstrip("\n")


def check(row, index, graph, n, m, expected):
    checks = [part.split("@")[0] for part in row["checked_bounds"].split(",")]
    actual = (int(row["input_index"]), row["graph6"], int(row["n"]), int(row["m"]),
              row["status"], checks)
    if actual != (index, graph, n, m, expected[-1].split(":")[1], expected):
        raise SystemExit(f"unexpected result at row {index}: {actual!r}")


def main():
    label, directory = sys.argv[1:]
    work = Path(directory)
    pairs = zip(graphs(work / "L_all.g6"), rows(work / "checked.tsv"), strict=True)
    total = 0
    if label == "reg5_12":
        for total, (graph, row) in enumerate(pairs, 1):
            check(row, total, graph, 30, 120, ["4:SAT"])
        if total != 7848:
            raise SystemExit(f"expected 7848 connected bases, got {total}")
        print(f"order 12: all {total} line graphs have a 4-ecd")
        return

    n = int(label)
    published = rows(HERE / f"results_n{n:02d}.tsv")
    bases = graphs(work / "base.g6")
    by_cut = 0
    for total, (base, result, (graph, row)) in enumerate(zip(bases, published, pairs, strict=True), 1):
        if (int(result["index"]), result["graph6_G"], ord(base[0]) - 63) != (total, base, n):
            raise SystemExit(f"base mismatch at row {total}")
        cut = int(result["cut_vertices"]) > 0
        by_cut += int(cut)
        if int(result["ecd_size_L"]) != (4 if cut else 3):
            raise SystemExit(f"cut-vertex claim fails at row {total}")
        expected = ["3:UNSAT", "4:SAT"] if cut else ["3:SAT"]
        check(row, total, graph, 2 * n, 6 * n, expected)
    if n % 2 == 0:
        data = zip(graphs(work / "base.g6"), rows(work / "class2.tsv"), strict=True)
        for i, (base, row) in enumerate(data, 1):
            check(row, i, base, n, 2 * n, ["2:UNSAT"])
    summary = (HERE / f"summary_n{n:02d}.txt").read_text(encoding="ascii").splitlines()
    if not total or f"graphs {total}" not in summary or f"with_cut_vertex {by_cut}" not in summary:
        raise SystemExit(f"count mismatch at order {n}")
    print(f"order {n}: {total} bases, {total - by_cut} index 3, {by_cut} index 4")


if __name__ == "__main__":
    main()
