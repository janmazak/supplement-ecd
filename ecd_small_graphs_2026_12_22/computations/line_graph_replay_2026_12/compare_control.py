#!/usr/bin/env python3 -I
"""Compare the pipeline on orders 5, 7, 9, 10, 11, 12 with the Lean-checked replay.

Usage: compare_control.py LEAN_TSV WORK_DIR REPO_RESULTS_DIR

LEAN_TSV is the bundled lean_control_n5_12.tsv
(one row per line graph; checked_bounds such as "3:SAT@..." or "3:UNSAT@...,4:SAT@...").
WORK_DIR holds n05, n07, ... with L_all.g6 (line graphs in order).
REPO_RESULTS_DIR holds results_n05.tsv, ... with the pipeline's ecd_size_L column.
"""
import csv
import os
import sys

ORDERS = ["05", "07", "09", "10", "11", "12"]


def lean_rows(path):
    rows = []
    with open(path, encoding="ascii", newline="") as handle:
        for row in csv.DictReader(handle, delimiter="\t"):
            bounds = row["checked_bounds"]
            if "3:SAT" in bounds:
                index = 3
            elif "4:SAT" in bounds and "3:UNSAT" in bounds:
                index = 4
            else:
                raise SystemExit("unexpected checked_bounds: " + bounds)
            rows.append((row["graph6"], index))
    return rows


def pipeline_rows(work, results_dir):
    rows = []
    for order in ORDERS:
        with open(os.path.join(work, "n" + order, "L_all.g6"), encoding="ascii") as handle:
            graphs = [line.split()[0] for line in handle if line.strip()]
        with open(os.path.join(results_dir, "results_n" + order + ".tsv"), encoding="ascii") as handle:
            values = [int(r.split("\t")[3]) for r in handle.read().splitlines()[1:]]
        if len(graphs) != len(values):
            raise SystemExit("length mismatch for order " + order)
        rows.extend(zip(graphs, values))
    return rows


def main():
    lean = lean_rows(sys.argv[1])
    mine = pipeline_rows(sys.argv[2], sys.argv[3])
    print("lean_rows %d" % len(lean))
    print("pipeline_rows %d" % len(mine))
    if len(lean) != len(mine):
        raise SystemExit("row counts differ")
    same_graph = sum(1 for (a, _), (b, _) in zip(lean, mine) if a == b)
    same_index = sum(1 for (_, x), (_, y) in zip(lean, mine) if x == y)
    print("graph6_identical_in_order %d" % same_graph)
    print("index_identical_in_order %d" % same_index)
    print("lean_index_distribution " + ", ".join("%d:%d" % (k, sum(1 for _, x in lean if x == k)) for k in (3, 4)))
    print("pipeline_index_distribution " + ", ".join("%d:%d" % (k, sum(1 for _, x in mine if x == k)) for k in (3, 4)))
    if lean != mine or len(lean) != 294:
        raise SystemExit("line-graph control mismatch")


if __name__ == "__main__":
    main()
