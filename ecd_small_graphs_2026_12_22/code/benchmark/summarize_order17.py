#!/usr/bin/env python3
"""Verify and summarize the retained order-17 publication benchmark data."""

from __future__ import annotations

import argparse
import csv
import hashlib
import io
import math
import re
from pathlib import Path
import statistics
import subprocess
import sys
from collections import defaultdict


FIELDS = (
    "kind",
    "solver",
    "dataset",
    "graph",
    "algorithm",
    "symmetry",
    "repetition",
    "base_vars",
    "base_clauses",
    "final_vars",
    "final_clauses",
    "result",
    "build_s",
    "symmetry_s",
    "solve_s",
    "validation_s",
    "total_s",
)
SOLVERS = ("CaDiCaL", "Clasp", "Kissat")
SYMMETRIES = ("breakid", "explicit", "none")
FORMULA_ALGORITHMS = ("bounded_k3", "bounded_k5", "unbounded")
INDEX_ALGORITHMS = ("bounded_U5_fallback", "current_unbounded_fallback")
DATASETS = {"positive": 100, "negative": 137}
EXPECTED_HASHES = {
    "positive": "401b04f338ebc58a847759ad20f796207fab4cc4a18487a35a466624a4dffb0f",
    "negative": "bc0b27da0ee7d5cb080b1a5cf1cbacc42aeddd95457f6bebb7b3fe516d6331b2",
}

# The values below are the manuscript's printed median, lower quartile, and
# upper quartile in milliseconds. The source-row checks ensure that the
# comparison stays tied to the actual two manuscript tables.
PAPER_INDEX = {
    ("positive", "backtracking", "single_run", "builtin"): (118.2, 106.7, 132.3),
    ("negative", "backtracking", "single_run", "builtin"): (63.7, 59.6, 72.8),
    ("positive", "Clasp", "bounded_k3", "none"): (0.4, 0.4, 0.4),
    ("positive", "Clasp", "bounded_k3", "explicit"): (0.5, 0.5, 0.6),
    ("positive", "Clasp", "bounded_k3", "breakid"): (2.5, 2.4, 2.6),
    ("negative", "Clasp", "bounded_k5", "none"): (846.8, 658.3, 1101.1),
    ("negative", "Clasp", "bounded_k5", "explicit"): (39.8, 34.1, 46.1),
    ("negative", "Clasp", "bounded_k5", "breakid"): (62.5, 51.8, 69.4),
    ("negative", "Clasp", "unbounded", "none"): (39.5, 35.1, 45.9),
    ("negative", "Clasp", "unbounded", "explicit"): (25.9, 23.0, 28.7),
    ("negative", "Clasp", "unbounded", "breakid"): (57.5, 51.8, 64.0),
}
PAPER_SCALING = {
    ("positive", "Clasp", "bounded_k3", "explicit"): (0.5, 0.5, 0.6),
    ("positive", "Clasp", "bounded_k5", "explicit"): (0.9, 0.9, 1.0),
    ("positive", "Clasp", "unbounded", "explicit"): (7.2, 7.1, 7.6),
    ("positive", "backtracking", "single_run", "builtin"): (118.2, 106.7, 132.3),
}


def expected_configurations() -> set[tuple[str, str, str, str]]:
    configs = {
        ("formula", solver, algorithm, symmetry)
        for solver in SOLVERS
        for algorithm in FORMULA_ALGORITHMS
        for symmetry in SYMMETRIES
    }
    configs.update(
        ("index", solver, algorithm, symmetry)
        for solver in SOLVERS
        for algorithm in INDEX_ALGORITHMS
        for symmetry in SYMMETRIES
    )
    configs.add(("index", "backtracking", "single_run", "builtin"))
    return configs


CONFIGURATIONS = expected_configurations()


def fail(message: str) -> None:
    raise SystemExit(message)


def decompress(path: Path) -> bytes:
    try:
        result = subprocess.run(
            ["zstd", "-q", "-d", "-c", str(path)],
            check=False,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
    except FileNotFoundError:
        fail("zstd is required to read the archived CSV files")
    if result.returncode:
        fail(f"zstd failed for {path}: {result.stderr.decode(errors='replace').strip()}")
    return result.stdout


def read_dataset(path: Path, dataset: str) -> dict[tuple[str, str, str, str], list[float]]:
    raw = decompress(path)
    digest = hashlib.sha256(raw).hexdigest()
    if digest != EXPECTED_HASHES[dataset]:
        fail(f"{path}: decompressed SHA-256 mismatch: {digest}")

    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as error:
        fail(f"{path}: CSV is not UTF-8: {error}")
    reader = csv.DictReader(io.StringIO(text, newline=""))
    if tuple(reader.fieldnames or ()) != FIELDS:
        fail(f"{path}: unexpected CSV columns")

    expected_graphs = set(range(DATASETS[dataset]))
    seen: set[tuple[str, str, str, str, int, int]] = set()
    values: dict[tuple[str, str, str, str], dict[int, list[float]]] = defaultdict(
        lambda: defaultdict(list)
    )
    row_count = 0
    for line_number, row in enumerate(reader, start=2):
        row_count += 1
        if row["dataset"] != dataset:
            fail(f"{path}:{line_number}: wrong dataset value {row['dataset']!r}")
        try:
            graph = int(row["graph"])
            repetition = int(row["repetition"])
            seconds = float(row["total_s"])
        except (TypeError, ValueError) as error:
            fail(f"{path}:{line_number}: invalid graph, repetition, or total_s: {error}")
        if graph not in expected_graphs or repetition not in range(3):
            fail(f"{path}:{line_number}: graph/repetition outside the expected range")
        if not math.isfinite(seconds) or seconds < 0:
            fail(f"{path}:{line_number}: invalid total_s value")
        config = (row["kind"], row["solver"], row["algorithm"], row["symmetry"])
        if config not in CONFIGURATIONS:
            fail(f"{path}:{line_number}: unexpected configuration {config}")
        item = (*config, graph, repetition)
        if item in seen:
            fail(f"{path}:{line_number}: duplicate graph/configuration/repetition {item}")
        seen.add(item)
        values[config][graph].append(seconds)

    expected_rows = DATASETS[dataset] * len(CONFIGURATIONS) * 3
    if row_count != expected_rows:
        fail(f"{path}: expected {expected_rows} rows, found {row_count}")
    expected_items = {
        (*config, graph, repetition)
        for config in CONFIGURATIONS
        for graph in expected_graphs
        for repetition in range(3)
    }
    if seen != expected_items:
        missing = next(iter(expected_items - seen), None)
        fail(f"{path}: measurement matrix is incomplete, first missing item {missing}")
    if any(len(repetitions) != 3 for graphs in values.values() for repetitions in graphs.values()):
        fail(f"{path}: each graph/configuration must have exactly three repetitions")

    return {
        config: [statistics.median(values[config][graph]) for graph in sorted(expected_graphs)]
        for config in CONFIGURATIONS
    }


def summarize(graph_medians: list[float]) -> tuple[float, float, float]:
    quartiles = statistics.quantiles(graph_medians, n=4, method="inclusive")
    return tuple(value * 1000 for value in (statistics.median(graph_medians), quartiles[0], quartiles[2]))


def manuscript_table_text(tex: str, label: str) -> str:
    marker = rf"\label{{{label}}}"
    label_position = tex.find(marker)
    if label_position < 0:
        fail(f"manuscript is missing table label {label}")
    start = tex.rfind(r"\begin{table}", 0, label_position)
    end = tex.find(r"\end{table}", label_position)
    if start < 0 or end < 0:
        fail(f"could not isolate manuscript table {label}")
    return re.sub(r"\s+", " ", tex[start : end + len(r"\end{table}")])


def check_manuscript_rows(tex: str) -> None:
    index_table = manuscript_table_text(tex, "tab:ecd-benchmark-index")
    scaling_table = manuscript_table_text(tex, "tab:ecd-benchmark-line-graphs")
    required_index_rows = (
        "Backtracking, exact index & 118.2 & [106.7--132.3]",
        "& 64 & [60--73]",
        "SAT, no sym. breaking & 0.4 & [0.4--0.4]",
        "& 847 & [658--1101] & 39 & [35--46]",
        "SAT, explicit & 0.5 & [0.5--0.6]",
        "& 40 & [34--46] & 26 & [23--29]",
        "SAT, BreakID & 2.5 & [2.4--2.6]",
        "& 62 & [52--69] & 57 & [52--64]",
    )
    for required in required_index_rows:
        if required not in index_table:
            fail(f"manuscript index table is missing or changed row fragment {required!r}")
    required_scaling_rows = (
        "SAT, bound 3 & 0.5 & [0.5--0.6]",
        "& 2.4 & [2.3--2.4]",
        "& 0.9 & [0.9--1.0] ($5$-ecd) & 11.5 & [9.4--12.6] ($9$-ecd)",
        "& 1.7 & [1.6--1.8] ($8$-ecd) & 29.1 & [27.3--33.8] ($22$-ecd)",
        "SAT, unrestricted & 7.2 & [7.1--7.6] & 148.7 & [141.7--168.8]",
        r"& 118.2 & [106.7--132.3] & $>60\,000$",
    )
    for required in required_scaling_rows:
        if required not in scaling_table:
            fail(f"manuscript scaling table is missing or changed row fragment {required!r}")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("positive_csv_zst", type=Path)
    parser.add_argument("negative_csv_zst", type=Path)
    parser.add_argument(
        "--manuscript",
        type=Path,
        default=Path(__file__).resolve().parents[1] / "tables.tex",
        help="optional article source to compare (default: bundled table fragments)",
    )
    args = parser.parse_args()

    summaries: dict[str, dict[tuple[str, str, str, str], tuple[float, float, float]]] = {}
    for dataset, path in (("positive", args.positive_csv_zst), ("negative", args.negative_csv_zst)):
        measurements = read_dataset(path, dataset)
        summaries[dataset] = {config: summarize(times) for config, times in measurements.items()}
        print(f"{dataset}: {DATASETS[dataset]} graphs, {DATASETS[dataset] * len(CONFIGURATIONS) * 3} rows, SHA-256 OK")

    index_actual = {}
    for dataset, measurements in summaries.items():
        for key, summary in measurements.items():
            kind, solver, algorithm, symmetry = key
            if solver == "backtracking":
                index_actual[(dataset, solver, algorithm, symmetry)] = summary
            elif solver == "Clasp" and kind == "formula":
                index_actual[(dataset, solver, algorithm, symmetry)] = summary
    for key, expected in PAPER_INDEX.items():
        actual = index_actual[key]
        if tuple(round(value, 1) for value in actual) != tuple(round(value, 1) for value in expected):
            fail(f"index table mismatch for {key}: expected {expected}, got {actual}")

    scaling_actual = {
        key: summaries[key[0]][("formula", key[1], key[2], key[3])]
        if key[1] != "backtracking"
        else summaries[key[0]][("index", key[1], key[2], key[3])]
        for key in PAPER_SCALING
    }
    for key, expected in PAPER_SCALING.items():
        actual = scaling_actual[key]
        if tuple(round(value, 1) for value in actual) != tuple(round(value, 1) for value in expected):
            fail(f"scaling table mismatch for {key}: expected {expected}, got {actual}")

    check_manuscript_rows(args.manuscript.read_text(encoding="utf-8"))
    print("The archived measurements reproduce every row in tab:ecd-benchmark-index.")
    print("They reproduce four order-17 entries in tab:ecd-benchmark-line-graphs (bounds 3, 5, unrestricted, and backtracking).")
    print("The bound-8 order-17 measurement and the order-30 snark input/measurements are absent and were not checked.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
