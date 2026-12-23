#!/usr/bin/env python3
"""Compare fresh census counts with the labelled manuscript table rows 3--10."""
import csv
import argparse
import re
from pathlib import Path


def manuscript_rows(path: Path) -> dict[int, list[int]]:
    text = path.read_text()
    label = r"\\label\{tab:ecd-4-regular-multigraphs\}"
    match = re.search(label, text)
    if not match:
        raise SystemExit(f"Missing multigraph census table label in {path}")
    table_start = text.rfind(r"\begin{table}", 0, match.start())
    table_end = text.find(r"\end{table}", match.end())
    if table_start < 0 or table_end < 0:
        raise SystemExit("Could not isolate the labelled multigraph census table")
    rows: dict[int, list[int]] = {}
    for line in text[table_start:table_end].splitlines():
        m = re.match(r"^\s*(\d+)\s*&\s*(.*?)\s*\\\\\s*$", line)
        if not m:
            continue
        values = [int(value.strip()) for value in m.group(2).split("&")]
        if len(values) != 7:
            raise SystemExit(f"Expected 7 count columns for order {m.group(1)}; found {len(values)}")
        rows[int(m.group(1))] = values
    return rows


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument(
    "results_csv",
    nargs="?",
    type=Path,
    default=Path(__file__).resolve().with_name("results.csv"),
)
parser.add_argument(
    "--manuscript",
    type=Path,
    default=Path(__file__).resolve().parents[2] / "code" / "tables.tex",
    help="optional article source to compare (default: bundled table fragments)",
)
args = parser.parse_args()
tex_rows = manuscript_rows(args.manuscript)
with args.results_csv.open(newline="") as f:
    computed = {int(row["order"]): row for row in csv.DictReader(f)}
expected_orders = set(range(3, 11))
if set(computed) != expected_orders:
    raise SystemExit(f"Computed orders differ from 3--10: {sorted(computed)}")
for n in sorted(expected_orders):
    if n not in tex_rows:
        raise SystemExit(f"Order {n} is missing from the manuscript table")
    table = tex_rows[n]
    row = computed[n]
    actual = [int(row[k]) for k in (
        "index3_k2_l2", "index3_k2_l4", "index3_k3_l4", "index3_total",
        "no_ecd_k1_l2", "no_ecd_k2_l2", "no_ecd_total",
    )]
    if actual != table:
        raise SystemExit(f"Order {n} differs: manuscript={table}, fresh={actual}")
    class2_count = int(row["class2_non_simple"])
    if class2_count != table[3] + table[6]:
        raise SystemExit(f"Order {n}: candidate count does not equal the table outcome totals")
    if int(row["raw_non_simple"]) != int(row["validated"]):
        raise SystemExit(f"Order {n}: raw graph validation count differs")
print("Fresh multigraph census matches the manuscript table for every order 3--10.")
