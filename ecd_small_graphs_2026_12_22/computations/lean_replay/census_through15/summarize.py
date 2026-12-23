#!/usr/bin/env python3
"""Check the retained order-14--16 census archives and their chunk coverage."""

import argparse
import csv
import hashlib
import json
from pathlib import Path
import re
import tarfile

EXPECTED = {
    14: (88168, 44, {"index_2": 87971, "index_3": 29, "no_ecd": 168}),
    15: (805491, 394, {"index_3": 804553, "no_ecd": 938}),
    16: (8037418, 1963, {"index_2": 8030592, "index_3": 910, "no_ecd": 5916}),
}
ROOT = Path(__file__).resolve().parent


def fail(path, reason):
    raise SystemExit(f"{path}: {reason}")


def check(path):
    match = re.fullmatch(r"order-(14|15|16)\.tar\.gz", path.name)
    if not match:
        fail(path, "expected an order-14, order-15, or order-16 archive")
    order = int(match.group(1))
    records_expected, chunks_expected, counts_expected = EXPECTED[order]
    no_ecd_name = f"d04-g03.{order}.g6.no_ecd.g6"
    required = {f"order-{order}.summary.json", no_ecd_name, "chunk-counts.csv"}
    try:
        with tarfile.open(path, "r:gz") as archive:
            members = archive.getmembers()
            if {member.name for member in members} != required or any(
                not member.isfile() for member in members
            ):
                fail(path, "unexpected archive members")

            def read(name):
                stream = archive.extractfile(name)
                if stream is None:
                    fail(path, f"missing archive member {name}")
                return stream.read()

            summary = json.loads(read(f"order-{order}.summary.json"))
            lines = read("chunk-counts.csv").decode("ascii").splitlines()
            rows = list(csv.DictReader(lines))
            graph_data = read(no_ecd_name)
            graph_lines = graph_data.splitlines()
    except (OSError, tarfile.TarError, UnicodeError, json.JSONDecodeError) as error:
        fail(path, f"cannot read archive: {error}")

    count_fields = set(counts_expected)
    if not rows or set(rows[0]) != {"chunk", "records", *count_fields}:
        fail(path, "unexpected chunk-counts.csv columns")
    counts = {key: 0 for key in counts_expected}
    for number, row in enumerate(rows):
        try:
            if int(row["chunk"]) != number:
                fail(path, "chunk IDs are not consecutive from zero")
            chunk_counts = {key: int(row[key]) for key in counts_expected}
            chunk_records = int(row["records"])
        except (TypeError, ValueError, KeyError) as error:
            fail(path, f"invalid chunk row {number}: {error}")
        if any(value < 0 for value in chunk_counts.values()) or sum(chunk_counts.values()) != chunk_records:
            fail(path, f"chunk {number} count columns do not sum to its record total")
        for key, value in chunk_counts.items():
            counts[key] += value

    records = sum(counts.values())
    if len(rows) != chunks_expected or records != records_expected or counts != counts_expected:
        fail(path, f"counts or coverage mismatch: chunks={len(rows)}, records={records}, counts={counts}")
    if len(graph_lines) != counts["no_ecd"]:
        fail(path, f"no-ecd graph list has {len(graph_lines)} lines, expected {counts['no_ecd']}")
    if (summary.get("order") != order or summary.get("records") != records or
            summary.get("chunks") != len(rows) or summary.get("counts") != counts or
            summary.get("no_ecd_graphs") != no_ecd_name or summary.get("matches_paper") is not True or
            summary.get("no_ecd_graphs_sha256") != hashlib.sha256(graph_data).hexdigest()):
        fail(path, "summary does not agree with the chunk coverage or expected totals")
    print(f"order {order}: {records} records, {len(rows)} chunks, counts={counts}; archive checks pass")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archives", nargs="*", type=Path, help="default: the three supplied results archives")
    args = parser.parse_args()
    paths = args.archives or [ROOT / "results" / f"order-{order}.tar.gz" for order in EXPECTED]
    if len(paths) != 3 or {path.name for path in paths} != {f"order-{order}.tar.gz" for order in EXPECTED}:
        parser.error("supply exactly the order-14, order-15, and order-16 archives")
    for path in sorted(paths, key=lambda item: int(item.name.split("-")[1].split(".")[0])):
        check(path)


if __name__ == "__main__":
    main()
