#!/usr/bin/env python3
"""Exhaustively classify connected loopless 4-regular graphs at one order."""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
import fcntl
import gzip
import hashlib
import io
from itertools import islice
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

import networkx as nx


HERE = Path(__file__).resolve().parent
LEAN_PACKAGE = HERE.parent / "lean_package"
DEFAULT_CHECKER = LEAN_PACKAGE / ".lake" / "build" / "bin" / "ecd-check"
FIELDS = ["graph", "order", "edges", "ecd_index", "vertex_connectivity", "edge_connectivity"]
CHECKPOINT_INTERVAL = 128


class CensusError(RuntimeError):
    pass


def edge_rows(source: subprocess.Popen[bytes], multig_text: bool):
    """Read graph6, full sparse6, or nauty multig's text records."""
    assert source.stdout is not None
    number = 0
    for line in source.stdout:
        line = line.rstrip(b"\r\n")
        if not line:
            continue
        if multig_text:
            fields = list(map(int, line.split()))
            if len(fields) < 2 or len(fields) != 2 + 3 * fields[1]:
                raise CensusError(f"malformed multig text record {number + 1}")
            order, _, *entries = fields
            edges = []
            for u, v, multiplicity in zip(entries[::3], entries[1::3], entries[2::3]):
                if not 1 <= multiplicity <= 4:
                    raise CensusError(f"invalid edge multiplicity in record {number + 1}")
                edges.extend([(u, v)] * multiplicity)
        else:
            for header in (b">>graph6<<", b">>sparse6<<"):
                if line.startswith(header):
                    line = line[len(header):]
                    break
            if not line:
                continue
            sparse = line.startswith(b":")
            payload = line[1:] if sparse else line
            if not payload or any(not 63 <= symbol <= 126 for symbol in payload):
                raise CensusError(f"invalid graph6 or sparse6 characters in record {number + 1}")
            graph = nx.from_sparse6_bytes(line) if sparse else nx.from_graph6_bytes(line)
            order, edges = graph.number_of_nodes(), list(graph.edges())
        number += 1
        yield number, order, edges


def edge_list_path(directory: Path, number: int, order: int, edges: list[tuple[int, int]]) -> Path:
    path = directory / f"graph-{number:08d}.edges"
    with path.open("w", encoding="ascii") as output:
        output.write(f"{order} {len(edges)}\n")
        for u, v in edges:
            output.write(f"{u} {v}\n")
    return path


def checked_ecd_index(checker: str, path: Path, start: int, last: int, multigraph: bool,
                      environment: dict[str, str]) -> int | None:
    for bound in range(start, last + 1):
        command = [checker]
        if multigraph:
            command.append("--multigraph")
        command.extend((str(path), str(bound)))
        result = subprocess.run(command, text=True, capture_output=True, check=False, env=environment)
        expected_sat = f"SAT (Lean-checked {bound}-ecd colouring)"
        expected_unsat = f"UNSAT (Lean-checked: no {bound}-ecd colouring)"
        if result.returncode != 0:
            raise CensusError(result.stderr.strip() or f"checker exited {result.returncode}")
        first_line = result.stdout.splitlines()[0] if result.stdout.splitlines() else ""
        if first_line == expected_sat:
            return bound
        if first_line != expected_unsat:
            raise CensusError(f"unexpected checker response: {first_line!r}")
    return None


def maximum_finite_index(order: int) -> int:
    """Use the proved 4-regular bound k*ceil((k-1)/2) <= order."""
    bound = 1
    while (bound + 1) * ((bound + 1) // 2) <= order:
        bound += 1
    return bound


def graph_connectivity(order: int, edges: list[tuple[int, int]]) -> tuple[int, int]:
    multi = nx.MultiGraph()
    multi.add_nodes_from(range(order))
    multi.add_edges_from(edges)
    if not nx.is_connected(multi):
        raise CensusError("generator/input contains a disconnected graph")
    simple = nx.Graph(multi)
    vertex_conn = nx.node_connectivity(simple)
    capacities = nx.Graph()
    capacities.add_nodes_from(range(order))
    multiplicities: dict[tuple[int, int], int] = {}
    for u, v in edges:
        pair = (min(u, v), max(u, v))
        multiplicities[pair] = multiplicities.get(pair, 0) + 1
    for (u, v), capacity in multiplicities.items():
        capacities.add_edge(u, v, capacity=capacity)
    edge_conn = min(nx.minimum_cut_value(capacities, 0, vertex, capacity="capacity")
                    for vertex in range(1, order))
    return vertex_conn, edge_conn


def graph_commands(mode: str, order: int, input_path: Path | None) -> tuple[list[list[str]], bool]:
    if input_path:
        path = str(input_path.resolve())
        if input_path.suffix == ".gz":
            source = ["gzip", "-dc", path]
        elif input_path.suffix == ".zst":
            source = ["zstd", "-dc", path]
        else:
            source = ["cat", path]
    elif mode == "multigraph":
        return [
            ["nauty-geng", "-q", "-d2", "-D4", "-c", str(order), f"{order}:{2 * order - 1}"],
            ["nauty-multig", "-r4", "-T", "-q"],
        ], True
    else:
        source = ["nauty-geng", "-q", "-c", "-d4", "-D4", str(order)]
    return [source], False


def classify(record, *, expected_order: int, multigraph: bool, checker: str, scratch: Path,
             environment: dict[str, str]):
    number, order, edges = record
    if order != expected_order or len(edges) != 2 * order:
        raise CensusError(f"graph {number} is not 4-regular of order {expected_order}")
    degrees = [0] * order
    support = set()
    for u, v in edges:
        if not (0 <= u < order and 0 <= v < order) or u == v:
            raise CensusError(f"loop or out-of-range endpoint in graph {number}")
        degrees[u] += 1
        degrees[v] += 1
        support.add((min(u, v), max(u, v)))
    if any(degree != 4 for degree in degrees):
        raise CensusError(f"graph {number} is not 4-regular")
    if multigraph != (len(support) < len(edges)):
        raise CensusError(f"graph {number} is outside the requested simple or non-simple class")

    vertex_conn, edge_conn = graph_connectivity(order, edges)
    index = None
    if vertex_conn != 1:
        edge_path = edge_list_path(scratch, number, order, edges)
        try:
            index = checked_ecd_index(checker, edge_path, 2 + order % 2,
                                      maximum_finite_index(order), multigraph, environment)
        finally:
            edge_path.unlink()
    return (
        ";".join(f"{u}-{v}" for u, v in edges), order, len(edges),
        "NO_ECD" if index is None else index, vertex_conn, edge_conn,
    )


def file_hash(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def source_identity(args, commands: list[list[str]], checker: str, toolchain: Path) -> dict:
    tool_hashes = {}
    for command in commands:
        executable = shutil.which(command[0])
        if executable is None:
            raise CensusError(f"missing executable: {command[0]}")
        command[0] = executable
        tool_hashes[executable] = file_hash(Path(executable))
    return {
        "kind": args.kind, "order": args.order, "commands": commands, "tools": tool_hashes,
        "input_sha256": file_hash(args.input) if args.input else None,
        "checker_sha256": file_hash(Path(checker)),
        "cadical_sha256": file_hash(toolchain / "bin" / "cadical"),
        "runner_sha256": file_hash(Path(__file__)), "networkx": nx.__version__,
    }


def save_batch(output, checkpoint: Path, identity: dict, count: int, rows: list) -> None:
    with gzip.GzipFile(filename="", fileobj=output, mode="wb", mtime=0, compresslevel=3) as member:
        with io.TextIOWrapper(member, encoding="ascii", newline="") as text:
            csv.writer(text, delimiter="\t", lineterminator="\n").writerows(rows)
    output.flush()
    os.fsync(output.fileno())
    temporary = checkpoint.with_suffix(".tmp")
    with temporary.open("w", encoding="ascii") as state:
        json.dump({"source": identity, "rows": count, "bytes": output.tell()}, state)
        state.flush()
        os.fsync(state.fileno())
    temporary.replace(checkpoint)


def run(args, checker: str, partial: Path, checkpoint: Path) -> None:
    commands, multig_text = graph_commands(args.kind, args.order, args.input)
    toolchain = Path(subprocess.check_output(
        ["lean", "--print-prefix"], cwd=LEAN_PACKAGE, text=True,
    ).strip())
    identity = source_identity(args, commands, checker, toolchain)
    resume = None
    if args.resume:
        if not (partial.is_file() and checkpoint.is_file()):
            raise CensusError("resume requires both the incomplete gzip file and its checkpoint")
        resume = json.loads(checkpoint.read_text(encoding="ascii"))
        if resume["source"] != identity:
            raise CensusError("resume source, program or dependency differs from the checkpoint")
        if not (0 < resume["bytes"] <= partial.stat().st_size and resume["rows"] >= 0):
            raise CensusError("invalid file size or row count in checkpoint")
    elif partial.exists() or checkpoint.exists():
        raise CensusError("incomplete output exists, use --resume with the same input and output")

    scratch_root = HERE / "scratch"
    scratch_root.mkdir(exist_ok=True)
    processes = []
    count = resume["rows"] if resume else 0
    with tempfile.TemporaryDirectory(prefix="census-", dir=scratch_root) as directory:
        scratch = Path(directory)
        environment = os.environ.copy()
        environment["TMPDIR"] = str(scratch)
        environment["PATH"] = os.pathsep.join((str(toolchain / "bin"), environment.get("PATH", "")))
        try:
            for command in commands:
                previous = processes[-1].stdout if processes else None
                processes.append(subprocess.Popen(command, stdin=previous, stdout=subprocess.PIPE))
                if previous is not None:
                    previous.close()
            records = edge_rows(processes[-1], multig_text)
            for _ in range(count):
                if next(records, None) is None:
                    raise CensusError("the input ended before the saved checkpoint")

            with partial.open("r+b" if resume else "xb") as output:
                if resume:
                    output.seek(resume["bytes"])
                    output.truncate()
                else:
                    save_batch(output, checkpoint, identity, 0, [FIELDS])
                last_report = time.monotonic()
                with ThreadPoolExecutor(max_workers=args.workers) as executor:
                    while batch := list(islice(records, CHECKPOINT_INTERVAL)):
                        rows = list(executor.map(
                            lambda record: classify(record, expected_order=args.order,
                                                    multigraph=args.kind == "multigraph",
                                                    checker=checker, scratch=scratch,
                                                    environment=environment),
                            batch,
                        ))
                        count += len(rows)
                        save_batch(output, checkpoint, identity, count, rows)
                        now = time.monotonic()
                        if now - last_report >= 600:
                            print(f"classified {count} graphs", file=sys.stderr, flush=True)
                            last_report = now

            exit_codes = [process.wait() for process in processes]
            if any(exit_codes):
                raise CensusError(f"input pipeline failed with exit codes {exit_codes}")
            if args.input and file_hash(args.input) != identity["input_sha256"]:
                raise CensusError("input changed during the run")
            with gzip.open(partial, "rb") as check:
                if sum(1 for _ in check) != count + 1:
                    raise CensusError("gzip output line count does not match classified graphs")
            os.link(partial, args.output)
            partial.unlink()
            checkpoint.unlink()
            print(f"complete order={args.order} graphs={count} output={args.output}")
        finally:
            for process in reversed(processes):
                if process.poll() is None:
                    process.terminate()
                if process.stdout is not None:
                    process.stdout.close()
                process.wait()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kind", choices=("simple", "multigraph"))
    parser.add_argument("order", type=int)
    parser.add_argument("--input", type=Path, help="optional graph6/sparse6 file, plain, gzip or zstd")
    parser.add_argument("--output", required=True, type=Path, help="one new .tsv.gz output per order")
    parser.add_argument("--checker", type=Path, default=DEFAULT_CHECKER)
    parser.add_argument("--resume", action="store_true", help="continue with the same source and output")
    parser.add_argument("--workers", type=int, default=min(4, os.cpu_count() or 1))
    args = parser.parse_args()
    if args.order < (5 if args.kind == "simple" else 3):
        parser.error("order is too small for the requested 4-regular graph class")
    if args.input and not args.input.is_file():
        parser.error(f"input file does not exist: {args.input}")
    if args.workers < 1:
        parser.error("workers must be positive")
    if not args.output.name.endswith(".tsv.gz"):
        parser.error("output must end in .tsv.gz")
    if args.output.exists():
        parser.error(f"refusing to overwrite {args.output}")
    checker = str(args.checker.resolve())
    if not Path(checker).is_file() or not os.access(checker, os.X_OK):
        parser.error(f"Lean checker is missing or not executable: {checker}")

    args.output.parent.mkdir(parents=True, exist_ok=True)
    partial = args.output.with_suffix(".gz.partial")
    checkpoint = args.output.with_suffix(".gz.checkpoint.json")
    lockfile = args.output.with_suffix(".gz.lock")
    try:
        with lockfile.open("a+b") as lock:
            try:
                fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError as error:
                raise CensusError(f"another run owns {args.output}") from error
            if args.output.exists():
                raise CensusError(f"refusing to overwrite {args.output}")
            run(args, checker, partial, checkpoint)
            lockfile.unlink()
        return 0
    except (OSError, ValueError, CensusError, nx.NetworkXException, subprocess.SubprocessError) as error:
        print(f"census error: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
