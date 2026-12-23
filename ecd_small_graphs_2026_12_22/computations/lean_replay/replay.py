#!/usr/bin/env python3
"""Replay bounded ECD checks on a graph6 batch using the Lean checker."""

from __future__ import annotations

import argparse
import concurrent.futures
import csv
import hashlib
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from datetime import datetime, timezone


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DEFAULT_CHECKER = ROOT / "code" / "lean_package" / ".lake" / "build" / "bin" / "ecd-check"
TSV_FIELDS = ["input_index", "graph6", "n", "m", "status", "checked_bounds", "elapsed_sec", "detail"]


class ReplayError(Exception):
    pass


class TimedOut(ReplayError):
    pass


def parse_bounds(value: str) -> list[int]:
    try:
        bounds = [int(part, 10) for part in value.split(",")]
    except ValueError as exc:
        raise argparse.ArgumentTypeError("bounds must be comma-separated nonnegative integers") from exc
    if not bounds or any(k < 0 for k in bounds):
        raise argparse.ArgumentTypeError("at least one nonnegative bound is required")
    if any(left >= right for left, right in zip(bounds, bounds[1:])):
        raise argparse.ArgumentTypeError("bounds must be strictly increasing")
    return bounds


def graph6_records(path: Path) -> list[str]:
    try:
        content = path.read_bytes().decode("ascii")
    except (OSError, UnicodeDecodeError) as exc:
        raise ReplayError(f"cannot read graph6 input {path}: {exc}") from exc
    records: list[str] = []
    for line_no, raw in enumerate(content.splitlines(), 1):
        record = raw.strip()
        if record.startswith(">>graph6<<"):
            record = record[len(">>graph6<<"):].strip()
        if record.startswith(">>"):
            raise ReplayError(f"unsupported graph format header on line {line_no}: {record}")
        if record:
            records.append(record)
    return records


def run_process(args: list[str], timeout: float | None, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
    try:
        child = subprocess.Popen(
            args,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            start_new_session=True,
            env=env,
        )
    except OSError as exc:
        raise ReplayError(f"cannot start {args[0]}: {exc}") from exc
    try:
        stdout, stderr = child.communicate(timeout=timeout)
    except subprocess.TimeoutExpired as exc:
        try:
            os.killpg(child.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        stdout, stderr = child.communicate()
        raise TimedOut(f"timed out after {timeout:g}s running {args[0]}") from exc
    return subprocess.CompletedProcess(args, child.returncode, stdout, stderr)


def showg_graphs(showg: str, input_path: Path, timeout: float | None) -> list[tuple[int, list[tuple[int, int]]]]:
    completed = run_process([showg, "-q", "-e", str(input_path)], timeout)
    if completed.returncode != 0:
        detail = completed.stderr.strip() or completed.stdout.strip() or f"exit code {completed.returncode}"
        raise ReplayError(f"nauty showg failed: {detail}")
    tokens = completed.stdout.split()
    graphs: list[tuple[int, list[tuple[int, int]]]] = []
    pos = 0
    while pos < len(tokens):
        if pos + 2 > len(tokens):
            raise ReplayError("truncated showg output before n m")
        try:
            n, m = int(tokens[pos]), int(tokens[pos + 1])
        except ValueError as exc:
            raise ReplayError(f"non-integer showg output near token {pos + 1}") from exc
        pos += 2
        if n < 0 or m < 0 or pos + 2 * m > len(tokens):
            raise ReplayError(f"invalid or truncated showg graph header n={n}, m={m}")
        edges: list[tuple[int, int]] = []
        seen: set[tuple[int, int]] = set()
        for _ in range(m):
            try:
                u, v = int(tokens[pos]), int(tokens[pos + 1])
            except ValueError as exc:
                raise ReplayError(f"non-integer endpoint in showg graph {len(graphs) + 1}") from exc
            pos += 2
            if not (0 <= u < n and 0 <= v < n) or u == v:
                raise ReplayError(f"invalid edge ({u}, {v}) in showg graph {len(graphs) + 1}")
            edge = (min(u, v), max(u, v))
            if edge in seen:
                raise ReplayError(f"duplicate edge ({u}, {v}) in showg graph {len(graphs) + 1}")
            seen.add(edge)
            edges.append((u, v))
        graphs.append((n, edges))
    return graphs


def write_tsv(path: Path, rows: list[dict[str, object]]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", encoding="utf-8", newline="") as out:
        writer = csv.DictWriter(out, fieldnames=TSV_FIELDS, delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def checker_outcome(stdout: str, stderr: str, k: int, exit_code: int) -> str:
    lines = [line.strip() for line in stdout.splitlines() if line.strip()]
    if exit_code != 0:
        detail = stderr.strip() or stdout.strip() or "no diagnostic output"
        raise ReplayError(f"ecd-check exited {exit_code}: {detail}")
    if not lines:
        raise ReplayError("ecd-check returned no status line")
    if lines[0] == f"SAT (Lean-checked {k}-ecd colouring)":
        return "SAT"
    if lines[0] == f"UNSAT (Lean-checked: no {k}-ecd colouring)":
        return "UNSAT"
    raise ReplayError(f"unexpected ecd-check output: {lines[0]}")


def check_graph(
    index: int,
    record: str,
    n: int,
    edges: list[tuple[int, int]],
    bounds: list[int],
    checker: str,
    scratch: Path,
    timeout: float | None,
) -> dict[str, object]:
    started = time.monotonic()
    detail: list[str] = []
    checked: list[str] = []
    edge_path = scratch / f"graph-{index:06d}.edges"
    status = "UNSAT"
    try:
        edge_path.write_text(
            f"{n} {len(edges)}\n" + "".join(f"{u} {v}\n" for u, v in edges),
            encoding="ascii",
        )
        env = os.environ.copy()
        lean_tmp = scratch / "lean-tmp"
        lean_tmp.mkdir(exist_ok=True)
        env["TMPDIR"] = str(lean_tmp)
        for k in bounds:
            bound_started = time.monotonic()
            try:
                completed = run_process([checker, str(edge_path), str(k)], timeout, env)
                outcome = checker_outcome(completed.stdout, completed.stderr, k, completed.returncode)
            except TimedOut as exc:
                checked.append(f"{k}:TIMEOUT@{time.monotonic() - bound_started:.3f}s")
                status, detail = "TIMEOUT", [str(exc)]
                break
            except ReplayError as exc:
                checked.append(f"{k}:ERROR@{time.monotonic() - bound_started:.3f}s")
                status, detail = "ERROR", [str(exc)]
                break
            checked.append(f"{k}:{outcome}@{time.monotonic() - bound_started:.3f}s")
            if outcome == "SAT":
                status = "SAT"
                break
    except OSError as exc:
        status, detail = "ERROR", [f"cannot write temporary edge list: {exc}"]
    return {
        "input_index": index,
        "graph6": record,
        "n": n,
        "m": len(edges),
        "status": status,
        "checked_bounds": ",".join(checked),
        "elapsed_sec": f"{time.monotonic() - started:.3f}",
        "detail": "; ".join(detail),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", required=True, type=Path, help="plain graph6 input file")
    parser.add_argument("--bounds", required=True, type=parse_bounds, help="strictly increasing bounds, e.g. 2,3,4")
    parser.add_argument("--output", required=True, type=Path, help="compact TSV result path")
    parser.add_argument("--jobs", required=True, type=int, help="parallel graph checks (1 through 8)")
    parser.add_argument("--timeout", type=float, help="optional per-process deadline in seconds")
    parser.add_argument("--checker", help="override native ecd-check executable")
    args = parser.parse_args()

    if not 1 <= args.jobs <= 8:
        parser.error("--jobs must be between 1 and 8")
    if args.timeout is not None and args.timeout <= 0:
        parser.error("--timeout must be positive")
    run_started_monotonic = time.monotonic()
    try:
        input_bytes = args.input.read_bytes()
        input_sha = hashlib.sha256(input_bytes).hexdigest()
        records = graph6_records(args.input)
    except (OSError, ReplayError) as exc:
        print(f"replay error: {exc}", file=sys.stderr)
        return 1

    showg = shutil.which("nauty-showg") or shutil.which("showg")
    checker_path = Path(args.checker).expanduser() if args.checker else DEFAULT_CHECKER
    if args.checker and not checker_path.is_absolute():
        found = shutil.which(args.checker)
        checker_path = Path(found) if found else (Path.cwd() / checker_path)
    checker_path = checker_path.resolve()
    run_started = datetime.now(timezone.utc).isoformat()
    metadata = {
        "input": str(args.input.resolve()),
        "input_sha256": input_sha,
        "records": len(records),
        "bounds": args.bounds,
        "jobs": args.jobs,
        "timeout_seconds": args.timeout,
        "checker": str(checker_path),
        "showg": showg,
        "started_utc": run_started,
    }
    print(json.dumps(metadata, sort_keys=True), file=sys.stderr)

    if not records:
        write_tsv(args.output, [])
        print(json.dumps({"status": "complete", "records": 0,
                          "wall_seconds": f"{time.monotonic() - run_started_monotonic:.3f}"},
                         sort_keys=True), file=sys.stderr)
        return 0

    failure: str | None = None
    if not showg:
        failure = "nauty-showg/showg was not found on PATH"
    elif not checker_path.is_file() or not os.access(checker_path, os.X_OK):
        failure = f"ecd-check is missing or not executable: {checker_path}"

    run_dir: Path | None = None
    rows: list[dict[str, object]] = []
    try:
        scratch_root = HERE / "scratch"
        scratch_root.mkdir(parents=True, exist_ok=True)
        run_dir = Path(tempfile.mkdtemp(prefix="replay-", dir=scratch_root))
        if failure is None:
            try:
                graphs = showg_graphs(showg, args.input.resolve(), args.timeout)
                if len(graphs) != len(records):
                    raise ReplayError(f"graph count mismatch: input has {len(records)}, showg produced {len(graphs)}")
            except (ReplayError, TimedOut) as exc:
                failure = str(exc)
        if failure is not None:
            rows = [
                {"input_index": i, "graph6": record, "n": "", "m": "", "status": "ERROR",
                 "checked_bounds": "", "elapsed_sec": "0.000", "detail": failure}
                for i, record in enumerate(records, 1)
            ]
        else:
            tasks = [
                (i, record, n, edges)
                for i, (record, (n, edges)) in enumerate(zip(records, graphs), 1)
            ]
            with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
                futures = [pool.submit(check_graph, i, record, n, edges, args.bounds,
                                       str(checker_path), run_dir, args.timeout)
                           for i, record, n, edges in tasks]
                rows = [future.result() for future in futures]
        write_tsv(args.output, rows)
    except (OSError, ReplayError) as exc:
        print(f"replay error: {exc}", file=sys.stderr)
        return 1
    finally:
        if run_dir is not None:
            shutil.rmtree(run_dir, ignore_errors=True)

    counts: dict[str, int] = {}
    for row in rows:
        state = str(row["status"])
        counts[state] = counts.get(state, 0) + 1
    print(json.dumps({"status_counts": counts, "output": str(args.output.resolve()),
                      "wall_seconds": f"{time.monotonic() - run_started_monotonic:.3f}"},
                     sort_keys=True), file=sys.stderr)
    return 1 if any(row["status"] in ("ERROR", "TIMEOUT") for row in rows) else 0


if __name__ == "__main__":
    raise SystemExit(main())
