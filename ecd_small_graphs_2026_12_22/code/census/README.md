# Standalone 4-regular census replay

This directory classifies connected loopless 4-regular graphs. It uses nauty
to generate inputs, NetworkX to read saved graphs and calculate connectivity,
and the standalone Lean checker in `../lean_package` to decide ECD. It was
tested with Python 3.13, NetworkX 3.6.1, and Lean 4.35.0 with its bundled
CaDiCaL. Reading gzip and zstd inputs requires `gzip` and `zstd`, respectively.

## Build and small complete runs

Build the checker once, from the top-level directory of this folder:

```sh
cd code/lean_package
lake build --wfail
cd ../..
```

Install NetworkX from its public Python distribution. Then from the top-level
directory of this folder run, for example (`$WORK` is an existing scratch
directory):

```sh
python3 -m pip install networkx==3.6.1
python3 -I code/census/run.py simple 5 --output "$WORK/simple-05.tsv.gz"
python3 -I code/census/run.py multigraph 5 --output "$WORK/multigraph-05.tsv.gz"
```

The driver refuses to overwrite an output. It writes one compressed TSV per
order, with the full edge list, exact ecd index, vertex connectivity, and edge
connectivity. Parallel edges are repeated in the edge list. The driver
publishes the result after the input pipeline exits successfully, every
graph passes structural validation, and the gzip record count matches the run.

The driver uses up to four workers by default. Set `--workers N` to choose
the concurrency. After an interruption, rerun the same command with
`--resume`. The partial gzip and its checkpoint record the last fully
written batch. Resume checks the source and executable hashes, skips the
saved records, and continues. When resuming a nauty run, it regenerates the
prefix without sending those graphs back to the solver. On completion only
the single gzip output remains.

For a saved graph input, use `--input FILE`. The input can be plain, gzip, or
zstd-compressed graph6/sparse6. The program checks every input record.
Supplying an input restricted to class-2 graphs makes the reported counts
conditional on that supplied list. Use generation mode to enumerate the
whole graph class. NetworkX preserves parallel edges in full sparse6 records.

For every graph, the program tests bounds in increasing order beginning with
2 at even order and 3 at odd order. The bound 2 test is skipped at odd order:
in a 4-regular graph a 2-ecd would consist of two spanning even 2-factors,
which cannot exist at odd order. A positive answer is checked by the Lean
checker. A negative answer is used only to move to the next bound. Testing
continues through the largest integer `k` with
`k * ceil((k - 1) / 2) <= n`, using Theorem 56 of the article.

The multigraph census excludes simple graphs and loops. The standalone checker
supports a simple-graph mode and a loopless multigraph mode. For a multigraph,
edge rows are distinct edge identities, so parallel edges remain separate.
This represents the valid 2-cycle consisting of two parallel edges.

Graphs with vertex connectivity one are marked `NO_ECD` directly using
Proposition 42 of the article. The proposition
applies to both simple graphs and multigraphs. Other graphs have their exact
index reported when a checked colouring is found. Their `NO_ECD` result is
reported only after every bound through the theorem's finite upper bound is
refuted by the checked Lean solver.

## Connectivity convention

Vertex connectivity is computed on the underlying simple graph, so parallel
edges do not change it. Edge connectivity is computed on the multigraph with
edge multiplicities. The implementation uses NetworkX's public minimum-cut
routine and records the minimum over cuts separating vertex 0 from each other
vertex. Edge multiplicities are aggregated as cut capacities before applying
NetworkX's public minimum-cut routine. Connectedness is checked before ECD
classification.

## Existing evidence

The standalone census files in `computations/standalone_census/` (one
compressed TSV per order, and `summary.tsv`) reproduce the manuscript's full
ECD and connectivity counts through order 14 for simple graphs and order 12
for non-simple multigraphs. The earlier saved-input checks at non-simple orders
3--6 also matched the generated results. The runner starts a solver process
for each graph and bound tested. Full independent replays at orders 18
and 20 remain open.
