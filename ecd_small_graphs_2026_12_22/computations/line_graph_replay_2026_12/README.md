# Line-graph ECD replay, orders 5--14 (and a 5-regular check at order 12)

The replay covers 11,269 connected simple class-2 4-regular graphs G of
orders 5--14 from the section "Line graphs" of the paper. In this range,
the ecd index of L(G) is 4 when G has a cut vertex and 3 otherwise.
The replay also checks that the line graph of every connected simple
5-regular graph of order 12 is class 1.

## Results

Inputs are the compressed lists `d04-g03-class2.NN.g6.zst` (class-2
4-regular graphs of order NN). The nonempty lists are included in
`inputs/`. Their SHA-256 digests match the original run summaries. Orders 6 and 8
have no class-2 graphs. In every list the connectivity filter removed nothing,
so each list consists of connected graphs.

| Order | Inputs | With cut vertex | ecd index 3 | ecd index 4 | Other | Claim | Status |
|---:|---:|---:|---:|---:|---:|---|---|
| 5 | 1 | 0 | 1 | 0 | 0 | holds | full run |
| 7 | 2 | 0 | 2 | 0 | 0 | holds | full run |
| 9 | 16 | 0 | 16 | 0 | 0 | holds | full run |
| 10 | 1 | 0 | 1 | 0 | 0 | holds | full run |
| 11 | 265 | 1 | 264 | 1 | 0 | holds | full run |
| 12 | 9 | 2 | 7 | 2 | 0 | holds | full run |
| 13 | 10,778 | 10 | 10,768 | 10 | 0 | holds | full run |
| 14 | 197 | 42 | 155 | 42 | 0 | holds | full run |
| 15 | 805,491 | not run | not run | not run | not run | not verified | outside replay |
| 16 | 6,826 | not run | not run | not run | not run | not verified | outside replay |

Orders 5--14 together: 11,269 graphs, 55 with a cut vertex, and 55 with
ecd index 4. Index 4 occurs exactly on the cut-vertex graphs at every order
run (`crosstab` lines in `summary_nNN.txt`).

The per-graph results are in `results_nNN.tsv` (columns: index, graph6 of G,
number of cut vertices, ecd index of L(G)). The per-order logs are in
`summary_nNN.txt`; they give the input digests and the counts.

The 5-regular check (`summary_reg5_12.txt`):

- 7,849 simple 5-regular graphs of order 12: 7,848 connected and one
  disconnected (`nauty-geng -d5 -D5 12 30:30`).
- The 7,849 line graphs are 8-regular on 30 vertices (checked).
- 7,848 of them have chromatic index 8 (SAT witness; class 1). These are the
  line graphs of the connected bases.
- One line graph, of the disconnected base `KQhTQiiTTTIi` (graph6), has
  chromatic index above 8. The base is 2K6 (two components of order 6,
  checked with a union-find over its edge list). Its line graph is two copies
  of L(K6). L(K6) is 8-regular on 15 vertices, an odd order, so it is not
  class 1.

## Independent checks

Each colour class of an ecd is a union of vertex-disjoint even cycles.
It contributes degree zero or two at each vertex. The line graph of a
4-regular simple graph is 6-regular, so its index is at least three. The
checker tests bound 3, then bound 4 whenever bound 3 fails. The script
compares the graph6 strings, counts, cut-vertex status and index with every
row of the saved results. NetworkX checks connectivity, degree and the
number of cut vertices of each base.

A 4-regular base of odd order cannot have a proper 4-edge-colouring, since
each colour would give a perfect matching. At even orders the script checks
that each base has no 2-ecd, equivalently no proper 4-edge-colouring by
Proposition 8. The replay starts with the supplied class-2 lists. It does
not prove that these lists are exhaustive.

For degree five the script uses nauty to generate the bases and isolates
the single disconnected base. The line graphs of the connected bases are
8-regular. A 4-ecd is equivalent to a proper 8-edge-colouring by
Proposition 8.

## Reproduce the checks

Build [the Lean checker](../../code/lean_package/README.md) first. Use Bash,
Python 3.10 or later, NetworkX, zstd, sha256sum and the nauty commands
`nauty-geng`, `nauty-linegraphg`, `nauty-copyg` and `nauty-showg`.
Run these commands from this directory. The last argument of each full
replay is the number of workers (1 to 8, default 2). Each command creates
a new subdirectory of `WORK` and stops if that subdirectory already exists.

```sh
export WORK="$PWD/work"
bash spot_check_lean.sh
for n in 5 7 9 10 11 12 13 14; do
    bash run_order.sh "$n" 2 || exit 1
done
python3 -I compare_control.py lean_control_n5_12.tsv "$WORK" .
bash run_5reg12.sh 2
```

The spot check compares both bounds on the first two bases with and without
a cut vertex at each of orders 13 and 14 against
`spot_check_lean_n13_n14.txt`. The control comparison checks all 294 line
graphs through base order 12 against `lean_control_n5_12.tsv` in order
(291 of index 3 and three of index 4). The full replays generate new
decisions using the bundled checker. The supplied per-order summaries
record the original SAT computation.
