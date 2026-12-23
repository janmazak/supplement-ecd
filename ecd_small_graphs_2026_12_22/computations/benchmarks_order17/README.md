# Order-17 benchmark measurements

The order-17 measurements in Tables 3 and 4 of Appendix B.2 are
preserved as losslessly compressed CSVs. The [run metadata](metadata.txt)
records the input hashes, processor, CPU affinity, repetitions, compiler, and
solver versions and flags. Its graph6 input paths point to the [two saved
inputs](../lean_replay/order17/inputs/) using paths relative to this directory.

| CSV | Graphs | Measurement rows | SHA-256 of the decompressed CSV |
|---|---:|---:|---|
| [Positive](publication_positive.csv.zst) | 100 | 13,800 | `401b04f338ebc58a847759ad20f796207fab4cc4a18487a35a466624a4dffb0f` |
| [Negative](publication_negative.csv.zst) | 137 | 18,906 | `bc0b27da0ee7d5cb080b1a5cf1cbacc42aeddd95457f6bebb7b3fe516d6331b2` |

The `graph` column indexes the input list from zero. The `total_s` column
measures formula construction, symmetry breaking, solving, and model
validation for SAT rows and the full workflow for index rows. Take the
median of the three repetitions for each graph and configuration, then
report the median and inclusive first and third quartiles across graphs.
Convert seconds to milliseconds for the paper.

The timings in the article use [Clasp](https://potassco.org/clasp/) 3.4.0
and, where indicated, [BreakID](https://github.com/meelgroup/breakid) 3.1.3.
The full CSVs also include [Kissat](https://github.com/arminbiere/kissat) 4.0.4
and [CaDiCaL](https://github.com/arminbiere/cadical) 3.0.0.

## Reproduce the original summary

The standalone Python summary script validates the decompressed CSV hashes,
all graph/configuration/repetition combinations (100 positive and 137
negative graphs, each with 46 configurations and three repetitions), and
the reported values in both manuscript tables. The required table rows and
labels are bundled in [tables.tex](../../code/tables.tex), so the check works
from this supplement alone. It takes the median of three
timings for each graph and configuration, then the median and inclusive
quartiles across graphs. It uses the public `zstd` command and invokes no
solvers. Run from the supplement root:

```sh
python3 -I code/benchmark/summarize_order17.py \
    computations/benchmarks_order17/publication_positive.csv.zst \
    computations/benchmarks_order17/publication_negative.csv.zst
```

To additionally compare with a separate copy of the article source, pass
`--manuscript FILE` before the two CSV paths.

This reproduces every row in `tab:ecd-benchmark-index` and the four order-17
entries at bounds 3 and 5, unrestricted SAT, and backtracking in
`tab:ecd-benchmark-line-graphs`. The bound-8 measurement and order-30 snark
sample and timings are not retained. The script reports these limits.
