# Order-20 reduction certificate records

`results/thesis_144.g6` retains the 144 root graphs selected by the historical
order-20 reduction run. `results/reductions.tsv` records a reduction tree for
each root. `results/summary.tsv` retains the historical stage counts, timings,
resource measurements, and graph-data digests. The bundled source graph list
is `computations/order20_ecd3/d04-g03-class2.20.not_ecd3.g6.txtfc.xz`.

The replay entry point now checks the saved certificates and graph identities
using the bundled Python verifier; it does not rerun the historical generation,
filtering, or C++ checks. From the supplement root, run:

```sh
computations/section7_reduction_check/order20/replay.sh
```

The wrapper checks both the order-20 table and the Section 7 table. It confirms
that the order-20 graph6 column matches `thesis_144.g6`. The verifier checks
that each recorded reduction ends in a valid loop, cut vertex, or K5
obstruction. This validates the listed roots only; it does not prove that the
historical stages found every root in the intended census.
