# Standalone reduction certificate verifier

`verify.py` checks the saved reduction trees for 147 order-9, order-13, and
order-17 graphs and 144 order-20 graphs. It uses Python 3 and public
NetworkX. It reads the bundled TSVs and does not need the tools used for the
historical graph runs.

From the supplement root, verify both tables and cross-check their graph6
identities against the bundled input records:

```sh
computations/section7_reduction_check/replay.sh
```

The order-20 replay entry point runs the same combined check:

```sh
computations/section7_reduction_check/order20/replay.sh
```

To invoke only the certificate checker:

```sh
python3 -I code/reductions/verify.py \
  --section7 computations/section7_reduction_check/results.tsv \
  --order20 computations/section7_reduction_check/order20/results/reductions.tsv
```

The verifier reconstructs each recorded component, proper 2-edge closure, or
paired reduction from its parent graph. It checks the K4 marking, all three
pairings, and each terminal loop, cut vertex, or K5 obstruction. The wrapper
also checks that the order-9 and order-13 roots occur in their shipped UNSAT
tables, that the order-17 roots match the shipped negative sample, and that
the order-20 TSV identities match `thesis_144.g6`.

These checks validate the retained certificates and graph identities. They do
not establish that the historical census or filtering stages selected every
graph in the intended universe, and they do not repeat the historical runs.
