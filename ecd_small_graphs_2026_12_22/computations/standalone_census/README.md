# Standalone 4-regular census results

The [standalone runner](../../code/census/README.md) generated connected
simple and connected loopless non-simple 4-regular graphs with nauty and
classified them using NetworkX and the Lean ECD checker. Each run used eight
local workers. The `simple-NN.tsv.gz` and `multigraph-NN.tsv.gz` files give
the complete edge lists, exact ecd indices, and connectivity pairs for each
completed order.

Both graph classes are complete through order 12. This covers 1,894 simple
graphs at orders 5--12 and 200,664 non-simple graphs at orders 3--12.
The simple order-13 run adds 10,778 graphs. It found 10,731 at index 3 and
47 without an ecd. The [simple order-14 archive](simple-14.tsv.gz) covers
all 88,168 graphs, of which 87,971 have index 2, 29 have index 3, and 168
have no ecd. The summary lists each order after verification.

## Reproduce one order

From the supplement root, with the standalone Lean checker built, run for example:

```sh
python3 -I code/census/run.py multigraph 12 --workers 8 \
    --output code/census/results/multigraph-12.tsv.gz
```

These runs used nauty 2.8.8 (Debian package `2.8.8+ds-5`), Python 3.13.13,
NetworkX 3.6.1, and Lean 4.35.0 with its bundled CaDiCaL. The SHA-256 digests
of the runner and checker used for the census were:

```text
625bcb798f62c653fa795c7e7efa12fd1b91c3a86125e85b2c1d2a63cc892f9f  code/census/run.py
a66c3df7e6a2e8800f3be5a55f66caad694f8c115efdc8142bc81900f64f47f5  code/lean_package/.lake/build/bin/ecd-check
```

## Verification

The [summary](summary.tsv) records verified totals and archive digests.
The post-run check compares the counts of index-3 and no-ecd graphs,
including every displayed connectivity cell, against Tables
`tab:ecd-4-regular` and `tab:ecd-4-regular-multigraphs` in
the article. Each gzip is read
in full. Each row has the required order, degree, and multiplicity rules,
and each stored edge list occurs once at its order.

For order 14 the full generation total also matches the [earlier Lean run
record](../lean_replay/census_through15/README.md). The
168 no-ecd graphs give the same set of canonical graph6 codes as the
[earlier order-14 archive](../lean_replay/census_through15/results/order-14.tar.gz)
under nauty's `labelg`.
