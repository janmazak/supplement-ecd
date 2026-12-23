# Census and reduction evidence index

Tables 1 and 2 count graphs by order, ecd index and connectivity.
Some orders occur in more than one replay. Count these only once.

## Simple 4-regular graphs

- Orders 5--14: `standalone_census/simple-*.tsv.gz` and
  `standalone_census/summary.tsv` contain full records and ECD/connectivity
  classifications. The standalone runner is `../code/census/run.py`.
- Orders 14--16: `lean_replay/census_through15/results/order-*.tar.gz`
  retain completed Lean outcomes and summaries. Order 14 also appears in the
  standalone census; these are two provenance records for one order, not
  additional graphs to add to table totals. The replay README states that
  external inputs and runtime snapshots are not included.
- Order 17: [the Lean replay](lean_replay/README.md) covers the 137
  graphs in Table 1(b) with vertex connectivity at least three and 100
  sampled graphs from Table 1(a). The original full census input is absent.
  The [vertex-substitution example](../certificates/f26_order17/README.md)
  is the last of the 137 records.
- Order 18: `order18_ecd3/results/order-18.tar.gz` retains both 3-ecd outcome
  partitions, summary, and connectivity counts. The [verification instructions](order18_ecd3/README.md)
  cover the digests and record counts of both partitions. The original
  class-2 input list is absent. Negative SAT answers have no proof
  certificates. The paper's separate structural
  argument is needed for any stronger no-ECD conclusion.
- Order 19: `order19_ecd3/order-19.tar.gz` contains six graph6 lists. Their
  decompressed counts are documented in its README. The combined failed-3-ecd
  list has 3,207,036 records, split by vertex connectivity into 432,770 at
  connectivity 1 and 2,774,266 at connectivity 2. This supports the failed-
  3-ecd count and connectivity partition. It does not by itself prove that
  every listed graph has no ECD.
- Order 20: `order20_ecd3/` retains compact front-coded positive and negative
  3-ecd lists with [streaming checks](order20_ecd3/README.md) for counts
  and digests. The original class-2 input list is absent. Negative SAT
  answers have no proof certificates. The saved classification records
  the 3-ecd partition, while the paper's structural argument is needed to
  conclude no ECD for the negative set.

## Loopless 4-regular multigraphs

There are two distinct evidence packages:

- `multigraph_census/results/order-*.tar.gz` has full graph records,
  classifications, and checks for orders 3--10; orders 11--14 retain complete
  aggregate residue counts; order 15 retains generation counts only and has
  no ECD-index or connectivity classification.
- `standalone_census/multigraph-*.tsv.gz` has full records and exact
  ECD/connectivity classifications for orders 3--12. The interrupted order-13 run is omitted.

The corresponding historical scope is summarized in the two package
READMEs. The independent standalone runner is `../code/census/run.py`.

## Finite reduction checks

`section7_reduction_check/results.tsv` contains the order-9, 13, and 17
certificate rows. The order-20 subdirectory contains 144 root graphs and
their saved reduction trees, summary, and a control graph. Run the independent
verifier from the package root:

```sh
python3 -I code/reductions/verify.py \
  --section7 computations/section7_reduction_check/results.tsv \
  --order20 computations/section7_reduction_check/order20/results/reductions.tsv
```

This checks the recorded trees and expected row coverage. It does not certify
that the source census/filter selected every graph in the intended universe.
The saved data and verifier do not include the separate two-to-six-pole
construction search mentioned in the manuscript. These files retain the
historical Section 7 path; in the current manuscript the discussion is
Section 8.

## Reproduction limits

The order-18 and order-20 checks validate the retained partitions. A
full independent replay of either classification remains open. The order-19 archive has
no run log or solver certificates. The order-15 multigraph run records
generation counts only. The [selected thesis data](../thesis/README.md)
give the classification from Table C.2 and the larger simple-graph and
line-graph counts with their sources.
