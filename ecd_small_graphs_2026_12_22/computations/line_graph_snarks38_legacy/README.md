# Historical order-38 snark line-graph outcome

A historical computation tested 1,051,945,967 order-38 snarks of girth at
least 5 that are cyclically 4-edge-connected. For each base graph, the method
formed its simple line graph and tested whether that line graph has an
even-cycle decomposition of index at most 3. The reported run found no
failures: all 52,598 of 52,598 chunks completed, aggregation succeeded, and
no graph was rejected.

Each tested line graph has 57 vertices and degree 4. The odd-order lower
bound on the ECD index is 3, so conditional on the reported computation and
its input, the result gives ECD index exactly 3 for each line graph.

This is historical computational evidence, not an independently certified
census. The input graph records and ECD witnesses were not retained, so the
input identity and per-graph decisions cannot be checked independently.
Integrity checking was disabled, and the historical solver was not
independently audited. The reported count and outcome have not been
independently reproduced.
