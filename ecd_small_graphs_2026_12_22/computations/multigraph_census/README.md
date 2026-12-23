# Loopless 4-regular multigraph evidence

The archives in `results/` retain the historical census evidence for orders
3--15. Orders 3--10 contain graph records, class-2 candidates, and ECD outcome
buckets. Orders 11--14 contain complete aggregate residue counts; order 15
contains generation counts only and was not classified by ECD index or
connectivity. No per-graph records are claimed for orders 11--15.

The independent standalone TSV evidence is in `../standalone_census/` and
covers full records and ECD/connectivity classifications for orders 3--12.

To compare the historical counts for orders 3--10 with the published table,
run the following command from this directory. The table rows and label are
bundled in `../../code/tables.tex`, so this check needs no separate article
source.

```sh
python3 -I verify_table.py
```

To additionally compare with a separate copy of the article source, pass
`--manuscript FILE`.

At orders 11--14, `fingerprints.sha256` in each archive covers its manifest
and the two CSV files. Run `sha256sum -c fingerprints.sha256` in the
directory where you extracted the archive.

For order 15 the classification in Table 2 comes from Appendix C of
Diko's thesis. The [counts from Table C.2](../../thesis/README.md) are included.
