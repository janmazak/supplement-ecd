# Even cycle decompositions of line graphs, abelian Cayley graphs, and small regular graphs

Alex Diko and Jan Mazak

[Lean concordance](lean/CONCORDANCE.md) | [Census records](computations/CENSUS.md)

The article is distributed separately. The [table excerpts](code/tables.tex)
needed for the checks are included here. Run the commands below from this
directory.

## Proofs and finite checks

- The [Lean development](lean/README.md) uses Lean 4.35.0 and Mathlib.
  The concordance maps paper statements to declarations and records the
  seven external results used as axioms. The AI-generated formalization
  has no independent human certification of its correspondence with the paper.
  In particular, the proof of Proposition 58 assumes the stated census facts.
- The [standalone checker](code/lean_package/README.md) tests individual
  graphs. The [saved replays](computations/lean_replay/README.md) include
  all 137 order-17 graphs of connectivity at least three in Table 1(b).
  The [order-17 example](certificates/f26_order17/README.md) gives the
  explicit isomorphism identifying the graph of connectivity four.
- The [circulant certificates](certificates/f17_circulant/README.md) include
  the five cycles in Proposition 32. The finite check for Appendix A
  covers 2,342 step pairs.
- The [reduction verifier](code/reductions/README.md) checks the 147 trees
  at orders 9, 13 and 17 and the 144 trees at order 20. The directory
  name `section7_reduction_check` predates the current Section 8.

These checks use Python 3.10 or later, NetworkX (tested with 3.6.1),
zstd and sha256sum.

```sh
python3 -I code/check_circulant_relations.py
python3 -I certificates/f17_circulant/verify.py
(cd lean && python3 -I witnesses/circulant_1234.py verify)
bash computations/section7_reduction_check/replay.sh
python3 -I computations/lean_replay/census_through15/summarize.py
python3 -I computations/multigraph_census/verify_table.py
python3 -I code/benchmark/summarize_order17.py \
    computations/benchmarks_order17/publication_positive.csv.zst \
    computations/benchmarks_order17/publication_negative.csv.zst
sha256sum -c computations/lean_replay/extension_checker_sources.sha256
```

## Computations in Sections 11 and 12 and Appendix B

The [census index](computations/CENSUS.md) gives coverage by order.
The [multigraph notes](computations/multigraph_census/README.md)
explain how to compare the counts for orders 3--10 with Table 2.
The [standalone census](code/census/README.md) has individual classifications
through order 14 for simple graphs and order 12 for non-simple multigraphs.
For larger orders, some runs retain only summaries or selected graph lists.
The order-15 multigraph classification comes from Appendix C
of the thesis. The original complete simple order-17 and order-19 inputs
are absent. A negative fixed-bound test alone does not exclude every ecd.

The [line-graph replay](computations/line_graph_replay_2026_12/README.md)
covers the connected class-2 4-regular bases through order 14 and the
5-regular bases at order 12. The [order-38 snark record](computations/line_graph_snarks38_legacy/README.md)
preserves the historical outcome and its scope.
The [timing records](computations/benchmarks_order17/README.md) cover
Table 3 and four entries of Table 4 in Appendix B. The remaining
entries in Table 4 survive only as summary statistics.

## Thesis and licence

The [selected data and examples](thesis/README.md) give page references
to Alex Diko's 2026 bachelor thesis, *Even cycle
decompositions in graphs*. The [university record](https://www.dcs.fmph.uniba.sk/bakalarky/registracia/Detail.php?id=552)
lists the thesis and its attachment. Neither is redistributed here.

The MIT licence applies to the Lean code in [lean](lean/LICENSE) and
[code/lean_package](code/lean_package/LICENSE). No licence is stated for
the other material.
