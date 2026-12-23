# Lean formalization

This folder contains the Lean formalization accompanying *Even cycle decompositions of line graphs, abelian Cayley graphs, and small regular graphs* by Alex Diko and Jan Mazak. It uses Lean 4.35.0 and Mathlib v4.35.0.

Lean checks proofs of the formal statements in this source tree. It does not certify that those statements match the paper. [CONCORDANCE.md](CONCORDANCE.md) maps the audited endpoints to the paper's current printed numbers and labels, and records the known assumptions and limits. No independent human verification of that correspondence is claimed.

## Build and inspect

Run these commands from this `lean/` directory:

~~~sh
lake exe cache get
lake build --wfail
lake env lean Audit.lean
~~~

The manifest and toolchain pin the dependencies. `lake build --wfail` runs the strict build. `Audit.lean` prints the axioms used by the listed audit endpoints. The corresponding saved output is `checks/paper_statement_axioms.txt`, and the endpoint-to-paper inventory is `checks/paper_statement_map.json`. These records describe a particular source state. Re-run the checks after changing Lean sources.

The concordance gives each statement number and its LaTeX label so that readers can find the result across revisions of the article. The P01-P78 audit IDs in the JSON file are inventory keys. The paper has separate theorem numbers.

## Trust and external inputs

Most audited endpoints use only Lean's standard `propext`, `Classical.choice`, and `Quot.sound` axioms. Some endpoints also use explicit imported assumptions under `SimpleECD/External/`: the cyclic case of Stong's 1-factorization theorem (Corollary 2.3.1), the odd-order case of the cycle-decomposition theorem of Bryant, Horsley and Pettersson (arXiv:1204.3709v4, Theorem 1), Jaeger's line-graph edge-colouring theorem, Vizing's edge-colouring theorem, and the outerplanar tree-decomposition result. `MECD/External/RGraphs.lean` declares the Edmonds and Rizzi inputs used for the r-graph line-graph results. The exact endpoint dependencies are recorded in the concordance and axiom report.

The census result is different from those imported axioms. In `MECD/CensusDeduction.lean`, the theorem `hasKECD_three_or_no_ecd` takes a `CensusFacts` hypothesis. That hypothesis packages computed facts about the census range: a connected 4-regular graph with no 3-ecd, no cut vertex, and no 2-edge cut is simple, has at most 17 vertices, and contains a `K_4`. Lean proves the deduction from this input. It does not verify the census, graph generation, counts, or `CensusFacts` itself.

The formalization does not cover every sentence of the paper. The concordance marks auxiliary results, running-text claims, conditional results, and selected material outside the audit explicitly.
