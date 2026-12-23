# Paper-to-Lean concordance

This file maps numbered results and selected claims in the article to the checked Lean declarations in `checks/paper_statement_map.json`. The P01-P78 identifiers are audit IDs. Paper statement numbers appear separately. P12 covers the citations and complexity deductions from Proposition 8 (P04) and has no separate Lean endpoint.

The 60 numbered theorems, propositions, lemmas, corollaries and remarks include
59 statements mapped to Lean proofs and one cited input (Lemma 18).
Proposition 58 uses the census hypothesis described below. An audit row
can cover several declarations or a claim in the text, so the 77 rows
and 172 declarations have different counts from the numbered statements.

## Reading the trust column

- **standard Lean axioms only** means the listed endpoint(s) elaborate and their `#print axioms` output contains only `propext`, `Classical.choice`, and `Quot.sound`. Lean kernel checking establishes the formalized statement. The statement map and matching hypotheses are still needed to connect it to the paper.
- **conditional** means the Lean proof is valid after the displayed input or imported theorem. Imported theorem assumptions are declared in `SimpleECD/External/` and `MECD/External/RGraphs.lean`.
- P50 is Proposition 58, `prop:census-index-three`. It proves `hasKECD_three_or_no_ecd` assuming `CensusFacts`, defined in `MECD/CensusDeduction.lean`. That hypothesis says that every connected 4-regular graph in the census range with no 3-ecd, no cut vertex, and no 2-edge cut is simple, has at most 17 vertices, and contains a `K_4`. Lean does **not** verify the census, graph generation, counts, or this hypothesis.
- The Lean development does not formalize every sentence of the article. The map includes selected running-text claims. Both numbered remarks are included. The scope statements here describe the supplied source bundle and its checked audit artifacts.

## Build and inspect

Run from this `lean/` directory with Lean 4.35.0. Dependencies are pinned by `lean-toolchain` and `lake-manifest.json`:

~~~sh
lake exe cache get
lake build --wfail
lake env lean Audit.lean
~~~

`lake build --wfail` is the strict project build. `Audit.lean` prints axioms for the audit endpoints. The saved sweep is `checks/paper_statement_axioms.txt`. The statement map and axiom file record a checked source state. Rebuild and rerun the audit after source changes. No independent human review of mathematical correspondence is claimed here.

## Concordance

Endpoint names are fully qualified Lean declarations. Multiple endpoints in a row jointly cover the paper item. A row does not claim that one endpoint proves the whole surrounding discussion. External-input names summarize the actual axiom dependencies. Unlisted rows use only standard Lean axioms according to the saved axiom report.

| Audit ID | Location in the article | Checked endpoint(s) | Trust / qualification |
| --- | --- | --- | --- |
| P01 | Proposition 5 (`prop:block`) | `MECD.block_edge_ncard_even` | standard Lean axioms only |
| P02 | Proposition 6 (`prop:ecd-colouring-characterization`) | `MECD.isGeometricECDColoring_iff_localECDColoring`, `MECD.hasKECD_iff_exists_localECDColouring` | standard Lean axioms only |
| P03 | Proposition 7 (`prop:elementary-ecd-bounds`) | `MECD.P03_ecd_index_bounds`, `MECD.simple_ecdIndex_le_quarter` | standard Lean axioms only |
| P04 | Proposition 8 (`prop:ecd-index-chromatic-index`) | `MECD.isECDIndex_iff_exists_properEdgeColouring`, `MECD.ecd_index_lower_bound_odd_order_regular` | standard Lean axioms only |
| P05 | Lemma 55 (`lem:conflict-counting`) | `MECD.exists_critical_conflict_core_bound`, `MECD.sparse_conflict_counting`, `MECD.cycle_conflict_counting`, `MECD.ecdIndex_eq_iInf_chromaticNumber` | standard Lean axioms only |
| P06 | removed from paper, auxiliary result | `MECD.sparse_conflict_counting_and_sparse_upper_of_connected` | standard Lean axioms only |
| P07 | proof of Theorem 56 (auxiliary) | `MECD.P07_cycle_length_bounds` | standard Lean axioms only |
| P08 | Theorem 56 (`thm:conflict-ecd-bound`) | `MECD.P08_numerical_bounds`, `MECD.P08_two_regular_index_one`, `MECD.threeVertexGraph_ecd_structure`, `MECD.threeVertexGraph_bound_tight` | standard Lean axioms only |
| P09 | 4-regular case of Theorem 56 (auxiliary) | `MECD.P09_four_regular_bound`, `MECD.four_regular_order_le_twenty` | standard Lean axioms only |
| P10 | Theorem 57 (`thm:tree-decomposition-ecd-bound`) | `MECD.P10_treeDecomposition_bound` | standard Lean axioms only |
| P11 | outerplanar bound in discussion after Theorem 57 | `MECD.P11_outerplanar_ecd_bound` | conditional: outerplanar tree-decomposition theorem |
| P13 | Proposition 40 (`prop:edge-cut-no-d-edge-colouring`) | `MECD.not_properEdgeColouring_of_small_odd_boundary`, `MECD.not_properEdgeColouring_of_small_odd_cut` | standard Lean axioms only |
| P14 | Proposition 42 (`prop:4reg-cut-vertex-no-ecd`) | `MECD.four_regular_cut_vertex_no_ecd` | standard Lean axioms only |
| P15 | Theorem 43 (`thm:two-edge-cut-decomposition`) | `MECD.twoEdgeCut_hasKECD_iff`, `MECD.twoEdgeCut_ecdIndex_eq_max`, `MECD.twoEdgeCut_hasKECD_iff_of_four_dvd`, `MECD.ecdIndex_twoEdgeCut_of_odd_inner`, `MECD.exists_hasKECD_twoEdgeCut_of_odd_inner_iff` | standard Lean axioms only |
| P16 | Proposition 47 (`prop:odd-pole-substitution`) | `MECD.vertex_substitution_noECD`, `Graph.PoleNoEcd.no_ecd`, `MECD.hasOddPassage_iff_noECD` | standard Lean axioms only |
| P17 | Proposition 48 (`prop:paired-reduction`) | `MECD.FourPoleData.hasKECD_iff_three_reductions_of_ge_two`, `MECD.FourPoleData.ecdIndex_eq_pairedMin_of_fourRegular` | standard Lean axioms only |
| P18 | Proposition 23 (`prop:circulant-parity`), degree 4r part of Proposition 23 | `MECD.CirculantECD.circulant_fourRegular_even_isECDIndex`, `MECD.CirculantECD.circulant_fourRegular_odd_index` | conditional: Stong (even-order case) |
| P19 | Proposition 23 (`prop:circulant-parity`), degree 4r+2 part of Proposition 23 | `MECD.CirculantECD.circulant_fourPlusTwoRegular_even_isECDIndex`, `MECD.CirculantECD.circulant_fourPlusTwoRegular_odd_noECD` | conditional: Stong (even-order case) |
| P20 | Proposition 28 (`thm:circulant-two-hamiltonian-cycles`) | `MECD.CirculantECD.circulant_two_hamiltonian_isECDIndex`, `MECD.CirculantECD.circulant_two_hamiltonian_square_class` | standard Lean axioms only |
| P21 | Proposition 29 (`thm:circulant-12-13`) | `MECD.CirculantECD.circulant_12_isECDIndex`, `MECD.CirculantECD.circulant_13_isECDIndex` | standard Lean axioms only |
| P22 | Lemma 30 (`lem:circulant-rotation-merging`) | `MECD.CirculantRotationMerging.circulant_rotation_merging` | standard Lean axioms only |
| P23 | Proposition 32 (`thm:circulant-1234`) | `MECD.CirculantECD.circulant_1234_isECDIndex`, `MECD.CirculantFourStepsPaper.hasKECD_circFourSteps_odd_ge_thirteen`, `MECD.CirculantFourStepsPaper.paperCycles11_spec`, `MECD.CirculantFourStepsPaper.hasKECD_circFourSteps_eleven` | standard Lean axioms only |
| P24 | Proposition 33 (`thm:complete-index`) | `MECD.CirculantECD.complete_isECDIndex` | conditional: Alspach/Bryant-Horsley-Pettersson |
| P25 | Proposition 31 (`cor:paired-circulant-factors`) | `MECD.PairedCirculant.ecdIndex_pairedCirculant`, `MECD.ecdIndex_pairedCirculant_of_two_hamiltonian` | standard Lean axioms only |
| P26 | Proposition 34 (`prop:fg-edge-colouring`) | `MECD.Meredith.exists_properColouring_expansion_iff` | standard Lean axioms only |
| P27 | Proposition 35 (`prop:fg-vertex-connectivity`) | `MECD.Meredith.expansion_isVertexConnectedAt_of_pos` | standard Lean axioms only |
| P28 | Lemma 9 (`lem:bipartite-ecd-index`) | `MECD.ecdIndex_eq_maxDegree_div_two_of_eulerian_bipartite` | standard Lean axioms only |
| P29 | Theorem 36 (`thm:eulerian-expand-ecd`) | `MECD.Meredith.eulerian_expand_ecd`, `MECD.Meredith.eulerian_expand_ecd_long_cycle` | standard Lean axioms only |
| P30 | Theorem 37 (`thm:exact-expand-ecd`) | `MECD.exact_expand_ecd`, `MECD.threeVertexGraph_two_expansion` | standard Lean axioms only |
| P31 | Lemma 38 (`lem:iterated-expansion`) | `MECD.Meredith.iterated_expansion_family`, `MECD.Meredith.iterated_expansion_order_strict` | standard Lean axioms only |
| P32 | Theorem 39 (`thm:maximally-vertex-connected-families`) | `MECD.Meredith.maximallyConnectedFamily`, `MECD.Meredith.maximallyConnectedFamily_of_seed`, `MECD.Seeds.seed_three`, `MECD.Seeds.seed_uniform`, `MECD.Seeds.w3_class2`, `MECD.Seeds.w3_edgeConn`, `MECD.Seeds.wWP_class2`, `MECD.Seeds.wWP_edgeConn`, `MECD.Seeds.wWP_not_class2` | standard Lean axioms only |
| P33 | Lemma 45 (`thm:three-vertex-multigraphs`) | `MECD.threeVertexGraph_regular_exact_index`, `MECD.NativeHt.nativeHt_ecdIndex`, `MECD.NativeHt.nativeHt_simple`, `MECD.NativeHt.nativeHt_maxDegree` | standard Lean axioms only |
| P34 | Lemma 10 (`lem:line-graphs`) | `MECD.LineGraphECD.hasKECD_lineGraph_of_properEdgeColouring` | standard Lean axioms only |
| P35 | Theorem 11 (`thm:exact-class1-line-graph-index`) | `MECD.LineGraphECD.ecdIndex_lineGraph_of_connected_classOne_regular_edgeParity` | conditional: Jaeger |
| P36 | running text at the start of Section 4 (no printed number) | `MECD.LineGraphCompleteObstruction.proposition36_lineGraphCompleteGraph_noECD` | standard Lean axioms only |
| P37 | auxiliary edge-insertion result for Theorem 43 (no printed number) | `MECD.ecdIndex_edgeInsertion` | standard Lean axioms only |
| P38 | Theorem 46 (`thm:simple-regular-large-index`) | `MECD.RegularReplacement.full_theorem18` | standard Lean axioms only |
| P39 | Lemma 44 (`lem:regular-edge-replacement`) | `MECD.GeneralRegularReplacement.regular_edge_replacement`, `MECD.GeneralRegularReplacement.full_isVertexConnectedAt_two` | standard Lean axioms only |
| P40 | Appendix B.1, existence encoding (no printed number) | `MECD.SATEncoding.existenceClauses_satisfiable_iff`, `MECD.SATEncoding.existenceClauses_symmetry_satisfiable_iff` | standard Lean axioms only |
| P41 | Appendix B.1, k-ecd encoding (no printed number) | `MECD.SATEncoding.boundedClauses_satisfiable_iff`, `MECD.SATEncoding.boundedClauses_symmetry_satisfiable_iff` | standard Lean axioms only |
| P42 | Corollary 41 (`cor:cut-vertex-no-k-ecd`) | `MECD.cutVertex_not_properEdgeColouring`, `MECD.cutVertex_not_hasKECD` | standard Lean axioms only |
| P43 | running text in Section 8.1 (no printed number) | `MECD.exists_cutVertex_noECD` | standard Lean axioms only |
| P44 | running text in Section 8.1 (no printed number) | `MECD.exists_cutVertex_index_succ` | conditional: Alspach/Bryant-Horsley-Pettersson |
| P45 | running text in Section 6 (no printed number) | `MECD.CirculantExamples.ecdIndex_circulant_steps_mod_three_mul` | conditional: Vizing |
| P46 | running text in Sections 1, 2, 8, 12 (no single number) | `MECD.even_degree_of_cycleDecomposition`, `MECD.no_ecd_of_isLoopAt`, `MECD.hasKECD_iff_of_no_crossing_edges`, `MECD.ecdIndex_eq_max_of_no_crossing_edges`, `MECD.complete_five_no_ecd`, `MECD.properTwoEdgeCut_of_no_cutVertex`, `MECD.five_le_ncard_of_two_edge_cut`, `MECD.degree_sideClosure`, `MECD.hexagon_closures_example`, `MECD.FourPoleData.degree_reduced`, `MECD.nonempty_fourPoleData_of_K4` | standard Lean axioms only |
| P47 | running text in Sections 3 and 12 (no single number) | `MECD.degree_lineMultigraph`, `MECD.lineMultigraph_connected`, `MECD.isCutVertex_lineMultigraph_of_isBridge`, `MECD.lineMultigraph_no_ecd_of_isBridge`, `MECD.lineMultigraph_not_hasKECD_three_of_cutVertex` | standard Lean axioms only |
| P48 | remarks in Appendix B.1 (no printed number) | `MECD.SATEncoding.localExistenceClauses_insufficient`, `MECD.SATEncoding.BoundedClauses.partner_unique`, `MECD.SATEncoding.BoundedSymmetry.smallest_edge`, `MECD.SATEncoding.existenceClauseCount_le`, `MECD.SATEncoding.boundedClauseCount_le` | standard Lean axioms only |
| P49 | running text in Sections 7, 10 (no single number) | `MECD.expansion_simple_regular_order_size`, `MECD.full_order`, `MECD.conflictBound_full_quadratic`, `MECD.conflictBound_circulant_one_two` | standard Lean axioms only |
| P50 | Proposition 58 (`prop:census-index-three`) | `MECD.hasKECD_three_or_no_ecd` | conditional on `CensusFacts` from `MECD/CensusDeduction.lean` |
| P51 | constructions following Proposition 47 (no printed number) | `MECD.PoleChains.doubledCycle_substitution_noECD`, `MECD.PoleChains.chain_hasOddPassage`, `MECD.PoleChains.completeBipartite_chain_substitution_noECD`, `MECD.PoleChains.ncard_pieceSubst_mod_four`, `MECD.PoleChains.complete_five_substitution` | standard Lean axioms only |
| P52 | Lemma 24 (`lem:quotient-steps`) | `MECD.CayleySteps.ecdIndex_cayley_of_quotient_pairs` | conditional: Vizing |
| P53 | Lemma 25 (`lem:pair-steps`) | `MECD.CayleySteps.hasKECD_three_mul_of_fourRegular` | standard Lean axioms only |
| P54 | Lemma 26 (`lem:interval`) | `MECD.CirculantOdd.hasKECD_circulant_interval` | standard Lean axioms only |
| P55 | Lemma 59 (`lem:odd-relation`) | `MECD.CirculantOdd.hasKECD_circulant_of_short_odd_relation` | standard Lean axioms only |
| P56 | Lemma 60 (`lem:finding-relation`) | `MECD.CirculantOdd.exists_short_odd_relation_or_exceptional` | standard Lean axioms only |
| P57 | Lemma 27 (`lem:invertible-steps`) | `MECD.CirculantOdd.hasKECD_circulant_of_invertible` | standard Lean axioms only |
| P58 | Theorem 3 (`thm:abelian`) | `MECD.CayleySteps.ecdIndex_abelian_odd`, `MECD.CayleySteps.isECDIndex_cayley_four_odd`, `MECD.CayleySteps.ecdIndex_cayley_odd_bounds`, `MECD.CayleySteps.ecdIndex_cayley_bounds` | conditional: Vizing |
| P59 | Lemma 49 (`lem:gadget-contraction`) | `MECD.Section8.contractSet_coloured`, `MECD.Section8.contractSet_local`, `MECD.Section8.contractSet_hasKECD` | standard Lean axioms only |
| P60 | Lemma 53 (`lem:prescribed-cycle`) | `MECD.Section8.exists_prescribed_cycle` | standard Lean axioms only |
| P61 | Lemma 50 (`lem:gadget-index-bound`) | `MECD.Section8.Gadgets.ecdIndex_lower_bound` | standard Lean axioms only |
| P62 | Theorem 52 (`thm:index-transfer`) | `MECD.Section8.index_transfer` | standard Lean axioms only |
| P63 | Theorem 4 (`thm:large-girth`) | `MECD.Section8.large_girth` | standard Lean axioms only |
| P64 | Lemma 51 (`lem:transfer-gadget`) | `MECD.Section8.gadget_lemma` | standard Lean axioms only |
| P65 | Lemma 21 (`lem:cycle-marks`) | `MECD.CubicLine.exists_marks_line_cycles`, `MECD.CubicLine.exists_represents`, `MECD.CubicLine.exists_marks_trailColouring`, `MECD.CubicLine.exists_marks_oneSplit`, `MECD.CubicLine.split_cycles`, `MECD.CubicLine.tourCycles_of_marks`, `MECD.CubicLine.trail_piece_partition`, `MECD.CubicLine.tour_decomposition` | standard Lean axioms only |
| P66 | Lemma 22 (`lem:arc-colours`) | `MECD.CubicLine.exists_arcColours` | standard Lean axioms only |
| P67 | Theorem 2 (`thm:markstrom`) | `MECD.CubicLine.ecdIndex_lineMultigraph_le_four` | conditional: Edmonds (Seymour (2.2)), Rizzi Proposition 8.1 |
| P68 | Theorem 1 (`thm:r-graphs`) | `MECD.RLine.ecdIndex_lineMultigraph_rGraph_le` | conditional: Edmonds (Seymour (2.2)), Rizzi Proposition 8.1 |
| P69 | Lemma 12 (`lem:euler-line`) | `MECD.RLine.hasECD_lineMultigraph_iff` | standard Lean axioms only |
| P70 | Lemma 14 (`lem:transition-tours`) | `MECD.RLine.exists_tours` | standard Lean axioms only |
| P71 | Lemma 15 (`lem:insert-four`) | `MECD.RLine.insert_four_exact`, `MECD.RLine.insert_four` | standard Lean axioms only |
| P72 | Lemma 16 (`lem:clique-detours`) | `MECD.RLine.clique_cycles`, `MECD.RLine.clique_detours` | standard Lean axioms only |
| P73 | Proposition 17 (`prop:odd-colours-line`) | `MECD.RLine.ecdIndex_lineMultigraph_le_of_flow` | standard Lean axioms only |
| P74 | Lemma 20 (`lem:matching-forests`) | `MECD.CubicLine.matching_forests` | standard Lean axioms only |
| P75 | Lemma 13 (`lem:tours-at-vertex`) | `MECD.RLine.tours_at_vertex` | standard Lean axioms only |
| P76 | Abelian Cayley graphs in the abstract and introduction | `MECD.CayleySteps.cayley_degree`, `MECD.CayleySteps.cayley_even_edge_colouring`, `MECD.CayleySteps.isECDIndex_cayley_even`, `MECD.CayleySteps.hasECD_cayley_iff` | conditional on Vizing for the colouring and classification. The degree equality uses standard Lean axioms only |
| P77 | Remark 19 (`rem:parallel-line`) | `MECD.SimpleLineRemark.simple_line_degree`, `MECD.SimpleLineRemark.twoVertexFive_isRGraph`, `MECD.SimpleLineRemark.twoVertexFive_edgeMultiplicity`, `MECD.SimpleLineRemark.twoVertexFive_simpleLineGraph_isK5`, `MECD.SimpleLineRemark.twoVertexFive_simpleLineGraph_noECD` | standard Lean axioms only |
| P78 | Remark 54 (`rem:order-girth`) | `MECD.Section8.exists_gadget_core`, `MECD.Section8.large_girth_of_order`, `MECD.Section8.exp_le_orderThreshold`, `MECD.Section8.orderThreshold_le_exp`, `MECD.Section8.growthBase_gt_one`, `MECD.Section8.large_girth_log_order` | standard Lean axioms only |

## Important interpretation notes

- P75 applies to every choice of Euler tours. In `TourPre`, transitions pair the darts of each type and every tour of that type visits all its eligible darts at any vertex it visits. The two labels different from the value of a dart give its two incident transitions. The two transitions may be parallel. Only P70 (Lemma 14) requires a choice making the transitions at each vertex a Hamilton cycle.
- Lemma 18 (`lem:disjoint-joins`) is Rizzi's cited theorem, declared as `MECD.External.rizzi_disjoint_joins`.
- P58 states Theorem 3 for arbitrary connection sets. P76 also covers groups of even order, including connection sets with involutions, and proves the full classification in the abstract. The even-order proof uses a subgroup of index two and the cited Vizing theorem. The older cyclic proofs P18 and P19 use Stong.
- P59 preserves the colour of each surviving edge of a specified coloured decomposition.
- In P65, the successor permutation after splitting has one cycle per nonempty colour class on each original factor cycle. The pieces partition the trail in the line multigraph itself. Each nonempty piece is an elementary even cycle whose length counts the detours at marks. For every alternating arc colouring, the red and blue subgraphs separately decompose into vertex-disjoint cycles.
- P71 increases the number of six-cycles by exactly one. The second endpoint keeps the upper-bound version.
- P77 suppresses parallel edges in the line multigraph and exhibits the five-edge example. P78 attains every admissible order at the stated threshold or above, including odd orders when the degree is divisible by four. It bounds the threshold exponentially and gives an explicit logarithmic girth bound.

- P18 and P19 share Proposition 23. The audit splits its degree-`4r` and degree-`4r+2` cases. P33 is printed as Lemma 45 and keeps its theorem-like label. P20-P21 and P23-P25 similarly retain legacy `thm:` or `cor:` labels while the printed source records them as propositions.
- P07 and P09 provide auxiliary coverage for Theorem 56. P06 is removed from the paper. P37 is a proved strengthening used in the proof of Theorem 43, not an additional printed theorem.
- P40-P41 certify equivalence of the stated SAT clause sets with the formal ECD predicates. They do not formalize solver execution, census generation, or runtime claims. P48 covers selected encoding properties, not all prose claims about implementation.
- See `checks/paper_statement_map.json` for graph-scope differences and statement-specific limits, including endpoint generalizations, and `checks/paper_statement_axioms.txt` for the recorded axiom list.
