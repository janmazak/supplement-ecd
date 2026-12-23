module

public import Mathlib.Tactic.Ring
public import MECD.LineGraphCounting
public import MECD.EdgeParity
public import MECD.MeredithConnectivity
public import Cubic.Multigraph.VertexEdgeConnectivity
public import MECD.SharedLemmas.SharedLemmasE6

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# P36 (paper Section 10, Ref: "yet its line graph has no ecd"): the complete graph `K_{4k+3}` and its line graph

For every `k ≥ 1`:

* `K_{4k+3}` is `(4k+2)`-vertex-connected (deletion form `MECD.Meredith.IsVertexConnectedAt`),
* `K_{4k+3}` is `(4k+2)`-edge-connected (cut form `Graph.EdgeConnAtLeast`),
* the line graph of `K_{4k+3}` has no even-cycle decomposition, and its ecd index is `⊤`.

The line graph is `(8k+2)`-regular on `C(4k+3, 2)` vertices, so it has `(4k+1) C(4k+3, 2)`
edges. Since `C(4k+3, 2) = (4k+3)(2k+1)` is odd, the edge count is odd, and every even-cycle
decomposition has an even edge count (`MECD.no_ecd_of_odd_edge_card`).
The vertex connectivity of `K_n` is the shared candidate `Graph.ofSimpleGraph_top_isVertexConnected`;
edge connectivity follows from vertex connectivity (`Graph.edgeConnAtLeast_of_vertexConnected`).
-/

namespace MECD.LineGraphCompleteObstruction

open Graph

/-- Handshaking on the line graph of a regular simple graph: the line graph has
`(2m - 2)`-regular degrees on the `|E(H)|` edge vertices, so `2 |E(L(H))| = |E(H)| (2m - 2)`. -/
theorem two_mul_card_edge_lineGraph_regular {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {m : ℕ} (hreg : ∀ u, H.degree u = m)
    [DecidableRel H.lineGraph.Adj] :
    2 * Nat.card E(Graph.ofSimpleGraph H.lineGraph) = Fintype.card H.edgeSet * (2 * m - 2) := by
  have hsum := H.lineGraph.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ x : H.edgeSet, H.lineGraph.degree x = 2 * m - 2 := fun x => by
    rw [← Graph.degree_ofSimpleGraph H.lineGraph x]
    exact MECD.LineGraphCounting.degree_lineGraph_of_regular H hreg x
  rw [Finset.sum_congr rfl (fun x _ => hdeg x), Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at hsum
  have hE : Nat.card E(Graph.ofSimpleGraph H.lineGraph) = H.lineGraph.edgeFinset.card := by
    rw [SimpleGraph.edgeFinset_card]
    exact @Nat.card_eq_fintype_card _ H.lineGraph.fintypeEdgeSet
  rw [hE, hsum]

/-- The number of edges of the line graph of `K_{4k+3}` is `(4k+1) * C(4k+3, 2)`. -/
theorem card_edge_lineGraph_top (k : ℕ) :
    Nat.card E(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin (4 * k + 3))).lineGraph) =
      (4 * k + 3).choose 2 * (4 * k + 1) := by
  classical
  have hreg : ∀ u, (⊤ : SimpleGraph (Fin (4 * k + 3))).degree u = 4 * k + 2 := fun u => by
    rw [SimpleGraph.complete_graph_degree, Fintype.card_fin]
    omega
  have h := two_mul_card_edge_lineGraph_regular (⊤ : SimpleGraph (Fin (4 * k + 3))) hreg
  have hVL : Fintype.card (⊤ : SimpleGraph (Fin (4 * k + 3))).edgeSet =
      (4 * k + 3).choose 2 := by
    rw [← SimpleGraph.edgeFinset_card, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin]
  rw [hVL, show 2 * (4 * k + 2) - 2 = 2 * (4 * k + 1) by omega] at h
  exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) (by rw [h]; ring)

/-- `C(4k+3, 2) = (4k+3)(2k+1)`, which is odd. -/
theorem odd_choose_two_four_mul_add_three (k : ℕ) : Odd ((4 * k + 3).choose 2) := by
  have hc : (4 * k + 3).choose 2 = (4 * k + 3) * (2 * k + 1) := by
    rw [Nat.choose_two_right]
    have h1 : 4 * k + 3 - 1 = 2 * (2 * k + 1) := by omega
    rw [h1, show (4 * k + 3) * (2 * (2 * k + 1)) = 2 * ((4 * k + 3) * (2 * k + 1)) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
  rw [hc]
  have h1 : Odd (4 * k + 3) := ⟨2 * k + 1, by ring⟩
  have h2 : Odd (2 * k + 1) := ⟨k, by ring⟩
  exact h1.mul h2

/-- The line graph of `K_{4k+3}` has no even-cycle decomposition and no `j`-ecd for any `j`
(its edge count is odd). -/
theorem no_ecd_lineGraph_top (k : ℕ) :
    (¬ Nonempty (Graph.EvenCycleDecomposition
      (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin (4 * k + 3))).lineGraph))) ∧
    ∀ j : ℕ, ¬ Graph.HasKECD (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin (4 * k + 3))).lineGraph) j :=
  MECD.no_ecd_of_odd_edge_card (by
    rw [card_edge_lineGraph_top]
    have h3 : Odd (4 * k + 1) := ⟨2 * k, by ring⟩
    exact (odd_choose_two_four_mul_add_three k).mul h3)

/-- P36 (paper Section 10, Ref: "yet its line graph has no ecd"), with the paper hypothesis `k ≥ 1`: the complete graph `K_{4k+3}` is
`(4k+2)`-vertex-connected and `(4k+2)`-edge-connected, and the line graph `L(K_{4k+3})` has no
even-cycle decomposition, so its ecd index is `⊤`. The graphs are simple, hence loopless with
parallel-edge-free edges; the line graph is taken on the shared `Graph` with its edge identities. -/
theorem proposition36_lineGraphCompleteGraph_noECD (k : ℕ) (_hk : 1 ≤ k) :
    MECD.Meredith.IsVertexConnectedAt
        (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin (4 * k + 3)))) (4 * k + 2) ∧
      (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin (4 * k + 3)))).EdgeConnAtLeast (4 * k + 2) ∧
      ¬ Nonempty (Graph.EvenCycleDecomposition
        (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin (4 * k + 3))).lineGraph)) ∧
      Graph.ecdIndex (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin (4 * k + 3))).lineGraph) = ⊤ := by
  have hvc : MECD.Meredith.IsVertexConnectedAt
      (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin (4 * k + 3)))) (4 * k + 2) :=
    Graph.ofSimpleGraph_top_isVertexConnected (4 * k + 3) (by omega)
  have hno := no_ecd_lineGraph_top k
  refine ⟨hvc, Graph.edgeConnAtLeast_of_vertexConnected
    (Set.toFinite _) hvc.isVertexConnected, hno.1, ?_⟩
  unfold Graph.ecdIndex
  exact iInf_eq_top.mpr fun j => iInf_eq_top.mpr fun h => absurd h (hno.2 j)

end MECD.LineGraphCompleteObstruction
