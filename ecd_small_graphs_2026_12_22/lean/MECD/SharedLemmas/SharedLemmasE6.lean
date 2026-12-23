module

public import Cubic.Multigraph.Connectivity
public import Cubic.Multigraph.Simple
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-! Shared-library candidates (E6, for P36): vertex connectivity of complete graphs on the shared
`Graph`. Imports only `Cubic.*` and Mathlib, so the module is movable into `Cubic/Multigraph/`.
The vertex-connectivity predicate is written in its unfolded deletion form (the same form as
`MECD.Meredith.IsVertexConnectedAt`): `d < |V(H)|` and every deletion of fewer than `d` vertices
leaves a connected induced subgraph. -/

namespace Graph

/-- The complete graph `K_n` (`n ≥ 2`), as a shared graph, is `(n - 1)`-vertex-connected in the
deletion sense: it has `n > n - 1` vertices, and deleting fewer than `n - 1` vertices leaves a
connected induced subgraph. -/
theorem ofSimpleGraph_top_isVertexConnected (n : ℕ) (hn : 2 ≤ n) :
    n - 1 < (V(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n)))).ncard ∧
      ∀ S : Set (Fin n), S ⊆ V(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))) →
        S.ncard < n - 1 →
        ((Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))).induce
          (V(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))) \ S)).Connected := by
  classical
  have hV : V(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))) = Set.univ := rfl
  rw [hV, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨by omega, ?_⟩
  intro S _ hS
  rw [hV] at *
  have hdiff : (Set.univ \ S).ncard = n - S.ncard := by
    rw [Set.ncard_sdiff (Set.subset_univ S), Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hcard : 2 ≤ (Set.univ \ S).ncard := by omega
  have hne : (Set.univ \ S).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _)]
    omega
  -- any two distinct surviving vertices are adjacent in the complete graph
  have hadj : ∀ x y : Fin n, x ∈ Set.univ \ S → y ∈ Set.univ \ S → x ≠ y →
      ((Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))).induce (Set.univ \ S)).Adj x y := by
    intro x y hx hy hxy
    refine ⟨s(x, y), ⟨rfl, ?_⟩, hx, hy⟩
    simpa using hxy
  obtain ⟨x, hx⟩ := hne
  rw [Graph.connected_iff_toSimpleGraph, SimpleGraph.connected_iff]
  refine ⟨fun u v => ?_, ⟨⟨x, hx⟩⟩⟩
  by_cases huv : u = v
  · subst huv
    exact SimpleGraph.Reachable.refl _
  · refine SimpleGraph.Adj.reachable ?_
    rw [Graph.toSimpleGraph_adj]
    exact ⟨huv, hadj u.1 v.1 u.2 v.2 (fun h => huv (Subtype.ext h))⟩

end Graph
