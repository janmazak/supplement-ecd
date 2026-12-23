module

public import Cubic.Multigraph.EvenCycleCounts
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
public import Mathlib.Algebra.BigOperators.Ring.Nat
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Data.Nat.Find

@[expose] public section

/-!
# Counting bounds for even cycle decompositions

Consequences of `Graph.EvenCycleDecomposition` on multigraphs, built on the position-indexed
counts of `Cubic/Multigraph/EvenCycleCounts.lean`:

* `Graph.card_through_eq_of_degree`: at a vertex of degree `2 * r`, exactly `r` decomposition cycles
  pass through it.
* `Graph.edge_card_even`: the edge count of an even cycle decomposition is even.
* `Graph.card_mul_length_le_edge_card`: a uniform lower bound on cycle lengths bounds the number of
  cycles by the edge count.
* `Graph.card_le_edge_card_div_of_even_cycle_lengths_ge`: if every even elementary cycle has length
  at least `g > 0`, a decomposition has at most `|E(G)| / g` cycles.
-/

namespace Graph

open Classical

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- At a vertex of degree `2 * r`, exactly `r` cycles of an even cycle decomposition pass through
it. The `r = 0` case is the vacuous statement at an isolated vertex. -/
theorem card_through_eq_of_degree (D : Graph.EvenCycleDecomposition G) (v : α)
    {r : ℕ} (hreg : G.degree v = 2 * r) :
    (Finset.univ.filter (fun i : Fin D.count => v ∈ (D.cycles i).vertexSupport)).card = r := by
  have := D.isLoopless
  have h := degree_eq_two_mul_card_through D v
  rw [hreg] at h
  omega

/-- The edge count of an even cycle decomposition is even, since each cycle has even length. -/
theorem edge_card_even (D : Graph.EvenCycleDecomposition G) : Even (Nat.card E(G)) := by
  rw [card_edgeSet_eq_sum_lengths D]
  exact Finset.even_sum _ fun i _ => D.even i

/-- Lower bound on the number of cycles from a uniform lower bound on cycle lengths:
`g * count ≤ |E(G)|`. -/
theorem card_mul_length_le_edge_card (D : Graph.EvenCycleDecomposition G) {g : ℕ}
    (hlength : ∀ i : Fin D.count, g ≤ (D.cycles i).walk.length) :
    g * D.count ≤ Nat.card E(G) := by
  rw [card_edgeSet_eq_sum_lengths D]
  have hle : ∑ _i : Fin D.count, g ≤ ∑ i : Fin D.count, (D.cycles i).walk.length :=
    Finset.sum_le_sum fun i _ => hlength i
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_comm] using hle

/-- If every even elementary cycle of `G` has length at least `g > 0`, a decomposition has at most
`|E(G)| / g` cycles. -/
theorem card_le_edge_card_div_of_even_cycle_lengths_ge (D : Graph.EvenCycleDecomposition G)
    {g : ℕ} (hg : 0 < g)
    (hlength : ∀ C : Graph.Walk.Cycle (G := G),
      (∃ m : ℕ, C.walk.length = 2 * m) → g ≤ C.walk.length) :
    D.count ≤ Nat.card E(G) / g := by
  have hbound : g * D.count ≤ Nat.card E(G) :=
    card_mul_length_le_edge_card D (fun i => hlength (D.cycles i) (by
      obtain ⟨m, hm⟩ := D.even i
      exact ⟨m, by omega⟩))
  rw [Nat.mul_comm] at hbound
  exact (Nat.le_div_iff_mul_le hg).mpr hbound

end Graph
