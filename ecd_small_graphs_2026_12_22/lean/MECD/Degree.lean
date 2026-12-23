module

public import MECD.ElementaryBounds
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Degrees of decomposed loopless multigraphs

For a loopless multigraph with an even-cycle decomposition `D`, the degree of a vertex `v` is
twice the number of cycles through `v`: each such cycle contributes exactly its two incident
edges at `v`, and the cycles partition the edge set.
-/

namespace MECD

open Graph

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

theorem kecd_degree_bound [G.Loopless] {k : ℕ} (hk : Graph.HasKECD G k) (v : α) :
    G.degree v ≤ 2 * k := by
  obtain ⟨D, c, hc⟩ := hk
  rw [degree_eq_two_mul_card_through D v]
  have := card_through_le_palette D c hc v
  omega

theorem maxDegree_le_two_mul_of_hasKECD [G.Loopless] {k : ℕ} (hk : Graph.HasKECD G k) :
    maxDegree G ≤ ((2 * k : ℕ) : ℕ∞) :=
  maxDegree_le_of_forall fun v _ => kecd_degree_bound hk v

/-- Elementary ecd bounds: `maxDegree ≤ 2 * k` and `k ≤ |E| / 2`. -/
theorem elementary_ecd_bounds [G.Loopless] {k : ℕ} (h : Graph.IsECDIndex G k) :
    maxDegree G ≤ ((2 * k : ℕ) : ℕ∞) ∧ k ≤ Nat.card E(G) / 2 :=
  ⟨maxDegree_le_two_mul_of_hasKECD h.1, ecd_index_upper_edge_bound h⟩

theorem elementary_ecd_bounds_of_decomposition [G.Loopless]
    (D : Graph.EvenCycleDecomposition G) :
    ∃ k : ℕ, Graph.IsECDIndex G k ∧ maxDegree G ≤ ((2 * k : ℕ) : ℕ∞) ∧
      k ≤ Nat.card E(G) / 2 := by
  obtain ⟨k, hk⟩ := exists_ecd_index_of_decomposition D
  exact ⟨k, hk, (elementary_ecd_bounds hk).1, (elementary_ecd_bounds hk).2⟩

end MECD
