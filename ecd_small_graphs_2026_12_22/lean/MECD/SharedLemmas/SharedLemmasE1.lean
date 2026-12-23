module

public import Cubic.Multigraph.Decomposition
public import Cubic.Multigraph.Degree
public import Cubic.Multigraph.CycleIncidence
public import Cubic.Multigraph.EvenCycleCounts
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Shared candidates: degree sums of even cycle decompositions

Facts about `Graph.EvenCycleDecomposition` on multigraphs, prepared for promotion into
`Cubic/Multigraph/`. The position-indexed cycle facts, `card_edgeSet_eq_sum_lengths` and
`degree_eq_two_mul_card_through` now live in `Cubic.Multigraph.EvenCycleCounts`. Content here:

* `Graph.EvenCycleDecomposition.two_mul_count_le`: twice the number of cycles is at most the edge
  count.
* `Graph.EvenCycleDecomposition.degree_even`, `vertexSupport_filter_card`,
  `sum_degrees_eq_two_mul_card_edgeSet`, `card_through_le_palette`: the remaining degree facts.
-/

namespace Graph

open Classical

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

theorem two_mul_count_le (D : Graph.EvenCycleDecomposition G) :
    2 * D.count ≤ Nat.card E(G) := by
  rw [card_edgeSet_eq_sum_lengths D]
  have hle : ∑ _i : Fin D.count, 2 ≤ ∑ i : Fin D.count, (D.cycles i).walk.length :=
    Finset.sum_le_sum fun i _ => two_le_length_of_even (D.cycles i) (D.even i)
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_comm] using hle


open Classical in
theorem degree_even [G.Loopless] (D : Graph.EvenCycleDecomposition G) (v : α) :
    Even (G.degree v) :=
  ⟨(Finset.univ.filter (fun i : Fin D.count => v ∈ (D.cycles i).vertexSupport)).card,
    by rw [degree_eq_two_mul_card_through D v, two_mul]⟩

open Classical in
theorem vertexSupport_filter_card (C : Graph.Walk.Cycle (G := G)) [Fintype α] :
    (Finset.univ.filter (fun x : α => x ∈ C.vertexSupport)).card = C.walk.length := by
  have heq : (Finset.univ.filter (fun x : α => x ∈ C.vertexSupport)) =
      Finset.univ.image (cvert C) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rw [mem_vertexSupport_iff]
  rw [heq, Finset.card_image_of_injective _ (cvert_injective C)]
  simp

open Classical in
/-- Sum of degrees is twice the edge count. -/
theorem sum_degrees_eq_two_mul_card_edgeSet [Fintype α] [G.Loopless]
    (D : Graph.EvenCycleDecomposition G) :
    (∑ x : α, G.degree x) = 2 * Nat.card E(G) := by
  have h1 : ∀ x : α, G.degree x = 2 * ∑ i : Fin D.count,
      (if x ∈ (D.cycles i).vertexSupport then 1 else 0) := by
    intro x
    rw [degree_eq_two_mul_card_through D x, Finset.card_filter]
  have h3 : (∑ x : α, G.degree x) =
      ∑ i : Fin D.count, 2 * ∑ x : α, (if x ∈ (D.cycles i).vertexSupport then 1 else 0) := by
    rw [Finset.sum_congr rfl (fun x _ => h1 x)]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have h4 : ∀ i : Fin D.count,
      2 * ∑ x : α, (if x ∈ (D.cycles i).vertexSupport then 1 else 0) =
        2 * (D.cycles i).walk.length := by
    intro i
    rw [← Finset.card_filter, vertexSupport_filter_card]
  rw [h3, card_edgeSet_eq_sum_lengths D, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => h4 i)

open Classical in
/-- A `k`-ecd has at most `k` cycles through each vertex: distinct cycles through `v` have distinct
colours, since same-coloured cycles are vertex-disjoint. -/
theorem card_through_le_palette (D : Graph.EvenCycleDecomposition G) {k : ℕ}
    (c : Fin D.count → Fin k)
    (hc : ∀ i j : Fin D.count, i ≠ j → c i = c j →
      Disjoint (D.cycles i).vertexSupport (D.cycles j).vertexSupport) (v : α) :
    (Finset.univ.filter (fun i : Fin D.count => v ∈ (D.cycles i).vertexSupport)).card ≤ k := by
  have hle : (Finset.univ.filter (fun i : Fin D.count => v ∈ (D.cycles i).vertexSupport)).card ≤
      (Finset.univ : Finset (Fin k)).card :=
    Finset.card_le_card_of_injOn c (fun i _ => Finset.mem_univ _) (by
      intro i hi j hj heq
      by_contra hne
      have hvi := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
      have hvj := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
      exact Set.disjoint_left.mp (hc i j hne heq) hvi hvj)
  simpa using hle

end Graph
