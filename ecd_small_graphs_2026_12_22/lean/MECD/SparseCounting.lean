module

public import MECD.Degree

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Sparse degree statistic on decomposed multigraphs

The vertex type is finite (`[Fintype α]`). The function `maxDegreeFin` is the natural-valued maximum degree over that type. The
connectedness-to-minimum-degree step is in `MECD.GraphConnectivity`.
-/

namespace MECD

open Graph

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- The natural-valued maximum degree over a finite ambient vertex type. -/
noncomputable def maxDegreeFin [Fintype α] (G : Graph α β) : ℕ :=
  Finset.univ.sup G.degree

/-- The sparse degree statistic `∑ v, (d v / 2) * (d v / 2 - 1)` with `d v = G.degree v`. -/
noncomputable def sparseDegreeStatistic [Fintype α] (G : Graph α β) : ℕ :=
  ∑ v : α, (G.degree v / 2) * (G.degree v / 2 - 1)

theorem sum_sub_one_eq_sum_sub_card {γ : Type*} (s : Finset γ) (f : γ → ℕ)
    (h : ∀ x ∈ s, 1 ≤ f x) :
    (∑ x ∈ s, (f x - 1)) = (∑ x ∈ s, f x) - s.card := by
  calc
    (∑ x ∈ s, (f x - 1)) = (∑ x ∈ s, f x) - (∑ x ∈ s, (1 : ℕ)) :=
      Finset.sum_tsub_distrib s (fun x hx => h x hx)
    _ = (∑ x ∈ s, f x) - s.card := by simp

theorem degree_le_maxDegreeFin [Fintype α] (x : α) : G.degree x ≤ maxDegreeFin G :=
  Finset.le_sup (f := G.degree) (Finset.mem_univ x)

theorem sparseDegreeStatistic_le_maxDegreeFin_half_mul_excess [Fintype α] (G : Graph α β) :
    sparseDegreeStatistic G ≤
      (maxDegreeFin G / 2) * (∑ v : α, (G.degree v / 2 - 1)) := by
  unfold sparseDegreeStatistic
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  exact Nat.mul_le_mul (Nat.div_le_div_right (degree_le_maxDegreeFin v)) (le_refl _)

/-- Half the degrees sum to the edge count, for a loopless graph with a decomposition. -/
theorem sum_half_degrees_eq_card_edgeSet [Fintype α] [G.Loopless]
    (D : Graph.EvenCycleDecomposition G) :
    (∑ v : α, G.degree v / 2) = Nat.card E(G) := by
  have h2 : ∀ v : α, G.degree v = 2 * (G.degree v / 2) := by
    intro v
    obtain ⟨r, hr⟩ := degree_even D v
    omega
  have hsum : (∑ v : α, G.degree v) = 2 * (∑ v : α, G.degree v / 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun v _ => h2 v)
  have hs := sum_degrees_eq_two_mul_card_edgeSet D
  omega

theorem sparseDegreeStatistic_le_maxDegreeFin_half_mul_edge_surplus [Fintype α] [G.Loopless]
    (D : Graph.EvenCycleDecomposition G) (hmin : ∀ v : α, 2 ≤ G.degree v) :
    sparseDegreeStatistic G ≤
      (maxDegreeFin G / 2) * (Nat.card E(G) - Fintype.card α) := by
  have h1 : ∀ x ∈ (Finset.univ : Finset α), 1 ≤ G.degree x / 2 := by
    intro x _
    obtain ⟨r, hr⟩ := degree_even D x
    have h2 := hmin x
    omega
  have hsub : (∑ v : α, (G.degree v / 2 - 1)) =
      (∑ v : α, G.degree v / 2) - Fintype.card α := by
    have h := sum_sub_one_eq_sum_sub_card (Finset.univ : Finset α)
      (fun x : α => G.degree x / 2) h1
    simpa [Finset.card_univ] using h
  calc sparseDegreeStatistic G
      ≤ (maxDegreeFin G / 2) * (∑ v : α, (G.degree v / 2 - 1)) :=
        sparseDegreeStatistic_le_maxDegreeFin_half_mul_excess G
    _ = (maxDegreeFin G / 2) * (Nat.card E(G) - Fintype.card α) := by
        rw [hsub, sum_half_degrees_eq_card_edgeSet D]

end MECD
