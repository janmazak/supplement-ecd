module

public import MECD.ElementaryBounds

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Palette lower bound on three vertices

On a multigraph with vertex
type `Fin 3`, every elementary even cycle has length two, and two cycles with disjoint vertex
supports cannot coexist. So a `k`-ecd colours the cycles injectively, which gives
`|E| / 2 ≤ k`.
-/

namespace MECD

open Graph

universe v

variable {β : Type v} {G : Graph (Fin 3) β}

theorem length_le_three (C : Graph.Walk.Cycle (G := G)) : C.walk.length ≤ 3 := by
  have h := Fintype.card_le_of_injective (cvert C) (cvert_injective C)
  simpa using h

theorem length_eq_two_of_decomposition (D : Graph.EvenCycleDecomposition G) (i : Fin D.count) :
    (D.cycles i).walk.length = 2 := by
  have h2 := two_le_length_of_even (D.cycles i) (D.even i)
  have h3 := length_le_three (D.cycles i)
  obtain ⟨m, hm⟩ := D.even i
  omega

theorem card_edgeSet_eq_two_mul_count (D : Graph.EvenCycleDecomposition G) :
    Nat.card E(G) = 2 * D.count := by
  rw [card_edgeSet_eq_sum_lengths D]
  simp only [length_eq_two_of_decomposition D]
  simp [mul_comm]

theorem vertexImage_card (C : Graph.Walk.Cycle (G := G)) :
    (Finset.univ.image (cvert C)).card = C.walk.length := by
  rw [Finset.card_image_of_injective _ (cvert_injective C)]
  simp

theorem mem_vertexImage_iff (C : Graph.Walk.Cycle (G := G)) (v : Fin 3) :
    v ∈ Finset.univ.image (cvert C) ↔ v ∈ C.vertexSupport := by
  rw [mem_vertexSupport_iff]
  simp

theorem length_add_le_three_of_disjoint (C D : Graph.Walk.Cycle (G := G))
    (h : Disjoint C.vertexSupport D.vertexSupport) :
    C.walk.length + D.walk.length ≤ 3 := by
  have hdisj : Disjoint (Finset.univ.image (cvert C)) (Finset.univ.image (cvert D)) := by
    rw [Finset.disjoint_left]
    intro v hv hw
    exact (Set.disjoint_left.mp h) ((mem_vertexImage_iff C v).mp hv)
      ((mem_vertexImage_iff D v).mp hw)
  have hc := Finset.card_le_univ
    (Finset.univ.image (cvert C) ∪ Finset.univ.image (cvert D))
  rw [Finset.card_union_of_disjoint hdisj, vertexImage_card, vertexImage_card,
    Fintype.card_fin] at hc
  exact hc

/-- On three vertices a `k`-ecd has `|E| / 2 ≤ k`. -/
theorem hasKECD_half_card_le_palette {k : ℕ} (h : Graph.HasKECD G k) :
    Nat.card E(G) / 2 ≤ k := by
  obtain ⟨D, c, hc⟩ := h
  have hinj : Function.Injective c := by
    intro i j hij
    by_contra hne
    have hd := hc i j hne hij
    have hsum := length_add_le_three_of_disjoint (D.cycles i) (D.cycles j) hd
    rw [length_eq_two_of_decomposition D i, length_eq_two_of_decomposition D j] at hsum
    omega
  have hle : D.count ≤ k := by
    simpa using Fintype.card_le_of_injective c hinj
  rw [card_edgeSet_eq_two_mul_count D]
  omega

end MECD
