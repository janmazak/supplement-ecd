module

public import MECD.SharedLemmas.SharedLemmasE1a
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Palette bijection at a regular vertex

At a vertex of degree `2 * r`, exactly `r` cycles of
an even cycle decomposition pass through it (`Graph.card_through_eq_of_degree`). If a palette
`Fin r` colours the cycles so that distinct cycles of one colour are vertex-disjoint, the colouring
restricted to the cycles through a fixed vertex is a bijection onto the palette.
-/

namespace MECD

open Graph
open Classical

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- RG03: when the graph is `2 * r`-regular and a palette assignment disjointly colours cycles
through each vertex, the induced map from the cycles through any fixed vertex to `Fin r` is a
bijection. -/
theorem regular_ecd_palette_bijective_at_vertex (D : Graph.EvenCycleDecomposition G) {r : ℕ}
    (color : Fin D.count → Fin r)
    (hdisj : ∀ i j : Fin D.count, i ≠ j → color i = color j →
      Disjoint (D.cycles i).vertexSupport (D.cycles j).vertexSupport)
    (hreg : ∀ v ∈ V(G), G.degree v = 2 * r) (v : α) (hv : v ∈ V(G)) :
    Function.Bijective (fun C : ↥(Finset.univ.filter
        (fun i : Fin D.count => v ∈ (D.cycles i).vertexSupport)) => color C.1) := by
  have hinj : Function.Injective (fun C : ↥(Finset.univ.filter
      (fun i : Fin D.count => v ∈ (D.cycles i).vertexSupport)) => color C.1) := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    apply Subtype.ext
    by_contra hne
    have hc : color i = color j := hij
    have hvi : v ∈ (D.cycles i).vertexSupport := (Finset.mem_filter.mp hi).2
    have hvj : v ∈ (D.cycles j).vertexSupport := (Finset.mem_filter.mp hj).2
    exact Set.disjoint_left.mp (hdisj i j hne hc) hvi hvj
  have hcard : Fintype.card ↥(Finset.univ.filter
      (fun i : Fin D.count => v ∈ (D.cycles i).vertexSupport)) = r := by
    rw [Fintype.card_coe]
    exact card_through_eq_of_degree D v (hreg v hv)
  have hequiv : ↥(Finset.univ.filter
      (fun i : Fin D.count => v ∈ (D.cycles i).vertexSupport)) ≃ Fin r :=
    Fintype.equivOfCardEq (by rw [hcard, Fintype.card_fin])
  exact ⟨hinj, (Finite.injective_iff_surjective_of_equiv hequiv).mp hinj⟩

end MECD
