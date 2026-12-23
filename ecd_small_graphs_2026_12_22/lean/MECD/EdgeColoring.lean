module

public import MECD.ColoringCharacterization
public import MECD.SharedLemmas.SharedLemmasE1a

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Proper edge colourings of ecd graphs

The two directions of the colouring characterization are in `MECD.ColoringCharacterization`
(P02/P04). An ecd gives a proper edge colouring with twice as many colours. Conversely, a
proper `2k`-colouring of a `2k`-regular graph gives a local ecd colouring with `k` classes.
The incident-edge counting lemmas are in `MECD.ProperColorCounting`.

This module adds the palette-form consequences used by the regular and line-graph packets: an ecd
with `k` classes yields a proper colouring of the actual edges with palette `2k`, and a vertex of an
ecd graph sees at most `2k` edges.
-/

namespace MECD

open Graph

universe u v

variable {α : Type u} {β : Type v}

/-- An ecd with `k` classes gives a proper edge colouring of the actual edges with palette
`2 * k` (the palette form of the ecd index). Parallel edges and digons are allowed. -/
theorem hasKECD_exists_properColouring {G : Graph α β} {k : ℕ} (h : Graph.HasKECD G k) :
    ∃ c : β → ℕ, (∀ e ∈ E(G), c e < 2 * k) ∧ ProperEdgeColoring G c := by
  have : G.Loopless := by
    obtain ⟨D, _, _⟩ := h
    exact D.isLoopless
  obtain ⟨f, hf⟩ := hasKECD_implies_localECDColouring (G := G) h
  exact properColouring_of_localECDColouring hf

/-- In an ecd graph with `k` classes every vertex has degree at most `2 * k`. -/
theorem degree_le_two_mul_of_hasKECD {G : Graph α β} {k : ℕ} (h : Graph.HasKECD G k) (x : α) :
    G.degree x ≤ 2 * k := by
  have : G.Loopless := by
    obtain ⟨D, _, _⟩ := h
    exact D.isLoopless
  have hE : E(G).Finite := by
    obtain ⟨D, _, _⟩ := h
    exact Graph.EvenCycleDecomposition.edgeSet_finite D
  obtain ⟨c, hc, hp⟩ := hasKECD_exists_properColouring h
  exact degree_le_of_properColouring hE hc hp x

end MECD
