module

public import MECD.CubicLineArcColours
public import MECD.CubicLineMarks
public import MECD.CubicLineLocal
public import MECD.CubicLineQ
public import Cubic.Multigraph.Schoenberger

@[expose] public section

/-! Line graphs of bridgeless cubic multigraphs have ecd index at most 4 (paper `thm:markstrom`). -/

namespace MECD.CubicLine

open Graph

universe u v

/-- Paper `thm:markstrom`: the line graph of a bridgeless loopless cubic multigraph has an ecd with
four colours. Bridgeless means that no vertex set has exactly one boundary edge, so `G` may be
disconnected. -/
theorem ecdIndex_lineMultigraph_le_four {α : Type u} {β : Type v} (G : Graph α β) [G.Loopless]
    (hV : V(G).Finite) (hE : E(G).Finite) (hC : ∀ v ∈ V(G), G.degree v = 3)
    (hb : ∀ S ⊆ V(G), (G.edgeBoundary S).ncard ≠ 1) :
    (lineMultigraph G).ecdIndex ≤ 4 := by
  classical
  have := hV.fintype
  obtain ⟨M, hM, h3⟩ := exists_matching_three_cuts hV hE hC hb
  obtain ⟨R, a, m, hR⟩ := exists_represents hV hE hC hM
  obtain ⟨X₀, Y₀, h₀⟩ := exists_rainbow hE hC hb hM h3 hR
  -- Minimize the union, with the 2-factor fixed.
  let U := {W : Finset V(G) | ∃ X Y, R.Rainbow X Y ∧ X ∪ Y = W}
  obtain ⟨W, ⟨X, Y, h, rfl⟩, hmin⟩ := (Set.toFinite U).exists_minimal
    ⟨_, X₀, Y₀, h₀, rfl⟩
  have hm : R.MinimalUnion X Y := fun A B hab hsub =>
    hsub.antisymm (hmin ⟨A, B, hab, rfl⟩ hsub)
  obtain ⟨D, κ, hD⟩ := exists_marks R h.closed h.even_ends
  obtain ⟨c, hc, hl⟩ := exists_arcColours R h hm hD.parity
  obtain ⟨f, hf⟩ := exists_isLineColouring R h.closed hD hc hl
  have h := hasKECD_of_isLineColouring hV hM hR hf
  exact iInf₂_le_of_le 4 h le_rfl

end MECD.CubicLine
