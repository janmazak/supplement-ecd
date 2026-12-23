module

public import MECD.CirculantRotationMerging

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Transport of local ecd colourings along a relabelling (E5i)

If `ψ` is a bijection of the vertices carrying the simple graph `H` onto the simple graph `K`
(`H.Adj x y ↔ K.Adj (ψ x) (ψ y)`), then a local ecd colouring `f` of `Graph.ofSimpleGraph H`
gives the local ecd colouring `e ↦ f (Sym2.map ψ.symm e)` of `Graph.ofSimpleGraph K`, with the same
palette. The colour support of a class at most shrinks under the transport (the support on `K` is
the `ψ`-image of the support on `H` of the transported class). This is used for the scaled factor
`C_n(2,4) ≅ C_n(1,2)` of the four-step circulant (P23).
-/

namespace MECD.CirculantScale

open Graph MECD.CirculantRotationMerging

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- The image of an edge of `H` under a relabelling satisfying the adjacency condition is an edge
of `K`. -/
private theorem map_mem_edgeSet {H K : SimpleGraph V} (ψ : V ≃ V)
    (hψ : ∀ x y, H.Adj x y ↔ K.Adj (ψ x) (ψ y)) {e : Sym2 V} (he : e ∈ H.edgeSet) :
    Sym2.map ψ e ∈ K.edgeSet := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet] at he
    rw [Sym2.map_mk, SimpleGraph.mem_edgeSet]
    exact (hψ a b).mp he

omit [Fintype V] [DecidableEq V] in
/-- The preimage of an edge of `K` under a relabelling satisfying the adjacency condition is an edge
of `H`. -/
private theorem map_symm_mem_edgeSet {H K : SimpleGraph V} (ψ : V ≃ V)
    (hψ : ∀ x y, H.Adj x y ↔ K.Adj (ψ x) (ψ y)) {e : Sym2 V} (he : e ∈ K.edgeSet) :
    Sym2.map ψ.symm e ∈ H.edgeSet := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet] at he
    rw [Sym2.map_mk, SimpleGraph.mem_edgeSet]
    refine (hψ _ _).mpr ?_
    rw [ψ.apply_symm_apply, ψ.apply_symm_apply]
    exact he

omit [Fintype V] [DecidableEq V] in
/-- A local ecd colouring transports along a relabelling of simple graphs. -/
theorem localECDColoring_map {H K : SimpleGraph V} (ψ : V ≃ V)
    (hψ : ∀ x y, H.Adj x y ↔ K.Adj (ψ x) (ψ y)) {k : ℕ} {f : Sym2 V → ℕ × Bool}
    (hf : LocalECDColoring (Graph.ofSimpleGraph H) k f) :
    LocalECDColoring (Graph.ofSimpleGraph K) k (fun e => f (Sym2.map ψ.symm e)) := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨?_, ?_, ?_⟩
  · intro v e e' hve hve' hne hcl hb
    have hI : ∀ x, (Graph.ofSimpleGraph K).Inc x v → (Graph.ofSimpleGraph H).Inc (Sym2.map ψ.symm x) (ψ.symm v) := by
      intro x hx
      obtain ⟨hxe, hvx⟩ := (Graph.ofSimpleGraph_inc K).mp hx
      exact (Graph.ofSimpleGraph_inc H).mpr ⟨map_symm_mem_edgeSet ψ hψ hxe,
        Sym2.mem_map.mpr ⟨v, hvx, rfl⟩⟩
    refine h1 (ψ.symm v) (Sym2.map ψ.symm e) (Sym2.map ψ.symm e') (hI e hve) (hI e' hve')
      (fun heq => hne (Sym2.map.injective ψ.symm.injective heq)) hcl hb
  · intro v e hve
    have hI : (Graph.ofSimpleGraph H).Inc (Sym2.map ψ.symm e) (ψ.symm v) := by
      obtain ⟨hxe, hvx⟩ := (Graph.ofSimpleGraph_inc K).mp hve
      exact (Graph.ofSimpleGraph_inc H).mpr ⟨map_symm_mem_edgeSet ψ hψ hxe,
        Sym2.mem_map.mpr ⟨v, hvx, rfl⟩⟩
    obtain ⟨g, hg, hne, hcl⟩ := h2 (ψ.symm v) (Sym2.map ψ.symm e) hI
    have hgH := (Graph.ofSimpleGraph_inc H).mp hg
    refine ⟨Sym2.map ψ g, ?_, ?_, ?_⟩
    · refine (Graph.ofSimpleGraph_inc K).mpr ⟨map_mem_edgeSet ψ hψ hgH.1, ?_⟩
      rw [Sym2.mem_map]
      exact ⟨ψ.symm v, hgH.2, ψ.apply_symm_apply v⟩
    · intro heq
      apply hne
      have := congrArg (Sym2.map ψ.symm) heq
      rw [Sym2.map_map, ψ.symm_comp_self, Sym2.map_id] at this
      exact this
    · show (f (Sym2.map ψ.symm (Sym2.map ψ g))).1 = (f (Sym2.map ψ.symm e)).1
      rw [Sym2.map_map, ψ.symm_comp_self, Sym2.map_id]
      exact hcl
  · intro e he
    exact h3 (Sym2.map ψ.symm e) (map_symm_mem_edgeSet ψ hψ he)

/-- The class support of a transported colouring has at most as many vertices as the original. -/
theorem card_colourSupport_map_le {H K : SimpleGraph V} (ψ : V ≃ V)
    (hψ : ∀ x y, H.Adj x y ↔ K.Adj (ψ x) (ψ y)) (f : Sym2 V → ℕ × Bool) (c : ℕ) :
    (colourSupport (Graph.ofSimpleGraph K) (fun e => f (Sym2.map ψ.symm e)) c).card ≤
      (colourSupport (Graph.ofSimpleGraph H) f c).card := by
  have hsub : colourSupport (Graph.ofSimpleGraph K) (fun e => f (Sym2.map ψ.symm e)) c ⊆
      (colourSupport (Graph.ofSimpleGraph H) f c).image ψ := by
    intro v hv
    rw [mem_colourSupport] at hv
    obtain ⟨e, hinc, hc⟩ := hv
    obtain ⟨hxe, hvx⟩ := (Graph.ofSimpleGraph_inc K).mp hinc
    rw [Finset.mem_image]
    refine ⟨ψ.symm v, ?_, ψ.apply_symm_apply v⟩
    rw [mem_colourSupport]
    exact ⟨Sym2.map ψ.symm e, (Graph.ofSimpleGraph_inc H).mpr
      ⟨map_symm_mem_edgeSet ψ hψ hxe, Sym2.mem_map.mpr ⟨v, hvx, rfl⟩⟩, hc⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

end MECD.CirculantScale
