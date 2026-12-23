module

public import MECD.ColoringCharacterization

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-! Transport local ecd colourings and ecd-index statements across incidence bijections of the
actual vertices and edges. These maps need not extend to equivalences of the ambient name types. -/

namespace MECD

open Graph
open Classical

universe u v u' v'

/-- Transport a local ecd colouring across bijections of the actual vertices and edges that
preserve incidence. Colours outside the target edge set are set to an arbitrary default. -/
theorem localECDColoring_transport_equiv
    {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
    {G : Graph α β} {H : Graph α' β'}
    (vertexEquiv : {x : α // x ∈ V(G)} ≃ {x : α' // x ∈ V(H)})
    (edgeEquiv : {e : β // e ∈ E(G)} ≃ {e : β' // e ∈ E(H)})
    (incidence : ∀ e x, H.Inc (edgeEquiv e).val (vertexEquiv x).val ↔ G.Inc e.val x.val)
    {k : ℕ} {f : β → ℕ × Bool} (hf : LocalECDColoring G k f) :
    LocalECDColoring H k (fun e' =>
      if he' : e' ∈ E(H) then f (edgeEquiv.symm ⟨e', he'⟩).val else (0, false)) := by
  let colour : β' → ℕ × Bool := fun e' =>
    if he' : e' ∈ E(H) then f (edgeEquiv.symm ⟨e', he'⟩).val else (0, false)
  change LocalECDColoring H k colour
  have colour_eq (e' : β') (he' : e' ∈ E(H)) :
      colour e' = f (edgeEquiv.symm ⟨e', he'⟩).val := by
    simp [colour, he']
  refine ⟨?_, ?_, ?_⟩
  · intro x' e' h' hev' hhv' hne' hclass
    have he' : e' ∈ E(H) := Graph.Inc.edge_mem hev'
    have hh' : h' ∈ E(H) := Graph.Inc.edge_mem hhv'
    have hx' : x' ∈ V(H) := hev'.vertex_mem
    let e0 : {e : β // e ∈ E(G)} := edgeEquiv.symm ⟨e', he'⟩
    let h0 : {e : β // e ∈ E(G)} := edgeEquiv.symm ⟨h', hh'⟩
    let x0 : {x : α // x ∈ V(G)} := vertexEquiv.symm ⟨x', hx'⟩
    have hev0 : G.Inc e0.val x0.val := by
      have h := (incidence e0 x0).mp
      simpa [e0, x0] using h (by simpa [e0, x0] using hev')
    have hhv0 : G.Inc h0.val x0.val := by
      have h := (incidence h0 x0).mp
      simpa [h0, x0] using h (by simpa [h0, x0] using hhv')
    have hne0 : e0.val ≠ h0.val := by
      intro heq
      apply hne'
      have hsub : e0 = h0 := Subtype.ext heq
      calc
        e' = (edgeEquiv e0).val := by simp [e0]
        _ = (edgeEquiv h0).val := congrArg Subtype.val (congrArg edgeEquiv hsub)
        _ = h' := by simp [h0]
    have hclass0 : (f e0.val).1 = (f h0.val).1 := by
      simp only [colour_eq e' he', colour_eq h' hh'] at hclass
      simpa [e0, h0] using hclass
    have h := hf.1 x0.val e0.val h0.val hev0 hhv0 hne0 hclass0
    simpa only [colour_eq e' he', colour_eq h' hh'] using (by simpa [e0, h0] using h)
  · intro x' e' hev'
    have he' : e' ∈ E(H) := Graph.Inc.edge_mem hev'
    have hx' : x' ∈ V(H) := hev'.vertex_mem
    let e0 : {e : β // e ∈ E(G)} := edgeEquiv.symm ⟨e', he'⟩
    let x0 : {x : α // x ∈ V(G)} := vertexEquiv.symm ⟨x', hx'⟩
    have hev0 : G.Inc e0.val x0.val := by
      have h := (incidence e0 x0).mp
      simpa [e0, x0] using h (by simpa [e0, x0] using hev')
    obtain ⟨h, hh, hne, hclass⟩ := hf.2.1 x0.val e0.val hev0
    have hhE : h ∈ E(G) := Graph.Inc.edge_mem hh
    let h0 : {e : β // e ∈ E(G)} := ⟨h, hhE⟩
    let h' : {e : β' // e ∈ E(H)} := edgeEquiv h0
    have hh' : H.Inc h'.val x' := by
      have h := (incidence h0 x0).mpr
      simpa [h0, h', x0] using h hh
    refine ⟨h'.val, hh', ?_, ?_⟩
    · intro heq
      apply hne
      have hsub : h' = ⟨e', he'⟩ := Subtype.ext heq
      have hback := congrArg edgeEquiv.symm hsub
      simpa [h', h0, e0] using congrArg Subtype.val hback
    · rw [colour_eq h'.val (Graph.Inc.edge_mem hh'), colour_eq e' he']
      simpa [h', h0, e0] using hclass
  · intro e' he'
    let e0 : {e : β // e ∈ E(G)} := edgeEquiv.symm ⟨e', he'
    ⟩
    rw [colour_eq e' he']
    simpa [e0] using hf.2.2 e0.val e0.property

/-- An actual-vertex/actual-edge incidence equivalence preserves the existence of every ecd
palette. -/
theorem hasKECD_iff_of_actualIncidenceEquiv
    {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
    {G : Graph α β} {H : Graph α' β'} [G.Loopless] [H.Loopless]
    (hGE : E(G).Finite) (hHE : E(H).Finite)
    (vertexEquiv : {x : α // x ∈ V(G)} ≃ {x : α' // x ∈ V(H)})
    (edgeEquiv : {e : β // e ∈ E(G)} ≃ {e : β' // e ∈ E(H)})
    (incidence : ∀ e x, H.Inc (edgeEquiv e).val (vertexEquiv x).val ↔ G.Inc e.val x.val)
    (k : ℕ) : Graph.HasKECD G k ↔ Graph.HasKECD H k := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := (hasKECD_iff_exists_localECDColouring hGE).mp h
    exact (hasKECD_iff_exists_localECDColouring hHE).mpr
      ⟨_, localECDColoring_transport_equiv vertexEquiv edgeEquiv incidence hf⟩
  · intro h
    obtain ⟨f, hf⟩ := (hasKECD_iff_exists_localECDColouring hHE).mp h
    have hinc : ∀ e x, G.Inc (edgeEquiv.symm e).val (vertexEquiv.symm x).val ↔ H.Inc e.val x.val := by
      intro e x
      simpa using (incidence (edgeEquiv.symm e) (vertexEquiv.symm x)).symm
    exact (hasKECD_iff_exists_localECDColouring hGE).mpr
      ⟨_, localECDColoring_transport_equiv vertexEquiv.symm edgeEquiv.symm hinc hf⟩

/-- The ecd index is invariant under bijections of the actual vertices and edges preserving
incidence. -/
theorem ecdIndex_eq_of_actualIncidenceEquiv
    {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
    {G : Graph α β} {H : Graph α' β'} [G.Loopless] [H.Loopless]
    (hGE : E(G).Finite) (hHE : E(H).Finite)
    (vertexEquiv : {x : α // x ∈ V(G)} ≃ {x : α' // x ∈ V(H)})
    (edgeEquiv : {e : β // e ∈ E(G)} ≃ {e : β' // e ∈ E(H)})
    (incidence : ∀ e x, H.Inc (edgeEquiv e).val (vertexEquiv x).val ↔ G.Inc e.val x.val) :
    Graph.ecdIndex G = Graph.ecdIndex H := by
  unfold Graph.ecdIndex
  apply le_antisymm
  · apply le_iInf₂
    intro k hk
    have hk' := (hasKECD_iff_of_actualIncidenceEquiv hGE hHE vertexEquiv edgeEquiv incidence k).mpr hk
    exact Graph.ecdIndex_le_of_hasKECD hk'
  · apply le_iInf₂
    intro k hk
    have hk' := (hasKECD_iff_of_actualIncidenceEquiv hGE hHE vertexEquiv edgeEquiv incidence k).mp hk
    exact Graph.ecdIndex_le_of_hasKECD hk'

end MECD
