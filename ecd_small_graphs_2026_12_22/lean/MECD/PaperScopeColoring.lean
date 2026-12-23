module

public import MECD.Core
public import MECD.CycleProperties
public import MECD.CycleAssembly
public import MECD.ColoringCharacterization

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-! The fixed-map form of the P02 characterization (E3b; reverse direction and realisation by E2c).

`IsGeometricECDColoring G k f`: a fixed edge map `f : β → ℕ × Bool` comes from an actual even-cycle
decomposition whose cycle classes are its first coordinates and whose second coordinates separate
distinct edges of one cycle at a common vertex. `isGeometricECDColoring_iff_localECDColoring` is P02
in fixed-map form: geometric colourings are exactly the local colourings (`LocalECDColoring`).
`hasKECD_iff_exists_isGeometricECDColoring` is the realisation statement: an ecd exists iff some
fixed map is a geometric colouring with the same number of classes. -/

namespace MECD

open Graph
open scoped Classical

variable {α β : Type*} {G : Graph α β}

/-- A fixed edge map realised by an even-cycle decomposition: the class of each edge is the colour
of its cycle, and distinct edges of one cycle at a common vertex carry different parity bits. -/
def IsGeometricECDColoring (G : Graph α β) (k : ℕ) (f : β → ℕ × Bool) : Prop :=
  ∃ D : Graph.EvenCycleDecomposition G, ∃ color : Fin D.count → Fin k,
    (∀ i j, i ≠ j → color i = color j →
      Disjoint (D.cycles i).vertexSupport (D.cycles j).vertexSupport) ∧
    (∀ i e, e ∈ (D.cycles i).walk.edges → (f e).1 = (color i : ℕ)) ∧
    (∀ i v e e', e ∈ (D.cycles i).walk.edges → e' ∈ (D.cycles i).walk.edges →
      G.Inc e v → G.Inc e' v → e ≠ e' → (f e).2 ≠ (f e').2)

/-- The geometric form implies the local characterization of P02 (`⇒`). -/
theorem localECDColoring_of_isGeometricECDColoring [G.Loopless] {k : ℕ} {f : β → ℕ × Bool}
    (h : IsGeometricECDColoring G k f) : LocalECDColoring G k f := by
  obtain ⟨D, color, hdisj, hcls, hbit⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro v e e' hev hev' hne hc
    obtain ⟨i, hi⟩ := (D.covers e).mp (mem_edgeSet_of_inc hev)
    obtain ⟨j, hj⟩ := (D.covers e').mp (mem_edgeSet_of_inc hev')
    have hcolor : color i = color j := by
      apply Fin.ext
      have h1 := hcls i e hi
      have h2 := hcls j e' hj
      omega
    have hij : i = j := by
      by_contra hne'
      exact Set.disjoint_left.mp (hdisj i j hne' hcolor)
        (cycle_mem_vertexSupport_of_inc (D.cycles i) hi hev)
        (cycle_mem_vertexSupport_of_inc (D.cycles j) hj hev')
    subst hij
    exact hbit i v e e' hi hj hev hev' hne
  · intro v e hev
    obtain ⟨i, hi⟩ := (D.covers e).mp (mem_edgeSet_of_inc hev)
    obtain ⟨h, hh, hvh, hne⟩ := cycle_exists_partner (D.cycles i) hi hev
    exact ⟨h, hvh, hne, by rw [hcls i h hh, hcls i e hi]⟩
  · intro e he
    obtain ⟨i, hi⟩ := (D.covers e).mp he
    rw [hcls i e hi]
    exact (color i).isLt

/-- The local characterization gives a geometric colouring (`⇐`): the decomposition is the pairing
decomposition of `SharedCandidatesE2b` for the map `f`, and the bits of two distinct edges of one
cycle at a vertex differ because they share the class of that cycle. -/
theorem isGeometricECDColoring_of_localECDColoring [G.Loopless] (hE : E(G).Finite) {k : ℕ}
    {f : β → ℕ × Bool} (h : LocalECDColoring G k f) : IsGeometricECDColoring G k f := by
  have hP := isClassPairing_of_localECDColoring hE h
  obtain ⟨hsep, -, hbound⟩ := h
  obtain ⟨D, cls, hcls, hdisj⟩ := Graph.IsClassPairing.exists_evenCycleDecomposition hE hP
  have hlt : ∀ i, cls i < k := by
    intro i
    obtain ⟨e, he⟩ := cycle_exists_edge (D.cycles i)
    have heG : e ∈ E(G) := Graph.Walk.edge_mem_of_mem_edges (D.cycles i).walk he
    have h1 : (f e).1 = cls i := hcls i e he
    rw [← h1]
    exact hbound e heG
  refine ⟨D, fun i => ⟨cls i, hlt i⟩, ?_, ?_, ?_⟩
  · intro i j hij hc
    exact hdisj i j hij (congrArg Fin.val hc)
  · intro i e he
    show (f e).1 = cls i
    exact hcls i e he
  · intro i v e e' he he' hv hv' hne
    have h1 : (f e).1 = cls i := hcls i e he
    have h2 : (f e').1 = cls i := hcls i e' he'
    exact hsep v e e' hv hv' hne (h1.trans h2.symm)

/-- P02 in fixed-map form: a fixed edge map is a geometric ecd colouring iff it is a local ecd
colouring, for a loopless finite multigraph. -/
theorem isGeometricECDColoring_iff_localECDColoring [G.Loopless] (hE : E(G).Finite) {k : ℕ}
    {f : β → ℕ × Bool} :
    IsGeometricECDColoring G k f ↔ LocalECDColoring G k f :=
  ⟨localECDColoring_of_isGeometricECDColoring,
    isGeometricECDColoring_of_localECDColoring hE⟩

/-- P02 realisation: an ecd of `G` with `k` classes exists iff some fixed edge map is a geometric
ecd colouring with `k` classes. -/
theorem hasKECD_iff_exists_isGeometricECDColoring [G.Loopless] (hE : E(G).Finite) {k : ℕ} :
    Graph.HasKECD G k ↔ ∃ f : β → ℕ × Bool, IsGeometricECDColoring G k f := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := (hasKECD_iff_exists_localECDColouring hE).mp h
    exact ⟨f, (isGeometricECDColoring_iff_localECDColoring hE).mpr hf⟩
  · rintro ⟨f, D, color, hdisj, -⟩
    exact ⟨D, color, hdisj⟩

end MECD
