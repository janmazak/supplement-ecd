module

public import MECD.ElementaryBounds

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# The zero-palette boundary case

A graph without edges has the empty decomposition, which is
a zero-palette ecd. Conversely a zero-palette ecd exists only when there are no edges to cover.
The hypothesis `IsEmpty E(G)` concerns only the edges of `G`, not the ambient type of edge labels.
-/

namespace MECD

open Graph

universe u v

variable {α : Type u} {β : Type v}

/-- If there are no edges, the empty family is a zero-palette ECD. -/
theorem emptyEdges_hasKECD_zero (G : Graph α β) (hE : IsEmpty E(G)) : Graph.HasKECD G 0 := by
  let D : Graph.EvenCycleDecomposition G := {
    count := 0
    cycles := fun i => Fin.elim0 i
    even := fun i => Fin.elim0 i
    covers := fun e => ⟨fun he => (hE.false ⟨e, he⟩).elim,
      fun ⟨i, _⟩ => Fin.elim0 i⟩
    unique := fun {_ i _} _ _ => Fin.elim0 i }
  exact ⟨D, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

/-- Zero palettes suffice iff there are no edges to cover. -/
theorem hasKECD_zero_iff_isEmpty (G : Graph α β) : Graph.HasKECD G 0 ↔ IsEmpty E(G) := by
  constructor
  · rintro ⟨D, c, _⟩
    constructor
    intro e
    obtain ⟨i, _⟩ := (D.covers e.1).mp e.2
    exact Fin.elim0 (c i)
  · intro hE
    exact emptyEdges_hasKECD_zero G hE

/-- Zero is the ecd index iff there are no edges to cover. -/
theorem isECDIndex_zero_iff_isEmpty (G : Graph α β) : Graph.IsECDIndex G 0 ↔ IsEmpty E(G) := by
  constructor
  · rintro ⟨hK, _⟩
    exact (hasKECD_zero_iff_isEmpty G).mp hK
  · intro hE
    refine ⟨(hasKECD_zero_iff_isEmpty G).mpr hE, ?_⟩
    intro l _
    exact Nat.zero_le l

end MECD
