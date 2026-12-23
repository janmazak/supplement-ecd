module

public import MECD.Core
public import MECD.SharedLemmas.SharedLemmasE1a

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Negative controls on one vertex

On the shared multigraph framework, an elementary cycle may be a loop (a one-edge cycle), so a one-vertex graph can carry a
cycle of length one. The even-cycle decomposition excludes such cycles by parity, and the control
below uses that parity. The assertion that a one-vertex graph has no cycle at all is false here,
because loops are allowed, so the control is stated only for even-cycle decompositions.
-/

namespace MECD

open Graph

universe v

variable {β : Type v}

/-- On one vertex, every elementary cycle has length one: its departure list is a nodup list in
`Fin 1`, and it is nonempty. -/
theorem oneVertex_cycle_length_eq_one (G : Graph (Fin 1) β) (C : Graph.Walk.Cycle (G := G)) :
    C.walk.length = 1 := by
  have h1 : C.walk.tails.length ≤ 1 := by
    have := C.simple.length_le_card (α := Fin 1)
    simpa using this
  rw [Graph.length_tails] at h1
  have hpos := C.nonempty
  omega

/-- A one-vertex graph with an edge has no ecd of any palette size: every cycle through an edge
has length one, which is odd. -/
theorem oneVertex_nonemptyEdges_noKECD (G : Graph (Fin 1) β) (k : ℕ) [Nonempty E(G)] :
    ¬ Graph.HasKECD G k := by
  rintro ⟨D, _, _⟩
  obtain ⟨e⟩ := ‹Nonempty E(G)›
  obtain ⟨i, _⟩ := (D.covers e.1).mp e.2
  have hlen := oneVertex_cycle_length_eq_one G (D.cycles i)
  have heven := D.even i
  rw [hlen] at heven
  exact Nat.not_even_one heven

end MECD
