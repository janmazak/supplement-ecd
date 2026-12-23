module

public import Cubic.Multigraph.Simple
public import Cubic.Multigraph.Degree
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-! The loopless instance and the incidence-to-adjacency lemma for
`Graph.ofSimpleGraph H`. The degree lemma `Graph.degree_ofSimpleGraph` is in the bundled
module `Cubic.Multigraph.Degree`. -/

namespace Graph

variable {V : Type*}

/-- `Graph.ofSimpleGraph H` is loopless. -/
instance instLooplessOfSimpleGraph (H : SimpleGraph V) : (Graph.ofSimpleGraph H).Loopless :=
  ⟨fun e x => Graph.ofSimpleGraph_not_isLoopAt H e x⟩

/-- An incident edge of `Graph.ofSimpleGraph H` at `x` is `s(x, w)` for a neighbour `w`. -/
theorem exists_adj_of_inc_ofSimpleGraph (H : SimpleGraph V) {x : V} {e : Sym2 V}
    (h : (Graph.ofSimpleGraph H).Inc e x) : ∃ w, H.Adj x w ∧ e = s(x, w) := by
  obtain ⟨he, hx⟩ := (Graph.ofSimpleGraph_inc H).mp h
  refine ⟨Sym2.Mem.other hx, ?_, (Sym2.other_spec hx).symm⟩
  have hmem : s(x, Sym2.Mem.other hx) ∈ H.edgeSet := by
    rw [Sym2.other_spec hx]
    exact he
  exact (SimpleGraph.mem_edgeSet H).mp hmem

end Graph
