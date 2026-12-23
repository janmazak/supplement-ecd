module

public import SimpleECD.External.Jaeger
public import MECD.Core
public import MECD.SharedLemmas.SharedLemmasE5i

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
## Jaeger's line-graph input for class-1 line graphs (E5i, for P35)

No axiom is introduced. The approved external input is the original axiom
`SimpleECD.External.jaeger_lineGraph_edgeColoring` (file `SimpleECD/External/Jaeger.lean`),
unchanged, for the odd-degree, even-edge-count branch of `thm:exact-class1-line-graph-index`.
This file imports only that axiom file. The shared form below is a theorem: the proper colourings
are transported between `Graph.ofSimpleGraph H` and the legacy labellings of `H` by the generic
conversions of `MECD.SharedLemmas.SharedLemmasE5i`. The audit therefore reports only
`SimpleECD.External.jaeger_lineGraph_edgeColoring`.
-/

open Graph

namespace MECD.External

/-- Jaeger's odd-degree line-graph input on the shared graph of a simple graph: a connected
`k`-regular simple graph (`k ≥ 3` odd) with a proper `k`-edge-colouring and an even number of
edges has a line graph with a proper `(2k-2)`-edge-colouring. -/
theorem jaeger_lineGraph_properColouring {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k)
    (hconn : H.Connected) (hregular : ∀ v, H.degree v = k)
    (hclass : ∃ c : Sym2 V → ℕ, (∀ e ∈ H.edgeSet, c e < k) ∧
      MECD.ProperEdgeColoring (Graph.ofSimpleGraph H) c)
    (hedges : Even H.edgeFinset.card) :
    ∃ c : Sym2 H.edgeSet → ℕ,
      (∀ e ∈ E(Graph.ofSimpleGraph H.lineGraph), c e < 2 * k - 2) ∧
      MECD.ProperEdgeColoring (Graph.ofSimpleGraph H.lineGraph) c := by
  classical
  obtain ⟨c, hbound, hproper⟩ := hclass
  obtain ⟨f, hf⟩ := Graph.labelling_of_properColouring_ofSimpleGraph H hbound hproper
  obtain ⟨g, hg⟩ := SimpleECD.External.jaeger_lineGraph_edgeColoring H k hk hodd hconn hregular
    ⟨f, hf⟩ hedges
  obtain ⟨c', hc'b, hc'p⟩ := Graph.properColouring_ofSimpleGraph_of_labelling H.lineGraph g hg
  exact ⟨c', hc'b, hc'p⟩

end MECD.External
