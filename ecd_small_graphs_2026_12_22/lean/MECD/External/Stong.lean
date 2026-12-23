module

public import SimpleECD.External.Stong
public import MECD.Core
public import MECD.SharedLemmas.SharedLemmasE5i
public import MECD.SharedLemmas.SharedLemmasE5fSimpleDegree

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
## Stong's 1-factorization input for circulants (E5i, for P18, P19, and the complete graphs)

No axiom is introduced. The approved external input is the original axiom
`SimpleECD.External.stong_cyclicCirculant_edgeColoring` (file `SimpleECD/External/Stong.lean`),
unchanged. This file imports only that axiom file. Its shared form below is a theorem: the legacy
proper labelling of the circulant `SimpleGraph.circulantGraph S` is transported to the shared
`Graph.ofSimpleGraph` by `Graph.properColouring_ofSimpleGraph_of_labelling`. The audit of the theorem
therefore reports only `SimpleECD.External.stong_cyclicCirculant_edgeColoring`.
-/

open Graph

namespace MECD.External

/-- Stong's cyclic-circulant input on the shared graph: a connected, `d`-regular circulant of even
order `n` has a proper colouring of its actual edges with palette `d`. -/
theorem stong_cyclicCirculant_edgeColoring (n d : ℕ) [NeZero n] (heven : Even n)
    (S : Finset (ZMod n))
    (hconn : (Graph.ofSimpleGraph (SimpleGraph.circulantGraph (S : Set (ZMod n)))).Connected)
    (hregular : ∀ v,
      (Graph.ofSimpleGraph (SimpleGraph.circulantGraph (S : Set (ZMod n)))).degree v = d) :
    ∃ c : Sym2 (ZMod n) → ℕ,
      (∀ e ∈ E(Graph.ofSimpleGraph (SimpleGraph.circulantGraph (S : Set (ZMod n)))), c e < d) ∧
      MECD.ProperEdgeColoring
        (Graph.ofSimpleGraph (SimpleGraph.circulantGraph (S : Set (ZMod n)))) c := by
  classical
  have hconn' := (Graph.ofSimpleGraph_connected_iff' _).mp hconn
  have hreg' : ∀ v, (SimpleGraph.circulantGraph (S : Set (ZMod n))).degree v = d := by
    intro v
    rw [← Graph.degree_ofSimpleGraph]
    exact hregular v
  obtain ⟨c, hc⟩ :=
    SimpleECD.External.stong_cyclicCirculant_edgeColoring n d heven S hconn' hreg'
  obtain ⟨c', hb, hp⟩ := Graph.properColouring_ofSimpleGraph_of_labelling _ c hc
  exact ⟨c', hb, hp⟩

end MECD.External
