module

public import SimpleECD.External.Vizing
public import MECD.Core
public import MECD.SharedLemmas.SharedLemmasE5i

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
## Vizing's theorem on the shared graph of a simple graph

No axiom is introduced here. The external input is `SimpleECD.External.vizing_edgeColoring`; the
shared form is a theorem obtained by transporting the colouring.
-/

open Graph

namespace MECD.External

/-- A finite simple graph with all degrees at most `D` has a proper `(D + 1)`-edge-colouring. -/
theorem vizing_properColouring {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {D : ℕ} (hdegree : ∀ v, H.degree v ≤ D) :
    ∃ c : Sym2 V → Fin (D + 1), MECD.ProperEdgeColoring (Graph.ofSimpleGraph H) c := by
  obtain ⟨f, hf⟩ := SimpleECD.External.vizing_edgeColoring H D hdegree
  obtain ⟨c, hbound, hproper⟩ := Graph.properColouring_ofSimpleGraph_of_labelling H f hf
  refine ⟨fun e => Fin.ofNat (D + 1) (c e), ?_⟩
  intro v e h he hh hne heq
  apply hproper v e h he hh hne
  have := congrArg Fin.val heq
  simpa [Fin.ofNat, Nat.mod_eq_of_lt (hbound e he.edge_mem),
    Nat.mod_eq_of_lt (hbound h hh.edge_mem)] using this

end MECD.External
