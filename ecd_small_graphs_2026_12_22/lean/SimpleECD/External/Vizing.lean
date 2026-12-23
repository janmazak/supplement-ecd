module

public import SimpleECD.EdgeColoring

@[expose] public section

/-! Vizing's theorem for finite simple graphs. -/

namespace SimpleECD.External

/-- Vizing's theorem: a finite simple graph with all degrees at most `D` has a proper edge
colouring with `D + 1` colours.

V. G. Vizing, "On an estimate of the chromatic class of a p-graph"
(in Russian), Diskretnyi Analiz 3 (1964), 25--30. We use the simple
graph case in P45, P52, P58 and P76. -/
axiom vizing_edgeColoring
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Nat) (hdegree : ∀ v, G.degree v ≤ D) :
    ∃ c : SimpleGraph.EdgeLabeling G (Fin (D + 1)), IsProperEdgeColoring c

end SimpleECD.External
