module

public import SimpleECD.EdgeColoring
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

@[expose] public section

/-! The connected, odd-degree specialization of Jaeger's line-graph
edge-coloring theorem used by the paper. It does not assume an
even-cycle decomposition. -/

namespace SimpleECD.External

/-- A finite connected simple class-1 graph of odd regular degree at least
three, with an even number of edges, has a class-1 line graph.

F. Jaeger, "Sur l'indice chromatique du graphe representatif des
aretes d'un graphe regulier", Discrete Mathematics 9 (1974), 161--172,
Theorem 1.2.1, p. 162, with the finite simple graph convention on p. 161.
This is the odd-degree specialization used in P35. -/
axiom jaeger_lineGraph_edgeColoring
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : Nat) (hk : 3 ≤ k) (hodd : Odd k)
    (hconn : G.Connected) (hregular : ∀ v, G.degree v = k)
    (hclass : ∃ c : SimpleGraph.EdgeLabeling G (Fin k), IsProperEdgeColoring c)
    (hedges : Even G.edgeFinset.card) :
    ∃ c : SimpleGraph.EdgeLabeling G.lineGraph (Fin (2 * k - 2)),
      IsProperEdgeColoring c

end SimpleECD.External
