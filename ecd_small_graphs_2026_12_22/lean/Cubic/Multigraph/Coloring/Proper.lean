module

public import Cubic.Multigraph.Multipole

@[expose] public section

/-!
# Proper colorings of a graph viewed as a multipole

A graph with no terminals is a multipole whose internal vertices are the vertex set. Its proper
colorings are the colorings in which, at each vertex, there are no loops and distinct incident
edges have distinct colors.
-/

namespace Graph

/-- Pairwise form of properness for a graph viewed as a multipole with no terminals: at every
vertex there are no loops and distinct incident edges have distinct colors. -/
theorem toMultipole_isProperColoring_iff_inc {α β κ : Type*} (G : Graph α β) (c : β → κ) :
    G.toMultipole.IsProperColouring c ↔
      ∀ x ∈ V(G), (∀ e, ¬ G.IsLoopAt e x) ∧
        ∀ e f, G.Inc e x → G.Inc f x → c e = c f → e = f := by
  simp only [Multipole.IsProperColouring, toMultipole_internal]
  exact Iff.rfl

end Graph
