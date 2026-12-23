module

public import Cubic.Multigraph.Degree

@[expose] public section

/-!
# Factors and joins of multigraphs

A 1+-factor is an edge set inside the edge set that meets every vertex. A join is an edge set inside
the edge set with odd selected degree at every vertex.
-/

universe u v

namespace Graph

variable {α : Type u} {β : Type v}

/-- 1+-factor (D7): an edge set inside `E(G)` that meets every vertex of `G`. -/
def IsOnePlusFactor (G : Graph α β) (F : Set β) : Prop :=
  F ⊆ G.edgeSet ∧ ∀ x ∈ G.vertexSet, ∃ e ∈ F, G.Inc e x

/-- Join, parity subgraph (D7): an edge set inside `E(G)` with odd selected degree at every
vertex. In a cubic graph the degrees of a 1+-factor are 1 or 3 (Q12). -/
def IsJoin (G : Graph α β) (F : Set β) : Prop :=
  F ⊆ G.edgeSet ∧ ∀ x ∈ G.vertexSet, Odd (G.selectedDegree F x)

end Graph
