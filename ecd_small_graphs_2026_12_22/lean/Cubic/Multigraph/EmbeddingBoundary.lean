module

public import Cubic.Multigraph.Connectivity
public import Cubic.Multigraph.Transport

@[expose] public section

/-!
# Edge boundaries along a graph embedding

An embedding of multigraphs that is onto the vertices and edges of the target carries the edge
boundary of a vertex set onto the edge boundary of its image, so the boundary cardinalities agree.
-/

namespace Graph

variable {α β α' β' : Type*} {G : Graph α β} {H : Graph α' β'}

/-- An embedding that is onto the vertices and edges of `H` carries the edge boundary of a vertex set
onto the edge boundary of its image. -/
theorem Embedding.edgeBoundary_image_eq (f : Graph.Embedding G H)
    (hV : ∀ y ∈ H.vertexSet, ∃ x, f.vertexMap x = y) (hE : ∀ e ∈ H.edgeSet, ∃ g, f.edgeMap g = e)
    (S : Set α) :
    H.edgeBoundary (f.vertexMap '' S) = f.edgeMap '' G.edgeBoundary S := by
  ext e'
  constructor
  · rintro ⟨x', ⟨x, hxS, rfl⟩, y', hy', hl⟩
    obtain ⟨g, rfl⟩ := hE e' (hl.edge_mem)
    obtain ⟨y, rfl⟩ := hV y' hl.right_mem
    refine ⟨g, ⟨x, hxS, y, fun hyS => hy' ⟨y, hyS, rfl⟩, (f.isLink_iff g x y).mpr hl⟩, rfl⟩
  · rintro ⟨g, ⟨x, hxS, y, hyS, hl⟩, rfl⟩
    refine ⟨f.vertexMap x, ⟨x, hxS, rfl⟩, f.vertexMap y, ?_, (f.isLink_iff g x y).mp hl⟩
    rintro ⟨z, hzS, hz⟩
    exact hyS (f.vertexMap_injective hz ▸ hzS)

/-- The edge boundary of the image has the cardinality of the edge boundary. -/
theorem Embedding.ncard_edgeBoundary_image (f : Graph.Embedding G H)
    (hV : ∀ y ∈ H.vertexSet, ∃ x, f.vertexMap x = y) (hE : ∀ e ∈ H.edgeSet, ∃ g, f.edgeMap g = e)
    (S : Set α) :
    (H.edgeBoundary (f.vertexMap '' S)).ncard = (G.edgeBoundary S).ncard := by
  rw [Embedding.edgeBoundary_image_eq f hV hE S, Set.ncard_image_of_injective _ f.edgeMap_injective]

end Graph
