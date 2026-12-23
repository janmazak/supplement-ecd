module
public import Cubic.Multigraph.Transport
public import Cubic.Multigraph.Walk
public import Cubic.Multigraph.CyclicConnectivity
@[expose] public section

/-!
# Transport of edge-identified walks

Incidence embeddings transport actual edge-identified walks, so parallel-edge choices are
preserved. Their injective edge and vertex maps also preserve trails and elementary cycles.
-/

namespace Graph

universe u v u' v'

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
variable {G : Graph α β} {H : Graph α' β'}

namespace Walk

/-- Map an edge-identified walk through an incidence embedding. -/
def map (f : Graph.Embedding G H) : {x y : α} → G.Walk x y →
    H.Walk (f.vertexMap x) (f.vertexMap y)
  | _, _, .nil x => .nil (f.vertexMap x)
  | _, _, .cons e h p =>
      .cons (f.edgeMap e) ((f.isLink_iff e _ _).mp h) (map f p)

@[simp] theorem length_map (f : Graph.Embedding G H) {x y : α} (p : G.Walk x y) :
    (map f p).length = p.length := by
  induction p with
  | nil => rfl
  | cons e h p ih => simp [map, ih]

@[simp] theorem edges_map (f : Graph.Embedding G H) {x y : α} (p : G.Walk x y) :
    (map f p).edges = p.edges.map f.edgeMap := by
  induction p with
  | nil => rfl
  | cons e h p ih => simp [map, ih]

@[simp] theorem vertices_map (f : Graph.Embedding G H) {x y : α} (p : G.Walk x y) :
    (map f p).vertices = p.vertices.map f.vertexMap := by
  induction p with
  | nil => rfl
  | cons e h p ih => simp only [map, vertices, List.map_cons, ih]

@[simp] theorem tails_map (f : Graph.Embedding G H) {x y : α} (p : G.Walk x y) :
    (map f p).tails = p.tails.map f.vertexMap := by
  induction p with
  | nil => rfl
  | cons e h p ih => simp only [map, tails, List.map_cons, ih]

theorem isTrail_map_iff (f : Graph.Embedding G H) {x y : α} (p : G.Walk x y) :
    (map f p).IsTrail ↔ p.IsTrail := by
  rw [Walk.IsTrail, edges_map, Walk.IsTrail]
  constructor
  · exact List.Nodup.of_map f.edgeMap
  · exact List.Nodup.map f.edgeMap_injective

/-- Transport a nonempty closed trail (including loops and parallel-edge digons). -/
def Circuit.map (f : Graph.Embedding G H) (C : Graph.Walk.Circuit (G := G)) :
    Graph.Walk.Circuit (G := H) where
  base := f.vertexMap C.base
  walk := Walk.map f C.walk
  nonempty := by simpa using C.nonempty
  trail := (isTrail_map_iff f C.walk).mpr C.trail

/-- Transport an elementary cycle, preserving edge identities and departure vertices. -/
def Cycle.map (f : Graph.Embedding G H) (C : Graph.Walk.Cycle (G := G)) :
    Graph.Walk.Cycle (G := H) where
  base := f.vertexMap C.base
  walk := Walk.map f C.walk
  nonempty := by simpa using C.nonempty
  trail := (isTrail_map_iff f C.walk).mpr C.trail
  simple := by
    rw [tails_map]
    exact List.Nodup.map f.vertexMap_injective C.simple

theorem Cycle.vertexSupport_map (f : Graph.Embedding G H)
    (C : Graph.Walk.Cycle (G := G)) :
    (Cycle.map f C).vertexSupport = f.vertexMap '' C.vertexSupport := by
  simp only [Graph.Walk.Cycle.vertexSupport_eq_tails]
  ext z
  constructor
  · intro hz
    change z ∈ (Walk.map f C.walk).tails at hz
    rw [tails_map] at hz
    simp only [List.mem_map] at hz
    rcases hz with ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    change f.vertexMap x ∈ (Walk.map f C.walk).tails
    rw [tails_map]
    exact List.mem_map.mpr ⟨x, hx, rfl⟩

end Walk

namespace Embedding

theorem map_reachable (f : Graph.Embedding G H) {x y : α} (p : G.Walk x y)
    (hx : x ∈ V(G)) (hy : y ∈ V(G)) :
    H.toSimpleGraph.Reachable
      ⟨f.vertexMap x, f.vertex_mem hx⟩ ⟨f.vertexMap y, f.vertex_mem hy⟩ := by
  exact (Walk.map f p).reachable (f.vertex_mem hx) (f.vertex_mem hy)

theorem girthAtLeast_of_embedding (f : Graph.Embedding G H) {k : ℕ}
    (h : H.GirthAtLeast k) : G.GirthAtLeast k := by
  intro C
  simpa [Graph.Walk.Cycle.map] using h (Graph.Walk.Cycle.map f C)

theorem hasCycleOn_image (f : Graph.Embedding G H) {S : Set α}
    (h : G.HasCycleOn S) : H.HasCycleOn (f.vertexMap '' S) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨Graph.Walk.Cycle.map f C, ?_⟩
  rw [Graph.Walk.Cycle.vertexSupport_map]
  rintro z ⟨x, hx, rfl⟩
  exact ⟨x, hC hx, rfl⟩

end Embedding

namespace Iso

/-- Map a walk through a graph isomorphism, retaining its explicit edge sequence. -/
def mapWalk (f : Graph.Iso G H) {x y : α} (p : G.Walk x y) :
    H.Walk (f.vertexEquiv x) (f.vertexEquiv y) :=
  Walk.map f.toEmbedding p

@[simp] theorem length_mapWalk (f : Graph.Iso G H) {x y : α} (p : G.Walk x y) :
    (f.mapWalk p).length = p.length := Walk.length_map f.toEmbedding p

@[simp] theorem edges_mapWalk (f : Graph.Iso G H) {x y : α} (p : G.Walk x y) :
    (f.mapWalk p).edges = p.edges.map f.edgeEquiv := Walk.edges_map f.toEmbedding p

def mapCircuit (f : Graph.Iso G H) (C : Graph.Walk.Circuit (G := G)) :
    Graph.Walk.Circuit (G := H) := Walk.Circuit.map f.toEmbedding C

def mapCycle (f : Graph.Iso G H) (C : Graph.Walk.Cycle (G := G)) :
    Graph.Walk.Cycle (G := H) := Walk.Cycle.map f.toEmbedding C

theorem isTrail_mapWalk_iff (f : Graph.Iso G H) {x y : α} (p : G.Walk x y) :
    (f.mapWalk p).IsTrail ↔ p.IsTrail := Walk.isTrail_map_iff f.toEmbedding p

theorem girthAtLeast_iff (f : Graph.Iso G H) (k : ℕ) :
    G.GirthAtLeast k ↔ H.GirthAtLeast k := by
  constructor
  · intro h C
    exact f.symm.toEmbedding.girthAtLeast_of_embedding h C
  · exact f.toEmbedding.girthAtLeast_of_embedding

end Iso

end Graph
