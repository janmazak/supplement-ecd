module
public import Cubic.Multigraph.Walk
public import Cubic.Multigraph.CyclicConnectivity
@[expose] public section

/-!
# Pushing walks along incidence-preserving maps

`Graph.Walk.mapHom` pushes an edge-identified walk along a pair of vertex and edge functions
that send every link to a link. Lengths, edge lists, vertex lists and departure lists are
transported without any injectivity hypothesis. Injective maps also send trails and elementary
cycles to trails and elementary cycles, which transports `HasCycleOn` and girth lower bounds.

This generalises `Graph.Embedding`: an embedding is a special case, and its injectivity and
reflection of incidences are not needed for the statements here.
-/

namespace Graph

universe u v u' v'

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}

namespace Walk

variable {G : Graph α β} {H : Graph α' β'}

/-- Push a walk along vertex and edge maps that send every link of `G` to a link of `H`. -/
def mapHom (vf : α → α') (ef : β → β')
    (hmap : ∀ e x y, G.IsLink e x y → H.IsLink (ef e) (vf x) (vf y)) :
    {x y : α} → G.Walk x y → H.Walk (vf x) (vf y)
  | _, _, .nil x => .nil (vf x)
  | _, _, .cons e h p => .cons (ef e) (hmap e _ _ h) (mapHom vf ef hmap p)

/-- Pushing a walk preserves its length. -/
@[simp] theorem length_mapHom (vf : α → α') (ef : β → β')
    (hmap : ∀ e x y, G.IsLink e x y → H.IsLink (ef e) (vf x) (vf y)) {x y : α}
    (p : G.Walk x y) : (mapHom vf ef hmap p).length = p.length := by
  induction p with
  | nil => rfl
  | cons e h p ih => simp [mapHom, length, ih]

/-- Pushing a walk maps its edge list. -/
@[simp] theorem edges_mapHom (vf : α → α') (ef : β → β')
    (hmap : ∀ e x y, G.IsLink e x y → H.IsLink (ef e) (vf x) (vf y)) {x y : α}
    (p : G.Walk x y) : (mapHom vf ef hmap p).edges = p.edges.map ef := by
  induction p with
  | nil => rfl
  | cons e h p ih => simp [mapHom, edges, ih]

/-- Pushing a walk maps its vertex list. -/
@[simp] theorem vertices_mapHom (vf : α → α') (ef : β → β')
    (hmap : ∀ e x y, G.IsLink e x y → H.IsLink (ef e) (vf x) (vf y)) {x y : α}
    (p : G.Walk x y) : (mapHom vf ef hmap p).vertices = p.vertices.map vf := by
  induction p with
  | nil => rfl
  | cons e h p ih => simp [mapHom, vertices, ih]

/-- Pushing a walk maps its departure vertices. -/
@[simp] theorem tails_mapHom (vf : α → α') (ef : β → β')
    (hmap : ∀ e x y, G.IsLink e x y → H.IsLink (ef e) (vf x) (vf y)) {x y : α}
    (p : G.Walk x y) : (mapHom vf ef hmap p).tails = p.tails.map vf := by
  induction p with
  | nil => rfl
  | cons e h p ih => simp [mapHom, tails, ih]

/-- An injective edge map sends trails to trails. -/
theorem isTrail_mapHom (vf : α → α') (ef : β → β')
    (hmap : ∀ e x y, G.IsLink e x y → H.IsLink (ef e) (vf x) (vf y))
    (hef : Function.Injective ef) {x y : α} (p : G.Walk x y) (hp : p.IsTrail) :
    (mapHom vf ef hmap p).IsTrail := by
  unfold IsTrail at hp ⊢
  rw [edges_mapHom]
  exact List.Nodup.map hef hp

/-- Push an elementary cycle along injective vertex and edge maps that send links to links.
Edge identities and departure vertices are preserved, so the image is again an elementary
cycle of the same length. -/
def Cycle.mapHom (vf : α → α') (ef : β → β')
    (hmap : ∀ e x y, G.IsLink e x y → H.IsLink (ef e) (vf x) (vf y))
    (hvf : Function.Injective vf) (hef : Function.Injective ef)
    (C : Graph.Walk.Cycle (G := G)) : Graph.Walk.Cycle (G := H) where
  base := vf C.base
  walk := Walk.mapHom vf ef hmap C.walk
  nonempty := by
    rw [length_mapHom]
    exact C.nonempty
  trail := isTrail_mapHom vf ef hmap hef C.walk C.trail
  simple := by
    rw [tails_mapHom]
    exact List.Nodup.map hvf C.simple

/-- The vertex support of a pushed cycle is the image of the vertex support. -/
theorem Cycle.vertexSupport_mapHom (vf : α → α') (ef : β → β')
    (hmap : ∀ e x y, G.IsLink e x y → H.IsLink (ef e) (vf x) (vf y))
    (hvf : Function.Injective vf) (hef : Function.Injective ef)
    (C : Graph.Walk.Cycle (G := G)) :
    (Cycle.mapHom vf ef hmap hvf hef C).vertexSupport = vf '' C.vertexSupport := by
  rw [Graph.Walk.Cycle.vertexSupport_eq_tails, Graph.Walk.Cycle.vertexSupport_eq_tails]
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_image, Cycle.mapHom]
  rw [tails_mapHom, List.mem_map]

end Walk

/-- A cycle whose vertex support lies in `S` witnesses `HasCycleOn S`. -/
theorem HasCycleOn.of_cycle_subset {G : Graph α β} {S : Set α}
    (C : Graph.Walk.Cycle (G := G)) (h : C.vertexSupport ⊆ S) : G.HasCycleOn S :=
  ⟨C, h⟩

/-- Injective incidence-preserving maps transport `HasCycleOn` to the image of the shore. -/
theorem HasCycleOn.mapHom {G : Graph α β} {H : Graph α' β'} {S : Set α}
    (vf : α → α') (ef : β → β')
    (hmap : ∀ e x y, G.IsLink e x y → H.IsLink (ef e) (vf x) (vf y))
    (hvf : Function.Injective vf) (hef : Function.Injective ef)
    (h : G.HasCycleOn S) : H.HasCycleOn (vf '' S) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨Graph.Walk.Cycle.mapHom vf ef hmap hvf hef C, ?_⟩
  rw [Graph.Walk.Cycle.vertexSupport_mapHom vf ef hmap hvf hef C]
  exact Set.image_mono hC

/-- Injective incidence-preserving maps reflect girth lower bounds: a lower bound on the image
graph is a lower bound on the source graph. -/
theorem GirthAtLeast.of_mapHom {G : Graph α β} {H : Graph α' β'} {k : ℕ}
    (vf : α → α') (ef : β → β')
    (hmap : ∀ e x y, G.IsLink e x y → H.IsLink (ef e) (vf x) (vf y))
    (hvf : Function.Injective vf) (hef : Function.Injective ef)
    (h : H.GirthAtLeast k) : G.GirthAtLeast k := by
  intro C
  have h' := h (Graph.Walk.Cycle.mapHom vf ef hmap hvf hef C)
  have hlen : (Graph.Walk.Cycle.mapHom vf ef hmap hvf hef C).walk.length = C.walk.length :=
    Graph.Walk.length_mapHom vf ef hmap C.walk
  rw [hlen] at h'
  exact h'

end Graph
