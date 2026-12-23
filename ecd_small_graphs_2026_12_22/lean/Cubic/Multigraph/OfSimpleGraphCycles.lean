module
public import Cubic.Basic
public import Cubic.Multigraph.CyclicCut
public import Cubic.Multigraph.SimpleView
public import Cubic.Multigraph.OfSimpleGraphView
public import Mathlib.Combinatorics.SimpleGraph.Girth
@[expose] public section

/-!
# Cycles, girth, bridges and cyclic cuts of the simple-graph view

For a simple graph `G` on `V`, `Graph.ofSimpleGraph G` has edge names `Sym2 V`, and its
simplification is isomorphic to `G` (`toSimpleGraphOfSimpleGraphIso`). The module
`Cubic.Multigraph.OfSimpleGraphView` gives the boundary and cyclic-connectivity
correspondences, and `Cubic.Multigraph.SimpleView` transports walks. This file adds the
remaining correspondences between the simple-graph notions and the edge-identified notions of
`Cubic.Multigraph`:

* shores that contain an elementary cycle (`hasCycleOn_ofSimpleGraph_iff`);
* cyclic cuts (`isCyclicCut_ofSimpleGraph_iff`);
* girth, as a lower bound on the lengths of cycles (`girthAtLeast_ofSimpleGraph_iff`), its exact
  value (`girth_eq_iff_ofSimpleGraph`), and its extended form (`girthAtLeast_ofSimpleGraph_iff_le_egirth`);
* "every edge lies on a cycle", the complement of having a bridge (`Graph.BridgeFree`,
  `bridgeFree_ofSimpleGraph_iff`).

A simple graph has no loops and no parallel edges, so its cycles are the simple-graph cycles of
length at least three; the multigraph conventions (loop of length one, digon of length two) do
not arise here. Only Mathlib and `Cubic.Multigraph` declarations are used.
-/

namespace Graph

variable {V : Type*}

/-- A graph is bridge-free when every edge lies on an elementary cycle. This is the shared
form of the simple-graph condition `¬ G.IsBridge e` for every edge `e`. -/
def BridgeFree {α β : Type*} (H : Graph α β) : Prop :=
  ∀ e ∈ E(H), ∃ C : Graph.Walk.Cycle (G := H), e ∈ C.walk.edges

/-- The simplification of a closed walk of the simple-graph view is a simple-graph cycle when the
walk is a cycle. The proof repeats that of `exists_simpleCycle_of_cycle`, keeping the walk. -/
theorem isCycle_toSimpleWalk_ofSimpleGraph (G : SimpleGraph V)
    (C : Graph.Walk.Cycle (G := ofSimpleGraph G))
    (hb : C.base ∈ (ofSimpleGraph G).vertexSet) :
    (toSimpleWalk C.walk hb hb).IsCycle := by
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isTrail_def]
    exact edges_nodup_toSimpleWalk C.walk hb hb C.trail
  · intro hnil
    have hl := toSimpleWalk_length C.walk hb hb
    simp only [hnil, SimpleGraph.Walk.length_nil] at hl
    have := C.nonempty
    omega
  · have hsc := (SimpleGraph.Walk.cons_tail_support (toSimpleWalk C.walk hb hb)).symm
    have hm := toSimpleWalk_support_map C.walk hb hb
    rw [hsc, List.map_cons, vertices_eq_tails_append] at hm
    have key := (nodup_iff_of_append_singleton C.walk.tails C.base _ hm.symm).1 C.simple
    exact List.Nodup.of_map Subtype.val key

/-- Edge-identified cycle of the simple-graph view built from a simple-graph cycle. Its trail and
simplicity proofs repeat those of `exists_cycle_of_simpleCycle`; its edges are those of
`Graph.Walk.ofSimpleGraphWalk`. -/
noncomputable def cycleOfSimpleCycle (G : SimpleGraph V) {v : V(ofSimpleGraph G)}
    (c : (toSimpleGraph (ofSimpleGraph G)).Walk v v) (hc : c.IsCycle) :
    Graph.Walk.Cycle (G := ofSimpleGraph G) where
  base := (v : V)
  walk := Graph.Walk.ofSimpleGraphWalk c
  nonempty := by
    have hpos : 0 < c.length := hc.three_le_length |> fun h => by omega
    rw [length_ofSimpleGraphWalk]
    exact hpos
  trail := by
    have hcyc := (SimpleGraph.Walk.isCycle_def c).1 hc
    exact edges_nodup_ofSimpleGraphWalk c hcyc.1.edges_nodup
  simple := by
    have hcyc := (SimpleGraph.Walk.isCycle_def c).1 hc
    have hsc := (SimpleGraph.Walk.cons_tail_support c).symm
    have hm := tails_append_ofSimpleGraphWalk c
    rw [hsc, List.map_cons] at hm
    have hX : ((c.support.tail).map Subtype.val).Nodup :=
      List.Nodup.map Subtype.val_injective hcyc.2.2
    exact (nodup_iff_of_append_singleton _ (v : V) _ hm).2 hX

/-- Length of the edge-identified cycle built from a simple cycle is the simple cycle length. -/
theorem length_cycleOfSimpleCycle (G : SimpleGraph V) {v : V(ofSimpleGraph G)}
    (c : (toSimpleGraph (ofSimpleGraph G)).Walk v v) (hc : c.IsCycle) :
    (cycleOfSimpleCycle G c hc).walk.length = c.length :=
  length_ofSimpleGraphWalk c

/-- Every edge of a walk of the simple-graph view is the image of an edge of its simplification. -/
theorem exists_toSimpleWalk_edge_of_mem (G : SimpleGraph V) {x y : V}
    (p : (ofSimpleGraph G).Walk x y) (hx : x ∈ (ofSimpleGraph G).vertexSet)
    (hy : y ∈ (ofSimpleGraph G).vertexSet) (f : Sym2 V) (hf : f ∈ p.edges) :
    ∃ z ∈ (toSimpleWalk p hx hy).edges, Sym2.map Subtype.val z = f := by
  induction p with
  | nil _ => simp [Graph.Walk.edges] at hf
  | @cons a b c e h p ih =>
      simp only [Graph.Walk.edges, List.mem_cons] at hf
      simp only [toSimpleWalk, SimpleGraph.Walk.edges_cons, List.mem_cons]
      rcases hf with hfe | hf
      · refine ⟨s(⟨a, hx⟩, ⟨b, h.right_mem⟩), Or.inl rfl, ?_⟩
        rw [Sym2.map_mk, hfe]
        exact ((ofSimpleGraph_isLink_iff G e a b).1 h).1.symm
      · obtain ⟨z, hz, hzf⟩ := ih h.right_mem hy hf
        exact ⟨z, Or.inr hz, hzf⟩

/-- Every edge of the simplification of a walk of the simple-graph view lifts to an edge of the
edge-identified walk `Graph.Walk.ofSimpleGraphWalk`. -/
theorem map_mem_edges_ofSimpleGraphWalk (G : SimpleGraph V) {u v : V(ofSimpleGraph G)}
    (q : (toSimpleGraph (ofSimpleGraph G)).Walk u v) :
    ∀ z ∈ q.edges, Sym2.map Subtype.val z ∈ (Graph.Walk.ofSimpleGraphWalk q).edges := by
  induction q with
  | nil => intro z hz; simp at hz
  | @cons a b c h p ih =>
      intro z hz
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hz
      simp only [Graph.Walk.ofSimpleGraphWalk, Graph.Walk.edges, List.mem_cons]
      rcases hz with hz | hz
      · left
        rw [hz, Sym2.map_mk]
        exact ((ofSimpleGraph_isLink_iff G _ _ _).1
          (Graph.Walk.chooseAdjacentEdge_isLink h)).1.symm
      · right
        exact ih z hz

/-- Cycles of the simple-graph view correspond to simple-graph cycles through an edge: an edge lies
on a cycle of `ofSimpleGraph G` exactly when it lies on a simple-graph cycle of `G`. -/
theorem exists_cycle_edge_iff_ofSimpleGraph (G : SimpleGraph V) (e : Sym2 V) :
    (∃ C : Graph.Walk.Cycle (G := ofSimpleGraph G), e ∈ C.walk.edges) ↔
      ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ e ∈ p.edges := by
  constructor
  · rintro ⟨C, hC⟩
    have hb : C.base ∈ (ofSimpleGraph G).vertexSet :=
      mem_vertexSet_of_length_pos C.walk C.nonempty
    obtain ⟨z, hz, hze⟩ := exists_toSimpleWalk_edge_of_mem G C.walk hb hb e hC
    have hc := isCycle_toSimpleWalk_ofSimpleGraph G C hb
    let φ : toSimpleGraph (ofSimpleGraph G) →g G :=
      ⟨Subtype.val, fun h => (ofSimpleGraph_adj_iff (G := G) _ _).1 h.2⟩
    have hφ : Function.Injective φ := Subtype.val_injective
    refine ⟨C.base, (toSimpleWalk C.walk hb hb).map φ,
      (SimpleGraph.Walk.isCycle_map_iff_of_injective hφ).2 hc, ?_⟩
    rw [SimpleGraph.Walk.edges_map]
    refine List.mem_map.2 ⟨z, hz, ?_⟩
    rw [← hze]
    rfl
  · rintro ⟨u, p, hp, hep⟩
    let ψ : G →g toSimpleGraph (ofSimpleGraph G) :=
      ⟨fun x => ⟨x, Set.mem_univ x⟩,
        fun h => (toSimpleGraph_adj_iff (G := ofSimpleGraph G) _ _).2
          ((ofSimpleGraph_adj_iff (G := G) _ _).2 h)⟩
    have hψ : Function.Injective ψ := fun _ _ h => congrArg Subtype.val h
    have hc : (p.map ψ).IsCycle :=
      (SimpleGraph.Walk.isCycle_map_iff_of_injective hψ).2 hp
    refine ⟨cycleOfSimpleCycle G _ hc, ?_⟩
    have hmem : Sym2.map ψ e ∈ (p.map ψ).edges := by
      rw [SimpleGraph.Walk.edges_map]
      exact List.mem_map.2 ⟨e, hep, rfl⟩
    have hlift := map_mem_edges_ofSimpleGraphWalk G _ _ hmem
    have hback : Sym2.map Subtype.val (Sym2.map ψ e) = e := by
      rw [Sym2.map_map]
      simp [ψ]
    rw [hback] at hlift
    exact hlift

/-- Shores of the simple-graph view contain a cycle exactly when the induced subgraph of `G` is not
acyclic. -/
theorem hasCycleOn_ofSimpleGraph_iff (G : SimpleGraph V) (X : Finset V) :
    (ofSimpleGraph G).HasCycleOn (X : Set V) ↔ ¬ (G.induce (X : Set V)).IsAcyclic := by
  rw [SimpleGraph.not_isAcyclic_induce_iff]
  constructor
  · rintro ⟨C, hC⟩
    have hb : C.base ∈ (ofSimpleGraph G).vertexSet :=
      mem_vertexSet_of_length_pos C.walk C.nonempty
    obtain ⟨c, hc, -, hsupp⟩ := exists_simpleCycle_of_cycle C hb
    let φ : toSimpleGraph (ofSimpleGraph G) →g G :=
      ⟨Subtype.val, fun h => (ofSimpleGraph_adj_iff (G := G) _ _).1 h.2⟩
    have hφ : Function.Injective φ := Subtype.val_injective
    refine ⟨C.base, c.map φ,
      (SimpleGraph.Walk.isCycle_map_iff_of_injective hφ).2 hc, ?_⟩
    intro w hw
    obtain ⟨x, hx, rfl⟩ := (SimpleGraph.mem_support_map_iff' _ c w).1 hw
    have hxv : x.1 ∈ C.walk.tails := vertices_mem_tails C.walk C.nonempty (hsupp x hx)
    exact hC (C.mem_vertexSupport_of_mem_tails hxv)
  · rintro ⟨v, c, hc, hS⟩
    let ψ : G →g toSimpleGraph (ofSimpleGraph G) :=
      ⟨fun x => ⟨x, Set.mem_univ x⟩,
        fun h => (toSimpleGraph_adj_iff (G := ofSimpleGraph G) _ _).2
          ((ofSimpleGraph_adj_iff (G := G) _ _).2 h)⟩
    have hψ : Function.Injective ψ := fun _ _ h => congrArg Subtype.val h
    have hc' : (c.map ψ).IsCycle :=
      (SimpleGraph.Walk.isCycle_map_iff_of_injective hψ).2 hc
    obtain ⟨C, -, -, hmem⟩ := exists_cycle_of_simpleCycle (c.map ψ) hc'
    refine ⟨C, ?_⟩
    intro x hx
    rw [Graph.Walk.Cycle.vertexSupport_eq_tails] at hx
    obtain ⟨w, hw, hwx⟩ := hmem x hx
    obtain ⟨y, hy, hyw⟩ := (SimpleGraph.mem_support_map_iff' _ c w).1 hw
    have hyX : y ∈ (X : Set V) := hS y hy
    rw [← hwx, ← hyw]
    exact hyX

/-- A nonempty-free shore: a shore whose induced subgraph is not acyclic is a nonempty finite set. -/
theorem finset_nonempty_of_not_isAcyclic (G : SimpleGraph V) (X : Finset V)
    (h : ¬ (G.induce (X : Set V)).IsAcyclic) : X.Nonempty := by
  by_contra hX
  rw [Finset.not_nonempty_iff_eq_empty] at hX
  apply h
  intro v c _
  exact absurd v.2 (by simp [hX])

/-- A finite vertex set `X` is a cyclic cut of the simple-graph view exactly when `X` is a cyclic
cut of `G` in the sense of `SimpleGraph.IsCyclicCut`: both `X` and its complement are nonempty and
induce graphs containing a cycle. -/
theorem isCyclicCut_ofSimpleGraph_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (X : Finset V) :
    (ofSimpleGraph G).IsCyclicCut (X : Set V) ↔ SimpleGraph.IsCyclicCut G X := by
  have hV : (ofSimpleGraph G).vertexSet = Set.univ := rfl
  have hcompl : (Set.univ \ (X : Set V)) = ((Finset.univ \ X : Finset V) : Set V) := by
    simp
  unfold Graph.IsCyclicCut SimpleGraph.IsCyclicCut SimpleGraph.cyclicShore
  rw [hV, hcompl, hasCycleOn_ofSimpleGraph_iff, hasCycleOn_ofSimpleGraph_iff]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨finset_nonempty_of_not_isAcyclic G X h1,
      finset_nonempty_of_not_isAcyclic G _ h2, h1, h2⟩
  · rintro ⟨-, -, h1, h2⟩
    exact ⟨Set.subset_univ _, h1, h2⟩

/-- Girth at least `k` for the simple-graph view means every simple-graph cycle has length at least
`k`. -/
theorem girthAtLeast_ofSimpleGraph_iff (G : SimpleGraph V) (k : ℕ) :
    (ofSimpleGraph G).GirthAtLeast k ↔ ∀ (a : V) (w : G.Walk a a), w.IsCycle → k ≤ w.length := by
  constructor
  · intro h a w hw
    have hc : (w.map (toSimpleGraphOfSimpleGraphIso G).symm.toHom).IsCycle :=
      (SimpleGraph.Walk.isCycle_map_iff_of_injective (toSimpleGraphOfSimpleGraphIso G).symm.injective).2
        hw
    have h1 := h (cycleOfSimpleCycle G _ hc)
    have h2 := length_cycleOfSimpleCycle G _ hc
    rw [SimpleGraph.Walk.length_map] at h2
    omega
  · intro h C
    obtain ⟨c, hc, hlen, -⟩ :=
      exists_simpleCycle_of_cycle C (mem_vertexSet_of_length_pos C.walk C.nonempty)
    have hcG : (c.map (toSimpleGraphOfSimpleGraphIso G).toHom).IsCycle :=
      (SimpleGraph.Walk.isCycle_map_iff_of_injective (toSimpleGraphOfSimpleGraphIso G).injective).2 hc
    have h1 := h _ _ hcG
    rw [SimpleGraph.Walk.length_map] at h1
    omega

/-- The girth of the simple-graph view is at least `k` exactly when the extended girth `egirth` of
`G` is at least `k`. This is the Mathlib `SimpleGraph.egirth` form of
`girthAtLeast_ofSimpleGraph_iff`. -/
theorem girthAtLeast_ofSimpleGraph_iff_le_egirth (G : SimpleGraph V) (k : ℕ) :
    (ofSimpleGraph G).GirthAtLeast k ↔ (k : ℕ∞) ≤ G.egirth := by
  rw [girthAtLeast_ofSimpleGraph_iff, SimpleGraph.le_egirth]
  constructor
  · intro h a w hw
    exact_mod_cast h a w hw
  · intro h a w hw
    exact_mod_cast h a w hw

/-- The shared girth statement "girth exactly `k`" (a cycle of length `k` and no shorter cycle) is
the Mathlib girth equation, for positive `k`. -/
theorem girth_eq_iff_ofSimpleGraph (G : SimpleGraph V) (k : ℕ) (hk : 0 < k) :
    G.girth = k ↔ ((ofSimpleGraph G).GirthAtLeast k ∧
      ∃ C : Graph.Walk.Cycle (G := ofSimpleGraph G), C.walk.length = k) := by
  constructor
  · intro hg
    have hcyc : ¬ G.IsAcyclic := fun h => by
      have := SimpleGraph.girth_eq_zero.2 h
      omega
    obtain ⟨a, w, hw, hwg⟩ := SimpleGraph.exists_girth_eq_length.2 hcyc
    refine ⟨(girthAtLeast_ofSimpleGraph_iff G k).2 fun a' w' hw' => ?_, ?_⟩
    · rw [← hg]
      exact SimpleGraph.Walk.IsCycle.girth_le_length hw'
    · have hc : (w.map (toSimpleGraphOfSimpleGraphIso G).symm.toHom).IsCycle :=
        (SimpleGraph.Walk.isCycle_map_iff_of_injective (toSimpleGraphOfSimpleGraphIso G).symm.injective).2
          hw
      refine ⟨cycleOfSimpleCycle G _ hc, ?_⟩
      have h2 := length_cycleOfSimpleCycle G _ hc
      rw [SimpleGraph.Walk.length_map] at h2
      omega
  · rintro ⟨hA, C, hC⟩
    obtain ⟨c, hc, hlen, -⟩ :=
      exists_simpleCycle_of_cycle C (mem_vertexSet_of_length_pos C.walk C.nonempty)
    have hcG : (c.map (toSimpleGraphOfSimpleGraphIso G).toHom).IsCycle :=
      (SimpleGraph.Walk.isCycle_map_iff_of_injective (toSimpleGraphOfSimpleGraphIso G).injective).2 hc
    have hle1 : G.girth ≤ k := by
      have h1 := SimpleGraph.Walk.IsCycle.girth_le_length hcG
      rw [SimpleGraph.Walk.length_map] at h1
      omega
    have hle2 : k ≤ G.girth := by
      have hk' : (k : ℕ∞) ≤ G.egirth := (girthAtLeast_ofSimpleGraph_iff_le_egirth G k).1 hA
      have hfin : G.egirth ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top _) (SimpleGraph.Walk.IsCycle.egirth_le_length hcG)
      have := ENat.toNat_le_toNat hk' hfin
      simpa [SimpleGraph.girth] using this
    omega

/-- The shared bridge-freeness of the simple-graph view is the absence of bridges of `G`. -/
theorem bridgeFree_ofSimpleGraph_iff (G : SimpleGraph V) :
    BridgeFree (ofSimpleGraph G) ↔ ∀ e ∈ G.edgeSet, ¬ G.IsBridge e := by
  constructor
  · intro h e he hb
    rw [SimpleGraph.isBridge_iff_forall_cycle_notMem he] at hb
    obtain ⟨C, hC⟩ := h e he
    obtain ⟨u, p, hp, hep⟩ := (exists_cycle_edge_iff_ofSimpleGraph G e).1 ⟨C, hC⟩
    exact hb p hp hep
  · intro h e he
    by_contra hno
    have hbr : G.IsBridge e := by
      rw [SimpleGraph.isBridge_iff_forall_cycle_notMem he]
      intro u p hp hep
      exact hno ((exists_cycle_edge_iff_ofSimpleGraph G e).2 ⟨u, p, hp, hep⟩)
    exact h e he hbr

end Graph
