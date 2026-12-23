module

public import Cubic.Multigraph.Cycles.Veblen
public import Cubic.Multigraph.WalkMap

@[expose] public section

/-!
# Cycle edge sets and the cycles of each length

A cycle edge set of a multigraph `G` is a nonempty finite set `S` of edges of `G` such that every
vertex has selected degree `0` or `2` (a loop counts twice), and any two vertices that are ends of
selected edges are joined by a walk of selected edges.

The edge set of every elementary cycle is a cycle edge set (`Walk.Cycle.isCycleEdgeSet_edgeSupport`),
and conversely every cycle edge set is the edge set of an elementary cycle
(`exists_cycle_edgeSupport_eq`). Hence the elementary cycles of length `l`, counted by their edge
sets, are exactly the cycle edge sets with `l` edges (`cycleEdgeSets_length_eq`).

The converse uses Veblen's cycle family (`Graph.Walk.exists_cycle_in_edges`) on the subgraph of
selected edges, which is loopless when no selected edge is a loop, and a loop cycle otherwise. A
cycle inside the selected set is then all of it, by connectivity and the selected degree bound.
-/

namespace Graph

open scoped Classical

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- A cycle edge set of `G`: a nonempty finite set of edges of `G` in which every vertex has
selected degree `0` or `2` (loops counting twice), and any two vertices that are ends of selected
edges are joined by a walk of selected edges. -/
def IsCycleEdgeSet (G : Graph α β) (S : Set β) : Prop :=
  S.Nonempty ∧ S ⊆ E(G) ∧ S.Finite ∧
    (∀ x, G.selectedDegree S x = 0 ∨ G.selectedDegree S x = 2) ∧
    ∀ u w, (∃ e ∈ S, G.Inc e u) → (∃ e ∈ S, G.Inc e w) →
      Relation.ReflTransGen (fun x y => ∃ e ∈ S, G.IsLink e x y) u w

/-- Adding a selected edge that meets `x` raises the selected degree at `x` by at least one. -/
theorem selectedDegree_succ_le {T S : Set β} (hT : T.Finite) (hS : S.Finite) (hTS : T ⊆ S)
    {g : β} (hgS : g ∈ S) (hgT : g ∉ T) {x : α} (hinc : G.Inc g x) :
    G.selectedDegree T x + 1 ≤ G.selectedDegree S x := by
  rw [selectedDegree_eq_sum hT x, selectedDegree_eq_sum hS x]
  have hgF : g ∉ hT.toFinset := fun h => hgT ((Set.Finite.mem_toFinset hT).mp h)
  have hsub : insert g hT.toFinset ⊆ hS.toFinset := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact (Set.Finite.mem_toFinset hS).mpr hgS
    · exact (Set.Finite.mem_toFinset hS).mpr (hTS ((Set.Finite.mem_toFinset hT).mp hf))
  have h1 := Finset.sum_le_sum_of_subset (f := fun e : β =>
    ((if G.Inc e x then 1 else 0) + (if G.IsLoopAt e x then 1 else 0) : ℕ)) hsub
  rw [Finset.sum_insert hgF] at h1
  have hg1 : 1 ≤ (if G.Inc g x then 1 else 0) + (if G.IsLoopAt g x then 1 else 0) := by
    simp [hinc]
  omega

/-- Every vertex of a walk is joined to the start of the walk by a walk of its edges. -/
theorem reflTransGen_of_mem_vertices {x y : α} (p : G.Walk x y) :
    ∀ z ∈ p.vertices, Relation.ReflTransGen (fun a b => ∃ e ∈ p.edges, G.IsLink e a b) x z := by
  induction p with
  | nil u =>
    intro z hz
    simp only [Graph.Walk.vertices, List.mem_singleton] at hz
    subst hz
    exact Relation.ReflTransGen.refl
  | @cons a b c e h q ih =>
    intro z hz
    simp only [Graph.Walk.vertices, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact Relation.ReflTransGen.refl
    · refine Relation.ReflTransGen.head ⟨e, by simp [Graph.Walk.edges], h⟩ ?_
      refine Relation.ReflTransGen.mono (fun s t hst => ?_) _ _ (ih z hz)
      obtain ⟨f, hf, hl⟩ := hst
      exact ⟨f, by simp [Graph.Walk.edges, hf], hl⟩

/-- The number of edges of an elementary cycle equals its length, since its edges are distinct. -/
theorem Walk.Cycle.edgeSupport_ncard (C : Graph.Walk.Cycle (G := G)) :
    C.edgeSupport.ncard = C.walk.length := by
  have hset : C.edgeSupport = ↑(C.walk.edges.toFinset) := by
    ext e
    simp [Graph.Walk.Cycle.edgeSupport, Graph.Walk.edgeSupport]
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup C.trail,
    Graph.Walk.length_eq_edges_length]

/-- The edge set of an elementary cycle is a cycle edge set. -/
theorem Walk.Cycle.isCycleEdgeSet_edgeSupport (C : Graph.Walk.Cycle (G := G)) :
    G.IsCycleEdgeSet C.edgeSupport := by
  refine ⟨C.edgeSupport_nonempty, C.edgeSupport_subset_edgeSet, C.edgeSupport_finite, ?_, ?_⟩
  · intro x
    rw [C.selectedDegree_edgeSupport x]
    split_ifs <;> simp
  · intro u w hu hw
    obtain ⟨e, he, hue⟩ := hu
    obtain ⟨f, hf, hwf⟩ := hw
    have hu' : u ∈ C.vertexSupport := C.inc_mem_vertexSupport he hue
    have hw' : w ∈ C.vertexSupport := C.inc_mem_vertexSupport hf hwf
    have hreach := fun z (hz : z ∈ C.vertexSupport) =>
      reflTransGen_of_mem_vertices C.walk z hz
    have hrev : ∀ y, Relation.ReflTransGen (fun x z => ∃ e ∈ C.edgeSupport, G.IsLink e x z)
        C.base y → Relation.ReflTransGen (fun x z => ∃ e ∈ C.edgeSupport, G.IsLink e x z) y
          C.base := by
      intro y hy
      induction hy with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih =>
        obtain ⟨g, hg, hl⟩ := hbc
        exact Relation.ReflTransGen.head ⟨g, hg, hl.symm⟩ ih
    exact (hrev u (hreach u hu')).trans (hreach w hw')

/-- An elementary cycle inside a cycle edge set takes all of its edges: at a vertex of the cycle,
the cycle already uses two selected edges, so no other selected edge meets it, and connectivity
carries this from the cycle to every selected edge. -/
theorem Walk.Cycle.edgeSupport_eq_of_subset {S : Set β} (hS : G.IsCycleEdgeSet S)
    (C : Graph.Walk.Cycle (G := G)) (hCS : C.edgeSupport ⊆ S) : C.edgeSupport = S := by
  obtain ⟨-, hSE, hfin, hdeg, hconn⟩ := hS
  have hclose : ∀ x ∈ C.vertexSupport, ∀ g ∈ S, G.Inc g x → g ∈ C.edgeSupport := by
    intro x hx g hgS hgx
    by_contra hgC
    have h2 : G.selectedDegree C.edgeSupport x = 2 := by
      rw [C.selectedDegree_edgeSupport x, ite_eq_left hx]
    have h3 := selectedDegree_succ_le C.edgeSupport_finite hfin hCS hgS hgC hgx
    have h4 := hdeg x
    omega
  obtain ⟨e0, he0⟩ := C.edgeSupport_nonempty
  obtain ⟨a, b, hab, ha, -⟩ := C.exists_isLink_of_mem_edgeSupport he0
  have he0S : e0 ∈ S := hCS he0
  have hreach : ∀ y, Relation.ReflTransGen (fun x z => ∃ e ∈ S, G.IsLink e x z) a y →
      y ∈ C.vertexSupport := by
    intro y hy
    induction hy with
    | refl => exact ha
    | tail _ hbc ih =>
      obtain ⟨g, hgS, hgl⟩ := hbc
      have hgC := hclose _ ih g hgS hgl.inc_left
      exact C.inc_mem_vertexSupport hgC hgl.inc_right
  apply Set.Subset.antisymm hCS
  intro f hf
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet (hSE hf)
  have hw := hreach x (hconn a x ⟨e0, he0S, hab.inc_left⟩ ⟨f, hf, hxy.inc_left⟩)
  exact hclose x hw f hf hxy.inc_left

/-- A cycle edge set contains the edge set of an elementary cycle. -/
theorem exists_cycle_subset_of_isCycleEdgeSet {S : Set β} (hS : G.IsCycleEdgeSet S) :
    ∃ C : Graph.Walk.Cycle (G := G), C.edgeSupport ⊆ S := by
  obtain ⟨⟨e0, he0⟩, hSE, hfin, hdeg, -⟩ := hS
  by_cases hloop : ∃ e ∈ S, ∃ x, G.IsLoopAt e x
  · obtain ⟨e, heS, x, hx⟩ := hloop
    refine ⟨Graph.loopCycle (x := x) (e := e) hx, ?_⟩
    intro f hf
    simp [Graph.loopCycle, Graph.Walk.Cycle.edgeSupport, Graph.Walk.edgeSupport,
      Graph.Walk.edges] at hf
    subst hf
    exact heS
  · push Not at hloop
    have : (G.restrict S).Loopless :=
      ⟨fun e x hx => hloop e (Graph.restrict_isLoopAt.mp hx).2 x (Graph.restrict_isLoopAt.mp hx).1⟩
    have hTS : ∀ e ∈ hfin.toFinset, e ∈ E(G.restrict S) := fun e he => by
      have heS : e ∈ S := (Set.Finite.mem_toFinset hfin).mp he
      simp [heS, hSE heS]
    have hinc : ∀ x, Graph.incCount (G.restrict S) hfin.toFinset x = G.selectedDegree S x := by
      intro x
      have hfilt : hfin.toFinset.filter (fun e => (G.restrict S).Inc e x) =
          hfin.toFinset.filter (fun e => G.Inc e x) := by
        apply Finset.filter_congr
        intro e he
        have heS : e ∈ S := (Set.Finite.mem_toFinset hfin).mp he
        rw [Graph.restrict_inc]
        simp [heS]
      unfold Graph.incCount
      rw [hfilt, Finset.card_filter, selectedDegree_eq_sum hfin x]
      apply Finset.sum_congr rfl
      intro e he
      have heS : e ∈ S := (Set.Finite.mem_toFinset hfin).mp he
      have hnl : ¬ G.IsLoopAt e x := hloop e heS x
      simp [hnl]
    have heven : ∀ x, Even (Graph.incCount (G.restrict S) hfin.toFinset x) := by
      intro x
      rw [hinc x]
      rcases hdeg x with h | h <;> simp [h]
    have hemem : e0 ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).mpr he0
    obtain ⟨C, hC⟩ := Graph.Walk.exists_cycle_in_edges hfin.toFinset hTS heven hemem
    refine ⟨Graph.Walk.Cycle.mapHom (G := G.restrict S) (H := G) id id
      (fun e x y h => h.2) Function.injective_id Function.injective_id C, ?_⟩
    intro f hf
    simp only [Graph.Walk.Cycle.edgeSupport, Graph.Walk.edgeSupport, Graph.Walk.Cycle.mapHom,
      Graph.Walk.edges_mapHom, List.map_id] at hf
    exact (Set.Finite.mem_toFinset hfin).mp (hC f hf)

/-- **Converse.** Every cycle edge set is the edge set of an elementary cycle. -/
theorem exists_cycle_edgeSupport_eq {S : Set β} (hS : G.IsCycleEdgeSet S) :
    ∃ C : Graph.Walk.Cycle (G := G), C.edgeSupport = S := by
  obtain ⟨C, hC⟩ := exists_cycle_subset_of_isCycleEdgeSet hS
  exact ⟨C, C.edgeSupport_eq_of_subset hS hC⟩

/-- The edge sets of elementary cycles are exactly the cycle edge sets. -/
theorem isCycleEdgeSet_iff_exists_cycle {S : Set β} :
    G.IsCycleEdgeSet S ↔ ∃ C : Graph.Walk.Cycle (G := G), C.edgeSupport = S :=
  ⟨exists_cycle_edgeSupport_eq, fun ⟨C, hC⟩ => hC ▸ C.isCycleEdgeSet_edgeSupport⟩

/-- **Cycles by length.** The edge sets of the elementary cycles with `l` edges are exactly the
cycle edge sets with `l` edges. -/
theorem cycleEdgeSets_length_eq (l : ℕ) :
    {S : Set β | ∃ C : Graph.Walk.Cycle (G := G), C.walk.length = l ∧ C.edgeSupport = S} =
      {S : Set β | G.IsCycleEdgeSet S ∧ S.ncard = l} := by
  ext S
  constructor
  · rintro ⟨C, hl, rfl⟩
    exact ⟨C.isCycleEdgeSet_edgeSupport, by rw [C.edgeSupport_ncard, hl]⟩
  · rintro ⟨hS, hn⟩
    obtain ⟨C, rfl⟩ := exists_cycle_edgeSupport_eq hS
    exact ⟨C, by rw [C.edgeSupport_ncard] at hn; exact hn, rfl⟩

/-- **Number of cycles by length.** The number of elementary cycles with `l` edges, counted by
edge sets, equals the number of cycle edge sets with `l` edges. -/
theorem cycleEdgeSets_ncard_eq (l : ℕ) :
    {S : Set β | ∃ C : Graph.Walk.Cycle (G := G), C.walk.length = l ∧ C.edgeSupport = S}.ncard =
      {S : Set β | G.IsCycleEdgeSet S ∧ S.ncard = l}.ncard := by
  rw [cycleEdgeSets_length_eq]

end Graph
