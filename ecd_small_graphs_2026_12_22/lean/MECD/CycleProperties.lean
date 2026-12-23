module

public import MECD.SharedLemmas.SharedLemmasE3
public import Mathlib.Data.Set.Card
public import MECD.SharedLemmas.SharedLemmasE2
public import MECD.SharedLemmas.SharedLemmasE1

@[expose] public section

/-! Cardinality properties of elementary cycles on the shared multigraph `Graph` (E2b).
Restatement of `SimpleECD.CycleProperties`. Edge and vertex supports of a cycle have
cardinality equal to its length; a vertex of the support is incident to exactly two
edge ends of the cycle (a loop would count once, so looplessness is assumed). -/

namespace MECD

open Graph
open scoped Classical

variable {α β : Type*} {G : Graph α β}

/-- The number of vertices visited by a walk, counted by departure, is its length. -/
theorem tails_length {x y : α} (p : G.Walk x y) : p.tails.length = p.length := by
  induction p with
  | nil => rfl
  | cons e h p ih => simp [Graph.Walk.tails, Graph.Walk.length, ih]

/-- The edge identities of a cycle are pairwise distinct, so there are `length` of them. -/
theorem cycle_edges_toFinset_card (C : Graph.Walk.Cycle (G := G)) :
    C.walk.edges.toFinset.card = C.walk.length := by
  rw [List.toFinset_card_of_nodup C.trail, Graph.Walk.length_eq_edges_length C.walk]

/-- The edge support of a cycle has cardinality equal to its length. -/
theorem cycle_edgeSupport_ncard (C : Graph.Walk.Cycle (G := G)) :
    Set.ncard C.edgeSupport = C.walk.length := by
  have hset : C.edgeSupport = ↑C.walk.edges.toFinset := by
    ext e
    simp [Graph.Walk.Cycle.edgeSupport, Graph.Walk.edgeSupport]
  rw [hset, Set.ncard_coe_finset, cycle_edges_toFinset_card C]

/-- The vertex support of a cycle has cardinality equal to its length. -/
theorem cycle_vertexSupport_ncard (C : Graph.Walk.Cycle (G := G)) :
    Set.ncard C.vertexSupport = C.walk.length := by
  have hset : C.vertexSupport = ↑C.walk.tails.toFinset := by
    ext x
    simp [Graph.Walk.Cycle.vertexSupport_eq_tails]
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup C.simple, tails_length]

/-- A cycle has exactly two edge ends at each vertex of its support, and none elsewhere. -/
theorem cycle_incident_edges_ncard [G.Loopless] (C : Graph.Walk.Cycle (G := G))
    (v : α) :
    Set.ncard {e | e ∈ C.walk.edges ∧ G.Inc e v} =
      if v ∈ C.vertexSupport then 2 else 0 := by
  have hnl : ∀ {e : β} {x z : α}, G.IsLink e x z → x ≠ z := by
    intro e x z h hxz
    subst hxz
    exact Graph.Loopless.not_isLoopAt e x h
  have hcount := Graph.Walk.Cycle.countP_incident hnl C v
  have hset : {e | e ∈ C.walk.edges ∧ G.Inc e v} =
      ↑(C.walk.edges.filter (fun e => decide (G.Inc e v))).toFinset := by
    ext e
    simp
  rw [hset, Set.ncard_coe_finset]
  have hnodup : (C.walk.edges.filter (fun e => decide (G.Inc e v))).Nodup :=
    C.trail.filter _
  rw [List.toFinset_card_of_nodup hnodup, ← List.countP_eq_length_filter, hcount]

/-- An edge of a cycle incident to a vertex `x` places `x` in the vertex support of the cycle. -/
theorem cycle_mem_vertexSupport_of_inc (C : Graph.Walk.Cycle (G := G)) {e : β} {x : α}
    (he : e ∈ C.walk.edges) (hinc : G.Inc e x) : x ∈ C.vertexSupport := by
  obtain ⟨y, hl⟩ := hinc
  have h1 := (Graph.link_ends_mem_vertices C.walk he hl).1
  rw [Graph.vertices_eq_tails_append] at h1
  rcases List.mem_append.mp h1 with h | h
  · exact C.mem_vertexSupport_of_mem_tails h
  · rw [List.mem_singleton] at h
    rw [h]
    exact Graph.Walk.Cycle.base_mem_vertexSupport C

/-- An edge of a cycle at a vertex `v` has a distinct partner: another edge of the cycle at `v`.
(A cycle has exactly two edge ends at each vertex of its support.) -/
theorem cycle_exists_partner [G.Loopless] (C : Graph.Walk.Cycle (G := G)) {e : β} {v : α}
    (he : e ∈ C.walk.edges) (hinc : G.Inc e v) :
    ∃ h, h ∈ C.walk.edges ∧ G.Inc h v ∧ h ≠ e := by
  have hn := cycle_incident_edges_ncard C v
  rw [ite_eq_left (cycle_mem_vertexSupport_of_inc C he hinc)] at hn
  obtain ⟨x, y, hxy, hset⟩ := Set.ncard_eq_two.mp hn
  have hem : e ∈ ({x, y} : Set β) := by
    rw [← hset]
    exact ⟨he, hinc⟩
  rcases Set.mem_insert_iff.mp hem with h | h
  · have hy : y ∈ ({x, y} : Set β) := Set.mem_insert_of_mem _ rfl
    rw [← hset] at hy
    have hy' : y ∈ C.walk.edges ∧ G.Inc y v := hy
    exact ⟨y, hy'.1, hy'.2, fun hye => hxy (h.symm.trans hye.symm)⟩
  · have hx : x ∈ ({x, y} : Set β) := Set.mem_insert _ _
    rw [← hset] at hx
    have hx' : x ∈ C.walk.edges ∧ G.Inc x v := hx
    have hey : e = y := Set.mem_singleton_iff.mp h
    exact ⟨x, hx'.1, hx'.2, fun hxe => hxy (hxe.trans hey)⟩

/-- Every cycle has an edge (its walk has positive length). -/
theorem cycle_exists_edge (C : Graph.Walk.Cycle (G := G)) : ∃ e, e ∈ C.walk.edges := by
  cases hl : C.walk.edges with
  | nil =>
    exfalso
    have h1 := Graph.Walk.length_eq_edges_length C.walk
    have h2 := C.nonempty
    rw [hl] at h1
    simp at h1
    omega
  | cons x xs => exact ⟨x, by simp⟩

end MECD
