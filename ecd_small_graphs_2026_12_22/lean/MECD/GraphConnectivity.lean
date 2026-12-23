module

public import MECD.Degree
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Connectivity and minimum degree of decomposed multigraphs

Connectivity is read on the shared underlying
simple graph `Graph.toSimpleGraph` (adjacency for loopless graphs), while degrees and cycle data keep
parallel edge identities. An incident edge lies on a cycle of any decomposition, so every
non-isolated vertex has degree at least two.
-/

namespace MECD

open Graph

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

open Classical in
/-- A vertex incident with an edge lies on a cycle of the decomposition. -/
theorem exists_cycle_through_of_inc (D : Graph.EvenCycleDecomposition G) {e : β} {v : α}
    (he : G.Inc e v) : ∃ i, v ∈ (D.cycles i).vertexSupport := by
  obtain ⟨i, hi⟩ := (D.covers e).mp he.edge_mem
  obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp hi
  let p : Fin (D.cycles i).walk.length := ⟨k, by rw [← length_edges']; exact hk⟩
  have hcedge : cedge (D.cycles i) p = e := hke
  rw [← hcedge] at he
  rcases (inc_cedge_iff (D.cycles i) p v).mp he with h | h
  · exact ⟨i, (mem_vertexSupport_iff _ v).mpr ⟨p, h.symm⟩⟩
  · exact ⟨i, (mem_vertexSupport_iff _ v).mpr ⟨cycleNext p, h.symm⟩⟩

open Classical in
/-- An incident edge forces degree at least two at a loopless vertex. -/
theorem two_le_degree_of_inc [G.Loopless] (D : Graph.EvenCycleDecomposition G) {e : β} {v : α}
    (he : G.Inc e v) : 2 ≤ G.degree v := by
  obtain ⟨i, hi⟩ := exists_cycle_through_of_inc D he
  have hpos : 0 < (Finset.univ.filter (fun j : Fin D.count =>
      v ∈ (D.cycles j).vertexSupport)).card :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  rw [degree_eq_two_mul_card_through D v]
  omega

/-- In a connected loopless graph with at least two vertices, every vertex has degree at least
two, once the graph carries an even-cycle decomposition. -/
theorem degree_ge_two_of_connected [G.Loopless] (D : Graph.EvenCycleDecomposition G)
    (hconn : G.toSimpleGraph.Connected) (hnt : V(G).Nontrivial) (v : α) (hv : v ∈ V(G)) :
    2 ≤ G.degree v := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hnt
  have : Nontrivial V(G) := ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, fun h => hxy (congrArg Subtype.val h)⟩⟩
  obtain ⟨w, hw⟩ := @SimpleGraph.Preconnected.exists_adj_of_nontrivial V(G) _
    G.toSimpleGraph hconn.preconnected ⟨v, hv⟩
  have hadj : G.Adj v w.1 := (G.toSimpleGraph_adj_iff ⟨v, hv⟩ w).mp hw
  obtain ⟨e, he⟩ := hadj
  exact two_le_degree_of_inc D he.inc_left

end MECD
