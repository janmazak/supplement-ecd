module

public import Cubic.Multigraph.Connectivity
public import MECD.SharedLemmas.SharedLemmasE3
public import MECD.SharedLemmas.SharedLemmasE1
public import MECD.SharedLemmas.SharedLemmasE2
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! A connected loopless 2-regular multigraph with an even-cycle decomposition has exactly one
cycle (E2). -/

namespace MECD

open Graph
open scoped Classical

variable {α β : Type*} {G : Graph α β}

/-- Both endpoints of an edge of a cycle lie in the cycle's vertex support. -/
theorem cycle_vertexSupport_of_edge {C : Graph.Walk.Cycle (G := G)} {e : β} {v u : α}
    (he : e ∈ C.walk.edges) (hl : G.IsLink e v u) :
    v ∈ C.vertexSupport ∧ u ∈ C.vertexSupport := by
  obtain ⟨h1, h2⟩ := link_ends_mem_vertices C.walk he hl
  have key : ∀ {x : α}, x ∈ C.walk.vertices → x ∈ C.vertexSupport := by
    intro x hx
    rw [vertices_eq_tails_append] at hx
    rcases List.mem_append.mp hx with h | h
    · exact C.mem_vertexSupport_of_mem_tails h
    · rw [List.mem_singleton] at h
      rw [h]
      exact Graph.Walk.Cycle.base_mem_vertexSupport C
  exact ⟨key h1, key h2⟩

/-- In a 2-regular vertex, at most one cycle of an even-cycle decomposition passes through it. -/
theorem eq_of_mem_support_of_degree_two {D : Graph.EvenCycleDecomposition G} {v : α}
    (hdeg : G.degree v = 2) {i j : Fin D.count}
    (hi : v ∈ (D.cycles i).vertexSupport) (hj : v ∈ (D.cycles j).vertexSupport) : i = j := by
  by_contra hij
  have hdsum := Graph.EvenCycleDecomposition.degree_eq_sum D v
  rw [hdeg] at hdsum
  have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin D.count =>
      (if v ∈ (D.cycles k).vertexSupport then 2 else 0))
    (Finset.subset_univ ({i, j} : Finset (Fin D.count)))
  rw [Finset.sum_pair hij, ite_eq_left hi, ite_eq_left hj] at hle
  omega

/-- If a cycle of a 2-regular decomposition passes through `v`, so does every neighbour of `v`. -/
theorem mem_support_of_adj {D : Graph.EvenCycleDecomposition G} {i : Fin D.count} {v u : α}
    (hdeg : G.degree v = 2) (hi : v ∈ (D.cycles i).vertexSupport) (hadj : G.Adj v u) :
    u ∈ (D.cycles i).vertexSupport := by
  obtain ⟨e, he⟩ := hadj
  obtain ⟨j, hj⟩ := (D.covers e).mp he.edge_mem
  have hv_j := (cycle_vertexSupport_of_edge hj he).1
  have hji : j = i := eq_of_mem_support_of_degree_two hdeg hv_j hi
  subst hji
  exact (cycle_vertexSupport_of_edge hj he).2

/-- A connected loopless 2-regular multigraph with an even-cycle decomposition has exactly one
cycle, provided it has a vertex. -/
theorem count_eq_one_of_two_regular (hconn : G.Connected)
    (hdeg : ∀ v ∈ V(G), G.degree v = 2) (D : Graph.EvenCycleDecomposition G)
    {x : α} (hx : x ∈ V(G)) : D.count = 1 := by
  have hex : ∃ i, x ∈ (D.cycles i).vertexSupport := by
    have h2 := Graph.EvenCycleDecomposition.degree_eq_sum D x
    rw [hdeg x hx] at h2
    by_contra hno
    have hno' : ∀ i, x ∉ (D.cycles i).vertexSupport := fun i hi => hno ⟨i, hi⟩
    simp [hno'] at h2
  obtain ⟨i0, hi0⟩ := hex
  have hall : ∀ y (hy : y ∈ V(G)), y ∈ (D.cycles i0).vertexSupport := by
    intro y hy
    obtain ⟨q⟩ := (hconn : G.toSimpleGraph.Connected).preconnected ⟨x, hx⟩ ⟨y, hy⟩
    have key : ∀ (a b : V(G)) (q : G.toSimpleGraph.Walk a b),
        a.val ∈ (D.cycles i0).vertexSupport → b.val ∈ (D.cycles i0).vertexSupport := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons a c b hab q ih =>
        intro ha
        exact ih (mem_support_of_adj (hdeg a.val a.2) ha hab.2)
    exact key _ _ q hi0
  have hsub : ∀ j : Fin D.count, j = i0 := by
    intro j
    have hbV : (D.cycles j).base ∈ V(G) :=
      Graph.Walk.Cycle.vertexSupport_subset_vertexSet (D.cycles j)
        (Graph.Walk.Cycle.base_mem_vertexSupport (D.cycles j))
    have hb_i0 := hall _ hbV
    exact (eq_of_mem_support_of_degree_two (hdeg _ hbV) hb_i0
      (Graph.Walk.Cycle.base_mem_vertexSupport (D.cycles j))).symm
  have hpos : 0 < D.count := by
    have := i0.isLt
    omega
  by_contra hc
  have h2 : 1 < D.count := by omega
  have h0 : (⟨0, by omega⟩ : Fin D.count) = ⟨1, h2⟩ := (hsub _).trans (hsub _).symm
  have hval := congrArg Fin.val h0
  simp at hval

end MECD
