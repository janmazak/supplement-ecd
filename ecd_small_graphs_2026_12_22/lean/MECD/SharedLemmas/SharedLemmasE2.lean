module

public import Cubic.Multigraph.Degree
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Cubic.Multigraph.Connectivity
public import Cubic.Multigraph.Walk

@[expose] public section

/-! Shared-library candidates proved by E2 (handshake for loopless finite multigraphs). -/

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

namespace Graph

open Classical

variable {α β : Type*} {G : Graph α β}

/-- In a loopless graph with finite edge set, the degree of `x` is the number of incident edges,
written as a sum over the finite edge set. -/
theorem degree_eq_sum_inc_ite [G.Loopless] (hE : E(G).Finite) (x : α) :
    G.degree x = ∑ e ∈ hE.toFinset, if G.Inc e x then 1 else 0 := by
  have hset : ({e | G.Inc e x} : Set β) = ↑(hE.toFinset.filter (fun e => G.Inc e x)) := by
    ext e
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Set.Finite.mem_toFinset]
    constructor
    · intro h
      exact ⟨h.edge_mem, h⟩
    · intro h
      exact h.2
  rw [Graph.degree_eq_incidence_card]
  show Nat.card (({e | G.Inc e x} : Set β)) = _
  rw [Nat.card_coe_set_eq, hset, Set.ncard_coe_finset, Finset.card_filter]

/-- Every edge of a loopless graph has exactly two incident endpoints inside any finite
vertex set containing them. -/
theorem sum_inc_ite_vertex_eq_two [G.Loopless] (hV : V(G).Finite) {e : β}
    (he : e ∈ E(G)) :
    ∑ x ∈ hV.toFinset, (if G.Inc e x then 1 else 0) = 2 := by
  obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet he
  have hne : a ≠ b := by
    intro h
    subst h
    exact Graph.Loopless.not_isLoopAt e a hab
  have hfilter : hV.toFinset.filter (fun x => G.Inc e x) = {a, b} := by
    ext x
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨_, hinc⟩
      exact hinc.eq_or_eq_of_isLink hab
    · rintro (rfl | rfl)
      · exact ⟨hab.left_mem, hab.inc_left⟩
      · exact ⟨hab.right_mem, hab.inc_right⟩
  rw [← Finset.card_filter, hfilter, Finset.card_pair hne]

/-- Handshake lemma: in a loopless multigraph with finite vertex and edge sets, the degrees sum
to twice the number of edges. -/
theorem sum_degree_eq_two_mul_ncard [G.Loopless] (hV : V(G).Finite) (hE : E(G).Finite) :
    ∑ x ∈ hV.toFinset, G.degree x = 2 * Set.ncard E(G) := by
  rw [Finset.sum_congr rfl (fun x _ => degree_eq_sum_inc_ite hE x), Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun e he =>
    sum_inc_ite_vertex_eq_two hV ((Set.Finite.mem_toFinset hE).mp he))]
  rw [Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card E(G) hE, mul_comm]


/-- Both endpoints of an edge traversed by a walk lie on the walk. -/
theorem link_ends_mem_vertices {x y : α} (p : G.Walk x y) {e : β} {v u : α}
    (he : e ∈ p.edges) (hl : G.IsLink e v u) : v ∈ p.vertices ∧ u ∈ p.vertices := by
  induction p with
  | nil => simp [Graph.Walk.edges] at he
  | @cons a b c f h q ih =>
    simp only [Graph.Walk.edges, List.mem_cons] at he
    rcases he with rfl | he
    · have hv : v = a ∨ v = b := hl.inc_left.eq_or_eq_of_isLink h
      have hu : u = a ∨ u = b := hl.inc_right.eq_or_eq_of_isLink h
      have ha : a ∈ (Graph.Walk.cons e h q).vertices := Graph.Walk.start_mem_vertices _
      have hb : b ∈ (Graph.Walk.cons e h q).vertices :=
        List.mem_cons_of_mem _ (Graph.Walk.start_mem_vertices q)
      constructor
      · rcases hv with h1 | h1 <;> rw [h1] <;> assumption
      · rcases hu with h1 | h1 <;> rw [h1] <;> assumption
    · obtain ⟨h1, h2⟩ := ih he
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

/-- A walk between distinct vertices starts with an adjacency. -/
theorem exists_adj_of_walk_ne {γ : Type*} {H : SimpleGraph γ} {a b : γ}
    (q : H.Walk a b) (h : a ≠ b) : ∃ c, H.Adj a c := by
  cases q with
  | nil => exact absurd rfl h
  | cons h' _ => exact ⟨_, h'⟩

/-- In a connected loopless multigraph with finite edge set, two distinct vertices force every
endpoint of the walk to have positive degree. -/
theorem degree_pos_of_connected_of_ne [G.Loopless] (hE : E(G).Finite)
    (hconn : G.Connected) {x y : α} (hx : x ∈ V(G)) (hy : y ∈ V(G)) (hxy : x ≠ y) :
    0 < G.degree x := by
  obtain ⟨q⟩ := (hconn : G.toSimpleGraph.Connected).preconnected ⟨x, hx⟩ ⟨y, hy⟩
  have hne : (⟨x, hx⟩ : V(G)) ≠ ⟨y, hy⟩ := fun h => hxy (congrArg Subtype.val h)
  obtain ⟨⟨z, hz⟩, hadj⟩ := exists_adj_of_walk_ne q hne
  have hadj' : G.Adj x z := hadj.2
  obtain ⟨e, he⟩ := hadj'
  rw [degree_eq_sum_inc_ite hE x]
  have he' : e ∈ hE.toFinset := (Set.Finite.mem_toFinset hE).mpr he.edge_mem
  have h1 : (if G.Inc e x then 1 else 0) = 1 := ite_eq_left he.inc_left
  have hle := Finset.single_le_sum (f := fun e => if G.Inc e x then 1 else 0)
    (fun _ _ => Nat.zero_le _) he'
  omega

/-- An even positive degree is at least two. -/
theorem two_le_degree_of_even_pos {n : ℕ} (heven : Even n) (hpos : 0 < n) : 2 ≤ n := by
  obtain ⟨k, hk⟩ := heven
  omega

/-- In a connected loopless multigraph with finite edge set and at least two vertices, every
even degree is at least two. -/
theorem two_le_degree_of_connected_even [G.Loopless] (hE : E(G).Finite)
    (hconn : G.Connected) {x y : α} (hx : x ∈ V(G)) (hy : y ∈ V(G)) (hxy : x ≠ y)
    (heven : Even (G.degree x)) : 2 ≤ G.degree x :=
  Graph.two_le_degree_of_even_pos heven (degree_pos_of_connected_of_ne hE hconn hx hy hxy)


end Graph
