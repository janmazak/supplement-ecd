module

public import MECD.Core
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! Foundational lemmas on even-cycle decompositions of finite multigraphs (E2). -/

namespace MECD

open Graph

variable {α β : Type*} {G : Graph α β}

/-- An even cycle has length at least two (length is positive and even). -/
theorem cycle_two_le_length_of_even (C : Graph.Walk.Cycle (G := G))
    (heven : Even C.walk.length) : 2 ≤ C.walk.length := by
  obtain ⟨k, hk⟩ := heven
  have hpos := C.nonempty
  omega

/-- The number of edge identities of a walk is its length. -/
theorem walk_edges_length_eq {x y : α} (p : G.Walk x y) :
    p.edges.length = p.length := by
  induction p with
  | nil => rfl
  | cons e h p ih => simp [Graph.Walk.edges, Graph.Walk.length, ih]

/-- The edge list of an even cycle decomposition contributes at least two edges per cycle,
and distinct cycles share no edge, so twice the cycle count is at most the edge count. -/
theorem EvenCycleDecomposition.two_mul_count_le_ncard [Finite β]
    (D : Graph.EvenCycleDecomposition G) :
    2 * D.count ≤ Set.ncard (E(G)) := by
  classical
  let S : Fin D.count → Finset β := fun i => (D.cycles i).walk.edges.toFinset
  have hcard : ∀ i, (S i).card = (D.cycles i).walk.length := by
    intro i
    simp only [S]
    rw [List.toFinset_card_of_nodup (D.edge_list_nodup i), walk_edges_length_eq]
  have hdisj : (((Finset.univ : Finset (Fin D.count))) : Set (Fin D.count)).PairwiseDisjoint S := by
    intro i _ j _ hij
    show Disjoint (S i) (S j)
    rw [Finset.disjoint_left]
    intro e he he'
    have hi : e ∈ (D.cycles i).walk.edges := by simpa [S] using he
    have hj : e ∈ (D.cycles j).walk.edges := by simpa [S] using he'
    exact hij (D.unique hi hj)
  have hsub : (Finset.univ.biUnion S) ⊆ (Set.toFinite (E(G))).toFinset := by
    intro e he
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
    rw [Set.Finite.mem_toFinset]
    have hi' : e ∈ (D.cycles i).walk.edges := by simpa [S] using hi
    exact Walk.edge_mem_of_mem_edges (D.cycles i).walk hi'
  have hle : (Finset.univ.biUnion S).card ≤ (Set.toFinite (E(G))).toFinset.card :=
    Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj] at hle
  have hlow : ∑ i, (S i).card ≥ ∑ _i : Fin D.count, 2 := by
    apply Finset.sum_le_sum
    intro i _
    rw [hcard i]
    exact cycle_two_le_length_of_even (D.cycles i) (D.even i)
  have hsum : ∑ _i : Fin D.count, (2 : ℕ) = 2 * D.count := by
    simp [mul_comm]
  rw [Set.ncard_eq_toFinset_card (E(G)) (Set.toFinite (E(G)))]
  omega

end MECD
