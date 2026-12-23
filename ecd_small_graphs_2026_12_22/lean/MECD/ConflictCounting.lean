module

public import MECD.SharedLemmas.SharedLemmasE3
public import Mathlib.Algebra.BigOperators.Finprod

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Conflict counting for even-cycle decompositions (paper P05, `lem:conflict-counting`)

For a loopless multigraph with an even-cycle decomposition `D`, the conflict graph on the cycles
joins two cycles sharing a vertex. A cycle of a decomposition meets a vertex in two edge ends,
digons included, so the degree of `v` is twice the number of cycles through `v`
(`degree_eq_two_mul_cyclesThrough`). The sparse degree statistic
`S(G) = sum_v (d_v/2)(d_v/2 - 1)` is a finsum over all vertices.
-/

namespace MECD

open Graph
open scoped Classical

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- The sparse degree statistic `sum_v (d_v/2)(d_v/2 - 1)`, over all vertices (a finsum; the
terms vanish off the support of the graph). -/
noncomputable def sparseStatistic (G : Graph α β) : ℕ :=
  finsum fun v : α => (G.degree v / 2) * (G.degree v / 2 - 1)

/-- Vertices of cycle `i`, as a finset. -/
noncomputable def cycleVertexFinset (D : Graph.EvenCycleDecomposition G) (i : Fin D.count) :
    Finset α :=
  (D.cycles i).walk.tails.toFinset

theorem mem_cycleVertexFinset (D : Graph.EvenCycleDecomposition G) (i : Fin D.count) (x : α) :
    x ∈ cycleVertexFinset D i ↔ x ∈ (D.cycles i).vertexSupport := by
  unfold cycleVertexFinset
  simp [Graph.Walk.Cycle.vertexSupport_eq_tails]

/-- Cycles through a vertex. -/
noncomputable def cyclesThrough (D : Graph.EvenCycleDecomposition G) (v : α) :
    Finset (Fin D.count) :=
  Finset.univ.filter (fun i => v ∈ (D.cycles i).vertexSupport)

theorem mem_cyclesThrough (D : Graph.EvenCycleDecomposition G) (i : Fin D.count) (v : α) :
    i ∈ cyclesThrough D v ↔ v ∈ (D.cycles i).vertexSupport := by
  unfold cyclesThrough
  simp

/-- Vertices covered by the decomposition. -/
noncomputable def decompositionVertexFinset (D : Graph.EvenCycleDecomposition G) : Finset α :=
  Finset.univ.biUnion (fun i => cycleVertexFinset D i)

theorem degree_eq_two_mul_cyclesThrough (D : Graph.EvenCycleDecomposition G) (v : α) :
    G.degree v = 2 * (cyclesThrough D v).card := by
  rw [EvenCycleDecomposition.degree_eq_sum D v]
  unfold cyclesThrough
  rw [Finset.card_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

theorem half_degree_eq_cyclesThrough_card (D : Graph.EvenCycleDecomposition G) (v : α) :
    G.degree v / 2 = (cyclesThrough D v).card := by
  rw [degree_eq_two_mul_cyclesThrough D v]
  omega

/-- The cycle conflict graph: two distinct cycles are adjacent when they share a vertex. -/
noncomputable def conflictGraph (D : Graph.EvenCycleDecomposition G) :
    SimpleGraph (Fin D.count) where
  Adj i j := i ≠ j ∧ ¬ Disjoint (D.cycles i).vertexSupport (D.cycles j).vertexSupport
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hd => h.2 hd.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem conflictGraph_adj (D : Graph.EvenCycleDecomposition G) (i j : Fin D.count) :
    (conflictGraph D).Adj i j ↔
      i ≠ j ∧ ¬ Disjoint (D.cycles i).vertexSupport (D.cycles j).vertexSupport :=
  Iff.rfl

/-- Conflict neighbours of a cycle. -/
noncomputable def conflictNeighbors (D : Graph.EvenCycleDecomposition G) (i : Fin D.count) :
    Finset (Fin D.count) :=
  (conflictGraph D).mecdNeighborFinset i

theorem conflictNeighbors_subset (D : Graph.EvenCycleDecomposition G) (i : Fin D.count) :
    conflictNeighbors D i ⊆
      (cycleVertexFinset D i).biUnion (fun v => (cyclesThrough D v).erase i) := by
  intro j hj
  unfold conflictNeighbors at hj
  rw [SimpleGraph.mem_mecdNeighborFinset, conflictGraph_adj] at hj
  obtain ⟨v, hvi, hvj⟩ := Set.not_disjoint_iff.mp hj.2
  rw [Finset.mem_biUnion]
  refine ⟨v, (mem_cycleVertexFinset D i v).2 hvi, ?_⟩
  rw [Finset.mem_erase]
  exact ⟨hj.1.symm, (mem_cyclesThrough D j v).2 hvj⟩

/-- A cycle's conflict degree is at most the sum over its vertices of the other cycles
through them. -/
theorem conflictNeighbors_card_le (D : Graph.EvenCycleDecomposition G) (i : Fin D.count) :
    (conflictNeighbors D i).card ≤
      ∑ v ∈ cycleVertexFinset D i, ((cyclesThrough D v).card - 1) := by
  refine (Finset.card_le_card (conflictNeighbors_subset D i)).trans ?_
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun v hv => ?_)
  have hi : i ∈ cyclesThrough D v := (mem_cyclesThrough D i v).2
    ((mem_cycleVertexFinset D i v).1 hv)
  rw [Finset.card_erase_of_mem hi]

/-- Exchange of summation: each cycle's vertex sum regrouped by vertex. -/
theorem sum_cycleVertexFinset_eq (D : Graph.EvenCycleDecomposition G) :
    ∑ i : Fin D.count, ∑ v ∈ cycleVertexFinset D i, ((cyclesThrough D v).card - 1) =
      ∑ v ∈ decompositionVertexFinset D, (cyclesThrough D v).card *
        ((cyclesThrough D v).card - 1) := by
  rw [Finset.sum_comm' (t' := decompositionVertexFinset D)
    (s' := fun v => cyclesThrough D v)]
  · apply Finset.sum_congr rfl
    intro v _
    rw [Finset.sum_const, smul_eq_mul]
  · intro i v
    constructor
    · rintro ⟨_, hv⟩
      refine ⟨(mem_cyclesThrough D i v).2 ((mem_cycleVertexFinset D i v).1 hv), ?_⟩
      unfold decompositionVertexFinset
      rw [Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ _, hv⟩
    · rintro ⟨hi, _⟩
      exact ⟨Finset.mem_univ _, (mem_cycleVertexFinset D i v).2
        ((mem_cyclesThrough D i v).1 hi)⟩

/-- The support of the sparse statistic lies in the vertices covered by the decomposition. -/
theorem support_sparse_subset (D : Graph.EvenCycleDecomposition G) :
    Function.support (fun v : α => (G.degree v / 2) * (G.degree v / 2 - 1)) ⊆
      ↑(decompositionVertexFinset D) := by
  intro v hv
  rw [Finset.mem_coe]
  by_contra hnot
  apply hv
  have hcard : (cyclesThrough D v).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    apply hnot
    unfold decompositionVertexFinset
    rw [Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ _, (mem_cycleVertexFinset D i v).2
      ((mem_cyclesThrough D i v).1 hi)⟩
  simp [half_degree_eq_cyclesThrough_card D v, hcard]

theorem sparseDegreeStatistic_eq_sum (D : Graph.EvenCycleDecomposition G) :
    sparseStatistic G =
      ∑ v ∈ decompositionVertexFinset D,
        (G.degree v / 2) * (G.degree v / 2 - 1) := by
  unfold sparseStatistic
  exact finsum_eq_sum_of_support_subset _ (support_sparse_subset D)

/-- Paper P05, sparse counting: `q (q - 1) <= S(G)` when `q` is the chromatic number of the
conflict graph, with `q` the minimum colour count of an ecd. -/
theorem sparse_conflict_counting (D : Graph.EvenCycleDecomposition G) (q : ℕ)
    (hcolor : (conflictGraph D).Colorable q)
    (hmin : ∀ m, (conflictGraph D).Colorable m → q ≤ m) :
    q * (q - 1) ≤ sparseStatistic G := by
  have hchrom := SimpleGraph.mecd_chromatic_mul_pred_le_sum
    (conflictGraph D) q hcolor hmin
  have hsum : ∑ i : Fin D.count, (conflictNeighbors D i).card ≤
      ∑ i : Fin D.count, ∑ v ∈ cycleVertexFinset D i, ((cyclesThrough D v).card - 1) :=
    Finset.sum_le_sum fun i _ => conflictNeighbors_card_le D i
  rw [sum_cycleVertexFinset_eq D] at hsum
  rw [sparseDegreeStatistic_eq_sum D]
  have hterm : ∑ v ∈ decompositionVertexFinset D,
      (G.degree v / 2) * (G.degree v / 2 - 1) =
      ∑ v ∈ decompositionVertexFinset D,
        (cyclesThrough D v).card * ((cyclesThrough D v).card - 1) := by
    apply Finset.sum_congr rfl
    intro v _
    rw [half_degree_eq_cyclesThrough_card D v]
  rw [hterm]
  have hchrom' : q * (q - 1) ≤ ∑ i : Fin D.count, (conflictNeighbors D i).card := by
    simpa [conflictNeighbors] using hchrom
  exact hchrom'.trans hsum

/-- Paper P05, critical core: some `q` cycles form a set `J` in which each cycle has at least
`q - 1` conflicts inside `J`, each of which is bounded by the cycle's sparse degree sum. -/
theorem exists_critical_conflict_core_bound (D : Graph.EvenCycleDecomposition G) (q : ℕ)
    (hcolor : (conflictGraph D).Colorable q)
    (hmin : ∀ m, (conflictGraph D).Colorable m → q ≤ m) :
    ∃ J : Finset (Fin D.count), q ≤ J.card ∧
      ∀ i : {x // x ∈ (J : Set (Fin D.count))},
        q - 1 ≤ (conflictNeighbors D i.val ∩ J).card ∧
        (conflictNeighbors D i.val ∩ J).card ≤
          ∑ v ∈ cycleVertexFinset D i.val, (G.degree v / 2 - 1) := by
  obtain ⟨J, hJcard, hcritical⟩ :=
    SimpleGraph.mecd_exists_chromatic_critical_finset (conflictGraph D) q hcolor hmin
  refine ⟨J, hJcard, ?_⟩
  intro i
  refine ⟨by simpa [conflictNeighbors] using hcritical i, ?_⟩
  refine (Finset.card_le_card Finset.inter_subset_left).trans ?_
  refine (conflictNeighbors_card_le D i.val).trans (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro v _
  rw [half_degree_eq_cyclesThrough_card D v]

end MECD
