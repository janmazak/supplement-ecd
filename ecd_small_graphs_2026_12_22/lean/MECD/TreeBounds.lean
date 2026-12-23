module

public import MECD.TreeDecomposition
public import MECD.TreeColoring
public import MECD.PaperUpperBounds
public import MECD.SparseBounds
public import Mathlib.Data.Finset.Max

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# ECD index bounds from tree decompositions (paper P10, `thm:tree-decomposition-ecd-bound`)

Loopless multigraphs. The tree decompositions of `G` are those of its underlying simple graph
`G.toSimpleGraph` (on the vertex set `V(G)`). For a decomposition `TD` and a node `x`, the
weighted bag load is `sum_{v in B_x} d_v / 2`. For an ecd of index `k`:

* `k <= min_TD max_x (weighted bag load)` (`ecdIndex_le_of_bag_loads`), proved from the
  tree-decomposition colouring theorem applied to the cycle conflict graph, a simple graph;
* the minimum weighted load is at most `(tw(G) + 1) Delta / 2`, where `tw(G) + 1` is the minimum
  over tree decompositions of the maximum bag size (`finiteTreewidth`).

The tree-decomposition colouring theorem is `MECD.finite_treeDecomposition_bagCard_colorable`
(`MECD/TreeColoring.lean`).
Finiteness of `V(G)` enters as a `Fintype` instance on the vertex subtype, used for the one-node
decomposition, which shows that the minima are over nonempty sets.
-/

namespace MECD

open Graph
open scoped Classical

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- The weighted load of a bag: `sum_{v in B_x} d_v / 2` (an integer under an ecd). -/
noncomputable def TreeDecomposition.weightedBagLoad (TD : TreeDecomposition G.toSimpleGraph)
    (x : TD.Node) : ℕ :=
  ∑ v ∈ TD.bag x, G.degree v.val / 2

/-- The one-node tree decomposition of a simple graph on a finite type, with bag everything. -/
noncomputable def singletonTreeDecomposition {V : Type*} [Fintype V] (H : SimpleGraph V) :
    TreeDecomposition H where
  Node := Unit
  fintypeNode := inferInstance
  tree := ⊥
  tree_isTree := SimpleGraph.IsTree.of_subsingleton
  bag := fun _ => Finset.univ
  vertex_cover := fun v => ⟨(), Finset.mem_univ v⟩
  edge_cover := fun _ _ _ => ⟨(), Finset.mem_univ _, Finset.mem_univ _⟩
  running_intersection := by
    intro v
    have hset : {x : Unit | v ∈ (Finset.univ : Finset V)} = Set.univ := by
      ext x
      simp
    rw [hset]
    exact (SimpleGraph.induceUnivIso (⊥ : SimpleGraph Unit)).connected_iff.mpr
      SimpleGraph.IsTree.of_subsingleton.connected

/-- Looplessness is part of the global convention; an ecd forces it, since a loop lies on no
even elementary cycle. -/
theorem loopless_of_isECDIndex {k : ℕ} (hk : Graph.IsECDIndex G k) : G.Loopless := by
  obtain ⟨D, _, _⟩ := hk.1
  exact ⟨fun _ _ h => D.loopless h⟩

/-- A vertex lies in an elementary cycle's vertex support iff it occurs on the cycle's walk. -/
theorem mem_vertexSupport_iff_mem_vertices (C : Graph.Walk.Cycle (G := G)) (x : α) :
    x ∈ C.vertexSupport ↔ x ∈ C.walk.vertices := by
  rw [Graph.Walk.Cycle.vertexSupport_eq_tails, Set.mem_ofPred_eq]
  rw [Graph.vertices_eq_tails_append C.walk, List.mem_append, List.mem_singleton]
  constructor
  · intro h
    exact Or.inl h
  · rintro (h | rfl)
    · exact h
    · exact C.base_mem_tails

/-- Consecutive vertices of a walk in `G` are adjacent in `G.toSimpleGraph`, so the nodes whose
bag meets the walk induce a connected subtree. -/
theorem walk_occurrence_connected [G.Loopless] (TD : TreeDecomposition G.toSimpleGraph)
    {a b : α} (p : G.Walk a b) :
    a ∈ V(G) → (TD.tree.induce {y | ∃ w : V(G), w.val ∈ p.vertices ∧ w ∈ TD.bag y}).Connected := by
  induction p with
  | nil u =>
    intro hu
    have hset : {y | ∃ w : V(G), w.val ∈ (Graph.Walk.nil u : G.Walk u u).vertices ∧ w ∈ TD.bag y} =
        {y | (⟨u, hu⟩ : V(G)) ∈ TD.bag y} := by
      ext y
      simp only [Set.mem_ofPred_eq, Graph.Walk.vertices, List.mem_singleton]
      constructor
      · rintro ⟨w, hw, hwy⟩
        have : w = ⟨u, hu⟩ := Subtype.ext hw
        rw [← this]
        exact hwy
      · intro hy
        exact ⟨⟨u, hu⟩, rfl, hy⟩
    rw [hset]
    exact TD.running_intersection ⟨u, hu⟩
  | @cons x y z e h p ih =>
    intro hx
    have hy : y ∈ V(G) := h.right_mem
    have hsplit : {y0 | ∃ w : V(G), w.val ∈ (Graph.Walk.cons e h p).vertices ∧ w ∈ TD.bag y0} =
        {y0 | ∃ w : V(G), w.val = x ∧ w ∈ TD.bag y0} ∪
          {y0 | ∃ w : V(G), w.val ∈ p.vertices ∧ w ∈ TD.bag y0} := by
      ext y0
      simp only [Set.mem_ofPred_eq, Set.mem_union, Graph.Walk.vertices, List.mem_cons]
      constructor
      · rintro ⟨w, hw | hw, hwy⟩
        · exact Or.inl ⟨w, hw, hwy⟩
        · exact Or.inr ⟨w, hw, hwy⟩
      · rintro (⟨w, hw, hwy⟩ | ⟨w, hw, hwy⟩)
        · exact ⟨w, Or.inl hw, hwy⟩
        · exact ⟨w, Or.inr hw, hwy⟩
    have hA : {y0 | ∃ w : V(G), w.val = x ∧ w ∈ TD.bag y0} =
        {y0 | (⟨x, hx⟩ : V(G)) ∈ TD.bag y0} := by
      ext y0
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨w, hw, hwy⟩
        have : w = ⟨x, hx⟩ := Subtype.ext hw
        rw [← this]
        exact hwy
      · intro hy0
        exact ⟨⟨x, hx⟩, rfl, hy0⟩
    rw [hsplit]
    apply SimpleGraph.induce_union_connected
    · rw [hA]
      exact (TD.running_intersection ⟨x, hx⟩).preconnected
    · exact (ih hy).preconnected
    · have hadj : G.toSimpleGraph.Adj ⟨x, hx⟩ ⟨y, hy⟩ :=
        ⟨fun heq => h.ne (congrArg Subtype.val heq), ⟨e, h⟩⟩
      obtain ⟨y0, h1, h2⟩ := TD.edge_cover hadj
      refine ⟨y0, ?_, ?_⟩
      · rw [hA]
        exact h1
      · exact ⟨⟨y, hy⟩, p.start_mem_vertices, h2⟩

/-- The bag of the conflict decomposition at a node: the cycles meeting the original bag. -/
noncomputable def cycleBag (TD : TreeDecomposition G.toSimpleGraph)
    (D : Graph.EvenCycleDecomposition G) (x : TD.Node) : Finset (Fin D.count) :=
  Finset.univ.filter fun i => ∃ v ∈ TD.bag x, v.val ∈ (D.cycles i).vertexSupport

/-- The cycle bag has at most the weighted load many cycles. -/
theorem cycleBag_card_le (TD : TreeDecomposition G.toSimpleGraph)
    (D : Graph.EvenCycleDecomposition G) (x : TD.Node) :
    (cycleBag TD D x).card ≤ TD.weightedBagLoad x := by
  have hsub : cycleBag TD D x ⊆ (TD.bag x).biUnion (fun v => cyclesThrough D v.val) := by
    intro i hi
    unfold cycleBag at hi
    rw [Finset.mem_filter] at hi
    obtain ⟨_, v, hv, hvi⟩ := hi
    rw [Finset.mem_biUnion]
    exact ⟨v, hv, (mem_cyclesThrough D i v.val).2 hvi⟩
  calc
    (cycleBag TD D x).card ≤ ((TD.bag x).biUnion (fun v => cyclesThrough D v.val)).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ v ∈ TD.bag x, (cyclesThrough D v.val).card := Finset.card_biUnion_le
    _ = TD.weightedBagLoad x := by
      unfold TreeDecomposition.weightedBagLoad
      apply Finset.sum_congr rfl
      intro v _
      rw [half_degree_eq_cyclesThrough_card]

/-- The nodes whose cycle bag contains a cycle `i` are those whose bag meets its walk. -/
theorem cycle_occurrence_eq (TD : TreeDecomposition G.toSimpleGraph)
    (D : Graph.EvenCycleDecomposition G) (i : Fin D.count) :
    {x | i ∈ cycleBag TD D x} = {x | ∃ w : V(G), w.val ∈ (D.cycles i).walk.vertices ∧ w ∈ TD.bag x} := by
  ext x
  simp only [Set.mem_ofPred_eq, cycleBag, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, hwi⟩
    exact ⟨w, (mem_vertexSupport_iff_mem_vertices _ _).1 hwi, hw⟩
  · rintro ⟨w, hw, hwx⟩
    exact ⟨w, hwx, (mem_vertexSupport_iff_mem_vertices _ _).2 hw⟩

/-- The conflict tree decomposition: a tree decomposition of the cycle conflict graph built from a
tree decomposition of `G.toSimpleGraph` (the paper's cycle-bag construction). -/
noncomputable def conflictTreeDecomposition [G.Loopless] (TD : TreeDecomposition G.toSimpleGraph)
    (D : Graph.EvenCycleDecomposition G) : TreeDecomposition (conflictGraph D) where
  Node := TD.Node
  fintypeNode := inferInstance
  tree := TD.tree
  tree_isTree := TD.tree_isTree
  bag := cycleBag TD D
  vertex_cover := by
    intro i
    have hb : (D.cycles i).base ∈ V(G) :=
      (D.cycles i).vertexSupport_subset_vertexSet (D.cycles i).base_mem_vertexSupport
    obtain ⟨y, hy⟩ := TD.vertex_cover ⟨(D.cycles i).base, hb⟩
    exact ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      ⟨_, hy, (D.cycles i).base_mem_vertexSupport⟩⟩⟩
  edge_cover := by
    intro i j hij
    have hmeet : ¬ Disjoint (D.cycles i).vertexSupport (D.cycles j).vertexSupport :=
      ((conflictGraph_adj D i j).mp hij).2
    obtain ⟨v, hvi, hvj⟩ := Set.not_disjoint_iff.mp hmeet
    have hv : v ∈ V(G) := (D.cycles i).vertexSupport_subset_vertexSet hvi
    obtain ⟨y, hy⟩ := TD.vertex_cover ⟨v, hv⟩
    exact ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨_, hy, hvi⟩⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨_, hy, hvj⟩⟩⟩
  running_intersection := by
    intro i
    have hb : (D.cycles i).base ∈ V(G) :=
      (D.cycles i).vertexSupport_subset_vertexSet (D.cycles i).base_mem_vertexSupport
    rw [cycle_occurrence_eq]
    exact walk_occurrence_connected TD (D.cycles i).walk hb

/-- Upper bound of the ecd index by any bag-load bound of a tree decomposition of `G`: the cycle
conflict graph inherits the decomposition, its bags have at most the load many cycles, and the
tree-decomposition colouring theorem colours it with that many colours. -/
theorem ecdIndex_le_of_bag_loads [G.Loopless] {k : ℕ} (hk : Graph.IsECDIndex G k)
    (TD : TreeDecomposition G.toSimpleGraph) {q : ℕ} (hq : ∀ x, TD.weightedBagLoad x ≤ q) :
    k ≤ q := by
  obtain ⟨hk1, hmin⟩ := hk
  obtain ⟨D, _, _⟩ := hk1
  have hbag : ∀ x, ((conflictTreeDecomposition TD D).bag x).card ≤ q :=
    fun x => (cycleBag_card_le TD D x).trans (hq x)
  obtain ⟨col⟩ := finite_treeDecomposition_bagCard_colorable (conflictGraph D) q
    (conflictTreeDecomposition TD D) hbag
  exact hmin q (hasKECD_of_conflictColoring D q col)

/-- The load of a bag is at most the bag size times `Delta / 2`, when all degrees are at most
`Delta`. -/
theorem weightedBagLoad_le_card_mul (TD : TreeDecomposition G.toSimpleGraph) {Δ : ℕ}
    (hΔ : ∀ x ∈ V(G), G.degree x ≤ Δ) (x : TD.Node) :
    TD.weightedBagLoad x ≤ (TD.bag x).card * (Δ / 2) := by
  unfold TreeDecomposition.weightedBagLoad
  calc
    ∑ v ∈ TD.bag x, G.degree v.val / 2 ≤ ∑ _v ∈ TD.bag x, Δ / 2 :=
      Finset.sum_le_sum fun v _ => Nat.div_le_div_right (hΔ v.val v.property)
    _ = (TD.bag x).card * (Δ / 2) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- The minimum over tree decompositions of `G.toSimpleGraph` of the maximum weighted bag load. -/
noncomputable def minimumWeightedTreeDecompositionLoad (G : Graph α β) : ℕ :=
  sInf {q | ∃ TD : TreeDecomposition G.toSimpleGraph, ∀ x, TD.weightedBagLoad x ≤ q}

/-- The minimum over tree decompositions of `G.toSimpleGraph` of the maximum bag size; this is
`treewidth + 1` for a nonempty finite graph. -/
noncomputable def minimumTreeDecompositionBagBound (G : Graph α β) : ℕ :=
  sInf {b | ∃ TD : TreeDecomposition G.toSimpleGraph, ∀ x, (TD.bag x).card ≤ b}

/-- The treewidth of the underlying simple graph of `G`, as the minimum maximum bag size minus
one. -/
noncomputable def finiteTreewidth (G : Graph α β) : ℕ :=
  minimumTreeDecompositionBagBound G - 1

/-- `B * (Δ / 2) = B * Δ / 2` for an even `Δ`. -/
theorem mul_half_eq_of_even (B Δ : ℕ) (h : Even Δ) : B * (Δ / 2) = B * Δ / 2 := by
  obtain ⟨r, rfl⟩ := h
  have hdiv : (r + r) / 2 = r := by omega
  rw [hdiv, show B * (r + r) = 2 * (B * r) by ring, Nat.mul_div_cancel_left _ (by norm_num)]

/-- A tree decomposition of `G.toSimpleGraph` exists with some finite maximum weighted load. -/
theorem exists_load_bound (TD : TreeDecomposition G.toSimpleGraph) :
    ∃ q, ∀ x, TD.weightedBagLoad x ≤ q :=
  ⟨Finset.univ.sup TD.weightedBagLoad, fun x => Finset.le_sup (Finset.mem_univ x)⟩

/-- Paper P10, `thm:tree-decomposition-ecd-bound`, for a loopless multigraph with `Fintype V(G)`
and an ecd of index `k`, with maximum degree `Δ`:
`k <= min_TD max_x sum_{v in B_x} d_v / 2 <= (tw(G) + 1) Δ / 2`. -/
theorem P10_treeDecomposition_bound [Fintype V(G)] {k Δ : ℕ} (hk : Graph.IsECDIndex G k)
    (hΔ : IsMaxDegree G Δ) :
    k ≤ minimumWeightedTreeDecompositionLoad G ∧
      minimumWeightedTreeDecompositionLoad G ≤ ((finiteTreewidth G + 1) * Δ) / 2 := by
  have : G.Loopless := loopless_of_isECDIndex hk
  obtain ⟨D, _, _⟩ := hk.1
  -- nonemptiness of the families of bounds, from the one-node decomposition
  have hWne : {q | ∃ TD : TreeDecomposition G.toSimpleGraph, ∀ x, TD.weightedBagLoad x ≤ q}.Nonempty := by
    obtain ⟨q, hq⟩ := exists_load_bound (singletonTreeDecomposition G.toSimpleGraph)
    exact ⟨q, _, hq⟩
  have hBne : {b | ∃ TD : TreeDecomposition G.toSimpleGraph, ∀ x, (TD.bag x).card ≤ b}.Nonempty :=
    ⟨_, singletonTreeDecomposition G.toSimpleGraph, fun _ => Finset.card_le_univ _⟩
  refine ⟨?_, ?_⟩
  · refine le_csInf hWne ?_
    rintro q ⟨TD, hTD⟩
    exact ecdIndex_le_of_bag_loads hk TD hTD
  · obtain ⟨x0, hx0, hdeg⟩ := hΔ.2
    have hΔle : ∀ x ∈ V(G), G.degree x ≤ Δ := hΔ.1
    obtain ⟨TD0, hTD0⟩ := Nat.sInf_mem hBne
    -- the bag bound is at least one: the vertex `x0` lies in some bag
    have hB1 : 1 ≤ minimumTreeDecompositionBagBound G := by
      obtain ⟨y, hy⟩ := TD0.vertex_cover ⟨x0, hx0⟩
      have hpos : 0 < (TD0.bag y).card := Finset.card_pos.mpr ⟨_, hy⟩
      have := hTD0 y
      unfold minimumTreeDecompositionBagBound
      have hmem := Nat.sInf_mem hBne
      omega
    -- every degree is even under an ecd
    have hevenΔ : Even Δ := by
      have h2 := degree_eq_two_mul_cyclesThrough D x0
      exact ⟨(cyclesThrough D x0).card, by omega⟩
    have hmemLoad : minimumWeightedTreeDecompositionLoad G ≤
        minimumTreeDecompositionBagBound G * (Δ / 2) := by
      apply Nat.sInf_le
      exact ⟨TD0, fun x => (weightedBagLoad_le_card_mul TD0 hΔle x).trans
        (Nat.mul_le_mul_right _ (hTD0 x))⟩
    have htw : finiteTreewidth G + 1 = minimumTreeDecompositionBagBound G := by
      unfold finiteTreewidth
      omega
    rw [htw, mul_half_eq_of_even _ _ hevenΔ] at *
    exact hmemLoad

end MECD
