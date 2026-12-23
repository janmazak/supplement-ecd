module

public import MECD.ConnectivityPaper
public import MECD.PairedReductionLocal
public import MECD.MeredithConnectivity
public import Cubic.Multigraph.Degree
public import Cubic.Multigraph.SimpleView
public import MECD.CycleFamilyECD
public import Cubic.Multigraph.OfSimpleGraphView

@[expose] public section

/-!
# Claims from the running text: components, degrees, 2-edge cuts and paired reductions
-/

namespace MECD

open Graph

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Introduction: a cycle decomposition forces all degrees to be even. -/
theorem even_degree_of_cycleDecomposition [G.Loopless] (hE : E(G).Finite)
    (D : CycleDecomposition G) (x : α) : Even (G.degree x) := by
  classical
  have _hfin : E(G).Finite := hE
  let S : Fin D.count → Set β := fun i => (D.cycles i).edgeSupport
  have hSfin : ∀ i, (S i).Finite := fun i => (D.cycles i).edgeSupport_finite
  have key : ∀ T : Finset (Fin D.count),
      G.selectedDegree (⋃ i ∈ T, S i) x = ∑ i ∈ T, G.selectedDegree (S i) x := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [selectedDegree]
    | insert a T ha ih =>
      rw [Finset.sum_insert ha, ← ih, Finset.set_biUnion_insert]
      refine selectedDegree_disjoint_union G _ _ (hSfin a)
        (Set.Finite.biUnion (Finset.finite_toSet T) fun i _ => hSfin i) ?_ x
      rw [Set.disjoint_left]
      intro e he hbi
      simp only [Set.mem_iUnion] at hbi
      obtain ⟨i, hi, hei⟩ := hbi
      have hai : a = i := D.unique he hei
      exact ha (hai ▸ hi)
  have hcover : (⋃ i ∈ (Finset.univ : Finset (Fin D.count)), S i) = E(G) := by
    ext e
    constructor
    · intro he
      obtain ⟨i, _, hi⟩ := Set.mem_iUnion₂.mp he
      exact (D.covers e).mpr ⟨i, hi⟩
    · intro he
      obtain ⟨i, hi⟩ := (D.covers e).mp he
      exact Set.mem_biUnion (Finset.mem_univ i) (show e ∈ (D.cycles i).edgeSupport from hi)
  have hdeg : G.selectedDegree E(G) x = G.degree x := G.selectedDegree_edgeSet x
  rw [← hdeg, ← hcover, key Finset.univ]
  apply Finset.even_sum
  intro i _
  show Even (G.selectedDegree (D.cycles i).edgeSupport x)
  rw [Walk.Cycle.selectedDegree_edgeSupport (D.cycles i) x]
  split_ifs
  · exact even_two
  · exact ⟨0, rfl⟩

/-- A graph with a loop has no ecd. -/
theorem no_ecd_of_isLoopAt {e : β} {x : α} (h : G.IsLoopAt e x) :
    ¬ Nonempty (EvenCycleDecomposition G) := by
  rintro ⟨D⟩
  exact D.loopless h

/-- A walk does not cross between `A` and its complement, so all its vertices lie on the side of
its start. -/
theorem walk_mem_iff_of_no_crossing {A : Set α}
    (hcross : ∀ e x y, G.IsLink e x y → (x ∈ A ↔ y ∈ A)) {a b : α} (p : G.Walk a b) :
    ∀ z ∈ p.vertices, (z ∈ A ↔ a ∈ A) := by
  induction p with
  | nil x =>
    intro z hz
    simp only [Graph.Walk.vertices, List.mem_singleton] at hz
    rw [hz]
  | @cons x y w f h q ih =>
    intro z hz
    simp only [Graph.Walk.vertices, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact Iff.rfl
    · exact (ih z hz).trans (hcross f x y h).symm

/-- The ends of an edge of a walk are vertices of the walk. -/
theorem mem_vertices_of_isLink_of_mem_edges {a b : α} (p : G.Walk a b) {f : β} (hf : f ∈ p.edges)
    {x y : α} (h : G.IsLink f x y) : x ∈ p.vertices := by
  induction p with
  | nil x0 => simp [Graph.Walk.edges] at hf
  | @cons x0 y0 w g h0 q ih =>
    simp only [Graph.Walk.edges, List.mem_cons] at hf
    simp only [Graph.Walk.vertices, List.mem_cons]
    rcases hf with hfg | hf
    · subst hfg
      rcases h.eq_and_eq_or_eq_and_eq h0 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr (by rw [h1]; exact Graph.Walk.start_mem_vertices q)
    · exact Or.inr (ih hf)

/-- An edge cannot have its ends on both sides of a partition. -/
theorem no_edge_both_sides {A : Set α} {e : β} (h1 : e ∈ E(G.induce A))
    (h2 : e ∈ E(G.induce (V(G) \ A))) : False := by
  obtain ⟨x, y, hl, hx, _⟩ := h1
  obtain ⟨x', y', hl', hx', hy'⟩ := h2
  rcases hl.eq_and_eq_or_eq_and_eq hl' with ⟨h3, _⟩ | ⟨h3, _⟩
  · exact hx'.2 (by rw [← h3]; exact hx)
  · exact hy'.2 (by rw [← h3]; exact hx)

/-- Vertex supports of a cycle of an induced subgraph are unchanged by the passage to the host. -/
theorem induceCycleToHost_vertexSupport {H : Graph α β} {S : Set α}
    (C : Graph.Walk.Cycle (G := H.induce S)) :
    (induceCycleToHost C).vertexSupport = C.vertexSupport := by
  change {z | z ∈ (induceWalkToHost C.walk).vertices} = {z | z ∈ C.walk.vertices}
  rw [induceWalkToHost_vertices]

/-- The vertices of a cycle of an induced subgraph lie in the inducing set. -/
theorem induceCycleToHost_vertexSupport_subset {H : Graph α β} {S : Set α}
    (C : Graph.Walk.Cycle (G := H.induce S)) :
    (induceCycleToHost C).vertexSupport ⊆ S := by
  intro z hz
  rw [induceCycleToHost_vertexSupport] at hz
  exact Graph.Walk.Circuit.vertexSupport_subset_vertexSet C.toCircuit hz

/-- A family of cycles of `G` whose vertices lie in `S` (for the indices satisfying `P`) and which
covers the edges of `G[S]` gives a `k`-ecd of `G[S]`. -/
theorem hasKECD_induce_of_cycles {S : Set α} {k : ℕ}
    (D : Graph.EvenCycleDecomposition G) (c : Fin D.count → Fin k)
    (hc : ∀ i j, i ≠ j → c i = c j → Disjoint (D.cycles i).vertexSupport (D.cycles j).vertexSupport)
    (P : Fin D.count → Prop) (hPS : ∀ i, P i → ∀ z ∈ (D.cycles i).walk.vertices, z ∈ S)
    (hPcov : ∀ e, e ∈ E(G.induce S) → ∃ i, P i ∧ e ∈ (D.cycles i).walk.edges) :
    (G.induce S).HasKECD k := by
  have hedges : ∀ j : {i // P i}, (hostCycleToInduce (D.cycles j.1) (hPS j.1 j.2)).walk.edges =
      (D.cycles j.1).walk.edges := fun j => hostWalkToInduce_edges _ _
  have hverts : ∀ j : {i // P i},
      (hostCycleToInduce (D.cycles j.1) (hPS j.1 j.2)).walk.vertices =
        (D.cycles j.1).walk.vertices := fun j => hostWalkToInduce_vertices _ _
  refine hasKECD_of_family (ι := {i // P i})
    (fun j => hostCycleToInduce (D.cycles j.1) (hPS j.1 j.2)) ?_ ?_ ?_ (fun j => c j.1) ?_
  · intro j
    rw [show (hostCycleToInduce (D.cycles j.1) (hPS j.1 j.2)).walk.length =
        (D.cycles j.1).walk.length from hostWalkToInduce_length _ _]
    exact D.even j.1
  · intro e
    constructor
    · intro he
      obtain ⟨i, hPi, hi⟩ := hPcov e he
      exact ⟨⟨i, hPi⟩, by rw [hedges]; exact hi⟩
    · rintro ⟨j, hj⟩
      exact Graph.Walk.edge_mem_of_mem_edges (hostCycleToInduce (D.cycles j.1) (hPS j.1 j.2)).walk hj
  · intro e i j hi hj
    rw [hedges] at hi hj
    exact Subtype.ext (D.unique hi hj)
  · intro i j hij hcij
    have hv : ∀ j : {i // P i}, (hostCycleToInduce (D.cycles j.1) (hPS j.1 j.2)).vertexSupport =
        (D.cycles j.1).vertexSupport := fun j =>
      congrArg (fun l => {z | z ∈ l}) (hverts j)
    rw [hv, hv]
    exact hc i.1 j.1 (fun h => hij (Subtype.ext h)) hcij

/-- Section 2: a graph that is the disjoint union of two parts has a `k`-ecd iff both parts do. -/
theorem hasKECD_iff_of_no_crossing_edges {A : Set α} (hA : A ⊆ V(G))
    (hcross : ∀ e x y, G.IsLink e x y → (x ∈ A ↔ y ∈ A)) (k : ℕ) :
    G.HasKECD k ↔ (G.induce A).HasKECD k ∧ (G.induce (V(G) \ A)).HasKECD k := by
  have _hA' := hA
  constructor
  · rintro ⟨D, c, hc⟩
    refine ⟨hasKECD_induce_of_cycles D c hc (fun i => (D.cycles i).base ∈ A) ?_ ?_,
      hasKECD_induce_of_cycles D c hc (fun i => (D.cycles i).base ∉ A) ?_ ?_⟩
    · intro i hi z hz
      exact (walk_mem_iff_of_no_crossing hcross (D.cycles i).walk z hz).mpr hi
    · intro e he
      obtain ⟨x, y, hl, hx, _⟩ := he
      obtain ⟨i, hi⟩ := (D.covers e).mp hl.edge_mem
      refine ⟨i, ?_, hi⟩
      have hv := mem_vertices_of_isLink_of_mem_edges (D.cycles i).walk hi hl
      exact (walk_mem_iff_of_no_crossing hcross (D.cycles i).walk x hv).mp hx
    · intro i hi z hz
      have hVz : z ∈ V(G) := Graph.Walk.Circuit.vertexSupport_subset_vertexSet
        (D.cycles i).toCircuit hz
      refine ⟨hVz, fun hzA => hi ?_⟩
      exact (walk_mem_iff_of_no_crossing hcross (D.cycles i).walk z hz).mp hzA
    · intro e he
      obtain ⟨x, y, hl, hx, _⟩ := he
      obtain ⟨i, hi⟩ := (D.covers e).mp hl.edge_mem
      refine ⟨i, fun hbA => hx.2 ?_, hi⟩
      have hv := mem_vertices_of_isLink_of_mem_edges (D.cycles i).walk hi hl
      exact (walk_mem_iff_of_no_crossing hcross (D.cycles i).walk x hv).mpr hbA
  · rintro ⟨⟨D1, c1, hc1⟩, ⟨D2, c2, hc2⟩⟩
    let cyc : Fin D1.count ⊕ Fin D2.count → Graph.Walk.Cycle (G := G) :=
      fun x => Sum.elim (fun i => induceCycleToHost (D1.cycles i))
        (fun j => induceCycleToHost (D2.cycles j)) x
    have hinl : ∀ i, cyc (Sum.inl i) = induceCycleToHost (D1.cycles i) := fun i => rfl
    have hinr : ∀ j, cyc (Sum.inr j) = induceCycleToHost (D2.cycles j) := fun j => rfl
    refine hasKECD_of_family (ι := Fin D1.count ⊕ Fin D2.count) cyc ?_ ?_ ?_
      (Sum.elim c1 c2) ?_
    · rintro (i | j)
      · rw [hinl, induceCycleToHost_length]
        exact D1.even i
      · rw [hinr, induceCycleToHost_length]
        exact D2.even j
    · intro e
      constructor
      · intro he
        obtain ⟨x, y, hl⟩ := exists_isLink_of_mem_edgeSet he
        by_cases hxA : x ∈ A
        · have hyA : y ∈ A := (hcross e x y hl).mp hxA
          obtain ⟨i, hi⟩ := (D1.covers e).mp ⟨x, y, hl, hxA, hyA⟩
          exact ⟨Sum.inl i, by rw [hinl, induceCycleToHost_edges]; exact hi⟩
        · have hyA : y ∉ A := fun h => hxA ((hcross e x y hl).mpr h)
          obtain ⟨j, hj⟩ :=
            (D2.covers e).mp ⟨x, y, hl, ⟨hl.left_mem, hxA⟩, ⟨hl.right_mem, hyA⟩⟩
          exact ⟨Sum.inr j, by rw [hinr, induceCycleToHost_edges]; exact hj⟩
      · rintro ⟨x, hx⟩
        rcases x with i | j
        · rw [hinl] at hx
          exact Graph.Walk.edge_mem_of_mem_edges (induceCycleToHost (D1.cycles i)).walk hx
        · rw [hinr] at hx
          exact Graph.Walk.edge_mem_of_mem_edges (induceCycleToHost (D2.cycles j)).walk hx
    · intro e x y hx hy
      rcases x with i | i <;> rcases y with j | j
      · rw [hinl, induceCycleToHost_edges] at hx
        rw [hinl, induceCycleToHost_edges] at hy
        exact congrArg Sum.inl (D1.unique hx hy)
      · exfalso
        rw [hinl, induceCycleToHost_edges] at hx
        rw [hinr, induceCycleToHost_edges] at hy
        exact no_edge_both_sides (Graph.Walk.edge_mem_of_mem_edges (D1.cycles i).walk hx)
          (Graph.Walk.edge_mem_of_mem_edges (D2.cycles j).walk hy)
      · exfalso
        rw [hinr, induceCycleToHost_edges] at hx
        rw [hinl, induceCycleToHost_edges] at hy
        exact no_edge_both_sides (Graph.Walk.edge_mem_of_mem_edges (D1.cycles j).walk hy)
          (Graph.Walk.edge_mem_of_mem_edges (D2.cycles i).walk hx)
      · rw [hinr, induceCycleToHost_edges] at hx
        rw [hinr, induceCycleToHost_edges] at hy
        exact congrArg Sum.inr (D2.unique hx hy)
    · intro x y hxy hcxy
      rcases x with i | i <;> rcases y with j | j
      · have hcij : c1 i = c1 j := hcxy
        have hne : i ≠ j := fun h => hxy (congrArg Sum.inl h)
        simp only [hinl, induceCycleToHost_vertexSupport]
        exact hc1 i j hne hcij
      · simp only [hinl, hinr]
        exact Set.disjoint_left.mpr fun z hz1 hz2 =>
          (induceCycleToHost_vertexSupport_subset (D2.cycles j) hz2).2
            (induceCycleToHost_vertexSupport_subset (D1.cycles i) hz1)
      · simp only [hinl, hinr]
        exact Set.disjoint_left.mpr fun z hz1 hz2 =>
          (induceCycleToHost_vertexSupport_subset (D2.cycles i) hz1).2
            (induceCycleToHost_vertexSupport_subset (D1.cycles j) hz2)
      · have hcij : c2 i = c2 j := hcxy
        have hne : i ≠ j := fun h => hxy (congrArg Sum.inr h)
        simp only [hinr, induceCycleToHost_vertexSupport]
        exact hc2 i j hne hcij

/-- The index of a disconnected graph is the maximum of the indices of its parts. -/
theorem ecdIndex_eq_max_of_no_crossing_edges {A : Set α} (hA : A ⊆ V(G))
    (hcross : ∀ e x y, G.IsLink e x y → (x ∈ A ↔ y ∈ A)) :
    G.ecdIndex = max (G.induce A).ecdIndex (G.induce (V(G) \ A)).ecdIndex := by
  have hiff : ∀ k, G.HasKECD k ↔ ((G.induce A).HasKECD k ∧ (G.induce (V(G) \ A)).HasKECD k) :=
    fun k => hasKECD_iff_of_no_crossing_edges hA hcross k
  unfold Graph.ecdIndex
  simp only [hiff]
  exact iInf_and_eq_max (Graph.HasKECD (G.induce A)) (Graph.HasKECD (G.induce (V(G) \ A)))
    (fun k l hkl h => Graph.hasKECD_mono hkl h) (fun k l hkl h => Graph.hasKECD_mono hkl h)

/-- The Mathlib graph of a simple graph is simple: no loops, and two edges with the same ends are
equal. -/
theorem ofSimpleGraph_simple {V : Type*} (H : SimpleGraph V) : (Graph.ofSimpleGraph H).Simple where
  not_isLoopAt e x h := by
    obtain ⟨rfl, hm⟩ := h
    exact H.irrefl ((SimpleGraph.mem_edgeSet H).mp hm)
  eq_of_isLink e f x y h1 h2 := h1.1.trans h2.1.symm

/-- `K_5` has no ecd: its only even cycles have length 4 and it has 10 edges. -/
theorem complete_five_no_ecd :
    ¬ Nonempty (EvenCycleDecomposition (ofSimpleGraph (⊤ : SimpleGraph (Fin 5)))) := by
  classical
  rintro ⟨D⟩
  have : (ofSimpleGraph (⊤ : SimpleGraph (Fin 5))).Simple := ofSimpleGraph_simple _
  have hlen : ∀ i, (D.cycles i).walk.length = 4 := by
    intro i
    obtain ⟨c, hc, hclen, -⟩ := Graph.exists_simpleCycle_of_cycle (D.cycles i) (Set.mem_univ _)
    have h3c := hc.three_le_length
    have h3' : 3 ≤ (D.cycles i).walk.length := by omega
    have h5 : (D.cycles i).walk.length ≤ 5 := by
      have := (D.cycles i).length_le_card (α := Fin 5)
      simpa using this
    obtain ⟨m, hm⟩ := D.even i
    omega
  have hcard := card_edgeSet_eq_sum_lengths D
  simp only [hlen, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hcard
  have h10 : Nat.card E(ofSimpleGraph (⊤ : SimpleGraph (Fin 5))) = 10 := by
    rw [Nat.card_coe_set_eq]
    show (⊤ : SimpleGraph (Fin 5)).edgeSet.ncard = 10
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    rfl
  omega

/-- If every edge from `A` to its complement starts at `x`, then `x` separates any `a in A \ {x}`
from any `b` outside `A`. -/
theorem isCutVertex_of_closed_except [G.Loopless] {A : Set α} {x a b : α} (hA : A ⊆ V(G))
    (hxA : x ∈ A) (haA : a ∈ A) (hax : a ≠ x) (hbA : b ∉ A) (hb : b ∈ V(G))
    (hP : ∀ (f : β) (u v : α), G.IsLink f u v → u ∈ A → v ∉ A → u = x) :
    IsCutVertex G x := by
  refine ⟨a, b, hA haA, hb, hax, ?_, ?_⟩
  · rintro rfl
    exact hbA hxA
  · intro p
    by_contra hxp
    have key : ∀ {u w : α} (q : G.Walk u w), u ∈ A → x ∉ q.vertices → w ∈ A := by
      intro u w q
      induction q with
      | nil z => exact fun hz _ => hz
      | @cons s t r f h q ih =>
        intro hs hx
        simp only [Graph.Walk.vertices, List.mem_cons, not_or] at hx
        have ht : t ∈ A := by
          by_contra ht
          exact hx.1 (hP f s t h hs ht).symm
        exact ih ht hx.2
    exact hbA (key p haA hxp)

/-- In a connected 4-regular graph without a cut vertex every 2-edge cut is proper. -/
theorem properTwoEdgeCut_of_no_cutVertex [G.Loopless] (hconn : G.Connected) (hV : V(G).Finite)
    (hE : E(G).Finite) (hreg : ∀ x ∈ V(G), G.degree x = 4) (hcv : ∀ v, ¬ IsCutVertex G v)
    {A : Set α} (hA : A ⊆ V(G)) (hne : A.Nonempty) (hne' : (V(G) \ A).Nonempty)
    (hcut : (G.edgeBoundary A).ncard = 2) : Nonempty (ProperTwoEdgeCutData G A) := by
  classical
  have _hconnected : G.Connected := hconn
  obtain ⟨e1, e2, he12, hbd⟩ := Set.ncard_eq_two.mp hcut
  have hmem1 : e1 ∈ G.edgeBoundary A := by rw [hbd]; exact Set.mem_insert _ _
  have hmem2 : e2 ∈ G.edgeBoundary A := by rw [hbd]; exact Set.mem_insert_of_mem _ rfl
  obtain ⟨x1, hx1A, y1, hy1, hl1⟩ := hmem1
  obtain ⟨x2, hx2A, y2, hy2, hl2⟩ := hmem2
  have hbdry : ∀ f u v, G.IsLink f u v → u ∈ A → v ∉ A → f = e1 ∨ f = e2 := by
    intro f u v h hu hv
    have hf : f ∈ G.edgeBoundary A := ⟨u, hu, v, hv, h⟩
    rw [hbd] at hf
    simpa using hf
  have hcutP : ∀ f u v, G.IsLink f u v → f ≠ e1 → f ≠ e2 → (u ∈ A ↔ v ∈ A) := by
    intro f u v h hf1 hf2
    constructor
    · intro hu
      by_contra hv
      exact (hbdry f u v h hu hv).elim hf1 hf2
    · intro hv
      by_contra hu
      exact (hbdry f v u h.symm hv hu).elim hf1 hf2
  have hfinB : (G.edgeBoundary A).Finite := hE.subset (Graph.edgeBoundary_subset A)
  -- the far ends of the cut edges are outside `A`, and the near ends are inside
  have hx_ne : x1 ≠ x2 := by
    intro hx
    subst hx
    apply hcv x1
    by_cases hAsub : A ⊆ {x1}
    · exfalso
      have hsub : {f | G.Inc f x1} ⊆ G.edgeBoundary A := by
        intro f hf
        obtain ⟨y, hy⟩ := hf
        have hyA : y ∉ A := fun hyA => hy.ne (Set.mem_singleton_iff.mp (hAsub hyA)).symm
        exact ⟨x1, hx1A, y, hyA, hy⟩
      have h4 : {f | G.Inc f x1}.ncard = 4 := by
        rw [ncard_inc_eq_degree, hreg x1 (hA hx1A)]
      have hle := Set.ncard_le_ncard hsub hfinB
      omega
    · obtain ⟨a, haA, hax⟩ := Set.not_subset.mp hAsub
      obtain ⟨b, hbV, hbA⟩ := hne'
      refine isCutVertex_of_closed_except hA hx1A haA (fun h => hax (Set.mem_singleton_iff.mpr h))
        hbA hbV ?_
      intro f u v h hu hv
      rcases hbdry f u v h hu hv with rfl | rfl
      · rcases hl1.eq_and_eq_or_eq_and_eq h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1.symm
        · have hyu : y1 ∈ A := by rw [h2]; exact hu
          exact absurd hyu hy1
      · rcases hl2.eq_and_eq_or_eq_and_eq h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1.symm
        · have hyu : y2 ∈ A := by rw [h2]; exact hu
          exact absurd hyu hy2
  have hy_ne : y1 ≠ y2 := by
    intro hy
    subst hy
    apply hcv y1
    by_cases hBsub : V(G) \ A ⊆ {y1}
    · exfalso
      have hsub : {f | G.Inc f y1} ⊆ G.edgeBoundary A := by
        intro f hf
        obtain ⟨z, hz⟩ := hf
        have hzA : z ∈ A := by
          by_contra hzA
          have hzB : z ∈ V(G) \ A := ⟨hz.right_mem, hzA⟩
          exact hz.ne (Set.mem_singleton_iff.mp (hBsub hzB)).symm
        exact ⟨z, hzA, y1, hy1, hz.symm⟩
      have h4 : {f | G.Inc f y1}.ncard = 4 := by
        rw [ncard_inc_eq_degree, hreg y1 hl1.right_mem]
      have hle := Set.ncard_le_ncard hsub hfinB
      omega
    · obtain ⟨b, hbB, hbnot⟩ := Set.not_subset.mp hBsub
      obtain ⟨a, haA⟩ := hne
      refine isCutVertex_of_closed_except (A := V(G) \ A) (x := y1) (a := b) (b := a)
        Set.sdiff_subset ⟨hl1.right_mem, hy1⟩ hbB (fun h => hbnot (Set.mem_singleton_iff.mpr h))
        (fun h => h.2 haA) (hA haA) ?_
      intro f u v h hu hv
      have hvA : v ∈ A := by
        by_contra hvA
        exact hv ⟨h.right_mem, hvA⟩
      rcases hbdry f v u h.symm hvA hu.2 with rfl | rfl
      · rcases hl1.eq_and_eq_or_eq_and_eq h.symm with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2.symm
        · have huA : u ∈ A := by rw [← h1]; exact hx1A
          exact absurd huA hu.2
      · rcases hl2.eq_and_eq_or_eq_and_eq h.symm with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2.symm
        · have huA : u ∈ A := by rw [← h1]; exact hx2A
          exact absurd huA hu.2
  let T : ProperTwoEdgeCutData G A :=
    { e₁ := e1
      e₂ := e2
      x₁ := x1
      x₂ := x2
      y₁ := y1
      y₂ := y2
      link₁ := hl1
      link₂ := hl2
      edges_ne := he12
      x₁_mem := hx1A
      x₂_mem := hx2A
      y₁_mem := ⟨hl1.right_mem, hy1⟩
      y₂_mem := ⟨hl2.right_mem, hy2⟩
      x_ne := hx_ne
      y_ne := hy_ne
      cut := fun f u v h hf1 hf2 => hcutP f u v h hf1 hf2
      subset := hA
      finite_vertices := hV
      finite_edges := hE
      loopless := inferInstance }
  exact ⟨T⟩

/-- In a simple graph, the edges at `x` inside `A` are determined by their other end, which lies in
`A \ {x}`. -/
theorem ncard_inc_induce_le_of_simple [G.Simple] {A : Set α} (hAf : A.Finite) {x : α} :
    {e | (G.induce A).Inc e x}.ncard ≤ (A \ {x}).ncard := by
  classical
  refine Set.ncard_le_ncard_of_injOn
    (fun e : β => if h : (G.induce A).Inc e x then h.other else x) ?_ ?_ hAf.sdiff
  · intro e he
    have he' : (G.induce A).Inc e x := he
    simp only [he', ↓reduceDIte]
    have hl := he'.isLink_other
    refine ⟨hl.2.2, fun h => ?_⟩
    exact hl.1.ne (Set.mem_singleton_iff.mp h).symm
  · intro e he f hf hef
    have he' : (G.induce A).Inc e x := he
    have hf' : (G.induce A).Inc f x := hf
    simp only [he', hf', ↓reduceDIte] at hef
    refine Graph.Simple.eq_of_isLink he'.isLink_other.1 ?_
    rw [hef]
    exact hf'.isLink_other.1

/-- In a simple graph, the degree of a vertex of `A` inside the induced graph is at most `|A| - 1`. -/
theorem degree_induce_le_of_simple [G.Simple] {A : Set α} (hAf : A.Finite) {x : α} (hx : x ∈ A) :
    (G.induce A).degree x ≤ A.ncard - 1 := by
  rw [← Graph.ncard_inc_add_ncard_isLoopAt_eq_degree (G.induce A) x]
  have hloop : {e | (G.induce A).IsLoopAt e x} = ∅ :=
    Set.eq_empty_of_forall_notMem fun e h => G.not_isLoopAt e x h.1
  rw [hloop, Set.ncard_empty, add_zero, ← Set.ncard_sdiff_singleton_of_mem hx]
  exact ncard_inc_induce_le_of_simple hAf

/-- Proof of `prop:census-index-three`: in a simple 4-regular graph each side of a 2-edge cut has at
least five vertices. -/
theorem five_le_ncard_of_two_edge_cut [G.Simple] (hV : V(G).Finite) (hE : E(G).Finite)
    (hreg : ∀ x ∈ V(G), G.degree x = 4) {A : Set α} (hA : A ⊆ V(G)) (hne : A.Nonempty)
    (hcut : (G.edgeBoundary A).ncard = 2) : 5 ≤ A.ncard := by
  classical
  have hAf : A.Finite := hV.subset hA
  have hdeg4 : ∑ x ∈ hAf.toFinset, G.degree x = 4 * A.ncard := by
    rw [Finset.sum_congr rfl (fun x hx => hreg x (hA (hAf.mem_toFinset.mp hx))), Finset.sum_const,
      smul_eq_mul, Set.ncard_eq_toFinset_card A hAf, mul_comm]
  have hcutid := sum_degree_eq_two_mul_inner_add_boundary G hE hAf
  rw [hdeg4, hcut] at hcutid
  have hEind : E(G.induce A).ncard = (G.innerEdges A).ncard := by
    congr 1
    ext e
    constructor
    · rintro ⟨x, y, h, hx, hy⟩
      exact ⟨x, hx, y, hy, h⟩
    · rintro ⟨x, hx, y, hy, h⟩
      exact ⟨x, y, h, hx, hy⟩
  have hEfin : E(G.induce A).Finite :=
    hE.subset (fun e he => by
      obtain ⟨x, y, h, -, -⟩ := he
      exact h.edge_mem)
  have hsumH : ∑ x ∈ hAf.toFinset, (G.induce A).degree x = 2 * E(G.induce A).ncard :=
    sum_degree_eq_two_mul_ncard_edgeSet (G.induce A) hAf hEfin
  have hbound : ∑ x ∈ hAf.toFinset, (G.induce A).degree x ≤
      ∑ x ∈ hAf.toFinset, (A.ncard - 1) := by
    apply Finset.sum_le_sum
    intro x hx
    exact degree_induce_le_of_simple hAf (hAf.mem_toFinset.mp hx)
  rw [hsumH, Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card A hAf] at hbound
  have hpos : 0 < A.ncard := (Set.ncard_pos hAf).mpr hne
  rw [hEind] at hbound
  by_contra hlt
  have hle : A.ncard ≤ 4 := by omega
  generalize A.ncard = a at hcutid hbound hpos hle
  generalize (G.innerEdges A).ncard = i at hcutid hbound
  obtain rfl | rfl | rfl | rfl : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  all_goals omega

/-- Closures of a proper 2-edge cut preserve the degrees. -/
theorem degree_sideClosure [G.Loopless] (hE : E(G).Finite) {A : Set α}
    (T : ProperTwoEdgeCutData G A) {x : α} (hx : x ∈ A) :
    (sideClosure G A T.x₁_mem T.x₂_mem).degree x = G.degree x := by
  classical
  set Cl := sideClosure G A T.x₁_mem T.x₂_mem with hCl
  -- a cut edge meets `x ∈ A` only at its `A`-end
  have hinc1 : G.Inc T.e₁ x ↔ x = T.x₁ := by
    constructor
    · intro h
      rcases h.eq_or_eq_of_isLink T.link₁ with h' | h'
      · exact h'
      · have hyA : T.y₁ ∈ A := h' ▸ hx
        exact absurd hyA T.y₁_mem.2
    · rintro rfl
      exact T.link₁.inc_left
  have hinc2 : G.Inc T.e₂ x ↔ x = T.x₂ := by
    constructor
    · intro h
      rcases h.eq_or_eq_of_isLink T.link₂ with h' | h'
      · exact h'
      · have hyA : T.y₂ ∈ A := h' ▸ hx
        exact absurd hyA T.y₂_mem.2
    · rintro rfl
      exact T.link₂.inc_left
  -- the incident edges of `x` in `G`: inner ones and cut ones
  set Ein : Set β := {e | G.Inc e x ∧ e ≠ T.e₁ ∧ e ≠ T.e₂} with hEin
  set Eb : Set β := {e | G.Inc e x ∧ (e = T.e₁ ∨ e = T.e₂)} with hEb
  have hGsplit : {e | G.Inc e x} = Ein ∪ Eb := by
    ext e
    constructor
    · intro h
      by_cases h1 : e = T.e₁
      · exact Or.inr ⟨h, Or.inl h1⟩
      by_cases h2 : e = T.e₂
      · exact Or.inr ⟨h, Or.inr h2⟩
      exact Or.inl ⟨h, h1, h2⟩
    · rintro (⟨h, _, _⟩ | ⟨h, _⟩)
      · exact h
      · exact h
  have hdisj : Disjoint Ein Eb := by
    rw [Set.disjoint_left]
    rintro e ⟨_, h1, h2⟩ ⟨_, hh⟩
    rcases hh with rfl | rfl
    · exact h1 rfl
    · exact h2 rfl
  have hEinfin : Ein.Finite := hE.subset (fun e he => he.1.edge_mem)
  have hEbfin : Eb.Finite := hE.subset (fun e he => he.1.edge_mem)
  -- the incident edges of `x` in the closure: inner ones, and the new edge when `x` is an end
  have hClinl : ∀ e, Cl.Inc (Sum.inl e) x ↔ e ∈ Ein := by
    intro e
    constructor
    · rintro ⟨y, hy, hxA, hyA⟩
      refine ⟨⟨y, hy⟩, ?_, ?_⟩
      · rintro rfl
        rcases T.link₁.eq_and_eq_or_eq_and_eq hy with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact T.y₁_mem.2 (by rw [h2]; exact hyA)
        · exact T.y₁_mem.2 (by rw [h2]; exact hxA)
      · rintro rfl
        rcases T.link₂.eq_and_eq_or_eq_and_eq hy with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact T.y₂_mem.2 (by rw [h2]; exact hyA)
        · exact T.y₂_mem.2 (by rw [h2]; exact hxA)
    · rintro ⟨⟨y, hy⟩, hne1, hne2⟩
      have hyA : y ∈ A := (T.cut e x y hy hne1 hne2).mp hx
      exact ⟨y, hy, hx, hyA⟩
  have hClinr : Cl.Inc (Sum.inr ()) x ↔ x = T.x₁ ∨ x = T.x₂ := by
    constructor
    · rintro ⟨y, h⟩
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr h1
    · rintro (h | h)
      · exact ⟨T.x₂, Or.inl ⟨h, rfl⟩⟩
      · exact ⟨T.x₁, Or.inr ⟨h, rfl⟩⟩
  -- the closure has no loops
  have hloopCl : {f | Cl.IsLoopAt f x} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro (e | u) h
    · obtain ⟨h1, -, -⟩ := h
      exact G.not_isLoopAt e x h1
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact T.x_ne (h1.symm.trans h2)
      · exact T.x_ne (h2.symm.trans h1)
  set R : Set (β ⊕ Unit) := {f | f = Sum.inr () ∧ (x = T.x₁ ∨ x = T.x₂)} with hR
  have hCl_split : {f : β ⊕ Unit | Cl.Inc f x} = Sum.inl '' Ein ∪ R := by
    ext f
    rcases f with e | u
    · constructor
      · intro h
        exact Or.inl ⟨e, (hClinl e).mp h, rfl⟩
      · rintro (⟨e', he', hee⟩ | ⟨hf, _⟩)
        · rw [← hee]
          exact (hClinl e').mpr he'
        · exact absurd hf (by simp)
    · constructor
      · intro h
        exact Or.inr ⟨by rw [Subsingleton.elim u ()], hClinr.mp h⟩
      · rintro (⟨e', _, hee⟩ | ⟨_, hc⟩)
        · exact absurd hee (by simp)
        · rw [Subsingleton.elim u ()]
          exact hClinr.mpr hc
  have hRfin : R.Finite := (Set.finite_singleton (Sum.inr ())).subset (fun f hf => hf.1)
  have hdisj2 : Disjoint (Sum.inl '' Ein) R := by
    rw [Set.disjoint_left]
    rintro f ⟨e, _, rfl⟩ hf
    exact absurd hf.1 (by simp)
  have hREb : R.ncard = Eb.ncard := by
    by_cases hc1 : x = T.x₁
    · have hR' : R = {Sum.inr ()} := by
        ext f
        constructor
        · rintro ⟨hf, _⟩
          exact hf
        · intro hf
          exact ⟨hf, Or.inl hc1⟩
      have hE' : Eb = {T.e₁} := by
        ext e
        constructor
        · rintro ⟨hinc, h | h⟩
          · exact h
          · exfalso
            subst h
            exact T.x_ne (hc1.symm.trans (hinc2.mp hinc))
        · rintro rfl
          exact ⟨hinc1.mpr hc1, Or.inl rfl⟩
      rw [hR', hE', Set.ncard_singleton, Set.ncard_singleton]
    · by_cases hc2 : x = T.x₂
      · have hR' : R = {Sum.inr ()} := by
          ext f
          constructor
          · rintro ⟨hf, _⟩
            exact hf
          · intro hf
            exact ⟨hf, Or.inr hc2⟩
        have hE' : Eb = {T.e₂} := by
          ext e
          constructor
          · rintro ⟨hinc, h | h⟩
            · exfalso
              subst h
              exact T.x_ne ((hc2.symm.trans (hinc1.mp hinc)).symm)
            · exact h
          · rintro rfl
            exact ⟨hinc2.mpr hc2, Or.inr rfl⟩
        rw [hR', hE', Set.ncard_singleton, Set.ncard_singleton]
      · have hR' : R = ∅ := by
          ext f
          constructor
          · rintro ⟨_, hc⟩
            exact (hc.elim hc1 hc2).elim
          · intro hf
            exact hf.elim
        have hE' : Eb = ∅ := by
          ext e
          constructor
          · rintro ⟨hinc, h | h⟩
            · exfalso
              subst h
              exact hc1 (hinc1.mp hinc)
            · exfalso
              subst h
              exact hc2 (hinc2.mp hinc)
          · intro he
            exact he.elim
        rw [hR', hE', Set.ncard_empty, Set.ncard_empty]
  rw [← Graph.ncard_inc_add_ncard_isLoopAt_eq_degree Cl x, hloopCl, Set.ncard_empty, add_zero,
    ← ncard_inc_eq_degree (G := G) x, hGsplit, hCl_split,
    Set.ncard_union_eq hdisj2 (hEinfin.image _) hRfin, Set.ncard_union_eq hdisj hEinfin hEbfin,
    Set.ncard_image_of_injective _ Sum.inl_injective, hREb]

/-- The cycle graph on `Fin 6` has the three-edge `Sym2` decision facts used below. -/
theorem hex_cut_adj : ∀ u v : Fin 6, (SimpleGraph.cycleGraph 6).Adj u v →
    s(u, v) ≠ s(2, 3) → s(u, v) ≠ s(5, 0) → (u.val < 3 ↔ v.val < 3) := by
  decide

/-- The edges inside the side `{0,1,2}` of the hexagon. -/
theorem hex_inner_left : (ofSimpleGraph (SimpleGraph.cycleGraph 6)).innerEdges
    {x : Fin 6 | x.val < 3} = {s(0, 1), s(1, 2)} := by
  ext e
  induction e using Sym2.ind with
  | h a b =>
    simp only [Graph.innerEdges, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Graph.ofSimpleGraph, ofSimpleGraph]
    revert a b
    decide

/-- The edges inside the side `{3,4,5}` of the hexagon. -/
theorem hex_inner_right : (ofSimpleGraph (SimpleGraph.cycleGraph 6)).innerEdges
    ((ofSimpleGraph (SimpleGraph.cycleGraph 6)).vertexSet \ {x : Fin 6 | x.val < 3}) =
      {s(3, 4), s(4, 5)} := by
  rw [show (ofSimpleGraph (SimpleGraph.cycleGraph 6)).vertexSet = Set.univ from rfl]
  ext e
  induction e using Sym2.ind with
  | h a b =>
    simp only [Graph.innerEdges, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_sdiff, Set.mem_univ, true_and, Graph.ofSimpleGraph, ofSimpleGraph]
    revert a b
    decide

/-- The proper 2-edge cut of the hexagon with `A = {0,1,2}`: the cut edges are `23` and `50`. -/
def hexCut : ProperTwoEdgeCutData (ofSimpleGraph (SimpleGraph.cycleGraph 6))
    {x : Fin 6 | x.val < 3} where
  e₁ := s(2, 3)
  e₂ := s(5, 0)
  x₁ := 2
  x₂ := 0
  y₁ := 3
  y₂ := 5
  link₁ := ⟨rfl, (SimpleGraph.mem_edgeSet _).mpr (by decide)⟩
  link₂ := ⟨Sym2.eq_swap, (SimpleGraph.mem_edgeSet _).mpr (by decide)⟩
  edges_ne := by decide
  x₁_mem := by decide
  x₂_mem := by decide
  y₁_mem := ⟨Set.mem_univ _, by decide⟩
  y₂_mem := ⟨Set.mem_univ _, by decide⟩
  x_ne := by decide
  y_ne := by decide
  cut := fun e u v h hne1 hne2 => by
    obtain ⟨rfl, hm⟩ := h
    exact hex_cut_adj u v ((SimpleGraph.mem_edgeSet _).mp hm) hne1 hne2
  subset := fun _ _ => Set.mem_univ _
  finite_vertices := Set.finite_univ
  finite_edges := Set.toFinite _
  loopless := (ofSimpleGraph_simple _).toLoopless

/-- The hexagon `0,1,2,3,4,5,0` as a walk of the cycle graph on `Fin 6`. -/
def hexWalk : (SimpleGraph.cycleGraph 6).Walk 0 0 :=
  SimpleGraph.Walk.cons (by decide : (SimpleGraph.cycleGraph 6).Adj 0 1)
    (SimpleGraph.Walk.cons (by decide : (SimpleGraph.cycleGraph 6).Adj 1 2)
      (SimpleGraph.Walk.cons (by decide : (SimpleGraph.cycleGraph 6).Adj 2 3)
        (SimpleGraph.Walk.cons (by decide : (SimpleGraph.cycleGraph 6).Adj 3 4)
          (SimpleGraph.Walk.cons (by decide : (SimpleGraph.cycleGraph 6).Adj 4 5)
            (SimpleGraph.Walk.cons (by decide : (SimpleGraph.cycleGraph 6).Adj 5 0)
              SimpleGraph.Walk.nil)))))

theorem hexWalk_isCycle : hexWalk.IsCycle := by
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isTrail_def]
    decide
  · exact fun h => absurd (congrArg SimpleGraph.Walk.length h) (by decide)
  · decide

theorem hexWalk_covers : ∀ a b : Fin 6, (SimpleGraph.cycleGraph 6).Adj a b →
    s(a, b) ∈ hexWalk.edges := by
  decide

/-- The hexagon has an ecd with palette one: the single cycle `0,1,2,3,4,5,0`. -/
theorem hex_hasKECD_one : Graph.HasKECD (ofSimpleGraph (SimpleGraph.cycleGraph 6)) 1 :=
  hasKECD_ofSimpleGraph_of_cycleFamily (m := 1) (fun _ => 0) (fun _ => hexWalk)
    (fun _ => hexWalk_isCycle) (fun _ => ⟨3, rfl⟩)
    (fun e he => by
      induction e using Sym2.ind with
      | h a b =>
        exact ⟨0, hexWalk_covers a b ((SimpleGraph.mem_edgeSet _).mp he)⟩)
    (fun i j _ _ _ => Subsingleton.elim i j)

/-- The hexagon has ecd index one. -/
theorem hex_isECDIndex_one : (ofSimpleGraph (SimpleGraph.cycleGraph 6)).IsECDIndex 1 := by
  refine ⟨hex_hasKECD_one, fun l hl => ?_⟩
  rcases Nat.eq_zero_or_pos l with rfl | hpos
  · obtain ⟨D, c, -⟩ := hl
    have hL : (ofSimpleGraph (SimpleGraph.cycleGraph 6)).IsLink s(0, 1) 0 1 :=
      ⟨rfl, (SimpleGraph.mem_edgeSet _).mpr (by decide)⟩
    have hmem : s(0, 1) ∈ E(ofSimpleGraph (SimpleGraph.cycleGraph 6)) := hL.edge_mem
    obtain ⟨i, -⟩ := (D.covers _).mp hmem
    exact (c i).elim0
  · exact hpos

/-- The parity condition in `thm:two-edge-cut-decomposition` is needed: a 6-cycle has an ecd and a
proper 2-edge cut both of whose closures are triangles, which have none. -/
theorem hexagon_closures_example :
    ∃ (G : SimpleGraph (Fin 6)) (A : Set (Fin 6)) (T : ProperTwoEdgeCutData (ofSimpleGraph G) A),
      (ofSimpleGraph G).IsECDIndex 1 ∧
      ¬ Nonempty (EvenCycleDecomposition (sideClosure (ofSimpleGraph G) A T.x₁_mem T.x₂_mem)) ∧
      ¬ Nonempty (EvenCycleDecomposition
        (sideClosure (ofSimpleGraph G) (V(ofSimpleGraph G) \ A) T.y₁_mem T.y₂_mem)) := by
  refine ⟨SimpleGraph.cycleGraph 6, {x : Fin 6 | x.val < 3}, hexCut, hex_isECDIndex_one, ?_, ?_⟩
  · refine (no_ecd_of_odd_edge_card ?_).1
    rw [Nat.card_coe_set_eq, sideClosure_ncard_edges (by rw [hex_inner_left]; exact Set.toFinite _)
      hexCut.x₁_mem hexCut.x₂_mem, hex_inner_left, Set.ncard_pair (by decide)]
    decide
  · refine (no_ecd_of_odd_edge_card ?_).1
    rw [Nat.card_coe_set_eq, sideClosure_ncard_edges (by rw [hex_inner_right]; exact Set.toFinite _)
      hexCut.y₁_mem hexCut.y₂_mem, hex_inner_right, Set.ncard_pair (by decide)]
    decide

/-- Counting a predicate on `Bool`. -/
theorem ncard_setOf_bool [DecidablePred P] :
    {b : Bool | P b}.ncard = (if P false then 1 else 0) + (if P true then 1 else 0) := by
  have h : {b : Bool | P b} = ↑((Finset.univ : Finset Bool).filter P) := by
    ext b
    simp
  rw [h, Set.ncard_coe_finset, Finset.card_filter, Fintype.sum_bool, add_comm]

/-- Counting a predicate on `Fin 4`. -/
theorem ncard_setOf_fin4 (P : Fin 4 → Prop) [DecidablePred P] :
    {i : Fin 4 | P i}.ncard = (if P 0 then 1 else 0) + (if P 1 then 1 else 0) +
      (if P 2 then 1 else 0) + (if P 3 then 1 else 0) := by
  have h : {i : Fin 4 | P i} = ↑((Finset.univ : Finset (Fin 4)).filter P) := by
    ext i
    simp
  rw [h, Set.ncard_coe_finset, Finset.card_filter, Fin.sum_univ_four]

/-- The paired reductions preserve the degrees of the remaining vertices (a loop counts twice). -/
theorem FourPoleData.degree_reduced [G.Loopless] (hE : E(G).Finite) (D : FourPoleData G)
    {p q : Fin 4 × Fin 4}
    (hpq : (p, q) ∈ ({((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))} :
      Set ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)))) {x : α} (hx : x ∈ V(D.reduced p q)) :
    (D.reduced p q).degree x = G.degree x := by
  classical
  have hxX : x ∉ Set.range D.X := hx.2
  set pb : Bool → Fin 4 × Fin 4 := fun b => if b then q else p with hpb
  -- incidences and loops of the reduced graph
  have hincL : ∀ e, (D.reduced p q).Inc (Sum.inl e) x ↔ G.Inc e x ∧ ¬ D.IsHedge e := by
    intro e
    constructor
    · rintro ⟨y, h⟩
      have h' : G.IsLink e x y ∧ ¬ D.IsHedge e := h
      exact ⟨⟨y, h'.1⟩, h'.2⟩
    · rintro ⟨⟨y, h1⟩, h2⟩
      exact ⟨y, (show G.IsLink e x y ∧ ¬ D.IsHedge e from ⟨h1, h2⟩)⟩
  have hloopL : ∀ e, ¬ (D.reduced p q).IsLoopAt (Sum.inl e) x := by
    intro e h
    have h' : G.IsLink e x x ∧ ¬ D.IsHedge e := h
    exact G.not_isLoopAt e x h'.1
  have hincR : ∀ b, (D.reduced p q).Inc (Sum.inr b) x ↔
      (x = D.v (pb b).1 ∨ x = D.v (pb b).2) := by
    intro b
    constructor
    · rintro ⟨y, h⟩
      have h' : (x = D.v (pb b).1 ∧ y = D.v (pb b).2) ∨ (x = D.v (pb b).2 ∧ y = D.v (pb b).1) := h
      rcases h' with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr h1
    · rintro (h | h)
      · exact ⟨D.v (pb b).2, Or.inl ⟨h, rfl⟩⟩
      · exact ⟨D.v (pb b).1, Or.inr ⟨h, rfl⟩⟩
  have hloopR : ∀ b, (D.reduced p q).IsLoopAt (Sum.inr b) x ↔
      (x = D.v (pb b).1 ∧ x = D.v (pb b).2) := by
    intro b
    constructor
    · intro h
      have h' : (x = D.v (pb b).1 ∧ x = D.v (pb b).2) ∨ (x = D.v (pb b).2 ∧ x = D.v (pb b).1) := h
      rcases h' with h' | h'
      · exact h'
      · exact ⟨h'.2, h'.1⟩
    · rintro ⟨h1, h2⟩
      have h' : (x = D.v (pb b).1 ∧ x = D.v (pb b).2) ∨ (x = D.v (pb b).2 ∧ x = D.v (pb b).1) :=
        Or.inl ⟨h1, h2⟩
      exact h'
  -- the hedges at `x` are exactly the dangling edges `d i` with `v i = x`
  have hhedge : ∀ e, G.Inc e x → D.IsHedge e → ∃ i, e = D.d i ∧ D.v i = x := by
    intro e he hh
    rcases hh with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
    · rcases he.eq_or_eq_of_isLink (D.d_link i) with h1 | h1
      · exact ⟨i, rfl, h1.symm⟩
      · exact absurd ⟨i, h1.symm⟩ hxX
    · rcases he.eq_or_eq_of_isLink (D.k_link i j hij) with h1 | h1
      · exact absurd ⟨i, h1.symm⟩ hxX
      · exact absurd ⟨j, h1.symm⟩ hxX
  set NH : Set β := {e | G.Inc e x ∧ ¬ D.IsHedge e} with hNH
  set HI : Set β := {e | G.Inc e x ∧ D.IsHedge e} with hHI
  have hGsplit : {e | G.Inc e x} = NH ∪ HI := by
    ext e
    constructor
    · intro he
      by_cases hh : D.IsHedge e
      · exact Or.inr ⟨he, hh⟩
      · exact Or.inl ⟨he, hh⟩
    · rintro (h | h)
      · exact h.1
      · exact h.1
  have hdisjG : Disjoint NH HI := by
    rw [Set.disjoint_left]
    rintro e ⟨_, h1⟩ ⟨_, h2⟩
    exact h1 h2
  have hHI_eq : HI = D.d '' {i | D.v i = x} := by
    ext e
    constructor
    · rintro ⟨he, hh⟩
      obtain ⟨i, rfl, hi⟩ := hhedge e he hh
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨?_, Or.inl ⟨i, rfl⟩⟩
      rw [← hi]
      exact (D.d_link i).inc_left
  have hNHfin : NH.Finite := hE.subset (fun e he => he.1.edge_mem)
  have hHIfin : HI.Finite := hE.subset (fun e he => he.1.edge_mem)
  have hG : G.degree x = NH.ncard + {i : Fin 4 | D.v i = x}.ncard := by
    rw [← ncard_inc_eq_degree (G := G) x, hGsplit,
      Set.ncard_union_eq hdisjG hNHfin hHIfin, hHI_eq, Set.ncard_image_of_injective _ D.d_inj]
  -- the reduced incidences: inner edges, and the virtual edges at `x`
  set Ib : Set Bool := {b | x = D.v (pb b).1 ∨ x = D.v (pb b).2} with hIb
  set Lb : Set Bool := {b | x = D.v (pb b).1 ∧ x = D.v (pb b).2} with hLb
  have hKinc : {f : β ⊕ Bool | (D.reduced p q).Inc f x} = Sum.inl '' NH ∪ Sum.inr '' Ib := by
    ext f
    rcases f with e | b
    · constructor
      · intro h
        exact Or.inl ⟨e, (hincL e).1 h, rfl⟩
      · rintro (⟨e', he', hee⟩ | ⟨b', _, hbb⟩)
        · have hee' : e' = e := Sum.inl_injective hee
          subst hee'
          exact (hincL e').2 he'
        · cases hbb
    · constructor
      · intro h
        exact Or.inr ⟨b, (hincR b).1 h, rfl⟩
      · rintro (⟨e', _, hee⟩ | ⟨b', hb', hbb⟩)
        · cases hee
        · have hbb' : b' = b := Sum.inr_injective hbb
          subst hbb'
          exact (hincR b').2 hb'
  have hKloop : {f : β ⊕ Bool | (D.reduced p q).IsLoopAt f x} = Sum.inr '' Lb := by
    ext f
    rcases f with e | b
    · constructor
      · intro h
        exact absurd h (hloopL e)
      · rintro ⟨b', _, hbb⟩
        cases hbb
    · constructor
      · intro h
        exact ⟨b, (hloopR b).1 h, rfl⟩
      · rintro ⟨b', hb', hbb⟩
        have hbb' : b' = b := Sum.inr_injective hbb
        subst hbb'
        exact (hloopR b').2 hb'
  have hIfin : Ib.Finite := Set.toFinite Ib
  have hLfin : Lb.Finite := Set.toFinite Lb
  have hK : (D.reduced p q).degree x = NH.ncard + Ib.ncard + Lb.ncard := by
    rw [← Graph.ncard_inc_add_ncard_isLoopAt_eq_degree (D.reduced p q) x, hKinc, hKloop,
      Set.ncard_union_eq ?_ (hNHfin.image _) (hIfin.image _),
      Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective Ib Sum.inr_injective,
      Set.ncard_image_of_injective Lb Sum.inr_injective]
    rw [Set.disjoint_left]
    rintro f ⟨e, _, rfl⟩ ⟨b, _, hb⟩
    cases hb
  have hcount : Ib.ncard + Lb.ncard = {i : Fin 4 | D.v i = x}.ncard := by
    have hset : {i : Fin 4 | D.v i = x} = {i : Fin 4 | x = D.v i} := by
      ext i
      exact eq_comm
    rw [hIb, hLb, ncard_setOf_bool, ncard_setOf_bool, hset, ncard_setOf_fin4]
    rcases hpq with h | h | h <;> simp only [Set.mem_singleton_iff,
      Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      simp only [hpb, ↓reduceIte, Bool.false_eq_true] <;>
      generalize hA : (x = D.v 0) = A <;> generalize hB : (x = D.v 1) = B <;>
      generalize hC : (x = D.v 2) = C <;> generalize hD : (x = D.v 3) = Dd <;>
      by_cases hA' : A <;> by_cases hB' : B <;> by_cases hC' : C <;> by_cases hD' : Dd <;>
      simp [hA', hB', hC', hD']
  rw [hG, hK]
  omega

/-- A `K_4` in a simple 4-regular graph gives a copy of the 4-pole. -/
theorem nonempty_fourPoleData_of_K4 [G.Simple] (hE : E(G).Finite)
    (hreg : ∀ x ∈ V(G), G.degree x = 4) (X : Fin 4 → α)
    (hX : ∀ i j, i ≠ j → G.Adj (X i) (X j)) : Nonempty (FourPoleData G) := by
  classical
  have hXinj : Function.Injective X := by
    intro i j hij
    by_contra hne
    have h := hX i j hne
    rw [hij] at h
    exact G.not_adj_self (X j) h
  obtain ⟨e0, -⟩ := hX 0 1 (by decide)
  have hex : ∀ i j : Fin 4, ∃ e : β, i ≠ j → G.IsLink e (X i) (X j) := by
    intro i j
    by_cases h : i = j
    · exact ⟨e0, fun h' => absurd h h'⟩
    · obtain ⟨e, he⟩ := hX i j h
      exact ⟨e, fun _ => he⟩
  choose k hk using hex
  have hkspec : ∀ i j, i ≠ j → G.IsLink (k i j) (X i) (X j) := fun i j h => hk i j h
  have hkcomm : ∀ i j, k i j = k j i := by
    intro i j
    by_cases h : i = j
    · rw [h]
    · exact Graph.Simple.eq_of_isLink (hkspec i j h) (hkspec j i (Ne.symm h)).symm
  have hkinj : ∀ i j l m : Fin 4, i ≠ j → l ≠ m → k i j = k l m →
      (i = l ∧ j = m) ∨ (i = m ∧ j = l) := by
    intro i j l m hij hlm hkl
    have h1 := hkspec i j hij
    rw [hkl] at h1
    have h2 := hkspec l m hlm
    rcases h1.eq_and_eq_or_eq_and_eq h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl ⟨hXinj h3, hXinj h4⟩
    · exact Or.inr ⟨hXinj h3, hXinj h4⟩
  have hfour : ∀ i : Fin 4, ∃ (d : β) (v : α), G.IsLink d v (X i) ∧ v ∉ Set.range X ∧
      ∀ e y, G.IsLink e (X i) y → e = d ∨ ∃ j, j ≠ i ∧ e = k i j := by
    intro i
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨ej, hej⟩ := hX i j hj.symm
    have hXV : X i ∈ V(G) := hej.left_mem
    set S : Set β := {e | G.Inc e (X i)} with hS
    set T : Set β := {e | ∃ j', j' ≠ i ∧ e = k i j'} with hT
    have hSfin : S.Finite := hE.subset (fun e he => he.edge_mem)
    have hSn : S.ncard = 4 := by
      rw [hS, ncard_inc_eq_degree, hreg _ hXV]
    have hTS : T ⊆ S := by
      rintro e ⟨j', hj', rfl⟩
      exact ⟨X j', hkspec i j' (Ne.symm hj')⟩
    have himg : T = (fun j' => k i j') '' {j' | j' ≠ i} := by
      ext e
      constructor
      · rintro ⟨j', hj', rfl⟩
        exact ⟨j', hj', rfl⟩
      · rintro ⟨j', hj', rfl⟩
        exact ⟨j', hj', rfl⟩
    have hinj : Set.InjOn (fun j' => k i j') {j' : Fin 4 | j' ≠ i} := by
      intro a ha b hb hab
      rcases hkinj i a i b (Ne.symm ha) (Ne.symm hb) hab with ⟨_, h⟩ | ⟨h1, _⟩
      · exact h
      · exact (hb h1.symm).elim
    have hcount : ({j' : Fin 4 | j' ≠ i} : Set (Fin 4)).ncard = 3 := by
      rw [Set.ncard_eq_toFinset_card']
      fin_cases i <;> rfl
    have hTn : T.ncard = 3 := by
      rw [himg, hinj.ncard_image, hcount]
    have hdiff : (S \ T).ncard = 1 := by
      rw [Set.ncard_sdiff hTS (hSfin.subset hTS), hSn, hTn]
    obtain ⟨d, hd⟩ := Set.ncard_eq_one.mp hdiff
    have hdmem : d ∈ S \ T := by
      rw [hd]
      exact Set.mem_singleton d
    obtain ⟨hdS, hdT⟩ := hdmem
    have hdS' : G.Inc d (X i) := hdS
    obtain ⟨y, hy⟩ := hdS'
    refine ⟨d, y, hy.symm, ?_, ?_⟩
    · rintro ⟨j', rfl⟩
      by_cases hji : j' = i
      · rw [hji] at hy
        exact G.not_isLoopAt d (X i) hy
      · have hy' : G.IsLink d (X i) (X j') := hy
        have hdk : d = k i j' := Graph.Simple.eq_of_isLink hy' (hkspec i j' (Ne.symm hji))
        exact hdT ⟨j', hji, hdk⟩
    · intro e y' he
      by_cases heT : e ∈ T
      · obtain ⟨j', hj', rfl⟩ := heT
        exact Or.inr ⟨j', hj', rfl⟩
      · have heS : e ∈ S := ⟨y', he⟩
        have heD : e ∈ S \ T := ⟨heS, heT⟩
        rw [hd] at heD
        exact Or.inl heD
  choose d v hdl hvX hclos using hfour
  have hdinj : Function.Injective d := by
    intro i j hij
    by_contra hne
    have h1 := hdl i
    rw [hij] at h1
    rcases h1.eq_and_eq_or_eq_and_eq (hdl j) with ⟨_, h3⟩ | ⟨_, h4⟩
    · exact hne (hXinj h3)
    · exact hvX j ⟨i, h4⟩
  have hvne : ∀ i j, v i ≠ X j := fun i j h => hvX i ⟨j, h.symm⟩
  have hclo : ∀ i e y, G.IsLink e (X i) y → e = d i ∨ ∃ j, j ≠ i ∧ e = k i j :=
    fun i e y h => hclos i e y h
  let D : FourPoleData G :=
    { X := X
      v := v
      d := d
      k := k
      X_injective := hXinj
      d_link := hdl
      k_link := fun i j h => hkspec i j h
      k_comm := hkcomm
      v_ne_X := hvne
      closure := hclo
      d_inj := hdinj
      k_inj := hkinj }
  exact ⟨D⟩

end MECD
