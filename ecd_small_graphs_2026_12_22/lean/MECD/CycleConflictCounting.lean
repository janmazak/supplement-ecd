module

public import MECD.ConflictCounting
public import MECD.SparseBounds
public import Cubic.Multigraph.Cycles.Veblen

@[expose] public section

/-!
# Conflict counting for arbitrary cycle decompositions (paper `lem:conflict-counting`)

The paper states the lemma for a cycle decomposition whose cycles may have any length.
`MECD.ConflictCounting` proves it for even cycle decompositions; here evenness is dropped, with the
same proof: a vertex-critical subgraph of the conflict graph has minimum degree at least `q - 1`, and
a vertex `v` lies on exactly `d(v)/2` cycles. The file also records
`ecd(G) = min_D chi(H_D)`.
-/

namespace MECD

open Graph
open scoped Classical

variable {α β : Type*} {G : Graph α β}

/-- The conflict graph of a cycle decomposition: two distinct cycles are adjacent when they meet. -/
noncomputable def cycleConflictGraph (D : Graph.CycleDecomposition G) :
    SimpleGraph (Fin D.count) where
  Adj i j := i ≠ j ∧ ¬ Disjoint (D.cycles i).vertexSupport (D.cycles j).vertexSupport
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hd => h.2 hd.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem cycleConflictGraph_adj (D : Graph.CycleDecomposition G) (i j : Fin D.count) :
    (cycleConflictGraph D).Adj i j ↔
      i ≠ j ∧ ¬ Disjoint (D.cycles i).vertexSupport (D.cycles j).vertexSupport :=
  Iff.rfl

/-- On an even cycle decomposition this is the conflict graph used for the ecd index. -/
theorem cycleConflictGraph_toCycleDecomposition (D : Graph.EvenCycleDecomposition G) :
    cycleConflictGraph D.toCycleDecomposition = conflictGraph D := by
  rfl

/-- In a loopless graph, the two ends of an edge of a walk are distinct vertices. -/
theorem cd_link_ne [G.Loopless] {e : β} {x z : α} (h : G.IsLink e x z) : x ≠ z := by
  intro hxz
  subst hxz
  exact Graph.not_isLoopAt G e x h

/-- The degree of `v` counts the incident edge ends of the cycles through `v`: each cycle through
`v` contributes two, since a cycle of a loopless graph meets `v` in exactly two edge ends. This is
`EvenCycleDecomposition.degree_eq_sum` without evenness. -/
theorem degree_eq_sum_cycleDecomposition [G.Loopless] (D : Graph.CycleDecomposition G) (v : α) :
    G.degree v = ∑ i : Fin D.count, (if v ∈ (D.cycles i).vertexSupport then 2 else 0) := by
  have htrail : ∀ i, (D.cycles i).walk.edges.Nodup := fun i => (D.cycles i).trail
  let L : List β := (List.finRange D.count).flatMap fun i =>
    (D.cycles i).walk.edges.filter (fun e => decide (G.Inc e v))
  have hnodup : L.Nodup := by
    unfold L
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => (htrail i).filter _, ?_⟩
    apply List.Nodup.pairwise_of_forall_ne (List.nodup_finRange D.count)
    intro i _ j _ hij a ha hb
    have ha' := (List.mem_filter.mp ha).1
    have hb' := (List.mem_filter.mp hb).1
    exact hij (D.unique ha' hb')
  have hinc : ∀ e, G.Inc e v ↔ e ∈ L := by
    intro e
    unfold L
    rw [List.mem_flatMap]
    constructor
    · intro hi
      obtain ⟨i, hi'⟩ := (D.covers e).mp hi.edge_mem
      exact ⟨i, List.mem_finRange i, List.mem_filter.mpr ⟨hi', by simpa using hi⟩⟩
    · rintro ⟨i, _, hi⟩
      simpa using (List.mem_filter.mp hi).2
  have hloop : ∀ e, ¬ G.IsLoopAt e v := fun e => Graph.not_isLoopAt G e v
  rw [G.degree_eq_length_of_incident_list L hnodup hinc hloop]
  unfold L
  rw [List.length_flatMap, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [← List.countP_eq_length_filter]
  exact Graph.Walk.Cycle.countP_incident (fun {e x z} h => cd_link_ne h) (D.cycles i) v

/-- A vertex lies on exactly `d(v)/2` cycles of a cycle decomposition. -/
theorem degree_eq_two_mul_card_cycles [G.Loopless] (D : Graph.CycleDecomposition G) (v : α) :
    G.degree v =
      2 * (Finset.univ.filter fun i => v ∈ (D.cycles i).vertexSupport).card := by
  rw [degree_eq_sum_cycleDecomposition D v, Finset.card_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

/-- Membership in the vertex finset of a cycle, given by the departure vertices of its walk. -/
theorem mem_tails_toFinset_iff (C : Graph.Walk.Cycle (G := G)) (x : α) :
    x ∈ C.walk.tails.toFinset ↔ x ∈ C.vertexSupport := by
  simp [Graph.Walk.Cycle.vertexSupport_eq_tails]

/-- Cycles of a cycle decomposition through a vertex. -/
noncomputable def cdCyclesThrough (D : Graph.CycleDecomposition G) (v : α) :
    Finset (Fin D.count) :=
  Finset.univ.filter (fun i => v ∈ (D.cycles i).vertexSupport)

theorem mem_cdCyclesThrough (D : Graph.CycleDecomposition G) (i : Fin D.count) (v : α) :
    i ∈ cdCyclesThrough D v ↔ v ∈ (D.cycles i).vertexSupport := by
  unfold cdCyclesThrough
  simp

theorem card_cdCyclesThrough [G.Loopless] (D : Graph.CycleDecomposition G) (v : α) :
    (cdCyclesThrough D v).card = G.degree v / 2 := by
  unfold cdCyclesThrough
  rw [degree_eq_two_mul_card_cycles D v]
  omega

/-- The conflict degree of a cycle is at most the sum of `d(v)/2 - 1` over its vertices. -/
theorem cycleConflict_degree_le [G.Loopless] (D : Graph.CycleDecomposition G) (i : Fin D.count) :
    (Finset.univ.filter fun j => (cycleConflictGraph D).Adj i j).card ≤
      ∑ v ∈ (D.cycles i).walk.tails.toFinset, (G.degree v / 2 - 1) := by
  have hsub : Finset.univ.filter (fun j => (cycleConflictGraph D).Adj i j) ⊆
      (D.cycles i).walk.tails.toFinset.biUnion (fun v => (cdCyclesThrough D v).erase i) := by
    intro j hj
    rw [Finset.mem_filter, cycleConflictGraph_adj] at hj
    obtain ⟨v, hvi, hvj⟩ := Set.not_disjoint_iff.mp hj.2.2
    rw [Finset.mem_biUnion]
    refine ⟨v, (mem_tails_toFinset_iff (D.cycles i) v).2 hvi, ?_⟩
    rw [Finset.mem_erase]
    exact ⟨hj.2.1.symm, (mem_cdCyclesThrough D j v).2 hvj⟩
  refine (Finset.card_le_card hsub).trans ?_
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun v hv => ?_)
  have hi : i ∈ cdCyclesThrough D v := (mem_cdCyclesThrough D i v).2
    ((mem_tails_toFinset_iff (D.cycles i) v).1 hv)
  rw [Finset.card_erase_of_mem hi, card_cdCyclesThrough D v]

/-- The vertices covered by a cycle decomposition. -/
noncomputable def cdCoveredVertices (D : Graph.CycleDecomposition G) : Finset α :=
  Finset.univ.biUnion (fun i => (D.cycles i).walk.tails.toFinset)

/-- Exchange of summation: each cycle's vertex sum regrouped by vertex. -/
theorem sum_cycleVertices_cd [G.Loopless] (D : Graph.CycleDecomposition G) :
    ∑ i : Fin D.count, ∑ v ∈ (D.cycles i).walk.tails.toFinset, (G.degree v / 2 - 1) =
      ∑ v ∈ cdCoveredVertices D, (G.degree v / 2) * (G.degree v / 2 - 1) := by
  rw [Finset.sum_comm' (t' := cdCoveredVertices D) (s' := fun v => cdCyclesThrough D v)]
  · apply Finset.sum_congr rfl
    intro v _
    rw [Finset.sum_const, smul_eq_mul, card_cdCyclesThrough D v]
  · intro i v
    constructor
    · rintro ⟨_, hv⟩
      refine ⟨(mem_cdCyclesThrough D i v).2 ((mem_tails_toFinset_iff (D.cycles i) v).1 hv), ?_⟩
      unfold cdCoveredVertices
      rw [Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ _, hv⟩
    · rintro ⟨hi, _⟩
      exact ⟨Finset.mem_univ _, (mem_tails_toFinset_iff (D.cycles i) v).2
        ((mem_cdCyclesThrough D i v).1 hi)⟩

/-- The support of the sparse statistic lies in the vertices covered by the decomposition. -/
theorem sparse_support_subset_cd [G.Loopless] (D : Graph.CycleDecomposition G) :
    Function.support (fun v : α => (G.degree v / 2) * (G.degree v / 2 - 1)) ⊆
      ↑(cdCoveredVertices D) := by
  intro v hv
  rw [Finset.mem_coe]
  by_contra hnot
  apply hv
  have hcard : (cdCyclesThrough D v).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    apply hnot
    unfold cdCoveredVertices
    rw [Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ _, (mem_tails_toFinset_iff (D.cycles i) v).2
      ((mem_cdCyclesThrough D i v).1 hi)⟩
  have hdeg : G.degree v / 2 = 0 := by
    rw [← card_cdCyclesThrough D v, hcard]
  simp [hdeg]

theorem sparseStatistic_eq_sum_cd [G.Loopless] (D : Graph.CycleDecomposition G) :
    sparseStatistic G =
      ∑ v ∈ cdCoveredVertices D, (G.degree v / 2) * (G.degree v / 2 - 1) := by
  unfold sparseStatistic
  exact finsum_eq_sum_of_support_subset _ (sparse_support_subset_cd D)

/-- **Paper `lem:conflict-counting`.** For a cycle decomposition `D` with `q = chi(H_D)`, some
subgraph of `H_D` induced by a set `J` of at least `q` cycles has every degree between `q - 1` and
the sum of `d(v)/2 - 1` over the cycle; consequently `q (q - 1) ≤ S(G)`. -/
theorem cycle_conflict_counting [G.Loopless] (D : Graph.CycleDecomposition G) (q : ℕ)
    (hq : (cycleConflictGraph D).chromaticNumber = q) :
    (∃ J : Finset (Fin D.count), q ≤ J.card ∧ ∀ i ∈ J,
      q - 1 ≤ (J.filter fun j => (cycleConflictGraph D).Adj i j).card ∧
      (J.filter fun j => (cycleConflictGraph D).Adj i j).card ≤
        ∑ v ∈ (D.cycles i).walk.tails.toFinset, (G.degree v / 2 - 1)) ∧
    q * (q - 1) ≤ sparseStatistic G := by
  have hcolor : (cycleConflictGraph D).Colorable q := by
    have h := SimpleGraph.colorable_chromaticNumber_of_fintype (cycleConflictGraph D)
    rwa [hq, ENat.toNat_natCast] at h
  have hmin : ∀ m, (cycleConflictGraph D).Colorable m → q ≤ m := by
    intro m hm
    have h := hm.chromaticNumber_le
    rw [hq] at h
    exact_mod_cast h
  have hnbr : ∀ i : Fin D.count,
      ((cycleConflictGraph D).mecdNeighborFinset i).card ≤
        ∑ v ∈ (D.cycles i).walk.tails.toFinset, (G.degree v / 2 - 1) := by
    intro i
    have hset : (cycleConflictGraph D).mecdNeighborFinset i =
        Finset.univ.filter (fun j => (cycleConflictGraph D).Adj i j) := by
      ext j
      simp
    rw [hset]
    exact cycleConflict_degree_le D i
  refine ⟨?_, ?_⟩
  · obtain ⟨J, hJcard, hcritical⟩ :=
      SimpleGraph.mecd_exists_chromatic_critical_finset (cycleConflictGraph D) q hcolor hmin
    refine ⟨J, hJcard, fun i hi => ?_⟩
    have hfilt : J.filter (fun j => (cycleConflictGraph D).Adj i j) =
        (cycleConflictGraph D).mecdNeighborFinset i ∩ J := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_mecdNeighborFinset]
      exact and_comm
    refine ⟨?_, ?_⟩
    · rw [hfilt]
      exact hcritical ⟨i, Finset.mem_coe.mpr hi⟩
    · have hsub : J.filter (fun j => (cycleConflictGraph D).Adj i j) ⊆
          Finset.univ.filter (fun j => (cycleConflictGraph D).Adj i j) := by
        intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      exact (Finset.card_le_card hsub).trans (cycleConflict_degree_le D i)
  · have hchrom := SimpleGraph.mecd_chromatic_mul_pred_le_sum (cycleConflictGraph D) q hcolor hmin
    rw [sparseStatistic_eq_sum_cd D]
    exact hchrom.trans ((Finset.sum_le_sum fun i _ => hnbr i).trans (sum_cycleVertices_cd D).le)

/-- The ecd index is the least chromatic number of the conflict graph over all ecds (and `⊤` when
there is no ecd). -/
theorem ecdIndex_eq_iInf_chromaticNumber :
    G.ecdIndex = ⨅ D : Graph.EvenCycleDecomposition G, (conflictGraph D).chromaticNumber := by
  apply le_antisymm
  · refine le_iInf fun D => ?_
    unfold SimpleGraph.chromaticNumber
    refine le_iInf fun n => le_iInf fun hn => ?_
    have hn' : (conflictGraph D).Colorable n := hn
    obtain ⟨col⟩ := hn'
    exact ecdIndex_le_of_hasKECD (hasKECD_of_conflictColoring D n col)
  · unfold Graph.ecdIndex
    refine le_iInf fun k => le_iInf fun hk => ?_
    obtain ⟨D, c, hc⟩ := hk
    exact (iInf_le (fun D : Graph.EvenCycleDecomposition G => (conflictGraph D).chromaticNumber) D).trans
      (colorable_conflictGraph_of_colouring D k c hc).chromaticNumber_le

end MECD
