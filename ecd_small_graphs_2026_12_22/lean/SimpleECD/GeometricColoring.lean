module

public import SimpleECD.CycleProperties

@[expose] public section

/-! Extract the local alternating edge coloring from an even cycle decomposition. -/

namespace SimpleECD

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} [DecidableEq V]

private def positionBit (j : Nat) : Bool := decide (j % 2 = 0)

private theorem positionBit_flip_succ {j q : Nat} (h : j + 1 = q) :
    positionBit j ≠ positionBit q := by
  by_cases hq : q % 2 = 0
  · have hj : j % 2 ≠ 0 := by omega
    simp [positionBit, hq, hj]
  · have hj : j % 2 = 0 := by omega
    simp [positionBit, hq, hj]

private theorem positionBit_flip_even_wrap {j m : Nat} (h : j + 1 = 2 * m) :
    positionBit j ≠ positionBit 0 := by
  have hj : j % 2 ≠ 0 := by omega
  simp [positionBit, hj]

private abbrev edgePosition (C : Cycle G) (e : Sym2 V) : Nat := C.walk.edges.idxOf e

private theorem edgePosition_lt (C : Cycle G) (e : Sym2 V)
    (he : e ∈ C.edgeSupport) : edgePosition C e < C.walk.edges.length := by
  have hm : e ∈ C.walk.edges := by simpa [Cycle.edgeSupport] using he
  simpa [edgePosition] using List.idxOf_lt_length_iff.mpr hm

private theorem edgePosition_get (C : Cycle G) (e : Sym2 V)
    (he : e ∈ C.edgeSupport) :
    C.walk.edges[edgePosition C e]'(edgePosition_lt C e he) = e := by
  have hm : e ∈ C.walk.edges := by simpa [Cycle.edgeSupport] using he
  have hi := List.idxOf_lt_length_iff.mpr hm
  exact List.getElem_idxOf hi

private theorem edgePosition_injective (C : Cycle G) {e e' : Sym2 V}
    (he : e ∈ C.edgeSupport) (he' : e' ∈ C.edgeSupport)
    (hpos : edgePosition C e = edgePosition C e') : e = e' := by
  have hm : e ∈ C.walk.edges := by simpa [Cycle.edgeSupport] using he
  have hm' : e' ∈ C.walk.edges := by simpa [Cycle.edgeSupport] using he'
  have hidx : C.walk.edges.idxOf e = C.walk.edges.idxOf e' := hpos
  exact (List.idxOf_inj hm).mp hidx

private theorem exists_vertex_index (C : Cycle G) {v : V}
    (hv : v ∈ C.vertexSupport) :
    ∃ q < C.walk.length, C.walk.getVert q = v := by
  have hmem : v ∈ C.walk.support := by
    simpa [Cycle.vertexSupport] using hv
  obtain ⟨q, hq, hqv⟩ := List.mem_iff_getElem.mp hmem
  rw [SimpleGraph.Walk.length_support] at hq
  have hqle : q ≤ C.walk.length := by omega
  by_cases hq_lt : q < C.walk.length
  · refine ⟨q, hq_lt, ?_⟩
    rw [C.walk.getVert_eq_support_getElem hqle]
    exact hqv
  · have hqn : q = C.walk.length := by
      omega
    have hvstart : v = C.start := by
      have hqv' : C.walk.support[C.walk.length] = v := by
        simpa [hqn] using hqv
      have hlen : C.walk.length < C.walk.support.length := by
        rw [SimpleGraph.Walk.length_support]
        omega
      rw [C.walk.support_getElem_eq_getVert hlen] at hqv'
      simpa [C.walk.getVert_length] using hqv'.symm
    refine ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 3) C.isCycle.three_le_length, ?_⟩
    rw [C.walk.getVert_zero, hvstart]

private theorem incident_position_classify (C : Cycle G) {v : V}
    (hv : v ∈ C.vertexSupport) (e : Sym2 V) (he : e ∈ C.edgeSupport)
    (hve : v ∈ e) :
    ∃ q, q < C.walk.length ∧ C.walk.getVert q = v ∧
      (edgePosition C e = q ∨
        (edgePosition C e + 1 = q ∧ q ≠ 0) ∨
        (q = 0 ∧ edgePosition C e + 1 = C.walk.length)) := by
  obtain ⟨q, hq_lt, hqv⟩ := exists_vertex_index C hv
  have hj_lt := edgePosition_lt C e he
  have hj_walk : edgePosition C e < C.walk.length := by
    rw [← SimpleGraph.Walk.length_edges]
    exact hj_lt
  have hmem : v ∈ C.walk.edges[edgePosition C e]'hj_lt := by
    rw [edgePosition_get C e he]
    exact hve
  rw [SimpleGraph.Walk.getElem_edges hj_lt] at hmem
  rcases Sym2.mem_iff.mp hmem with hfirst | hsecond
  · have hqj : q = edgePosition C e := by
      apply C.isCycle.getVert_injOn'
      · simp only [Set.mem_ofPred_eq]
        omega
      · simp only [Set.mem_ofPred_eq]
        omega
      · exact hqv.trans hfirst
    exact ⟨q, hq_lt, hqv, Or.inl hqj.symm⟩
  · by_cases hj_end : edgePosition C e + 1 < C.walk.length
    · have hqj : q = edgePosition C e + 1 := by
        apply C.isCycle.getVert_injOn'
        · simp only [Set.mem_ofPred_eq]
          omega
        · simp only [Set.mem_ofPred_eq]
          omega
        · exact hqv.trans hsecond
      exact ⟨q, hq_lt, hqv, Or.inr (Or.inl ⟨hqj.symm, by omega⟩)⟩
    · have hend : edgePosition C e + 1 = C.walk.length := by omega
      have hqzero : q = 0 := by
        apply C.isCycle.getVert_injOn'
        · simp only [Set.mem_ofPred_eq]
          omega
        · simp only [Set.mem_ofPred_eq]
          have hthree := C.isCycle.three_le_length
          omega
        · have hwrap : C.walk.getVert (edgePosition C e + 1) = C.walk.getVert 0 := by
            rw [hend, C.walk.getVert_length, C.walk.getVert_zero]
          exact (hqv.trans hsecond).trans hwrap
      exact ⟨q, hq_lt, hqv, Or.inr (Or.inr ⟨hqzero, hend⟩)⟩

private theorem incident_positionBits_ne (C : Cycle G) {v : V}
    (hv : v ∈ C.vertexSupport) (e e' : Sym2 V)
    (he : e ∈ C.edgeSupport) (he' : e' ∈ C.edgeSupport)
    (hve : v ∈ e) (hve' : v ∈ e') (hne : e ≠ e')
    (heven : ∃ m, C.length = 2 * m) :
    positionBit (edgePosition C e) ≠ positionBit (edgePosition C e') := by
  obtain ⟨q, hq_lt, hqv, hpos⟩ := incident_position_classify C hv e he hve
  obtain ⟨q', hq'_lt, hq'v, hpos'⟩ := incident_position_classify C hv e' he' hve'
  have hqq' : q = q' := by
    apply C.isCycle.getVert_injOn'
    · simp only [Set.mem_ofPred_eq]
      omega
    · simp only [Set.mem_ofPred_eq]
      omega
    · exact hqv.trans hq'v.symm
  subst q'
  have hpositions_ne : edgePosition C e ≠ edgePosition C e' := by
    intro heq
    exact hne (edgePosition_injective C he he' heq)
  obtain ⟨m, hm⟩ := heven
  rcases hpos with hout | hin | hwrap
  · rcases hpos' with hout' | hin' | hwrap'
    · exact False.elim (hpositions_ne (hout.trans hout'.symm))
    · simpa [hout] using (positionBit_flip_succ hin'.1).symm
    · have hlen : edgePosition C e' + 1 = 2 * m := by
        rw [← hm]
        simpa [Cycle.length] using hwrap'.2
      simpa [hout, hwrap'.1] using (positionBit_flip_even_wrap hlen).symm
  · rcases hpos' with hout' | hin' | hwrap'
    · simpa [hout'] using positionBit_flip_succ hin.1
    · exact False.elim (hpositions_ne (by omega))
    · exact False.elim (hin.2 hwrap'.1)
  · rcases hpos' with hout' | hin' | hwrap'
    · have hlen : edgePosition C e + 1 = 2 * m := by
        rw [← hm]
        simpa [Cycle.length] using hwrap.2
      simpa [hout', hwrap.1] using positionBit_flip_even_wrap hlen
    · exact False.elim (hin'.2 hwrap.1)
    · exact False.elim (hpositions_ne (by omega))

private theorem edgeSupport_endpoint_mem_support (C : Cycle G)
    {e : Sym2 V} (he : e ∈ C.edgeSupport) {v : V} (hve : v ∈ e) :
    v ∈ C.vertexSupport := by
  have hm : e ∈ C.walk.edges := by simpa [Cycle.edgeSupport] using he
  unfold Cycle.vertexSupport
  exact List.mem_toFinset.mpr (C.walk.mem_support_of_mem_edges hm hve)

private theorem edgeSupport_subset_graphEdgeSet (C : Cycle G) :
    (C.edgeSupport : Set (Sym2 V)) ⊆ G.edgeSet := by
  intro e he
  have he' : e ∈ (C.edgeSupport : Set (Sym2 V)) := Finset.mem_coe.mpr he
  rw [C.edgeSupport_coe_eq_walk_edgeSet] at he'
  exact C.walk.toSubgraph.edgeSet_subset he'

noncomputable def cycleContainingEdge (D : CycleDecomposition G)
    (e : GraphEdge G) : Fin D.cycleCount :=
  Classical.choose (D.edge_cover e.val e.property)

theorem cycleContainingEdge_mem (D : CycleDecomposition G) (e : GraphEdge G) :
    e.val ∈ (D.cycle (cycleContainingEdge D e)).edgeSupport :=
  Classical.choose_spec (D.edge_cover e.val e.property)

noncomputable def coloringFromDecomposition {k : Nat} (D : EvenCycleDecomposition G)
    (color : Fin D.cycleCount → Fin k) : GraphEdge G → Fin k × Bool :=
  fun e =>
    (color (cycleContainingEdge D.toCycleDecomposition e),
      decide ((D.cycle (cycleContainingEdge D.toCycleDecomposition e)).walk.edges.idxOf
        e.val % 2 = 0))

private theorem cycleContainingEdge_eq_of_mem (D : CycleDecomposition G)
    (e : GraphEdge G) (i : Fin D.cycleCount)
    (hi : e.val ∈ (D.cycle i).edgeSupport) :
    cycleContainingEdge D e = i := by
  by_contra hne
  have hdis := D.edge_disjoint (cycleContainingEdge D e) i hne
  exact (Finset.disjoint_left.mp hdis (cycleContainingEdge_mem D e)) hi

theorem coloringFromDecomposition_is_local {k : Nat}
    (D : EvenCycleDecomposition G) (color : Fin D.cycleCount → Fin k)
    (hdisjoint : ∀ i j, i ≠ j → color i = color j →
      Disjoint (D.toCycleDecomposition.cycle i).vertexSupport
        (D.toCycleDecomposition.cycle j).vertexSupport) :
    LocalECDColoring G k (coloringFromDecomposition D color) := by
  classical
  let D' := D.toCycleDecomposition
  let f := coloringFromDecomposition D color
  change LocalECDColoring G k f
  constructor
  · intro v e e' hve hve' hne hsame
    let i := cycleContainingEdge D' e
    let j := cycleContainingEdge D' e'
    have hi := cycleContainingEdge_mem D' e
    have hj := cycleContainingEdge_mem D' e'
    have hsame' : color i = color j := by
      simpa [f, coloringFromDecomposition, D', i, j] using hsame
    by_cases hij : i = j
    ·
      have hj' : e'.val ∈ (D.cycle i).edgeSupport := by
        have hj'' := hj
        change e'.val ∈ (D'.cycle j).edgeSupport at hj''
        rw [← hij] at hj''
        simpa [D', i] using hj''
      have hneval : e.val ≠ e'.val := fun heq => hne (Subtype.ext heq)
      have hvi := edgeSupport_endpoint_mem_support (D.cycle i) hi hve
      have heven := D.all_even i
      have hbits := incident_positionBits_ne (D.cycle i) hvi e.val e'.val hi hj'
        hve hve' hneval heven
      change positionBit (edgePosition (D.cycle i) e.val) ≠
        positionBit (edgePosition (D.cycle j) e'.val)
      rw [← hij]
      exact hbits
    · have hverts := hdisjoint i j hij hsame'
      have hvi := edgeSupport_endpoint_mem_support (D.cycle i) hi hve
      have hvj := edgeSupport_endpoint_mem_support (D.cycle j) hj hve'
      exact False.elim ((Finset.disjoint_left.mp hverts) hvi hvj)
  · intro v e hve
    let i := cycleContainingEdge D' e
    have hi := cycleContainingEdge_mem D' e
    have hvi := edgeSupport_endpoint_mem_support (D.cycle i) hi hve
    have hcard : ((D.cycle i).incidentEdgeSupport v).card = 2 :=
      (D.cycle i).incidentEdgeSupport_card_of_mem hvi
    have hein : e.val ∈ (D.cycle i).incidentEdgeSupport v :=
      Finset.mem_filter.mpr ⟨hi, hve⟩
    obtain ⟨x, y, hxy, hset⟩ := (Finset.card_eq_two.mp hcard)
    have hexy : e.val = x ∨ e.val = y := by
      rw [hset] at hein
      simpa using hein
    rcases hexy with hx | hy
    · have hymem : y ∈ (D.cycle i).incidentEdgeSupport v := by
        rw [hset]
        simp
      have hysub : y ∈ G.edgeSet :=
        edgeSupport_subset_graphEdgeSet (D.cycle i) <| (Finset.mem_filter.mp hymem).1
      refine ⟨⟨y, hysub⟩, (Finset.mem_filter.mp hymem).2, ?_, ?_⟩
      · intro heq
        have : y = x := congrArg Subtype.val heq |>.trans hx
        exact hxy this.symm
      · have hycycle : y ∈ (D.cycle i).edgeSupport := (Finset.mem_filter.mp hymem).1
        have hcycle := cycleContainingEdge_eq_of_mem D' ⟨y, hysub⟩ i hycycle
        simp [f, coloringFromDecomposition, D', i, hcycle]
    · have hxmem : x ∈ (D.cycle i).incidentEdgeSupport v := by
        rw [hset]
        simp
      have hxsub : x ∈ G.edgeSet :=
        edgeSupport_subset_graphEdgeSet (D.cycle i) <| (Finset.mem_filter.mp hxmem).1
      refine ⟨⟨x, hxsub⟩, (Finset.mem_filter.mp hxmem).2, ?_, ?_⟩
      · intro heq
        have : x = y := congrArg Subtype.val heq |>.trans hy
        exact hxy this
      · have hxcycle : x ∈ (D.cycle i).edgeSupport := (Finset.mem_filter.mp hxmem).1
        have hcycle := cycleContainingEdge_eq_of_mem D' ⟨x, hxsub⟩ i hxcycle
        simp [f, coloringFromDecomposition, D', i, hcycle]

theorem hasKECD_implies_exists_localECDColoring {k : Nat}
    (h : HasKECD G k) :
    ∃ f : GraphEdge G → Fin k × Bool, LocalECDColoring G k f := by
  obtain ⟨D, color, hdisjoint⟩ := h
  exact ⟨coloringFromDecomposition D color,
    coloringFromDecomposition_is_local D color hdisjoint⟩

end SimpleECD
