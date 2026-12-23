module

public import MECD.LineGraphPairs
public import MECD.SharedLemmas.SharedLemmasE5fSimpleDegree

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Degrees of line graphs for `thm:exact-class1-line-graph-index`

For a simple graph `H`
in which every vertex has degree `k`, every vertex `x` of the shared line graph
`Graph.ofSimpleGraph H.lineGraph` (an edge `s(u, w)` of `H`) has degree `2k - 2`: its neighbours are
the other edges at `u` and the other edges at `w`, and these two sets are disjoint because a common
edge through `u` and `w` is `x` itself.
-/

namespace MECD.LineGraphCounting

open Graph

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- The degree of a line-graph vertex in the shared graph of the line graph of a `k`-regular simple
graph is `2k - 2`. -/
theorem degree_lineGraph_of_regular {k : ℕ} (hreg : ∀ u, H.degree u = k) (x : H.edgeSet) :
    (Graph.ofSimpleGraph H.lineGraph).degree x = 2 * k - 2 := by
  classical
  obtain ⟨u, w, hxuw⟩ : ∃ u w : V, x.1 = s(u, w) := by
    obtain ⟨a, b, h⟩ := MECD.LineGraphPairs.exists_eq_mk x.1
    exact ⟨a, b, h⟩
  have huw : u ≠ w := by
    have hx := x.2
    rw [hxuw, SimpleGraph.mem_edgeSet] at hx
    exact hx.ne
  have hu : u ∈ x.1 := by rw [hxuw]; exact Sym2.mem_mk_left _ _
  have hw : w ∈ x.1 := by rw [hxuw]; exact Sym2.mem_mk_right _ _
  -- the edges of `H` at `u` (resp. `w`), as elements of the edge set
  let Eu : Finset H.edgeSet := Finset.univ.filter (fun y => u ∈ (y : Sym2 V))
  let Ew : Finset H.edgeSet := Finset.univ.filter (fun y => w ∈ (y : Sym2 V))
  have hcardE : ∀ z : V, (Finset.univ.filter (fun y : H.edgeSet => z ∈ (y : Sym2 V))).card = k := by
    intro z
    have hmap : (Finset.univ.filter (fun y : H.edgeSet => z ∈ (y : Sym2 V))).map
        (Function.Embedding.subtype _) = H.incidenceFinset z := by
      ext e
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coe_subtype, SimpleGraph.mem_incidenceFinset]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.2, hy⟩
      · rintro ⟨he, hz⟩
        exact ⟨⟨e, he⟩, hz, rfl⟩
    rw [← Finset.card_map (Function.Embedding.subtype _), hmap,
      SimpleGraph.card_incidenceFinset_eq_degree, hreg z]
  have hEu : Eu.card = k := hcardE u
  have hEw : Ew.card = k := hcardE w
  have hxEu : x ∈ Eu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
  have hxEw : x ∈ Ew := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
  -- the line-graph neighbours of `x`
  let N : Finset H.edgeSet := Eu.erase x ∪ Ew.erase x
  have hdisj : Disjoint (Eu.erase x) (Ew.erase x) := by
    rw [Finset.disjoint_left]
    intro y hyu hyw
    rw [Finset.mem_erase] at hyu hyw
    apply hyu.1
    have hyu' : u ∈ (y : Sym2 V) := (Finset.mem_filter.mp hyu.2).2
    have hyw' : w ∈ (y : Sym2 V) := (Finset.mem_filter.mp hyw.2).2
    apply Subtype.ext
    rw [hxuw]
    exact MECD.LineGraphPairs.eq_mk_of_mem_mem H huw y.1 y.2 hyu' hyw'
  have hNcard : N.card = 2 * k - 2 := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hxEu,
      Finset.card_erase_of_mem hxEw, hEu, hEw]
    omega
  -- the incident line-graph edges of `x` are `s(x, y)` for `y ∈ N`
  have hset : Finset.univ.filter (fun e : Sym2 H.edgeSet => (Graph.ofSimpleGraph H.lineGraph).Inc e x)
      = N.image (fun y => s(x, y)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, N,
      Finset.mem_union, Finset.mem_erase, Finset.mem_filter]
    constructor
    · intro hinc
      obtain ⟨hEdge, hxe⟩ := (Graph.ofSimpleGraph_inc H.lineGraph).mp hinc
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe
      obtain ⟨hxy, v, hvx, hvy⟩ := (MECD.LineGraphPairs.mem_lineEdge_iff H x y).mp hEdge
      refine ⟨y, ?_, rfl⟩
      rw [hxuw, Sym2.mem_iff] at hvx
      rcases hvx with rfl | rfl
      · exact Or.inl ⟨hxy.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy⟩⟩
      · exact Or.inr ⟨hxy.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy⟩⟩
    · rintro ⟨y, hy, rfl⟩
      have hyx : x ≠ y := by
        rcases hy with ⟨h, _⟩ | ⟨h, _⟩
        · exact fun e => h e.symm
        · exact fun e => h e.symm
      refine (Graph.ofSimpleGraph_inc H.lineGraph).mpr ⟨?_, Sym2.mem_mk_left _ _⟩
      refine (MECD.LineGraphPairs.mem_lineEdge_iff H x y).mpr ⟨hyx, ?_⟩
      rcases hy with ⟨_, hyu⟩ | ⟨_, hyw⟩
      · exact ⟨u, hu, (Finset.mem_filter.mp hyu).2⟩
      · exact ⟨w, hw, (Finset.mem_filter.mp hyw).2⟩
  have hinj : Set.InjOn (fun y : H.edgeSet => s(x, y)) (N : Set H.edgeSet) := by
    intro y hy y' hy' heq
    simp only [Finset.mem_coe, N, Finset.mem_union, Finset.mem_erase] at hy hy'
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h2
    · exfalso
      rcases hy with ⟨hne, _⟩ | ⟨hne, _⟩
      · exact hne h2
      · exact hne h2
  rw [Graph.degree_eq_incidence_card, Nat.card_eq_fintype_card, Fintype.card_subtype, hset,
    Finset.card_image_of_injOn hinj, hNcard]

end MECD.LineGraphCounting
