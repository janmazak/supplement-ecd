module

public import MECD.CycleAppend
public import Cubic.Multigraph.Cycles.Veblen
public import MECD.SharedLemmas.SharedLemmasE5i
public import MECD.SharedLemmas.SharedLemmasE5fSimpleDegree
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Colour-pair factors for `lem:line-graphs` and `thm:exact-class1-line-graph-index`

Let `H` be a finite simple graph with a proper edge colouring `c : Sym2 V → Fin d` in which every
vertex has degree `d` (so every vertex sees every colour exactly once). The line graph
`Graph.ofSimpleGraph H.lineGraph` has vertices the edges of `H`. For a pair `q` of colours, the
line-graph edges whose endpoint colours form `q` form a subgraph in which every vertex has `0` or
`2` incident edges, and whose edges alternate between the two colours of `q`. Its edge set therefore
decomposes into even cycles (`exists_cycle_family`), and distinct cycles of one colour pair are
vertex-disjoint. The cycles of all colour pairs give the ecd (`hasKECD_of_colouredCycles`).

Everything here is stated on the simple graph `H`; the shared endpoint is in `MECD.LineGraphECD`.
-/

namespace MECD.LineGraphPairs

open Graph

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
/-- Every element of `Sym2 V` is `s(a, b)` for some `a` and `b`. -/
theorem exists_eq_mk (e : Sym2 V) : ∃ a b : V, e = s(a, b) := by
  induction e using Sym2.ind with
  | _ a b => exact ⟨a, b, rfl⟩

/-- At a vertex of degree `d`, a proper `d`-colouring of the incident edges is surjective: every
colour `j` occurs on an edge `s(u, y)`. -/
theorem exists_edge_at_colour [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] {d : ℕ}
    (c : Sym2 V → Fin d)
    (hc : ∀ (u : V) (e e' : Sym2 V), e ∈ H.edgeSet → e' ∈ H.edgeSet → u ∈ e → u ∈ e' →
      e ≠ e' → c e ≠ c e')
    (u : V) (hdeg : H.degree u = d) (j : Fin d) :
    ∃ y, H.Adj u y ∧ c s(u, y) = j := by
  classical
  let T : Finset (Sym2 V) := H.incidenceFinset u
  have hT : ∀ e ∈ T, e ∈ H.edgeSet ∧ u ∈ e := by
    intro e he
    exact SimpleGraph.mem_incidenceFinset.mp he
  have hcard : T.card = d := by
    rw [← hdeg]
    exact H.card_incidenceFinset_eq_degree u
  have hinj : Set.InjOn c (T : Set (Sym2 V)) := by
    intro e he e' he' heq
    by_contra hne
    exact hc u e e' (hT e he).1 (hT e' he').1 (hT e he).2 (hT e' he').2 hne heq
  have himage : (T.image c).card = d := by
    rw [Finset.card_image_of_injOn hinj, hcard]
  have hsurj : T.image c = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [himage]
    exact (Fintype.card_fin d).symm
  have hj : j ∈ T.image c := by
    rw [hsurj]
    exact Finset.mem_univ j
  obtain ⟨e, he, hej⟩ := Finset.mem_image.mp hj
  obtain ⟨hEe, hue⟩ := hT e he
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hue
  refine ⟨y, ?_, hej⟩
  exact (SimpleGraph.mem_edgeSet H).mp hEe

/-- Walk parity: along a walk whose edges alternate two classes of vertices, the length is even
exactly when the endpoints lie in the same class. -/
theorem even_length_iff_of_alternating {α β : Type*} {G : Graph α β} {f : α → Bool} :
    ∀ {x y : α} (p : G.Walk x y), (∀ e ∈ p.edges, ∀ a b, G.IsLink e a b → f a ≠ f b) →
      (Even p.length ↔ f x = f y) := by
  intro x y p
  induction p with
  | nil => intro _; simp
  | @cons x0 m y0 e h p ih =>
    intro hp
    have hstep : f x0 ≠ f m := hp e (by simp) x0 m h
    have ih' := ih (fun e' he' a' b' hl => hp e' (by simp [he']) a' b' hl)
    rw [Graph.Walk.length_cons, Nat.even_add_one, ih']
    revert hstep
    cases f x0 <;> cases f m <;> cases f y0 <;> simp


section Pairs

open scoped Classical

variable [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] {d : ℕ}

/-- The colour pair of a line-graph edge: the unordered pair of colours of its two endpoints. -/
noncomputable def pairOf (c : Sym2 V → Fin d) (e : Sym2 H.edgeSet) : Sym2 (Fin d) :=
  Sym2.map (fun x : H.edgeSet => c x.1) e

/-- The line-graph edges of colour pair `q`. -/
noncomputable def pairSet (c : Sym2 V → Fin d) (q : Sym2 (Fin d)) : Finset (Sym2 H.edgeSet) :=
  Finset.univ.filter (fun e => e ∈ (Graph.ofSimpleGraph H.lineGraph).edgeSet ∧ pairOf H c e = q)

/-- Two distinct edges of `H` through a common vertex get distinct colours. -/
def ProperAt (c : Sym2 V → Fin d) : Prop :=
  ∀ (u : V) (e e' : Sym2 V), e ∈ H.edgeSet → e' ∈ H.edgeSet → u ∈ e → u ∈ e' → e ≠ e' →
    c e ≠ c e'

omit [DecidableEq V] in
/-- Membership in a colour-pair set. -/
theorem mem_pairSet_iff (c : Sym2 V → Fin d) (q : Sym2 (Fin d)) (e : Sym2 H.edgeSet) :
    e ∈ pairSet H c q ↔ e ∈ (Graph.ofSimpleGraph H.lineGraph).edgeSet ∧ pairOf H c e = q := by
  simp [pairSet]

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] in
/-- Line-graph adjacency of two edges of `H`, as shared edges `s(x, y)` of the line graph. -/
theorem mem_lineEdge_iff (x y : H.edgeSet) :
    s(x, y) ∈ (Graph.ofSimpleGraph H.lineGraph).edgeSet ↔
      x ≠ y ∧ ∃ v : V, v ∈ (x : Sym2 V) ∧ v ∈ (y : Sym2 V) := by
  change s(x, y) ∈ H.lineGraph.edgeSet ↔ _
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.lineGraph_adj_iff_exists]

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] in
/-- The colour pair of a line-graph edge `s(x, y)` is the pair of the colours of `x` and `y`. -/
theorem pairOf_mk (c : Sym2 V → Fin d) (x y : H.edgeSet) :
    pairOf H c s(x, y) = s(c x.1, c y.1) := by
  rfl

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] in
/-- Every colour pair of a line-graph edge consists of the colours of its two ends, which differ. -/
theorem colour_ne_of_mem_pairSet (c : Sym2 V → Fin d) (hc : ProperAt H c) (x y : H.edgeSet)
    (hxy : s(x, y) ∈ (Graph.ofSimpleGraph H.lineGraph).edgeSet) : c x.1 ≠ c y.1 := by
  obtain ⟨hne, v, hvx, hvy⟩ := (mem_lineEdge_iff H x y).mp hxy
  exact hc v x.1 y.1 x.2 y.2 hvx hvy (fun h => hne (Subtype.ext h))


omit [Fintype V] [DecidableRel H.Adj] in
/-- Two edges of `H` through a common vertex `u`, with the same colour, are equal. -/
theorem eq_of_colour_at (c : Sym2 V → Fin d) (hc : ProperAt H c) (u : V) (z z' : H.edgeSet)
    (hz : u ∈ (z : Sym2 V)) (hz' : u ∈ (z' : Sym2 V)) (hcol : c z.1 = c z'.1) : z = z' := by
  by_contra hne
  exact hc u z.1 z'.1 z.2 z'.2 hz hz' (fun h => hne (Subtype.ext h)) hcol

omit [DecidableEq V] in
omit [Fintype V] [DecidableRel H.Adj] in
/-- An edge of `H` through `u` and `w`, with `u ≠ w`, is the edge `s(u, w)`. -/
theorem eq_mk_of_mem_mem {u w : V} (hne : u ≠ w) (z : Sym2 V) (hz : z ∈ H.edgeSet)
    (hu : u ∈ z) (hw : w ∈ z) : z = s(u, w) := by
  obtain ⟨t, rfl⟩ := Sym2.mem_iff_exists.mp hu
  rcases Sym2.mem_iff.mp hw with h | h
  · exact absurd h.symm hne
  · rw [h]

/-- The count of colour-pair-`q` line-graph edges at a line-graph vertex `x` whose colour is `i`,
when `q = s(i, j)` with `j ≠ i`: exactly the two edges from `x` to the `j`-coloured edges at its
endpoints `u` and `w`. -/
theorem incCount_pairSet_of_ne (c : Sym2 V → Fin d) (hc : ProperAt H c)
    (hdeg : ∀ u, H.degree u = d) (x : H.edgeSet) (j : Fin d) (hji : j ≠ c x.1) :
    ((pairSet H c s(c x.1, j)).filter (fun e => (Graph.ofSimpleGraph H.lineGraph).Inc e x)).card
      = 2 := by
  classical
  obtain ⟨u, w, hxuw⟩ : ∃ u w : V, x.1 = s(u, w) := by
    obtain ⟨a, b, h⟩ := exists_eq_mk x.1
    exact ⟨a, b, h⟩
  have huw : u ≠ w := by
    have hx := x.2
    rw [hxuw, SimpleGraph.mem_edgeSet] at hx
    exact hx.ne
  have hu : u ∈ x.1 := by rw [hxuw]; exact Sym2.mem_mk_left _ _
  have hw : w ∈ x.1 := by rw [hxuw]; exact Sym2.mem_mk_right _ _
  obtain ⟨yu, hyu, hcu⟩ := exists_edge_at_colour H c hc u (hdeg u) j
  obtain ⟨yw, hyw, hcw⟩ := exists_edge_at_colour H c hc w (hdeg w) j
  let Yu : H.edgeSet := ⟨s(u, yu), (SimpleGraph.mem_edgeSet H).mpr hyu⟩
  let Yw : H.edgeSet := ⟨s(w, yw), (SimpleGraph.mem_edgeSet H).mpr hyw⟩
  have hcYu : c Yu.1 = j := hcu
  have hcYw : c Yw.1 = j := hcw
  have huYu : u ∈ Yu.1 := Sym2.mem_mk_left _ _
  have hwYw : w ∈ Yw.1 := Sym2.mem_mk_left _ _
  have hxYu : x ≠ Yu := by
    intro h
    apply hji
    rw [← hcYu, h]
  have hxYw : x ≠ Yw := by
    intro h
    apply hji
    rw [← hcYw, h]
  have hne12 : s(x, Yu) ≠ s(x, Yw) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · have hwYu : w ∈ Yu.1 := by rw [h2]; exact hwYw
      have hYu : Yu.1 = x.1 := by
        rw [hxuw]
        exact eq_mk_of_mem_mem H huw Yu.1 Yu.2 huYu hwYu
      exact hxYu (Subtype.ext hYu).symm
    · exact hxYw h1
  -- the two edges
  have hmemE1 : s(x, Yu) ∈ pairSet H c s(c x.1, j) := by
    rw [mem_pairSet_iff]
    refine ⟨(mem_lineEdge_iff H x Yu).mpr ⟨hxYu, u, hu, huYu⟩, ?_⟩
    rw [pairOf_mk, hcYu]
  have hmemE2 : s(x, Yw) ∈ pairSet H c s(c x.1, j) := by
    rw [mem_pairSet_iff]
    refine ⟨(mem_lineEdge_iff H x Yw).mpr ⟨hxYw, w, hw, hwYw⟩, ?_⟩
    rw [pairOf_mk, hcYw]
  have hset : (pairSet H c s(c x.1, j)).filter (fun e => (Graph.ofSimpleGraph H.lineGraph).Inc e x) =
      {s(x, Yu), s(x, Yw)} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨he, hinc⟩
      obtain ⟨hEdge, hpq⟩ := (mem_pairSet_iff H c _ e).mp he
      obtain ⟨_, hxe⟩ := (Graph.ofSimpleGraph_inc H.lineGraph).mp hinc
      obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hxe
      rw [pairOf_mk] at hpq
      have hcz : c z.1 = j := by
        rcases Sym2.eq_iff.mp hpq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · exact absurd h1.symm hji
      obtain ⟨hxz, v, hvx, hvz⟩ := (mem_lineEdge_iff H x z).mp hEdge
      rw [hxuw, Sym2.mem_iff] at hvx
      rcases hvx with rfl | rfl
      · left
        congr 1
        exact eq_of_colour_at H c hc v z Yu hvz huYu (hcz.trans hcYu.symm)
      · right
        congr 1
        exact eq_of_colour_at H c hc v z Yw hvz hwYw (hcz.trans hcYw.symm)
    · rintro (rfl | rfl)
      · exact ⟨hmemE1, (Graph.ofSimpleGraph_inc H.lineGraph).mpr
          ⟨(mem_pairSet_iff H c _ _).mp hmemE1 |>.1, Sym2.mem_mk_left _ _⟩⟩
      · exact ⟨hmemE2, (Graph.ofSimpleGraph_inc H.lineGraph).mpr
          ⟨(mem_pairSet_iff H c _ _).mp hmemE2 |>.1, Sym2.mem_mk_left _ _⟩⟩
  rw [hset, Finset.card_pair hne12]

/-- The count of colour-pair-`q` line-graph edges at a line-graph vertex `x`: none, or two. -/
theorem incCount_pairSet (c : Sym2 V → Fin d) (hc : ProperAt H c) (hdeg : ∀ u, H.degree u = d)
    (q : Sym2 (Fin d)) (x : H.edgeSet) :
    Graph.incCount (Graph.ofSimpleGraph H.lineGraph) (pairSet H c q) x = 0 ∨
      Graph.incCount (Graph.ofSimpleGraph H.lineGraph) (pairSet H c q) x = 2 := by
  classical
  unfold Graph.incCount
  by_cases hq : c x.1 ∈ q
  · obtain ⟨j, rfl⟩ := Sym2.mem_iff_exists.mp hq
    by_cases hji : j = c x.1
    · subst hji
      left
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he hinc
      obtain ⟨he1, hpq⟩ := (mem_pairSet_iff H c _ e).mp he
      obtain ⟨a, b, rfl⟩ := exists_eq_mk e
      rw [pairOf_mk] at hpq
      have hab : c a.1 ≠ c b.1 := colour_ne_of_mem_pairSet H c hc a b he1
      rcases Sym2.eq_iff.mp hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hab (h1.trans h2.symm)
      · exact hab (h1.trans h2.symm)
    · right
      exact incCount_pairSet_of_ne H c hc hdeg x j hji
  · left
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he hinc
    obtain ⟨_, hpq⟩ := (mem_pairSet_iff H c _ e).mp he
    obtain ⟨_, hxe⟩ := (Graph.ofSimpleGraph_inc H.lineGraph).mp hinc
    apply hq
    rw [← hpq]
    exact Sym2.mem_map.mpr ⟨x, hxe, rfl⟩

/-- Two edge-disjoint cycles of one edge set `S` through a vertex `x` make at least four incidences
of `S` at `x`. -/
theorem four_le_incCount_of_two_cycles {α β : Type*} {G : Graph α β} [G.Loopless] (S : Finset β)
    (C D : Graph.Walk.Cycle (G := G)) (hC : ∀ e ∈ C.walk.edges, e ∈ S)
    (hD : ∀ e ∈ D.walk.edges, e ∈ S)
    (hdisj : ∀ e, e ∈ C.walk.edges → e ∈ D.walk.edges → False) (x : α)
    (hx : x ∈ C.walk.tails) (hy : x ∈ D.walk.tails) : 4 ≤ Graph.incCount G S x := by
  classical
  have hnl : ∀ {e : β} {x z : α}, G.IsLink e x z → x ≠ z := fun h => h.ne
  have hCcount := Graph.Walk.cycle_countP_incident hnl C x
  rw [ite_eq_left hx] at hCcount
  have hDcount := Graph.Walk.cycle_countP_incident hnl D x
  rw [ite_eq_left hy] at hDcount
  have hD' : ∀ e ∈ D.walk.edges, e ∈ S.filter (fun e => e ∉ C.walk.edges) := fun e he =>
    Finset.mem_filter.mpr ⟨hD e he, fun hc => hdisj e hc he⟩
  have h1 := Graph.incCount_eq_add_cycle C S hC x
  have h2 := Graph.incCount_eq_add_cycle D (S.filter (fun e => e ∉ C.walk.edges)) hD' x
  omega

/-- A cycle of a line-graph colour-pair family has an edge incident with each of its vertices. -/
theorem exists_incident_edge_of_tail {α β : Type*} {G : Graph α β} [G.Loopless]
    (C : Graph.Walk.Cycle (G := G)) {x : α} (hx : x ∈ C.walk.tails) :
    ∃ e ∈ C.walk.edges, G.Inc e x := by
  have hnl : ∀ {e : β} {x z : α}, G.IsLink e x z → x ≠ z := fun h => h.ne
  have hc := Graph.Walk.cycle_countP_incident hnl C x
  rw [ite_eq_left hx] at hc
  have hpos : 0 < C.walk.edges.countP (fun e => decide (G.Inc e x)) := by omega
  obtain ⟨e, he, hinc⟩ := List.countP_pos_iff.mp hpos
  exact ⟨e, he, by simpa using hinc⟩

omit [DecidableEq V] in
/-- Along a cycle of colour pair `q`, the two colours alternate, so the cycle is even. -/
theorem even_length_of_pairCycle (c : Sym2 V → Fin d) (hc : ProperAt H c)
    (q : Sym2 (Fin d)) (C : Graph.Walk.Cycle (G := Graph.ofSimpleGraph H.lineGraph))
    (hC : ∀ e ∈ C.walk.edges, e ∈ pairSet H c q) : Even C.walk.length := by
  classical
  have hlen : 0 < C.walk.edges.length := by
    rw [← Graph.Walk.length_eq_edges_length]
    exact C.nonempty
  obtain ⟨e0, he0⟩ : ∃ e0, e0 ∈ C.walk.edges :=
    List.exists_mem_of_ne_nil _ (by intro h; rw [h] at hlen; simp at hlen)
  obtain ⟨a0, b0, rfl⟩ := exists_eq_mk e0
  obtain ⟨hE0, hq0⟩ := (mem_pairSet_iff H c q _).mp (hC _ he0)
  rw [pairOf_mk] at hq0
  have hab0 : c a0.1 ≠ c b0.1 := colour_ne_of_mem_pairSet H c hc a0 b0 hE0
  let f : H.edgeSet → Bool := fun x => decide (c x.1 = c a0.1)
  have hf : ∀ e ∈ C.walk.edges, ∀ a b : H.edgeSet,
      (Graph.ofSimpleGraph H.lineGraph).IsLink e a b → f a ≠ f b := by
    intro e he a b hl
    have hl' : e = s(a, b) := hl.1
    subst hl'
    obtain ⟨_, hq⟩ := (mem_pairSet_iff H c q _).mp (hC _ he)
    rw [pairOf_mk] at hq
    rcases Sym2.eq_iff.mp (hq.trans hq0.symm) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hfa : f a = true := by simp only [f]; exact decide_eq_true h1
      have hfb : f b = false := by
        simp only [f]
        exact decide_eq_false (fun h => hab0 (h.symm.trans h2))
      rw [hfa, hfb]
      simp
    · have hfa : f a = false := by
        simp only [f]
        exact decide_eq_false (fun h => hab0 (h.symm.trans h1))
      have hfb : f b = true := by simp only [f]; exact decide_eq_true h2
      rw [hfa, hfb]
      simp
  exact (even_length_iff_of_alternating C.walk hf).mpr rfl

omit [DecidableEq V] in
/-- A line-graph edge of colour pair `q` has a non-diagonal colour pair. -/
theorem pairSet_not_isDiag (c : Sym2 V → Fin d) (hc : ProperAt H c) (q : Sym2 (Fin d))
    (e : Sym2 H.edgeSet) (he : e ∈ pairSet H c q) : ¬ q.IsDiag := by
  obtain ⟨a, b, rfl⟩ := exists_eq_mk e
  obtain ⟨hE, hq⟩ := (mem_pairSet_iff H c q _).mp he
  rw [pairOf_mk] at hq
  rw [← hq, Sym2.mk_isDiag_iff]
  exact colour_ne_of_mem_pairSet H c hc a b hE

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] in
/-- Every cycle of a line graph has an edge. -/
theorem exists_edge_of_cycle {α β : Type*} {G : Graph α β} (C : Graph.Walk.Cycle (G := G)) :
    ∃ e, e ∈ C.walk.edges := by
  have hlen : 0 < C.walk.edges.length := by
    rw [← Graph.Walk.length_eq_edges_length]
    exact C.nonempty
  exact List.exists_mem_of_ne_nil _ (by intro h; rw [h] at hlen; simp at hlen)

/-- The assembled ecd of the line graph: the cycles of every colour pair, coloured by the palette
`pc` of the complete graph on the colours (distinct pairs sharing a colour get distinct palette
values). -/
theorem hasKECD_lineGraph_of_pairs (c : Sym2 V → Fin d) (hc : ProperAt H c)
    (hdeg : ∀ u, H.degree u = d) (k : ℕ) (pc : Sym2 (Fin d) → ℕ)
    (hpcb : ∀ q : Sym2 (Fin d), ¬ q.IsDiag → pc q < k)
    (hpcp : ∀ q q' : Sym2 (Fin d), ¬ q.IsDiag → ¬ q'.IsDiag → q ≠ q' → pc q = pc q' →
      ∀ i, i ∈ q → i ∈ q' → False) :
    Graph.HasKECD (Graph.ofSimpleGraph H.lineGraph) k := by
  classical
  -- the cycle family of each colour pair
  have hfam : ∀ q : Sym2 (Fin d), ∃ L : List (Graph.Walk.Cycle (G := Graph.ofSimpleGraph H.lineGraph)),
      (∀ C ∈ L, ∀ e ∈ C.walk.edges, e ∈ pairSet H c q) ∧
      (∀ e ∈ pairSet H c q, ∃ C ∈ L, e ∈ C.walk.edges) ∧
      L.Pairwise (fun C D => ∀ e, e ∈ C.walk.edges → e ∈ D.walk.edges → False) := by
    intro q
    have hsub : ∀ e ∈ pairSet H c q, e ∈ (Graph.ofSimpleGraph H.lineGraph).edgeSet :=
      fun e he => ((mem_pairSet_iff H c q e).mp he).1
    have heven : ∀ x, Even (Graph.incCount (Graph.ofSimpleGraph H.lineGraph) (pairSet H c q) x) := by
      intro x
      rcases incCount_pairSet H c hc hdeg q x with h | h <;> rw [h] <;> simp
    exact Graph.exists_cycle_family _ hsub (fun x _ => heven x)
  choose Lq hLq1 hLq2 hLq3 using hfam
  let qs : List (Sym2 (Fin d)) := (Finset.univ : Finset (Sym2 (Fin d))).toList
  let L : List (ℕ × Graph.Walk.Cycle (G := Graph.ofSimpleGraph H.lineGraph)) :=
    qs.flatMap (fun q => (Lq q).map (fun C => (pc q, C)))
  -- membership in `L`
  have hmemL : ∀ p, p ∈ L ↔ ∃ q, q ∈ qs ∧ ∃ C ∈ Lq q, p = (pc q, C) := by
    intro p
    simp only [L, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨q, hq, C, hC, rfl⟩
      exact ⟨q, hq, C, hC, rfl⟩
    · rintro ⟨q, hq, C, hC, rfl⟩
      exact ⟨q, hq, C, hC, rfl⟩
  have hqs : ∀ q, q ∈ qs := fun q => Finset.mem_toList.mpr (Finset.mem_univ q)
  refine MECD.hasKECD_of_colouredCycles k L ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨q, _, C, hC, rfl⟩ := (hmemL p).mp hp
    obtain ⟨e, he⟩ := exists_edge_of_cycle C
    exact hpcb q (pairSet_not_isDiag H c hc q e (hLq1 q C hC e he))
  · intro p hp
    obtain ⟨q, _, C, hC, rfl⟩ := (hmemL p).mp hp
    exact even_length_of_pairCycle H c hc q C (hLq1 q C hC)
  · intro e
    constructor
    · intro he
      have he' : e ∈ pairSet H c (Sym2.map (fun x : H.edgeSet => c x.1) e) :=
        (mem_pairSet_iff H c _ e).mpr ⟨he, rfl⟩
      obtain ⟨C, hC, heC⟩ := hLq2 _ e he'
      exact ⟨(pc _, C), (hmemL _).mpr ⟨_, hqs _, C, hC, rfl⟩, heC⟩
    · rintro ⟨p, hp, heC⟩
      obtain ⟨q, _, C, hC, rfl⟩ := (hmemL p).mp hp
      exact ((mem_pairSet_iff H c q e).mp (hLq1 q C hC e heC)).1
  · -- pairwise: edges are disjoint, and same-colour cycles are vertex-disjoint
    have hnd : qs.Pairwise (· ≠ ·) := Finset.nodup_toList _
    show List.Pairwise _ (qs.flatMap (fun q => (Lq q).map (fun C => (pc q, C))))
    rw [List.pairwise_flatMap]
    refine ⟨fun q _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem (fun {C D} hC hD hCD => ⟨hCD, fun _ x hx hy => ?_⟩)
        (hLq3 q)
      have h4 := four_le_incCount_of_two_cycles (pairSet H c q) C D (hLq1 q C hC)
        (hLq1 q D hD) hCD x hx hy
      rcases incCount_pairSet H c hc hdeg q x with h | h <;> omega
    · refine List.Pairwise.imp_of_mem (fun {q q'} _ _ hne => ?_) hnd
      intro x hx y hy
      rw [List.mem_map] at hx hy
      obtain ⟨C, hC, rfl⟩ := hx
      obtain ⟨D, hD, rfl⟩ := hy
      refine ⟨fun e heC heD => ?_, fun hpc a hxC hxD => ?_⟩
      · have h1 := (mem_pairSet_iff H c q e).mp (hLq1 q C hC e heC)
        have h2 := (mem_pairSet_iff H c q' e).mp (hLq1 q' D hD e heD)
        exact hne (h1.2.symm.trans h2.2)
      · obtain ⟨e, he, hinc⟩ := exists_incident_edge_of_tail C hxC
        obtain ⟨e', he', hinc'⟩ := exists_incident_edge_of_tail D hxD
        have hmq : c a.1 ∈ q := by
          obtain ⟨_, hpq⟩ := (mem_pairSet_iff H c q e).mp (hLq1 q C hC e he)
          rw [← hpq]
          exact Sym2.mem_map.mpr ⟨a, ((Graph.ofSimpleGraph_inc H.lineGraph).mp hinc).2, rfl⟩
        have hmq' : c a.1 ∈ q' := by
          obtain ⟨_, hpq⟩ := (mem_pairSet_iff H c q' e').mp (hLq1 q' D hD e' he')
          rw [← hpq]
          exact Sym2.mem_map.mpr ⟨a, ((Graph.ofSimpleGraph_inc H.lineGraph).mp hinc').2, rfl⟩
        exact hpcp q q' (pairSet_not_isDiag H c hc q e (hLq1 q C hC e he))
          (pairSet_not_isDiag H c hc q' e' (hLq1 q' D hD e' he')) hne hpc (c a.1) hmq hmq'

end Pairs

end MECD.LineGraphPairs
