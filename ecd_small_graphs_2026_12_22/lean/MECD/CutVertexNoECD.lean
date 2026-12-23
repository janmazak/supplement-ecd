module

public import MECD.PinchedVertex
public import Cubic.Multigraph.Degree
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import MECD.SharedLemmas.SharedLemmasE5i
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Cubic.Multigraph.Simple

@[expose] public section

/-!
# Regular graphs with a cut vertex and no ecd

For every `k ≥ 3`: two copies of `K_{2k+2}` minus a perfect matching and `k - 2` copies of
`K_{2k+1}`, one edge subdivided in each, all subdivision vertices identified.
-/

namespace MECD

open Graph

/-- Parity of the edges with an end in a side `P` of a cut vertex `v`: when `P` and `Q` are closed
except at `v`, cover the vertices other than `v`, and every cycle of an ecd lies on one side, the
edges with an end in `P` are a sum of even cycle lengths, so their number is even. -/
theorem sideEdges_ncard_even_of_pure {α β : Type*} {G : Graph α β} [G.Loopless]
    (D : Graph.EvenCycleDecomposition G) {v : α} {P Q : Set α}
    (hP : ∀ x ∈ P, ∀ (e : β) (y : α), G.IsLink e x y → y ∈ P ∨ y = v)
    (hQ : ∀ x ∈ Q, ∀ (e : β) (y : α), G.IsLink e x y → y ∈ Q ∨ y = v)
    (hcov : ∀ x ∈ V(G), x ≠ v → x ∈ P ∨ x ∈ Q)
    (hQv : ∀ x ∈ Q, x ≠ v) (hPQ : ∀ x, x ∈ P → x ∈ Q → False)
    (hPfin : P.Finite) (hinc : ∀ x ∈ P, {e : β | G.Inc e x}.Finite) :
    Even (Graph.sideEdges G P).ncard := by
  classical
  have hpure : ∀ i : Fin D.count, (∀ e ∈ (D.cycles i).walk.edges, e ∈ Graph.sideEdges G P) ∨
      (∀ e ∈ (D.cycles i).walk.edges, e ∈ Graph.sideEdges G Q) :=
    fun i => Graph.closed_walk_pure hP hQ hcov (D.cycles i).walk (D.cycles i).nonempty
      (D.cycles i).simple
  have hAEfin : (Graph.sideEdges G P).Finite := Graph.sideEdges_finite hPfin hinc
  obtain ⟨SA, hSA⟩ : ∃ S : Finset (Fin D.count),
      S = Finset.univ.filter (fun i => ∀ e ∈ (D.cycles i).walk.edges, e ∈ Graph.sideEdges G P) :=
    ⟨_, rfl⟩
  have hmemSA : ∀ i, i ∈ SA ↔ ∀ e ∈ (D.cycles i).walk.edges, e ∈ Graph.sideEdges G P := by
    intro i
    rw [hSA, Finset.mem_filter]
    simp
  have hunion : hAEfin.toFinset = SA.biUnion (fun i => (D.cycles i).walk.edges.toFinset) := by
    ext e
    rw [Set.Finite.mem_toFinset, Finset.mem_biUnion]
    constructor
    · intro he
      obtain ⟨x, hx, hxi⟩ := he
      obtain ⟨i, hi⟩ := (D.covers e).mp hxi.edge_mem
      refine ⟨i, ?_, List.mem_toFinset.mpr hi⟩
      rw [hmemSA]
      rcases hpure i with hA' | hB'
      · exact hA'
      · exact (MECD.not_mem_sideEdges_both hP hPQ hQv e ⟨x, hx, hxi⟩ (hB' e hi)).elim
    · rintro ⟨i, hi, he⟩
      rw [hmemSA] at hi
      exact hi e (List.mem_toFinset.mp he)
  have hcard : hAEfin.toFinset.card = ∑ i ∈ SA, (D.cycles i).walk.length := by
    rw [hunion, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [List.toFinset_card_of_nodup (D.edge_list_nodup i)]
      exact (Graph.Walk.length_eq_edges_length _).symm
    · intro i _ j _ hij
      show Disjoint ((D.cycles i).walk.edges.toFinset) ((D.cycles j).walk.edges.toFinset)
      rw [Finset.disjoint_left]
      intro e hei hej
      exact hij (D.unique (List.mem_toFinset.mp hei) (List.mem_toFinset.mp hej))
  have hEvenSum : Even (∑ i ∈ SA, (D.cycles i).walk.length) :=
    Finset.sum_induction _ Even (fun a b ha hb => ha.add hb) ⟨0, rfl⟩ (fun i _ => D.even i)
  rw [Set.ncard_eq_toFinset_card _ hAEfin, hcard]
  exact hEvenSum

section Pinch

variable {W : Type*} [Finite W] {K : SimpleGraph W} {M : Set (Sym2 W)}

omit [Finite W] in
theorem pinch_adj_some_some (a b : W) :
    (pinch K M).Adj (some a) (some b) ↔ K.Adj a b ∧ s(a, b) ∉ M := Iff.rfl

omit [Finite W] in
theorem pinch_adj_some_none (a : W) : (pinch K M).Adj (some a) none ↔ ∃ e ∈ M, a ∈ e := Iff.rfl

omit [Finite W] in
theorem pinch_adj_none_some (a : W) : (pinch K M).Adj none (some a) ↔ ∃ e ∈ M, a ∈ e := Iff.rfl

omit [Finite W] in
theorem ne_ends_of_mem_edgeSet {e : Sym2 W} (he : e ∈ K.edgeSet) : ∃ x y, x ≠ y ∧ e = s(x, y) := by
  induction e using Sym2.ind with
  | h x y => exact ⟨x, y, K.ne_of_adj ((SimpleGraph.mem_edgeSet K).mp he), rfl⟩

/-- The vertices covered by a finite family of pairwise disjoint edges with distinct ends: each edge
contributes exactly its two ends. -/
theorem ncard_matching_cover (M : Set (Sym2 W)) (hfin : M.Finite)
    (hends : ∀ e ∈ M, ∃ x y, x ≠ y ∧ e = s(x, y))
    (hdisj : ∀ e ∈ M, ∀ f ∈ M, ∀ x : W, x ∈ e → x ∈ f → e = f) :
    {x : W | ∃ e ∈ M, x ∈ e}.ncard = 2 * M.ncard := by
  induction M, hfin using Set.Finite.induction_on with
  | empty => simp
  | @insert a s ha hs ih =>
    obtain ⟨p, q, hpq, rfl⟩ := hends _ (Set.mem_insert _ _)
    have ih' := ih (fun e he => hends e (Set.mem_insert_of_mem _ he))
      (fun e he f hf x hx1 hx2 => hdisj e (Set.mem_insert_of_mem _ he) f (Set.mem_insert_of_mem _ hf)
        x hx1 hx2)
    have hT : {x : W | ∃ e ∈ insert s(p, q) s, x ∈ e} = {p, q} ∪ {x : W | ∃ e ∈ s, x ∈ e} := by
      ext x
      simp [or_and_right, exists_or]
    have hdisj' : Disjoint ({p, q} : Set W) {x : W | ∃ e ∈ s, x ∈ e} := by
      rw [Set.disjoint_left]
      rintro x hx ⟨e, he, hxe⟩
      have hxp : x ∈ s(p, q) := by simpa using hx
      have heq := hdisj s(p, q) (Set.mem_insert _ _) e (Set.mem_insert_of_mem _ he) x hxp hxe
      exact ha (by rw [heq]; exact he)
    rw [hT, Set.ncard_union_eq hdisj', Set.ncard_insert_of_notMem ha hs, ih', Set.ncard_pair hpq]
    omega

open scoped Classical in
/-- The map sending a `K`-neighbour `b` of `a` to `none` when `s(a,b)` is subdivided, and to `some b`
otherwise. -/
noncomputable def pinchNbrMap (K : SimpleGraph W) (M : Set (Sym2 W)) (a : W) (b : K.neighborSet a) :
    (pinch K M).neighborSet (some a) :=
  if h : s(a, (b : W)) ∈ M then
    ⟨none, (SimpleGraph.mem_neighborSet _ _ _).mpr ((pinch_adj_some_none a).mpr ⟨_, h, Sym2.mem_mk_left a b⟩)⟩
  else
    ⟨some b, (SimpleGraph.mem_neighborSet _ _ _).mpr
      ((pinch_adj_some_some a b).mpr ⟨(SimpleGraph.mem_neighborSet _ _ _).mp b.2, h⟩)⟩

omit [Finite W] in
theorem pinchNbrMap_bijective (hM : IsEdgeMatching K M) (a : W) :
    Function.Bijective (pinchNbrMap K M a) := by
  classical
  constructor
  · rintro ⟨b, hb⟩ ⟨c, hc⟩ h
    by_cases hbM : s(a, b) ∈ M <;> by_cases hcM : s(a, c) ∈ M
    · have hbc := hM.2 _ hbM _ hcM a (Sym2.mem_mk_left a b) (Sym2.mem_mk_left a c)
      exact Subtype.ext (Sym2.congr_right.mp hbc)
    · simp [pinchNbrMap, hbM, hcM] at h
    · simp [pinchNbrMap, hbM, hcM] at h
    · simp [pinchNbrMap, hbM, hcM] at h
      exact Subtype.ext h
  · rintro ⟨y, hy⟩
    have hy' := (SimpleGraph.mem_neighborSet _ _ _).mp hy
    cases y with
    | none =>
      obtain ⟨e, heM, hae⟩ := (pinch_adj_some_none a).mp hy'
      obtain ⟨x, z, _, rfl⟩ := ne_ends_of_mem_edgeSet (hM.1 heM)
      have hKe := (SimpleGraph.mem_edgeSet K).mp (hM.1 heM)
      rcases Sym2.mem_iff.mp hae with h1 | h1
      · subst h1
        refine ⟨⟨z, (SimpleGraph.mem_neighborSet _ _ _).mpr hKe⟩, ?_⟩
        simp [pinchNbrMap, heM]
      · subst h1
        refine ⟨⟨x, (SimpleGraph.mem_neighborSet _ _ _).mpr hKe.symm⟩, ?_⟩
        rw [Sym2.eq_swap] at heM
        simp [pinchNbrMap, heM]
    | some c =>
      obtain ⟨hK, hnM⟩ := (pinch_adj_some_some a c).mp hy'
      refine ⟨⟨c, (SimpleGraph.mem_neighborSet _ _ _).mpr hK⟩, ?_⟩
      simp [pinchNbrMap, hnM]

theorem pinch_degree_some (hM : IsEdgeMatching K M) (a : W) :
    (ofSimpleGraph (pinch K M)).degree (some a) = (ofSimpleGraph K).degree a := by
  classical
  have : Fintype ((pinch K M).neighborSet (some a)) := Fintype.ofFinite _
  have : Fintype (K.neighborSet a) := Fintype.ofFinite _
  rw [degree_ofSimpleGraph, degree_ofSimpleGraph, ← SimpleGraph.card_neighborSet_eq_degree,
    ← SimpleGraph.card_neighborSet_eq_degree]
  exact (Fintype.card_of_bijective (pinchNbrMap_bijective hM a)).symm

theorem pinch_degree_none (hM : IsEdgeMatching K M) :
    (ofSimpleGraph (pinch K M)).degree none = 2 * M.ncard := by
  classical
  have : Fintype ((pinch K M).neighborSet none) := Fintype.ofFinite _
  have hset : (pinch K M).neighborSet none =
      (fun x : W => (some x : Option W)) '' {x : W | ∃ e ∈ M, x ∈ e} := by
    ext y
    cases y with
    | none => simp
    | some x => simp [SimpleGraph.mem_neighborSet, pinch_adj_none_some]
  rw [degree_ofSimpleGraph, ← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, hset, Set.ncard_image_of_injective _ (Option.some_injective _)]
  exact ncard_matching_cover M (Set.toFinite M)
    (fun e he => ne_ends_of_mem_edgeSet (hM.1 he)) (fun e he f hf x hx1 hx2 => hM.2 e he f hf x hx1 hx2)

omit [Finite W] in
theorem isLink_pinch_iff (e : Sym2 (Option W)) (x y : Option W) :
    (ofSimpleGraph (pinch K M)).IsLink e x y ↔ e = s(x, y) ∧ e ∈ (pinch K M).edgeSet :=
  Iff.rfl

omit [Finite W] in
theorem pinch_reach_of_K {x y : W} (h : K.Reachable x y) :
    (pinch K M).Reachable (some x) (some y) := by
  have hadj : ∀ {u v : W}, K.Adj u v → (pinch K M).Reachable (some u) (some v) := by
    intro u v huv
    by_cases hs : s(u, v) ∈ M
    · exact ((pinch_adj_some_none u).mpr ⟨s(u, v), hs, Sym2.mem_mk_left u v⟩).reachable.trans
        ((pinch_adj_none_some v).mpr ⟨s(u, v), hs, Sym2.mem_mk_right u v⟩).reachable
    · exact ((pinch_adj_some_some u v).mpr ⟨huv, hs⟩).reachable
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons huv _ ih => exact (hadj huv).trans ih

omit [Finite W] in
theorem pinch_connected (h : ∀ a, ∃ e ∈ M, ∃ b ∈ e, K.Reachable a b) :
    (ofSimpleGraph (pinch K M)).Connected := by
  rw [ofSimpleGraph_connected_iff', SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨none, fun w => ?_⟩
  cases w with
  | none => exact SimpleGraph.Reachable.refl _
  | some a =>
    obtain ⟨e, he, b, hb, hab⟩ := h a
    exact ((pinch_adj_none_some b).mpr ⟨e, he, hb⟩).reachable.trans (pinch_reach_of_K hab.symm)

omit [Finite W] in
/-- A walk of the pinched graph that avoids `none` projects to a walk of `K`. -/
theorem reach_of_walk_avoid_none {u v : Option W} (p : (ofSimpleGraph (pinch K M)).Walk u v)
    (hp : none ∉ p.vertices) : ∀ x y : W, u = some x → v = some y → K.Reachable x y := by
  induction p with
  | nil z =>
    intro x y hx hy
    have hxy : x = y := Option.some.inj (hx.symm.trans hy)
    subst hxy
    exact SimpleGraph.Reachable.refl _
  | @cons a w t e h q ih =>
    intro x y hx hy
    have hq : none ∉ q.vertices := fun h' =>
      hp (by simp only [Graph.Walk.vertices]; exact List.mem_cons_of_mem _ h')
    obtain ⟨rfl, hE⟩ := (isLink_pinch_iff _ _ _).mp h
    cases w with
    | none => exact absurd (Graph.Walk.start_mem_vertices q) hq
    | some w' =>
      subst hx
      have hadj := (pinch_adj_some_some x w').mp ((SimpleGraph.mem_edgeSet _).mp hE)
      exact hadj.1.reachable.trans (ih hq w' y rfl hy)

omit [Finite W] in
/-- Two vertices of different components of `K` are separated by `none`. -/
theorem pinch_isCutVertex {a b : W} (h : ¬ K.Reachable a b) :
    IsCutVertex (ofSimpleGraph (pinch K M)) none := by
  refine ⟨some a, some b, by simp, by simp, Option.some_ne_none a, Option.some_ne_none b,
    fun p => ?_⟩
  by_contra hn
  exact h (reach_of_walk_avoid_none p hn a b rfl rfl)

omit [Finite W] in
theorem mem_pinch_side_iff {A : Set W} {e : Sym2 (Option W)} :
    e ∈ Graph.sideEdges (ofSimpleGraph (pinch K M)) (Option.some '' A) ↔
      e ∈ (pinch K M).edgeSet ∧ ∃ a ∈ A, (some a : Option W) ∈ e := by
  constructor
  · rintro ⟨x, ⟨a, ha, rfl⟩, hinc⟩
    obtain ⟨hE, hx⟩ := (Graph.ofSimpleGraph_inc _).mp hinc
    exact ⟨hE, a, ha, hx⟩
  · rintro ⟨hE, a, ha, hx⟩
    exact ⟨some a, ⟨a, ha, rfl⟩, (Graph.ofSimpleGraph_inc _).mpr ⟨hE, hx⟩⟩

omit [Finite W] in
theorem inside_of_adj {A : Set W} (hA : ∀ a b, K.Adj a b → (a ∈ A ↔ b ∈ A)) {x y : W} (hKxy : K.Adj x y)
    {a : W} (ha : a ∈ A) (hae : a ∈ s(x, y)) : ∀ z ∈ s(x, y), z ∈ A := by
  have hxA : x ∈ A := by
    rcases Sym2.mem_iff.mp hae with h | h
    · rw [← h]; exact ha
    · exact (hA x y hKxy).mpr (by rw [← h]; exact ha)
  have hyA : y ∈ A := (hA x y hKxy).mp hxA
  intro z hz
  rcases Sym2.mem_iff.mp hz with h | h
  · rw [h]; exact hxA
  · rw [h]; exact hyA

omit [Finite W] in
theorem edge_inside_of_mem (hM : IsEdgeMatching K M) (A : Set W)
    (hA : ∀ a b, K.Adj a b → (a ∈ A ↔ b ∈ A)) {e : Sym2 W} (he : e ∈ M) {a : W} (ha : a ∈ A)
    (hae : a ∈ e) : ∀ z ∈ e, z ∈ A := by
  obtain ⟨x, y, _, rfl⟩ := ne_ends_of_mem_edgeSet (hM.1 he)
  exact inside_of_adj hA ((SimpleGraph.mem_edgeSet K).mp (hM.1 he)) ha hae

omit [Finite W] in
theorem sideEdges_pinch_eq (hM : IsEdgeMatching K M) (A : Set W)
    (hA : ∀ a b, K.Adj a b → (a ∈ A ↔ b ∈ A)) :
    Graph.sideEdges (ofSimpleGraph (pinch K M)) (Option.some '' A) =
      (Sym2.map (Option.some : W → Option W)) ''
          ({e ∈ K.edgeSet | ∀ x ∈ e, x ∈ A} \ {e ∈ M | ∀ x ∈ e, x ∈ A}) ∪
        (fun a : W => (s(none, some a) : Sym2 (Option W))) ''
          {x : W | ∃ e ∈ {e ∈ M | ∀ x ∈ e, x ∈ A}, x ∈ e} := by
  ext e
  rw [mem_pinch_side_iff, Set.mem_union]
  induction e using Sym2.ind with
  | h p q =>
  rcases p with _ | x <;> rcases q with _ | y
  · -- `none`, `none`: not an edge
    constructor
    · rintro ⟨hE, _⟩
      exact False.elim ((SimpleGraph.mem_edgeSet _).mp hE)
    · rintro (⟨g, _, hg⟩ | ⟨a, _, ha⟩)
      · induction g using Sym2.ind with
        | h x y => simp at hg
      · simp at ha
  · -- `none`, `some y`: the subdivision edges at `y`
    constructor
    · rintro ⟨hE, a, ha, hx⟩
      have hay : a = y := by
        rcases Sym2.mem_iff.mp hx with h | h
        · exact absurd h (Option.some_ne_none a)
        · exact Option.some_injective _ h
      subst hay
      obtain ⟨e, he, hae⟩ := (pinch_adj_none_some a).mp ((SimpleGraph.mem_edgeSet _).mp hE)
      right
      exact ⟨a, ⟨e, ⟨he, edge_inside_of_mem hM A hA he ha hae⟩, hae⟩, rfl⟩
    · rintro (⟨g, ⟨⟨hgK, _⟩, _⟩, hg⟩ | ⟨a, ha1, ha⟩)
      · obtain ⟨x', y', _, rfl⟩ := ne_ends_of_mem_edgeSet hgK
        simp at hg
      · obtain ⟨e', ⟨he'M, hA'⟩, hae'⟩ := ha1
        have hay : a = y := Option.some_injective _ (Sym2.congr_right.mp ha)
        subst hay
        exact ⟨(SimpleGraph.mem_edgeSet _).mpr ((pinch_adj_none_some a).mpr ⟨e', he'M, hae'⟩),
          a, hA' a hae', Sym2.mem_mk_right _ _⟩
  · -- `some x`, `none`: symmetric to the previous case
    rw [Sym2.eq_swap]
    constructor
    · rintro ⟨hE, a, ha, hx⟩
      have hax : a = x := by
        rcases Sym2.mem_iff.mp hx with h | h
        · exact absurd h (Option.some_ne_none a)
        · exact Option.some_injective _ h
      subst hax
      obtain ⟨e, he, hae⟩ := (pinch_adj_none_some a).mp ((SimpleGraph.mem_edgeSet _).mp hE)
      right
      exact ⟨a, ⟨e, ⟨he, edge_inside_of_mem hM A hA he ha hae⟩, hae⟩, rfl⟩
    · rintro (⟨g, ⟨⟨hgK, _⟩, _⟩, hg⟩ | ⟨a, ha1, ha⟩)
      · obtain ⟨x', y', _, rfl⟩ := ne_ends_of_mem_edgeSet hgK
        simp at hg
      · obtain ⟨e', ⟨he'M, hA'⟩, hae'⟩ := ha1
        have hax : a = x := Option.some_injective _ (Sym2.congr_right.mp ha)
        subst hax
        exact ⟨(SimpleGraph.mem_edgeSet _).mpr ((pinch_adj_none_some a).mpr ⟨e', he'M, hae'⟩),
          a, hA' a hae', Sym2.mem_mk_right _ _⟩
  · -- `some x`, `some y`: an edge of `K` not in `M`
    constructor
    · rintro ⟨hE, a, ha, hx⟩
      obtain ⟨hKxy, hnM⟩ := (pinch_adj_some_some x y).mp ((SimpleGraph.mem_edgeSet _).mp hE)
      have hae' : a ∈ s(x, y) := by
        rcases Sym2.mem_iff.mp hx with h | h
        · exact Sym2.mem_iff.mpr (Or.inl (Option.some_injective _ h))
        · exact Sym2.mem_iff.mpr (Or.inr (Option.some_injective _ h))
      left
      refine ⟨s(x, y), ⟨⟨(SimpleGraph.mem_edgeSet K).mpr hKxy,
        inside_of_adj hA hKxy ha hae'⟩, fun hM' => hnM hM'.1⟩, rfl⟩
    · rintro (⟨g, ⟨⟨hgK, hgA⟩, hgM⟩, hg⟩ | ⟨a, _, ha⟩)
      · obtain ⟨x', y', _, rfl⟩ := ne_ends_of_mem_edgeSet hgK
        rw [← hg]
        simp only [Sym2.map_mk]
        have hKx : K.Adj x' y' := (SimpleGraph.mem_edgeSet K).mp hgK
        refine ⟨(SimpleGraph.mem_edgeSet _).mpr ((pinch_adj_some_some x' y').mpr
          ⟨hKx, fun h => hgM ⟨h, hgA⟩⟩), x', hgA x' (Sym2.mem_mk_left _ _), Sym2.mem_mk_left _ _⟩
      · simp at ha

theorem sideEdges_pinch_ncard (hM : IsEdgeMatching K M) (A : Set W)
    (hA : ∀ a b, K.Adj a b → (a ∈ A ↔ b ∈ A)) :
    (Graph.sideEdges (ofSimpleGraph (pinch K M)) (Option.some '' A)).ncard =
      {e ∈ K.edgeSet | ∀ x ∈ e, x ∈ A}.ncard + {e ∈ M | ∀ x ∈ e, x ∈ A}.ncard := by
  rw [sideEdges_pinch_eq hM A hA]
  have hMAK : {e ∈ M | ∀ x ∈ e, x ∈ A} ⊆ {e ∈ K.edgeSet | ∀ x ∈ e, x ∈ A} :=
    fun e he => ⟨hM.1 he.1, he.2⟩
  have hinj1 : Function.Injective (Sym2.map (Option.some : W → Option W)) :=
    Sym2.map.injective (Option.some_injective _)
  have hinj2 : Function.Injective (fun a : W => (s(none, some a) : Sym2 (Option W))) := by
    intro a b h
    exact Option.some_injective _ (Sym2.congr_right.mp h)
  have hdisj : Disjoint
      ((Sym2.map (Option.some : W → Option W)) ''
        ({e ∈ K.edgeSet | ∀ x ∈ e, x ∈ A} \ {e ∈ M | ∀ x ∈ e, x ∈ A}))
      ((fun a : W => (s(none, some a) : Sym2 (Option W))) ''
        {x : W | ∃ e ∈ {e ∈ M | ∀ x ∈ e, x ∈ A}, x ∈ e}) := by
    rw [Set.disjoint_left]
    rintro f ⟨g, _, hg⟩ ⟨a, _, ha⟩
    have key : ∀ g' : Sym2 W, (s(none, some a) : Sym2 (Option W)) ≠ Sym2.map Option.some g' := by
      intro g'
      induction g' using Sym2.ind with
      | h x y => simp
    exact key g (ha.trans hg.symm)
  have h1 := Set.ncard_sdiff_add_ncard_of_subset hMAK
  have h2 : {x : W | ∃ e ∈ {e ∈ M | ∀ x ∈ e, x ∈ A}, x ∈ e}.ncard =
      2 * {e ∈ M | ∀ x ∈ e, x ∈ A}.ncard :=
    ncard_matching_cover _ (Set.toFinite _)
      (fun e he => ne_ends_of_mem_edgeSet (hM.1 he.1))
      (fun e he f hf x hx1 hx2 => hM.2 e he.1 f hf.1 x hx1 hx2)
  rw [Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ hinj1,
    Set.ncard_image_of_injective _ hinj2, h2]
  omega

/-- If a union `A` of components of `K` spans an odd number of edges after the subdivision, then the
pinched graph has no ecd, since every cycle is confined to one side of `none`. -/
theorem pinch_noECD (hM : IsEdgeMatching K M) (A : Set W) (hA : ∀ a b, K.Adj a b → (a ∈ A ↔ b ∈ A))
    (hodd : Odd ({e ∈ K.edgeSet | ∀ x ∈ e, x ∈ A}.ncard + {e ∈ M | ∀ x ∈ e, x ∈ A}.ncard)) :
    ¬ Nonempty (EvenCycleDecomposition (ofSimpleGraph (pinch K M))) := by
  rintro ⟨D⟩
  have hP : ∀ x ∈ Option.some '' A, ∀ (e : Sym2 (Option W)) (y : Option W),
      (ofSimpleGraph (pinch K M)).IsLink e x y → y ∈ Option.some '' A ∨ y = none := by
    rintro x ⟨a, ha, rfl⟩ e y hl
    obtain ⟨rfl, hE⟩ := (isLink_pinch_iff _ _ _).mp hl
    cases y with
    | none => exact Or.inr rfl
    | some b =>
      obtain ⟨hK, _⟩ := (pinch_adj_some_some a b).mp ((SimpleGraph.mem_edgeSet _).mp hE)
      exact Or.inl ⟨b, (hA a b hK).mp ha, rfl⟩
  have hQ : ∀ x ∈ Option.some '' Aᶜ, ∀ (e : Sym2 (Option W)) (y : Option W),
      (ofSimpleGraph (pinch K M)).IsLink e x y → y ∈ Option.some '' Aᶜ ∨ y = none := by
    rintro x ⟨a, ha, rfl⟩ e y hl
    obtain ⟨rfl, hE⟩ := (isLink_pinch_iff _ _ _).mp hl
    cases y with
    | none => exact Or.inr rfl
    | some b =>
      obtain ⟨hK, _⟩ := (pinch_adj_some_some a b).mp ((SimpleGraph.mem_edgeSet _).mp hE)
      exact Or.inl ⟨b, fun hbA => ha ((hA a b hK).mpr hbA), rfl⟩
  have hcov : ∀ x ∈ V(ofSimpleGraph (pinch K M)), x ≠ none →
      x ∈ Option.some '' A ∨ x ∈ Option.some '' Aᶜ := by
    rintro (_ | a) _ hne
    · exact absurd rfl hne
    · by_cases ha : a ∈ A
      · exact Or.inl ⟨a, ha, rfl⟩
      · exact Or.inr ⟨a, ha, rfl⟩
  have hQv : ∀ x ∈ Option.some '' Aᶜ, x ≠ none := by
    rintro x ⟨a, _, rfl⟩
    exact Option.some_ne_none a
  have hPQ : ∀ x, x ∈ Option.some '' A → x ∈ Option.some '' Aᶜ → False := by
    rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have : b = a := Option.some_injective _ hab
    subst this
    exact hb ha
  have : (ofSimpleGraph (pinch K M)).Loopless :=
    ⟨fun e x hl => ofSimpleGraph_not_isLoopAt (pinch K M) e x hl⟩
  have hpar := sideEdges_ncard_even_of_pure D hP hQ hcov hQv hPQ (Set.toFinite _)
    (fun x _ => Set.toFinite _)
  rw [sideEdges_pinch_ncard hM A hA] at hpar
  exact (Nat.not_even_iff_odd.mpr hodd) hpar

end Pinch

/-- `K_{2k+2}` minus a perfect matching. -/
def cocktailParty (k : ℕ) : SimpleGraph (Fin (k + 1) × Bool) where
  Adj x y := x.1 ≠ y.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- Two copies of `K_{2k+2}` minus a perfect matching and `k - 2` copies of `K_{2k+1}`. -/
def noEcdBase (k : ℕ) :
    SimpleGraph ((Fin 2 × (Fin (k + 1) × Bool)) ⊕ (Fin (k - 2) × Fin (2 * k + 1))) :=
  (copies 2 (cocktailParty k)).sum (copies (k - 2) ⊤)

/-! ### The concrete graphs `noEcdBase k` and their subdivision -/

/-- The vertex type of `noEcdBase k`. -/
abbrev NV (k : ℕ) := (Fin 2 × (Fin (k + 1) × Bool)) ⊕ (Fin (k - 2) × Fin (2 * k + 1))

/-- The component index of a vertex of `noEcdBase k`. -/
def nbComp (k : ℕ) : NV k → Fin 2 ⊕ Fin (k - 2)
  | Sum.inl x => Sum.inl x.1
  | Sum.inr x => Sum.inr x.1

/-- The subdivided edge of component `i`: an edge `{(c,0),(c,1)}` of the cocktail copy `c` or an
edge `{(j,0),(j,1)}` of the clique copy `j`. -/
def edgeOf (k : ℕ) : Fin 2 ⊕ Fin (k - 2) → Sym2 (NV k)
  | Sum.inl c => s(Sum.inl (c, (0, false)), Sum.inl (c, (1, false)))
  | Sum.inr j => s(Sum.inr (j, 0), Sum.inr (j, 1))

theorem mem_edgeOf_comp {k : ℕ} {i : Fin 2 ⊕ Fin (k - 2)} {x : NV k} (h : x ∈ edgeOf k i) :
    nbComp k x = i := by
  cases i with
  | inl c =>
    rcases Sym2.mem_iff.mp h with rfl | rfl <;> rfl
  | inr j =>
    rcases Sym2.mem_iff.mp h with rfl | rfl <;> rfl

theorem exists_mem_edgeOf (k : ℕ) (i : Fin 2 ⊕ Fin (k - 2)) : ∃ x, x ∈ edgeOf k i := by
  cases i with
  | inl c => exact ⟨_, Sym2.mem_mk_left _ _⟩
  | inr j => exact ⟨_, Sym2.mem_mk_left _ _⟩

theorem edgeOf_injective (k : ℕ) : Function.Injective (edgeOf k) := by
  intro i j h
  obtain ⟨x, hx⟩ := exists_mem_edgeOf k i
  exact (mem_edgeOf_comp hx).symm.trans (mem_edgeOf_comp (h ▸ hx))

theorem nbComp_adj {k : ℕ} {a b : NV k} (h : (noEcdBase k).Adj a b) :
    nbComp k a = nbComp k b := by
  rcases a with ⟨c, x⟩ | ⟨j, x⟩ <;> rcases b with ⟨d, y⟩ | ⟨j', y⟩
  · have h1 : c = d := (SimpleGraph.sum_adj_inl.mp h).1
    simp [nbComp, h1]
  · exact absurd h (SimpleGraph.not_adj_sum_inl_inr _ _)
  · exact absurd h.symm (SimpleGraph.not_adj_sum_inl_inr _ _)
  · have h1 : j = j' := (SimpleGraph.sum_adj_inr.mp h).1
    simp [nbComp, h1]

theorem fin_zero_ne_one (n : ℕ) [NeZero n] (h : 1 < n) : (0 : Fin n) ≠ 1 := by
  intro h0
  have h1 := congrArg Fin.val h0
  rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt h] at h1
  exact Nat.zero_ne_one h1

theorem cocktail_adj_iff (k : ℕ) (x y : Fin (k + 1) × Bool) :
    (cocktailParty k).Adj x y ↔ x.1 ≠ y.1 := Iff.rfl

theorem copies_adj_iff {m : ℕ} {U : Type*} (K : SimpleGraph U) (x y : Fin m × U) :
    (copies m K).Adj x y ↔ x.1 = y.1 ∧ K.Adj x.2 y.2 := Iff.rfl

theorem edgeOf_mem_edgeSet (k : ℕ) (hk : 3 ≤ k) (i : Fin 2 ⊕ Fin (k - 2)) :
    edgeOf k i ∈ (noEcdBase k).edgeSet := by
  have hk1 : 1 < k + 1 := by omega
  have hk2 : 1 < 2 * k + 1 := by omega
  cases i with
  | inl c =>
    exact (SimpleGraph.mem_edgeSet _).mpr
      (SimpleGraph.sum_adj_inl.mpr ⟨rfl, (cocktail_adj_iff k _ _).mpr (fin_zero_ne_one _ hk1)⟩)
  | inr j =>
    exact (SimpleGraph.mem_edgeSet _).mpr
      (SimpleGraph.sum_adj_inr.mpr ⟨rfl, (SimpleGraph.top_adj _ _).mpr (fin_zero_ne_one _ hk2)⟩)

theorem edgeOf_isEdgeMatching (k : ℕ) (hk : 3 ≤ k) :
    IsEdgeMatching (noEcdBase k) (Set.range (edgeOf k)) := by
  refine ⟨?_, ?_⟩
  · rintro e ⟨i, rfl⟩
    exact edgeOf_mem_edgeSet k hk i
  · rintro e ⟨i, rfl⟩ f ⟨j, rfl⟩ x hx1 hx2
    rw [(mem_edgeOf_comp hx1).symm.trans (mem_edgeOf_comp hx2)]

theorem nbComp_eq_inl_iff {k : ℕ} {c : Fin 2} {x : NV k} :
    nbComp k x = Sum.inl c ↔ ∃ y, x = Sum.inl (c, y) := by
  rcases x with ⟨d, y⟩ | ⟨j, y⟩
  · constructor
    · intro h
      exact ⟨y, by simp only [nbComp] at h; rw [Sum.inl.inj h]⟩
    · rintro ⟨y', h⟩
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      simp [nbComp, h.1]
  · simp [nbComp]

theorem cocktail_reach (k : ℕ) (hk : 1 ≤ k) (x y : Fin (k + 1) × Bool) :
    (cocktailParty k).Reachable x y := by
  by_cases hxy : x.1 = y.1
  · have : Nontrivial (Fin (k + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨l, hl⟩ := exists_ne x.1
    have h1 : (cocktailParty k).Adj x (l, false) := (cocktail_adj_iff k _ _).mpr hl.symm
    have h2 : (cocktailParty k).Adj (l, false) y := (cocktail_adj_iff k _ _).mpr (by
      show l ≠ y.1
      rw [← hxy]
      exact hl)
    exact h1.reachable.trans h2.reachable
  · exact ((cocktail_adj_iff k _ _).mpr hxy).reachable

theorem copies_walk_reach {m : ℕ} {U : Type*} (K : SimpleGraph U) (c : Fin m) {x y : U}
    (p : K.Walk x y) : (copies m K).Reachable (c, x) (c, y) := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v w ha p ih =>
    have hadj : (copies m K).Adj (c, u) (c, v) := ⟨rfl, ha⟩
    exact hadj.reachable.trans ih

theorem noEcd_reach_rep (k : ℕ) (hk : 3 ≤ k) (x : NV k) :
    ∃ b ∈ edgeOf k (nbComp k x), (noEcdBase k).Reachable x b := by
  rcases x with ⟨c, y⟩ | ⟨j, y⟩
  · refine ⟨Sum.inl (c, (0, false)), Sym2.mem_mk_left _ _, ?_⟩
    have h := cocktail_reach k (by omega) y (0, false)
    obtain ⟨p⟩ := h
    have hc := copies_walk_reach (cocktailParty k) c p
    exact (hc.map SimpleGraph.Embedding.sumInl.toHom)
  · refine ⟨Sum.inr (j, 0), Sym2.mem_mk_left _ _, ?_⟩
    obtain ⟨p⟩ := (SimpleGraph.preconnected_top y 0 : (⊤ : SimpleGraph (Fin (2 * k + 1))).Reachable y 0)
    have hc := copies_walk_reach (⊤ : SimpleGraph (Fin (2 * k + 1))) j p
    exact (hc.map SimpleGraph.Embedding.sumInr.toHom)

open scoped Classical in
theorem cocktail_degree (k : ℕ) (v : Fin (k + 1) × Bool) : (cocktailParty k).degree v = 2 * k := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hN : (cocktailParty k).neighborFinset v =
      (Finset.univ.erase v.1) ×ˢ (Finset.univ : Finset Bool) := by
    ext w
    simp [cocktail_adj_iff, ne_comm]
  rw [hN, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, Finset.card_univ, Fintype.card_bool]
  omega

open scoped Classical in
theorem top_degree (k : ℕ) (v : Fin (2 * k + 1)) :
    (⊤ : SimpleGraph (Fin (2 * k + 1))).degree v = 2 * k := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_top,
    Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  omega

open scoped Classical in
theorem copies_degree {m : ℕ} {U : Type*} [Fintype U] (K : SimpleGraph U) [DecidableRel K.Adj]
    (c : Fin m) (v : U) :
    (copies m K).degree (c, v) = K.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hN : (copies m K).neighborFinset (c, v) =
      (K.neighborFinset v).image (fun x => (c, x)) := by
    ext ⟨d, x⟩
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, copies_adj_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨x, h2, h1, rfl⟩
    · rintro ⟨a, ha, h1, rfl⟩
      exact ⟨h1, ha⟩
  rw [hN, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]

open scoped Classical in
theorem sum_degree_inl {U W : Type*} [Fintype U] [Fintype W] (G : SimpleGraph U) [DecidableRel G.Adj]
    (H : SimpleGraph W) (u : U) : (G.sum H).degree (Sum.inl u) = G.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hN : (G.sum H).neighborFinset (Sum.inl u) =
      (G.neighborFinset u).map Function.Embedding.inl := by
    ext z
    cases z <;> simp
  rw [hN, Finset.card_map]

open scoped Classical in
theorem sum_degree_inr {U W : Type*} [Fintype U] [Fintype W] (G : SimpleGraph U)
    (H : SimpleGraph W) [DecidableRel H.Adj] (w : W) : (G.sum H).degree (Sum.inr w) = H.degree w := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hN : (G.sum H).neighborFinset (Sum.inr w) =
      (H.neighborFinset w).map Function.Embedding.inr := by
    ext z
    cases z <;> simp
  rw [hN, Finset.card_map]

open scoped Classical in
theorem noEcd_degree (k : ℕ) (x : NV k) : (noEcdBase k).degree x = 2 * k := by
  rcases x with ⟨c, y⟩ | ⟨j, y⟩
  · convert (sum_degree_inl (copies 2 (cocktailParty k)) (copies (k - 2) (⊤ : SimpleGraph (Fin (2 * k + 1))))
      (c, y)).trans ((copies_degree (cocktailParty k) c y).trans (cocktail_degree k y)) using 2
    all_goals rfl
  · convert (sum_degree_inr (copies 2 (cocktailParty k)) (copies (k - 2) (⊤ : SimpleGraph (Fin (2 * k + 1))))
      (j, y)).trans ((copies_degree (⊤ : SimpleGraph (Fin (2 * k + 1))) j y).trans (top_degree k y)) using 2
    all_goals rfl


/-- The subdivided edge of the first component: its two ends lie in the first cocktail copy. -/
theorem MA_eq (k : ℕ) :
    {e ∈ Set.range (edgeOf k) | ∀ x ∈ e, x ∈ {x : NV k | nbComp k x = Sum.inl 0}} =
      {edgeOf k (Sum.inl 0)} := by
  ext e
  constructor
  · rintro ⟨⟨i, rfl⟩, hA⟩
    obtain ⟨x, hx⟩ := exists_mem_edgeOf k i
    have hx0 : nbComp k x = Sum.inl 0 := hA x hx
    have hi : i = Sum.inl 0 := (mem_edgeOf_comp hx).symm.trans hx0
    rw [Set.mem_singleton_iff, hi]
  · rintro rfl
    exact ⟨⟨_, rfl⟩, fun x hx => mem_edgeOf_comp hx⟩

open scoped Classical in
/-- The edges of `noEcdBase k` with both ends in the first cocktail copy: the edges of the copy. -/
theorem kA_eq (k : ℕ) :
    {e ∈ (noEcdBase k).edgeSet | ∀ x ∈ e, x ∈ {x : NV k | nbComp k x = Sum.inl 0}} =
      (Sym2.map (fun c : Fin (k + 1) × Bool => (Sum.inl ((0 : Fin 2), c) : NV k))) ''
        (cocktailParty k).edgeSet := by
  ext e
  induction e using Sym2.ind with
  | h x y =>
  constructor
  · rintro ⟨hK, hA⟩
    have hx : nbComp k x = Sum.inl 0 := hA x (Sym2.mem_mk_left _ _)
    have hy : nbComp k y = Sum.inl 0 := hA y (Sym2.mem_mk_right _ _)
    obtain ⟨c, rfl⟩ := nbComp_eq_inl_iff.mp hx
    obtain ⟨d, rfl⟩ := nbComp_eq_inl_iff.mp hy
    have hadj : (noEcdBase k).Adj (Sum.inl (0, c)) (Sum.inl (0, d)) :=
      (SimpleGraph.mem_edgeSet _).mp hK
    have hcd : (cocktailParty k).Adj c d := (SimpleGraph.sum_adj_inl.mp hadj).2
    exact ⟨s(c, d), (SimpleGraph.mem_edgeSet _).mpr hcd, rfl⟩
  · rintro ⟨f, hf, hfe⟩
    induction f using Sym2.ind with
    | h c d =>
    simp only [Sym2.map_mk] at hfe
    have hcd : (cocktailParty k).Adj c d := (SimpleGraph.mem_edgeSet _).mp hf
    have hadj : (noEcdBase k).Adj (Sum.inl (0, c)) (Sum.inl (0, d)) :=
      SimpleGraph.sum_adj_inl.mpr ⟨rfl, hcd⟩
    rcases Sym2.eq_iff.mp hfe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨(SimpleGraph.mem_edgeSet _).mpr hadj, ?_⟩
      intro z hz
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> rfl
    · refine ⟨(SimpleGraph.mem_edgeSet _).mpr hadj.symm, ?_⟩
      intro z hz
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> rfl

open scoped Classical in
theorem kA_ncard (k : ℕ) :
    {e ∈ (noEcdBase k).edgeSet | ∀ x ∈ e, x ∈ {x : NV k | nbComp k x = Sum.inl 0}}.ncard =
      (cocktailParty k).edgeSet.ncard := by
  have hinj : Function.Injective
      (fun c : Fin (k + 1) × Bool => (Sum.inl ((0 : Fin 2), c) : NV k)) := by
    intro c d h
    exact (Prod.mk.inj (Sum.inl.inj h)).2
  rw [kA_eq, Set.ncard_image_of_injective _ (Sym2.map.injective hinj)]

open scoped Classical in
theorem cocktail_edges_even (k : ℕ) : Even (cocktailParty k).edgeSet.ncard := by
  have hE := (cocktailParty k).sum_degrees_eq_twice_card_edges
  simp only [cocktail_degree] at hE
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, smul_eq_mul] at hE
  exact ⟨(k + 1) * k, by nlinarith⟩

theorem card_option_NV (k : ℕ) :
    Fintype.card (Option (NV k)) = 2 * (2 * k + 2) + (k - 2) * (2 * k + 1) + 1 := by
  simp only [Fintype.card_option, NV, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  ring

theorem even_k_mul_card (k : ℕ) (hk : 3 ≤ k) : Even (k * Fintype.card (Option (NV k))) := by
  rw [card_option_NV]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
  · exact ⟨(t + 1) * (2 * (2 * (2 * t + 2) + 2) + 2 * t * (2 * (2 * t + 2) + 1) + 1), by ring⟩
  · exact ⟨(2 * t + 3) * (4 * t ^ 2 + 13 * t + 12), by ring⟩

theorem range_edgeOf_ncard (k : ℕ) (hk : 3 ≤ k) : (Set.range (edgeOf k)).ncard = k := by
  rw [Set.ncard_range_of_injective (edgeOf_injective k), Nat.card_sum]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

open scoped Classical in
theorem pinch_degree_all (k : ℕ) (hk : 3 ≤ k) (v : Option (NV k)) :
    (pinch (noEcdBase k) (Set.range (edgeOf k))).degree v = 2 * k := by
  have hM := edgeOf_isEdgeMatching k hk
  have hS := degree_ofSimpleGraph (pinch (noEcdBase k) (Set.range (edgeOf k))) v
  rw [← hS]
  cases v with
  | none => rw [pinch_degree_none hM, range_edgeOf_ncard k hk]
  | some a =>
    rw [pinch_degree_some hM a]
    have hK := degree_ofSimpleGraph (noEcdBase k) a
    rw [hK, noEcd_degree]

open scoped Classical in
theorem pinch_edges_even (k : ℕ) (hk : 3 ≤ k) :
    Even (ofSimpleGraph (pinch (noEcdBase k) (Set.range (edgeOf k)))).edgeSet.ncard := by
  show Even (pinch (noEcdBase k) (Set.range (edgeOf k))).edgeSet.ncard
  have hE := (pinch (noEcdBase k) (Set.range (edgeOf k))).sum_degrees_eq_twice_card_edges
  simp only [pinch_degree_all k hk] at hE
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hE
  have hEq : (pinch (noEcdBase k) (Set.range (edgeOf k))).edgeFinset.card =
      k * Fintype.card (Option (NV k)) := by
    linarith
  rw [hEq]
  exact even_k_mul_card k hk

/-- For every `k ≥ 3` there is a simple connected `2k`-regular graph of even size with a cut vertex
and no ecd: `noEcdBase k` with one edge of each component subdivided. -/
theorem exists_cutVertex_noECD (k : ℕ) (hk : 3 ≤ k) :
    ∃ M, IsEdgeMatching (noEcdBase k) M ∧
      let G := ofSimpleGraph (pinch (noEcdBase k) M)
      G.Connected ∧ IsCutVertex G none ∧ (∀ x ∈ V(G), G.degree x = 2 * k) ∧
        Even E(G).ncard ∧ ¬ Nonempty (EvenCycleDecomposition G) := by
  classical
  refine ⟨Set.range (edgeOf k), edgeOf_isEdgeMatching k hk, ?_⟩
  intro G
  have hconn : ∀ a : NV k, ∃ e ∈ Set.range (edgeOf k), ∃ b ∈ e, (noEcdBase k).Reachable a b := by
    intro a
    obtain ⟨b, hb, hr⟩ := noEcd_reach_rep k hk a
    exact ⟨edgeOf k (nbComp k a), ⟨nbComp k a, rfl⟩, b, hb, hr⟩
  have hcut : ¬ (noEcdBase k).Reachable (Sum.inl (0, (0, false))) (Sum.inr (⟨0, by omega⟩, 0)) := by
    unfold noEcdBase
    exact SimpleGraph.not_reachable_sum_inl_inr _ _
  have hA : ∀ a b, (noEcdBase k).Adj a b →
      (a ∈ {x : NV k | nbComp k x = Sum.inl 0} ↔ b ∈ {x : NV k | nbComp k x = Sum.inl 0}) := by
    intro a b h
    simp only [Set.mem_ofPred_eq, nbComp_adj h]
  have hodd : Odd ({e ∈ (noEcdBase k).edgeSet | ∀ x ∈ e, x ∈ {x : NV k | nbComp k x = Sum.inl 0}}.ncard +
      {e ∈ Set.range (edgeOf k) | ∀ x ∈ e, x ∈ {x : NV k | nbComp k x = Sum.inl 0}}.ncard) := by
    rw [kA_ncard, MA_eq, Set.ncard_singleton]
    exact (cocktail_edges_even k).add_one
  refine ⟨pinch_connected hconn, pinch_isCutVertex hcut, ?_, pinch_edges_even k hk, ?_⟩
  · intro x _
    exact (degree_ofSimpleGraph _ x).trans (pinch_degree_all k hk x)
  · exact pinch_noECD (edgeOf_isEdgeMatching k hk) _ hA hodd

end MECD
