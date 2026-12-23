module

public import MECD.CycleAppend
public import MECD.Degree
public import Cubic.Multigraph.Coloring.Konig
public import Cubic.Multigraph.Cycles.Arcs
public import Cubic.Multigraph.Cycles.Veblen

@[expose] public section

/-! Eulerian bipartite multigraphs: `ecd(B) = Δ(B)/2` (paper `lem:bipartite-ecd-index`, E5b).

Route (multigraph, digons allowed):
1. A Veblen decomposition `L0` of `B` into elementary cycles orients every edge along its
   traversal (`arcList`). Each vertex is the tail of exactly `p x` arcs and the head of `p x`
   arcs, where `2 p x = degree x`.
2. Pad with loops: `k - p x` loops at `x` make the arc multigraph `k`-regular on both sides.
3. König (`Konig.exists_properColouring_of_regular`) colours the `k`-regular bipartite
   arc graph `arcGraph` (two vertex copies, tails and heads) with `k` colours; each colour class `F j` of edges has even incidence
   counts, at most two per vertex.
4. Each `F j` decomposes into elementary cycles (Veblen again, even by bipartiteness), which
   are vertex-disjoint since a vertex has at most two `F j`-incidences.
5. The union with colours `j` is a `k`-ecd (`MECD.hasKECD_of_colouredCycles`). -/

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

namespace MECD.Bipartite

open Graph
open scoped Classical

universe u v
variable {α : Type u} {β : Type v}

/-- All arc triples `(edge, tail, head)` of a list of cycles. -/
def arcList {G : Graph α β} (L : List (Graph.Walk.Cycle (G := G))) : List (β × α × α) :=
  L.flatMap (fun C => C.walk.arcs)

theorem mem_arcList {G : Graph α β} {L : List (Graph.Walk.Cycle (G := G))} {t : β × α × α} :
    t ∈ arcList L ↔ ∃ C ∈ L, t ∈ C.walk.arcs := by
  simp [arcList]

theorem arcList_fst_nodup {G : Graph α β} {L : List (Graph.Walk.Cycle (G := G))}
    (hpair : L.Pairwise (fun C D => ∀ e, e ∈ C.walk.edges → e ∈ D.walk.edges → False)) :
    ((arcList L).map Prod.fst).Nodup := by
  have hmap : (arcList L).map Prod.fst = L.flatMap (fun C => C.walk.edges) := by
    simp only [arcList, List.map_flatMap, Graph.Walk.map_fst_arcs]
  rw [hmap, List.nodup_flatMap]
  refine ⟨fun C _ => C.trail, ?_⟩
  refine List.Pairwise.imp (fun {C D} h => ?_) hpair
  rw [Function.onFun, List.disjoint_left]
  intro e he1 he2
  exact h e he1 he2

/-- Number of arcs of one cycle departing from `x`. -/
theorem countP_tail_cycle {G : Graph α β} (C : Graph.Walk.Cycle (G := G)) (x : α) :
    C.walk.arcs.countP (fun t => decide (t.2.1 = x)) = if x ∈ C.walk.tails then 1 else 0 := by
  have h := congrArg (List.countP (fun u => decide (x = u))) (Graph.Walk.map_snd_arcs C.walk)
  rw [List.countP_map] at h
  have h' : C.walk.arcs.countP (fun t => decide (t.2.1 = x)) =
      C.walk.arcs.countP ((fun u => decide (x = u)) ∘ fun t => t.2.1) := by
    congr 1
    funext t
    simp [eq_comm]
  rw [h', h, Graph.countP_eq_ite_of_nodup C.simple x]

/-- Number of arcs of one cycle arriving at `x`. -/
theorem countP_head_cycle {G : Graph α β} (C : Graph.Walk.Cycle (G := G)) (x : α) :
    C.walk.arcs.countP (fun t => decide (t.2.2 = x)) = if x ∈ C.walk.tails then 1 else 0 := by
  have h := congrArg (List.countP (fun u => decide (x = u))) (Graph.Walk.map_thd_arcs C.walk)
  rw [List.countP_map] at h
  have h' : C.walk.arcs.countP (fun t => decide (t.2.2 = x)) =
      C.walk.arcs.countP ((fun u => decide (x = u)) ∘ fun t => t.2.2) := by
    congr 1
    funext t
    simp [eq_comm]
  rw [h', h, Graph.Walk.countP_tail_closed C.walk x, Graph.countP_eq_ite_of_nodup C.simple x]

/-- `pcount L x`: the number of cycles of `L` through `x`. -/
noncomputable def pcount {G : Graph α β} (L : List (Graph.Walk.Cycle (G := G))) (x : α) : ℕ :=
  (L.map fun C => if x ∈ C.walk.tails then 1 else 0).sum

theorem countP_arcList_tail {G : Graph α β} (x : α) :
    ∀ L : List (Graph.Walk.Cycle (G := G)),
      (arcList L).countP (fun t => decide (t.2.1 = x)) = pcount L x
  | [] => rfl
  | C :: L => by
    have ih := countP_arcList_tail x L
    simp only [arcList, List.flatMap_cons, List.countP_append, pcount, List.map_cons,
      List.sum_cons, countP_tail_cycle] at ih ⊢
    rw [ih]

theorem countP_arcList_head {G : Graph α β} (x : α) :
    ∀ L : List (Graph.Walk.Cycle (G := G)),
      (arcList L).countP (fun t => decide (t.2.2 = x)) = pcount L x
  | [] => rfl
  | C :: L => by
    have ih := countP_arcList_head x L
    simp only [arcList, List.flatMap_cons, List.countP_append, pcount, List.map_cons,
      List.sum_cons, countP_head_cycle] at ih ⊢
    rw [ih]

/-! ### The arc multigraph and its loops -/

/-- Vertices occurring as ends of arcs. -/
noncomputable def arcVertices {G : Graph α β} (L : List (Graph.Walk.Cycle (G := G))) : Finset α :=
  ((arcList L).map (fun t => t.2.1)).toFinset ∪ ((arcList L).map (fun t => t.2.2)).toFinset

/-- Loops `(x, j)`, `j < k - p x`, at the arc vertices. -/
noncomputable def loopSet {G : Graph α β} (L : List (Graph.Walk.Cycle (G := G))) (k : ℕ) :
    Finset (α × ℕ) :=
  (arcVertices L ×ˢ Finset.range k).filter (fun q => q.2 < k - pcount L q.1)

theorem card_loopSet_filter {G : Graph α β} (L : List (Graph.Walk.Cycle (G := G))) (k : ℕ)
    {x : α} (hx : x ∈ arcVertices L) (hp : pcount L x ≤ k) :
    ((loopSet L k).filter (fun q => q.1 = x)).card = k - pcount L x := by
  have h : (loopSet L k).filter (fun q => q.1 = x) =
      (Finset.range (k - pcount L x)).image (fun j => (x, j)) := by
    ext ⟨y, j⟩
    simp only [loopSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hy, hj⟩, hjl⟩, rfl⟩
      exact ⟨j, hjl, rfl, rfl⟩
    · rintro ⟨i, hi, rfl, rfl⟩
      exact ⟨⟨⟨hx, by omega⟩, by omega⟩, rfl⟩
  rw [h, Finset.card_image_of_injective _ (fun a b hab => by simpa using hab), Finset.card_range]

/-- The arcs departing from `x`: their number is `pcount L x`. -/
theorem card_arcs_tail {G : Graph α β} (L : List (Graph.Walk.Cycle (G := G)))
    (hnd : (arcList L).Nodup) (x : α) :
    ((arcList L).toFinset.filter (fun t => t.2.1 = x)).card = pcount L x := by
  rw [card_toFinset_filter_eq_countP hnd (fun t => t.2.1 = x), ← countP_arcList_tail x L]

theorem card_arcs_head {G : Graph α β} (L : List (Graph.Walk.Cycle (G := G)))
    (hnd : (arcList L).Nodup) (x : α) :
    ((arcList L).toFinset.filter (fun t => t.2.2 = x)).card = pcount L x := by
  rw [card_toFinset_filter_eq_countP hnd (fun t => t.2.2 = x), ← countP_arcList_head x L]

/-! ### The regular arc multigraph -/

/-- Edges of the arc multigraph: an arc `(edge, tail, head)` or a loop `(vertex, index)`. -/
abbrev ArcEdge (α β : Type*) := (β × α × α) ⊕ (α × ℕ)

/-- Left (departure) end of an arc-multigraph edge. -/
def arcL {α β : Type*} : ArcEdge α β → α
  | .inl t => t.2.1
  | .inr q => q.1

/-- Right (arrival) end of an arc-multigraph edge; loops have equal ends. -/
def arcR {α β : Type*} : ArcEdge α β → α
  | .inl t => t.2.2
  | .inr q => q.1

/-- The arc multigraph: all arcs of `L`, together with the loops padding each vertex to `k`. -/
noncomputable def arcSet {G : Graph α β} (L : List (Graph.Walk.Cycle (G := G))) (k : ℕ) :
    Finset (ArcEdge α β) :=
  ((arcList L).toFinset.image Sum.inl) ∪ ((loopSet L k).image Sum.inr)

theorem mem_arcSet_filter_inl {G : Graph α β} (L : List (Graph.Walk.Cycle (G := G))) (k : ℕ)
    (x : α) (t : β × α × α) :
    (Sum.inl t : ArcEdge α β) ∈ (arcSet L k).filter (fun f => arcL f = x) ↔
      t ∈ arcList L ∧ t.2.1 = x := by
  unfold arcSet
  rw [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨h | h, hx⟩
    · obtain ⟨a, ha, hat⟩ := h
      rw [Sum.inl.injEq] at hat
      subst hat
      exact ⟨List.mem_toFinset.mp ha, hx⟩
    · obtain ⟨a, _, hat⟩ := h
      exact (Sum.inr_ne_inl hat).elim
  · rintro ⟨h1, hx⟩
    exact ⟨Or.inl ⟨t, List.mem_toFinset.mpr h1, rfl⟩, hx⟩

theorem mem_arcSet_filter_inr {G : Graph α β} (L : List (Graph.Walk.Cycle (G := G))) (k : ℕ)
    (x : α) (q : α × ℕ) :
    (Sum.inr q : ArcEdge α β) ∈ (arcSet L k).filter (fun f => arcL f = x) ↔
      q ∈ loopSet L k ∧ q.1 = x := by
  unfold arcSet
  rw [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨h | h, hx⟩
    · obtain ⟨a, _, hat⟩ := h
      exact (Sum.inl_ne_inr hat).elim
    · obtain ⟨a, ha, hat⟩ := h
      rw [Sum.inr.injEq] at hat
      subst hat
      exact ⟨ha, hx⟩
  · rintro ⟨h1, hx⟩
    exact ⟨Or.inr ⟨q, h1, rfl⟩, hx⟩

theorem card_arcSet_filter_left {G : Graph α β} (L : List (Graph.Walk.Cycle (G := G)))
    (hnd : (arcList L).Nodup) (k : ℕ) (hp : ∀ x, pcount L x ≤ k) {x : α}
    (hx : x ∈ arcVertices L) :
    ((arcSet L k).filter (fun f => arcL f = x)).card = k := by
  have hsplit : (arcSet L k).filter (fun f => arcL f = x) =
      ((arcList L).toFinset.filter (fun t => t.2.1 = x)).image Sum.inl ∪
        ((loopSet L k).filter (fun q => q.1 = x)).image Sum.inr := by
    ext f
    rcases f with t | q
    · rw [mem_arcSet_filter_inl, Finset.mem_union, Finset.mem_image, Finset.mem_image]
      constructor
      · rintro ⟨h1, hx'⟩
        exact Or.inl ⟨t, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h1, hx'⟩, rfl⟩
      · rintro (⟨a, ha, hat⟩ | ⟨a, _, hat⟩)
        · rw [Sum.inl.injEq] at hat
          subst hat
          exact ⟨List.mem_toFinset.mp (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩
        · exact (Sum.inr_ne_inl hat).elim
    · rw [mem_arcSet_filter_inr, Finset.mem_union, Finset.mem_image, Finset.mem_image]
      constructor
      · rintro ⟨h1, hx'⟩
        exact Or.inr ⟨q, Finset.mem_filter.mpr ⟨h1, hx'⟩, rfl⟩
      · rintro (⟨a, _, hat⟩ | ⟨a, ha, hat⟩)
        · exact (Sum.inl_ne_inr hat).elim
        · rw [Sum.inr.injEq] at hat
          subst hat
          exact Finset.mem_filter.mp ha
  have hdisj : Disjoint (((arcList L).toFinset.filter (fun t => t.2.1 = x)).image Sum.inl)
      (((loopSet L k).filter (fun q => q.1 = x)).image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hf1
    obtain ⟨q, _, h⟩ := Finset.mem_image.mp hf2
    exact Sum.inr_ne_inl h
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective, card_arcs_tail L hnd x,
    card_loopSet_filter L k hx (hp x)]
  have := hp x
  omega

theorem mem_arcSet_filter_inl_R {G : Graph α β} (L : List (Graph.Walk.Cycle (G := G))) (k : ℕ)
    (x : α) (t : β × α × α) :
    (Sum.inl t : ArcEdge α β) ∈ (arcSet L k).filter (fun f => arcR f = x) ↔
      t ∈ arcList L ∧ t.2.2 = x := by
  unfold arcSet
  rw [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨h | h, hx⟩
    · obtain ⟨a, ha, hat⟩ := h
      rw [Sum.inl.injEq] at hat
      subst hat
      exact ⟨List.mem_toFinset.mp ha, hx⟩
    · obtain ⟨a, _, hat⟩ := h
      exact (Sum.inr_ne_inl hat).elim
  · rintro ⟨h1, hx⟩
    exact ⟨Or.inl ⟨t, List.mem_toFinset.mpr h1, rfl⟩, hx⟩

theorem mem_arcSet_filter_inr_R {G : Graph α β} (L : List (Graph.Walk.Cycle (G := G))) (k : ℕ)
    (x : α) (q : α × ℕ) :
    (Sum.inr q : ArcEdge α β) ∈ (arcSet L k).filter (fun f => arcR f = x) ↔
      q ∈ loopSet L k ∧ q.1 = x := by
  unfold arcSet
  rw [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨h | h, hx⟩
    · obtain ⟨a, _, hat⟩ := h
      exact (Sum.inl_ne_inr hat).elim
    · obtain ⟨a, ha, hat⟩ := h
      rw [Sum.inr.injEq] at hat
      subst hat
      exact ⟨ha, hx⟩
  · rintro ⟨h1, hx⟩
    exact ⟨Or.inr ⟨q, h1, rfl⟩, hx⟩

theorem card_arcSet_filter_right {G : Graph α β}
    (L : List (Graph.Walk.Cycle (G := G))) (hnd : (arcList L).Nodup) (k : ℕ)
    (hp : ∀ x, pcount L x ≤ k) {x : α} (hx : x ∈ arcVertices L) :
    ((arcSet L k).filter (fun f => arcR f = x)).card = k := by
  have hsplit : (arcSet L k).filter (fun f => arcR f = x) =
      ((arcList L).toFinset.filter (fun t => t.2.2 = x)).image Sum.inl ∪
        ((loopSet L k).filter (fun q => q.1 = x)).image Sum.inr := by
    ext f
    rcases f with t | q
    · rw [mem_arcSet_filter_inl_R, Finset.mem_union, Finset.mem_image, Finset.mem_image]
      constructor
      · rintro ⟨h1, hx'⟩
        exact Or.inl ⟨t, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h1, hx'⟩, rfl⟩
      · rintro (⟨a, ha, hat⟩ | ⟨a, _, hat⟩)
        · rw [Sum.inl.injEq] at hat
          subst hat
          exact ⟨List.mem_toFinset.mp (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩
        · exact (Sum.inr_ne_inl hat).elim
    · rw [mem_arcSet_filter_inr_R, Finset.mem_union, Finset.mem_image, Finset.mem_image]
      constructor
      · rintro ⟨h1, hx'⟩
        exact Or.inr ⟨q, Finset.mem_filter.mpr ⟨h1, hx'⟩, rfl⟩
      · rintro (⟨a, _, hat⟩ | ⟨a, ha, hat⟩)
        · exact (Sum.inl_ne_inr hat).elim
        · rw [Sum.inr.injEq] at hat
          subst hat
          exact Finset.mem_filter.mp ha
  have hdisj : Disjoint (((arcList L).toFinset.filter (fun t => t.2.2 = x)).image Sum.inl)
      (((loopSet L k).filter (fun q => q.1 = x)).image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hf1
    obtain ⟨q, _, h⟩ := Finset.mem_image.mp hf2
    exact Sum.inr_ne_inl h
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective, card_arcs_head L hnd x,
    card_loopSet_filter L k hx (hp x)]
  have := hp x
  omega

theorem arcL_mem_arcVertices {G : Graph α β} (L : List (Graph.Walk.Cycle (G := G))) (k : ℕ)
    {f : ArcEdge α β} (hf : f ∈ arcSet L k) : arcL f ∈ arcVertices L ∧ arcR f ∈ arcVertices L := by
  unfold arcSet at hf
  rcases Finset.mem_union.mp hf with h | h
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
    constructor
    · exact Finset.mem_union.mpr (Or.inl (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, List.mem_toFinset.mp ht, rfl⟩)))
    · exact Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, List.mem_toFinset.mp ht, rfl⟩)))
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
    have hq' := (Finset.mem_filter.mp (show q ∈ (arcVertices L ×ˢ Finset.range k).filter _ from hq)).1
    have hq1 : q.1 ∈ arcVertices L := (Finset.mem_product.mp hq').1
    exact ⟨hq1, hq1⟩


theorem mem_arcSet_inl {G : Graph α β} (L : List (Graph.Walk.Cycle (G := G))) (k : ℕ)
    (t : β × α × α) : (Sum.inl t : ArcEdge α β) ∈ arcSet L k ↔ t ∈ arcList L := by
  unfold arcSet
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨a, ha, hat⟩ | ⟨a, _, hat⟩)
    · rw [Sum.inl.injEq] at hat
      subst hat
      exact List.mem_toFinset.mp ha
    · exact (Sum.inr_ne_inl hat).elim
  · intro h
    exact Or.inl ⟨t, List.mem_toFinset.mpr h, rfl⟩

theorem mem_arcSet_inr {G : Graph α β} (L : List (Graph.Walk.Cycle (G := G))) (k : ℕ)
    (q : α × ℕ) : (Sum.inr q : ArcEdge α β) ∈ arcSet L k ↔ q ∈ loopSet L k := by
  unfold arcSet
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨a, _, hat⟩ | ⟨a, ha, hat⟩)
    · exact (Sum.inl_ne_inr hat).elim
    · rw [Sum.inr.injEq] at hat
      subst hat
      exact ha
  · intro h
    exact Or.inr ⟨q, h, rfl⟩

/-- Arc-multigraph edges at the left end `x` satisfying `Q`: arcs and loops split. -/
theorem card_arcSet_filter_split_left {G : Graph α β} (L : List (Graph.Walk.Cycle (G := G)))
    (k : ℕ) (x : α) (Q : ArcEdge α β → Prop) [DecidablePred Q] :
    ((arcSet L k).filter (fun f => arcL f = x ∧ Q f)).card =
      ((arcList L).toFinset.filter (fun t => t.2.1 = x ∧ Q (Sum.inl t))).card +
        ((loopSet L k).filter (fun q => q.1 = x ∧ Q (Sum.inr q))).card := by
  have hsplit : (arcSet L k).filter (fun f => arcL f = x ∧ Q f) =
      ((arcList L).toFinset.filter (fun t => t.2.1 = x ∧ Q (Sum.inl t))).image Sum.inl ∪
        ((loopSet L k).filter (fun q => q.1 = x ∧ Q (Sum.inr q))).image Sum.inr := by
    ext f
    rcases f with t | q
    · rw [Finset.mem_filter, mem_arcSet_inl, Finset.mem_union, Finset.mem_image,
        Finset.mem_image]
      constructor
      · rintro ⟨h1, hx', hQ⟩
        exact Or.inl ⟨t, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h1, hx', hQ⟩, rfl⟩
      · rintro (⟨a, ha, hat⟩ | ⟨a, _, hat⟩)
        · rw [Sum.inl.injEq] at hat
          subst hat
          obtain ⟨ha1, ha2, ha3⟩ := Finset.mem_filter.mp ha
          exact ⟨List.mem_toFinset.mp ha1, ha2, ha3⟩
        · exact (Sum.inr_ne_inl hat).elim
    · rw [Finset.mem_filter, mem_arcSet_inr, Finset.mem_union, Finset.mem_image,
        Finset.mem_image]
      constructor
      · rintro ⟨h1, hx', hQ⟩
        exact Or.inr ⟨q, Finset.mem_filter.mpr ⟨h1, hx', hQ⟩, rfl⟩
      · rintro (⟨a, _, hat⟩ | ⟨a, ha, hat⟩)
        · exact (Sum.inl_ne_inr hat).elim
        · rw [Sum.inr.injEq] at hat
          subst hat
          obtain ⟨ha1, ha2, ha3⟩ := Finset.mem_filter.mp ha
          exact ⟨ha1, ha2, ha3⟩
  have hdisj : Disjoint
      (((arcList L).toFinset.filter (fun t => t.2.1 = x ∧ Q (Sum.inl t))).image Sum.inl)
      (((loopSet L k).filter (fun q => q.1 = x ∧ Q (Sum.inr q))).image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hf1
    obtain ⟨q, _, h⟩ := Finset.mem_image.mp hf2
    exact Sum.inr_ne_inl h
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective]

/-- Arc-multigraph edges at the right end `x` satisfying `Q`: arcs and loops split. -/
theorem card_arcSet_filter_split_right {G : Graph α β} (L : List (Graph.Walk.Cycle (G := G)))
    (k : ℕ) (x : α) (Q : ArcEdge α β → Prop) [DecidablePred Q] :
    ((arcSet L k).filter (fun f => arcR f = x ∧ Q f)).card =
      ((arcList L).toFinset.filter (fun t => t.2.2 = x ∧ Q (Sum.inl t))).card +
        ((loopSet L k).filter (fun q => q.1 = x ∧ Q (Sum.inr q))).card := by
  have hsplit : (arcSet L k).filter (fun f => arcR f = x ∧ Q f) =
      ((arcList L).toFinset.filter (fun t => t.2.2 = x ∧ Q (Sum.inl t))).image Sum.inl ∪
        ((loopSet L k).filter (fun q => q.1 = x ∧ Q (Sum.inr q))).image Sum.inr := by
    ext f
    rcases f with t | q
    · rw [Finset.mem_filter, mem_arcSet_inl, Finset.mem_union, Finset.mem_image,
        Finset.mem_image]
      constructor
      · rintro ⟨h1, hx', hQ⟩
        exact Or.inl ⟨t, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h1, hx', hQ⟩, rfl⟩
      · rintro (⟨a, ha, hat⟩ | ⟨a, _, hat⟩)
        · rw [Sum.inl.injEq] at hat
          subst hat
          obtain ⟨ha1, ha2, ha3⟩ := Finset.mem_filter.mp ha
          exact ⟨List.mem_toFinset.mp ha1, ha2, ha3⟩
        · exact (Sum.inr_ne_inl hat).elim
    · rw [Finset.mem_filter, mem_arcSet_inr, Finset.mem_union, Finset.mem_image,
        Finset.mem_image]
      constructor
      · rintro ⟨h1, hx', hQ⟩
        exact Or.inr ⟨q, Finset.mem_filter.mpr ⟨h1, hx', hQ⟩, rfl⟩
      · rintro (⟨a, _, hat⟩ | ⟨a, ha, hat⟩)
        · exact (Sum.inl_ne_inr hat).elim
        · rw [Sum.inr.injEq] at hat
          subst hat
          obtain ⟨ha1, ha2, ha3⟩ := Finset.mem_filter.mp ha
          exact ⟨ha1, ha2, ha3⟩
  have hdisj : Disjoint
      (((arcList L).toFinset.filter (fun t => t.2.2 = x ∧ Q (Sum.inl t))).image Sum.inl)
      (((loopSet L k).filter (fun q => q.1 = x ∧ Q (Sum.inr q))).image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hf1
    obtain ⟨q, _, h⟩ := Finset.mem_image.mp hf2
    exact Sum.inr_ne_inl h
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective]

/-- In an `k`-regular finite edge set, a colouring by `< k` that is proper at the ends of
`l` takes each colour exactly once in each fibre of `l`. -/
theorem card_filter_colour_eq_one {ε : Type*} (S : Finset ε) (l : ε → α) (c : ε → ℕ) (k : ℕ)
    (hc : ∀ e ∈ S, c e < k)
    (hprop : ∀ e ∈ S, ∀ f ∈ S, e ≠ f → l e = l f → c e ≠ c f) {x : α}
    (hx : (S.filter (fun f => l f = x)).card = k) {j : ℕ} (hj : j < k) :
    ((S.filter (fun f => l f = x)).filter (fun f => c f = j)).card = 1 := by
  set P := S.filter (fun f => l f = x) with hPdef
  have hinj : Set.InjOn c P := by
    intro f hf g hg hfg
    by_contra hne
    have hfS := (Finset.mem_filter.mp hf)
    have hgS := (Finset.mem_filter.mp hg)
    exact hprop f hfS.1 g hgS.1 hne (hfS.2.trans hgS.2.symm) hfg
  have himg : P.image c = Finset.range k := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_range.mpr (hc f (Finset.mem_filter.mp hf).1)
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range, hx]
  have hjmem : j ∈ P.image c := by
    rw [himg]
    exact Finset.mem_range.mpr hj
  obtain ⟨f, hfP, hfj⟩ := Finset.mem_image.mp hjmem
  rw [Finset.card_eq_one]
  refine ⟨f, ?_⟩
  ext g
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hgP, hgj⟩
    exact hinj hgP hfP (hgj.trans hfj.symm)
  · rintro rfl
    exact ⟨hfP, hfj⟩

/-- The arc colouring data behind one colour class. -/
theorem arcList_isLink {G : Graph α β} {L : List (Graph.Walk.Cycle (G := G))}
    {t : β × α × α} (ht : t ∈ arcList L) : G.IsLink t.1 t.2.1 t.2.2 := by
  obtain ⟨C, _, hC⟩ := mem_arcList.mp ht
  exact Graph.Walk.mem_arcs_isLink C.walk hC


/-- Arcs of colour `j`. -/
noncomputable def colourArcs {G : Graph α β} (L : List (Graph.Walk.Cycle (G := G)))
    (c : ArcEdge α β → ℕ) (j : ℕ) : Finset (β × α × α) :=
  (arcList L).toFinset.filter (fun t => c (Sum.inl t) = j)

theorem colourArcs_mem {G : Graph α β} {L : List (Graph.Walk.Cycle (G := G))}
    {c : ArcEdge α β → ℕ} {j : ℕ} {t : β × α × α} (h : t ∈ colourArcs L c j) :
    t ∈ arcList L :=
  List.mem_toFinset.mp (Finset.mem_filter.mp h).1

/-- Edges of colour `j`: the underlying edges of the colour-`j` arcs. -/
noncomputable def colourEdges {G : Graph α β} (L : List (Graph.Walk.Cycle (G := G)))
    (c : ArcEdge α β → ℕ) (j : ℕ) : Finset β :=
  (colourArcs L c j).image Prod.fst

theorem mem_colourEdges {G : Graph α β} {L : List (Graph.Walk.Cycle (G := G))}
    {c : ArcEdge α β → ℕ} {j : ℕ} {e : β} :
    e ∈ colourEdges L c j ↔ ∃ t ∈ arcList L, t.1 = e ∧ c (Sum.inl t) = j := by
  unfold colourEdges colourArcs
  constructor
  · intro h
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    exact ⟨t, List.mem_toFinset.mp ht1, rfl, ht2⟩
  · rintro ⟨t, ht, rfl, hc⟩
    exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht, hc⟩, rfl⟩

theorem colourEdges_subset {G : Graph α β} {L : List (Graph.Walk.Cycle (G := G))}
    {c : ArcEdge α β → ℕ} {j : ℕ} {e : β} (he : e ∈ colourEdges L c j) : e ∈ E(G) := by
  obtain ⟨t, ht, rfl, _⟩ := mem_colourEdges.mp he
  exact (arcList_isLink ht).edge_mem

theorem incCount_colourEdges {G : Graph α β} [G.Loopless] {L : List (Graph.Walk.Cycle (G := G))}
    (hfst : ((arcList L).map Prod.fst).Nodup) (c : ArcEdge α β → ℕ) (j : ℕ) (x : α) :
    incCount G (colourEdges L c j) x =
      ((colourArcs L c j).filter (fun t => t.2.1 = x)).card +
        ((colourArcs L c j).filter (fun t => t.2.2 = x)).card := by
  have hinj : Set.InjOn Prod.fst ((colourArcs L c j : Finset (β × α × α)) : Set (β × α × α)) := by
    intro a ha b hb hab
    exact List.inj_on_of_nodup_map hfst (colourArcs_mem (Finset.mem_coe.mp ha))
      (colourArcs_mem (Finset.mem_coe.mp hb)) hab
  have hF : (colourEdges L c j).filter (fun e => G.Inc e x) =
      ((colourArcs L c j).filter (fun t => G.Inc t.1 x)).image Prod.fst := by
    ext e
    constructor
    · intro he
      obtain ⟨he1, hinc⟩ := Finset.mem_filter.mp he
      obtain ⟨t, ht, rfl, hct⟩ := mem_colourEdges.mp he1
      refine Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨?_, hinc⟩, rfl⟩
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht, hct⟩
    · intro he
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨ht1, hinc⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨mem_colourEdges.mpr ⟨t, List.mem_toFinset.mp (Finset.mem_filter.mp ht1).1, rfl, (Finset.mem_filter.mp ht1).2⟩, hinc⟩
  unfold incCount
  rw [hF, Finset.card_image_of_injOn]
  · have hsplit : (colourArcs L c j).filter (fun t => G.Inc t.1 x) =
        ((colourArcs L c j).filter (fun t => t.2.1 = x)) ∪
          ((colourArcs L c j).filter (fun t => t.2.2 = x)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨ht, hinc⟩
        have hl := arcList_isLink (colourArcs_mem ht)
        rcases hinc.eq_or_eq_of_isLink hl with h1 | h1
        · exact Or.inl ⟨ht, h1.symm⟩
        · exact Or.inr ⟨ht, h1.symm⟩
      · rintro (⟨ht, h1⟩ | ⟨ht, h1⟩)
        · refine ⟨ht, ?_⟩
          rw [← h1]
          exact (arcList_isLink (colourArcs_mem ht)).inc_left
        · refine ⟨ht, ?_⟩
          rw [← h1]
          exact (arcList_isLink (colourArcs_mem ht)).inc_right
    rw [hsplit, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro t h1 h2
    have hl := arcList_isLink (colourArcs_mem (Finset.mem_filter.mp h1).1)
    exact hl.ne ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
  · intro a ha b hb hab
    exact hinj (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1)
      (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1) hab

theorem colourArcs_facts {G : Graph α β} (L : List (Graph.Walk.Cycle (G := G))) (k : ℕ)
    (c : ArcEdge α β → ℕ) (hc : ∀ f ∈ arcSet L k, c f < k)
    {j : ℕ} {t : β × α × α} (ht : t ∈ colourArcs L c j) :
    t.2.1 ∈ arcVertices L ∧ t.2.2 ∈ arcVertices L ∧ j < k := by
  have hmem : (Sum.inl t : ArcEdge α β) ∈ arcSet L k := (mem_arcSet_inl L k t).mpr (colourArcs_mem ht)
  have hcj : c (Sum.inl t) = j := (Finset.mem_filter.mp ht).2
  have h1 := arcL_mem_arcVertices L k hmem
  exact ⟨h1.1, h1.2, hcj ▸ hc _ hmem⟩

/-- The colour-`j` arcs at a left end `x` and at a right end `x` have equal numbers, at most
one, in an arc multigraph coloured as in König's theorem. -/
theorem colourArcs_tail_head {G : Graph α β} (L : List (Graph.Walk.Cycle (G := G)))
    (hnd : (arcList L).Nodup) (k : ℕ) (hp : ∀ x, pcount L x ≤ k) (c : ArcEdge α β → ℕ)
    (hc : ∀ f ∈ arcSet L k, c f < k)
    (hprop : ∀ f ∈ arcSet L k, ∀ g ∈ arcSet L k, f ≠ g →
      (arcL f = arcL g → c f ≠ c g) ∧ (arcR f = arcR g → c f ≠ c g))
    (j : ℕ) (x : α) :
    ((colourArcs L c j).filter (fun t => t.2.1 = x)).card =
        ((colourArcs L c j).filter (fun t => t.2.2 = x)).card ∧
      ((colourArcs L c j).filter (fun t => t.2.1 = x)).card ≤ 1 := by
  by_cases hjx : j < k ∧ x ∈ arcVertices L
  · obtain ⟨hjk, hxv⟩ := hjx
    have hl := card_arcSet_filter_left L hnd k hp hxv
    have hr := card_arcSet_filter_right L hnd k hp hxv
    have hL1 := card_filter_colour_eq_one (arcSet L k) arcL c k hc
      (fun e he f hf hne h => (hprop e he f hf hne).1 h) hl hjk
    have hR1 := card_filter_colour_eq_one (arcSet L k) arcR c k hc
      (fun e he f hf hne h => (hprop e he f hf hne).2 h) hr hjk
    have eL := card_arcSet_filter_split_left L k x (fun f => c f = j)
    have eR := card_arcSet_filter_split_right L k x (fun f => c f = j)
    rw [Finset.filter_filter] at hL1 hR1
    have hA : ((colourArcs L c j).filter (fun t => t.2.1 = x)) =
        (arcList L).toFinset.filter (fun t => t.2.1 = x ∧ c (Sum.inl t) = j) := by
      unfold colourArcs
      rw [Finset.filter_filter]
      exact Finset.filter_congr (fun t _ => and_comm)
    have hB : ((colourArcs L c j).filter (fun t => t.2.2 = x)) =
        (arcList L).toFinset.filter (fun t => t.2.2 = x ∧ c (Sum.inl t) = j) := by
      unfold colourArcs
      rw [Finset.filter_filter]
      exact Finset.filter_congr (fun t _ => and_comm)
    rw [eL] at hL1
    rw [eR] at hR1
    rw [hA, hB]
    omega
  · have hA : ((colourArcs L c j).filter (fun t => t.2.1 = x)) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro t ht heq
      obtain ⟨h1, _, h3⟩ := colourArcs_facts L k c hc ht
      rw [heq] at h1
      exact hjx ⟨h3, h1⟩
    have hB : ((colourArcs L c j).filter (fun t => t.2.2 = x)) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro t ht heq
      obtain ⟨_, h2, h3⟩ := colourArcs_facts L k c hc ht
      rw [heq] at h2
      exact hjx ⟨h3, h2⟩
    rw [hA, hB]
    simp

/-- Incidence counts of an even-cycle family: twice the number of cycles through `x`. -/
theorem sum_ite_two_eq_pcount {G : Graph α β} (L : List (Graph.Walk.Cycle (G := G))) (x : α) :
    (L.map (fun C => if x ∈ C.walk.tails then 2 else 0)).sum = 2 * pcount L x := by
  induction L with
  | nil => rfl
  | cons C L ih =>
    simp only [pcount, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    split_ifs <;> omega

/-- The arc multigraph as a bipartite multigraph on two copies of the vertices: the tail copy
`Sum.inl x` (left side) and the head copy `Sum.inr x` (right side). An arc `(e, x, y)` joins
`inl x` to `inr y`, and a loop `(x, i)` of the padding joins `inl x` to `inr x`. Its edges are
`arcSet L k`. -/
noncomputable def arcGraph {G : Graph α β} (L : List (Graph.Walk.Cycle (G := G))) (k : ℕ) :
    Graph (α ⊕ α) (ArcEdge α β) where
  vertexSet := {v | Sum.elim (· ∈ arcVertices L) (· ∈ arcVertices L) v}
  IsLink f x y := f ∈ arcSet L k ∧
    ((x = .inl (arcL f) ∧ y = .inr (arcR f)) ∨ (x = .inr (arcR f) ∧ y = .inl (arcL f)))
  edgeSet := ↑(arcSet L k)
  isLink_symm := by
    intro f _
    refine ⟨fun x y h => ?_⟩
    obtain ⟨hf, hxy⟩ := h
    refine ⟨hf, ?_⟩
    rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inr ⟨hy, hx⟩
    · exact Or.inl ⟨hy, hx⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro f x y v w h1 h2
    obtain ⟨_, hxy⟩ := h1
    obtain ⟨_, hvw⟩ := h2
    rcases hxy with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rcases hvw with ⟨hv, hw⟩ | ⟨hv, hw⟩ <;>
      simp [hx, hv, hw]
  edge_mem_iff_exists_isLink := by
    intro f
    constructor
    · intro hf
      exact ⟨_, _, Finset.mem_coe.mp hf, Or.inl ⟨rfl, rfl⟩⟩
    · rintro ⟨x, y, h⟩
      obtain ⟨hf, _⟩ := h
      exact Finset.mem_coe.mpr hf
  left_mem_of_isLink := by
    intro f x y h
    obtain ⟨hf, hxy⟩ := h
    rcases hxy with ⟨hx, _⟩ | ⟨hx, _⟩ <;> subst hx
    · exact (arcL_mem_arcVertices L k hf).1
    · exact (arcL_mem_arcVertices L k hf).2

/-- Unfolding the links of the arc multigraph. -/
theorem arcGraph_isLink_iff {G : Graph α β} (L : List (Graph.Walk.Cycle (G := G))) (k : ℕ)
    (f : ArcEdge α β) (x y : α ⊕ α) :
    (arcGraph L k).IsLink f x y ↔ f ∈ arcSet L k ∧
      ((x = .inl (arcL f) ∧ y = .inr (arcR f)) ∨ (x = .inr (arcR f) ∧ y = .inl (arcL f))) :=
  Iff.rfl

/-- Membership of a tail-copy vertex in the arc multigraph. -/
theorem mem_arcGraph_vertexSet_inl {G : Graph α β} (L : List (Graph.Walk.Cycle (G := G)))
    (k : ℕ) (x : α) : Sum.inl x ∈ V(arcGraph L k) ↔ x ∈ arcVertices L :=
  Iff.rfl

/-- Membership of a head-copy vertex in the arc multigraph. -/
theorem mem_arcGraph_vertexSet_inr {G : Graph α β} (L : List (Graph.Walk.Cycle (G := G)))
    (k : ℕ) (x : α) : Sum.inr x ∈ V(arcGraph L k) ↔ x ∈ arcVertices L :=
  Iff.rfl

/-- The arcs and padding loops at a tail-copy vertex `inl x` are those with left end `x`. -/
theorem arcGraph_inc_inl {G : Graph α β} (L : List (Graph.Walk.Cycle (G := G))) (k : ℕ)
    (f : ArcEdge α β) (x : α) :
    (arcGraph L k).Inc f (.inl x) ↔ f ∈ arcSet L k ∧ arcL f = x := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨hf, hy⟩ := (arcGraph_isLink_iff L k f (.inl x) y).mp hy
    rcases hy with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ⟨hf, (Sum.inl.inj h1).symm⟩
    · exact absurd h1 Sum.inl_ne_inr
  · rintro ⟨hf, hx⟩
    exact ⟨.inr (arcR f), (arcGraph_isLink_iff L k f _ _).mpr ⟨hf, Or.inl ⟨by rw [hx], rfl⟩⟩⟩

/-- The arcs and padding loops at a head-copy vertex `inr x` are those with right end `x`. -/
theorem arcGraph_inc_inr {G : Graph α β} (L : List (Graph.Walk.Cycle (G := G))) (k : ℕ)
    (f : ArcEdge α β) (x : α) :
    (arcGraph L k).Inc f (.inr x) ↔ f ∈ arcSet L k ∧ arcR f = x := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨hf, hy⟩ := (arcGraph_isLink_iff L k f (.inr x) y).mp hy
    rcases hy with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h1 Sum.inr_ne_inl
    · exact ⟨hf, (Sum.inr.inj h1).symm⟩
  · rintro ⟨hf, hx⟩
    exact ⟨.inl (arcL f), (arcGraph_isLink_iff L k f _ _).mpr ⟨hf, Or.inr ⟨by rw [hx], rfl⟩⟩⟩

/-- Every tail-copy vertex of the arc multigraph has degree `k`. -/
theorem arcGraph_degree_inl {G : Graph α β} (L : List (Graph.Walk.Cycle (G := G)))
    (hnd : (arcList L).Nodup) (k : ℕ) (hp : ∀ x, pcount L x ≤ k) {x : α}
    (hx : x ∈ arcVertices L) : (arcGraph L k).degree (.inl x) = k := by
  have hloop : Nat.card {f : ArcEdge α β // (arcGraph L k).IsLoopAt f (.inl x)} = 0 := by
    have : IsEmpty {f : ArcEdge α β // (arcGraph L k).IsLoopAt f (.inl x)} :=
      ⟨fun f => by
        obtain ⟨_, hl⟩ := (arcGraph_isLink_iff L k f.1 (.inl x) (.inl x)).mp f.2
        rcases hl with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Sum.inl_ne_inr h2
        · exact Sum.inl_ne_inr h1⟩
    exact Nat.card_of_isEmpty
  have hset : {f : ArcEdge α β | (arcGraph L k).Inc f (.inl x)} =
      ↑((arcSet L k).filter (fun f => arcL f = x)) := by
    ext f
    rw [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, arcGraph_inc_inl]
  have hinc : Nat.card {f : ArcEdge α β // (arcGraph L k).Inc f (.inl x)} =
      ((arcSet L k).filter (fun f => arcL f = x)).card := by
    rw [show Nat.card {f // (arcGraph L k).Inc f (.inl x)} =
        Nat.card ↥({f | (arcGraph L k).Inc f (.inl x)} : Set (ArcEdge α β)) from rfl,
      Nat.card_coe_set_eq, hset, Set.ncard_coe_finset]
  unfold Graph.degree
  rw [hloop, add_zero, hinc]
  exact card_arcSet_filter_left L hnd k hp hx

/-- Every head-copy vertex of the arc multigraph has degree `k`. -/
theorem arcGraph_degree_inr {G : Graph α β} (L : List (Graph.Walk.Cycle (G := G)))
    (hnd : (arcList L).Nodup) (k : ℕ) (hp : ∀ x, pcount L x ≤ k) {x : α}
    (hx : x ∈ arcVertices L) : (arcGraph L k).degree (.inr x) = k := by
  have hloop : Nat.card {f : ArcEdge α β // (arcGraph L k).IsLoopAt f (.inr x)} = 0 := by
    have : IsEmpty {f : ArcEdge α β // (arcGraph L k).IsLoopAt f (.inr x)} :=
      ⟨fun f => by
        obtain ⟨_, hl⟩ := (arcGraph_isLink_iff L k f.1 (.inr x) (.inr x)).mp f.2
        rcases hl with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Sum.inr_ne_inl h1
        · exact Sum.inr_ne_inl h2⟩
    exact Nat.card_of_isEmpty
  have hset : {f : ArcEdge α β | (arcGraph L k).Inc f (.inr x)} =
      ↑((arcSet L k).filter (fun f => arcR f = x)) := by
    ext f
    rw [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, arcGraph_inc_inr]
  have hinc : Nat.card {f : ArcEdge α β // (arcGraph L k).Inc f (.inr x)} =
      ((arcSet L k).filter (fun f => arcR f = x)).card := by
    rw [show Nat.card {f // (arcGraph L k).Inc f (.inr x)} =
        Nat.card ↥({f | (arcGraph L k).Inc f (.inr x)} : Set (ArcEdge α β)) from rfl,
      Nat.card_coe_set_eq, hset, Set.ncard_coe_finset]
  unfold Graph.degree
  rw [hloop, add_zero, hinc]
  exact card_arcSet_filter_right L hnd k hp hx

/-- König's theorem applied to the arc multigraph of an Eulerian decomposition. -/
theorem exists_arc_colouring {G : Graph α β} (L : List (Graph.Walk.Cycle (G := G)))
    (hnd : (arcList L).Nodup) (k : ℕ) (hp : ∀ x, pcount L x ≤ k) :
    ∃ c : ArcEdge α β → ℕ, (∀ f ∈ arcSet L k, c f < k) ∧
      ∀ f ∈ arcSet L k, ∀ g ∈ arcSet L k, f ≠ g →
        (arcL f = arcL g → c f ≠ c g) ∧ (arcR f = arcR g → c f ≠ c g) := by
  have hcol : ∀ f x y, (arcGraph L k).IsLink f x y →
      (fun v : α ⊕ α => v.isRight) x ≠ (fun v : α ⊕ α => v.isRight) y := by
    intro f x y h
    obtain ⟨_, hxy⟩ := (arcGraph_isLink_iff L k f x y).mp h
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hreg : ∀ v ∈ V(arcGraph L k), (arcGraph L k).degree v = k := by
    intro v hv
    rcases v with x | x
    · exact arcGraph_degree_inl L hnd k hp (mem_arcGraph_vertexSet_inl L k x |>.mp hv)
    · exact arcGraph_degree_inr L hnd k hp (mem_arcGraph_vertexSet_inr L k x |>.mp hv)
  have hfin : E(arcGraph L k).Finite := Finset.finite_toSet _
  obtain ⟨c, hc, hprop⟩ :=
    Konig.exists_properColouring_of_regular (G := arcGraph L k) (fun v => v.isRight) hcol hreg hfin
  refine ⟨c, fun f hf => hc f (Finset.mem_coe.mpr hf), fun f hf g hg hfg => ?_⟩
  constructor
  · intro hl hcfg
    have hx : Sum.inl (arcL f) ∈ V(arcGraph L k) :=
      (mem_arcGraph_vertexSet_inl L k _).mpr (arcL_mem_arcVertices L k hf).1
    exact hfg ((hprop (Sum.inl (arcL f)) (by rw [Graph.toMultipole_internal]; exact hx)).2 f g
      ((arcGraph_inc_inl L k f _).mpr ⟨hf, rfl⟩) ((arcGraph_inc_inl L k g _).mpr ⟨hg, hl.symm⟩) hcfg)
  · intro hr hcfg
    have hx : Sum.inr (arcR f) ∈ V(arcGraph L k) :=
      (mem_arcGraph_vertexSet_inr L k _).mpr (arcL_mem_arcVertices L k hf).2
    exact hfg ((hprop (Sum.inr (arcR f)) (by rw [Graph.toMultipole_internal]; exact hx)).2 f g
      ((arcGraph_inc_inr L k f _).mpr ⟨hf, rfl⟩) ((arcGraph_inc_inr L k g _).mpr ⟨hg, hr.symm⟩) hcfg)

/-- Each edge lies in at most one colour class. -/
theorem colourEdges_unique {G : Graph α β} {L : List (Graph.Walk.Cycle (G := G))}
    (hfst : ((arcList L).map Prod.fst).Nodup) (c : ArcEdge α β → ℕ) {a b : ℕ} {e : β}
    (ha : e ∈ colourEdges L c a) (hb : e ∈ colourEdges L c b) : a = b := by
  obtain ⟨t, ht, hte, hca⟩ := mem_colourEdges.mp ha
  obtain ⟨t', ht', hte', hcb⟩ := mem_colourEdges.mp hb
  have : t = t' := List.inj_on_of_nodup_map hfst ht ht' (hte.trans hte'.symm)
  subst this
  rw [← hca, ← hcb]

/-- Edge incidence of the finite edge set equals the degree on a loopless graph. -/
theorem incCount_toFinset_degree {G : Graph α β} [G.Loopless] (hE : E(G).Finite) (x : α) :
    incCount G hE.toFinset x = G.degree x := by
  rw [Graph.degree_eq_incidence_card]
  unfold incCount
  have hset : ({e | G.Inc e x} : Set β) = ↑(hE.toFinset.filter (fun e => G.Inc e x)) := by
    ext e
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Set.Finite.mem_toFinset]
    constructor
    · intro h
      exact ⟨h.edge_mem, h⟩
    · intro h
      exact h.2
  rw [show Nat.card {e // G.Inc e x} = Nat.card ↥({e | G.Inc e x} : Set β) from rfl,
    Nat.card_coe_set_eq, hset, Set.ncard_coe_finset]

/-- **Eulerian bipartite multigraphs have ecd palettes of half the maximum degree.**
A loopless finite bipartite multigraph with all degrees at most `2k` and all vertex degrees even (over `V(B)`) has a
`k`-ecd (paper `lem:bipartite-ecd-index`, multigraph scope, digons allowed). -/
theorem hasKECD_of_eulerian_bipartite {B : Graph α β} [B.Loopless] (hE : E(B).Finite)
    (heven : ∀ x ∈ V(B), Even (B.degree x))
    (hbip : ∃ col : α → Bool, ∀ e x y, B.IsLink e x y → col x ≠ col y)
    (k : ℕ) (hdeg : ∀ x ∈ V(B), B.degree x ≤ 2 * k) : Graph.HasKECD B k := by
  obtain ⟨col, hcol⟩ := hbip
  have hS0 : ∀ e ∈ hE.toFinset, e ∈ E(B) := fun e he => (Set.Finite.mem_toFinset hE).mp he
  have hevenS : ∀ x ∈ V(B), Even (incCount B hE.toFinset x) := fun x hx => by
    rw [incCount_toFinset_degree hE x]
    exact heven x hx
  obtain ⟨L0, hL0a, hL0b, hL0c⟩ := exists_cycle_family hE.toFinset hS0 hevenS
  have hfst : ((arcList L0).map Prod.fst).Nodup := arcList_fst_nodup hL0c
  have hnd : (arcList L0).Nodup := hfst.of_map _
  have hp : ∀ x, pcount L0 x ≤ k := by
    intro x
    have h1 := incCount_eq_sum_family x L0 hE.toFinset hL0a hL0b hL0c
    rw [sum_ite_two_eq_pcount] at h1
    have h2 := incCount_toFinset_degree hE x
    have h3 : B.degree x ≤ 2 * k := by
      by_cases hx : x ∈ V(B)
      · exact hdeg x hx
      · rw [Graph.degree_eq_zero_of_notMem hx]
        exact Nat.zero_le _
    omega
  obtain ⟨c, hc, hprop⟩ := exists_arc_colouring L0 hnd k hp
  -- each colour class has even incidences, at most two, hence a cycle family
  have hfam : ∀ j : ℕ, ∃ Lj : List (Graph.Walk.Cycle (G := B)),
      (∀ C ∈ Lj, ∀ e ∈ C.walk.edges, e ∈ colourEdges L0 c j) ∧
      (∀ e ∈ colourEdges L0 c j, ∃ C ∈ Lj, e ∈ C.walk.edges) ∧
      Lj.Pairwise (fun C D => ∀ e, e ∈ C.walk.edges → e ∈ D.walk.edges → False) := by
    intro j
    have hev : ∀ x, Even (incCount B (colourEdges L0 c j) x) := by
      intro x
      obtain ⟨hpar, _⟩ := colourArcs_tail_head L0 hnd k hp c hc hprop j x
      rw [incCount_colourEdges hfst c j x, hpar]
      exact ⟨_, rfl⟩
    exact exists_cycle_family (colourEdges L0 c j)
      (fun e he => colourEdges_subset he) (fun x _ => hev x)
  choose Lf hLf1 hLf2 hLf3 using hfam
  have hle2 : ∀ j x, incCount B (colourEdges L0 c j) x ≤ 2 := by
    intro j x
    obtain ⟨_, hle⟩ := colourArcs_tail_head L0 hnd k hp c hc hprop j x
    rw [incCount_colourEdges hfst c j x]
    omega
  -- the coloured family
  let LL : List (ℕ × Graph.Walk.Cycle (G := B)) :=
    (List.range k).flatMap (fun j => (Lf j).map (fun C => (j, C)))
  have mem_LL : ∀ (j : ℕ) (C : Graph.Walk.Cycle (G := B)), (j, C) ∈ LL ↔ j < k ∧ C ∈ Lf j := by
    intro j C
    simp only [LL, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨j', hj', C', hC', h1, h2⟩
      subst h1
      subst h2
      exact ⟨hj', hC'⟩
    · rintro ⟨hj, hC⟩
      exact ⟨j, hj, C, hC, rfl, rfl⟩
  -- the within-colour relation
  have hblock : ∀ j, ((Lf j).map (fun C => (j, C))).Pairwise (fun p q =>
      (∀ e, e ∈ p.2.walk.edges → e ∈ q.2.walk.edges → False) ∧
        (p.1 = q.1 → ∀ x, x ∈ p.2.walk.tails → x ∈ q.2.walk.tails → False)) := by
    intro j
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (hLf3 j)
    intro C D hC hD hCD
    refine ⟨hCD, fun _ x hxC hxD => ?_⟩
    exact (Graph.Walk.Cycle.not_both_through (colourEdges L0 c j) (hle2 j x) C D
      (hLf1 j C hC) (hLf1 j D hD) hCD hxC hxD).elim
  -- the cross-colour relation
  have hcross : (List.range k).Pairwise (fun a b =>
      ∀ p ∈ (Lf a).map (fun C => (a, C)), ∀ q ∈ (Lf b).map (fun C => (b, C)),
        (∀ e, e ∈ p.2.walk.edges → e ∈ q.2.walk.edges → False) ∧
          (p.1 = q.1 → ∀ x, x ∈ p.2.walk.tails → x ∈ q.2.walk.tails → False)) := by
    apply List.Nodup.pairwise_of_forall_ne List.nodup_range
    intro a _ b _ hab p hp' q hq'
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hp'
    obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hq'
    exact ⟨fun e he1 he2 => hab (colourEdges_unique hfst c (hLf1 a C hC e he1)
      (hLf1 b D hD e he2)), fun h => (hab h).elim⟩
  have hpair : LL.Pairwise (fun p q =>
      (∀ e, e ∈ p.2.walk.edges → e ∈ q.2.walk.edges → False) ∧
        (p.1 = q.1 → ∀ x, x ∈ p.2.walk.tails → x ∈ q.2.walk.tails → False)) := by
    exact List.pairwise_flatMap.mpr ⟨fun j _ => hblock j, hcross⟩
  -- the cover
  have hcovLL : ∀ e, e ∈ E(B) ↔ ∃ p ∈ LL, e ∈ p.2.walk.edges := by
    intro e
    constructor
    · intro he
      have he0 : e ∈ hE.toFinset := (Set.Finite.mem_toFinset hE).mpr he
      obtain ⟨C0, hC0, he0C⟩ := hL0b e he0
      rw [← Graph.Walk.map_fst_arcs] at he0C
      obtain ⟨t, ht, hte⟩ := List.mem_map.mp he0C
      have htL : t ∈ arcList L0 := mem_arcList.mpr ⟨C0, hC0, ht⟩
      have hmem : (Sum.inl t : ArcEdge α β) ∈ arcSet L0 k := (mem_arcSet_inl L0 k t).mpr htL
      have hjk : c (Sum.inl t) < k := hc _ hmem
      have heC : e ∈ colourEdges L0 c (c (Sum.inl t)) :=
        mem_colourEdges.mpr ⟨t, htL, hte, rfl⟩
      obtain ⟨C, hC, heC'⟩ := hLf2 _ e heC
      exact ⟨(c (Sum.inl t), C), (mem_LL _ C).mpr ⟨hjk, hC⟩, heC'⟩
    · rintro ⟨⟨j, C⟩, hpC, heC⟩
      have hjC := (mem_LL j C).mp hpC
      exact colourEdges_subset (hLf1 j C hjC.2 e heC)
  refine MECD.hasKECD_of_colouredCycles k LL ?_ ?_ hcovLL hpair
  · rintro ⟨j, C⟩ hp'
    exact ((mem_LL j C).mp hp').1
  · rintro ⟨j, C⟩ hp'
    exact Graph.Cycle.even_length_of_bipartite hcol C

end MECD.Bipartite

namespace MECD

open Graph

universe u' v'
variable {α : Type u'} {β : Type v'}

/-- **Paper `lem:bipartite-ecd-index`** (multigraph scope): a loopless finite Eulerian bipartite
multigraph whose maximum degree is `2k` has ecd index `k`, i.e. `ecd(B) = Δ(B)/2`. -/
theorem isECDIndex_of_eulerian_bipartite {B : Graph α β} [B.Loopless] (hE : E(B).Finite)
    (heven : ∀ x ∈ V(B), Even (B.degree x))
    (hbip : ∃ col : α → Bool, ∀ e x y, B.IsLink e x y → col x ≠ col y)
    (k : ℕ) (hmax : maxDegree B = ((2 * k : ℕ) : ℕ∞)) : Graph.IsECDIndex B k := by
  have hdeg : ∀ x ∈ V(B), B.degree x ≤ 2 * k := by
    intro x hx
    have h := degree_le_maxDegree hx
    rw [hmax] at h
    exact_mod_cast h
  have hk := MECD.Bipartite.hasKECD_of_eulerian_bipartite hE heven hbip k hdeg
  refine ⟨hk, fun l hl => ?_⟩
  have h := maxDegree_le_two_mul_of_hasKECD hl
  rw [hmax] at h
  have h2 : 2 * k ≤ 2 * l := by exact_mod_cast h
  omega

/-- The ecd index of an Eulerian bipartite multigraph is half its maximum degree. -/
theorem ecdIndex_eq_of_eulerian_bipartite {B : Graph α β} [B.Loopless] (hE : E(B).Finite)
    (heven : ∀ x ∈ V(B), Even (B.degree x))
    (hbip : ∃ col : α → Bool, ∀ e x y, B.IsLink e x y → col x ≠ col y)
    (k : ℕ) (hmax : maxDegree B = ((2 * k : ℕ) : ℕ∞)) : Graph.ecdIndex B = k :=
  Graph.ecdIndex_eq_of_isECDIndex (isECDIndex_of_eulerian_bipartite hE heven hbip k hmax)

/-- **Paper `lem:bipartite-ecd-index`**: a finite loopless Eulerian bipartite multigraph has
ecd index equal to half its maximum degree. -/
theorem ecdIndex_eq_maxDegree_div_two_of_eulerian_bipartite {B : Graph α β} [B.Loopless]
    (hV : V(B).Finite) (hE : E(B).Finite)
    (heven : ∀ x ∈ V(B), Even (B.degree x))
    (hbip : ∃ col : α → Bool, ∀ e x y, B.IsLink e x y → col x ≠ col y) :
    Graph.ecdIndex B = ((↑((maxDegree B).toNat / 2) : ℕ∞)) := by
  classical
  by_cases hne : V(B).Nonempty
  · obtain ⟨x, hxmem, hxmax⟩ :=
      Finset.exists_max_image hV.toFinset (fun x => B.degree x) (hV.toFinset_nonempty.mpr hne)
    have hmax : maxDegree B = (B.degree x : ℕ∞) := by
      apply le_antisymm
      · rw [maxDegree]
        apply iSup₂_le
        intro y hy
        exact ENat.natCast_le_natCast.mpr (hxmax y (hV.mem_toFinset.mpr hy))
      · exact le_iSup₂ (f := fun y (_ : y ∈ V(B)) => (B.degree y : ℕ∞)) x (hV.mem_toFinset.mp hxmem)
    obtain ⟨k, hk⟩ := heven x (hV.mem_toFinset.mp hxmem)
    have hmaxk : maxDegree B = ((2 * k : ℕ) : ℕ∞) := by
      rw [hmax, hk]
      simp [two_mul]
    rw [ecdIndex_eq_of_eulerian_bipartite hE heven hbip k hmaxk, hmaxk]
    simp
  · have hmax : maxDegree B = 0 := by
      apply le_antisymm
      · apply maxDegree_le_of_forall
        intro x hx
        exact (hne ⟨x, hx⟩).elim
      · exact bot_le
    rw [ecdIndex_eq_of_eulerian_bipartite hE heven hbip 0 (by simpa using hmax)]
    simp [hmax]

end MECD
