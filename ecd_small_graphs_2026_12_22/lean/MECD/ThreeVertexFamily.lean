module

public import MECD.ThreeVertexIndex
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# The three-vertex multigraph family (shared multigraph framework)

`threeVertexGraph t` has vertices `Fin 3`
and edges `Fin 3 × Fin (2 * t)`: the edge `(a, j)` joins `a` and `a + 1`, so each of the three
vertex pairs carries `2 * t` parallel edges. The parallel edges `(a, 2i)`, `(a, 2i+1)` form an
elementary digon; these `3 * t` digons form an even-cycle decomposition. All `t`, including `0`,
are covered. The subdivision family is not part of this module.
-/

namespace MECD

open Graph

private theorem aux_pair_eq : ∀ a x y u v : Fin 3,
    ((x = a ∧ y = a + 1) ∨ (x = a + 1 ∧ y = a)) →
    ((u = a ∧ v = a + 1) ∨ (u = a + 1 ∧ v = a)) → x = u ∨ x = v := by
  decide

private theorem aux_not_loop : ∀ a x : Fin 3,
    ¬ ((x = a ∧ x = a + 1) ∨ (x = a + 1 ∧ x = a)) := by
  decide

private theorem aux_ne_succ : ∀ a : Fin 3, a ≠ a + 1 := by
  decide

/-- Three vertices, each consecutive pair joined by `2 * t` parallel edges. -/
def threeVertexGraph (t : ℕ) : Graph (Fin 3) (Fin 3 × Fin (2 * t)) where
  vertexSet := Set.univ
  IsLink e x y := (x = e.1 ∧ y = e.1 + 1) ∨ (x = e.1 + 1 ∧ y = e.1)
  edgeSet := Set.univ
  isLink_symm := by
    intro e _
    exact ⟨fun _ _ h => h.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro e x y u v h1 h2
    exact aux_pair_eq e.1 x y u v h1 h2
  edge_mem_iff_exists_isLink := by
    intro e
    exact ⟨fun _ => ⟨e.1, e.1 + 1, Or.inl ⟨rfl, rfl⟩⟩, fun _ => Set.mem_univ _⟩
  left_mem_of_isLink := by
    intro e x y h
    trivial

instance (t : ℕ) : (threeVertexGraph t).Loopless :=
  ⟨fun e x h => aux_not_loop e.1 x h⟩

theorem threeVertexGraph_edgeSet (t : ℕ) : E(threeVertexGraph t) = Set.univ := rfl

/-- TVF01: the edge set has `6 * t` edge names. -/
theorem threeVertexGraph_edge_card (t : ℕ) : Nat.card E(threeVertexGraph t) = 6 * t := by
  rw [threeVertexGraph_edgeSet, Nat.card_congr (Equiv.Set.univ _), Nat.card_prod,
    Nat.card_fin, Nat.card_fin]
  omega

theorem threeVertexGraph_inc_iff (t : ℕ) (e : Fin 3 × Fin (2 * t)) (v : Fin 3) :
    (threeVertexGraph t).Inc e v ↔ v = e.1 ∨ v = e.1 + 1 := by
  constructor
  · rintro ⟨y, hy⟩
    rcases hy with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr h1
  · rintro (h | h)
    · exact ⟨e.1 + 1, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨e.1, Or.inr ⟨h, rfl⟩⟩

theorem card_pair_fin3 (v : Fin 3) : Nat.card {a : Fin 3 // v = a ∨ v = a + 1} = 2 := by
  rw [Nat.card_eq_fintype_card]
  revert v
  decide

/-- The edges incident with `v` are the pairs `(a, j)` with `v ∈ {a, a+1}`. -/
def threeVertexIncEquiv (t : ℕ) (v : Fin 3) :
    {e : Fin 3 × Fin (2 * t) // (threeVertexGraph t).Inc e v} ≃
      {a : Fin 3 // v = a ∨ v = a + 1} × Fin (2 * t) where
  toFun e := (⟨e.1.1, (threeVertexGraph_inc_iff t e.1 v).mp e.2⟩, e.1.2)
  invFun p := ⟨(p.1.1, p.2), (threeVertexGraph_inc_iff t _ v).mpr p.1.2⟩
  left_inv e := by
    rcases e with ⟨⟨a, j⟩, h⟩
    rfl
  right_inv p := by
    rcases p with ⟨⟨a, h⟩, j⟩
    rfl

/-- TVF02: every vertex has degree `4 * t`. -/
theorem threeVertexGraph_degree (t : ℕ) (v : Fin 3) :
    (threeVertexGraph t).degree v = 4 * t := by
  have hl : IsEmpty {e : Fin 3 × Fin (2 * t) // (threeVertexGraph t).IsLoopAt e v} :=
    ⟨fun e => Graph.not_isLoopAt (threeVertexGraph t) e.1 v e.2⟩
  unfold Graph.degree
  rw [Nat.card_congr (threeVertexIncEquiv t v), Nat.card_prod, card_pair_fin3,
    Nat.card_of_isEmpty (α := {e : Fin 3 × Fin (2 * t) // (threeVertexGraph t).IsLoopAt e v}),
    Nat.card_fin]
  omega

/-- The maximum degree of `threeVertexGraph t` is `4 * t`. -/
theorem threeVertexGraph_maxDegree (t : ℕ) :
    maxDegree (threeVertexGraph t) = ((4 * t : ℕ) : ℕ∞) := by
  apply le_antisymm
  · exact maxDegree_le_of_forall fun x _ => (threeVertexGraph_degree t x).le
  · have h := degree_le_maxDegree (G := threeVertexGraph t) (x := 0) (Set.mem_univ _)
    rw [threeVertexGraph_degree] at h
    exact h

/-- The digon at vertex `a` formed by the parallel edges with indices `2 i` and `2 i + 1`. -/
def threeVertexDigon (t : ℕ) (a : Fin 3) (i : Fin t) :
    Graph.Walk.Cycle (G := threeVertexGraph t) where
  base := a
  walk :=
    Graph.Walk.cons (x := a) (y := a + 1) (z := a) (a, ⟨2 * i.val, by have := i.isLt; omega⟩)
      (Or.inl ⟨rfl, rfl⟩)
      (Graph.Walk.cons (x := a + 1) (y := a) (z := a) (a, ⟨2 * i.val + 1, by have := i.isLt; omega⟩)
        (Or.inr ⟨rfl, rfl⟩) (Graph.Walk.nil a))
  nonempty := by simp [Graph.Walk.length]
  trail := by
    simp [Graph.Walk.IsTrail, Graph.Walk.edges, Fin.ext_iff]
  simple := by
    simp [Graph.Walk.tails, aux_ne_succ a]

theorem digon_edges (t : ℕ) (a : Fin 3) (i : Fin t) :
    (threeVertexDigon t a i).walk.edges =
      [(a, ⟨2 * i.val, by have := i.isLt; omega⟩), (a, ⟨2 * i.val + 1, by have := i.isLt; omega⟩)] :=
  rfl

theorem digon_length (t : ℕ) (a : Fin 3) (i : Fin t) : (threeVertexDigon t a i).walk.length = 2 :=
  rfl

theorem mem_digon_edges_iff (t : ℕ) (a : Fin 3) (i : Fin t) (e : Fin 3 × Fin (2 * t)) :
    e ∈ (threeVertexDigon t a i).walk.edges ↔ e.1 = a ∧ e.2.val / 2 = i.val := by
  rw [digon_edges]
  rcases e with ⟨b, j⟩
  simp only [List.mem_cons, Prod.mk.injEq, Fin.ext_iff, List.not_mem_nil,
    or_false]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, by omega⟩
    · exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩
    have hj : j.val = 2 * i.val ∨ j.val = 2 * i.val + 1 := by omega
    rcases hj with hj | hj
    · exact Or.inl ⟨h1, hj⟩
    · exact Or.inr ⟨h1, hj⟩

/-- The `k`-th digon, indexed through `Fin 3 × Fin t ≃ Fin (3 * t)`. -/
def threeVertexCycle (t : ℕ) (k : Fin (3 * t)) : Graph.Walk.Cycle (G := threeVertexGraph t) :=
  threeVertexDigon t (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

theorem threeVertexCycle_length (t : ℕ) (k : Fin (3 * t)) :
    (threeVertexCycle t k).walk.length = 2 :=
  digon_length t _ _

theorem threeVertexCovers (t : ℕ) (e : Fin 3 × Fin (2 * t)) :
    e ∈ E(threeVertexGraph t) ↔ ∃ k : Fin (3 * t), e ∈ (threeVertexCycle t k).walk.edges := by
  constructor
  · intro _he
    refine ⟨finProdFinEquiv (e.1, ⟨e.2.val / 2, by have := e.2.isLt; omega⟩), ?_⟩
    rw [threeVertexCycle, Equiv.symm_apply_apply]
    exact (mem_digon_edges_iff t _ _ e).mpr ⟨rfl, rfl⟩
  · rintro ⟨k, hk⟩
    exact Graph.Walk.edge_mem_of_mem_edges (threeVertexCycle t k).walk hk

theorem threeVertexUnique (t : ℕ) {e : Fin 3 × Fin (2 * t)} {i j : Fin (3 * t)}
    (hi : e ∈ (threeVertexCycle t i).walk.edges) (hj : e ∈ (threeVertexCycle t j).walk.edges) :
    i = j := by
  have hi' := (mem_digon_edges_iff t _ _ e).mp hi
  have hj' := (mem_digon_edges_iff t _ _ e).mp hj
  have hsymm : finProdFinEquiv.symm i = finProdFinEquiv.symm j :=
    Prod.ext (hi'.1.symm.trans hj'.1) (Fin.ext (hi'.2.symm.trans hj'.2))
  exact finProdFinEquiv.symm.injective hsymm

/-- The `3 * t` digons form an even-cycle decomposition of the `6 * t` edges. -/
def threeVertexDecomposition (t : ℕ) : Graph.EvenCycleDecomposition (threeVertexGraph t) where
  count := 3 * t
  cycles := threeVertexCycle t
  even := fun k => by
    rw [threeVertexCycle_length]
    exact ⟨1, rfl⟩
  covers := fun e => threeVertexCovers t e
  unique := fun {_ _ _} hi hj => threeVertexUnique t hi hj

theorem threeVertexGraph_hasKECD (t : ℕ) : Graph.HasKECD (threeVertexGraph t) (3 * t) :=
  hasKECD_count (threeVertexDecomposition t)

/-- Any `k`-ecd of `threeVertexGraph t` has `3 * t ≤ k`. -/
theorem threeVertexGraph_three_mul_le (t : ℕ) {k : ℕ} (h : Graph.HasKECD (threeVertexGraph t) k) :
    3 * t ≤ k := by
  have h1 := hasKECD_half_card_le_palette h
  rw [threeVertexGraph_edge_card] at h1
  omega

theorem threeVertexGraph_isECDIndex (t : ℕ) : Graph.IsECDIndex (threeVertexGraph t) (3 * t) :=
  ⟨threeVertexGraph_hasKECD t, fun _ hl => threeVertexGraph_three_mul_le t hl⟩

/-- TVF03: the ecd index of `threeVertexGraph t` is `3 * t`. -/
theorem threeVertexGraph_ecdIndex (t : ℕ) : Graph.ecdIndex (threeVertexGraph t) = ((3 * t : ℕ) : ℕ∞) :=
  Graph.ecdIndex_eq_of_isECDIndex (threeVertexGraph_isECDIndex t)

/-- TVF04: `threeVertexGraph t` is `4 * t`-regular, has ecd index `3 * t`, maximum degree `4 * t`,
and satisfies `4 * index = 3 * maxDegree`. -/
theorem threeVertexGraph_regular_exact_index (t : ℕ) :
    (∀ v : Fin 3, (threeVertexGraph t).degree v = 4 * t) ∧
      Graph.IsECDIndex (threeVertexGraph t) (3 * t) ∧
      maxDegree (threeVertexGraph t) = ((4 * t : ℕ) : ℕ∞) ∧
      4 * Graph.ecdIndex (threeVertexGraph t) = 3 * maxDegree (threeVertexGraph t) := by
  refine ⟨threeVertexGraph_degree t, threeVertexGraph_isECDIndex t,
    threeVertexGraph_maxDegree t, ?_⟩
  rw [threeVertexGraph_ecdIndex, threeVertexGraph_maxDegree]
  norm_cast
  omega

end MECD
