module

public import MECD.Core

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Paired reductions of a 4-pole (P17, `prop:paired-reduction`), shared-`Graph` form

Paper: `prop:paired-reduction` (paired reductions `G_12, G_13, G_14` of a graph containing `H`).
The 4-pole is data on the shared `Graph`:

* `X i` (`i : Fin 4`): the four internal vertices, pairwise distinct; `k i j` (`i ≠ j`): the six
  edges of the internal `K4`; `d i`: the dangling edge from `X i` to the exterior end `v i ∉ X`.
* Closure: every edge at `X i` is `d i` or a K4 edge `k i j`.

`FourPoleData.reduced D p q` is `G − H` with two fresh virtual edges: the first joins the exterior
ends of the pair `p`, the second those of `q`. Virtual edges carry the identities `Sum.inr b`
(`b : Bool`), so parallel virtual edges and loops (`v i = v j` for a pair) are allowed; a loop is
an ill-formed case handled by looplessness (an ecd of a graph with a loop does not exist). The three
paired reductions of the paper are `reduced D (0,1) (2,3)`, `reduced D (0,2) (1,3)`,
`reduced D (0,3) (1,2)`.
-/

namespace MECD

open Graph

universe u w

/-- A 4-pole inside a graph: four distinct internal vertices spanning a `K4` with dangling edges,
and the closure property that every edge at an internal vertex is dangling or internal. -/
structure FourPoleData {α : Type u} {β : Type w} (G : Graph α β) where
  X : Fin 4 → α
  v : Fin 4 → α
  d : Fin 4 → β
  k : Fin 4 → Fin 4 → β
  X_injective : Function.Injective X
  d_link : ∀ i, G.IsLink (d i) (v i) (X i)
  k_link : ∀ i j, i ≠ j → G.IsLink (k i j) (X i) (X j)
  k_comm : ∀ i j, k i j = k j i
  v_ne_X : ∀ i j, v i ≠ X j
  closure : ∀ i e y, G.IsLink e (X i) y → e = d i ∨ ∃ j, j ≠ i ∧ e = k i j
  d_inj : Function.Injective d
  k_inj : ∀ i j l m, i ≠ j → l ≠ m → k i j = k l m → (i = l ∧ j = m) ∨ (i = m ∧ j = l)

namespace FourPoleData

variable {α : Type u} {β : Type w} {G : Graph α β}

/-- The edges of the 4-pole: dangling edges and internal `K4` edges. -/
def IsHedge (D : FourPoleData G) (e : β) : Prop :=
  (∃ i, e = D.d i) ∨ ∃ i j, i ≠ j ∧ e = D.k i j

/-- Link relation of the reduction: `G` minus the 4-pole, plus two virtual edges (`Sum.inr false`
for the pair `p`, `Sum.inr true` for the pair `q`). -/
def reducedLink (D : FourPoleData G) (p q : Fin 4 × Fin 4) : β ⊕ Bool → α → α → Prop
  | Sum.inl e, x, y => G.IsLink e x y ∧ ¬ D.IsHedge e
  | Sum.inr b, x, y =>
      (x = D.v (if b then q else p).1 ∧ y = D.v (if b then q else p).2) ∨
        (x = D.v (if b then q else p).2 ∧ y = D.v (if b then q else p).1)

theorem v_mem_vertexSet (D : FourPoleData G) (i : Fin 4) :
    D.v i ∈ G.vertexSet \ Set.range D.X := by
  refine ⟨G.left_mem_of_isLink (D.d_link i), ?_⟩
  rintro ⟨j, hj⟩
  exact D.v_ne_X i j hj.symm

/-- The reduction of `G` by the 4-pole `D` with virtual pairs `p` and `q`. -/
def reduced (D : FourPoleData G) (p q : Fin 4 × Fin 4) : Graph α (β ⊕ Bool) where
  vertexSet := G.vertexSet \ Set.range D.X
  IsLink := D.reducedLink p q
  isLink_symm := fun e _ => ⟨fun x y h => by
    cases e with
    | inl e => exact ⟨h.1.symm, h.2⟩
    | inr b =>
      exact h.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro e x y v' w h h'
    cases e with
    | inl e => exact G.eq_or_eq_of_isLink_of_isLink h.1 h'.1
    | inr b =>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | exact Or.inl rfl | exact Or.inr rfl
  left_mem_of_isLink := by
    intro e x y h
    cases e with
    | inl e =>
      refine ⟨G.left_mem_of_isLink h.1, ?_⟩
      rintro ⟨i, rfl⟩
      rcases D.closure i e y h.1 with he | ⟨j, hji, he⟩
      · exact h.2 (Or.inl ⟨i, he⟩)
      · exact h.2 (Or.inr ⟨i, j, hji.symm, he⟩)
    | inr b =>
      rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact D.v_mem_vertexSet _
      · exact D.v_mem_vertexSet _

end FourPoleData

end MECD
