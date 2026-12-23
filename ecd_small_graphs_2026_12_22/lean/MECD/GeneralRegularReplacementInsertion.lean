module

public import MECD.GeneralRegularReplacement
public import MECD.GeneralRegularReplacementGadget
public import MECD.EdgeInsertion

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# One replacement step

Replacing one edge in a stage is the edge-insertion operation applied to that stage and a
complete bipartite gadget. The explicit incidence equivalence below identifies the resulting
edge-insertion graph with the next fixed-carrier stage.
-/

namespace MECD.GeneralRegularReplacement

open Graph
open Classical

universe u v

variable {α : Type u} {β : Type v}

noncomputable def insertionVertexEquiv (G : Graph α β) (k : ℕ)
    [NeZero (2 * k)] (S : Finset (SeedEdge G)) (e : SeedEdge G) (he : e ∉ S)
    (hm : (stage G k S).IsLink (Sum.inl e)
      (Sum.inl (seedEnds G e).1) (Sum.inl (seedEnds G e).2)) :
    {z : Vertex G k ⊕ (Bool × Fin (2 * k)) //
      z ∈ V(MECD.edgeInsertionGraph (stage G k S) (gadget (2 * k))
        (Sum.inl e) (0, 0) (Sum.inl (seedEnds G e).1) (Sum.inl (seedEnds G e).2)
        (false, 0) (true, 0) hm ((gadget_isLink_iff (2 * k) (0, 0) (false, 0) (true, 0)).2
          (Or.inl ⟨rfl, rfl⟩)))} ≃
      {z : Vertex G k // z ∈ V(stage G k (insert e S))} := by
  let toVertex :
      {z : Vertex G k ⊕ (Bool × Fin (2 * k)) //
        z ∈ V(MECD.edgeInsertionGraph (stage G k S) (gadget (2 * k))
          (Sum.inl e) (0, 0) (Sum.inl (seedEnds G e).1) (Sum.inl (seedEnds G e).2)
          (false, 0) (true, 0) hm ((gadget_isLink_iff (2 * k) (0, 0) (false, 0) (true, 0)).2
            (Or.inl ⟨rfl, rfl⟩)))} →
      {z : Vertex G k // z ∈ V(stage G k (insert e S))} := fun z => by
    rcases z with ⟨z, hz⟩
    cases z with
    | inl z =>
      have hz' : z ∈ V(stage G k S) := by
        change (∃ v ∈ V(stage G k S), Sum.inl z = Sum.inl v) ∨
          (∃ w ∈ V(gadget (2 * k)), Sum.inl z = Sum.inr w) at hz
        rcases hz with ⟨v, hv, heq⟩ | ⟨w, hw, heq⟩
        · exact Sum.inl.inj heq ▸ hv
        · exact (Sum.inl_ne_inr heq).elim
      have hnew : z ∈ V(stage G k (insert e S)) := by
        cases z with
        | inl x => simpa [stage] using hz'
        | inr p =>
          rcases p with ⟨f, b, i⟩
          change f ∈ S at hz'
          change f ∈ insert e S
          exact Finset.mem_insert_of_mem hz'
      exact ⟨z, hnew⟩
    | inr z => exact ⟨Sum.inr (e, z), by simp [stage]⟩
  have toVertex_val (z : {z : Vertex G k ⊕ (Bool × Fin (2 * k)) //
      z ∈ V(MECD.edgeInsertionGraph (stage G k S) (gadget (2 * k))
        (Sum.inl e) (0, 0) (Sum.inl (seedEnds G e).1) (Sum.inl (seedEnds G e).2)
        (false, 0) (true, 0) hm ((gadget_isLink_iff (2 * k) (0, 0) (false, 0) (true, 0)).2
          (Or.inl ⟨rfl, rfl⟩)))}) :
      (toVertex z).val = Sum.elim id (fun p => Sum.inr (e, p)) z.val := by
    rcases z with ⟨z, hz⟩
    cases z <;> rfl
  have hbij : Function.Bijective toVertex := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      have hv := congrArg Subtype.val hxy
      rw [toVertex_val x, toVertex_val y] at hv
      rcases x with ⟨x, hx⟩
      rcases y with ⟨y, hy⟩
      cases x with
      | inl x =>
        cases y with
        | inl y =>
          simp only [Sum.elim_inl] at hv
          exact congrArg Sum.inl (by simpa using hv)
        | inr q =>
          simp only [Sum.elim_inl, Sum.elim_inr] at hv
          cases x with
          | inl a => exact (Sum.inl_ne_inr hv).elim
          | inr p =>
            have hEq := Sum.inr.inj hv
            have hfs : p.1 ∈ S := by
              have hM : Sum.inr p ∈ V(stage G k S) := by
                change (∃ v ∈ V(stage G k S), Sum.inl (Sum.inr p) = Sum.inl v) ∨
                  (∃ w ∈ V(gadget (2 * k)), Sum.inl (Sum.inr p) = Sum.inr w) at hx
                rcases hx with ⟨v, hv, heq⟩ | ⟨w, hw, heq⟩
                · exact Sum.inl.inj heq ▸ hv
                · exact (Sum.inl_ne_inr heq).elim
              change p.1 ∈ S at hM
              exact hM
            have heS : e ∈ S := by
              have hfst : p.1 = e := by simpa using congrArg Prod.fst hEq
              rw [← hfst]
              exact hfs
            exact (he heS).elim
      | inr q =>
        cases y with
        | inl y =>
          simp only [Sum.elim_inl, Sum.elim_inr] at hv
          cases y with
          | inl a => exact (Sum.inr_ne_inl hv).elim
          | inr p =>
            have hEq := Sum.inr.inj hv
            have hfs : p.1 ∈ S := by
              have hM : Sum.inr p ∈ V(stage G k S) := by
                change (∃ v ∈ V(stage G k S), Sum.inl (Sum.inr p) = Sum.inl v) ∨
                  (∃ w ∈ V(gadget (2 * k)), Sum.inl (Sum.inr p) = Sum.inr w) at hy
                rcases hy with ⟨v, hv, heq⟩ | ⟨w, hw, heq⟩
                · exact Sum.inl.inj heq ▸ hv
                · exact (Sum.inl_ne_inr heq).elim
              change p.1 ∈ S at hM
              exact hM
            have heS : e ∈ S := by
              have hfst : e = p.1 := by simpa using congrArg Prod.fst hEq
              rw [← hfst] at hfs
              exact hfs
            exact (he heS).elim
        | inr r =>
          simp only [Sum.elim_inr] at hv
          exact congrArg Sum.inr (congrArg Prod.snd (Sum.inr.inj hv))
    · intro y
      rcases y with ⟨y, hy⟩
      cases y with
      | inl x =>
        refine ⟨⟨Sum.inl (Sum.inl x), ?_⟩, ?_⟩
        · change (∃ v ∈ V(stage G k S), Sum.inl (Sum.inl x) = Sum.inl v) ∨
            (∃ w ∈ V(gadget (2 * k)), Sum.inl (Sum.inl x) = Sum.inr w)
          exact Or.inl ⟨Sum.inl x, by simpa [stage] using hy, rfl⟩
        · apply Subtype.ext
          change Sum.elim id (fun p => Sum.inr (e, p)) (Sum.inl (Sum.inl x)) = Sum.inl x
          rfl
      | inr p =>
        rcases p with ⟨f, q⟩
        change f ∈ insert e S at hy
        by_cases hfe : f = e
        · subst f
          refine ⟨⟨Sum.inr q, ?_⟩, ?_⟩
          · change (∃ v ∈ V(stage G k S), Sum.inr q = Sum.inl v) ∨
              (∃ w ∈ V(gadget (2 * k)), Sum.inr q = Sum.inr w)
            exact Or.inr ⟨q, Set.mem_univ q, rfl⟩
          · apply Subtype.ext
            change Sum.elim id (fun p => Sum.inr (e, p)) (Sum.inr q) = Sum.inr (e, q)
            rfl
        · have hfs : f ∈ S := (Finset.mem_insert.mp hy).resolve_left hfe
          refine ⟨⟨Sum.inl (Sum.inr (f, q)), ?_⟩, ?_⟩
          · change (∃ v ∈ V(stage G k S), Sum.inl (Sum.inr (f, q)) = Sum.inl v) ∨
              (∃ w ∈ V(gadget (2 * k)), Sum.inl (Sum.inr (f, q)) = Sum.inr w)
            exact Or.inl ⟨Sum.inr (f, q), by simp [stage, hfs], rfl⟩
          · apply Subtype.ext
            change Sum.elim id (fun p => Sum.inr (e, p))
              (Sum.inl (Sum.inr (f, q))) = Sum.inr (f, q)
            rfl
  exact Equiv.ofBijective toVertex hbij

/-- The vertex equivalence acts on names by retaining old-stage vertices and tagging gadget
vertices with the newly replaced edge. -/
theorem insertionVertexEquiv_apply_val (G : Graph α β) (k : ℕ) [NeZero (2 * k)]
    (S : Finset (SeedEdge G)) (e : SeedEdge G) (he : e ∉ S)
    (hm : (stage G k S).IsLink (Sum.inl e)
      (Sum.inl (seedEnds G e).1) (Sum.inl (seedEnds G e).2))
    (z : {z : Vertex G k ⊕ (Bool × Fin (2 * k)) //
      z ∈ V(MECD.edgeInsertionGraph (stage G k S) (gadget (2 * k))
        (Sum.inl e) (0, 0) (Sum.inl (seedEnds G e).1) (Sum.inl (seedEnds G e).2)
        (false, 0) (true, 0) hm ((gadget_isLink_iff (2 * k) (0, 0) (false, 0) (true, 0)).2
          (Or.inl ⟨rfl, rfl⟩)))}) :
    ((insertionVertexEquiv G k S e he hm) z).val =
      Sum.elim id (fun p => Sum.inr (e, p)) z.val := by
  rcases z with ⟨z, hz⟩
  cases z <;> rfl

end MECD.GeneralRegularReplacement

end
