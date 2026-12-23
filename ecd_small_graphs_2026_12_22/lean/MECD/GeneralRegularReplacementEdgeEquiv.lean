module

public import MECD.GeneralRegularReplacement
public import MECD.GeneralRegularReplacementGadget

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Edge correspondence for one replacement step
-/

namespace MECD.GeneralRegularReplacement

open Graph
open Classical

universe u v

variable {α : Type u} {β : Type v}

abbrev InsertionVertex (G : Graph α β) (k : ℕ) := Vertex G k ⊕ (Bool × Fin (2 * k))

abbrev InsertionEdge (G : Graph α β) (k : ℕ) :=
  ((Edge G k ⊕ (Fin (2 * k) × Fin (2 * k))) ⊕ Bool)

noncomputable def insertionGraph (G : Graph α β) (k : ℕ) [NeZero (2 * k)]
    (S : Finset (SeedEdge G)) (e : SeedEdge G) (he : e ∉ S) :
    Graph (InsertionVertex G k) (InsertionEdge G k) := by
  let hm : (stage G k S).IsLink (Sum.inl e)
      (Sum.inl (seedEnds G e).1) (Sum.inl (seedEnds G e).2) := by
    apply (stage_isLink_iff G k S (Sum.inl e) _ _).2
    refine ⟨?_, Or.inl ?_⟩
    · simpa [active] using he
    · simp [ends]
  let hh : (gadget (2 * k)).IsLink (0, 0) (false, 0) (true, 0) :=
    (gadget_isLink_iff (2 * k) (0, 0) (false, 0) (true, 0)).2
      (Or.inl ⟨rfl, rfl⟩)
  exact MECD.edgeInsertionGraph (stage G k S) (gadget (2 * k)) (Sum.inl e) (0, 0)
    (Sum.inl (seedEnds G e).1) (Sum.inl (seedEnds G e).2) (false, 0) (true, 0) hm hh

noncomputable def targetEdgeMap (G : Graph α β) (k : ℕ)
    (e : SeedEdge G) : Edge G k → InsertionEdge G k
  | .inl f => .inl (.inl (.inl f))
  | .inr (f, .inl b) =>
      if f = e then .inr b else .inl (.inl (.inr (f, .inl b)))
  | .inr (f, .inr ij) =>
      if f = e then .inl (.inr ij) else .inl (.inl (.inr (f, .inr ij)))

def insertionEdgeMap (G : Graph α β) (k : ℕ) (e : SeedEdge G) :
    InsertionEdge G k → Edge G k
  | .inl (.inl f) => f
  | .inl (.inr ij) => .inr (e, .inr ij)
  | .inr b => .inr (e, .inl b)

theorem targetEdgeMap_mem (G : Graph α β) (k : ℕ) [NeZero (2 * k)]
    (S : Finset (SeedEdge G)) (e : SeedEdge G) (he : e ∉ S)
    (f : Edge G k) (hf : active G k (insert e S) f) :
    targetEdgeMap G k e f ∈ E(insertionGraph G k S e he) := by
  classical
  cases f with
  | inl f =>
    simp [targetEdgeMap, insertionGraph, MECD.edgeInsertionGraph, stage, active,
      Finset.mem_insert] at hf ⊢
    exact ⟨hf.2, fun h => hf.1 h⟩
  | inr p =>
    rcases p with ⟨f, q⟩
    cases q with
    | inl b =>
      have hmem : f ∈ insert e S := by simpa [active] using hf
      by_cases hfe : f = e
      · subst f
        simp [targetEdgeMap, insertionGraph, MECD.edgeInsertionGraph, stage, active]
      · have hfs : f ∈ S := (Finset.mem_insert.mp hmem).resolve_left hfe
        simp [targetEdgeMap, hfe, insertionGraph, MECD.edgeInsertionGraph, stage, active, hfs]
    | inr ij =>
      have hmem : f ∈ insert e S := hf.1
      have hpair : ij ≠ (0, 0) := hf.2
      by_cases hfe : f = e
      · subst f
        simp [targetEdgeMap, insertionGraph, MECD.edgeInsertionGraph, stage, active, hpair]
      · have hfs : f ∈ S := (Finset.mem_insert.mp hmem).resolve_left hfe
        have hpair' : ij.1 = 0 → ij.2 ≠ 0 := by
          intro h₁ h₂
          exact hpair (Prod.ext h₁ h₂)
        simp [targetEdgeMap, hfe, insertionGraph, MECD.edgeInsertionGraph, stage, active,
          hfs]
        exact hpair'

theorem insertionEdgeMap_mem (G : Graph α β) (k : ℕ) [NeZero (2 * k)]
    (S : Finset (SeedEdge G)) (e : SeedEdge G) (he : e ∉ S)
    (f : InsertionEdge G k) (hf : f ∈ E(insertionGraph G k S e he)) :
    insertionEdgeMap G k e f ∈ E(stage G k (insert e S)) := by
  classical
  cases f with
  | inl f =>
    cases f with
    | inl f =>
      cases f with
      | inl e' =>
        simp [insertionEdgeMap, insertionGraph, MECD.edgeInsertionGraph, stage, active,
          Finset.mem_insert] at hf ⊢
        exact ⟨hf.2, hf.1⟩
      | inr p =>
        rcases p with ⟨e', q⟩
        cases q with
        | inl b =>
          simp [insertionEdgeMap, insertionGraph, MECD.edgeInsertionGraph, stage, active] at hf ⊢
          exact Or.inr hf
        | inr ij =>
          simp [insertionEdgeMap, insertionGraph, MECD.edgeInsertionGraph, stage, active] at hf ⊢
          exact ⟨Or.inr hf.1, hf.2⟩
    | inr ij =>
      simp [insertionEdgeMap, insertionGraph, MECD.edgeInsertionGraph, stage, active] at hf ⊢
      intro h0 h1
      exact hf (Prod.ext h0 h1)
  | inr b =>
    simp [insertionEdgeMap, stage, active]

/-- Actual edges in the next fixed-carrier stage correspond exactly to edges in edge insertion. -/
noncomputable def insertionEdgeEquiv (G : Graph α β) (k : ℕ) [NeZero (2 * k)]
    (S : Finset (SeedEdge G)) (e : SeedEdge G) (he : e ∉ S) :
    {f : Edge G k // f ∈ E(stage G k (insert e S))} ≃
      {f : InsertionEdge G k // f ∈ E(insertionGraph G k S e he)} where
  toFun := fun f => ⟨targetEdgeMap G k e f.1,
    targetEdgeMap_mem G k S e he f.1 (by simpa [stage] using f.2)⟩
  invFun := fun f => ⟨insertionEdgeMap G k e f.1,
    insertionEdgeMap_mem G k S e he f.1 f.2⟩
  left_inv := by
    intro f
    apply Subtype.ext
    change insertionEdgeMap G k e (targetEdgeMap G k e f.1) = f.1
    cases f.1 with
    | inl f => rfl
    | inr p =>
      rcases p with ⟨f, q⟩
      cases q with
      | inl b => by_cases h : f = e <;> simp [targetEdgeMap, insertionEdgeMap, h]
      | inr ij => by_cases h : f = e <;> simp [targetEdgeMap, insertionEdgeMap, h]
  right_inv := by
    intro f
    apply Subtype.ext
    rcases f with ⟨f, hf⟩
    cases f with
    | inl f =>
      cases f with
      | inl f =>
        cases f with
        | inl e' => rfl
        | inr p =>
          rcases p with ⟨e', q⟩
          cases q with
          | inl b =>
            have hmem : e' ∈ S := by
              simp [insertionGraph, MECD.edgeInsertionGraph, stage, active] at hf
              exact hf
            have hne : e' ≠ e := fun h => he (h ▸ hmem)
            simp [targetEdgeMap, insertionEdgeMap, hne]
          | inr ij =>
            have hmem : e' ∈ S := by
              simp [insertionGraph, MECD.edgeInsertionGraph, stage, active] at hf
              exact hf.1
            have hne : e' ≠ e := fun h => he (h ▸ hmem)
            simp [targetEdgeMap, insertionEdgeMap, hne]
      | inr ij => simp [targetEdgeMap, insertionEdgeMap]
    | inr b => simp [targetEdgeMap, insertionEdgeMap]

/-- The inverse edge equivalence uses the explicit edge-name transport. -/
theorem insertionEdgeEquiv_symm_apply_val (G : Graph α β) (k : ℕ) [NeZero (2 * k)]
    (S : Finset (SeedEdge G)) (e : SeedEdge G) (he : e ∉ S)
    (f : {f : InsertionEdge G k // f ∈ E(insertionGraph G k S e he)}) :
    ((insertionEdgeEquiv G k S e he).symm f).val = insertionEdgeMap G k e f.val := rfl

end MECD.GeneralRegularReplacement
