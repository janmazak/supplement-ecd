module

public import MECD.RegularReplacement
public import MECD.TwoEdgeCut

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Proper two-edge cuts in a replacement stage

The shore belonging to a replaced seed edge is its gadget vertex set. Its only boundary edges are
the two attaching edges. The helper `stage_innerEdges_shore_iff` records the exact internal edge
names on this shore, including the omitted `(0, 0)` pair.
-/

namespace MECD.RegularReplacement

open Graph

/-- Edges with both ends in a replacement gadget shore are exactly its active internal edges. -/
theorem stage_innerEdges_shore_iff (t : ℕ) (ht : 0 < t)
    (S : Finset (SeedEdge t)) (e : SeedEdge t) (he : e ∈ S) (f : Edge t) :
    f ∈ (stage t ht S).innerEdges (shore t e) ↔
      ∃ i j : Port t, (i, j) ≠ (zeroPort t ht, zeroPort t ht) ∧
        f = .inr (e, .inr (i, j)) := by
  constructor
  · rintro ⟨u, hu, v, hv, hlink⟩
    cases f with
    | inl s =>
        rcases hlink.2 with hshape | hshape
        · have hu' : u = Sum.inl s.1 := (congrArg Prod.fst hshape).symm
          subst u
          simp [shore] at hu
        · have hv' : v = Sum.inl s.1 := (congrArg Prod.fst hshape).symm
          subst v
          simp [shore] at hv
    | inr p =>
        rcases p with ⟨s, q⟩
        cases q with
        | inl b =>
            rcases hlink.2 with hshape | hshape
            · have hu' : u = .inl (if b then s.1 + 1 else s.1) :=
                (congrArg Prod.fst hshape).symm
              subst u
              simp [shore] at hu
            · have hv' : v = .inl (if b then s.1 + 1 else s.1) :=
                (congrArg Prod.fst hshape).symm
              subst v
              simp [shore] at hv
        | inr ij =>
            rcases hlink.2 with hshape | hshape
            · have hu' : u = .inr (s, (false, ij.1)) := (congrArg Prod.fst hshape).symm
              subst u
              have hs : s = e := by simpa [shore] using hu
              subst s
              refine ⟨ij.1, ij.2, ?_, rfl⟩
              simpa [active] using hlink.1.2
            · have hu' : u = .inr (s, (true, ij.2)) := (congrArg Prod.snd hshape).symm
              subst u
              have hs : s = e := by simpa [shore] using hu
              subst s
              refine ⟨ij.1, ij.2, ?_, rfl⟩
              simpa [active] using hlink.1.2
  · rintro ⟨i, j, hij, rfl⟩
    refine ⟨.inr (e, (false, i)), ?_, .inr (e, (true, j)), ?_, ?_⟩
    · exact ⟨false, i, rfl⟩
    · exact ⟨true, j, rfl⟩
    · apply (stage_isLink_iff t ht S (.inr (e, .inr (i, j))) _ _).2
      exact ⟨⟨he, hij⟩, Or.inl rfl⟩

/-- The shore of a replaced seed edge, with its two attaching edges as the cut. -/
noncomputable def stage_properCut (t : ℕ) (ht : 0 < t) (S : Finset (SeedEdge t))
    (e : SeedEdge t) (he : e ∈ S) :
    ProperTwoEdgeCutData (stage t ht S) (shore t e) := by
  let x₁ : Vertex t := .inr (e, (false, zeroPort t ht))
  let x₂ : Vertex t := .inr (e, (true, zeroPort t ht))
  let y₁ : Vertex t := .inl e.1
  let y₂ : Vertex t := .inl (e.1 + 1)
  let e₁ : Edge t := .inr (e, .inl false)
  let e₂ : Edge t := .inr (e, .inl true)
  refine
    { e₁ := e₁
      e₂ := e₂
      x₁ := x₁
      x₂ := x₂
      y₁ := y₁
      y₂ := y₂
      link₁ := ?_
      link₂ := ?_
      edges_ne := ?_
      x₁_mem := ?_
      x₂_mem := ?_
      y₁_mem := ?_
      y₂_mem := ?_
      x_ne := ?_
      y_ne := ?_
      cut := ?_
      subset := ?_
      finite_vertices := stage_finite_vertices t ht S
      finite_edges := stage_finite_edges t ht S
      loopless := stage_loopless t ht S }
  · apply Graph.IsLink.symm
    apply (stage_isLink_iff t ht S e₁ y₁ x₁).2
    exact ⟨by simp [e₁, active, he], Or.inl rfl⟩
  · apply Graph.IsLink.symm
    apply (stage_isLink_iff t ht S e₂ y₂ x₂).2
    exact ⟨by simp [e₂, active, he], Or.inl rfl⟩
  · simp [e₁, e₂]
  · exact ⟨false, zeroPort t ht, rfl⟩
  · exact ⟨true, zeroPort t ht, rfl⟩
  · constructor
    · simp [y₁, stage]
    · simp [y₁, shore]
  · constructor
    · simp [y₂, stage]
    · simp [y₂, shore]
  · simp [x₁, x₂]
  · intro h
    exact fin3_ne_succ e.1 (Sum.inl.inj h)
  · intro f u v hlink hne₁ hne₂
    have hshore : (ends t ht f).1 ∈ shore t e ↔ (ends t ht f).2 ∈ shore t e := by
      cases f with
      | inl s => simp [ends, shore]
      | inr p =>
          rcases p with ⟨s, q⟩
          cases q with
          | inl b =>
              by_cases hs : s = e
              · subst s
                cases b
                · exact False.elim (hne₁ rfl)
                · exact False.elim (hne₂ rfl)
              · simp [ends, shore, hs]
          | inr ij => simp [ends, shore]
    rcases hlink.2 with hshape | hshape
    · have hu' : u = (ends t ht f).1 := (congrArg Prod.fst hshape).symm
      have hv' : v = (ends t ht f).2 := (congrArg Prod.snd hshape).symm
      rw [hu', hv']
      exact hshore
    · have hv' : v = (ends t ht f).1 := (congrArg Prod.fst hshape).symm
      have hu' : u = (ends t ht f).2 := (congrArg Prod.snd hshape).symm
      rw [hu', hv']
      exact hshore.symm
  · intro v hv
    rcases hv with ⟨b, i, rfl⟩
    simp [stage, he]

end MECD.RegularReplacement
