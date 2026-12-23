module

public import MECD.PairedReductionForward
public import MECD.PairedReductionDistinctClauses

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Palette-preserving paired-reduction lift (P17, `prop:paired-reduction`)

When the two virtual edges have different colour classes, the two paths through the internal `K4`
give a palette-preserving lift. This is the distinct-class case of the paper's paired-reduction
proposition.
-/

namespace MECD

open Graph
open scoped Classical

universe u v w

namespace FourPoleData

variable {α : Type u} {β : Type v} {G : Graph α β}
variable (D : FourPoleData G)

/-- Colour the two paths through the internal `K4` by their corresponding virtual-edge colours. -/
noncomputable def liftDistinctColour (p q : Fin 4 × Fin 4)
    (g : β ⊕ Bool → ℕ × Bool) (e : β) : ℕ × Bool :=
  if e = D.d p.1 ∨ e = D.d p.2 then g (Sum.inr false)
  else if e = D.d q.1 ∨ e = D.d q.2 then g (Sum.inr true)
  else if e = D.k p.1 q.1 then ((g (Sum.inr false)).1, !(g (Sum.inr false)).2)
  else if e = D.k q.1 q.2 then ((g (Sum.inr false)).1, (g (Sum.inr false)).2)
  else if e = D.k p.2 q.2 then ((g (Sum.inr false)).1, !(g (Sum.inr false)).2)
  else if e = D.k p.1 q.2 then ((g (Sum.inr true)).1, !(g (Sum.inr true)).2)
  else if e = D.k p.1 p.2 then ((g (Sum.inr true)).1, (g (Sum.inr true)).2)
  else if e = D.k p.2 q.1 then ((g (Sum.inr true)).1, !(g (Sum.inr true)).2)
  else g (Sum.inl e)

theorem liftDistinctColour_d {p q : Fin 4 × Fin 4} (hp : IsPairing p q)
    (g : β ⊕ Bool → ℕ × Bool) :
    D.liftDistinctColour p q g (D.d p.1) = g (Sum.inr false) ∧
    D.liftDistinctColour p q g (D.d p.2) = g (Sum.inr false) ∧
    D.liftDistinctColour p q g (D.d q.1) = g (Sum.inr true) ∧
    D.liftDistinctColour p q g (D.d q.2) = g (Sum.inr true) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  have hne (i j : Fin 4) (hij : i ≠ j) : D.d i ≠ D.d j := D.d_ne_d hij
  constructor
  · simp [liftDistinctColour]
  constructor
  · simp [liftDistinctColour, hne p.2 p.1 h1.symm]
  constructor
  · simp [liftDistinctColour, hne q.1 p.1 h3.symm, hne q.1 p.2 h5.symm]
  · simp [liftDistinctColour, hne q.2 p.1 h4.symm, hne q.2 p.2 h6.symm,
      hne q.2 q.1 h2.symm]

theorem liftDistinctColour_internal {p q : Fin 4 × Fin 4} (hp : IsPairing p q)
    (g : β ⊕ Bool → ℕ × Bool) :
    D.liftDistinctColour p q g (D.k p.1 q.1) =
        ((g (Sum.inr false)).1, !(g (Sum.inr false)).2) ∧
    D.liftDistinctColour p q g (D.k q.1 q.2) = g (Sum.inr false) ∧
    D.liftDistinctColour p q g (D.k p.2 q.2) =
        ((g (Sum.inr false)).1, !(g (Sum.inr false)).2) ∧
    D.liftDistinctColour p q g (D.k p.1 q.2) =
        ((g (Sum.inr true)).1, !(g (Sum.inr true)).2) ∧
    D.liftDistinctColour p q g (D.k p.1 p.2) = g (Sum.inr true) ∧
    D.liftDistinctColour p q g (D.k p.2 q.1) =
        ((g (Sum.inr true)).1, !(g (Sum.inr true)).2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  have dnk (i j l : Fin 4) (hjl : j ≠ l) : D.d i ≠ D.k j l := D.d_ne_k i j l hjl
  -- The six internal edges are pairwise distinct by the pairing hypotheses.
  have e1 : D.k p.1 q.1 ≠ D.d p.1 := (dnk p.1 p.1 q.1 h3).symm
  have e2 : D.k p.1 q.1 ≠ D.d p.2 := (dnk p.2 p.1 q.1 h3).symm
  have e3 : D.k p.1 q.1 ≠ D.d q.1 := (dnk q.1 p.1 q.1 h3).symm
  have e4 : D.k p.1 q.1 ≠ D.d q.2 := (dnk q.2 p.1 q.1 h3).symm
  have e01 : D.k p.1 q.1 ≠ D.k q.1 q.2 := by
    apply D.k_ne_k h3 h2
    intro h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  have e02 : D.k p.1 q.1 ≠ D.k p.2 q.2 := by
    apply D.k_ne_k h3 h6
    intro h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  have e03 : D.k p.1 q.1 ≠ D.k p.1 q.2 := by
    apply D.k_ne_k h3 h4
    intro h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  have e04 : D.k p.1 q.1 ≠ D.k p.1 p.2 := by
    apply D.k_ne_k h3 h1
    intro h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  have e05 : D.k p.1 q.1 ≠ D.k p.2 q.1 := by
    apply D.k_ne_k h3 h5
    intro h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  have e12 : D.k q.1 q.2 ≠ D.k p.2 q.2 := by
    apply D.k_ne_k h2 h6
    intro h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  have e13 : D.k q.1 q.2 ≠ D.k p.1 q.2 := by
    apply D.k_ne_k h2 h4
    intro h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  have e14 : D.k q.1 q.2 ≠ D.k p.1 p.2 := by
    apply D.k_ne_k h2 h1
    intro h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  have e15 : D.k q.1 q.2 ≠ D.k p.2 q.1 := by
    apply D.k_ne_k h2 h5
    intro h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  have e23 : D.k p.2 q.2 ≠ D.k p.1 q.2 := by
    apply D.k_ne_k h6 h4
    intro h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  have e24 : D.k p.2 q.2 ≠ D.k p.1 p.2 := by
    apply D.k_ne_k h6 h1
    intro h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  have e25 : D.k p.2 q.2 ≠ D.k p.2 q.1 := by
    apply D.k_ne_k h6 h5
    intro h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  have e34 : D.k p.1 q.2 ≠ D.k p.1 p.2 := by
    apply D.k_ne_k h4 h1
    intro h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  have e35 : D.k p.1 q.2 ≠ D.k p.2 q.1 := by
    apply D.k_ne_k h4 h5
    intro h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  have e45 : D.k p.1 p.2 ≠ D.k p.2 q.1 := by
    apply D.k_ne_k h1 h5
    intro h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  have ec1 : D.liftDistinctColour p q g (D.k p.1 q.1) =
      ((g (Sum.inr false)).1, !(g (Sum.inr false)).2) := by
    simp [liftDistinctColour, e1, e2, e3, e4]
  have dp1_c : D.k q.1 q.2 ≠ D.d p.1 := (D.d_ne_k p.1 q.1 q.2 h2).symm
  have dp2_c : D.k q.1 q.2 ≠ D.d p.2 := (D.d_ne_k p.2 q.1 q.2 h2).symm
  have dq1_c : D.k q.1 q.2 ≠ D.d q.1 := (D.d_ne_k q.1 q.1 q.2 h2).symm
  have dq2_c : D.k q.1 q.2 ≠ D.d q.2 := (D.d_ne_k q.2 q.1 q.2 h2).symm
  have dp1_b : D.k p.2 q.2 ≠ D.d p.1 := (D.d_ne_k p.1 p.2 q.2 h6).symm
  have dp2_b : D.k p.2 q.2 ≠ D.d p.2 := (D.d_ne_k p.2 p.2 q.2 h6).symm
  have dq1_b : D.k p.2 q.2 ≠ D.d q.1 := (D.d_ne_k q.1 p.2 q.2 h6).symm
  have dq2_b : D.k p.2 q.2 ≠ D.d q.2 := (D.d_ne_k q.2 p.2 q.2 h6).symm
  have dp1_d : D.k p.1 q.2 ≠ D.d p.1 := (D.d_ne_k p.1 p.1 q.2 h4).symm
  have dp2_d : D.k p.1 q.2 ≠ D.d p.2 := (D.d_ne_k p.2 p.1 q.2 h4).symm
  have dq1_d : D.k p.1 q.2 ≠ D.d q.1 := (D.d_ne_k q.1 p.1 q.2 h4).symm
  have dq2_d : D.k p.1 q.2 ≠ D.d q.2 := (D.d_ne_k q.2 p.1 q.2 h4).symm
  have dp1_e : D.k p.1 p.2 ≠ D.d p.1 := (D.d_ne_k p.1 p.1 p.2 h1).symm
  have dp2_e : D.k p.1 p.2 ≠ D.d p.2 := (D.d_ne_k p.2 p.1 p.2 h1).symm
  have dq1_e : D.k p.1 p.2 ≠ D.d q.1 := (D.d_ne_k q.1 p.1 p.2 h1).symm
  have dq2_e : D.k p.1 p.2 ≠ D.d q.2 := (D.d_ne_k q.2 p.1 p.2 h1).symm
  have dp1_f : D.k p.2 q.1 ≠ D.d p.1 := (D.d_ne_k p.1 p.2 q.1 h5).symm
  have dp2_f : D.k p.2 q.1 ≠ D.d p.2 := (D.d_ne_k p.2 p.2 q.1 h5).symm
  have dq1_f : D.k p.2 q.1 ≠ D.d q.1 := (D.d_ne_k q.1 p.2 q.1 h5).symm
  have dq2_f : D.k p.2 q.1 ≠ D.d q.2 := (D.d_ne_k q.2 p.2 q.1 h5).symm
  have ec2 : D.liftDistinctColour p q g (D.k q.1 q.2) = g (Sum.inr false) := by
    simp [liftDistinctColour, dp1_c, dp2_c, dq1_c, dq2_c, e01.symm]
  have ec3 : D.liftDistinctColour p q g (D.k p.2 q.2) =
      ((g (Sum.inr false)).1, !(g (Sum.inr false)).2) := by
    simp [liftDistinctColour, dp1_b, dp2_b, dq1_b, dq2_b, e02.symm, e12.symm]
  have ec4 : D.liftDistinctColour p q g (D.k p.1 q.2) =
      ((g (Sum.inr true)).1, !(g (Sum.inr true)).2) := by
    simp [liftDistinctColour, dp1_d, dp2_d, dq1_d, dq2_d, e03.symm, e13.symm, e23.symm]
  have ec5 : D.liftDistinctColour p q g (D.k p.1 p.2) = g (Sum.inr true) := by
    simp [liftDistinctColour, dp1_e, dp2_e, dq1_e, dq2_e, e04.symm, e14.symm, e24.symm, e34.symm]
  have ec6 : D.liftDistinctColour p q g (D.k p.2 q.1) =
      ((g (Sum.inr true)).1, !(g (Sum.inr true)).2) := by
    simp [liftDistinctColour, dp1_f, dp2_f, dq1_f, dq2_f, e05.symm, e15.symm, e25.symm,
      e35.symm, e45.symm]
  exact ⟨ec1, ec2, ec3, ec4, ec5, ec6⟩

theorem liftDistinctColour_nonhedge {p q : Fin 4 × Fin 4} (hp : IsPairing p q)
    (g : β ⊕ Bool → ℕ × Bool) {e : β} (hnh : ¬ D.IsHedge e) :
    D.liftDistinctColour p q g e = g (Sum.inl e) := by
  have hnd : ∀ i, e ≠ D.d i := fun i he => hnh (Or.inl ⟨i, he⟩)
  have hnk : ∀ i j, i ≠ j → e ≠ D.k i j := fun i j hij he => hnh (Or.inr ⟨i, j, hij, he⟩)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  simp [liftDistinctColour, hnd, hnk _ _ h1, hnk _ _ h2, hnk _ _ h3, hnk _ _ h4,
    hnk _ _ h5, hnk _ _ h6]

theorem localECDColoring_lift_distinctClasses {p q : Fin 4 × Fin 4} (hp : IsPairing p q)
    {k : ℕ} {g : β ⊕ Bool → ℕ × Bool} (hvp : D.v p.1 ≠ D.v p.2)
    (hvq : D.v q.1 ≠ D.v q.2)
    (hdist : (g (Sum.inr false)).1 ≠ (g (Sum.inr true)).1)
    (hg : LocalECDColoring (D.reduced p q) k g) :
    ∃ f : β → ℕ × Bool, LocalECDColoring G k f := by
  let f := D.liftDistinctColour p q g
  have hd := D.liftDistinctColour_d hp g
  have hc := D.liftDistinctColour_internal hp g
  have hcp : (g (Sum.inr false)).1 < k :=
    hg.2.2 _ ⟨D.v p.1, D.v p.2, D.reduced_isLink_inr_false.mpr (Or.inl ⟨rfl, rfl⟩)⟩
  have hcq : (g (Sum.inr true)).1 < k :=
    hg.2.2 _ ⟨D.v q.1, D.v q.2, D.reduced_isLink_inr_true.mpr (Or.inl ⟨rfl, rfl⟩)⟩
  have hlocal : ∀ v, ClausesAt G f v := by
    intro v
    by_cases hX : v ∈ Set.range D.X
    · obtain ⟨i, rfl⟩ := hX
      exact D.clausesAt_distinctLift_internal hp (f := f)
        (a := g (Sum.inr false)) (b := g (Sum.inr true)) hdist hd hc i
    · apply (clauses_transfer (φ := D.liftPhi p q) (f := f) (g := g)
        (h1 := fun e he => ⟨D.liftPhi_inc hp hX e he, ?_⟩)
        (h2 := fun e he => D.liftPhi_surj hp e he)
        (h3 := fun e e' he he' hφ => D.liftPhi_inj hp hX hvp hvq he he' hφ)).mpr
        ⟨hg.1 v, hg.2.1 v⟩
      · by_cases c1 : e = D.d p.1 ∨ e = D.d p.2
        · rcases c1 with rfl | rfl
          · simp [f, D.liftDistinctColour_d hp g, D.liftPhi_dp1]
          · simp [f, D.liftDistinctColour_d hp g, D.liftPhi_dp2]
        · by_cases c2 : e = D.d q.1 ∨ e = D.d q.2
          · rcases c2 with rfl | rfl
            · simpa [f, D.liftPhi_dq1 hp] using hd.2.2.1
            · simpa [f, D.liftPhi_dq2 hp] using hd.2.2.2
          · have hnh : ¬ D.IsHedge e := by
              intro hh
              have kout : ∀ i j, i ≠ j → G.Inc (D.k i j) v → v ∈ Set.range D.X := by
                intro i j hij hinc
                rcases D.k_inc_X hij hinc with h | h
                · exact ⟨i, h.symm⟩
                · exact ⟨j, h.symm⟩
              rcases D.hedge_cases hp hh with h | h | h | h | h | h | h | h | h | h
              · exact c1 (Or.inl h)
              · exact c1 (Or.inr h)
              · exact c2 (Or.inl h)
              · exact c2 (Or.inr h)
              · rw [h] at he; exact hX (kout _ _ hp.1 he)
              · rw [h] at he; exact hX (kout _ _ hp.2.1 he)
              · rw [h] at he; exact hX (kout _ _ hp.2.2.1 he)
              · rw [h] at he; exact hX (kout _ _ hp.2.2.2.2.2 he)
              · rw [h] at he; exact hX (kout _ _ hp.2.2.2.1 he)
              · rw [h] at he; exact hX (kout _ _ hp.2.2.2.2.1 he)
            change D.liftDistinctColour p q g e = g (D.liftPhi p q e)
            rw [D.liftDistinctColour_nonhedge hp g hnh, D.liftPhi_nonhedge hp hnh]
  refine ⟨f, ?_, ?_, ?_⟩
  · intro v e e' he he' hne hcol
    exact (hlocal v).1 e e' he he' hne hcol
  · intro v e he
    exact (hlocal v).2 e he
  · intro e he
    obtain ⟨x, y, hxy⟩ := Graph.exists_isLink_of_mem_edgeSet he
    by_cases hhedge : D.IsHedge e
    · rcases D.hedge_cases hp hhedge with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa [f, hd.1] using hcp
      · simpa [f, hd.2.1] using hcp
      · simpa [f, hd.2.2.1] using hcq
      · simpa [f, hd.2.2.2] using hcq
      · simpa [f, hc.2.2.2.2.1] using hcq
      · simpa [f, hc.2.1] using hcp
      · simpa [f, hc.1] using hcp
      · simpa [f, hc.2.2.1] using hcp
      · simpa [f, hc.2.2.2.1] using hcq
      · simpa [f, hc.2.2.2.2.2] using hcq
    · change (D.liftDistinctColour p q g e).1 < k
      rw [D.liftDistinctColour_nonhedge hp g hhedge]
      exact hg.2.2 _ ⟨x, y, (D.reduced_isLink_inl (p := p) (q := q)).mpr ⟨hxy, hhedge⟩⟩

end FourPoleData

end MECD
