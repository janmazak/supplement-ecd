module

public import MECD.PairedReductionForward

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Palette-preserving paired-reduction lift

Paper: `prop:paired-reduction`. This proves the case where the two virtual edges have
the same colour class. The four-cycle left inside the split `K5` then uses another class among
`0` and `1`.
-/

namespace MECD

open Graph

universe u v

namespace FourPoleData

variable {α : Type u} {β : Type v} {G : Graph α β}
variable (D : FourPoleData G)

theorem liftNewClass_same_lt_two (c : ℕ) : liftNewClass c c < 2 := by
  unfold liftNewClass
  by_cases hc : c = 0
  · simp [hc]
  · simp [hc]

/-- Palette-preserving lift for the equal-colour case in `prop:paired-reduction`. -/
theorem localECDColoring_lift_sameClass {p q : Fin 4 × Fin 4} (hp : IsPairing p q) {k : ℕ}
    (hk : 2 ≤ k) {g : β ⊕ Bool → ℕ × Bool} (hvp : D.v p.1 ≠ D.v p.2)
    (hvq : D.v q.1 ≠ D.v q.2) (hsame : (g (Sum.inr false)).1 = (g (Sum.inr true)).1)
    (hg : LocalECDColoring (D.reduced p q) k g) :
    LocalECDColoring G k (D.liftColour p q g) := by
  have hlift := D.localECDColoring_lift hp hvp hvq hg
  obtain ⟨g1, g2, g3⟩ := hg
  have hcp : (g (Sum.inr false)).1 < k :=
    g3 _ ⟨D.v p.1, D.v p.2, (D.reduced_isLink_inr_false).mpr (Or.inl ⟨rfl, rfl⟩)⟩
  have hcq : (g (Sum.inr true)).1 < k :=
    g3 _ ⟨D.v q.1, D.v q.2, (D.reduced_isLink_inr_true).mpr (Or.inl ⟨rfl, rfl⟩)⟩
  refine ⟨hlift.1, hlift.2.1, ?_⟩
  intro e he
  obtain ⟨x, y, hxy⟩ := Graph.exists_isLink_of_mem_edgeSet he
  by_cases hnh : D.IsHedge e
  · rcases hedge_cases D hp hnh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [D.liftColour_dp1]
      exact hcp
    · rw [D.liftColour_dp2]
      exact hcp
    · rw [D.liftColour_dq1 hp]
      exact hcq
    · rw [D.liftColour_dq2 hp]
      exact hcq
    · rw [D.liftColour_kp hp]
      exact hcp
    · rw [D.liftColour_kq hp]
      exact hcq
    · rw [D.liftColour_c1 hp, hsame]
      exact lt_of_lt_of_le (liftNewClass_same_lt_two _) hk
    · rw [D.liftColour_c2 hp, hsame]
      exact lt_of_lt_of_le (liftNewClass_same_lt_two _) hk
    · rw [D.liftColour_c3 hp, hsame]
      exact lt_of_lt_of_le (liftNewClass_same_lt_two _) hk
    · rw [D.liftColour_c4 hp, hsame]
      exact lt_of_lt_of_le (liftNewClass_same_lt_two _) hk
  · rw [D.liftColour_nonhedge hp g hnh]
    exact g3 _ ⟨x, y, (D.reduced_isLink_inl (p := p) (q := q)).mpr ⟨hxy, hnh⟩⟩

end FourPoleData

end MECD
