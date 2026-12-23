module

public import MECD.PairedReductionForward
public import MECD.PairedReductionSwap
public import MECD.EdgeColoring

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Degree lower bound for a 4-regular paired reduction (P17, `prop:paired-reduction`)

An outside vertex retains its degree under paired reduction. The incidence bijection is the paper's
suppression of the 4-pole, restricted to that vertex.
-/

namespace MECD

open Graph

universe u v w

namespace FourPoleData

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- In a 4-regular graph, every paired reduction with an ecd has index at least two.

The vertex `D.v 0` lies outside the four-pole. Its incident edges correspond bijectively under
`liftPhi` to the edges incident with the same vertex in the reduction. -/
theorem two_le_of_fourRegular_reduced_hasKECD (D : FourPoleData G) [G.Loopless]
    {p q : Fin 4 × Fin 4} (hp : IsPairing p q)
    (hreg : ∀ v ∈ V(G), G.degree v = 4) {k : ℕ}
    (hk : Graph.HasKECD (D.reduced p q) k) : 2 ≤ k := by
  have hredLoopless : (D.reduced p q).Loopless := loopless_of_hasKECD hk
  have hvp : D.v p.1 ≠ D.v p.2 := by
    intro h
    exact hredLoopless.not_isLoopAt (Sum.inr false) (D.v p.1)
      ((D.reduced_isLink_inr_false).mpr (Or.inl ⟨rfl, h⟩))
  have hvq : D.v q.1 ≠ D.v q.2 := by
    intro h
    exact hredLoopless.not_isLoopAt (Sum.inr true) (D.v q.1)
      ((D.reduced_isLink_inr_true).mpr (Or.inl ⟨rfl, h⟩))
  have hX : D.v 0 ∉ Set.range D.X := (D.v_mem_vertexSet 0).2
  let incidenceMap :
      {e : β // G.Inc e (D.v 0)} → {e : β ⊕ Bool // (D.reduced p q).Inc e (D.v 0)} :=
    fun e => ⟨D.liftPhi p q e.1, D.liftPhi_inc hp hX e.1 e.2⟩
  have hinj : Function.Injective incidenceMap := by
    intro e f h
    apply Subtype.ext
    exact D.liftPhi_inj hp hX hvp hvq e.2 f.2 (congrArg Subtype.val h)
  have hsurj : Function.Surjective incidenceMap := by
    intro e
    obtain ⟨f, hf, hφ⟩ := D.liftPhi_surj hp e.1 e.2
    exact ⟨⟨f, hf⟩, Subtype.ext hφ⟩
  let incidenceEquiv := Equiv.ofBijective incidenceMap ⟨hinj, hsurj⟩
  have hdegree : G.degree (D.v 0) = (D.reduced p q).degree (D.v 0) := by
    calc
      G.degree (D.v 0) = Nat.card {e : β // G.Inc e (D.v 0)} :=
        Graph.degree_eq_incidence_card (G := G) (D.v 0)
      _ = Nat.card {e : β ⊕ Bool // (D.reduced p q).Inc e (D.v 0)} :=
        Nat.card_congr incidenceEquiv
      _ = (D.reduced p q).degree (D.v 0) :=
        (Graph.degree_eq_incidence_card (G := D.reduced p q) (D.v 0)).symm
  have hdegreeFour : (D.reduced p q).degree (D.v 0) = 4 := by
    rw [← hdegree]
    exact hreg (D.v 0) (D.v_mem_vertexSet 0).1
  have hbound := degree_le_two_mul_of_hasKECD hk (D.v 0)
  rw [hdegreeFour] at hbound
  omega

end FourPoleData

end MECD
