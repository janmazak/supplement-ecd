module

public import MECD.Seeds.WeightedBase
public import MECD.Seeds.WeightedCuts

@[expose] public section

/-!
# Edge connectivity of the weighted base from weighted cuts (P32 seeds)

The edge boundary of a vertex set `S` of `wbase w` has as many edges as the weighted cut of any finite
set `T` with the same members (`MECD/Seeds/WeightedBase.lean`, `MECD/Seeds/WeightedCuts.lean`). Hence a
weighted cut bound on the nonempty proper finite vertex sets gives the edge connectivity of the base.
-/

namespace MECD.Seeds

open Graph

/-- The edge boundary of `S` has the weighted cut size of any finite set `T` with the same members. -/
theorem wbase_edgeBoundary_ncard_eq_cutWeight (w : Fin 15 → ℕ) (S : Set (Fin 10))
    (T : Finset (Fin 10)) (hT : ∀ v, v ∈ S ↔ v ∈ T) :
    ((wbase w).edgeBoundary S).ncard = cutWeight w T := by
  rw [wbase_edgeBoundary_ncard]
  unfold cutWeight
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [hT]

/-- A weighted cut bound on the nonempty proper vertex sets gives the edge connectivity of the
weighted base. -/
theorem wbase_edgeConnAtLeast_of_cut (w : Fin 15 → ℕ) (d : ℕ)
    (h : ∀ T : Finset (Fin 10), T.Nonempty → T ≠ Finset.univ → d ≤ cutWeight w T) :
    (wbase w).EdgeConnAtLeast d := by
  intro S _ hSne hcompl
  have hfin : S.Finite := Set.toFinite S
  obtain ⟨x, hx⟩ := hSne
  obtain ⟨y, _, hyS⟩ := hcompl
  rw [wbase_edgeBoundary_ncard_eq_cutWeight w S hfin.toFinset (fun v => hfin.mem_toFinset.symm)]
  apply h
  · exact ⟨x, hfin.mem_toFinset.2 hx⟩
  · intro heq
    apply hyS
    apply hfin.mem_toFinset.1
    rw [heq]
    exact Finset.mem_univ y

end MECD.Seeds
