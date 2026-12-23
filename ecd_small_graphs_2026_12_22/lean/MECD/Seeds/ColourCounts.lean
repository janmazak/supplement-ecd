module

public import MECD.Seeds.WeightedBase
public import MECD.Seeds.Counting
public import MECD.Seeds.Petersen

@[expose] public section

/-!
# Colour counts of the weighted Petersen base (P32 seeds)

Let `c` be a proper edge colouring of the weighted base `wbase w` with colours below `N`, where every
vertex has degree `N`. Each colour class `t` is a perfect matching of the Petersen incidence graph, hence one
of the six matchings `Ms j` (`Ms 0` the spokes, `Ms (j+1)` the matching `pmj`). Counting the colours
gives naturals `x j` with `∑ j, x j = N` and `w p = ∑ j, [p ∈ Ms j] · x j` for every pair `p`.
-/

namespace MECD.Seeds

open Finset

/-- The six perfect matchings of the Petersen incidence graph: `Ms 0` is the spoke matching and `Ms (j+1)`
is the matching `pm j`. -/
def Ms : Fin 6 → Finset (Fin 15) := ![pmSpokes, pm0, pm1, pm2, pm3, pm4]

/-- The six perfect matchings are pairwise distinct. -/
theorem Ms_injective : Function.Injective Ms := by
  decide +kernel

/-- Every perfect matching is one of the six matchings `Ms j`. -/
theorem isPM_eq_Ms (M : Finset (Fin 15)) (hM : IsPM M) : ∃ j, M = Ms j := by
  have h := isPM_mem_six M hM
  simp only [six, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩

/-- In a proper colouring of the weighted base with colours below `N` and all degrees `N`, the pairs
carrying colour `t` form a perfect matching. -/
theorem colour_class_isPM (w : Fin 15 → ℕ) (c : (Σ p : Fin 15, Fin (w p)) → ℕ)
    (hc : MECD.ProperEdgeColoring (wbase w) c) (N : ℕ) (hlt : ∀ e, c e < N)
    (hdeg : ∀ v : Fin 10, (wbase w).degree v = N) (t : ℕ) (ht : t < N) :
    IsPM (univ.filter fun p : Fin 15 => ∃ i : Fin (w p), c ⟨p, i⟩ = t) :=
  fun v => wbase_colour_class_card w c hc N hlt hdeg t ht v

/-- Colour counting on the weighted base: there are naturals `x j`, summing to `N`, such that the
weight of each pair `p` is the total of the `x j` over the matchings `Ms j` containing `p`. -/
theorem colour_counts (w : Fin 15 → ℕ) (c : (Σ p : Fin 15, Fin (w p)) → ℕ)
    (hc : MECD.ProperEdgeColoring (wbase w) c) (N : ℕ) (hlt : ∀ e, c e < N)
    (hdeg : ∀ v : Fin 10, (wbase w).degree v = N) :
    ∃ x : Fin 6 → ℕ, ∑ j, x j = N ∧
      ∀ p : Fin 15, w p = ∑ j, if p ∈ Ms j then x j else 0 := by
  let P : ℕ → Finset (Fin 15) := fun t => univ.filter fun p : Fin 15 => ∃ i : Fin (w p), c ⟨p, i⟩ = t
  have hcls : ∀ t < N, ∃ j, P t = Ms j := fun t ht =>
    isPM_eq_Ms _ (colour_class_isPM w c hc N hlt hdeg t ht)
  obtain ⟨x, hx, hp⟩ := exists_counts N P Ms Ms_injective hcls
  refine ⟨x, hx, fun p => ?_⟩
  rw [← hp p]
  have hfilt : (range N).filter (fun t => p ∈ P t) =
      (range N).filter (fun t => ∃ i : Fin (w p), c ⟨p, i⟩ = t) := by
    apply Finset.filter_congr
    intro t _
    simp [P]
  rw [hfilt, wbase_colour_count w c hc N hlt p]

end MECD.Seeds
