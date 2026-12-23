module

public import MECD.Seeds.WeightedCuts
public import MECD.Seeds.ColourCounts
public import MECD.Seeds.BaseCut

@[expose] public section

/-!
# Uniform weighted seeds for `thm:maximally-vertex-connected-families` (P32, `k ≠ 3`)

For `k ≥ 2`, `k ≠ 3`, the uniform family `wWP a b` with `a = 2⌊(k+1)/4⌋+1` (odd) and `b = 2k - 2a`
is `2k`-regular and `2k`-edge-connected (`wWP_edgeConn`), and has no proper edge colouring with `2k`
colours (`wWP_not_class2`): a colouring gives the six-matching counts of `ColourCounts`, and the five
spokes force `2b - 2x₀ = a`, impossible for odd `a`.
-/

namespace MECD.Seeds

open Graph

/-- Parity obstruction: the uniform weighted base with odd non-spoke weight `a` and spoke weight `b`
has no proper edge colouring with `2a + b` colours. -/
theorem wWP_not_class2 (a b N : ℕ) (ha : a % 2 = 1) (hN : 2 * a + b = N) :
    ¬ ∃ c : (Σ p : Fin 15, Fin (wWP a b p)) → ℕ,
      (∀ e, c e < N) ∧ MECD.ProperEdgeColoring (wbase (wWP a b)) c := by
  rintro ⟨c, hlt, hc⟩
  subst hN
  obtain ⟨x, hx, hw⟩ := colour_counts (wWP a b) c hc (2 * a + b) hlt
    (fun v => by rw [wbase_degree, wWP_degree])
  rw [Fin.sum_univ_six] at hx
  have h10 : wWP a b 10 = x 0 + x 1 := by
    rw [hw 10, Fin.sum_univ_six]
    simp [Ms, pmSpokes, pm0, pm1, pm2, pm3, pm4]
  have h11 : wWP a b 11 = x 0 + x 2 := by
    rw [hw 11, Fin.sum_univ_six]
    simp [Ms, pmSpokes, pm0, pm1, pm2, pm3, pm4]
  have h12 : wWP a b 12 = x 0 + x 3 := by
    rw [hw 12, Fin.sum_univ_six]
    simp [Ms, pmSpokes, pm0, pm1, pm2, pm3, pm4]
  have h13 : wWP a b 13 = x 0 + x 4 := by
    rw [hw 13, Fin.sum_univ_six]
    simp [Ms, pmSpokes, pm0, pm1, pm2, pm3, pm4]
  have h14 : wWP a b 14 = x 0 + x 5 := by
    rw [hw 14, Fin.sum_univ_six]
    simp [Ms, pmSpokes, pm0, pm1, pm2, pm3, pm4]
  have s10 : wWP a b 10 = b := rfl
  have s11 : wWP a b 11 = b := rfl
  have s12 : wWP a b 12 = b := rfl
  have s13 : wWP a b 13 = b := rfl
  have s14 : wWP a b 14 = b := rfl
  omega

/-- The uniform weighted base is `2k`-edge-connected for `k ≥ 2`, `k ≠ 3`. -/
theorem wWP_edgeConn (k : ℕ) (hk : 2 ≤ k) (hk3 : k ≠ 3) :
    (wbase (wWP (2 * ((k + 1) / 4) + 1) (2 * k - 2 * (2 * ((k + 1) / 4) + 1)))).EdgeConnAtLeast
      (2 * k) :=
  wbase_edgeConnAtLeast_of_cut _ _ fun T hne hne' => cutWeight_wWP_ge k hk hk3 T hne hne'

/-- The uniform weighted base has no proper edge colouring with `2k` colours for `k ≥ 2`. -/
theorem wWP_class2 (k : ℕ) (hk : 2 ≤ k) :
    ¬ ∃ c : (Σ p : Fin 15, Fin (wWP (2 * ((k + 1) / 4) + 1)
        (2 * k - 2 * (2 * ((k + 1) / 4) + 1)) p)) → ℕ,
      (∀ e, c e < 2 * k) ∧ MECD.ProperEdgeColoring
        (wbase (wWP (2 * ((k + 1) / 4) + 1) (2 * k - 2 * (2 * ((k + 1) / 4) + 1)))) c :=
  wWP_not_class2 _ _ _ (by omega) (by omega)

end MECD.Seeds
