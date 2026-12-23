module

public import MECD.Seeds.WeightedCuts
public import MECD.Seeds.Petersen
public import MECD.Seeds.ColourCounts
public import MECD.Seeds.BaseCut
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Common

@[expose] public section

/-!
# Degree-six Petersen base for `thm:maximally-vertex-connected-families` (P32)

The weighted Petersen base `w3` of the k = 3 seed: pair index `p : Fin 15` carries `w3 p` parallel
edges between `pairEnds p`. The weights are
`[2,1,3,1,2, 2,2,2,2,1, 2,3,2,2,3]` in pair order (outer `0..4`, inner `5..9`, spokes `10..14`).
Every vertex has weighted degree 6, the total weight is 30.
-/

namespace MECD.Seeds

open MECD Graph

/-- Weights of the degree-six Petersen base, indexed by the pair indices of `pairEnds`. -/
def w3 : Fin 15 → ℕ := ![2, 1, 3, 1, 2, 2, 2, 2, 2, 1, 2, 3, 2, 2, 3]

/-- Every vertex of the degree-six base has weighted degree 6. -/
theorem w3_regular : ∀ v : Fin 10,
    ∑ p : Fin 15, (if (v = (pairEnds p).1 ∨ v = (pairEnds p).2) then w3 p else 0) = 6 := by
  decide +kernel

/-- The degree-six base has 30 edges. -/
theorem w3_total : ∑ p : Fin 15, w3 p = 30 := by
  decide +kernel

/-- Every nonempty proper vertex set has weighted boundary at least 6 in `w3`
(a finite check over the 1024 subsets). -/
private theorem cutWeight_w3_all :
    ∀ S : Finset (Fin 10), S.Nonempty → S ≠ Finset.univ → 6 ≤ cutWeight w3 S := by
  decide +kernel

/-- The weighted edge-connectivity bound `6` of the degree-six base. -/
theorem cutWeight_w3_ge_six (S : Finset (Fin 10)) (hS : S.Nonempty) (hS' : S ≠ Finset.univ) :
    6 ≤ cutWeight w3 S :=
  cutWeight_w3_all S hS hS'

/-- The degree-six base has edge connectivity `6` (every nonempty proper vertex set has weighted
boundary at least `6`). -/
theorem w3_edgeConn : (wbase w3).EdgeConnAtLeast 6 :=
  wbase_edgeConnAtLeast_of_cut _ _ fun T hne hne' => cutWeight_w3_ge_six T hne hne'

/-- Class 2 of the degree-six base: no proper edge colouring of `wbase w3` with `6` colours.
Counting colours gives `x 0, …, x 5` with `∑ x = 6`; the five spokes (weights `2, 3, 2, 2, 3`) force
`x 0 + x i` equal to the spoke weight, so `4 x 0 = 6`, which is impossible. -/
theorem w3_class2 : ¬ ∃ c : (Σ p : Fin 15, Fin (w3 p)) → ℕ,
    (∀ e, c e < 6) ∧ MECD.ProperEdgeColoring (wbase w3) c := by
  rintro ⟨c, hlt, hc⟩
  obtain ⟨x, hx, hw⟩ := colour_counts w3 c hc 6 hlt
    (fun v => by rw [wbase_degree]; exact w3_regular v)
  rw [Fin.sum_univ_six] at hx
  have h10 : w3 10 = x 0 + x 1 := by
    rw [hw 10, Fin.sum_univ_six]
    simp [Ms, pmSpokes, pm0, pm1, pm2, pm3, pm4]
  have h11 : w3 11 = x 0 + x 2 := by
    rw [hw 11, Fin.sum_univ_six]
    simp [Ms, pmSpokes, pm0, pm1, pm2, pm3, pm4]
  have h12 : w3 12 = x 0 + x 3 := by
    rw [hw 12, Fin.sum_univ_six]
    simp [Ms, pmSpokes, pm0, pm1, pm2, pm3, pm4]
  have h13 : w3 13 = x 0 + x 4 := by
    rw [hw 13, Fin.sum_univ_six]
    simp [Ms, pmSpokes, pm0, pm1, pm2, pm3, pm4]
  have h14 : w3 14 = x 0 + x 5 := by
    rw [hw 14, Fin.sum_univ_six]
    simp [Ms, pmSpokes, pm0, pm1, pm2, pm3, pm4]
  have s10 : w3 10 = 2 := rfl
  have s11 : w3 11 = 3 := rfl
  have s12 : w3 12 = 2 := rfl
  have s13 : w3 13 = 2 := rfl
  have s14 : w3 14 = 3 := rfl
  omega

end MECD.Seeds
