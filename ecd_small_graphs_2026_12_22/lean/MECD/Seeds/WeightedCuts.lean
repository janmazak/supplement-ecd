module

public import MECD.PetersenWeightedCuts
public import MECD.Seeds.Petersen
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Common
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Uniform weighted cuts of the Petersen incidence graph (P32 seeds)

The weighted boundary `cutWeight w S` of a vertex set `S ⊆ Fin 10` of the Petersen incidence graph,
where pair index `p : Fin 15` carries weight `w p` (`p` is the pair `pairEnds p`).

The uniform family `wWP a b` puts weight `a` on the ten non-spoke pairs `0..9` and weight `b` on
the five spokes `10..14`. We show that its cut weight is `a * (internal cut count) + b * (spoke cut
count)` against the MECD counts of `MECD/PetersenWeightedCuts.lean`, and derive the edge-connectivity
bound `2k` for the parameters `a = 2⌊(k+1)/4⌋+1`, `b = 2k - 2a` (`k ≥ 2`, `k ≠ 3`).
-/

namespace MECD.Seeds

open MECD

/-- Weighted boundary of a vertex set `S` of the Petersen incidence graph: the total weight of the pair
indices `p` whose two ends lie on different sides of `S`. -/
def cutWeight (w : Fin 15 → ℕ) (S : Finset (Fin 10)) : ℕ :=
  ∑ p : Fin 15, if ((pairEnds p).1 ∈ S) ≠ ((pairEnds p).2 ∈ S) then w p else 0

/-- Uniform Petersen weights: `a` on the ten non-spoke pairs `0..9`, `b` on the five spokes `10..14`. -/
def wWP (a b : ℕ) : Fin 15 → ℕ := fun p => if p.val < 10 then a else b

/-- The non-spoke crossing count of `MECD.petersenInternalCutCount`, as a sum over the 15 pair
indices, for every vertex set (a finite check over the 1024 subsets). -/
private theorem internal_count_eq_sum :
    ∀ S : Finset (Fin 10), petersenInternalCutCount (fun v => decide (v ∈ S)) =
      ∑ p : Fin 15, if p.val < 10 ∧ ((pairEnds p).1 ∈ S) ≠ ((pairEnds p).2 ∈ S) then 1 else 0 := by
  decide +kernel

/-- The spoke crossing count of `MECD.petersenSpokeCutCount`, as a sum over the 15 pair indices,
for every vertex set (a finite check over the 1024 subsets). -/
private theorem spoke_count_eq_sum :
    ∀ S : Finset (Fin 10), petersenSpokeCutCount (fun v => decide (v ∈ S)) =
      ∑ p : Fin 15, if 10 ≤ p.val ∧ ((pairEnds p).1 ∈ S) ≠ ((pairEnds p).2 ∈ S) then 1 else 0 := by
  decide +kernel

/-- The weighted cut of the uniform family is `a` times the internal Petersen cut count plus
`b` times the spoke cut count. -/
theorem cutWeight_wWP (a b : ℕ) (S : Finset (Fin 10)) :
    cutWeight (wWP a b) S = a * petersenInternalCutCount (fun v => decide (v ∈ S)) +
      b * petersenSpokeCutCount (fun v => decide (v ∈ S)) := by
  rw [internal_count_eq_sum S, spoke_count_eq_sum S, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  unfold cutWeight wWP
  apply Finset.sum_congr rfl
  intro p _
  rcases Nat.lt_or_ge p.val 10 with h | h
  · by_cases hc : ((pairEnds p).1 ∈ S) ≠ ((pairEnds p).2 ∈ S) <;>
      simp [h, hc, not_le.mpr h]
  · by_cases hc : ((pairEnds p).1 ∈ S) ≠ ((pairEnds p).2 ∈ S) <;>
      simp [h, hc, not_lt.mpr h]

/-- A nonempty proper vertex set gives a nonconstant Boolean cut of the Petersen incidence graph. -/
theorem petersenNonconstantCut_of_nonempty_proper (S : Finset (Fin 10)) (hS : S.Nonempty)
    (hS' : S ≠ Finset.univ) : PetersenNonconstantCut (fun v => decide (v ∈ S)) := by
  obtain ⟨x, hx⟩ := hS
  have hy : ∃ y, y ∉ S := by
    by_contra hc
    exact hS' (Finset.eq_univ_of_forall fun y => by
      by_contra hy
      exact hc ⟨y, hy⟩)
  obtain ⟨y, hy⟩ := hy
  exact (petersenNonconstantCut_iff_exists_pair _).mpr ⟨x, y, by simp [hx, hy]⟩

/-- Weighted cut lower bound for the uniform family `a = 2⌊(k+1)/4⌋+1`, `b = 2k - 2a`:
every nonempty proper vertex set has weighted boundary at least `2k` (for `k ≥ 2`, `k ≠ 3`). -/
theorem cutWeight_wWP_ge (k : ℕ) (hk : 2 ≤ k) (hk3 : k ≠ 3) (S : Finset (Fin 10))
    (hS : S.Nonempty) (hS' : S ≠ Finset.univ) :
    2 * k ≤ cutWeight (wWP (2 * ((k + 1) / 4) + 1) (2 * k - 2 * (2 * ((k + 1) / 4) + 1))) S := by
  rw [cutWeight_wWP]
  exact petersen_weighted_cut_lower_bound (fun v => decide (v ∈ S))
    (petersenNonconstantCut_of_nonempty_proper S hS hS')
    (2 * ((k + 1) / 4) + 1) (2 * k - 2 * (2 * ((k + 1) / 4) + 1)) (2 * k)
    (by omega) (by omega) (by omega)

/-- Each Petersen vertex is incident to two non-spoke pairs and one spoke, so the weighted degree of
`wWP a b` is `2a + b` at every vertex. -/
theorem wWP_degree (a b : ℕ) (v : Fin 10) :
    ∑ p : Fin 15, (if (v = (pairEnds p).1 ∨ v = (pairEnds p).2) then wWP a b p else 0) = 2 * a + b := by
  fin_cases v <;> simp [Fin.sum_univ_succ, wWP, pairEnds] <;> omega

/-- Regularity of the uniform family: with `a = 2⌊(k+1)/4⌋+1` and `b = 2k - 2a`, every vertex has
weighted degree `2k`. -/
theorem wWP_regular (k : ℕ) (hk : 2 ≤ k) : ∀ v : Fin 10,
    ∑ p : Fin 15, (if (v = (pairEnds p).1 ∨ v = (pairEnds p).2) then
      wWP (2 * ((k + 1) / 4) + 1) (2 * k - 2 * (2 * ((k + 1) / 4) + 1)) p else 0) = 2 * k := by
  intro v
  rw [wWP_degree]
  omega

end MECD.Seeds
