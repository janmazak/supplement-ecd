module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Common

@[expose] public section

/-!
# Colour-class counting for the P32 seeds

A family `P : ℕ → Finset (Fin 15)` assigns to each colour `t` the set of Petersen pair indices used by `t`.
When every `P t` (for `t < N`) is one of six pairwise distinct matchings `Ms j`, the counts
`x j = #{t < N | P t = Ms j}` sum to `N`, and the number of colours using a pair `p` equals the sum of the
`x j` over the matchings containing `p`.
-/

namespace MECD.Seeds

open Finset

/-- For a colour `t < N` whose pair set is one of the distinct matchings `Ms j`, exactly one `j` has
`P t = Ms j`. -/
theorem sum_indicator_eq (N : ℕ) (P : ℕ → Finset (Fin 15)) (Ms : Fin 6 → Finset (Fin 15))
    (hinj : Function.Injective Ms) (hcls : ∀ t < N, ∃ j, P t = Ms j) (t : ℕ) (ht : t < N) :
    ∑ j : Fin 6, (if P t = Ms j then (1 : ℕ) else 0) = 1 := by
  obtain ⟨j0, hj0⟩ := hcls t ht
  rw [hj0]
  simp [hinj.eq_iff]

/-- For a colour `t < N` whose pair set is one of the distinct matchings `Ms j`, the number of
matchings `Ms j` containing `p` and equal to `P t` is the indicator of `p ∈ P t`. -/
theorem sum_pair_indicator (N : ℕ) (P : ℕ → Finset (Fin 15)) (Ms : Fin 6 → Finset (Fin 15))
    (hinj : Function.Injective Ms) (hcls : ∀ t < N, ∃ j, P t = Ms j) (p : Fin 15) (t : ℕ)
    (ht : t < N) :
    ∑ j : Fin 6, (if p ∈ Ms j then (if P t = Ms j then (1 : ℕ) else 0) else 0) =
      if p ∈ P t then 1 else 0 := by
  obtain ⟨j0, hj0⟩ := hcls t ht
  rw [hj0]
  rw [Finset.sum_eq_single j0]
  · simp
  · intro j _ hne
    simp [hinj.eq_iff, Ne.symm hne]
  · intro h
    exact absurd (Finset.mem_univ j0) h

/-- The colours `t < N` whose pair set is exactly the `j`-th matching sum to `N`. -/
theorem sum_colourCount (N : ℕ) (P : ℕ → Finset (Fin 15)) (Ms : Fin 6 → Finset (Fin 15))
    (hinj : Function.Injective Ms) (hcls : ∀ t < N, ∃ j, P t = Ms j) :
    ∑ j : Fin 6, ((Finset.range N).filter fun t => P t = Ms j).card = N := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun t ht =>
    sum_indicator_eq N P Ms hinj hcls t (Finset.mem_range.mp ht)]
  simp

/-- The number of colours `t < N` using the pair `p` equals the sum, over the matchings `Ms j`
containing `p`, of the number of colours whose pair set is `Ms j`. -/
theorem pairCount_eq (N : ℕ) (P : ℕ → Finset (Fin 15)) (Ms : Fin 6 → Finset (Fin 15))
    (hinj : Function.Injective Ms) (hcls : ∀ t < N, ∃ j, P t = Ms j) (p : Fin 15) :
    ((Finset.range N).filter fun t => p ∈ P t).card =
      ∑ j : Fin 6, if p ∈ Ms j then ((Finset.range N).filter fun t => P t = Ms j).card else 0 := by
  have key : ∀ j : Fin 6,
      (if p ∈ Ms j then ((Finset.range N).filter fun t => P t = Ms j).card else 0) =
        ∑ t ∈ Finset.range N, (if p ∈ Ms j then (if P t = Ms j then (1 : ℕ) else 0) else 0) := by
    intro j
    by_cases h : p ∈ Ms j
    · simp only [h, ↓reduceIte, Finset.card_filter]
    · simp [h]
  rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_comm]
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun t ht =>
    (sum_pair_indicator N P Ms hinj hcls p t (Finset.mem_range.mp ht)).symm

/-- Convenience form of the counting identities: with `x j` the number of colours whose pair set is
`Ms j`, the `x j` sum to `N` and each pair count is the sum of the `x j` over matchings containing it. -/
theorem exists_counts (N : ℕ) (P : ℕ → Finset (Fin 15)) (Ms : Fin 6 → Finset (Fin 15))
    (hinj : Function.Injective Ms) (hcls : ∀ t < N, ∃ j, P t = Ms j) :
    ∃ x : Fin 6 → ℕ, ∑ j, x j = N ∧
      ∀ p : Fin 15, ((Finset.range N).filter fun t => p ∈ P t).card =
        ∑ j, if p ∈ Ms j then x j else 0 :=
  ⟨fun j => ((Finset.range N).filter fun t => P t = Ms j).card,
    sum_colourCount N P Ms hinj hcls, fun p => pairCount_eq N P Ms hinj hcls p⟩

/-- Expansion of a sum over `Fin 6` into six explicit terms (helper for `decide`-style arithmetic). -/
theorem fin_sum_six (f : Fin 6 → ℕ) :
    ∑ j : Fin 6, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 :=
  Fin.sum_univ_six f

end MECD.Seeds
