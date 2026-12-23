module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-! Finite combinatorics for the circulant rotation-merging lemma (paper P22), proved by E5f.
Mathlib only, so this module is movable to the shared library unchanged.

* `MECD.RotationMerge.exists_translate_disjoint`: a translate of a finset `S` misses `U`
  whenever `|S| |U| < |A|` in a finite additive group.
* `MECD.RotationMerge.exists_translate_family`, `exists_translate_family_fin`: a family of
  translates with pairwise disjoint images, under the indexed bound
  `|S_i| * sum_{j<i} |S_j| < |A|` (the paper's `n > s_i sum_{j<i} s_j`).
* `MECD.RotationMerge.rotOff`, `rotCode`: the palette rank. Classes `c ≠ a i` of factor `i` get
  the distinct codes `1 + rotOff i + r`, the selected class of every factor gets code `0`, and the
  codes are bounded by `1 + ∑ (k i - 1)`.
-/

namespace MECD.RotationMerge

open Finset

section Translates

variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]

/-- A translate of `S` is disjoint from `U` when `|S| |U| < |A|`. -/
theorem exists_translate_disjoint (S U : Finset A) (h : S.card * U.card < Fintype.card A) :
    ∃ x : A, Disjoint (S.image (· + x)) U := by
  classical
  let bad : Finset A := U.biUnion (fun u => S.image (fun v => u - v))
  have hbad : bad.card < (Finset.univ : Finset A).card := by
    rw [Finset.card_univ]
    calc bad.card ≤ ∑ u ∈ U, (S.image (fun v => u - v)).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ U, S.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = S.card * U.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ < Fintype.card A := h
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad
  refine ⟨x, Finset.disjoint_left.mpr ?_⟩
  intro y hy hyU
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
  apply hx
  exact Finset.mem_biUnion.mpr ⟨v + x, hyU, Finset.mem_image.mpr ⟨v, hv, by simp⟩⟩

/-- Indexed family of translates with pairwise disjoint images (ℕ-indexed form). -/
theorem exists_translate_family (m : ℕ) (S : ℕ → Finset A)
    (hS : ∀ i < m, (S i).card * ∑ j ∈ range i, (S j).card < Fintype.card A) :
    ∃ x : ℕ → A, ∀ i < m, ∀ j < m, i ≠ j →
      Disjoint ((S i).image (· + x i)) ((S j).image (· + x j)) := by
  induction m with
  | zero => exact ⟨fun _ => 0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ m ih =>
    obtain ⟨x, hx⟩ := ih (fun i hi => hS i (by omega))
    let U : Finset A := (range m).biUnion (fun j => (S j).image (· + x j))
    have hU : U.card ≤ ∑ j ∈ range m, (S j).card := by
      calc U.card ≤ ∑ j ∈ range m, ((S j).image (· + x j)).card := Finset.card_biUnion_le
        _ ≤ ∑ j ∈ range m, (S j).card := Finset.sum_le_sum fun j _ => Finset.card_image_le
    have hlt : (S m).card * U.card < Fintype.card A :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ hU) (hS m (by omega))
    obtain ⟨y, hy⟩ := exists_translate_disjoint (S m) U hlt
    refine ⟨Function.update x m y, ?_⟩
    have hsub : ∀ j < m, (S j).image (· + x j) ⊆ U := fun j hj =>
      Finset.subset_biUnion_of_mem (fun j => (S j).image (· + x j)) (Finset.mem_range.mpr hj)
    intro i hi j hj hij
    by_cases him : i = m <;> by_cases hjm : j = m
    · exact absurd (him.trans hjm.symm) hij
    · rw [him, Function.update_self, Function.update_of_ne hjm]
      exact Disjoint.mono_right (hsub j (by omega)) hy
    · rw [hjm, Function.update_self, Function.update_of_ne him]
      exact (Disjoint.mono_right (hsub i (by omega)) hy).symm
    · rw [Function.update_of_ne him, Function.update_of_ne hjm]
      exact hx i (by omega) j (by omega) hij

/-- Sum over the indices below `i` of a `Fin r`-indexed family, as a sum over `range i`. -/
theorem sum_filter_fin_eq_sum_range {r : ℕ} (f : Fin r → ℕ) (i : Fin r) :
    ∑ j ∈ (univ : Finset (Fin r)).filter (· < i), f j =
      ∑ t ∈ range i.val, (if h : t < r then f ⟨t, h⟩ else 0) := by
  have h1 : ∑ j ∈ (univ : Finset (Fin r)).filter (· < i), f j =
      ∑ t ∈ range r, (if t < i.val then (if h : t < r then f ⟨t, h⟩ else 0) else 0) := by
    rw [Finset.sum_filter, ← Fin.sum_univ_eq_sum_range
      (fun t => if t < i.val then (if h : t < r then f ⟨t, h⟩ else 0) else 0) r]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j < i
    · have hj' : (j : ℕ) < i.val := hj
      rw [ite_eq_left hj, ite_eq_left hj', dite_eq_left j.isLt]
    · have hj' : ¬ (j : ℕ) < i.val := hj
      rw [ite_eq_right hj, ite_eq_right hj']
  rw [h1, ← Finset.sum_filter]
  have hfilt : (range r).filter (fun t => t < i.val) = range i.val := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    have := i.isLt
    omega
  rw [hfilt]

/-- Fin-indexed family of translates with pairwise disjoint images. -/
theorem exists_translate_family_fin {r : ℕ} (S : Fin r → Finset A)
    (hS : ∀ i : Fin r, (S i).card * ∑ j ∈ (univ : Finset (Fin r)).filter (· < i), (S j).card <
      Fintype.card A) :
    ∃ x : Fin r → A, ∀ i j : Fin r, i ≠ j →
      Disjoint ((S i).image (· + x i)) ((S j).image (· + x j)) := by
  let S' : ℕ → Finset A := fun t => if h : t < r then S ⟨t, h⟩ else ∅
  have hS' : ∀ i < r, (S' i).card * ∑ j ∈ range i, (S' j).card < Fintype.card A := by
    intro i hi
    have hfilt := sum_filter_fin_eq_sum_range (fun j => (S j).card) ⟨i, hi⟩
    have hsum : ∑ j ∈ range i, (S' j).card =
        ∑ j ∈ (univ : Finset (Fin r)).filter (· < (⟨i, hi⟩ : Fin r)), (S j).card := by
      rw [hfilt]
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : t < r <;> simp [S', h]
    have hSi : S' i = S ⟨i, hi⟩ := dite_eq_left hi
    rw [hSi, hsum]
    exact hS ⟨i, hi⟩
  obtain ⟨x, hx⟩ := exists_translate_family r S' hS'
  refine ⟨fun i => x i.val, ?_⟩
  intro i j hij
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hS_i : S' i.val = S i := by simp [S', i.isLt]
  have hS_j : S' j.val = S j := by simp [S', j.isLt]
  have := hx i.val i.isLt j.val j.isLt hne
  rwa [hS_i, hS_j] at this

end Translates

section Palette

variable {m : ℕ}

/-- Offset of factor `i` in the palette: the total of `k j - 1` over `j < i`. -/
def rotOff (k : Fin m → ℕ) (i : Fin m) : ℕ :=
  ∑ j ∈ (univ : Finset (Fin m)).filter (· < i), (k j - 1)

/-- Code of colour `c` of factor `i`: the selected colour `a i` gets `0`, and the other colours
get distinct codes `1 + rotOff i + r` with `r < k i - 1`. -/
def rotCode (k a : Fin m → ℕ) (i : Fin m) (c : ℕ) : ℕ :=
  if c = a i then 0 else 1 + rotOff k i + (if c < a i then c else c - 1)

theorem rotOff_add_lt {k : Fin m → ℕ} {i j : Fin m} (hij : i < j) :
    rotOff k i + (k i - 1) ≤ rotOff k j := by
  have hins : rotOff k i + (k i - 1) =
      ∑ l ∈ insert i ((univ : Finset (Fin m)).filter (· < i)), (k l - 1) := by
    rw [Finset.sum_insert (by simp), add_comm]
    rfl
  rw [hins]
  apply Finset.sum_le_sum_of_subset
  intro l hl
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hl with rfl | hl
  · exact hij
  · exact hl.trans hij

theorem rotOff_add_le_total (k : Fin m → ℕ) (i : Fin m) :
    rotOff k i + (k i - 1) ≤ ∑ j, (k j - 1) := by
  have hins : rotOff k i + (k i - 1) =
      ∑ l ∈ insert i ((univ : Finset (Fin m)).filter (· < i)), (k l - 1) := by
    rw [Finset.sum_insert (by simp), add_comm]
    rfl
  rw [hins]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem rotCode_lt (k a : Fin m → ℕ) {i : Fin m} {c : ℕ} (hc : c < k i) (ha : a i < k i) :
    rotCode k a i c < 1 + ∑ j, (k j - 1) := by
  have := rotOff_add_le_total k i
  unfold rotCode
  split_ifs <;> omega

theorem rotCode_eq_cases (k a : Fin m → ℕ) {i j : Fin m} {c d : ℕ}
    (hc : c < k i) (hd : d < k j) (ha : a i < k i) (hb : a j < k j)
    (h : rotCode k a i c = rotCode k a j d) :
    (c = a i ∧ d = a j) ∨ (i = j ∧ c = d) := by
  unfold rotCode at h
  by_cases hci : c = a i
  · rw [ite_eq_left hci] at h
    by_cases hdj : d = a j
    · exact Or.inl ⟨hci, hdj⟩
    · rw [ite_eq_right hdj] at h
      omega
  · rw [ite_eq_right hci] at h
    by_cases hdj : d = a j
    · rw [ite_eq_left hdj] at h
      omega
    · rw [ite_eq_right hdj] at h
      have hcne : c ≠ a i := hci
      have hdne : d ≠ a j := hdj
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have hr : (if c < a i then c else c - 1) < k i - 1 := by
          split_ifs <;> omega
        have := rotOff_add_lt (k := k) hlt
        omega
      · right
        refine ⟨rfl, ?_⟩
        split_ifs at h <;> omega
      · have hr : (if d < a j then d else d - 1) < k j - 1 := by
          split_ifs <;> omega
        have := rotOff_add_lt (k := k) hgt
        omega

end Palette

end MECD.RotationMerge
