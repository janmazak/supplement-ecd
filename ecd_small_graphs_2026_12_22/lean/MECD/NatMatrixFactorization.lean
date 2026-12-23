module

public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! Every finite square nonnegative integer matrix with constant row and
column sum is a sum of permutation matrices. The proof is the integral
induction underlying the Birkhoff decomposition. -/

namespace MECD

open Finset
open scoped BigOperators

private theorem exists_supported_perm {I : Type*} [Fintype I] [DecidableEq I]
    (A : I → I → Nat) (k : Nat)
    (hrow : ∀ i, ∑ j, A i j = k)
    (hcol : ∀ j, ∑ i, A i j = k) (hk : 0 < k) :
    ∃ p : Equiv.Perm I, ∀ i, 0 < A i (p i) := by
  classical
  let t : I → Finset I := fun i => Finset.univ.filter (fun j => 0 < A i j)
  have hall : ∀ S : Finset I, S.card ≤ (S.biUnion t).card := by
    intro S
    let N := S.biUnion t
    have htotal : (∑ i ∈ S, ∑ j, A i j) = ∑ j, ∑ i ∈ S, A i j := by
      simpa using (Finset.sum_comm (s := S) (t := (Finset.univ : Finset I))
        (f := fun i j => A i j))
    have hleft : (∑ i ∈ S, ∑ j, A i j) = k * S.card := by
      simp_rw [hrow]
      simp [Nat.mul_comm]
    have hzero : ∀ j ∉ N, (∑ i ∈ S, A i j) = 0 := by
      intro j hj
      apply Finset.sum_eq_zero
      intro i hi
      have hn : ¬ 0 < A i j := by
        intro hpos
        apply hj
        simp only [N, Finset.mem_biUnion]
        exact ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩⟩
      omega
    have hrestrict : (∑ j, ∑ i ∈ S, A i j) = ∑ j ∈ N, ∑ i ∈ S, A i j := by
      symm
      exact Finset.sum_subset (Finset.subset_univ N) (by
        intro j hj hjN
        exact hzero j hjN)
    have hbound : (∑ j ∈ N, ∑ i ∈ S, A i j) ≤ k * N.card := by
      calc
        (∑ j ∈ N, ∑ i ∈ S, A i j) ≤ ∑ _j ∈ N, k := by
          apply Finset.sum_le_sum
          intro j hj
          calc
            (∑ i ∈ S, A i j) ≤ ∑ i, A i j := by
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
                (fun _ _ _ => Nat.zero_le _)
            _ = k := hcol j
        _ = k * N.card := by simp [Nat.mul_comm]
    have hmul : k * S.card ≤ k * N.card := by
      calc
        k * S.card = ∑ i ∈ S, ∑ j, A i j := hleft.symm
        _ = ∑ j, ∑ i ∈ S, A i j := htotal
        _ = ∑ j ∈ N, ∑ i ∈ S, A i j := hrestrict
        _ ≤ k * N.card := hbound
    exact Nat.le_of_mul_le_mul_left hmul hk
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  exact ⟨Equiv.ofBijective f ⟨hf_inj, Finite.surjective_of_injective hf_inj⟩, fun i => by
    have h := Finset.mem_filter.mp (hf_mem i)
    exact h.2⟩

private theorem matrix_sub_perm_sums {I : Type*} [Fintype I] [DecidableEq I]
    (A : I → I → Nat) (k : Nat) (p : Equiv.Perm I)
    (hrow : ∀ i, ∑ j, A i j = k)
    (hcol : ∀ j, ∑ i, A i j = k)
    (hsupp : ∀ i, 0 < A i (p i)) :
    let B : I → I → Nat := fun i j => if p i = j then A i j - 1 else A i j
    (∀ i, ∑ j, B i j = k - 1) ∧ (∀ j, ∑ i, B i j = k - 1) := by
  classical
  dsimp only
  constructor
  · intro i
    have hp := hsupp i
    have hmem : p i ∈ (Finset.univ : Finset I) := Finset.mem_univ _
    have horig := Finset.add_sum_erase (Finset.univ : Finset I) (fun j => A i j) hmem
    have hnew := Finset.add_sum_erase (Finset.univ : Finset I)
      (fun j => if p i = j then A i j - 1 else A i j) hmem
    have hrest : (∑ j ∈ (Finset.univ : Finset I).erase (p i),
        (if p i = j then A i j - 1 else A i j)) =
        ∑ j ∈ (Finset.univ : Finset I).erase (p i), A i j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hne : p i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp [hne]
    have hsingle : (if p i = p i then A i (p i) - 1 else A i (p i)) =
        A i (p i) - 1 := by simp
    rw [hsingle, hrest] at hnew
    rw [hrow i] at horig
    rw [← hnew]
    omega
  · intro j
    let i₀ := p.symm j
    have hp := hsupp i₀
    have hmem : i₀ ∈ (Finset.univ : Finset I) := Finset.mem_univ _
    have horig := Finset.add_sum_erase (Finset.univ : Finset I) (fun i => A i j) hmem
    have hnew := Finset.add_sum_erase (Finset.univ : Finset I)
      (fun i => if p i = j then A i j - 1 else A i j) hmem
    have hpi : p i₀ = j := by simp [i₀]
    rw [hpi] at hp
    have hrest : (∑ i ∈ (Finset.univ : Finset I).erase i₀,
        (if p i = j then A i j - 1 else A i j)) =
        ∑ i ∈ (Finset.univ : Finset I).erase i₀, A i j := by
      apply Finset.sum_congr rfl
      intro i hi
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      have hneq : p i ≠ j := by
        intro hij
        apply hne
        apply p.injective
        simpa [hpi] using hij
      simp [hneq]
    have hsingle : (if p i₀ = j then A i₀ j - 1 else A i₀ j) =
        A i₀ j - 1 := by simp [hpi]
    rw [hsingle, hrest] at hnew
    rw [hcol j] at horig
    rw [← hnew]
    omega

/-- A finite square matrix of natural numbers with constant row and column
sum k decomposes into k permutation matrices. -/
theorem natMatrix_eq_sum_permutation_matrices
    {I : Type*} [Fintype I] [DecidableEq I]
    (A : I → I → Nat) (k : Nat)
    (hrow : ∀ i, ∑ j, A i j = k)
    (hcol : ∀ j, ∑ i, A i j = k) :
    ∃ p : Fin k → Equiv.Perm I,
      ∀ i j, A i j = (Finset.univ.filter (fun t => p t i = j)).card := by
  classical
  induction k generalizing A with
  | zero =>
      refine ⟨Fin.elim0, ?_⟩
      intro i j
      have hle := Finset.single_le_sum (s := (Finset.univ : Finset I))
        (f := fun j => A i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      rw [hrow i] at hle
      have hA : A i j = 0 := by omega
      rw [hA]
      simp
  | succ k ih =>
      obtain ⟨p₀, hp₀⟩ := exists_supported_perm A (k + 1) hrow hcol (Nat.succ_pos _)
      let B : I → I → Nat := fun i j => if p₀ i = j then A i j - 1 else A i j
      have hB := matrix_sub_perm_sums A (k + 1) p₀ hrow hcol hp₀
      have hrowB : ∀ i, ∑ j, B i j = k := by
        simpa [B, Nat.succ_eq_add_one] using hB.1
      have hcolB : ∀ j, ∑ i, B i j = k := by
        simpa [B, Nat.succ_eq_add_one] using hB.2
      obtain ⟨q, hq⟩ := ih B hrowB hcolB
      let r : Fin (k + 1) → Equiv.Perm I :=
        @Fin.cases k (fun _ => Equiv.Perm I) p₀ q
      refine ⟨r, ?_⟩
      intro i j
      have hcount :
          (Finset.univ.filter (fun t : Fin (k + 1) => r t i = j)).card =
            (if p₀ i = j then 1 else 0) +
              (Finset.univ.filter (fun t : Fin k => q t i = j)).card := by
        rw [Fin.card_filter_univ_succ']
        simp only [r, Fin.cases_zero, Fin.cases_succ]
        rfl
      have hBentry : B i j =
          (Finset.univ.filter (fun t : Fin k => q t i = j)).card := hq i j
      rw [hcount, ← hBentry]
      simp only [B]
      have hpos := hp₀ i
      by_cases h : p₀ i = j
      · have hpos' : 0 < A i j := by simpa [h] using hpos
        simp [h]
        omega
      · simp [h]

end MECD
