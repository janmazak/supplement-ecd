module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.Common
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-! Exact finite cardinalities for three consecutive blocks of incidence indices.
These lemmas deliberately know nothing about a particular incidence involution. -/

namespace MECD.Meredith

theorem card_filter_fin_three_blocks (a b d : Nat) (hd : d = 2 * a + b)
    (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R] :
    ((Finset.univ : Finset (Fin d)).filter fun i =>
      if i.val < a then P else if i.val < 2 * a then Q else R).card =
      (if P then a else 0) + (if Q then a else 0) + (if R then b else 0) := by
  classical
  let A : Finset (Fin d) := Finset.univ.filter fun i => i.val < a
  let AB : Finset (Fin d) := Finset.univ.filter fun i => i.val < 2 * a
  let BC : Finset (Fin d) := Finset.univ.filter fun i => a ≤ i.val ∧ i.val < 2 * a
  let C : Finset (Fin d) := Finset.univ.filter fun i => 2 * a ≤ i.val
  have ha : A.card = a := by
    rw [show A = Finset.univ.filter (fun i : Fin d => i.val < a) by rfl]
    rw [Fin.card_filter_val_lt]
    rw [hd]
    simp [Nat.min_eq_right (by omega : a ≤ 2 * a + b)]
  have hab : AB.card = 2 * a := by
    rw [show AB = Finset.univ.filter (fun i : Fin d => i.val < 2 * a) by rfl]
    rw [Fin.card_filter_val_lt]
    rw [hd]
    simp
  have hA_sub : A ⊆ AB := by
    intro i hi
    simp only [A, AB, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega
  have hBC : BC = AB \ A := by
    ext i
    simp only [BC, AB, A, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff]
    omega
  have hbc : BC.card = a := by
    rw [hBC, Finset.card_sdiff]
    have hint : A ∩ AB = A := Finset.inter_eq_left.mpr hA_sub
    rw [hint, hab, ha]
    omega
  have hC : C = Finset.univ \ AB := by
    ext i
    simp only [C, AB, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff, Finset.mem_univ]
    omega
  have hc : C.card = b := by
    rw [hC, Finset.card_sdiff]
    rw [show AB ∩ Finset.univ = AB by simp]
    simp [hab, hd]
  have hfilter :
      (Finset.univ.filter fun i : Fin d =>
        if i.val < a then P else if i.val < 2 * a then Q else R) =
      (if P then A else ∅) ∪ (if Q then BC else ∅) ∪ (if R then C else ∅) := by
    ext i
    by_cases hp : P <;> by_cases hq : Q <;> by_cases hr : R <;>
      simp [A, BC, C, hp, hq, hr] <;> omega
  have hdisjAB : Disjoint A BC := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    simp only [A, BC, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    omega
  have hdisjAC : Disjoint A C := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    simp only [A, C, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    omega
  have hdisjBC : Disjoint BC C := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    simp only [BC, C, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    omega
  have hdisjABC : Disjoint A (BC ∪ C) :=
    Finset.disjoint_union_right.mpr ⟨hdisjAB, hdisjAC⟩
  have hcardABC : (A ∪ (BC ∪ C)).card = A.card + BC.card + C.card := by
    rw [Finset.card_union_of_disjoint hdisjABC,
      Finset.card_union_of_disjoint hdisjBC]
    omega
  by_cases hp : P <;> by_cases hq : Q <;> by_cases hr : R <;>
    rw [hfilter] <;> simp [hp, hq, hr, ha, hbc, hc, hcardABC,
      Finset.card_union_of_disjoint hdisjAB,
      Finset.card_union_of_disjoint hdisjAC,
      Finset.card_union_of_disjoint hdisjBC]

theorem card_filter_product_three_blocks {L : Type*} [Fintype L] (a b d : Nat)
    (hd : d = 2 * a + b) (P Q R : L → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R] :
    ((Finset.univ : Finset (L × Fin d)).filter fun p =>
      if p.2.val < a then P p.1 else if p.2.val < 2 * a then Q p.1 else R p.1).card =
      (Finset.univ : Finset L).sum (fun (v : L) =>
        (if P v then a else 0) + (if Q v then a else 0) + (if (R v) then b else 0)) := by
  classical
  let F : L → Finset (Fin d) := fun v =>
    Finset.univ.filter fun i => if i.val < a then P v else if i.val < 2 * a then Q v else R v
  let S : Finset (L × Fin d) := Finset.univ.filter fun p =>
    if p.2.val < a then P p.1 else if p.2.val < 2 * a then Q p.1 else R p.1
  have hS : S = Finset.univ.biUnion fun v => (F v).image fun i => (v, i) := by
    ext p
    rcases p with ⟨v, i⟩
    simp [S, F]
  rw [show ((Finset.univ : Finset (L × Fin d)).filter fun p =>
      if p.2.val < a then P p.1 else if p.2.val < 2 * a then Q p.1 else R p.1) = S by rfl,
    hS, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.card_image_of_injective _ (by
      intro i j hij
      exact congrArg Prod.snd hij)]
    simpa [F] using
      (card_filter_fin_three_blocks a b d hd (P v) (Q v) (R v))
  · intro v hv w hw hvw
    exact Finset.disjoint_left.mpr fun p hp hq => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨j, -, h⟩ := Finset.mem_image.mp hq
      exact hvw (congrArg Prod.fst h).symm

end MECD.Meredith
