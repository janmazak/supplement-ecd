module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Pairing the true and false incidence vertices (E5d, for P29)

If exactly `k` of the `2k` indices satisfy `P`, the indices can be grouped into `k` fibres of size
two, each containing one index satisfying `P` and one not satisfying it. This is the combinatorial
core of the Eulerian expansion (`thm:eulerian-expand-ecd`): the `k` passages through a vertex pair
an entering edge of one colour with a leaving edge of the other colour.
-/

namespace MECD

/-- Pairing of a balanced predicate on `Fin (2 * k)`. -/
theorem exists_pairing_fibres (k : ℕ) (P : Fin (2 * k) → Prop) [DecidablePred P]
    (hcard : (Finset.univ.filter P).card = k) :
    ∃ τ : Fin (2 * k) → Fin k,
      (∀ i i' : Fin (2 * k), i ≠ i' → τ i = τ i' → (P i ↔ ¬ P i')) ∧
      ∀ t : Fin k, (Finset.univ.filter (fun i => τ i = t)).card = 2 := by
  have hF : Fintype.card {i // P i} = k := by
    rw [Fintype.card_subtype]
    exact hcard
  have hT : Fintype.card {i // ¬ P i} = k := by
    rw [Fintype.card_subtype]
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * k))))
      P
    simp only [Finset.card_univ, Fintype.card_fin] at h
    rw [hcard] at h
    omega
  let e1 : {i // P i} ≃ Fin k := Fintype.equivFinOfCardEq hF
  let e2 : {i // ¬ P i} ≃ Fin k := Fintype.equivFinOfCardEq hT
  let τ : Fin (2 * k) → Fin k := fun i => if h : P i then e1 ⟨i, h⟩ else e2 ⟨i, h⟩
  have hτP : ∀ i (h : P i), τ i = e1 ⟨i, h⟩ := fun i h => dite_eq_left h
  have hτN : ∀ i (h : ¬ P i), τ i = e2 ⟨i, h⟩ := fun i h => dite_eq_right h
  refine ⟨τ, ?_, ?_⟩
  · intro i i' hne heq
    by_cases h : P i
    · by_cases h' : P i'
      · exfalso
        rw [hτP i h, hτP i' h'] at heq
        exact hne (congrArg Subtype.val (e1.injective heq))
      · exact ⟨fun _ => h', fun _ => h⟩
    · by_cases h' : P i'
      · exact ⟨fun h0 => absurd h0 h, fun h0 => absurd h' h0⟩
      · exfalso
        rw [hτN i h, hτN i' h'] at heq
        exact hne (congrArg Subtype.val (e2.injective heq))
  · intro t
    have hu : P (e1.symm t).1 := (e1.symm t).2
    have hw : ¬ P (e2.symm t).1 := (e2.symm t).2
    have hfib : Finset.univ.filter (fun i => τ i = t) = {(e1.symm t).1, (e2.symm t).1} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hi
        by_cases h : P i
        · rw [hτP i h] at hi
          left
          have : (⟨i, h⟩ : {i // P i}) = e1.symm t := (Equiv.eq_symm_apply e1).2 hi
          exact congrArg Subtype.val this
        · rw [hτN i h] at hi
          right
          have : (⟨i, h⟩ : {i // ¬ P i}) = e2.symm t := (Equiv.eq_symm_apply e2).2 hi
          exact congrArg Subtype.val this
      · rintro (rfl | rfl)
        · rw [hτP _ hu]
          exact e1.apply_symm_apply t
        · rw [hτN _ hw]
          exact e2.apply_symm_apply t
    have hne : (e1.symm t).1 ≠ (e2.symm t).1 := fun h => hw (h ▸ hu)
    rw [hfib, Finset.card_pair hne]

end MECD
