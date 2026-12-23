module

public import MECD.Rotation
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! Finite support-translation consequences for the circulant rotation proof.
These statements do not formalize graph automorphisms or merging ecds.
-/
namespace MECD.Circulants

theorem exists_shift_disjoint {n : Nat} [NeZero n]
    (S U : Finset (Fin n)) (h : S.card * U.card < n) :
    Exists (fun x : Fin n => Disjoint (S.image (fun v => v + x)) U) := by
  obtain ⟨x, hx⟩ := exists_shift_outside_collisionShifts S U h
  refine ⟨x, Finset.disjoint_left.mpr ?_⟩
  intro y hyS hyU
  simp only [Finset.mem_image] at hyS
  obtain ⟨v, hvS, hvy⟩ := hyS
  have hvU : Membership.mem U (v + x) := by rw [hvy]; exact hyU
  exact hx ((mem_collisionShifts_iff S U x).2 ⟨v, hvS, hvU⟩)

theorem exists_shift_disjoint_two {n : Nat} [NeZero n]
    (S U W : Finset (Fin n))
    (h : S.card * (U.card + W.card) < n) :
    Exists (fun x : Fin n =>
      And (Disjoint (S.image (fun v => v + x)) U)
        (Disjoint (S.image (fun v => v + x)) W)) := by
  have hunion : (U ∪ W).card ≤ U.card + W.card := Finset.card_union_le U W
  have hbound : S.card * (U ∪ W).card < n := by
    calc
      S.card * (U ∪ W).card ≤ S.card * (U.card + W.card) :=
        Nat.mul_le_mul_left S.card hunion
      _ < n := h
  obtain ⟨x, hx⟩ := exists_shift_disjoint S (U ∪ W) hbound
  refine ⟨x, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro y hyS hyU
    exact (Finset.disjoint_left.mp hx) hyS (Finset.mem_union.mpr (Or.inl hyU))
  · apply Finset.disjoint_left.mpr
    intro y hyS hyW
    exact (Finset.disjoint_left.mp hx) hyS (Finset.mem_union.mpr (Or.inr hyW))

theorem card_many_collisionShifts_le {n : Nat} [NeZero n]
    (T : Finset (Finset (Fin n))) (U : Finset (Fin n)) :
    (T.biUnion (fun S => collisionShifts S U)).card
      <= (Finset.sum T (fun S => S.card)) * U.card := by
  calc
    (T.biUnion fun S => collisionShifts S U).card
        <= ∑ S ∈ T, (collisionShifts S U).card := Finset.card_biUnion_le
    _ <= ∑ S ∈ T, S.card * U.card :=
      Finset.sum_le_sum fun S _ => collisionShifts_card_le S U
    _ = (Finset.sum T fun S => S.card) * U.card := by
      rw [Finset.sum_mul]

theorem exists_shift_avoiding_family {n : Nat} [NeZero n]
    (T : Finset (Finset (Fin n))) (U : Finset (Fin n))
    (h : (Finset.sum T (fun S => S.card)) * U.card < n) :
    Exists (fun x : Fin n =>
      forall S, Membership.mem T S -> Disjoint (S.image (fun v => v + x)) U) := by
  have hle := card_many_collisionShifts_le T U
  have hlt : (T.biUnion fun S => collisionShifts S U).card
      < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt hle h
  obtain ⟨x, _hxmem, hxnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨x, ?_⟩
  intro S hST
  apply Finset.disjoint_left.mpr
  intro y hyS hyU
  simp only [Finset.mem_image] at hyS
  obtain ⟨v, hvS, hvy⟩ := hyS
  have hvU : Membership.mem U (v + x) := by rw [hvy]; exact hyU
  apply hxnot
  simp only [Finset.mem_biUnion]
  exact ⟨S, hST, (mem_collisionShifts_iff S U x).2 ⟨v, hvS, hvU⟩⟩

end MECD.Circulants
