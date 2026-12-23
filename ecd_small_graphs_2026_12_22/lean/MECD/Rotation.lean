module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-! Elementary finite-set facts used by the circulant rotation argument.
The graph-level support and color-merging correspondence is planned separately.
-/
namespace MECD.Circulants

theorem card_translate {n : Nat} (S : Finset (Fin n)) (x : Fin n) :
    (S.image (fun v => v + x)).card = S.card := by
  apply Finset.card_image_of_injective
  intro a b hab
  exact add_right_cancel hab

def collisionShifts {n : Nat} (S U : Finset (Fin n)) : Finset (Fin n) :=
  S.biUnion fun v => U.image fun u => u - v

theorem collisionShifts_card_le {n : Nat} [NeZero n] (S U : Finset (Fin n)) :
    (collisionShifts S U).card ≤ S.card * U.card := by
  unfold collisionShifts
  have hcard : ∀ v : Fin n, (U.image fun u => u - v).card = U.card := by
    intro v
    apply Finset.card_image_of_injective
    intro a b hab
    exact sub_left_injective hab
  calc
    (S.biUnion fun v => U.image fun u => u - v).card ≤
        ∑ v ∈ S, (U.image fun u => u - v).card := Finset.card_biUnion_le
    _ = S.card * U.card := by
      simp_rw [hcard]
      simp

theorem exists_shift_outside_collisionShifts {n : Nat} [NeZero n]
    (S U : Finset (Fin n)) (h : S.card * U.card < n) :
    Exists (fun x : Fin n => Not (Membership.mem (collisionShifts S U) x)) := by
  have hle := collisionShifts_card_le S U
  have huniv : (Finset.univ : Finset (Fin n)).card = n := by
    rw [Finset.card_univ, Fintype.card_fin]
  by_contra hcon
  have hforall : ∀ x : Fin n, x ∈ collisionShifts S U := by
    intro x
    by_contra hx
    exact hcon ⟨x, hx⟩
  have heq : collisionShifts S U = Finset.univ := by
    ext x
    simp [hforall x]
  have hcard : (collisionShifts S U).card = n := by rw [heq, huniv]
  omega

theorem mem_collisionShifts_iff {n : Nat} [NeZero n]
    (S U : Finset (Fin n)) (x : Fin n) :
    Iff (Membership.mem (collisionShifts S U) x)
      (Exists (fun v : Fin n => And (Membership.mem S v)
        (Membership.mem U (v + x)))) := by
  constructor
  · intro hx
    simp only [collisionShifts, Finset.mem_biUnion, Finset.mem_image] at hx
    obtain ⟨v, hvS, u, huU, huv⟩ := hx
    refine ⟨v, hvS, ?_⟩
    have h_eq : u = x + v := sub_eq_iff_eq_add.mp huv
    have h_eq2 : u = v + x := by rw [h_eq, add_comm]
    rw [← h_eq2]
    exact huU
  · intro hx
    obtain ⟨v, hvS, hvU⟩ := hx
    simp only [collisionShifts, Finset.mem_biUnion, Finset.mem_image]
    exact ⟨v, hvS, v + x, hvU, add_sub_cancel_left v x⟩

end MECD.Circulants
