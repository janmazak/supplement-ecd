module

public import MECD.CayleyAbelian
public import MECD.CayleyNeighbours
public import MECD.CayleyQuotient

@[expose] public section

namespace MECD.CayleySteps

open Graph

/-! The finite signed-neighbor set of an odd-order Cayley graph can be enumerated in signed pairs. -/

private noncomputable def negPairCode {A : Type*} [AddCommGroup A] [LinearOrder A]
    (N : Finset A) (hneg : ∀ x ∈ N, -x ∈ N) (hnofix : ∀ x ∈ N, x ≠ -x)
    (x : {x // x ∈ N}) : ({x // x ∈ N ∧ x < -x} × Bool) := by
    by_cases h : x.1 < -x.1
    · exact (⟨x.1, x.2, h⟩, false)
    · have h' : -x.1 < x.1 := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (hnofix x.1 x.2))
      exact (⟨-x.1, hneg x.1 x.2, by simpa using h'⟩, true)
private def negPairUncode {A : Type*} [AddCommGroup A] [LinearOrder A]
    (N : Finset A) (hneg : ∀ x ∈ N, -x ∈ N)
    (y : {x // x ∈ N ∧ x < -x} × Bool) : {x // x ∈ N} :=
  ⟨if y.2 then -y.1.1 else y.1.1, by
    rcases y with ⟨⟨x, hxN, _⟩, b⟩
    cases b
    · exact hxN
    · exact hneg x hxN⟩

private noncomputable def negPairEquiv {A : Type*} [AddCommGroup A] [LinearOrder A]
    (N : Finset A) (hneg : ∀ x ∈ N, -x ∈ N) (hnofix : ∀ x ∈ N, x ≠ -x) :
    {x // x ∈ N} ≃ ({x // x ∈ N ∧ x < -x} × Bool) where
  toFun := negPairCode N hneg hnofix
  invFun := negPairUncode N hneg
  left_inv x := by
    rcases x with ⟨x, hxN⟩
    by_cases h : x < -x
    · simp [negPairUncode, negPairCode, h]
    · simp [negPairUncode, negPairCode, h]
  right_inv y := by
    rcases y with ⟨⟨x, hxN, hxlt⟩, b⟩
    cases b
    · simp [negPairCode, negPairUncode, hxlt]
    · have hnlt : ¬ -x < x := not_lt_of_ge (le_of_lt hxlt)
      simp [negPairCode, negPairUncode, hnlt]

private theorem neg_ne_self_of_odd {A : Type*} [AddCommGroup A] [Finite A]
    (hodd : Odd (Nat.card A)) {x : A} (hx : x ≠ 0) : x ≠ -x := by
  intro h
  have htwo : (2 : ℕ) • x = 0 := by
    rw [two_nsmul]
    exact add_eq_zero_iff_eq_neg.mpr h
  have h1 : addOrderOf x ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero htwo
  have h2 : addOrderOf x ∣ Nat.card A := addOrderOf_dvd_natCard x
  have hcard : addOrderOf x = 1 :=
    Nat.eq_one_of_dvd_coprimes (Nat.coprime_two_left.mpr hodd) h1 h2
  exact hx (AddMonoid.addOrderOf_eq_one_iff.mp hcard)

theorem ecdIndex_cayley_odd_bounds {A : Type*} [AddCommGroup A] [Finite A]
    (S : Set A) {r : ℕ} (hr : 1 ≤ r) (hodd : Odd (Nat.card A)) (h5 : Nat.card A ≠ 5)
    (hconn : (Graph.ofSimpleGraph (SimpleGraph.circulantGraph S)).Connected)
    (hreg : ∀ v : A,
      (Graph.ofSimpleGraph (SimpleGraph.circulantGraph S)).degree v = 4 * r) :
    2 * (r : ℕ∞) + 1 ≤ (Graph.ofSimpleGraph (SimpleGraph.circulantGraph S)).ecdIndex ∧
      (Graph.ofSimpleGraph (SimpleGraph.circulantGraph S)).ecdIndex ≤ 3 * (r : ℕ∞) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have : LinearOrder A := LinearOrder.lift' (Fintype.equivFin A) (Fintype.equivFin A).injective
  let C : SimpleGraph A := SimpleGraph.circulantGraph S
  let N : Finset A := C.neighborFinset 0
  let P : Type _ := {x : A // x ∈ N ∧ x < -x}
  have hNcard : N.card = 4 * r := by
    change (C.neighborFinset 0).card = 4 * r
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    rw [← Graph.degree_ofSimpleGraph]
    exact hreg 0
  have hneg : ∀ x ∈ N, -x ∈ N := by
    intro x hx
    have hadj : C.Adj 0 x := (SimpleGraph.mem_neighborFinset C 0 x).mp hx
    have hx0 : x ≠ 0 := by
      intro h
      subst x
      exact C.irrefl hadj
    have hsym : C.Adj 0 (-x) := by
      change 0 ≠ -x ∧ (0 - -x ∈ S ∨ -x - 0 ∈ S)
      change 0 ≠ x ∧ (0 - x ∈ S ∨ x - 0 ∈ S) at hadj
      refine ⟨by simpa using hx0, ?_⟩
      rcases hadj.2 with hneg | hpos
      · exact Or.inr (by simpa using hneg)
      · exact Or.inl (by simpa using hpos)
    exact (SimpleGraph.mem_neighborFinset C 0 (-x)).mpr hsym
  have hnofix : ∀ x ∈ N, x ≠ -x := by
    intro x hx
    have hadj : C.Adj 0 x := (SimpleGraph.mem_neighborFinset C 0 x).mp hx
    have hx0 : x ≠ 0 := by
      intro h
      subst x
      exact C.irrefl hadj
    exact neg_ne_self_of_odd hodd hx0
  let pair := negPairEquiv N hneg hnofix
  have hPcard : Fintype.card P = 2 * r := by
    have hpair := Fintype.card_congr pair
    simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_bool] at hpair
    change N.card = Fintype.card P * 2 at hpair
    omega
  let e : (Fin r × Bool) ≃ P := Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega)
  let s : Fin r × Bool → A := fun p => (e p).1
  let signed : (Fin r × Bool) × Bool → A := fun p => if p.2 then -s p.1 else s p.1
  let toN : ((Fin r × Bool) × Bool) ≃ {x // x ∈ N} :=
    (e.prodCongr (Equiv.refl Bool)).trans pair.symm
  have hsigned : ∀ p, (toN p).1 = signed p := by
    rintro ⟨p, b⟩
    simp [toN, pair, signed, s, negPairEquiv, negPairUncode]
  have hsimple : Function.Injective signed := by
    intro p q hpq
    apply toN.injective
    exact Subtype.ext (hsigned p |>.symm.trans (hpq.trans (hsigned q)))
  have hNrepr : ∀ x ∈ N, ∃ p : Fin r × Bool, x = s p ∨ x = -s p := by
    intro x hx
    obtain ⟨q, hq⟩ := toN.surjective ⟨x, hx⟩
    have hval : x = signed q := by
      calc
        x = (toN q).1 := congrArg Subtype.val hq.symm
        _ = signed q := hsigned q
    rcases q with ⟨p, b⟩
    cases b
    · exact ⟨p, Or.inl hval⟩
    · exact ⟨p, Or.inr hval⟩
  let H : AddSubgroup A := AddSubgroup.closure (Set.range s)
  have hgen : H = ⊤ := by
    apply eq_top_of_contains_neighbours hconn
    intro x hx
    obtain ⟨p, hp | hp⟩ := hNrepr x ((SimpleGraph.mem_neighborFinset C 0 x).mpr hx)
    · rw [hp]
      exact AddSubgroup.subset_closure ⟨p, rfl⟩
    · rw [hp]
      exact H.neg_mem (AddSubgroup.subset_closure ⟨p, rfl⟩)
  have hsN : ∀ p, s p ∈ N := fun p => (e p).2.1
  have hgraph : C = SimpleGraph.circulantGraph (Set.range s) := by
    ext u v
    change (u ≠ v ∧ (u - v ∈ S ∨ v - u ∈ S)) ↔
      (u ≠ v ∧ (u - v ∈ Set.range s ∨ v - u ∈ Set.range s))
    constructor
    · rintro ⟨huv, huvS | hvuS⟩
      · have hdN : u - v ∈ N := by
          apply (SimpleGraph.mem_neighborFinset C 0 (u - v)).mpr
          change 0 ≠ u - v ∧ (0 - (u - v) ∈ S ∨ u - v - 0 ∈ S)
          exact ⟨by intro h; exact huv (sub_eq_zero.mp h.symm), Or.inr (by simpa using huvS)⟩
        obtain ⟨p, hp | hp⟩ := hNrepr (u - v) hdN
        · exact ⟨huv, Or.inl ⟨p, hp.symm⟩⟩
        · have hrev : v - u = s p := by
            simpa [neg_sub] using congrArg Neg.neg hp
          exact ⟨huv, Or.inr ⟨p, hrev.symm⟩⟩
      · have hdN : v - u ∈ N := by
          apply (SimpleGraph.mem_neighborFinset C 0 (v - u)).mpr
          change 0 ≠ v - u ∧ (0 - (v - u) ∈ S ∨ v - u - 0 ∈ S)
          exact ⟨by intro h; exact huv (sub_eq_zero.mp h.symm).symm, Or.inr (by simpa using hvuS)⟩
        obtain ⟨p, hp | hp⟩ := hNrepr (v - u) hdN
        · exact ⟨huv, Or.inr ⟨p, hp.symm⟩⟩
        · have hrev : u - v = s p := by
            simpa [neg_sub] using congrArg Neg.neg hp
          exact ⟨huv, Or.inl ⟨p, hrev.symm⟩⟩
    · rintro ⟨huv, huvS | hvuS⟩
      · obtain ⟨p, hp⟩ := huvS
        have hmem := (SimpleGraph.mem_neighborFinset C 0 (s p)).mp (hsN p)
        change 0 ≠ s p ∧ (0 - s p ∈ S ∨ s p - 0 ∈ S) at hmem
        refine ⟨huv, ?_⟩
        rcases hmem.2 with hneg | hpos
        · right
          simpa [hp] using hneg
        · left
          simpa [hp] using hpos
      · obtain ⟨p, hp⟩ := hvuS
        have hmem := (SimpleGraph.mem_neighborFinset C 0 (s p)).mp (hsN p)
        change 0 ≠ s p ∧ (0 - s p ∈ S ∨ s p - 0 ∈ S) at hmem
        refine ⟨huv, ?_⟩
        rcases hmem.2 with hneg | hpos
        · left
          simpa [hp] using hneg
        · right
          simpa [hp] using hpos
  have hbounds := ecdIndex_cayley_bounds hr hodd h5 s hsimple hgen
  simpa [C, hgraph] using hbounds

end MECD.CayleySteps
