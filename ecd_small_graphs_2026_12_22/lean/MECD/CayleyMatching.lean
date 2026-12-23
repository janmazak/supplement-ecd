module

public import MECD.External.Vizing
public import MECD.CirculantExamples

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

namespace MECD.CayleySteps

open Graph
open scoped Classical

/-- A regular graph together with a colour-reversing involution has a proper colouring
of its paired layers by `m + 1` colours. -/
theorem colour_matched_layers {A : Type*} [Finite A] (I : SimpleGraph A) (b : A → Bool)
    (p : A → A) {m : ℕ} (hreg : ∀ v : A, (I.neighborSet v).ncard = m)
    (hs : ∀ v w, I.Adj v w → b v = b w) (hp : Function.Involutive p)
    (hb : ∀ v, b (p v) ≠ b v)
    (ha : ∀ v w, I.Adj v w → I.Adj (p v) (p w)) :
    ∃ c : Sym2 A → Fin (m + 1), ∀ v x y, x ≠ y → (I.Adj v x ∨ x = p v) →
      (I.Adj v y ∨ y = p v) → c s(v, x) ≠ c s(v, y) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let _ : DecidableRel I.Adj := Classical.decRel _
  have hdeg : ∀ v, I.degree v ≤ m := by
    intro v
    have hv := hreg v
    rw [SimpleGraph.ncard_neighborSet] at hv
    omega
  obtain ⟨base, hbase⟩ := MECD.External.vizing_properColouring I hdeg
  let q : A → A := fun v => if b v then p v else v
  -- Use the same colouring on the two isomorphic layers.
  have hqadj : ∀ {v w}, I.Adj v w → I.Adj (q v) (q w) := by
    intro v w hadj
    have hw := hs v w hadj
    cases hv : b v
    · have hw0 : b w = false := by rw [← hw, hv]
      simp [q, hv, hw0, hadj]
    · have hw1 : b w = true := by rw [← hw, hv]
      simpa [q, hv, hw1] using ha v w hadj
  have hq_inj_layer : ∀ {v x}, b v = b x → q v = q x → v = x := by
    intro v x hbx hqx
    cases hv : b v
    · have hx : b x = false := by rw [← hbx, hv]
      simpa [q, hv, hx] using hqx
    · have hx : b x = true := by rw [← hbx, hv]
      simp only [q, hv, hx] at hqx
      exact (hp v).symm.trans ((congrArg p hqx).trans (hp x))
  have hmissing : ∀ v, ∃ d : Fin (m + 1), ∀ w, I.Adj v w → base s(v, w) ≠ d := by
    intro v
    let S : Finset (Fin (m + 1)) := (I.neighborFinset v).image (fun w => base s(v, w))
    have hScard : S.card ≤ m := by
      dsimp [S]
      calc
        ((I.neighborFinset v).image (fun w => base s(v, w))).card ≤ (I.neighborFinset v).card := Finset.card_image_le
        _ = m := by
          calc
            (I.neighborFinset v).card = I.degree v := by
              exact SimpleGraph.card_neighborFinset_eq_degree (G := I) (v := v)
            _ = (I.neighborSet v).ncard := (SimpleGraph.ncard_neighborSet I v).symm
            _ = m := hreg v
    have hnotfull : ∃ d : Fin (m + 1), d ∉ S := by
      by_contra h
      have hsub : (Finset.univ : Finset (Fin (m + 1))) ⊆ S := by
        intro d hd
        by_contra hds
        exact h ⟨d, hds⟩
      have := Finset.card_le_card hsub
      simp only [Finset.card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨d, hd⟩ := hnotfull
    refine ⟨d, ?_⟩
    intro w hw heq
    apply hd
    exact Finset.mem_image.mpr ⟨w, (SimpleGraph.mem_neighborFinset I v w).mpr hw, heq⟩
  let miss : A → Fin (m + 1) := fun v => Classical.choose (hmissing v)
  have hmiss : ∀ v w, I.Adj v w → base s(v, w) ≠ miss v := fun v => (Classical.choose_spec (hmissing v))
  let cf : A → A → Fin (m + 1) := fun a z =>
    if q a = q z then miss (q a) else base s(q a, q z)
  have hcf : ∀ a z, cf a z = cf z a := by
    intro a z
    dsimp [cf]
    by_cases h : q a = q z
    · simp [h]
    · have hr : q z ≠ q a := fun hza => h hza.symm
      simp [h, hr, Sym2.eq_swap]
  let c : Sym2 A → Fin (m + 1) := Sym2.lift ⟨cf, hcf⟩
  have hedge (a z : A) : c s(a, z) = if q a = q z then miss (q a) else base s(q a, q z) := by
    simp [c, cf]
  refine ⟨c, ?_⟩
  intro v x y hxy hix hiy
  have hqvp : q (p v) = q v := by
    cases hv : b v
    · have hpv : b (p v) = true := by
        cases hbp : b (p v)
        · have hneq := hb v
          rw [hv, hbp] at hneq
          exact (hneq rfl).elim
        · rfl
      simp [q, hv, hpv, hp v]
    · have hpv : b (p v) = false := by
        cases hbp : b (p v)
        · rfl
        · have hneq := hb v
          rw [hv, hbp] at hneq
          exact (hneq rfl).elim
      simp [q, hv, hpv]
  by_cases hx : x = p v
  · subst x
    have hyadj : I.Adj v y := hiy.resolve_right (by intro h; exact hxy h.symm)
    have hqy : I.Adj (q v) (q y) := hqadj hyadj
    have hne : q v ≠ q y := hqy.ne
    simp [hedge, hqvp, hne]
    exact (hmiss (q v) (q y) hqy).symm
  · by_cases hy : y = p v
    · have hxad := hix.resolve_right hx
      have hqvx : I.Adj (q v) (q x) := hqadj hxad
      have eqy : q v = q y := by rw [hy, hqvp.symm]
      have hqyx : q y ≠ q x := by rw [← eqy]; exact hqvx.ne
      have hm : base s(q y, q x) ≠ miss (q y) := by
        simpa [eqy, Sym2.eq_swap] using hmiss (q v) (q x) hqvx
      simpa [hedge, eqy, hqyx] using hm
    · have hxad := hix.resolve_right hx
      have hyad := hiy.resolve_right hy
      have hqvx : I.Adj (q v) (q x) := hqadj hxad
      have hqvy : I.Adj (q v) (q y) := hqadj hyad
      have hqxqvy : q x ≠ q y := by
        intro heq
        have hbxy : b x = b y := (hs v x hxad).symm.trans (hs v y hyad)
        exact hxy (hq_inj_layer hbxy heq)
      simp [hedge, hqvx.ne, hqvy.ne]
      apply hbase (q v) _ _ (MECD.CirculantExamples.exInc_of_adj hqvx)
        (MECD.CirculantExamples.exInc_of_adj hqvy)
      · intro heq
        rcases Sym2.eq_iff.mp heq with ⟨-, hxyq⟩ | ⟨hvxq, hqyv⟩
        · exact hqxqvy hxyq
        · exact hqvy.ne hvxq


end MECD.CayleySteps
