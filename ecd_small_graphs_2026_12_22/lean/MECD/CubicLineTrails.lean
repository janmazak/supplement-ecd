module

public import MECD.CubicLineSplit
public import MECD.CubicLineDuality

@[expose] public section

/-! Choosing the marks (paper `lem:cycle-marks`), stated for the trails in the line graph. -/

namespace MECD.CubicLine

variable {V : Type*} [Fintype V] [DecidableEq V] (R : Rot V)

/-- The edge `i` of the triangle at `v` belongs to the trail of the cycle of the 2-factor through `v`:
the direct edge `0` if `v` is not marked, and the detour, edges `1` and `2`, if `v` is marked. -/
def InTrail (D : Finset V) (v : V) (i : Fin 3) : Prop := i = 0 ↔ v ∉ D

/-- The transitions selected by `t` at a vertex of the line graph alternate: every class occurs zero or
two times among them, the second time with the other bit. -/
def IsAltOn (t : Fin 4 → Prop) (x : Fin 4 → ℕ × Bool) : Prop :=
  (∀ i j, t i → t j → i ≠ j → (x i).1 = (x j).1 → (x i).2 ≠ (x j).2) ∧
    ∀ i, t i → ∃ j, t j ∧ j ≠ i ∧ (x j).1 = (x i).1

/-- `g` is a local ecd colouring with two classes of the union of the trails of the 2-factor. -/
structure Rot.IsTrailColouring (D : Finset V) (g : V → Fin 3 → ℕ × Bool) : Prop where
  lt : ∀ v i, InTrail D v i → (g v i).1 < 2
  arc : ∀ v, IsAltOn ![InTrail D v 0, InTrail D v 2, InTrail D (R.σ v) 0, InTrail D (R.σ v) 1]
    ![g v 0, g v 2, g (R.σ v) 0, g (R.σ v) 1]
  matching : ∀ v, IsAltOn
    ![InTrail D v 1, InTrail D v 2, InTrail D (R.p v) 1, InTrail D (R.p v) 2]
    ![g v 1, g v 2, g (R.p v) 1, g (R.p v) 2]

/-- A filter with a single member counts that member, if it lies in `S`. -/
private theorem card_filter_single {I : Type*} [DecidableEq I] (S : Finset I) (P : I → Prop)
    [DecidablePred P] (i0 : I) (h : ∀ i, P i ↔ i = i0) :
    (S.filter P).card = if i0 ∈ S then 1 else 0 := by
  have hP : S.filter P = S.filter (fun i => i = i0) := Finset.filter_congr (fun i _ => h i)
  rw [hP, Finset.filter_eq']
  split_ifs <;> simp

/-- A filter with two distinct members counts the members lying in `S`. -/
private theorem card_filter_pair {I : Type*} [DecidableEq I] (S : Finset I) (P : I → Prop)
    [DecidablePred P] (i0 i1 : I) (hne : i0 ≠ i1) (h : ∀ i, P i ↔ (i = i0 ∨ i = i1)) :
    (S.filter P).card = (if i0 ∈ S then 1 else 0) + (if i1 ∈ S then 1 else 0) := by
  have hp : ∀ i, (if P i then (1 : ℕ) else 0) =
      (if i = i0 then 1 else 0) + (if i = i1 then 1 else 0) := by
    intro i
    by_cases h0 : i = i0
    · simp [h0, h, hne]
    · by_cases h1 : i = i1
      · simp [h1, h, hne.symm]
      · simp [h0, h1, h]
  rw [Finset.card_filter, Finset.sum_congr rfl (fun i _ => hp i), Finset.sum_add_distrib]
  simp

/-- A filter with no members is empty. -/
private theorem card_filter_none {I : Type*} (S : Finset I) (P : I → Prop) [DecidablePred P]
    (h : ∀ i, ¬ P i) : (S.filter P).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun i _ => h i

/-- The sum of two indicators is even exactly when the two propositions agree. -/
private theorem even_ite_add_ite (A B : Prop) [Decidable A] [Decidable B] :
    Even ((if A then 1 else 0) + (if B then 1 else 0) : ℕ) ↔ (A ↔ B) := by
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]

/-- Two bits of `ZMod 2` with sum `1` differ. -/
private theorem zmod2_bits : ∀ x y : ZMod 2, x + y = 1 → decide (x = 1) ≠ decide (y = 1) := by
  decide

/-- Given classes `x ≠ y` and the classes `a ≠ x`, `b ≠ y` of the other two transitions, the class
of the partner of `x` is `y` and the class of the partner of `y` is `x`. -/
private theorem zmod2_perm : ∀ x y a b : ZMod 2, x ≠ a → y ≠ b → x ≠ y → b = x ∧ a = y := by
  decide

/-- Two selected transitions with equal classes and different bits form an alternating pair. -/
private theorem isAltOn_two {t : Fin 4 → Prop} {x : Fin 4 → ℕ × Bool} {i j : Fin 4} (hij : i ≠ j)
    (ht : ∀ k, t k ↔ (k = i ∨ k = j)) (hc : (x i).1 = (x j).1) (hb : (x i).2 ≠ (x j).2) :
    IsAltOn t x := by
  unfold IsAltOn
  refine ⟨fun a b ha hb' hab hcl => ?_, fun a ha => ?_⟩
  · rcases (ht a).1 ha with h1 | h1 <;> rcases (ht b).1 hb' with h2 | h2
    · exact absurd (h1.trans h2.symm) hab
    · rw [h1, h2]; exact hb
    · rw [h1, h2]; exact hb.symm
    · exact absurd (h1.trans h2.symm) hab
  · rcases (ht a).1 ha with h1 | h1
    · exact ⟨j, (ht j).2 (Or.inr rfl), fun e => hij (h1.symm.trans e.symm), by rw [h1]; exact hc.symm⟩
    · exact ⟨i, (ht i).2 (Or.inl rfl), fun e => hij (e.trans h1), by rw [h1]; exact hc⟩

/-- Two pairs of selected transitions: the transitions of each pair have equal classes and different
bits, and the two pairs have different classes. -/
private theorem isAltOn_four {t : Fin 4 → Prop} {x : Fin 4 → ℕ × Bool} {i1 j1 i2 j2 : Fin 4}
    (hi1 : i1 ≠ j1) (hi2 : i2 ≠ j2)
    (ht : ∀ k, t k ↔ (k = i1 ∨ k = j1 ∨ k = i2 ∨ k = j2))
    (hc1 : (x i1).1 = (x j1).1) (hb1 : (x i1).2 ≠ (x j1).2)
    (hc2 : (x i2).1 = (x j2).1) (hb2 : (x i2).2 ≠ (x j2).2)
    (hcross : (x i1).1 ≠ (x i2).1) : IsAltOn t x := by
  unfold IsAltOn
  have hA : ∀ a, (a = i1 ∨ a = j1) → (x a).1 = (x i1).1 := by
    rintro a (h | h)
    · rw [h]
    · rw [h]; exact hc1.symm
  have hB : ∀ b, (b = i2 ∨ b = j2) → (x b).1 = (x i2).1 := by
    rintro b (h | h)
    · rw [h]
    · rw [h]; exact hc2.symm
  have hmix : ∀ a b, (a = i1 ∨ a = j1) → (b = i2 ∨ b = j2) → (x a).1 ≠ (x b).1 :=
    fun a b ha hb e => hcross ((hA a ha).symm.trans (e.trans (hB b hb)))
  have hmix2 : ∀ a b, (a = i2 ∨ a = j2) → (b = i1 ∨ b = j1) → (x a).1 ≠ (x b).1 :=
    fun a b ha hb e => hmix b a hb ha e.symm
  refine ⟨fun a b ha hb' hab hcl => ?_, fun a ha => ?_⟩
  · rcases (ht a).1 ha with h1 | h1 | h1 | h1 <;> rcases (ht b).1 hb' with h2 | h2 | h2 | h2
    · exact absurd (h1.trans h2.symm) hab
    · rw [h1, h2]; exact hb1
    · exact absurd hcl (hmix a b (Or.inl h1) (Or.inl h2))
    · exact absurd hcl (hmix a b (Or.inl h1) (Or.inr h2))
    · rw [h1, h2]; exact hb1.symm
    · exact absurd (h1.trans h2.symm) hab
    · exact absurd hcl (hmix a b (Or.inr h1) (Or.inl h2))
    · exact absurd hcl (hmix a b (Or.inr h1) (Or.inr h2))
    · exact absurd hcl (hmix2 a b (Or.inl h1) (Or.inl h2))
    · exact absurd hcl (hmix2 a b (Or.inl h1) (Or.inr h2))
    · exact absurd (h1.trans h2.symm) hab
    · rw [h1, h2]; exact hb2
    · exact absurd hcl (hmix2 a b (Or.inr h1) (Or.inl h2))
    · exact absurd hcl (hmix2 a b (Or.inr h1) (Or.inr h2))
    · rw [h1, h2]; exact hb2.symm
    · exact absurd (h1.trans h2.symm) hab
  · rcases (ht a).1 ha with h | h | h | h
    · exact ⟨j1, (ht j1).2 (Or.inr (Or.inl rfl)), fun e => hi1 (h.symm.trans e.symm),
        by rw [h]; exact hc1.symm⟩
    · exact ⟨i1, (ht i1).2 (Or.inl rfl), fun e => hi1 (e.trans h), by rw [h]; exact hc1⟩
    · exact ⟨j2, (ht j2).2 (Or.inr (Or.inr (Or.inr rfl))), fun e => hi2 (h.symm.trans e.symm),
        by rw [h]; exact hc2.symm⟩
    · exact ⟨i2, (ht i2).2 (Or.inr (Or.inr (Or.inl rfl))), fun e => hi2 (e.trans h),
        by rw [h]; exact hc2⟩

/-- No selected transition: the alternation condition holds vacuously. -/
private theorem isAltOn_none {t : Fin 4 → Prop} {x : Fin 4 → ℕ × Bool} (ht : ∀ k, ¬ t k) :
    IsAltOn t x := by
  unfold IsAltOn
  exact ⟨fun a _ ha _ _ _ _ => absurd ha (ht a), fun a ha => absurd ha (ht a)⟩

/-- The partner `p v` if the trails are split at `v` (the two arcs at `v` have different classes),
and `v` otherwise. -/
private def ysArc (κ : V → ZMod 2) (v : V) : V :=
  if κ v ≠ κ (R.σ.symm v) then R.p v else v

/-- The class of the edge `(v, i)` of the trails: for the detour edge `1` of a marked vertex it is the
class of the arc `σ⁻¹ v`, otherwise the class of the arc `v`. -/
private def trailCls (D : Finset V) (κ : V → ZMod 2) (v : V) (i : Fin 3) : ZMod 2 :=
  if v ∈ D ∧ i = 1 then κ (R.σ.symm v) else κ v

/-- The unknowns of the parity system: the ends of the equations, indexed by `V ⊕ V`. -/
private def solU (D : Finset V) : V ⊕ V → V × Fin 3 :=
  Sum.elim (fun a => (a, if a ∈ D then 2 else 0)) (fun v => if v ∈ D then (v, 2) else (v, 1))

private def solW (D : Finset V) (κ : V → ZMod 2) : V ⊕ V → V × Fin 3 :=
  Sum.elim (fun a => (R.σ a, if R.σ a ∈ D then 1 else 0))
    (fun v => if v ∈ D then (ysArc R κ v, 1) else (v, 1))

private def solB (D : Finset V) : V ⊕ V → ZMod 2 :=
  Sum.elim (fun _ => 1) (fun v => if v ∈ D then 1 else 0)

omit [Fintype V] [DecidableEq V] in
private theorem ysArc_of_eq {κ : V → ZMod 2} {v : V} (h : κ v = κ (R.σ.symm v)) :
    ysArc R κ v = v := by
  simp [ysArc, h]

omit [Fintype V] [DecidableEq V] in
private theorem ysArc_of_ne {κ : V → ZMod 2} {v : V} (h : κ v ≠ κ (R.σ.symm v)) :
    ysArc R κ v = R.p v := by
  simp [ysArc, h]

omit [Fintype V] in
private theorem ysArc_mem {W D : Finset V} {κ : V → ZMod 2} (hM : R.Marks W D κ) {v : V}
    (hv : v ∈ D) : ysArc R κ v ∈ D := by
  unfold ysArc
  split_ifs with h
  · by_contra hpv
    exact h (hM.one v hv hpv)
  · exact hv

omit [Fintype V] in
private theorem ysArc_ysArc {W D : Finset V} {κ : V → ZMod 2} (hM : R.Marks W D κ) {v : V}
    (hv : v ∈ D) : ysArc R κ (ysArc R κ v) = v := by
  by_cases h : κ v = κ (R.σ.symm v)
  · rw [ysArc_of_eq R h, ysArc_of_eq R h]
  · have hpv : R.p v ∈ D := by
      by_contra hpv
      exact h (hM.one v hv hpv)
    have hsplit : κ (R.p v) ≠ κ (R.σ.symm (R.p v)) := fun h' => h ((hM.both v hv hpv).2.mpr h')
    rw [ysArc_of_ne R h, ysArc_of_ne R hsplit, R.p_p]

omit [Fintype V] in
private theorem trailCls_of_ne {D : Finset V} {κ : V → ZMod 2} (v : V) {i : Fin 3} (hi : i ≠ 1) :
    trailCls R D κ v i = κ v := by
  simp [trailCls, hi]

omit [Fintype V] in
private theorem trailCls_one {D : Finset V} {κ : V → ZMod 2} {v : V} (hv : v ∈ D) :
    trailCls R D κ v 1 = κ (R.σ.symm v) := by
  simp [trailCls, hv]

omit [Fintype V] in
private theorem solU_zero {D : Finset V} {v : V} (hv : v ∉ D) (i : V ⊕ V) :
    solU D i = (v, 0) ↔ i = Sum.inl v := by
  rcases i with a | w
  · constructor
    · intro h
      have h1 : a = v := congrArg Prod.fst h
      rw [h1]
    · intro h
      have ha : a = v := Sum.inl.inj h
      subst ha
      simp [solU, hv]
  · constructor
    · intro h
      have h' : (if w ∈ D then ((w, 2) : V × Fin 3) else (w, 1)) = (v, 0) := h
      split_ifs at h' <;> simp at h'
    · intro h
      simp at h

omit [Fintype V] in
private theorem solW_zero {D : Finset V} {κ : V → ZMod 2} {v : V} (hv : v ∉ D) (i : V ⊕ V) :
    solW R D κ i = (v, 0) ↔ i = Sum.inl (R.σ.symm v) := by
  rcases i with a | w
  · constructor
    · intro h
      have h1 : R.σ a = v := congrArg Prod.fst h
      exact congrArg Sum.inl ((Equiv.eq_symm_apply R.σ).mpr h1)
    · intro h
      have ha : a = R.σ.symm v := Sum.inl.inj h
      subst ha
      show (R.σ (R.σ.symm v), if R.σ (R.σ.symm v) ∈ D then (1 : Fin 3) else 0) = (v, 0)
      rw [Equiv.apply_symm_apply]
      simp [hv]
  · constructor
    · intro h
      have h' : (if w ∈ D then (ysArc R κ w, (1 : Fin 3)) else (w, 1)) = (v, 0) := h
      split_ifs at h' <;> simp at h'
    · intro h
      simp at h

omit [Fintype V] in
private theorem solU_two {D : Finset V} {v : V} (hv : v ∈ D) (i : V ⊕ V) :
    solU D i = (v, 2) ↔ (i = Sum.inl v ∨ i = Sum.inr v) := by
  rcases i with a | w
  · constructor
    · intro h
      have h1 : a = v := congrArg Prod.fst h
      exact Or.inl (congrArg Sum.inl h1)
    · intro h
      rcases h with h | h
      · have ha : a = v := Sum.inl.inj h
        subst ha
        simp [solU, hv]
      · simp at h
  · constructor
    · intro h
      have h' : (if w ∈ D then ((w, 2) : V × Fin 3) else (w, 1)) = (v, 2) := h
      have hwv : w = v := by
        split_ifs at h' with hw
        · exact congrArg Prod.fst h'
        · simp at h'
      exact Or.inr (congrArg Sum.inr hwv)
    · intro h
      rcases h with h | h
      · simp at h
      · have hwv : w = v := Sum.inr.inj h
        subst hwv
        simp [solU, hv]

omit [Fintype V] in
private theorem solU_ne_one {D : Finset V} {v : V} (hv : v ∈ D) (i : V ⊕ V) :
    ¬ (solU D i = (v, 1)) := by
  intro h
  rcases i with a | w
  · have h' : (a, if a ∈ D then (2 : Fin 3) else 0) = (v, 1) := h
    have h'' := congrArg Prod.snd h'
    split_ifs at h'' <;> simp at h''
  · have h' : (if w ∈ D then ((w, 2) : V × Fin 3) else (w, 1)) = (v, 1) := h
    split_ifs at h' with hw
    · simp at h'
    · have hwv : w = v := congrArg Prod.fst h'
      exact hw (by rw [hwv]; exact hv)

omit [Fintype V] in
private theorem solW_ne_two (v : V) (κ : V → ZMod 2) (D : Finset V) (i : V ⊕ V) :
    ¬ (solW R D κ i = (v, 2)) := by
  intro h
  rcases i with a | w
  · have h' : (R.σ a, if R.σ a ∈ D then (1 : Fin 3) else 0) = (v, 2) := h
    have h'' := congrArg Prod.snd h'
    split_ifs at h'' <;> simp at h''
  · have h' : (if w ∈ D then (ysArc R κ w, (1 : Fin 3)) else (w, 1)) = (v, 2) := h
    split_ifs at h' <;> simp at h'

omit [Fintype V] in
private theorem solW_one {W D : Finset V} {κ : V → ZMod 2} (hM : R.Marks W D κ) {v : V}
    (hv : v ∈ D) (i : V ⊕ V) :
    solW R D κ i = (v, 1) ↔ (i = Sum.inl (R.σ.symm v) ∨ i = Sum.inr (ysArc R κ v)) := by
  rcases i with a | w
  · constructor
    · intro h
      have h1 : R.σ a = v := congrArg Prod.fst h
      exact Or.inl (congrArg Sum.inl ((Equiv.eq_symm_apply R.σ).mpr h1))
    · intro h
      rcases h with h | h
      · have ha : a = R.σ.symm v := Sum.inl.inj h
        subst ha
        show (R.σ (R.σ.symm v), if R.σ (R.σ.symm v) ∈ D then (1 : Fin 3) else 0) = (v, 1)
        rw [Equiv.apply_symm_apply]
        simp [hv]
      · simp at h
  · constructor
    · intro h
      have h' : (if w ∈ D then (ysArc R κ w, (1 : Fin 3)) else (w, 1)) = (v, 1) := h
      split_ifs at h' with hw
      · have hy : ysArc R κ w = v := congrArg Prod.fst h'
        have hwy : w = ysArc R κ v := (ysArc_ysArc R hM hw).symm.trans (by rw [hy])
        exact Or.inr (congrArg Sum.inr hwy)
      · have hwv : w = v := congrArg Prod.fst h'
        exact (hw (by rw [hwv]; exact hv)).elim
    · intro h
      show (if w ∈ D then (ysArc R κ w, (1 : Fin 3)) else (w, 1)) = (v, 1)
      rcases h with h | h
      · simp at h
      · have hwy : w = ysArc R κ v := Sum.inr.inj h
        have hw : w ∈ D := by rw [hwy]; exact ysArc_mem R hM hv
        have hy : ysArc R κ w = v := by rw [hwy]; exact ysArc_ysArc R hM hv
        simp [hw, hy]

/-- Solvability of the parity system: every set of equations whose variables occur an even number of
times in total has zero right-hand side. -/
private theorem sol_sum_zero {W D : Finset V} {κ : V → ZMod 2} (hM : R.Marks W D κ)
    (S : Finset (V ⊕ V))
    (hS : ∀ x : V × Fin 3, Even ((S.filter fun i => solU D i = x).card +
      (S.filter fun i => solW R D κ i = x).card)) :
    ∑ i ∈ S, solB D i = 0 := by
  have hP0 : ∀ v, v ∉ D → (Sum.inl v ∈ S ↔ Sum.inl (R.σ.symm v) ∈ S) := by
    intro v hv
    have h := hS (v, 0)
    rw [card_filter_single S _ (Sum.inl v) (solU_zero hv),
      card_filter_single S _ (Sum.inl (R.σ.symm v)) (solW_zero R hv)] at h
    exact (even_ite_add_ite _ _).1 h
  have hP2 : ∀ v, v ∈ D → (Sum.inl v ∈ S ↔ Sum.inr v ∈ S) := by
    intro v hv
    have h := hS (v, 2)
    rw [card_filter_pair S _ (Sum.inl v) (Sum.inr v) (by simp) (solU_two hv),
      card_filter_none S _ (solW_ne_two R v κ D), add_zero] at h
    exact (even_ite_add_ite _ _).1 h
  have hP1 : ∀ v, v ∈ D → (Sum.inl (R.σ.symm v) ∈ S ↔ Sum.inr (ysArc R κ v) ∈ S) := by
    intro v hv
    have h := hS (v, 1)
    rw [card_filter_none S _ (solU_ne_one hv),
      card_filter_pair S _ (Sum.inl (R.σ.symm v)) (Sum.inr (ysArc R κ v)) (by simp)
        (solW_one R hM hv), zero_add] at h
    exact (even_ite_add_ite _ _).1 h
  have hT : ∀ v, κ v = κ (R.σ.symm v) → (Sum.inl v ∈ S ↔ Sum.inl (R.σ.symm v) ∈ S) := by
    intro v hκ
    by_cases hv : v ∈ D
    · have h1 := hP1 v hv
      rw [ysArc_of_eq R hκ] at h1
      exact (hP2 v hv).trans h1.symm
    · exact hP0 v hv
  obtain ⟨T, hTdef⟩ : ∃ T : Finset V, T = Finset.univ.filter fun a => Sum.inl a ∈ S := ⟨_, rfl⟩
  have hTmem : ∀ a, a ∈ T ↔ Sum.inl a ∈ S := by
    intro a
    rw [hTdef]
    simp
  have hEven : Even (T.card + (T ∩ D).card) := by
    refine hM.even T (fun v hκ => ?_)
    rw [hTmem, hTmem]
    exact hT v hκ
  have e1 : ∑ i ∈ S, solB D i = ∑ i : V ⊕ V, if i ∈ S then solB D i else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp
  have f1 : ∑ a : V, (if Sum.inl a ∈ S then (1 : ZMod 2) else 0) = (T.card : ZMod 2) := by
    rw [hTdef, Finset.sum_boole]
  have hfilt : (Finset.univ.filter fun v => Sum.inl v ∈ S ∧ v ∈ D) = T ∩ D := by
    ext v
    simp [hTmem]
  have f2 : ∑ v : V, (if Sum.inr v ∈ S then (if v ∈ D then (1 : ZMod 2) else 0) else 0) =
      ((T ∩ D).card : ZMod 2) := by
    have term : ∀ v : V, (if Sum.inr v ∈ S then (if v ∈ D then (1 : ZMod 2) else 0) else 0) =
        if Sum.inl v ∈ S ∧ v ∈ D then 1 else 0 := by
      intro v
      by_cases hv : v ∈ D
      · by_cases hL : Sum.inl v ∈ S
        · have hR := (hP2 v hv).mp hL
          simp [hv, hL, hR]
        · have hR : Sum.inr v ∉ S := fun h => hL ((hP2 v hv).mpr h)
          simp [hv, hL, hR]
      · simp [hv]
    rw [Finset.sum_congr rfl (fun v _ => term v), Finset.sum_boole, hfilt]
  have hsum : ∑ i ∈ S, solB D i = ((T.card + (T ∩ D).card : ℕ) : ZMod 2) := by
    rw [e1, Fintype.sum_sum_type, Nat.cast_add, ← f1, ← f2]
    simp only [solB, Sum.elim_inl, Sum.elim_inr]
  rw [hsum]
  exact (ZMod.natCast_eq_zero_iff_even).2 hEven

/-- The colour of the edge `(v, i)` of the trails: its class and the bit given by the solution `c`. -/
private def trailCol (D : Finset V) (κ : V → ZMod 2) (c : V × Fin 3 → ZMod 2) (v : V) (i : Fin 3) :
    ℕ × Bool :=
  ((trailCls R D κ v i).val, decide (c (v, i) = 1))

/-- The marks and trail classes give an ecd of the union of the trails with two colours. -/
theorem exists_trailColouring_with_classes {W D : Finset V} {κ : V → ZMod 2}
    (hM : R.Marks W D κ) :
    ∃ g, R.IsTrailColouring D g ∧
      ∀ v i, InTrail D v i → (g v i).1 = (if i = 1 then κ (R.σ.symm v) else κ v).val := by
  obtain ⟨c, hc⟩ := exists_solution (solU D) (solW R D κ) (solB D) (sol_sum_zero R hM)
  have e1 : ∀ v, v ∈ D → solU D (Sum.inr v) = (v, 2) := fun v hv => by simp [solU, hv]
  have e2 : ∀ v, v ∈ D → solW R D κ (Sum.inr v) = (ysArc R κ v, 1) := fun v hv => by
    simp [solW, hv]
  have e3 : ∀ v, v ∈ D → solB D (Sum.inr v) = 1 := fun v hv => by simp [solB, hv]
  have hA : ∀ v, c (v, if v ∈ D then 2 else 0) + c (R.σ v, if R.σ v ∈ D then 1 else 0) = 1 :=
    fun v => hc (Sum.inl v)
  have hB : ∀ v, v ∈ D → c (v, 2) + c (ysArc R κ v, 1) = 1 := by
    intro v hv
    have h := hc (Sum.inr v)
    rw [e1 v hv, e2 v hv, e3 v hv] at h
    exact h
  have hkS : ∀ v, R.σ v ∉ D → κ (R.σ v) = κ v := by
    intro v hσ
    have h := hM.unmarked (R.σ v) hσ
    rwa [Equiv.symm_apply_apply] at h
  have hAvv : ∀ v, v ∈ D → R.σ v ∈ D → c (v, 2) + c (R.σ v, 1) = 1 := by
    intro v hv hσ
    have h := hA v
    simpa [hv, hσ] using h
  have hAvn : ∀ v, v ∈ D → R.σ v ∉ D → c (v, 2) + c (R.σ v, 0) = 1 := by
    intro v hv hσ
    have h := hA v
    simpa [hv, hσ] using h
  have hAnv : ∀ v, v ∉ D → R.σ v ∈ D → c (v, 0) + c (R.σ v, 1) = 1 := by
    intro v hv hσ
    have h := hA v
    simpa [hv, hσ] using h
  have hAnn : ∀ v, v ∉ D → R.σ v ∉ D → c (v, 0) + c (R.σ v, 0) = 1 := by
    intro v hv hσ
    have h := hA v
    simpa [hv, hσ] using h
  refine ⟨trailCol R D κ c, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro v i _
    show (trailCls R D κ v i).val < 2
    exact ZMod.val_lt _
  · intro v
    by_cases hv : v ∈ D <;> by_cases hσ : R.σ v ∈ D
    · have hcl : trailCls R D κ v 2 = trailCls R D κ (R.σ v) 1 := by
        rw [trailCls_of_ne R v (show (2 : Fin 3) ≠ 1 by decide), trailCls_one R hσ,
          Equiv.symm_apply_apply]
      exact isAltOn_two (i := 1) (j := 3) (by decide)
        (fun k => by fin_cases k <;> simp [InTrail, hv, hσ])
        (congrArg ZMod.val hcl) (zmod2_bits _ _ (hAvv v hv hσ))
    · have hcl : trailCls R D κ v 2 = trailCls R D κ (R.σ v) 0 := by
        rw [trailCls_of_ne R v (show (2 : Fin 3) ≠ 1 by decide),
          trailCls_of_ne R (R.σ v) (show (0 : Fin 3) ≠ 1 by decide), hkS v hσ]
      exact isAltOn_two (i := 1) (j := 2) (by decide)
        (fun k => by fin_cases k <;> simp [InTrail, hv, hσ])
        (congrArg ZMod.val hcl) (zmod2_bits _ _ (hAvn v hv hσ))
    · have hcl : trailCls R D κ v 0 = trailCls R D κ (R.σ v) 1 := by
        rw [trailCls_of_ne R v (show (0 : Fin 3) ≠ 1 by decide), trailCls_one R hσ,
          Equiv.symm_apply_apply]
      exact isAltOn_two (i := 0) (j := 3) (by decide)
        (fun k => by fin_cases k <;> simp [InTrail, hv, hσ])
        (congrArg ZMod.val hcl) (zmod2_bits _ _ (hAnv v hv hσ))
    · have hcl : trailCls R D κ v 0 = trailCls R D κ (R.σ v) 0 := by
        rw [trailCls_of_ne R v (show (0 : Fin 3) ≠ 1 by decide),
          trailCls_of_ne R (R.σ v) (show (0 : Fin 3) ≠ 1 by decide), hkS v hσ]
      exact isAltOn_two (i := 0) (j := 2) (by decide)
        (fun k => by fin_cases k <;> simp [InTrail, hv, hσ])
        (congrArg ZMod.val hcl) (zmod2_bits _ _ (hAnn v hv hσ))
  · intro v
    by_cases hv : v ∈ D <;> by_cases hpv : R.p v ∈ D
    · by_cases h : κ v = κ (R.σ.symm v)
      · have hpn : κ (R.p v) = κ (R.σ.symm (R.p v)) := (hM.both v hv hpv).2.mp h
        have hc1 : trailCls R D κ v 1 = trailCls R D κ v 2 := by
          rw [trailCls_one R hv, trailCls_of_ne R v (show (2 : Fin 3) ≠ 1 by decide)]
          exact h.symm
        have hc2 : trailCls R D κ (R.p v) 1 = trailCls R D κ (R.p v) 2 := by
          rw [trailCls_one R hpv, trailCls_of_ne R (R.p v) (show (2 : Fin 3) ≠ 1 by decide)]
          exact hpn.symm
        have hb1 : c (v, 1) + c (v, 2) = 1 := by
          have h1 := hB v hv
          rw [ysArc_of_eq R h] at h1
          exact (add_comm _ _).trans h1
        have hb2 : c (R.p v, 1) + c (R.p v, 2) = 1 := by
          have h1 := hB (R.p v) hpv
          rw [ysArc_of_eq R hpn] at h1
          exact (add_comm _ _).trans h1
        have hne : trailCls R D κ v 1 ≠ trailCls R D κ (R.p v) 1 := by
          rw [trailCls_one R hv, trailCls_one R hpv]
          intro e
          apply (hM.both v hv hpv).1
          exact h.trans (e.trans hpn.symm)
        exact isAltOn_four (i1 := 0) (j1 := 1) (i2 := 2) (j2 := 3) (by decide) (by decide)
          (fun k => by fin_cases k <;> simp [InTrail, hv, hpv])
          (congrArg ZMod.val hc1) (zmod2_bits _ _ hb1) (congrArg ZMod.val hc2)
          (zmod2_bits _ _ hb2) (fun e => hne (ZMod.val_injective 2 e))
      · have hpn : κ (R.p v) ≠ κ (R.σ.symm (R.p v)) := fun h' => h ((hM.both v hv hpv).2.mpr h')
        obtain ⟨hperm1, hperm2⟩ :=
          zmod2_perm (κ v) (κ (R.p v)) (κ (R.σ.symm v)) (κ (R.σ.symm (R.p v))) h
            (fun e => hpn e) (hM.both v hv hpv).1
        have hc1 : trailCls R D κ v 2 = trailCls R D κ (R.p v) 1 := by
          rw [trailCls_of_ne R v (show (2 : Fin 3) ≠ 1 by decide), trailCls_one R hpv]
          exact hperm1.symm
        have hc2 : trailCls R D κ v 1 = trailCls R D κ (R.p v) 2 := by
          rw [trailCls_one R hv, trailCls_of_ne R (R.p v) (show (2 : Fin 3) ≠ 1 by decide)]
          exact hperm2
        have hb1 : c (v, 2) + c (R.p v, 1) = 1 := by
          have h1 := hB v hv
          rw [ysArc_of_ne R h] at h1
          exact h1
        have hb2 : c (v, 1) + c (R.p v, 2) = 1 := by
          have h1 := hB (R.p v) hpv
          rw [ysArc_of_ne R hpn, R.p_p] at h1
          exact (add_comm _ _).trans h1
        have hne : trailCls R D κ v 2 ≠ trailCls R D κ v 1 := by
          rw [trailCls_of_ne R v (show (2 : Fin 3) ≠ 1 by decide), trailCls_one R hv]
          exact h
        exact isAltOn_four (i1 := 1) (j1 := 2) (i2 := 0) (j2 := 3) (by decide) (by decide)
          (fun k => by fin_cases k <;> simp [InTrail, hv, hpv])
          (congrArg ZMod.val hc1) (zmod2_bits _ _ hb1) (congrArg ZMod.val hc2)
          (zmod2_bits _ _ hb2) (fun e => hne (ZMod.val_injective 2 e))
    · have hc : trailCls R D κ v 1 = trailCls R D κ v 2 := by
        rw [trailCls_one R hv, trailCls_of_ne R v (show (2 : Fin 3) ≠ 1 by decide)]
        exact (hM.one v hv hpv).symm
      have hb : c (v, 1) + c (v, 2) = 1 := by
        have h1 := hB v hv
        rw [ysArc_of_eq R (hM.one v hv hpv)] at h1
        exact (add_comm _ _).trans h1
      exact isAltOn_two (i := 0) (j := 1) (by decide)
        (fun k => by fin_cases k <;> simp [InTrail, hv, hpv])
        (congrArg ZMod.val hc) (zmod2_bits _ _ hb)
    · have hpn : κ (R.p v) = κ (R.σ.symm (R.p v)) :=
        hM.one (R.p v) hpv (by rw [R.p_p]; exact hv)
      have hc : trailCls R D κ (R.p v) 1 = trailCls R D κ (R.p v) 2 := by
        rw [trailCls_one R hpv, trailCls_of_ne R (R.p v) (show (2 : Fin 3) ≠ 1 by decide)]
        exact hpn.symm
      have hb : c (R.p v, 1) + c (R.p v, 2) = 1 := by
        have h1 := hB (R.p v) hpv
        rw [ysArc_of_eq R hpn] at h1
        exact (add_comm _ _).trans h1
      exact isAltOn_two (i := 2) (j := 3) (by decide)
        (fun k => by fin_cases k <;> simp [InTrail, hv, hpv])
        (congrArg ZMod.val hc) (zmod2_bits _ _ hb)
    · exact isAltOn_none (fun k => by fin_cases k <;> simp [InTrail, hv, hpv])
  · intro v i hi
    by_cases hv : v ∈ D
    · simp [trailCol, trailCls, hv]
    · have hi0 := hi.mpr hv
      subst i
      simp [trailCol, trailCls]

theorem exists_isTrailColouring {W D : Finset V} {κ : V → ZMod 2} (hM : R.Marks W D κ) :
    ∃ g, R.IsTrailColouring D g := by
  obtain ⟨g, hg, -⟩ := exists_trailColouring_with_classes R hM
  exact ⟨g, hg⟩

open Classical in
/-- The incidence indicator of a red or blue transition. An unmarked vertex uses
the detour, a marked vertex the direct transition. Entry 1 faces the incoming arc. -/
noncomputable def Rot.tourIncidence (D : Finset V) (c : V → ZMod 2) (t : ZMod 2)
    (v : V) (i : Fin 3) : ℕ :=
  if ¬ InTrail D v i ∧ (if i = 1 then c (R.σ.symm v) else c v) = t then 1 else 0

/-- Each red or blue class has degree zero or two at *every* vertex of the line graph.
The first equation counts at vertices corresponding to arcs of the 2-factor, the second
at vertices corresponding to matching edges. Thus each colour is a disjoint union of
cycles, without a parity requirement on these cycles. -/
def Rot.TourCycles (D : Finset V) (c : V → ZMod 2) : Prop :=
  ∀ t : ZMod 2,
    let m := R.tourIncidence D c t
    (∀ v, m v 0 + m v 2 + (m (R.σ v) 0 + m (R.σ v) 1) = if c v = t then 2 else 0) ∧
    ∀ v, m v 1 + m v 2 + (m (R.p v) 1 + m (R.p v) 2) ∈ ({0, 2} : Set ℕ)

private theorem pair_count : ∀ a b t : ZMod 2, a + b = 1 →
    (if b = t then 1 else 0) + (if a = t then 1 else 0) = (1 : ℕ) := by
  decide

private theorem eq_of_zero_sum : ∀ a b : ZMod 2, a + b = 0 → a = b := by
  decide

omit [Fintype V] in
/-- Every alternating colouring, before any choice making the coloured tours even,
gives vertex-disjoint red cycles and vertex-disjoint blue cycles. -/
theorem tourCycles_of_marks {W D : Finset V} {κ c : V → ZMod 2}
    (hW : ∀ v ∈ W, R.p v ∈ W) (hM : R.Marks W D κ) (hc : R.IsArcColouring W c) :
    R.TourCycles D c := by
  classical
  intro t
  let m := R.tourIncidence D c t
  have heq : ∀ v ∉ W, c v = c (R.σ.symm v) := by
    intro v hv
    exact eq_of_zero_sum _ _ (by simpa [hv] using hc v)
  have hout (v : V) : m v 0 + m v 2 = if c v = t then 1 else 0 := by
    by_cases h : v ∈ D <;> simp [m, Rot.tourIncidence, InTrail, h]
  have hin (v : V) : m v 0 + m v 1 = if c (R.σ.symm v) = t then 1 else 0 := by
    by_cases h : v ∈ D
    · have h' := heq v (Finset.disjoint_left.mp hM.disj h)
      simp [m, Rot.tourIncidence, InTrail, h, h']
    · simp [m, Rot.tourIncidence, InTrail, h]
  have hmatch (v : V) : m v 1 + m v 2 =
      if v ∈ W then 1 else if v ∉ D ∧ c v = t then 2 else 0 := by
    by_cases hw : v ∈ W
    · have hnot : v ∉ D := Finset.disjoint_left.mp hM.disj.symm hw
      have hsum : c v + c (R.σ.symm v) = 1 := by simpa [hw] using hc v
      simpa [m, Rot.tourIncidence, InTrail, hnot, hw] using pair_count _ _ t hsum
    · have h' := (heq v hw).symm
      by_cases hd : v ∈ D
      · simp [m, Rot.tourIncidence, InTrail, hd, hw]
      · by_cases ht : c v = t <;> simp [m, Rot.tourIncidence, InTrail, hd, hw, h', ht]
  constructor
  · intro v
    rw [hout, hin, Equiv.symm_apply_apply]
    split <;> rfl
  · intro v
    rw [hmatch, hmatch]
    by_cases hw : v ∈ W
    · simp [hw, hW v hw]
    · have hw' : R.p v ∉ W := fun h => hw (by simpa [R.p_p] using hW _ h)
      rw [ite_eq_right hw, ite_eq_right hw']
      split_ifs with h h' h'
      · exact absurd (h.2.trans h'.2.symm) (hM.none v h.1 hw h'.1 c hc)
      all_goals simp

/-- Paper `lem:cycle-marks`. On each factor cycle `O`, each nonempty colour class
is one cycle of the successor permutation after splitting at most one matching edge.
Its length includes an extra step for each mark. The two classes agree with the
local colouring of the trail edges. For any alternating arc colouring, red and blue
separately have degree zero or two at every line-graph vertex. -/
theorem exists_marks_trailColouring {W : Finset V} (hW : ∀ v ∈ W, R.p v ∈ W)
    (heven : ∀ S, R.Inv S → Even (S ∩ W).card) :
    ∃ (D : Finset V) (κ : V → ZMod 2) (g : V → Fin 3 → ℕ × Bool),
      R.Marks W D κ ∧ R.IsTrailColouring D g ∧
      (∀ v i, InTrail D v i → (g v i).1 = (if i = 1 then κ (R.σ.symm v) else κ v).val) ∧
      (∃ ho : R.HasOneSplit D κ, ∀ O : Finset V, R.σ.IsCycleOn (O : Set V) → ∀ t : ZMod 2,
        let S := O.filter fun v => κ v = t
        (R.splitNext κ ho).IsCycleOn (S : Set V) ∧ Even (S.card + (S ∩ D).card) ∧
          ∀ v ∈ S, v ∈ D → R.p v ∈ D → R.p v ∉ S) ∧
      ∀ c, R.IsArcColouring W c → R.TourCycles D c := by
  obtain ⟨D, κ, hM, ho⟩ := exists_marks_oneSplit R hW heven
  obtain ⟨g, hg, hcls⟩ := exists_trailColouring_with_classes R hM
  exact ⟨D, κ, g, hM, hg, hcls, ⟨ho, split_cycles R hM ho⟩,
    fun _ hc => tourCycles_of_marks R hW hM hc⟩

end MECD.CubicLine
