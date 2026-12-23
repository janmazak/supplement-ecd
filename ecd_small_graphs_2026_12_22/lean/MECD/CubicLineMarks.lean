module

public import MECD.CubicLineCycleMarks

@[expose] public section

/-! The marks on all cycles of the 2-factor, and two colours for their trails. -/

namespace MECD.CubicLine

variable {V : Type*} [Fintype V] [DecidableEq V] (R : Rot V)

/-- On each cycle of the 2-factor, changes of trail colour occur at the two ends of
at most one internally double-marked matching edge. -/
def Rot.HasOneSplit (D : Finset V) (κ : V → ZMod 2) : Prop :=
  (∀ v, κ v ≠ κ (R.σ.symm v) ↔
    v ∈ D ∧ R.p v ∈ D ∧ R.σ.SameCycle v (R.p v)) ∧
    ∀ v w, R.σ.SameCycle v w → κ v ≠ κ (R.σ.symm v) →
      κ w ≠ κ (R.σ.symm w) → w = v ∨ w = R.p v

omit [DecidableEq V] in
/-- A rank on the vertices: `r u = r v` exactly when `u` and `v` lie on the same cycle of `σ`. -/
private theorem exists_rank_perm (σ : Equiv.Perm V) :
    ∃ (r : V → ℕ) (N : ℕ), (∀ v, r v < N) ∧ ∀ u v, r u = r v ↔ σ.SameCycle u v := by
  let Q := Quotient (Equiv.Perm.SameCycle.setoid σ)
  let e : Q ≃ Fin (Nat.card Q) := Finite.equivFin Q
  refine ⟨fun v => (e (Quotient.mk _ v) : ℕ), Nat.card Q, fun v => (e _).isLt, fun u v => ?_⟩
  constructor
  · intro h
    have h' : e (Quotient.mk _ u) = e (Quotient.mk _ v) := Fin.ext h
    exact Quotient.exact (e.injective h')
  · intro h
    show (e (Quotient.mk _ u) : ℕ) = (e (Quotient.mk _ v) : ℕ)
    rw [Quotient.sound h]

/-- Strong recursion on `ℕ` with values in `ZMod 2`, for a step that reads only smaller values. -/
private theorem exists_fix_nat (G : ℕ → (ℕ → ZMod 2) → ZMod 2)
    (hG : ∀ j f g, (∀ m, m < j → f m = g m) → G j f = G j g) :
    ∃ β : ℕ → ZMod 2, ∀ j, β j = G j β := by
  refine ⟨WellFounded.fix wellFounded_lt
    (fun j ih => G j (fun m => if h : m < j then ih m h else 0)), fun j => ?_⟩
  rw [WellFounded.fix_eq]
  apply hG
  intro m hm
  simp [hm]

/-- Two propositions give equal bits in `ZMod 2` exactly when they are equivalent. -/
private theorem zmod2_ite_iff (a b : Prop) [Decidable a] [Decidable b] :
    ((if a then (1 : ZMod 2) else 0) = if b then 1 else 0) ↔ (a ↔ b) := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]

/-- If `x = y + a + 1 + b` in `ZMod 2`, then `x + b ≠ y + a`. -/
private theorem zmod2_shift : ∀ x y a b : ZMod 2, x = y + a + 1 + b → x + b ≠ y + a := by
  decide

/-- The marks can be chosen so that the trails of the 2-factor, some of them split in two, are even
cycles of the line graph and can be coloured by two colours. -/
theorem exists_marks_oneSplit {W : Finset V} (hW : ∀ v ∈ W, R.p v ∈ W)
    (heven : ∀ S, R.Inv S → Even (S ∩ W).card) :
    ∃ (D : Finset V) (κ : V → ZMod 2), R.Marks W D κ ∧ R.HasOneSplit D κ := by
  classical
  obtain ⟨r, N, hrN, hr⟩ := exists_rank_perm R.σ
  have hσr : ∀ v, r (R.σ v) = r v := fun v =>
    (hr _ _).mpr (Equiv.Perm.sameCycle_apply_left.mpr Equiv.Perm.SameCycle.rfl)
  have hσir : ∀ v, r (R.σ.symm v) = r v := fun v =>
    (hr _ _).mpr (Equiv.Perm.sameCycle_symm_apply_left.mpr Equiv.Perm.SameCycle.rfl)
  -- the cycles of the 2-factor are the fibres of `r`
  obtain ⟨O, hOmem⟩ : ∃ O : ℕ → Finset V, ∀ j v, v ∈ O j ↔ r v = j :=
    ⟨fun j => Finset.univ.filter (fun v => r v = j), fun j v => by simp⟩
  -- the ends on the cycle `O j` of omitted edges leading to earlier cycles
  obtain ⟨E, hEmem⟩ : ∃ E : ℕ → Finset V,
      ∀ j v, v ∈ E j ↔ v ∈ O j ∧ v ∉ W ∧ r (R.p v) < j :=
    ⟨fun j => (O j).filter (fun v => v ∉ W ∧ r (R.p v) < j), fun j v => Finset.mem_filter⟩
  have hinv : ∀ j, R.Inv (O j) := by
    intro j v
    rw [hOmem, hOmem, hσr]
  have hEj : ∀ j, ∀ v ∈ E j, v ∈ O j ∧ v ∉ W ∧ R.p v ∉ O j := by
    intro j v hv
    obtain ⟨h1, h2, h3⟩ := (hEmem j v).mp hv
    refine ⟨h1, h2, fun h => ?_⟩
    have h4 := (hOmem j (R.p v)).mp h
    omega
  have hcyc : ∀ j, R.σ.IsCycleOn (O j : Set V) := by
    intro j
    refine ⟨⟨fun x hx => ?_, fun x _ y _ hxy => R.σ.injective hxy,
      fun y hy => ⟨R.σ.symm y, ?_, R.σ.apply_symm_apply y⟩⟩, fun x hx y hy => ?_⟩
    · simp only [Finset.mem_coe, hOmem, hσr] at hx ⊢
      exact hx
    · simp only [Finset.mem_coe, hOmem, hσir] at hy ⊢
      exact hy
    · simp only [Finset.mem_coe, hOmem] at hx hy
      exact (hr x y).mp (hx.trans hy.symm)
  -- local marks on each cycle (the empty cycle gets none)
  have hloc : ∀ j, ∃ D P : Finset V, (D ⊆ O j ∧ P ⊆ O j ∧ Disjoint D W ∧
      Even (D.card + (O j).card) ∧ (D ∩ E j).card ≤ 1 ∧
      (∀ v ∈ O j, v ∉ W → R.p v ∉ O j → v ∉ E j → v ∈ D) ∧
      (∀ v ∈ O j, ¬ (v ∈ P ↔ R.σ.symm v ∈ P) → v ∈ D ∧ R.p v ∈ D) ∧
      (∀ v ∈ D, R.p v ∈ D → ¬ (v ∈ P ↔ R.σ.symm v ∈ P) ∧ ¬ (v ∈ P ↔ R.p v ∈ P)) ∧
      (∀ v ∈ O j, v ∉ W → v ∉ D → R.p v ∈ O j → R.p v ∉ D →
        ∀ c, R.IsArcColouring W c → c v ≠ c (R.p v)) ∧
      (∀ T ⊆ O j,
        (∀ v ∈ O j, (v ∈ P ↔ R.σ.symm v ∈ P) → (v ∈ T ↔ R.σ.symm v ∈ T)) →
          Even (T.card + (T ∩ D).card))) ∧
      (∀ v w, v ∈ O j → w ∈ O j → ¬ (v ∈ P ↔ R.σ.symm v ∈ P) →
        ¬ (w ∈ P ↔ R.σ.symm w ∈ P) → w = v ∨ w = R.p v) := by
    intro j
    exact exists_cycleMarks R hW (hcyc j) (heven _ (hinv j)) (hEj j)
  choose Dj Pj hDP huniqLocal using hloc
  have hDsub : ∀ j, Dj j ⊆ O j := fun j => (hDP j).1
  have hDW : ∀ j, Disjoint (Dj j) W := fun j => (hDP j).2.2.1
  have hDE : ∀ j, (Dj j ∩ E j).card ≤ 1 := fun j => (hDP j).2.2.2.2.1
  have hDmark : ∀ j, ∀ v ∈ O j, v ∉ W → R.p v ∉ O j → v ∉ E j → v ∈ Dj j :=
    fun j => (hDP j).2.2.2.2.2.1
  have hDsplit : ∀ j, ∀ v ∈ O j, ¬ (v ∈ Pj j ↔ R.σ.symm v ∈ Pj j) → v ∈ Dj j ∧ R.p v ∈ Dj j :=
    fun j => (hDP j).2.2.2.2.2.2.1
  have hDboth : ∀ j, ∀ v ∈ Dj j, R.p v ∈ Dj j →
      ¬ (v ∈ Pj j ↔ R.σ.symm v ∈ Pj j) ∧ ¬ (v ∈ Pj j ↔ R.p v ∈ Pj j) :=
    fun j => (hDP j).2.2.2.2.2.2.2.1
  have hDcol : ∀ j, ∀ v ∈ O j, v ∉ W → v ∉ Dj j → R.p v ∈ O j → R.p v ∉ Dj j →
      ∀ c, R.IsArcColouring W c → c v ≠ c (R.p v) :=
    fun j => (hDP j).2.2.2.2.2.2.2.2.1
  have hDT : ∀ j, ∀ T ⊆ O j, (∀ v ∈ O j, (v ∈ Pj j ↔ R.σ.symm v ∈ Pj j) →
      (v ∈ T ↔ R.σ.symm v ∈ T)) → Even (T.card + (T ∩ Dj j).card) :=
    fun j => (hDP j).2.2.2.2.2.2.2.2.2
  -- the base values of the colour classes, by recursion on the rank
  obtain ⟨β, hβ⟩ := exists_fix_nat
    (fun j f => if h : ∃ e, e ∈ Dj j ∩ E j then
      f (r (R.p h.choose)) + (if R.p h.choose ∈ Pj (r (R.p h.choose)) then 1 else 0) + 1 +
        (if h.choose ∈ Pj j then 1 else 0)
      else 0) (by
        intro j f g hfg
        by_cases h : ∃ e, e ∈ Dj j ∩ E j
        · have hlt : r (R.p h.choose) < j :=
            ((hEmem j _).mp (Finset.mem_inter.mp h.choose_spec).2).2.2
          simp only [dite_eq_left h]
          rw [hfg _ hlt]
        · simp only [dite_eq_right h])
  have hR : ∀ j e, e ∈ Dj j → e ∈ E j → β j = β (r (R.p e)) +
      (if R.p e ∈ Pj (r (R.p e)) then 1 else 0) + 1 + (if e ∈ Pj j then 1 else 0) := by
    intro j e hDe hEe
    have hex : ∃ e', e' ∈ Dj j ∩ E j := ⟨e, Finset.mem_inter.mpr ⟨hDe, hEe⟩⟩
    have hc : hex.choose = e :=
      Finset.card_le_one.mp (hDE j) _ hex.choose_spec _ (Finset.mem_inter.mpr ⟨hDe, hEe⟩)
    have h := hβ j
    simp only [dite_eq_left hex] at h
    rw [h, hc]
  -- global marks and classes
  obtain ⟨Dg, hDg⟩ : ∃ Dg : Finset V, ∀ v, v ∈ Dg ↔ v ∈ Dj (r v) :=
    ⟨Finset.univ.filter (fun v => v ∈ Dj (r v)), fun v => by simp⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : V → ZMod 2, ∀ v, κ v = β (r v) + (if v ∈ Pj (r v) then 1 else 0) :=
    ⟨fun v => β (r v) + (if v ∈ Pj (r v) then 1 else 0), fun v => rfl⟩
  have hDO : ∀ j w, w ∈ Dj j → r w = j := fun j w hw => (hOmem j w).mp (hDsub j hw)
  have hsplit : ∀ u, ¬ (u ∈ Pj (r u) ↔ R.σ.symm u ∈ Pj (r u)) →
      u ∈ Dj (r u) ∧ R.p u ∈ Dj (r u) :=
    fun u hu => hDsplit (r u) u ((hOmem _ _).mpr rfl) hu
  have hκσ : ∀ u w, r w = r u → (κ u = κ w ↔ (u ∈ Pj (r u) ↔ w ∈ Pj (r u))) := by
    intro u w huw
    rw [hκ u, hκ w, huw, add_right_inj]
    exact zmod2_ite_iff _ _
  have hnocross : ∀ u, r (R.p u) ≠ r u → κ u = κ (R.σ.symm u) := by
    intro u hu
    rw [hκσ u (R.σ.symm u) (hσir u)]
    by_contra hc
    exact hu (hDO _ _ (hsplit u hc).2)
  -- the even clause: a union of fibres of `r` with the parity of the cycles
  have hgen : ∀ T : Finset V, (∀ v, κ v = κ (R.σ.symm v) → (v ∈ T ↔ R.σ.symm v ∈ T)) →
      Even (T.card + (T ∩ Dg).card) := by
    intro T hT
    have hmaps : ∀ S : Finset V, Set.MapsTo r (S : Set V) (Finset.range N : Set ℕ) :=
      fun S x _ => Finset.mem_coe.mpr (Finset.mem_range.mpr (hrN x))
    have hf : ∀ j, (T ∩ Dg).filter (fun a => r a = j) = (T.filter (fun a => r a = j)) ∩ Dj j := by
      intro j
      ext v
      simp only [Finset.mem_filter, Finset.mem_inter, hDg]
      constructor
      · rintro ⟨⟨hT', hD⟩, hj⟩
        subst hj
        exact ⟨⟨hT', rfl⟩, hD⟩
      · rintro ⟨⟨hT', hj⟩, hD⟩
        subst hj
        exact ⟨⟨hT', hD⟩, rfl⟩
    have hsum : T.card + (T ∩ Dg).card = ∑ j ∈ Finset.range N,
        ((T.filter (fun a => r a = j)).card + ((T.filter (fun a => r a = j)) ∩ Dj j).card) := by
      rw [Finset.card_eq_sum_card_fiberwise (hmaps T),
        Finset.card_eq_sum_card_fiberwise (hmaps (T ∩ Dg)), ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [hf j]
    rw [hsum]
    refine Finset.sum_induction _ Even (fun a b ha hb => ha.add hb) ⟨0, rfl⟩ ?_
    intro j _
    apply hDT j
    · intro v hv
      exact (hOmem j v).mpr (Finset.mem_filter.mp hv).2
    · intro v hvO hPiff
      have hvj : r v = j := (hOmem j v).mp hvO
      have hσj : r (R.σ.symm v) = j := (hσir v).trans hvj
      have hk : κ v = κ (R.σ.symm v) := by
        rw [hκσ v (R.σ.symm v) (hσir v), hvj]
        exact hPiff
      have hTv := hT v hk
      constructor
      · intro h
        exact Finset.mem_filter.mpr ⟨hTv.mp (Finset.mem_filter.mp h).1, hσj⟩
      · intro h
        exact Finset.mem_filter.mpr ⟨hTv.mpr (Finset.mem_filter.mp h).1, hvj⟩
  have hpar : ∀ S : Finset V, R.Inv S → Even ((S ∩ Dg).card + S.card) := by
    intro S hS
    rw [add_comm]
    apply hgen S
    intro v _
    have h := hS (R.σ.symm v)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  have hdisj : Disjoint Dg W := by
    rw [Finset.disjoint_left]
    intro v hv hvW
    exact Finset.disjoint_left.mp (hDW (r v)) ((hDg v).mp hv) hvW
  have hunm : ∀ v, v ∉ Dg → κ v = κ (R.σ.symm v) := by
    intro v hv
    rw [hκσ v (R.σ.symm v) (hσir v)]
    by_contra hc
    exact hv ((hDg v).mpr (hsplit v hc).1)
  have hone : ∀ v ∈ Dg, R.p v ∉ Dg → κ v = κ (R.σ.symm v) := by
    intro v _ hpv
    rw [hκσ v (R.σ.symm v) (hσir v)]
    by_contra hc
    have h2 := (hsplit v hc).2
    have hrp : r (R.p v) = r v := hDO _ _ h2
    exact hpv ((hDg _).mpr (by rw [hrp]; exact h2))
  have hboth : ∀ v ∈ Dg, R.p v ∈ Dg → κ v ≠ κ (R.p v) ∧
      (κ v = κ (R.σ.symm v) ↔ κ (R.p v) = κ (R.σ.symm (R.p v))) := by
    intro v hv hpv
    have hv' : v ∈ Dj (r v) := (hDg v).mp hv
    have hpv' : R.p v ∈ Dj (r (R.p v)) := (hDg _).mp hpv
    have hvW : v ∉ W := Finset.disjoint_left.mp (hDW (r v)) hv'
    by_cases hrr : r (R.p v) = r v
    · rw [hrr] at hpv'
      have hA := hDboth (r v) v hv' hpv'
      have hB := hDboth (r v) (R.p v) hpv' (by rw [R.p_p]; exact hv')
      have e1 := hκσ v (R.p v) hrr
      have e2 := hκσ v (R.σ.symm v) (hσir v)
      have e3 := hκσ (R.p v) (R.σ.symm (R.p v)) (hσir (R.p v))
      rw [hrr] at e3
      refine ⟨fun h => hA.2 (e1.mp h), ?_⟩
      rw [e2, e3]
      exact iff_of_false hA.1 hB.1
    · rcases lt_or_gt_of_ne hrr with hlt | hlt
      · have hvE : v ∈ E (r v) := (hEmem _ _).mpr ⟨(hOmem _ _).mpr rfl, hvW, hlt⟩
        have hR1 := hR (r v) v hv' hvE
        have hne : κ v ≠ κ (R.p v) := by
          rw [hκ v, hκ (R.p v)]
          exact zmod2_shift _ _ _ _ hR1
        exact ⟨hne, iff_of_true (hnocross v hrr)
          (hnocross (R.p v) (by rw [R.p_p]; exact fun h => hrr h.symm))⟩
      · have hpvW : R.p v ∉ W := fun h => hvW (by
          have h2 := hW _ h
          rwa [R.p_p] at h2)
        have hpvE : R.p v ∈ E (r (R.p v)) :=
          (hEmem _ _).mpr ⟨(hOmem _ _).mpr rfl, hpvW, by rw [R.p_p]; exact hlt⟩
        have hR2 := hR (r (R.p v)) (R.p v) hpv' hpvE
        rw [R.p_p] at hR2
        have hne : κ v ≠ κ (R.p v) := by
          rw [hκ v, hκ (R.p v)]
          exact (zmod2_shift _ _ _ _ hR2).symm
        exact ⟨hne, iff_of_true (hnocross v hrr)
          (hnocross (R.p v) (by rw [R.p_p]; exact fun h => hrr h.symm))⟩
  have hnone : ∀ v, v ∉ Dg → v ∉ W → R.p v ∉ Dg →
      ∀ c, R.IsArcColouring W c → c v ≠ c (R.p v) := by
    intro v hv hvW hpv c hc
    by_cases hrr : r (R.p v) = r v
    · exact hDcol (r v) v ((hOmem _ _).mpr rfl) hvW (fun h => hv ((hDg v).mpr h))
        ((hOmem _ _).mpr hrr) (fun h => hpv ((hDg _).mpr (by rw [hrr]; exact h))) c hc
    · have hw : R.p v ∉ W := fun h => hvW (by
        have h2 := hW _ h
        rwa [R.p_p] at h2)
      rcases lt_or_gt_of_ne hrr with hlt | hlt
      · have hpw : R.p (R.p v) ∉ O (r (R.p v)) := fun h => by
          have h2 := (hOmem _ _).mp h
          rw [R.p_p] at h2
          omega
        have hwE : R.p v ∉ E (r (R.p v)) := fun h => by
          have h2 := ((hEmem _ _).mp h).2.2
          rw [R.p_p] at h2
          omega
        exact (hpv ((hDg _).mpr (hDmark (r (R.p v)) (R.p v) ((hOmem _ _).mpr rfl) hw hpw hwE))).elim
      · have hpO : R.p v ∉ O (r v) := fun h => hrr ((hOmem _ _).mp h)
        have hvE : v ∉ E (r v) := fun h => by
          have h2 := ((hEmem _ _).mp h).2.2
          omega
        exact (hv ((hDg v).mpr (hDmark (r v) v ((hOmem _ _).mpr rfl) hvW hpO hvE))).elim
  have hsplitExact : ∀ v, κ v ≠ κ (R.σ.symm v) ↔
      v ∈ Dg ∧ R.p v ∈ Dg ∧ R.σ.SameCycle v (R.p v) := by
    intro v
    constructor
    · intro hsplit
      have hvD : v ∈ Dg := by
        by_contra hv
        exact hsplit (hunm v hv)
      have hpD : R.p v ∈ Dg := by
        by_contra hpv
        exact hsplit (hone v hvD hpv)
      have hrank : r (R.p v) = r v := by
        by_contra hne
        exact hsplit (hnocross v hne)
      exact ⟨hvD, hpD, (hr v (R.p v)).mp hrank.symm⟩
    · rintro ⟨hvD, hpD, hcycle⟩ heq
      have hrank : r v = r (R.p v) := (hr v (R.p v)).mpr hcycle
      have hv' : v ∈ Dj (r v) := (hDg v).mp hvD
      have hpv' : R.p v ∈ Dj (r v) := by
        simpa [hrank] using (hDg (R.p v)).mp hpD
      have hlocal := (hDboth (r v) v hv' hpv').1
      exact hlocal ((hκσ v (R.σ.symm v) (hσir v)).mp heq)
  have hsplitUnique : ∀ v w, R.σ.SameCycle v w → κ v ≠ κ (R.σ.symm v) →
      κ w ≠ κ (R.σ.symm w) → w = v ∨ w = R.p v := by
    intro v w hcycle hvSplit hwSplit
    have hrank : r v = r w := (hr v w).mpr hcycle
    have hvLocal : ¬ (v ∈ Pj (r v) ↔ R.σ.symm v ∈ Pj (r v)) := by
      intro hP
      exact hvSplit ((hκσ v (R.σ.symm v) (hσir v)).mpr hP)
    have hwLocal : ¬ (w ∈ Pj (r v) ↔ R.σ.symm w ∈ Pj (r v)) := by
      have hκw := hκσ w (R.σ.symm w) (hσir w)
      rw [← hrank] at hκw
      intro hP
      exact hwSplit (hκw.mpr hP)
    exact huniqLocal (r v) v w ((hOmem (r v) v).mpr rfl)
      ((hOmem (r v) w).mpr hrank.symm) hvLocal hwLocal
  exact ⟨Dg, κ, ⟨⟨hdisj, hpar, hunm, hone, hboth, hnone, hgen⟩,
    ⟨hsplitExact, hsplitUnique⟩⟩⟩

/-- The properties of the marks used for the four-colour bound. -/
theorem exists_marks {W : Finset V} (hW : ∀ v ∈ W, R.p v ∈ W)
    (heven : ∀ S, R.Inv S → Even (S ∩ W).card) :
    ∃ (D : Finset V) (κ : V → ZMod 2), R.Marks W D κ := by
  obtain ⟨D, κ, hmarks, _⟩ := exists_marks_oneSplit R hW heven
  exact ⟨D, κ, hmarks⟩

end MECD.CubicLine
