module

public import MECD.CubicLineDefs
public import MECD.CubicLineDuality

@[expose] public section

/-! The four classes of the line graph: two for the 2-factor, red and blue. -/

namespace MECD.CubicLine

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Four entries of a line-graph vertex are paired by equal classes with opposite bits (pairing
`{0,2}`, `{1,3}`). -/
private lemma isAlt_of_02_13 {x : Fin 4 → ℕ × Bool} (h0 : (x 0).1 = (x 2).1)
    (hb0 : (x 0).2 ≠ (x 2).2) (h1 : (x 1).1 = (x 3).1) (hb1 : (x 1).2 ≠ (x 3).2)
    (hd : (x 0).1 ≠ (x 1).1) : IsAlt x := by
  refine ⟨fun i j hij hc => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.isValue] at hc hij ⊢
    all_goals first
      | exact absurd rfl hij
      | exact hb0
      | exact fun h => hb0 h.symm
      | exact hb1
      | exact fun h => hb1 h.symm
      | (exfalso; omega)
  · fin_cases i
    exacts [⟨2, by decide, h0.symm⟩, ⟨3, by decide, h1.symm⟩, ⟨0, by decide, h0⟩,
      ⟨1, by decide, h1⟩]

/-- Pairing `{0,1}`, `{2,3}`. -/
private lemma isAlt_of_01_23 {x : Fin 4 → ℕ × Bool} (h0 : (x 0).1 = (x 1).1)
    (hb0 : (x 0).2 ≠ (x 1).2) (h1 : (x 2).1 = (x 3).1) (hb1 : (x 2).2 ≠ (x 3).2)
    (hd : (x 0).1 ≠ (x 2).1) : IsAlt x := by
  refine ⟨fun i j hij hc => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.isValue] at hc hij ⊢
    all_goals first
      | exact absurd rfl hij
      | exact hb0
      | exact fun h => hb0 h.symm
      | exact hb1
      | exact fun h => hb1 h.symm
      | (exfalso; omega)
  · fin_cases i
    exacts [⟨1, by decide, h0.symm⟩, ⟨0, by decide, h0⟩, ⟨3, by decide, h1.symm⟩,
      ⟨2, by decide, h1⟩]

/-- Pairing `{0,3}`, `{1,2}`. -/
private lemma isAlt_of_03_12 {x : Fin 4 → ℕ × Bool} (h0 : (x 0).1 = (x 3).1)
    (hb0 : (x 0).2 ≠ (x 3).2) (h1 : (x 1).1 = (x 2).1) (hb1 : (x 1).2 ≠ (x 2).2)
    (hd : (x 0).1 ≠ (x 1).1) : IsAlt x := by
  refine ⟨fun i j hij hc => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.isValue] at hc hij ⊢
    all_goals first
      | exact absurd rfl hij
      | exact hb0
      | exact fun h => hb0 h.symm
      | exact hb1
      | exact fun h => hb1 h.symm
      | (exfalso; omega)
  · fin_cases i
    exacts [⟨3, by decide, h0.symm⟩, ⟨2, by decide, h1.symm⟩, ⟨1, by decide, h1⟩,
      ⟨0, by decide, h0⟩]

/-- Trail class `K x` of an arc colour `x : ZMod 2`: the classes `0` and `1`. -/
private def kc (x : ZMod 2) : ℕ := x.val

/-- Tour class `T x` of an arc colour `x : ZMod 2`: the classes `2` and `3`. -/
private def tc (x : ZMod 2) : ℕ := 2 + x.val

/-- The class of the transition `(v, i)` of the line graph. -/
private def cls (R : Rot V) (D : Finset V) (κ c : V → ZMod 2) (x : V × Fin 3) : ℕ :=
  if x.2 = 0 then (if x.1 ∈ D then tc (c x.1) else kc (κ x.1))
  else if x.2 = 1 then (if x.1 ∈ D then kc (κ (R.σ.symm x.1)) else tc (c (R.σ.symm x.1)))
  else (if x.1 ∈ D then kc (κ x.1) else tc (c x.1))

/-- The transition at `v` of the arc `v` in a trail class (`k`) and in a tour class (`t`). -/
private def kv (D : Finset V) (v : V) : V × Fin 3 := if v ∈ D then (v, 2) else (v, 0)

private def tv (D : Finset V) (v : V) : V × Fin 3 := if v ∈ D then (v, 0) else (v, 2)

/-- The transition at `v` of the arc `σ⁻¹ v` in a trail class (`k`) and in a tour class (`t`). -/
private def kw (D : Finset V) (v : V) : V × Fin 3 := if v ∈ D then (v, 1) else (v, 0)

private def tw (D : Finset V) (v : V) : V × Fin 3 := if v ∈ D then (v, 0) else (v, 1)

/-- The transition at `v` of colour `x`: the arc of colour `x` at `v` is `v` or `σ⁻¹ v`. -/
private def qt (c : V → ZMod 2) (v : V) (x : ZMod 2) : V × Fin 3 :=
  if c v = x then (v, 2) else (v, 1)

/-- The representative of the matching edge `{v, p v}`: the end with the smaller index. -/
abbrev IsRep (R : Rot V) (v : V) : Prop :=
  (Fintype.equivFin V v : ℕ) < (Fintype.equivFin V (R.p v) : ℕ)

/-- The index set of the linear system: the trail equations of the arcs (two families), the
matching equations at the vertices outside `W`, and the equations of `Q` for each matching edge in
`W` and each colour. -/
private abbrev Idx (R : Rot V) (W : Finset V) : Type _ :=
  V ⊕ V ⊕ ({v : V // v ∉ W} ⊕ ({v : V // v ∈ W ∧ IsRep R v} × ZMod 2))

/-- The first transition of each equation. -/
private def eqU (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2) : Idx R W → V × Fin 3
  | .inl a => kv D a
  | .inr (.inl a) => tv D a
  | .inr (.inr (.inl v)) =>
    if v.1 ∈ D ∧ κ v.1 ≠ κ (R.σ.symm v.1) then (v.1, 2) else (v.1, 1)
  | .inr (.inr (.inr q)) => qt c q.1.1 q.2

/-- The second transition of each equation. -/
private def eqW (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2) : Idx R W → V × Fin 3
  | .inl a => kw D (R.σ a)
  | .inr (.inl a) => tw D (R.σ a)
  | .inr (.inr (.inl v)) =>
    if v.1 ∈ D ∧ κ v.1 ≠ κ (R.σ.symm v.1) then (R.p v.1, 1) else (v.1, 2)
  | .inr (.inr (.inr q)) => qt c (R.p q.1.1) q.2

/-- Parity of the number of equations of `S` containing a fixed transition `x`, when every equation
has two distinct ends and exactly the equations `i1`, `i2` contain `x`. -/
private lemma iff_of_even_pair {I X : Type*} [DecidableEq I] [DecidableEq X] (S : Finset I)
    (u w : I → X) (x : X) (i1 i2 : I) (hu : ∀ i, u i ≠ w i)
    (hL : ∀ i, (u i = x ∨ w i = x) ↔ (i = i1 ∨ i = i2))
    (H : Even ((S.filter fun i => u i = x).card + (S.filter fun i => w i = x).card)) :
    i1 ∈ S ↔ i2 ∈ S := by
  have hdisj : Disjoint (S.filter fun i => u i = x) (S.filter fun i => w i = x) := by
    rw [Finset.disjoint_filter]
    intro i _ hui hwi
    exact hu i (hui.trans hwi.symm)
  have hunion : (S.filter fun i => u i = x) ∪ (S.filter fun i => w i = x) = S ∩ {i1, i2} := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_inter, Finset.mem_insert,
      Finset.mem_singleton, ← hL]
    tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion] at H
  by_cases h1 : i1 ∈ S <;> by_cases h2 : i2 ∈ S <;> simp_all [Finset.inter_insert_of_mem,
    Finset.inter_singleton_of_mem, Finset.inter_insert_of_notMem, Finset.inter_singleton_of_notMem]

omit [Fintype V] in
private lemma kv_fst (D : Finset V) (a : V) : (kv D a).1 = a := by
  unfold kv; split_ifs <;> rfl

omit [Fintype V] in
private lemma tv_fst (D : Finset V) (a : V) : (tv D a).1 = a := by
  unfold tv; split_ifs <;> rfl

omit [Fintype V] in
private lemma kw_fst (D : Finset V) (a : V) : (kw D a).1 = a := by
  unfold kw; split_ifs <;> rfl

omit [Fintype V] in
private lemma tw_fst (D : Finset V) (a : V) : (tw D a).1 = a := by
  unfold tw; split_ifs <;> rfl

omit [Fintype V] [DecidableEq V] in
private lemma qt_fst (c : V → ZMod 2) (a : V) (x : ZMod 2) : (qt c a x).1 = a := by
  unfold qt; split_ifs <;> rfl

/-- The two ends of every equation are distinct transitions. -/
private lemma eqU_ne_eqW (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2) (i : Idx R W) :
    eqU R W D κ c i ≠ eqW R W D κ c i := by
  rcases i with a | a | ⟨v, hv⟩ | ⟨⟨v, hv⟩, y⟩
  · intro h
    have h1 := congrArg Prod.fst h
    simp only [eqU, eqW, kv_fst, kw_fst] at h1
    exact R.σ_ne a h1.symm
  · intro h
    have h1 := congrArg Prod.fst h
    simp only [eqU, eqW, tv_fst, tw_fst] at h1
    exact R.σ_ne a h1.symm
  · intro h
    simp only [eqU, eqW] at h
    split_ifs at h with h0
    · have h1 := congrArg Prod.fst h
      simp only at h1
      exact R.p_ne v h1.symm
    · have h2 := congrArg Prod.snd h
      simp at h2
  · intro h
    have h1 := congrArg Prod.fst h
    simp only [eqU, eqW, qt_fst] at h1
    exact R.p_ne v h1.symm

/-- The index of the trail equation of the arc `a`. -/
private def iK (R : Rot V) (W : Finset V) (a : V) : Idx R W := Sum.inl a

/-- The index of the tour equation of the arc `a`. -/
private def iT (R : Rot V) (W : Finset V) (a : V) : Idx R W := Sum.inr (Sum.inl a)

/-- The index of the matching equation at a vertex outside `W`. -/
private def iB (R : Rot V) (W : Finset V) (v : {v : V // v ∉ W}) : Idx R W :=
  Sum.inr (Sum.inr (Sum.inl v))

/-- The index of the equation of `Q` at a representative `v` of a matching edge in `W`, and colour
`x`. -/
private def iQ (R : Rot V) (W : Finset V) (v : {v : V // v ∈ W ∧ IsRep R v}) (x : ZMod 2) :
    Idx R W :=
  Sum.inr (Sum.inr (Sum.inr (v, x)))

omit [Fintype V] [DecidableEq V] in
/-- The transition of colour `y` at `w` is `(v, 2)` exactly when `w = v` and `c v = y`. -/
private lemma qt_eq_two (c : V → ZMod 2) (w v : V) (y : ZMod 2) :
    qt c w y = (v, 2) ↔ w = v ∧ c v = y := by
  unfold qt
  by_cases h : c w = y
  · simp only [h, ite_true, Prod.mk.injEq, and_true]
    constructor
    · intro e; subst e; exact ⟨rfl, h⟩
    · exact fun e => e.1
  · simp only [h, ite_false, Prod.mk.injEq]
    constructor
    · rintro ⟨_, e⟩; exact absurd e (by decide)
    · rintro ⟨hwv, e⟩; subst hwv; exact absurd e h

omit [Fintype V] [DecidableEq V] in
/-- The transition of colour `y` at `w` is `(v, 1)` exactly when `w = v` and `c v ≠ y`. -/
private lemma qt_eq_one (c : V → ZMod 2) (w v : V) (y : ZMod 2) :
    qt c w y = (v, 1) ↔ w = v ∧ c v ≠ y := by
  unfold qt
  by_cases h : c w = y
  · simp only [h, ite_true, Prod.mk.injEq]
    constructor
    · rintro ⟨_, e⟩; exact absurd e (by decide)
    · rintro ⟨hwv, hne⟩; subst hwv; exact absurd h hne
  · simp only [h, ite_false, Prod.mk.injEq, and_true]
    constructor
    · intro e; refine ⟨e, ?_⟩; subst e; exact h
    · exact fun e => e.1

omit [Fintype V] in
/-- An omitted edge with `v` outside `D` is not split at its other end. -/
private lemma not_split_p_of_notD (R : Rot V) (W D : Finset V) (κ : V → ZMod 2)
    (hM : R.Marks W D κ) {v : V} (hv : v ∉ D) :
    ¬ (R.p v ∈ D ∧ κ (R.p v) ≠ κ (R.σ.symm (R.p v))) := by
  rintro ⟨hpD, hne⟩
  apply hne
  apply hM.one (R.p v) hpD
  rw [R.p_p]
  exact hv

omit [Fintype V] in
/-- If `v` is marked and not split, then the other end of its omitted edge is not split. -/
private lemma not_split_p_of_nonsplit (R : Rot V) (W D : Finset V) (κ : V → ZMod 2)
    (hM : R.Marks W D κ) {v : V} (hvD : v ∈ D) (hns : κ v = κ (R.σ.symm v)) :
    ¬ (R.p v ∈ D ∧ κ (R.p v) ≠ κ (R.σ.symm (R.p v))) := by
  rintro ⟨hpD, hne⟩
  exact hne ((hM.both v hvD hpD).2.mp hns)

/-- The equations containing the transition `(v, 0)` when `v` is in `D`. -/
private lemma mem_zero_inD (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2) {v : V} (hvD : v ∈ D)
    (i : Idx R W) : (eqU R W D κ c i = (v, 0) ∨ eqW R W D κ c i = (v, 0)) ↔
      (i = iT R W v ∨ i = iT R W (R.σ.symm v)) := by
  rcases i with a | a | b | q
  · have h1 : a ∉ D → a ≠ v := fun h e => h (e ▸ hvD)
    have h2 : R.σ a ∉ D → R.σ a ≠ v := fun h e => h (e ▸ hvD)
    by_cases ha : a ∈ D <;> by_cases hσ : R.σ a ∈ D <;>
      simp [iT, eqU, eqW, kv, kw, ha, hσ, h1, h2, Prod.ext_iff]
  · have h1 : a ∉ D → a ≠ v := fun h e => h (e ▸ hvD)
    have h2 : R.σ a ∉ D → R.σ a ≠ v := fun h e => h (e ▸ hvD)
    by_cases ha : a ∈ D <;> by_cases hσ : R.σ a ∈ D <;>
      simp [iT, eqU, eqW, tv, tw, ha, hσ, h1, h2, Prod.ext_iff, R.σ.eq_symm_apply]
  · by_cases hs : b.1 ∈ D ∧ κ b.1 ≠ κ (R.σ.symm b.1) <;>
      simp [iT, eqU, eqW, hs]
  · simp only [iT, eqU, eqW, qt]
    split_ifs <;> simp

/-- The equations containing the transition `(v, 2)` when `v` is in `D` (and outside `W`). -/
private lemma mem_two_inD (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2) (hW : ∀ v ∈ W, R.p v ∈ W)
    {v : V} (hvD : v ∈ D) (hvW : v ∉ W) (i : Idx R W) :
    (eqU R W D κ c i = (v, 2) ∨ eqW R W D κ c i = (v, 2)) ↔
      (i = iK R W v ∨ i = iB R W ⟨v, hvW⟩) := by
  rcases i with a | a | b | q
  · have h1 : a ∉ D → a ≠ v := fun h e => h (e ▸ hvD)
    by_cases ha : a ∈ D <;> by_cases hσ : R.σ a ∈ D <;>
      simp [iK, iB, eqU, eqW, kv, kw, ha, hσ, h1, Prod.ext_iff]
  · have h1 : a ∉ D → a ≠ v := fun h e => h (e ▸ hvD)
    by_cases ha : a ∈ D <;> by_cases hσ : R.σ a ∈ D <;>
      simp [iK, iB, eqU, eqW, tv, tw, ha, hσ, h1, Prod.ext_iff]
  · by_cases hs : b.1 ∈ D ∧ κ b.1 ≠ κ (R.σ.symm b.1) <;>
      simp [iK, iB, eqU, eqW, hs, Subtype.ext_iff]
  · have hq1 : q.1.1 ≠ v := fun e => hvW (e ▸ q.1.2.1)
    have hq2 : R.p q.1.1 ≠ v := fun e => hvW (e ▸ hW _ q.1.2.1)
    simp [iK, iB, eqU, eqW, qt_eq_two, hq1, hq2]

/-- The equations containing the transition `(v, 1)` when `v` is in `D` and not split. -/
private lemma mem_one_inD (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2) (hM : R.Marks W D κ)
    (hW : ∀ v ∈ W, R.p v ∈ W) {v : V} (hvD : v ∈ D) (hns : κ v = κ (R.σ.symm v)) (hvW : v ∉ W)
    (i : Idx R W) :
    (eqU R W D κ c i = (v, 1) ∨ eqW R W D κ c i = (v, 1)) ↔
      (i = iK R W (R.σ.symm v) ∨ i = iB R W ⟨v, hvW⟩) := by
  rcases i with a | a | b | q
  · have h2 : R.σ a ∉ D → R.σ a ≠ v := fun h e => h (e ▸ hvD)
    by_cases ha : a ∈ D <;> by_cases hσ : R.σ a ∈ D <;>
      simp [iK, iB, eqU, eqW, kv, kw, ha, hσ, h2, Prod.ext_iff, R.σ.eq_symm_apply]
  · have h2 : R.σ a ∉ D → R.σ a ≠ v := fun h e => h (e ▸ hvD)
    by_cases ha : a ∈ D <;> by_cases hσ : R.σ a ∈ D <;>
      simp [iK, iB, eqU, eqW, tv, tw, ha, hσ, h2, Prod.ext_iff]
  · by_cases hs : b.1 ∈ D ∧ κ b.1 ≠ κ (R.σ.symm b.1)
    · have hb : b.1 ≠ v := fun e => hs.2 (by rw [e]; exact hns)
      have hpb : R.p b.1 ≠ v := by
        intro e
        have hbp : b.1 = R.p v := by rw [← e, R.p_p]
        rw [hbp] at hs
        exact not_split_p_of_nonsplit R W D κ hM hvD hns hs
      simp [iK, iB, eqU, eqW, hs, hb, hpb, Subtype.ext_iff]
    · simp [iK, iB, eqU, eqW, hs, Subtype.ext_iff]
  · have hq1 : q.1.1 ≠ v := fun e => hvW (e ▸ q.1.2.1)
    have hq2 : R.p q.1.1 ≠ v := fun e => hvW (e ▸ hW _ q.1.2.1)
    simp [iK, iB, eqU, eqW, qt_eq_one, hq1, hq2]

/-- The equations containing the transition `(v, 2)` when `v` is outside `D` and `W`. -/
private lemma mem_two_notDW (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2)
    (hW : ∀ v ∈ W, R.p v ∈ W) {v : V} (hvD : v ∉ D) (hvW : v ∉ W) (i : Idx R W) :
    (eqU R W D κ c i = (v, 2) ∨ eqW R W D κ c i = (v, 2)) ↔
      (i = iT R W v ∨ i = iB R W ⟨v, hvW⟩) := by
  rcases i with a | a | b | q
  · have h1 : a ∈ D → a ≠ v := fun h e => hvD (e ▸ h)
    by_cases ha : a ∈ D <;> by_cases hσ : R.σ a ∈ D <;>
      simp [iT, iB, eqU, eqW, kv, kw, ha, hσ, h1, Prod.ext_iff]
  · have h1 : a ∈ D → a ≠ v := fun h e => hvD (e ▸ h)
    by_cases ha : a ∈ D <;> by_cases hσ : R.σ a ∈ D <;>
      simp [iT, iB, eqU, eqW, tv, tw, ha, hσ, h1, Prod.ext_iff]
  · by_cases hs : b.1 ∈ D ∧ κ b.1 ≠ κ (R.σ.symm b.1) <;>
      simp [iT, iB, eqU, eqW, hs, Subtype.ext_iff]
  · have hq1 : q.1.1 ≠ v := fun e => hvW (e ▸ q.1.2.1)
    have hq2 : R.p q.1.1 ≠ v := fun e => hvW (e ▸ hW _ q.1.2.1)
    simp [iT, iB, eqU, eqW, qt_eq_two, hq1, hq2]

/-- The equations containing the transition `(v, 1)` when `v` is outside `D` and `W`. -/
private lemma mem_one_notDW (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2) (hM : R.Marks W D κ)
    (hW : ∀ v ∈ W, R.p v ∈ W) {v : V} (hvD : v ∉ D) (hvW : v ∉ W) (i : Idx R W) :
    (eqU R W D κ c i = (v, 1) ∨ eqW R W D κ c i = (v, 1)) ↔
      (i = iT R W (R.σ.symm v) ∨ i = iB R W ⟨v, hvW⟩) := by
  rcases i with a | a | b | q
  · have h2 : R.σ a ∈ D → R.σ a ≠ v := fun h e => hvD (e ▸ h)
    by_cases ha : a ∈ D <;> by_cases hσ : R.σ a ∈ D <;>
      simp [iT, iB, eqU, eqW, kv, kw, ha, hσ, h2, Prod.ext_iff]
  · have h2 : R.σ a ∈ D → R.σ a ≠ v := fun h e => hvD (e ▸ h)
    by_cases ha : a ∈ D <;> by_cases hσ : R.σ a ∈ D <;>
      simp [iT, iB, eqU, eqW, tv, tw, ha, hσ, h2, Prod.ext_iff, R.σ.eq_symm_apply]
  · by_cases hs : b.1 ∈ D ∧ κ b.1 ≠ κ (R.σ.symm b.1)
    · have hb : b.1 ≠ v := fun e => hvD (e ▸ hs.1)
      have hpb : R.p b.1 ≠ v := by
        intro e
        have hbp : b.1 = R.p v := by rw [← e, R.p_p]
        rw [hbp] at hs
        exact not_split_p_of_notD R W D κ hM hvD hs
      simp [iT, iB, eqU, eqW, hs, hb, hpb, Subtype.ext_iff]
    · simp [iT, iB, eqU, eqW, hs, Subtype.ext_iff]
  · have hq1 : q.1.1 ≠ v := fun e => hvW (e ▸ q.1.2.1)
    have hq2 : R.p q.1.1 ≠ v := fun e => hvW (e ▸ hW _ q.1.2.1)
    simp [iT, iB, eqU, eqW, qt_eq_one, hq1, hq2]

omit [DecidableEq V] in
/-- The other end of a matching edge with `IsRep` false is a representative. -/
private lemma isRep_p_of_not (R : Rot V) {v : V} (h : ¬ IsRep R v) : IsRep R (R.p v) := by
  unfold IsRep at *
  rw [R.p_p]
  have hne : Fintype.equivFin V (R.p v) ≠ Fintype.equivFin V v := fun e' =>
    R.p_ne v ((Fintype.equivFin V).injective e')
  have hne' : (Fintype.equivFin V (R.p v) : ℕ) ≠ (Fintype.equivFin V v : ℕ) := fun e' =>
    hne (Fin.ext e')
  omega

omit [DecidableEq V] in
/-- At most one end of a matching edge is a representative. -/
private lemma not_isRep_p_of (R : Rot V) {v : V} (h : IsRep R v) : ¬ IsRep R (R.p v) := by
  unfold IsRep at *
  rw [R.p_p]
  omega

/-- The representative of the matching edge at `v ∈ W`, as an element of the index set of `Q`. -/
private noncomputable def repOf (R : Rot V) (W : Finset V) (hW : ∀ v ∈ W, R.p v ∈ W)
    (v : V) (hv : v ∈ W) :
    {u : V // u ∈ W ∧ IsRep R u} :=
  if h : IsRep R v then ⟨v, hv, h⟩ else ⟨R.p v, hW v hv, isRep_p_of_not R h⟩

omit [Fintype V] [DecidableEq V] in
private lemma p_eq_iff (R : Rot V) (a b : V) : R.p a = b ↔ a = R.p b := by
  constructor
  · intro h; rw [← h, R.p_p]
  · intro h; rw [h, R.p_p]

omit [DecidableEq V] in
/-- The representative of a matching edge meets `{v, p v}` in exactly one vertex. -/
private lemma rep_char (R : Rot V) (W : Finset V) (hW : ∀ v ∈ W, R.p v ∈ W) {v : V} (hv : v ∈ W)
    (u : V) (hu : u ∈ W ∧ IsRep R u) :
    (u = v ∨ u = R.p v) ↔ (⟨u, hu⟩ : {u : V // u ∈ W ∧ IsRep R u}) = repOf R W hW v hv := by
  unfold repOf
  by_cases h : IsRep R v
  · simp only [h, ↓reduceDIte]
    constructor
    · rintro (e | e)
      · exact Subtype.ext e
      · exact absurd (e ▸ hu.2) (not_isRep_p_of R h)
    · intro e; exact Or.inl (congrArg Subtype.val e)
  · simp only [h, ↓reduceDIte]
    constructor
    · rintro (e | e)
      · exact absurd (e ▸ hu.2) h
      · exact Subtype.ext e
    · intro e; exact Or.inr (congrArg Subtype.val e)

omit [Fintype V] [DecidableEq V] in
/-- Two colours of different values in `ZMod 2`. -/
private lemma zmod2_ne_iff (a b y : ZMod 2) (h : a + b = 1) : a ≠ y ↔ y = b := by
  revert a b y; decide

/-- The equations containing the transition `(v, 2)` when `v` is in `W`. -/
private lemma mem_two_inW (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2)
    (hW : ∀ v ∈ W, R.p v ∈ W) {v : V} (hvW : v ∈ W) (hvD : v ∉ D) (i : Idx R W) :
    (eqU R W D κ c i = (v, 2) ∨ eqW R W D κ c i = (v, 2)) ↔
      (i = iT R W v ∨ i = iQ R W (repOf R W hW v hvW) (c v)) := by
  rcases i with a | a | b | q
  · have h1 : a ∈ D → a ≠ v := fun h e => hvD (e ▸ h)
    by_cases ha : a ∈ D <;> by_cases hσ : R.σ a ∈ D <;>
      simp [iT, iQ, eqU, eqW, kv, kw, ha, hσ, h1, Prod.ext_iff]
  · have h1 : a ∈ D → a ≠ v := fun h e => hvD (e ▸ h)
    by_cases ha : a ∈ D <;> by_cases hσ : R.σ a ∈ D <;>
      simp [iT, iQ, eqU, eqW, tv, tw, ha, hσ, h1, Prod.ext_iff]
  · have hb : b.1 ≠ v := fun e => b.2 (e ▸ hvW)
    by_cases hs : b.1 ∈ D ∧ κ b.1 ≠ κ (R.σ.symm b.1) <;>
      simp [iT, iQ, eqU, eqW, hs, hb, Prod.ext_iff]
  · obtain ⟨⟨u, hu⟩, y⟩ := q
    simp only [iT, iQ, eqU, eqW]
    rw [qt_eq_two, qt_eq_two, p_eq_iff, ← or_and_right, rep_char R W hW hvW u hu]
    simp only [Sum.inr.injEq, Prod.mk.injEq, Sum.inr_ne_inl, false_or]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩

/-- The equations containing the transition `(v, 1)` when `v` is in `W`. -/
private lemma mem_one_inW (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2)
    (hW : ∀ v ∈ W, R.p v ∈ W) (hc : R.IsArcColouring W c) {v : V} (hvW : v ∈ W) (hvD : v ∉ D)
    (i : Idx R W) :
    (eqU R W D κ c i = (v, 1) ∨ eqW R W D κ c i = (v, 1)) ↔
      (i = iT R W (R.σ.symm v) ∨ i = iQ R W (repOf R W hW v hvW) (c (R.σ.symm v))) := by
  rcases i with a | a | b | q
  · have h2 : R.σ a ∈ D → R.σ a ≠ v := fun h e => hvD (e ▸ h)
    by_cases ha : a ∈ D <;> by_cases hσ : R.σ a ∈ D <;>
      simp [iT, iQ, eqU, eqW, kv, kw, ha, hσ, h2, Prod.ext_iff]
  · have h2 : R.σ a ∈ D → R.σ a ≠ v := fun h e => hvD (e ▸ h)
    by_cases ha : a ∈ D <;> by_cases hσ : R.σ a ∈ D <;>
      simp [iT, iQ, eqU, eqW, tv, tw, ha, hσ, h2, Prod.ext_iff, R.σ.eq_symm_apply]
  · have hb : b.1 ≠ v := fun e => b.2 (e ▸ hvW)
    have hpb : R.p b.1 ≠ v := by
      intro e
      have hbp : b.1 = R.p v := by rw [← e, R.p_p]
      exact b.2 (hbp ▸ hW v hvW)
    by_cases hs : b.1 ∈ D ∧ κ b.1 ≠ κ (R.σ.symm b.1) <;>
      simp [iT, iQ, eqU, eqW, hs, hb, hpb]
  · obtain ⟨⟨u, hu⟩, y⟩ := q
    simp only [iT, iQ, eqU, eqW]
    rw [qt_eq_one, qt_eq_one, p_eq_iff, ← or_and_right, rep_char R W hW hvW u hu]
    have hsum : c v + c (R.σ.symm v) = 1 := by
      have h := hc v
      simp only [hvW, ↓reduceIte] at h
      exact h
    rw [zmod2_ne_iff (c v) (c (R.σ.symm v)) y hsum]
    simp only [Sum.inr.injEq, Prod.mk.injEq, Sum.inr_ne_inl, false_or]

omit [DecidableEq V] in
/-- A sum over a subtype is a sum over the whole type with a conditional term. -/
private lemma sum_subtype_dite {P : V → Prop} [DecidablePred P] (F : {v : V // P v} → ℕ) :
    ∑ a : {v : V // P v}, F a = ∑ v : V, if h : P v then F ⟨v, h⟩ else 0 := by
  calc ∑ a : {v : V // P v}, F a
      = ∑ a : {v : V // P v}, (fun v : V => if h : P v then F ⟨v, h⟩ else 0) a.1 :=
        Finset.sum_congr rfl (fun a _ => by simp [a.2])
    _ = ∑ v ∈ Finset.univ.filter P, (fun v : V => if h : P v then F ⟨v, h⟩ else 0) v :=
        (Finset.sum_subtype (p := P) (Finset.univ.filter P) (fun x => by simp)
          (fun v : V => if h : P v then F ⟨v, h⟩ else 0)).symm
    _ = ∑ v : V, if P v then (if h : P v then F ⟨v, h⟩ else 0) else 0 := Finset.sum_filter _ _
    _ = ∑ v : V, if h : P v then F ⟨v, h⟩ else 0 :=
        Finset.sum_congr rfl (fun v _ => by by_cases hv : P v <;> simp [hv])

omit [Fintype V] [DecidableEq V] in
/-- The two colours of two distinct arcs at a vertex. -/
private lemma zmod2_pair_sum (f : ZMod 2 → ℕ) (a b : ZMod 2) (h : a ≠ b) :
    f a + f b = f 0 + f 1 := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | rfl | exact add_comm _ _

/-- Two elements with the same membership give the same indicator. -/
private lemma ite_mem_eq_of_iff {I : Type*} [DecidableEq I] (S : Finset I) (a b : I)
    (h : a ∈ S ↔ b ∈ S) : (if a ∈ S then 1 else 0 : ℕ) = if b ∈ S then 1 else 0 := by
  by_cases ha : a ∈ S
  · simp [ha, h.mp ha]
  · have hb : b ∉ S := fun hb => ha (h.mpr hb)
    simp [ha, hb]

/-- The equations containing the transition `(v, 0)` when `v` is outside `D`. -/
private lemma mem_zero_notD (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2) {v : V} (hv : v ∉ D)
    (i : Idx R W) : (eqU R W D κ c i = (v, 0) ∨ eqW R W D κ c i = (v, 0)) ↔
      (i = iK R W v ∨ i = iK R W (R.σ.symm v)) := by
  rcases i with a | a | b | q
  · have h1 : a ∈ D → a ≠ v := fun h e => hv (e ▸ h)
    have h2 : R.σ a ∈ D → R.σ a ≠ v := fun h e => hv (e ▸ h)
    by_cases ha : a ∈ D <;> by_cases hσ : R.σ a ∈ D <;>
      simp [iK, eqU, eqW, kv, kw, ha, hσ, h1, h2, Prod.ext_iff, R.σ.eq_symm_apply]
  · have h1 : a ∈ D → a ≠ v := fun h e => hv (e ▸ h)
    have h2 : R.σ a ∈ D → R.σ a ≠ v := fun h e => hv (e ▸ h)
    by_cases ha : a ∈ D <;> by_cases hσ : R.σ a ∈ D <;>
      simp [iK, eqU, eqW, tv, tw, ha, hσ, h1, h2, Prod.ext_iff]
  · simp only [iK, eqU, eqW]
    split_ifs <;> simp
  · simp only [iK, eqU, eqW, qt]
    split_ifs <;> simp

/-- Every transition is used by an even number of equations of `S` (counted at both ends). -/
private def ParityHyp (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2) (S : Finset (Idx R W)) :
    Prop :=
  ∀ x : V × Fin 3, Even ((S.filter fun i => eqU R W D κ c i = x).card +
    (S.filter fun i => eqW R W D κ c i = x).card)

/-- Constraint at `(v, 0)`, `v` outside `D`. -/
private lemma cn_zero_notD (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2) (S : Finset (Idx R W))
    (H : ParityHyp R W D κ c S) {v : V} (hv : v ∉ D) :
    iK R W v ∈ S ↔ iK R W (R.σ.symm v) ∈ S :=
  iff_of_even_pair S _ _ (v, 0) _ _ (eqU_ne_eqW R W D κ c) (mem_zero_notD R W D κ c hv) (H _)

/-- Constraint at `(v, 0)`, `v` in `D`. -/
private lemma cn_zero_inD (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2) (S : Finset (Idx R W))
    (H : ParityHyp R W D κ c S) {v : V} (hv : v ∈ D) :
    iT R W v ∈ S ↔ iT R W (R.σ.symm v) ∈ S :=
  iff_of_even_pair S _ _ (v, 0) _ _ (eqU_ne_eqW R W D κ c) (mem_zero_inD R W D κ c hv) (H _)

/-- Constraint at `(v, 2)`, `v` in `D`. -/
private lemma cn_two_inD (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2) (S : Finset (Idx R W))
    (H : ParityHyp R W D κ c S) (hW : ∀ v ∈ W, R.p v ∈ W) {v : V} (hvD : v ∈ D) (hvW : v ∉ W) :
    iK R W v ∈ S ↔ iB R W ⟨v, hvW⟩ ∈ S :=
  iff_of_even_pair S _ _ (v, 2) _ _ (eqU_ne_eqW R W D κ c) (mem_two_inD R W D κ c hW hvD hvW)
    (H _)

/-- Constraint at `(v, 1)`, `v` in `D` and not split. -/
private lemma cn_one_inD (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2) (S : Finset (Idx R W))
    (H : ParityHyp R W D κ c S) (hM : R.Marks W D κ) (hW : ∀ v ∈ W, R.p v ∈ W) {v : V}
    (hvD : v ∈ D) (hns : κ v = κ (R.σ.symm v)) (hvW : v ∉ W) :
    iK R W (R.σ.symm v) ∈ S ↔ iB R W ⟨v, hvW⟩ ∈ S :=
  iff_of_even_pair S _ _ (v, 1) _ _ (eqU_ne_eqW R W D κ c)
    (mem_one_inD R W D κ c hM hW hvD hns hvW) (H _)

/-- Constraint at `(v, 2)`, `v` outside `D` and `W`. -/
private lemma cn_two_notDW (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2) (S : Finset (Idx R W))
    (H : ParityHyp R W D κ c S) (hW : ∀ v ∈ W, R.p v ∈ W) {v : V} (hvD : v ∉ D) (hvW : v ∉ W) :
    iT R W v ∈ S ↔ iB R W ⟨v, hvW⟩ ∈ S :=
  iff_of_even_pair S _ _ (v, 2) _ _ (eqU_ne_eqW R W D κ c) (mem_two_notDW R W D κ c hW hvD hvW)
    (H _)

/-- Constraint at `(v, 1)`, `v` outside `D` and `W`. -/
private lemma cn_one_notDW (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2) (S : Finset (Idx R W))
    (H : ParityHyp R W D κ c S) (hM : R.Marks W D κ) (hW : ∀ v ∈ W, R.p v ∈ W) {v : V}
    (hvD : v ∉ D) (hvW : v ∉ W) :
    iT R W (R.σ.symm v) ∈ S ↔ iB R W ⟨v, hvW⟩ ∈ S :=
  iff_of_even_pair S _ _ (v, 1) _ _ (eqU_ne_eqW R W D κ c)
    (mem_one_notDW R W D κ c hM hW hvD hvW) (H _)

/-- Constraint at `(v, 2)`, `v` in `W`. -/
private lemma cn_two_inW (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2) (S : Finset (Idx R W))
    (H : ParityHyp R W D κ c S) (hW : ∀ v ∈ W, R.p v ∈ W) {v : V} (hvW : v ∈ W) (hvD : v ∉ D) :
    iT R W v ∈ S ↔ iQ R W (repOf R W hW v hvW) (c v) ∈ S :=
  iff_of_even_pair S _ _ (v, 2) _ _ (eqU_ne_eqW R W D κ c) (mem_two_inW R W D κ c hW hvW hvD)
    (H _)

/-- Constraint at `(v, 1)`, `v` in `W`. -/
private lemma cn_one_inW (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2) (S : Finset (Idx R W))
    (H : ParityHyp R W D κ c S) (hW : ∀ v ∈ W, R.p v ∈ W) (hc : R.IsArcColouring W c) {v : V}
    (hvW : v ∈ W) (hvD : v ∉ D) :
    iT R W (R.σ.symm v) ∈ S ↔ iQ R W (repOf R W hW v hvW) (c (R.σ.symm v)) ∈ S :=
  iff_of_even_pair S _ _ (v, 1) _ _ (eqU_ne_eqW R W D κ c)
    (mem_one_inW R W D κ c hW hc hvW hvD) (H _)

/-- Indicator of the trail equation of `a` in `S`. -/
private def indK (R : Rot V) (W : Finset V) (S : Finset (Idx R W)) (a : V) : ℕ :=
  if iK R W a ∈ S then 1 else 0

/-- Indicator of the tour equation of `a` in `S`. -/
private def indT (R : Rot V) (W : Finset V) (S : Finset (Idx R W)) (a : V) : ℕ :=
  if iT R W a ∈ S then 1 else 0

/-- Indicator of the matching equation at `v` in `S` (zero inside `W`). -/
private def indB (R : Rot V) (W : Finset V) (S : Finset (Idx R W)) (v : V) : ℕ :=
  if h : v ∉ W then (if iB R W ⟨v, h⟩ ∈ S then 1 else 0) else 0

/-- Indicator of the equation of `Q` at the vertex `v` and colour `x` (the equation of the
representative of `{v, p v}`, zero outside `W`). -/
private noncomputable def indQ (R : Rot V) (W : Finset V) (hW : ∀ v ∈ W, R.p v ∈ W)
    (S : Finset (Idx R W)) (v : V) (x : ZMod 2) : ℕ :=
  if h : v ∈ W then (if iQ R W (repOf R W hW v h) x ∈ S then 1 else 0) else 0

/-- Both colours at a vertex of `W`. -/
private noncomputable def gq (R : Rot V) (W : Finset V) (hW : ∀ v ∈ W, R.p v ∈ W)
    (S : Finset (Idx R W)) (v : V) : ℕ :=
  indQ R W hW S v 0 + indQ R W hW S v 1

omit [Fintype V] in
/-- The sum over `ZMod 2` of a function. -/
private lemma sum_zmod2 (f : ZMod 2 → ℕ) : ∑ x, f x = f 0 + f 1 := by
  have h : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [h, Finset.sum_pair (by decide)]

omit [DecidableEq V] in
/-- A representative `v` with `IsRep v` is its own representative. -/
private lemma repOf_of_isRep (R : Rot V) (W : Finset V) (hW : ∀ v ∈ W, R.p v ∈ W) {v : V}
    (hv : v ∈ W) (h : IsRep R v) : repOf R W hW v hv = ⟨v, hv, h⟩ := by
  unfold repOf
  simp only [h, ↓reduceDIte]

omit [Fintype V] [DecidableEq V] in
/-- The sets `D` and `W` are disjoint. -/
private lemma notW_of_D {W D : Finset V} (hDW : Disjoint D W) {v : V} (hv : v ∈ D) : v ∉ W :=
  Finset.disjoint_left.mp hDW hv

omit [Fintype V] [DecidableEq V] in
private lemma notD_of_W {W D : Finset V} (hDW : Disjoint D W) {v : V} (hv : v ∈ W) : v ∉ D :=
  Finset.disjoint_right.mp hDW hv

omit [DecidableEq V] in
/-- The representative of `{v, p v}` does not depend on which end is taken. -/
private lemma repOf_p (R : Rot V) (W : Finset V) (hW : ∀ v ∈ W, R.p v ∈ W) {v : V} (hv : v ∈ W)
    (hpv : R.p v ∈ W) : repOf R W hW (R.p v) hpv = repOf R W hW v hv := by
  have h1 : (repOf R W hW v hv).1 = v ∨ (repOf R W hW v hv).1 = R.p v :=
    (rep_char R W hW hv _ _).mpr rfl
  have h2 : (repOf R W hW v hv).1 = R.p v ∨ (repOf R W hW v hv).1 = R.p (R.p v) := by
    rw [R.p_p]; exact h1.symm
  exact ((rep_char R W hW hpv _ _).mp h2).symm

/-- The indicator of the trail equation is determined by the membership of its index. -/
private lemma indB_of_D (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2) (hM : R.Marks W D κ)
    (hW : ∀ v ∈ W, R.p v ∈ W) (S : Finset (Idx R W)) (H : ParityHyp R W D κ c S)
    {v : V} (hvD : v ∈ D) : indB R W S v = indK R W S v := by
  unfold indB indK
  simp only [notW_of_D hM.disj hvD]
  exact ite_mem_eq_of_iff S _ _ (cn_two_inD R W D κ c S H hW hvD (notW_of_D hM.disj hvD)).symm

private lemma indB_of_notDW (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2)
    (hW : ∀ v ∈ W, R.p v ∈ W) (S : Finset (Idx R W)) (H : ParityHyp R W D κ c S)
    {v : V} (hvD : v ∉ D) (hvW : v ∉ W) : indB R W S v = indT R W S v := by
  unfold indB indT
  simp only [hvW]
  exact ite_mem_eq_of_iff S _ _ (cn_two_notDW R W D κ c S H hW hvD hvW).symm

private lemma indT_of_notW (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2) (hM : R.Marks W D κ)
    (hW : ∀ v ∈ W, R.p v ∈ W) (S : Finset (Idx R W)) (H : ParityHyp R W D κ c S) {v : V}
    (hvW : v ∉ W) : indT R W S v = indT R W S (R.σ.symm v) := by
  by_cases hvD : v ∈ D
  · exact ite_mem_eq_of_iff S _ _ (cn_zero_inD R W D κ c S H hvD)
  · unfold indT
    rw [ite_mem_eq_of_iff S _ _ (cn_two_notDW R W D κ c S H hW hvD hvW),
      ite_mem_eq_of_iff S _ _ (cn_one_notDW R W D κ c S H hM hW hvD hvW)]

private lemma indK_closure (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2) (hM : R.Marks W D κ)
    (hW : ∀ v ∈ W, R.p v ∈ W) (S : Finset (Idx R W)) (H : ParityHyp R W D κ c S) (v : V)
    (hκ : κ v = κ (R.σ.symm v)) : iK R W v ∈ S ↔ iK R W (R.σ.symm v) ∈ S := by
  by_cases hvD : v ∈ D
  · have hvW := notW_of_D hM.disj hvD
    rw [cn_two_inD R W D κ c S H hW hvD hvW, cn_one_inD R W D κ c S H hM hW hvD hκ hvW]
  · exact cn_zero_notD R W D κ c S H hvD

private lemma indT_two (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2) (hM : R.Marks W D κ)
    (hW : ∀ v ∈ W, R.p v ∈ W) (S : Finset (Idx R W))
    (H : ParityHyp R W D κ c S) {v : V} (hvW : v ∈ W) :
    indT R W S v = indQ R W hW S v (c v) := by
  unfold indT indQ
  simp only [hvW, ↓reduceDIte]
  exact ite_mem_eq_of_iff S _ _ (cn_two_inW R W D κ c S H hW hvW (notD_of_W hM.disj hvW))

private lemma indT_one (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2) (hM : R.Marks W D κ)
    (hW : ∀ v ∈ W, R.p v ∈ W) (hc : R.IsArcColouring W c) (S : Finset (Idx R W))
    (H : ParityHyp R W D κ c S) {v : V} (hvW : v ∈ W) :
    indT R W S (R.σ.symm v) = indQ R W hW S v (c (R.σ.symm v)) := by
  unfold indT indQ
  simp only [hvW, ↓reduceDIte]
  exact ite_mem_eq_of_iff S _ _ (cn_one_inW R W D κ c S H hW hc hvW (notD_of_W hM.disj hvW))

private lemma indQ_p (R : Rot V) (W : Finset V) (hW : ∀ v ∈ W, R.p v ∈ W) (S : Finset (Idx R W))
    {v : V} (hvW : v ∈ W) (x : ZMod 2) : indQ R W hW S (R.p v) x = indQ R W hW S v x := by
  unfold indQ
  simp only [hW v hvW, hvW, ↓reduceDIte, repOf_p R W hW hvW (hW v hvW)]

private lemma gq_p (R : Rot V) (W : Finset V) (hW : ∀ v ∈ W, R.p v ∈ W) (S : Finset (Idx R W))
    {v : V} (hvW : v ∈ W) : gq R W hW S (R.p v) = gq R W hW S v := by
  unfold gq
  rw [indQ_p R W hW S hvW, indQ_p R W hW S hvW]

omit [Fintype V] [DecidableEq V] in
/-- Two colours whose sum is `1` differ. -/
private lemma zmod2_ne_of_sum (a b : ZMod 2) (h : a + b = 1) : a ≠ b := by
  revert a b; decide

omit [DecidableEq V] in
/-- Summing over the `p`-orbits: a `p`-invariant function sums to twice its sum over the
representatives. -/
private lemma sum_involution (R : Rot V) (f : V → ℕ) (hf : ∀ v, f (R.p v) = f v) :
    ∑ v, f v = 2 * ∑ v, (if IsRep R v then f v else 0) := by
  have hsplit : ∑ v, f v =
      ∑ v, (if IsRep R v then f v else 0) + ∑ v, (if IsRep R v then 0 else f v) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun v _ => by split_ifs <;> simp)
  have h2 : ∑ v, (if IsRep R v then 0 else f v) = ∑ v, (if IsRep R v then f v else 0) := by
    rw [← Equiv.sum_comp R.p (fun v => if IsRep R v then f v else 0)]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    by_cases hv : IsRep R v
    · simp [hv, not_isRep_p_of R hv]
    · simp [hv, isRep_p_of_not R hv, hf v]
  rw [hsplit, h2]
  ring

/-- The equations of `Q` count each matching edge of `W` once: twice the representatives. -/
private lemma sum_gq_eq_two (R : Rot V) (W : Finset V) (hW : ∀ v ∈ W, R.p v ∈ W)
    (S : Finset (Idx R W)) :
    ∑ v, (if v ∈ W then gq R W hW S v else 0) =
      2 * ∑ v, (if v ∈ W ∧ IsRep R v then gq R W hW S v else 0) := by
  have hf : ∀ v, (if R.p v ∈ W then gq R W hW S (R.p v) else 0) =
      (if v ∈ W then gq R W hW S v else 0) := by
    intro v
    by_cases hv : v ∈ W
    · simp [hv, hW v hv, gq_p R W hW S hv]
    · have hpv : R.p v ∉ W := fun h => hv (by simpa [R.p_p] using hW _ h)
      simp [hv, hpv]
  rw [sum_involution R _ hf]
  refine congrArg (2 * ·) (Finset.sum_congr rfl (fun v _ => ?_))
  by_cases h1 : v ∈ W <;> by_cases h2 : IsRep R v <;> simp [h1, h2]

/-- The tour equations at `v` and `σ⁻¹ v` count the colours of `W`. -/
private lemma sum_indT_identity (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2)
    (hM : R.Marks W D κ) (hW : ∀ v ∈ W, R.p v ∈ W) (hc : R.IsArcColouring W c)
    (S : Finset (Idx R W)) (H : ParityHyp R W D κ c S) :
    2 * ∑ v, indT R W S v = ∑ v, (if v ∈ W then gq R W hW S v else 0) +
      2 * ∑ v, (if v ∈ W then 0 else indT R W S v) := by
  have pw : ∀ v, indT R W S v + indT R W S (R.σ.symm v) =
      (if v ∈ W then gq R W hW S v else 0) + 2 * (if v ∈ W then 0 else indT R W S v) := by
    intro v
    by_cases hvW : v ∈ W
    · have hsum : c v + c (R.σ.symm v) = 1 := by
        have h := hc v
        simp only [hvW, ↓reduceIte] at h
        exact h
      rw [indT_two R W D κ c hM hW S H hvW, indT_one R W D κ c hM hW hc S H hvW]
      simp only [hvW, ite_true, gq]
      rw [zmod2_pair_sum (indQ R W hW S v) (c v) (c (R.σ.symm v)) (zmod2_ne_of_sum _ _ hsum)]
      ring
    · rw [← indT_of_notW R W D κ c hM hW S H hvW]
      simp only [hvW, ite_false]
      ring
  have e1 : ∑ v, indT R W S (R.σ.symm v) = ∑ v, indT R W S v :=
    Equiv.sum_comp R.σ.symm (indT R W S)
  calc 2 * ∑ v, indT R W S v = ∑ v, indT R W S v + ∑ v, indT R W S (R.σ.symm v) := by
        rw [e1]; ring
    _ = ∑ v, (indT R W S v + indT R W S (R.σ.symm v)) := (Finset.sum_add_distrib).symm
    _ = _ := by
        rw [Finset.sum_congr rfl (fun v _ => pw v), Finset.sum_add_distrib, Finset.mul_sum]

omit [Fintype V] in
/-- Two colours whose sum is `1` have different decisions of bits. -/
private lemma bit_ne (a b : ZMod 2) (h : a + b = 1) : decide (a = 1) ≠ decide (b = 1) := by
  revert a b; decide

omit [Fintype V] [DecidableEq V] in
/-- Two colours whose sum is `0` are equal. -/
private lemma zmod2_eq_of_sum_zero (a b : ZMod 2) (h : a + b = 0) : a = b := by
  revert a b; decide

omit [Fintype V] [DecidableEq V] in
private lemma kc_lt (x : ZMod 2) : kc x < 2 := ZMod.val_lt x

omit [Fintype V] [DecidableEq V] in
private lemma kc_ne_tc (x y : ZMod 2) : kc x ≠ tc y := by
  unfold kc tc
  have := ZMod.val_lt x
  omega

/-- The line-graph vertex `(v, i)` with class and bit, as a pair of the class and the bit. -/
private noncomputable def lineF (R : Rot V) (D : Finset V) (κ c : V → ZMod 2)
    (bz : V × Fin 3 → ZMod 2) (v : V) (i : Fin 3) : ℕ × Bool :=
  (cls R D κ c (v, i), decide (bz (v, i) = 1))

omit [Fintype V] in
private lemma cls_kv (R : Rot V) (D : Finset V) (κ c : V → ZMod 2) (v : V) :
    cls R D κ c (kv D v) = kc (κ v) := by
  unfold kv cls
  by_cases hv : v ∈ D <;> simp [hv]

omit [Fintype V] in
private lemma cls_tv (R : Rot V) (D : Finset V) (κ c : V → ZMod 2) (v : V) :
    cls R D κ c (tv D v) = tc (c v) := by
  unfold tv cls
  by_cases hv : v ∈ D <;> simp [hv]

omit [Fintype V] in
private lemma cls_kw (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2) (hM : R.Marks W D κ) (v : V) :
    cls R D κ c (kw D (R.σ v)) = kc (κ v) := by
  unfold kw cls
  by_cases hσ : R.σ v ∈ D
  · simp [hσ]
  · have hκ := hM.unmarked (R.σ v) hσ
    simp [hσ, hκ]

omit [Fintype V] in
private lemma cls_tw (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2) (hM : R.Marks W D κ)
    (hc : R.IsArcColouring W c) (v : V) :
    cls R D κ c (tw D (R.σ v)) = tc (c v) := by
  unfold tw cls
  by_cases hσ : R.σ v ∈ D
  · have hσW : R.σ v ∉ W := notW_of_D hM.disj hσ
    have h := hc (R.σ v)
    simp only [hσW, ite_false, R.σ.symm_apply_apply] at h
    have hcv := zmod2_eq_of_sum_zero _ _ h
    simp [hσ, hcv]
  · simp [hσ]

/-- The four transitions at an arc `v` form an alternating quadruple. -/
private lemma arc_isAlt (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2) (hM : R.Marks W D κ)
    (hc : R.IsArcColouring W c) (bz : V × Fin 3 → ZMod 2)
    (hbz : ∀ i : Idx R W, bz (eqU R W D κ c i) + bz (eqW R W D κ c i) = 1) (v : V) :
    IsAlt ![lineF R D κ c bz v 0, lineF R D κ c bz v 2, lineF R D κ c bz (R.σ v) 0,
      lineF R D κ c bz (R.σ v) 1] := by
  have hK : bz (kv D v) + bz (kw D (R.σ v)) = 1 := hbz (iK R W v)
  have hT : bz (tv D v) + bz (tw D (R.σ v)) = 1 := hbz (iT R W v)
  have ck := cls_kv R D κ c v
  have ck' := cls_kw R W D κ c hM v
  have ct := cls_tv R D κ c v
  have ct' := cls_tw R W D κ c hM hc v
  by_cases hvD : v ∈ D <;> by_cases hσD : R.σ v ∈ D
  · simp only [kv, tv, kw, tw, hvD, hσD, ite_true] at hK hT ck ck' ct ct'
    refine isAlt_of_02_13 ?_ ?_ ?_ ?_ ?_
    · simp [lineF, ct, ct']
    · exact bit_ne _ _ hT
    · simp [lineF, ck, ck']
    · exact bit_ne _ _ hK
    · simp only [lineF, ct, ck]
      exact fun h => kc_ne_tc (κ v) (c v) h.symm
  · simp only [kv, tv, kw, tw, hvD, hσD, ite_true, ite_false] at hK hT ck ck' ct ct'
    refine isAlt_of_03_12 ?_ ?_ ?_ ?_ ?_
    · simp [lineF, ct, ct']
    · exact bit_ne _ _ hT
    · simp [lineF, ck, ck']
    · exact bit_ne _ _ hK
    · simp only [lineF, ct, ck]
      exact fun h => kc_ne_tc (κ v) (c v) h.symm
  · simp only [kv, tv, kw, tw, hvD, hσD, ite_true, ite_false] at hK hT ck ck' ct ct'
    refine isAlt_of_03_12 ?_ ?_ ?_ ?_ ?_
    · simp [lineF, ck, ck']
    · exact bit_ne _ _ hK
    · simp [lineF, ct, ct']
    · exact bit_ne _ _ hT
    · simp only [lineF, ck, ct]
      exact kc_ne_tc (κ v) (c v)
  · simp only [kv, tv, kw, tw, hvD, hσD, ite_false] at hK hT ck ck' ct ct'
    refine isAlt_of_02_13 ?_ ?_ ?_ ?_ ?_
    · simp [lineF, ck, ck']
    · exact bit_ne _ _ hK
    · simp [lineF, ct, ct']
    · exact bit_ne _ _ hT
    · simp only [lineF, ck, ct]
      exact kc_ne_tc (κ v) (c v)

omit [Fintype V] [DecidableEq V] in
private lemma tc_ne_of_ne {x y : ZMod 2} (h : x ≠ y) : tc x ≠ tc y := by
  unfold tc
  intro e
  exact h (ZMod.val_injective 2 (by omega))

omit [Fintype V] [DecidableEq V] in
private lemma kc_ne_of_ne {x y : ZMod 2} (h : x ≠ y) : kc x ≠ kc y := by
  unfold kc
  exact fun e => h (ZMod.val_injective 2 e)

/-- The two transitions of `Q` of colour `x` at `v` and at `p v` have equal bits. -/
private lemma q_bit (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2) (hW : ∀ v ∈ W, R.p v ∈ W)
    (bz : V × Fin 3 → ZMod 2)
    (hbz : ∀ i : Idx R W, bz (eqU R W D κ c i) + bz (eqW R W D κ c i) = 1) {v : V} (hv : v ∈ W)
    (x : ZMod 2) : bz (qt c v x) + bz (qt c (R.p v) x) = 1 := by
  have h := hbz (iQ R W (repOf R W hW v hv) x)
  have hr : (repOf R W hW v hv).1 = v ∨ (repOf R W hW v hv).1 = R.p v :=
    (rep_char R W hW hv _ _).mpr rfl
  have h' : bz (qt c (repOf R W hW v hv).1 x) + bz (qt c (R.p (repOf R W hW v hv).1) x) = 1 := h
  rcases hr with e | e
  · rw [e] at h'; exact h'
  · rw [e, R.p_p] at h'; rw [add_comm]; exact h'

/-- The number of equations of `S` is the sum of the indicators of its four families. -/
private lemma card_eq_split (R : Rot V) (W : Finset V) (hW : ∀ v ∈ W, R.p v ∈ W)
    (S : Finset (Idx R W)) :
    S.card = (∑ a : V, indK R W S a) + (∑ a : V, indT R W S a) + (∑ v : V, indB R W S v) +
      ∑ v : V, (if v ∈ W ∧ IsRep R v then gq R W hW S v else 0) := by
  have h1 : S.card = ∑ i : Idx R W, (if i ∈ S then 1 else 0) := by
    simp
  have hB : ∑ b : {v : V // v ∉ W}, (if Sum.inr (Sum.inr (Sum.inl b)) ∈ S then 1 else 0) =
      ∑ v : V, indB R W S v :=
    sum_subtype_dite (P := fun v => v ∉ W) (fun b => if iB R W b ∈ S then 1 else 0)
  have hQ : ∑ q : {v : V // v ∈ W ∧ IsRep R v} × ZMod 2,
      (if Sum.inr (Sum.inr (Sum.inr q)) ∈ S then 1 else 0) =
      ∑ v : V, (if v ∈ W ∧ IsRep R v then gq R W hW S v else 0) := by
    rw [Fintype.sum_prod_type]
    rw [sum_subtype_dite (P := fun v => v ∈ W ∧ IsRep R v)
      (fun u => ∑ x : ZMod 2, if Sum.inr (Sum.inr (Sum.inr (u, x))) ∈ S then 1 else 0)]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    by_cases hv : v ∈ W ∧ IsRep R v
    · simp only [hv, and_self, ↓reduceDIte, ↓reduceIte, sum_zmod2, gq, indQ,
        repOf_of_isRep R W hW hv.1 hv.2, iQ]
    · simp only [hv, ↓reduceDIte, ↓reduceIte]
  have hK : ∑ a : V, (if (Sum.inl a : Idx R W) ∈ S then 1 else 0) =
      ∑ a : V, indK R W S a := rfl
  have hT : ∑ a : V, (if (Sum.inr (Sum.inl a) : Idx R W) ∈ S then 1 else 0) =
      ∑ a : V, indT R W S a := rfl
  rw [h1, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, hB, hQ, hK, hT]
  ring

/-- The parity of the equations of `S`: if every transition is used an even number of times,
then `S` has an even number of equations. -/
private lemma even_card_of_parity (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2)
    (hM : R.Marks W D κ) (hW : ∀ v ∈ W, R.p v ∈ W) (hc : R.IsArcColouring W c)
    (hl : ∀ l, R.IsLabelling W c l → ∑ v ∈ D, l v = 0) (S : Finset (Idx R W))
    (H : ParityHyp R W D κ c S) : Even S.card := by
  classical
  have hcard := card_eq_split R W hW S
  obtain ⟨T, hT⟩ : ∃ T : Finset V, T = Finset.univ.filter (fun a : V => iK R W a ∈ S) := ⟨_, rfl⟩
  have hXK : ∑ a : V, indK R W S a = T.card := by
    rw [hT, Finset.card_filter]
    exact Finset.sum_congr rfl (fun a _ => by simp [indK])
  have hDK : ∑ v : V, (if v ∈ D then indK R W S v else 0) = (T ∩ D).card := by
    have hTD : T ∩ D = Finset.univ.filter (fun a : V => iK R W a ∈ S ∧ a ∈ D) := by
      ext a
      simp [hT]
    rw [hTD, Finset.card_filter]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    by_cases hv : v ∈ D <;> simp [indK, hv]
  have hEv1 : Even (∑ a : V, indK R W S a + ∑ v : V, (if v ∈ D then indK R W S v else 0)) := by
    rw [hXK, hDK]
    refine hM.even T (fun v hv => ?_)
    rw [hT]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact indK_closure R W D κ c hM hW S H v hv
  have hlab : R.IsLabelling W c (fun v => ((indT R W S v : ℕ) : ZMod 2)) := by
    refine ⟨fun v hv => ?_, fun v hv a ha b hb hab => ?_⟩
    · show ((indT R W S v : ℕ) : ZMod 2) = ((indT R W S (R.σ.symm v) : ℕ) : ZMod 2)
      rw [indT_of_notW R W D κ c hM hW S H hv]
    · have key : ∀ x, (x = v ∨ x = R.σ.symm v) → indT R W S x = indQ R W hW S v (c x) := by
        rintro x (rfl | rfl)
        · exact indT_two R W D κ c hM hW S H hv
        · exact indT_one R W D κ c hM hW hc S H hv
      have hpv : R.p v ∈ W := hW v hv
      have key' : ∀ x, (x = R.p v ∨ x = R.σ.symm (R.p v)) →
          indT R W S x = indQ R W hW S v (c x) := by
        intro x hx
        have hx' : x = R.p v ∨ x = R.σ.symm (R.p v) := hx
        rcases hx' with rfl | rfl
        · rw [indT_two R W D κ c hM hW S H hpv, indQ_p R W hW S hv]
        · rw [indT_one R W D κ c hM hW hc S H hpv, indQ_p R W hW S hv]
      show ((indT R W S a : ℕ) : ZMod 2) = ((indT R W S b : ℕ) : ZMod 2)
      rw [key a ha, key' b hb, hab]
  have hDT : Even (∑ v : V, (if v ∈ D then indT R W S v else 0)) := by
    have h0 := hl _ hlab
    have hsum : (∑ v : V, (if v ∈ D then indT R W S v else 0)) = ∑ v ∈ D, indT R W S v := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hsum, ← ZMod.natCast_eq_zero_iff_even]
    push_cast
    exact h0
  have hB : ∑ v : V, indB R W S v =
      ∑ v : V, (if v ∈ D then indK R W S v else 0) +
        ∑ v : V, (if v ∈ D ∨ v ∈ W then 0 else indT R W S v) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    by_cases hvD : v ∈ D
    · rw [indB_of_D R W D κ c hM hW S H hvD]
      simp [hvD]
    · by_cases hvW : v ∈ W
      · have h0 : indB R W S v = 0 := by unfold indB; simp [hvW]
        simp [hvD, hvW, h0]
      · rw [indB_of_notDW R W D κ c hW S H hvD hvW]
        simp [hvD, hvW]
  have hY : ∑ v : V, indT R W S v = ∑ v : V, (if v ∈ W ∧ IsRep R v then gq R W hW S v else 0) +
      (∑ v : V, (if v ∈ D then indT R W S v else 0) +
        ∑ v : V, (if v ∈ D ∨ v ∈ W then 0 else indT R W S v)) := by
    have h1 := sum_indT_identity R W D κ c hM hW hc S H
    have h2 := sum_gq_eq_two R W hW S
    have h3 : ∑ v : V, (if v ∈ W then 0 else indT R W S v) =
        ∑ v : V, (if v ∈ D then indT R W S v else 0) +
          ∑ v : V, (if v ∈ D ∨ v ∈ W then 0 else indT R W S v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      by_cases hvW : v ∈ W
      · have hvD : v ∉ D := notD_of_W hM.disj hvW
        simp [hvW, hvD]
      · by_cases hvD : v ∈ D <;> simp [hvW, hvD]
    omega
  have hfinal : S.card = (∑ a : V, indK R W S a + ∑ v : V, (if v ∈ D then indK R W S v else 0)) +
      ∑ v : V, (if v ∈ D then indT R W S v else 0) +
        2 * (∑ v : V, (if v ∈ D ∨ v ∈ W then 0 else indT R W S v) +
          ∑ v : V, (if v ∈ W ∧ IsRep R v then gq R W hW S v else 0)) := by
    omega
  rw [hfinal]
  exact (hEv1.add hDT).add (even_two_mul _)

omit [Fintype V] [DecidableEq V] in
/-- If two sums with a common summand are `1`, the other summands are equal. -/
private lemma zmod2_eq_of_sums {a b d : ZMod 2} (h1 : a + b = 1) (h2 : d + b = 1) : a = d := by
  revert a b d; decide

omit [Fintype V] [DecidableEq V] in
/-- Distinct values of `ZMod 2` add up to `1`. -/
private lemma zmod2_sum_of_ne {a b : ZMod 2} (h : a ≠ b) : a + b = 1 := by
  revert a b; decide

omit [Fintype V] [DecidableEq V] in
private lemma qt_self (c : V → ZMod 2) (v : V) : qt c v (c v) = (v, 2) := by
  unfold qt; simp

omit [Fintype V] [DecidableEq V] in
private lemma qt_of_eq {c : V → ZMod 2} {v : V} {x : ZMod 2} (h : c v = x) :
    qt c v x = (v, 2) := by
  unfold qt; simp [h]

omit [Fintype V] [DecidableEq V] in
private lemma qt_of_ne' {c : V → ZMod 2} {v : V} {x : ZMod 2} (h : c v ≠ x) :
    qt c v x = (v, 1) := by
  unfold qt; simp [h]

omit [Fintype V] [DecidableEq V] in
private lemma tc_lt (x : ZMod 2) : tc x < 4 := by
  unfold tc
  have := ZMod.val_lt x
  omega

omit [Fintype V] in
/-- The colour of a transition of a line-graph vertex of `W` pairs with the arc colour. -/
private lemma sum_one_of_W (R : Rot V) (W : Finset V) (c : V → ZMod 2) (hc : R.IsArcColouring W c)
    {u : V} (hu : u ∈ W) : c u + c (R.σ.symm u) = 1 := by
  have h := hc u
  simp only [hu, ↓reduceIte] at h
  exact h

omit [Fintype V] in
/-- Outside `W` the two arc colours agree. -/
private lemma c_eq_of_notW (R : Rot V) (W : Finset V) (c : V → ZMod 2) (hc : R.IsArcColouring W c)
    {u : V} (hu : u ∉ W) : c u = c (R.σ.symm u) := by
  have h := hc u
  simp only [hu, ↓reduceIte] at h
  exact zmod2_eq_of_sum_zero _ _ h

omit [Fintype V] [DecidableEq V] in
private lemma notW_p (R : Rot V) (W : Finset V) (hW : ∀ v ∈ W, R.p v ∈ W) {v : V}
    (hv : v ∉ W) : R.p v ∉ W := by
  intro h
  have h2 := hW _ h
  rw [R.p_p] at h2
  exact hv h2

omit [Fintype V] in
private lemma cls_v1_D (R : Rot V) (D : Finset V) (κ c : V → ZMod 2) {v : V} (hv : v ∈ D) :
    cls R D κ c (v, 1) = kc (κ (R.σ.symm v)) := by
  simp [cls, hv]

omit [Fintype V] in
private lemma cls_v1_N (R : Rot V) (D : Finset V) (κ c : V → ZMod 2) {v : V} (hv : v ∉ D) :
    cls R D κ c (v, 1) = tc (c (R.σ.symm v)) := by
  simp [cls, hv]

omit [Fintype V] in
private lemma cls_v2_D (R : Rot V) (D : Finset V) (κ c : V → ZMod 2) {v : V} (hv : v ∈ D) :
    cls R D κ c (v, 2) = kc (κ v) := by
  simp [cls, hv]

omit [Fintype V] in
private lemma cls_v2_N (R : Rot V) (D : Finset V) (κ c : V → ZMod 2) {v : V} (hv : v ∉ D) :
    cls R D κ c (v, 2) = tc (c v) := by
  simp [cls, hv]

omit [Fintype V] in
private lemma cls_lt (R : Rot V) (D : Finset V) (κ c : V → ZMod 2) (x : V × Fin 3) :
    cls R D κ c x < 4 := by
  unfold cls
  split_ifs
  all_goals first
    | exact (kc_lt _).trans (by norm_num)
    | exact tc_lt _

private lemma eqU_iB (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2) (u : {v : V // v ∉ W}) :
    eqU R W D κ c (iB R W u) =
      if u.1 ∈ D ∧ κ u.1 ≠ κ (R.σ.symm u.1) then (u.1, 2) else (u.1, 1) := rfl

private lemma eqW_iB (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2) (u : {v : V // v ∉ W}) :
    eqW R W D κ c (iB R W u) =
      if u.1 ∈ D ∧ κ u.1 ≠ κ (R.σ.symm u.1) then (R.p u.1, 1) else (u.1, 2) := rfl

/-- A matching equation at a vertex outside `W` without a split puts its two ends together. -/
private lemma bit_B_ns (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2) (bz : V × Fin 3 → ZMod 2)
    (hbz : ∀ i : Idx R W, bz (eqU R W D κ c i) + bz (eqW R W D κ c i) = 1)
    {u : V} (hu : u ∉ W) (hns : ¬(u ∈ D ∧ κ u ≠ κ (R.σ.symm u))) :
    bz (u, 1) + bz (u, 2) = 1 := by
  have h := hbz (iB R W ⟨u, hu⟩)
  rw [eqU_iB, eqW_iB] at h
  split_ifs at h with hs
  · exact absurd hs hns
  · exact h

/-- A split matching equation at `u` joins `(u, 2)` to `(p u, 1)`. -/
private lemma bit_B_s (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2) (bz : V × Fin 3 → ZMod 2)
    (hbz : ∀ i : Idx R W, bz (eqU R W D κ c i) + bz (eqW R W D κ c i) = 1)
    {u : V} (hu : u ∉ W) (hs : u ∈ D ∧ κ u ≠ κ (R.σ.symm u)) :
    bz (u, 2) + bz (R.p u, 1) = 1 := by
  have h := hbz (iB R W ⟨u, hu⟩)
  rw [eqU_iB, eqW_iB] at h
  split_ifs at h with hs'
  · exact h
  · exact absurd hs hs'

/-- The matching edge `{v, p v}` inside `W`: its four transitions form an alternating quadruple. -/
private lemma matching_W (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2)
    (hW : ∀ v ∈ W, R.p v ∈ W) (hM : R.Marks W D κ) (hc : R.IsArcColouring W c)
    (bz : V × Fin 3 → ZMod 2)
    (hbz : ∀ i : Idx R W, bz (eqU R W D κ c i) + bz (eqW R W D κ c i) = 1) {v : V}
    (hv : v ∈ W) :
    IsAlt ![lineF R D κ c bz v 1, lineF R D κ c bz v 2, lineF R D κ c bz (R.p v) 1,
      lineF R D κ c bz (R.p v) 2] := by
  have hpv : R.p v ∈ W := hW v hv
  have hvD : v ∉ D := notD_of_W hM.disj hv
  have hpvD : R.p v ∉ D := notD_of_W hM.disj hpv
  have hcv : c v + c (R.σ.symm v) = 1 := sum_one_of_W R W c hc hv
  have hcp : c (R.p v) + c (R.σ.symm (R.p v)) = 1 := sum_one_of_W R W c hc hpv
  have hq : ∀ x, bz (qt c v x) + bz (qt c (R.p v) x) = 1 :=
    fun x => q_bit R W D κ c hW bz hbz hv x
  have c1 := cls_v1_N R D κ c hvD
  have c2 := cls_v2_N R D κ c hvD
  have c3 := cls_v1_N R D κ c hpvD
  have c4 := cls_v2_N R D κ c hpvD
  by_cases h : c (R.p v) = c v
  · have e1 : c (R.σ.symm (R.p v)) = c (R.σ.symm v) :=
      zmod2_eq_of_sums (by rw [add_comm]; exact hcp) (by rw [h, add_comm]; exact hcv)
    have hsv : c v ≠ c (R.σ.symm v) := zmod2_ne_of_sum _ _ hcv
    have hsv' : c (R.p v) ≠ c (R.σ.symm v) := by rw [h]; exact hsv
    have b2 : bz (v, 2) + bz (R.p v, 2) = 1 := by
      have := hq (c v)
      rwa [qt_self, qt_of_eq h] at this
    have b1 : bz (v, 1) + bz (R.p v, 1) = 1 := by
      have := hq (c (R.σ.symm v))
      rwa [qt_of_ne' hsv, qt_of_ne' hsv'] at this
    refine isAlt_of_02_13 ?_ ?_ ?_ ?_ ?_
    · show cls R D κ c (v, 1) = cls R D κ c (R.p v, 1)
      rw [c1, c3, e1]
    · exact bit_ne _ _ b1
    · show cls R D κ c (v, 2) = cls R D κ c (R.p v, 2)
      rw [c2, c4, h]
    · exact bit_ne _ _ b2
    · show cls R D κ c (v, 1) ≠ cls R D κ c (v, 2)
      rw [c1, c2]
      exact tc_ne_of_ne (Ne.symm hsv)
  · have e1 : c (R.σ.symm v) = c (R.p v) :=
      zmod2_eq_of_sums (by rw [add_comm]; exact hcv) (zmod2_sum_of_ne h)
    have e2 : c (R.σ.symm (R.p v)) = c v :=
      zmod2_eq_of_sums (by rw [add_comm]; exact hcp) (zmod2_sum_of_ne (Ne.symm h))
    have hvp : c v ≠ c (R.p v) := Ne.symm h
    have b03 : bz (v, 1) + bz (R.p v, 2) = 1 := by
      have := hq (c (R.p v))
      rwa [qt_of_ne' hvp, qt_self] at this
    have b12 : bz (v, 2) + bz (R.p v, 1) = 1 := by
      have := hq (c v)
      rwa [qt_self, qt_of_ne' h] at this
    refine isAlt_of_03_12 ?_ ?_ ?_ ?_ ?_
    · show cls R D κ c (v, 1) = cls R D κ c (R.p v, 2)
      rw [c1, c4, e1]
    · exact bit_ne _ _ b03
    · show cls R D κ c (v, 2) = cls R D κ c (R.p v, 1)
      rw [c2, c3, e2]
    · exact bit_ne _ _ b12
    · show cls R D κ c (v, 1) ≠ cls R D κ c (v, 2)
      rw [c1, c2, e1]
      exact tc_ne_of_ne h

/-- The matching edge `{v, p v}` with both ends in `D`. -/
private lemma matching_DD (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2)
    (hM : R.Marks W D κ)
    (bz : V × Fin 3 → ZMod 2)
    (hbz : ∀ i : Idx R W, bz (eqU R W D κ c i) + bz (eqW R W D κ c i) = 1) {v : V}
    (hvD : v ∈ D) (hpvD : R.p v ∈ D) :
    IsAlt ![lineF R D κ c bz v 1, lineF R D κ c bz v 2, lineF R D κ c bz (R.p v) 1,
      lineF R D κ c bz (R.p v) 2] := by
  have hvW : v ∉ W := notW_of_D hM.disj hvD
  have hpvW : R.p v ∉ W := notW_of_D hM.disj hpvD
  have hb := hM.both v hvD hpvD
  by_cases hns : κ v = κ (R.σ.symm v)
  · have hns2 : κ (R.p v) = κ (R.σ.symm (R.p v)) := hb.2.mp hns
    have b01 : bz (v, 1) + bz (v, 2) = 1 :=
      bit_B_ns R W D κ c bz hbz hvW (fun h => h.2 hns)
    have b23 : bz (R.p v, 1) + bz (R.p v, 2) = 1 :=
      bit_B_ns R W D κ c bz hbz hpvW (fun h => h.2 hns2)
    refine isAlt_of_01_23 ?_ ?_ ?_ ?_ ?_
    · show cls R D κ c (v, 1) = cls R D κ c (v, 2)
      rw [cls_v1_D R D κ c hvD, cls_v2_D R D κ c hvD, ← hns]
    · exact bit_ne _ _ b01
    · show cls R D κ c (R.p v, 1) = cls R D κ c (R.p v, 2)
      rw [cls_v1_D R D κ c hpvD, cls_v2_D R D κ c hpvD, ← hns2]
    · exact bit_ne _ _ b23
    · show cls R D κ c (v, 1) ≠ cls R D κ c (R.p v, 1)
      rw [cls_v1_D R D κ c hvD, cls_v1_D R D κ c hpvD, ← hns, ← hns2]
      exact kc_ne_of_ne hb.1
  · have hs : v ∈ D ∧ κ v ≠ κ (R.σ.symm v) := ⟨hvD, hns⟩
    have hns2 : κ (R.p v) ≠ κ (R.σ.symm (R.p v)) := fun e => hns (hb.2.mpr e)
    have hs2 : R.p v ∈ D ∧ κ (R.p v) ≠ κ (R.σ.symm (R.p v)) := ⟨hpvD, hns2⟩
    have a1 : κ (R.σ.symm v) = κ (R.p v) :=
      zmod2_eq_of_sums (zmod2_sum_of_ne (Ne.symm hns)) (zmod2_sum_of_ne (Ne.symm hb.1))
    have a2 : κ (R.σ.symm (R.p v)) = κ v :=
      zmod2_eq_of_sums (zmod2_sum_of_ne (Ne.symm hns2)) (zmod2_sum_of_ne hb.1)
    have b1 : bz (v, 2) + bz (R.p v, 1) = 1 := bit_B_s R W D κ c bz hbz hvW hs
    have b2 : bz (R.p v, 2) + bz (v, 1) = 1 := by
      have h := bit_B_s R W D κ c bz hbz hpvW hs2
      rwa [R.p_p] at h
    refine isAlt_of_03_12 ?_ ?_ ?_ ?_ ?_
    · show cls R D κ c (v, 1) = cls R D κ c (R.p v, 2)
      rw [cls_v1_D R D κ c hvD, cls_v2_D R D κ c hpvD, a1]
    · exact Ne.symm (bit_ne _ _ b2)
    · show cls R D κ c (v, 2) = cls R D κ c (R.p v, 1)
      rw [cls_v2_D R D κ c hvD, cls_v1_D R D κ c hpvD, a2]
    · exact bit_ne _ _ b1
    · show cls R D κ c (v, 1) ≠ cls R D κ c (v, 2)
      rw [cls_v1_D R D κ c hvD, cls_v2_D R D κ c hvD, a1]
      exact kc_ne_of_ne (Ne.symm hb.1)

/-- The matching edge `{v, p v}` with `v` in `D` and `p v` outside `D`. -/
private lemma matching_DN (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2)
    (hW : ∀ v ∈ W, R.p v ∈ W) (hM : R.Marks W D κ) (hc : R.IsArcColouring W c)
    (bz : V × Fin 3 → ZMod 2)
    (hbz : ∀ i : Idx R W, bz (eqU R W D κ c i) + bz (eqW R W D κ c i) = 1) {v : V}
    (hvD : v ∈ D) (hpvD : R.p v ∉ D) :
    IsAlt ![lineF R D κ c bz v 1, lineF R D κ c bz v 2, lineF R D κ c bz (R.p v) 1,
      lineF R D κ c bz (R.p v) 2] := by
  have hvW : v ∉ W := notW_of_D hM.disj hvD
  have hpvW : R.p v ∉ W := notW_p R W hW hvW
  have hone : κ v = κ (R.σ.symm v) := hM.one v hvD hpvD
  have hc' : c (R.p v) = c (R.σ.symm (R.p v)) := c_eq_of_notW R W c hc hpvW
  have b01 : bz (v, 1) + bz (v, 2) = 1 :=
    bit_B_ns R W D κ c bz hbz hvW (fun h => h.2 hone)
  have b23 : bz (R.p v, 1) + bz (R.p v, 2) = 1 :=
    bit_B_ns R W D κ c bz hbz hpvW (fun h => absurd h.1 hpvD)
  refine isAlt_of_01_23 ?_ ?_ ?_ ?_ ?_
  · show cls R D κ c (v, 1) = cls R D κ c (v, 2)
    rw [cls_v1_D R D κ c hvD, cls_v2_D R D κ c hvD, ← hone]
  · exact bit_ne _ _ b01
  · show cls R D κ c (R.p v, 1) = cls R D κ c (R.p v, 2)
    rw [cls_v1_N R D κ c hpvD, cls_v2_N R D κ c hpvD, hc']
  · exact bit_ne _ _ b23
  · show cls R D κ c (v, 1) ≠ cls R D κ c (R.p v, 1)
    rw [cls_v1_D R D κ c hvD, cls_v1_N R D κ c hpvD, ← hc', ← hone]
    exact kc_ne_tc (κ v) (c (R.p v))

/-- The matching edge `{v, p v}` with `v` outside `D` and `p v` in `D`. -/
private lemma matching_ND (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2)
    (hW : ∀ v ∈ W, R.p v ∈ W) (hM : R.Marks W D κ) (hc : R.IsArcColouring W c)
    (bz : V × Fin 3 → ZMod 2)
    (hbz : ∀ i : Idx R W, bz (eqU R W D κ c i) + bz (eqW R W D κ c i) = 1) {v : V}
    (hvD : v ∉ D) (hpvD : R.p v ∈ D) :
    IsAlt ![lineF R D κ c bz v 1, lineF R D κ c bz v 2, lineF R D κ c bz (R.p v) 1,
      lineF R D κ c bz (R.p v) 2] := by
  have hpvW : R.p v ∉ W := notW_of_D hM.disj hpvD
  have hvW : v ∉ W := fun h => hpvW (hW v h)
  have hone : κ (R.p v) = κ (R.σ.symm (R.p v)) :=
    hM.one (R.p v) hpvD (by rw [R.p_p]; exact hvD)
  have hc0 : c v = c (R.σ.symm v) := c_eq_of_notW R W c hc hvW
  have b01 : bz (v, 1) + bz (v, 2) = 1 :=
    bit_B_ns R W D κ c bz hbz hvW (fun h => absurd h.1 hvD)
  have b23 : bz (R.p v, 1) + bz (R.p v, 2) = 1 :=
    bit_B_ns R W D κ c bz hbz hpvW (fun h => h.2 hone)
  refine isAlt_of_01_23 ?_ ?_ ?_ ?_ ?_
  · show cls R D κ c (v, 1) = cls R D κ c (v, 2)
    rw [cls_v1_N R D κ c hvD, cls_v2_N R D κ c hvD, ← hc0]
  · exact bit_ne _ _ b01
  · show cls R D κ c (R.p v, 1) = cls R D κ c (R.p v, 2)
    rw [cls_v1_D R D κ c hpvD, cls_v2_D R D κ c hpvD, ← hone]
  · exact bit_ne _ _ b23
  · show cls R D κ c (v, 1) ≠ cls R D κ c (R.p v, 1)
    rw [cls_v1_N R D κ c hvD, cls_v1_D R D κ c hpvD, ← hc0, ← hone]
    exact (kc_ne_tc (κ (R.p v)) (c v)).symm

/-- The matching edge `{v, p v}` with both ends outside `D` and `W`. -/
private lemma matching_NN (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2)
    (hW : ∀ v ∈ W, R.p v ∈ W) (hM : R.Marks W D κ) (hc : R.IsArcColouring W c)
    (bz : V × Fin 3 → ZMod 2)
    (hbz : ∀ i : Idx R W, bz (eqU R W D κ c i) + bz (eqW R W D κ c i) = 1) {v : V}
    (hvW : v ∉ W) (hvD : v ∉ D) (hpvD : R.p v ∉ D) :
    IsAlt ![lineF R D κ c bz v 1, lineF R D κ c bz v 2, lineF R D κ c bz (R.p v) 1,
      lineF R D κ c bz (R.p v) 2] := by
  have hpvW : R.p v ∉ W := notW_p R W hW hvW
  have hc0 : c v = c (R.σ.symm v) := c_eq_of_notW R W c hc hvW
  have hc1 : c (R.p v) = c (R.σ.symm (R.p v)) := c_eq_of_notW R W c hc hpvW
  have hnone : c v ≠ c (R.p v) := hM.none v hvD hvW hpvD c hc
  have b01 : bz (v, 1) + bz (v, 2) = 1 :=
    bit_B_ns R W D κ c bz hbz hvW (fun h => absurd h.1 hvD)
  have b23 : bz (R.p v, 1) + bz (R.p v, 2) = 1 :=
    bit_B_ns R W D κ c bz hbz hpvW (fun h => absurd h.1 hpvD)
  refine isAlt_of_01_23 ?_ ?_ ?_ ?_ ?_
  · show cls R D κ c (v, 1) = cls R D κ c (v, 2)
    rw [cls_v1_N R D κ c hvD, cls_v2_N R D κ c hvD, ← hc0]
  · exact bit_ne _ _ b01
  · show cls R D κ c (R.p v, 1) = cls R D κ c (R.p v, 2)
    rw [cls_v1_N R D κ c hpvD, cls_v2_N R D κ c hpvD, ← hc1]
  · exact bit_ne _ _ b23
  · show cls R D κ c (v, 1) ≠ cls R D κ c (R.p v, 1)
    rw [cls_v1_N R D κ c hvD, cls_v1_N R D κ c hpvD, ← hc0, ← hc1]
    exact tc_ne_of_ne hnone

/-- Every matching edge gives an alternating quadruple. -/
private lemma matching_isAlt (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2)
    (hW : ∀ v ∈ W, R.p v ∈ W) (hM : R.Marks W D κ) (hc : R.IsArcColouring W c)
    (bz : V × Fin 3 → ZMod 2)
    (hbz : ∀ i : Idx R W, bz (eqU R W D κ c i) + bz (eqW R W D κ c i) = 1) (v : V) :
    IsAlt ![lineF R D κ c bz v 1, lineF R D κ c bz v 2, lineF R D κ c bz (R.p v) 1,
      lineF R D κ c bz (R.p v) 2] := by
  by_cases hv : v ∈ W
  · exact matching_W R W D κ c hW hM hc bz hbz hv
  · by_cases hvD : v ∈ D <;> by_cases hpvD : R.p v ∈ D
    · exact matching_DD R W D κ c hM bz hbz hvD hpvD
    · exact matching_DN R W D κ c hW hM hc bz hbz hvD hpvD
    · exact matching_ND R W D κ c hW hM hc bz hbz hvD hpvD
    · exact matching_NN R W D κ c hW hM hc bz hbz hv hvD hpvD

/-- The arc quadruples are alternating for every arc. -/
private lemma arc_isAlt_all (R : Rot V) (W D : Finset V) (κ c : V → ZMod 2) (hM : R.Marks W D κ)
    (hc : R.IsArcColouring W c) (bz : V × Fin 3 → ZMod 2)
    (hbz : ∀ i : Idx R W, bz (eqU R W D κ c i) + bz (eqW R W D κ c i) = 1) (v : V) :
    IsAlt ![lineF R D κ c bz v 0, lineF R D κ c bz v 2, lineF R D κ c bz (R.σ v) 0,
      lineF R D κ c bz (R.σ v) 1] :=
  arc_isAlt R W D κ c hM hc bz hbz v

/-- Marks, classes of the trails of the 2-factor and arc colours for which every tour is even give a
local ecd colouring of the line graph with four classes. -/
theorem exists_isLineColouring (R : Rot V) {W D : Finset V} {κ c : V → ZMod 2}
    (hW : ∀ v ∈ W, R.p v ∈ W)
    (hM : R.Marks W D κ) (hc : R.IsArcColouring W c)
    (hl : ∀ l, R.IsLabelling W c l → ∑ v ∈ D, l v = 0) :
    ∃ f, R.IsLineColouring f := by
  obtain ⟨bz, hbz⟩ := exists_solution (eqU R W D κ c) (eqW R W D κ c) (fun _ => 1)
    (fun S H => by
      show ∑ i ∈ S, (1 : ZMod 2) = 0
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [ZMod.natCast_eq_zero_iff_even]
      exact even_card_of_parity R W D κ c hM hW hc hl S H)
  exact ⟨fun v i => lineF R D κ c bz v i,
    ⟨fun v i => cls_lt R D κ c (v, i), fun v => arc_isAlt_all R W D κ c hM hc bz hbz v,
      fun v => matching_isAlt R W D κ c hW hM hc bz hbz v⟩⟩

end MECD.CubicLine
