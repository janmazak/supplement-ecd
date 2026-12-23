module

public import MECD.CubicLineDefs

@[expose] public section

/-! Choosing the marks on one cycle of the 2-factor (paper lemma `lem:cycle-marks`). -/

namespace MECD.CubicLine

variable {V : Type*} [Fintype V] [DecidableEq V] (R : Rot V)

/-- The conclusions of `exists_cycleMarks` for given `W`, `O`, `E`, marks `D` and set `P`. -/
private def CycleMarksOK (W O E D P : Finset V) : Prop :=
  D ⊆ O ∧ P ⊆ O ∧ Disjoint D W ∧ Even (D.card + O.card) ∧ (D ∩ E).card ≤ 1 ∧
    (∀ v ∈ O, v ∉ W → R.p v ∉ O → v ∉ E → v ∈ D) ∧
    (∀ v ∈ O, ¬ (v ∈ P ↔ R.σ.symm v ∈ P) → v ∈ D ∧ R.p v ∈ D) ∧
    (∀ v ∈ D, R.p v ∈ D → ¬ (v ∈ P ↔ R.σ.symm v ∈ P) ∧ ¬ (v ∈ P ↔ R.p v ∈ P)) ∧
    (∀ v ∈ O, v ∉ W → v ∉ D → R.p v ∈ O → R.p v ∉ D →
        ∀ c, R.IsArcColouring W c → c v ≠ c (R.p v)) ∧
    ∀ T ⊆ O, (∀ v ∈ O, (v ∈ P ↔ R.σ.symm v ∈ P) → (v ∈ T ↔ R.σ.symm v ∈ T)) →
        Even (T.card + (T ∩ D).card)

/-- The ends `v` on `O` of chords whose other end is on `O` and which avoid `W`: the set `H`. -/
private def chordEnds (W O : Finset V) : Finset V :=
  O.filter fun v => v ∉ W ∧ R.p v ∈ O

/-- The ends `v` on `O` of omitted edges leading off `O`, outside `W` and `E`: the set `L`. -/
private def laterEnds (W O E : Finset V) : Finset V :=
  O.filter fun v => v ∉ W ∧ R.p v ∉ O ∧ v ∉ E

/-- List the cycle from a fixed starting vertex. Only the order on `O` matters. -/
private noncomputable def ordIdx (O : Finset V) (x : V) : ℕ := by
  classical
  exact if h : O.Nonempty ∧ R.σ.IsCycleOn (O : Set V) ∧ x ∈ O then
    (h.2.1.exists_pow_eq h.1.choose_spec h.2.2).choose
  else (Fintype.equivFin V x : ℕ)

private theorem ordIdx_spec {O : Finset V} (hne : O.Nonempty)
    (hO : R.σ.IsCycleOn (O : Set V)) {x : V} (hx : x ∈ O) :
    ordIdx R O x < O.card ∧ (R.σ ^ ordIdx R O x) hne.choose = x := by
  classical
  unfold ordIdx
  rw [dite_eq_left (show O.Nonempty ∧ R.σ.IsCycleOn (O : Set V) ∧ x ∈ O from ⟨hne, hO, hx⟩)]
  exact (hO.exists_pow_eq hne.choose_spec hx).choose_spec

/-- One end of each chord of `H`: the end with the smaller index. -/
private noncomputable def chordPick (W O : Finset V) : Finset V :=
  (chordEnds R W O).filter fun v => ordIdx R O v < ordIdx R O (R.p v)

/-- The arcs `σ^i h` with `i < k`: the run from `h` to `p h`. -/
private def runP (k : ℕ) (h : V) : Finset V :=
  (Finset.range k).image fun i => (R.σ ^ i) h

/-- The marks `L ∪ H0` of the first cases. -/
private noncomputable def cmD0 (W O E : Finset V) : Finset V :=
  laterEnds R W O E ∪ chordPick R W O

/-- The indicator of `σ^i h ∈ W` in `ZMod 2`. -/
private def cInd (W : Finset V) (h : V) (i : ℕ) : ZMod 2 :=
  if (R.σ ^ i) h ∈ W then 1 else 0

/-! ### Membership -/

omit [Fintype V] in
private theorem mem_chordEnds {W O : Finset V} {v : V} :
    v ∈ chordEnds R W O ↔ v ∈ O ∧ v ∉ W ∧ R.p v ∈ O := by
  simp only [chordEnds, Finset.mem_filter]

omit [Fintype V] in
private theorem mem_laterEnds {W O E : Finset V} {v : V} :
    v ∈ laterEnds R W O E ↔ v ∈ O ∧ v ∉ W ∧ R.p v ∉ O ∧ v ∉ E := by
  simp only [laterEnds, Finset.mem_filter]

private theorem mem_chordPick {W O : Finset V} {v : V} :
    v ∈ chordPick R W O ↔ v ∈ chordEnds R W O ∧ ordIdx R O v < ordIdx R O (R.p v) := by
  simp only [chordPick, Finset.mem_filter]

omit [Fintype V] in
private theorem mem_runP {k : ℕ} {h x : V} : x ∈ runP R k h ↔ ∃ i < k, (R.σ ^ i) h = x := by
  simp only [runP, Finset.mem_image, Finset.mem_range]

private theorem mem_cmD0 {W O E : Finset V} {v : V} :
    v ∈ cmD0 R W O E ↔ v ∈ laterEnds R W O E ∨ v ∈ chordPick R W O := by
  simp only [cmD0, Finset.mem_union]

/-! ### Chord ends -/

private theorem ordIdx_inj {O : Finset V} {x y : V} (hx : x ∈ O) (hy : y ∈ O)
    (h : ordIdx R O x = ordIdx R O y) : x = y := by
  classical
  by_cases hO : R.σ.IsCycleOn (O : Set V)
  · have hne : O.Nonempty := ⟨x, hx⟩
    have e := (ordIdx_spec R hne hO hx).2
    rw [h] at e
    exact e.symm.trans (ordIdx_spec R hne hO hy).2
  · simp only [ordIdx, hO, false_and, and_false, dite_false] at h
    exact (Fintype.equivFin V).injective (Fin.ext h)

omit [Fintype V] in
private theorem chordEnds_partner {W O : Finset V} (hW : ∀ v ∈ W, R.p v ∈ W) {v : V}
    (hv : v ∈ chordEnds R W O) : R.p v ∈ chordEnds R W O := by
  rw [mem_chordEnds R] at hv ⊢
  refine ⟨hv.2.2, fun hpW => hv.2.1 ?_, ?_⟩
  · simpa [R.p_p] using hW _ hpW
  · simpa [R.p_p] using hv.1

private theorem chordPick_sub {W O : Finset V} : chordPick R W O ⊆ chordEnds R W O :=
  Finset.filter_subset _ _

private theorem cmD0_sub {W O E : Finset V} : cmD0 R W O E ⊆ O := by
  intro v hv
  rcases (mem_cmD0 R).1 hv with h1 | h1
  · exact ((mem_laterEnds R).1 h1).1
  · exact ((mem_chordEnds R).1 (chordPick_sub R h1)).1

private theorem cmD0_disjW {W O E : Finset V} : Disjoint (cmD0 R W O E) W := by
  rw [Finset.disjoint_left]
  intro x hx hxW
  rcases (mem_cmD0 R).1 hx with h1 | h1
  · exact ((mem_laterEnds R).1 h1).2.1 hxW
  · exact ((mem_chordEnds R).1 (chordPick_sub R h1)).2.1 hxW

/-- Exactly one end of each chord of `H` is picked. -/
private theorem chordPick_iff {W O : Finset V} (hW : ∀ v ∈ W, R.p v ∈ W) {v : V}
    (hv : v ∈ chordEnds R W O) : v ∈ chordPick R W O ↔ R.p v ∉ chordPick R W O := by
  have hpv := chordEnds_partner R hW hv
  obtain ⟨hvO, _, hpO⟩ := (mem_chordEnds R).1 hv
  have hne : ordIdx R O v ≠ ordIdx R O (R.p v) :=
    fun h => R.p_ne v (ordIdx_inj R hvO hpO h).symm
  rw [mem_chordPick R, mem_chordPick R, R.p_p]
  constructor
  · rintro ⟨-, h1⟩ ⟨-, h2⟩
    omega
  · intro hn
    refine ⟨hv, ?_⟩
    by_contra h1
    exact hn ⟨hpv, by omega⟩

private theorem chordPick_or {W O : Finset V} (hW : ∀ v ∈ W, R.p v ∈ W) {v : V}
    (hv : v ∈ chordEnds R W O) : v ∈ chordPick R W O ∨ R.p v ∈ chordPick R W O := by
  by_cases h1 : v ∈ chordPick R W O
  · exact Or.inl h1
  · exact Or.inr (Classical.byContradiction fun h2 => h1 ((chordPick_iff R hW hv).2 h2))

private theorem cmD0_notE {W O E : Finset V} (hE : ∀ v ∈ E, v ∈ O ∧ v ∉ W ∧ R.p v ∉ O) :
    ∀ v ∈ cmD0 R W O E, v ∉ E := by
  intro v hv hvE
  rcases (mem_cmD0 R).1 hv with h1 | h1
  · exact ((mem_laterEnds R).1 h1).2.2.2 hvE
  · exact (hE v hvE).2.2 ((mem_chordEnds R).1 (chordPick_sub R h1)).2.2

private theorem cmD0_pair {W O E : Finset V} (hW : ∀ v ∈ W, R.p v ∈ W) :
    ∀ v ∈ cmD0 R W O E, R.p v ∉ cmD0 R W O E := by
  intro v hv hpv
  rcases (mem_cmD0 R).1 hv with h1 | h1 <;> rcases (mem_cmD0 R).1 hpv with h2 | h2
  · exact ((mem_laterEnds R).1 h2).2.2.1
      (by rw [R.p_p]; exact ((mem_laterEnds R).1 h1).1)
  · exact ((mem_laterEnds R).1 h1).2.2.1 ((mem_chordEnds R).1 (chordPick_sub R h2)).1
  · exact ((mem_laterEnds R).1 h2).2.2.1
      (by rw [R.p_p]; exact ((mem_chordEnds R).1 (chordPick_sub R h1)).1)
  · exact (chordPick_iff R hW (chordPick_sub R h1)).1 h1 h2

/-! ### Enumeration of the cycle from `h` -/

omit [Fintype V] [DecidableEq V] in
private theorem pow_mem_cycle {O : Finset V} (hO : R.σ.IsCycleOn (O : Set V)) {x : V}
    (hx : x ∈ O) (n : ℕ) : (R.σ ^ n) x ∈ O := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact Finset.mem_coe.1 (hO.1.mapsTo (Finset.mem_coe.2 ih))

omit [Fintype V] [DecidableEq V] in
private theorem symm_pow_succ (n : ℕ) (h : V) :
    R.σ.symm ((R.σ ^ (n + 1)) h) = (R.σ ^ n) h := by
  rw [pow_succ', Equiv.Perm.mul_apply, Equiv.symm_apply_apply]

omit [Fintype V] in
private theorem symm_p_mem_runP {k : ℕ} {h : V} (hk1 : 1 ≤ k) (hk : (R.σ ^ k) h = R.p h) :
    R.σ.symm (R.p h) ∈ runP R k h := by
  rw [mem_runP R]
  refine ⟨k - 1, by omega, ?_⟩
  have e : (R.σ ^ k) h = R.σ ((R.σ ^ (k - 1)) h) := by
    rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hk1]
  rw [← hk, e, Equiv.symm_apply_apply]

omit [Fintype V] in
/-- Away from the two ends `h`, `p h` of the run, membership in the run is invariant under `σ⁻¹`. -/
private theorem runP_consistent {k : ℕ} {h v : V} (hk : (R.σ ^ k) h = R.p h)
    (hvh : v ≠ h) (hvp : v ≠ R.p h) : v ∈ runP R k h ↔ R.σ.symm v ∈ runP R k h := by
  rw [mem_runP R, mem_runP R]
  constructor
  · rintro ⟨i, hik, rfl⟩
    have hi0 : i ≠ 0 := by
      rintro rfl
      exact hvh (by simp)
    refine ⟨i - 1, by omega, ?_⟩
    have e : (R.σ ^ i) h = (R.σ ^ ((i - 1) + 1)) h := by
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hi0)]
    rw [e, symm_pow_succ R]
  · rintro ⟨i, hik, hi⟩
    have hv' : v = (R.σ ^ (i + 1)) h := by
      rw [pow_succ', Equiv.Perm.mul_apply, hi, Equiv.apply_symm_apply]
    rcases Nat.lt_or_ge (i + 1) k with h1 | h1
    · exact ⟨i + 1, h1, hv'.symm⟩
    · exact absurd (hv'.trans (by rw [show i + 1 = k by omega]; exact hk)) hvp

omit [Fintype V] [DecidableEq V] in
/-- A subset of the cycle closed under `σ⁻¹` where the constraint holds is empty or all of `O`. -/
private theorem inv_trivial {O : Finset V} (hO : R.σ.IsCycleOn (O : Set V)) {T : Finset V}
    (hT : T ⊆ O) (hinv : ∀ v ∈ O, (v ∈ T ↔ R.σ.symm v ∈ T)) : T = ∅ ∨ T = O := by
  rcases T.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · exact Or.inl h0
  · refine Or.inr (Finset.Subset.antisymm hT ?_)
    intro y hy
    obtain ⟨n, -, hn⟩ := hO.exists_pow_eq (hT hx) hy
    have key : ∀ m, (R.σ ^ m) x ∈ T := by
      intro m
      induction m with
      | zero => simpa using hx
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        have hmO : (R.σ ^ m) x ∈ O := pow_mem_cycle R hO (hT hx) m
        have hs : R.σ ((R.σ ^ m) x) ∈ O :=
          Finset.mem_coe.1 (hO.1.mapsTo (Finset.mem_coe.2 hmO))
        have h2 := hinv _ hs
        rw [Equiv.symm_apply_apply] at h2
        exact h2.2 ih
    rw [← hn]
    exact key n

omit [Fintype V] in
/-- The packaging when the run `P` is empty. -/
private theorem ok_of_empty {W O E D : Finset V} (hO : R.σ.IsCycleOn (O : Set V))
    (hDO : D ⊆ O) (hDW : Disjoint D W) (hpar : Even (D.card + O.card))
    (hDE : (D ∩ E).card ≤ 1)
    (hL : ∀ v ∈ O, v ∉ W → R.p v ∉ O → v ∉ E → v ∈ D)
    (hpair : ∀ v ∈ D, R.p v ∉ D)
    (hnone : ∀ v ∈ O, v ∉ W → v ∉ D → R.p v ∈ O → R.p v ∉ D →
      ∀ c, R.IsArcColouring W c → c v ≠ c (R.p v)) :
    CycleMarksOK R W O E D ∅ := by
  unfold CycleMarksOK
  refine ⟨hDO, Finset.empty_subset _, hDW, hpar, hDE, hL, ?_, ?_, hnone, ?_⟩
  · intro v _ hv
    simp at hv
  · intro v hv hpv
    exact absurd hpv (hpair v hv)
  · intro T hT hinv
    have hinv' : ∀ v ∈ O, (v ∈ T ↔ R.σ.symm v ∈ T) := fun v hv => hinv v hv (by simp)
    rcases inv_trivial R hO hT hinv' with h0 | h0
    · rw [h0]
      simp
    · rw [h0, Finset.inter_eq_right.2 hDO, add_comm]
      exact hpar

/-- If a chord end of each chord lies in `D`, no chord is unmarked. -/
private theorem none_of_pick {W O D : Finset V} (hW : ∀ v ∈ W, R.p v ∈ W)
    (hD : chordPick R W O ⊆ D) : ∀ v ∈ O, v ∉ W → v ∉ D → R.p v ∈ O → R.p v ∉ D →
      ∀ c, R.IsArcColouring W c → c v ≠ c (R.p v) := by
  intro v hvO hvW hvD hpvO hpvD c _
  exfalso
  have hv : v ∈ chordEnds R W O := (mem_chordEnds R).2 ⟨hvO, hvW, hpvO⟩
  rcases chordPick_or R hW hv with h1 | h1
  · exact hvD (hD h1)
  · exact hpvD (hD h1)

private theorem cmD0_inter_E {W O E : Finset V} (hE : ∀ v ∈ E, v ∈ O ∧ v ∉ W ∧ R.p v ∉ O) :
    cmD0 R W O E ∩ E = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  rw [Finset.mem_inter] at hv
  exact cmD0_notE R hE v hv.1 hv.2

omit [Fintype V] in
/-- Colours of the arcs `σ^i h` along the run: the colour of `p h` differs from that of `h` by the
number of ends of `Q` on the run. -/
private theorem colour_end {W : Finset V} {c : V → ZMod 2} (hc : R.IsArcColouring W c) {h : V}
    {k : ℕ} (hh : h ∉ W) (hkW : (R.σ ^ k) h ∉ W) :
    c ((R.σ ^ k) h) = c h + (((Finset.range k).filter fun i => (R.σ ^ i) h ∈ W).card : ZMod 2) := by
  have step : ∀ j, c ((R.σ ^ (j + 1)) h) = c ((R.σ ^ j) h) + cInd R W h (j + 1) := by
    intro j
    have h1 := hc ((R.σ ^ (j + 1)) h)
    rw [symm_pow_succ R j h] at h1
    have key : ∀ a b t : ZMod 2, a + b = t → a = b + t := by decide
    exact key _ _ _ h1
  have sum_eq : ∀ j, c ((R.σ ^ j) h) = c h + ∑ i ∈ Finset.range j, cInd R W h (i + 1) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [step j, ih, Finset.sum_range_succ, add_assoc]
  have g0 : cInd R W h 0 = 0 := by simp [cInd, hh]
  have gk : cInd R W h k = 0 := by simp [cInd, hkW]
  have tele : ∑ i ∈ Finset.range k, cInd R W h (i + 1) = ∑ i ∈ Finset.range k, cInd R W h i := by
    have e1 := Finset.sum_range_succ' (cInd R W h) k
    have e2 := Finset.sum_range_succ (cInd R W h) k
    rw [g0, add_zero] at e1
    rw [gk, add_zero] at e2
    exact e1.symm.trans e2
  have hsum : ∑ i ∈ Finset.range k, cInd R W h i =
      (((Finset.range k).filter fun i => (R.σ ^ i) h ∈ W).card : ZMod 2) := by
    simp only [cInd]
    rw [Finset.sum_boole]
  rw [sum_eq k, tele, hsum]

omit [Fintype V] in
/-- With an odd number of ends of `Q` on the run, the ends `h` and `p h` get different colours. -/
private theorem colour_ne {W : Finset V} {c : V → ZMod 2} (hc : R.IsArcColouring W c) {h : V}
    {k : ℕ} (hh : h ∉ W) (hkW : (R.σ ^ k) h ∉ W) (hk : (R.σ ^ k) h = R.p h)
    (hodd : Odd ((Finset.range k).filter fun i => (R.σ ^ i) h ∈ W).card) :
    c h ≠ c (R.p h) := by
  intro heq
  have e := colour_end R hc hh hkW
  rw [hk, ZMod.natCast_eq_one_iff_odd.2 hodd, ← heq] at e
  exact absurd e (by simp)

/-- The case without a split: `P = ∅`, `D = L ∪ H0`. -/
private theorem caseA {W O E : Finset V} (hW : ∀ v ∈ W, R.p v ∈ W)
    (hO : R.σ.IsCycleOn (O : Set V)) (hE : ∀ v ∈ E, v ∈ O ∧ v ∉ W ∧ R.p v ∉ O)
    (hpar : Even ((cmD0 R W O E).card + O.card)) :
    CycleMarksOK R W O E (cmD0 R W O E) ∅ := by
  refine ok_of_empty R hO (cmD0_sub R) (cmD0_disjW R) hpar ?_ ?_ (cmD0_pair R hW) ?_
  · rw [cmD0_inter_E R hE]
    simp
  · intro v hv hvW hpv hvE
    exact (mem_cmD0 R).2 (Or.inl ((mem_laterEnds R).2 ⟨hv, hvW, hpv, hvE⟩))
  · exact none_of_pick R hW (fun x hx => (mem_cmD0 R).2 (Or.inr hx))

/-- The case with an end `e0 ∈ E`: `D = insert e0 (L ∪ H0)`. -/
private theorem caseB {W O E : Finset V} (hW : ∀ v ∈ W, R.p v ∈ W)
    (hO : R.σ.IsCycleOn (O : Set V)) (hE : ∀ v ∈ E, v ∈ O ∧ v ∉ W ∧ R.p v ∉ O)
    (hA : ¬ Even ((cmD0 R W O E).card + O.card)) {e0 : V} (he0 : e0 ∈ E) :
    CycleMarksOK R W O E (insert e0 (cmD0 R W O E)) ∅ := by
  obtain ⟨he0O, he0W, he0pO⟩ := hE e0 he0
  have hnot : e0 ∉ cmD0 R W O E := fun hm => cmD0_notE R hE e0 hm he0
  have hcardI : (insert e0 (cmD0 R W O E)).card = (cmD0 R W O E).card + 1 :=
    Finset.card_insert_of_notMem hnot
  have hDO : insert e0 (cmD0 R W O E) ⊆ O := Finset.insert_subset he0O (cmD0_sub R)
  have hDW : Disjoint (insert e0 (cmD0 R W O E)) W :=
    Finset.disjoint_insert_left.2 ⟨he0W, cmD0_disjW R⟩
  have hpar : Even ((insert e0 (cmD0 R W O E)).card + O.card) := by
    rw [hcardI, Nat.even_iff]
    rw [Nat.even_iff] at hA
    omega
  have hDE : (insert e0 (cmD0 R W O E) ∩ E).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_inter, Finset.mem_insert] at ha hb
    have hfix : ∀ x, (x = e0 ∨ x ∈ cmD0 R W O E) → x ∈ E → x = e0 := by
      rintro x (hx | hx) hxE
      · exact hx
      · exact absurd hxE (cmD0_notE R hE x hx)
    exact (hfix a ha.1 ha.2).trans (hfix b hb.1 hb.2).symm
  refine ok_of_empty R hO hDO hDW hpar hDE ?_ ?_ ?_
  · intro v hv hvW hpv hvE
    exact Finset.mem_insert_of_mem
      ((mem_cmD0 R).2 (Or.inl ((mem_laterEnds R).2 ⟨hv, hvW, hpv, hvE⟩)))
  · intro v hv hpv
    rcases Finset.mem_insert.1 hv with hve | hv0
    · rw [hve] at hpv
      rcases Finset.mem_insert.1 hpv with hpe | hpe
      · exact R.p_ne e0 hpe
      · exact he0pO (cmD0_sub R hpe)
    · rcases Finset.mem_insert.1 hpv with hpe | hpv0
      · have hvp : v = R.p e0 := by rw [← hpe, R.p_p]
        have hvO := cmD0_sub R hv0
        rw [hvp] at hvO
        exact he0pO hvO
      · exact cmD0_pair R hW v hv0 hpv0
  · exact none_of_pick R hW (fun x hx => Finset.mem_insert_of_mem ((mem_cmD0 R).2 (Or.inr hx)))

/-- Figure 9(a). Erase the earlier mark. Only this chord can have two unmarked ends. -/
private theorem oddChord {W O E : Finset V} (hW : ∀ v ∈ W, R.p v ∈ W)
    (hO : R.σ.IsCycleOn (O : Set V)) (hE : ∀ v ∈ E, v ∈ O ∧ v ∉ W ∧ R.p v ∉ O)
    (hodd : ¬ Even ((cmD0 R W O E).card + O.card))
    {h : V} {k : ℕ} (hh : h ∈ chordPick R W O) (hk : (R.σ ^ k) h = R.p h)
    (hNW : Odd ((Finset.range k).filter fun i => (R.σ ^ i) h ∈ W).card) :
    CycleMarksOK R W O E ((cmD0 R W O E).erase h) ∅ := by
  obtain ⟨_, hhW, hpO⟩ := (mem_chordEnds R).1 (chordPick_sub R hh)
  have hkW : (R.σ ^ k) h ∉ W := by
    rw [hk]
    exact ((mem_chordEnds R).1 (chordEnds_partner R hW (chordPick_sub R hh))).2.1
  let D := (cmD0 R W O E).erase h
  have hs : D ⊆ cmD0 R W O E := Finset.erase_subset _ _
  have hpar : Even (D.card + O.card) := by
    have hhD : h ∈ cmD0 R W O E := (mem_cmD0 R).2 (Or.inr hh)
    have hc : D.card + 1 = (cmD0 R W O E).card := Finset.card_erase_add_one hhD
    rw [Nat.even_iff] at hodd ⊢
    omega
  refine ok_of_empty R hO (hs.trans (cmD0_sub R))
    (Finset.disjoint_of_subset_left hs (cmD0_disjW R)) hpar ?_ ?_ ?_ ?_
  · have hDE : D ∩ E = ∅ := by
      exact Finset.eq_empty_iff_forall_notMem.2 fun v hv =>
        cmD0_notE R hE v (hs (Finset.mem_inter.1 hv).1) (Finset.mem_inter.1 hv).2
    rw [hDE]
    simp
  · intro v hvO hvW hpvO hvE
    exact Finset.mem_erase.2 ⟨fun e => hpvO (e.symm ▸ hpO),
      (mem_cmD0 R).2 (Or.inl ((mem_laterEnds R).2 ⟨hvO, hvW, hpvO, hvE⟩))⟩
  · exact fun v hv hpv => cmD0_pair R hW v (hs hv) (hs hpv)
  · intro v hvO hvW hvD hpvO hpvD c hc
    have hv := (mem_chordEnds R).2 ⟨hvO, hvW, hpvO⟩
    rcases chordPick_or R hW hv with hvp | hvp
    · have e : v = h := by_contra fun hn =>
        hvD (Finset.mem_erase.2 ⟨hn, (mem_cmD0 R).2 (Or.inr hvp)⟩)
      rw [e]
      exact colour_ne R hc hhW hkW hk hNW
    · have e : R.p v = h := by_contra fun hn =>
        hpvD (Finset.mem_erase.2 ⟨hn, (mem_cmD0 R).2 (Or.inr hvp)⟩)
      have ev : v = R.p h := by rw [← e, R.p_p]
      rw [ev, R.p_p]
      exact (colour_ne R hc hhW hkW hk hNW).symm

/-- Figure 9(b,c). Mark the later end as well and split at this chord. -/
private theorem evenChord {W O E : Finset V} (hW : ∀ v ∈ W, R.p v ∈ W)
    (hO : R.σ.IsCycleOn (O : Set V)) (hE : ∀ v ∈ E, v ∈ O ∧ v ∉ W ∧ R.p v ∉ O)
    (hodd : ¬ Even ((cmD0 R W O E).card + O.card))
    {h : V} {k : ℕ} (hh : h ∈ chordEnds R W O) (hk1 : 1 ≤ k) (hk : (R.σ ^ k) h = R.p h)
    (hklt : k < O.card)
    (hprev : ∀ i < k, (R.σ ^ i) h ∉ W → (R.σ ^ i) h ∈ cmD0 R W O E)
    (hNW : Even ((Finset.range k).filter fun i => (R.σ ^ i) h ∈ W).card) :
    CycleMarksOK R W O E (insert (R.p h) (cmD0 R W O E)) (runP R k h) := by
  obtain ⟨hhO, hhW, hpO⟩ := (mem_chordEnds R).1 hh
  have hpW := ((mem_chordEnds R).1 (chordEnds_partner R hW hh)).2.1
  have hh0 : h ∈ cmD0 R W O E := by simpa using hprev 0 hk1 (by simpa using hhW)
  have hp0 := cmD0_pair R hW h hh0
  let D := insert (R.p h) (cmD0 R W O E)
  have hDsub : D ⊆ O := Finset.insert_subset hpO (cmD0_sub R)
  have hDW : Disjoint D W := Finset.disjoint_insert_left.2 ⟨hpW, cmD0_disjW R⟩
  have hPsub : runP R k h ⊆ O := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := (mem_runP R).1 hx
    exact pow_mem_cycle R hO hhO i
  have hP0 : h ∈ runP R k h := (mem_runP R).2 ⟨0, by omega, by simp⟩
  have outside : ∀ {i}, k ≤ i → i < O.card → (R.σ ^ i) h ∉ runP R k h := by
    intro i hi hlt hmem
    obtain ⟨j, hj, heq⟩ := (mem_runP R).1 hmem
    exact (hj.trans_le hi).ne (hO.injOn_pow_apply hhO (hj.trans hklt) hlt heq)
  have hpOut : R.p h ∉ runP R k h := hk ▸ outside le_rfl hklt
  have hOut : R.σ.symm h ∉ runP R k h := by
    intro hmem
    obtain ⟨i, hi, he⟩ := (mem_runP R).1 hmem
    have e : (R.σ ^ (i + 1)) h = (R.σ ^ 0) h := by
      rw [pow_succ', Equiv.Perm.mul_apply, he, Equiv.apply_symm_apply, pow_zero,
        Equiv.Perm.one_apply]
    have hi0 := hO.injOn_pow_apply hhO (lt_of_le_of_lt hi hklt) (by
      show 0 < O.card
      omega) e
    omega
  have hpar : Even (D.card + O.card) := by
    unfold D
    rw [Finset.card_insert_of_notMem hp0]
    rw [Nat.even_iff] at hodd ⊢
    omega
  have hDE : (D ∩ E).card ≤ 1 := by
    have hpE : R.p h ∉ E := fun he => (hE _ he).2.2 (by rw [R.p_p]; exact hhO)
    simp [D, Finset.insert_inter_of_notMem hpE, cmD0_inter_E R hE]
  have hhD : h ∈ D := Finset.mem_insert_of_mem hh0
  have hphD : R.p h ∈ D := Finset.mem_insert_self _ _
  refine ⟨hDsub, hPsub, hDW, hpar, hDE, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv hvW hpv hvE
    exact Finset.mem_insert_of_mem ((mem_cmD0 R).2
      (Or.inl ((mem_laterEnds R).2 ⟨hv, hvW, hpv, hvE⟩)))
  · -- the boundary of the run is marked
    intro v _ hne
    by_cases hvh : v = h
    · rw [hvh]
      exact ⟨hhD, hphD⟩
    by_cases hvp : v = R.p h
    · rw [hvp, R.p_p]
      exact ⟨hphD, hhD⟩
    exact absurd (runP_consistent R hk hvh hvp) hne
  · -- a marked chord is a boundary chord of the run
    intro v hvD hpvD
    have either : v = h ∨ v = R.p h := by
      rcases Finset.mem_insert.1 hvD with e | hv
      · exact Or.inr e
      rcases Finset.mem_insert.1 hpvD with e | hpv
      · exact Or.inl (R.p.injective e)
      · exact absurd hpv (cmD0_pair R hW _ hv)
    rcases either with e | e
    · rw [e]
      exact ⟨fun hi => hOut (hi.1 hP0),
        fun hi => hpOut (hi.1 hP0)⟩
    · rw [e, R.p_p]
      exact ⟨fun hi => hpOut (hi.2 (symm_p_mem_runP R hk1 hk)),
        fun hi => hpOut (hi.2 hP0)⟩
  · exact none_of_pick R hW (fun _ hx =>
      Finset.mem_insert_of_mem ((mem_cmD0 R).2 (Or.inr hx)))
  · -- the arc-colouring parity along the cycle
    intro T hT hinv
    have hA : ∀ a, a < k → ((R.σ ^ a) h ∈ T ↔ h ∈ T) := by
      intro a
      induction a with
      | zero => intro _; simp
      | succ a ih =>
        intro ha
        have m1 : (R.σ ^ (a + 1)) h ∈ runP R k h := (mem_runP R).2 ⟨a + 1, ha, rfl⟩
        have m2 : R.σ.symm ((R.σ ^ (a + 1)) h) ∈ runP R k h := by
          rw [symm_pow_succ R a h]
          exact (mem_runP R).2 ⟨a, by omega, rfl⟩
        have hv := hinv _ (pow_mem_cycle R hO hhO (a + 1)) ⟨fun _ => m2, fun _ => m1⟩
        rw [symm_pow_succ R a h] at hv
        rw [hv]
        exact ih (by omega)
    have hB : ∀ j, k ≤ j → j < O.card → ((R.σ ^ j) h ∈ T ↔ R.p h ∈ T) := by
      intro j hkj
      induction j, hkj using Nat.le_induction with
      | base => intro _; rw [hk]
      | succ j hkj' ih =>
        intro hjN
        have hvN : (R.σ ^ (j + 1)) h ∉ runP R k h :=
          outside (by omega) hjN
        have hsN : R.σ.symm ((R.σ ^ (j + 1)) h) ∉ runP R k h := by
          rw [symm_pow_succ R j h]
          exact outside hkj' (by omega)
        have hv := hinv _ (pow_mem_cycle R hO hhO (j + 1))
          ⟨fun h' => absurd h' hvN, fun h' => absurd h' hsN⟩
        rw [symm_pow_succ R j h] at hv
        rw [hv]
        exact ih (by omega)
    have hPT : ∀ x ∈ runP R k h, (x ∈ T ↔ h ∈ T) := by
      intro x hx
      obtain ⟨i, hik, rfl⟩ := (mem_runP R).1 hx
      exact hA i hik
    have hQT : ∀ x ∈ O, x ∉ runP R k h → (x ∈ T ↔ R.p h ∈ T) := by
      intro x hxO hx
      obtain ⟨j, hjN, rfl⟩ := hO.exists_pow_eq hhO hxO
      have hkj : k ≤ j := by
        by_contra hlt
        exact hx ((mem_runP R).2 ⟨j, by omega, rfl⟩)
      exact hB j hkj hjN
    have hinj : Set.InjOn (fun i : ℕ => (R.σ ^ i) h) ↑(Finset.range k) :=
      (hO.injOn_pow_apply hhO).mono (fun _ hi => (Finset.mem_range.1 hi).trans hklt)
    have hPcard : (runP R k h).card = k := by
      rw [runP, Finset.card_image_of_injOn hinj, Finset.card_range]
    have hPD_eq : runP R k h ∩ D =
        ((Finset.range k).filter fun i => (R.σ ^ i) h ∉ W).image (fun i => (R.σ ^ i) h) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hxP, hxD⟩
        obtain ⟨i, hik, rfl⟩ := (mem_runP R).1 hxP
        exact ⟨i, ⟨hik, Finset.disjoint_left.1 hDW hxD⟩, rfl⟩
      · rintro ⟨i, ⟨hik, hiW⟩, rfl⟩
        exact ⟨(mem_runP R).2 ⟨i, hik, rfl⟩, Finset.mem_insert_of_mem (hprev i hik hiW)⟩
    have hPD_card : (runP R k h ∩ D).card =
        ((Finset.range k).filter fun i => (R.σ ^ i) h ∉ W).card := by
      rw [hPD_eq, Finset.card_image_of_injOn]
      exact hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))
    have hcnt : ((Finset.range k).filter fun i => (R.σ ^ i) h ∈ W).card +
        ((Finset.range k).filter fun i => (R.σ ^ i) h ∉ W).card = k := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.range k)
        (fun i => (R.σ ^ i) h ∈ W)
      rw [Finset.card_range] at this
      exact this
    have hPD : Even ((runP R k h).card +
        (runP R k h ∩ D).card) := by
      rw [hPcard, hPD_card, Nat.even_iff]
      rw [Nat.even_iff] at hNW
      omega
    have hQD : Even ((O \ runP R k h).card +
        ((O \ runP R k h) ∩ D).card) := by
      have e1 := Finset.card_sdiff_add_card_eq_card hPsub
      have e2 : (O \ runP R k h) ∩ D =
          D \ runP R k h := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨-, hxP⟩, hxD⟩
          exact ⟨hxD, hxP⟩
        · rintro ⟨hxD, hxP⟩
          exact ⟨⟨hDsub hxD, hxP⟩, hxD⟩
      have e3 : (D \ runP R k h).card +
          (runP R k h ∩ D).card =
          D.card := by
        rw [Finset.inter_comm]
        exact Finset.card_sdiff_add_card_inter _ _
      rw [e2]
      rw [Nat.even_iff] at hPD hpar ⊢
      omega
    by_cases hhT : h ∈ T <;> by_cases hphT : R.p h ∈ T
    · have hTO : T = O := by
        ext x
        refine ⟨fun hx => hT hx, fun hx => ?_⟩
        by_cases hxP : x ∈ runP R k h
        · exact (hPT x hxP).2 hhT
        · exact (hQT x hx hxP).2 hphT
      rw [hTO, Finset.inter_eq_right.2 hDsub, add_comm]
      exact hpar
    · have hTP : T = runP R k h := by
        ext x
        constructor
        · intro hx
          by_cases hxP : x ∈ runP R k h
          · exact hxP
          · exact absurd ((hQT x (hT hx) hxP).1 hx) hphT
        · intro hx
          exact (hPT x hx).2 hhT
      rw [hTP]
      exact hPD
    · have hTQ : T = O \ runP R k h := by
        ext x
        constructor
        · intro hx
          exact Finset.mem_sdiff.2 ⟨hT hx, fun hxP => hhT ((hPT x hxP).1 hx)⟩
        · intro hx
          obtain ⟨hxO, hxP⟩ := Finset.mem_sdiff.1 hx
          exact (hQT x hxO hxP).2 hphT
      rw [hTQ]
      exact hQD
    · have hT0 : T = ∅ := by
        ext x
        constructor
        · intro hx
          by_cases hxP : x ∈ runP R k h
          · exact absurd ((hPT x hxP).1 hx) hhT
          · exact absurd ((hQT x (hT hx) hxP).1 hx) hphT
        · intro hx
          exact absurd hx (Finset.notMem_empty x)
      rw [hT0]
      simp

/-- Let `O` be a cycle of the 2-factor and let `E` consist of the ends on `O` of omitted edges
leading to earlier cycles. There are marks `D` on `O` and a set `P` of arcs of `O` (the part split
off from its trail, or the empty set) with the following properties. The trail has even length and
has at most one mark in `E`. The ends on `O` of omitted edges leading to later cycles are
marked. A chord with both ends marked is where the trail is split. A chord with no end marked
separates an odd number of ends of `Q`. The parts of the trail have even length. -/
theorem exists_cycleMarks {W O E : Finset V} (hW : ∀ v ∈ W, R.p v ∈ W)
    (hO : R.σ.IsCycleOn (O : Set V)) (heven : Even (O ∩ W).card)
    (hE : ∀ v ∈ E, v ∈ O ∧ v ∉ W ∧ R.p v ∉ O) :
    ∃ D P : Finset V, (D ⊆ O ∧ P ⊆ O ∧ Disjoint D W ∧ Even (D.card + O.card) ∧
      (D ∩ E).card ≤ 1 ∧
      (∀ v ∈ O, v ∉ W → R.p v ∉ O → v ∉ E → v ∈ D) ∧
      (∀ v ∈ O, ¬ (v ∈ P ↔ R.σ.symm v ∈ P) → v ∈ D ∧ R.p v ∈ D) ∧
      (∀ v ∈ D, R.p v ∈ D → ¬ (v ∈ P ↔ R.σ.symm v ∈ P) ∧ ¬ (v ∈ P ↔ R.p v ∈ P)) ∧
      (∀ v ∈ O, v ∉ W → v ∉ D → R.p v ∈ O → R.p v ∉ D →
        ∀ c, R.IsArcColouring W c → c v ≠ c (R.p v)) ∧
      (∀ T ⊆ O,
        (∀ v ∈ O, (v ∈ P ↔ R.σ.symm v ∈ P) → (v ∈ T ↔ R.σ.symm v ∈ T)) →
          Even (T.card + (T ∩ D).card))) ∧
      ∀ v w, v ∈ O → w ∈ O → ¬ (v ∈ P ↔ R.σ.symm v ∈ P) →
        ¬ (w ∈ P ↔ R.σ.symm w ∈ P) → w = v ∨ w = R.p v := by
  classical
  by_cases hA : Even ((cmD0 R W O E).card + O.card)
  · refine ⟨cmD0 R W O E, ∅, caseA R hW hO hE hA, ?_⟩
    intro v w _ _ hsplit _
    exact (hsplit (by simp)).elim
  -- An odd trail has an unmarked end outside W. Take the first one in cyclic order.
  let U := O.filter fun v => v ∉ W ∧ v ∉ cmD0 R W O E
  have hU : U.Nonempty := by
    by_contra hn
    have heq : O = (O ∩ W) ∪ cmD0 R W O E := by
      ext x
      constructor
      · intro hx
        by_cases hxW : x ∈ W
        · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hx, hxW⟩)
        · exact Finset.mem_union_right _ (by_contra fun hd =>
            hn ⟨x, Finset.mem_filter.2 ⟨hx, hxW, hd⟩⟩)
      · intro hx
        exact (Finset.union_subset Finset.inter_subset_left (cmD0_sub R)) hx
    have hc := congrArg Finset.card heq
    rw [Finset.card_union_of_disjoint
      (Finset.disjoint_of_subset_left Finset.inter_subset_right (cmD0_disjW R).symm)] at hc
    rw [Nat.even_iff] at heven hA
    omega
  obtain ⟨v, hv, hfirst⟩ := Finset.exists_min_image U (ordIdx R O) hU
  obtain ⟨hvO, hvW, hvD⟩ := Finset.mem_filter.1 hv
  by_cases hp : R.p v ∈ O
  case neg =>
    have hvE : v ∈ E := by
      by_contra hn
      exact hvD ((mem_cmD0 R).2 (Or.inl ((mem_laterEnds R).2 ⟨hvO, hvW, hp, hn⟩)))
    refine ⟨insert v (cmD0 R W O E), ∅, caseB R hW hO hE hA hvE, ?_⟩
    intro x y _ _ hsplit _
    exact (hsplit (by simp)).elim
  -- On a chord the partner h comes before v. Its path to v does not wrap around.
  let h := R.p v
  have hvH := (mem_chordEnds R).2 ⟨hvO, hvW, hp⟩
  have hhH : h ∈ chordEnds R W O := chordEnds_partner R hW hvH
  have hhPick : h ∈ chordPick R W O :=
    (chordPick_or R hW hvH).resolve_left (fun hm => hvD ((mem_cmD0 R).2 (Or.inr hm)))
  have hpv : R.p h = v := R.p_p v
  have hlt : ordIdx R O h < ordIdx R O v := by
    rw [← hpv]
    exact ((mem_chordPick R).1 hhPick).2
  have hne : O.Nonempty := ⟨v, hvO⟩
  obtain ⟨hvlt, hvpow⟩ := ordIdx_spec R hne hO hvO
  have hhpow := (ordIdx_spec R hne hO hp).2
  let k := ordIdx R O v - ordIdx R O h
  have hk1 : 1 ≤ k := by unfold k; omega
  have heq : ∀ i : ℕ, (R.σ ^ (i + ordIdx R O h)) hne.choose = (R.σ ^ i) h := by
    intro i
    rw [pow_add, Equiv.Perm.mul_apply, hhpow]
  have hk : (R.σ ^ k) h = R.p h := by
    rw [← heq, hpv, Nat.sub_add_cancel hlt.le, hvpow]
  have hprev : ∀ i < k, (R.σ ^ i) h ∉ W → (R.σ ^ i) h ∈ cmD0 R W O E := by
    intro i hi hiW
    by_contra hiD
    have hiO := pow_mem_cycle R hO hp i
    have hge := hfirst _ (Finset.mem_filter.2 ⟨hiO, hiW, hiD⟩)
    obtain ⟨hlt', hpow⟩ := ordIdx_spec R hne hO hiO
    have hit : i + ordIdx R O h < O.card := by unfold k at hi; omega
    have hidx := hO.injOn_pow_apply hne.choose_spec hlt' hit (hpow.trans (heq i).symm)
    unfold k at hi
    omega
  by_cases hNW : Even ((Finset.range k).filter fun i => (R.σ ^ i) h ∈ W).card
  · have hklt : k < O.card := by unfold k; omega
    refine ⟨insert (R.p h) (cmD0 R W O E), runP R k h,
      evenChord R hW hO hE hA hhH hk1 hk hklt hprev hNW, ?_⟩
    intro x y _ _ hsplitX hsplitY
    have boundary {z : V} (hsplit : ¬ (z ∈ runP R k h ↔ R.σ.symm z ∈ runP R k h)) :
        z = h ∨ z = R.p h := by
      by_cases hz : z = h
      · exact Or.inl hz
      by_cases hpz : z = R.p h
      · exact Or.inr hpz
      exact (hsplit (runP_consistent R hk hz hpz)).elim
    rcases boundary hsplitX with hx | hx
    · subst x
      rcases boundary hsplitY with hy | hy
      · exact Or.inl hy
      · exact Or.inr hy
    · rcases boundary hsplitY with hy | hy
      · right
        rw [hx, R.p_p]
        exact hy
      · left
        rw [hx]
        exact hy
  · refine ⟨(cmD0 R W O E).erase h, ∅, oddChord R hW hO hE hA hhPick hk
      (Nat.odd_iff.2 (by rw [Nat.even_iff] at hNW; omega)), ?_⟩
    intro x y _ _ hsplit _
    exact (hsplit (by simp)).elim

end MECD.CubicLine
