module

public import MECD.CirculantOddRelation
public import MECD.CirculantFindRelationCheck

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Finding a short odd relation (`lem:finding-relation`)

The steps being nonzero, with `a + b` and `a - b` invertible and `n` odd, says that the circulant
is simple and 4-regular; it is then connected.

For `n >= 57` the proof is the pigeonhole argument of the paper. For odd `7 <= n <= 55` it is the
finite check of `MECD.CirculantFindRelationCheck` (kernel evaluation, no `native_decide`).
-/

namespace MECD.CirculantOdd

/-! ### Arithmetic -/

theorem frKey (n t : ℕ) (hn : 57 ≤ n) (ht : 3 ≤ t) (htn : t * t ≤ n) :
    6 * (t * t) + 2 * n ≤ t * n + 4 * t := by
  rcases Nat.lt_or_ge t 8 with h | h
  · interval_cases t <;> omega
  · obtain ⟨u, rfl⟩ : ∃ u, t = u + 8 := ⟨t - 8, by omega⟩
    nlinarith [Nat.mul_le_mul_left (u + 6) htn]

/-- The final length estimate: `2X + 4Y <= n + 2` with `Y <= t` and `t X <= pY + n`. -/
theorem frShortArith {n t p X Y : ℕ} (hn : 57 ≤ n) (ht : 3 ≤ t) (htn : t * t ≤ n)
    (hp : p + 1 ≤ t) (hY : Y ≤ t) (hX : t * X ≤ p * Y + n) :
    4 * min X Y + 2 * max X Y - 2 ≤ n := by
  have hpY : p * Y + t ≤ t * t := by
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    have h1 : p ≤ u := by omega
    nlinarith [Nat.mul_le_mul h1 hY]
  have hkey := frKey n t hn ht htn
  have h1 : t * (2 * X + 4 * t) ≤ t * (n + 2) := by nlinarith [hX, hpY, hkey]
  have h2 : 2 * X + 4 * t ≤ n + 2 := Nat.le_of_mul_le_mul_left h1 (by omega)
  have h3 : 2 * X + 4 * Y ≤ n + 2 := by omega
  rcases le_total X Y with h | h
  · rw [min_eq_left h, max_eq_right h]; omega
  · rw [min_eq_right h, max_eq_left h]; omega

/-! ### Pigeonhole relations -/

/-- Pigeonhole on `[0, s]^2`: a nonzero relation with both entries at most `s`. -/
theorem frPig1 {n : ℕ} [NeZero n] (a b : ZMod n) (s : ℕ) (hs : n < (s + 1) * (s + 1)) :
    ∃ i j : ℤ, i.natAbs ≤ s ∧ j.natAbs ≤ s ∧ (i ≠ 0 ∨ j ≠ 0) ∧
      (i : ZMod n) * a + (j : ZMod n) * b = 0 := by
  let f : Fin (s + 1) × Fin (s + 1) → ZMod n :=
    fun p => ((p.1 : ℕ) : ZMod n) * a + ((p.2 : ℕ) : ZMod n) * b
  have hcard : Fintype.card (ZMod n) < Fintype.card (Fin (s + 1) × Fin (s + 1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact hs
  obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  refine ⟨((x.1 : ℕ) : ℤ) - ((y.1 : ℕ) : ℤ), ((x.2 : ℕ) : ℤ) - ((y.2 : ℕ) : ℤ), ?_, ?_, ?_, ?_⟩
  · have h1 := x.1.isLt
    have h2 := y.1.isLt
    omega
  · have h1 := x.2.isLt
    have h2 := y.2.isLt
    omega
  · by_contra hc
    simp only [not_or, ne_eq, not_not] at hc
    apply hxy
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · simp only [f] at hf
    push_cast
    linear_combination hf

/-- Pigeonhole on `[0, n/t] x [0, t)`: a nonzero relation with `|x| <= n/t` and `|y| < t`. -/
theorem frPig2 {n : ℕ} [NeZero n] (a b : ZMod n) (t : ℕ) (ht : 0 < t) :
    ∃ x y : ℤ, x.natAbs ≤ n / t ∧ y.natAbs < t ∧ (x ≠ 0 ∨ y ≠ 0) ∧
      (x : ZMod n) * a + (y : ZMod n) * b = 0 := by
  have hdm := Nat.div_add_mod n t
  have hml := Nat.mod_lt n ht
  have hbig : n < (n / t + 1) * t := by nlinarith
  let f : Fin (n / t + 1) × Fin t → ZMod n :=
    fun p => ((p.1 : ℕ) : ZMod n) * a + ((p.2 : ℕ) : ZMod n) * b
  have hcard : Fintype.card (ZMod n) < Fintype.card (Fin (n / t + 1) × Fin t) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hbig
  obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  refine ⟨((x.1 : ℕ) : ℤ) - ((y.1 : ℕ) : ℤ), ((x.2 : ℕ) : ℤ) - ((y.2 : ℕ) : ℤ), ?_, ?_, ?_, ?_⟩
  · have h1 := x.1.isLt
    have h2 := y.1.isLt
    omega
  · have h1 := x.2.isLt
    have h2 := y.2.isLt
    omega
  · by_contra hc
    simp only [not_or, ne_eq, not_not] at hc
    apply hxy
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · simp only [f] at hf
    push_cast
    linear_combination hf

/-- A relation of minimal `|i| + |j|` among the nonzero relations with entries at most `s`. -/
theorem frMinRel {n : ℕ} [NeZero n] (a b : ZMod n) (s : ℕ) (hs : n < (s + 1) * (s + 1)) :
    ∃ i j : ℤ, i.natAbs ≤ s ∧ j.natAbs ≤ s ∧ (i ≠ 0 ∨ j ≠ 0) ∧
      (i : ZMod n) * a + (j : ZMod n) * b = 0 ∧
      ∀ x y : ℤ, x.natAbs ≤ s → y.natAbs ≤ s → (x ≠ 0 ∨ y ≠ 0) →
        (x : ZMod n) * a + (y : ZMod n) * b = 0 → i.natAbs + j.natAbs ≤ x.natAbs + y.natAbs := by
  classical
  have hP : ∃ m : ℕ, ∃ i j : ℤ, i.natAbs ≤ s ∧ j.natAbs ≤ s ∧ (i ≠ 0 ∨ j ≠ 0) ∧
      (i : ZMod n) * a + (j : ZMod n) * b = 0 ∧ i.natAbs + j.natAbs = m := by
    obtain ⟨i, j, h1, h2, h3, h4⟩ := frPig1 a b s hs
    exact ⟨_, i, j, h1, h2, h3, h4, rfl⟩
  obtain ⟨i, j, h1, h2, h3, h4, h5⟩ := Nat.find_spec hP
  refine ⟨i, j, h1, h2, h3, h4, ?_⟩
  intro x y hx hy hxy hr
  have := Nat.find_min' hP ⟨x, y, hx, hy, hxy, hr, rfl⟩
  omega

/-- `x` is zero when its cast vanishes and `|x| < n`. -/
theorem frIntZero {n : ℕ} (i : ℤ) (h : (i : ZMod n) = 0) (hi : i.natAbs < n) : i = 0 := by
  have hd : (n : ℤ) ∣ i := (ZMod.intCast_zmod_eq_zero_iff_dvd i n).mp h
  have hd' : n ∣ i.natAbs := Int.ofNat_dvd_left.mp hd
  exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hd' hi)

theorem frTwoUnit {n : ℕ} (hodd : Odd n) : IsUnit (2 : ZMod n) := by
  have h := (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.coprime_two_left.mpr hodd)
  simpa using h

/-! ### The case `|j| >= 3` (second relation) -/

theorem frCaseC {n : ℕ} [NeZero n] (hn57 : 57 ≤ n) (hodd : Odd n) (a b : ZMod n)
    (hadd : IsUnit (a + b)) (i j : ℤ) (s : ℕ) (hs1 : s * s ≤ n)
    (ht3 : 3 ≤ j.natAbs) (hts : j.natAbs ≤ s) (hlt : i.natAbs < j.natAbs)
    (hrel : (i : ZMod n) * a + (j : ZMod n) * b = 0)
    (hxor : (Odd i ∧ Even j) ∨ (Even i ∧ Odd j))
    (hmin : ∀ x y : ℤ, x.natAbs ≤ s → y.natAbs ≤ s → (x ≠ 0 ∨ y ≠ 0) →
      (x : ZMod n) * a + (y : ZMod n) * b = 0 → i.natAbs + j.natAbs ≤ x.natAbs + y.natAbs) :
    ∃ x y : ℤ, Odd x ∧ Odd y ∧ (x : ZMod n) * a + (y : ZMod n) * b = 0 ∧
      4 * min x.natAbs y.natAbs + 2 * max x.natAbs y.natAbs - 2 ≤ n := by
  set t := j.natAbs with ht
  set p := i.natAbs with hp
  have hts2 : t * t ≤ n := le_trans (Nat.mul_le_mul hts hts) hs1
  -- a second relation (x, y) with |x| <= n/t and |y| < t
  obtain ⟨x, y, hxb, hyb, hxy0, hxyrel⟩ := frPig2 a b t (by omega)
  -- i y - j x is nonzero: otherwise (x, y) is a smaller relation in the box
  have hne : i * y - j * x ≠ 0 := by
    intro h0
    have heq : i * y = j * x := by linarith
    have hnat : p * y.natAbs = t * x.natAbs := by
      have := congrArg Int.natAbs heq
      rw [Int.natAbs_mul, Int.natAbs_mul] at this
      exact this
    have hY : p * y.natAbs ≤ p * t := Nat.mul_le_mul_left p hyb.le
    have hX : x.natAbs ≤ p := by
      have h1 : t * x.natAbs ≤ t * p := by
        rw [mul_comm t p]
        omega
      exact Nat.le_of_mul_le_mul_left h1 (by omega)
    have := hmin x y (by omega) (by omega) hxy0 hxyrel
    omega
  -- n divides i y - j x, because (iy - jx)(a + b) = (y - x)(ia + jb) + (i - j)(xa + yb)
  have hdvd : (n : ℤ) ∣ i * y - j * x := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hz : ((i * y - j * x : ℤ) : ZMod n) * (a + b) = 0 := by
      push_cast
      linear_combination ((y : ZMod n) - (x : ZMod n)) * hrel +
        ((i : ZMod n) - (j : ZMod n)) * hxyrel
    exact (IsUnit.mul_left_eq_zero hadd).mp hz
  obtain ⟨c, hc⟩ := hdvd
  -- |i y - j x| < 2n, so it equals +-n
  have hbound : (i * y - j * x).natAbs < 2 * n := by
    have h1 := Int.natAbs_sub_le (i * y) (j * x)
    have h1' : (i * y - j * x).natAbs ≤ p * y.natAbs + t * x.natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_mul] at h1
      exact h1
    have h2 : t * x.natAbs ≤ n := le_trans (Nat.mul_le_mul_left t hxb) (Nat.mul_div_le n t)
    have h3 : p * y.natAbs < t * t := Nat.mul_lt_mul'' hlt hyb
    omega
  have hc1 : c.natAbs = 1 := by
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hne (by rw [hc]; ring)
    have h1 : (i * y - j * x).natAbs = n * c.natAbs := by
      rw [hc, Int.natAbs_mul, Int.natAbs_natCast]
    have h2 : n * c.natAbs < n * 2 := by omega
    have h3 : c.natAbs < 2 := Nat.lt_of_mul_lt_mul_left h2
    have h4 : c.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hc0
    omega
  have hcpm : c = 1 ∨ c = -1 := by omega
  obtain ⟨x1, y1, hrel1, heq1⟩ : ∃ x1 y1 : ℤ, (x1 : ZMod n) * a + (y1 : ZMod n) * b = 0 ∧
      i * y1 - j * x1 = n := by
    rcases hcpm with rfl | rfl
    · exact ⟨x, y, hxyrel, by rw [hc]; ring⟩
    · refine ⟨-x, -y, ?_, ?_⟩
      · push_cast
        linear_combination -hxyrel
      · linear_combination -hc
  -- parity: exactly one of i, j is odd, and then x, y can be made odd
  have hnodd : Odd (n : ℤ) := (Int.odd_coe_nat n).mpr hodd
  obtain ⟨x2, y2, hrel2, heq2, hox2, hoy2⟩ : ∃ x2 y2 : ℤ,
      (x2 : ZMod n) * a + (y2 : ZMod n) * b = 0 ∧ i * y2 - j * x2 = n ∧ Odd x2 ∧ Odd y2 := by
    rcases hxor with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have hy1 : Odd y1 := by
        have h1 : Odd (i * y1 - j * x1) := by rw [heq1]; exact hnodd
        have h2 : Even (j * x1) := hj.mul_right x1
        rw [Int.odd_sub] at h1
        exact (Int.odd_mul.mp (h1.mpr h2)).2
      by_cases hx1 : Odd x1
      · exact ⟨x1, y1, hrel1, heq1, hx1, hy1⟩
      · have hx1e : Even x1 := Int.not_odd_iff_even.mp hx1
        refine ⟨x1 + i, y1 + j, ?_, ?_, ?_, ?_⟩
        · push_cast
          linear_combination hrel1 + hrel
        · linear_combination heq1
        · exact Even.add_odd hx1e hi
        · exact Odd.add_even hy1 hj
    · have hx1 : Odd x1 := by
        have h1 : Odd (i * y1 - j * x1) := by rw [heq1]; exact hnodd
        have h2 : Even (i * y1) := hi.mul_right y1
        rw [Int.odd_sub] at h1
        have hnot : ¬ Odd (i * y1) := Int.not_odd_iff_even.mpr h2
        have hjx : ¬ Even (j * x1) := fun h => hnot (h1.mpr h)
        exact (Int.odd_mul.mp (Int.not_even_iff_odd.mp hjx)).2
      by_cases hy1 : Odd y1
      · exact ⟨x1, y1, hrel1, heq1, hx1, hy1⟩
      · have hy1e : Even y1 := Int.not_odd_iff_even.mp hy1
        refine ⟨x1 + i, y1 + j, ?_, ?_, ?_, ?_⟩
        · push_cast
          linear_combination hrel1 + hrel
        · linear_combination heq1
        · exact Odd.add_even hx1 hi
        · exact Even.add_odd hy1e hj
  -- shift (x, y) by a multiple of 2(i, j) so that |y| <= t
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (y2 + 2 * m * j).natAbs ≤ t := by
    have hT : (0 : ℤ) < 2 * (t : ℤ) := by omega
    obtain ⟨r, hr⟩ : ∃ r : ℤ, r = (y2 + (t : ℤ)) % (2 * (t : ℤ)) := ⟨_, rfl⟩
    obtain ⟨q0, hq0⟩ : ∃ q0 : ℤ, q0 = (y2 + (t : ℤ)) / (2 * (t : ℤ)) := ⟨_, rfl⟩
    have hdiv := Int.emod_add_mul_ediv (y2 + (t : ℤ)) (2 * (t : ℤ))
    rw [← hr, ← hq0] at hdiv
    have hr0 : 0 ≤ r := by rw [hr]; exact Int.emod_nonneg _ hT.ne'
    have hr1 : r < 2 * (t : ℤ) := by rw [hr]; exact Int.emod_lt_of_pos _ hT
    have hjt : j = (t : ℤ) ∨ j = -(t : ℤ) := Int.natAbs_eq j
    rcases hjt with hj' | hj'
    · refine ⟨-q0, ?_⟩
      have hw : y2 + 2 * (-q0) * j = r - (t : ℤ) := by
        rw [hj']
        linear_combination -hdiv
      rw [hw]
      omega
    · refine ⟨q0, ?_⟩
      have hw : y2 + 2 * q0 * j = r - (t : ℤ) := by
        rw [hj']
        linear_combination -hdiv
      rw [hw]
      omega
  -- the final relation
  refine ⟨x2 + 2 * m * i, y2 + 2 * m * j, Odd.add_even hox2 ⟨m * i, by ring⟩,
    Odd.add_even hoy2 ⟨m * j, by ring⟩, ?_, ?_⟩
  · push_cast
    linear_combination hrel2 + 2 * (m : ZMod n) * hrel
  · have heq3 : i * (y2 + 2 * m * j) - j * (x2 + 2 * m * i) = n := by
      linear_combination heq2
    have e1 : j * (x2 + 2 * m * i) = i * (y2 + 2 * m * j) - n := by
      linear_combination -heq3
    have hX : t * (x2 + 2 * m * i).natAbs ≤ p * (y2 + 2 * m * j).natAbs + n := by
      have h1 : (j * (x2 + 2 * m * i)).natAbs = (i * (y2 + 2 * m * j) - n).natAbs := by
        rw [e1]
      rw [Int.natAbs_mul, ← ht] at h1
      have h2 := Int.natAbs_sub_le (i * (y2 + 2 * m * j)) (n : ℤ)
      rw [Int.natAbs_mul, Int.natAbs_natCast, ← hp] at h2
      omega
    exact frShortArith hn57 ht3 hts2 hlt hm hX

/-! ### The case `|j| = 2` -/

/-- If `a = c b` with `c = +-2` and `b` a unit, the circulant is isomorphic to `C_n(1,2)`. -/
theorem frIso12_of_mul {n : ℕ} (a b c : ZMod n) (hc : c = 2 ∨ c = -2) (ha : a = c * b)
    (hbU : IsUnit b) :
    Nonempty (SimpleGraph.circulantGraph ({a, b} : Set (ZMod n)) ≃g
      SimpleGraph.circulantGraph ({1, 2} : Set (ZMod n))) := by
  obtain ⟨v, hv⟩ := hbU
  have hub : ((v⁻¹ : (ZMod n)ˣ) : ZMod n) * b = 1 := by
    rw [← hv]
    exact Units.inv_mul v
  have hua : ((v⁻¹ : (ZMod n)ˣ) : ZMod n) * a = c := by
    rw [ha]
    linear_combination c * hub
  rcases hc with rfl | rfl
  · exact frIso_gen a b ((v⁻¹ : (ZMod n)ˣ) : ZMod n) 1 2 (v⁻¹).isUnit
      (Or.inr ⟨Or.inl hua, Or.inl hub⟩)
  · exact frIso_gen a b ((v⁻¹ : (ZMod n)ˣ) : ZMod n) 1 2 (v⁻¹).isUnit
      (Or.inr ⟨Or.inr hua, Or.inl hub⟩)

/-! ### The main case `|i| < |j|` -/

theorem frG1 {n : ℕ} [NeZero n] (hn57 : 57 ≤ n) (hodd : Odd n) (a b : ZMod n) (hb : b ≠ 0)
    (hadd : IsUnit (a + b)) (hsub : IsUnit (a - b)) (s : ℕ) (hs1 : s * s ≤ n)
    (i j : ℤ) (hlt : i.natAbs < j.natAbs) (hts : j.natAbs ≤ s)
    (hrel : (i : ZMod n) * a + (j : ZMod n) * b = 0) (hpar : ¬ (Even i ∧ Even j))
    (hmin : ∀ x y : ℤ, x.natAbs ≤ s → y.natAbs ≤ s → (x ≠ 0 ∨ y ≠ 0) →
      (x : ZMod n) * a + (y : ZMod n) * b = 0 → i.natAbs + j.natAbs ≤ x.natAbs + y.natAbs) :
    (∃ x y : ℤ, Odd x ∧ Odd y ∧ (x : ZMod n) * a + (y : ZMod n) * b = 0 ∧
      4 * min x.natAbs y.natAbs + 2 * max x.natAbs y.natAbs - 2 ≤ n) ∨
    Nonempty (SimpleGraph.circulantGraph ({a, b} : Set (ZMod n)) ≃g
      SimpleGraph.circulantGraph ({1, 2} : Set (ZMod n))) := by
  by_cases hA : Odd i ∧ Odd j
  · left
    refine ⟨i, j, hA.1, hA.2, hrel, ?_⟩
    have hpo : Odd i.natAbs := Int.natAbs_odd.mpr hA.1
    have hto : Odd j.natAbs := Int.natAbs_odd.mpr hA.2
    rw [Nat.odd_iff] at hpo hto
    have hgap : i.natAbs + 2 ≤ j.natAbs := by omega
    have hsq : j.natAbs * j.natAbs ≤ n := le_trans (Nat.mul_le_mul hts hts) hs1
    have key : ∀ t : ℕ, 6 * t ≤ t * t + 10 := by
      intro t
      rcases Nat.lt_or_ge t 6 with h | h
      · interval_cases t <;> omega
      · nlinarith
    have h6 := key j.natAbs
    rw [min_eq_left (by omega), max_eq_right (by omega)]
    omega
  have hxor : (Odd i ∧ Even j) ∨ (Even i ∧ Odd j) := by
    rcases Int.even_or_odd i with hi | hi <;> rcases Int.even_or_odd j with hj | hj
    · exact absurd ⟨hi, hj⟩ hpar
    · exact Or.inr ⟨hi, hj⟩
    · exact Or.inl ⟨hi, hj⟩
    · exact absurd ⟨hi, hj⟩ hA
  rcases Nat.lt_or_ge j.natAbs 3 with ht3 | ht3
  · rcases Nat.lt_or_ge j.natAbs 2 with ht2 | ht2
    · -- |j| = 1 forces i = 0 and j b = 0, so b = 0
      exfalso
      have hj1 : j.natAbs = 1 := by omega
      have hi0 : i = 0 := Int.natAbs_eq_zero.mp (by omega)
      subst hi0
      have hjb : (j : ZMod n) * b = 0 := by simpa using hrel
      rcases Int.natAbs_eq j with h | h
      · rw [hj1] at h
        rw [h] at hjb
        simp at hjb
        exact hb hjb
      · rw [hj1] at h
        rw [h] at hjb
        simp at hjb
        exact hb hjb
    · -- |j| = 2: then |i| = 1 and a = +-2 b
      right
      have hj2 : j.natAbs = 2 := by omega
      have hi1 : i.natAbs = 1 := by
        rcases Nat.eq_zero_or_pos i.natAbs with h0 | h0
        · exfalso
          apply hpar
          refine ⟨?_, ?_⟩
          · exact Int.natAbs_even.mp (by rw [h0]; exact ⟨0, by ring⟩)
          · exact Int.natAbs_even.mp (by rw [hj2]; exact ⟨1, by ring⟩)
        · omega
      have hi' : i = 1 ∨ i = -1 := by omega
      have hj' : j = 2 ∨ j = -2 := by omega
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
      · have hr : a = -2 * b := by
          push_cast at hrel
          linear_combination hrel
        have hbU : IsUnit b := by
          have e : a + b = -b := by rw [hr]; ring
          rw [e] at hadd
          simpa using hadd.neg
        exact frIso12_of_mul a b (-2) (Or.inr rfl) hr hbU
      · have hr : a = 2 * b := by
          push_cast at hrel
          linear_combination hrel
        have hbU : IsUnit b := by
          have e : a - b = b := by rw [hr]; ring
          rw [e] at hsub
          exact hsub
        exact frIso12_of_mul a b 2 (Or.inl rfl) hr hbU
      · have hr : a = 2 * b := by
          push_cast at hrel
          linear_combination -hrel
        have hbU : IsUnit b := by
          have e : a - b = b := by rw [hr]; ring
          rw [e] at hsub
          exact hsub
        exact frIso12_of_mul a b 2 (Or.inl rfl) hr hbU
      · have hr : a = -2 * b := by
          push_cast at hrel
          linear_combination -hrel
        have hbU : IsUnit b := by
          have e : a + b = -b := by rw [hr]; ring
          rw [e] at hadd
          simpa using hadd.neg
        exact frIso12_of_mul a b (-2) (Or.inr rfl) hr hbU
  · left
    exact frCaseC hn57 hodd a b hadd i j s hs1 ht3 hts hlt hrel hxor hmin

/-- The case `n >= 57`: a short odd relation, or an isomorphism to `C_n(1,2)`. -/
theorem frBig {n : ℕ} [NeZero n] (hn57 : 57 ≤ n) (hodd : Odd n) (a b : ZMod n) (ha : a ≠ 0)
    (hb : b ≠ 0) (hadd : IsUnit (a + b)) (hsub : IsUnit (a - b)) :
    (∃ i j : ℤ, Odd i ∧ Odd j ∧ (i : ZMod n) * a + (j : ZMod n) * b = 0 ∧
        4 * min i.natAbs j.natAbs + 2 * max i.natAbs j.natAbs - 2 ≤ n) ∨
      Nonempty (SimpleGraph.circulantGraph ({a, b} : Set (ZMod n)) ≃g
        SimpleGraph.circulantGraph ({1, 2} : Set (ZMod n))) := by
  obtain ⟨s, hs⟩ : ∃ s, s = Nat.sqrt n := ⟨_, rfl⟩
  have hs1 : s * s ≤ n := hs ▸ Nat.sqrt_le n
  have hs2 : n < (s + 1) * (s + 1) := hs ▸ Nat.lt_succ_sqrt n
  have hsn : s < n := by nlinarith
  obtain ⟨i, j, hi, hj, hnz, hrel, hmin⟩ := frMinRel a b s hs2
  -- the minimal relation is not formed of two even entries
  have hpar : ¬ (Even i ∧ Even j) := by
    rintro ⟨⟨i', hi'⟩, ⟨j', hj'⟩⟩
    have h2 : (2 : ZMod n) * ((i' : ZMod n) * a + (j' : ZMod n) * b) = 0 := by
      have h0 : (i : ZMod n) * a + (j : ZMod n) * b = 0 := hrel
      rw [hi', hj'] at h0
      push_cast at h0
      linear_combination h0
    have hrel' := (IsUnit.mul_right_eq_zero (frTwoUnit hodd)).mp h2
    have hmin' := hmin i' j' (by omega) (by omega) (by omega) hrel'
    omega
  -- i and j have different absolute values
  have hne : i.natAbs ≠ j.natAbs := by
    intro heq
    rcases Int.natAbs_eq_natAbs_iff.mp heq with h | h
    · have h0 : (j : ZMod n) * (a + b) = 0 := by
        rw [h] at hrel
        linear_combination hrel
      have hj0 : (j : ZMod n) = 0 := (IsUnit.mul_left_eq_zero hadd).mp h0
      have := frIntZero j hj0 (by omega)
      rcases hnz with h1 | h1
      · exact h1 (by omega)
      · exact h1 this
    · have hi' : (i : ZMod n) = -(j : ZMod n) := by
        rw [h]
        push_cast
        ring
      have h0 : (j : ZMod n) * (a - b) = 0 := by
        rw [hi'] at hrel
        linear_combination -hrel
      have hj0 : (j : ZMod n) = 0 := (IsUnit.mul_left_eq_zero hsub).mp h0
      have := frIntZero j hj0 (by omega)
      rcases hnz with h1 | h1
      · exact h1 (by omega)
      · exact h1 this
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact frG1 hn57 hodd a b hb hadd hsub s hs1 i j hlt hj hrel hpar hmin
  · -- |j| < |i|: apply the same argument with the roles of a and b exchanged
    have hrel' : (j : ZMod n) * b + (i : ZMod n) * a = 0 := by
      linear_combination hrel
    have hmin' : ∀ x y : ℤ, x.natAbs ≤ s → y.natAbs ≤ s → (x ≠ 0 ∨ y ≠ 0) →
        (x : ZMod n) * b + (y : ZMod n) * a = 0 →
        j.natAbs + i.natAbs ≤ x.natAbs + y.natAbs := by
      intro x y hx hy hxy hr
      have := hmin y x hy hx (Or.comm.mp hxy)
        (by linear_combination hr)
      omega
    have key := frG1 hn57 hodd b a ha (by rw [add_comm]; exact hadd)
      (by rw [← neg_sub]; exact hsub.neg) s hs1 j i hlt hi hrel' (fun h => hpar ⟨h.2, h.1⟩) hmin'
    rcases key with ⟨x, y, hx, hy, hr, hsh⟩ | ⟨e⟩
    · left
      refine ⟨y, x, hy, hx, by linear_combination hr, ?_⟩
      rw [min_comm, max_comm]
      exact hsh
    · right
      rw [Set.pair_comm a b]
      exact e

/-- Two steps of an odd circulant, with `a + b` and `a - b` invertible, admit a short odd relation
unless the circulant is isomorphic to `C_n(1,2)`, `C_15(3,5)`, `C_17(3,5)` or `C_21(3,7)`. -/
theorem exists_short_odd_relation_or_exceptional {n : ℕ} (hn : Odd n) (h7 : 7 ≤ n)
    (a b : ZMod n) (ha : a ≠ 0) (hb : b ≠ 0) (hadd : IsUnit (a + b)) (hsub : IsUnit (a - b)) :
    (∃ i j : ℤ, Odd i ∧ Odd j ∧ (i : ZMod n) * a + (j : ZMod n) * b = 0 ∧
        4 * min i.natAbs j.natAbs + 2 * max i.natAbs j.natAbs - 2 ≤ n) ∨
      Nonempty (SimpleGraph.circulantGraph ({a, b} : Set (ZMod n)) ≃g
        SimpleGraph.circulantGraph ({1, 2} : Set (ZMod n))) ∨
      ((n = 15 ∨ n = 17) ∧ Nonempty (SimpleGraph.circulantGraph ({a, b} : Set (ZMod n)) ≃g
        SimpleGraph.circulantGraph ({3, 5} : Set (ZMod n)))) ∨
      (n = 21 ∧ Nonempty (SimpleGraph.circulantGraph ({a, b} : Set (ZMod n)) ≃g
        SimpleGraph.circulantGraph ({3, 7} : Set (ZMod n)))) := by
  have : NeZero n := ⟨(Odd.pos hn).ne'⟩
  by_cases hbig : 57 ≤ n
  · rcases frBig hbig hn a b ha hb hadd hsub with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have hn55 : n ≤ 55 := by
      obtain ⟨m, hm⟩ := hn
      omega
    exact frCheck_sound (frCheck_odd n hn h7 hn55) a b ha hb hadd hsub

end MECD.CirculantOdd
