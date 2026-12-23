module

public import MECD.CirculantOddRelation
public import Mathlib.Tactic.IntervalCases

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Finite check for `lem:finding-relation` (odd `7 <= n <= 55`)

For odd `n` with `7 <= n <= 55`, every pair of steps `a, b` (with `a, b` nonzero and `a + b`,
`a - b` units) has a short odd relation, or the circulant is isomorphic to one of the exceptional
graphs `C_n(1,2)`, `C_15(3,5)`, `C_17(3,5)`, `C_21(3,7)`.

The check is a Boolean function on natural numbers below `n`, evaluated by the kernel with
`decide +kernel` (no `native_decide`). Soundness is proved below: a passing check gives the
statement for all `a, b : ZMod n`.
-/

namespace MECD.CirculantOdd

/-- Candidate pairs `(p, q)`: both odd, `p <= q`, `4p + 2q <= n + 2` (i.e. `4p + 2q - 2 <= n`). -/
def frCands (n : ℕ) : List (ℕ × ℕ) :=
  (List.range (n + 1)).flatMap fun p =>
    ((List.range (n + 1)).filter fun q =>
      p % 2 == 1 && q % 2 == 1 && decide (p ≤ q) && decide (4 * p + 2 * q ≤ n + 2)).map
      fun q => (p, q)

/-- The four relation shapes `p a = -q b`, `p a = q b`, `q a = -p b`, `q a = p b` modulo `n`. -/
def frRelHit (n a b p q : ℕ) : Bool :=
  ((p * a + q * b) % n == 0) || ((p * a) % n == (q * b) % n) ||
    ((q * a + p * b) % n == 0) || ((q * a) % n == (p * b) % n)

/-- `x = y` or `x = -y` modulo `n`. -/
def frPmEq (n x y : ℕ) : Bool := (x % n == y % n) || ((x + y) % n == 0)

/-- A unit test for a natural number modulo `n`. -/
def frUnit (n x : ℕ) : Bool := Nat.gcd x n == 1

/-- Some unit `k` modulo `n` sends the steps `a, b` to `+-s, +-t` (in either order). -/
def frIsoHit (n a b s t : ℕ) : Bool :=
  (List.range n).any fun k =>
    Nat.gcd k n == 1 &&
      ((frPmEq n (k * a) s && frPmEq n (k * b) t) || (frPmEq n (k * a) t && frPmEq n (k * b) s))

/-- The exceptional targets `C_n(1,2)` (all `n`), `C_15(3,5)`, `C_17(3,5)`, `C_21(3,7)`. -/
def frExcHit (n a b : ℕ) : Bool :=
  frIsoHit n a b 1 2 || ((n == 15 || n == 17) && frIsoHit n a b 3 5) ||
    (n == 21 && frIsoHit n a b 3 7)

/-- One pair of residues `a, b < n`: degenerate, or a short relation, or an exceptional
isomorphism. -/
def frPairOK (n : ℕ) (cs : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  a == 0 || b == 0 || !frUnit n (a + b) || !frUnit n (a + n - b) ||
    cs.any (fun pq => frRelHit n a b pq.1 pq.2) || frExcHit n a b

/-- All residue pairs, with the candidate list passed in once. -/
def frCheckWith (n : ℕ) (cs : List (ℕ × ℕ)) : Bool :=
  (List.range n).all fun a => (List.range n).all fun b => frPairOK n cs a b

/-- The finite check for modulus `n`. -/
def frCheck (n : ℕ) : Bool := frCheckWith n (frCands n)

/-! ### Soundness -/

theorem frCands_spec {n p q : ℕ} (h : (p, q) ∈ frCands n) :
    p % 2 = 1 ∧ q % 2 = 1 ∧ p ≤ q ∧ 4 * p + 2 * q ≤ n + 2 := by
  unfold frCands at h
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨p', -, q', ⟨-, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩, hp, hq⟩ := h
  subst hp hq
  exact ⟨h1, h2, h3, h4⟩

theorem frRel_sound {n : ℕ} [NeZero n] (a b : ZMod n) {p q : ℕ}
    (h : frRelHit n a.val b.val p q = true) :
    ∃ i j : ℤ, (i.natAbs = p ∧ j.natAbs = q ∨ i.natAbs = q ∧ j.natAbs = p) ∧
      (i : ZMod n) * a + (j : ZMod n) * b = 0 := by
  have hA : ((a.val : ℕ) : ZMod n) = a := ZMod.natCast_zmod_val a
  have hB : ((b.val : ℕ) : ZMod n) = b := ZMod.natCast_zmod_val b
  simp only [frRelHit, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((h1 | h2) | h3) | h4
  · refine ⟨(p : ℤ), (q : ℤ), Or.inl ⟨by simp, by simp⟩, ?_⟩
    have h0 : ((p * a.val + q * b.val : ℕ) : ZMod n) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h1)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hA, hB] at h0
    push_cast
    exact h0
  · refine ⟨(p : ℤ), -(q : ℤ), Or.inl ⟨by simp, by simp⟩, ?_⟩
    have h0 : ((p * a.val : ℕ) : ZMod n) = ((q * b.val : ℕ) : ZMod n) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h2
    rw [Nat.cast_mul, Nat.cast_mul, hA, hB] at h0
    push_cast
    linear_combination h0
  · refine ⟨(q : ℤ), (p : ℤ), Or.inr ⟨by simp, by simp⟩, ?_⟩
    have h0 : ((q * a.val + p * b.val : ℕ) : ZMod n) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h3)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hA, hB] at h0
    push_cast
    exact h0
  · refine ⟨(q : ℤ), -(p : ℤ), Or.inr ⟨by simp, by simp⟩, ?_⟩
    have h0 : ((q * a.val : ℕ) : ZMod n) = ((p * b.val : ℕ) : ZMod n) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h4
    rw [Nat.cast_mul, Nat.cast_mul, hA, hB] at h0
    push_cast
    linear_combination h0

theorem frPm_sound {n : ℕ} {x y : ℕ} (h : frPmEq n x y = true) :
    (x : ZMod n) = (y : ZMod n) ∨ (x : ZMod n) = -(y : ZMod n) := by
  simp only [frPmEq, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · left
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h
  · right
    have h0 : ((x + y : ℕ) : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h)
    rw [Nat.cast_add] at h0
    exact eq_neg_of_add_eq_zero_left h0

theorem frPm_zmod {n : ℕ} [NeZero n] (a : ZMod n) {k y : ℕ}
    (h : frPmEq n (k * a.val) y = true) :
    (k : ZMod n) * a = (y : ZMod n) ∨ (k : ZMod n) * a = -(y : ZMod n) := by
  have := frPm_sound h
  rwa [Nat.cast_mul, ZMod.natCast_zmod_val] at this

theorem frIso_sound {n : ℕ} [NeZero n] (a b : ZMod n) {s t : ℕ}
    (h : frIsoHit n a.val b.val s t = true) :
    ∃ u : ZMod n, IsUnit u ∧
      ((u * a = (s : ZMod n) ∨ u * a = -(s : ZMod n)) ∧
          (u * b = (t : ZMod n) ∨ u * b = -(t : ZMod n)) ∨
        (u * a = (t : ZMod n) ∨ u * a = -(t : ZMod n)) ∧
          (u * b = (s : ZMod n) ∨ u * b = -(s : ZMod n))) := by
  simp only [frIsoHit, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨k, -, ⟨hgcd, h⟩⟩ := h
  have hcop : Nat.Coprime k n := by
    simpa [Nat.Coprime] using hgcd
  refine ⟨(k : ZMod n), (ZMod.isUnit_iff_coprime k n).mpr hcop, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨frPm_zmod a h1, frPm_zmod b h2⟩
  · exact Or.inr ⟨frPm_zmod a h1, frPm_zmod b h2⟩

/-- Scaling by a unit: the circulants of `{a, b}` and `{u a, u b}` are isomorphic. -/
theorem frScale_iso {n : ℕ} (a b u : ZMod n) (hu : IsUnit u) :
    Nonempty (SimpleGraph.circulantGraph ({a, b} : Set (ZMod n)) ≃g
      SimpleGraph.circulantGraph ({u * a, u * b} : Set (ZMod n))) := by
  have hinj : ∀ x y : ZMod n, u * x = u * y ↔ x = y := fun x y => hu.mul_right_inj
  obtain ⟨w, hw⟩ := hu
  let e : ZMod n ≃ ZMod n :=
    { toFun := fun x => u * x
      invFun := fun y => ((w⁻¹ : (ZMod n)ˣ) : ZMod n) * y
      left_inv := fun x => by
        dsimp only
        rw [← hw, ← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun y => by
        dsimp only
        rw [← hw, ← mul_assoc, Units.mul_inv, one_mul] }
  have hmem : ∀ d : ZMod n, u * d ∈ ({u * a, u * b} : Set (ZMod n)) ↔
      d ∈ ({a, b} : Set (ZMod n)) := by
    intro d
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl ((hinj d a).mp h)
      · exact Or.inr ((hinj d b).mp h)
    · rintro (h | h)
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h])
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro x y
  show (SimpleGraph.circulantGraph ({u * a, u * b} : Set (ZMod n))).Adj (u * x) (u * y) ↔
    (SimpleGraph.circulantGraph ({a, b} : Set (ZMod n))).Adj x y
  rw [oddRel_circ_adj, oddRel_circ_adj]
  have hne : u * x ≠ u * y ↔ x ≠ y := (hinj x y).not
  rw [hne, ← mul_sub, ← mul_sub, hmem, hmem]

/-- Exceptional isomorphism from a unit that maps `{a, b}` to `{+-s, +-t}`. -/
theorem frIso_gen {n : ℕ} (a b u s t : ZMod n) (hu : IsUnit u)
    (h : (u * a = s ∨ u * a = -s) ∧ (u * b = t ∨ u * b = -t) ∨
      (u * a = t ∨ u * a = -t) ∧ (u * b = s ∨ u * b = -s)) :
    Nonempty (SimpleGraph.circulantGraph ({a, b} : Set (ZMod n)) ≃g
      SimpleGraph.circulantGraph ({s, t} : Set (ZMod n))) := by
  have hE : SimpleGraph.circulantGraph ({u * a, u * b} : Set (ZMod n)) =
      SimpleGraph.circulantGraph ({s, t} : Set (ZMod n)) := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (oddRel_graph_sign h1 h2).symm
    · have h3 := oddRel_graph_sign h1 h2
      rw [Set.pair_comm t s] at h3
      exact h3.symm
  rw [← hE]
  exact frScale_iso a b u hu

theorem frPairOK_sound {n : ℕ} [NeZero n] (a b : ZMod n) (ha : a ≠ 0) (hb : b ≠ 0)
    (hadd : IsUnit (a + b)) (hsub : IsUnit (a - b))
    (h : frPairOK n (frCands n) a.val b.val = true) :
    (∃ i j : ℤ, Odd i ∧ Odd j ∧ (i : ZMod n) * a + (j : ZMod n) * b = 0 ∧
        4 * min i.natAbs j.natAbs + 2 * max i.natAbs j.natAbs - 2 ≤ n) ∨
      Nonempty (SimpleGraph.circulantGraph ({a, b} : Set (ZMod n)) ≃g
        SimpleGraph.circulantGraph ({1, 2} : Set (ZMod n))) ∨
      ((n = 15 ∨ n = 17) ∧ Nonempty (SimpleGraph.circulantGraph ({a, b} : Set (ZMod n)) ≃g
        SimpleGraph.circulantGraph ({3, 5} : Set (ZMod n)))) ∨
      (n = 21 ∧ Nonempty (SimpleGraph.circulantGraph ({a, b} : Set (ZMod n)) ≃g
        SimpleGraph.circulantGraph ({3, 7} : Set (ZMod n)))) := by
  have hA0 : a.val ≠ 0 := fun h0 => ha ((ZMod.val_eq_zero a).mp h0)
  have hB0 : b.val ≠ 0 := fun h0 => hb ((ZMod.val_eq_zero b).mp h0)
  have hU1 : frUnit n (a.val + b.val) = true := by
    have hc : IsUnit ((a.val + b.val : ℕ) : ZMod n) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact hadd
    have hcop : Nat.Coprime (a.val + b.val) n := (ZMod.isUnit_iff_coprime _ _).mp hc
    simp only [frUnit, beq_iff_eq]
    exact hcop
  have hU2 : frUnit n (a.val + n - b.val) = true := by
    have hle : b.val ≤ a.val + n := by have := ZMod.val_lt b; omega
    have hc : IsUnit ((a.val + n - b.val : ℕ) : ZMod n) := by
      rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val]
      exact hsub
    have hcop : Nat.Coprime (a.val + n - b.val) n := (ZMod.isUnit_iff_coprime _ _).mp hc
    simp only [frUnit, beq_iff_eq]
    exact hcop
  simp only [frPairOK, hA0, hB0, hU1, hU2, beq_iff_eq, Bool.not_true,
    Bool.or_eq_true, List.any_eq_true, false_or, or_false, Bool.false_eq_true] at h
  rcases h with hrel | hexc
  · obtain ⟨⟨p, q⟩, hpq, hr⟩ := hrel
    obtain ⟨hp1, hq1, hpq3, hpq4⟩ := frCands_spec hpq
    obtain ⟨i, j, hnat, hrel'⟩ := frRel_sound a b hr
    have hpo : Odd p := Nat.odd_iff.mpr hp1
    have hqo : Odd q := Nat.odd_iff.mpr hq1
    have hoddij : Odd i ∧ Odd j := by
      rcases hnat with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨Int.natAbs_odd.mp (by rw [h1]; exact hpo), Int.natAbs_odd.mp (by rw [h2]; exact hqo)⟩
      · exact ⟨Int.natAbs_odd.mp (by rw [h1]; exact hqo), Int.natAbs_odd.mp (by rw [h2]; exact hpo)⟩
    refine Or.inl ⟨i, j, hoddij.1, hoddij.2, hrel', ?_⟩
    rcases hnat with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [h1, h2] <;> omega
  · unfold frExcHit at hexc
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hexc
    rcases hexc with (h12 | ⟨h15, h35⟩) | ⟨h21, h37⟩
    · obtain ⟨u, hu, hcase⟩ := frIso_sound a b h12
      have key := frIso_gen a b u ((1 : ℕ) : ZMod n) ((2 : ℕ) : ZMod n) hu hcase
      simp only [Nat.cast_one, Nat.cast_ofNat] at key
      exact Or.inr (Or.inl key)
    · obtain ⟨u, hu, hcase⟩ := frIso_sound a b h35
      have key := frIso_gen a b u ((3 : ℕ) : ZMod n) ((5 : ℕ) : ZMod n) hu hcase
      simp only [Nat.cast_ofNat] at key
      exact Or.inr (Or.inr (Or.inl ⟨h15, key⟩))
    · obtain ⟨u, hu, hcase⟩ := frIso_sound a b h37
      have key := frIso_gen a b u ((3 : ℕ) : ZMod n) ((7 : ℕ) : ZMod n) hu hcase
      simp only [Nat.cast_ofNat] at key
      exact Or.inr (Or.inr (Or.inr ⟨h21, key⟩))

/-- Soundness of the finite check for one modulus. -/
theorem frCheck_sound {n : ℕ} [NeZero n] (h : frCheck n = true) (a b : ZMod n) (ha : a ≠ 0)
    (hb : b ≠ 0) (hadd : IsUnit (a + b)) (hsub : IsUnit (a - b)) :
    (∃ i j : ℤ, Odd i ∧ Odd j ∧ (i : ZMod n) * a + (j : ZMod n) * b = 0 ∧
        4 * min i.natAbs j.natAbs + 2 * max i.natAbs j.natAbs - 2 ≤ n) ∨
      Nonempty (SimpleGraph.circulantGraph ({a, b} : Set (ZMod n)) ≃g
        SimpleGraph.circulantGraph ({1, 2} : Set (ZMod n))) ∨
      ((n = 15 ∨ n = 17) ∧ Nonempty (SimpleGraph.circulantGraph ({a, b} : Set (ZMod n)) ≃g
        SimpleGraph.circulantGraph ({3, 5} : Set (ZMod n)))) ∨
      (n = 21 ∧ Nonempty (SimpleGraph.circulantGraph ({a, b} : Set (ZMod n)) ≃g
        SimpleGraph.circulantGraph ({3, 7} : Set (ZMod n)))) := by
  unfold frCheck frCheckWith at h
  rw [List.all_eq_true] at h
  have h2 := h a.val (List.mem_range.mpr (ZMod.val_lt a))
  rw [List.all_eq_true] at h2
  exact frPairOK_sound a b ha hb hadd hsub (h2 b.val (List.mem_range.mpr (ZMod.val_lt b)))

/-! ### The kernel checks, one lemma per modulus -/

theorem frCheck_n07 : frCheck 7 = true := by
  decide +kernel

theorem frCheck_n09 : frCheck 9 = true := by
  decide +kernel

theorem frCheck_n11 : frCheck 11 = true := by
  decide +kernel

theorem frCheck_n13 : frCheck 13 = true := by
  decide +kernel

theorem frCheck_n15 : frCheck 15 = true := by
  decide +kernel

theorem frCheck_n17 : frCheck 17 = true := by
  decide +kernel

theorem frCheck_n19 : frCheck 19 = true := by
  decide +kernel

theorem frCheck_n21 : frCheck 21 = true := by
  decide +kernel

theorem frCheck_n23 : frCheck 23 = true := by
  decide +kernel

theorem frCheck_n25 : frCheck 25 = true := by
  decide +kernel

theorem frCheck_n27 : frCheck 27 = true := by
  decide +kernel

theorem frCheck_n29 : frCheck 29 = true := by
  decide +kernel

theorem frCheck_n31 : frCheck 31 = true := by
  decide +kernel

theorem frCheck_n33 : frCheck 33 = true := by
  decide +kernel

theorem frCheck_n35 : frCheck 35 = true := by
  decide +kernel

theorem frCheck_n37 : frCheck 37 = true := by
  decide +kernel

theorem frCheck_n39 : frCheck 39 = true := by
  decide +kernel

theorem frCheck_n41 : frCheck 41 = true := by
  decide +kernel

theorem frCheck_n43 : frCheck 43 = true := by
  decide +kernel

theorem frCheck_n45 : frCheck 45 = true := by
  decide +kernel

theorem frCheck_n47 : frCheck 47 = true := by
  decide +kernel

theorem frCheck_n49 : frCheck 49 = true := by
  decide +kernel

theorem frCheck_n51 : frCheck 51 = true := by
  decide +kernel

theorem frCheck_n53 : frCheck 53 = true := by
  decide +kernel

theorem frCheck_n55 : frCheck 55 = true := by
  decide +kernel


/-- Every odd modulus in `[7, 55]` passes the finite check. -/
theorem frCheck_odd (n : ℕ) (hn : Odd n) (h7 : 7 ≤ n) (h55 : n ≤ 55) : frCheck n = true := by
  obtain ⟨m, rfl⟩ := hn
  have h3 : 3 ≤ m := by omega
  have h27 : m ≤ 27 := by omega
  interval_cases m
  · exact frCheck_n07
  · exact frCheck_n09
  · exact frCheck_n11
  · exact frCheck_n13
  · exact frCheck_n15
  · exact frCheck_n17
  · exact frCheck_n19
  · exact frCheck_n21
  · exact frCheck_n23
  · exact frCheck_n25
  · exact frCheck_n27
  · exact frCheck_n29
  · exact frCheck_n31
  · exact frCheck_n33
  · exact frCheck_n35
  · exact frCheck_n37
  · exact frCheck_n39
  · exact frCheck_n41
  · exact frCheck_n43
  · exact frCheck_n45
  · exact frCheck_n47
  · exact frCheck_n49
  · exact frCheck_n51
  · exact frCheck_n53
  · exact frCheck_n55

end MECD.CirculantOdd
