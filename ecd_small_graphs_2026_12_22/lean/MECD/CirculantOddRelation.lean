module

public import MECD.CirculantInterval
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Tauto

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Short odd relations (`lem:odd-relation`)

The paper takes the circulant simple and 4-regular; this follows from the other hypotheses and is
not assumed. Connectivity follows from the invertibility of `a + b`.
-/

namespace MECD.CirculantOdd

open Graph

section Helpers

variable {X : Type*} [AddCommGroup X]

theorem oddRel_circ_adj (S : Set X) (x y : X) :
    (SimpleGraph.circulantGraph S).Adj x y ↔ x ≠ y ∧ (x - y ∈ S ∨ y - x ∈ S) := by
  simp only [SimpleGraph.circulantGraph, SimpleGraph.fromRel_adj]

theorem oddRel_circ_eq {S T : Set X}
    (h : ∀ d : X, (d ∈ S ∨ -d ∈ S) ↔ (d ∈ T ∨ -d ∈ T)) :
    SimpleGraph.circulantGraph S = SimpleGraph.circulantGraph T := by
  ext x y
  rw [oddRel_circ_adj, oddRel_circ_adj]
  have h1 := h (x - y)
  rw [neg_sub] at h1
  exact and_congr Iff.rfl h1

theorem oddRel_graph_neg_right {x y : X} :
    SimpleGraph.circulantGraph ({x, y} : Set X) = SimpleGraph.circulantGraph ({x, -y} : Set X) := by
  apply oddRel_circ_eq
  intro d
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, neg_eq_iff_eq_neg, neg_neg]
  tauto

theorem oddRel_graph_swap {x y : X} :
    SimpleGraph.circulantGraph ({x, y} : Set X) = SimpleGraph.circulantGraph ({y, x} : Set X) := by
  rw [Set.pair_comm]

theorem oddRel_graph_neg_left {x y : X} :
    SimpleGraph.circulantGraph ({x, y} : Set X) = SimpleGraph.circulantGraph ({-x, y} : Set X) := by
  calc SimpleGraph.circulantGraph ({x, y} : Set X) = SimpleGraph.circulantGraph ({y, x} : Set X) :=
        oddRel_graph_swap
    _ = SimpleGraph.circulantGraph ({y, -x} : Set X) := oddRel_graph_neg_right
    _ = SimpleGraph.circulantGraph ({-x, y} : Set X) := by rw [Set.pair_comm]

theorem oddRel_graph_swap_neg {x y : X} :
    SimpleGraph.circulantGraph ({x, y} : Set X) = SimpleGraph.circulantGraph ({-y, x} : Set X) := by
  calc SimpleGraph.circulantGraph ({x, y} : Set X) = SimpleGraph.circulantGraph ({y, x} : Set X) :=
        oddRel_graph_swap
    _ = SimpleGraph.circulantGraph ({-y, x} : Set X) := oddRel_graph_neg_left

theorem oddRel_graph_neg_both {x y : X} :
    SimpleGraph.circulantGraph ({x, y} : Set X) = SimpleGraph.circulantGraph ({-x, -y} : Set X) :=
  oddRel_graph_neg_left.trans oddRel_graph_neg_right

theorem oddRel_graph_sign {x y ex ey : X} (hex : ex = x ∨ ex = -x) (hey : ey = y ∨ ey = -y) :
    SimpleGraph.circulantGraph ({x, y} : Set X) = SimpleGraph.circulantGraph ({ex, ey} : Set X) := by
  rcases hex with h1 | h1 <;> rcases hey with h2 | h2
  · rw [h1, h2]
  · rw [h1, h2]; exact oddRel_graph_neg_right
  · rw [h1, h2]; exact oddRel_graph_neg_left
  · rw [h1, h2]; exact oddRel_graph_neg_both

theorem oddRel_label_of_adj {s t v w : X}
    (h : (SimpleGraph.circulantGraph ({s, t} : Set X)).Adj v w) :
    ∃ l : X, (l = s ∨ l = -s ∨ l = t ∨ l = -t) ∧ w = v + l := by
  rw [oddRel_circ_adj] at h
  obtain ⟨-, h⟩ := h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with (h | h) | (h | h)
  · exact ⟨-s, Or.inr (Or.inl rfl), by rw [← h]; abel⟩
  · exact ⟨-t, Or.inr (Or.inr (Or.inr rfl)), by rw [← h]; abel⟩
  · exact ⟨s, Or.inl rfl, by rw [← h]; abel⟩
  · exact ⟨t, Or.inr (Or.inr (Or.inl rfl)), by rw [← h]; abel⟩

theorem oddRel_adj_of_label {s t l v : X} (hl : l = s ∨ l = -s ∨ l = t ∨ l = -t)
    (hne : l ≠ 0) :
    (SimpleGraph.circulantGraph ({s, t} : Set X)).Adj v (v + l) := by
  rw [oddRel_circ_adj]
  refine ⟨fun h => hne ?_, ?_⟩
  · have h' : v + l = v := h.symm
    simpa using h'
  · rcases hl with rfl | rfl | rfl | rfl
    · right; simp
    · left; simp
    · right; simp
    · left; simp

end Helpers

theorem oddRel_natAbs_sign {n : ℕ} (a : ZMod n) (i : ℤ) :
    ∃ e : ZMod n, (e = a ∨ e = -a) ∧ (i : ZMod n) * a = (i.natAbs : ZMod n) * e := by
  rcases Int.natAbs_eq i with h | h
  · refine ⟨a, Or.inl rfl, ?_⟩
    conv_lhs => rw [h]
    simp
  · refine ⟨-a, Or.inr rfl, ?_⟩
    conv_lhs => rw [h]
    simp

theorem oddRel_units {n : ℕ} {a b ea eb : ZMod n} (hea : ea = a ∨ ea = -a)
    (heb : eb = b ∨ eb = -b) (hadd : IsUnit (a + b)) (hsub : IsUnit (a - b)) :
    IsUnit (ea + eb) ∧ IsUnit (ea - eb) := by
  rcases hea with h1 | h1 <;> rcases heb with h2 | h2 <;> rw [h1, h2]
  · exact ⟨hadd, hsub⟩
  · exact ⟨by rw [← sub_eq_add_neg]; exact hsub, by rw [sub_neg_eq_add]; exact hadd⟩
  · exact ⟨by rw [show -a + b = -(a - b) by ring]; exact hsub.neg,
      by rw [show -a - b = -(a + b) by ring]; exact hadd.neg⟩
  · exact ⟨by rw [show -a + -b = -(a + b) by ring]; exact hadd.neg,
      by rw [show -a - -b = -(a - b) by ring]; exact hsub.neg⟩

/-- Lifting a local ecd colouring along a homomorphism `psi` that sends `A` to `p` and `B` to `q`,
where `0 < p < q` and `2q < N`: the four neighbours of a vertex have distinct images. -/
theorem oddRel_lift {n N : ℕ} (A B : ZMod n) (ψ : ZMod n →+ ZMod N)
    (p q : ℕ) (hψA : ψ A = (p : ZMod N)) (hψB : ψ B = (q : ZMod N))
    (hp : 0 < p) (hpq : p < q) (hq2 : 2 * q < N)
    (f : Sym2 (ZMod N) → ℕ × Bool)
    (hf : LocalECDColoring (ofSimpleGraph (SimpleGraph.circulantGraph
      ({(p : ZMod N), (q : ZMod N)} : Set (ZMod N)))) 3 f) :
    ∃ F : Sym2 (ZMod n) → ℕ × Bool,
      LocalECDColoring (ofSimpleGraph (SimpleGraph.circulantGraph ({A, B} : Set (ZMod n)))) 3 F := by
  have hnz : ∀ k : ℕ, 0 < k → k < N → (k : ZMod N) ≠ 0 := by
    intro k hk hkN h
    exact absurd (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k N).mp h)) (by omega)
  have hpN : (p : ZMod N) ≠ 0 := hnz p hp (by omega)
  have hqN : (q : ZMod N) ≠ 0 := hnz q (by omega) (by omega)
  have F1 : (p : ZMod N) + p ≠ 0 := by
    have h := hnz (p + p) (by omega) (by omega)
    rwa [Nat.cast_add] at h
  have F2 : (q : ZMod N) + q ≠ 0 := by
    have h := hnz (q + q) (by omega) (by omega)
    rwa [Nat.cast_add] at h
  have Fpq : (q : ZMod N) - p ≠ 0 := by
    have h := hnz (q - p) (by omega) (by omega)
    rwa [Nat.cast_sub (by omega)] at h
  have Fsum : (p : ZMod N) + q ≠ 0 := by
    have h := hnz (p + q) (by omega) (by omega)
    rwa [Nat.cast_add] at h
  -- the four labels A, -A, B, -B are separated by psi
  have hlab : ∀ l l' : ZMod n, (l = A ∨ l = -A ∨ l = B ∨ l = -B) →
      (l' = A ∨ l' = -A ∨ l' = B ∨ l' = -B) → ψ l = ψ l' → l = l' := by
    rintro l l' (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) h
    all_goals first
      | rfl
      | (exfalso
         simp only [map_neg, hψA, hψB] at h
         first
           | exact F1 (by linear_combination h)
           | exact F1 (by linear_combination -h)
           | exact F2 (by linear_combination h)
           | exact F2 (by linear_combination -h)
           | exact Fpq (by linear_combination h)
           | exact Fpq (by linear_combination -h)
           | exact Fsum (by linear_combination h)
           | exact Fsum (by linear_combination -h))
  have hψval : ∀ l : ZMod n, (l = A ∨ l = -A ∨ l = B ∨ l = -B) →
      (ψ l = (p : ZMod N) ∨ ψ l = -(p : ZMod N) ∨ ψ l = (q : ZMod N) ∨ ψ l = -(q : ZMod N)) := by
    rintro l (rfl | rfl | rfl | rfl)
    · exact Or.inl hψA
    · exact Or.inr (Or.inl (by rw [map_neg, hψA]))
    · exact Or.inr (Or.inr (Or.inl hψB))
    · exact Or.inr (Or.inr (Or.inr (by rw [map_neg, hψB])))
  have hψne : ∀ l : ZMod n, (l = A ∨ l = -A ∨ l = B ∨ l = -B) → ψ l ≠ 0 := by
    intro l hl h0
    rcases hψval l hl with h | h | h | h
    · exact hpN (h.symm.trans h0)
    · exact hpN (neg_eq_zero.mp (h.symm.trans h0))
    · exact hqN (h.symm.trans h0)
    · exact hqN (neg_eq_zero.mp (h.symm.trans h0))
  have hlne : ∀ l : ZMod n, (l = A ∨ l = -A ∨ l = B ∨ l = -B) → l ≠ 0 := by
    intro l hl h0
    exact hψne l hl (by rw [h0, map_zero])
  have hsurj : ∀ r : ZMod N, (r = (p : ZMod N) ∨ r = -(p : ZMod N) ∨ r = (q : ZMod N) ∨
      r = -(q : ZMod N)) → ∃ l : ZMod n, (l = A ∨ l = -A ∨ l = B ∨ l = -B) ∧ ψ l = r := by
    rintro r (rfl | rfl | rfl | rfl)
    · exact ⟨A, Or.inl rfl, hψA⟩
    · exact ⟨-A, Or.inr (Or.inl rfl), by rw [map_neg, hψA]⟩
    · exact ⟨B, Or.inr (Or.inr (Or.inl rfl)), hψB⟩
    · exact ⟨-B, Or.inr (Or.inr (Or.inr rfl)), by rw [map_neg, hψB]⟩
  -- the neighbours of a vertex have distinct images
  have hinj : ∀ v w w' : ZMod n, (SimpleGraph.circulantGraph ({A, B} : Set (ZMod n))).Adj v w →
      (SimpleGraph.circulantGraph ({A, B} : Set (ZMod n))).Adj v w' → ψ w = ψ w' → w = w' := by
    intro v w w' hw hw' hψww
    obtain ⟨l, hl, rfl⟩ := oddRel_label_of_adj hw
    obtain ⟨l', hl', rfl⟩ := oddRel_label_of_adj hw'
    rw [map_add, map_add] at hψww
    rw [hlab l l' hl hl' (add_left_cancel hψww)]
  -- edges map to edges
  have hmap : ∀ v w : ZMod n, (SimpleGraph.circulantGraph ({A, B} : Set (ZMod n))).Adj v w →
      (SimpleGraph.circulantGraph ({(p : ZMod N), (q : ZMod N)} : Set (ZMod N))).Adj (ψ v) (ψ w) := by
    intro v w hw
    obtain ⟨l, hl, rfl⟩ := oddRel_label_of_adj hw
    rw [map_add]
    exact oddRel_adj_of_label (hψval l hl) (hψne l hl)
  refine ⟨fun e => f (Sym2.map ψ e), ?_, ?_, ?_⟩
  · intro v e h he hh hne hcl
    obtain ⟨w, rfl, hw⟩ := MECD.CirculantExamples.exInc_form he
    obtain ⟨w', rfl, hw'⟩ := MECD.CirculantExamples.exInc_form hh
    have hwne : ψ w ≠ ψ w' := fun heq => hne (by rw [hinj v w w' hw hw' heq])
    have hsne : s(ψ v, ψ w) ≠ s(ψ v, ψ w') := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact hwne h2
      · exact hwne (h2.trans h1)
    have hcl' : (f s(ψ v, ψ w)).1 = (f s(ψ v, ψ w')).1 := hcl
    intro hb
    exact hf.1 (ψ v) _ _ (MECD.CirculantExamples.exInc_of_adj (hmap v w hw))
      (MECD.CirculantExamples.exInc_of_adj (hmap v w' hw')) hsne hcl' hb
  · intro v e he
    obtain ⟨w, rfl, hw⟩ := MECD.CirculantExamples.exInc_form he
    obtain ⟨x, hx, hxne, hxcl⟩ :=
      hf.2.1 (ψ v) s(ψ v, ψ w) (MECD.CirculantExamples.exInc_of_adj (hmap v w hw))
    obtain ⟨y, rfl, hy⟩ := MECD.CirculantExamples.exInc_form hx
    obtain ⟨r, hr, hyr⟩ := oddRel_label_of_adj hy
    obtain ⟨l, hl, hψl⟩ := hsurj r hr
    have hadj : (SimpleGraph.circulantGraph ({A, B} : Set (ZMod n))).Adj v (v + l) :=
      oddRel_adj_of_label hl (hlne l hl)
    have hyl : ψ (v + l) = y := by rw [map_add, hψl]; exact hyr.symm
    have hyne : y ≠ ψ w := fun h => hxne (by rw [h])
    refine ⟨s(v, v + l), MECD.CirculantExamples.exInc_of_adj hadj, ?_, ?_⟩
    · intro heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hyne (by rw [← hyl, h2])
      · exact hw.ne h1
    · show (f s(ψ v, ψ (v + l))).1 = (f s(ψ v, ψ w)).1
      rw [hyl]
      exact hxcl
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : (SimpleGraph.circulantGraph ({A, B} : Set (ZMod n))).Adj x y :=
        (SimpleGraph.mem_edgeSet _).mp he
      have hmem : s(ψ x, ψ y) ∈ (SimpleGraph.circulantGraph
          ({(p : ZMod N), (q : ZMod N)} : Set (ZMod N))).edgeSet :=
        (SimpleGraph.mem_edgeSet _).mpr (hmap x y hadj)
      exact hf.2.2 _ hmem

/-- Core case: `q A = p B` with `p < q` odd, `4p + 2q - 2 <= n`, and `A + B` a unit. -/
theorem oddRel_core {n : ℕ} [NeZero n] (hn : Odd n) (A B : ZMod n) (p q : ℕ)
    (hp : Odd p) (hq : Odd q) (hpq : p < q) (hrel : (q : ZMod n) * A = (p : ZMod n) * B)
    (hshort : 4 * p + 2 * q - 2 ≤ n) (hu : IsUnit (A + B)) :
    HasKECD (ofSimpleGraph (SimpleGraph.circulantGraph ({A, B} : Set (ZMod n)))) 3 := by
  have hp0 : 0 < p := hp.pos
  -- divide out c = gcd(p, q)
  obtain ⟨c, p', q', hc, hpc, hqc, hcop⟩ : ∃ c p' q' : ℕ, 0 < c ∧ c * p' = p ∧ c * q' = q ∧
      Nat.Coprime p' q' :=
    ⟨Nat.gcd p q, p / Nat.gcd p q, q / Nat.gcd p q, Nat.gcd_pos_of_pos_left q hp0,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left p q), Nat.mul_div_cancel' (Nat.gcd_dvd_right p q),
      Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left q hp0)⟩
  have hp'odd : Odd p' := (Nat.odd_mul.mp (hpc ▸ hp)).2
  have hq'odd : Odd q' := (Nat.odd_mul.mp (hqc ▸ hq)).2
  have hp'pos : 0 < p' := Nat.pos_of_ne_zero (by rintro rfl; simp at hpc; omega)
  have hpq' : p' < q' := by
    by_contra h
    have h' : q' ≤ p' := not_lt.mp h
    have := Nat.mul_le_mul_left c h'
    omega
  -- the element z = q' A - p' B satisfies c z = 0
  obtain ⟨z, hz⟩ : ∃ z : ZMod n, z = (q' : ZMod n) * A - (p' : ZMod n) * B := ⟨_, rfl⟩
  have hcz : (c : ZMod n) * z = 0 := by
    have e : (c : ZMod n) * z = (q : ZMod n) * A - (p : ZMod n) * B := by
      rw [hz, ← hpc, ← hqc]; push_cast; ring
    rw [e, hrel, sub_self]
  obtain ⟨D, hD⟩ : ∃ D : ℕ, (D : ZMod n) = z := ⟨z.val, ZMod.natCast_zmod_val z⟩
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hN0 : 0 < Nat.gcd n D := Nat.gcd_pos_of_pos_left D hn0
  have hcD : n ∣ c * D := by
    apply (ZMod.natCast_eq_zero_iff (c * D) n).mp
    push_cast
    rw [hD]
    exact hcz
  -- the modulus N = gcd(n, D) satisfies n <= c N
  have hbig : n ≤ c * Nat.gcd n D := by
    have h1 : n ∣ Nat.gcd n (c * D) := Nat.dvd_gcd dvd_rfl hcD
    have h2 : Nat.gcd n (c * D) ∣ Nat.gcd n c * Nat.gcd n D := gcd_mul_dvd_mul_gcd n c D
    have h3 : Nat.gcd n c ≤ c := Nat.le_of_dvd hc (Nat.gcd_dvd_right n c)
    have h4 : n ≤ Nat.gcd n c * Nat.gcd n D :=
      Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left c hn0) hN0) (h1.trans h2)
    exact h4.trans (Nat.mul_le_mul_right _ h3)
  obtain ⟨N, hNn, hND, hNpos, hNbig⟩ : ∃ N : ℕ, N ∣ n ∧ N ∣ D ∧ 0 < N ∧ n ≤ c * N :=
    ⟨Nat.gcd n D, Nat.gcd_dvd_left n D, Nat.gcd_dvd_right n D, hN0, hbig⟩
  have hNodd : Odd N := Odd.of_dvd_nat hn hNn
  -- the bound 2 (2p' + q' - 1) <= N
  have hX : 2 * (2 * p' + q' - 1) ≤ N := by
    have hX' : 2 * (2 * p' + q' - 1) + 2 = 4 * p' + 2 * q' := by omega
    have key : c * (2 * (2 * p' + q' - 1)) + 2 * c = 4 * p + 2 * q := by
      have e1 : c * (2 * (2 * p' + q' - 1)) + 2 * c = c * (2 * (2 * p' + q' - 1) + 2) := by ring
      rw [e1, hX', ← hpc, ← hqc]
      ring
    have h2 : 4 * p + 2 * q ≤ n + 2 := by omega
    have hcX : c * (2 * (2 * p' + q' - 1)) ≤ n := by nlinarith
    exact Nat.le_of_mul_le_mul_left (hcX.trans hNbig) hc
  -- quotient map Z_n -> Z_N and its rescaling psi with psi A = p', psi B = q'
  obtain ⟨φ, hφ⟩ : ∃ φ : ZMod n →+* ZMod N, φ = ZMod.castHom hNn (ZMod N) := ⟨_, rfl⟩
  have hφz : φ z = 0 := by
    rw [hφ, ← hD, map_natCast]
    exact (ZMod.natCast_eq_zero_iff D N).mpr hND
  have hrelN : (q' : ZMod N) * φ A = (p' : ZMod N) * φ B := by
    have h := hφz
    rw [hz, map_sub, map_mul, map_mul, map_natCast, map_natCast] at h
    exact sub_eq_zero.mp h
  have hu' : IsUnit (φ A + φ B) := by
    rw [← map_add]
    exact hu.map φ
  have hbez : (p' : ℤ) * Nat.gcdA p' q' + (q' : ℤ) * Nat.gcdB p' q' = 1 := by
    have h := Nat.gcd_eq_gcd_ab p' q'
    rw [Nat.Coprime.gcd_eq_one hcop] at h
    push_cast at h
    linarith
  have hbezN : (p' : ZMod N) * (Nat.gcdA p' q' : ZMod N) + (q' : ZMod N) * (Nat.gcdB p' q' : ZMod N)
      = 1 := by
    have h := congrArg (Int.cast : ℤ → ZMod N) hbez
    push_cast at h
    exact h
  obtain ⟨t, ht⟩ : ∃ t : ZMod N, t = (Nat.gcdA p' q' : ZMod N) * φ A +
      (Nat.gcdB p' q' : ZMod N) * φ B := ⟨_, rfl⟩
  have ht1 : (p' : ZMod N) * t = φ A := by
    rw [ht]
    linear_combination (Nat.gcdB p' q' : ZMod N) * hrelN.symm + φ A * hbezN
  have ht2 : (q' : ZMod N) * t = φ B := by
    rw [ht]
    linear_combination (Nat.gcdA p' q' : ZMod N) * hrelN + φ B * hbezN
  have htU : IsUnit t := by
    have hsum : ((p' : ZMod N) + q') * t = φ A + φ B := by rw [add_mul, ht1, ht2]
    rw [← hsum] at hu'
    exact isUnit_of_mul_isUnit_right hu'
  obtain ⟨u, hu_t⟩ := htU
  have hw : (↑u⁻¹ : ZMod N) * t = 1 := by rw [← hu_t]; exact Units.inv_mul u
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : ZMod n →+ ZMod N, ∀ g : ZMod n,
      ψ g = (↑u⁻¹ : ZMod N) * φ g :=
    ⟨{ toFun := fun g => (↑u⁻¹ : ZMod N) * φ g
       map_zero' := by simp
       map_add' := fun g g' => by simp only [map_add, mul_add] }, fun g => rfl⟩
  have hψA : ψ A = (p' : ZMod N) := by
    rw [hψdef]
    linear_combination (-(↑u⁻¹ : ZMod N)) * ht1 + (p' : ZMod N) * hw
  have hψB : ψ B = (q' : ZMod N) := by
    rw [hψdef]
    linear_combination (-(↑u⁻¹ : ZMod N)) * ht2 + (q' : ZMod N) * hw
  -- the interval lemma for C_N(p', q') and the lift
  have hK : HasKECD (ofSimpleGraph (SimpleGraph.circulantGraph
      ({(p' : ZMod N), (q' : ZMod N)} : Set (ZMod N)))) 3 :=
    hasKECD_circulant_interval hp'odd hq'odd hpq' hcop hNodd hX
  obtain ⟨f, hf⟩ := hasKECD_implies_localECDColouring hK
  obtain ⟨F, hF⟩ := oddRel_lift A B ψ p' q' hψA hψB hp'pos hpq' (by omega) f hf
  exact (hasKECD_iff_exists_localECDColouring (Set.toFinite _)).mpr ⟨F, hF⟩

/-- If the steps of a circulant of odd order, with `a + b` and `a - b`
invertible, have a short odd relation `i a + j b = 0`, then the graph has a 3-ecd. -/

theorem hasKECD_circulant_of_short_odd_relation {n : ℕ} (hn : Odd n) (a b : ZMod n)
    (hadd : IsUnit (a + b)) (hsub : IsUnit (a - b)) (i j : ℤ) (hi : Odd i) (hj : Odd j)
    (hrel : (i : ZMod n) * a + (j : ZMod n) * b = 0)
    (hshort : 4 * min i.natAbs j.natAbs + 2 * max i.natAbs j.natAbs - 2 ≤ n) :
    HasKECD (ofSimpleGraph (SimpleGraph.circulantGraph ({a, b} : Set (ZMod n)))) 3 := by
  have : NeZero n := ⟨(Odd.pos hn).ne'⟩
  obtain ⟨ea, hea, hia⟩ := oddRel_natAbs_sign a i
  obtain ⟨eb, heb, hjb⟩ := oddRel_natAbs_sign b j
  rw [oddRel_graph_sign hea heb]
  have hrel' : (i.natAbs : ZMod n) * ea + (j.natAbs : ZMod n) * eb = 0 := by
    rw [← hia, ← hjb]
    exact hrel
  have hu1 := oddRel_units hea heb hadd hsub
  have hPodd : Odd i.natAbs := Int.natAbs_odd.mpr hi
  have hQodd : Odd j.natAbs := Int.natAbs_odd.mpr hj
  have hQpos : 0 < j.natAbs := hQodd.pos
  rcases lt_trichotomy i.natAbs j.natAbs with hlt | heq | hgt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hshort
    have hr : (j.natAbs : ZMod n) * (-eb) = (i.natAbs : ZMod n) * ea := by
      linear_combination -hrel'
    rw [oddRel_graph_swap_neg]
    exact oddRel_core hn (-eb) ea _ _ hPodd hQodd hlt hr hshort (by rw [neg_add_eq_sub]; exact hu1.2)
  · exfalso
    simp only [heq, min_self, max_self] at hshort
    have h0 : (j.natAbs : ZMod n) * (ea + eb) = 0 := by
      have hjQ : (j.natAbs : ZMod n) = (i.natAbs : ZMod n) := by rw [heq]
      linear_combination hrel' + ea * hjQ
    have hP0 : (j.natAbs : ZMod n) = 0 := (IsUnit.mul_left_eq_zero hu1.1).mp h0
    have hdvd : n ∣ j.natAbs := (ZMod.natCast_eq_zero_iff _ _).mp hP0
    have hle : n ≤ j.natAbs := Nat.le_of_dvd hQpos hdvd
    omega
  · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hshort
    have hr : (i.natAbs : ZMod n) * ea = (j.natAbs : ZMod n) * (-eb) := by
      linear_combination hrel'
    rw [oddRel_graph_neg_right]
    exact oddRel_core hn ea (-eb) _ _ hQodd hPodd hgt hr hshort
      (by rw [← sub_eq_add_neg]; exact hu1.2)

end MECD.CirculantOdd
