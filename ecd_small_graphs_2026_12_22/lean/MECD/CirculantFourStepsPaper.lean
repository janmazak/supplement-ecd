module

public import MECD.CirculantFourSteps
public import MECD.CirculantStrips
public import MECD.CirculantStrips13
public import MECD.CirculantRotationMerging
public import MECD.CirculantScale
public import MECD.Computational.Circulant1234Check

@[expose] public section

/-!
# `C_n(1,2,3,4)` by rotation (paper proof of `thm:circulant-1234`)

For odd `n ≥ 13` the factor `C_n(1,3)` has a colour class on six consecutive vertices, and doubling
`C_n(1,2)` gives `C_n(2,4)` a colour class on `{x, x+2, x+4, x+6}`. A rotation puts the second into the
remaining `n - 6 ≥ 7` consecutive vertices, and the two classes are merged. For `n = 11` the paper
prints five cycles, checked here.
-/

namespace MECD.CirculantFourStepsPaper

open Graph MECD.CirculantRotationMerging

/-! ### Marked supports -/

/-- The cyclic predecessor of `i` at distance `d` in `ZMod n`, as a natural number. -/
private theorem cyc_prev_val_aux {n d i : ℕ} (hd : d ≤ n) (hi : i < n) :
    (i + n - d) % n + d = i + n ∨ ((i + n - d) % n + d = i ∧ d ≤ i) := by
  by_cases hid : i < d
  · left
    have hlt : i + n - d < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega
  · right
    have hdecomp : i + n - d = (i - d) + n := by omega
    rw [hdecomp, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem zmod_eq_add_of_val_aux {n c j : ℕ} [NeZero n] {v : ZMod n}
    (h : v.val = c + j) : v = ((c : ℕ) : ZMod n) + ((j : ℕ) : ZMod n) := by
  rw [← Nat.cast_add, ← h, ZMod.natCast_zmod_val]

/-- Class-zero predicate of a raw label `r` (after `(r + 5) % 6`) in the `C_n(1,2)` strip. -/
private theorem c12_z1_b7 {x : ℕ}
    (h : ((if x < 7 then [5, 4, 1, 4, 1, 5, 4].getD x 4
      else [3, 4, 3, 4].getD ((x - 7) % 4) 4) + 5) % 6 / 2 = 0) : x = 2 ∨ x = 4 := by
  by_cases hx : x < 7
  · rw [ite_eq_left hx] at h
    interval_cases x <;> revert h <;> decide
  · rw [ite_eq_right hx] at h
    have key : ∀ r, r < 4 → ([3, 4, 3, 4].getD r 4 + 5) % 6 / 2 ≠ 0 := by decide
    exact (key _ (Nat.mod_lt _ (by norm_num)) h).elim

private theorem c12_z2_b7 {x : ℕ}
    (h : ((if x < 7 then [3, 3, 2, 2, 3, 6, 6].getD x 6
      else [5, 5, 6, 6].getD ((x - 7) % 4) 6) + 5) % 6 / 2 = 0) : x = 2 ∨ x = 3 := by
  by_cases hx : x < 7
  · rw [ite_eq_left hx] at h
    interval_cases x <;> revert h <;> decide
  · rw [ite_eq_right hx] at h
    have key : ∀ r, r < 4 → ([5, 5, 6, 6].getD r 6 + 5) % 6 / 2 ≠ 0 := by decide
    exact (key _ (Nat.mod_lt _ (by norm_num)) h).elim

private theorem c12_z1_b9 {x : ℕ}
    (h : ((if x < 9 then [3, 4, 6, 4, 1, 4, 1, 5, 4].getD x 4
      else [3, 4, 3, 4].getD ((x - 9) % 4) 4) + 5) % 6 / 2 = 0) : x = 4 ∨ x = 6 := by
  by_cases hx : x < 9
  · rw [ite_eq_left hx] at h
    interval_cases x <;> revert h <;> decide
  · rw [ite_eq_right hx] at h
    have key : ∀ r, r < 4 → ([3, 4, 3, 4].getD r 4 + 5) % 6 / 2 ≠ 0 := by decide
    exact (key _ (Nat.mod_lt _ (by norm_num)) h).elim

private theorem c12_z2_b9 {x : ℕ}
    (h : ((if x < 9 then [5, 5, 3, 3, 2, 2, 3, 6, 6].getD x 6
      else [5, 5, 6, 6].getD ((x - 9) % 4) 6) + 5) % 6 / 2 = 0) : x = 4 ∨ x = 5 := by
  by_cases hx : x < 9
  · rw [ite_eq_left hx] at h
    interval_cases x <;> revert h <;> decide
  · rw [ite_eq_right hx] at h
    have key : ∀ r, r < 4 → ([5, 5, 6, 6].getD r 6 + 5) % 6 / 2 ≠ 0 := by decide
    exact (key _ (Nat.mod_lt _ (by norm_num)) h).elim

/-- Marked vertices of `C_n(1,2)`, `n % 4 = 3`: they lie in `{2,3,4,5}`. -/
private theorem circ12Marked_b7 {n : ℕ} [NeZero n] (hn : 7 ≤ n) (h3 : n % 4 = 3) {v : ZMod n}
    (hv : v ∈ CirculantStrips.circ12MarkedSupport n) : 2 ≤ v.val ∧ v.val ≤ 5 := by
  simp only [CirculantStrips.circ12MarkedSupport, Finset.mem_filter, Finset.mem_univ, true_and,
    Bool.or_eq_true, beq_iff_eq, h3, ↓reduceIte] at hv
  have hi := ZMod.val_lt v
  have hp := cyc_prev_val_aux (d := 1) (show 1 ≤ n by omega) hi
  have hq := cyc_prev_val_aux (d := 2) (show 2 ≤ n by omega) hi
  rcases hv with ((h1 | h1) | h2) | h2
  · have := c12_z1_b7 h1
    omega
  · have := c12_z1_b7 h1
    omega
  · have := c12_z2_b7 h2
    omega
  · have := c12_z2_b7 h2
    omega

/-- Marked vertices of `C_n(1,2)`, `n % 4 = 1`: they lie in `{4,5,6,7}`. -/
private theorem circ12Marked_b9 {n : ℕ} [NeZero n] (hn : 9 ≤ n) (h1 : n % 4 = 1) {v : ZMod n}
    (hv : v ∈ CirculantStrips.circ12MarkedSupport n) : 4 ≤ v.val ∧ v.val ≤ 7 := by
  have e3 : ¬ (n % 4 = 3) := by omega
  simp only [CirculantStrips.circ12MarkedSupport, Finset.mem_filter, Finset.mem_univ, true_and,
    Bool.or_eq_true, beq_iff_eq, e3, ↓reduceIte, Nat.reduceEqDiff] at hv
  have hi := ZMod.val_lt v
  have hp := cyc_prev_val_aux (d := 1) (show 1 ≤ n by omega) hi
  have hq := cyc_prev_val_aux (d := 2) (show 2 ≤ n by omega) hi
  rcases hv with ((h1 | h1) | h2) | h2
  · have := c12_z1_b9 h1
    omega
  · have := c12_z1_b9 h1
    omega
  · have := c12_z2_b9 h2
    omega
  · have := c12_z2_b9 h2
    omega

/-- The marked class of `C_n(1,2)` lies on four consecutive vertices. -/
theorem circ12MarkedSupport_interval {n : ℕ} [NeZero n] (hn : 7 ≤ n) (hodd : Odd n) :
    ∃ s : ZMod n, ∀ v ∈ CirculantStrips.circ12MarkedSupport n, ∃ j < 4, v = s + (j : ℕ) := by
  have hres : n % 4 = 1 ∨ n % 4 = 3 := by
    obtain ⟨q, hq⟩ := hodd
    omega
  rcases hres with h | h
  · refine ⟨((4 : ℕ) : ZMod n), fun v hv => ?_⟩
    have hb := circ12Marked_b9 (by omega) h hv
    exact ⟨v.val - 4, by omega, zmod_eq_add_of_val_aux (by omega)⟩
  · refine ⟨((2 : ℕ) : ZMod n), fun v hv => ?_⟩
    have hb := circ12Marked_b7 hn h hv
    exact ⟨v.val - 2, by omega, zmod_eq_add_of_val_aux (by omega)⟩

/-! `C_n(1,3)` -/

private theorem c13_z1_b7 {x : ℕ}
    (h : ((if x < 7 then [1, 5, 3, 1, 3, 5, 3].getD x 3
      else [5, 3, 5, 3, 5, 3].getD ((x - 7) % 6) 3) + 5) % 6 / 2 = 0) : x = 0 ∨ x = 3 := by
  by_cases hx : x < 7
  · rw [ite_eq_left hx] at h
    interval_cases x <;> revert h <;> decide
  · rw [ite_eq_right hx] at h
    have key : ∀ r, r < 6 → ([5, 3, 5, 3, 5, 3].getD r 3 + 5) % 6 / 2 ≠ 0 := by decide
    exact (key _ (Nat.mod_lt _ (by norm_num)) h).elim

private theorem c13_z3_b7 {x : ℕ}
    (h : ((if x < 7 then [2, 2, 4, 4, 4, 6, 6].getD x 6
      else [6, 4, 4, 4, 6, 6].getD ((x - 7) % 6) 6) + 5) % 6 / 2 = 0) : x = 0 ∨ x = 1 := by
  by_cases hx : x < 7
  · rw [ite_eq_left hx] at h
    interval_cases x <;> revert h <;> decide
  · rw [ite_eq_right hx] at h
    have key : ∀ r, r < 6 → ([6, 4, 4, 4, 6, 6].getD r 6 + 5) % 6 / 2 ≠ 0 := by decide
    exact (key _ (Nat.mod_lt _ (by norm_num)) h).elim

private theorem c13_z1_b9 {x : ℕ}
    (h : ((if x < 9 then [5, 1, 5, 1, 3, 1, 3, 5, 3].getD x 3
      else [5, 3, 5, 3, 5, 3].getD ((x - 9) % 6) 3) + 5) % 6 / 2 = 0) :
    x = 1 ∨ x = 3 ∨ x = 5 := by
  by_cases hx : x < 9
  · rw [ite_eq_left hx] at h
    interval_cases x <;> revert h <;> decide
  · rw [ite_eq_right hx] at h
    have key : ∀ r, r < 6 → ([5, 3, 5, 3, 5, 3].getD r 3 + 5) % 6 / 2 ≠ 0 := by decide
    exact (key _ (Nat.mod_lt _ (by norm_num)) h).elim

private theorem c13_z3_b9 {x : ℕ}
    (h : ((if x < 9 then [6, 2, 2, 2, 4, 4, 4, 6, 6].getD x 6
      else [6, 4, 4, 4, 6, 6].getD ((x - 9) % 6) 6) + 5) % 6 / 2 = 0) :
    x = 1 ∨ x = 2 ∨ x = 3 := by
  by_cases hx : x < 9
  · rw [ite_eq_left hx] at h
    interval_cases x <;> revert h <;> decide
  · rw [ite_eq_right hx] at h
    have key : ∀ r, r < 6 → ([6, 4, 4, 4, 6, 6].getD r 6 + 5) % 6 / 2 ≠ 0 := by decide
    exact (key _ (Nat.mod_lt _ (by norm_num)) h).elim

private theorem c13_z1_b11 {x : ℕ}
    (h : ((if x < 11 then [5, 1, 5, 1, 5, 1, 3, 5, 3, 5, 3].getD x 3
      else [5, 3, 5, 3, 5, 3].getD ((x - 11) % 6) 3) + 5) % 6 / 2 = 0) :
    x = 1 ∨ x = 3 ∨ x = 5 := by
  by_cases hx : x < 11
  · rw [ite_eq_left hx] at h
    interval_cases x <;> revert h <;> decide
  · rw [ite_eq_right hx] at h
    have key : ∀ r, r < 6 → ([5, 3, 5, 3, 5, 3].getD r 3 + 5) % 6 / 2 ≠ 0 := by decide
    exact (key _ (Nat.mod_lt _ (by norm_num)) h).elim

private theorem c13_z3_b11 {x : ℕ}
    (h : ((if x < 11 then [6, 2, 2, 2, 6, 6, 4, 4, 4, 6, 6].getD x 6
      else [6, 4, 4, 4, 6, 6].getD ((x - 11) % 6) 6) + 5) % 6 / 2 = 0) :
    x = 1 ∨ x = 2 ∨ x = 3 := by
  by_cases hx : x < 11
  · rw [ite_eq_left hx] at h
    interval_cases x <;> revert h <;> decide
  · rw [ite_eq_right hx] at h
    have key : ∀ r, r < 6 → ([6, 4, 4, 4, 6, 6].getD r 6 + 5) % 6 / 2 ≠ 0 := by decide
    exact (key _ (Nat.mod_lt _ (by norm_num)) h).elim

/-- Marked vertices of `C_n(1,3)`, `n % 6 = 1`: they lie in `{0,1,3,4}`. -/
private theorem circ13Marked_b7 {n : ℕ} [NeZero n] (hn : 7 ≤ n) (h6 : n % 6 = 1) {v : ZMod n}
    (hv : v ∈ CirculantStrips13.circ13MarkedSupport n) : v.val < 6 := by
  simp only [CirculantStrips13.circ13MarkedSupport, Finset.mem_filter, Finset.mem_univ, true_and,
    Bool.or_eq_true, beq_iff_eq, h6, ↓reduceIte] at hv
  have hi := ZMod.val_lt v
  have hp := cyc_prev_val_aux (d := 1) (show 1 ≤ n by omega) hi
  have hq := cyc_prev_val_aux (d := 3) (show 3 ≤ n by omega) hi
  rcases hv with ((h1 | h1) | h2) | h2
  · have := c13_z1_b7 h1
    omega
  · have := c13_z1_b7 h1
    omega
  · have := c13_z3_b7 h2
    omega
  · have := c13_z3_b7 h2
    omega

/-- Marked vertices of `C_n(1,3)`, `n % 6 = 3`: they lie in `{1,...,6}`. -/
private theorem circ13Marked_b9 {n : ℕ} [NeZero n] (hn : 9 ≤ n) (h6 : n % 6 = 3) {v : ZMod n}
    (hv : v ∈ CirculantStrips13.circ13MarkedSupport n) : 1 ≤ v.val ∧ v.val ≤ 6 := by
  simp only [CirculantStrips13.circ13MarkedSupport, Finset.mem_filter, Finset.mem_univ, true_and,
    Bool.or_eq_true, beq_iff_eq, h6, ↓reduceIte, Nat.reduceEqDiff] at hv
  have hi := ZMod.val_lt v
  have hp := cyc_prev_val_aux (d := 1) (show 1 ≤ n by omega) hi
  have hq := cyc_prev_val_aux (d := 3) (show 3 ≤ n by omega) hi
  rcases hv with ((h1 | h1) | h2) | h2
  · have := c13_z1_b9 h1
    omega
  · have := c13_z1_b9 h1
    omega
  · have := c13_z3_b9 h2
    omega
  · have := c13_z3_b9 h2
    omega

/-- Marked vertices of `C_n(1,3)`, `n % 6 = 5`: they lie in `{1,...,6}`. -/
private theorem circ13Marked_b11 {n : ℕ} [NeZero n] (hn : 7 ≤ n) (h6 : n % 6 = 5) {v : ZMod n}
    (hv : v ∈ CirculantStrips13.circ13MarkedSupport n) : 1 ≤ v.val ∧ v.val ≤ 6 := by
  simp only [CirculantStrips13.circ13MarkedSupport, Finset.mem_filter, Finset.mem_univ, true_and,
    Bool.or_eq_true, beq_iff_eq, h6, ↓reduceIte, Nat.reduceEqDiff] at hv
  have hi := ZMod.val_lt v
  have hp := cyc_prev_val_aux (d := 1) (show 1 ≤ n by omega) hi
  have hq := cyc_prev_val_aux (d := 3) (show 3 ≤ n by omega) hi
  rcases hv with ((h1 | h1) | h2) | h2
  · have := c13_z1_b11 h1
    omega
  · have := c13_z1_b11 h1
    omega
  · have := c13_z3_b11 h2
    omega
  · have := c13_z3_b11 h2
    omega

/-- The marked class of `C_n(1,3)` lies on six consecutive vertices. -/
theorem circ13MarkedSupport_interval {n : ℕ} [NeZero n] (hn : 7 ≤ n) (hodd : Odd n) :
    ∃ s : ZMod n, ∀ v ∈ CirculantStrips13.circ13MarkedSupport n, ∃ j < 6, v = s + (j : ℕ) := by
  have hres : n % 6 = 1 ∨ n % 6 = 3 ∨ n % 6 = 5 := by
    obtain ⟨q, hq⟩ := hodd
    omega
  rcases hres with h | h | h
  · refine ⟨((0 : ℕ) : ZMod n), fun v hv => ?_⟩
    have hb := circ13Marked_b7 hn h hv
    exact ⟨v.val - 0, by omega, zmod_eq_add_of_val_aux (by omega)⟩
  · refine ⟨((1 : ℕ) : ZMod n), fun v hv => ?_⟩
    have hb := circ13Marked_b9 (by omega) h hv
    exact ⟨v.val - 1, by omega, zmod_eq_add_of_val_aux (by omega)⟩
  · refine ⟨((1 : ℕ) : ZMod n), fun v hv => ?_⟩
    have hb := circ13Marked_b11 hn h hv
    exact ⟨v.val - 1, by omega, zmod_eq_add_of_val_aux (by omega)⟩

/-! ### The `C_n(2,4)` factor and the two-factor rotation merge -/

/-- The scaling `x ↦ 2x` of `ZMod n` (odd `n`), as the underlying map of `twoStep12ScaleIso`. -/
private theorem twoStep12Scale_apply {n : ℕ} [NeZero n] (hodd : Odd n) (x : ZMod n) :
    (MECD.CirculantFourSteps.twoStep12ScaleIso hodd).toEquiv x = 2 * x := by
  simp [MECD.CirculantFourSteps.twoStep12ScaleIso, ZMod.coe_unitOfCoprime]

/-- Edges of `K` pull back along a relabelling satisfying the adjacency condition to edges of `H`. -/
private theorem map_symm_mem_edgeSet_aux {V : Type*} {H K : SimpleGraph V} (ψ : V ≃ V)
    (hψ : ∀ x y, H.Adj x y ↔ K.Adj (ψ x) (ψ y)) {e : Sym2 V} (he : e ∈ K.edgeSet) :
    Sym2.map ψ.symm e ∈ H.edgeSet := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet] at he
    rw [Sym2.map_mk, SimpleGraph.mem_edgeSet, hψ]
    simpa using he

/-- The transported marked colouring of `C_n(2,4)`: its class-zero vertices lie in
`{2 s0 + 2 j : j < 4}` when the class-zero vertices of `C_n(1,2)` lie in `{s0 + j : j < 4}`. -/
private theorem circ24_marked_location {n : ℕ} [NeZero n] (hn : 7 ≤ n) (hodd : Odd n)
    (s0 : ZMod n) (hs0 : ∀ v ∈ CirculantStrips.circ12MarkedSupport n, ∃ j < 4, v = s0 + (j : ℕ)) :
    ∃ f0 : Sym2 (ZMod n) → ℕ × Bool,
      MECD.LocalECDColoring (Graph.ofSimpleGraph (MECD.CirculantFourSteps.circulantEvenSteps (n := n)))
        3 f0 ∧
      ∀ v ∈ colourSupport (Graph.ofSimpleGraph
        (MECD.CirculantFourSteps.circulantEvenSteps (n := n))) f0 0,
        ∃ j < 4, v = 2 * s0 + 2 * (j : ℕ) := by
  obtain ⟨f12, hf12, hmark12, -⟩ := CirculantStrips.exists_marked_localECDColoring_circ12 hn hodd
  let ψ : ZMod n ≃ ZMod n := (MECD.CirculantFourSteps.twoStep12ScaleIso hodd).toEquiv
  have hψ : ∀ x y, (CirculantStrips.circ12Graph n).Adj x y ↔
      (MECD.CirculantFourSteps.circulantEvenSteps (n := n)).Adj (ψ x) (ψ y) := fun x y =>
    (MECD.CirculantFourSteps.twoStep12ScaleIso hodd).map_rel_iff.symm
  refine ⟨fun e => f12 (Sym2.map ψ.symm e), MECD.CirculantScale.localECDColoring_map ψ hψ hf12, ?_⟩
  intro v hv
  rw [mem_colourSupport] at hv
  obtain ⟨e, hinc, hc⟩ := hv
  obtain ⟨he, hve⟩ := (Graph.ofSimpleGraph_inc _).mp hinc
  have hvm : ψ.symm v ∈ CirculantStrips.circ12MarkedSupport n :=
    hmark12 _ (map_symm_mem_edgeSet_aux ψ hψ he) (ψ.symm v)
      (Sym2.mem_map.mpr ⟨v, hve, rfl⟩) hc
  obtain ⟨j, hj, hvj⟩ := hs0 _ hvm
  refine ⟨j, hj, ?_⟩
  have hv' : v = ψ (ψ.symm v) := (ψ.apply_symm_apply v).symm
  rw [hv', hvj, twoStep12Scale_apply hodd]
  ring

/-- Two distinct residues `a < b`-type offsets with small representatives are distinct in `ZMod n`. -/
private theorem natCast_ne_of_lt_aux {n a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    (a : ZMod n) ≠ (b : ZMod n) := by
  intro h
  have := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact hab this

/-- The rotation argument of the paper, for odd `n ≥ 13`. -/
theorem hasKECD_circFourSteps_odd_ge_thirteen {n : ℕ} [NeZero n] (hn : 13 ≤ n) (hodd : Odd n) :
    Graph.HasKECD (Graph.ofSimpleGraph (CirculantFourSteps.circulantFourSteps (n := n))) 5 := by
  classical
  have hn7 : 7 ≤ n := by omega
  obtain ⟨s1, hs1⟩ := circ13MarkedSupport_interval hn7 hodd
  obtain ⟨s0, hs0⟩ := circ12MarkedSupport_interval hn7 hodd
  obtain ⟨f1, hf1, hmark1, -⟩ := CirculantStrips13.exists_marked_localECDColoring_circ13 hn7 hodd
  obtain ⟨f0, hf0, hloc0⟩ := circ24_marked_location hn7 hodd s0 hs0
  -- translation of the `C_n(2,4)` colouring: `2 s0 + x = s1 + 6`
  obtain ⟨x, hx⟩ : ∃ x : ZMod n, x = s1 + ((6 : ℕ) : ZMod n) - 2 * s0 := ⟨_, rfl⟩
  let T : Fin 2 → Set (ZMod n) := ![({2, 4} : Set (ZMod n)), ({1, 3} : Set (ZMod n))]
  let F : Fin 2 → Graph (ZMod n) (Sym2 (ZMod n)) :=
    fun i => Graph.ofSimpleGraph (SimpleGraph.circulantGraph (T i))
  let A : Graph (ZMod n) (Sym2 (ZMod n)) :=
    Graph.ofSimpleGraph (SimpleGraph.circulantGraph ({1, 2, 3, 4} : Set (ZMod n)))
  -- the even factor, translated so that its class-zero support starts at `s1 + 6`
  let g0 : Sym2 (ZMod n) → ℕ × Bool := fun e => f0 (Sym2.map (· + -x) e)
  have hg0 : MECD.LocalECDColoring (F 0) 3 g0 :=
    MECD.localECDColoring_translate (F 0)
      (MECD.CirculantRotationMerging.circulant_translationInvariant (T 0)) 3 f0 hf0 x
  let f : Fin 2 → Sym2 (ZMod n) → ℕ × Bool := ![g0, f1]
  have hlocal : ∀ i, MECD.LocalECDColoring (F i) 3 (f i) := by
    intro i
    fin_cases i
    · exact hg0
    · exact hf1
  have hcover : ∀ a b : ZMod n,
      (SimpleGraph.circulantGraph ({1, 2, 3, 4} : Set (ZMod n))).Adj a b →
        ∃ i, (SimpleGraph.circulantGraph (T i)).Adj a b := by
    intro a b h
    rcases (MECD.CirculantFourSteps.circulantFourSteps_adj_iff a b).mp h with h1 | h0
    · exact ⟨1, h1⟩
    · exact ⟨0, h0⟩
  have hsub : ∀ (i : Fin 2) (a b : ZMod n),
      (SimpleGraph.circulantGraph (T i)).Adj a b →
        (SimpleGraph.circulantGraph ({1, 2, 3, 4} : Set (ZMod n))).Adj a b := by
    intro i a b h
    rw [MECD.CirculantFourSteps.circulantFourSteps_adj_iff]
    fin_cases i
    · exact Or.inr h
    · exact Or.inl h
  have hdisj : ∀ (i j : Fin 2) (a b : ZMod n), i ≠ j →
      (SimpleGraph.circulantGraph (T i)).Adj a b →
        ¬ (SimpleGraph.circulantGraph (T j)).Adj a b := by
    intro i j a b hij hi hj
    have hd := MECD.CirculantFourSteps.circulantOdd_even_edgeDisjoint (n := n) (by omega)
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact Set.disjoint_left.mp hd ((SimpleGraph.mem_edgeSet _).mpr hj)
        ((SimpleGraph.mem_edgeSet _).mpr hi)
    · exact Set.disjoint_left.mp hd ((SimpleGraph.mem_edgeSet _).mpr hi)
        ((SimpleGraph.mem_edgeSet _).mpr hj)
    · exact hij rfl
  have hcoverE : ∀ e ∈ A.edgeSet, ∃ i, e ∈ (F i).edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨i, hi⟩ := hcover a b ((SimpleGraph.mem_edgeSet _).mp he)
      exact ⟨i, (SimpleGraph.mem_edgeSet _).mpr hi⟩
  have hdisjE : ∀ i j, i ≠ j → ∀ e, e ∈ (F i).edgeSet → e ∈ (F j).edgeSet → False := by
    intro i j hij e hi hj
    induction e using Sym2.ind with
    | _ a b =>
      exact hdisj i j a b hij ((SimpleGraph.mem_edgeSet _).mp hi) ((SimpleGraph.mem_edgeSet _).mp hj)
  have hinc : ∀ i, ∀ e ∈ (F i).edgeSet, ∀ v, ((F i).Inc e v ↔ A.Inc e v) := by
    intro i e he v
    show (Graph.ofSimpleGraph (SimpleGraph.circulantGraph (T i))).Inc e v ↔
      (Graph.ofSimpleGraph (SimpleGraph.circulantGraph ({1, 2, 3, 4} : Set (ZMod n)))).Inc e v
    rw [Graph.ofSimpleGraph_inc, Graph.ofSimpleGraph_inc]
    exact ⟨fun h => ⟨MECD.CirculantRotationMerging.circulant_edge_of_adj_factor (hsub i) e he, h.2⟩,
      fun h => ⟨he, h.2⟩⟩
  -- the class-zero supports of the two factors are disjoint
  have hsuppDisj : ∀ v, v ∈ colourSupport (F 0) g0 0 → v ∈ colourSupport (F 1) f1 0 → False := by
    intro v h0 h1
    have h0' : v ∈ colourSupport (F 0)
        (fun e => f0 (Sym2.map (· + -x) e)) 0 := h0
    rw [MECD.CirculantRotationMerging.colourSupport_translate
      (MECD.CirculantRotationMerging.circulant_translationInvariant (T 0)) f0 0 x,
      Finset.mem_image] at h0'
    obtain ⟨u, hu, hux⟩ := h0'
    have hux' : u + x = v := hux
    obtain ⟨j, hj, hu_eq⟩ := hloc0 u hu
    have hv : v = s1 + ((6 + 2 * j : ℕ) : ZMod n) := by
      rw [← hux', hu_eq, hx]
      push_cast
      ring
    obtain ⟨e, hinc1, hc⟩ := mem_colourSupport.mp h1
    obtain ⟨he, hve⟩ := (Graph.ofSimpleGraph_inc _).mp hinc1
    obtain ⟨j', hj', hvj'⟩ := hs1 v (hmark1 e he v hve hc)
    have hcast : ((j' : ℕ) : ZMod n) = ((6 + 2 * j : ℕ) : ZMod n) := by
      rw [hvj'] at hv
      exact add_left_cancel hv
    exact natCast_ne_of_lt_aux (by omega) (by omega) (by omega) hcast
  have hsupp : ∀ i j, i ≠ j → ∀ v,
      (∃ e, (F i).Inc e v ∧ (f i e).1 = 0) → (∃ e, (F j).Inc e v ∧ (f j e).1 = 0) → False := by
    intro i j hij v hi hj
    have hi0 : v ∈ colourSupport (F i) (f i) 0 := mem_colourSupport.mpr hi
    have hj0 : v ∈ colourSupport (F j) (f j) 0 := mem_colourSupport.mpr hj
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact hsuppDisj v hi0 hj0
    · exact hsuppDisj v hj0 hi0
    · exact hij rfl
  have hK := MECD.hasKECD_rotation_merge (Set.toFinite _) F (fun _ => 3) (fun _ => 0) f hlocal
    (fun _ => by norm_num) hcoverE hdisjE hinc hsupp
  convert hK using 2
  simp

/-- The five cycles printed in the paper for `n = 11`, each closing from its last vertex to its
first. -/
def paperCycles11 : List (List (ZMod 11)) :=
  [[0, 1, 5, 2, 3, 10, 9, 6, 7, 8], [0, 7, 9, 5, 8, 1, 4, 3, 6, 10], [0, 4, 8, 6, 2, 10, 1, 9],
    [0, 2, 4, 5, 7, 3], [1, 2, 9, 8, 10, 7, 4, 6, 5, 3]]

/-- The edges of a closed vertex list. -/
def closedEdges (l : List (ZMod 11)) : List (Sym2 (ZMod 11)) :=
  List.zipWith (fun a b => s(a, b)) l (l.rotate 1)

/-- Adjacency of `C_11(1,2,3,4)` as a decidable statement about differences. -/
private theorem circ11_adj_iff (a b : ZMod 11) :
    (CirculantFourSteps.circulantFourSteps (n := 11)).Adj a b ↔
      a ≠ b ∧ (a - b = 1 ∨ a - b = 2 ∨ a - b = 3 ∨ a - b = 4 ∨
        b - a = 1 ∨ b - a = 2 ∨ b - a = 3 ∨ b - a = 4) := by
  simp [CirculantFourSteps.circulantFourSteps, SimpleGraph.circulantGraph,
    SimpleGraph.fromRel_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- The edges of the printed cycles, as a decidable finite check over `ZMod 11`. -/
private theorem paperCycles11_mem_iff_decide : ∀ a b : ZMod 11,
    s(a, b) ∈ paperCycles11.flatMap closedEdges ↔
      (a ≠ b ∧ (a - b = 1 ∨ a - b = 2 ∨ a - b = 3 ∨ a - b = 4 ∨
        b - a = 1 ∨ b - a = 2 ∨ b - a = 3 ∨ b - a = 4)) := by
  decide +kernel

/-- The printed cycles are even, have no repeated vertex, and their edges partition the edge set of
`C_11(1,2,3,4)`. -/
theorem paperCycles11_spec :
    (∀ l ∈ paperCycles11, Even l.length ∧ l.Nodup) ∧ (paperCycles11.flatMap closedEdges).Nodup ∧
      ∀ e, e ∈ paperCycles11.flatMap closedEdges ↔
        e ∈ (CirculantFourSteps.circulantFourSteps (n := 11)).edgeSet := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro e
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet, circ11_adj_iff]
    exact paperCycles11_mem_iff_decide a b

/-- The colour of an edge of the printed cycles: `2 * (index of its cycle) + (parity of its
position in the closed edge list)`; `0` if the edge is not printed. -/
def printedCode11 (e : Sym2 (ZMod 11)) : ℕ :=
  ((List.range paperCycles11.length).flatMap fun c =>
    (List.range (closedEdges (paperCycles11.getD c [])).length).filterMap fun p =>
      if (closedEdges (paperCycles11.getD c [])).getD p s(0, 0) = e then
        some (2 * c + p % 2)
      else none).headD 0

/-- The code table of the checked local colouring: index `4 x + (s - 1)` is the code of the edge
`{x, x + s}`, read from the printed cycles by `printedCode11`. -/
def printedTable11 : List ℕ :=
  (List.range 44).map fun idx =>
    printedCode11 s(((idx / 4 : ℕ) : ZMod 11),
      ((idx / 4 : ℕ) : ZMod 11) + ((idx % 4 + 1 : ℕ) : ZMod 11))

/-- The printed cycles give a 5-ecd with one cycle in each class. -/
theorem hasKECD_circFourSteps_eleven :
    Graph.HasKECD (Graph.ofSimpleGraph (CirculantFourSteps.circulantFourSteps (n := 11))) 5 :=
  MECD.Computational.C1234Check.hasKECD printedTable11 (by norm_num) (by decide +kernel)

end MECD.CirculantFourStepsPaper
