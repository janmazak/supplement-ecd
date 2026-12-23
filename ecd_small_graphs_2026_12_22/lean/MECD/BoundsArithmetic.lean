module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-! Paper-only arithmetic for the cycle-length obstruction. -/

namespace MECD

/-- Edge allowance from the paper's parity obstruction. -/
def parityEdgeCost (q Delta : Nat) : Nat :=
  2 * q * ((q - 1) ⌈/⌉ (Delta - 2))

/-- For positive palette sizes, the parity edge allowance is strictly
increasing in the palette size. -/
theorem parityEdgeCost_strictMono
    {q r Delta : Nat} (hDelta : 4 ≤ Delta)
    (hq : 1 ≤ q) (hqr : q < r) :
    parityEdgeCost q Delta < parityEdgeCost r Delta := by
  have hd : 0 < Delta - 2 := by omega
  let cq := (q - 1) ⌈/⌉ (Delta - 2)
  let cr := (r - 1) ⌈/⌉ (Delta - 2)
  have hceil : cq ≤ cr := by
    apply (ceilDiv_le_iff_le_smul hd).2
    have hcover : r - 1 ≤ (Delta - 2) * cr := by
      exact (ceilDiv_le_iff_le_smul hd).1 (Nat.le_refl cr)
    dsimp [cq]
    omega
  have hcpos : 0 < cr := by
    by_contra hc
    have hzero : cr = 0 := by omega
    have hcover : r - 1 ≤ (Delta - 2) * cr := by
      exact (ceilDiv_le_iff_le_smul hd).1 (Nat.le_refl cr)
    rw [hzero] at hcover
    omega
  by_cases hqone : q = 1
  · have hqceil : cq = 0 := by simp [cq, hqone]
    simp [parityEdgeCost, hqone]
    have hpos : 0 < r * cr := Nat.mul_pos (by omega) hcpos
    omega
  · have hqge2 : 2 ≤ q := by omega
    have hcqpos : 0 < cq := by
      by_contra hc
      have hzero : cq = 0 := by omega
      have hcover : q - 1 ≤ (Delta - 2) * cq := by
        exact (ceilDiv_le_iff_le_smul hd).1 (Nat.le_refl cq)
      rw [hzero] at hcover
      omega
    have hprod : q * cq < r * cr := by
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hqr hcqpos)
        (Nat.mul_le_mul_left r hceil)
    change 2 * q * cq < 2 * r * cr
    rw [Nat.mul_assoc 2 q cq, Nat.mul_assoc 2 r cr]
    exact Nat.mul_lt_mul_of_pos_left hprod (by omega)

/-- An even local degree bounded by `Delta` contributes at most half of the
`Delta - 2` allowance in the cycle-critical inequality. -/
theorem twice_half_degree_sub_one_le
    {degree Delta : Nat} (heven : Even degree)
    (hdegree : degree ≤ Delta) (hDelta : 4 ≤ Delta) :
    2 * (degree / 2 - 1) ≤ Delta - 2 := by
  rcases heven with ⟨r, hr⟩
  omega

/-- The 4-regular specialization of the parity edge bound, after substituting
the handshaking identity `m = 2 * n`. -/
theorem four_regular_bound_from_parity_edge_bound
    {k n : Nat}
    (h : 2 * k * ((k - 1) ⌈/⌉ 2) ≤ 2 * n) :
    k * ((k - 1) ⌈/⌉ 2) ≤ n := by
  have h' : 2 * (k * ((k - 1) ⌈/⌉ 2)) ≤ 2 * n := by
    simpa [Nat.mul_assoc] using h
  exact Nat.le_of_mul_le_mul_left h' (by decide)

/-- The quadratic conflict-counting inequality gives the first numerical
upper bound in the paper, with the integer square root expressing the floor. -/
theorem quadratic_bound_to_nat_sqrt
    {k S : Nat} (h : k * (k - 1) ≤ S) :
    k ≤ (1 + Nat.sqrt (1 + 4 * S)) / 2 := by
  by_cases hk : k = 0
  · simp [hk]
  have hkpos : 1 ≤ k := by omega
  let r := k - 1
  have hkr : k = r + 1 := by dsimp [r]; omega
  have hrS : (r + 1) * r ≤ S := by
    dsimp [r]
    rw [Nat.sub_add_cancel hkpos]
    exact h
  have htwice : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
  have hsq : (2 * k - 1) * (2 * k - 1) ≤ 1 + 4 * S := by
    calc
      (2 * k - 1) * (2 * k - 1) = (2 * r + 1) * (2 * r + 1) := by
        rw [hkr, htwice]
      _ ≤ 1 + 4 * S := by nlinarith [hrS]
  have hsqrt : 2 * k - 1 ≤ Nat.sqrt (1 + 4 * S) :=
    Nat.le_sqrt.mpr hsq
  have hdiv : 2 * k ≤ 1 + Nat.sqrt (1 + 4 * S) := by omega
  omega

/-- Candidate palette sizes allowed by the parity edge inequality, in a finite range. -/
def parityPaletteCandidates (Delta m : Nat) : Finset Nat :=
  (Finset.range (m + 2)).filter fun q =>
    1 ≤ q ∧ parityEdgeCost q Delta ≤ m

/-- The paper's `b(G)` (with `Delta = Delta(G)`, `m = |E(G)|`): the largest positive palette
size `q` with `2 q ⌈(q-1)/(Delta-2)⌉ ≤ m`. The range cutoff is harmless: for `Delta ≥ 4`
every admissible `q ≥ 2` satisfies `q ≤ m`, and `q = 1` is always admissible. -/
noncomputable def parityPaletteBound (Delta m : Nat) : Nat := by
  classical
  exact (parityPaletteCandidates Delta m).max' (by
    refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    constructor
    · omega
    · simp [parityEdgeCost])

/-- Characterisation of `parityPaletteBound`: a positive `q` is at most the bound exactly when
its parity edge allowance is at most `m`. -/
theorem parityPaletteBound_spec {Delta m q : Nat} (hDelta : 4 ≤ Delta)
    (hq : 1 ≤ q) :
    q ≤ parityPaletteBound Delta m ↔ parityEdgeCost q Delta ≤ m := by
  classical
  constructor
  · intro hqb
    have hmax := Finset.max'_mem (parityPaletteCandidates Delta m) (by
      refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
      constructor <;> simp [parityEdgeCost])
    have hbound : parityEdgeCost (parityPaletteBound Delta m) Delta ≤ m :=
      (Finset.mem_filter.mp hmax).2.2
    by_cases hEq : q = parityPaletteBound Delta m
    · simpa [hEq] using hbound
    · have hlt : q < parityPaletteBound Delta m := by omega
      have hmono := parityEdgeCost_strictMono hDelta hq hlt
      omega
  · intro hcost
    have hrangeBound : q ≤ m + 1 := by
      by_cases hqone : q = 1
      · omega
      · have hqtwo : 2 ≤ q := by omega
        have hd : 0 < Delta - 2 := by omega
        let c := (q - 1) ⌈/⌉ (Delta - 2)
        have hcpos : 1 ≤ c := by
          by_contra hc
          have hc0 : c = 0 := by omega
          have hcover : q - 1 ≤ (Delta - 2) * c := by
            exact (ceilDiv_le_iff_le_smul hd).1 (Nat.le_refl c)
          rw [hc0] at hcover
          omega
        have hcostLower : q ≤ parityEdgeCost q Delta := by
          change q ≤ 2 * q * c
          calc
            q ≤ 2 * q := by omega
            _ = (2 * q) * 1 := by omega
            _ ≤ (2 * q) * c := Nat.mul_le_mul_left _ hcpos
            _ = 2 * q * c := by omega
        omega
    have hrange : q ∈ Finset.range (m + 2) :=
      Finset.mem_range.mpr (by omega)
    have hmem : q ∈ parityPaletteCandidates Delta m :=
      Finset.mem_filter.mpr ⟨hrange, hq, hcost⟩
    exact Finset.le_max' _ _ hmem

end MECD
