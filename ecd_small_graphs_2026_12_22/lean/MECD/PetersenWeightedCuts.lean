module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Tactic.Common
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Basic

@[expose] public section

set_option maxRecDepth 32768

/-! Finite cut profile of the standard 10-vertex Petersen incidence graph. -/

namespace MECD

/-- The five outer pentagon edges, with vertices labelled 0 through 4. -/
def petersenOuterEdges : List (Fin 10 × Fin 10) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]

/-- The five inner-star edges, with vertices labelled 5 through 9. -/
def petersenInnerEdges : List (Fin 10 × Fin 10) :=
  [(5, 7), (6, 8), (7, 9), (8, 5), (9, 6)]

/-- The five spokes joining corresponding outer and inner vertices. -/
def petersenSpokeEdges : List (Fin 10 × Fin 10) :=
  [(0, 5), (1, 6), (2, 7), (3, 8), (4, 9)]

/-- Number of edges in a listed incidence vertex-edge family crossing a Boolean cut. -/
def petersenCrossingCount (A : Fin 10 → Bool)
    (edges : List (Fin 10 × Fin 10)) : Nat :=
  (edges.filter fun e => decide (A e.1 ≠ A e.2)).length

/-- Number of crossing outer and inner Petersen edges. -/
def petersenInternalCutCount (A : Fin 10 → Bool) : Nat :=
  petersenCrossingCount A (petersenOuterEdges ++ petersenInnerEdges)

/-- Number of crossing Petersen spokes. -/
def petersenSpokeCutCount (A : Fin 10 → Bool) : Nat :=
  petersenCrossingCount A petersenSpokeEdges

/-- A cut is nonconstant if it separates at least two of the ten incidence vertices. -/
def PetersenNonconstantCut (A : Fin 10 → Bool) : Prop :=
  ¬ ∀ i, A i = A 0

/-- Vertices on the true side of a Boolean cut. -/
def petersenCutVertices (A : Fin 10 → Bool) : Finset (Fin 10) :=
  Finset.univ.filter fun i => A i = true

/-- Crossing count for a vertex subset, used to make the finite verification
range over the explicit 1024 subsets rather than a function-space instance. -/
def petersenSetCrossingCount (S : Finset (Fin 10))
    (edges : List (Fin 10 × Fin 10)) : Nat :=
  (edges.filter fun e => decide ((e.1 ∈ S) ≠ (e.2 ∈ S))).length

def petersenSetInternalCutCount (S : Finset (Fin 10)) : Nat :=
  petersenSetCrossingCount S (petersenOuterEdges ++ petersenInnerEdges)

def petersenSetSpokeCutCount (S : Finset (Fin 10)) : Nat :=
  petersenSetCrossingCount S petersenSpokeEdges

/-- The promised profile over all nonempty proper vertex cuts. -/
theorem petersen_set_weighted_cut_profile (S : Finset (Fin 10))
    (hS : 0 < S.card ∧ S.card < 10) :
    petersenSetInternalCutCount S % 2 = 0 ∧
      (petersenSetInternalCutCount S = 0 → petersenSetSpokeCutCount S = 5) ∧
      (petersenSetInternalCutCount S = 2 → 1 ≤ petersenSetSpokeCutCount S) := by
  revert hS S
  decide

/-- Equivalent pairwise formulation, convenient when deriving the cut from
external combinatorial data. -/
theorem petersenNonconstantCut_iff_exists_pair (A : Fin 10 → Bool) :
    PetersenNonconstantCut A ↔ ∃ i j, A i ≠ A j := by
  constructor
  · intro h
    by_contra hn
    apply h
    intro i
    by_contra hne
    exact hn ⟨i, 0, hne⟩
  · rintro ⟨i, j, hij⟩ hconst
    exact hij ((hconst i).trans (hconst j).symm)

/-- Exhaustive finite cut profile for the literal outer-pentagon, inner-star,
and spoke edge families above. -/
theorem petersen_weighted_cut_profile (A : Fin 10 → Bool)
    (hA : PetersenNonconstantCut A) :
    petersenInternalCutCount A % 2 = 0 ∧
      (petersenInternalCutCount A = 0 → petersenSpokeCutCount A = 5) ∧
      (petersenInternalCutCount A = 2 → 1 ≤ petersenSpokeCutCount A) := by
  let S := petersenCutVertices A
  have hS : 0 < S.card ∧ S.card < 10 := by
    constructor
    · have hnonempty : S.Nonempty := by
        by_contra hn
        have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
        apply hA
        intro i
        have hfalse : ∀ j, A j = false := by
          intro j
          by_cases ht : A j = true
          · have hj : j ∈ S := by simp [S, petersenCutVertices, ht]
            rw [hempty] at hj
            simp at hj
          · cases hval : A j <;> simp_all
        exact (hfalse i).trans (hfalse 0).symm
      exact Finset.card_pos.mpr hnonempty
    · have hnotfull : S ≠ Finset.univ := by
        intro hEq
        by_cases h0 : A 0 = true
        · have hall : ∀ i, A i = true := by
            intro i
            by_contra hi
            have himiss : i ∉ S := by simp [S, petersenCutVertices, hi]
            have himem : i ∈ S := by rw [hEq]; simp
            exact himiss himem
          apply hA
          intro i
          exact (hall i).trans h0.symm
        · have hmem : (0 : Fin 10) ∈ S := by rw [hEq]; simp
          have htrue : A 0 = true := by
            simpa [S, petersenCutVertices] using hmem
          exact h0 htrue
      have hssub : S ⊂ Finset.univ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hnotfull⟩
      have hlt := Finset.card_lt_card hssub
      simpa using hlt
  have hprofile := petersen_set_weighted_cut_profile S hS
  have hcounts₁ : petersenInternalCutCount A = petersenSetInternalCutCount S := by
    simp [petersenInternalCutCount, petersenSetInternalCutCount,
      petersenCrossingCount, petersenSetCrossingCount, S, petersenCutVertices,
      Finset.mem_filter]
  have hcounts₂ : petersenSpokeCutCount A = petersenSetSpokeCutCount S := by
    simp [petersenSpokeCutCount, petersenSetSpokeCutCount,
      petersenCrossingCount, petersenSetCrossingCount, S, petersenCutVertices,
      Finset.mem_filter]
  rw [← hcounts₁, ← hcounts₂] at hprofile
  exact hprofile

/-- Every nonconstant cut of the Petersen incidence graph has weighted boundary at
least `d` under the three scalar inequalities used in the uniform incidence vertex bound. -/
theorem petersen_weighted_cut_lower_bound (A : Fin 10 → Bool)
    (hA : PetersenNonconstantCut A)
    (a b d : Nat) (hd : d = 2 * a + b)
    (ha : d ≤ 4 * a) (hb : d ≤ 5 * b) :
    d ≤ a * petersenInternalCutCount A + b * petersenSpokeCutCount A := by
  have hprofile := petersen_weighted_cut_profile A hA
  rcases hprofile with ⟨hEven, hzero, htwo⟩
  by_cases hx0 : petersenInternalCutCount A = 0
  · rw [hx0, hzero hx0]
    simpa [Nat.mul_comm] using hb
  · by_cases hx2 : petersenInternalCutCount A = 2
    · have hy : 1 ≤ petersenSpokeCutCount A := htwo hx2
      rw [hx2]
      calc
        d = 2 * a + b := hd
        _ ≤ 2 * a + b * petersenSpokeCutCount A := by
          simpa [Nat.mul_one] using
            Nat.add_le_add_left (Nat.mul_le_mul_left b hy) (2 * a)
        _ = a * 2 + b * petersenSpokeCutCount A := by omega
    · have hx4 : 4 ≤ petersenInternalCutCount A := by
        have hmod := hEven
        omega
      calc
        d ≤ 4 * a := ha
        _ ≤ a * petersenInternalCutCount A := by
          nlinarith
        _ ≤ a * petersenInternalCutCount A +
            b * petersenSpokeCutCount A := Nat.le_add_right _ _

end MECD
