module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-! Linear systems over `ZMod 2` with two variables in each equation. -/

namespace MECD.CubicLine

/-- A `ZMod 2`-valued weight `a` on `I` only sees the indices where it takes the value `1`. -/
theorem sum_mul_eq_sum_filter_one {I : Type*} [Fintype I] [DecidableEq I] (a g : I → ZMod 2) :
    ∑ i, g i * a i = ∑ i ∈ Finset.univ.filter (fun i => a i = 1), g i := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hai : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hai (a i) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- The system `c (u i) + c (w i) = b i` over `ZMod 2` is solvable if `b` sums to zero over every
set of equations whose left-hand sides cancel. -/
theorem exists_solution {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    (u w : I → X) (b : I → ZMod 2)
    (h : ∀ S : Finset I, (∀ x, Even ((S.filter fun i => u i = x).card +
      (S.filter fun i => w i = x).card)) → ∑ i ∈ S, b i = 0) :
    ∃ c : X → ZMod 2, ∀ i, c (u i) + c (w i) = b i := by
  -- the linear map `c ↦ (i ↦ c (u i) + c (w i))`
  let P : I → ((X → ZMod 2) →ₗ[ZMod 2] ZMod 2) :=
    fun i => LinearMap.proj (R := ZMod 2) (φ := fun _ : X => ZMod 2) (u i) +
      LinearMap.proj (R := ZMod 2) (φ := fun _ : X => ZMod 2) (w i)
  let L : (X → ZMod 2) →ₗ[ZMod 2] (I → ZMod 2) := LinearMap.pi P
  have hL : ∀ (c : X → ZMod 2) (i : I), L c i = c (u i) + c (w i) := fun _ _ => rfl
  suffices hb : b ∈ LinearMap.range L by
    obtain ⟨c, hc⟩ := hb
    exact ⟨c, fun i => (hL c i).symm.trans (congrFun hc i)⟩
  by_contra hb
  -- a functional on `I → ZMod 2` vanishing on the range of `L` but not on `b`
  obtain ⟨φ, hφb, hφL⟩ := Submodule.exists_le_ker_of_notMem hb
  have hvan : ∀ y ∈ LinearMap.range L, φ y = 0 := fun y hy => LinearMap.mem_ker.mp (hφL hy)
  obtain ⟨a, ha⟩ : ∃ a : I → ZMod 2, ∀ i, a i = φ (fun j => if i = j then 1 else 0) :=
    ⟨_, fun i => rfl⟩
  have hφ : ∀ y : I → ZMod 2, φ y = ∑ i, y i * a i := by
    intro y
    rw [LinearMap.pi_apply_eq_sum_univ φ y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, ha]
  -- the index set `S` of the functional `φ`
  let S : Finset I := Finset.univ.filter (fun i => a i = 1)
  have key : ∀ x : X, Even ((S.filter fun i => u i = x).card +
      (S.filter fun i => w i = x).card) := by
    intro x
    have h0 := hvan (L fun j => if j = x then 1 else 0) (LinearMap.mem_range_self L _)
    rw [hφ] at h0
    simp only [hL] at h0
    rw [sum_mul_eq_sum_filter_one] at h0
    have h0' : ∑ i ∈ S, ((if u i = x then 1 else 0) + (if w i = x then 1 else 0) : ZMod 2) = 0 :=
      h0
    have h1 : ((S.filter fun i => u i = x).card : ZMod 2) +
        (S.filter fun i => w i = x).card = 0 := by
      rw [← h0', Finset.sum_add_distrib]
      simp [Finset.sum_boole]
    rw [← ZMod.natCast_eq_zero_iff_even]
    push_cast
    exact h1
  have hS := h S key
  have hb' : φ b = 0 := by
    rw [hφ, sum_mul_eq_sum_filter_one]
    exact hS
  exact hφb hb'

end MECD.CubicLine
