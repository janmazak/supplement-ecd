module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-! Small arithmetic consequences used by the expansion and complete-line-graph
arguments. Graph constructions and their semantic correctness live elsewhere. -/
namespace MECD

theorem weightedSeed_colour_counts_impossible (x0 x1 x4 : ℕ)
    (h01 : x0 + x1 = 2) (h04 : x0 + x4 = 2) (h14 : x1 + x4 = 1) :
    False := by
  omega

theorem odd_product_of_odd_factors {a b : ℕ} (ha : Odd a) (hb : Odd b) :
    Odd (a * b) := by
  rcases ha with ⟨i, rfl⟩
  rcases hb with ⟨j, rfl⟩
  refine ⟨2 * i * j + i + j, ?_⟩
  ring

theorem complete_line_graph_edge_count_odd_factorization (k : ℕ) :
    (4 * k + 3) * (2 * k + 1) * (4 * k + 1) =
      (4 * k + 1) * ((4 * k + 3) * (2 * k + 1)) := by
  ring

/-- E01: the expansion edge count `m + n*d*(d-1)` simplifies to `(2*d-1)*m`
whenever `2*m = d*n`. Ordinary truncated subtraction is used in `d-1`, so the
degenerate case `d = 0` is handled separately. -/
theorem E01_expansion_edge_count (d n m : ℕ) (h : 2 * m = d * n) :
    m + n * d * (d - 1) = (2 * d - 1) * m := by
  rcases d with _ | e
  · simp only [Nat.zero_mul] at h
    have hm : m = 0 := by omega
    subst hm
    simp
  · have hsub : e + 1 - 1 = e := by omega
    have hdouble : 2 * (e + 1) - 1 = 2 * e + 1 := by omega
    rw [hsub, hdouble]
    have hmul : n * (e + 1) = 2 * m := by
      rw [Nat.mul_comm n]
      exact h.symm
    calc
      m + n * (e + 1) * e = m + 2 * m * e := by rw [hmul]
      _ = (2 * e + 1) * m := by ring

/-- E02: the expansion multiplier `2*d-1` is odd for `d >= 1`, so it does not
change the parity of `m`. -/
theorem E02_expansion_edge_count_parity (d m : ℕ) (hd : 1 ≤ d) :
    Iff (Odd ((2 * d - 1) * m)) (Odd m) := by
  have h2 : Odd (2 * d - 1) := ⟨d - 1, by omega⟩
  rw [Nat.odd_mul]
  exact ⟨fun h => h.2, fun hm => ⟨h2, hm⟩⟩

/-- E03: the factored edge count of the complete-graph line graph in the paper (Ref: "yet its line graph has no ecd") is odd. -/
theorem E03_complete_line_graph_edges_odd (k : ℕ) :
    Odd ((4 * k + 3) * (2 * k + 1) * (4 * k + 1)) := by
  have h1 : Odd (4 * k + 3) := ⟨2 * k + 1, by ring⟩
  have h2 : Odd (2 * k + 1) := ⟨k, by ring⟩
  have h3 : Odd (4 * k + 1) := ⟨2 * k, by ring⟩
  exact odd_product_of_odd_factors (odd_product_of_odd_factors h1 h2) h3

end MECD
