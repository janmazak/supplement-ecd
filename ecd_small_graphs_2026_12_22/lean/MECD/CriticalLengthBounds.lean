module

public import MECD.SparseCounting
public import MECD.EvenGirth
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Tactic.Ring

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Arithmetic consequences of the critical conflict-neighbourhood bound

Cycles of a decomposition are indexed by
`Fin D.count`; sums over a cycle's vertex support are sums over the finite ambient type.
-/

namespace MECD

open Graph

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- A set of cycles of length at least `L` has at most `|E| / L` members. -/
theorem length_mul_card_subset_le_edge_card (D : Graph.EvenCycleDecomposition G)
    (S : Finset (Fin D.count)) (L : ℕ)
    (hlength : ∀ i ∈ S, L ≤ (D.cycles i).walk.length) :
    L * S.card ≤ Nat.card E(G) := by
  have hlower : ∑ _i ∈ S, L ≤ ∑ i ∈ S, (D.cycles i).walk.length :=
    Finset.sum_le_sum fun i hi => hlength i hi
  have hconst : ∑ _i ∈ S, L = S.card * L := Finset.sum_const_nat (fun _ _ => rfl)
  have hupper : ∑ i ∈ S, (D.cycles i).walk.length ≤ Nat.card E(G) := by
    rw [card_edgeSet_eq_sum_lengths D]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun _ _ _ => Nat.zero_le _)
  rw [hconst] at hlower
  rw [Nat.mul_comm]
  exact hlower.trans hupper

theorem twice_ceilDiv_le_of_even_length_of_mul_bound
    {a d length : ℕ} (hd : 0 < d)
    (heven : ∃ t : ℕ, length = 2 * t)
    (hbound : 2 * a ≤ d * length) :
    2 * (a ⌈/⌉ d) ≤ length := by
  obtain ⟨t, ht⟩ := heven
  rw [ht] at hbound ⊢
  have hnorm : d * (2 * t) = 2 * (d * t) := by ring
  rw [hnorm] at hbound
  have ha : a ≤ d * t := (Nat.le_of_mul_le_mul_left hbound) (by decide)
  have hc : a ⌈/⌉ d ≤ t := (ceilDiv_le_iff_le_smul hd).2 (by simpa using ha)
  omega

open Classical in
/-- Critical-neighbourhood bound for one cycle of a decomposition of a loopless multigraph with
maximum degree `Delta ≥ 4`. -/
theorem twice_ceilDiv_le_of_critical_degree_sum [Fintype α]
    (D : Graph.EvenCycleDecomposition G) (i : Fin D.count)
    (k Delta : ℕ) (hDelta : 4 ≤ Delta)
    (hdegree : ∀ v, G.degree v ≤ Delta)
    (hcritical : k - 1 ≤ ∑ v ∈ Finset.univ.filter (fun v => v ∈ (D.cycles i).vertexSupport),
      (G.degree v / 2 - 1)) :
    2 * ((k - 1) ⌈/⌉ (Delta - 2)) ≤ (D.cycles i).walk.length := by
  have hcard := vertexSupport_filter_card (D.cycles i)
  have hsum : ∑ v ∈ Finset.univ.filter (fun v => v ∈ (D.cycles i).vertexSupport),
      (G.degree v / 2 - 1) ≤
        (Finset.univ.filter (fun v => v ∈ (D.cycles i).vertexSupport)).card * (Delta / 2 - 1) := by
    calc ∑ v ∈ Finset.univ.filter (fun v => v ∈ (D.cycles i).vertexSupport),
          (G.degree v / 2 - 1)
        ≤ ∑ _v ∈ Finset.univ.filter (fun v => v ∈ (D.cycles i).vertexSupport), (Delta / 2 - 1) :=
          Finset.sum_le_sum fun v _ => by
            have := hdegree v
            omega
      _ = (Finset.univ.filter (fun v => v ∈ (D.cycles i).vertexSupport)).card * (Delta / 2 - 1) :=
          Finset.sum_const_nat (fun _ _ => rfl)
  rw [hcard] at hsum
  have hprod := Nat.mul_le_mul_left 2 (Nat.le_trans hcritical hsum)
  have hfac : 2 * (Delta / 2 - 1) ≤ Delta - 2 := by omega
  have hlength : 2 * (k - 1) ≤ (Delta - 2) * (D.cycles i).walk.length := by
    calc 2 * (k - 1) ≤ 2 * ((D.cycles i).walk.length * (Delta / 2 - 1)) := hprod
      _ = (D.cycles i).walk.length * (2 * (Delta / 2 - 1)) := by ring
      _ ≤ (D.cycles i).walk.length * (Delta - 2) := Nat.mul_le_mul_left _ hfac
      _ = (Delta - 2) * (D.cycles i).walk.length := Nat.mul_comm _ _
  exact twice_ceilDiv_le_of_even_length_of_mul_bound (by omega)
    (by obtain ⟨t, ht⟩ := D.even i; exact ⟨t, by omega⟩) hlength

end MECD
