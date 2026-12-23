module

public import MECD.Core
public import MECD.SharedLemmas.SharedLemmasE1
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Elementary ecd bounds on shared multigraphs

The edge set of an even-cycle decomposition is
partitioned by its cycles, so the edge count is the sum of the cycle lengths; every even cycle has
length at least two, which gives `2 * count ≤ |E|`. No finiteness hypothesis is needed: the
decomposition itself exhibits `E(G)` as a finite image.
-/

namespace MECD

open Graph

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

theorem hasKECD_count (D : Graph.EvenCycleDecomposition G) : Graph.HasKECD G D.count := by
  refine ⟨D, fun i => i, ?_⟩
  intro i j hij heq
  exact (hij heq).elim

theorem ecd_index_upper_edge_bound {k : ℕ} (h : Graph.IsECDIndex G k) :
    k ≤ Nat.card E(G) / 2 := by
  obtain ⟨D, _, _⟩ := h.1
  have hle : k ≤ D.count := h.2 _ (hasKECD_count D)
  have hcard := two_mul_count_le D
  omega

theorem exists_ecd_index_of_decomposition (D : Graph.EvenCycleDecomposition G) :
    ∃ k : ℕ, Graph.IsECDIndex G k := by
  classical
  have h : ∃ k : ℕ, Graph.HasKECD G k := ⟨D.count, hasKECD_count D⟩
  refine ⟨Nat.find h, Nat.find_spec h, fun l hl => Nat.find_min' h hl⟩

end MECD
