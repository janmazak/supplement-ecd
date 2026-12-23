module

public import MECD.GraphConnectivity
public import MECD.SparseCounting

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Sparse degree upper bound for connected decomposed multigraphs

The vertex set is the whole ambient type `α`
(`V(G) = Set.univ`), `α` has at least two elements, and `G` is connected in
its underlying simple graph. Then every vertex has degree at least two and the sparse statistic is
at most `(Δ / 2) * (|E| - |V|)`.
-/

namespace MECD

open Graph

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

theorem ecd_sparse_degree_upper_bound [Fintype α] [G.Loopless]
    (D : Graph.EvenCycleDecomposition G) (hconn : G.toSimpleGraph.Connected)
    (hV : V(G) = Set.univ) (horder : 2 ≤ Fintype.card α) :
    sparseDegreeStatistic G ≤
      (maxDegreeFin G / 2) * (Nat.card E(G) - Fintype.card α) := by
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  have hnt : V(G).Nontrivial := by
    apply Set.nontrivial_of_mem_mem_ne (x := x) (y := y)
    · rw [hV]; exact Set.mem_univ x
    · rw [hV]; exact Set.mem_univ y
    · exact hxy
  have hmin : ∀ v : α, 2 ≤ G.degree v := fun v =>
    degree_ge_two_of_connected D hconn hnt v (by rw [hV]; exact Set.mem_univ v)
  exact sparseDegreeStatistic_le_maxDegreeFin_half_mul_edge_surplus D hmin

end MECD
