module

public import MECD.Degree
public import MECD.PaperUpperBounds
public import MECD.SharedLemmas.SharedLemmasE3

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Elementary index bounds in paper scope (P03, `prop:elementary-ecd-bounds`)

Paper-facing wrapper. Loopless multigraph `G` with an ecd: the ecd index `k` (minimum over
palettes) satisfies `Delta / 2 <= k <= |E(G)| / 2`, i.e. `Delta ⌈/⌉ 2 <= k` and `2 k <= |E(G)|`.
The proofs are E1's `MECD.elementary_ecd_bounds_of_decomposition` and `MECD.kecd_degree_bound`
(the duplicate `P03Bounds` of E3 was removed); this file only converts `Nat.card` to `Set.ncard`
and the maximum degree to `Delta ⌈/⌉ 2`.
-/

namespace MECD

open Graph
open scoped Classical

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Paper P03 with a minimal index: an actual ecd gives a minimum index `k` with
`Delta ⌈/⌉ 2 <= k` and `2 k <= |E(G)|`, where `Delta` is the maximum degree. -/
theorem P03_ecd_index_bounds (D : Graph.EvenCycleDecomposition G) {Δ : ℕ}
    (hΔ : IsMaxDegree G Δ) :
    ∃ k, Graph.IsECDIndex G k ∧ Δ ⌈/⌉ 2 ≤ k ∧ 2 * k ≤ Set.ncard E(G) := by
  have : G.Loopless := ⟨fun _ _ h => D.loopless h⟩
  obtain ⟨k, hk, _, hkE⟩ := elementary_ecd_bounds_of_decomposition D
  refine ⟨k, hk, ?_, ?_⟩
  · obtain ⟨x, _, hxd⟩ := hΔ.2
    have hx : G.degree x ≤ 2 * k := kecd_degree_bound hk.1 x
    have hΔk : Δ ≤ 2 * k := by omega
    exact (ceilDiv_le_iff_le_smul (by norm_num : 0 < 2)).2 hΔk
  · have hc : Nat.card E(G) = Set.ncard E(G) := Nat.card_coe_set_eq _
    rw [hc] at hkE
    omega

end MECD
