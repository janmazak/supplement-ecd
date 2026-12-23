module

public import MECD.External.Outerplanar
public import MECD.TreeBounds
public import MECD.PaperUpperBounds

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# P11: the outerplanar ECD-index bound (paper `disc:planar-ecd-bounds`)

Loopless multigraph `G` with finite vertex set, outerplanar (`MECD.Outerplanar`, defined through the
underlying simple graph; see `MECD.Outerplanar`). The outerplanar tree-decomposition input gives
bags of size at most three; the bag-load bound of `MECD.TreeBounds` then gives `k <= 3 Delta/2`,
that is `2 k <= 3 Delta` (no parity assumption is needed for this form).
-/

namespace MECD

open Graph
open scoped Classical

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Paper P11, `disc:planar-ecd-bounds`: an outerplanar loopless multigraph with finite vertex set
and an ecd of index `k` and maximum degree `Δ` satisfies `k <= 3 Δ / 2`, i.e. `2 k <= 3 Δ`. -/
theorem P11_outerplanar_ecd_bound [Fintype V(G)] {k Δ : ℕ} (hk : Graph.IsECDIndex G k)
    (hΔ : IsMaxDegree G Δ) (houter : Outerplanar G) : 2 * k ≤ 3 * Δ := by
  have : G.Loopless := loopless_of_isECDIndex hk
  obtain ⟨TD, hbag⟩ :=
    External.outerplanar_finite_treeDecomposition_bagCard_three G.toSimpleGraph houter
  have hle : ∀ x, TD.weightedBagLoad x ≤ 3 * (Δ / 2) := fun x =>
    (weightedBagLoad_le_card_mul TD hΔ.1 x).trans (Nat.mul_le_mul_right _ (hbag x))
  have hk3 : k ≤ 3 * (Δ / 2) := ecdIndex_le_of_bag_loads hk TD hle
  omega

end MECD
