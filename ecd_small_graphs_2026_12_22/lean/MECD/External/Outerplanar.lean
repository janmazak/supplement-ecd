module

public import SimpleECD.External.Outerplanar
public import MECD.Outerplanar
public import MECD.TreeDecomposition

@[expose] public section

/-!
## Outerplanar tree-decomposition input (E3b, for P11)

No new axiom. The approved input is the original axiom
`SimpleECD.External.outerplanar_finite_treeDecomposition_bagCard_three` (file
`SimpleECD/External/Outerplanar.lean`), unchanged. `MECD.SimpleOuterplanar` is the same predicate
as `SimpleECD.Outerplanar` (checked by `Iff.rfl` below), and the axiom is stated with
`MECD.TreeDecomposition`, so it applies without conversion.

The audit of `MECD.External.outerplanar_finite_treeDecomposition_bagCard_three` reports the original
`SimpleECD.External.outerplanar_finite_treeDecomposition_bagCard_three`.
-/

namespace MECD

/-- The MECD outerplanarity predicate coincides with the legacy one. -/
theorem simpleOuterplanar_iff_legacy {V : Type*} [Fintype V] (H : SimpleGraph V) :
    SimpleOuterplanar H ↔ SimpleECD.Outerplanar H := Iff.rfl

namespace External

/-- The approved outerplanar tree-decomposition input (the original axiom
`SimpleECD.External.outerplanar_finite_treeDecomposition_bagCard_three`). -/
theorem outerplanar_finite_treeDecomposition_bagCard_three
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (houter : MECD.SimpleOuterplanar H) :
    ∃ TD : MECD.TreeDecomposition H, ∀ x, (TD.bag x).card ≤ 3 :=
  SimpleECD.External.outerplanar_finite_treeDecomposition_bagCard_three H houter

end External

end MECD
