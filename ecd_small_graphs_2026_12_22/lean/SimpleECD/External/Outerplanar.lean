module

public import SimpleECD.Outerplanar
public import MECD.TreeDecomposition

@[expose] public section

/-!
## Outerplanar tree-decomposition input

For the outerplanar bound in P11 we use the fact that every finite
outerplanar graph has treewidth at most 2. See H. L. Bodlaender,
"A tourist guide through treewidth", Acta Cybernetica 11 (1993),
Section 3.

The premise is the native finite simple-graph circular-order predicate `SimpleECD.Outerplanar`
(`SimpleECD/Outerplanar.lean`); the conclusion is the tree decomposition structure
`MECD.TreeDecomposition`. The conclusion contains no ECD, colouring, or target-bound field. The
ECD-specific application is proved in `MECD/OuterplanarECD.lean`.
-/

namespace SimpleECD.External

/-- Standard fact (Bodlaender 1993, Section 3: outerplanar graphs have treewidth at most 2): every
finite simple outerplanar graph has a finite tree decomposition with bags of size at most three. -/
axiom outerplanar_finite_treeDecomposition_bagCard_three
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (houter : Outerplanar G) :
    ∃ TD : MECD.TreeDecomposition G, ∀ x, (TD.bag x).card ≤ 3

end SimpleECD.External
