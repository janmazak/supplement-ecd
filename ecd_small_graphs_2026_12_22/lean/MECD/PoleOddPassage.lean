module

public import MECD.OddPassage

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# The odd-passage property of a pole (E4f, P16)

Paper: `prop:odd-pole-substitution`, the odd-passage property of a 4-pole. A piece `Q`
with a terminal set `T` has the odd-passage property when every partition of its edges into two
edge-disjoint vertex-simple paths joining four distinct terminals, plus a finite family of even
elementary cycles, has both paths of odd length. The definition quantifies over the paths of
`MECD.TwoPathEvenCyclePartition`, so parallel edges and digons are covered.

* `MECD.HasOddPassage Q T`: the property above.
* `MECD.hasOddPassage_of_k4`: the complete graph `K4` on `Fin 4` with all terminals has the
  property (nonvacuity: `OddPassage.lean`).
-/

namespace MECD

open Graph

universe u v

/-- The odd-passage property of a piece `Q` with terminal set `T`: in every partition of `E(Q)`
into two edge-disjoint paths with four distinct terminal ends in `T` and even cycles, both paths
have odd length. -/
def HasOddPassage {W : Type u} {F : Type v} (Q : Graph W F) (T : Set W) : Prop :=
  ∀ (a b c d : W), a ∈ T → b ∈ T → c ∈ T → d ∈ T →
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∀ P : TwoPathEvenCyclePartition Q a b c d, Odd P.path₁.length ∧ Odd P.path₂.length

/-- The complete graph on four vertices, with all four vertices as terminals, has the odd-passage
property. -/
theorem hasOddPassage_of_k4 {β : Type v} {G : Graph (Fin 4) β} [G.Simple]
    (hK4 : ∀ x y : Fin 4, x ≠ y → ∃ e, G.IsLink e x y) :
    HasOddPassage G Set.univ := by
  intro a b c d _ _ _ _ _ _ _ _ _ _ P
  exact k4_two_path_even_cycle_partition_odd hK4 P

end MECD
