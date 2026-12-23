module

public import MECD.CirculantFourStepsPaper
public import MECD.CirculantFourStepsSmall
public import Mathlib.Tactic.Common

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-! The ecd index of `C_n(1,2,3,4)` for odd `n ≥ 9` (paper `thm:circulant-1234`, P23), with the case
split of the paper: the rotation argument for `n ≥ 13`, the printed cycles for `n = 11`
(`MECD.CirculantFourStepsPaper`), and `K_9` for `n = 9`. For `K_9` the paper cites the solution of
Alspach's conjecture; here a stored five-class colouring is checked instead, so no external input is
used. -/

namespace MECD.CirculantFourStepsIndex

open Graph

/-- The upper bound: a five-class ecd of `C_n(1,2,3,4)` for every odd `n ≥ 9`. -/
theorem hasKECD_circFourSteps_odd_ge_nine {n : ℕ} [NeZero n] (hn : 9 ≤ n) (hodd : Odd n) :
    Graph.HasKECD (Graph.ofSimpleGraph (MECD.CirculantFourSteps.circulantFourSteps (n := n))) 5 := by
  by_cases h13 : 13 ≤ n
  · exact MECD.CirculantFourStepsPaper.hasKECD_circFourSteps_odd_ge_thirteen h13 hodd
  · by_cases h11 : n = 11
    · subst h11
      exact MECD.CirculantFourStepsPaper.hasKECD_circFourSteps_eleven
    · exact MECD.Computational.hasKECD_five_circulantFourSteps_oddOrder_small n hodd hn (by omega)

/-- The P23 result for all odd `n ≥ 9`: `C_n(1,2,3,4)` has ecd index five. The lower bound holds
because the graph is 8-regular of odd order. -/
theorem isECDIndex_circFourSteps_odd_ge_nine {n : ℕ} [NeZero n] (hn : 9 ≤ n) (hodd : Odd n) :
    Graph.IsECDIndex (Graph.ofSimpleGraph (MECD.CirculantFourSteps.circulantFourSteps (n := n))) 5 := by
  refine ⟨hasKECD_circFourSteps_odd_ge_nine hn hodd, ?_⟩
  intro k hk
  have hlower := MECD.ecdIndex_ge_halfDegree_add_one_of_odd_order_of_fourRegular
    (G := Graph.ofSimpleGraph (MECD.CirculantFourSteps.circulantFourSteps (n := n)))
    (r := 2) (by decide) (Set.toFinite _)
    (fun v _ => by
      rw [Graph.degree_ofSimpleGraph,
        MECD.CirculantFourStepsSmall.circulantFourSteps_degree_eight n hn v])
    (by simpa using hodd)
  have hindex := Graph.ecdIndex_le_of_hasKECD hk
  rcases hlower with htop | hbound
  · rw [htop] at hindex
    have htople : (⊤ : ℕ∞) ≤ (k : ℕ∞) := hindex
    exact False.elim (ENat.natCast_ne_top k (le_antisymm htople le_top).symm)
  · have hbound' : ((5 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := le_trans hbound hindex
    exact_mod_cast hbound'

end MECD.CirculantFourStepsIndex
