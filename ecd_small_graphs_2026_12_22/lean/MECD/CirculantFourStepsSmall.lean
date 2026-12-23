module

public import MECD.CirculantFourSteps
public import MECD.CirculantGenerators
public import MECD.Computational.SmallCirculants
public import MECD.RegularOddOrderECD
public import MECD.SharedLemmas.SharedLemmasE5fSimpleDegree
public import Mathlib.Tactic.Common

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-! The exact index-five result on the finitely verified small odd orders.
The upper bound is the derived computational input
`MECD.Computational.hasKECD_five_circulantFourSteps_oddOrder_small`; the lower bound follows from
odd order and the degree-eight property. -/

namespace MECD.CirculantFourStepsSmall

open SimpleGraph

/-- The `C_n(1,2,3,4)` is 8-regular whenever `n ≥ 9`. The proof reflects the actual four positive
generators and their four distinct negatives into Mathlib's native circulant graph. -/
theorem circulantFourSteps_degree_eight (n : Nat) [NeZero n]
    (hn : 9 ≤ n) (v : ZMod n) :
    (MECD.CirculantFourSteps.circulantFourSteps (n := n)).degree v = 8 := by
  classical
  let g : Fin 4 → Nat := fun i => i.val + 1
  have hginj : Function.Injective g := by
    intro i j hij
    apply Fin.ext
    dsimp [g] at hij
    omega
  have hgpos : ∀ i, 0 < g i := by
    intro i
    dsimp [g]
    omega
  have hghalf : ∀ i, 2 * g i < n := by
    intro i
    have hi : i.val < 4 := i.isLt
    dsimp [g]
    omega
  have hsteps : Set.range (fun i : Fin 4 => (g i : ZMod n)) =
      ({(1 : ZMod n), 2, 3, 4} : Set (ZMod n)) := by
    ext z
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [g]
    · intro hz
      rcases hz with hz | hz | hz | hz
      · exact ⟨0, by simpa [g] using hz.symm⟩
      · exact ⟨1, by simpa [g] using hz.symm⟩
      · exact ⟨2, by simpa [g] using hz.symm⟩
      · exact ⟨3, by simpa [g] using hz.symm⟩
  let R : SimpleGraph (ZMod n) := SimpleGraph.circulantGraph
    (Set.range fun i : Fin 4 => (g i : ZMod n))
  have hgen := MECD.circulant_natCast_generator_degree g hginj hgpos hghalf v
  have hgenNat : Nat.card (R.neighborSet v) = 8 := by
    rw [Nat.card_eq_fintype_card, R.card_neighborSet_eq_degree]
    simpa [R] using hgen
  have hneighbors : (MECD.CirculantFourSteps.circulantFourSteps (n := n)).neighborSet v =
      R.neighborSet v := by
    ext w
    simp [R, MECD.CirculantFourSteps.circulantFourSteps, SimpleGraph.circulantGraph, hsteps]
  rw [← (MECD.CirculantFourSteps.circulantFourSteps (n := n)).card_neighborSet_eq_degree]
  rw [← Nat.card_eq_fintype_card, hneighbors]
  exact hgenNat

/-- The exact ECD index of the four-step circulant on the shared graph is five for odd orders
9 through 23. -/
theorem isECDIndex_circFourSteps_small (n : Nat) [NeZero n]
    (hodd : Odd n) (hlo : 9 ≤ n) (hhi : n ≤ 23) :
    Graph.IsECDIndex (Graph.ofSimpleGraph (MECD.CirculantFourSteps.circulantFourSteps (n := n))) 5 := by
  have hupper := MECD.Computational.hasKECD_five_circulantFourSteps_oddOrder_small n hodd hlo hhi
  refine ⟨hupper, ?_⟩
  intro k hk
  have hlower := MECD.ecdIndex_ge_halfDegree_add_one_of_odd_order_of_fourRegular
    (G := Graph.ofSimpleGraph (MECD.CirculantFourSteps.circulantFourSteps (n := n)))
    (r := 2) (by decide) (Set.toFinite _)
    (fun v _ => by
      rw [Graph.degree_ofSimpleGraph, circulantFourSteps_degree_eight n hlo v])
    (by simpa using hodd)
  have hindex := Graph.ecdIndex_le_of_hasKECD hk
  rcases hlower with htop | hbound
  · rw [htop] at hindex
    have htople : (⊤ : ℕ∞) ≤ (k : ℕ∞) := hindex
    exact False.elim (ENat.natCast_ne_top k (le_antisymm htople le_top).symm)
  · have hbound' : ((5 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := le_trans hbound hindex
    exact_mod_cast hbound'

end MECD.CirculantFourStepsSmall
