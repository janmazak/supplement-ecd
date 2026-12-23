module

public import MECD.External.Alspach
public import MECD.RegularOddOrderECD
public import MECD.SharedLemmas.SharedLemmasE5fSimpleDegree

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# The ecd index of complete graphs of order `4n+1` on the shared graph (E5i, paper P24)

The upper bound uses Alspach's ordinary
cycle-decomposition input, shared form `MECD.External.alspach_complete_hasKECD`, with cycles of
lengths `4n` (`2n` of them) and `2n` (one of them), each cycle coloured separately. The lower bound
is the shared odd-order theorem `MECD.ecdIndex_ge_halfDegree_add_one_of_odd_order_of_fourRegular`.
-/

namespace MECD.CompleteGraphIndex

open Graph

/-- The explicit cycle-length list used in the Alspach specialization. -/
def completeGraphECDLengths (n : ℕ) : List ℕ :=
  List.replicate (2 * n) (4 * n) ++ [2 * n]

theorem completeGraphECDLengths_length (n : ℕ) :
    (completeGraphECDLengths n).length = 2 * n + 1 := by
  simp [completeGraphECDLengths]

/-- Every listed length is one of `4n`, `2n`. -/
theorem completeGraphECDLengths_mem {n : ℕ} {l : ℕ} (hl : l ∈ completeGraphECDLengths n) :
    l = 4 * n ∨ l = 2 * n := by
  simp only [completeGraphECDLengths, List.mem_append, List.mem_replicate, List.mem_singleton] at hl
  rcases hl with ⟨_, h⟩ | h
  · exact Or.inl h
  · exact Or.inr h

theorem completeGraphECDLengths_get (n : ℕ) (i : Fin (completeGraphECDLengths n).length) :
    (completeGraphECDLengths n).get i = 4 * n ∨ (completeGraphECDLengths n).get i = 2 * n :=
  completeGraphECDLengths_mem (List.get_mem _ _)

theorem completeGraphECDLengths_lower (n : ℕ) (hn : 2 ≤ n)
    (i : Fin (completeGraphECDLengths n).length) :
    3 ≤ (completeGraphECDLengths n).get i := by
  rcases completeGraphECDLengths_get n i with h | h <;> omega

theorem completeGraphECDLengths_upper (n : ℕ) (_hn : 2 ≤ n)
    (i : Fin (completeGraphECDLengths n).length) :
    (completeGraphECDLengths n).get i ≤ 4 * n + 1 := by
  rcases completeGraphECDLengths_get n i with h | h <;> omega

theorem completeGraphECDLengths_even (n : ℕ)
    (i : Fin (completeGraphECDLengths n).length) :
    Even ((completeGraphECDLengths n).get i) := by
  rcases completeGraphECDLengths_get n i with h | h <;> rw [h]
  · exact ⟨2 * n, by ring⟩
  · exact ⟨n, by ring⟩

theorem completeGraphECDLengths_sum (n : ℕ) :
    (completeGraphECDLengths n).sum = (4 * n + 1) * (4 * n) / 2 := by
  calc
    (completeGraphECDLengths n).sum = 2 * n * (4 * n) + 2 * n := by
      simp [completeGraphECDLengths]
    _ = (4 * n + 1) * (2 * n) := by ring
    _ = (4 * n + 1) * (4 * n) / 2 := by
      rw [show (4 * n + 1) * (4 * n) = 2 * ((4 * n + 1) * (2 * n)) by ring]
      exact (Nat.mul_div_cancel_left _ (by omega)).symm

/-- The complete graph `K_{4n+1}` has a `(2n+1)`-ecd on the shared graph. -/
theorem completeGraph_hasKECD (n : ℕ) (hn : 2 ≤ n) :
    Graph.HasKECD (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin (4 * n + 1)))) (2 * n + 1) := by
  have hOdd : Odd (4 * n + 1) := ⟨2 * n, by omega⟩
  have hThree : 3 ≤ 4 * n + 1 := by omega
  have h := MECD.External.alspach_complete_hasKECD (4 * n + 1) hOdd hThree
    (completeGraphECDLengths n) (completeGraphECDLengths_lower n hn)
    (completeGraphECDLengths_upper n hn) (completeGraphECDLengths_sum n)
    (completeGraphECDLengths_even n)
  rw [completeGraphECDLengths_length] at h
  exact h

/-- The ecd index of `K_{4n+1}` on the shared graph is `2n + 1`, for `n ≥ 2`. -/
theorem ecdIndex_completeGraph_four_mul_add_one (n : ℕ) (hn : 2 ≤ n) :
    Graph.ecdIndex (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin (4 * n + 1)))) = 2 * n + 1 := by
  classical
  let G := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin (4 * n + 1)))
  have hregular : ∀ v : Fin (4 * n + 1), G.degree v = 4 * n := by
    intro v
    rw [Graph.degree_ofSimpleGraph]
    have h1 := SimpleGraph.complete_graph_degree (V := Fin (4 * n + 1)) v
    simp only [Fintype.card_fin] at h1
    rw [h1]
    omega
  have hOdd : Odd (Fintype.card (Fin (4 * n + 1))) := ⟨2 * n, by simp; omega⟩
  have hlower := MECD.ecdIndex_ge_halfDegree_add_one_of_odd_order_of_fourRegular
    (G := G) (r := n) (by omega) (Set.toFinite _) (fun v _ => hregular v)
    (by rw [show V(G) = Set.univ from rfl, Nat.card_univ, Nat.card_eq_fintype_card]; exact hOdd)
  have hupper : Graph.ecdIndex G ≤ (2 * n + 1 : ℕ∞) :=
    Graph.ecdIndex_le_of_hasKECD (completeGraph_hasKECD n hn)
  rcases hlower with htop | hlower
  · have hcontra : (⊤ : ℕ∞) ≤ (2 * n + 1 : ℕ∞) := by
      simpa [htop] using hupper
    exact False.elim (ENat.natCast_ne_top (2 * n + 1) (le_antisymm hcontra le_top).symm)
  · exact le_antisymm hupper (by simpa [show 2 * n + 1 = 2 * n + 1 from rfl] using hlower)

end MECD.CompleteGraphIndex
