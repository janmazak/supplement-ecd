module

public import MECD.RegularParity
public import MECD.Degree
public import Mathlib.Data.Fintype.Card

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Minimum-index consequences of odd order and even regular degree

An odd-order `2 * r`-regular graph with `r > 0` needs
at least `r + 1` colours in every ecd colouring, and the index is then at least `r + 1`.
-/

namespace MECD

open Graph

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- An odd-order `2 * r`-regular graph with `r > 0` needs at least `r + 1` colours in every ECD
colouring. -/
theorem hasKECD_palette_lower_bound_odd_order_regular {r k : ℕ} (hr : 0 < r) (hV : V(G).Finite)
    (hreg : ∀ v ∈ V(G), G.degree v = 2 * r)
    (hodd : Odd (Nat.card V(G))) (h : Graph.HasKECD G k) : r + 1 ≤ k := by
  have : G.Loopless := by
    obtain ⟨D, _, _⟩ := h
    exact D.isLoopless
  have hcardpos : 0 < Nat.card V(G) := by
    rcases hodd with ⟨m, hm⟩
    omega
  obtain ⟨⟨v, hv⟩⟩ := (Nat.card_pos_iff.mp hcardpos).1
  have hdeg := kecd_degree_bound h v
  have hrk : r ≤ k := by
    rw [hreg v hv] at hdeg
    omega
  by_contra hnot
  have hkr : k = r := by omega
  subst k
  exact (no_r_ecd_of_odd_order_regular hr hV hreg hodd) h

/-- The minimum ECD index of an odd-order `2 * r`-regular graph, when it exists, is at least
`r + 1`. -/
theorem ecd_index_lower_bound_odd_order_regular {r k : ℕ} (hr : 0 < r) (hV : V(G).Finite)
    (hreg : ∀ v ∈ V(G), G.degree v = 2 * r)
    (hodd : Odd (Nat.card V(G))) (h : Graph.IsECDIndex G k) : r + 1 ≤ k :=
  hasKECD_palette_lower_bound_odd_order_regular hr hV hreg hodd h.1

/-- A supplied `(r + 1)`-palette ECD attains the exact minimum index in the odd-order
`2 * r`-regular case. The upper-palette witness is an explicit hypothesis. -/
theorem isECDIndex_rPlusOne_of_hasKECD_odd_order_regular {r : ℕ} (hr : 0 < r)
    (hV : V(G).Finite) (hreg : ∀ v ∈ V(G), G.degree v = 2 * r)
    (hodd : Odd (Nat.card V(G))) (h : Graph.HasKECD G (r + 1)) :
    Graph.IsECDIndex G (r + 1) := by
  refine ⟨h, ?_⟩
  intro k hk
  exact hasKECD_palette_lower_bound_odd_order_regular hr hV hreg hodd hk

end MECD
