module

public import MECD.EdgeColoring
public import MECD.OddOrderIndex
public import MECD.RegularParity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Regular graphs of odd order

Statements on the shared multigraph `Graph`:

* `MECD.not_hasKECD_half_degree_of_odd_order_fourRegular`: a positive `4r`-regular graph of
  odd order has no `2r`-ecd. The proof is the E1 parity theorem `MECD.no_r_ecd_of_odd_order_regular`
  applied with palette `2r` and degree `2 * (2r)`.
* `MECD.ecdIndex_ge_halfDegree_add_one_of_odd_order_of_fourRegular`: the ecd index is `⊤` or at
  least `2r + 1`. The shared proof is direct: every ecd palette `l` satisfies `2r ≤ l` by the degree
  bound and `l ≠ 2r` by the parity theorem, so `2r + 1 ≤ Graph.ecdIndex G` by `Graph.le_ecdIndex`.

The degree bound is `MECD.degree_le_two_mul_of_hasKECD` in `MECD.EdgeColoring`. If no ecd exists,
`Graph.ecdIndex` is the infimum of the empty set and hence equals `⊤`.
-/

namespace MECD

open Graph

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- A positive `4r`-regular graph whose vertex set has odd cardinality has no `2r`-ecd. -/
theorem not_hasKECD_half_degree_of_odd_order_fourRegular {r : ℕ} (hr : 0 < r) (hV : V(G).Finite)
    (hreg : ∀ v ∈ V(G), G.degree v = 4 * r) (hodd : Odd (Nat.card V(G))) :
    ¬ Graph.HasKECD G (2 * r) :=
  no_r_ecd_of_odd_order_regular (r := 2 * r) (by omega) hV
    (fun v hv => by rw [hreg v hv]; ring) hodd

/-- For a positive `4r`-regular graph whose vertex set has odd cardinality, the ecd index is `⊤` or
at least `2r + 1`. -/
theorem ecdIndex_ge_halfDegree_add_one_of_odd_order_of_fourRegular {r : ℕ}
    (hr : 0 < r) (hV : V(G).Finite) (hreg : ∀ v ∈ V(G), G.degree v = 4 * r)
    (hodd : Odd (Nat.card V(G))) :
    Graph.ecdIndex G = ⊤ ∨ ((2 * r + 1 : ℕ) : ℕ∞) ≤ Graph.ecdIndex G := by
  right
  apply Graph.le_ecdIndex
  intro l hl
  have hcardpos : 0 < Nat.card V(G) := by
    rcases hodd with ⟨m, hm⟩
    omega
  obtain ⟨⟨x, hx⟩⟩ := (Nat.card_pos_iff.mp hcardpos).1
  have hdeg := degree_le_two_mul_of_hasKECD hl x
  rw [hreg x hx] at hdeg
  have hne : l ≠ 2 * r := by
    intro hl'
    exact not_hasKECD_half_degree_of_odd_order_fourRegular hr hV hreg hodd (hl' ▸ hl)
  omega

end MECD
