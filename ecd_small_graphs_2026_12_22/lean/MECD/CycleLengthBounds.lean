module

public import MECD.ElementaryBounds
public import MECD.SharedLemmas.SharedLemmasE1a

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Ecd index bounded by cycle lengths

If every even elementary cycle of `G` has length at
least `g > 0`, the ecd index is at most `|E(G)| / g`. The general counting lemma
`Graph.card_le_edge_card_div_of_even_cycle_lengths_ge` lives in the shared candidates.
-/

namespace MECD

open Graph

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

theorem ecd_index_le_edge_card_div_of_even_cycle_lengths_ge {k g : ℕ} (hk : Graph.IsECDIndex G k)
    (hg : 0 < g)
    (hlength : ∀ C : Graph.Walk.Cycle (G := G),
      (∃ m : ℕ, C.walk.length = 2 * m) → g ≤ C.walk.length) :
    k ≤ Nat.card E(G) / g := by
  obtain ⟨D, _, _⟩ := hk.1
  have hle : k ≤ D.count := hk.2 _ (hasKECD_count D)
  exact Nat.le_trans hle (card_le_edge_card_div_of_even_cycle_lengths_ge D hg hlength)

end MECD
