module

public import MECD.ElementaryBounds
public import MECD.SharedLemmas.SharedLemmasE1a

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Edge-count parity and ecd obstructions

The edge count of an even cycle decomposition is even
(`Graph.edge_card_even` in the shared candidates), so an odd edge count rules out every decomposition
and every `k`-ecd.
-/

namespace MECD

open Graph

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

theorem no_ecd_of_odd_edge_card (hodd : Odd (Nat.card E(G))) :
    ¬ Nonempty (Graph.EvenCycleDecomposition G) ∧ ∀ k : ℕ, ¬ Graph.HasKECD G k := by
  constructor
  · rintro ⟨D⟩
    exact (Nat.not_even_iff_odd.mpr hodd) (edge_card_even D)
  · intro k hk
    obtain ⟨D, _, _⟩ := hk
    exact (Nat.not_even_iff_odd.mpr hodd) (edge_card_even D)

end MECD
