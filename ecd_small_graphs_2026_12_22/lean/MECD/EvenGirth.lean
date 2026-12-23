module

public import MECD.ElementaryBounds
public import MECD.SharedLemmas.SharedLemmasE1a

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Even girth and the ecd index

The even girth `Graph.evenGirth` (least length of an even
elementary cycle) and its general lemmas are in the shared candidates. Here: an ecd index `k`
satisfies `evenGirth * k ≤ |E(G)|`, and an ecd decomposition yields such a bound.
-/

namespace MECD

open Graph

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

theorem exists_even_cycle_length_occurs_of_hasKECD {k : ℕ} (h : Graph.HasKECD G k)
    (hE : Nonempty E(G)) :
    ∃ n : ℕ, EvenCycleLengthOccurs G n := by
  obtain ⟨D, _, _⟩ := h
  exact exists_even_cycle_length_occurs D hE

theorem ecd_index_mul_evenGirth_le_edge_card {k : ℕ} (hk : Graph.IsECDIndex G k)
    (hG : ∃ n : ℕ, EvenCycleLengthOccurs G n) :
    evenGirth hG * k ≤ Nat.card E(G) := by
  obtain ⟨D, _, _⟩ := hk.1
  have hle : k ≤ D.count := hk.2 _ (hasKECD_count D)
  have hmul : evenGirth hG * k ≤ evenGirth hG * D.count := Nat.mul_le_mul_left _ hle
  exact Nat.le_trans hmul (evenGirth_mul_card_le_edge_card D hG)

theorem exists_ecd_index_evenGirth_bound_of_decomposition (D : Graph.EvenCycleDecomposition G)
    (hE : Nonempty E(G)) :
    ∃ k : ℕ, Graph.IsECDIndex G k ∧
      evenGirth (exists_even_cycle_length_occurs D hE) * k ≤ Nat.card E(G) := by
  obtain ⟨k, hk⟩ := exists_ecd_index_of_decomposition D
  exact ⟨k, hk, ecd_index_mul_evenGirth_le_edge_card hk (exists_even_cycle_length_occurs D hE)⟩

end MECD
