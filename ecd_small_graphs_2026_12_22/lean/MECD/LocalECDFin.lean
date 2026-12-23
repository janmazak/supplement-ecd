module

public import MECD.Core

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Local ecd colourings with `Fin`-valued classes (E5i)

The explicit circulant constructions colour edges by `Fin k × Bool`. This file gives the shared
`MECD.LocalECDColoring` for such colourings, with the two local clauses stated on incidences
`Graph.Inc`. The class is the value `ℕ` of the `Fin` class, and the bound `< k` is automatic.
-/

namespace MECD

open Graph

variable {α : Type*} {β : Type*}

/-- A `Fin k`-valued local ecd colouring, as a shared local colouring with natural classes. -/
theorem localECDColoring_of_fin {G : Graph α β} {k : ℕ} (f : β → Fin k × Bool)
    (h1 : ∀ v e e', G.Inc e v → G.Inc e' v → e ≠ e' → (f e).1 = (f e').1 → (f e).2 ≠ (f e').2)
    (h2 : ∀ v e, G.Inc e v → ∃ e', G.Inc e' v ∧ e' ≠ e ∧ (f e').1 = (f e).1) :
    LocalECDColoring G k (fun e => (((f e).1 : ℕ), (f e).2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v e e' hve hve' hne hcl hb
    exact h1 v e e' hve hve' hne (Fin.ext hcl) hb
  · intro v e hve
    obtain ⟨e', hve', hne, hcl⟩ := h2 v e hve
    exact ⟨e', hve', hne, congrArg Fin.val hcl⟩
  · intro e _
    exact (f e).1.isLt

end MECD
