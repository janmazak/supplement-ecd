module

public import MECD.Core
public import Cubic.Multigraph.Degree
public import Mathlib.Data.Fintype.Card

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Proper edge colourings and incident colours

The incident edges of a vertex `v` are the
subtype `{e : β // G.Inc e v}`; the number of incident edges (counting a loop once) is `Nat.card {e // G.Inc e v}`. In a proper colouring with palette `Fin k`, the colours of
the incident edges are distinct, so there are at most `k` of them (PC01, PC02). When the incident
count equals the palette size, the restricted colouring is a bijection (PC03, PC04).
Under `G.Loopless`, the incident count is `G.degree v`.
-/

namespace MECD

open Graph

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- The colouring of the edges incident with a vertex. -/
def incidentColorRestriction {k : ℕ} (G : Graph α β) (f : β → Fin k) (v : α) :
    {e : β // G.Inc e v} → Fin k :=
  fun e => f e.1

/-- PC01: at a fixed vertex, two incident edges of a proper edge colouring receive distinct
colours. -/
theorem incidentColorRestriction_injective {k : ℕ} (f : β → Fin k)
    (hproper : ProperEdgeColoring G f) (v : α) :
    Function.Injective (incidentColorRestriction G f v) := by
  intro e h heq
  apply Subtype.ext
  by_contra hne
  exact hproper v e.1 h.1 e.2 h.2 hne heq

/-- PC02: a proper edge colouring with palette `Fin k` bounds the number of edges incident with
each vertex by `k`. -/
theorem incidence_card_le_palette {k : ℕ} (f : β → Fin k)
    (hproper : ProperEdgeColoring G f) (v : α) :
    Nat.card {e : β // G.Inc e v} ≤ k := by
  have h := Nat.card_le_card_of_injective (incidentColorRestriction G f v)
    (incidentColorRestriction_injective f hproper v)
  simpa using h

/-- PC02 for degrees: in a loopless graph, the degree at each vertex is at most the palette size. -/
theorem degree_le_palette_of_properEdgeColoring [G.Loopless] {k : ℕ} (f : β → Fin k)
    (hproper : ProperEdgeColoring G f) (v : α) :
    G.degree v ≤ k := by
  rw [degree_eq_incidence_card]
  exact incidence_card_le_palette f hproper v

/-- PC03: a proper edge colouring of a vertex whose number of incident edges equals the palette size
uses every colour exactly once on the incident edges. -/
theorem incidentColorRestriction_bijective_of_card_eq_palette {k : ℕ} (f : β → Fin k)
    (hproper : ProperEdgeColoring G f) (v : α)
    (hcard : Nat.card {e : β // G.Inc e v} = k) :
    Function.Bijective (incidentColorRestriction G f v) := by
  have hinj := incidentColorRestriction_injective f hproper v
  refine hinj.bijective_of_nat_card_le ?_
  simp [hcard]

/-- PC04: at a vertex whose number of incident edges equals the palette size, every colour appears
on a unique incident edge. -/
theorem existsUnique_incident_edge_of_color_of_card_eq_palette {k : ℕ} (f : β → Fin k)
    (hproper : ProperEdgeColoring G f) (v : α)
    (hcard : Nat.card {e : β // G.Inc e v} = k) (a : Fin k) :
    ∃! e : β, G.Inc e v ∧ f e = a := by
  have hbij := incidentColorRestriction_bijective_of_card_eq_palette f hproper v hcard
  obtain ⟨e, he⟩ := hbij.2 a
  have heval : f e.1 = a := he
  refine ⟨e.1, ⟨e.2, heval⟩, ?_⟩
  rintro e' ⟨he'v, he'a⟩
  have heq : (⟨e', he'v⟩ : {e : β // G.Inc e v}) = e := by
    apply hbij.1
    exact he'a.trans heval.symm
  exact congrArg Subtype.val heq

end MECD
