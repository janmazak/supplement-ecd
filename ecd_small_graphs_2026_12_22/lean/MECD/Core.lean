module

public import Cubic.Multigraph.Cycles.ECD
public import Cubic.Multigraph.Decomposition
public import Cubic.Multigraph.Degree
public import Mathlib.Data.ENat.Lattice

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# ECD notions on the shared multigraph framework

The paper's graphs are loopless multigraphs with parallel edges allowed; a cycle of an
even-cycle decomposition may be a digon formed by two parallel edges. The ecd notions
`Graph.HasKECD`, `Graph.IsECDIndex` and `Graph.ecdIndex` live in the shared library
(`Cubic.Multigraph.Cycles.ECD`); this module adds the notions specific to the ECD project:

* `maxDegree G : ℕ∞`: the supremum of the degrees of the vertices of `G`.
* `ProperEdgeColoring`, `LocalECDColoring`: the edge colourings used in the local characterization.
* Looplessness and simplicity are the Mathlib classes `Graph.Loopless` and `Graph.Simple`.
-/

namespace MECD

open Graph

universe u v

variable {α : Type u} {β : Type v}

/-- The maximum degree over the vertex set. Degrees count edge ends, so a loop contributes two. -/
noncomputable def maxDegree (G : Graph α β) : ℕ∞ :=
  ⨆ x ∈ V(G), (G.degree x : ℕ∞)

theorem maxDegree_le_of_forall {G : Graph α β} {d : ℕ} (h : ∀ x ∈ V(G), G.degree x ≤ d) :
    maxDegree G ≤ d :=
  iSup₂_le fun x hx => by exact_mod_cast h x hx

theorem degree_le_maxDegree {G : Graph α β} {x : α} (hx : x ∈ V(G)) :
    (G.degree x : ℕ∞) ≤ maxDegree G :=
  le_iSup₂ (f := fun x (_ : x ∈ V(G)) => (G.degree x : ℕ∞)) x hx

/-- A proper edge colouring: two distinct edges incident with a common vertex receive distinct
colours. Incidence is `G.Inc e v`, so a loop is incident with its vertex. -/
def ProperEdgeColoring {γ : Type*} (G : Graph α β) (f : β → γ) : Prop :=
  ∀ v e h, G.Inc e v → G.Inc h v → e ≠ h → f e ≠ f h

/-- Local characterization of an even-cycle colouring: each edge gets a class and a parity bit.
At each vertex, distinct edges of one class carry opposite bits, and every incident edge has a
distinct incident partner of its class. Classes are natural numbers bounded by `k` on the actual
edges `E(G)` only: colours of ambient edges outside `E(G)` are unconstrained. (A `Fin k`-valued
colouring of the ambient edge type would be impossible for `k = 0` whenever an ambient edge
exists, so this bounded form is the correct one for the edgeless case.) -/
def LocalECDColoring (G : Graph α β) (k : ℕ) (f : β → ℕ × Bool) : Prop :=
  (∀ v e h, G.Inc e v → G.Inc h v → e ≠ h → (f e).1 = (f h).1 → (f e).2 ≠ (f h).2) ∧
  (∀ v e, G.Inc e v → ∃ h, G.Inc h v ∧ h ≠ e ∧ (f h).1 = (f e).1) ∧
  (∀ e ∈ E(G), (f e).1 < k)

end MECD
