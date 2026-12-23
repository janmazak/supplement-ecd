module

public import MECD.Core
public import MECD.CycleProperties
public import MECD.SharedLemmas.SharedLemmasE2b

@[expose] public section

/-! Local ecd colourings assemble into ecd decompositions (restatement of `CycleAssembly`, E2b).

A local ecd colouring gives each edge a class `k` and a parity bit. At every vertex, distinct edges
of one class carry opposite bits, and every incident edge has another incident edge of its class.
Edges of `E(G)` have class below `k`; the bound is stated on `E(G)` only, so that `k = 0` works
with an ambient edge type. The assembly is the pairing-decomposition lemma of
`SharedCandidatesE2b` applied to `E(G)`. -/

namespace MECD

open Graph
open scoped Classical

variable {α β : Type*} {G : Graph α β}

/-- An incident edge is an edge of the graph. -/
theorem mem_edgeSet_of_inc {e : β} {x : α} (h : G.Inc e x) : e ∈ E(G) := by
  obtain ⟨y, hl⟩ := h
  exact hl.edge_mem

/-- A local ecd colouring makes the edges of `E(G)` a class pairing: distinct edges of one class at
a vertex have opposite bits, and every incident edge has a partner of its class. -/
theorem isClassPairing_of_localECDColoring (hE : E(G).Finite) {k : ℕ}
    {f : β → ℕ × Bool} (hf : LocalECDColoring G k f) :
    G.IsClassPairing hE.toFinset (fun e => (f e).1) (fun e => (f e).2) := by
  obtain ⟨hsep, hpart, -⟩ := hf
  constructor
  · intro v e e' _he _he' hev hev' hcl hsd
    by_contra hne
    exact hsep v e e' hev hev' hne hcl hsd
  · intro v e _he hev
    obtain ⟨e', hev', hne, hcl⟩ := hpart v e hev
    exact ⟨e', (hE.mem_toFinset).mpr (mem_edgeSet_of_inc hev'), hev', hcl,
      hsep v e' e hev' hev hne hcl⟩

/-- A local ecd colouring on a finite loopless multigraph gives an ecd of index at most `k`. -/
theorem localECDColouringOn_implies_hasKECD [G.Loopless] (hE : E(G).Finite) {k : ℕ}
    {f : β → ℕ × Bool} (hf : LocalECDColoring G k f) : Graph.HasKECD G k := by
  have hP := isClassPairing_of_localECDColoring hE hf
  obtain ⟨-, -, hbound⟩ := hf
  obtain ⟨D, cls, hcls, hdisj⟩ := Graph.IsClassPairing.exists_evenCycleDecomposition hE hP
  have hlt : ∀ i : Fin D.count, cls i < k := by
    intro i
    obtain ⟨e, he⟩ := cycle_exists_edge (D.cycles i)
    have heG : e ∈ E(G) := Graph.Walk.edge_mem_of_mem_edges (D.cycles i).walk he
    have h1 : (f e).1 = cls i := hcls i e he
    rw [← h1]
    exact hbound e heG
  refine ⟨D, fun i => ⟨cls i, hlt i⟩, ?_⟩
  intro i j hij hc
  exact hdisj i j hij (congrArg Fin.val hc)

end MECD
