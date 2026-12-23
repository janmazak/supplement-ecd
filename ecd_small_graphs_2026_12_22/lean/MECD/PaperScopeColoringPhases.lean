module

public import MECD.Core
public import MECD.CycleProperties
public import MECD.CycleAssembly
public import MECD.AlternatingBoolList
public import MECD.PaperScopeColoring

@[expose] public section

/-! Position-resolved phases of the fixed-map P02 characterization.

Along a cycle of an ecd of a local colouring, the parity bits of its edges, read in walk order,
alternate. Hence each cycle has a phase: its `j`-th edge carries the bit `phase xor (j mod 2)`. -/

namespace MECD

open Graph
open scoped Classical

variable {α β : Type*} {G : Graph α β}

/-- The parity bits of the edges of a cycle, read in walk order. -/
def cycleEdgeBits (f : β → ℕ × Bool) (C : Graph.Walk.Cycle (G := G)) : List Bool :=
  C.walk.edges.map (fun e => (f e).2)

/-- Along a cycle whose edges share one class, consecutive edges have opposite parity bits. -/
theorem cycleEdgeBits_isChain (hE : E(G).Finite) {k : ℕ} {f : β → ℕ × Bool}
    (hf : LocalECDColoring G k f) {C : Graph.Walk.Cycle (G := G)} {c : ℕ}
    (hC : ∀ e ∈ C.walk.edges, (f e).1 = c) :
    (cycleEdgeBits f C).IsChain (fun a b => a ≠ b) := by
  have hP := isClassPairing_of_localECDColoring hE hf
  unfold cycleEdgeBits
  rw [List.isChain_map]
  refine hP.isChain_edges C.walk C.trail (c := c) (fun e he => ⟨?_, hC e he⟩)
  exact (Set.Finite.mem_toFinset hE).mpr (Graph.Walk.edge_mem_of_mem_edges C.walk he)

/-- P02 with positions: a local ecd colouring gives an ecd whose cycle classes are the first
coordinates and whose parity bits alternate along each cycle in walk order, with a phase per cycle. -/
theorem localECDColoring_has_cycle_decomposition_with_color_and_phase [G.Loopless]
    (hE : E(G).Finite) {k : ℕ} {f : β → ℕ × Bool} (hf : LocalECDColoring G k f) :
    ∃ D : Graph.EvenCycleDecomposition G, ∃ color : Fin D.count → Fin k,
      (∀ i j, i ≠ j → color i = color j →
        Disjoint (D.cycles i).vertexSupport (D.cycles j).vertexSupport) ∧
      (∀ i e, e ∈ (D.cycles i).walk.edges → (f e).1 = (color i : ℕ)) ∧
      ∃ phase : Fin D.count → Bool, ∀ i (j : Fin (cycleEdgeBits f (D.cycles i)).length),
        (cycleEdgeBits f (D.cycles i))[j.val] =
          Bool.xor (phase i) (decide (j.val % 2 = 1)) := by
  obtain ⟨D, color, hdisj, hcls, -⟩ :=
    (isGeometricECDColoring_iff_localECDColoring hE).mpr hf
  have hchain : ∀ i, (cycleEdgeBits f (D.cycles i)).IsChain (fun a b => a ≠ b) := fun i =>
    cycleEdgeBits_isChain hE hf (fun e he => hcls i e he)
  choose phase hphase using fun i => AlternatingBoolList.exists_phase_of_bool_isChain (hchain i)
  exact ⟨D, color, hdisj, hcls, phase, hphase⟩

end MECD
