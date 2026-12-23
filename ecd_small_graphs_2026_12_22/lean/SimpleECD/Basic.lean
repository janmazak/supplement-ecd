module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths

@[expose] public section

/-! Native finite simple-graph semantics for even-cycle decompositions.

Cycles are actual closed Mathlib walks satisfying `Walk.IsCycle`. A finite
index type represents a cycle family, avoiding a decidable-equality
requirement on proof-carrying walks. -/
namespace SimpleECD

variable {V : Type*} {G : SimpleGraph V}

structure Cycle (G : SimpleGraph V) where
  start : V
  walk : G.Walk start start
  isCycle : walk.IsCycle

namespace Cycle

variable [DecidableEq V] (C : Cycle G)

def length : Nat := C.walk.length

def vertexSupport : Finset V := C.walk.support.toFinset

def edgeSupport : Finset (Sym2 V) := C.walk.edges.toFinset

end Cycle

structure CycleDecomposition (G : SimpleGraph V) [DecidableEq V] where
  cycleCount : Nat
  cycle : Fin cycleCount → Cycle G
  edge_disjoint : ∀ i j, i ≠ j →
    Disjoint (cycle i).edgeSupport (cycle j).edgeSupport
  edge_cover : ∀ e, e ∈ G.edgeSet → ∃ i, e ∈ (cycle i).edgeSupport

structure EvenCycleDecomposition (G : SimpleGraph V) [DecidableEq V]
    extends CycleDecomposition G where
  all_even : ∀ i, ∃ m : Nat, (toCycleDecomposition.cycle i).length = 2 * m

abbrev GraphEdge (G : SimpleGraph V) := {e : Sym2 V // e ∈ G.edgeSet}

def LocalECDColoring (G : SimpleGraph V) (k : Nat)
    (f : GraphEdge G → Fin k × Bool) : Prop :=
  (∀ v e e', v ∈ e.val → v ∈ e'.val → e ≠ e' →
    (f e).1 = (f e').1 → (f e).2 ≠ (f e').2) ∧
  (∀ v e, v ∈ e.val →
    ∃ e', v ∈ e'.val ∧ e' ≠ e ∧ (f e').1 = (f e).1)

def HasKECD (G : SimpleGraph V) [DecidableEq V] (k : Nat) : Prop :=
  ∃ D : EvenCycleDecomposition G,
    ∃ color : Fin D.cycleCount → Fin k,
      ∀ i j, i ≠ j → color i = color j →
        Disjoint (D.toCycleDecomposition.cycle i).vertexSupport
          (D.toCycleDecomposition.cycle j).vertexSupport

def IsECDIndex (G : SimpleGraph V) [DecidableEq V] (k : Nat) : Prop :=
  HasKECD G k ∧ ∀ l, HasKECD G l → k ≤ l

end SimpleECD
