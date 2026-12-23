module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
## Finite outerplanar simple graphs

The outerplanar bound (P11) uses the tree-decomposition theorem (P10).

For a finite simple graph, this uses the conventional circular-order
characterization of outerplanarity: place all vertices on a circle in the
order given by `e`, and draw every edge as a straight chord. Two independent
chords cross exactly when their four endpoints alternate around the circle;
with the endpoints written increasingly, this is the pair `(a,c)` and `(b,d)`
for `a < b < c < d`. This is an embedding certificate, not a
tree-decomposition or treewidth condition. It intentionally provides only the
finite simple-graph interface used by the current P11 formalization.

The empty graph is covered: `Fintype.equivFin V` supplies the unique ordering
when `Fintype.card V = 0`, and the no-crossing condition is vacuous.
-/

namespace SimpleECD

/-- A finite simple graph is outerplanar when some circular ordering of its
vertices has no two independent edges with alternating endpoints. -/
def Outerplanar {V : Type*} [Fintype V]
    (G : SimpleGraph V) : Prop :=
  ∃ e : V ≃ Fin (Fintype.card V),
    ∀ a b c d : Fin (Fintype.card V),
      a < b → b < c → c < d →
        ¬ (G.Adj (e.symm a) (e.symm c) ∧ G.Adj (e.symm b) (e.symm d))

/-- Every finite graph admits the ordering carrier used by `Outerplanar`;
the crossing condition still has to be proved. -/
noncomputable def finiteVertexOrderingEquivFin {V : Type*} [Fintype V] :
    V ≃ Fin (Fintype.card V) := Fintype.equivFin V

end SimpleECD
