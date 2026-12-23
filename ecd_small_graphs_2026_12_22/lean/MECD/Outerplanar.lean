module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
## Outerplanar graphs (paper P11, `disc:planar-ecd-bounds`)

`SimpleOuterplanar H` is the circular-order characterisation of a finite simple graph `H`: some
ordering of the vertices has no two independent edges with alternating endpoints. Placing the
vertices on a circle in that order and drawing edges as chords, this says exactly that the chords
do not cross, i.e. `H` is outerplanar. This is the same predicate as the legacy
`SimpleECD.Outerplanar`.

For a loopless multigraph `G`, `Outerplanar G` means `SimpleOuterplanar G.toSimpleGraph`. This is a
definition, not a weakening, and it is the paper's notion for multigraphs: an outerplanar
embedding of `G` with all vertices on the outer face exists iff one exists for its underlying
simple graph. Parallel edges can be drawn as one chord (with extra copies drawn alongside it,
touching no other chord), so they cannot create a crossing; loops are excluded by the global
convention. Hence the statement of P11 for multigraphs is exactly the one for the simple graph.
-/

namespace MECD

/-- A finite simple graph is outerplanar when some circular ordering of its vertices has no two
independent edges with alternating endpoints. -/
def SimpleOuterplanar {V : Type*} [Fintype V] (H : SimpleGraph V) : Prop :=
  ∃ e : V ≃ Fin (Fintype.card V),
    ∀ a b c d : Fin (Fintype.card V),
      a < b → b < c → c < d →
        ¬ (H.Adj (e.symm a) (e.symm c) ∧ H.Adj (e.symm b) (e.symm d))

open Graph in
/-- Outerplanarity of a loopless multigraph, defined through its underlying simple graph on
`V(G)`; see the module comment for why parallel edges do not change this. -/
def Outerplanar {α β : Type*} (G : Graph α β) [Fintype V(G)] : Prop :=
  SimpleOuterplanar G.toSimpleGraph

end MECD
