module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card

@[expose] public section

/-! # Vertex connectivity of simple graphs

`Cubic.Simple.IsVertexConnected G k` is the deletion form of `k`-vertex-connectivity: `G` has more
than `k` vertices, and deleting any set of fewer than `k` vertices leaves a connected graph. Mathlib
has the edge version `SimpleGraph.IsEdgeConnected`.

The predicate lives in the `Cubic.Simple` namespace of its directory, so it is called as
`Cubic.Simple.IsVertexConnected G k`, not with dot notation on `SimpleGraph`.

For an infinite vertex type the count `ENat.card V` is `⊤`, so the first conjunct holds for every
`k`; the second conjunct still requires connectivity after every deletion of fewer than `k`
vertices. -/

namespace Cubic.Simple

variable {V : Type*}

/-- `G` is `k`-vertex-connected: it has more than `k` vertices and stays connected after deleting
any set of fewer than `k` vertices. -/
def IsVertexConnected (G : SimpleGraph V) (k : ℕ) : Prop :=
  (k : ℕ∞) < ENat.card V ∧ ∀ S : Set V, S.encard < k → (G.induce Sᶜ).Connected

end Cubic.Simple
