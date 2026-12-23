module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Tree decompositions (paper P10, `thm:tree-decomposition-ecd-bound`)

A tree decomposition of a simple graph `H` on a type `V`: a tree `T` on nodes and bags
`B_x ⊆ V` covering vertices and edges, such that the nodes whose bag contains a fixed vertex
induce a connected subtree. This is the same notion as the one of the approved external
colouring theorem `MECD.finite_treeDecomposition_bagCard_colorable` (`MECD/TreeColoring.lean`),
which is stated for it.

For a multigraph `G`, the paper's tree decompositions are those of the underlying simple graph
`G.toSimpleGraph` (on the vertex set `V(G)`); see `MECD.TreeBounds`. This is the only tree-decomposition
structure of the project.
-/

namespace MECD

/-- A finite tree decomposition of a simple graph `H` on `V`. -/
structure TreeDecomposition {V : Type*} (H : SimpleGraph V) where
  /-- The nodes of the decomposition tree. -/
  Node : Type
  [fintypeNode : Fintype Node]
  /-- The decomposition tree. -/
  tree : SimpleGraph Node
  tree_isTree : tree.IsTree
  /-- The bag of a node. -/
  bag : Node → Finset V
  /-- Every vertex lies in some bag. -/
  vertex_cover : ∀ v, ∃ x, v ∈ bag x
  /-- Every edge lies in some bag. -/
  edge_cover : ∀ ⦃u v⦄, H.Adj u v → ∃ x, u ∈ bag x ∧ v ∈ bag x
  /-- The nodes whose bag contains a vertex induce a connected subtree. -/
  running_intersection : ∀ v, (tree.induce {x | v ∈ bag x}).Connected

attribute [instance] TreeDecomposition.fintypeNode

end MECD
