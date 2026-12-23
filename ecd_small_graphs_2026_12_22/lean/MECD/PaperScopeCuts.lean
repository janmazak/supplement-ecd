module

public import MECD.CutParity
public import MECD.CutVertex
public import MECD.TwoEdgeCutGlue

@[expose] public section

/-!
# Paper-facing endpoints for the cut results (P13, P14, P15)

Multigraph endpoints on the shared `Graph`, named after the paper statements. Each is an alias of
the checked theorem in its module; no new mathematics. Scopes are as in those modules:

* `paper_small_edge_cut_obstruction` (P13, `prop:edge-cut-no-k-edge-coloring`): loopless graph,
  `k`-regular, finite cut `F` with `|F| < k`, odd cut side: no proper `k`-edge-colouring.
* `paper_four_regular_cut_vertex_obstruction` (P14, `prop:4reg-cut-vertex-no-ecd`): connected
  finite loopless 4-regular graph with a cut vertex has no ecd.
* `paper_two_edge_cut_decomposition` (P15, `thm:two-edge-cut-decomposition`): ecd index equality
  across a proper 2-edge cut with an odd number of inner edges on one shore, with fresh closure
  edges; parallel closure edges allowed. Even vertex degrees are not needed.
* `paper_two_edge_cut_has_ecd_iff` (P15, last sentence): an ecd exists iff both closures have one.
-/

namespace MECD

alias paper_small_edge_cut_obstruction := not_properEdgeColouring_of_small_odd_cut
alias paper_four_regular_cut_vertex_obstruction := four_regular_cut_vertex_no_ecd
alias paper_two_edge_cut_decomposition := ecdIndex_twoEdgeCut_of_odd_inner
alias paper_two_edge_cut_has_ecd_iff := exists_hasKECD_twoEdgeCut_of_odd_inner_iff

end MECD
