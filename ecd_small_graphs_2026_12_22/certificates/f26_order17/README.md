# Order-17 vertex-substitution graph

`candidate.g6` is the order-17 example in the paragraph after
Proposition 47 (`prop:odd-pole-substitution`) in the article.
That paragraph describes the graph as replacing four vertices of `K_5` by
`widetilde K_5`, leaving one vertex unchanged. Here `widetilde K_5` is the
4-pole obtained by deleting one vertex of `K_5` and keeping its four dangling
edges. Equivalently, the graph has one unchanged vertex and four `K_4` blocks;
the four ports of each block are joined to the corresponding ports of the
other blocks or to the unchanged vertex.

In the graph6 encoding, vertex 0 is the unchanged vertex. The other vertices
are numbered consecutively by block `(v,w)`, in increasing `v` and then `w`,
for `v` in 1 through 4 and `w` in `{0,1,2,3,4} \ {v}`. Within each block,
the four vertices induce a `K_4`; each original `K_5` edge is represented by
the corresponding port-to-port edge. A direct reconstruction from this rule
matches `candidate.g6` with these labels. The graph has 17 vertices, 34 edges,
all degrees 4, and vertex connectivity 4.

Its no-ECD conclusion is the application of
`prop:odd-pole-substitution`, not a solver certificate: each inserted pole
comes from `K_5`, which has no ECD since its 10 edges cannot be partitioned
into even cycles. The last record (line 137) of the
[order-17 negative list](../../computations/lean_replay/order17/inputs/order17_negative_vc3.g6)
is isomorphic to the candidate. The list `images` below gives the images of
vertices 0 through 16. The check also verifies the connectivity split of
Table 1(b) within this set of 137 graphs. Completeness of the original
census is a separate computational claim. Run from this directory.

```sh
python3 -I - <<'PY'
from collections import Counter
from pathlib import Path
import networkx as nx

G = nx.from_graph6_bytes(Path('candidate.g6').read_bytes().strip())
path = Path('../../computations/lean_replay/order17/inputs/order17_negative_vc3.g6')
graphs = [nx.from_graph6_bytes(row) for row in path.read_bytes().splitlines()]
images = [4,0,1,2,3,8,5,11,12,9,6,13,14,10,7,15,16]
assert nx.utils.graphs_equal(nx.relabel_nodes(G, dict(enumerate(images))), graphs[136])
assert nx.node_connectivity(G) == 4
assert Counter(map(nx.node_connectivity, graphs)) == {3:136, 4:1}
PY
```
