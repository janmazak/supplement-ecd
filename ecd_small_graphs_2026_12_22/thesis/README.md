# Selected data and examples from Diko's thesis

Alex Diko, *Even cycle decompositions in graphs*, bachelor thesis,
Faculty of Mathematics, Physics and Informatics, Comenius University in
Bratislava, 2026. [University record 552](https://www.dcs.fmph.uniba.sk/bakalarky/registracia/Detail.php?id=552).
Page references below use the printed pagination.

The counts below are transcribed from the thesis. The
[census index](../computations/CENSUS.md) specifies which results also
have independent checks or archived graph lists.

## Counts used in Section 12

The tables use vertex connectivity first and edge connectivity second.
An ecd partitions the edges into cycles of even length. Its index is the
minimum number of colours needed to keep intersecting cycles in different
classes, minimized over all such partitions.

**Non-simple 4-regular graphs of order 15.** Appendix C, Table C.2, p. 54,
gives these counts for connected loopless multigraphs with parallel edges.
All 99,424,626 have odd order and hence cannot be 4-edge-coloured.

| Outcome | (1,2) | (2,2) | (2,4) | (3,4) | Total |
|---|---:|---:|---:|---:|---:|
| Index 3 | 0 | 26,063,985 | 22,810,259 | 46,050,997 | 94,925,241 |
| No ecd | 4,444,575 | 54,810 | 0 | 0 | 4,499,385 |

The [generation archive](../computations/multigraph_census/results/order-15.tar.gz)
supports the total number of graphs. It does not record their classifications.

**Simple 4-regular graphs.** Section 3.3.1, Table 3.2, p. 21, supplies
the following rows for which full input lists are unavailable. The thesis
splits the (2,2) column for graphs without an ecd according to whether the
graph contains the 2-pole obtained by splitting an edge of K5. The two
summands below are the counts with and without that 2-pole, respectively.

| Order | Outcome | (1,2) | (2,2) | (2,4) | (3,4) | (4,4) | Total |
|---:|---|---:|---:|---:|---:|---:|---:|
| 17 | Index 3 | 0 | 18,891 | 100,430 | 6,055,208 | 80,003,733 | 86,178,262 |
| 17 | No ecd | 7,445 | 35,626 + 164 | 0 | 136 | 1 | 43,372 |
| 19 | Index 3 | - | - | - | - | - | 11,943,280,611 |
| 19 | No ecd | 432,770 | 2,769,248 + 5,018 | 0 | 0 | 0 | 3,207,036 |

A dash means the source gives no breakdown. The [order-17 replay](../computations/lean_replay/README.md)
includes all 137 negative examples of connectivity at least three. The
[order-19 archive](../computations/order19_ecd3/README.md) contains the
3,207,036 negative records.

**Line graphs.** Section 3.3.4, Table 3.5, p. 27, reports the following
counts beyond the [replay through order 14](../computations/line_graph_replay_2026_12/README.md).
The bases are connected simple class-2 4-regular graphs. The final column
is the cut-vertex count from Table 3.2, p. 21.

| Base order | Line graph index 3 | Line graph index 4 | Bases with a cut vertex |
|---:|---:|---:|---:|
| 15 | 805,281 | 210 | 210 |
| 16 | 5,659 | 1,167 | 1,167 |
| 18 | 347,507 | 53,662 | 53,662 |

Table 3.5 gives no classification at order 17. For the other order-14
cases outside the replays, Tables 3.3 and 3.4 (p. 24) and Table 3.6
(p. 27) report the following results for connected simple graphs.

- The seven class-2 6-regular graphs each have an edge cut of size less
  than six and ecd index four.
- All 8-regular graphs are class 1.
- The line graph of every 5-regular graph has ecd index five.

## Examples for Section 8 and Appendix B.1

**The 11-vertex 2-pole** (Section 3.3.2, p. 23). Its graph6 code with
a leaf at each free end is `L^wOOKE@WFo?O?`. Number the vertices from 0.
Remove leaves 11 and 12 and join their neighbours 0 and 1. In this
closure, the only edges between vertices 0 through 4 and vertices 5
through 10 are 3--5 and 4--6. Cut these edges and add 3--4 and 5--6
on the respective sides. The closures are K5 and K6 minus the matching
5--10, 6--9, 7--8. The first closure rules out an ecd by Theorem 43.

**The local SAT counterexample** (Section 2.1, Figure 2.1, p. 12).
The following two closed trails list all 18 edges of the graph.

```text
0 3 4 2 1 8 10 0 4 1 3 2 9 11 0
8 9 10 11 8
```

Alternate parity along each row. Declare two distinct edges to be in
the same class exactly when consecutive in a row, including across the
join from last to first. This pairs each edge at both ends and satisfies
transitivity on triples of pairwise incident edges. Full transitivity
would put the entire first row in one class, which is impossible since
four of its edges meet vertex 0.

[The Lean proof](../lean/MECD/SATRemarks.lean) renames 8, 9, 10, 11 to
5, 6, 7, 8. In the first [reduction certificate](../computations/section7_reduction_check/results.tsv),
the images of 0, 1, 2, 3, 4, 8, 9, 10, 11 are 4, 2, 3, 0, 1, 5, 6, 7, 8,
respectively. Both checks establish that the graph has no ecd.
