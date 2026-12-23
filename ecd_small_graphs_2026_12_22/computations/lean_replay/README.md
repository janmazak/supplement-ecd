# Recorded decisions with the standalone Lean checker

From the supplement root, build the checker as described in
[its README](../../code/lean_package/README.md). The runner needs Python 3
and nauty-showg. It decodes graph6, calls the checker on each edge list,
and writes the decision and time per graph. Graph generation, input
selection and graph6 conversion are outside Lean. The TSVs retain
decisions and inputs. Rerunning the checker reconstructs witnesses or
proofs of unsatisfiability.

## Order 17

The two [graph lists](order17/inputs/) contain the 100 positive examples
and all 137 negative examples of vertex connectivity at least three
used in Appendix B.2. The positive sample was selected with seed 20260812.
The original annotated population is not included. Both bounds give SAT
for all 100 positive examples and UNSAT for all 137 negative ones.
Theorem 56 makes bound 5 sufficient. The negative inputs are exactly
the order-17 rows in the [reduction certificates](../section7_reduction_check/results.tsv).

```sh
r=computations/lean_replay
for k in 3 5; do
  for group in positive negative; do
    python3 -I "$r/replay.py" --input "$r/order17/inputs/order17_${group}"*.g6 \
      --bounds "$k" --jobs 2 --output "${group}_k$k.tsv"
  done
done
```

Compare columns 1--5 with the corresponding files in `order17/`.
The remaining columns include machine-dependent times.

## Other recorded inputs

The files in `degree6_8/` name the degree, order and tested bound.
All rows below gave SAT. The bounds equal the degree lower bound
for even order and exceed it by one for odd order, where a colour
class cannot cover every vertex. The order-14 cases in Section 12
are outside this replay.

| Degree | Order | Graphs | Bound |
|---:|---:|---:|---:|
| 6 | 8 | 1 | 3 |
| 6 | 10 | 21 | 3 |
| 6 | 12 | 7849 | 3 |
| 8 | 9 | 1 | 5 |
| 8 | 10 | 1 | 4 |
| 8 | 11 | 6 | 5 |
| 8 | 12 | 94 | 4 |
| 8 | 13 | 10786 | 5 |

The files in `line_graphs/` contain the line graphs of the connected
simple 5-regular bases at orders 6, 8 and 10. The three order-8 cases
gave SAT at bound 4. The other 61 gave SAT at bound 5. The
[4-regular base check](../line_graph_replay_2026_12/README.md) includes
the Lean decisions for the line graphs through base order 12.

Column 2 contains the graph6 input. For example, to repeat the order-10
degree-6 check, run the following from the supplement root.

```sh
r=computations/lean_replay
tail -n +2 "$r/degree6_8/d06-n10-k3.tsv" | cut -f2 > d06-n10.g6
python3 -I "$r/replay.py" --input d06-n10.g6 --bounds 3 --output d06-n10.tsv --jobs 2
```

The [orders 14--16 replay](census_through15/README.md) used a separate
batch workflow. The historical run records are separate from the current
checker sources. To verify the bundled sources from the supplement root,
run `sha256sum -c computations/lean_replay/extension_checker_sources.sha256`.

The `extension_simple4/` files preserve the input and checker outcome for
simple 4-regular graphs of orders 5--13 and the class-2 subset at order
14. The reduction script uses rows from orders 7, 9, 13 and 14.
