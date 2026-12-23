# Circulant certificates

The five cycles in `circulant_11.json` are printed in the proof of
Proposition 32 (`thm:circulant-1234`). Each has its own colour. The
verifier checks that the cycles are simple and even and partition the
44 edges of C_11(1,2,3,4). The [witness table](../../lean/witnesses/circulant_1234.json)
gives colourings for every odd order from 9 to 23, including this example.

The directory name and the panel identifiers in `figure_colourings.json`
refer to earlier diagrams for C_n(1,2) and C_n(1,3). Those diagrams do
not appear in the present article. The five small colourings can still
be checked directly. The verifier reconstructs each graph from its steps
and checks edge coverage and the two labels of each colour at each vertex.
It also tests rejection of a repeated cycle vertex and a changed label.

Run from the supplement root.

```sh
python3 -I certificates/f17_circulant/verify.py
(cd lean && python3 -I witnesses/circulant_1234.py verify)
```
