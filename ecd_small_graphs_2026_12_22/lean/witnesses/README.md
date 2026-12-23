# Witnesses for C_n(1,2,3,4), odd 9 <= n <= 23

Five-class local ecd colourings (the form of `MECD.LocalECDColoring` with k = 5) of the circulants
C_n(1,2,3,4) for odd n in 9..23. They replace the former axiom
`SimpleECD.Computational.hasKECD_five_circulantFourSteps_oddOrder_small`.

- `circulant_1234.json`: the witness data. For each n, `codes[4*x + (s-1)]` is `2*class + bit` of the
  edge {x, x+s mod n}, s in 1..4, class in 0..4.
- `circulant_1234.py`: the generator and checker (Python, pysat/CaDiCaL for the search).
  - `python3 -I witnesses/circulant_1234.py search`: SAT search for every n, rewrites the JSON, then verifies it.
  - `python3 -I witnesses/circulant_1234.py verify`: graph-level check on explicitly built edge sets.
  - `python3 -I witnesses/circulant_1234.py lean`: rewrites `MECD/Computational/Circulant1234Table.lean`.
  Run from the `lean` directory.

Lean side (kernel-checked, no `native_decide`):

- `MECD/Computational/Circulant1234Table.lean`: generated copy of the data (do not edit by hand).
- `MECD/Computational/Circulant1234Check.lean`: the colouring read from the table, the local conditions
  `Check` at a vertex, the reduction to `MECD.LocalECDColoring`, and `table_check` (`decide +kernel`).
- `MECD/Computational/SmallCirculants.lean`: `hasKECD_five_circulantFourSteps_oddOrder_small`, used by
  `MECD/CirculantFourStepsSmall.lean` and P23 (`MECD.CirculantECD.circulant_1234_isECDIndex`).
