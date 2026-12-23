# Small ECD checker

This standalone Lean 4.35.0 package decides the local colouring criterion in
Proposition `prop:ecd-colouring-characterization` for finite loopless graphs.
The proposition identifies this criterion with an even-cycle decomposition
using at most `k` colour classes. Lean's bundled CaDiCaL proposes a result,
which the compiled checker verifies.

## Build and run

Install the Lean 4.35.0 toolchain named in `lean-toolchain`, then run from this
directory. Keep that toolchain's `lean` on `PATH` at run time. The executable
locates the bundled CaDiCaL by calling `lean --print-prefix`.

```sh
lake build --wfail
lake exe ecd-check fixtures/circulant_11_1234.edges 5
lake exe ecd-check fixtures/circulant_11_1234.edges 4
lake exe ecd-check fixtures/k5.edges 3
```

The paper's `C_11(1,2,3,4)` example returns SAT at bound 5 and UNSAT at
bound 4. The graph `K_5` has no ecd and exercises the LRAT certificate check
at bound 3. A checked outcome exits with status 0 and starts its output with
`SAT` or `UNSAT`. An input, solver, or certificate error exits nonzero and
prints a diagnostic to stderr.

## Input and graph6 conversion

The input is one simple undirected graph in whitespace-separated edge-list
form with `n m` followed by exactly `m` endpoint pairs numbered from zero.
Use ASCII decimal digits for the counts, endpoints, and bound. Leading zeros
are allowed. Loops, duplicate edges, out-of-range endpoints, and malformed
input are rejected.

For a loopless multigraph pass `--multigraph` before the filename. Each row
names a distinct edge. Repeated endpoint pairs represent parallel edges,
and their output labels follow the input row order.

```sh
lake exe ecd-check --multigraph graph.edges 3
```

To convert a file containing one graph6 record with nauty's `showg`
(`nauty-showg` on some systems),
use its edge-list output and save it as the input file:

```sh
nauty-showg -q -e graph.g6 > graph.edges
lake exe ecd-check graph.edges 5
```

Use `-q` to suppress the graph header and supply one graph6 record at a time.

## What is checked

For the parsed edge list, the package proves that the SAT encoding is
satisfiable exactly when some edge labelling satisfies the proposition's
local conditions. Each edge gets one label from `1,...,2k`, and labels
`2i-1` and `2i` make up colour class `i`.

This checker uses one Boolean variable per edge and label. We chose this
formulation because its clauses express the local conditions directly,
which keeps the standalone proof small. In earlier computations we used
the paper's formulation with separate class variables and a parity bit
per edge, together with symmetry breaking. At bounds 3 and 5, both
formulations gave the same verdicts on all 237 order-17 benchmark graphs.

The executable caps the effective palette at the number of edges, with a
Lean proof that relabelling the used classes preserves the criterion. The
printed verdict still uses the requested bound. Isolated vertices contribute
no incidence clauses. For an effective palette of `K` classes and `m` edges,
there are `2Km` variables and `m * (1 + binom(2K, 2))` edge-selection clauses,
plus the incidence clauses. A large bound can require substantial memory,
solver time, and scratch space for the LRAT proof. Use the bound of interest.

A SAT answer prints the checked edge labels. An UNSAT answer uses an empty
input clause or an LRAT certificate checked against the generated CNF.
The solver runs without a package-imposed time limit. Set `TMPDIR` to an
existing scratch directory. The checker removes its temporary files on
normal exit and on handled errors. An interrupted process may leave files
in that directory for manual cleanup.

## Formal correctness audit

The proof chain is in the following declarations:

- [`IsECDColouring` and `EncodingSemantics`](ECDPackage/Encoding.lean)
  define the local criterion and the Boolean conditions checked by the CNF.
- [`encode_eval_iff`](ECDPackage/ClauseCorrectness.lean) proves that the
  generated CNF evaluates to true exactly when the four local encoding
  conditions hold.
- [`encode_sat_iff_isECDColouring`](ECDPackage/EncodingCorrectness.lean)
  connects CNF satisfiability to the package's `IsECDColouring` predicate.
  [`assignmentLabel_isECDColouring`](ECDPackage/EncodingCorrectness.lean)
  proves that the selected true variables decode to a colouring satisfying
  that predicate. `IsECDColouring.widen` verifies that the printed colouring
  also satisfies the requested bound.
- [`exists_isECDColouring_iff_min_edges`](ECDPackage/EncodingCorrectness.lean)
  proves that capping the palette at the number of edges preserves existence
  of a colouring.
- [`unsat_of_empty_clause_mem`](ECDPackage/Solver.lean) proves unsatisfiability
  directly when the CNF has an empty clause. Otherwise the bundled CaDiCaL
  supplies an LRAT certificate, and Lean's
  `Std.Tactic.BVDecide.LRAT.check_sound` theorem in
  `Std/Tactic/BVDecide/LRAT/Checker.lean` proves that an accepted certificate
  implies the in-memory CNF is unsatisfiable.

The graph-level bridge `checker_sat_iff_hasKECD`, which links this CNF to the
decomposition predicate `hasKECD`, is not part of this folder.
The parser, optional graph6 conversion, and formatting of the printed
labels are trusted input and output handling. The native executable relies
on the Lean compiler, Lean runtime, and operating system.

From this directory, the following command reproduces the type and axiom
audit for the principal declarations using the pinned Lean toolchain:

```sh
lake env lean --stdin <<'LEAN'
import ECDPackage
import Std.Tactic.BVDecide.LRAT.Checker

#check ECDPackage.IsECDColouring
#check ECDPackage.EncodingSemantics
#check ECDPackage.encode_eval_iff
#print axioms ECDPackage.encode_eval_iff
#check ECDPackage.encode_sat_iff_isECDColouring
#print axioms ECDPackage.encode_sat_iff_isECDColouring
#check ECDPackage.assignmentLabel_isECDColouring
#print axioms ECDPackage.assignmentLabel_isECDColouring
#check ECDPackage.exists_isECDColouring_iff_min_edges
#print axioms ECDPackage.exists_isECDColouring_iff_min_edges
#check ECDPackage.IsECDColouring.widen
#print axioms ECDPackage.IsECDColouring.widen
#check ECDPackage.unsat_of_empty_clause_mem
#print axioms ECDPackage.unsat_of_empty_clause_mem
#check Std.Tactic.BVDecide.LRAT.check_sound
#print axioms Std.Tactic.BVDecide.LRAT.check_sound
LEAN
```

On Lean 4.35.0, the audited theorems use only `propext`,
`Classical.choice`, and `Quot.sound`. The widening theorem is axiom-free.

## Licence

The [MIT licence](LICENSE) covers the package's original Lean source code,
build files, and documentation.
