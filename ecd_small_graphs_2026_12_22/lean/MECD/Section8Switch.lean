module

public import MECD.Core

@[expose] public section

/-!
The length calculation in the opposite-pairing case of the Section 8 switch.
Lengths are list lengths of edge identities, rather than cardinalities of sets
of endpoint pairs. Thus parallel edges, including a digon, are counted with
their multiplicity.
-/

namespace MECD.Section8Switch

open Graph

/-- A cycle's edge identities form a finite set of the same cardinality as
the cycle length. This uses the walk's trail property; distinct parallel edge
identities remain distinct elements of the finset. -/
theorem cycle_edgeSet_card {α β : Type*} [DecidableEq β]
    (G : Graph α β) (C : Graph.Walk.Cycle (G := G)) :
    C.walk.edges.toFinset.card = C.walk.length := by
  calc
    C.walk.edges.toFinset.card = C.walk.edges.length :=
      List.toFinset_card_of_nodup C.trail
    _ = C.walk.length := C.walk.length_eq_edges_length.symm

/-- If each of two old paths, completed by its deleted edge, has length at
least `ell`, then the cycle formed by the two paths and the two replacement
edges has length strictly greater than `ell`. -/
theorem opposite_pairing_longer
    {α : Type*} (p q : List α) (ell : ℕ)
    (_hp : ell ≤ p.length + 1) (_hq : ell ≤ q.length + 1)
    (_hell : 1 ≤ ell) : ell < (p ++ q).length + 2 := by
  simp only [List.length_append]
  omega

/-- Same statement with the two deleted-edge cycles presented as explicit
edge lists. This form makes the multiplicity-sensitive counting transparent. -/
theorem opposite_pairing_longer_of_edge_lists
    {α : Type*} (p q : List α) (ab cd : α) (ell : ℕ)
    (_hp : ell ≤ (p ++ [ab]).length)
    (_hq : ell ≤ (q ++ [cd]).length)
    (_hell : 1 ≤ ell) : ell < (p ++ q ++ [ab, cd]).length := by
  simp only [List.length_append, List.length_cons, List.length_nil] at _hp _hq ⊢
  omega

/-- A cycle using one new switch edge contains an old path of length at least
`g`, and therefore is longer than the old shortest-cycle length `ell < g`.
This is again length of edge identities, with no simplification to endpoint
pairs. -/
theorem one_new_edge_cycle_longer
    {α : Type*} (p : List α) (ac : α) (ell g : ℕ)
    (hpath : g ≤ p.length) (hell : ell < g) : ell < (p ++ [ac]).length := by
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

end MECD.Section8Switch
