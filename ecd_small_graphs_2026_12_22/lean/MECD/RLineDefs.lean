module

public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-! Definitions for line graphs of `r`-graphs (paper `sec:r-graphs`).

A loopless multigraph is given by its darts (half-edges). The vertex of a dart `d` is `A.at d`, and the
other half of its edge is `A.inv d`. The vertices of the line graph are the pairs `{d, inv d}`, and its
edges are the unordered pairs of distinct darts at a common vertex (`Valid`).
An Euler tour is described by its transitions, a fixed-point-free involution of the darts. The tours are
the minimal sets of darts closed under the transitions and `inv`. -/

namespace MECD.RLine

/-- A loopless multigraph with vertices `V`, given by its darts `D`. -/
structure DG (V D : Type*) where
  at' : D → V
  inv : D → D
  inv_inv : ∀ d, inv (inv d) = d
  at_inv_ne : ∀ d, at' (inv d) ≠ at' d

variable {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] (A : DG V D)

/-- The number of darts at `v`. -/
def DG.deg (v : V) : ℕ := (Finset.univ.filter fun d => A.at' d = v).card

/-- An edge of the line graph: two distinct darts at a common vertex. -/
def DG.Valid (q : Sym2 D) : Prop := ¬ q.IsDiag ∧ ∀ a ∈ q, ∀ b ∈ q, A.at' a = A.at' b

/-- The edge `q` of the line graph is incident with its vertex `{d, inv d}`. -/
def DG.Star (d : D) (q : Sym2 D) : Prop := A.Valid q ∧ (d ∈ q ∨ A.inv d ∈ q)

/-- `f` is a local ecd colouring with classes below `k` of the edges of the line graph in `P`. -/
structure DG.IsPartial (P : Sym2 D → Prop) (k : ℕ) (f : Sym2 D → ℕ × Bool) : Prop where
  lt : ∀ q, A.Valid q → P q → (f q).1 < k
  sep : ∀ d q q', A.Star d q → A.Star d q' → P q → P q' → q ≠ q' → (f q).1 = (f q').1 →
    (f q).2 ≠ (f q').2
  part : ∀ d q, A.Star d q → P q → ∃ q', A.Star d q' ∧ P q' ∧ q' ≠ q ∧ (f q').1 = (f q).1

/-! ### Cycles in cliques -/

section Lists

variable {X : Type*} [DecidableEq X]

/-- The edges of the cycle through the vertices in the list `l`, in this order. -/
def cycEdges (l : List X) : Multiset (Sym2 X) :=
  (List.zipWith (fun a b => s(a, b)) l (l.rotate 1) : List (Sym2 X))

/-- The edges of all cycles in a list. -/
def allCycEdges (L : List (List X)) : Multiset (Sym2 X) := (L.map cycEdges).sum

/-- The edges of the complete graph on `S`. -/
def allPairs (S : Finset X) : Multiset (Sym2 X) := (S.sym2.filter fun q => ¬ q.IsDiag).val

/-- `L` consists of squares and at most `h` cycles of length 6. -/
def IsLocal (L : List (List X)) (h : ℕ) : Prop :=
  (∀ l ∈ L, l.Nodup ∧ (l.length = 4 ∨ l.length = 6)) ∧ (L.filter fun l => l.length = 6).length ≤ h

end Lists

/-- `cyc v` decomposes the edges of the clique at `v` outside `P` into squares and 6-cycles. -/
structure DG.LocalCycles (P : Sym2 D → Prop) (cyc : V → List (List D)) : Prop where
  at_eq : ∀ v, ∀ l ∈ cyc v, ∀ d ∈ l, A.at' d = v
  nodup : ∀ v, ∀ l ∈ cyc v, l.Nodup ∧ (l.length = 4 ∨ l.length = 6)
  edges_nodup : ∀ v, (allCycEdges (cyc v)).Nodup
  mem_iff : ∀ v q, q ∈ allCycEdges (cyc v) ↔ A.Valid q ∧ (∀ a ∈ q, A.at' a = v) ∧ ¬ P q

/-- Two local cycles meet at a vertex of the line graph. -/
def DG.Meets (l l' : List D) : Prop := ∃ d ∈ l, d ∈ l' ∨ A.inv d ∈ l'

/-! ### One family of tours -/

/-- `τ` is the transition system of Euler tours, one in every component: a set of darts closed under
the transitions and `inv` contains all or no darts at each vertex. -/
structure DG.Euler (τ : D → D) : Prop where
  at_eq : ∀ d, A.at' (τ d) = A.at' d
  ne : ∀ d, τ d ≠ d
  invol : ∀ d, τ (τ d) = d
  euler : ∀ S : Finset D, (∀ d, d ∈ S ↔ A.inv d ∈ S) → (∀ d, d ∈ S ↔ τ d ∈ S) →
    ∀ d d', A.at' d = A.at' d' → (d ∈ S ↔ d' ∈ S)

/-! ### Three families of tours from a flow -/

/-- A nowhere-zero `Z₂²`-flow on a graph with odd degrees: the three values are `0, 1, 2`, and each
occurs an odd number of times at every vertex. -/
structure DG.Flow (val : D → Fin 3) : Prop where
  inv_eq : ∀ d, val (A.inv d) = val d
  odd : ∀ v i, Odd (Finset.univ.filter fun d => A.at' d = v ∧ val d = i).card

/-- `S` is a union of tours of type `i`, which avoid the value `i`. -/
def DG.TourClosed (val : D → Fin 3) (τ : Fin 3 → D → D) (i : Fin 3) (S : Finset D) : Prop :=
  (∀ d ∈ S, val d ≠ i) ∧ (∀ d, d ∈ S ↔ A.inv d ∈ S) ∧ ∀ d, val d ≠ i → (d ∈ S ↔ τ i d ∈ S)

/-- Transition systems `τ i` of Euler tours of the three types such that the transitions at every
vertex form a Hamilton cycle of its clique. -/
structure DG.Tours (val : D → Fin 3) (τ : Fin 3 → D → D) : Prop where
  at_eq : ∀ i d, val d ≠ i → A.at' (τ i d) = A.at' d
  val_ne : ∀ i d, val d ≠ i → val (τ i d) ≠ i
  ne : ∀ i d, val d ≠ i → τ i d ≠ d
  invol : ∀ i d, val d ≠ i → τ i (τ i d) = d
  euler : ∀ i S, A.TourClosed val τ i S → ∀ d d', A.at' d = A.at' d' → val d ≠ i → val d' ≠ i →
    (d ∈ S ↔ d' ∈ S)
  hamilton : ∀ S : Finset D, (∀ i d, val d ≠ i → (d ∈ S ↔ τ i d ∈ S)) →
    ∀ d d', A.at' d = A.at' d' → (d ∈ S ↔ d' ∈ S)

/-- An order of the vertices in which every vertex has an earlier neighbour or is the first one of its
component. -/
structure DG.IsOrder (ord : V → ℕ) : Prop where
  inj : Function.Injective ord
  step : ∀ v, (∃ d, A.at' d = v ∧ ord (A.at' (A.inv d)) < ord v) ∨
    ∃ S : Finset V, v ∈ S ∧ (∀ d, A.at' d ∈ S ↔ A.at' (A.inv d) ∈ S) ∧ ∀ u ∈ S, ord v ≤ ord u

/-- `det v` is the set of types of the tours that get a detour at `v`. -/
structure DG.Correction (val : D → Fin 3) (τ : Fin 3 → D → D) (ord : V → ℕ)
    (det : V → Finset (Fin 3)) : Prop where
  card : ∀ v, det v = ∅ ∨ (det v).card = 2
  /-- After the detours every union of tours of one type has even length. -/
  parity : ∀ i S, A.TourClosed val τ i S →
    Even (S.card / 2 + (Finset.univ.filter fun v => i ∈ det v ∧ ∃ d ∈ S, A.at' d = v).card)
  /-- If an edge of value `i` joins `v` to an earlier vertex and a tour of type `i` gets a detour at
  `v`, then `v` is the first vertex of this tour. -/
  first : ∀ d, val d ∈ det (A.at' d) → ord (A.at' (A.inv d)) < ord (A.at' d) →
    ∃ S, A.TourClosed val τ (val d) S ∧ (∃ d' ∈ S, A.at' d' = A.at' d) ∧
      ∀ d' ∈ S, ord (A.at' d) ≤ ord (A.at' d')

/-- The transition of type `i` at `d` is not replaced by a detour. The detour of type `i` at `v` replaces
the transition from `x v i` to `τ i (x v i)`. -/
def DG.Kept (val : D → Fin 3) (τ : Fin 3 → D → D) (det : V → Finset (Fin 3)) (x : V → Fin 3 → D)
    (i : Fin 3) (d : D) : Prop :=
  val d ≠ i ∧ ¬ (i ∈ det (A.at' d) ∧ (d = x (A.at' d) i ∨ d = τ i (x (A.at' d) i)))

/-- The edge `q` of the line graph is used by a tour of type `i` after the detours. The middle vertex of
the detour of type `i` at `v` is `z v i`. -/
def DG.Used (val : D → Fin 3) (τ : Fin 3 → D → D) (det : V → Finset (Fin 3)) (x z : V → Fin 3 → D)
    (i : Fin 3) (q : Sym2 D) : Prop :=
  (∃ d, A.Kept val τ det x i d ∧ q = s(d, τ i d)) ∨
    ∃ v, i ∈ det v ∧ (q = s(z v i, x v i) ∨ q = s(z v i, τ i (x v i)))

/-- Detours of the prescribed types such that no edge of the line graph is used twice. -/
structure DG.Detours (val : D → Fin 3) (τ : Fin 3 → D → D) (det : V → Finset (Fin 3))
    (x z : V → Fin 3 → D) : Prop where
  x_at : ∀ v, ∀ i ∈ det v, A.at' (x v i) = v
  x_val : ∀ v, ∀ i ∈ det v, val (x v i) ≠ i
  z_at : ∀ v, ∀ i ∈ det v, A.at' (z v i) = v
  z_val : ∀ v, ∀ i ∈ det v, val (z v i) = i
  disj : ∀ i j q, A.Used val τ det x z i q → A.Used val τ det x z j q → i = j

/-- Two colours for the tours of each type; `κ i v` is the colour of the tour of type `i` through `v`. -/
structure DG.TourClasses (val : D → Fin 3) (det : V → Finset (Fin 3)) (z : V → Fin 3 → D)
    (κ : Fin 3 → V → ZMod 2) : Prop where
  const : ∀ i d, val d ≠ i → κ i (A.at' (A.inv d)) = κ i (A.at' d)
  /-- Tours that meet in the middle vertex of two detours get different colours. -/
  ne : ∀ i v w, i ∈ det v → i ∈ det w → z w i = A.inv (z v i) → κ i v ≠ κ i w

end MECD.RLine
