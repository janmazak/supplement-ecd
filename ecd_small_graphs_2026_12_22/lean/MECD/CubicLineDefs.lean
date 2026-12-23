module

public import MECD.Core
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! Definitions for line graphs of bridgeless cubic graphs (paper `sec:markstrom`).

A cubic multigraph with a perfect matching `M` is described by two permutations of its vertices. The
2-factor `F = G - M` is oriented, and `σ v` is the vertex after `v` on its cycle. The edge of `F` from
`v` to `σ v` is called the *arc* `v`, so arcs are named by vertices, and the two arcs at a vertex `v`
are `v` and `σ⁻¹ v`. The other end of the edge of `M` at `v` is `p v`.
A union of cycles of `F` is a vertex set invariant under `σ`. -/

namespace MECD.CubicLine

/-- A cubic multigraph with a perfect matching and an oriented complementary 2-factor. -/
structure Rot (V : Type*) where
  σ : Equiv.Perm V
  p : Equiv.Perm V
  σ_ne : ∀ v, σ v ≠ v
  p_ne : ∀ v, p v ≠ v
  p_p : ∀ v, p (p v) = v

variable {V : Type*} [Fintype V] [DecidableEq V] (R : Rot V)

/-- `S` is a union of cycles of the 2-factor. -/
def Rot.Inv (S : Finset V) : Prop := ∀ v, v ∈ S ↔ R.σ v ∈ S

/-- A class of matching edges, represented by both ends of each edge. On every union of
cycles of the 2-factor its number of ends has the parity of the order of the union. -/
structure Rot.RainbowClass (X : Finset V) : Prop where
  closed : ∀ v ∈ X, R.p v ∈ X
  parity : ∀ S, R.Inv S → Even ((S ∩ X).card + S.card)

/-- Two classes of the complementary matching. All remaining edges have the third colour. -/
structure Rot.Rainbow (X Y : Finset V) : Prop where
  left : R.RainbowClass X
  right : R.RainbowClass Y
  disj : Disjoint X Y

/-- Inclusion-minimality of the union, with the 2-factor fixed. -/
def Rot.MinimalUnion (X Y : Finset V) : Prop :=
  ∀ A B, R.Rainbow A B → A ∪ B ⊆ X ∪ Y → A ∪ B = X ∪ Y

/-- Cycle-space criterion for a forest after contracting each cycle of the 2-factor:
no nonempty subset of the edges has even degree at every contracted vertex. Testing
all unions of cycles is equivalent by additivity. A loop contributes both its ends. -/
def Rot.ContractedForest (X : Finset V) : Prop :=
  ∀ T ⊆ X, (∀ v ∈ T, R.p v ∈ T) → (∀ S, R.Inv S → Even (S ∩ T).card) → T = ∅

/-- A colouring of the arcs red (`0`) and blue (`1`) that changes exactly at the ends of `X ∪ Y`. -/
def Rot.IsArcColouring (W : Finset V) (c : V → ZMod 2) : Prop :=
  ∀ v, c v + c (R.σ.symm v) = if v ∈ W then 1 else 0

/-- A labelling of the arcs that is constant along each red and each blue tour. -/
def Rot.IsLabelling (W : Finset V) (c l : V → ZMod 2) : Prop :=
  (∀ v ∉ W, l v = l (R.σ.symm v)) ∧
    ∀ v ∈ W, ∀ a, (a = v ∨ a = R.σ.symm v) → ∀ b, (b = R.p v ∨ b = R.σ.symm (R.p v)) →
      c a = c b → l a = l b

/-- The marks `D` and the classes `κ` of the arcs in the (possibly split) trails of the 2-factor. The
transitions of these trails at `v` belong to the classes of the arcs `v` and `σ⁻¹ v`; these differ
only where a trail is split. -/
structure Rot.Marks (W D : Finset V) (κ : V → ZMod 2) : Prop where
  disj : Disjoint D W
  /-- The number of marks on each cycle has the parity of its length. -/
  parity : ∀ S, R.Inv S → Even ((S ∩ D).card + S.card)
  unmarked : ∀ v ∉ D, κ v = κ (R.σ.symm v)
  one : ∀ v ∈ D, R.p v ∉ D → κ v = κ (R.σ.symm v)
  /-- If both ends of an omitted edge are marked, it is where two trails meet or one is split. -/
  both : ∀ v ∈ D, R.p v ∈ D → κ v ≠ κ (R.p v) ∧
    (κ v = κ (R.σ.symm v) ↔ κ (R.p v) = κ (R.σ.symm (R.p v)))
  /-- If no end of an omitted edge is marked, its detours belong to tours of different colours. -/
  none : ∀ v ∉ D, v ∉ W → R.p v ∉ D → ∀ c, R.IsArcColouring W c → c v ≠ c (R.p v)
  /-- Every union of (split) trails has even length. -/
  even : ∀ T : Finset V, (∀ v, κ v = κ (R.σ.symm v) → (v ∈ T ↔ R.σ.symm v ∈ T)) →
    Even (T.card + (T ∩ D).card)

/-- Four transitions at a vertex of the line graph, each with its class and bit: every class occurs
zero or two times, the second time with the other bit. -/
def IsAlt (x : Fin 4 → ℕ × Bool) : Prop :=
  (∀ i j, i ≠ j → (x i).1 = (x j).1 → (x i).2 ≠ (x j).2) ∧ ∀ i, ∃ j, j ≠ i ∧ (x j).1 = (x i).1

/-- A local ecd colouring of the line graph with four classes. The triangle of the line graph at `v`
has the edges `(v, 0)` joining the two arcs at `v`, `(v, 1)` joining the arc `σ⁻¹ v` to the matching
edge, and `(v, 2)` joining the arc `v` to the matching edge. -/
structure Rot.IsLineColouring (f : V → Fin 3 → ℕ × Bool) : Prop where
  lt : ∀ v i, (f v i).1 < 4
  arc : ∀ v, IsAlt ![f v 0, f v 2, f (R.σ v) 0, f (R.σ v) 1]
  matching : ∀ v, IsAlt ![f v 1, f v 2, f (R.p v) 1, f (R.p v) 2]

end MECD.CubicLine
