module

public import Cubic.Multigraph.Matching
public import Cubic.Multigraph.Factor
public import Cubic.Multigraph.Connectivity

@[expose] public section

/-! External results on `r`-graphs used in the paper's `thm:markstrom`, stated as axioms. -/

namespace MECD.External

open Graph

universe u v

/-- An `r`-graph: a finite loopless `r`-regular multigraph with at least `r` edges leaving each odd
set of vertices. -/
structure IsRGraph {α : Type u} {β : Type v} (G : Graph α β) (r : ℕ) : Prop where
  loopless : G.Loopless
  finite_vertices : V(G).Finite
  finite_edges : E(G).Finite
  degree : ∀ v ∈ V(G), G.degree v = r
  cut : ∀ S ⊆ V(G), Odd S.ncard → r ≤ (G.edgeBoundary S).ncard

/-- **Edmonds' theorem** in the form of P. D. Seymour, "On multi-colourings of cubic graphs, and
conjectures of Fulkerson and Tutte", Proc. London Math. Soc. (3) 38 (1979), 423--460, (2.2): for some
`p > 0`, an `r`-graph has a list of `r p` perfect matchings covering every edge exactly `p` times. -/
axiom edmonds_rGraph {α : Type u} {β : Type v} (G : Graph α β) (r : ℕ) (hG : IsRGraph G r) :
    ∃ (p : ℕ) (M : Fin (r * p) → Set β), 0 < p ∧ (∀ i, G.IsPerfectMatching (M i)) ∧
      ∀ e ∈ E(G), {i | e ∈ M i}.ncard = p

/-- **Rizzi's theorem**: R. Rizzi, "Indecomposable r-graphs and some other counterexamples",
J. Graph Theory 32 (1999), 1--15, Proposition 8.1: for `r > 3`, every `r`-graph has two disjoint
joins, that is, disjoint edge sets with odd degree at every vertex. -/
axiom rizzi_disjoint_joins {α : Type u} {β : Type v} (G : Graph α β) (r : ℕ) (hr : 3 < r)
    (hG : IsRGraph G r) : ∃ J₁ J₂ : Set β, G.IsJoin J₁ ∧ G.IsJoin J₂ ∧ Disjoint J₁ J₂

end MECD.External
