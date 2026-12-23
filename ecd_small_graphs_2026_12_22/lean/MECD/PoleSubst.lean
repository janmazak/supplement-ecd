module

public import Cubic.Multigraph.Transport
public import Cubic.Multigraph.Walk

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Simultaneous substitution of pieces for vertices (E4e, shared candidate)

Given a graph `G : Graph α β`, a set `S ⊆ V(G)` of replaced vertices, a piece `Q a : Graph W F`
for each `a ∈ S` and, for each `a ∈ S` and each incident edge `e` of `a`, a terminal
`att a e : W` of the piece `Q a` (a vertex of `Q a`), the substituted graph `subst` has

* vertices `inl a` for the kept vertices `a ∈ V(G) \ S`, and `inr (a, w)` for the vertices `w` of
  the piece `Q a`, `a ∈ S`;
* edges `inl e` for the edges `e` of `G` (cross edges, with the same identity), and `inr (a, f)`
  for the edges `f` of the piece `Q a` (fresh identities);
* the cross edge `inl e` joins the endpoint of `e` at each end: `inr (a, att a e)` if `a ∈ S`,
  and `inl a` otherwise.

Nothing is assumed about the pieces beyond the existence of the terminal vertices. Parallel
edges of `G` stay distinct, and loops of `G` are carried over as loops of the substitution. The
injectivity of the terminals (each piece has one cross edge per terminal) is a hypothesis of the
consumers, not of the construction.
-/

namespace Graph

universe u v w f

variable {α : Type u} {β : Type v} {W : Type w} {F : Type f}

/-- The endpoint in the substitution of the end `a` of the edge `e`. -/
noncomputable def pieceEndpoint (S : Set α) (att : α → β → W) (a : α) (e : β) :
    α ⊕ (α × W) := by
  classical
  exact if a ∈ S then Sum.inr (a, att a e) else Sum.inl a

namespace PieceSubst

variable (G : Graph α β) (S : Set α) (Q : α → Graph W F) (att : α → β → W)

/-- Cross-edge incidence: `inl e` joins the endpoints of `e`. -/
def crossLink (e : β) (x y : α ⊕ (α × W)) : Prop :=
  ∃ a b : α, G.IsLink e a b ∧ x = pieceEndpoint S att a e ∧ y = pieceEndpoint S att b e

/-- Piece-edge incidence: `inr (a, f)` joins the vertices of the piece `Q a`, for `a ∈ S`. -/
def pieceLink (a : α) (f : F) (x y : α ⊕ (α × W)) : Prop :=
  a ∈ S ∧ ∃ x' y' : W, (Q a).IsLink f x' y' ∧ x = Sum.inr (a, x') ∧ y = Sum.inr (a, y')

/-- The vertex set: kept vertices of `G` and the vertices of the pieces. -/
def vertexSet' : Set (α ⊕ (α × W)) :=
  {x | Sum.elim (fun a => a ∈ V(G) ∧ a ∉ S) (fun p => p.1 ∈ S ∧ p.2 ∈ V(Q p.1)) x}

/-- The incidence relation of the substitution. -/
def linkRel (f : β ⊕ (α × F)) (x y : α ⊕ (α × W)) : Prop :=
  Sum.elim (fun e => crossLink G S att e x y) (fun p => pieceLink S Q p.1 p.2 x y) f

end PieceSubst

open PieceSubst in
/-- The simultaneous substitution of pieces `Q a` (for `a ∈ S`) for the vertices of `G`, with
terminals `att a e` for the incident edges `e` of `a`. Hypothesis: every terminal is a vertex of its
piece. (Vertices of `S` outside `V(G)` contribute pieces but no cross edges.) -/
noncomputable def pieceSubst (G : Graph α β) (S : Set α) (Q : α → Graph W F)
    (att : α → β → W)
    (hatt : ∀ a ∈ S, ∀ e, G.Inc e a → att a e ∈ V(Q a)) :
    Graph (α ⊕ (α × W)) (β ⊕ (α × F)) where
  vertexSet := vertexSet' G S Q
  IsLink := linkRel G S Q att
  isLink_symm := by
    intro f _
    refine ⟨fun x y h => ?_⟩
    rcases f with e | ⟨a, f⟩
    · obtain ⟨p, q, hpq, rfl, rfl⟩ := h
      exact ⟨q, p, hpq.symm, rfl, rfl⟩
    · obtain ⟨ha, x', y', hxy, rfl, rfl⟩ := h
      exact ⟨ha, y', x', hxy.symm, rfl, rfl⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro (e | ⟨a, f⟩) x y z t h1 h2
    · obtain ⟨p, q, hpq, rfl, rfl⟩ := h1
      obtain ⟨p', q', hpq', rfl, rfl⟩ := h2
      rcases G.eq_or_eq_of_isLink_of_isLink hpq hpq' with h | h
      · subst h
        exact Or.inl rfl
      · subst h
        exact Or.inr rfl
    · obtain ⟨ha, x', y', hxy, rfl, rfl⟩ := h1
      obtain ⟨_, z', t', hzt, rfl, rfl⟩ := h2
      rcases (Q a).eq_or_eq_of_isLink_of_isLink hxy hzt with h | h
      · subst h
        exact Or.inl rfl
      · subst h
        exact Or.inr rfl
  left_mem_of_isLink := by
    rintro (e | ⟨a, f⟩) x y h
    · obtain ⟨p, q, hpq, rfl, _⟩ := h
      change pieceEndpoint S att p e ∈ vertexSet' G S Q
      unfold pieceEndpoint
      classical
      by_cases hp : p ∈ S
      · simp only [hp, ite_true]
        exact ⟨hp, hatt p hp e ⟨q, hpq⟩⟩
      · simp only [hp, ite_false]
        exact ⟨hpq.left_mem, hp⟩
    · obtain ⟨ha, x', y', hxy, rfl, _⟩ := h
      exact ⟨ha, hxy.left_mem⟩


namespace PieceSubst

variable {G : Graph α β} {S : Set α} {Q : α → Graph W F} {att : α → β → W}
variable {hatt : ∀ a ∈ S, ∀ e, G.Inc e a → att a e ∈ V(Q a)}

/-- Cross edges of the substitution are the edges of `G` with their endpoints replaced. -/
theorem isLink_inl_iff (e : β) (x y : α ⊕ (α × W)) :
    (pieceSubst G S Q att hatt).IsLink (Sum.inl e) x y ↔ crossLink G S att e x y :=
  Iff.rfl

/-- Internal edges of the substitution are the edges of the pieces. -/
theorem isLink_inr_iff (a : α) (f : F) (x y : α ⊕ (α × W)) :
    (pieceSubst G S Q att hatt).IsLink (Sum.inr (a, f)) x y ↔ pieceLink S Q a f x y :=
  Iff.rfl

/-- Vertices of a piece, as vertices of the substitution. -/
theorem inr_mem_vertexSet {a : α} (ha : a ∈ S) {w : W} (hw : w ∈ V(Q a)) :
    (Sum.inr (a, w) : α ⊕ (α × W)) ∈ V(pieceSubst G S Q att hatt) :=
  ⟨ha, hw⟩

/-- The piece `Q a` embeds into the substitution through its own vertices and edges, for `a ∈ S`.
The embedding is the identity on the piece; it is the only place the piece's edges are used. -/
def pieceEmbedding {a : α} (ha : a ∈ S) :
    Graph.Embedding (Q a) (pieceSubst G S Q att hatt) where
  vertexMap w := Sum.inr (a, w)
  edgeMap f := Sum.inr (a, f)
  vertexMap_injective := by
    intro w w' h
    simpa using h
  edgeMap_injective := by
    intro f f' h
    simpa using h
  vertex_mem := by
    intro w hw
    exact ⟨ha, hw⟩
  edge_mem_iff := by
    intro f
    rw [(Q a).edge_mem_iff_exists_isLink, (pieceSubst G S Q att hatt).edge_mem_iff_exists_isLink]
    constructor
    · rintro ⟨x, y, h⟩
      exact ⟨Sum.inr (a, x), Sum.inr (a, y), ha, x, y, h, rfl, rfl⟩
    · rintro ⟨x, y, h⟩
      have h2 : pieceLink S Q a f x y := h
      obtain ⟨_, x', y', h', rfl, rfl⟩ := h2
      exact ⟨x', y', h'⟩
  isLink_iff := by
    intro f x y
    constructor
    · intro h
      exact ⟨ha, x, y, h, rfl, rfl⟩
    · rintro ⟨_, x', y', h', hx, hy⟩
      simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hx hy
      subst hx hy
      exact h'

end PieceSubst

end Graph
