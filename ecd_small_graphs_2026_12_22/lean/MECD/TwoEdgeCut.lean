module

public import MECD.PrereqE4
public import MECD.Core

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Decomposition at a proper 2-edge cut (paper P15, `thm:two-edge-cut-decomposition`)

Multigraph version on the shared `Graph`. The decomposition engine uses odd internal-edge counts on
the two shores. Degree divisibility by four is one sufficient condition for those parities, while
the public one-shore theorem needs only oddness on the chosen shore. Connectivity is not used.

* `MECD.sideClosure G A x₁ x₂`: the side `A` with its inner edges and a fresh edge `Sum.inr ()`
  joining `x₁` and `x₂`. Parallel edges to existing `x₁x₂` edges are allowed.
* `MECD.ProperTwoEdgeCutData`: the geometric cut hypotheses.
* `MECD.ProperTwoEdgeCut`: the geometric data together with odd internal-edge counts on both sides.
* `MECD.ProperTwoEdgeCutData.of_fourDivisibleDegrees`: degree divisibility by four implies those
  two parity hypotheses by the degree-sum identity.

The index theorem and the restriction/gluing constructions follow in `MECD.TwoEdgeCutECD`.
-/

namespace MECD

open Graph

universe u v

variable {α : Type u} {β : Type v}

/-- The side `A` with its inner edges, plus a fresh edge `Sum.inr ()` joining `x₁` and `x₂`. The
vertex set is `A`. The old edges are `Sum.inl e` for the edges `e` of `G` with both ends in `A`. -/
def sideClosure (G : Graph α β) (A : Set α) {x₁ x₂ : α} (hx₁ : x₁ ∈ A) (hx₂ : x₂ ∈ A) :
    Graph α (β ⊕ Unit) where
  vertexSet := A
  IsLink f u v := Sum.elim (fun e => G.IsLink e u v ∧ u ∈ A ∧ v ∈ A)
    (fun _ => (u = x₁ ∧ v = x₂) ∨ (u = x₂ ∧ v = x₁)) f
  isLink_symm e _ := ⟨by
    intro a b h
    cases e with
    | inl e =>
      simp only [Sum.elim_inl] at h ⊢
      exact ⟨h.1.symm, h.2.2, h.2.1⟩
    | inr _ =>
      simp only [Sum.elim_inr] at h ⊢
      exact (Or.imp And.symm And.symm h).symm⟩
  eq_or_eq_of_isLink_of_isLink f x y w z h1 h2 := by
    cases f with
    | inl e =>
      simp only [Sum.elim_inl] at h1 h2
      exact (G.eq_or_eq_of_isLink_of_isLink h1.1 h2.1).elim Or.inl Or.inr
    | inr _ =>
      simp only [Sum.elim_inr] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp
  left_mem_of_isLink f u v h := by
    cases f with
    | inl e =>
      simp only [Sum.elim_inl] at h
      exact h.2.1
    | inr _ =>
      simp only [Sum.elim_inr] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hx₁
      · exact hx₂

/-- Hypotheses of a proper 2-edge cut: the edges `e₁ = x₁y₁` and `e₂ = x₂y₂` are the only edges
between `A` and `V(G) ∖ A`, with `x₁ ≠ x₂` in `A` and `y₁ ≠ y₂` outside `A`. This is data about
`G`, not a conclusion. -/
structure ProperTwoEdgeCutData (G : Graph α β) (A : Set α) where
  e₁ : β
  e₂ : β
  x₁ : α
  x₂ : α
  y₁ : α
  y₂ : α
  link₁ : G.IsLink e₁ x₁ y₁
  link₂ : G.IsLink e₂ x₂ y₂
  edges_ne : e₁ ≠ e₂
  x₁_mem : x₁ ∈ A
  x₂_mem : x₂ ∈ A
  y₁_mem : y₁ ∈ V(G) \ A
  y₂_mem : y₂ ∈ V(G) \ A
  x_ne : x₁ ≠ x₂
  y_ne : y₁ ≠ y₂
  /-- Every edge other than the two cut edges has both ends on one side. -/
  cut : ∀ e u v, G.IsLink e u v → e ≠ e₁ → e ≠ e₂ → (u ∈ A ↔ v ∈ A)
  subset : A ⊆ V(G)
  finite_vertices : V(G).Finite
  finite_edges : E(G).Finite
  loopless : G.Loopless

/-- A proper 2-edge cut with the parity conditions needed by the restriction and gluing argument.
The geometric cut data is separated from these two shore parities so that the decomposition proof
can also be applied when parity is supplied directly. -/
structure ProperTwoEdgeCut (G : Graph α β) (A : Set α) extends ProperTwoEdgeCutData G A where
  odd_left : (G.innerEdges A).ncard % 2 = 1
  odd_right : (G.innerEdges (V(G) \ A)).ncard % 2 = 1

namespace ProperTwoEdgeCutData

variable {G : Graph α β} {A : Set α} (T : ProperTwoEdgeCutData G A)

/-- The cut edges cross, so a walk that avoids them keeps its side. -/
theorem walk_side_of_avoid {S : Set α}
    (hS : ∀ x ∈ S, ∀ (e : β) (y : α), G.IsLink e x y → e ≠ T.e₁ → e ≠ T.e₂ → y ∈ S)
    {a b : α} (p : G.Walk a b) (hp : ∀ f ∈ p.edges, f ≠ T.e₁ ∧ f ≠ T.e₂) (ha : a ∈ S) :
    ∀ z ∈ p.vertices, z ∈ S := by
  induction p with
  | nil x =>
    intro z hz
    simp only [Graph.Walk.vertices, List.mem_singleton] at hz
    rw [hz]
    exact ha
  | @cons x y w f h q ih =>
    intro z hz
    simp only [Graph.Walk.vertices, List.mem_cons] at hz
    have hf := hp f (by simp [Graph.Walk.edges])
    have hy : y ∈ S := hS x ha f y h hf.1 hf.2
    rcases hz with rfl | hz
    · exact ha
    · exact ih (fun g hg => hp g (by simp [Graph.Walk.edges, hg])) hy z hz

/-- The two sides of the cut: a vertex lies in `A` iff every vertex of a walk avoiding the cut
edges does, relative to its start. -/
theorem mem_side_iff_of_avoid {a b : α} (p : G.Walk a b)
    (hp : ∀ f ∈ p.edges, f ≠ T.e₁ ∧ f ≠ T.e₂) (z : α) (hz : z ∈ p.vertices) :
    z ∈ A ↔ a ∈ A := by
  constructor
  · intro hzA
    by_contra ha
    exact walk_side_of_avoid T (S := Aᶜ)
      (fun x hx f y h hf1 hf2 => fun hyA => hx ((T.cut f x y h hf1 hf2).mpr hyA))
      p hp ha z hz hzA
  · intro ha
    exact walk_side_of_avoid T (S := A)
      (fun x hx f y h hf1 hf2 => (T.cut f x y h hf1 hf2).mp hx) p hp ha z hz

/-- Boundary identity for a side `S` whose cut behaviour is that of `A`: the boundary of `S` is the
two cut edges. -/
theorem edgeBoundary_eq_pair {S : Set α}
    (hcut : ∀ e u v, G.IsLink e u v → e ≠ T.e₁ → e ≠ T.e₂ → (u ∈ S ↔ v ∈ S))
    (h₁ : T.x₁ ∈ S ↔ T.y₁ ∉ S) (h₂ : T.x₂ ∈ S ↔ T.y₂ ∉ S) :
    G.edgeBoundary S = {T.e₁, T.e₂} := by
  ext e
  constructor
  · intro he
    by_contra hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
    obtain ⟨u, v, hl⟩ := exists_isLink_of_mem_edgeSet (Graph.edgeBoundary_subset S he)
    have hb := (Graph.mem_edgeBoundary_iff_of_isLink G hl _).mp he
    have hiff := hcut e u v hl hne.1 hne.2
    tauto
  · rintro (rfl | rfl)
    · exact (Graph.mem_edgeBoundary_iff_of_isLink G T.link₁ _).mpr (by tauto)
    · exact (Graph.mem_edgeBoundary_iff_of_isLink G T.link₂ _).mpr (by tauto)

/-- The number of edges inside a finite side `S` of the cut, `S ⊆ V(G)`, is odd when every degree
is divisible by four: the degree sum over `S` equals twice the inner edges plus the two cut edges. -/
theorem ncard_innerEdges_odd (hdeg : ∀ v ∈ V(G), 4 ∣ G.degree v)
    {S : Set α} (hS : S.Finite) (hSV : S ⊆ V(G))
    (hcut : ∀ e u v, G.IsLink e u v → e ≠ T.e₁ → e ≠ T.e₂ → (u ∈ S ↔ v ∈ S))
    (h₁ : T.x₁ ∈ S ↔ T.y₁ ∉ S) (h₂ : T.x₂ ∈ S ↔ T.y₂ ∉ S) :
    (G.innerEdges S).ncard % 2 = 1 := by
  have := T.loopless
  have := T.finite_edges.to_subtype
  have hsum := Graph.sum_degree_eq_two_mul_inner_add_boundary G T.finite_edges hS
  have hbd : (G.edgeBoundary S).ncard = 2 := by
    rw [T.edgeBoundary_eq_pair hcut h₁ h₂, Set.ncard_pair T.edges_ne]
  have hdvd : 4 ∣ ∑ x ∈ hS.toFinset, G.degree x :=
    Finset.dvd_sum fun x hx => hdeg x (hSV ((Set.Finite.mem_toFinset hS).mp hx))
  rw [hsum, hbd] at hdvd
  omega

end ProperTwoEdgeCutData

namespace ProperTwoEdgeCutData

variable {G : Graph α β} {A : Set α} (T : ProperTwoEdgeCutData G A)

/-- The paper's degree-divisibility hypothesis implies that both shores of a proper 2-edge cut
have odd internal-edge cardinality. -/
def of_fourDivisibleDegrees (hdeg : ∀ v ∈ V(G), 4 ∣ G.degree v) : ProperTwoEdgeCut G A := by
  let hcut := fun e u v h hne₁ hne₂ => T.cut e u v h hne₁ hne₂
  have hleft : (G.innerEdges A).ncard % 2 = 1 :=
    T.ncard_innerEdges_odd hdeg (T.finite_vertices.subset T.subset) T.subset hcut
      (by simp [T.x₁_mem, T.y₁_mem.2]) (by simp [T.x₂_mem, T.y₂_mem.2])
  have hright : (G.innerEdges (V(G) \ A)).ncard % 2 = 1 := by
    have hcut' : ∀ e u v, G.IsLink e u v → e ≠ T.e₁ → e ≠ T.e₂ →
        (u ∈ V(G) \ A ↔ v ∈ V(G) \ A) := by
      intro e u v h he₁ he₂
      exact ⟨fun hu => ⟨Graph.IsLink.right_mem h,
          fun hv => hu.2 ((T.cut e u v h he₁ he₂).mpr hv)⟩,
        fun hv => ⟨Graph.IsLink.left_mem h,
          fun hu => hv.2 ((T.cut e u v h he₁ he₂).mp hu)⟩⟩
    exact T.ncard_innerEdges_odd hdeg (T.finite_vertices.subset Set.sdiff_subset)
      Set.sdiff_subset hcut'
      (by simp [T.y₁_mem, T.x₁_mem]) (by simp [T.y₂_mem, T.x₂_mem])
  exact { toProperTwoEdgeCutData := T, odd_left := hleft, odd_right := hright }

end ProperTwoEdgeCutData

namespace ProperTwoEdgeCut

/-- The inner edges of the side `A` form an odd set. -/
theorem ncard_innerEdges_A_odd {G : Graph α β} {A : Set α} (T : ProperTwoEdgeCut G A) :
    (G.innerEdges A).ncard % 2 = 1 := T.odd_left

end ProperTwoEdgeCut

end MECD
