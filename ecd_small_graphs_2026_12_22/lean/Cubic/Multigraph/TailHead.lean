module
public import Cubic.Multigraph.Walk
public import Cubic.Multigraph.Orientation
public import Cubic.Multigraph.Connectivity
@[expose] public section

/-!
# Multigraphs from tail and head data, coverings, voltage lifts and dart walks

An oriented multigraph whose edges are all present is given by total functions
`tail head : β → α` on its edge names. `Graph.ofTailHead tail head` is the shared `Graph` with
these endpoints: edge `e` joins `tail e` and `head e`, and is a loop when they coincide. Its darts
are `(e, false)`, leaving `tail e`, and `(e, true)`, leaving `head e`, following the convention of
`Cubic/Multigraph/Orientation.lean`.

## Design choice

`ofTailHead` is defined directly on `Graph`, not through `Graph.FiniteData`. A `FiniteData` table
requires finite vertex and edge lists and endpoints on a subtype of the listed edges. The
tail/head data here is total on an arbitrary edge type `β`, which is what covering maps, voltage
lifts with infinite groups, and the permutation lifts need. A finite table is recovered by
instantiating `β` with a finite type; nothing in this file needs that.

## Contents

* `ofTailHead`, `ofTailHead_isLink_iff`, `ofTailHead_inc_iff`: the graph and its incidence.
* `degree_ofTailHead_eq`: the degree is the number of darts leaving the vertex (finitely many
  edge names).
* `IsCoveringTH`: covering maps of tail/head data, bijective on the darts leaving each vertex.
* `permLiftTH`, `voltageLiftTH`, `voltageLiftTH_isLink_iff`: permutation and voltage lifts, as
  `ofTailHead` of the lifted endpoint data.
* `IsWalkFrom`, `exists_walk_of_isWalkFrom`: a dart list read from a vertex is an edge-identified
  walk of the shared graph with the same edge sequence.
* `preconnected_iff_walks`, `reflTransGen_isLink_iff_walks`: preconnectedness, and reachability by
  single edges, are existence of dart walks.
* `ncard_edgeBoundary_ofTailHead`, `edgeConnAtLeast_ofTailHead_iff`: the edge boundary of a vertex
  set counts the edge names whose ends lie on different sides; edge connectivity is the cut
  condition on the endpoint data.
-/

namespace Graph

variable {α β : Type*}

/-- The multigraph with every edge of `β` present, joining `tail e` and `head e`. -/
def ofTailHead (tail head : β → α) : Graph α β where
  vertexSet := Set.univ
  IsLink e x y := (x = tail e ∧ y = head e) ∨ (x = head e ∧ y = tail e)
  edgeSet := Set.univ
  isLink_symm _ _ := ⟨fun _ _ h => by
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Or.inr ⟨h1, h0⟩
    · exact Or.inl ⟨h1, h0⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro e x y v w h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp_all
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ => ⟨tail e, head e, Or.inl ⟨rfl, rfl⟩⟩, fun _ => Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

theorem ofTailHead_isLink_iff (tail head : β → α) (e : β) (x y : α) :
    (ofTailHead tail head).IsLink e x y ↔
      (x = tail e ∧ y = head e) ∨ (x = head e ∧ y = tail e) :=
  Iff.rfl

/-- An edge is incident with `x` exactly when `x` is its tail or its head. -/
theorem ofTailHead_inc_iff (tail head : β → α) (e : β) (x : α) :
    (ofTailHead tail head).Inc e x ↔ x = tail e ∨ x = head e := by
  constructor
  · rintro ⟨y, h⟩
    rcases h with ⟨h0, _⟩ | ⟨h0, _⟩
    · exact Or.inl h0
    · exact Or.inr h0
  · rintro (h | h)
    · exact ⟨head e, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨tail e, Or.inr ⟨h, rfl⟩⟩

/-- The origin of a dart: `tail e` for `(e, false)`, `head e` for `(e, true)`. -/
def originTH (tail head : β → α) (d : β × Bool) : α :=
  if d.2 then head d.1 else tail d.1

/-- The vertex at which a dart arrives: the origin of its reverse. -/
def dartEndTH (tail head : β → α) (d : β × Bool) : α :=
  originTH tail head (d.1, !d.2)

/-- Every dart joins its origin and its arrival vertex by its underlying edge name. -/
theorem isLink_originTH_dartEndTH (tail head : β → α) (d : β × Bool) :
    (ofTailHead tail head).IsLink d.1 (originTH tail head d) (dartEndTH tail head d) := by
  rcases d with ⟨e, b⟩
  cases b
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- The orientation of `ofTailHead tail head` given by its endpoint data. -/
private def orientationTH (tail head : β → α) :
    Graph.OrientedGraph (ofTailHead tail head) where
  tail e := tail e.1
  head e := head e.1
  isLink _ := Or.inl ⟨rfl, rfl⟩

/-- The degree in `ofTailHead tail head` is the number of darts leaving the vertex, when the
edge names are finite. Loops contribute both of their darts. -/
theorem degree_ofTailHead_eq [Finite β] (tail head : β → α) (v : α) :
    (ofTailHead tail head).degree v =
      Nat.card {d : β × Bool // originTH tail head d = v} := by
  rw [← Graph.OrientedGraph.incidenceDegree_eq_degree (orientationTH tail head) v]
  unfold Graph.OrientedGraph.incidenceDegree
  let dartEq : (ofTailHead tail head).edgeSet × Bool ≃ β × Bool :=
    Equiv.prodCongr
      (Equiv.subtypeUnivEquiv (p := fun e : β => e ∈ (ofTailHead tail head).edgeSet)
        (fun _ => Set.mem_univ _)) (Equiv.refl Bool)
  refine Nat.card_congr (Equiv.subtypeEquiv dartEq ?_)
  intro d
  rcases d with ⟨⟨_, _⟩, _⟩
  rfl

/-- A covering of tail/head data. `p` maps the vertices of the cover to those of the base and
`q` maps its edges to the base edges. The endpoints are compatible, and for every cover vertex
`x` the darts of the cover leaving `x` are mapped bijectively onto the darts of the base leaving
`p x`. -/
def IsCoveringTH {α' β' : Type*} (tailL headL : β' → α') (tailG headG : β → α)
    (p : α' → α) (q : β' → β) : Prop :=
  (∀ e, p (tailL e) = tailG (q e) ∧ p (headL e) = headG (q e)) ∧
    ∀ x : α', Set.BijOn (fun d : β' × Bool => (q d.1, d.2))
      {d : β' × Bool | (if d.2 then headL d.1 else tailL d.1) = x}
      {d : β × Bool | (if d.2 then headG d.1 else tailG d.1) = p x}

/-- The permutation lift with sheets `F`: the edge `e` at sheet `f` joins `(tail e, f)` to
`(head e, σ e f)`. -/
def permLiftTH {F : Type*} (tail head : β → α) (σ : β → Equiv.Perm F) :
    Graph (α × F) (β × F) :=
  ofTailHead (fun x => (tail x.1, x.2)) (fun x => (head x.1, σ x.1 x.2))

/-- The voltage lift over an additive group `D`: the permutation lift by translations. -/
def voltageLiftTH {D : Type*} [AddGroup D] (tail head : β → α) (γ : β → D) :
    Graph (α × D) (β × D) :=
  permLiftTH tail head (fun e => Equiv.addRight (γ e))

/-- The endpoints of the voltage lift of an edge `(e, f)` are `(tail e, f)` and
`(head e, f + γ e)`. -/
theorem voltageLiftTH_isLink_iff {D : Type*} [AddGroup D] (tail head : β → α) (γ : β → D)
    (e : β) (f : D) (x y : α × D) :
    (voltageLiftTH tail head γ).IsLink (e, f) x y ↔
      (x = (tail e, f) ∧ y = (head e, f + γ e)) ∨
        (x = (head e, f + γ e) ∧ y = (tail e, f)) :=
  Iff.rfl

/-- `IsWalkFrom tail head v c w`: the dart list `c`, read from `v`, is a walk ending at `w`. -/
def IsWalkFrom (tail head : β → α) : α → List (β × Bool) → α → Prop
  | v, [], w => v = w
  | v, d :: c, w => originTH tail head d = v ∧ IsWalkFrom tail head (dartEndTH tail head d) c w

/-- A dart walk is an edge-identified walk of `ofTailHead tail head` with the same edge sequence. -/
theorem exists_walk_of_isWalkFrom (tail head : β → α) :
    ∀ (c : List (β × Bool)) (v w : α), IsWalkFrom tail head v c w →
      ∃ p : (ofTailHead tail head).Walk v w, p.edges = c.map Prod.fst
  | [], v, w, h => by
      change v = w at h
      subst h
      exact ⟨Graph.Walk.nil v, rfl⟩
  | d :: c, v, w, h => by
      obtain ⟨h0, h1⟩ := h
      obtain ⟨p, hp⟩ := exists_walk_of_isWalkFrom tail head c (dartEndTH tail head d) w h1
      refine ⟨Graph.Walk.cons (G := ofTailHead tail head) d.1 ?_ p, ?_⟩
      · rw [← h0]
        exact isLink_originTH_dartEndTH tail head d
      · simp [hp]

/-- An edge-identified walk of the shared graph is a dart walk with the same edge sequence. -/
private theorem isWalkFrom_of_walk (tail head : β → α) {v w : α}
    (p : (ofTailHead tail head).Walk v w) :
    ∃ c : List (β × Bool), IsWalkFrom tail head v c w ∧ c.map Prod.fst = p.edges := by
  induction p with
  | nil x => exact ⟨[], rfl, rfl⟩
  | @cons x y z e h p ih =>
      obtain ⟨c, hc, hce⟩ := ih
      rw [ofTailHead_isLink_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(e, false) :: c, ⟨rfl, hc⟩, by simp [hce]⟩
      · exact ⟨(e, true) :: c, ⟨rfl, hc⟩, by simp [hce]⟩

/-- The shared edge boundary of `S` is the set of edge names whose two ends lie on different
sides of `S`. -/
private theorem edgeBoundary_ofTailHead (tail head : β → α) (S : Set α) :
    (ofTailHead tail head).edgeBoundary S = {e | (tail e ∈ S) ≠ (head e ∈ S)} := by
  ext e
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    rw [ofTailHead_isLink_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [hx, hy]
    · simp [hx, hy]
  · intro he
    change (tail e ∈ S) ≠ (head e ∈ S) at he
    by_cases hT : tail e ∈ S
    · have hH : head e ∉ S := fun hH => he (by simp [hT, hH])
      exact ⟨tail e, hT, head e, hH, Or.inl ⟨rfl, rfl⟩⟩
    · have hH : head e ∈ S := by
        by_contra hH
        exact he (by simp [hT, hH])
      exact ⟨head e, hH, tail e, hT, Or.inr ⟨rfl, rfl⟩⟩

/-- Preconnectedness of the shared graph is existence of dart walks between all vertices. -/
theorem preconnected_iff_walks (tail head : β → α) :
    (ofTailHead tail head).Preconnected ↔
      ∀ u v : α, ∃ c : List (β × Bool), IsWalkFrom tail head u c v := by
  constructor
  · intro h u v
    have hu : u ∈ V(ofTailHead tail head) := Set.mem_univ u
    have hv : v ∈ V(ofTailHead tail head) := Set.mem_univ v
    have hr : (ofTailHead tail head).toSimpleGraph.Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
      (preconnected_iff_toSimpleGraph (G := ofTailHead tail head)).mp h ⟨u, hu⟩ ⟨v, hv⟩
    obtain ⟨p⟩ := (Walk.nonempty_iff_reachable (G := ofTailHead tail head) hu hv).2 hr
    obtain ⟨c, hc, -⟩ := isWalkFrom_of_walk tail head p
    exact ⟨c, hc⟩
  · intro h
    apply (preconnected_iff_toSimpleGraph (G := ofTailHead tail head)).mpr
    intro x y
    obtain ⟨c, hc⟩ := h x.1 y.1
    obtain ⟨p, -⟩ := exists_walk_of_isWalkFrom tail head c x.1 y.1 hc
    exact (Walk.nonempty_iff_reachable (G := ofTailHead tail head) x.2 y.2).1 ⟨p⟩

/-- Reachability by single steps of the shared graph is existence of a dart walk. -/
theorem reflTransGen_isLink_iff_walks (tail head : β → α) (u v : α) :
    Relation.ReflTransGen (fun x y => ∃ e, (ofTailHead tail head).IsLink e x y) u v ↔
      ∃ c : List (β × Bool), IsWalkFrom tail head u c v := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[], rfl⟩
    | @head _ _ hxy _ ih =>
        obtain ⟨c, hc⟩ := ih
        obtain ⟨e, he⟩ := hxy
        rw [ofTailHead_isLink_iff] at he
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨(e, false) :: c, ⟨rfl, hc⟩⟩
        · exact ⟨(e, true) :: c, ⟨rfl, hc⟩⟩
  · rintro ⟨c, hc⟩
    induction c generalizing u with
    | nil =>
        change u = v at hc
        subst hc
        exact Relation.ReflTransGen.refl
    | cons d c ih =>
        obtain ⟨h0, h1⟩ := hc
        have hlink : (ofTailHead tail head).IsLink d.1 u (dartEndTH tail head d) := by
          rw [← h0]
          exact isLink_originTH_dartEndTH tail head d
        exact Relation.ReflTransGen.head ⟨d.1, hlink⟩ (ih _ h1)

/-- The shared edge boundary counts the edge names with ends on different sides, as a natural
number cardinality of the subtype. -/
theorem ncard_edgeBoundary_ofTailHead (tail head : β → α) (S : Set α) :
    ((ofTailHead tail head).edgeBoundary S).ncard =
      Nat.card {e : β // (tail e ∈ S) ≠ (head e ∈ S)} := by
  rw [edgeBoundary_ofTailHead]
  exact (Nat.card_coe_set_eq _).symm

/-- Cut form of shared edge connectivity on endpoint data. -/
theorem edgeConnAtLeast_ofTailHead_iff (tail head : β → α) (k : ℕ) :
    (ofTailHead tail head).EdgeConnAtLeast k ↔
      ∀ S : Set α, S.Nonempty → Sᶜ.Nonempty →
        k ≤ Nat.card {e : β // (tail e ∈ S) ≠ (head e ∈ S)} := by
  constructor
  · intro h S hS hSc
    have hsub : S ⊆ V(ofTailHead tail head) := fun x _ => Set.mem_univ x
    obtain ⟨x, hx⟩ := hSc
    have hc : (V(ofTailHead tail head) \ S).Nonempty := ⟨x, Set.mem_univ x, hx⟩
    rw [← ncard_edgeBoundary_ofTailHead]
    exact h S hsub hS hc
  · intro h S _ hS hSc
    obtain ⟨x, -, hx⟩ := hSc
    have hc : Sᶜ.Nonempty := ⟨x, hx⟩
    rw [ncard_edgeBoundary_ofTailHead]
    exact h S hS hc

end Graph
