module

public import Mathlib.Combinatorics.Graph.Simple
public import MECD.Core

@[expose] public section

/-!
# Meredith expansion on the shared multigraph framework

For a graph `G : Graph α β` and an incidence labelling `π`, which assigns to each actual vertex `v`
of `G` a bijection `Fin d ≃ {e // G.Inc e v}` between its incidence vertices and its incident edges, the
expansion `expansion G π` has

* vertices `incidenceVertex v i` (the `i`-th incidence vertex of `v`) and `auxiliary v j` (`j < d - 1`),
* for each edge `e` of `G` with ends `v` and `w`, one cross edge `inl e` joining the incidence vertex of
  `v` labelled by `e` to the incidence vertex of `w` labelled by `e`,
* for each `v`, `i`, `j`, one gadget edge `inr (v, i, j)` joining `incidenceVertex v i` and
  `auxiliary v j`, so that the gadget at `v` is the complete bipartite graph `K_{d,d-1}`.

The labelling is required only on the vertices of `G`, so it is never vacuous for graphs with
unused ambient names. Edge identities are kept: parallel edges of `G` give distinct cross edges,
so the expansion is simple whenever `G` is loopless. No simplicity hypothesis on `G` is needed.
-/

namespace MECD.Meredith

open Graph

universe u v

variable {α : Type u} {β : Type v}

/-- The vertices of the expansion: incidence vertices `(v, i)` and auxiliaries `(v, j)`. -/
abbrev Vertex (α : Type u) (d : ℕ) : Type u := (α × Fin d) ⊕ (α × Fin (d - 1))

/-- The `i`-th incidence vertex of `v`. -/
def incidenceVertex {d : ℕ} (v : α) (i : Fin d) : Vertex α d := Sum.inl (v, i)

/-- The `j`-th auxiliary vertex of `v`. -/
def auxiliary {d : ℕ} (v : α) (j : Fin (d - 1)) : Vertex α d := Sum.inr (v, j)

/-- The original vertex underlying an incidence vertex or an auxiliary vertex. -/
def owner {d : ℕ} : Vertex α d → α := Sum.elim Prod.fst Prod.fst

/-- An incidence labelling: at each actual vertex `v` of `G`, a bijection between its `d` incidence vertices and its
incident edges. Ambient names outside `V(G)` carry no incidence vertices. -/
abbrev IncidenceLabelling (G : Graph α β) (d : ℕ) :=
  ∀ v : {v : α // v ∈ V(G)}, Fin d ≃ {e : β // G.Inc e v.1}

/-- The label of the `i`-th incidence vertex of the vertex `a ∈ V(G)`: the edge assigned to it. -/
def lab {G : Graph α β} {d : ℕ} (π : IncidenceLabelling G d) {a : α} (ha : a ∈ V(G)) (i : Fin d) :
    {e : β // G.Inc e a} :=
  π ⟨a, ha⟩ i

/-- The edges of the expansion: the original edges, then the gadget edges `(v, i, j)`. -/
abbrev ExpEdge (α β : Type*) (d : ℕ) := β ⊕ (α × Fin d × Fin (d - 1))

/-- The incidence relation of the expansion. -/
def expansionLink {G : Graph α β} {d : ℕ} (π : IncidenceLabelling G d) :
    ExpEdge α β d → Vertex α d → Vertex α d → Prop
  | Sum.inl e, x, y =>
      ∃ a b : α, G.IsLink e a b ∧ ∃ (ha : a ∈ V(G)) (hb : b ∈ V(G)) (i j : Fin d),
        x = incidenceVertex a i ∧ y = incidenceVertex b j ∧ (lab π ha i).1 = e ∧ (lab π hb j).1 = e
  | Sum.inr (a, i, j), x, y =>
      a ∈ V(G) ∧ ((x = incidenceVertex a i ∧ y = auxiliary a j) ∨ (x = auxiliary a j ∧ y = incidenceVertex a i))

/-- The Meredith expansion of `G` along the incidence labelling `π`, as a shared multigraph. -/
def expansion (G : Graph α β) {d : ℕ} (π : IncidenceLabelling G d) :
    Graph (Vertex α d) (ExpEdge α β d) where
  vertexSet := {x | owner x ∈ V(G)}
  IsLink := expansionLink π
  isLink_symm := by
    intro e _
    refine ⟨fun x y h => ?_⟩
    rcases e with e | ⟨a, i, j⟩
    · obtain ⟨p, q, hpq, hp, hq, i', j', rfl, rfl, h1, h2⟩ := h
      exact ⟨q, p, hpq.symm, hq, hp, j', i', rfl, rfl, h2, h1⟩
    · obtain ⟨ha, h⟩ := h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨ha, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨ha, Or.inl ⟨rfl, rfl⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro e x y s t h1 h2
    rcases e with e | ⟨c, i, j⟩
    · obtain ⟨a, b, hab, ha, hb, i1, j1, rfl, rfl, hA, hB⟩ := h1
      obtain ⟨c', d', hcd, hc, hd', i2, j2, rfl, rfl, hC, hD⟩ := h2
      rcases G.eq_or_eq_of_isLink_of_isLink hab hcd with h | h
      · subst h
        left
        rw [(π ⟨a, ha⟩).injective (Subtype.ext (hA.trans hC.symm))]
      · subst h
        right
        rw [(π ⟨a, ha⟩).injective (Subtype.ext (hA.trans hD.symm))]
    · obtain ⟨_, h1⟩ := h1
      obtain ⟨_, h2⟩ := h2
      rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;>
        subst_vars <;> simp [incidenceVertex, auxiliary]
  left_mem_of_isLink := by
    intro e x y h
    rcases e with e | ⟨c, i, j⟩
    · obtain ⟨a, b, hab, _, _, i1, j1, rfl, rfl, _, _⟩ := h
      exact hab.left_mem
    · obtain ⟨hc, h⟩ := h
      rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hc

namespace expansion

variable {G : Graph α β} {d : ℕ} {π : IncidenceLabelling G d}

/-- Two incidence vertices are joined exactly through a cross edge of `G` labelled at both ends. -/
theorem isLink_incidenceVertex_incidenceVertex_iff (f : ExpEdge α β d) (a b : α) (i j : Fin d) :
    (expansion G π).IsLink f (incidenceVertex a i) (incidenceVertex b j) ↔
      ∃ e : β, f = Sum.inl e ∧ G.IsLink e a b ∧
        ∃ (ha : a ∈ V(G)) (hb : b ∈ V(G)), (lab π ha i).1 = e ∧ (lab π hb j).1 = e := by
  rcases f with e | ⟨c, k, l⟩
  · constructor
    · rintro ⟨p, q, hpq, ha', hb', i', j', h1, h2, hA, hB⟩
      simp only [incidenceVertex, Sum.inl.injEq, Prod.mk.injEq] at h1 h2
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl⟩ := h2
      exact ⟨e, rfl, hpq, ha', hb', hA, hB⟩
    · rintro ⟨e', he, hab, ha, hb, hA, hB⟩
      cases he
      exact ⟨a, b, hab, ha, hb, i, j, rfl, rfl, hA, hB⟩
  · constructor
    · intro h
      obtain ⟨_, h⟩ := h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [incidenceVertex, auxiliary] at h1 h2
    · rintro ⟨e', he, _⟩
      cases he

/-- An incidence vertex and an auxiliary vertex are joined exactly by the gadget edge `(v, i, j)`,
when they belong to the same original vertex. -/
theorem isLink_incidenceVertex_aux_iff (f : ExpEdge α β d) (v w : α) (i : Fin d) (j : Fin (d - 1)) :
    (expansion G π).IsLink f (incidenceVertex v i) (auxiliary w j) ↔
      f = Sum.inr (v, i, j) ∧ v = w ∧ v ∈ V(G) := by
  rcases f with e | ⟨c, k, l⟩
  · constructor
    · rintro ⟨p, q, _, _, _, i', j', _, h2, _, _⟩
      simp [incidenceVertex, auxiliary] at h2
    · rintro ⟨he, _⟩
      cases he
  · constructor
    · rintro ⟨hc, h⟩
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [incidenceVertex, auxiliary, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h1 h2
        obtain ⟨rfl, rfl⟩ := h1
        obtain ⟨rfl, rfl⟩ := h2
        exact ⟨rfl, rfl, hc⟩
      · simp [incidenceVertex, auxiliary] at h1
    · rintro ⟨he, rfl, hv⟩
      cases he
      exact ⟨hv, Or.inl ⟨rfl, rfl⟩⟩

/-- The expansion is loopless when `G` is. -/
instance instLoopless [G.Loopless] : (expansion G π).Loopless where
  not_isLoopAt f x := by
    rintro h
    rcases f with e | ⟨c, k, l⟩
    · obtain ⟨a, b, hab, ha, hb, i1, j1, rfl, hy, hA, hB⟩ := h
      simp only [incidenceVertex, Sum.inl.injEq, Prod.mk.injEq] at hy
      obtain ⟨rfl, rfl⟩ := hy
      exact Loopless.not_isLoopAt e a hab
    · obtain ⟨_, h⟩ := h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 <;> simp [incidenceVertex, auxiliary] at h2

/-- Two distinct edges of the expansion never join the same pair of vertices. -/
instance instSimple [G.Loopless] : (expansion G π).Simple where
  eq_of_isLink := by
    intro f g x y hf hg
    rcases f with e | ⟨c, k, l⟩ <;> rcases g with e' | ⟨c', k', l'⟩
    · obtain ⟨a, b, hab, ha, hb, i1, j1, rfl, rfl, hA, hB⟩ := hf
      obtain ⟨a', b', hab', ha', hb', i2, j2, hx, hy, hA', hB'⟩ := hg
      simp only [incidenceVertex, Sum.inl.injEq, Prod.mk.injEq] at hx hy
      obtain ⟨rfl, rfl⟩ := hx
      obtain ⟨rfl, rfl⟩ := hy
      exact congrArg Sum.inl (hA.symm.trans hA')
    · exfalso
      obtain ⟨a, b, hab, ha, hb, i1, j1, rfl, rfl, hA, hB⟩ := hf
      obtain ⟨_, h⟩ := hg
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [incidenceVertex, auxiliary] at h1 h2
    · exfalso
      obtain ⟨a, b, hab, ha, hb, i1, j1, rfl, rfl, hA, hB⟩ := hg
      obtain ⟨_, h⟩ := hf
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [incidenceVertex, auxiliary] at h1 h2
    · obtain ⟨_, h⟩ := hf
      obtain ⟨_, h'⟩ := hg
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
        simp_all [incidenceVertex, auxiliary]

/-- The external mate of an incidence vertex is unique: two cross edges at the same incidence vertex
have the same partner incidence vertex. -/
theorem incidenceVertex_mate_unique [G.Loopless] {v w w' : α} {i j j' : Fin d}
    {f f' : ExpEdge α β d}
    (hf : (expansion G π).IsLink f (incidenceVertex v i) (incidenceVertex w j))
    (hf' : (expansion G π).IsLink f' (incidenceVertex v i) (incidenceVertex w' j')) :
    incidenceVertex w j = incidenceVertex w' j' := by
  obtain ⟨e, rfl, hvw, hv, hw, hA, hB⟩ := (isLink_incidenceVertex_incidenceVertex_iff f v w i j).1 hf
  obtain ⟨e', rfl, hvw', hv', hw', hA', hB'⟩ := (isLink_incidenceVertex_incidenceVertex_iff f' v w' i j').1 hf'
  have hee : e' = e := hA'.symm.trans hA
  subst hee
  have hwv : w ≠ v := hvw.symm.ne
  rcases G.eq_or_eq_of_isLink_of_isLink hvw.symm hvw' with h | h
  · exact absurd h hwv
  · subst h
    have hjj : j = j' := (π ⟨w, hw⟩).injective (Subtype.ext (hB.trans hB'.symm))
    rw [hjj]

end expansion

/-- Nonvacuity: a finite loopless graph in which every actual vertex has degree `d` admits an incidence vertex
labelling. -/
theorem exists_incidenceLabelling {G : Graph α β} [G.Loopless] {d : ℕ}
    (hE : E(G).Finite) (hreg : ∀ v ∈ V(G), G.degree v = d) :
    Nonempty (IncidenceLabelling G d) := by
  refine ⟨fun v => ?_⟩
  have hfin : Finite {e : β // G.Inc e v.1} :=
    (hE.subset (show {e : β | G.Inc e v.1} ⊆ E(G) from fun _ he => he.edge_mem)).to_subtype
  have hl : Nat.card {e : β // G.IsLoopAt e v.1} = 0 := by
    have : IsEmpty {e : β // G.IsLoopAt e v.1} :=
      ⟨fun f => Graph.not_isLoopAt G f.1 v.1 f.2⟩
    exact Nat.card_of_isEmpty
  have hcard : Nat.card {e : β // G.Inc e v.1} = d := by
    have h := hreg v.1 v.2
    unfold Graph.degree at h
    rw [hl] at h
    simpa using h
  exact (finCongr hcard.symm).trans (Finite.equivFin _).symm

end MECD.Meredith
