module

public import MECD.MeredithConnectivity
public import Cubic.Multigraph.VertexEdgeConnectivity

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# P27 at `d = 1`: vertex connectivity of the Meredith expansion

`MECD.Meredith.expansion_isVertexConnectedAt` (P27, `prop:fg-vertex-connectivity`) covers
`d ≥ 2`. This module proves the case `d = 1` and the endpoint for every `d ≥ 1`,
matching the paper's statement (no lower bound on `d`).

For `d = 1` the expansion has no auxiliary vertices (`Fin 0` is empty), so each vertex `a` of `G`
gives exactly one vertex `incidenceVertex a 0`. The unique incidence of `a` labels its incidence vertex, and an edge
`e = ab` of `G` gives the expansion edge `inl e` between `incidenceVertex a 0` and `incidenceVertex b 0`. Hence the
expansion is connected whenever `G` is, and it has at least two vertices when `G` has an edge
(`G` is loopless and has an incident edge at each vertex, so a second vertex exists).
-/

namespace MECD.Meredith

open Graph

universe u v

variable {α : Type u} {β : Type v}

section One

variable {G : Graph α β} {π : IncidenceLabelling G 1}

/-- Every vertex of the one-incidence vertex expansion is the incidence vertex of its owner. -/
theorem eq_incidenceVertex_zero_of_mem {x : Vertex α 1} (hx : owner x ∈ V(G)) :
    x = incidenceVertex (owner x) 0 := by
  rcases x with ⟨a, i⟩ | ⟨a, j⟩
  · simp [incidenceVertex, owner, Fin.fin_one_eq_zero i]
  · exact absurd j.isLt (by omega)

/-- The incidence at a vertex of `G` is the label of its unique incidence vertex. -/
theorem label_eq_of_inc {a : α} (ha : a ∈ V(G)) {f : β} (hf : G.Inc f a) :
    (π ⟨a, ha⟩ 0).1 = f := by
  have h0 : (π ⟨a, ha⟩).symm ⟨f, hf⟩ = 0 := Subsingleton.elim _ _
  have h2 := (π ⟨a, ha⟩).apply_symm_apply ⟨f, hf⟩
  rw [h0] at h2
  exact congrArg Subtype.val h2

/-- Adjacent vertices of `G` have adjacent one-incidence vertex vertices in the expansion. -/
theorem adj_incidenceVertex_of_adj {a b : α} (ha : a ∈ V(G)) (hb : b ∈ V(G)) (hab : G.Adj a b) :
    (expansion G π).Adj (incidenceVertex a 0) (incidenceVertex b 0) := by
  obtain ⟨e, he⟩ := hab
  exact ⟨Sum.inl e, (expansion.isLink_incidenceVertex_incidenceVertex_iff (Sum.inl e) a b 0 0).mpr
    ⟨e, rfl, he, ha, hb, label_eq_of_inc ha he.inc_left, label_eq_of_inc hb he.inc_right⟩⟩

/-- The vertex set of the one-incidence vertex expansion is finite when `G` is. -/
theorem finite_vertexSet_expansion_one (hV : V(G).Finite) :
    V(expansion G π).Finite := by
  refine ((hV.image (fun a => incidenceVertex a (0 : Fin 1)))).subset ?_
  intro x hx
  exact ⟨owner x, hx, (eq_incidenceVertex_zero_of_mem hx).symm⟩

/-- The one-incidence vertex expansion of a connected loopless graph is connected. -/
theorem connected_expansion_one [Finite E(G)] (hne : V(G).Nonempty)
    (hconn : G.EdgeConnAtLeast 1) :
    (expansion G π).Connected := by
  have hGc : G.Connected := Graph.connected_of_edgeConnAtLeast le_rfl hne hconn
  rw [Graph.connected_iff_toSimpleGraph] at hGc
  have hGp := hGc.preconnected
  obtain ⟨v0, hv0⟩ := hne
  -- the one-incidence vertex map from `V(G)` to `V(expansion G π)`
  let φ : {x : α // x ∈ V(G)} → {x : Vertex α 1 // x ∈ V((expansion G π))} :=
    fun v => ⟨incidenceVertex v.1 0, v.2⟩
  let f : G.toSimpleGraph →g (expansion G π).toSimpleGraph :=
    { toFun := φ
      map_rel' := fun {u w} h => by
        obtain ⟨hne', hadj⟩ := h
        refine ⟨fun heq => hne' (Subtype.ext ?_), adj_incidenceVertex_of_adj u.2 w.2 hadj⟩
        exact (Prod.mk.inj (Sum.inl_injective (congrArg Subtype.val heq))).1 }
  rw [Graph.connected_iff_toSimpleGraph, SimpleGraph.connected_iff]
  refine ⟨fun x y => ?_, ⟨φ ⟨v0, hv0⟩⟩⟩
  have hx : x.1 = incidenceVertex (owner x.1) 0 := eq_incidenceVertex_zero_of_mem x.2
  have hy : y.1 = incidenceVertex (owner y.1) 0 := eq_incidenceVertex_zero_of_mem y.2
  have hxφ : x = φ ⟨owner x.1, x.2⟩ := Subtype.ext hx
  have hyφ : y = φ ⟨owner y.1, y.2⟩ := Subtype.ext hy
  rw [hxφ, hyφ]
  exact (hGp ⟨owner x.1, x.2⟩ ⟨owner y.1, y.2⟩).map f

end One

/-- P27 at `d = 1`: the one-incidence vertex expansion of a loopless finite graph `G` with a nonempty vertex set,
1-edge-connected (in the cut form), is `1`-vertex-connected in the deletion sense. -/
theorem expansion_isVertexConnectedAt_one {G : Graph α β} [G.Loopless] [Finite E(G)]
    (hV : V(G).Finite) (hne : V(G).Nonempty) (hconn : G.EdgeConnAtLeast 1)
    (π : IncidenceLabelling G 1) :
    IsVertexConnectedAt (expansion G π) 1 := by
  have hVH := finite_vertexSet_expansion_one (π := π) hV
  refine ⟨?_, ?_⟩
  · -- two distinct vertices: the incidence vertex of `v0` and the incidence vertex of an edge-neighbour `w` of `v0`
    obtain ⟨v0, hv0⟩ := hne
    obtain ⟨w, hw⟩ := (π ⟨v0, hv0⟩ 0).2
    have hwV : w ∈ V(G) := hw.right_mem
    have hwne : w ≠ v0 := fun h => Graph.Loopless.not_isLoopAt _ _ (h ▸ hw)
    have hsub : ({incidenceVertex v0 0, incidenceVertex w 0} : Set (Vertex α 1)) ⊆ V(expansion G π) := by
      rintro x (rfl | rfl)
      · exact hv0
      · exact hwV
    have hpair : ({incidenceVertex v0 0, incidenceVertex w 0} : Set (Vertex α 1)).ncard = 2 :=
      Set.ncard_pair (fun h => hwne (by
        have := Sum.inl_injective h
        exact (Prod.mk.inj this).1.symm))
    have hle := Set.ncard_le_ncard hsub hVH
    omega
  · intro S hSsub hS
    have hSfin : S.Finite := hVH.subset hSsub
    have hS0 : S = ∅ := (Set.ncard_eq_zero hSfin).mp (by omega)
    subst hS0
    rw [Set.sdiff_empty, Graph.induce_vertexSet]
    exact connected_expansion_one hne hconn

/-- P27 (`prop:fg-vertex-connectivity`) for every `d ≥ 1`, with the paper's hypothesis of
`d`-regularity encoded by the incidence labelling `π` (each vertex has exactly `d` incident edges) and
`d`-edge-connectivity in the cut form. The graph is loopless, finite and nonempty, as in the
paper's expansion setting. -/
theorem expansion_isVertexConnectedAt_of_pos {G : Graph α β} [G.Loopless] [Finite E(G)]
    (hE : E(G).Finite) (hV : V(G).Finite) (hne : V(G).Nonempty) {d : ℕ} (hd : 1 ≤ d)
    (hconn : G.EdgeConnAtLeast d) (π : IncidenceLabelling G d) :
    IsVertexConnectedAt (expansion G π) d := by
  rcases Nat.lt_or_ge d 2 with h | h
  · obtain rfl : d = 1 := by omega
    exact expansion_isVertexConnectedAt_one hV hne hconn π
  · exact expansion_isVertexConnectedAt hE hV hne h hconn π

end MECD.Meredith
