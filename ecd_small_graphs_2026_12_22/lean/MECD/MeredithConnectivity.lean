module

public import Cubic.Connectivity.Vertex
public import MECD.MeredithDegree
public import Cubic.Multigraph.Connectivity
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

/-!
# P27: vertex connectivity of the Meredith expansion (shared multigraph)

If `G` is a loopless graph with an incidence labelling and `d ≥ 2`, and `G` is `d`-edge-connected
(in the cut formulation `Graph.EdgeConnAtLeast`), then the expansion is `d`-vertex-connected in
the deletion sense: it has more than `d` vertices, and deleting fewer than `d` vertices leaves a
connected induced subgraph.

The proof works with cuts. Suppose a nonempty proper part `A` of the surviving vertices is closed
under adjacency. If some vertex of `G` has all its auxiliaries deleted, the deleted set is exactly
that auxiliary family, and a cut argument on the other vertices gives a contradiction. Otherwise,
every crossing edge of a cut of `G` has a deleted incidence vertex, and each deleted incidence vertex accounts for one
crossing edge, which contradicts the edge-connectivity.
-/

namespace MECD.Meredith

open Graph

universe u v

variable {α : Type u} {β : Type v}

/-- Deletion-based vertex connectivity at level `d`: the graph has more than `d` vertices, and
deleting any set of fewer than `d` vertices leaves a connected induced subgraph. -/
def IsVertexConnectedAt (H : Graph α β) (d : ℕ) : Prop :=
  d < V(H).ncard ∧ ∀ S : Set α, S ⊆ V(H) → S.ncard < d → (H.induce (V(H) \ S)).Connected

/-- The `ncard` form implies the library notion; its first clause makes the vertex set finite. -/
theorem IsVertexConnectedAt.isVertexConnected {H : Graph α β} {d : ℕ} (h : IsVertexConnectedAt H d) :
    Cubic.Connectivity.IsVertexConnected H d := by
  have hfin : V(H).Finite := Set.finite_of_ncard_pos (by have := h.1; omega)
  refine ⟨by rw [← hfin.cast_ncard_eq]; exact_mod_cast h.1, fun S hS hSd => ?_⟩
  have hSfin : S.Finite := hfin.subset hS
  rw [← hSfin.cast_ncard_eq] at hSd
  have heq : H.deleteVerts S = H.induce (V(H) \ S) := by
    refine Graph.ext (by rw [Graph.vertexSet_deleteVerts]; rfl) fun e x y => ?_
    rw [Graph.deleteVerts_isLink, Graph.induce_isLink]
    exact ⟨fun ⟨h, hx, hy⟩ => ⟨h, ⟨h.left_mem, hx⟩, h.right_mem, hy⟩,
      fun ⟨h, hx, hy⟩ => ⟨h, hx.2, hy.2⟩⟩
  rw [heq]
  exact h.2 S hS (by exact_mod_cast hSd)

section Basic

variable {G : Graph α β} {d : ℕ} {π : IncidenceLabelling G d}

theorem incidenceVertex_injective {u : α} : Function.Injective (fun i : Fin d => incidenceVertex u i) := by
  intro i j h
  simpa [incidenceVertex] using h

theorem aux_injective {u : α} :
    Function.Injective (fun j : Fin (d - 1) => auxiliary u j) := by
  intro i j h
  simpa [auxiliary] using h

/-- A vertex of `G` keeps a surviving incidence vertex when fewer than `d` vertices are deleted. -/
theorem exists_incidenceVertex_survive {S : Set (Vertex α d)} (hSfin : S.Finite) (hS : S.ncard < d)
    {u : α} : ∃ i : Fin d, incidenceVertex u i ∉ S := by
  by_contra h
  have h' : ∀ i : Fin d, incidenceVertex u i ∈ S := fun i => by
    by_contra hi
    exact h ⟨i, hi⟩
  have hsub : (fun i : Fin d => incidenceVertex u i) '' Set.univ ⊆ S := by
    rintro _ ⟨i, _, rfl⟩
    exact h' i
  have h1 := Set.ncard_image_of_injective (Set.univ : Set (Fin d))
    (incidenceVertex_injective (d := d) (u := u))
  have h2 := Set.ncard_le_ncard hsub hSfin
  rw [h1, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h2
  omega

theorem link_incidenceVertex_aux {u : α} (hu : u ∈ V(G)) (i : Fin d) (j : Fin (d - 1)) :
    (expansion G π).IsLink (Sum.inr (u, i, j)) (incidenceVertex u i) (auxiliary u j) :=
  ⟨hu, Or.inl ⟨rfl, rfl⟩⟩

theorem link_aux_incidenceVertex {u : α} (hu : u ∈ V(G)) (i : Fin d) (j : Fin (d - 1)) :
    (expansion G π).IsLink (Sum.inr (u, i, j)) (auxiliary u j) (incidenceVertex u i) :=
  ⟨hu, Or.inr ⟨rfl, rfl⟩⟩

/-- The cross edge of an edge `e = xy` of `G` joins the labelled incidence vertices at its two ends. -/
theorem cross_link {e : β} {x y : α} (hxy : G.IsLink e x y) :
    (expansion G π).IsLink (Sum.inl e)
      (incidenceVertex x ((π ⟨x, hxy.left_mem⟩).symm ⟨e, hxy.inc_left⟩))
      (incidenceVertex y ((π ⟨y, hxy.right_mem⟩).symm ⟨e, hxy.inc_right⟩)) :=
  ⟨x, y, hxy, hxy.left_mem, hxy.right_mem, _, _, rfl, rfl, by simp [lab], by simp [lab]⟩

/-- An incidence vertex of a surviving vertex is in the closure of the surviving aux family. -/
theorem uniform_incidenceVertex {S A : Set (Vertex α d)}
    (hcl : ∀ (f : ExpEdge α β d) (y z : Vertex α d),
      (expansion G π).IsLink f y z → y ∈ A → z ∉ S → z ∈ A)
    {u : α} (hu : u ∈ V(G)) (j : Fin (d - 1)) (hj : auxiliary u j ∉ S)
    (i i' : Fin d) (hi' : incidenceVertex u i' ∉ S) (hA : incidenceVertex u i ∈ A) : incidenceVertex u i' ∈ A := by
  have h1 : auxiliary u j ∈ A := hcl (Sum.inr (u, i, j)) (incidenceVertex u i) (auxiliary u j)
    (link_incidenceVertex_aux (π := π) hu i j) hA hj
  exact hcl (Sum.inr (u, i', j)) (auxiliary u j) (incidenceVertex u i')
    (link_aux_incidenceVertex (π := π) hu i' j) h1 hi'

/-- The edges at a vertex of `G` are `d` in number. -/
theorem edges_ncard (π : IncidenceLabelling G d) {u : α} (hu : u ∈ V(G)) :
    {e : β | G.Inc e u}.ncard = d := by
  have h := Nat.card_congr (π ⟨u, hu⟩)
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  rw [← Nat.card_coe_set_eq]
  exact h.symm

end Basic

section Cases

variable {G : Graph α β} {d : ℕ} {π : IncidenceLabelling G d}

/-- The good case: every vertex of `G` keeps one auxiliary, and `A` is a closed proper part of
the surviving vertices. -/
theorem case_good [Finite E(G)]
    (hconn : G.EdgeConnAtLeast d) {S A : Set (Vertex α d)} (hSfin : S.Finite)
    (hS : S.ncard < d) (hAV : ∀ x ∈ A, owner x ∈ V(G))
    (hAne : A.Nonempty) (hTA : ∃ z, owner z ∈ V(G) ∧ z ∉ S ∧ z ∉ A)
    (hcl : ∀ (f : ExpEdge α β d) (y z : Vertex α d),
      (expansion G π).IsLink f y z → y ∈ A → z ∉ S → z ∈ A)
    (hgood : ∀ u, u ∈ V(G) → ∃ j : Fin (d - 1), auxiliary u j ∉ S) : False := by
  let X : Set α := {u | u ∈ V(G) ∧ ∃ i : Fin d, incidenceVertex u i ∈ A}
  have hXsub : X ⊆ V(G) := fun _ hu => hu.1
  have huni : ∀ w (hw : w ∈ V(G)) (i i' : Fin d), incidenceVertex w i ∈ A → incidenceVertex w i' ∉ S →
      incidenceVertex w i' ∈ A := by
    intro w hw i i' hA hi'
    obtain ⟨j, hj⟩ := hgood w hw
    exact uniform_incidenceVertex hcl hw j hj i i' hi' hA
  have hXne : X.Nonempty := by
    obtain ⟨x, hx⟩ := hAne
    rcases x with ⟨w, i⟩ | ⟨w, j⟩
    · exact ⟨w, hAV _ hx, i, hx⟩
    · have hw : w ∈ V(G) := hAV _ hx
      obtain ⟨i0, hi0⟩ := exists_incidenceVertex_survive hSfin hS (u := w)
      have hp : incidenceVertex w i0 ∈ A := hcl (Sum.inr (w, i0, j)) (auxiliary w j) (incidenceVertex w i0)
        (link_aux_incidenceVertex (π := π) hw i0 j) hx hi0
      exact ⟨w, hw, i0, hp⟩
  have hYne : (V(G) \ X).Nonempty := by
    obtain ⟨z, hzV, hzS, hzA⟩ := hTA
    rcases z with ⟨w, i⟩ | ⟨w, j⟩
    · refine ⟨w, hzV, ?_⟩
      rintro ⟨_, i0, hi0⟩
      exact hzA (huni w hzV i0 i hi0 hzS)
    · obtain ⟨i0, hi0⟩ := exists_incidenceVertex_survive hSfin hS (u := w)
      refine ⟨w, hzV, ?_⟩
      rintro ⟨_, i1, hi1⟩
      have hp : incidenceVertex w i0 ∈ A := huni w hzV i1 i0 hi1 hi0
      exact hzA (hcl (Sum.inr (w, i0, j)) (incidenceVertex w i0) (auxiliary w j)
        (link_incidenceVertex_aux (π := π) hzV i0 j) hp hzS)
  -- every crossing edge of the cut has a deleted incidence vertex
  have hcross : ∀ e x y, G.IsLink e x y → x ∈ X → y ∈ V(G) \ X →
      ∃ s ∈ S, ∃ (u : α) (hu : u ∈ V(G)) (i : Fin d), s = incidenceVertex u i ∧ (lab π hu i).1 = e := by
    intro e x y hxy hxX hyY
    by_contra hno
    have hx : x ∈ V(G) := hxy.left_mem
    have hy : y ∈ V(G) := hxy.right_mem
    have hxS : incidenceVertex x ((π ⟨x, hx⟩).symm ⟨e, hxy.inc_left⟩) ∉ S :=
      fun h => hno ⟨_, h, x, hx, _, rfl, by simp [lab]⟩
    have hyS : incidenceVertex y ((π ⟨y, hy⟩).symm ⟨e, hxy.inc_right⟩) ∉ S :=
      fun h => hno ⟨_, h, y, hy, _, rfl, by simp [lab]⟩
    obtain ⟨i0, hi0⟩ := hxX.2
    have hxA : incidenceVertex x ((π ⟨x, hx⟩).symm ⟨e, hxy.inc_left⟩) ∈ A :=
      huni x hx i0 _ hi0 hxS
    have hyA : incidenceVertex y ((π ⟨y, hy⟩).symm ⟨e, hxy.inc_right⟩) ∉ A := by
      intro h
      exact hyY.2 ⟨hy, _, h⟩
    exact hyA (hcl _ _ _ (cross_link (π := π) hxy) hxA hyS)
  have hex : ∀ e ∈ G.edgeBoundary X, ∃ s ∈ S, ∃ (u : α) (hu : u ∈ V(G)) (i : Fin d),
      s = incidenceVertex u i ∧ (lab π hu i).1 = e := by
    rintro e ⟨x, hxX, y, hyX, hlink⟩
    exact hcross e x y hlink hxX ⟨hlink.right_mem, hyX⟩
  have hnon : Nonempty (Vertex α d) := ⟨hAne.some⟩
  choose! f hfS hf using hex
  have hinj : Set.InjOn f (G.edgeBoundary X) := by
    intro e he e' he' hee
    obtain ⟨u, hu, i, hfe, hlab⟩ := hf e he
    obtain ⟨u', hu', i', hfe', hlab'⟩ := hf e' he'
    rw [hee, hfe'] at hfe
    obtain ⟨rfl, rfl⟩ : u = u' ∧ i = i' := by simpa [incidenceVertex] using hfe.symm
    exact hlab.symm.trans hlab'
  have hcardB : (G.edgeBoundary X).ncard ≤ S.ncard :=
    Set.ncard_le_ncard_of_injOn f (fun e he => hfS e he) hinj hSfin
  have hcut := hconn X hXsub hXne hYne
  omega

end Cases

section Bad

variable {G : Graph α β} {d : ℕ} {π : IncidenceLabelling G d}

/-- The bad case: a vertex `u` of `G` has all its auxiliaries deleted. Then the deleted set is
exactly that family, and the surviving part is a cut problem on the other vertices. -/
theorem case_bad [G.Loopless] [Finite E(G)] (hE : E(G).Finite) (hd : 2 ≤ d)
    (hconn : G.EdgeConnAtLeast d) {S A : Set (Vertex α d)} (hSfin : S.Finite)
    (hS : S.ncard < d) (hAS : ∀ x ∈ A, x ∉ S) (hAV : ∀ x ∈ A, owner x ∈ V(G))
    (hAne : A.Nonempty) (hTA : ∃ z, owner z ∈ V(G) ∧ z ∉ S ∧ z ∉ A)
    (hcl : ∀ (f : ExpEdge α β d) (y z : Vertex α d),
      (expansion G π).IsLink f y z → y ∈ A → z ∉ S → z ∈ A)
    {u : α} (hu : u ∈ V(G)) (hbu : ∀ j : Fin (d - 1), auxiliary u j ∈ S) : False := by
  have hAuxSub : (fun j : Fin (d - 1) => auxiliary u j) '' Set.univ ⊆ S := by
    rintro _ ⟨j, _, rfl⟩
    exact hbu j
  have hcardAux : ((fun j : Fin (d - 1) => auxiliary u j) '' Set.univ).ncard = d - 1 := by
    rw [Set.ncard_image_of_injective _ aux_injective, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hSeq : (fun j : Fin (d - 1) => auxiliary u j) '' Set.univ = S := by
    apply Set.eq_of_subset_of_ncard_le hAuxSub _ hSfin
    rw [hcardAux]
    omega
  have hmemS : ∀ x ∈ S, ∃ j : Fin (d - 1), x = auxiliary u j := by
    intro x hx
    rw [← hSeq] at hx
    obtain ⟨j, _, rfl⟩ := hx
    exact ⟨j, rfl⟩
  have hfree : ∀ w, w ∈ V(G) → w ≠ u → (∀ i, incidenceVertex w i ∉ S) ∧ (∀ j, auxiliary w j ∉ S) := by
    intro w hw hwu
    refine ⟨fun i h => ?_, fun j h => ?_⟩
    · obtain ⟨j, hj⟩ := hmemS _ h
      simp [incidenceVertex, auxiliary] at hj
    · obtain ⟨j', hj'⟩ := hmemS _ h
      simp only [auxiliary, Sum.inr.injEq, Prod.mk.injEq] at hj'
      exact hwu hj'.1
  have hsurv : ∀ w, w ∈ V(G) → w ≠ u → ∀ i i' : Fin d, incidenceVertex w i ∈ A → incidenceVertex w i' ∈ A := by
    intro w hw hwu i i' hA
    exact uniform_incidenceVertex hcl hw ⟨0, by omega⟩ ((hfree w hw hwu).2 _) i i'
      ((hfree w hw hwu).1 i') hA
  let X' : Set α := {w | w ∈ V(G) ∧ w ≠ u ∧ ∃ i : Fin d, incidenceVertex w i ∈ A}
  let W' : Set α := {w | w ∈ V(G) ∧ w ≠ u ∧ ∀ i : Fin d, incidenceVertex w i ∉ A}
  have hpart : ∀ w, w ∈ V(G) → w ≠ u → w ∈ X' ∨ w ∈ W' := by
    intro w hw hwu
    by_cases h : ∃ i : Fin d, incidenceVertex w i ∈ A
    · exact Or.inl ⟨hw, hwu, h⟩
    · exact Or.inr ⟨hw, hwu, fun i hi => h ⟨i, hi⟩⟩
  have hXW : ∀ w, w ∈ X' → w ∈ W' → False := by
    rintro w ⟨_, _, i, hi⟩ ⟨_, _, h⟩
    exact h i hi
  have hnocross : ∀ e x y, G.IsLink e x y → x ∈ X' → y ∈ W' → False := by
    rintro e x y hxy ⟨hx, hxu, i0, hi0⟩ ⟨hy, hyu, hyA⟩
    have hxA : incidenceVertex x ((π ⟨x, hx⟩).symm ⟨e, hxy.inc_left⟩) ∈ A :=
      hsurv x hx hxu i0 _ hi0
    have hyS : incidenceVertex y ((π ⟨y, hy⟩).symm ⟨e, hxy.inc_right⟩) ∉ S :=
      (hfree y hy hyu).1 _
    exact hyA _ (hcl _ _ _ (cross_link (π := π) hxy) hxA hyS)
  have hother_X : ∀ e x y, G.IsLink e x y → x ∈ X' → y ∉ X' → y = u := by
    intro e x y hxy hx hy
    by_contra hyu
    rcases hpart y hxy.right_mem hyu with h | h
    · exact hy h
    · exact hnocross e x y hxy hx h
  have hother_W : ∀ e x y, G.IsLink e x y → x ∈ W' → y ∉ W' → y = u := by
    intro e x y hxy hx hy
    by_contra hyu
    rcases hpart y hxy.right_mem hyu with h | h
    · exact hnocross e y x hxy.symm h hx
    · exact hy h
  have hEfin : ∀ S' : Set α, (G.edgeBoundary S').Finite := fun S' =>
    hE.subset (G.edgeBoundary_subset S')
  have hbX : G.edgeBoundary X' ⊆ {e : β | G.Inc e u} := by
    rintro e ⟨x, hx, y, hy, hlink⟩
    have hyu : y = u := hother_X e x y hlink hx hy
    exact hyu ▸ hlink.inc_right
  have hbW : G.edgeBoundary W' ⊆ {e : β | G.Inc e u} := by
    rintro e ⟨x, hx, y, hy, hlink⟩
    have hyu : y = u := hother_W e x y hlink hx hy
    exact hyu ▸ hlink.inc_right
  have hdisj : Disjoint (G.edgeBoundary X') (G.edgeBoundary W') := by
    rw [Set.disjoint_left]
    rintro e ⟨x, hx, y, hy, hlx⟩ ⟨w, hw, z, hz, hlw⟩
    have hyu := hother_X e x y hlx hx hy
    have hzu := hother_W e w z hlw hw hz
    rw [hyu] at hlx
    rw [hzu] at hlw
    rcases G.eq_or_eq_of_isLink_of_isLink hlx hlw with h | h
    · exact hXW x hx (h ▸ hw)
    · exact hx.2.1 h
  have hEu : {e : β | G.Inc e u}.ncard = d := edges_ncard π hu
  have hEuFin : {e : β | G.Inc e u}.Finite := hE.subset (fun e he => he.edge_mem)
  have hW0 : ∀ w, w ∈ V(G) → w ≠ u → (∃ i : Fin d, incidenceVertex w i ∈ A) ∨ w ∈ W' := by
    intro w hw hwu
    rcases hpart w hw hwu with h | h
    · exact Or.inl h.2.2
    · exact Or.inr h
  by_cases hXe : X'.Nonempty
  · by_cases hWe : W'.Nonempty
    · -- both sides nonempty: counting the edges at `u`
      have hc1 : d ≤ (G.edgeBoundary X').ncard :=
        hconn X' (fun w hw => hw.1) hXe ⟨u, hu, fun h => h.2.1 rfl⟩
      have hc2 : d ≤ (G.edgeBoundary W').ncard :=
        hconn W' (fun w hw => hw.1) hWe ⟨u, hu, fun h => h.2.1 rfl⟩
      have hunion := Set.ncard_union_eq hdisj (hEfin X') (hEfin W')
      have hle := Set.ncard_le_ncard (Set.union_subset hbX hbW) hEuFin
      rw [hunion, hEu] at hle
      omega
    · -- the vertices other than `u` all have an incidence vertex in `A`: an incidence vertex of `A` at `u` leads to a
      -- contradiction, and an auxiliary of `A` leads to an incidence vertex of `A`
      have hW0' : ∀ w, w ∈ V(G) → w ≠ u → ∃ i : Fin d, incidenceVertex w i ∈ A := by
        intro w hw hwu
        rcases hW0 w hw hwu with h | h
        · exact h
        · exact absurd ⟨w, h⟩ hWe
      obtain ⟨z, hzV, hzS, hzA⟩ := hTA
      rcases z with ⟨w, i⟩ | ⟨w, j⟩
      · by_cases hwu : w = u
        · have hzA' : incidenceVertex u i ∉ A := hwu ▸ hzA
          have hzS' : incidenceVertex u i ∉ S := hwu ▸ hzS
          obtain ⟨w', hl⟩ := (π ⟨u, hu⟩ i).2
          have hw'V : w' ∈ V(G) := hl.right_mem
          have hw'u : w' ≠ u := hl.ne.symm
          obtain ⟨i'', hi''⟩ := hW0' w' hw'V hw'u
          have hjA : incidenceVertex w' ((π ⟨w', hw'V⟩).symm ⟨(π ⟨u, hu⟩ i).1, hl.inc_right⟩) ∈ A :=
            hsurv w' hw'V hw'u i'' _ hi''
          have hlink : (expansion G π).IsLink (Sum.inl (π ⟨u, hu⟩ i).1) (incidenceVertex u i)
              (incidenceVertex w' ((π ⟨w', hw'V⟩).symm ⟨(π ⟨u, hu⟩ i).1, hl.inc_right⟩)) :=
            ⟨u, w', hl, hu, hw'V, i, _, rfl, rfl, rfl, by simp [lab]⟩
          exact hzA' (hcl _ _ _ hlink.symm hjA hzS')
        · obtain ⟨i0, hi0⟩ := hW0' w hzV hwu
          exact hzA (hsurv w hzV hwu i0 i hi0)
      · by_cases hwu : w = u
        · exact hzS (hwu ▸ hbu j)
        · obtain ⟨i0, hi0⟩ := hW0' w hzV hwu
          exact hzA (hcl (Sum.inr (w, i0, j)) (incidenceVertex w i0) (auxiliary w j)
            (link_incidenceVertex_aux (π := π) hzV i0 j) hi0 hzS)
  · -- `X'` is empty: an element of `A` leads to a vertex of `X'`
    obtain ⟨x, hx⟩ := hAne
    rcases x with ⟨w, i⟩ | ⟨w, j⟩
    · have hw : w ∈ V(G) := hAV _ hx
      by_cases hwu : w = u
      · obtain ⟨w', hl⟩ := (π ⟨u, hu⟩ i).2
        have hw'V : w' ∈ V(G) := hl.right_mem
        have hw'u : w' ≠ u := hl.ne.symm
        have hxA' : incidenceVertex u i ∈ A := hwu ▸ hx
        have hjA : incidenceVertex w' ((π ⟨w', hw'V⟩).symm ⟨(π ⟨u, hu⟩ i).1, hl.inc_right⟩) ∈ A :=
          hcl _ _ _ (show (expansion G π).IsLink (Sum.inl (π ⟨u, hu⟩ i).1) (incidenceVertex u i)
            (incidenceVertex w' ((π ⟨w', hw'V⟩).symm ⟨(π ⟨u, hu⟩ i).1, hl.inc_right⟩)) from
              ⟨u, w', hl, hu, hw'V, i, _, rfl, rfl, rfl, by simp [lab]⟩) hxA'
            ((hfree w' hw'V hw'u).1 ((π ⟨w', hw'V⟩).symm ⟨(π ⟨u, hu⟩ i).1, hl.inc_right⟩))
        exact hXe ⟨w', hw'V, hw'u, _, hjA⟩
      · exact hXe ⟨w, hw, hwu, i, hx⟩
    · have hw : w ∈ V(G) := hAV _ hx
      by_cases hwu : w = u
      · exact (hAS _ hx) (hwu ▸ hbu j)
      · have hp : incidenceVertex w ⟨0, by omega⟩ ∈ A :=
          hcl (Sum.inr (w, ⟨0, by omega⟩, j)) (auxiliary w j) (incidenceVertex w ⟨0, by omega⟩)
            (link_aux_incidenceVertex (π := π) hw ⟨0, by omega⟩ j) hx ((hfree w hw hwu).1 _)
        exact hXe ⟨w, hw, hwu, _, hp⟩

end Bad

section Main

variable {G : Graph α β} {d : ℕ} {π : IncidenceLabelling G d}

/-- No separation: a closed nonempty proper part of the surviving vertices cannot exist. -/
theorem no_separation [G.Loopless] [Finite E(G)] (hE : E(G).Finite) (hd : 2 ≤ d)
    (hconn : G.EdgeConnAtLeast d) {S A : Set (Vertex α d)} (hSfin : S.Finite)
    (hS : S.ncard < d) (hAS : ∀ x ∈ A, x ∉ S) (hAV : ∀ x ∈ A, owner x ∈ V(G))
    (hAne : A.Nonempty) (hTA : ∃ z, owner z ∈ V(G) ∧ z ∉ S ∧ z ∉ A)
    (hcl : ∀ (f : ExpEdge α β d) (y z : Vertex α d),
      (expansion G π).IsLink f y z → y ∈ A → z ∉ S → z ∈ A) : False := by
  by_cases hbad : ∃ u, u ∈ V(G) ∧ ∀ j : Fin (d - 1), auxiliary u j ∈ S
  · obtain ⟨u, hu, hbu⟩ := hbad
    exact case_bad hE hd hconn hSfin hS hAS hAV hAne hTA hcl hu hbu
  · have hgood : ∀ u, u ∈ V(G) → ∃ j : Fin (d - 1), auxiliary u j ∉ S := by
      intro u hu
      by_contra h
      exact hbad ⟨u, hu, fun j => by
        by_contra hj
        exact h ⟨j, hj⟩⟩
    exact case_good hconn hSfin hS hAV hAne hTA hcl hgood

end Main

variable {G : Graph α β} {d : ℕ}

/-- Paper `prop:fg-vertex-connectivity` (P27): the Meredith expansion of a loopless `d`-regular `d`-edge-connected graph is
`d`-vertex-connected in the deletion sense, for `d ≥ 2`. -/
theorem expansion_isVertexConnectedAt [G.Loopless] [Finite E(G)] (hE : E(G).Finite)
    (hV : V(G).Finite) (hne : V(G).Nonempty) (hd : 2 ≤ d) (hconn : G.EdgeConnAtLeast d)
    (π : IncidenceLabelling G d) : IsVertexConnectedAt (expansion G π) d := by
  have hVH : V(expansion G π).Finite := by
    refine (((hV.prod (Set.finite_univ (α := Fin d))).image (Sum.inl)).union
      ((hV.prod (Set.finite_univ (α := Fin (d - 1)))).image (Sum.inr))).subset ?_
    rintro (⟨w, i⟩ | ⟨w, j⟩) hx
    · exact Or.inl ⟨(w, i), ⟨hx, Set.mem_univ _⟩, rfl⟩
    · exact Or.inr ⟨(w, j), ⟨hx, Set.mem_univ _⟩, rfl⟩
  obtain ⟨v0, hv0⟩ := hne
  refine ⟨?_, ?_⟩
  · -- more than `d` vertices: the incidence vertices of `v0` together with one auxiliary
    let a0 : Vertex α d := auxiliary v0 ⟨0, by omega⟩
    have hPcard : ((fun i : Fin d => incidenceVertex v0 i) '' Set.univ).ncard = d := by
      rw [Set.ncard_image_of_injective _ incidenceVertex_injective, Set.ncard_univ, Nat.card_eq_fintype_card,
        Fintype.card_fin]
    have hdisj : a0 ∉ (fun i : Fin d => incidenceVertex v0 i) '' Set.univ := by
      rintro ⟨i, _, h⟩
      simp [a0, incidenceVertex, auxiliary] at h
    have hsub : insert a0 ((fun i : Fin d => incidenceVertex v0 i) '' Set.univ) ⊆ V(expansion G π) := by
      rintro x (rfl | ⟨i, _, rfl⟩)
      · exact hv0
      · exact hv0
    have hcard : (insert a0 ((fun i : Fin d => incidenceVertex v0 i) '' Set.univ)).ncard = d + 1 := by
      rw [Set.ncard_insert_of_notMem hdisj (Set.toFinite _), hPcard]
    have hle := Set.ncard_le_ncard hsub hVH
    omega
  · intro S hSsub hS
    have hSfin : S.Finite := hVH.subset hSsub
    obtain ⟨i0, hi0⟩ := exists_incidenceVertex_survive hSfin hS (u := v0)
    have hr : incidenceVertex v0 i0 ∈ V(expansion G π) \ S := ⟨hv0, hi0⟩
    have hKloop : ((expansion G π).induce (V(expansion G π) \ S)).Loopless :=
      Graph.Loopless.anti (Graph.induce_le Set.sdiff_subset)
    have key : ∀ z (hz : z ∈ V(expansion G π) \ S),
        ((expansion G π).induce (V(expansion G π) \ S)).toSimpleGraph.Reachable
          ⟨incidenceVertex v0 i0, hr⟩ ⟨z, hz⟩ := by
      intro z hz
      by_contra hnot
      exact no_separation hE hd hconn hSfin hS
        (A := {y | ∃ hy : y ∈ V(expansion G π) \ S,
          ((expansion G π).induce (V(expansion G π) \ S)).toSimpleGraph.Reachable
            ⟨incidenceVertex v0 i0, hr⟩ ⟨y, hy⟩})
        (fun x hx => by obtain ⟨hy, _⟩ := hx; exact hy.2)
        (fun x hx => by obtain ⟨hy, _⟩ := hx; exact hy.1)
        ⟨incidenceVertex v0 i0, hr, SimpleGraph.Reachable.refl _⟩
        ⟨z, hz.1, hz.2, fun hzA => by
          obtain ⟨_, h⟩ := hzA
          exact hnot h⟩
        (by
          intro f y z' hl hyA hz'S
          obtain ⟨hyT, hreach⟩ := hyA
          have hz'T : z' ∈ V(expansion G π) \ S := ⟨hl.right_mem, hz'S⟩
          refine ⟨hz'T, ?_⟩
          have hadj : ((expansion G π).induce (V(expansion G π) \ S)).toSimpleGraph.Adj
              ⟨y, hyT⟩ ⟨z', hz'T⟩ :=
            (toSimpleGraph_adj_iff _ _).2 ⟨f, hl, hyT, hz'T⟩
          exact hreach.trans hadj.reachable)
    rw [Graph.connected_iff_toSimpleGraph, SimpleGraph.connected_iff]
    refine ⟨fun x y => (key x.1 x.2).symm.trans (key y.1 y.2), ⟨⟨incidenceVertex v0 i0, hr⟩⟩⟩

end MECD.Meredith
