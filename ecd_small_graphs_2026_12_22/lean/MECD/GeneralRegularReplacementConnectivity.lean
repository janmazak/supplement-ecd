module

public import MECD.GeneralRegularReplacementECD
public import MECD.MeredithConnectivity
public import Cubic.Multigraph.Girth.InternalGirth

@[expose] public section

/-!
# Regular edge replacement preserves 2-vertex-connectivity (`lem:regular-edge-replacement`)

The hypothesis also covers two vertices joined by parallel edges, so it is weaker than
`IsVertexConnectedAt G 2`, which requires at least three vertices.
-/

namespace MECD.GeneralRegularReplacement

open Graph
open scoped Classical

universe u v

variable {α : Type u} {β : Type v}

/-! ### Auxiliary facts on sets, walks and gadgets -/

/-- A set of at most one element contains no two distinct elements. -/
theorem ncard_two_contra {γ : Type*} {S : Set γ} (hfin : S.Finite) (hS : S.ncard < 2) {x y : γ}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) : False := by
  have hsub : ({x, y} : Set γ) ⊆ S :=
    Set.insert_subset_iff.mpr ⟨hx, Set.singleton_subset_iff.mpr hy⟩
  have h := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_pair hxy] at h
  omega

/-- A walk avoids an edge when none of its links is that edge. -/
theorem walk_avoids_edge {H : Graph α β} {a b : α} {e : β}
    (hH : ∀ (f : β) (u v : α), H.IsLink f u v → f ≠ e) (p : H.Walk a b) : e ∉ p.edges := by
  induction p with
  | nil => simp
  | cons f h q ih =>
      rw [Graph.Walk.edges_cons, List.mem_cons]
      rintro (rfl | h')
      · exact hH _ _ _ h rfl
      · exact ih h'

/-- A vertex of degree at least two has an incident edge other than `e`. -/
theorem exists_other_edge (G : Graph α β) [G.Loopless] {x : α} (hx : 2 ≤ G.degree x) (e : β) :
    ∃ (f : β) (z : α), f ≠ e ∧ G.IsLink f x z := by
  by_contra hno
  push Not at hno
  have hsub : Subsingleton {f : β // G.Inc f x} := by
    refine ⟨fun a b => Subtype.ext ?_⟩
    have ha : a.1 = e := by
      by_contra h
      obtain ⟨z, hz⟩ := a.2
      exact hno a.1 z h hz
    have hb : b.1 = e := by
      by_contra h
      obtain ⟨z, hz⟩ := b.2
      exact hno b.1 z h hz
    rw [ha, hb]
  have : Finite {f : β // G.Inc f x} := Finite.of_subsingleton
  let _ := Fintype.ofFinite {f : β // G.Inc f x}
  rw [Graph.degree_eq_incidence_card, Nat.card_eq_fintype_card] at hx
  have h1 := (Fintype.card_le_one_iff_subsingleton).2 hsub
  omega

/- The finiteness hypotheses `hV`, `hE` are part of the stated lemma; the proof does not need them. -/
/-- In a loopless graph with at least two vertices, all degrees at least two and no vertex whose
deletion disconnects it, no edge is a bridge. -/
theorem exists_walk_avoiding_edge (G : Graph α β) [G.Loopless]
    (hdeg : ∀ x ∈ V(G), 2 ≤ G.degree x)
    (hconn : ∀ S : Set α, S ⊆ V(G) → S.ncard < 2 → (G.induce (V(G) \ S)).Connected)
    {e : β} {x y : α} (he : G.IsLink e x y) : ∃ p : G.Walk x y, e ∉ p.edges := by
  obtain ⟨f, z, hfe, hfl⟩ := exists_other_edge G (hdeg x he.left_mem) e
  have hyx : y ≠ x := by
    intro h
    subst h
    exact Graph.Loopless.not_isLoopAt e _ he
  have hzx : z ≠ x := by
    rintro rfl
    exact Graph.Loopless.not_isLoopAt f _ hfl
  by_cases hzy : z = y
  · subst hzy
    refine ⟨Graph.Walk.cons f hfl (Graph.Walk.nil _), ?_⟩
    simpa [Graph.Walk.edges_cons] using hfe.symm
  · have hzV : z ∈ V(G) := hfl.right_mem
    have hyV : y ∈ V(G) := he.right_mem
    have hxV : x ∈ V(G) := he.left_mem
    have hc : (G.induce (V(G) \ {x})).Connected :=
      hconn {x} (Set.singleton_subset_iff.mpr hxV) (by simp)
    have hc' : (G.induce (V(G) \ {x})).toSimpleGraph.Connected := hc
    have hzU : z ∈ V(G) \ {x} := ⟨hzV, fun h => hzx (Set.mem_singleton_iff.mp h)⟩
    have hyU : y ∈ V(G) \ {x} := ⟨hyV, fun h => hyx (Set.mem_singleton_iff.mp h)⟩
    obtain ⟨p⟩ := (Graph.Walk.nonempty_iff_reachable hzU hyU).2 (hc'.preconnected _ _)
    have hle : G.induce (V(G) \ {x}) ≤ G := Graph.induce_le Set.sdiff_subset
    have hq : e ∉ (Graph.Walk.ofLE hle p).edges := by
      rw [Graph.Walk.edges_ofLE]
      refine walk_avoids_edge ?_ p
      intro f' u v hl hf'e
      rw [hf'e] at hl
      rw [Graph.induce_isLink] at hl
      obtain ⟨hl', hu, hv⟩ := hl
      rcases hl'.eq_and_eq_or_eq_and_eq he with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd (Set.mem_singleton_iff.mpr h1) hu.2
      · exact absurd (Set.mem_singleton_iff.mpr h2) hv.2
    refine ⟨Graph.Walk.cons f hfl (Graph.Walk.ofLE hle p), ?_⟩
    rw [Graph.Walk.edges_cons, List.mem_cons]
    rintro (h | h)
    · exact hfe h.symm
    · exact hq h

section Helpers

variable {G : Graph α β} {k : ℕ} [NeZero (2 * k)]

/-- A set `B` is closed for the survivors `S`: a link leaving `B` ends in `B` unless its end is
deleted. -/
def FullClosed [Fintype (SeedEdge G)] (S B : Set (Vertex G k)) : Prop :=
  ∀ (f : Edge G k) (y z : Vertex G k), (full G k).IsLink f y z → y ∈ B → z ∉ S → z ∈ B

theorem seedEnds_ne [G.Loopless] (e : SeedEdge G) :
    (seedEnds G e).1 ≠ (seedEnds G e).2 := by
  intro h
  have hl := seedEnds_isLink G e
  rw [← h] at hl
  exact Graph.Loopless.not_isLoopAt e.1 _ hl

theorem inl_mem_full_iff [Fintype (SeedEdge G)] (u : α) :
    (Sum.inl u : Vertex G k) ∈ V(full G k) ↔ u ∈ V(G) := by
  simp [full, stage]

theorem inr_mem_full [Fintype (SeedEdge G)] (e : SeedEdge G) (b : Bool) (p : Port k) :
    (Sum.inr (e, (b, p)) : Vertex G k) ∈ V(full G k) := by
  simp [full, stage]

theorem exists_port_survive {S : Set (Vertex G k)} (hfin : S.Finite) (hS : S.ncard < 2)
    (hk : 2 ≤ k) (e : SeedEdge G) (b : Bool) :
    ∃ p : Port k, p ≠ 0 ∧ (Sum.inr (e, (b, p)) : Vertex G k) ∉ S := by
  by_contra hno
  push Not at hno
  have h1 : (⟨1, by omega⟩ : Port k) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have h2 : (⟨2, by omega⟩ : Port k) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp at this
  exact ncard_two_contra hfin hS (hno _ h1) (hno _ h2) (by simp)

theorem attach_pair [G.Loopless] {S : Set (Vertex G k)} (hfin : S.Finite) (hS : S.ncard < 2)
    (e : SeedEdge G) :
    ((Sum.inl (seedEnds G e).1 : Vertex G k) ∉ S ∧ (Sum.inr (e, (false, 0)) : Vertex G k) ∉ S) ∨
      ((Sum.inl (seedEnds G e).2 : Vertex G k) ∉ S ∧ (Sum.inr (e, (true, 0)) : Vertex G k) ∉ S) := by
  have hne : (seedEnds G e).1 ≠ (seedEnds G e).2 := seedEnds_ne e
  by_cases hA : (Sum.inl (seedEnds G e).1 : Vertex G k) ∈ S ∨
      (Sum.inr (e, (false, 0)) : Vertex G k) ∈ S
  · right
    rcases hA with hA | hA
    · exact ⟨fun hc => ncard_two_contra hfin hS hA hc (fun h => hne (Sum.inl_injective h)),
        fun hB => ncard_two_contra hfin hS hA hB (by simp)⟩
    · exact ⟨fun hc => ncard_two_contra hfin hS hc hA (by simp),
        fun hB => ncard_two_contra hfin hS hA hB (by simp)⟩
  · left
    exact ⟨fun h => hA (Or.inl h), fun h => hA (Or.inr h)⟩

theorem fullAttach [Fintype (SeedEdge G)] (e : SeedEdge G) (b : Bool) :
    (full G k).IsLink (.inr (e, .inl b))
      (.inl (if b then (seedEnds G e).2 else (seedEnds G e).1)) (.inr (e, (b, 0))) := by
  rw [full, stage_isLink_iff]
  exact ⟨by simp [active], Or.inl rfl⟩

theorem fullAttachFalse [Fintype (SeedEdge G)] (e : SeedEdge G) :
    (full G k).IsLink (.inr (e, .inl false)) (.inl (seedEnds G e).1)
      (.inr (e, (false, 0))) :=
  fullAttach e false

theorem fullAttachTrue [Fintype (SeedEdge G)] (e : SeedEdge G) :
    (full G k).IsLink (.inr (e, .inl true)) (.inl (seedEnds G e).2)
      (.inr (e, (true, 0))) :=
  fullAttach e true

theorem fullInternal [Fintype (SeedEdge G)] (e : SeedEdge G) {i j : Port k}
    (hij : (i, j) ≠ (0, 0)) :
    (full G k).IsLink (.inr (e, .inr (i, j))) (.inr (e, (false, i))) (.inr (e, (true, j))) := by
  rw [full, stage_isLink_iff]
  exact ⟨by simp [active, hij], Or.inl rfl⟩

theorem closed_iff [Fintype (SeedEdge G)] {S B : Set (Vertex G k)} (hcl : FullClosed S B)
    {f : Edge G k} {y z : Vertex G k} (hl : (full G k).IsLink f y z) (hy : y ∉ S) (hz : z ∉ S) :
    y ∈ B ↔ z ∈ B :=
  ⟨fun h => hcl f y z hl h hz, fun h => hcl f z y hl.symm h hy⟩

/-- Inside one gadget with both attachments intact, the two original ends are equivalent. -/
theorem gadget_chain [Fintype (SeedEdge G)] (hk : 2 ≤ k) {S B : Set (Vertex G k)}
    (hcl : FullClosed S B) (e : SeedEdge G)
    (hA : (Sum.inl (seedEnds G e).1 : Vertex G k) ∉ S)
    (hC : (Sum.inl (seedEnds G e).2 : Vertex G k) ∉ S)
    (hint : ∀ b p, (Sum.inr (e, (b, p)) : Vertex G k) ∉ S) :
    (Sum.inl (seedEnds G e).1 : Vertex G k) ∈ B ↔ (Sum.inl (seedEnds G e).2 : Vertex G k) ∈ B := by
  obtain ⟨p1, hp1⟩ : ∃ p : Port k, p ≠ 0 :=
    ⟨⟨1, by omega⟩, fun h => by
      have := congrArg Fin.val h
      simp at this⟩
  have e1 := closed_iff hcl (fullAttachFalse e) hA (hint false 0)
  have e2 := closed_iff hcl
    (fullInternal (i := 0) (j := p1) e (fun h => hp1 (Prod.mk.inj h).2))
    (hint false 0) (hint true p1)
  have e3 := closed_iff hcl
    (fullInternal (i := p1) (j := p1) e (fun h => hp1 (Prod.mk.inj h).1))
    (hint false p1) (hint true p1)
  have e4 := closed_iff hcl
    (fullInternal (i := p1) (j := 0) e (fun h => hp1 (Prod.mk.inj h).1))
    (hint false p1) (hint true 0)
  have e5 := closed_iff hcl (fullAttachTrue e) hC (hint true 0)
  exact e1.trans (e2.trans (e3.symm.trans (e4.trans e5.symm)))

/-- Orientation-free form of `gadget_chain`, for an arbitrary link of an intact edge. -/
theorem intact_link_iff [Fintype (SeedEdge G)] (hk : 2 ≤ k) {S B : Set (Vertex G k)}
    (hcl : FullClosed S B) (f : SeedEdge G) {x y : α} (hxy : G.IsLink f.1 x y)
    (hx : (Sum.inl x : Vertex G k) ∉ S) (hy : (Sum.inl y : Vertex G k) ∉ S)
    (hint : ∀ b p, (Sum.inr (f, (b, p)) : Vertex G k) ∉ S) :
    (Sum.inl x : Vertex G k) ∈ B ↔ (Sum.inl y : Vertex G k) ∈ B := by
  rcases hxy.eq_and_eq_or_eq_and_eq (seedEnds_isLink G f) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact gadget_chain hk hcl f hx hy hint
  · exact (gadget_chain hk hcl f hy hx hint).symm

/-- Propagation through the gadget of `e` from the side `false` anchor. -/
theorem gadget_closure_false [Fintype (SeedEdge G)] (hk : 2 ≤ k) {S B : Set (Vertex G k)}
    (hfin : S.Finite) (hS : S.ncard < 2) (hcl : FullClosed S B) (e : SeedEdge G)
    (hA0B : (Sum.inr (e, (false, 0)) : Vertex G k) ∈ B) :
    ∀ (b : Bool) (p : Port k), (Sum.inr (e, (b, p)) : Vertex G k) ∉ S →
      (Sum.inr (e, (b, p)) : Vertex G k) ∈ B := by
  have hB : ∀ j : Port k, j ≠ 0 → (Sum.inr (e, (true, j)) : Vertex G k) ∉ S →
      (Sum.inr (e, (true, j)) : Vertex G k) ∈ B := fun j hj hjS =>
    hcl _ _ _ (fullInternal (i := 0) (j := j) e (fun h => hj (Prod.mk.inj h).2)) hA0B hjS
  obtain ⟨j1, hj1, hj1S⟩ := exists_port_survive hfin hS hk e true
  have hj1B := hB j1 hj1 hj1S
  have hA : ∀ i : Port k, i ≠ 0 → (Sum.inr (e, (false, i)) : Vertex G k) ∉ S →
      (Sum.inr (e, (false, i)) : Vertex G k) ∈ B := fun i hi hiS =>
    hcl _ _ _ (fullInternal (i := i) (j := j1) e (fun h => hi (Prod.mk.inj h).1)).symm hj1B hiS
  obtain ⟨i1, hi1, hi1S⟩ := exists_port_survive hfin hS hk e false
  have hi1B := hA i1 hi1 hi1S
  have hB0 : (Sum.inr (e, (true, 0)) : Vertex G k) ∉ S →
      (Sum.inr (e, (true, 0)) : Vertex G k) ∈ B := fun h0S =>
    hcl _ _ _ (fullInternal (i := i1) (j := 0) e (fun h => hi1 (Prod.mk.inj h).1)) hi1B h0S
  intro b p hpS
  cases b with
  | false =>
      by_cases hp : p = 0
      · subst hp
        exact hA0B
      · exact hA p hp hpS
  | true =>
      by_cases hp : p = 0
      · subst hp
        exact hB0 hpS
      · exact hB p hp hpS

/-- Propagation through the gadget of `e` from the side `true` anchor. -/
theorem gadget_closure_true [Fintype (SeedEdge G)] (hk : 2 ≤ k) {S B : Set (Vertex G k)}
    (hfin : S.Finite) (hS : S.ncard < 2) (hcl : FullClosed S B) (e : SeedEdge G)
    (hB0B : (Sum.inr (e, (true, 0)) : Vertex G k) ∈ B) :
    ∀ (b : Bool) (p : Port k), (Sum.inr (e, (b, p)) : Vertex G k) ∉ S →
      (Sum.inr (e, (b, p)) : Vertex G k) ∈ B := by
  have hA : ∀ i : Port k, i ≠ 0 → (Sum.inr (e, (false, i)) : Vertex G k) ∉ S →
      (Sum.inr (e, (false, i)) : Vertex G k) ∈ B := fun i hi hiS =>
    hcl _ _ _ (fullInternal (i := i) (j := 0) e (fun h => hi (Prod.mk.inj h).1)).symm hB0B hiS
  obtain ⟨i1, hi1, hi1S⟩ := exists_port_survive hfin hS hk e false
  have hi1B := hA i1 hi1 hi1S
  have hB : ∀ j : Port k, j ≠ 0 → (Sum.inr (e, (true, j)) : Vertex G k) ∉ S →
      (Sum.inr (e, (true, j)) : Vertex G k) ∈ B := fun j _ hjS =>
    hcl _ _ _ (fullInternal (i := i1) (j := j) e (fun h => hi1 (Prod.mk.inj h).1)) hi1B hjS
  obtain ⟨j1, hj1, hj1S⟩ := exists_port_survive hfin hS hk e true
  have hj1B := hB j1 hj1 hj1S
  have hA0 : (Sum.inr (e, (false, 0)) : Vertex G k) ∉ S →
      (Sum.inr (e, (false, 0)) : Vertex G k) ∈ B := fun h0S =>
    hcl _ _ _ (fullInternal (i := 0) (j := j1) e (fun h => hj1 (Prod.mk.inj h).2)).symm hj1B h0S
  intro b p hpS
  cases b with
  | false =>
      by_cases hp : p = 0
      · subst hp
        exact hA0 hpS
      · exact hA p hp hpS
  | true =>
      by_cases hp : p = 0
      · subst hp
        exact hB0B
      · exact hB p hp hpS

/-- Closed-set propagation along the original graph, inside `G.induce (V(G) \ T)`. -/
theorem orig_closure [Fintype (SeedEdge G)] [G.Loopless] (hk : 2 ≤ k) {S B : Set (Vertex G k)}
    (hcl : FullClosed S B) (T : Set α)
    (hconnT : (G.induce (V(G) \ T)).Connected)
    (hsurv : ∀ u ∈ V(G), u ∉ T → (Sum.inl u : Vertex G k) ∉ S)
    (hint : ∀ (f : SeedEdge G) (u v : α), G.IsLink f.1 u v → u ∉ T → v ∉ T →
      ∀ b p, (Sum.inr (f, (b, p)) : Vertex G k) ∉ S)
    {b0 : α} (hb0 : b0 ∈ V(G) \ T) (hb0B : (Sum.inl b0 : Vertex G k) ∈ B) :
    ∀ u ∈ V(G) \ T, (Sum.inl u : Vertex G k) ∈ B := by
  have : (G.induce (V(G) \ T)).Loopless :=
    Graph.Loopless.anti (Graph.induce_le Set.sdiff_subset)
  have hstep : ∀ x y : V(G.induce (V(G) \ T)),
      (G.induce (V(G) \ T)).toSimpleGraph.Adj x y →
      (Sum.inl (x : α) : Vertex G k) ∈ B → (Sum.inl (y : α) : Vertex G k) ∈ B := by
    intro x y hadj hx
    obtain ⟨f, hf⟩ := (Graph.toSimpleGraph_adj_iff x y).1 hadj
    rw [Graph.induce_isLink] at hf
    obtain ⟨hl, hxU, hyU⟩ := hf
    exact (intact_link_iff hk hcl ⟨f, hl.edge_mem⟩ hl (hsurv _ hxU.1 hxU.2)
      (hsurv _ hyU.1 hyU.2) (hint ⟨f, hl.edge_mem⟩ _ _ hl hxU.2 hyU.2)).1 hx
  have hc : (G.induce (V(G) \ T)).toSimpleGraph.Connected := hconnT
  have hwalk : ∀ {x y : V(G.induce (V(G) \ T))}
      (q : (G.induce (V(G) \ T)).toSimpleGraph.Walk x y),
      (Sum.inl (x : α) : Vertex G k) ∈ B → (Sum.inl (y : α) : Vertex G k) ∈ B := by
    intro x y q
    induction q with
    | nil => exact id
    | cons hadj _ ih => exact fun hx => ih (hstep _ _ hadj hx)
  intro u hu
  obtain ⟨q⟩ := hc.preconnected ⟨b0, hb0⟩ ⟨u, hu⟩
  exact hwalk q hb0B

/-- The closed-set key lemma: once `S` deletes at most one vertex, a closed set containing an
original survivor contains every surviving vertex of `full G k`. -/
theorem key_closure [Fintype (SeedEdge G)] [G.Loopless] (hk : 2 ≤ k)
    (hdeg : ∀ x ∈ V(G), 2 ≤ G.degree x)
    (hconn : ∀ S : Set α, S ⊆ V(G) → S.ncard < 2 → (G.induce (V(G) \ S)).Connected)
    {S B : Set (Vertex G k)} (hfin : S.Finite) (hS : S.ncard < 2) (hSV : S ⊆ V(full G k))
    (hcl : FullClosed S B) {b0 : α} (hb0V : b0 ∈ V(G))
    (hb0S : (Sum.inl b0 : Vertex G k) ∉ S) (hb0B : (Sum.inl b0 : Vertex G k) ∈ B) :
    ∀ z ∈ V(full G k), z ∉ S → z ∈ B := by
  have hOrig : ∀ u : α, u ∈ V(G) → (Sum.inl u : Vertex G k) ∉ S →
      (Sum.inl u : Vertex G k) ∈ B := by
    by_cases hgad : ∃ s ∈ S, ∃ (e : SeedEdge G) (b : Bool) (p : Port k),
        s = (Sum.inr (e, (b, p)) : Vertex G k)
    · -- Some gadget vertex `s` is deleted, so `S = {s}` and no original vertex is deleted.
      obtain ⟨s, hsS, e0, b0', p0', hs⟩ := hgad
      have hSsub : ∀ z ∈ S, z = s := fun z hz => by
        by_contra hne
        exact ncard_two_contra hfin hS hz hsS hne
      have hnoOrig : ∀ u : α, (Sum.inl u : Vertex G k) ∉ S := by
        intro u hu
        have h1 := hSsub _ hu
        rw [hs] at h1
        cases h1
      have hintF : ∀ f : SeedEdge G, f ≠ e0 → ∀ b p, (Sum.inr (f, (b, p)) : Vertex G k) ∉ S := by
        intro f hf b p hmem
        have h1 := hSsub _ hmem
        rw [hs] at h1
        exact hf (Prod.mk.inj (Sum.inr.inj h1)).1
      have hx0V : (seedEnds G e0).1 ∈ V(G) := (seedEnds_isLink G e0).left_mem
      obtain ⟨f, z, hfe, hfl⟩ := exists_other_edge G (hdeg _ hx0V) e0.1
      have hfS : ∀ b p, (Sum.inr (⟨f, hfl.edge_mem⟩, (b, p)) : Vertex G k) ∉ S :=
        hintF _ (fun h => hfe (congrArg Subtype.val h))
      have hzV : z ∈ V(G) := hfl.right_mem
      have hzx0 : z ≠ (seedEnds G e0).1 := by
        rintro rfl
        exact Graph.Loopless.not_isLoopAt f _ hfl
      have hzS : (Sum.inl z : Vertex G k) ∉ S := hnoOrig z
      have hx0S : (Sum.inl (seedEnds G e0).1 : Vertex G k) ∉ S := hnoOrig _
      have hx0z := intact_link_iff hk hcl ⟨f, hfl.edge_mem⟩ hfl hx0S hzS hfS
      obtain ⟨b1, hb1U, hb1B⟩ : ∃ b1 ∈ V(G) \ {(seedEnds G e0).1},
          (Sum.inl b1 : Vertex G k) ∈ B := by
        by_cases hb0x : b0 = (seedEnds G e0).1
        · exact ⟨z, ⟨hzV, fun h => hzx0 (Set.mem_singleton_iff.mp h)⟩,
            hx0z.mp (hb0x ▸ hb0B)⟩
        · exact ⟨b0, ⟨hb0V, fun h => hb0x (Set.mem_singleton_iff.mp h)⟩, hb0B⟩
      have hT : ({(seedEnds G e0).1} : Set α) ⊆ V(G) := Set.singleton_subset_iff.mpr hx0V
      have hTc : ({(seedEnds G e0).1} : Set α).ncard < 2 := by
        rw [Set.ncard_singleton]
        omega
      have hint : ∀ (f' : SeedEdge G) (u v : α), G.IsLink f'.1 u v →
          u ∉ ({(seedEnds G e0).1} : Set α) → v ∉ ({(seedEnds G e0).1} : Set α) →
          ∀ b p, (Sum.inr (f', (b, p)) : Vertex G k) ∉ S := by
        intro f' u v hl hu hv
        by_cases hf'e : f' = e0
        · exfalso
          rw [hf'e] at hl
          rcases hl.eq_and_eq_or_eq_and_eq (seedEnds_isLink G e0) with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hu (Set.mem_singleton_iff.mpr h1)
          · exact hv (Set.mem_singleton_iff.mpr h2)
        · exact hintF f' hf'e
      have hOrigU := orig_closure hk hcl _ (hconn _ hT hTc)
        (fun u _ _ => hnoOrig u) hint hb1U hb1B
      intro u hu _
      by_cases hux : u = (seedEnds G e0).1
      · rw [hux]
        exact hx0z.mpr (hOrigU z ⟨hzV, fun h => hzx0 (Set.mem_singleton_iff.mp h)⟩)
      · exact hOrigU u ⟨hu, fun h => hux (Set.mem_singleton_iff.mp h)⟩
    · -- No gadget vertex is deleted: only original vertices can be deleted.
      push Not at hgad
      let T : Set α := {u | (Sum.inl u : Vertex G k) ∈ S}
      have hTV : T ⊆ V(G) := fun u hu => (inl_mem_full_iff u).1 (hSV hu)
      have hTc : T.ncard < 2 := by
        have hsub : (Sum.inl '' T : Set (Vertex G k)) ⊆ S := by
          rintro _ ⟨u, hu, rfl⟩
          exact hu
        have h := Set.ncard_le_ncard hsub hfin
        rw [Set.ncard_image_of_injective _ Sum.inl_injective] at h
        omega
      have hsurv : ∀ u ∈ V(G), u ∉ T → (Sum.inl u : Vertex G k) ∉ S :=
        fun _ _ hu => hu
      have hint : ∀ (f : SeedEdge G) (u v : α), G.IsLink f.1 u v → u ∉ T → v ∉ T →
          ∀ b p, (Sum.inr (f, (b, p)) : Vertex G k) ∉ S :=
        fun f _ _ _ _ _ b p hmem => hgad _ hmem f b p rfl
      have hb0T : b0 ∉ T := hb0S
      intro u hu hnS
      exact orig_closure hk hcl T (hconn T hTV hTc) hsurv hint ⟨hb0V, hb0T⟩ hb0B u
        ⟨hu, hnS⟩
  have hGad : ∀ (e : SeedEdge G) (b : Bool) (p : Port k),
      (Sum.inr (e, (b, p)) : Vertex G k) ∉ S → (Sum.inr (e, (b, p)) : Vertex G k) ∈ B := by
    intro e b p hpS
    rcases attach_pair hfin hS e with ⟨hA, hA0S⟩ | ⟨hC, hB0S⟩
    · have hAB := hOrig _ (seedEnds_isLink G e).left_mem hA
      have hA0B : (Sum.inr (e, (false, 0)) : Vertex G k) ∈ B :=
        hcl _ _ _ (fullAttachFalse e) hAB hA0S
      exact gadget_closure_false hk hfin hS hcl e hA0B b p hpS
    · have hCB := hOrig _ (seedEnds_isLink G e).right_mem hC
      have hB0B : (Sum.inr (e, (true, 0)) : Vertex G k) ∈ B :=
        hcl _ _ _ (fullAttachTrue e) hCB hB0S
      exact gadget_closure_true hk hfin hS hcl e hB0B b p hpS
  intro z hz hzS
  rcases z with u | ⟨e, b, p⟩
  · exact hOrig u ((inl_mem_full_iff u).1 hz) hzS
  · exact hGad e b p hzS

end Helpers

/-- Last assertion of `lem:regular-edge-replacement`. -/
theorem full_isVertexConnectedAt_two (G : Graph α β) (k : ℕ) [G.Loopless] (hk : 2 ≤ k)
    (hV : V(G).Finite) (hE : E(G).Finite) (htwo : 2 ≤ V(G).ncard)
    (hreg : ∀ x ∈ V(G), G.degree x = 2 * k)
    (hconn : ∀ S : Set α, S ⊆ V(G) → S.ncard < 2 → (G.induce (V(G) \ S)).Connected) :
    letI : NeZero (2 * k) := ⟨by omega⟩
    letI : Fintype (SeedEdge G) := hE.fintype
    Meredith.IsVertexConnectedAt (full G k) 2 := by
  let _ : NeZero (2 * k) := ⟨by omega⟩
  let _ : Fintype (SeedEdge G) := hE.fintype
  have hdeg : ∀ x ∈ V(G), 2 ≤ G.degree x := fun x hx => by
    rw [hreg x hx]
    omega
  have hVfin : V(full G k).Finite := stage_vertices_finite G k Finset.univ hV hE
  have hfull : (full G k).Loopless := stage_loopless G k Finset.univ
  obtain ⟨v1, v2, hv1, hv2, hv12⟩ := (Set.one_lt_ncard_iff hV).1 (by omega)
  refine ⟨?_, ?_⟩
  · obtain ⟨e, he⟩ : ∃ e, G.Inc e v1 := by
      by_contra hno
      push Not at hno
      have hempty : IsEmpty {e // G.Inc e v1} := ⟨fun ⟨e, he⟩ => hno e he⟩
      have h0 : G.degree v1 = 0 := by
        rw [Graph.degree_eq_incidence_card]
        exact Nat.card_of_isEmpty
      have := hreg v1 hv1
      omega
    obtain ⟨w, hw⟩ := he
    refine (Set.two_lt_ncard_iff hVfin).2
      ⟨Sum.inl v1, Sum.inl v2, Sum.inr (⟨e, hw.edge_mem⟩, (false, 0)), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (inl_mem_full_iff v1).2 hv1
    · exact (inl_mem_full_iff v2).2 hv2
    · exact inr_mem_full _ _ _
    · exact fun h => hv12 (Sum.inl_injective h)
    · simp
    · simp
  · intro S hSV hS
    have hSfin : S.Finite := hVfin.subset hSV
    obtain ⟨b0, hb0V, hb0S⟩ : ∃ b0 ∈ V(G), (Sum.inl b0 : Vertex G k) ∉ S := by
      by_contra hno
      push Not at hno
      exact ncard_two_contra hSfin hS (hno v1 hv1) (hno v2 hv2)
        (fun h => hv12 (Sum.inl_injective h))
    have hb0X : (Sum.inl b0 : Vertex G k) ∈ V(full G k) \ S :=
      ⟨(inl_mem_full_iff b0).2 hb0V, hb0S⟩
    let B : Set (Vertex G k) := {z | ∃ hz : z ∈ V(full G k) \ S,
      ((full G k).induce (V(full G k) \ S)).toSimpleGraph.Reachable ⟨Sum.inl b0, hb0X⟩ ⟨z, hz⟩}
    have hcl : FullClosed S B := by
      intro f y z hl hyB hzS
      obtain ⟨hyX, hyR⟩ := hyB
      have hzX : z ∈ V(full G k) \ S := ⟨hl.right_mem, hzS⟩
      have : ((full G k).induce (V(full G k) \ S)).Loopless :=
        Graph.Loopless.anti (Graph.induce_le Set.sdiff_subset)
      have hadj : ((full G k).induce (V(full G k) \ S)).toSimpleGraph.Adj ⟨y, hyX⟩ ⟨z, hzX⟩ :=
        (Graph.toSimpleGraph_adj_iff _ _).2 ⟨f, by rw [Graph.induce_isLink]; exact ⟨hl, hyX, hzX⟩⟩
      exact ⟨hzX, hyR.trans hadj.reachable⟩
    have hbase : (Sum.inl b0 : Vertex G k) ∈ B := ⟨hb0X, SimpleGraph.Reachable.refl _⟩
    have hall := key_closure hk hdeg hconn hSfin hS hSV hcl hb0V hb0S hbase
    rw [Graph.connected_iff_toSimpleGraph, SimpleGraph.connected_iff]
    refine ⟨fun u v => ?_, ⟨⟨Sum.inl b0, hb0X⟩⟩⟩
    obtain ⟨_, hru⟩ := hall u.1 u.2.1 u.2.2
    obtain ⟨_, hrv⟩ := hall v.1 v.2.1 v.2.2
    exact hru.symm.trans hrv

end MECD.GeneralRegularReplacement
