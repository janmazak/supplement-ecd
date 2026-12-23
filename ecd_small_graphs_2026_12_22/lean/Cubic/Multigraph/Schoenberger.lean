module
public import Cubic.Multigraph.SchoenbergerCount
public import Cubic.Multigraph.Bridge
meta import Mathlib.Tactic.Set

@[expose] public section

/-!
# Schönberger's theorem: every edge of a bridgeless cubic multigraph lies in a perfect matching

Let `G` be a finite cubic multigraph (`Graph α β`: loops and parallel edges allowed, the degree of a
loop counts two) with no bridge, that is no vertex set with exactly one boundary edge. Let `e` be an
edge with an end `a`, and let `F` be the other edges at `a` (at most two, since `a` has degree three).
The multigraph `G.deleteEdges F` has `a` of degree one, and its underlying simple graph satisfies
Tutte's condition: an odd component of `H - S` has an odd boundary in `G` (parity), which is not one
(no bridge), hence at least three; the counting in `Cubic/Multigraph/SchoenbergerCount.lean` then
gives `#odd components ≤ |S| + 1`, which with the parity of `|V|` rules out a violator. Tutte's theorem
(`Graph.tutte`) yields a perfect matching `M` of `G.deleteEdges F`; it covers `a` by an edge outside
`F`, which is `e`.

* `Graph.schoenberger_of_no_cut_one`: every edge of a finite cubic multigraph without bridges lies in a
  perfect matching (`Graph.IsPerfectMatching`, `Cubic/Multigraph/Matching.lean`). Connectivity is not
  needed, so disconnected graphs are covered.
* `Graph.schoenberger`: the same for finite bridgeless cubic multigraphs (`Graph.IsBridgeless`).
-/

namespace Graph

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- A perfect matching of `G` minus a set of edges is a perfect matching of `G`. -/
theorem isPerfectMatching_of_deleteEdges {F M : Set β}
    (hM : (G.deleteEdges F).IsPerfectMatching M) : G.IsPerfectMatching M := by
  obtain ⟨hsub, hloop, hcov⟩ := hM
  refine ⟨fun e he => (hsub he).1, fun e he x hl => hloop e he x ?_, fun x hx => ?_⟩
  · exact deleteEdges_isLoopAt.2 ⟨hl, (hsub he).2⟩
  · obtain ⟨f, ⟨hfM, hfinc⟩, huniq⟩ := hcov x hx
    refine ⟨f, ⟨hfM, (deleteEdges_inc.1 hfinc).1⟩, fun g ⟨hgM, hginc⟩ => huniq g ⟨hgM, ?_⟩⟩
    exact deleteEdges_inc.2 ⟨hginc, (hsub hgM).2⟩

/-- Tutte's condition for `G` minus at most two edges: no set of vertices of the underlying simple
graph of `G.deleteEdges F` violates Tutte's condition. The counting is in
`Graph.ncard_le_of_odd_disjoint_family`; here the odd components of the simple graph are turned
into disjoint vertex sets of `G`. -/
theorem not_isTutteViolator_deleteEdges (hE : E(G).Finite) (hV : V(G).Finite)
    (hC : ∀ v ∈ V(G), G.degree v = 3) (hcut : ∀ T ⊆ V(G), (G.edgeBoundary T).ncard ≠ 1)
    {F : Set β} (hFE : F ⊆ E(G)) (hF2 : F.ncard ≤ 2) (S : Set V(G.deleteEdges F)) :
    ¬ (G.deleteEdges F).toSimpleGraph.IsTutteViolator S := by
  classical
  intro hviol
  have hVH : V(G.deleteEdges F) = V(G) := Set.ext fun x => Iff.rfl
  have hVHf : V(G.deleteEdges F).Finite := by rw [hVH]; exact hV
  have : Finite V(G.deleteEdges F) := hVHf.to_subtype
  -- the component graph of the simple graph of `G.deleteEdges F` minus `S`
  set Kd := (⊤ : (G.deleteEdges F).toSimpleGraph.Subgraph).deleteVerts S with hKd
  set K' := Kd.coe with hK'
  have hnot : ∀ v : Kd.verts, v.1 ∉ S := fun v => v.2.2
  have hadj : ∀ v w : Kd.verts, K'.Adj v w ↔ (G.deleteEdges F).toSimpleGraph.Adj v.1 w.1 :=
    fun v w => ⟨fun h => SimpleGraph.Subgraph.top_adj.1 (SimpleGraph.Subgraph.deleteVerts_adj.1 h).2.2.2.2,
      fun h => SimpleGraph.Subgraph.deleteVerts_adj.2 ⟨v.2.1, hnot v, w.2.1, hnot w,
        SimpleGraph.Subgraph.top_adj.2 h⟩⟩
  -- a component gives the vertex set of `G` it covers
  let val : Kd.verts → α := fun v => v.1.1
  have hval : Function.Injective val := fun a b h => Subtype.ext (Subtype.ext h)
  let T : K'.ConnectedComponent → Set α := fun c => val '' c.supp
  have hTinj : Function.Injective T := fun c c' h =>
    SimpleGraph.ConnectedComponent.supp_injective (Set.image_injective.2 hval h)
  let S' : Set α := (fun s : V(G.deleteEdges F) => s.1) '' S
  let 𝒯 : Set (Set α) := T '' K'.oddComponents
  have h𝒯 : 𝒯.Finite := (Set.toFinite _).image T
  have hS' : S' ⊆ V(G) := by
    rintro x ⟨s, _, rfl⟩
    exact s.2
  have hsubT : ∀ X ∈ 𝒯, X ⊆ V(G) ∧ Disjoint X S' := by
    rintro X ⟨c, _, rfl⟩
    refine ⟨?_, ?_⟩
    · rintro x ⟨v, _, rfl⟩
      exact v.1.2
    · rw [Set.disjoint_left]
      rintro x ⟨v, _, rfl⟩ ⟨s, hs, hsv⟩
      have hvs : v.1 = s := Subtype.ext hsv.symm
      exact hnot v (hvs ▸ hs)
  have hodd : ∀ X ∈ 𝒯, Odd X.ncard := by
    rintro X ⟨c, hc, rfl⟩
    rw [Set.ncard_image_of_injective _ hval]
    exact hc
  have hdisj : ∀ X ∈ 𝒯, ∀ X' ∈ 𝒯, X ≠ X' → Disjoint X X' := by
    rintro X ⟨c, _, rfl⟩ X' ⟨c', _, rfl⟩ hne
    have hcc : c ≠ c' := fun h => hne (h ▸ rfl)
    rw [Set.disjoint_image_iff hval]
    exact SimpleGraph.pairwise_disjoint_supp_connectedComponent K' hcc
  have hcl : ∀ X ∈ 𝒯, ∀ x ∈ E(G), x ∉ F → ∀ a ∈ X, ∀ b, G.IsLink x a b →
      b ∈ X ∨ b ∈ S' := by
    rintro X ⟨c, _, rfl⟩ x hxE hxF a ⟨v, hv, rfl⟩ b hl
    by_cases hbS : b ∈ S'
    · exact Or.inr hbS
    left
    by_cases hab : v.1.1 = b
    · rw [← hab]
      exact Set.mem_image_of_mem val hv
    have hbH : b ∈ V(G.deleteEdges F) := hl.right_mem
    have hwS : (⟨b, hbH⟩ : V(G.deleteEdges F)) ∉ S := fun h => hbS ⟨_, h, rfl⟩
    have hwV : (⟨b, hbH⟩ : V(G.deleteEdges F)) ∈ Kd.verts := by
      rw [hKd, SimpleGraph.Subgraph.deleteVerts_verts]
      exact ⟨Set.mem_univ _, hwS⟩
    let w : Kd.verts := ⟨⟨b, hbH⟩, hwV⟩
    have hadjVW : K'.Adj v w := by
      rw [hadj]
      refine ⟨fun h : v.1 = w.1 => hab (congrArg (fun z : V(G.deleteEdges F) => z.1) h), x, ?_⟩
      rw [deleteEdges_isLink]
      exact ⟨hl, hxF⟩
    have hmem : w ∈ c.supp := (SimpleGraph.ConnectedComponent.mem_supp_congr_adj c hadjVW).1 hv
    exact Set.mem_image_of_mem val hmem
  -- the Tutte violator gives more odd components than vertices of `S`
  have hcount := ncard_le_of_odd_disjoint_family hE hV hC hcut hFE hF2 hS' h𝒯 hsubT hodd hdisj hcl
  have hTcard : 𝒯.ncard = K'.oddComponents.ncard := Set.ncard_image_of_injective _ hTinj
  have hS'card : S'.ncard = S.ncard := Set.ncard_image_of_injective _ Subtype.val_injective
  have hle : K'.oddComponents.ncard ≤ S.ncard + 1 := by omega
  have hgt : S.ncard < K'.oddComponents.ncard := hviol
  -- parity: the odd components and the vertices outside `S` have the same parity
  have hKdverts : Kd.verts = Sᶜ := by
    rw [hKd, SimpleGraph.Subgraph.deleteVerts_verts]
    ext x
    simp
  have hpar := SimpleGraph.odd_ncard_oddComponents (G := K')
  have hKc : Nat.card Kd.verts = Sᶜ.ncard := by
    rw [Nat.card_coe_set_eq, hKdverts]
  rw [hKc] at hpar
  have hsum := Set.ncard_add_ncard_compl S
  rw [Nat.card_coe_set_eq] at hsum
  have hEven : V(G).ncard % 2 = 0 := by
    have h := sum_degree_eq_two_mul_ncard_edgeSet G hV hE
    have hdeg : ∑ x ∈ hV.toFinset, G.degree x = hV.toFinset.card * 3 := by
      rw [Finset.sum_congr rfl (fun x hx => hC x ((Set.Finite.mem_toFinset hV).1 hx)),
        Finset.sum_const, smul_eq_mul]
    rw [hdeg, ← Set.ncard_eq_toFinset_card V(G) hV] at h
    omega
  have hVc : V(G.deleteEdges F).ncard = V(G).ncard := by rw [hVH]
  simp only [Nat.odd_iff] at hpar
  by_cases h : K'.oddComponents.ncard % 2 = 1
  · have h2 := hpar.1 h
    omega
  · have h2 : Sᶜ.ncard % 2 ≠ 1 := fun h3 => h (hpar.2 h3)
    omega

/-- A bridgeless multigraph has no vertex set with exactly one boundary edge: the single edge of
such a cut would be a bridge. -/
theorem noCutOne_of_isBridgeless (hb : G.IsBridgeless) :
    ∀ T ⊆ V(G), (G.edgeBoundary T).ncard ≠ 1 := by
  intro T hT h1
  obtain ⟨x, p, hp, q, hq, hl⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (G.edgeBoundary T).ncard ≠ 0)
  have h2 := hb T hT ⟨p, hp⟩ ⟨q, hl.right_mem, hq⟩
  omega

/-- **Schönberger's theorem** for finite multigraphs without bridges (no vertex set has exactly one
boundary edge): every edge of a finite cubic such multigraph lies in a perfect matching. Connectivity
is not assumed, so the statement covers disconnected graphs (each component is treated together). -/
theorem schoenberger_of_no_cut_one (hE : E(G).Finite) (hV : V(G).Finite)
    (hC : ∀ v ∈ V(G), G.degree v = 3) (hcut : ∀ T ⊆ V(G), (G.edgeBoundary T).ncard ≠ 1) :
    ∀ e ∈ E(G), ∃ M, G.IsPerfectMatching M ∧ e ∈ M := by
  classical
  intro e he
  obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet he
  -- the other edges at `a`: at most two, since `a` has degree three
  set F : Set β := {x | G.Inc x a ∧ x ≠ e} with hF
  have hFE : F ⊆ E(G) := fun x hx => (show G.Inc x a ∧ x ≠ e from hx).1.edge_mem
  have hFfin : F.Finite := hE.subset hFE
  have hincfin : {x | G.Inc x a}.Finite := hE.subset (fun x hx => hx.edge_mem)
  have hF2 : F.ncard ≤ 2 := by
    have h1 : (insert e F).ncard = F.ncard + 1 :=
      Set.ncard_insert_of_notMem (fun h => (show G.Inc e a ∧ e ≠ e from h).2 rfl) hFfin
    have h2 : insert e F ⊆ {x | G.Inc x a} := by
      rintro x (rfl | hx)
      · exact hab.inc_left
      · exact (show G.Inc x a ∧ x ≠ e from hx).1
    have h3 := Set.ncard_le_ncard h2 hincfin
    have h4 := ncard_inc_add_ncard_isLoopAt_eq_degree G a
    rw [hC a hab.left_mem] at h4
    omega
  have hHtut := not_isTutteViolator_deleteEdges hE hV hC hcut hFE hF2
  have : Finite V(G.deleteEdges F) := (show V(G.deleteEdges F).Finite from hV).to_subtype
  obtain ⟨M, hM⟩ := (Graph.tutte (G := G.deleteEdges F)).2 hHtut
  refine ⟨M, isPerfectMatching_of_deleteEdges hM, ?_⟩
  obtain ⟨f, ⟨hfM, hfinc⟩, -⟩ := hM.2.2 a (show a ∈ V(G.deleteEdges F) from hab.left_mem)
  obtain ⟨hfG, hfF⟩ := deleteEdges_inc.1 hfinc
  by_cases hfe : f = e
  · exact hfe ▸ hfM
  · exact (hfF (show G.Inc f a ∧ f ≠ e from ⟨hfG, hfe⟩)).elim

/-- **Schönberger's theorem.** Every edge of a finite bridgeless cubic multigraph lies in a perfect
matching. Loops need no separate hypothesis: a loop at a vertex of degree three would leave a
single boundary edge, which bridgelessness forbids, and the conclusion excludes loops anyway. -/
theorem schoenberger (hE : E(G).Finite) (hV : V(G).Finite)
    (hC : ∀ v ∈ V(G), G.degree v = 3) (hb : G.IsBridgeless) :
    ∀ e ∈ E(G), ∃ M, G.IsPerfectMatching M ∧ e ∈ M :=
  schoenberger_of_no_cut_one hE hV hC (noCutOne_of_isBridgeless hb)

end Graph
