module

public import MECD.External.RGraphs
public import MECD.CubicLineTransfer
public import Cubic.Multigraph.CutParity
public import Cubic.Multigraph.CutIdentity

@[expose] public section

/-! The 2-factor and two matching classes of the Rainbow Lemma, derived from disjoint joins. -/

namespace MECD.CubicLine

open Graph

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

/-! ### Perfect matchings meeting the three-edge cuts -/

/-- A bridgeless cubic multigraph has a perfect matching meeting every 3-edge cut exactly once.
No set of vertices has exactly one boundary edge; `G` may be disconnected. -/
theorem exists_matching_three_cuts [G.Loopless] (hV : V(G).Finite) (hE : E(G).Finite)
    (hC : ∀ v ∈ V(G), G.degree v = 3) (hb : ∀ S ⊆ V(G), (G.edgeBoundary S).ncard ≠ 1) :
    ∃ M, G.IsPerfectMatching M ∧
      ∀ S ⊆ V(G), (G.edgeBoundary S).ncard = 3 → (M ∩ G.edgeBoundary S).ncard = 1 := by
  classical
  have hG : MECD.External.IsRGraph G 3 :=
    { loopless := inferInstance
      finite_vertices := hV
      finite_edges := hE
      degree := hC
      cut := by
        intro S hS hodd
        rw [Nat.odd_iff] at hodd
        have hpar := edgeBoundary_ncard_mod_two_of_cubic G hE (hV.subset hS)
          (fun v hv => hC v (hS hv))
        have hb1 := hb S hS
        omega }
  obtain ⟨p, M, hp, hM, hcount⟩ := MECD.External.edmonds_rGraph G 3 hG
  have hpos : 0 < 3 * p := by omega
  refine ⟨M ⟨0, hpos⟩, hM ⟨0, hpos⟩, ?_⟩
  intro S hS h3
  have hSf : S.Finite := hV.subset hS
  have hBf : (G.edgeBoundary S).Finite := hE.subset (edgeBoundary_subset (G := G) S)
  have hpar := edgeBoundary_ncard_mod_two_of_cubic G hE hSf (fun v hv => hC v (hS hv))
  have hodd : S.ncard % 2 = 1 := by omega
  -- every matching meets the cut in an odd number of edges, hence at least once
  have hge : ∀ i : Fin (3 * p), 1 ≤ (M i ∩ G.edgeBoundary S).ncard := by
    intro i
    have hi := matching_edgeBoundary_ncard_mod_two G hE (hM i) hS hSf
    omega
  -- each edge of the graph lies in exactly `p` of the matchings
  have hpe : ∀ e ∈ E(G), ∑ i : Fin (3 * p), (if e ∈ M i then 1 else 0) = p := by
    intro e he
    have h := ncard_eq_sum_ite (A := {i : Fin (3 * p) | e ∈ M i}) Finset.univ
      (fun i _ => Finset.mem_coe.2 (Finset.mem_univ i))
    rw [hcount e he] at h
    have h2 : ∑ i : Fin (3 * p), (if e ∈ M i then 1 else 0) =
        ∑ i : Fin (3 * p), (if i ∈ {i : Fin (3 * p) | e ∈ M i} then 1 else 0) := by
      simp only [Set.mem_ofPred_eq]
    rw [h2]
    exact h.symm
  -- double counting: the cut has three edges, each matching meets it at least once
  have hsum : ∑ i : Fin (3 * p), (M i ∩ G.edgeBoundary S).ncard = 3 * p := by
    have hT : ∀ i : Fin (3 * p), (M i ∩ G.edgeBoundary S).ncard =
        ∑ e ∈ hBf.toFinset, (if e ∈ M i then 1 else 0) := by
      intro i
      have hsub : M i ∩ G.edgeBoundary S ⊆ ↑hBf.toFinset := fun e he =>
        (Set.Finite.mem_toFinset hBf).2 he.2
      rw [ncard_eq_sum_ite hBf.toFinset hsub]
      refine Finset.sum_congr rfl (fun e he => ?_)
      have heS : e ∈ G.edgeBoundary S := (Set.Finite.mem_toFinset hBf).1 he
      simp [heS]
    have hTsum : ∑ e ∈ hBf.toFinset, ∑ i : Fin (3 * p), (if e ∈ M i then 1 else 0) =
        ∑ _e ∈ hBf.toFinset, p :=
      Finset.sum_congr rfl (fun e he =>
        hpe e (edgeBoundary_subset (G := G) S ((Set.Finite.mem_toFinset hBf).1 he)))
    rw [Finset.sum_congr rfl (fun i _ => hT i), Finset.sum_comm, hTsum, Finset.sum_const,
      smul_eq_mul, ← Set.ncard_eq_toFinset_card _ hBf, h3]
  have hall : ∀ i : Fin (3 * p), (M i ∩ G.edgeBoundary S).ncard = 1 := by
    have hcard : ∑ _i : Fin (3 * p), (1 : ℕ) =
        ∑ i : Fin (3 * p), (M i ∩ G.edgeBoundary S).ncard := by
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    intro i
    exact ((Finset.sum_eq_sum_iff_of_le (f := fun _ => (1 : ℕ))
      (g := fun i => (M i ∩ G.edgeBoundary S).ncard) (fun j _ => hge j)).1 hcard i
        (Finset.mem_univ i)).symm
  exact hall ⟨0, hpos⟩

/-! ### The doubled graph

`doubledEdges G F` has the edges of `G` and, for each edge `e` of `F`, a second copy `inr e`
with the same ends. For `F = E(G) \ M` with `M` a perfect matching of a cubic graph it is
a 5-graph. -/

/-- The graph `G` in which every edge `e` of `F` is repeated as `inr e`, with the same ends. -/
def doubledEdges (G : Graph α β) (F : Set β) : Graph α (β ⊕ β) where
  vertexSet := V(G)
  IsLink e x y := match e with
    | Sum.inl e => G.IsLink e x y
    | Sum.inr e => e ∈ F ∧ G.IsLink e x y
  isLink_symm := by
    intro e _
    refine ⟨fun a b h => ?_⟩
    rcases e with e | e
    · exact isLink_comm.1 h
    · exact ⟨h.1, isLink_comm.1 h.2⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro e x y w z h h'
    rcases e with e | e
    · exact G.eq_or_eq_of_isLink_of_isLink h h'
    · exact G.eq_or_eq_of_isLink_of_isLink h.2 h'.2
  left_mem_of_isLink := by
    intro e x y h
    rcases e with e | e
    · exact h.left_mem
    · exact h.2.left_mem

/-- The `inl` edges of the doubled graph are the edges of `G`. -/
theorem doubledEdges_isLink_inl {F : Set β} {e : β} {x y : α} :
    (doubledEdges G F).IsLink (Sum.inl e) x y ↔ G.IsLink e x y := Iff.rfl

/-- The `inr` edges of the doubled graph are the edges of `F`. -/
theorem doubledEdges_isLink_inr {F : Set β} {e : β} {x y : α} :
    (doubledEdges G F).IsLink (Sum.inr e) x y ↔ e ∈ F ∧ G.IsLink e x y := Iff.rfl

/-- A loopless multigraph has no loops at any vertex, counted as a finite set. -/
theorem ncard_loopAt_eq_zero {γ : Type*} (H : Graph α γ) [H.Loopless] (x : α) :
    {e | H.IsLoopAt e x}.ncard = 0 := by
  have h : {e | H.IsLoopAt e x} = ∅ := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact Graph.not_isLoopAt H e x
  rw [h, Set.ncard_empty]

/-- The doubled graph of a loopless multigraph is loopless. -/
instance doubledEdges_loopless [G.Loopless] (F : Set β) : (doubledEdges G F).Loopless :=
  ⟨fun e x h => by
    rcases e with e | e
    · exact Graph.not_isLoopAt G e x h
    · exact Graph.not_isLoopAt G e x h.2⟩

/-- In a loopless multigraph the number of incident edges is the degree. -/
theorem ncard_incidence_eq_degree [G.Loopless] (x : α) :
    {e | G.Inc e x}.ncard = G.degree x := by
  have h := ncard_inc_add_ncard_isLoopAt_eq_degree G x
  rw [ncard_loopAt_eq_zero G x] at h
  omega

/-- The degree of a vertex in the doubled graph: its degree in `G` plus the edges of `F` at it. -/
theorem degree_doubledEdges [G.Loopless] (hE : E(G).Finite) (F : Set β) (x : α) :
    (doubledEdges G F).degree x = G.degree x + {e | e ∈ F ∧ G.Inc e x}.ncard := by
  have hA : {e | G.Inc e x}.Finite := hE.subset (fun e he => he.edge_mem)
  have hB : {e | e ∈ F ∧ G.Inc e x}.Finite := hE.subset (fun e he => he.2.edge_mem)
  have hinc : {e | (doubledEdges G F).Inc e x} =
      Sum.inl '' {e | G.Inc e x} ∪ Sum.inr '' {e | e ∈ F ∧ G.Inc e x} := by
    ext e
    rcases e with e | e <;> simp [Graph.Inc, doubledEdges_isLink_inl, doubledEdges_isLink_inr]
  have hdisj : Disjoint (Sum.inl '' {e | G.Inc e x}) (Sum.inr '' {e | e ∈ F ∧ G.Inc e x}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, _, rfl⟩ ⟨b, _, h⟩
    cases h
  have h := ncard_inc_add_ncard_isLoopAt_eq_degree (doubledEdges G F) x
  rw [ncard_loopAt_eq_zero (doubledEdges G F) x, hinc,
    Set.ncard_union_eq hdisj (hA.image Sum.inl) (hB.image Sum.inr),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective] at h
  have h2 := ncard_incidence_eq_degree (G := G) x
  omega

/-- The boundary of `S` in the doubled graph: the boundary edges of `G` and their copies in `F`. -/
theorem doubledEdges_edgeBoundary (F : Set β) (S : Set α) :
    (doubledEdges G F).edgeBoundary S =
      Sum.inl '' G.edgeBoundary S ∪ Sum.inr '' (F ∩ G.edgeBoundary S) := by
  ext e
  rcases e with e | e
  · constructor
    · rintro ⟨x, hx, y, hy, hl⟩
      exact Set.mem_union_left _ ⟨e, ⟨x, hx, y, hy, hl⟩, rfl⟩
    · rintro (⟨a, ⟨x, hx, y, hy, hl⟩, h⟩ | ⟨a, _, h⟩)
      · cases h
        exact ⟨x, hx, y, hy, hl⟩
      · cases h
  · constructor
    · rintro ⟨x, hx, y, hy, hF, hl⟩
      exact Set.mem_union_right _ ⟨e, ⟨hF, x, hx, y, hy, hl⟩, rfl⟩
    · rintro (⟨a, _, h⟩ | ⟨a, ⟨hF, x, hx, y, hy, hl⟩, h⟩)
      · cases h
      · cases h
        exact ⟨x, hx, y, hy, hF, hl⟩

/-- Counting the boundary of the doubled graph: `|δ'S| = |δS| + |δS \ M|` for `F = E \ M`. -/
theorem ncard_edgeBoundary_doubledEdges (hE : E(G).Finite) (M : Set β) (S : Set α) :
    ((doubledEdges G (E(G) \ M)).edgeBoundary S).ncard =
      (G.edgeBoundary S).ncard + (G.edgeBoundary S \ M).ncard := by
  have hBf : (G.edgeBoundary S).Finite := hE.subset (edgeBoundary_subset (G := G) S)
  have hFB : (E(G) \ M) ∩ G.edgeBoundary S = G.edgeBoundary S \ M := by
    ext e
    constructor
    · rintro ⟨⟨_, hnM⟩, hδ⟩
      exact ⟨hδ, hnM⟩
    · rintro ⟨hδ, hnM⟩
      exact ⟨⟨edgeBoundary_subset (G := G) S hδ, hnM⟩, hδ⟩
  have hdisj : Disjoint (Sum.inl '' G.edgeBoundary S)
      (Sum.inr '' ((E(G) \ M) ∩ G.edgeBoundary S)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, _, rfl⟩ ⟨b, _, h⟩
    cases h
  rw [doubledEdges_edgeBoundary, Set.ncard_union_eq hdisj (hBf.image Sum.inl)
    ((hBf.subset Set.inter_subset_right).image Sum.inr),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective, hFB]

/-- The edge set of the doubled graph is finite when `E(G)` is. -/
theorem edgeSet_doubledEdges_finite (hE : E(G).Finite) (F : Set β) :
    E(doubledEdges G F).Finite := by
  refine ((hE.image Sum.inl).union (hE.image Sum.inr)).subset ?_
  intro x hx
  obtain ⟨a, b, h⟩ := exists_isLink_of_mem_edgeSet hx
  rcases x with e | e
  · exact Set.mem_union_left _ ⟨e, (doubledEdges_isLink_inl.1 h).edge_mem, rfl⟩
  · exact Set.mem_union_right _ ⟨e, (doubledEdges_isLink_inr.1 h).2.edge_mem, rfl⟩

/-- The incident edges of `x` outside a perfect matching `M`: all but the matching edge at `x`. -/
theorem ncard_inc_diff_add_one [G.Loopless] (hE : E(G).Finite) {M : Set β}
    (hM : G.IsPerfectMatching M) {x : α} (hx : x ∈ V(G)) :
    {e | e ∈ E(G) \ M ∧ G.Inc e x}.ncard + 1 = G.degree x := by
  obtain ⟨e0, ⟨he0M, he0inc⟩, huniq⟩ := hM.2.2 x hx
  have hset : {e | e ∈ E(G) \ M ∧ G.Inc e x} = {e | G.Inc e x} \ {e0} := by
    ext e
    constructor
    · rintro ⟨⟨_, hnM⟩, hinc⟩
      exact ⟨hinc, fun h => hnM (by rw [Set.mem_singleton_iff.1 h]; exact he0M)⟩
    · rintro ⟨hinc, hne⟩
      refine ⟨⟨hinc.edge_mem, fun hMe => hne ?_⟩, hinc⟩
      exact Set.mem_singleton_iff.2 (huniq e ⟨hMe, hinc⟩)
  have hA : {e | G.Inc e x}.Finite := hE.subset (fun e he => he.edge_mem)
  rw [hset, ← ncard_incidence_eq_degree (G := G) x]
  exact Set.ncard_sdiff_singleton_add_one he0inc hA

/-- The doubled graph of a cubic multigraph with a perfect matching `M` meeting every 3-edge cut
once is a 5-graph. -/
theorem isRGraph_doubledEdges [G.Loopless] (hV : V(G).Finite) (hE : E(G).Finite)
    (hC : ∀ v ∈ V(G), G.degree v = 3) (hb : ∀ S ⊆ V(G), (G.edgeBoundary S).ncard ≠ 1)
    {M : Set β} (hM : G.IsPerfectMatching M)
    (h3 : ∀ S ⊆ V(G), (G.edgeBoundary S).ncard = 3 → (M ∩ G.edgeBoundary S).ncard = 1) :
    MECD.External.IsRGraph (doubledEdges G (E(G) \ M)) 5 :=
  { loopless := inferInstance
    finite_vertices := hV
    finite_edges := edgeSet_doubledEdges_finite hE _
    degree := by
      intro v hv
      have hvG : v ∈ V(G) := hv
      rw [degree_doubledEdges hE]
      have h2 := ncard_inc_diff_add_one hE hM hvG
      have h4 := hC v hvG
      omega
    cut := by
      intro S hS hodd
      rw [Nat.odd_iff] at hodd
      have hSf : S.Finite := hV.subset hS
      have hBf : (G.edgeBoundary S).Finite := hE.subset (edgeBoundary_subset (G := G) S)
      have hpar := edgeBoundary_ncard_mod_two_of_cubic G hE hSf (fun v hv => hC v (hS hv))
      have hb1 := hb S hS
      have hcard := ncard_edgeBoundary_doubledEdges hE M S
      have hsplit : (M ∩ G.edgeBoundary S).ncard + (G.edgeBoundary S \ M).ncard =
          (G.edgeBoundary S).ncard := by
        rw [Set.inter_comm]
        exact Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _ hBf
      by_cases h3S : (G.edgeBoundary S).ncard = 3
      · have h := h3 S hS h3S
        omega
      · omega }

/-! ### Parity facts -/

/-- For a join `J` of a finite multigraph `H` and a finite vertex set `X`, the join edges
leaving `X` have the parity of `X`. -/
theorem join_edgeBoundary_parity {γ : Type*} {H : Graph α γ} (hE : E(H).Finite) {J : Set γ}
    (hJ : H.IsJoin J) {X : Set α} (hXV : X ⊆ V(H)) (hXf : X.Finite) :
    (J ∩ H.edgeBoundary X).ncard % 2 = X.ncard % 2 := by
  have hJf : J.Finite := hE.subset hJ.1
  have h := sum_selectedDegree_eq_two_mul_inner_add_boundary H hJ.1 hJf hXf
  have hodd : ∀ x ∈ hXf.toFinset, H.selectedDegree J x % 2 = 1 := fun x hx =>
    Nat.odd_iff.1 (hJ.2 x (hXV ((Set.Finite.mem_toFinset hXf).1 hx)))
  have hsum : (∑ x ∈ hXf.toFinset, H.selectedDegree J x) % 2 = hXf.toFinset.card % 2 := by
    rw [Finset.sum_nat_mod, Finset.sum_congr rfl hodd]
    simp
  rw [Set.ncard_eq_toFinset_card X hXf]
  omega

/-- A finite set of vertices of `V(G)`, viewed as a set of `α`. -/
def finSet {G : Graph α β} (S : Finset V(G)) : Set α := Subtype.val '' (S : Set V(G))

theorem mem_finSet {G : Graph α β} (S : Finset V(G)) (v : V(G)) : (v : α) ∈ finSet S ↔ v ∈ S := by
  unfold finSet
  exact Subtype.val_injective.mem_set_image

theorem finSet_ncard {G : Graph α β} (S : Finset V(G)) : (finSet S).ncard = S.card := by
  unfold finSet
  rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

theorem finSet_subset {G : Graph α β} (S : Finset V(G)) : finSet S ⊆ V(G) := by
  rintro _ ⟨v, _, rfl⟩
  exact v.2

theorem finSet_finite {G : Graph α β} (S : Finset V(G)) : (finSet S).Finite :=
  (Finset.finite_toSet S).image Subtype.val

/-- For a join `J` of the doubled graph and a finite union `S` of vertices,
`|J ∩ δ'S| ≡ |S| (mod 2)`. -/
theorem join_boundary_parity {M : Set β} {J : Set (β ⊕ β)} (hE : E(G).Finite)
    (hJ : (doubledEdges G (E(G) \ M)).IsJoin J) (S : Finset V(G)) :
    (J ∩ (doubledEdges G (E(G) \ M)).edgeBoundary (finSet S)).ncard % 2 = S.card % 2 := by
  have h := join_edgeBoundary_parity (edgeSet_doubledEdges_finite hE _) hJ (finSet_subset S)
    (finSet_finite S)
  rwa [finSet_ncard] at h

/-! ### Matchings, arcs and the set `W` -/

/-- The matching edge at a vertex is the only matching edge at it. -/
theorem eq_m_of_mem_inc {M : Set β} {R : Rot V(G)} {a m : V(G) → β} (hM : G.IsPerfectMatching M)
    (hR : Represents G M R a m) (v : V(G)) {e : β} (he : e ∈ M) (hinc : G.Inc e v) : e = m v :=
  (hM.2.2 (v : α) v.2).unique ⟨he, hinc⟩ ⟨hR.m_mem v, (hR.m_link v).inc_left⟩

/-- The matching edge at `p v` is the matching edge at `v`. -/
theorem m_p_eq {M : Set β} {R : Rot V(G)} {a m : V(G) → β} (hM : G.IsPerfectMatching M)
    (hR : Represents G M R a m) (v : V(G)) : m (R.p v) = m v :=
  (eq_m_of_mem_inc hM hR (R.p v) (hR.m_mem v) (hR.m_link v).inc_right).symm

/-- A matching edge leaving `X` is the edge `m v` at a vertex `v` of `X` whose partner `p v` lies
outside `X`. -/
theorem exists_m_of_mem_boundary {M : Set β} {R : Rot V(G)} {a m : V(G) → β}
    (hM : G.IsPerfectMatching M) (hR : Represents G M R a m) {X : Set α} {e : β} (he : e ∈ M)
    (hδ : e ∈ G.edgeBoundary X) :
    ∃ v : V(G), (v : α) ∈ X ∧ ((R.p v : V(G)) : α) ∉ X ∧ e = m v := by
  obtain ⟨x, hx, y, hy, hl⟩ := hδ
  have hxV : x ∈ V(G) := hl.left_mem
  have hem : e = m ⟨x, hxV⟩ := eq_m_of_mem_inc hM hR ⟨x, hxV⟩ he hl.inc_left
  refine ⟨⟨x, hxV⟩, hx, ?_, hem⟩
  have hyp : y = ((R.p ⟨x, hxV⟩ : V(G)) : α) := by
    rw [hem] at hl
    exact hl.right_unique (hR.m_link ⟨x, hxV⟩)
  rw [← hyp]
  exact hy

/-- No edge of `F = E \ M` leaves a union `finSet S` of cycles of the 2-factor. -/
theorem not_mem_boundary_of_inv {M : Set β} {R : Rot V(G)} {a m : V(G) → β}
    (hR : Represents G M R a m) {S : Finset V(G)} (hS : R.Inv S) {e : β}
    (he : e ∈ E(G) \ M) : e ∉ G.edgeBoundary (finSet S) := by
  have hr : e ∈ Set.range a := by
    rw [hR.a_range]
    exact he
  obtain ⟨v, rfl⟩ := hr
  rintro ⟨x, hx, y, hy, hl⟩
  rcases (hR.a_link v).eq_and_eq_or_eq_and_eq hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1
    subst h2
    exact hy ((mem_finSet S (R.σ v)).2 ((hS v).1 ((mem_finSet S v).1 hx)))
  · subst h1
    subst h2
    exact hy ((mem_finSet S v).2 ((hS v).2 ((mem_finSet S (R.σ v)).1 hx)))

/-- Under `R.Inv S`, every boundary edge of `finSet S` in the doubled graph is `inl (m v)` for a
vertex `v` of `S` whose partner `p v` lies outside `S`. -/
theorem inl_m_of_mem_boundary {M : Set β} {R : Rot V(G)} {a m : V(G) → β}
    (hM : G.IsPerfectMatching M) (hR : Represents G M R a m) {S : Finset V(G)} (hS : R.Inv S)
    {x : β ⊕ β} (hx : x ∈ (doubledEdges G (E(G) \ M)).edgeBoundary (finSet S)) :
    ∃ v : V(G), x = Sum.inl (m v) ∧ v ∈ S ∧ R.p v ∉ S := by
  rw [doubledEdges_edgeBoundary] at hx
  rcases hx with ⟨e, he, rfl⟩ | ⟨e, ⟨hF, hδ⟩, rfl⟩
  · have heE : e ∈ E(G) := edgeBoundary_subset (G := G) _ he
    have heM : e ∈ M := by
      by_contra hnM
      have hF : e ∈ E(G) \ M := ⟨heE, hnM⟩
      exact not_mem_boundary_of_inv hR hS hF he
    obtain ⟨v, hvX, hpvX, rfl⟩ := exists_m_of_mem_boundary hM hR heM he
    exact ⟨v, rfl, (mem_finSet S v).1 hvX, fun h => hpvX ((mem_finSet S (R.p v)).2 h)⟩
  · exact absurd hδ (not_mem_boundary_of_inv hR hS hF)

/-- A finite set closed under a fixed-point-free involution has even size. -/
theorem card_even_of_fixedPointFree {ι : Type*} [DecidableEq ι] (f : ι → ι)
    (hff : ∀ x, f (f x) = x) (hne : ∀ x, f x ≠ x) :
    ∀ T : Finset ι, (∀ x ∈ T, f x ∈ T) → T.card % 2 = 0 := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    intro hT
    rcases Finset.eq_empty_or_nonempty T with rfl | ⟨x, hx⟩
    · simp
    · have hfx : f x ∈ T.erase x := Finset.mem_erase.2 ⟨hne x, hT x hx⟩
      have hsub : (T.erase x).erase (f x) ⊂ T :=
        (Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset hx)
      have hclosed : ∀ y ∈ (T.erase x).erase (f x), f y ∈ (T.erase x).erase (f x) := by
        intro y hy
        simp only [Finset.mem_erase] at hy ⊢
        obtain ⟨hyfx, hyx, hyT⟩ := hy
        refine ⟨fun h => hyx ?_, fun h => hyfx ?_, hT y hyT⟩
        · have h' : f (f y) = f (f x) := by rw [h]
          rw [hff, hff] at h'
          exact h'
        · have h' : f (f y) = f x := by rw [h]
          rw [hff] at h'
          exact h'
      have hcard1 := Finset.card_erase_of_mem hx
      have hcard2 := Finset.card_erase_of_mem hfx
      have hpos1 := Finset.card_pos.2 ⟨x, hx⟩
      have hpos2 := Finset.card_pos.2 ⟨f x, hfx⟩
      have := ih _ hsub hclosed
      omega

/-- The matching edges in a join leaving a union of cycles count the boundary of the join. -/
theorem card_out_parity [DecidableEq V(G)] {M : Set β} {R : Rot V(G)} {a m : V(G) → β}
    (hM : G.IsPerfectMatching M) (hR : Represents G M R a m) (hE : E(G).Finite)
    {J : Set (β ⊕ β)} (hJ : (doubledEdges G (E(G) \ M)).IsJoin J)
    (W : Finset V(G)) (hW : ∀ v, v ∈ W ↔ Sum.inl (m v) ∈ J)
    {S : Finset V(G)} (hS : R.Inv S) :
    ((S ∩ W).filter (fun v => R.p v ∉ S)).card % 2 = S.card % 2 := by
  classical
  set Out : Finset V(G) := (S ∩ W).filter (fun v => R.p v ∉ S) with hOut
  have hmem : ∀ v, v ∈ Out ↔ (v ∈ S ∧ v ∈ W) ∧ R.p v ∉ S := by
    intro v
    rw [hOut, Finset.mem_filter, Finset.mem_inter]
  have hinj : Set.InjOn (fun v => (Sum.inl (m v) : β ⊕ β)) (Out : Set V(G)) := by
    intro v hv w hw hvw
    have hvw' : Sum.inl (m v) = Sum.inl (m w) := hvw
    have hm : m v = m w := Sum.inl.inj hvw'
    have hv' := (hmem v).1 hv
    have hw' := (hmem w).1 hw
    have hl : G.IsLink (m v) (w : α) (R.p w : α) := by
      rw [hm]
      exact hR.m_link w
    rcases (hR.m_link v).left_eq_or_eq hl with h1 | h1
    · exact Subtype.ext h1
    · exfalso
      have h2 : v = R.p w := Subtype.ext h1
      apply hw'.2
      rw [← h2]
      exact hv'.1.1
  have hcard : Out.card = (Out.image (fun v => (Sum.inl (m v) : β ⊕ β))).card :=
    (Finset.card_image_of_injOn hinj).symm
  have hsetEq : ((Out.image (fun v => (Sum.inl (m v) : β ⊕ β)) : Finset (β ⊕ β)) : Set (β ⊕ β)) =
      J ∩ (doubledEdges G (E(G) \ M)).edgeBoundary (finSet S) := by
    ext x
    rw [Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨⟨hvS, hvW⟩, hpv⟩ := (hmem v).1 hv
      have hmB : Sum.inl (m v) ∈ (doubledEdges G (E(G) \ M)).edgeBoundary (finSet S) := by
        rw [doubledEdges_edgeBoundary]
        exact Set.mem_union_left _ ⟨m v, ⟨(v : α), (mem_finSet S v).2 hvS, (R.p v : α),
          fun h => hpv ((mem_finSet S (R.p v)).1 h), hR.m_link v⟩, rfl⟩
      exact ⟨(hW v).1 hvW, hmB⟩
    · rintro ⟨h1, hδ⟩
      obtain ⟨v, rfl, hvS, hpv⟩ := inl_m_of_mem_boundary hM hR hS hδ
      exact ⟨v, (hmem v).2 ⟨⟨hvS, (hW v).2 h1⟩, hpv⟩, rfl⟩
  rw [hcard, ← Set.ncard_coe_finset, hsetEq]
  exact join_boundary_parity hE hJ S

/-- The vertices of `S ∩ W` whose partner lies in `S` are paired up by `p`, so their number is
even. -/
theorem card_in_even [DecidableEq V(G)] {R : Rot V(G)} (W : Finset V(G))
    (hclosed : ∀ v ∈ W, R.p v ∈ W) (S : Finset V(G)) :
    ((S ∩ W).filter (fun v => R.p v ∈ S)).card % 2 = 0 := by
  refine card_even_of_fixedPointFree (fun v => R.p v) (fun v => R.p_p v)
    (fun v => R.p_ne v) _ ?_
  intro x hx
  obtain ⟨hxSW, hpx⟩ := Finset.mem_filter.1 hx
  obtain ⟨hxS, _⟩ := Finset.mem_inter.1 hxSW
  have h2 : R.p (R.p x) = x := R.p_p x
  have hpp : R.p (R.p x) ∈ S := by
    rw [h2]
    exact hxS
  have hpxW : R.p x ∈ S ∩ W := Finset.mem_inter.2 ⟨hpx, hclosed x (Finset.mem_inter.1 hxSW).2⟩
  exact Finset.mem_filter.2 ⟨hpxW, hpp⟩

/-- The matching edges of one join form a class of the required parity. -/
theorem rainbowClass_of_join [DecidableEq V(G)] {M : Set β} {R : Rot V(G)} {a m : V(G) → β}
    (hM : G.IsPerfectMatching M) (hR : Represents G M R a m) (hE : E(G).Finite)
    {J : Set (β ⊕ β)} (hJ : (doubledEdges G (E(G) \ M)).IsJoin J)
    (W : Finset V(G)) (hW : ∀ v, v ∈ W ↔ Sum.inl (m v) ∈ J) : R.RainbowClass W := by
  have hclosed : ∀ v ∈ W, R.p v ∈ W := fun v hv =>
    (hW (R.p v)).2 (by rw [m_p_eq hM hR]; exact (hW v).1 hv)
  refine ⟨hclosed, fun S hS => Nat.even_iff.2 ?_⟩
  have h1 := card_in_even W hclosed S
  have h2 := card_out_parity hM hR hE hJ W hW hS
  have hsplit : ((S ∩ W).filter (fun v => R.p v ∈ S)).card +
      ((S ∩ W).filter (fun v => R.p v ∉ S)).card = (S ∩ W).card :=
    Finset.card_filter_add_card_filter_not _
  omega

/-- Doubling the edges of the 2-factor gives a 5-graph. Its disjoint joins give X and Y. -/
theorem exists_rainbow [G.Loopless] [Fintype V(G)] [DecidableEq V(G)] (hE : E(G).Finite)
    (hC : ∀ v ∈ V(G), G.degree v = 3) (hb : ∀ S ⊆ V(G), (G.edgeBoundary S).ncard ≠ 1)
    {M : Set β} (hM : G.IsPerfectMatching M)
    (h3 : ∀ S ⊆ V(G), (G.edgeBoundary S).ncard = 3 → (M ∩ G.edgeBoundary S).ncard = 1)
    {R : Rot V(G)} {a m : V(G) → β} (hR : Represents G M R a m) :
    ∃ X Y, R.Rainbow X Y := by
  classical
  have hV : V(G).Finite := Set.toFinite _
  obtain ⟨J₁, J₂, hJ₁, hJ₂, hdisj⟩ :=
    MECD.External.rizzi_disjoint_joins _ 5 (by norm_num)
      (isRGraph_doubledEdges hV hE hC hb hM h3)
  let ends := fun J : Set (β ⊕ β) => Finset.univ.filter fun v => Sum.inl (m v) ∈ J
  have he : ∀ J v, v ∈ ends J ↔ Sum.inl (m v) ∈ J := by simp [ends]
  exact ⟨ends J₁, ends J₂, rainbowClass_of_join hM hR hE hJ₁ _ (he J₁),
    rainbowClass_of_join hM hR hE hJ₂ _ (he J₂), Finset.disjoint_left.mpr fun v h1 h2 =>
      Set.disjoint_left.mp hdisj ((he J₁ v).mp h1) ((he J₂ v).mp h2)⟩

end MECD.CubicLine
