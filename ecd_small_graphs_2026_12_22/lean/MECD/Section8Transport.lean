module

public import Cubic.Multigraph.EmbeddingBoundary
public import Cubic.Multigraph.CyclicCut
public import MECD.Section8Lift

@[expose] public section

/-! The gadgets used at different seed vertices can have different orders. We realize
each on an initial segment of the same ambient vertex type, preserving the actual vertex
and edge sets up to bijection. -/

namespace MECD.Section8

open Graph

/-- The ambient graph obtained by placing a finite simple graph on the first `n` naturals. -/
private def natCopy {n : ℕ} (K : SimpleGraph (Fin n)) : Graph ℕ (Sym2 ℕ) :=
  (Graph.ofSimpleGraph (K.map Fin.valEmbedding)).induce (Set.range (Fin.val : Fin n → ℕ))

private theorem natCopy_mapLink {n : ℕ} (K : SimpleGraph (Fin n)) (e : Sym2 (Fin n))
    (x y : Fin n) :
    (natCopy K).IsLink (Sym2.map Fin.val e) x.val y.val ↔
      (Graph.ofSimpleGraph K).IsLink e x y := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [natCopy, Graph.induce_isLink, Sym2.map_mk,
      Graph.ofSimpleGraph_isLink_iff, SimpleGraph.mem_edgeSet]
    rw [show (K.map Fin.valEmbedding).Adj a.val b.val ↔ K.Adj a b from
      SimpleGraph.map_adj_apply (f := Fin.valEmbedding) (a := a) (b := b)]
    simp [Fin.val_inj]

private theorem natCopy_edgeSet {n : ℕ} (K : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :
    e ∈ (Graph.ofSimpleGraph K).edgeSet ↔ Sym2.map Fin.val e ∈ (natCopy K).edgeSet := by
  constructor
  · intro he
    obtain ⟨x, y, hxy⟩ := (Graph.ofSimpleGraph K).exists_isLink_of_mem_edgeSet he
    exact (natCopy_mapLink K e x y).mpr hxy |>.edge_mem
  · intro he
    obtain ⟨_, _, h⟩ := (natCopy K).exists_isLink_of_mem_edgeSet he
    obtain ⟨u, hu⟩ := h.left_mem
    obtain ⟨v, hv⟩ := h.right_mem
    rw [← hu, ← hv] at h
    exact ((natCopy_mapLink K e u v).mp h).edge_mem

private noncomputable def finToNatEmbedding {n : ℕ} (K : SimpleGraph (Fin n)) :
    (Graph.ofSimpleGraph K).Embedding (natCopy K) where
  vertexMap := Fin.val
  edgeMap := Sym2.map Fin.val
  vertexMap_injective := Fin.val_injective
  edgeMap_injective := Sym2.map.injective Fin.val_injective
  vertex_mem := by intro x hx; exact ⟨x, rfl⟩
  edge_mem_iff := natCopy_edgeSet K
  isLink_iff := fun e x y => (natCopy_mapLink K e x y).symm

private theorem finToNat_vertex_surj {n : ℕ} (K : SimpleGraph (Fin n)) :
    ∀ x ∈ V(natCopy K), ∃ y ∈ V(Graph.ofSimpleGraph K),
      (finToNatEmbedding K).vertexMap y = x := by
  intro x hx
  obtain ⟨y, rfl⟩ := hx
  exact ⟨y, by simp, rfl⟩

private theorem finToNat_edge_surj {n : ℕ} (K : SimpleGraph (Fin n)) :
    ∀ e ∈ E(natCopy K), ∃ e₀,
      (finToNatEmbedding K).edgeMap e₀ = e := by
  intro e he
  have hb : (natCopy K).edgeSet ⊆ (Graph.ofSimpleGraph (K.map Fin.valEmbedding)).edgeSet :=
    (Graph.induce_le (G := Graph.ofSimpleGraph (K.map Fin.valEmbedding)) (X := Set.range Fin.val)
      (by intro x hx; simp)).edgeSet_mono
  have hm : e ∈ (K.map Fin.valEmbedding).edgeSet := by simpa [natCopy] using hb he
  rw [SimpleGraph.edgeSet_map] at hm
  obtain ⟨e₀, he₀, heq⟩ := hm
  exact ⟨e₀, heq⟩

private noncomputable def natCopy_simpleIso {n : ℕ} (K : SimpleGraph (Fin n)) :
    (Graph.ofSimpleGraph K).toSimpleGraph ≃g (natCopy K).toSimpleGraph :=
  (finToNatEmbedding K).toSimpleIso (finToNat_vertex_surj K) (finToNat_edge_surj K)

private theorem natCopy_simple {n : ℕ} (K : SimpleGraph (Fin n)) : (natCopy K).Simple :=
  Graph.Simple.anti (Graph.induce_le (G := Graph.ofSimpleGraph (K.map Fin.valEmbedding))
    (X := Set.range Fin.val) (by intro y _; exact Set.mem_univ _))

private theorem natCopy_degree {n : ℕ} (K : SimpleGraph (Fin n)) (x : Fin n) :
    (natCopy K).degree x.val = (Graph.ofSimpleGraph K).degree x := by
  classical
  let G := Graph.ofSimpleGraph K
  let H := natCopy K
  have : H.Simple := natCopy_simple K
  have : Finite H.vertexSet := (Set.finite_range Fin.val).to_subtype
  let _ : Fintype H.vertexSet := Fintype.ofFinite _
  have hdegH : H.degree x.val = H.toSimpleGraph.degree ⟨x.val, ⟨x, rfl⟩⟩ :=
    Graph.degree_eq_toSimpleGraph_degree H ⟨x.val, ⟨x, rfl⟩⟩
  have hdegG : G.degree x = G.toSimpleGraph.degree ⟨x, Set.mem_univ _⟩ :=
    Graph.degree_eq_toSimpleGraph_degree G ⟨x, Set.mem_univ _⟩
  have hroot : (natCopy_simpleIso K) ⟨x, Set.mem_univ _⟩ = ⟨x.val, ⟨x, rfl⟩⟩ := by
    apply Subtype.ext
    rfl
  have hiso : H.toSimpleGraph.degree ((natCopy_simpleIso K) ⟨x, Set.mem_univ _⟩) =
      G.toSimpleGraph.degree ⟨x, Set.mem_univ _⟩ :=
    (natCopy_simpleIso K).degree_eq ⟨x, Set.mem_univ _⟩
  rw [hdegH, hdegG, ← hroot]
  exact hiso

/-- Deleting a vertex still leaves a surjective homomorphism of the simple views. -/
private theorem natCopy_connected_delete {n k r g : ℕ} {K : SimpleGraph (Fin n)} {x s : Fin n}
    (h : GadgetCore (Graph.ofSimpleGraph K) x s k r g) :
    ∀ v ∈ V(natCopy K), ((natCopy K).induce (V(natCopy K) \ {v})).Connected := by
  rintro _ ⟨y, rfl⟩
  let G := (Graph.ofSimpleGraph K).induce (V(Graph.ofSimpleGraph K) \ {y})
  let H := (natCopy K).induce (V(natCopy K) \ {y.val})
  let φ : V(G) → V(H) := fun z =>
    ⟨z.val.val, ⟨z.val, rfl⟩, fun he => z.property.2 (Fin.val_injective he)⟩
  have hf : Function.Surjective φ := by
    rintro ⟨_, ⟨z, rfl⟩, hz⟩
    exact ⟨⟨z, Set.mem_univ _, fun he => hz (congrArg Fin.val he)⟩, rfl⟩
  have hi : Function.Injective φ := fun _ _ he =>
    Subtype.ext (Fin.val_injective (congrArg Subtype.val he))
  let f : G.toSimpleGraph →g H.toSimpleGraph :=
    { toFun := φ
      map_rel' := by
        rintro a b ⟨hne, e, he⟩
        refine ⟨hi.ne hne, Sym2.map Fin.val e, ?_⟩
        rw [Graph.induce_isLink] at he ⊢
        exact ⟨(natCopy_mapLink K e a.val b.val).mpr he.1, (φ a).property, (φ b).property⟩ }
  exact SimpleGraph.Connected.map f hf (h.connected_delete y (Set.mem_univ _))

private theorem natCopy_cut {n k r g : ℕ} {K : SimpleGraph (Fin n)} {x s : Fin n}
    (h : GadgetCore (Graph.ofSimpleGraph K) x s k r g) :
    ∀ A : Set ℕ, ∀ u ∈ V(natCopy K), ∀ v ∈ V(natCopy K),
      u ∈ A → v ∉ A → 2 * (k - r) + 1 ≤ ((natCopy K).edgeBoundary A).ncard := by
  rintro A _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ hu hv
  let f := finToNatEmbedding K
  have hV : ∀ y ∈ V(natCopy K), ∃ x, f.vertexMap x = y := fun _ hy => hy
  have hb := f.ncard_edgeBoundary_image hV (finToNat_edge_surj K) (f.vertexMap ⁻¹' A)
  rw [Set.image_preimage_eq_inter_range] at hb
  change ((natCopy K).edgeBoundary (A ∩ V(natCopy K))).ncard = _ at hb
  rw [Graph.edgeBoundary_inter_vertexSet] at hb
  rw [hb]
  exact h.cut _ u (Set.mem_univ _) v (Set.mem_univ _) hu hv

/-- Transport a gadget on `Fin n` to a finite graph on the common ambient Nat types. -/
theorem gadgetCore_on_nat {n k r g : ℕ} {K : SimpleGraph (Fin n)} {x s : Fin n}
    (h : GadgetCore (Graph.ofSimpleGraph K) x s k r g) :
    ∃ (H : Graph ℕ (Sym2 ℕ)) (a b : ℕ),
      GadgetCore H a b k r g ∧ H.vertexSet.ncard = n := by
  let H := natCopy K
  let f := finToNatEmbedding K
  have hcard : H.vertexSet.ncard = n := by
    change (Set.range (Fin.val : Fin n → ℕ)).ncard = n
    rw [Set.ncard_range_of_injective Fin.val_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hE : E(H).Finite :=
    (Set.finite_range f.edgeMap).subset (fun e he => finToNat_edge_surj K e he)
  refine ⟨H, x.val, s.val, ?_, hcard⟩
  refine { simple := natCopy_simple K
           finite_vertices := Set.finite_range Fin.val
           finite_edges := hE
           three_le := by simpa [hcard] using h.three_le
           root_mem := ⟨x, rfl⟩
           s_mem := ⟨s, rfl⟩
           root_ne_s := fun heq => h.root_ne_s (Fin.val_injective heq)
           degree_root := ?_
           degree_s := ?_
           degree_other := ?_
           girth := lift_girth f (finToNat_vertex_surj K) (finToNat_edge_surj K) h.girth
           far := lift_far f (finToNat_vertex_surj K) (finToNat_edge_surj K) h.far
           connected := (SimpleGraph.Iso.connected_iff (natCopy_simpleIso K)).mp h.connected
           connected_delete := natCopy_connected_delete h
           cut := natCopy_cut h }
  · rw [natCopy_degree K x]
    exact h.degree_root
  · rw [natCopy_degree K s]
    exact h.degree_s
  · rintro _ ⟨w, rfl⟩ hwx hws
    rw [natCopy_degree K w]
    exact h.degree_other w (Set.mem_univ _) (fun he => hwx (congrArg Fin.val he))
      (fun he => hws (congrArg Fin.val he))

end MECD.Section8
