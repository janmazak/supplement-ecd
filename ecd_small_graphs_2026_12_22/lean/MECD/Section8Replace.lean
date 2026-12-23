module

public import MECD.Section8Defs

@[expose] public section

/-! Basic facts on the graph obtained by replacing marked vertices by gadgets. -/

namespace MECD.Section8.Gadgets

open Graph

variable {α β W F : Type*} {H : Graph α β} (R : Gadgets H W F)

/-- Membership in the fibre over `x`. -/
private theorem mem_fibre_iff {x : α} {p : α × W} :
    p ∈ R.fibre x ↔ p.1 = x ∧ p.2 ∈ V(R.K x) := Iff.rfl

/-- The fibre over `x` is the image of the vertex set of the gadget at `x`. -/
private theorem fibre_eq_image (x : α) : R.fibre x = (fun w => (x, w)) '' V(R.K x) := by
  ext p
  constructor
  · intro hp
    obtain ⟨h1, h2⟩ := R.mem_fibre_iff.1 hp
    exact ⟨p.2, h2, Prod.ext h1.symm rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact R.mem_fibre_iff.2 ⟨rfl, hw⟩

/-- A fibre is finite when the gadget at its vertex is. -/
private theorem fibre_finite {x : α} (hK : V(R.K x).Finite) : (R.fibre x).Finite := by
  rw [R.fibre_eq_image x]
  exact hK.image _

/-- The vertex set of the replaced graph is the union of the fibres over `V(H)`. -/
private theorem vertexSet_eq_biUnion_fibre : V(R.graph) = ⋃ x ∈ V(H), R.fibre x := by
  ext p
  constructor
  · intro hp
    obtain ⟨h1, h2⟩ := R.mem_vertexSet.1 hp
    exact Set.mem_iUnion₂.2 ⟨p.1, h1, R.mem_fibre_iff.2 ⟨rfl, h2⟩⟩
  · intro hp
    obtain ⟨x, hx, hpx⟩ := Set.mem_iUnion₂.1 hp
    obtain ⟨h1, h2⟩ := R.mem_fibre_iff.1 hpx
    exact R.mem_vertexSet.2 ⟨by rw [h1]; exact hx, by rw [h1]; exact h2⟩

/-- The port of `e` at `x` is the vertex `s x` or the vertex `root x`. -/
private theorem port_eq_s_or_root (x : α) (e : β) :
    R.port x e = R.s x ∨ R.port x e = R.root x := by
  by_cases h : R.mark x = e <;> simp [Gadgets.port, h]

/-- The port of `e` at `x` is `s x` exactly when `e` is the marked edge at `x`. -/
private theorem port_eq_s_iff {x : α} (hx : x ∈ V(H)) (e : β) :
    R.port x e = R.s x ↔ R.mark x = e := by
  by_cases h : R.mark x = e
  · simp [Gadgets.port, h]
  · simp [Gadgets.port, h, R.root_ne_s x hx]

/-- The port of `e` at `x` is `root x` exactly when `e` is not the marked edge at `x`. -/
private theorem port_eq_root_iff {x : α} (hx : x ∈ V(H)) (e : β) :
    R.port x e = R.root x ↔ R.mark x ≠ e := by
  by_cases h : R.mark x = e
  · simp [Gadgets.port, h, Ne.symm (R.root_ne_s x hx)]
  · simp [Gadgets.port, h]

/-- Adding the vertices `(x, _)` is injective on the gadget's vertices. -/
private theorem injective_pair (x : α) : Function.Injective (fun w : W => (x, w)) :=
  fun _ _ h => congrArg Prod.snd h

/-- Adding the edges `inr (x, _)` is injective on the gadget's edges. -/
private theorem injective_inr (x : α) :
    Function.Injective (fun f : F => (Sum.inr (x, f) : β ⊕ (α × F))) :=
  fun _ _ h => congrArg Prod.snd (Sum.inr.inj h)

theorem graph_finite_vertices (hV : V(H).Finite) (hK : ∀ x ∈ V(H), V(R.K x).Finite) :
    V(R.graph).Finite := by
  rw [R.vertexSet_eq_biUnion_fibre]
  exact hV.biUnion fun x hx => R.fibre_finite (hK x hx)

theorem graph_finite_edges (hV : V(H).Finite) (hE : E(H).Finite)
    (hK : ∀ x ∈ V(H), E(R.K x).Finite) : E(R.graph).Finite := by
  refine ((hE.image Sum.inl).union (hV.biUnion fun x hx =>
    ((hK x hx).image fun f : F => (Sum.inr (x, f) : β ⊕ (α × F))))).subset ?_
  rintro (e | ⟨x, f⟩) he
  · obtain ⟨p, q, h⟩ := exists_isLink_of_mem_edgeSet he
    exact Or.inl ⟨e, (R.isLink_inl.1 h).1.edge_mem, rfl⟩
  · obtain ⟨p, q, h⟩ := exists_isLink_of_mem_edgeSet he
    obtain ⟨hx, -, -, hl⟩ := R.isLink_inr.1 h
    exact Or.inr (Set.mem_iUnion₂.2 ⟨x, hx, f, hl.edge_mem, rfl⟩)

theorem graph_loopless [H.Loopless] (hK : ∀ x ∈ V(H), (R.K x).Loopless) :
    R.graph.Loopless := by
  refine ⟨fun g p hp => ?_⟩
  obtain ⟨a, i⟩ := p
  rcases g with e | ⟨x, f⟩
  · exact H.not_isLoopAt e a (R.isLink_inl.1 hp).1
  · obtain ⟨hx, -, -, hl⟩ := R.isLink_inr.1 hp
    have := hK x hx
    exact (R.K x).not_isLoopAt f i hl

theorem graph_simple [H.Simple] (hK : ∀ x ∈ V(H), (R.K x).Simple) : R.graph.Simple := by
  have hl : R.graph.Loopless := graph_loopless R (fun x hx => (hK x hx).toLoopless)
  refine { toLoopless := hl, eq_of_isLink := ?_ }
  rintro (e | ⟨x, f⟩) (g | ⟨y, k⟩) ⟨a, i⟩ ⟨b, j⟩ h1 h2
  · exact congrArg Sum.inl ((R.isLink_inl.1 h1).1.eq (R.isLink_inl.1 h2).1)
  · exact absurd ((R.isLink_inr.1 h2).2.1.trans (R.isLink_inr.1 h2).2.2.1.symm)
      (R.isLink_inl.1 h1).1.ne
  · exact absurd ((R.isLink_inr.1 h1).2.1.trans (R.isLink_inr.1 h1).2.2.1.symm)
      (R.isLink_inl.1 h2).1.ne
  · obtain ⟨hx, hax, -, hl⟩ := R.isLink_inr.1 h1
    obtain ⟨-, hay, -, hk⟩ := R.isLink_inr.1 h2
    have hxy : y = x := hay.symm.trans hax
    have : (R.K x).Simple := hK x hx
    rw [hxy] at hk ⊢
    exact congrArg (fun z => (Sum.inr (x, z) : β ⊕ (α × F))) (hl.eq hk)

theorem inl_mem_edgeSet {e : β} : Sum.inl e ∈ E(R.graph) ↔ e ∈ E(H) := by
  constructor
  · intro he
    obtain ⟨p, q, h⟩ := exists_isLink_of_mem_edgeSet he
    exact (R.isLink_inl.1 h).1.edge_mem
  · intro he
    obtain ⟨x, y, h⟩ := exists_isLink_of_mem_edgeSet he
    have hl : R.graph.IsLink (.inl e) (x, R.port x e) (y, R.port y e) :=
      R.isLink_inl.2 ⟨h, rfl, rfl⟩
    exact hl.edge_mem

theorem inc_inl [H.Loopless] {e : β} {x : α} {w : W} :
    R.graph.Inc (.inl e) (x, w) ↔ H.Inc e x ∧ w = R.port x e := by
  constructor
  · rintro ⟨q, h⟩
    obtain ⟨h1, h2, -⟩ := R.isLink_inl.1 h
    exact ⟨h1.inc_left, h2⟩
  · rintro ⟨⟨y, h⟩, hw⟩
    have hl : R.graph.IsLink (.inl e) (x, w) (y, R.port y e) := R.isLink_inl.2 ⟨h, hw, rfl⟩
    exact hl.inc_left

theorem inc_inr {y x : α} {f : F} {w : W} :
    R.graph.Inc (.inr (y, f)) (x, w) ↔ x ∈ V(H) ∧ y = x ∧ (R.K x).Inc f w := by
  constructor
  · rintro ⟨q, h⟩
    obtain ⟨hy, h1, -, h3⟩ := R.isLink_inr.1 h
    obtain rfl : x = y := h1
    exact ⟨hy, rfl, h3.inc_left⟩
  · rintro ⟨hx, hyx, hf⟩
    rw [hyx]
    obtain ⟨z, hz⟩ := hf
    have hl : R.graph.IsLink (.inr (x, f)) (x, w) (x, z) := R.isLink_inr.2 ⟨hx, rfl, rfl, hz⟩
    exact hl.inc_left

/-- The edges at `(x, w)`: gadget edges at `w`, and the edges of `H` at `x` ending at `w`. -/
private theorem incidence_eq [H.Loopless] {x : α} (hx : x ∈ V(H)) (w : W) :
    {g | R.graph.Inc g (x, w)} =
      (fun f => (Sum.inr (x, f) : β ⊕ (α × F))) '' {f | (R.K x).Inc f w} ∪
        Sum.inl '' {e | H.Inc e x ∧ w = R.port x e} := by
  ext g
  rcases g with e | ⟨y, f⟩
  · constructor
    · intro h
      exact Or.inr ⟨e, (R.inc_inl).1 h, rfl⟩
    · rintro (⟨f, -, h⟩ | ⟨e', he', h⟩)
      · exact (Sum.inr_ne_inl h).elim
      · obtain rfl := Sum.inl.inj h
        exact (R.inc_inl).2 he'
  · constructor
    · intro h
      obtain ⟨-, rfl, hf⟩ := (R.inc_inr).1 h
      exact Or.inl ⟨f, hf, rfl⟩
    · rintro (⟨f', hf', h⟩ | ⟨e, -, h⟩)
      · have hxy : x = y := congrArg Prod.fst (Sum.inr.inj h)
        have hff : f' = f := congrArg Prod.snd (Sum.inr.inj h)
        exact (R.inc_inr).2 ⟨hx, hxy.symm, by rw [← hff]; exact hf'⟩
      · exact (Sum.inl_ne_inr h).elim

/-- The two parts of the edges at `(x, w)` are disjoint. -/
private theorem disjoint_incidence (x : α) (w : W) :
    Disjoint ((fun f => (Sum.inr (x, f) : β ⊕ (α × F))) '' {f | (R.K x).Inc f w})
      (Sum.inl '' {e | H.Inc e x ∧ w = R.port x e}) := by
  rw [Set.disjoint_left]
  rintro _ ⟨f, -, rfl⟩ ⟨e, -, h⟩
  exact Sum.inl_ne_inr h

/-- The degree of `(x, w)` is the degree of `w` in its gadget, plus the edges of `H` at `x` that
end at `w`. -/
private theorem degree_formula [H.Loopless] [R.graph.Loopless] {x : α} [(R.K x).Loopless]
    (hE : E(H).Finite) (hKx : E(R.K x).Finite) (hx : x ∈ V(H)) (w : W) :
    R.graph.degree (x, w) =
      (R.K x).degree w + {e : β | H.Inc e x ∧ w = R.port x e}.ncard := by
  have hA : {f : F | (R.K x).Inc f w}.Finite := hKx.subset fun f hf => Graph.Inc.edge_mem hf
  have hB : {e : β | H.Inc e x ∧ w = R.port x e}.Finite :=
    hE.subset fun e he => Graph.Inc.edge_mem he.1
  have hImA := hA.image (fun f => (Sum.inr (x, f) : β ⊕ (α × F)))
  have hImB := hB.image (fun e : β => (Sum.inl e : β ⊕ (α × F)))
  rw [← MECD.ncard_inc_eq_degree (G := R.graph) (x, w), R.incidence_eq hx w,
    Set.ncard_union_eq (R.disjoint_incidence x w) hImA hImB,
    Set.ncard_image_of_injective _ (injective_inr x),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    MECD.ncard_inc_eq_degree (G := R.K x) w]

/-- The vertex `s x` gains the marked edge. -/
theorem degree_s [H.Loopless] (hK : ∀ x ∈ V(H), (R.K x).Loopless) (hE : E(H).Finite)
    (hKE : ∀ x ∈ V(H), E(R.K x).Finite) {x : α} (hx : x ∈ V(H)) :
    R.graph.degree (x, R.s x) = (R.K x).degree (R.s x) + 1 := by
  have := graph_loopless R hK
  have := hK x hx
  have hB : {e : β | H.Inc e x ∧ R.s x = R.port x e} = {R.mark x} := by
    ext e
    constructor
    · rintro ⟨-, h⟩
      exact Set.mem_singleton_iff.2 ((R.port_eq_s_iff hx e).1 h.symm).symm
    · intro h
      rw [Set.mem_singleton_iff] at h
      subst h
      exact ⟨R.mark_inc x hx, ((R.port_eq_s_iff hx _).2 rfl).symm⟩
  rw [degree_formula R hE (hKE x hx) hx (R.s x), hB, Set.ncard_singleton]

/-- The edges of `H` at `x` other than the marked one number `H.degree x - 1`. -/
private theorem ncard_root_part [H.Loopless] (hE : E(H).Finite) {x : α} (hx : x ∈ V(H)) :
    {e : β | H.Inc e x ∧ R.root x = R.port x e}.ncard + 1 = H.degree x := by
  have hsplit : {e : β | H.Inc e x} =
      insert (R.mark x) {e : β | H.Inc e x ∧ R.root x = R.port x e} := by
    ext e
    constructor
    · intro he
      by_cases hm : R.mark x = e
      · exact Set.mem_insert_iff.2 (Or.inl hm.symm)
      · exact Set.mem_insert_iff.2 (Or.inr ⟨he, ((R.port_eq_root_iff hx e).2 hm).symm⟩)
    · intro he
      rcases Set.mem_insert_iff.1 he with rfl | he'
      · exact R.mark_inc x hx
      · exact he'.1
  have hnot : R.mark x ∉ {e : β | H.Inc e x ∧ R.root x = R.port x e} := by
    rintro ⟨-, h⟩
    exact (R.port_eq_root_iff hx _).1 h.symm rfl
  have hfin : {e : β | H.Inc e x ∧ R.root x = R.port x e}.Finite :=
    hE.subset fun e he => Graph.Inc.edge_mem he.1
  rw [← MECD.ncard_inc_eq_degree (G := H) x, hsplit, Set.ncard_insert_of_notMem hnot hfin]

/-- The root keeps all edges of `H` except the marked one. -/
theorem degree_root [H.Loopless] (hK : ∀ x ∈ V(H), (R.K x).Loopless) (hE : E(H).Finite)
    (hKE : ∀ x ∈ V(H), E(R.K x).Finite) {x : α} (hx : x ∈ V(H)) :
    R.graph.degree (x, R.root x) + 1 = (R.K x).degree (R.root x) + H.degree x := by
  have := graph_loopless R hK
  have := hK x hx
  rw [degree_formula R hE (hKE x hx) hx (R.root x)]
  have h := ncard_root_part R hE hx
  omega

/-- A vertex of the gadget other than `root` and `s` keeps its degree in the gadget. -/
theorem degree_other [H.Loopless] (hK : ∀ x ∈ V(H), (R.K x).Loopless) (hE : E(H).Finite)
    (hKE : ∀ x ∈ V(H), E(R.K x).Finite) {x : α} (hx : x ∈ V(H)) {w : W} (hr : w ≠ R.root x)
    (hs : w ≠ R.s x) : R.graph.degree (x, w) = (R.K x).degree w := by
  have := graph_loopless R hK
  have := hK x hx
  have hB : {e : β | H.Inc e x ∧ w = R.port x e} = ∅ := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ h
    rcases port_eq_s_or_root R x e with h' | h'
    · exact hs (h.trans h')
    · exact hr (h.trans h')
  rw [degree_formula R hE (hKE x hx) hx w, hB, Set.ncard_empty, add_zero]

/-- The cut around the gadget at `x` consists of the edges of `H` at `x`. -/
theorem mem_edgeBoundary_fibre [H.Loopless] {x : α} (hx : x ∈ V(H)) {g : β ⊕ (α × F)} :
    g ∈ R.graph.edgeBoundary (R.fibre x) ↔ ∃ e, g = .inl e ∧ H.Inc e x := by
  constructor
  · rintro ⟨u, hu, v, hv, hl⟩
    have hux : u.1 = x := (R.mem_fibre_iff.1 hu).1
    rcases g with e | ⟨y, f⟩
    · obtain ⟨h1, -, -⟩ := R.isLink_inl.1 hl
      refine ⟨e, rfl, ?_⟩
      rw [← hux]
      exact h1.inc_left
    · obtain ⟨-, h1, h2, h3⟩ := R.isLink_inr.1 hl
      have hyx : y = x := h1.symm.trans hux
      exact (hv (R.mem_fibre_iff.2 ⟨h2.trans hyx, by rw [hyx] at h3; exact h3.right_mem⟩)).elim
  · rintro ⟨e, rfl, he⟩
    obtain ⟨y, hy⟩ := he
    exact ⟨(x, R.port x e), R.mem_fibre_iff.2 ⟨rfl, R.port_mem hx e⟩, (y, R.port y e),
      fun hvf => hy.ne ((R.mem_fibre_iff.1 hvf).1.symm), R.isLink_inl.2 ⟨hy, rfl, rfl⟩⟩

theorem ncard_edgeBoundary_fibre [H.Loopless] {x : α} (hx : x ∈ V(H)) :
    (R.graph.edgeBoundary (R.fibre x)).ncard = H.degree x := by
  have hset : R.graph.edgeBoundary (R.fibre x) = Sum.inl '' {e | H.Inc e x} := by
    ext g
    rw [R.mem_edgeBoundary_fibre hx]
    constructor
    · rintro ⟨e, rfl, he⟩
      exact ⟨e, he, rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨e, rfl, he⟩
  rw [hset, Set.ncard_image_of_injective _ Sum.inl_injective, MECD.ncard_inc_eq_degree]

/-- Only the edge marked at `x` leaves the gadget from a vertex other than the root. -/
theorem fibre_exceptional [H.Loopless] {x : α} (hx : x ∈ V(H)) (g : β ⊕ (α × F)) (u v : α × W)
    (hl : R.graph.IsLink g u v) (hu : u ∈ R.fibre x) (hv : v ∉ R.fibre x) :
    u ≠ (x, R.root x) ↔ g = .inl (R.mark x) := by
  have hux : u.1 = x := (R.mem_fibre_iff.1 hu).1
  constructor
  · intro hne
    rcases g with e | ⟨y, f⟩
    · obtain ⟨-, h2, -⟩ := R.isLink_inl.1 hl
      rw [hux] at h2
      have hw : u.2 ≠ R.root x := fun h => hne (Prod.ext hux h)
      have hme : R.mark x = e := by
        by_contra hc
        exact hw (h2.trans ((R.port_eq_root_iff hx e).2 hc))
      exact congrArg Sum.inl hme.symm
    · obtain ⟨-, h1, h2, h3⟩ := R.isLink_inr.1 hl
      have hyx : y = x := h1.symm.trans hux
      exact (hv (R.mem_fibre_iff.2 ⟨h2.trans hyx, by rw [hyx] at h3; exact h3.right_mem⟩)).elim
  · intro hg
    subst hg
    obtain ⟨-, h2, -⟩ := R.isLink_inl.1 hl
    intro heq
    have hu2 : u.2 = R.root x := congrArg Prod.snd heq
    have hs : u.2 = R.s x := by
      rw [h2, hux]
      exact (R.port_eq_s_iff hx _).2 rfl
    exact R.root_ne_s x hx (hu2.symm.trans hs)

theorem ncard_innerEdges_fibre [H.Loopless] {x : α} (hx : x ∈ V(H)) :
    (R.graph.innerEdges (R.fibre x)).ncard = E(R.K x).ncard := by
  have hset : R.graph.innerEdges (R.fibre x) =
      (fun f => (Sum.inr (x, f) : β ⊕ (α × F))) '' E(R.K x) := by
    ext g
    rcases g with e | ⟨y, f⟩
    · constructor
      · rintro ⟨u, hu, v, hv, hl⟩
        obtain ⟨h1, -, -⟩ := R.isLink_inl.1 hl
        exact (h1.ne ((R.mem_fibre_iff.1 hu).1.trans (R.mem_fibre_iff.1 hv).1.symm)).elim
      · rintro ⟨f, -, h⟩
        exact (Sum.inr_ne_inl h).elim
    · constructor
      · rintro ⟨u, hu, v, hv, hl⟩
        obtain ⟨-, h1, -, h3⟩ := R.isLink_inr.1 hl
        have hyx : y = x := h1.symm.trans (R.mem_fibre_iff.1 hu).1
        refine ⟨f, ?_, ?_⟩
        · rw [hyx] at h3
          exact h3.edge_mem
        · rw [hyx]
      · rintro ⟨f', hf', h⟩
        have hxy : x = y := congrArg Prod.fst (Sum.inr.inj h)
        have hff : f' = f := congrArg Prod.snd (Sum.inr.inj h)
        obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet hf'
        have hab' : (R.K y).IsLink f a b := by
          rw [← hxy, ← hff]
          exact hab
        exact ⟨(x, a), R.mem_fibre_iff.2 ⟨rfl, hab.left_mem⟩, (x, b),
          R.mem_fibre_iff.2 ⟨rfl, hab.right_mem⟩,
          R.isLink_inr.2 ⟨by rw [← hxy]; exact hx, hxy, hxy, hab'⟩⟩
  rw [hset, Set.ncard_image_of_injective _ (injective_inr x)]

theorem ncard_fibre (x : α) : (R.fibre x).ncard = V(R.K x).ncard := by
  rw [R.fibre_eq_image x]
  exact Set.ncard_image_of_injective _ (injective_pair x)

/-- Over a finite set of vertices of `H`, the fibres are counted by their gadgets. -/
private theorem ncard_biUnion_fibre (T : Finset α) (hT : ∀ x ∈ T, V(R.K x).Finite) :
    (⋃ x ∈ T, R.fibre x).ncard = ∑ x ∈ T, V(R.K x).ncard := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    have hfin : ∀ x ∈ T, V(R.K x).Finite := fun x hx => hT x (Finset.mem_insert_of_mem hx)
    have hfa : (R.fibre a).Finite := R.fibre_finite (hT a (Finset.mem_insert_self a T))
    have hfT : (⋃ x ∈ T, R.fibre x).Finite :=
      Set.Finite.biUnion T.finite_toSet fun x hx => R.fibre_finite (hfin x hx)
    have hdisj : Disjoint (R.fibre a) (⋃ x ∈ T, R.fibre x) := by
      rw [Set.disjoint_left]
      intro p hpa hpT
      obtain ⟨x, hx, hpx⟩ := Set.mem_iUnion₂.1 hpT
      have hxa : x = a := (R.mem_fibre_iff.1 hpx).1.symm.trans (R.mem_fibre_iff.1 hpa).1
      exact ha (by rw [← hxa]; exact hx)
    rw [Finset.set_biUnion_insert, Set.ncard_union_eq hdisj hfa hfT, ih hfin,
      R.ncard_fibre a, Finset.sum_insert ha]

theorem ncard_vertexSet (hV : V(H).Finite) (hK : ∀ x ∈ V(H), V(R.K x).Finite) :
    V(R.graph).ncard = ∑ x ∈ hV.toFinset, V(R.K x).ncard := by
  have hU : V(R.graph) = ⋃ x ∈ hV.toFinset, R.fibre x := by
    rw [R.vertexSet_eq_biUnion_fibre]
    simp only [Set.Finite.mem_toFinset]
  rw [hU, R.ncard_biUnion_fibre hV.toFinset (fun x hx => hK x (hV.mem_toFinset.1 hx))]

theorem even_ncard_vertexSet (hV : V(H).Finite) (hK : ∀ x ∈ V(H), V(R.K x).Finite)
    (h : ∀ x ∈ V(H), Even V(R.K x).ncard) : Even V(R.graph).ncard := by
  rw [R.ncard_vertexSet hV hK]
  exact Finset.even_sum _ fun x hx => h x (hV.mem_toFinset.1 hx)

end MECD.Section8.Gadgets
