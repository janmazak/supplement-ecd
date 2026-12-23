module

public import MECD.TwoEdgeCutECD
public import MECD.PrereqE4h
public import MECD.EdgeParity

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Gluing ecds across a proper 2-edge cut (P15, converse direction)

Walk-level tools for the converse of `thm:two-edge-cut-decomposition`: a closure cycle through the
fresh edge gives a path of the original graph (`pathOfCycleWithInr`); a closure cycle without the
fresh edge is an original cycle (`cycleOfSide`); two such paths close up into one cycle through the
cut edges (`gluedCycle`).
-/

namespace MECD

open Graph

universe u v

variable {α : Type u} {β : Type v}

/-- Reversing a vertex-nodup walk keeps it vertex-nodup. -/
theorem isPath_reverse' {G : Graph α β} {x y : α} {p : G.Walk x y} (hp : p.IsPath) :
    p.reverse.IsPath := by
  unfold Graph.Walk.IsPath at hp ⊢
  rw [Graph.Walk.vertices_reverse_eq]
  exact List.nodup_reverse.mpr hp

/-- Orient a path between `p` and `q` as a path from `p` to `q`, keeping its edges and vertices. -/
theorem orient_path {G : Graph α β} {a b p q : α} (P : G.Walk a b) (hP : P.IsPath)
    (h : (a = p ∧ b = q) ∨ (a = q ∧ b = p)) :
    ∃ P' : G.Walk p q, P'.IsPath ∧ P'.length = P.length ∧
      (∀ z, z ∈ P'.vertices ↔ z ∈ P.vertices) ∧ (∀ f, f ∈ P'.edges ↔ f ∈ P.edges) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨P, hP, rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  · refine ⟨P.reverse, isPath_reverse' hP, Graph.Walk.length_reverse P, fun z => ?_,
      fun f => ?_⟩
    · rw [Graph.Walk.vertices_reverse_eq, List.mem_reverse]
    · rw [Graph.Walk.edges_reverse, List.mem_reverse]

theorem length_walkOfSide {G : Graph α β} {S : Set α} {x₁ x₂ : α} {hx₁ : x₁ ∈ S}
    {hx₂ : x₂ ∈ S} {u v : α} (p : (sideClosure G S hx₁ hx₂).Walk u v)
    (hp : ∀ f ∈ p.edges, ∃ e, f = Sum.inl e) : (walkOfSide p hp).length = p.length := by
  have h := congrArg List.length (edges_walkOfSide p hp)
  rw [List.length_map] at h
  rw [Graph.Walk.length_eq_edges_length (walkOfSide p hp), Graph.Walk.length_eq_edges_length p]
  exact h

/-- A closure cycle without the fresh edge is an ordinary cycle of `G`. -/
def cycleOfSide {G : Graph α β} {S : Set α} {x₁ x₂ : α} {hx₁ : x₁ ∈ S} {hx₂ : x₂ ∈ S}
    (C : Graph.Walk.Cycle (G := sideClosure G S hx₁ hx₂))
    (hp : ∀ f ∈ C.walk.edges, ∃ e, f = Sum.inl e) : Graph.Walk.Cycle (G := G) where
  base := C.base
  walk := walkOfSide C.walk hp
  nonempty := by
    show 0 < (walkOfSide C.walk hp).length
    rw [length_walkOfSide]
    exact C.nonempty
  trail := by
    show (walkOfSide C.walk hp).edges.Nodup
    have h : (((walkOfSide C.walk hp).edges).map (Sum.inl : β → β ⊕ Unit)).Nodup := by
      rw [edges_walkOfSide]
      exact C.trail
    exact List.Nodup.of_map Sum.inl h
  simple := by
    show (walkOfSide C.walk hp).tails.Nodup
    rw [tails_walkOfSide]
    exact C.simple

theorem mem_edges_cycleOfSide_iff {G : Graph α β} {S : Set α} {x₁ x₂ : α} {hx₁ : x₁ ∈ S}
    {hx₂ : x₂ ∈ S} (C : Graph.Walk.Cycle (G := sideClosure G S hx₁ hx₂))
    (hp : ∀ f ∈ C.walk.edges, ∃ e, f = Sum.inl e) (e : β) :
    e ∈ (cycleOfSide C hp).walk.edges ↔ Sum.inl e ∈ C.walk.edges := by
  constructor
  · intro h
    have h' : (Sum.inl e : β ⊕ Unit) ∈ (walkOfSide C.walk hp).edges.map (Sum.inl : β → β ⊕ Unit) :=
      List.mem_map.mpr ⟨e, h, rfl⟩
    rw [edges_walkOfSide] at h'
    exact h'
  · intro h
    have h' : Sum.inl e ∈ (walkOfSide C.walk hp).edges.map (Sum.inl : β → β ⊕ Unit) := by
      rw [edges_walkOfSide]; exact h
    obtain ⟨g, hg, hge⟩ := List.mem_map.mp h'
    rw [Sum.inl_injective hge] at hg
    exact hg

theorem vertexSupport_cycleOfSide {G : Graph α β} {S : Set α} {x₁ x₂ : α} {hx₁ : x₁ ∈ S}
    {hx₂ : x₂ ∈ S} (C : Graph.Walk.Cycle (G := sideClosure G S hx₁ hx₂))
    (hp : ∀ f ∈ C.walk.edges, ∃ e, f = Sum.inl e) :
    (cycleOfSide C hp).vertexSupport = C.vertexSupport := by
  rw [Graph.Walk.Cycle.vertexSupport_eq_tails, Graph.Walk.Cycle.vertexSupport_eq_tails]
  show {x | x ∈ (walkOfSide C.walk hp).tails} = {x | x ∈ C.walk.tails}
  rw [tails_walkOfSide]

theorem vertices_subset_side {G : Graph α β} {S : Set α} {x₁ x₂ : α} {hx₁ : x₁ ∈ S}
    {hx₂ : x₂ ∈ S} {a b : α} (p : (sideClosure G S hx₁ hx₂).Walk a b) (ha : a ∈ S) :
    ∀ z ∈ p.vertices, z ∈ S :=
  fun z hz => Graph.Walk.vertices_subset_vertexSet p ha z hz

/-- A closure cycle through the fresh edge gives a path of `G` between the two ends of the cut
within the side, with the corresponding edge and vertex relations. -/
theorem pathOfCycleWithInr {G : Graph α β} {S : Set α} {x₁ x₂ : α} {hx₁ : x₁ ∈ S}
    {hx₂ : x₂ ∈ S} (C : Graph.Walk.Cycle (G := sideClosure G S hx₁ hx₂))
    (hin : Sum.inr () ∈ C.walk.edges) :
    ∃ (a b : α) (P : G.Walk a b), P.IsPath ∧ (∀ z ∈ P.vertices, z ∈ S) ∧
      ((a = x₁ ∧ b = x₂) ∨ (a = x₂ ∧ b = x₁)) ∧ P.length + 1 = C.walk.length ∧
      (∀ f ∈ P.edges, Sum.inl f ∈ C.walk.edges) ∧
      (∀ f, Sum.inl f ∈ C.walk.edges → f ∈ P.edges) ∧
      (∀ z ∈ P.vertices, z ∈ C.walk.tails) := by
  obtain ⟨x, y, hl, R, hRp, hmem, hnot, hlen, hRtails⟩ := C.exists_path_of_mem_edges hin
  have hpR : ∀ f ∈ R.edges, ∃ e, f = Sum.inl e := fun f hf => by
    cases f with
    | inl e => exact ⟨e, rfl⟩
    | inr u => cases u; exact absurd hf hnot
  have hyS : y ∈ S := hl.right_mem
  have hl' : (x = x₁ ∧ y = x₂) ∨ (x = x₂ ∧ y = x₁) := hl
  refine ⟨y, x, walkOfSide R hpR, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (walkOfSide R hpR).vertices.Nodup
    rw [vertices_walkOfSide]
    exact hRp
  · intro z hz
    rw [vertices_walkOfSide] at hz
    exact vertices_subset_side R hyS z hz
  · exact (Or.imp And.symm And.symm hl').symm
  · rw [length_walkOfSide]
    omega
  · intro f hf
    refine (hmem _).mpr (Or.inr ?_)
    rw [← edges_walkOfSide R hpR]
    exact List.mem_map_of_mem hf
  · intro f hf
    rcases (hmem _).mp hf with h | h
    · cases h
    · rw [← edges_walkOfSide R hpR] at h
      obtain ⟨g, hg, hge⟩ := List.mem_map.mp h
      rw [Sum.inl_injective hge] at hg
      exact hg
  · intro z hz
    rw [vertices_walkOfSide] at hz
    exact hRtails z hz

/-- The start and tails of a vertex-nodup walk: tails are nodup and the end is not a tail. -/
theorem isPath_tails {G : Graph α β} {s t : α} (P : G.Walk s t) (hp : P.IsPath) :
    P.tails.Nodup ∧ t ∉ P.tails := by
  have hv : (P.tails ++ [t]).Nodup := by
    rw [← Graph.vertices_eq_tails_append]
    exact hp
  have h := List.nodup_append.mp hv
  exact ⟨h.1, fun ht => h.2.2 t ht t (List.mem_singleton_self t) rfl⟩

/-- Edges of a walk whose vertices satisfy `Q` have ends satisfying `Q`. -/
theorem edge_ends_of_walk {G : Graph α β} {Q : α → Prop} {s t : α} (P : G.Walk s t)
    (hP : ∀ z ∈ P.vertices, Q z) {f : β} (hf : f ∈ P.edges) {a b : α} (h : G.IsLink f a b) :
    Q a ∧ Q b := by
  obtain ⟨u, w, hu, hw, hl⟩ := Graph.Walk.mem_edges_ends P hf
  rcases Sym2.eq_iff.mp ((h.isLink_iff_sym2_eq).mp hl) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain rfl := h1
    obtain rfl := h2
    exact ⟨hP _ hu, hP _ hw⟩
  · obtain rfl := h1
    obtain rfl := h2
    exact ⟨hP _ hw, hP _ hu⟩

/-- The glued cycle through the two cut edges: `x₁ → y₁`, a path of the B side to `y₂`, the edge
`y₂x₂`, and a path of the A side back to `x₁`. -/
def gluedCycle {G : Graph α β} {A : Set α} (T : ProperTwoEdgeCut G A)
    (PA : G.Walk T.x₂ T.x₁) (PB : G.Walk T.y₁ T.y₂) (hPA : PA.IsPath) (hPB : PB.IsPath)
    (hPAA : ∀ z ∈ PA.vertices, z ∈ A) (hPBB : ∀ z ∈ PB.vertices, z ∉ A) :
    Graph.Walk.Cycle (G := G) where
  base := T.x₁
  walk := Graph.Walk.cons T.e₁ T.link₁
    (PB.append (Graph.Walk.cons T.e₂ (Graph.IsLink.symm T.link₂) PA))
  nonempty := by
    simp [Graph.Walk.length]
  trail := by
    show (Graph.Walk.cons T.e₁ T.link₁
      (PB.append (Graph.Walk.cons T.e₂ (Graph.IsLink.symm T.link₂) PA))).edges.Nodup
    simp only [Graph.Walk.edges, Graph.Walk.edges_append, List.nodup_cons]
    have hPAn : PA.edges.Nodup := hPA.edges_nodup
    have hPBn : PB.edges.Nodup := hPB.edges_nodup
    have he₂A : T.e₂ ∉ PA.edges := fun h =>
      T.y₂_mem.2 (edge_ends_of_walk PA hPAA h T.link₂).2
    have he₂B : T.e₂ ∉ PB.edges := fun h =>
      (edge_ends_of_walk PB hPBB h T.link₂).1 T.x₂_mem
    have he₁A : T.e₁ ∉ PA.edges := fun h =>
      T.y₁_mem.2 (edge_ends_of_walk PA hPAA h T.link₁).2
    have he₁B : T.e₁ ∉ PB.edges := fun h =>
      (edge_ends_of_walk PB hPBB h T.link₁).1 T.x₁_mem
    have hAB : ∀ a ∈ PB.edges, ∀ b ∈ T.e₂ :: PA.edges, a ≠ b := by
      intro a ha b hb hab
      subst hab
      rcases List.mem_cons.mp hb with h | h
      · exact he₂B (h ▸ ha)
      · obtain ⟨u, _, hu, _, hl⟩ := Graph.Walk.mem_edges_ends PA h
        exact (edge_ends_of_walk PB hPBB ha hl).1 (hPAA u hu)
    refine ⟨?_, ?_⟩
    · intro h
      rcases List.mem_append.mp h with h1 | h1
      · exact he₁B h1
      · rcases List.mem_cons.mp h1 with h2 | h2
        · exact T.edges_ne h2
        · exact he₁A h2
    · rw [List.nodup_append]
      exact ⟨hPBn, List.nodup_cons.mpr ⟨he₂A, hPAn⟩, hAB⟩
  simple := by
    show (Graph.Walk.cons T.e₁ T.link₁
      (PB.append (Graph.Walk.cons T.e₂ (Graph.IsLink.symm T.link₂) PA))).tails.Nodup
    simp only [Graph.Walk.tails, Graph.Walk.tails_append_split, List.nodup_cons]
    obtain ⟨hBn, hyB⟩ := isPath_tails PB hPB
    obtain ⟨hAn, hxA⟩ := isPath_tails PA hPA
    have hBout : ∀ z ∈ PB.tails, z ∉ A := fun z hz => hPBB z (tails_subset_vertices PB z hz)
    have hAin : ∀ z ∈ PA.tails, z ∈ A := fun z hz => hPAA z (tails_subset_vertices PA z hz)
    refine ⟨?_, ?_⟩
    · intro h
      rcases List.mem_append.mp h with h1 | h1
      · exact hBout _ h1 T.x₁_mem
      · rcases List.mem_cons.mp h1 with h2 | h2
        · exact T.y₂_mem.2 (h2 ▸ T.x₁_mem)
        · exact hxA h2
    · rw [List.nodup_append]
      refine ⟨hBn, List.nodup_cons.mpr ⟨fun h => T.y₂_mem.2 (hAin _ h), hAn⟩, ?_⟩
      intro a ha b hb hab
      subst hab
      rcases List.mem_cons.mp hb with h | h
      · exact hyB (h ▸ ha)
      · exact hBout a ha (hAin a h)

/-- The edges of the glued cycle. -/
theorem mem_edges_gluedCycle_iff {G : Graph α β} {A : Set α} (T : ProperTwoEdgeCut G A)
    (PA : G.Walk T.x₂ T.x₁) (PB : G.Walk T.y₁ T.y₂) (hPA : PA.IsPath) (hPB : PB.IsPath)
    (hPAA : ∀ z ∈ PA.vertices, z ∈ A) (hPBB : ∀ z ∈ PB.vertices, z ∉ A) (f : β) :
    f ∈ (gluedCycle T PA PB hPA hPB hPAA hPBB).walk.edges ↔
      f = T.e₁ ∨ f ∈ PB.edges ∨ f = T.e₂ ∨ f ∈ PA.edges := by
  show f ∈ (Graph.Walk.cons T.e₁ T.link₁
    (PB.append (Graph.Walk.cons T.e₂ (Graph.IsLink.symm T.link₂) PA))).edges ↔ _
  simp only [Graph.Walk.edges, Graph.Walk.edges_append, List.mem_cons, List.mem_append]

/-- The vertices of the glued cycle. -/
theorem mem_vertexSupport_gluedCycle_iff {G : Graph α β} {A : Set α} (T : ProperTwoEdgeCut G A)
    (PA : G.Walk T.x₂ T.x₁) (PB : G.Walk T.y₁ T.y₂) (hPA : PA.IsPath) (hPB : PB.IsPath)
    (hPAA : ∀ z ∈ PA.vertices, z ∈ A) (hPBB : ∀ z ∈ PB.vertices, z ∉ A) (x : α) :
    x ∈ (gluedCycle T PA PB hPA hPB hPAA hPBB).vertexSupport ↔
      x = T.x₁ ∨ x ∈ PB.tails ∨ x = T.y₂ ∨ x ∈ PA.tails := by
  rw [Graph.Walk.Cycle.vertexSupport_eq_tails, Set.mem_ofPred_eq]
  show x ∈ (Graph.Walk.cons T.e₁ T.link₁
    (PB.append (Graph.Walk.cons T.e₂ (Graph.IsLink.symm T.link₂) PA))).tails ↔ _
  simp only [Graph.Walk.tails, Graph.Walk.tails_append_split, List.mem_cons, List.mem_append]

/-- An edge of a closure cycle has both ends in the side. -/
theorem inner_of_closure_cycle {G : Graph α β} {S : Set α} {x₁ x₂ : α} {hx₁ : x₁ ∈ S}
    {hx₂ : x₂ ∈ S} (C : Graph.Walk.Cycle (G := sideClosure G S hx₁ hx₂)) {f : β}
    (hf : Sum.inl f ∈ C.walk.edges) : f ∈ G.innerEdges S := by
  obtain ⟨u, w, hu, hw, hl⟩ := Graph.Walk.mem_edges_ends C.walk hf
  have hb : C.base ∈ S := C.vertexSupport_subset_vertexSet C.base_mem_vertexSupport
  have hu' := vertices_subset_side C.walk hb u hu
  have hw' := vertices_subset_side C.walk hb w hw
  exact ⟨u, hu', w, hw', hl.1⟩

/-- Two disjoint inner edges of complementary sides cannot coincide. -/
theorem inner_inner_false {G : Graph α β} {A : Set α} {f : β} (h1 : f ∈ G.innerEdges A)
    (h2 : f ∈ G.innerEdges (V(G) \ A)) : False := by
  obtain ⟨x, hx, y, hy, hl⟩ := h1
  obtain ⟨x', hx', y', hy', hl'⟩ := h2
  rcases G.eq_or_eq_of_isLink_of_isLink hl' hl with h | h
  · exact hx'.2 (h ▸ hx)
  · exact hx'.2 (h ▸ hy)

/-- The actual edge set of a finite graph is partitioned by the inner edges of the two shores and
the two-edge boundary. -/
theorem edge_ncard_eq_inner_shores_add_two {G : Graph α β} {A : Set α}
    (T : ProperTwoEdgeCutData G A) :
    E(G).ncard = (G.innerEdges A).ncard + (G.innerEdges (V(G) \ A)).ncard + 2 := by
  classical
  let hcut : ∀ e u v, G.IsLink e u v → e ≠ T.e₁ → e ≠ T.e₂ →
      (u ∈ A ↔ v ∈ A) := fun e u v h he₁ he₂ => T.cut e u v h he₁ he₂
  have hboundary : G.edgeBoundary A = {T.e₁, T.e₂} :=
    T.edgeBoundary_eq_pair hcut (by simp [T.x₁_mem, T.y₁_mem.2])
      (by simp [T.x₂_mem, T.y₂_mem.2])
  have hpartition : E(G) = G.innerEdges A ∪ G.innerEdges (V(G) \ A) ∪ G.edgeBoundary A := by
    ext e
    constructor
    · intro he
      obtain ⟨u, v, hl⟩ := G.exists_isLink_of_mem_edgeSet he
      have huV := Graph.IsLink.left_mem hl
      have hvV := Graph.IsLink.right_mem hl
      by_cases huA : u ∈ A
      · by_cases hvA : v ∈ A
        · exact Or.inl (Or.inl ((Graph.mem_innerEdges_iff G hl A).2 ⟨huA, hvA⟩))
        · exact Or.inr (Graph.mem_edgeBoundary_iff_of_isLink G hl A |>.2 (Or.inl ⟨huA, hvA⟩))
      · by_cases hvA : v ∈ A
        · exact Or.inr (Graph.mem_edgeBoundary_iff_of_isLink G hl A |>.2 (Or.inr ⟨hvA, huA⟩))
        · exact Or.inl (Or.inr ((Graph.mem_innerEdges_iff G hl (V(G) \ A)).2
            ⟨⟨huV, huA⟩, ⟨hvV, hvA⟩⟩))
    · intro he
      simp only [Set.mem_union] at he
      rcases he with hAB | hδ
      · rcases hAB with hA | hB
        · exact Graph.innerEdges_subset G A hA
        · exact Graph.innerEdges_subset G (V(G) \ A) hB
      · exact Graph.edgeBoundary_subset A hδ
  have hdisjAB : Disjoint (G.innerEdges A) (G.innerEdges (V(G) \ A)) := by
    apply Set.disjoint_left.mpr
    intro e hA hB
    exact inner_inner_false hA hB
  have hdisjAδ : Disjoint (G.innerEdges A) (G.edgeBoundary A) := by
    apply Set.disjoint_left.mpr
    intro e hA hδ
    obtain ⟨u, huA, v, hvA, hl⟩ := hA
    have hb := (Graph.mem_edgeBoundary_iff_of_isLink G hl A).mp hδ
    rcases hb with ⟨_, hvOut⟩ | ⟨_, huOut⟩
    · exact hvOut hvA
    · exact huOut huA
  have hdisjBδ : Disjoint (G.innerEdges (V(G) \ A)) (G.edgeBoundary A) := by
    apply Set.disjoint_left.mpr
    intro e hB hδ
    obtain ⟨u, huB, v, hvB, hl⟩ := hB
    have hb := (Graph.mem_edgeBoundary_iff_of_isLink G hl A).mp hδ
    rcases hb with ⟨huA, _⟩ | ⟨hvA, _⟩
    · exact huB.2 huA
    · exact hvB.2 hvA
  have hdisjABδ : Disjoint (G.innerEdges A ∪ G.innerEdges (V(G) \ A)) (G.edgeBoundary A) := by
    apply Set.disjoint_left.mpr
    intro e he hδ
    rcases he with hA | hB
    · exact Set.disjoint_left.mp hdisjAδ hA hδ
    · exact Set.disjoint_left.mp hdisjBδ hB hδ
  have hfinA : (G.innerEdges A).Finite := T.finite_edges.subset (Graph.innerEdges_subset G A)
  have hfinB : (G.innerEdges (V(G) \ A)).Finite :=
    T.finite_edges.subset (Graph.innerEdges_subset G (V(G) \ A))
  have hfinδ : (G.edgeBoundary A).Finite := T.finite_edges.subset (Graph.edgeBoundary_subset A)
  rw [hpartition, Set.ncard_union_eq hdisjABδ (hfinA.union hfinB) hfinδ,
    Set.ncard_union_eq hdisjAB hfinA hfinB, hboundary, Set.ncard_pair T.edges_ne]

/-- A side closure has exactly the inner edges of its shore and its one fresh edge. -/
theorem sideClosure_edge_card {G : Graph α β} {S : Set α} {x₁ x₂ : α}
    (hS : (G.innerEdges S).Finite) (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) :
    Nat.card E(sideClosure G S hx₁ hx₂) = (G.innerEdges S).ncard + 1 := by
  classical
  have hfinite : Finite {f : β // f ∈ G.innerEdges S} := hS.to_subtype
  let C := sideClosure G S hx₁ hx₂
  have hinl (e : β) : Sum.inl e ∈ E(C) ↔ e ∈ G.innerEdges S := by
    constructor
    · intro he
      obtain ⟨u, v, hl⟩ := (C.edge_mem_iff_exists_isLink (Sum.inl e)).mp he
      change G.IsLink e u v ∧ u ∈ S ∧ v ∈ S at hl
      exact ⟨u, hl.2.1, v, hl.2.2, hl.1⟩
    · rintro ⟨u, hu, v, hv, hl⟩
      exact Graph.IsLink.edge_mem (show C.IsLink (Sum.inl e) u v from ⟨hl, hu, hv⟩)
  have hinr : (Sum.inr () : β ⊕ Unit) ∈ E(C) :=
    Graph.IsLink.edge_mem (show C.IsLink (Sum.inr ()) x₁ x₂ from Or.inl ⟨rfl, rfl⟩)
  let e : {f : β ⊕ Unit // f ∈ E(C)} ≃ {f : β // f ∈ G.innerEdges S} ⊕ Unit := {
    toFun := fun f => match f with
      | ⟨Sum.inl g, hg⟩ => Sum.inl ⟨g, (hinl g).mp hg⟩
      | ⟨Sum.inr _, _⟩ => Sum.inr ()
    invFun := fun f => match f with
      | Sum.inl g => ⟨Sum.inl g.1, (hinl g.1).mpr g.2⟩
      | Sum.inr _ => ⟨Sum.inr (), hinr⟩
    left_inv := by
      intro f
      cases f with
      | mk f hf => cases f <;> simp
    right_inv := by
      intro f
      cases f with
      | inl g => cases g; rfl
      | inr u => cases u; rfl
  }
  calc
    Nat.card E(C) = Nat.card ({f : β // f ∈ G.innerEdges S} ⊕ Unit) := Nat.card_congr e
    _ = Nat.card {f : β // f ∈ G.innerEdges S} + Nat.card Unit :=
      @Nat.card_sum {f : β // f ∈ G.innerEdges S} Unit hfinite inferInstance
    _ = (G.innerEdges S).ncard + 1 := by simp [Nat.card_coe_set_eq]

theorem length_cycleOfSide_eq {G : Graph α β} {S : Set α} {x₁ x₂ : α} {hx₁ : x₁ ∈ S}
    {hx₂ : x₂ ∈ S} (C : Graph.Walk.Cycle (G := sideClosure G S hx₁ hx₂))
    (hp : ∀ f ∈ C.walk.edges, ∃ e, f = Sum.inl e) :
    (cycleOfSide C hp).walk.length = C.walk.length :=
  length_walkOfSide C.walk hp

theorem length_gluedCycle {G : Graph α β} {A : Set α} (T : ProperTwoEdgeCut G A)
    (PA : G.Walk T.x₂ T.x₁) (PB : G.Walk T.y₁ T.y₂) (hPA : PA.IsPath) (hPB : PB.IsPath)
    (hPAA : ∀ z ∈ PA.vertices, z ∈ A) (hPBB : ∀ z ∈ PB.vertices, z ∉ A) :
    (gluedCycle T PA PB hPA hPB hPAA hPBB).walk.length = PB.length + PA.length + 2 := by
  show (PB.append (Graph.Walk.cons T.e₂ (Graph.IsLink.symm T.link₂) PA)).length + 1 = _
  rw [Graph.Walk.length_append]
  show PB.length + (PA.length + 1) + 1 = _
  omega

/-- Gluing: ecds of the two closures give an ecd of `G`, with the same palette size. -/
theorem hasKECD_of_closures {G : Graph α β} {A : Set α} (T : ProperTwoEdgeCut G A) {k : ℕ}
    (hA : Graph.HasKECD (sideClosure G A T.x₁_mem T.x₂_mem) k)
    (hB : Graph.HasKECD (sideClosure G (V(G) \ A) T.y₁_mem T.y₂_mem) k) : Graph.HasKECD G k := by
  classical
  obtain ⟨DA, cA, hcA⟩ := hA
  obtain ⟨DB, cB, hcB⟩ := hB
  -- the cycles through the fresh edges
  have hinrA : (Sum.inr () : β ⊕ Unit) ∈ (sideClosure G A T.x₁_mem T.x₂_mem).edgeSet :=
    Graph.IsLink.edge_mem (show (sideClosure G A T.x₁_mem T.x₂_mem).IsLink (Sum.inr ())
      T.x₁ T.x₂ from Or.inl ⟨rfl, rfl⟩)
  obtain ⟨iA, hiA⟩ := (DA.covers (Sum.inr ())).mp hinrA
  have hinrB : (Sum.inr () : β ⊕ Unit) ∈ (sideClosure G (V(G) \ A) T.y₁_mem T.y₂_mem).edgeSet :=
    Graph.IsLink.edge_mem (show (sideClosure G (V(G) \ A) T.y₁_mem T.y₂_mem).IsLink (Sum.inr ())
      T.y₁ T.y₂ from Or.inl ⟨rfl, rfl⟩)
  obtain ⟨iB, hiB⟩ := (DB.covers (Sum.inr ())).mp hinrB
  obtain ⟨aA, bA, PAg, hPAg, hPAgS, hPAgE, hPAgLen, hPAgIn, hPAgOut, hPAgTails⟩ :=
    pathOfCycleWithInr (DA.cycles iA) hiA
  obtain ⟨aB, bB, PBg, hPBg, hPBgS, hPBgE, hPBgLen, hPBgIn, hPBgOut, hPBgTails⟩ :=
    pathOfCycleWithInr (DB.cycles iB) hiB
  obtain ⟨PA, hPA, hPAlen, hPAv, hPAe⟩ := orient_path PAg hPAg (Or.symm hPAgE)
  obtain ⟨PB, hPB, hPBlen, hPBv, hPBe⟩ := orient_path PBg hPBg hPBgE
  have hoddA : PA.length % 2 = 1 := by
    obtain ⟨m, hm⟩ := DA.even iA
    omega
  have hoddB : PB.length % 2 = 1 := by
    obtain ⟨m, hm⟩ := DB.even iB
    omega
  have hPAvA : ∀ z ∈ PA.vertices, z ∈ A := fun z hz => hPAgS z ((hPAv z).mp hz)
  have hPBvB : ∀ z ∈ PB.vertices, z ∉ A := fun z hz => (hPBgS z ((hPBv z).mp hz)).2

  -- the glued cycle, and the cycles of the closures that avoid the fresh edges
  have noInrA : ∀ i : Fin DA.count, i ≠ iA → ∀ f ∈ (DA.cycles i).walk.edges, ∃ e, f = Sum.inl e := by
    intro i hi f hf
    cases f with
    | inl e => exact ⟨e, rfl⟩
    | inr u =>
      cases u
      exact absurd (DA.unique hf hiA) hi
  have noInrB : ∀ j : Fin DB.count, j ≠ iB → ∀ f ∈ (DB.cycles j).walk.edges, ∃ e, f = Sum.inl e := by
    intro j hj f hf
    cases f with
    | inl e => exact ⟨e, rfl⟩
    | inr u =>
      cases u
      exact absurd (DB.unique hf hiB) hj
  let cyc : ({i : Fin DA.count // i ≠ iA} ⊕ {j : Fin DB.count // j ≠ iB}) ⊕ Unit →
      Graph.Walk.Cycle (G := G) :=
    Sum.elim (Sum.elim (fun i => cycleOfSide (DA.cycles i.1) (noInrA i.1 i.2))
      (fun j => cycleOfSide (DB.cycles j.1) (noInrB j.1 j.2)))
      (fun _ => gluedCycle T PA PB hPA hPB hPAvA hPBvB)
  let σ : Fin k ≃ Fin k := Equiv.swap (cB iB) (cA iA)
  let col : ({i : Fin DA.count // i ≠ iA} ⊕ {j : Fin DB.count // j ≠ iB}) ⊕ Unit → Fin k :=
    Sum.elim (Sum.elim (fun i => cA i.1) (fun j => σ (cB j.1))) (fun _ => cA iA)
  -- the edges of the pieces
  have memA : ∀ (i : Fin DA.count) (hi : i ≠ iA) (e : β),
      e ∈ (cyc (Sum.inl (Sum.inl ⟨i, hi⟩))).walk.edges ↔ Sum.inl e ∈ (DA.cycles i).walk.edges :=
    fun i hi e => mem_edges_cycleOfSide_iff (DA.cycles i) (noInrA i hi) e
  have memB : ∀ (j : Fin DB.count) (hj : j ≠ iB) (e : β),
      e ∈ (cyc (Sum.inl (Sum.inr ⟨j, hj⟩))).walk.edges ↔ Sum.inl e ∈ (DB.cycles j).walk.edges :=
    fun j hj e => mem_edges_cycleOfSide_iff (DB.cycles j) (noInrB j hj) e
  have memC : ∀ e : β, e ∈ (cyc (Sum.inr ())).walk.edges ↔
      e = T.e₁ ∨ e ∈ PB.edges ∨ e = T.e₂ ∨ e ∈ PA.edges :=
    fun e => mem_edges_gluedCycle_iff T PA PB hPA hPB hPAvA hPBvB e
  -- covering
  have hcov : ∀ e : β, e ∈ G.edgeSet ↔ ∃ j, e ∈ (cyc j).walk.edges := by
    intro e
    constructor
    · intro he
      by_cases he1 : e = T.e₁
      · exact ⟨Sum.inr (), (memC e).mpr (Or.inl he1)⟩
      by_cases he2 : e = T.e₂
      · exact ⟨Sum.inr (), (memC e).mpr (Or.inr (Or.inr (Or.inl he2)))⟩
      obtain ⟨u, v, hl⟩ := exists_isLink_of_mem_edgeSet he
      have hcut := T.cut e u v hl he1 he2
      by_cases hu : u ∈ A
      · have hv : v ∈ A := hcut.mp hu
        have hEA : (Sum.inl e : β ⊕ Unit) ∈ (sideClosure G A T.x₁_mem T.x₂_mem).edgeSet :=
          ((sideClosure G A T.x₁_mem T.x₂_mem).edge_mem_iff_exists_isLink _).mpr
            ⟨u, v, hl, hu, hv⟩
        obtain ⟨i, hi⟩ := (DA.covers (Sum.inl e)).mp hEA
        by_cases hii : i = iA
        · subst hii
          have hf : e ∈ PA.edges := (hPAe e).mpr (hPAgOut e hi)
          exact ⟨Sum.inr (), (memC e).mpr (Or.inr (Or.inr (Or.inr hf)))⟩
        · exact ⟨Sum.inl (Sum.inl ⟨i, hii⟩), (memA i hii e).mpr hi⟩
      · have hv : v ∉ A := fun hvA => hu (hcut.mpr hvA)
        have huB : u ∈ V(G) \ A := ⟨hl.left_mem, hu⟩
        have hvB : v ∈ V(G) \ A := ⟨hl.right_mem, hv⟩
        have hEB : (Sum.inl e : β ⊕ Unit) ∈ (sideClosure G (V(G) \ A) T.y₁_mem T.y₂_mem).edgeSet :=
          ((sideClosure G (V(G) \ A) T.y₁_mem T.y₂_mem).edge_mem_iff_exists_isLink _).mpr
            ⟨u, v, hl, huB, hvB⟩
        obtain ⟨j, hj⟩ := (DB.covers (Sum.inl e)).mp hEB
        by_cases hjj : j = iB
        · subst hjj
          have hf : e ∈ PB.edges := (hPBe e).mpr (hPBgOut e hj)
          exact ⟨Sum.inr (), (memC e).mpr (Or.inr (Or.inl hf))⟩
        · exact ⟨Sum.inl (Sum.inr ⟨j, hjj⟩), (memB j hjj e).mpr hj⟩
    · rintro ⟨j, hj⟩
      exact Graph.Walk.edge_mem_of_mem_edges (cyc j).walk hj
  -- the cut-cycle edges against the A-cycles and the B-cycles
  have noA_C : ∀ (i : Fin DA.count) (hi : i ≠ iA) (e : β),
      e ∈ (cyc (Sum.inl (Sum.inl ⟨i, hi⟩))).walk.edges → e ∈ (cyc (Sum.inr ())).walk.edges →
        False := by
    intro i hi e hj hj'
    have h1 := (memA i hi e).mp hj
    have hin := inner_of_closure_cycle (DA.cycles i) h1
    rcases (memC e).mp hj' with h | h | h | h
    · rw [h] at hin
      exact T.y₁_mem.2 ((Graph.mem_innerEdges_iff G T.link₁ _).mp hin).2
    · exact not_mem_innerEdges_of_vertices_outside PB hPBvB h hin
    · rw [h] at hin
      exact T.y₂_mem.2 ((Graph.mem_innerEdges_iff G T.link₂ _).mp hin).2
    · exact hi (DA.unique h1 (hPAgIn e ((hPAe e).mp h)))
  have noB_C : ∀ (j : Fin DB.count) (hj : j ≠ iB) (e : β),
      e ∈ (cyc (Sum.inl (Sum.inr ⟨j, hj⟩))).walk.edges → e ∈ (cyc (Sum.inr ())).walk.edges →
        False := by
    intro j hj e hj1 hj'
    have h1 := (memB j hj e).mp hj1
    have hin := inner_of_closure_cycle (DB.cycles j) h1
    rcases (memC e).mp hj' with h | h | h | h
    · rw [h] at hin
      exact ((Graph.mem_innerEdges_iff G T.link₁ _).mp hin).1.2 T.x₁_mem
    · exact hj (DB.unique h1 (hPBgIn e ((hPBe e).mp h)))
    · rw [h] at hin
      exact ((Graph.mem_innerEdges_iff G T.link₂ _).mp hin).1.2 T.x₂_mem
    · exact not_mem_innerEdges_of_vertices_outside PA (fun z hz hzB => hzB.2 (hPAvA z hz)) h hin
  -- uniqueness of the cycle through an edge
  have huniq : ∀ {e : β} {j j' : ({i : Fin DA.count // i ≠ iA} ⊕
      {j : Fin DB.count // j ≠ iB}) ⊕ Unit},
      e ∈ (cyc j).walk.edges → e ∈ (cyc j').walk.edges → j = j' := by
    intro e j j' hj hj'
    rcases j with (⟨i, hi⟩ | ⟨i, hi⟩) | _ <;> rcases j' with (⟨i', hi'⟩ | ⟨i', hi'⟩) | _
    · have := DA.unique ((memA i hi e).mp hj) ((memA i' hi' e).mp hj')
      subst this
      rfl
    · exact (inner_inner_false (inner_of_closure_cycle (DA.cycles i) ((memA i hi e).mp hj))
        (inner_of_closure_cycle (DB.cycles i') ((memB i' hi' e).mp hj'))).elim
    · exact (noA_C i hi e hj hj').elim
    · exact (inner_inner_false (inner_of_closure_cycle (DA.cycles i') ((memA i' hi' e).mp hj'))
        (inner_of_closure_cycle (DB.cycles i) ((memB i hi e).mp hj))).elim
    · have := DB.unique ((memB i hi e).mp hj) ((memB i' hi' e).mp hj')
      subst this
      rfl
    · exact (noB_C i hi e hj hj').elim
    · exact (noA_C i' hi' e hj' hj).elim
    · exact (noB_C i' hi' e hj' hj).elim
    · rfl
  have heven : ∀ j, Even (cyc j).walk.length := by
    rintro ((⟨i, hi⟩ | ⟨i, hi⟩) | _)
    · show Even (cycleOfSide (DA.cycles i) (noInrA i hi)).walk.length
      rw [length_cycleOfSide_eq]
      exact DA.even i
    · show Even (cycleOfSide (DB.cycles i) (noInrB i hi)).walk.length
      rw [length_cycleOfSide_eq]
      exact DB.even i
    · show Even (gluedCycle T PA PB hPA hPB hPAvA hPBvB).walk.length
      rw [length_gluedCycle, Nat.even_iff]
      omega
  have hvsA : ∀ i : Fin DA.count, ∀ x ∈ (DA.cycles i).vertexSupport, x ∈ A := fun i x hx =>
    (DA.cycles i).vertexSupport_subset_vertexSet hx
  have hvsB : ∀ j : Fin DB.count, ∀ x ∈ (DB.cycles j).vertexSupport, x ∉ A := fun j x hx =>
    ((DB.cycles j).vertexSupport_subset_vertexSet hx).2
  have vsA_inter : ∀ x ∈ (gluedCycle T PA PB hPA hPB hPAvA hPBvB).vertexSupport, x ∈ A →
      x ∈ (DA.cycles iA).vertexSupport := by
    intro x hx hxA
    rcases (mem_vertexSupport_gluedCycle_iff T PA PB hPA hPB hPAvA hPBvB x).mp hx with
      h | h | h | h
    · subst h
      exact (DA.cycles iA).mem_vertexSupport_of_mem_tails (hPAgTails _ ((hPAv _).mp (Graph.Walk.finish_mem_vertices PA)))
    · exact absurd hxA (hPBvB x (tails_subset_vertices PB x h))
    · exact absurd (h ▸ hxA) T.y₂_mem.2
    · exact (DA.cycles iA).mem_vertexSupport_of_mem_tails (hPAgTails x ((hPAv x).mp (tails_subset_vertices PA x h)))
  have vsB_inter : ∀ x ∈ (gluedCycle T PA PB hPA hPB hPAvA hPBvB).vertexSupport, x ∉ A →
      x ∈ (DB.cycles iB).vertexSupport := by
    intro x hx hxA
    rcases (mem_vertexSupport_gluedCycle_iff T PA PB hPA hPB hPAvA hPBvB x).mp hx with
      h | h | h | h
    · exact absurd (h ▸ T.x₁_mem) hxA
    · exact (DB.cycles iB).mem_vertexSupport_of_mem_tails (hPBgTails x ((hPBv x).mp (tails_subset_vertices PB x h)))
    · subst h
      exact (DB.cycles iB).mem_vertexSupport_of_mem_tails (hPBgTails _ ((hPBv _).mp (Graph.Walk.finish_mem_vertices PB)))
    · exact absurd (hPAvA x (tails_subset_vertices PA x h)) hxA
  have swap_eq : ∀ x : Fin k, σ x = cA iA → x = cB iB := fun x hx => by
    have h := Equiv.swap_apply_eq_iff.mp hx
    rw [Equiv.swap_apply_right] at h
    exact h
  -- colour classes are vertex-disjoint
  have hcol : ∀ j j', j ≠ j' → col j = col j' →
      Disjoint (cyc j).vertexSupport (cyc j').vertexSupport := by
    intro j j' hne hcc
    rcases j with (⟨i, hi⟩ | ⟨i, hi⟩) | _ <;> rcases j' with (⟨i', hi'⟩ | ⟨i', hi'⟩) | _
    · have hii : i ≠ i' := fun h => hne (by subst h; rfl)
      have hc' : cA i = cA i' := hcc
      show Disjoint (cycleOfSide (DA.cycles i) (noInrA i hi)).vertexSupport
        (cycleOfSide (DA.cycles i') (noInrA i' hi')).vertexSupport
      rw [vertexSupport_cycleOfSide, vertexSupport_cycleOfSide]
      exact hcA i i' hii hc'
    · show Disjoint (cycleOfSide (DA.cycles i) (noInrA i hi)).vertexSupport
        (cycleOfSide (DB.cycles i') (noInrB i' hi')).vertexSupport
      rw [vertexSupport_cycleOfSide, vertexSupport_cycleOfSide]
      exact Set.disjoint_left.mpr fun x hx1 hx2 => hvsB i' x hx2 (hvsA i x hx1)
    · have hc' : cA i = cA iA := hcc
      show Disjoint (cycleOfSide (DA.cycles i) (noInrA i hi)).vertexSupport
        (gluedCycle T PA PB hPA hPB hPAvA hPBvB).vertexSupport
      rw [vertexSupport_cycleOfSide]
      refine Set.disjoint_left.mpr fun x hx1 hx2 => ?_
      exact Set.disjoint_left.mp (hcA iA i (Ne.symm hi) hc'.symm)
        (vsA_inter x hx2 (hvsA i x hx1)) hx1
    · show Disjoint (cycleOfSide (DB.cycles i) (noInrB i hi)).vertexSupport
        (cycleOfSide (DA.cycles i') (noInrA i' hi')).vertexSupport
      rw [vertexSupport_cycleOfSide, vertexSupport_cycleOfSide]
      exact Set.disjoint_left.mpr fun x hx1 hx2 => hvsB i x hx1 (hvsA i' x hx2)
    · have hii : i ≠ i' := fun h => hne (by subst h; rfl)
      have hc' : cB i = cB i' := σ.injective hcc
      show Disjoint (cycleOfSide (DB.cycles i) (noInrB i hi)).vertexSupport
        (cycleOfSide (DB.cycles i') (noInrB i' hi')).vertexSupport
      rw [vertexSupport_cycleOfSide, vertexSupport_cycleOfSide]
      exact hcB i i' hii hc'
    · have hcb : cB i = cB iB := swap_eq (cB i) hcc
      show Disjoint (cycleOfSide (DB.cycles i) (noInrB i hi)).vertexSupport
        (gluedCycle T PA PB hPA hPB hPAvA hPBvB).vertexSupport
      rw [vertexSupport_cycleOfSide]
      refine Set.disjoint_left.mpr fun x hx1 hx2 => ?_
      exact Set.disjoint_left.mp (hcB iB i (Ne.symm hi) hcb.symm)
        (vsB_inter x hx2 (hvsB i x hx1)) hx1
    · have hc' : cA iA = cA i' := hcc
      show Disjoint (gluedCycle T PA PB hPA hPB hPAvA hPBvB).vertexSupport
        (cycleOfSide (DA.cycles i') (noInrA i' hi')).vertexSupport
      rw [vertexSupport_cycleOfSide]
      refine Set.disjoint_left.mpr fun x hx1 hx2 => ?_
      exact Set.disjoint_left.mp (hcA iA i' (Ne.symm hi') hc')
        (vsA_inter x hx1 (hvsA i' x hx2)) hx2
    · have hcb : cB i' = cB iB := swap_eq (cB i') hcc.symm
      show Disjoint (gluedCycle T PA PB hPA hPB hPAvA hPBvB).vertexSupport
        (cycleOfSide (DB.cycles i') (noInrB i' hi')).vertexSupport
      rw [vertexSupport_cycleOfSide]
      refine Set.disjoint_left.mpr fun x hx1 hx2 => ?_
      exact Set.disjoint_left.mp (hcB iB i' (Ne.symm hi') hcb.symm)
        (vsB_inter x hx1 (hvsB i' x hx2)) hx2
    · exact absurd rfl hne
  exact hasKECD_of_family cyc heven hcov huniq col hcol

/-- A proper 2-edge cut: a `k`-ecd of `G` is the same as a `k`-ecd of each side closure. -/
theorem hasKECD_iff_closures {G : Graph α β} {A : Set α} (T : ProperTwoEdgeCut G A) (k : ℕ) :
    Graph.HasKECD G k ↔ Graph.HasKECD (sideClosure G A T.x₁_mem T.x₂_mem) k ∧
      Graph.HasKECD (sideClosure G (V(G) \ A) T.y₁_mem T.y₂_mem) k :=
  ⟨fun h => ⟨hasKECD_restrict T h, hasKECD_restrict T.swap h⟩,
    fun h => hasKECD_of_closures T h.1 h.2⟩

/-- Decomposition at a proper 2-edge cut: when both shores have odd internal-edge cardinality, the
ecd index of the graph is the maximum of the indices of the two side closures `G_A = A + x₁x₂`
and `G_B = B + y₁y₂`, with fresh edge identities. Parallel closure edges are allowed. -/
theorem ecdIndex_twoEdgeCut {G : Graph α β} {A : Set α} (T : ProperTwoEdgeCut G A) :
    Graph.ecdIndex G = max (Graph.ecdIndex (sideClosure G A T.x₁_mem T.x₂_mem))
      (Graph.ecdIndex (sideClosure G (V(G) \ A) T.y₁_mem T.y₂_mem)) := by
  unfold Graph.ecdIndex
  simp only [hasKECD_iff_closures T]
  exact iInf_and_eq_max _ _ (fun k l hkl h => Graph.hasKECD_mono hkl h)
    (fun k l hkl h => Graph.hasKECD_mono hkl h)

/-- The one-shore form of the two-edge-cut index theorem. If one shore has an odd number of inner
edges, the other shore parity is forced when `G` has an even number of edges. If `G` has an odd
number of edges, both `G` and the opposite side closure have odd edge counts and hence index `⊤`.
No degree or connectivity hypothesis is needed. -/
theorem ecdIndex_twoEdgeCut_of_odd_inner {G : Graph α β} {A : Set α}
    (T : ProperTwoEdgeCutData G A) (hoddA : (G.innerEdges A).ncard % 2 = 1) :
    Graph.ecdIndex G = max (Graph.ecdIndex (sideClosure G A T.x₁_mem T.x₂_mem))
      (Graph.ecdIndex (sideClosure G (V(G) \ A) T.y₁_mem T.y₂_mem)) := by
  classical
  have hcount : Nat.card E(G) =
      (G.innerEdges A).ncard + (G.innerEdges (V(G) \ A)).ncard + 2 := by
    calc
      Nat.card E(G) = E(G).ncard := Nat.card_coe_set_eq _
      _ = _ := edge_ncard_eq_inner_shores_add_two T
  by_cases hEven : Even (Nat.card E(G))
  · have hBodd : (G.innerEdges (V(G) \ A)).ncard % 2 = 1 := by
      obtain ⟨m, hm⟩ := hEven
      omega
    let T' : ProperTwoEdgeCut G A :=
      { toProperTwoEdgeCutData := T, odd_left := hoddA, odd_right := hBodd }
    exact ecdIndex_twoEdgeCut T'
  · have hOdd : Odd (Nat.card E(G)) := Nat.not_even_iff_odd.mp hEven
    have hOdd' := hOdd
    obtain ⟨m, hm⟩ := hOdd
    have hB_even : Even (G.innerEdges (V(G) \ A)).ncard := by
      refine ⟨(G.innerEdges (V(G) \ A)).ncard / 2, ?_⟩
      omega
    have hBclosure_odd : Odd (Nat.card E(sideClosure G (V(G) \ A)
        T.y₁_mem T.y₂_mem)) := by
      rcases hB_even with ⟨n, hn⟩
      have hBcard := sideClosure_edge_card
        (T.finite_edges.subset (Graph.innerEdges_subset G (V(G) \ A)))
        T.y₁_mem T.y₂_mem
      refine ⟨n, ?_⟩
      rw [hBcard]
      omega
    have hnoG : ¬ ∃ k, Graph.HasKECD G k := by
      rintro ⟨k, hk⟩
      exact (no_ecd_of_odd_edge_card hOdd').2 k hk
    have hnoB : ¬ ∃ k, Graph.HasKECD (sideClosure G (V(G) \ A)
        T.y₁_mem T.y₂_mem) k := by
      rintro ⟨k, hk⟩
      exact (no_ecd_of_odd_edge_card hBclosure_odd).2 k hk
    have hnoG' : ∀ k, ¬ Graph.HasKECD G k := by simpa only [not_exists] using hnoG
    have hnoB' : ∀ k, ¬ Graph.HasKECD (sideClosure G (V(G) \ A)
        T.y₁_mem T.y₂_mem) k := by simpa only [not_exists] using hnoB
    have htopG : Graph.ecdIndex G = ⊤ := by
      simp [Graph.ecdIndex, hnoG']
    have htopB : Graph.ecdIndex (sideClosure G (V(G) \ A)
        T.y₁_mem T.y₂_mem) = ⊤ := by
      simp [Graph.ecdIndex, hnoB']
    simp [htopG, htopB]

/-- In particular, `G` has an ecd iff both side closures have one (paper P15, last sentence). -/
theorem exists_hasKECD_twoEdgeCut_iff {G : Graph α β} {A : Set α} (T : ProperTwoEdgeCut G A) :
    (∃ k, Graph.HasKECD G k) ↔ (∃ k, Graph.HasKECD (sideClosure G A T.x₁_mem T.x₂_mem) k) ∧
      (∃ k, Graph.HasKECD (sideClosure G (V(G) \ A) T.y₁_mem T.y₂_mem) k) := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨hA, hB⟩ := (hasKECD_iff_closures T k).mp hk
    exact ⟨⟨k, hA⟩, ⟨k, hB⟩⟩
  · rintro ⟨⟨k, hA⟩, ⟨l, hB⟩⟩
    refine ⟨max k l, (hasKECD_iff_closures T (max k l)).mpr ⟨Graph.hasKECD_mono (le_max_left k l) hA,
      Graph.hasKECD_mono (le_max_right k l) hB⟩⟩

/-- A graph has an ecd exactly when both side closures do, assuming only that one shore has an odd
number of inner edges. -/
theorem exists_hasKECD_twoEdgeCut_of_odd_inner_iff {G : Graph α β} {A : Set α}
    (T : ProperTwoEdgeCutData G A) (hoddA : (G.innerEdges A).ncard % 2 = 1) :
    (∃ k, Graph.HasKECD G k) ↔
      (∃ k, Graph.HasKECD (sideClosure G A T.x₁_mem T.x₂_mem) k) ∧
      (∃ k, Graph.HasKECD (sideClosure G (V(G) \ A) T.y₁_mem T.y₂_mem) k) := by
  classical
  have hcount : Nat.card E(G) =
      (G.innerEdges A).ncard + (G.innerEdges (V(G) \ A)).ncard + 2 := by
    calc
      Nat.card E(G) = E(G).ncard := Nat.card_coe_set_eq _
      _ = _ := edge_ncard_eq_inner_shores_add_two T
  by_cases hEven : Even (Nat.card E(G))
  · have hBodd : (G.innerEdges (V(G) \ A)).ncard % 2 = 1 := by
      obtain ⟨m, hm⟩ := hEven
      omega
    let T' : ProperTwoEdgeCut G A :=
      { toProperTwoEdgeCutData := T, odd_left := hoddA, odd_right := hBodd }
    exact exists_hasKECD_twoEdgeCut_iff T'
  · have hOdd : Odd (Nat.card E(G)) := Nat.not_even_iff_odd.mp hEven
    have hOdd' := hOdd
    obtain ⟨m, hm⟩ := hOdd
    have hB_even : Even (G.innerEdges (V(G) \ A)).ncard := by
      refine ⟨(G.innerEdges (V(G) \ A)).ncard / 2, ?_⟩
      omega
    have hBcard := sideClosure_edge_card
      (T.finite_edges.subset (Graph.innerEdges_subset G (V(G) \ A)))
      T.y₁_mem T.y₂_mem
    have hBclosure_odd : Odd (Nat.card E(sideClosure G (V(G) \ A)
        T.y₁_mem T.y₂_mem)) := by
      rcases hB_even with ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [hBcard]
      omega
    have hnoG : ¬ ∃ k, Graph.HasKECD G k := by
      rintro ⟨k, hk⟩
      exact (no_ecd_of_odd_edge_card hOdd').2 k hk
    have hnoB : ¬ ∃ k, Graph.HasKECD (sideClosure G (V(G) \ A)
        T.y₁_mem T.y₂_mem) k := by
      rintro ⟨k, hk⟩
      exact (no_ecd_of_odd_edge_card hBclosure_odd).2 k hk
    constructor
    · intro hG
      exact False.elim (hnoG hG)
    · rintro ⟨_, hB⟩
      exact False.elim (hnoB hB)

end MECD
