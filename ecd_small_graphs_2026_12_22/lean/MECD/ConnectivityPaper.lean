module

public import MECD.CutParity
public import MECD.CutVertex
public import MECD.ColoringCharacterization
public import MECD.EdgeInsertion
public import MECD.PoleNoEcd
public import MECD.PoleClosure
public import MECD.PoleOddPassage
public import MECD.TwoEdgeCut
public import MECD.TwoEdgeCutGlue
public import MECD.EdgeParity
public import MECD.PoleClosureReverse

@[expose] public section

/-!
# Section "Connectivity and the ecd index": statements in the form of the paper

* `not_properEdgeColouring_of_small_odd_boundary`: `prop:edge-cut-no-d-edge-colouring`.
* `cutVertex_not_properEdgeColouring`, `cutVertex_not_hasKECD`: `cor:cut-vertex-no-k-ecd`.
* `twoEdgeCut_hasKECD_iff`: `thm:two-edge-cut-decomposition`; `twoEdgeCut_ecdIndex_eq_max` and
  `twoEdgeCut_hasKECD_iff_of_four_dvd` are the consequences stated after it.
* `vertex_substitution_noECD`: `prop:odd-pole-substitution`, for graphs `H v` without an ecd.
-/

namespace MECD

open Graph

universe u v w z

variable {α : Type u} {β : Type v} {G : Graph α β}

/-! ### Auxiliary lemmas -/

/-- The number of edges at `x` is the degree of `x` (loopless graphs). -/
theorem ncard_inc_eq_degree [G.Loopless] (x : α) : {e : β | G.Inc e x}.ncard = G.degree x := by
  rw [← Nat.card_coe_set_eq]
  exact (Graph.degree_eq_incidence_card G x).symm

/-- A side closure has `|inner edges| + 1` edges. -/
theorem sideClosure_ncard_edges {G : Graph α β} {S : Set α} {x₁ x₂ : α}
    (hS : (G.innerEdges S).Finite) (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) :
    E(sideClosure G S hx₁ hx₂).ncard = (G.innerEdges S).ncard + 1 := by
  rw [← Nat.card_coe_set_eq]
  exact sideClosure_edge_card hS hx₁ hx₂

/-- The two-edge cut data seen from the other side `V(G) \ A`. -/
def ProperTwoEdgeCutData.swapSides {G : Graph α β} {A : Set α} (T : ProperTwoEdgeCutData G A) :
    ProperTwoEdgeCutData G (V(G) \ A) where
  e₁ := T.e₁
  e₂ := T.e₂
  x₁ := T.y₁
  x₂ := T.y₂
  y₁ := T.x₁
  y₂ := T.x₂
  link₁ := Graph.IsLink.symm T.link₁
  link₂ := Graph.IsLink.symm T.link₂
  edges_ne := T.edges_ne
  x₁_mem := T.y₁_mem
  x₂_mem := T.y₂_mem
  y₁_mem := ⟨T.subset T.x₁_mem, fun h => h.2 T.x₁_mem⟩
  y₂_mem := ⟨T.subset T.x₂_mem, fun h => h.2 T.x₂_mem⟩
  x_ne := T.y_ne
  y_ne := T.x_ne
  cut := fun e u v h h1 h2 =>
    ⟨fun hu => ⟨Graph.IsLink.right_mem h, fun hv => hu.2 ((T.cut e u v h h1 h2).mpr hv)⟩,
      fun hv => ⟨Graph.IsLink.left_mem h, fun hu => hv.2 ((T.cut e u v h h1 h2).mp hu)⟩⟩
  subset := Set.sdiff_subset
  finite_vertices := T.finite_vertices
  finite_edges := T.finite_edges
  loopless := T.loopless

/-- Side closures depend only on the vertex set, up to the membership proofs. -/
theorem sideClosure_congr {G : Graph α β} {S S' : Set α} (h : S = S') {x₁ x₂ : α}
    (h₁ : x₁ ∈ S) (h₂ : x₂ ∈ S) (h₁' : x₁ ∈ S') (h₂' : x₂ ∈ S') :
    sideClosure G S h₁ h₂ = sideClosure G S' h₁' h₂' := by
  subst h
  rfl

theorem compl_compl_of_subset {G : Graph α β} {A : Set α} (hA : A ⊆ V(G)) :
    V(G) \ (V(G) \ A) = A := by
  ext z
  simp [hA]

/-- Parity form, the side `A` having an odd number of inner edges. -/
theorem hasKECD_iff_of_odd_inner {G : Graph α β} {A : Set α} (T : ProperTwoEdgeCutData G A)
    (hoddA : (G.innerEdges A).ncard % 2 = 1) (k : ℕ) :
    G.HasKECD k ↔ (sideClosure G A T.x₁_mem T.x₂_mem).HasKECD k ∧
      (sideClosure G (V(G) \ A) T.y₁_mem T.y₂_mem).HasKECD k := by
  classical
  have hfinB : (G.innerEdges (V(G) \ A)).Finite :=
    T.finite_edges.subset (Graph.innerEdges_subset G (V(G) \ A))
  have hcount : E(G).ncard = (G.innerEdges A).ncard + (G.innerEdges (V(G) \ A)).ncard + 2 :=
    edge_ncard_eq_inner_shores_add_two T
  have hcardB : E(sideClosure G (V(G) \ A) T.y₁_mem T.y₂_mem).ncard =
      (G.innerEdges (V(G) \ A)).ncard + 1 :=
    sideClosure_ncard_edges hfinB _ _
  by_cases hEven : Even E(G).ncard
  · have hBodd : (G.innerEdges (V(G) \ A)).ncard % 2 = 1 := by
      have := Nat.even_iff.mp hEven
      omega
    let T' : ProperTwoEdgeCut G A :=
      { toProperTwoEdgeCutData := T, odd_left := hoddA, odd_right := hBodd }
    exact hasKECD_iff_closures T' k
  · have hEodd : E(G).ncard % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hEven)
    have hOdd : Odd (Nat.card E(G)) := by
      rw [Nat.card_coe_set_eq]
      exact Nat.odd_iff.mpr hEodd
    have hBclosureOdd : Odd (Nat.card E(sideClosure G (V(G) \ A) T.y₁_mem T.y₂_mem)) := by
      rw [Nat.card_coe_set_eq, hcardB]
      exact Nat.odd_iff.mpr (by omega)
    have hnoG : ¬ G.HasKECD k := fun h => (no_ecd_of_odd_edge_card hOdd).2 k h
    have hnoB : ¬ (sideClosure G (V(G) \ A) T.y₁_mem T.y₂_mem).HasKECD k :=
      fun h => (no_ecd_of_odd_edge_card hBclosureOdd).2 k h
    exact ⟨fun h => (hnoG h).elim, fun h => (hnoB h.2).elim⟩

/-- Parity form, the complementary side `V(G) \ A` having an odd number of inner edges. -/
theorem hasKECD_iff_of_odd_inner_right {G : Graph α β} {A : Set α} (T : ProperTwoEdgeCutData G A)
    (hoddB : (G.innerEdges (V(G) \ A)).ncard % 2 = 1) (k : ℕ) :
    G.HasKECD k ↔ (sideClosure G A T.x₁_mem T.x₂_mem).HasKECD k ∧
      (sideClosure G (V(G) \ A) T.y₁_mem T.y₂_mem).HasKECD k := by
  have hcompl := compl_compl_of_subset (G := G) T.subset
  have key := hasKECD_iff_of_odd_inner T.swapSides hoddB k
  have hc := sideClosure_congr (G := G) hcompl T.swapSides.y₁_mem T.swapSides.y₂_mem T.x₁_mem T.x₂_mem
  rw [hc] at key
  exact key.trans and_comm

/-- The ecd index form of the same splitting, with the side `V(G) \ A` having the odd count. -/
theorem ecdIndex_eq_max_of_odd_inner_right {G : Graph α β} {A : Set α}
    (T : ProperTwoEdgeCutData G A) (hoddB : (G.innerEdges (V(G) \ A)).ncard % 2 = 1) :
    G.ecdIndex = max (sideClosure G A T.x₁_mem T.x₂_mem).ecdIndex
      (sideClosure G (V(G) \ A) T.y₁_mem T.y₂_mem).ecdIndex := by
  have hcompl := compl_compl_of_subset (G := G) T.subset
  have key := ecdIndex_twoEdgeCut_of_odd_inner T.swapSides hoddB
  have hc := sideClosure_congr (G := G) hcompl T.swapSides.y₁_mem T.swapSides.y₂_mem T.x₁_mem T.x₂_mem
  rw [hc] at key
  rw [key]
  exact max_comm _ _

/-- If `X` is closed except at `v`, contains `x0`, and does not contain a vertex `y0` reached by a
walk from `x0`, then some vertex of `X` is joined to `v`. -/
theorem exists_link_to_of_closed {v : α} {X : Set α} {x0 y0 : α} (p : G.Walk x0 y0)
    (hX : ∀ x ∈ X, ∀ (e : β) (y : α), G.IsLink e x y → y ∈ X ∨ y = v)
    (hx0 : x0 ∈ X) (hy0 : y0 ∉ X) : ∃ x ∈ X, ∃ e : β, G.IsLink e x v := by
  by_contra hJ
  have hcl : ∀ x ∈ X, ∀ (e : β) (y : α), G.IsLink e x y → y ∈ X := by
    intro x hx e y h
    rcases hX x hx e y h with h1 | h1
    · exact h1
    · exact (hJ ⟨x, hx, e, h1 ▸ h⟩).elim
  exact hy0 (Graph.walk_stay hcl p hx0)

/-- The two sides of a cut vertex `v`: `A` the vertices reachable from `a` avoiding `v`, and `B` the
rest of `V(G) \ {v}`. -/
theorem cutVertex_split [G.Loopless] (hconn : G.Connected) {v : α}
    (hcut : IsCutVertex G v) :
    ∃ A B : Set α, A ⊆ V(G) ∧ B ⊆ V(G) ∧ v ∉ A ∧ v ∉ B ∧ Disjoint A B ∧
      (∀ x ∈ V(G), x ≠ v → x ∈ A ∨ x ∈ B) ∧
      (∀ x ∈ A, ∀ (e : β) (y : α), G.IsLink e x y → y ∈ A ∨ y = v) ∧
      (∀ x ∈ B, ∀ (e : β) (y : α), G.IsLink e x y → y ∈ B ∨ y = v) ∧
      (∃ x ∈ A, ∃ e : β, G.IsLink e x v) ∧ (∃ x ∈ B, ∃ e : β, G.IsLink e x v) := by
  classical
  obtain ⟨a, b, ha, hb, hav, hbv, hsep⟩ := hcut
  have hc : G.toSimpleGraph.Connected := hconn
  obtain ⟨pab⟩ := (Graph.Walk.nonempty_iff_reachable ha hb).mpr (hc.preconnected ⟨a, ha⟩ ⟨b, hb⟩)
  obtain ⟨pba⟩ := (Graph.Walk.nonempty_iff_reachable hb ha).mpr (hc.preconnected ⟨b, hb⟩ ⟨a, ha⟩)
  obtain ⟨A, hAdef⟩ : ∃ A : Set α, A = {x | ∃ p : G.Walk a x, v ∉ p.vertices} := ⟨_, rfl⟩
  have hmemA : ∀ x, x ∈ A ↔ ∃ p : G.Walk a x, v ∉ p.vertices := fun x => by rw [hAdef]; rfl
  obtain ⟨B, hBdef⟩ : ∃ B : Set α, B = {x | x ∈ V(G) ∧ x ≠ v ∧ x ∉ A} := ⟨_, rfl⟩
  have hmemB : ∀ x, x ∈ B ↔ x ∈ V(G) ∧ x ≠ v ∧ x ∉ A := fun x => by rw [hBdef]; rfl
  have hAV : ∀ x ∈ A, x ∈ V(G) := by
    intro x hx
    obtain ⟨p, _⟩ := (hmemA x).mp hx
    exact Graph.Walk.vertices_subset_vertexSet p ha x (Graph.Walk.finish_mem_vertices p)
  have haA : a ∈ A :=
    (hmemA a).mpr ⟨Graph.Walk.nil a, by simpa [Graph.Walk.vertices] using hav.symm⟩
  have hvA : v ∉ A := by
    intro hv
    obtain ⟨p, hp⟩ := (hmemA v).mp hv
    exact hp (Graph.Walk.finish_mem_vertices p)
  have hbA : b ∉ A := by
    intro hb'
    obtain ⟨p, hp⟩ := (hmemA b).mp hb'
    exact hp (hsep p)
  have hAclose : ∀ x ∈ A, ∀ (e : β) (y : α), G.IsLink e x y → y ∈ A ∨ y = v := by
    intro x hx e y h
    obtain ⟨p, hp⟩ := (hmemA x).mp hx
    by_cases hy : y = v
    · exact Or.inr hy
    · left
      refine (hmemA y).mpr ⟨p.append (Graph.Walk.cons e h (Graph.Walk.nil y)), fun hv => ?_⟩
      rw [Graph.Walk.mem_vertices_append] at hv
      rcases hv with hv | hv
      · exact hp hv
      · simp [Graph.Walk.vertices] at hv
        rcases hv with h1 | h1
        · exact hp (by rw [h1]; exact Graph.Walk.finish_mem_vertices p)
        · exact hy h1.symm
  have hBclose : ∀ x ∈ B, ∀ (e : β) (y : α), G.IsLink e x y → y ∈ B ∨ y = v := by
    intro x hx e y h
    obtain ⟨_, hxv, hxA⟩ := (hmemB x).mp hx
    by_cases hy : y = v
    · exact Or.inr hy
    · left
      refine (hmemB y).mpr ⟨h.inc_right.vertex_mem, hy, fun hyA => ?_⟩
      rcases hAclose y hyA e x h.symm with h1 | h1
      · exact hxA h1
      · exact hxv h1
  have hBcov : ∀ x ∈ V(G), x ≠ v → x ∈ A ∨ x ∈ B := by
    intro x hx hxv
    by_cases hxA : x ∈ A
    · exact Or.inl hxA
    · exact Or.inr ((hmemB x).mpr ⟨hx, hxv, hxA⟩)
  have hBV : ∀ x ∈ B, x ∈ V(G) := fun x hx => ((hmemB x).mp hx).1
  have hAB : ∀ x, x ∈ A → x ∈ B → False := fun x hx hxB => ((hmemB x).mp hxB).2.2 hx
  have hvB : v ∉ B := fun h => ((hmemB v).mp h).2.1 rfl
  have hJA : ∃ x ∈ A, ∃ e : β, G.IsLink e x v :=
    exists_link_to_of_closed (v := v) pab hAclose haA hbA
  have hJB : ∃ x ∈ B, ∃ e : β, G.IsLink e x v := by
    by_contra hJ
    have hcl : ∀ x ∈ B, ∀ (e : β) (y : α), G.IsLink e x y → y ∈ B := by
      intro x hx e y h
      rcases hBclose x hx e y h with h1 | h1
      · exact h1
      · exact (hJ ⟨x, hx, e, h1 ▸ h⟩).elim
    have hbB : b ∈ B := (hmemB b).mpr ⟨hb, hbv, hbA⟩
    exact hAB a haA (Graph.walk_stay hcl pba hbB)
  exact ⟨A, B, hAV, hBV, hvA, hvB, Set.disjoint_left.mpr (fun x hx hxB => hAB x hx hxB), hBcov,
    hAclose, hBclose, hJA, hJB⟩

/-- `prop:edge-cut-no-d-edge-colouring`. The set `S` may be all of `V(G)`. -/
theorem not_properEdgeColouring_of_small_odd_boundary [G.Loopless]
    (hE : E(G).Finite) {d : ℕ} (hreg : ∀ x ∈ V(G), G.degree x = d) {S : Set α} (hS : S ⊆ V(G))
    (hodd : Odd S.ncard) (hcut : (G.edgeBoundary S).ncard < d) :
    ¬ ∃ c : β → Fin d, ProperEdgeColoring G c := by
  have hodd' : Odd (Nat.card S) := by
    rw [Nat.card_coe_set_eq]
    exact hodd
  refine not_properEdgeColouring_of_small_odd_cut hreg (hE.subset (Graph.edgeBoundary_subset S))
    hcut hS hodd' ?_
  intro x hx y e h
  rw [Graph.deleteEdges_isLink] at h
  by_contra hy
  exact h.2 ⟨x, hx, y, hy, h.1⟩

/-- `cor:cut-vertex-no-k-ecd`, first assertion. -/
theorem cutVertex_not_properEdgeColouring [G.Loopless] (hconn : G.Connected) (hV : V(G).Finite)
    (hE : E(G).Finite) {d : ℕ} (hreg : ∀ x ∈ V(G), G.degree x = d) {v : α}
    (hv : IsCutVertex G v) : ¬ ∃ c : β → Fin d, ProperEdgeColoring G c := by
  classical
  obtain ⟨A, B, hAV, hBV, hvA, hvB, hdisj, hcover, hAclose, hBclose,
    ⟨xA, hxA, eA, hlA⟩, ⟨xB, hxB, eB, hlB⟩⟩ := cutVertex_split hconn hv
  have hvV : v ∈ V(G) := hlA.right_mem
  have hinc : {e : β | G.Inc e v}.Finite :=
    hE.subset (fun e (he : G.Inc e v) => he.edge_mem)
  have hdeg_v : {e : β | G.Inc e v}.ncard = d := by
    rw [ncard_inc_eq_degree v]
    exact hreg v hvV
  have hdpos : 0 < d := by
    rw [← hdeg_v]
    exact (Set.ncard_pos hinc).mpr ⟨eA, hlA.inc_right⟩
  have hxAB : xA ∉ B := fun h => Set.disjoint_left.mp hdisj hxA h
  have hxBA : xB ∉ A := fun h => Set.disjoint_left.mp hdisj h hxB
  -- a side closed except at `v`, with an edge from `v` to the other side, has boundary below `d`
  have hbd : ∀ (S : Set α), v ∉ S → (∀ x ∈ S, ∀ (e : β) (y : α), G.IsLink e x y → y ∈ S ∨ y = v) →
      ∀ (x0 : α) (e0 : β), G.IsLink e0 x0 v → x0 ∉ S → (G.edgeBoundary S).ncard < d := by
    intro S hvS hclS x0 e0 hl0 hx0S
    rw [← hdeg_v]
    have hsub : G.edgeBoundary S ⊆ {e : β | G.Inc e v} := by
      rintro e ⟨x, hx, y, hy, hl⟩
      rcases hclS x hx e y hl with h | h
      · exact absurd h hy
      · rw [h] at hl
        exact hl.inc_right
    refine Set.ncard_lt_ncard ?_ hinc
    rw [Set.ssubset_iff_of_subset hsub]
    refine ⟨e0, hl0.inc_right, fun h => ?_⟩
    rcases (Graph.mem_edgeBoundary_iff_of_isLink G hl0 S).mp h with h' | h'
    · exact hx0S h'.1
    · exact hvS h'.1
  have hboundV : G.edgeBoundary V(G) = ∅ := by
    ext e
    constructor
    · rintro ⟨x, hx, y, hy, hl⟩
      exact absurd hl.right_mem hy
    · intro h
      simp at h
  by_cases hAodd : A.ncard % 2 = 1
  · exact not_properEdgeColouring_of_small_odd_boundary hE hreg hAV
      (Nat.odd_iff.mpr hAodd) (hbd A hvA hAclose xB eB hlB hxBA)
  by_cases hBodd : B.ncard % 2 = 1
  · exact not_properEdgeColouring_of_small_odd_boundary hE hreg hBV
      (Nat.odd_iff.mpr hBodd) (hbd B hvB hBclose xA eA hlA hxAB)
  -- both sides even: `V(G) = {v} ∪ A ∪ B` has odd order
  have hvAB : v ∉ A ∪ B := by simp [hvA, hvB]
  have hVeq : V(G) = insert v (A ∪ B) := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_union]
    constructor
    · intro hx
      by_cases hxv : x = v
      · exact Or.inl hxv
      · exact Or.inr (hcover x hx hxv)
    · rintro (h | h | h)
      · rw [h]
        exact hvV
      · exact hAV h
      · exact hBV h
  have hcardV : V(G).ncard = A.ncard + B.ncard + 1 := by
    rw [hVeq, Set.ncard_insert_of_notMem hvAB ((hV.subset hAV).union (hV.subset hBV)),
      Set.ncard_union_eq hdisj (hV.subset hAV) (hV.subset hBV)]
  exact not_properEdgeColouring_of_small_odd_boundary (S := V(G)) hE hreg subset_rfl
    (Nat.odd_iff.mpr (by omega)) (by rw [hboundV, Set.ncard_empty]; exact hdpos)

/-- `cor:cut-vertex-no-k-ecd`, second assertion. -/
theorem cutVertex_not_hasKECD [G.Loopless] (hconn : G.Connected) (hV : V(G).Finite)
    (hE : E(G).Finite) {k : ℕ} (hreg : ∀ x ∈ V(G), G.degree x = 2 * k) {v : α}
    (hv : IsCutVertex G v) : ¬ G.HasKECD k := by
  rintro hk
  obtain ⟨A, B, hAV, hBV, hvA, hvB, hdisj, hcover, hAclose, hBclose,
    ⟨xA, hxA, eA, hlA⟩, ⟨xB, hxB, eB, hlB⟩⟩ := cutVertex_split hconn hv
  have hvV : v ∈ V(G) := hlA.right_mem
  have hinc : {e : β | G.Inc e v}.Finite :=
    hE.subset (fun e (he : G.Inc e v) => he.edge_mem)
  have hk0 : 0 < 2 * k := by
    have hpos : 0 < {e : β | G.Inc e v}.ncard := (Set.ncard_pos hinc).mpr ⟨eA, hlA.inc_right⟩
    rw [ncard_inc_eq_degree v, hreg v hvV] at hpos
    exact hpos
  obtain ⟨f, hf⟩ := hasKECD_implies_localECDColouring hk
  obtain ⟨c, hclt, hpc⟩ := properColouring_of_localECDColouring hf
  refine cutVertex_not_properEdgeColouring hconn hV hE hreg hv
    ⟨fun e => ⟨c e % (2 * k), Nat.mod_lt _ hk0⟩, fun x e e' he he' hne hcc => ?_⟩
  have h1 : c e % (2 * k) = c e' % (2 * k) := congrArg Fin.val hcc
  rw [Nat.mod_eq_of_lt (hclt e he.edge_mem), Nat.mod_eq_of_lt (hclt e' he'.edge_mem)] at h1
  exact hpc x e e' he he' hne h1

/-- `thm:two-edge-cut-decomposition`: if at least one closure has an even number of edges, then `G`
has a `k`-ecd iff both closures do. (The statement holds for `k = 0` as well.) -/
theorem twoEdgeCut_hasKECD_iff {A : Set α} (T : ProperTwoEdgeCutData G A)
    (hpar : Even E(sideClosure G A T.x₁_mem T.x₂_mem).ncard ∨
      Even E(sideClosure G (V(G) \ A) T.y₁_mem T.y₂_mem).ncard) (k : ℕ) :
    G.HasKECD k ↔ (sideClosure G A T.x₁_mem T.x₂_mem).HasKECD k ∧
      (sideClosure G (V(G) \ A) T.y₁_mem T.y₂_mem).HasKECD k := by
  have hfinA : (G.innerEdges A).Finite := T.finite_edges.subset (Graph.innerEdges_subset G A)
  have hfinB : (G.innerEdges (V(G) \ A)).Finite :=
    T.finite_edges.subset (Graph.innerEdges_subset G (V(G) \ A))
  rcases hpar with hE | hE
  · rw [sideClosure_ncard_edges hfinA] at hE
    exact hasKECD_iff_of_odd_inner T (by have := Nat.even_iff.mp hE; omega) k
  · rw [sideClosure_ncard_edges hfinB] at hE
    exact hasKECD_iff_of_odd_inner_right T (by have := Nat.even_iff.mp hE; omega) k

/-- The index form of `twoEdgeCut_hasKECD_iff`. -/
theorem twoEdgeCut_ecdIndex_eq_max {A : Set α} (T : ProperTwoEdgeCutData G A)
    (hpar : Even E(sideClosure G A T.x₁_mem T.x₂_mem).ncard ∨
      Even E(sideClosure G (V(G) \ A) T.y₁_mem T.y₂_mem).ncard) :
    G.ecdIndex = max (sideClosure G A T.x₁_mem T.x₂_mem).ecdIndex
      (sideClosure G (V(G) \ A) T.y₁_mem T.y₂_mem).ecdIndex := by
  have hfinA : (G.innerEdges A).Finite := T.finite_edges.subset (Graph.innerEdges_subset G A)
  have hfinB : (G.innerEdges (V(G) \ A)).Finite :=
    T.finite_edges.subset (Graph.innerEdges_subset G (V(G) \ A))
  rcases hpar with hE | hE
  · rw [sideClosure_ncard_edges hfinA] at hE
    exact ecdIndex_twoEdgeCut_of_odd_inner T (by have := Nat.even_iff.mp hE; omega)
  · rw [sideClosure_ncard_edges hfinB] at hE
    exact ecdIndex_eq_max_of_odd_inner_right T (by have := Nat.even_iff.mp hE; omega)

/-- The parity condition holds when all degrees are divisible by four. -/
theorem twoEdgeCut_hasKECD_iff_of_four_dvd {A : Set α} (T : ProperTwoEdgeCutData G A)
    (hdeg : ∀ x ∈ V(G), 4 ∣ G.degree x) (k : ℕ) :
    G.HasKECD k ↔ (sideClosure G A T.x₁_mem T.x₂_mem).HasKECD k ∧
      (sideClosure G (V(G) \ A) T.y₁_mem T.y₂_mem).HasKECD k := by
  have hT := T.of_fourDivisibleDegrees hdeg
  have hfinA : (G.innerEdges A).Finite := T.finite_edges.subset (Graph.innerEdges_subset G A)
  have hodd := hT.odd_left
  exact twoEdgeCut_hasKECD_iff T
    (Or.inl (by
      rw [sideClosure_ncard_edges hfinA]
      exact Nat.even_iff.mpr (by omega))) k

/-- `prop:odd-pole-substitution`: every vertex `a ≠ u` of the 4-regular graph `B` is replaced by the
4-pole `H a - w a`, where `H a` is 4-regular without an ecd and `w a` has four distinct neighbours.
The edges at `a` are attached to these neighbours bijectively by `att a`. -/
theorem vertex_substitution_noECD {W : Type w} {F : Type z} (B : Graph α β) [B.Loopless] {u : α}
    (hu : u ∈ V(B)) (hdeg : ∀ a ∈ V(B), B.degree a = 4) (H : α → Graph W F) (w : α → W)
    (hloop : ∀ a ∈ V(B) \ {u}, (H a).Loopless) (hHV : ∀ a ∈ V(B) \ {u}, V(H a).Finite)
    (hHE : ∀ a ∈ V(B) \ {u}, E(H a).Finite)
    (hHdeg : ∀ a ∈ V(B) \ {u}, ∀ x ∈ V(H a), (H a).degree x = 4)
    (hw : ∀ a ∈ V(B) \ {u}, w a ∈ V(H a))
    (hnbr : ∀ a ∈ V(B) \ {u}, {x | (H a).Adj (w a) x}.ncard = 4)
    (hno : ∀ a ∈ V(B) \ {u}, ¬ Nonempty (EvenCycleDecomposition (H a)))
    (att : α → β → W)
    (hatt : ∀ a ∈ V(B) \ {u}, Set.BijOn (att a) {e | B.Inc e a} {x | (H a).Adj (w a) x})
    (hmem : ∀ a ∈ V(B) \ {u}, ∀ e, B.Inc e a →
      att a e ∈ V((H a).induce (V(H a) \ {w a}))) :
    ¬ Nonempty (EvenCycleDecomposition
      (pieceSubst B (V(B) \ {u}) (fun a => (H a).induce (V(H a) \ {w a})) att hmem)) := by
  have hS : V(B) \ {u} = {a | a ∈ V(B) ∧ a ≠ u} := by
    ext a
    simp
  have hodd : ∀ a ∈ V(B) \ {u}, MECD.HasOddPassage ((H a).induce (V(H a) \ {w a}))
      {x | ∃ e, B.Inc e a ∧ att a e = x} := by
    intro a ha
    have := hloop a ha
    have himg : att a '' {e | B.Inc e a} = {x | (H a).Adj (w a) x} := (hatt a ha).image_eq
    have hTset : {x | ∃ e, B.Inc e a ∧ att a e = x} = {x | (H a).Adj (w a) x} := by
      rw [← himg]
      ext x
      exact Iff.rfl
    rw [hTset]
    exact (hasOddPassage_iff_noECD (hHV a ha) (hHE a ha) (hHdeg a ha) (hw a ha) (hnbr a ha)).mpr
      (hno a ha)
  have hinj : ∀ a ∈ V(B) \ {u}, ∀ e e', B.Inc e a → B.Inc e' a → att a e = att a e' → e = e' :=
    fun a ha _ _ h h' heq => (hatt a ha).injOn h h' heq
  rintro ⟨D⟩
  have hnoEcd := PoleNoEcd.no_ecd B hu hdeg hS (Q := fun a => (H a).induce (V(H a) \ {w a}))
    (att := att) (hatt := hmem) hinj hodd
  exact IsEmpty.false D

end MECD
