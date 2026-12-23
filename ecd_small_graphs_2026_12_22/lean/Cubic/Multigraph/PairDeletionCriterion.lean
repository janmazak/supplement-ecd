module
public import Cubic.Multigraph.VertexDeletionParity
public import Cubic.Multigraph.Connectivity
@[expose] public section

/-!
# Pair-deletion criterion for simplicity and 2-connectivity (graph case)

Graph case of `rr:pair-deletion-criterion`: for a loopless cubic multigraph `G` that is not
three-edge-colourable and whose deletions `G - {u,v}` are three-edge-colourable for all distinct
vertices `u, v`, the graph `G` is simple and 2-connected.

Helpers in this file:
* `Graph.mem_edgeBoundary_of_inc`, `Graph.inside_iff_ne`: edges leaving a vertex set.
* `Graph.delColourable_of_closed`: colourings of `G - S1` and `G - S2`, living on the two sides of
  a closed vertex partition, glue to a colouring of `G`.
* `Graph.odd_card_of_edgeBoundary`: a vertex set whose edge boundary is a single edge is odd.
-/

namespace Graph

section Helpers

open scoped Classical

variable {α β : Type*} {G : Graph α β}

private lemma not_mem_pair {u v y : α} (h1 : y ≠ u) (h2 : y ≠ v) : y ∉ ({u, v} : Set α) :=
  fun hm => (Set.mem_insert_iff.1 hm).elim h1 (fun h => h2 (Set.mem_singleton_iff.1 h))

theorem card_inc_three [G.Loopless] (hfin : E(G).Finite) (hcub : ∀ x ∈ V(G), G.degree x = 3)
    {x : α} (hx : x ∈ V(G)) :
    (hfin.toFinset.filter (fun e => G.Inc e x)).card = 3 := by
  have h := natCard_subtype_eq_card_finset_filter hfin.toFinset (fun e => G.Inc e x)
    (fun e h => (Set.Finite.mem_toFinset hfin).2 h.edge_mem)
  rw [← h, ← degree_eq_incidence_card]
  exact hcub x hx

/-- Two ends of one edge lie on the same side of a closed partition. -/
theorem side_link {A : Set α} (hcl : ∀ e x y, G.IsLink e x y → (x ∈ A ↔ y ∈ A))
    {e : β} {x w : α} (hx : G.Inc e x) (hw : G.Inc e w) : (x ∈ A ↔ w ∈ A) := by
  obtain ⟨z, hz⟩ := hx
  rcases hw.eq_or_eq_of_isLink hz with h | h
  · rw [h]
  · rw [h]
    exact hcl e x z hz

/-- An edge with an end in `S` and an end outside `S` lies in the edge boundary of `S`. -/
theorem mem_edgeBoundary_of_inc {S : Set α} {e : β} {x y : α} (hx : x ∈ S) (hy : y ∉ S)
    (hi : G.Inc e x) (hiy : G.Inc e y) : e ∈ G.edgeBoundary S := by
  obtain ⟨z, hz⟩ := hi
  show ∃ x ∈ S, ∃ y ∉ S, G.IsLink e x y
  rcases hiy.eq_or_eq_of_isLink hz with h | h
  · rw [h] at hy
    exact absurd hx hy
  · exact ⟨x, hx, y, hy, by rw [h]; exact hz⟩

/-- For an edge `f` at a vertex `x ∈ S`, all ends of `f` lie in `S` exactly when `f` is not the
unique boundary edge `e`. -/
theorem inside_iff_ne {S : Set α} {e f : β} (hS : G.edgeBoundary S = {e}) {x : α}
    (hxS : x ∈ S) (hfx : G.Inc f x) :
    (∀ y, G.Inc f y → y ∈ S) ↔ f ≠ e := by
  constructor
  · rintro hin rfl
    have he : f ∈ G.edgeBoundary S := by rw [hS]; exact Set.mem_singleton f
    obtain ⟨x0, _, y, hy, hl⟩ := he
    exact hy (hin y hl.inc_right)
  · intro hne y hy
    by_contra hyS
    have hmem := mem_edgeBoundary_of_inc hxS hyS hfx hy
    rw [hS] at hmem
    exact hne (Set.mem_singleton_iff.1 hmem)

/-- **Gluing.** Let `A` be closed under edge incidence (no edge joins `A` to its complement).
A colouring of `G - S1` with `S1` disjoint from `A`, and a colouring of `G - S2` with `S2 ⊆ A`,
together colour `G`: edges with an end in `A` take the first colouring, the others the second. -/
theorem delColourable_of_closed [G.Loopless] {A : Set α}
    (hcl : ∀ e x y, G.IsLink e x y → (x ∈ A ↔ y ∈ A))
    {S1 S2 : Set α} {c1 c2 : β → Fin 3}
    (hc1 : G.IsDelColouring S1 c1) (hS1 : ∀ x ∈ S1, x ∉ A)
    (hc2 : G.IsDelColouring S2 c2) (hS2 : ∀ x ∈ S2, x ∈ A) :
    G.DelColourable ∅ := by
  classical
  refine ⟨fun e => if ∃ x ∈ A, G.Inc e x then c1 e else c2 e, ?_⟩
  intro x hx _
  refine ⟨fun e _ => G.not_isLoopAt e x, fun e he f hf hie hif hcef => ?_⟩
  have hfE : f ∈ G.avoidEdges ∅ := hf
  by_cases hxA : x ∈ A
  · have hieA : ∃ w ∈ A, G.Inc e w := ⟨x, hxA, hie⟩
    have hifA : ∃ w ∈ A, G.Inc f w := ⟨x, hxA, hif⟩
    simp only [ite_eq_left hieA, ite_eq_left hifA] at hcef
    have hxS1 : x ∉ S1 := fun h => hS1 x h hxA
    refine (hc1 x hx hxS1).2 e ⟨he.1, fun w hw hiw => ?_⟩ f ⟨hf.1, fun w hw hiw => ?_⟩ hie hif hcef
    · exact hS1 w hw ((side_link hcl hie hiw).1 hxA)
    · exact hS1 w hw ((side_link hcl hif hiw).1 hxA)
  · have hieA : ¬ ∃ w ∈ A, G.Inc e w := fun ⟨w, hw, hiw⟩ => hxA ((side_link hcl hie hiw).2 hw)
    have hifA : ¬ ∃ w ∈ A, G.Inc f w := fun ⟨w, hw, hiw⟩ => hxA ((side_link hcl hif hiw).2 hw)
    simp only [ite_eq_right hieA, ite_eq_right hifA] at hcef
    refine (hc2 x hx (fun h => hxA (hS2 x h))).2 e ⟨he.1, fun w hw hiw => ?_⟩ f
      ⟨hf.1, fun w hw hiw => ?_⟩ hie hif hcef
    · exact hxA ((side_link hcl hie hiw).2 (hS2 w hw))
    · exact hxA ((side_link hcl hif hiw).2 (hS2 w hw))

/-- **Parity of a single-edge boundary.** If the edge boundary of `S` is the single edge `e`, the
number of vertices of `S` is odd. The sum of selected degrees over the edges inside `S` gives
`2 |inside|`, while each vertex of `S` has three incidences, one of them on `e` for one endpoint. -/
theorem odd_card_of_edgeBoundary [G.Loopless] (hfin : E(G).Finite)
    (hcub : ∀ x ∈ V(G), G.degree x = 3) {S : Set α} {e : β} (hS : G.edgeBoundary S = {e})
    (F : Finset α) (hF : ∀ x, x ∈ F ↔ x ∈ V(G) ∧ x ∈ S) : Odd F.card := by
  obtain ⟨s0, hs0, t0, ht0, hl0⟩ : ∃ s0 ∈ S, ∃ t0 ∉ S, G.IsLink e s0 t0 := by
    have he : e ∈ G.edgeBoundary S := by rw [hS]; exact Set.mem_singleton e
    exact he
  set K : Set β := {f | f ∈ E(G) ∧ ∀ y, G.Inc f y → y ∈ S} with hK
  have hKfin : K.Finite := hfin.subset (fun f hf => hf.1)
  have hKV : ∀ f ∈ K, ∀ x, G.Inc f x → x ∈ F := fun f hf x hx =>
    (hF x).2 ⟨hx.vertex_mem, hf.2 x hx⟩
  have hsum := sum_selectedDegree_of_endpoints (G := G) (S := K) (fun f hf => hf.1) hKfin F hKV
  have hper : ∀ x ∈ F, G.selectedDegree K x + (if G.Inc e x then 1 else 0) = 3 := by
    intro x hx
    obtain ⟨hxV, hxS⟩ := (hF x).1 hx
    have hE3 := card_inc_three hfin hcub hxV
    have hq : (hKfin.toFinset.filter (fun f => G.Inc f x)) =
        ((hfin.toFinset.filter (fun f => G.Inc f x)).filter
          (fun f => ∀ y, G.Inc f y → y ∈ S)) := by
      ext f
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, hK, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hfE, hQ⟩, hix⟩
        exact ⟨⟨hfE, hix⟩, hQ⟩
      · rintro ⟨⟨hfE, hix⟩, hQ⟩
        exact ⟨⟨hfE, hQ⟩, hix⟩
    have hpart := Finset.card_filter_add_card_filter_not (s := hfin.toFinset.filter
      (fun f => G.Inc f x)) (p := fun f => ∀ y, G.Inc f y → y ∈ S)
    have hnq : ((hfin.toFinset.filter (fun f => G.Inc f x)).filter
        (fun f => ¬ ∀ y, G.Inc f y → y ∈ S)).card = if G.Inc e x then 1 else 0 := by
      by_cases hie : G.Inc e x
      · rw [ite_eq_left hie]
        apply Finset.card_eq_one.2
        refine ⟨e, ?_⟩
        ext f
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, hix⟩, hnQ⟩
          by_contra hne
          exact hnQ ((inside_iff_ne hS hxS hix).2 hne)
        · rintro rfl
          refine ⟨⟨hie.edge_mem, hie⟩, fun hQ => ?_⟩
          exact ((inside_iff_ne hS hxS hie).1 hQ) rfl
      · rw [ite_eq_right hie]
        apply Finset.card_eq_zero.2
        apply Finset.filter_eq_empty_iff.2
        rintro f hf hnQ
        obtain ⟨_, hix⟩ := Finset.mem_filter.1 hf
        have hfe : f = e := by
          by_contra hne
          exact hnQ ((inside_iff_ne hS hxS hix).2 hne)
        exact hie (hfe ▸ hix)
    rw [selectedDegree_eq_card hKfin x, hq]
    omega
  have hfilt : F.filter (fun x => G.Inc e x) = {s0} := by
    ext x
    rw [Finset.mem_filter, hF, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hxS⟩, hix⟩
      rcases hix.eq_or_eq_of_isLink hl0 with h | h
      · exact h
      · exact absurd (h ▸ hxS) ht0
    · rintro rfl
      exact ⟨⟨hl0.inc_left.vertex_mem, hs0⟩, hl0.inc_left⟩
  have hsum2 : ∑ x ∈ F, (if G.Inc e x then 1 else 0) = 1 := by
    rw [← Finset.card_filter, hfilt, Finset.card_singleton]
  have hall := Finset.sum_congr rfl hper
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hsum2, hsum] at hall
  exact Nat.odd_iff.2 (by omega)

/-- **Bridge contradiction.** If the edge boundary of `S` is the single edge `e` with end `s ∈ S`,
then deleting two vertices `p, q ∈ S \ {s}` leaves no three-edge-colouring. The complement `T` of
`S` keeps all its incidences except the boundary edge, so every colour class is a perfect
matching of `T` apart from `e`: `|T| ≡ [colour of e = k] (mod 2)` for each colour `k`, while
`|T|` is odd. -/
theorem not_delColourable_of_bridge [G.Loopless] (hfin : E(G).Finite)
    (hcub : ∀ x ∈ V(G), G.degree x = 3) (FV : Finset α) (hFV : ∀ x, x ∈ FV ↔ x ∈ V(G))
    {S : Set α} {e : β} (hS : G.edgeBoundary S = {e}) {s : α} (hs : s ∈ S) (hes : G.Inc e s)
    {p q : α} (hp : p ∈ S) (hq : q ∈ S) (hps : p ≠ s) (hqs : q ≠ s) :
    ¬ G.DelColourable {p, q} := by
  rintro ⟨c, hc⟩
  obtain ⟨x0, hx0, t, ht, hl⟩ : ∃ x0 ∈ S, ∃ t ∉ S, G.IsLink e x0 t := by
    have he : e ∈ G.edgeBoundary S := by rw [hS]; exact Set.mem_singleton e
    exact he
  have hsx0 : s = x0 := by
    rcases hes.eq_or_eq_of_isLink hl with h | h
    · exact h
    · exact absurd (h ▸ hs) ht
  have uniqS : ∀ z, G.Inc e z → z ∈ S → z = s := by
    intro z hz hzS
    rcases hz.eq_or_eq_of_isLink hl with h | h
    · rw [h, hsx0]
    · exact absurd (h ▸ hzS) ht
  have hcompl : G.edgeBoundary Sᶜ = {e} := by
    rw [edgeBoundary_compl]
    exact hS
  set FT := FV.filter (fun x => x ∉ S) with hFT
  have hFTmem : ∀ x, x ∈ FT ↔ x ∈ V(G) ∧ x ∈ Sᶜ := by
    intro x
    rw [hFT, Finset.mem_filter, hFV]
    simp
  have hodd : Odd FT.card := odd_card_of_edgeBoundary hfin hcub hcompl FT hFTmem
  have hFTV : ∀ x ∈ FT, x ∈ V(G) ∧ x ∉ S := fun x hx => (hFTmem x).1 hx
  -- every edge at a vertex of `T` avoids `{p, q}`
  have hav : ∀ x ∈ FT, ∀ f, G.Inc f x → f ∈ G.avoidEdges {p, q} := by
    intro x hx f hfx
    refine ⟨hfx.edge_mem, ?_⟩
    intro w hw hfw
    have hwS : w ∈ S := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact hp
      · exact hq
    have hws : w ≠ s := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact hps
      · exact hqs
    have hbd := mem_edgeBoundary_of_inc hwS (hFTV x hx).2 hfw hfx
    rw [hS] at hbd
    have hfe : f = e := Set.mem_singleton_iff.1 hbd
    exact hws (uniqS w (hfe ▸ hfw) hwS)
  -- the three edges at a vertex of `T` have three distinct colours
  have hEx : ∀ x ∈ FT, ∀ k : Fin 3,
      ((hfin.toFinset.filter (fun f => G.Inc f x)).filter (fun f => c f = k)).card = 1 := by
    intro x hx k
    obtain ⟨hxV, hxS⟩ := hFTV x hx
    have hxpq : x ∉ ({p, q} : Set α) :=
      not_mem_pair (fun h => hxS (by rw [h]; exact hp)) (fun h => hxS (by rw [h]; exact hq))
    have hinj : ∀ f ∈ hfin.toFinset.filter (fun f => G.Inc f x),
        ∀ g ∈ hfin.toFinset.filter (fun f => G.Inc f x), c f = c g → f = g := by
      intro f hf g hg hcfg
      exact (hc x hxV hxpq).2 f (hav x hx f (Finset.mem_filter.1 hf).2) g
        (hav x hx g (Finset.mem_filter.1 hg).2) (Finset.mem_filter.1 hf).2
        (Finset.mem_filter.1 hg).2 hcfg
    have h3 := card_inc_three hfin hcub hxV
    have hle : ∀ j : Fin 3, ((hfin.toFinset.filter (fun f => G.Inc f x)).filter
        (fun f => c f = j)).card ≤ 1 := by
      intro j
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [Finset.mem_filter] at ha hb
      exact hinj a ha.1 b hb.1 (ha.2.trans hb.2.symm)
    have hfib := Finset.card_eq_sum_card_fiberwise (f := c)
      (s := hfin.toFinset.filter (fun f => G.Inc f x)) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    simp only [Fin.sum_univ_three] at hfib
    have h0 := hle 0
    have h1 := hle 1
    have h2 := hle 2
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by fin_cases k <;> simp) with rfl | rfl | rfl <;> omega
  -- the sets of edges of each colour lying inside `T`
  set KT : Fin 3 → Set β := fun k => {f | f ∈ E(G) ∧ c f = k ∧ ∀ y, G.Inc f y → y ∉ S} with hKT
  have hKTfin : ∀ k, (KT k).Finite := fun k => hfin.subset (fun f hf => hf.1)
  have hfiltT : FT.filter (fun x => G.Inc e x) = {t} := by
    ext x
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hxFT, hix⟩
      rcases hix.eq_or_eq_of_isLink hl with h | h
      · exact absurd (h ▸ hx0) (hFTV x hxFT).2
      · exact h
    · intro hxt
      rw [hxt]
      exact ⟨(hFTmem t).2 ⟨hl.inc_right.vertex_mem, ht⟩, hl.inc_right⟩
  -- local count: at `x ∈ T`, the colour-`k` edges inside `T` plus the boundary edge give one
  have hloc : ∀ x ∈ FT, ∀ k, G.selectedDegree (KT k) x +
      (if G.Inc e x ∧ c e = k then 1 else 0) = 1 := by
    intro x hx k
    obtain ⟨hxV, hxS⟩ := hFTV x hx
    have hcard := hEx x hx k
    rw [selectedDegree_eq_card (hKTfin k) x]
    have hsel : ((hKTfin k).toFinset.filter (fun f => G.Inc f x)) =
        (((hfin.toFinset.filter (fun f => G.Inc f x)).filter (fun f => c f = k)).filter
          (fun f => ¬ f = e)) := by
      ext f
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, hKT, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hfE, hck, hin⟩, hfx⟩
        refine ⟨⟨⟨hfE, hfx⟩, hck⟩, ?_⟩
        rintro rfl
        exact hin s hes hs
      · rintro ⟨⟨⟨hfE, hfx⟩, hck⟩, hne⟩
        refine ⟨⟨hfE, hck, fun y hy hyS => hne ?_⟩, hfx⟩
        have hb := mem_edgeBoundary_of_inc hyS hxS hy hfx
        rw [hS] at hb
        exact Set.mem_singleton_iff.1 hb
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (hfin.toFinset.filter (fun f => G.Inc f x)).filter (fun f => c f = k))
      (p := fun f => f = e)
    have hfilt_e : (((hfin.toFinset.filter (fun f => G.Inc f x)).filter (fun f => c f = k)).filter
        (fun f => f = e)).card = if G.Inc e x ∧ c e = k then 1 else 0 := by
      by_cases hm : G.Inc e x ∧ c e = k
      · have hmem : e ∈ (hfin.toFinset.filter (fun f => G.Inc f x)).filter (fun f => c f = k) :=
          Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset hfin).2 hm.1.edge_mem,
            hm.1⟩, hm.2⟩
        rw [ite_eq_left hm]
        apply Finset.card_eq_one.2
        refine ⟨e, ?_⟩
        ext f
        constructor
        · intro h
          exact Finset.mem_singleton.2 (Finset.mem_filter.1 h).2
        · intro h
          rw [Finset.mem_singleton.1 h]
          exact Finset.mem_filter.2 ⟨hmem, rfl⟩
      · rw [ite_eq_right hm]
        apply Finset.card_eq_zero.2
        apply Finset.filter_eq_empty_iff.2
        intro f hf hfe
        rw [hfe] at hf
        exact hm ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 hf).1).2, (Finset.mem_filter.1 hf).2⟩
    rw [hsel]
    omega
  -- summing over `T`: twice the inside count plus the boundary indicator equals `|T|`
  have hsumk : ∀ k, 2 * (hKTfin k).toFinset.card + (if c e = k then 1 else 0) = FT.card := by
    intro k
    have hH := sum_selectedDegree_of_endpoints (G := G) (S := KT k) (fun f hf => hf.1)
      (hKTfin k) FT (by
        intro f hf x hx
        exact (hFTmem x).2 ⟨hx.vertex_mem, fun hxS => hf.2.2 x hx hxS⟩)
    have hsumite : ∑ x ∈ FT, (if G.Inc e x ∧ c e = k then 1 else 0) =
        if c e = k then 1 else 0 := by
      by_cases hk : c e = k
      · rw [ite_eq_left hk]
        simp only [hk, and_true]
        rw [← Finset.card_filter, hfiltT, Finset.card_singleton]
      · rw [ite_eq_right hk]
        apply Finset.sum_eq_zero
        intro x _
        rw [ite_eq_right (fun h => hk h.2)]
    have hall := Finset.sum_congr rfl (fun x hx => hloc x hx k)
    rw [Finset.sum_add_distrib, hH, hsumite, Finset.sum_const, smul_eq_mul, mul_one] at hall
    exact hall
  -- choose a colour different from the colour of `e`
  have hfin3 : ∀ z : Fin 3, z + 1 ≠ z := by decide
  have hk := hsumk (c e + 1)
  rw [ite_eq_right (fun h => hfin3 (c e) h.symm)] at hk
  obtain ⟨m, hm⟩ := hodd
  omega

/-- A vertex of degree three has at most three incidences: any edge at `x` is one of three
given distinct edges at `x`. -/
theorem inc_eq_of_three [G.Loopless] (hfin : E(G).Finite) (hcub : ∀ x ∈ V(G), G.degree x = 3)
    {x : α} (hx : x ∈ V(G)) {a b d h : β} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (ha : G.Inc a x) (hb : G.Inc b x) (hd : G.Inc d x) (hh : G.Inc h x) :
    h = a ∨ h = b ∨ h = d := by
  have hE := card_inc_three hfin hcub hx
  have memx : ∀ z, G.Inc z x → z ∈ hfin.toFinset.filter (fun f => G.Inc f x) := fun z hz =>
    Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset hfin).2 hz.edge_mem, hz⟩
  have hsub : ({a, b, d} : Finset β) ⊆ hfin.toFinset.filter (fun f => G.Inc f x) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h1 | h1 | h1
    · rw [h1]; exact memx a ha
    · rw [h1]; exact memx b hb
    · rw [h1]; exact memx d hd
  have hcard3 : ({a, b, d} : Finset β).card = 3 := Finset.card_eq_three.2 ⟨a, b, d, hab, had, hbd, rfl⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hmem := memx h hh
  rw [← heq] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  exact hmem

end Helpers

section Parallel

open scoped Classical


variable {α β : Type*} {G : Graph α β}

/-- **No parallel edges.** In a loopless cubic multigraph satisfying the pair hypothesis and
not three-edge-colourable, two distinct edges with the same ends do not exist. If a third edge at
`u` also joins `u` to `v`, the colouring of `G - {u,v}` (with the three parallel edges) colours
`G - v`. Otherwise the third edge joins `u` to `x ∉ {u,v}`, and it is recoloured with a colour
missing at `x`. In both cases `G - v` is three-edge-colourable, contradicting
`delColourable_of_singleton`. -/
theorem not_parallel [G.Loopless] (hfin : E(G).Finite)
    (hcub : ∀ x ∈ V(G), G.degree x = 3) (FV : Finset α) (hFV : ∀ x, x ∈ FV ↔ x ∈ V(G))
    (hunc : ¬ G.DelColourable ∅)
    (hpair : ∀ u ∈ V(G), ∀ v ∈ V(G), u ≠ v → G.DelColourable {u, v})
    {u v : α} (hu : u ∈ V(G)) (hv : v ∈ V(G)) {e f : β}
    (he : G.IsLink e u v) (hf : G.IsLink f u v) (hef : e ≠ f) : False := by
  have huv : u ≠ v := he.ne
  have notV : ∀ z, z ∈ G.avoidEdges {v} → ¬ G.Inc z v := fun z hz => hz.2 v (Set.mem_singleton v)
  obtain ⟨c, hc⟩ := hpair u hu v hv huv
  have hE := card_inc_three hfin hcub hu
  obtain ⟨g, hgu, hge, hgf⟩ : ∃ g, G.Inc g u ∧ g ≠ e ∧ g ≠ f := by
    have hmemE : e ∈ hfin.toFinset.filter (fun h => G.Inc h u) :=
      Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset hfin).2 he.edge_mem, he.inc_left⟩
    have hmemF : f ∈ (hfin.toFinset.filter (fun h => G.Inc h u)).erase e :=
      Finset.mem_erase.2 ⟨hef.symm, Finset.mem_filter.2
        ⟨(Set.Finite.mem_toFinset hfin).2 hf.edge_mem, hf.inc_left⟩⟩
    have hcard : (((hfin.toFinset.filter (fun h => G.Inc h u)).erase e).erase f).card = 1 := by
      rw [Finset.card_erase_of_mem hmemF, Finset.card_erase_of_mem hmemE, hE]
    obtain ⟨g, hg⟩ := Finset.card_eq_one.1 hcard
    have hgmem : g ∈ ((hfin.toFinset.filter (fun h => G.Inc h u)).erase e).erase f := by
      rw [hg]; exact Finset.mem_singleton_self g
    rw [Finset.mem_erase, Finset.mem_erase] at hgmem
    exact ⟨g, (Finset.mem_filter.1 hgmem.2.2).2, hgmem.2.1, hgmem.1⟩
  have hmu : ∀ h, G.Inc h u → h = e ∨ h = f ∨ h = g := fun h hh =>
    inc_eq_of_three hfin hcub hu hef (Ne.symm hge) (Ne.symm hgf) he.inc_left hf.inc_left hgu hh
  have hev : G.Inc e v := he.inc_right
  have hfv : G.Inc f v := hf.inc_right
  by_cases hgv : G.Inc g v
  · -- triple edge: the colouring of `G - {u,v}` also colours `G - v`
    have hnu : ∀ z, z ∈ G.avoidEdges {v} → ¬ G.Inc z u := by
      intro z hz hzu
      rcases hmu z hzu with h1 | h1 | h1
      · exact notV z hz (h1 ▸ hev)
      · exact notV z hz (h1 ▸ hfv)
      · exact notV z hz (h1 ▸ hgv)
    have hdel : G.DelColourable {v} := by
      refine ⟨c, fun y hy hyv => ?_⟩
      have hyv' : y ≠ v := fun h => hyv (Set.mem_singleton_iff.2 h)
      refine ⟨fun h _ => G.not_isLoopAt h y, fun h hh h' hh' hih hih' hcc => ?_⟩
      by_cases hyu : y = u
      · exact absurd (hyu ▸ hih) (hnu h hh)
      · have hav : ∀ z, z ∈ G.avoidEdges {v} → z ∈ G.avoidEdges {u, v} := by
          intro z hz
          refine ⟨hz.1, fun w hw hzw => ?_⟩
          rcases Set.mem_insert_iff.1 hw with h1 | h1
          · rw [h1] at hzw
            exact hnu z hz hzw
          · exact notV z hz (Set.mem_singleton_iff.1 h1 ▸ hzw)
        have hyuv := not_mem_pair hyu hyv'
        exact (hc y hy hyuv).2 h (hav h hh) h' (hav h' hh') hih hih' hcc
    exact hunc (delColourable_of_singleton hfin hcub FV hFV hv hdel)
  · -- double edge: `g` joins `u` to `x ∉ {u, v}`
    obtain ⟨x, hgx⟩ : ∃ x, G.IsLink g u x := hgu
    have hxu : x ≠ u := hgx.ne.symm
    have hxv : x ≠ v := fun h => hgv (h ▸ hgx.inc_right)
    have hgx' : G.Inc g x := hgx.inc_right
    have hxV : x ∈ V(G) := hgx'.vertex_mem
    have hxuv := not_mem_pair hxu hxv
    set Ex := hfin.toFinset.filter (fun h => G.Inc h x) with hEx
    set Hx := Ex.filter (fun h => h ≠ g ∧ ¬ G.Inc h v) with hHx
    have hmemEx : ∀ h ∈ Ex, h ∈ E(G) ∧ G.Inc h x := fun h hh =>
      ⟨(Set.Finite.mem_toFinset hfin).1 (Finset.mem_filter.1 hh).1, (Finset.mem_filter.1 hh).2⟩
    have hHx_av : ∀ h ∈ Hx, h ∈ G.avoidEdges {u, v} := by
      intro h hh
      obtain ⟨hhEx, hhg, hhv⟩ := Finset.mem_filter.1 hh
      refine ⟨(hmemEx h hhEx).1, fun w hw hhw => ?_⟩
      rcases Set.mem_insert_iff.1 hw with h1 | h1
      · rw [h1] at hhw
        rcases hmu h hhw with h2 | h2 | h2
        · rw [h2] at hhv
          exact hhv hev
        · rw [h2] at hhv
          exact hhv hfv
        · exact hhg h2
      · exact hhv (Set.mem_singleton_iff.1 h1 ▸ hhw)
    have hinj : ∀ a ∈ Hx, ∀ b ∈ Hx, c a = c b → a = b := fun a ha b hb hab =>
      (hc x hxV hxuv).2 a (hHx_av a ha) b (hHx_av b hb) (hmemEx a (Finset.mem_filter.1 ha).1).2
        (hmemEx b (Finset.mem_filter.1 hb).1).2 hab
    have hHx_card : Hx.card ≤ 2 := by
      have hsub : Hx ⊆ Ex.erase g := fun h hh =>
        Finset.mem_erase.2 ⟨(Finset.mem_filter.1 hh).2.1, (Finset.mem_filter.1 hh).1⟩
      have hEx3 : Ex.card = 3 := card_inc_three hfin hcub hxV
      have hgEx : g ∈ Ex := Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset hfin).2 hgx.edge_mem, hgx'⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hgEx, hEx3] at hle
      omega
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, ∀ h ∈ Hx, c h ≠ k := by
      by_contra hcon
      push Not at hcon
      have hsub : (Finset.univ : Finset (Fin 3)) ⊆ Hx.image c := by
        intro j _
        obtain ⟨h, hh, hcj⟩ := hcon j
        exact Finset.mem_image.2 ⟨h, hh, hcj⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_image_of_injOn (f := c) (s := Hx) (fun a ha b hb hab =>
        hinj a (Finset.mem_coe.1 ha) b (Finset.mem_coe.1 hb) hab)
      rw [Finset.card_univ, Fintype.card_fin, h2] at h1
      omega
    have hdel : G.DelColourable {v} := by
      let c' : β → Fin 3 := fun h => if h = g then k else c h
      refine ⟨c', fun y hy hyv => ?_⟩
      have hyv' : y ≠ v := fun h => hyv (Set.mem_singleton_iff.2 h)
      refine ⟨fun h _ => G.not_isLoopAt h y, fun h hh h' hh' hih hih' hcc => ?_⟩
      have hhv : ¬ G.Inc h v := notV h hh
      have hh'v : ¬ G.Inc h' v := notV h' hh'
      by_cases hyu : y = u
      · -- at `u` only `g` avoids `v`
        have hcu : ∀ z, z ∈ G.avoidEdges {v} → G.Inc z y → z = g := by
          intro z hz hzy
          rcases hmu z (hyu ▸ hzy) with h1 | h1 | h1
          · exact absurd (h1 ▸ hev) (notV z hz)
          · exact absurd (h1 ▸ hfv) (notV z hz)
          · exact h1
        rw [hcu h hh hih, hcu h' hh' hih']
      · by_cases hyx : y = x
        · -- at `x`, the colour `k` is free on `Hx`
          have hih_x : G.Inc h x := hyx ▸ hih
          have hih'_x : G.Inc h' x := hyx ▸ hih'
          by_cases hhg : h = g
          · by_cases hh'g : h' = g
            · exact hhg.trans hh'g.symm
            · exfalso
              have hmem : h' ∈ Hx := Finset.mem_filter.2 ⟨Finset.mem_filter.2
                ⟨(Set.Finite.mem_toFinset hfin).2 hh'.1, hih'_x⟩, ⟨hh'g, hh'v⟩⟩
              have e1 : c' h = k := ite_eq_left hhg
              have e2 : c' h' = c h' := ite_eq_right hh'g
              exact hk h' hmem (e2.symm.trans (hcc.symm.trans e1))
          · by_cases hh'g : h' = g
            · exfalso
              have hmem : h ∈ Hx := Finset.mem_filter.2 ⟨Finset.mem_filter.2
                ⟨(Set.Finite.mem_toFinset hfin).2 hh.1, hih_x⟩, ⟨hhg, hhv⟩⟩
              have e1 : c' h' = k := ite_eq_left hh'g
              have e2 : c' h = c h := ite_eq_right hhg
              exact hk h hmem (e2.symm.trans (hcc.trans e1))
            · have hmem : h ∈ Hx := Finset.mem_filter.2 ⟨Finset.mem_filter.2
                ⟨(Set.Finite.mem_toFinset hfin).2 hh.1, hih_x⟩, ⟨hhg, hhv⟩⟩
              have hmem' : h' ∈ Hx := Finset.mem_filter.2 ⟨Finset.mem_filter.2
                ⟨(Set.Finite.mem_toFinset hfin).2 hh'.1, hih'_x⟩, ⟨hh'g, hh'v⟩⟩
              have e1 : c' h = c h := ite_eq_right hhg
              have e2 : c' h' = c h' := ite_eq_right hh'g
              rw [e1, e2] at hcc
              exact hinj h hmem h' hmem' hcc
        · -- elsewhere neither edge is `g`, and both avoid `{u,v}`
          have hhn : h ≠ g := fun hg => by
            have := (hg ▸ hih : G.Inc g y).eq_or_eq_of_isLink hgx
            rcases this with h1 | h1
            · exact hyu h1
            · exact hyx h1
          have hh'n : h' ≠ g := fun hg => by
            have := (hg ▸ hih' : G.Inc g y).eq_or_eq_of_isLink hgx
            rcases this with h1 | h1
            · exact hyu h1
            · exact hyx h1
          have hav : ∀ z, z ∈ G.avoidEdges {v} → z ≠ g → z ∈ G.avoidEdges {u, v} := by
            intro z hz hzg
            refine ⟨hz.1, fun w hw hzw => ?_⟩
            rcases Set.mem_insert_iff.1 hw with h1 | h1
            · rw [h1] at hzw
              rcases hmu z hzw with h2 | h2 | h2
              · exact notV z hz (h2 ▸ hev)
              · exact notV z hz (h2 ▸ hfv)
              · exact hzg h2
            · exact notV z hz (Set.mem_singleton_iff.1 h1 ▸ hzw)
          have hyuv := not_mem_pair hyu hyv'
          have e1 : c' h = c h := ite_eq_right hhn
          have e2 : c' h' = c h' := ite_eq_right hh'n
          rw [e1, e2] at hcc
          exact (hc y hy hyuv).2 h (hav h hh hhn) h' (hav h' hh' hh'n) hih hih' hcc
    exact hunc (delColourable_of_singleton hfin hcub FV hFV hv hdel)

end Parallel


section Criterion

open scoped Classical

variable {α β : Type*} {G : Graph α β}

/-- Two-connectedness: connected, and any two vertices distinct from `v` are joined by a walk
avoiding `v`. -/
def IsTwoConnected (G : Graph α β) : Prop :=
  G.Connected ∧ ∀ v x y : V(G), v ≠ x → v ≠ y → ∃ p : G.toSimpleGraph.Walk x y, v ∉ p.support

theorem vertexSet_finite_of_cubic [G.Loopless] (hfin : E(G).Finite)
    (hcub : ∀ x ∈ V(G), G.degree x = 3) : V(G).Finite := by
  refine (finite_endpoints (G := G) (S := E(G)) subset_rfl hfin).subset ?_
  intro x hx
  have hpos : 0 < (hfin.toFinset.filter (fun e => G.Inc e x)).card := by
    rw [card_inc_three hfin hcub hx]
    decide
  obtain ⟨e, he⟩ := Finset.card_pos.1 hpos
  exact ⟨e, (Set.Finite.mem_toFinset hfin).1 (Finset.mem_filter.1 he).1, (Finset.mem_filter.1 he).2⟩

/-- **No closed split.** A vertex set closed under edge incidence cannot contain one vertex of
`V(G)` but not another. -/
theorem no_closed_split [G.Loopless] (hfin : E(G).Finite) (hcub : ∀ x ∈ V(G), G.degree x = 3)
    (hunc : ¬ G.DelColourable ∅)
    (hpair : ∀ u ∈ V(G), ∀ v ∈ V(G), u ≠ v → G.DelColourable {u, v})
    {A : Set α} (hcl : ∀ e x y, G.IsLink e x y → (x ∈ A ↔ y ∈ A))
    {x y : α} (hx : x ∈ V(G)) (hy : y ∈ V(G)) (hxA : x ∈ A) (hyA : y ∉ A) : False := by
  have side : ∀ z ∈ V(G), ∃ w ∈ V(G), w ≠ z ∧ (z ∈ A ↔ w ∈ A) := by
    intro z hz
    have hpos : 0 < (hfin.toFinset.filter (fun e => G.Inc e z)).card := by
      rw [card_inc_three hfin hcub hz]
      decide
    obtain ⟨e, he⟩ := Finset.card_pos.1 hpos
    obtain ⟨w, hzw⟩ := (Finset.mem_filter.1 he).2
    exact ⟨w, hzw.right_mem, hzw.ne.symm, hcl e z w hzw⟩
  obtain ⟨w1, hw1V, hw1x, hw1⟩ := side x hx
  obtain ⟨w2, hw2V, hw2y, hw2⟩ := side y hy
  have hw1A : w1 ∈ A := hw1.1 hxA
  have hw2A : w2 ∉ A := fun h => hyA (hw2.2 h)
  obtain ⟨c1, hc1⟩ := hpair y hy w2 hw2V (Ne.symm hw2y)
  obtain ⟨c2, hc2⟩ := hpair x hx w1 hw1V (Ne.symm hw1x)
  have hS1 : ∀ z ∈ ({y, w2} : Set α), z ∉ A := by
    rintro z (rfl | rfl)
    exacts [hyA, hw2A]
  have hS2 : ∀ z ∈ ({x, w1} : Set α), z ∈ A := by
    rintro z (rfl | rfl)
    exacts [hxA, hw1A]
  exact hunc (delColourable_of_closed hcl hc1 hS1 hc2 hS2)

/-- **Bridge side.** If the edge boundary of `S` is a single edge `e` with end `s ∈ S`, the
hypotheses are contradictory: the side has an odd number of vertices, at least three, and two
distinct vertices of it other than `s` give a non-colourable deletion. -/
theorem bridge_of_side [G.Loopless] (hfin : E(G).Finite) (hcub : ∀ x ∈ V(G), G.degree x = 3)
    (FV : Finset α) (hFV : ∀ x, x ∈ FV ↔ x ∈ V(G))
    (hpair : ∀ u ∈ V(G), ∀ v ∈ V(G), u ≠ v → G.DelColourable {u, v})
    {S : Set α} {e : β} (hS : G.edgeBoundary S = {e}) {s : α} (hsS : s ∈ S) (hes : G.Inc e s) :
    False := by
  have hsV : s ∈ V(G) := hes.vertex_mem
  have hother : ∃ h, G.Inc h s ∧ h ≠ e := by
    by_contra hcon
    push Not at hcon
    have hle : (hfin.toFinset.filter (fun f => G.Inc f s)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [Finset.mem_filter] at ha hb
      rw [hcon a ha.2, hcon b hb.2]
    have h3 := card_inc_three hfin hcub hsV
    omega
  obtain ⟨h, hhs, hne⟩ := hother
  obtain ⟨w, hw⟩ := hhs
  have hwS : w ∈ S := by
    by_contra hwS
    have hb := mem_edgeBoundary_of_inc hsS hwS ⟨w, hw⟩ hw.inc_right
    rw [hS] at hb
    exact hne (Set.mem_singleton_iff.1 hb)
  have hws : w ≠ s := hw.ne.symm
  set FS : Finset α := FV.filter (fun x => x ∈ S) with hFS
  have hFSmem : ∀ x, x ∈ FS ↔ x ∈ V(G) ∧ x ∈ S := by
    intro x
    rw [hFS, Finset.mem_filter, hFV]
  have hodd := odd_card_of_edgeBoundary hfin hcub hS FS hFSmem
  have hsFS : s ∈ FS := (hFSmem s).2 ⟨hsV, hsS⟩
  have hwFS : w ∈ FS := (hFSmem w).2 ⟨hw.right_mem, hwS⟩
  have h2 : 1 < FS.card := Finset.one_lt_card.2 ⟨s, hsFS, w, hwFS, hws.symm⟩
  obtain ⟨m, hm⟩ := hodd
  have h1 : 1 < (FS.erase s).card := by
    rw [Finset.card_erase_of_mem hsFS]
    omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 h1
  have hpS : p ∈ S := ((hFSmem p).1 (Finset.mem_of_mem_erase hp)).2
  have hqS : q ∈ S := ((hFSmem q).1 (Finset.mem_of_mem_erase hq)).2
  have hpV : p ∈ V(G) := ((hFSmem p).1 (Finset.mem_of_mem_erase hp)).1
  have hqV : q ∈ V(G) := ((hFSmem q).1 (Finset.mem_of_mem_erase hq)).1
  have hps : p ≠ s := Finset.ne_of_mem_erase hp
  have hqs : q ≠ s := Finset.ne_of_mem_erase hq
  exact not_delColourable_of_bridge hfin hcub FV hFV hS hsS hes hpS hqS hps hqs
    (hpair p hpV q hqV hpq)

/-- The edge boundary of `S` is the single edge `e` when `v ∉ S`, the edges avoiding `v` are
closed on `S`, and the edges at `v` touch `S` exactly when they equal `e`. -/
theorem edgeBoundary_eq_of_touch {S : Set α} {v : α} {e : β} (hvS : v ∉ S)
    (hcl : ∀ h p q, G.IsLink h p q → p ≠ v → q ≠ v → (p ∈ S ↔ q ∈ S))
    (hfilt : ∀ h, G.Inc h v → ((∃ z ∈ S, G.Inc h z) ↔ h = e))
    (hev : G.Inc e v) (hes : ∃ z ∈ S, G.Inc e z) : G.edgeBoundary S = {e} := by
  ext h
  constructor
  · rintro ⟨p, hpS, q, hqS, hl⟩
    by_cases hqv : q = v
    · have hiv : G.Inc h v := by
        rw [← hqv]
        exact hl.inc_right
      exact Set.mem_singleton_iff.2 ((hfilt h hiv).1 ⟨p, hpS, hl.inc_left⟩)
    · exfalso
      have hpv : p ≠ v := fun h1 => hvS (h1 ▸ hpS)
      exact hqS ((hcl h p q hl hpv hqv).1 hpS)
  · intro hh
    rw [Set.mem_singleton_iff.1 hh]
    obtain ⟨z, hzS, hez⟩ := hes
    obtain ⟨w, hzw⟩ := hez
    have hzv : z ≠ v := fun h1 => hvS (h1 ▸ hzS)
    have hlink : G.IsLink e z v := by
      rcases hev.eq_or_eq_of_isLink hzw with h1 | h1
      · exact absurd h1.symm hzv
      · rw [← h1] at hzw
        exact hzw
    exact ⟨z, hzS, v, hvS, hlink⟩

end Criterion


section Main

open scoped Classical

variable {α β : Type*} {G : Graph α β}

/-- The vertices reached from `x` by a walk avoiding `v`. -/
def walkSide (G : Graph α β) (x v : V(G)) : Set α :=
  {z | ∃ hz : z ∈ V(G), ∃ p : G.toSimpleGraph.Walk x ⟨z, hz⟩, v ∉ p.support}

/-- The vertices reachable from `u`. -/
def reachSide (G : Graph α β) (u : V(G)) : Set α :=
  {z | ∃ hz : z ∈ V(G), G.toSimpleGraph.Reachable u ⟨z, hz⟩}

theorem walkSide_closed [G.Loopless] (x v : V(G)) {h : β} {p q : α}
    (hl : G.IsLink h p q) (hp : p ≠ v.1) (hq : q ≠ v.1) :
    p ∈ walkSide G x v ↔ q ∈ walkSide G x v := by
  have key : ∀ a b : α, G.IsLink h a b → a ≠ v.1 → b ≠ v.1 →
      a ∈ walkSide G x v → b ∈ walkSide G x v := by
    intro a b hab ha hb hA
    obtain ⟨haV, p0, hp0⟩ := hA
    refine ⟨hab.right_mem, p0.concat ((Graph.toSimpleGraph_adj_iff (G := G)
      ⟨a, haV⟩ ⟨b, hab.right_mem⟩).2 ⟨h, hab⟩), ?_⟩
    rw [SimpleGraph.Walk.support_concat, List.mem_append,
      List.mem_singleton]
    rintro (h1 | h1)
    · exact hp0 h1
    · exact hb (congrArg Subtype.val h1).symm
  exact ⟨key p q hl hp hq, key q p hl.symm hq hp⟩

theorem reachSide_closed [G.Loopless] (u : V(G)) {e : β} {x y : α} (hl : G.IsLink e x y) :
    x ∈ reachSide G u ↔ y ∈ reachSide G u := by
  constructor
  · rintro ⟨hx, hr⟩
    exact ⟨hl.right_mem, hr.trans (SimpleGraph.Adj.reachable
      ((Graph.toSimpleGraph_adj_iff (G := G) ⟨x, hx⟩ ⟨y, hl.right_mem⟩).2 ⟨e, hl⟩))⟩
  · rintro ⟨hy, hr⟩
    exact ⟨hl.left_mem, hr.trans (SimpleGraph.Adj.reachable
      ((Graph.toSimpleGraph_adj_iff (G := G) ⟨y, hy⟩ ⟨x, hl.left_mem⟩).2 ⟨e, hl.symm⟩))⟩

/-- **Connectivity.** A loopless cubic multigraph satisfying the pair hypothesis is connected. -/
theorem connected_of_pair [G.Loopless] (hfin : E(G).Finite)
    (hcub : ∀ x ∈ V(G), G.degree x = 3) (hunc : ¬ G.DelColourable ∅)
    (hpair : ∀ u ∈ V(G), ∀ v ∈ V(G), u ≠ v → G.DelColourable {u, v}) : G.Connected := by
  have hVne : V(G).Nonempty := by
    by_contra hV
    rw [Set.not_nonempty_iff_eq_empty] at hV
    exact hunc ⟨fun _ => 0, fun x hx _ => absurd (hV ▸ hx : x ∈ (∅ : Set α)) (Set.notMem_empty x)⟩
  have hpre : G.toSimpleGraph.Preconnected := by
    intro u v
    by_contra hnr
    exact no_closed_split hfin hcub hunc hpair (A := reachSide G u)
      (fun e x y hl => reachSide_closed u hl) (hx := u.2) (hy := v.2)
      ⟨u.2, SimpleGraph.Reachable.refl u⟩ (fun ⟨_, hr⟩ => hnr hr)
  exact (connected_iff_toSimpleGraph (G := G)).2
    ((SimpleGraph.connected_iff _).2 ⟨hpre, hVne.to_subtype⟩)

end Main


section Final

open scoped Classical

variable {α β : Type*} {G : Graph α β}

/-- **No cut vertex.** Two vertices distinct from `v` are joined by a walk avoiding `v`. If not,
the vertices reached from `x` avoiding `v` form a side. Its edges to `v` number `a ≥ 1` and the
other side's edges to `v` number `b ≥ 1` (closedness on either side would contradict
`no_closed_split`); with `a + b = 3`, one side receives a single edge and is a bridge side. -/
theorem no_cut_vertex [G.Loopless] (hfin : E(G).Finite) (hcub : ∀ x ∈ V(G), G.degree x = 3)
    (FV : Finset α) (hFV : ∀ x, x ∈ FV ↔ x ∈ V(G)) (hunc : ¬ G.DelColourable ∅)
    (hpair : ∀ u ∈ V(G), ∀ v ∈ V(G), u ≠ v → G.DelColourable {u, v})
    (v x y : V(G)) (hvx : v ≠ x) (hvy : v ≠ y) :
    ∃ p : G.toSimpleGraph.Walk x y, v ∉ p.support := by
  by_contra hcon
  push Not at hcon
  have hxA : x.1 ∈ walkSide G x v :=
    ⟨x.2, SimpleGraph.Walk.nil, fun h => hvx (by simpa using h)⟩
  have hvA : v.1 ∉ walkSide G x v := by
    rintro ⟨_, p, hp⟩
    exact hp p.end_mem_support
  have hyA : y.1 ∉ walkSide G x v := by
    rintro ⟨hz, p, hp⟩
    exact hp (hcon p)
  obtain ⟨Sv, hSvdef⟩ : ∃ S : Finset β, S = hfin.toFinset.filter (fun e => G.Inc e v.1) :=
    ⟨_, rfl⟩
  have hSvmem : ∀ h, h ∈ Sv ↔ G.Inc h v.1 := by
    intro h
    rw [hSvdef, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun h' => h'.2, fun h' => ⟨h'.edge_mem, h'⟩⟩
  have hSv3 : Sv.card = 3 := by
    rw [hSvdef]
    exact card_inc_three hfin hcub v.2
  have hab : (Sv.filter (fun h => ∃ z ∈ walkSide G x v, G.Inc h z)).card +
      (Sv.filter (fun h => ¬ ∃ z ∈ walkSide G x v, G.Inc h z)).card = 3 := by
    rw [← hSv3]
    exact Finset.card_filter_add_card_filter_not (s := Sv) (fun h => ∃ z ∈ walkSide G x v, G.Inc h z)
  -- no `v`-edge touches the side: the side is closed in `G`
  have ha : (Sv.filter (fun h => ∃ z ∈ walkSide G x v, G.Inc h z)).card ≠ 0 := by
    intro h0
    have hnt : ∀ h ∈ Sv, ¬ ∃ z ∈ walkSide G x v, G.Inc h z := fun h hh hex =>
      Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 h0) hh hex
    have hcl : ∀ e p q, G.IsLink e p q → (p ∈ walkSide G x v ↔ q ∈ walkSide G x v) := by
      intro e p q hl
      by_cases hp : p = v.1
      · have hqA : q ∉ walkSide G x v := fun hqA =>
          hnt e ((hSvmem e).2 (show G.Inc e v.1 from hp ▸ hl.inc_left)) ⟨q, hqA, hl.inc_right⟩
        constructor
        · intro h
          exact absurd (hp ▸ h) hvA
        · intro h
          exact absurd h hqA
      · by_cases hq : q = v.1
        · have hpA : p ∉ walkSide G x v := fun hpA =>
            hnt e ((hSvmem e).2 (show G.Inc e v.1 from hq ▸ hl.inc_right)) ⟨p, hpA, hl.inc_left⟩
          constructor
          · intro h
            exact absurd h hpA
          · intro h
            exact absurd (hq ▸ h) hvA
        · exact walkSide_closed x v hl hp hq
    exact no_closed_split hfin hcub hunc hpair (A := walkSide G x v) hcl x.2 v.2 hxA hvA
  have hb : (Sv.filter (fun h => ¬ ∃ z ∈ walkSide G x v, G.Inc h z)).card ≠ 0 := by
    intro h0
    have hall : ∀ h ∈ Sv, ∃ z ∈ walkSide G x v, G.Inc h z := fun h hh => by
      by_contra hno
      exact Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 h0) hh hno
    have hcl : ∀ e p q, G.IsLink e p q →
        ((p = v.1 ∨ p ∈ walkSide G x v) ↔ (q = v.1 ∨ q ∈ walkSide G x v)) := by
      intro e p q hl
      by_cases hp : p = v.1
      · have hqA : q ∈ walkSide G x v := by
          obtain ⟨z, hzA, hiz⟩ := hall e ((hSvmem e).2 (show G.Inc e v.1 from hp ▸ hl.inc_left))
          rcases hiz.eq_or_eq_of_isLink hl with h1 | h1
          · rw [h1, hp] at hzA
            exact absurd hzA hvA
          · rw [h1] at hzA
            exact hzA
        exact ⟨fun _ => Or.inr hqA, fun _ => Or.inl hp⟩
      · by_cases hq : q = v.1
        · have hpA : p ∈ walkSide G x v := by
            obtain ⟨z, hzA, hiz⟩ := hall e ((hSvmem e).2 (show G.Inc e v.1 from hq ▸ hl.inc_right))
            rcases hiz.eq_or_eq_of_isLink hl with h1 | h1
            · rw [h1] at hzA
              exact hzA
            · rw [h1, hq] at hzA
              exact absurd hzA hvA
          exact ⟨fun _ => Or.inl hq, fun _ => Or.inr hpA⟩
        · constructor
          · rintro (h | h)
            · exact absurd h hp
            · exact Or.inr ((walkSide_closed x v hl hp hq).1 h)
          · rintro (h | h)
            · exact absurd h hq
            · exact Or.inr ((walkSide_closed x v hl hp hq).2 h)
    have hvy : v.1 ≠ y.1 := fun h => hvy (Subtype.ext h)
    exact no_closed_split hfin hcub hunc hpair (A := {z : α | z = v.1 ∨ z ∈ walkSide G x v}) hcl
      x.2 y.2 (Or.inr hxA) (fun h => h.elim (fun h1 => hvy h1.symm) (fun h1 => hyA h1))
  have hcases : (Sv.filter (fun h => ∃ z ∈ walkSide G x v, G.Inc h z)).card = 1 ∨
      (Sv.filter (fun h => ¬ ∃ z ∈ walkSide G x v, G.Inc h z)).card = 1 := by
    omega
  rcases hcases with ha1 | hb1
  · -- the side of `x` receives one edge from `v`
    obtain ⟨e, he⟩ := Finset.card_eq_one.1 ha1
    have hmemE : e ∈ Sv.filter (fun h => ∃ z ∈ walkSide G x v, G.Inc h z) := by
      rw [he]
      exact Finset.mem_singleton_self e
    have hevSv : G.Inc e v.1 := (hSvmem e).1 (Finset.mem_filter.1 hmemE).1
    obtain ⟨s, hsA, hes⟩ := (Finset.mem_filter.1 hmemE).2
    have hfilt : ∀ h, G.Inc h v.1 → ((∃ z ∈ walkSide G x v, G.Inc h z) ↔ h = e) := by
      intro h hv
      constructor
      · intro hex
        have hmh : h ∈ Sv.filter (fun h => ∃ z ∈ walkSide G x v, G.Inc h z) :=
          Finset.mem_filter.2 ⟨(hSvmem h).2 hv, hex⟩
        rw [he, Finset.mem_singleton] at hmh
        exact hmh
      · intro hh
        rw [hh]
        exact (Finset.mem_filter.1 hmemE).2
    have hS := edgeBoundary_eq_of_touch (G := G) hvA
      (fun h p q hl hp hq => walkSide_closed x v hl hp hq) hfilt hevSv ⟨s, hsA, hes⟩
    exact bridge_of_side hfin hcub FV hFV hpair hS hsA hes
  · -- the other side receives one edge from `v`
    obtain ⟨e, he⟩ := Finset.card_eq_one.1 hb1
    have hmemE : e ∈ Sv.filter (fun h => ¬ ∃ z ∈ walkSide G x v, G.Inc h z) := by
      rw [he]
      exact Finset.mem_singleton_self e
    have hevSv : G.Inc e v.1 := (hSvmem e).1 (Finset.mem_filter.1 hmemE).1
    have hnotA : ¬ ∃ z ∈ walkSide G x v, G.Inc e z := (Finset.mem_filter.1 hmemE).2
    obtain ⟨w, hw⟩ := (id hevSv : ∃ w, G.IsLink e v.1 w)
    have hwA : w ∉ walkSide G x v := fun hwA => hnotA ⟨w, hwA, hw.inc_right⟩
    have hB_closed : ∀ h p q, G.IsLink h p q → p ≠ v.1 → q ≠ v.1 →
        (p ∈ {z : α | z ≠ v.1 ∧ z ∉ walkSide G x v} ↔ q ∈ {z : α | z ≠ v.1 ∧ z ∉ walkSide G x v}) := by
      intro h p q hl hp hq
      constructor
      · rintro ⟨_, hpA⟩
        exact ⟨hq, fun hqA => hpA ((walkSide_closed x v hl hp hq).2 hqA)⟩
      · rintro ⟨_, hqA⟩
        exact ⟨hp, fun hpA => hqA ((walkSide_closed x v hl hp hq).1 hpA)⟩
    have hvB : v.1 ∉ {z : α | z ≠ v.1 ∧ z ∉ walkSide G x v} := fun h => h.1 rfl
    have hfiltB : ∀ h, G.Inc h v.1 →
        ((∃ z ∈ {z : α | z ≠ v.1 ∧ z ∉ walkSide G x v}, G.Inc h z) ↔ h = e) := by
      intro h hv
      have key : (∃ z ∈ {z : α | z ≠ v.1 ∧ z ∉ walkSide G x v}, G.Inc h z) ↔
          ¬ ∃ z ∈ walkSide G x v, G.Inc h z := by
        constructor
        · rintro ⟨z, ⟨hzv, hzA⟩, hiz⟩ ⟨z', hz'A, hiz'⟩
          obtain ⟨u, hu⟩ := hv
          have hz_eq : z = u := by
            rcases hiz.eq_or_eq_of_isLink hu with h1 | h1
            · exact absurd h1 hzv
            · exact h1
          have hz'_eq : z' = u := by
            rcases hiz'.eq_or_eq_of_isLink hu with h1 | h1
            · rw [h1] at hz'A
              exact absurd hz'A hvA
            · exact h1
          exact hzA ((hz_eq.trans hz'_eq.symm) ▸ hz'A)
        · intro hnA
          obtain ⟨u, hu⟩ := hv
          exact ⟨u, ⟨hu.ne.symm, fun huA => hnA ⟨u, huA, hu.inc_right⟩⟩, hu.inc_right⟩
      rw [key]
      constructor
      · intro hnt
        have hmh : h ∈ Sv.filter (fun h => ¬ ∃ z ∈ walkSide G x v, G.Inc h z) :=
          Finset.mem_filter.2 ⟨(hSvmem h).2 hv, hnt⟩
        rw [he, Finset.mem_singleton] at hmh
        exact hmh
      · intro hh
        rw [hh]
        exact (Finset.mem_filter.1 hmemE).2
    have hes' : ∃ z ∈ {z : α | z ≠ v.1 ∧ z ∉ walkSide G x v}, G.Inc e z :=
      ⟨w, ⟨hw.ne.symm, hwA⟩, hw.inc_right⟩
    have hS := edgeBoundary_eq_of_touch (G := G) hvB hB_closed hfiltB hevSv hes'
    exact bridge_of_side hfin hcub FV hFV hpair hS ⟨hw.ne.symm, hwA⟩ hw.inc_right

/-- **Pair-deletion criterion (graph case).** A loopless cubic multigraph that is not
three-edge-colourable, all of whose deletions `G - {u,v}` are three-edge-colourable, is simple and
2-connected. -/
theorem pair_deletion_criterion [G.Loopless] (hfin : E(G).Finite)
    (hcub : ∀ x ∈ V(G), G.degree x = 3) (hunc : ¬ G.DelColourable ∅)
    (hpair : ∀ u ∈ V(G), ∀ v ∈ V(G), u ≠ v → G.DelColourable {u, v}) :
    G.Simple ∧ IsTwoConnected G := by
  have hVfin := vertexSet_finite_of_cubic hfin hcub
  obtain ⟨FV, hFV⟩ : ∃ FV : Finset α, ∀ x, x ∈ FV ↔ x ∈ V(G) :=
    ⟨hVfin.toFinset, fun x => Set.Finite.mem_toFinset hVfin⟩
  have hsimple : G.Simple :=
    { toLoopless := inferInstance
      eq_of_isLink := by
        intro e f x y he hf
        by_contra hef
        exact not_parallel hfin hcub FV hFV hunc hpair he.left_mem he.right_mem he hf hef }
  exact ⟨hsimple, connected_of_pair hfin hcub hunc hpair,
    fun v x y hvx hvy => no_cut_vertex hfin hcub FV hFV hunc hpair v x y hvx hvy⟩

end Final

end Graph
