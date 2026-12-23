module

public import MECD.RLineDefs
public import MECD.LineMultigraph
public import MECD.ColoringCharacterization
public import MECD.External.RGraphs

@[expose] public section

/-! The dart model of a multigraph, and the transfer of colourings to its line graph. -/

namespace MECD.RLine

open Graph

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- `A` is the dart model of `G`; `e d` is the edge of the dart `d`. -/
structure Models {D : Type*} (G : Graph α β) (A : DG V(G) D) (e : D → β) : Prop where
  link : ∀ d, G.IsLink (e d) (A.at' d) (A.at' (A.inv d))
  e_inv : ∀ d, e (A.inv d) = e d
  /-- Every incidence is one dart. -/
  dart : ∀ b (v : V(G)), G.Inc b v → ∃! d, e d = b ∧ A.at' d = v

theorem exists_models (G : Graph α β) [G.Loopless] (hV : V(G).Finite) (hE : E(G).Finite) :
    ∃ (D : Type (max u v)) (_ : Fintype D) (A : DG V(G) D) (e : D → β), Models G A e := by
  have : Finite E(G) := hE.to_subtype
  have : Finite V(G) := hV.to_subtype
  have hfin : Finite {p : β × V(G) // G.Inc p.1 p.2.1} := by
    refine Finite.of_injective (β := E(G) × V(G))
      (fun p => (⟨p.1.1, p.2.edge_mem⟩, p.1.2)) ?_
    rintro ⟨⟨b, v⟩, hbv⟩ ⟨⟨b', v'⟩, hbv'⟩ h
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  have := hfin
  refine ⟨{p : β × V(G) // G.Inc p.1 p.2.1}, Fintype.ofFinite _, ?_⟩
  refine ⟨{ at' := fun p => p.1.2
            inv := fun p => ⟨(p.1.1, ⟨p.2.other, p.2.inc_other.vertex_mem⟩), p.2.inc_other⟩
            inv_inv := ?_
            at_inv_ne := ?_ }, fun p => p.1.1, ?_⟩
  · rintro ⟨⟨b, v⟩, hbv⟩
    have h2 : hbv.inc_other.other = v :=
      hbv.inc_other.isLink_other.right_unique hbv.isLink_other.symm
    exact Subtype.ext (Prod.ext rfl (Subtype.ext h2))
  · rintro ⟨⟨b, v⟩, hbv⟩ h
    exact hbv.isLink_other.ne (congrArg Subtype.val h).symm
  · refine { link := fun p => p.2.isLink_other, e_inv := fun _ => rfl, dart := ?_ }
    intro b v hbv
    refine ⟨⟨(b, v), hbv⟩, ⟨rfl, rfl⟩, ?_⟩
    rintro d ⟨h1, h2⟩
    exact Subtype.ext (Prod.ext h1 h2)

variable {D : Type*} [Fintype V(G)] [DecidableEq V(G)] [Fintype D] [DecidableEq D]
  {A : DG V(G) D} {e : D → β}

omit [Fintype V(G)] [DecidableEq V(G)] [Fintype D] [DecidableEq D] in
/-- Two darts with the same edge and the same vertex coincide. -/
theorem Models.dart_eq (h : Models G A e) {d d' : D} (h1 : e d = e d')
    (h2 : A.at' d = A.at' d') : d = d' := by
  obtain ⟨d0, -, hu⟩ := h.dart (e d) (A.at' d) (h.link d).inc_left
  exact (hu d ⟨rfl, rfl⟩).trans (hu d' ⟨h1.symm, h2.symm⟩).symm

omit [Fintype V(G)] [DecidableEq V(G)] [Fintype D] [DecidableEq D] in
/-- A dart at the edge `e d` is `d` or its partner `inv d`. -/
theorem Models.e_eq_iff (h : Models G A e) {x d : D} (hx : e x = e d) :
    x = d ∨ x = A.inv d := by
  have hl : G.IsLink (e d) (A.at' x) (A.at' (A.inv x)) := by
    have := h.link x
    rw [hx] at this
    exact this
  rcases hl.inc_left.eq_or_eq_of_isLink (h.link d) with h1 | h1
  · exact Or.inl (h.dart_eq hx (Subtype.ext h1))
  · exact Or.inr (h.dart_eq (by rw [h.e_inv]; exact hx) (Subtype.ext h1))

omit [Fintype V(G)] [DecidableEq V(G)] [Fintype D] [DecidableEq D] in
/-- The two darts of one edge have different ends when their vertices differ. -/
theorem Models.e_ne (h : Models G A e) {x y : D} (hxy : x ≠ y) (hv : A.at' x = A.at' y) :
    e x ≠ e y :=
  fun he => hxy (h.dart_eq he hv)

omit [Fintype V(G)] [DecidableEq V(G)] [Fintype D] [DecidableEq D] in
/-- Every incidence of an edge and a vertex of `G` comes from a dart. -/
theorem Models.exists_dart (h : Models G A e) {b : β} {v : α} (hv : G.Inc b v) :
    ∃ d, e d = b ∧ (A.at' d : α) = v := by
  obtain ⟨d, ⟨hd1, hd2⟩, -⟩ := h.dart b ⟨v, hv.vertex_mem⟩ hv
  exact ⟨d, hd1, congrArg Subtype.val hd2⟩

/-- Every pair of darts is an element of `Sym2`, given by two darts. -/
private theorem sym2_exists_mk {X : Type*} (q : Sym2 X) : ∃ a b, q = s(a, b) :=
  Sym2.ind (fun a b => ⟨a, b, rfl⟩) q

omit [Fintype V(G)] [DecidableEq V(G)] [Fintype D] [DecidableEq D] in
/-- A valid pair of darts is determined by its image in the line graph. -/
theorem Models.rel_unique (h : Models G A e) {q1 q2 : Sym2 D} {q : Sym2 β × α}
    (h1 : A.Valid q1 ∧ Sym2.map e q1 = q.1 ∧ ∃ x ∈ q1, (A.at' x : α) = q.2)
    (h2 : A.Valid q2 ∧ Sym2.map e q2 = q.1 ∧ ∃ x ∈ q2, (A.at' x : α) = q.2) : q1 = q2 := by
  obtain ⟨hv1, hm1, x, hx, hxq⟩ := h1
  obtain ⟨hv2, hm2, x', hx', hxq'⟩ := h2
  unfold DG.Valid at hv1 hv2
  obtain ⟨-, hval1⟩ := hv1
  obtain ⟨-, hval2⟩ := hv2
  obtain ⟨a1, b1, rfl⟩ := sym2_exists_mk q1
  obtain ⟨a2, b2, rfl⟩ := sym2_exists_mk q2
  have hxa : A.at' a1 = A.at' a2 :=
    (hval1 x hx a1 (Sym2.mem_mk_left _ _)).symm.trans
      ((Subtype.ext (hxq.trans hxq'.symm)).trans (hval2 x' hx' a2 (Sym2.mem_mk_left _ _)))
  have hb1 : A.at' b1 = A.at' a1 := hval1 b1 (Sym2.mem_mk_right _ _) a1 (Sym2.mem_mk_left _ _)
  have hb2 : A.at' b2 = A.at' a2 := hval2 b2 (Sym2.mem_mk_right _ _) a2 (Sym2.mem_mk_left _ _)
  have hmap : s(e a1, e b1) = s(e a2, e b2) := hm1.trans hm2.symm
  rcases Sym2.eq_iff.mp hmap with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · obtain rfl := h.dart_eq h3 hxa
    obtain rfl := h.dart_eq h4 (hb1.trans (hxa.trans hb2.symm))
    rfl
  · obtain rfl := h.dart_eq h3 (hxa.trans hb2.symm)
    obtain rfl := h.dart_eq h4 (hb1.trans hxa)
    exact Sym2.eq_swap

omit [Fintype V(G)] [DecidableEq V(G)] [Fintype D] [DecidableEq D] in
/-- A line-graph edge determines the pair of darts that gives it. -/
theorem Models.rel_eq {q1 : Sym2 D} {q q' : Sym2 β × α}
    (h1 : A.Valid q1 ∧ Sym2.map e q1 = q.1 ∧ ∃ x ∈ q1, (A.at' x : α) = q.2)
    (h2 : A.Valid q1 ∧ Sym2.map e q1 = q'.1 ∧ ∃ x ∈ q1, (A.at' x : α) = q'.2) : q = q' := by
  obtain ⟨hv, hm, x, hx, hxq⟩ := h1
  obtain ⟨-, hm', x', hx', hxq'⟩ := h2
  unfold DG.Valid at hv
  have hxx : A.at' x = A.at' x' := hv.2 x hx x' hx'
  exact Prod.ext (hm.symm.trans hm') (hxq.symm.trans ((congrArg Subtype.val hxx).trans hxq'))

omit [Fintype V(G)] [DecidableEq V(G)] [Fintype D] [DecidableEq D] in
/-- Every edge of the line graph is the image of a valid pair of darts. -/
theorem Models.exists_rel (h : Models G A e) {q : Sym2 β × α}
    (hq : q ∈ E(MECD.lineMultigraph G)) :
    ∃ q1 : Sym2 D, A.Valid q1 ∧ Sym2.map e q1 = q.1 ∧ ∃ x ∈ q1, (A.at' x : α) = q.2 := by
  obtain ⟨a, b, hl⟩ := ((MECD.lineMultigraph G).edge_mem_iff_exists_isLink q).mp hq
  obtain ⟨hq1, hab, hia, hib⟩ := MECD.lineMultigraph_isLink_iff.1 hl
  obtain ⟨da, hda1, hda2⟩ := h.exists_dart hia
  obtain ⟨db, hdb1, hdb2⟩ := h.exists_dart hib
  have hdd : A.at' da = A.at' db := Subtype.ext (hda2.trans hdb2.symm)
  have hval : A.Valid s(da, db) := by
    unfold DG.Valid
    refine ⟨?_, ?_⟩
    · rw [Sym2.mk_isDiag_iff]
      intro hd
      exact hab (hda1.symm.trans ((congrArg e hd).trans hdb1))
    · rintro z hz w hw
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> rcases Sym2.mem_iff.mp hw with rfl | rfl <;>
        simp [hdd]
  refine ⟨s(da, db), hval, ?_, da, Sym2.mem_mk_left _ _, hda2⟩
  rw [Sym2.map_mk, hq1, hda1, hdb1]

omit [Fintype V(G)] [DecidableEq V(G)] [Fintype D] [DecidableEq D] in
/-- At the vertex `e d` of the line graph, the edges are exactly the pairs of darts at `d` or
`inv d`. -/
theorem Models.inc_iff (h : Models G A e) {q1 : Sym2 D} {q : Sym2 β × α}
    (hr : A.Valid q1 ∧ Sym2.map e q1 = q.1 ∧ ∃ x ∈ q1, (A.at' x : α) = q.2) (d : D) :
    (MECD.lineMultigraph G).Inc q (e d) ↔ A.Star d q1 := by
  obtain ⟨hv, hm, x0, hx0, hq0⟩ := hr
  have hvu : ¬ q1.IsDiag ∧ ∀ a ∈ q1, ∀ b ∈ q1, A.at' a = A.at' b := hv
  unfold DG.Star
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨hq1, -, -, -⟩ := MECD.lineMultigraph_isLink_iff.1 hc
    have hmem : e d ∈ Sym2.map e q1 := by
      rw [hm, hq1]
      exact Sym2.mem_mk_left _ _
    obtain ⟨x, hx, hex⟩ := Sym2.mem_map.mp hmem
    refine ⟨hv, ?_⟩
    rcases h.e_eq_iff hex with rfl | rfl
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro ⟨-, hd⟩
    obtain ⟨x, hx, hex⟩ : ∃ x ∈ q1, e x = e d := by
      rcases hd with hd | hd
      · exact ⟨d, hd, rfl⟩
      · exact ⟨A.inv d, hd, h.e_inv d⟩
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hx
    obtain ⟨hnd, hval⟩ := hvu
    have hxy : x ≠ y := by
      rintro rfl
      exact hnd (Sym2.mk_isDiag_iff.mpr rfl)
    have hxyv : A.at' x = A.at' y := hval x (Sym2.mem_mk_left _ _) y (Sym2.mem_mk_right _ _)
    have hq2 : q.2 = (A.at' x : α) := by
      rw [← hq0, hval x0 hx0 x (Sym2.mem_mk_left _ _)]
    have hne : e x ≠ e y := h.e_ne hxy hxyv
    refine ⟨e y, MECD.lineMultigraph_isLink_iff.2 ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [← hm, Sym2.map_mk, hex]
    · rw [← hex]
      exact hne
    · rw [hq2]
      have := (h.link x).inc_left
      rw [hex] at this
      exact this
    · rw [hq2]
      have := (h.link y).inc_left
      rw [← hxyv] at this
      exact this

omit [Fintype V(G)] [DecidableEq D] in
/-- The number of darts at a vertex is its degree. -/
theorem Models.deg_eq [G.Loopless] (h : Models G A e) (v : V(G)) : A.deg v = G.degree v := by
  unfold DG.deg
  rw [← MECD.ncard_inc_eq_degree (G := G) (v : α), ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun d _ => e d) ?_ ?_ ?_
  · intro d hd
    have hdv : A.at' d = v := (Finset.mem_filter.mp (Finset.mem_coe.mp hd)).2
    show G.Inc (e d) v
    have := (h.link d).inc_left
    rw [hdv] at this
    exact this
  · intro d d' hd hd' hdd'
    have h1 : A.at' d = v := (Finset.mem_filter.mp (Finset.mem_coe.mp hd)).2
    have h2 : A.at' d' = v := (Finset.mem_filter.mp (Finset.mem_coe.mp hd')).2
    exact h.dart_eq hdd' (h1.trans h2.symm)
  · intro b hb
    obtain ⟨d, ⟨hd1, hd2⟩, -⟩ := h.dart b v hb
    exact ⟨d, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd2⟩), hd1⟩

omit [Fintype V(G)] in
/-- The number of darts at a union of components is twice its number of edges. -/
theorem Models.card_darts (h : Models G A e) (S : Finset V(G))
    (hS : ∀ d, A.at' d ∈ S ↔ A.at' (A.inv d) ∈ S) :
    (Finset.univ.filter fun d => A.at' d ∈ S).card =
      2 * {b ∈ E(G) | ∃ v ∈ S, G.Inc b v}.ncard := by
  classical
  have hset : {b ∈ E(G) | ∃ v ∈ S, G.Inc b v} =
      ↑((Finset.univ.filter fun d => A.at' d ∈ S).image e) := by
    ext b
    constructor
    · rintro ⟨-, v, hv, hbv⟩
      obtain ⟨d, ⟨hd1, hd2⟩, -⟩ := h.dart b v hbv
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, ?_, hd1⟩)
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [hd2]; exact hv⟩
    · intro hb
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
      exact ⟨(h.link d).edge_mem, A.at' d, (Finset.mem_filter.mp hd).2, (h.link d).inc_left⟩
  have hfib : ∀ b ∈ (Finset.univ.filter fun d => A.at' d ∈ S).image e,
      ((Finset.univ.filter fun d => A.at' d ∈ S).filter fun d' => e d' = b).card = 2 := by
    intro b hb
    obtain ⟨d0, hd0, rfl⟩ := Finset.mem_image.mp hb
    have hd0S : A.at' d0 ∈ S := (Finset.mem_filter.mp hd0).2
    have hne : d0 ≠ A.inv d0 := fun hh => A.at_inv_ne d0 (congrArg A.at' hh.symm)
    have hfilt : ((Finset.univ.filter fun d => A.at' d ∈ S).filter fun d' => e d' = e d0) =
        {d0, A.inv d0} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨-, hae⟩
        exact h.e_eq_iff hae
      · rintro (rfl | rfl)
        · exact ⟨hd0S, rfl⟩
        · exact ⟨(hS _).mp hd0S, h.e_inv _⟩
    rw [hfilt, Finset.card_pair hne]
  have hmaps : Set.MapsTo e ↑(Finset.univ.filter fun d => A.at' d ∈ S)
      ↑((Finset.univ.filter fun d => A.at' d ∈ S).image e) :=
    fun d hd => Finset.mem_coe.mpr (Finset.mem_image_of_mem e (Finset.mem_coe.mp hd))
  rw [hset, Set.ncard_coe_finset, Finset.card_eq_sum_card_fiberwise hmaps,
    Finset.sum_const_nat hfib, mul_comm]

omit [Fintype V(G)] [DecidableEq V(G)] [Fintype D] [DecidableEq D] in
/-- In an `r`-graph a union of components has even order. -/
theorem Models.even_of_closed [G.Loopless] (h : Models G A e) {r : ℕ} (hr : 0 < r)
    (hG : MECD.External.IsRGraph G r) (S : Finset V(G))
    (hS : ∀ d, A.at' d ∈ S ↔ A.at' (A.inv d) ∈ S) : Even S.card := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  have hTcard : (Subtype.val '' (↑S : Set V(G))).ncard = S.card := by
    rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  have hTsub : Subtype.val '' (↑S : Set V(G)) ⊆ V(G) := by
    rintro _ ⟨v, -, rfl⟩
    exact v.2
  have hb := hG.cut _ hTsub (by rw [hTcard]; exact hodd)
  have hne : (G.edgeBoundary (Subtype.val '' (↑S : Set V(G)))).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨b, x, hx, y, hy, hl⟩ := hne
  obtain ⟨v, hvS, rfl⟩ := hx
  obtain ⟨d0, ⟨hd0e, hd0v⟩, -⟩ := h.dart b v hl.inc_left
  have hd0S : A.at' d0 ∈ S := by
    rw [hd0v]
    exact Finset.mem_coe.mp hvS
  have hinvS : A.at' (A.inv d0) ∈ S := (hS d0).mp hd0S
  have hlink2 : G.IsLink b v (A.at' (A.inv d0)) := by
    have := h.link d0
    rw [hd0e, hd0v] at this
    exact this
  have hyeq : y = (A.at' (A.inv d0) : α) := hl.right_unique hlink2
  exact hy ⟨A.at' (A.inv d0), Finset.mem_coe.mpr hinvS, hyeq.symm⟩

omit [Fintype V(G)] [DecidableEq V(G)] in
/-- A colouring of the dart model is an ecd of the line graph. -/
theorem Models.hasKECD [G.Loopless] (h : Models G A e) {k : ℕ} {f : Sym2 D → ℕ × Bool}
    (hf : A.IsPartial (fun _ => True) k f) : (lineMultigraph G).HasKECD k := by
  have hsub : E(MECD.lineMultigraph G) ⊆ ⋃ q1 : Sym2 D,
      {q : Sym2 β × α | A.Valid q1 ∧ Sym2.map e q1 = q.1 ∧ ∃ x ∈ q1, (A.at' x : α) = q.2} := by
    intro q hq
    obtain ⟨q1, hr⟩ := h.exists_rel hq
    exact Set.mem_iUnion.mpr ⟨q1, hr⟩
  have hLfin : E(MECD.lineMultigraph G).Finite := by
    refine (Set.finite_iUnion fun q1 => ?_).subset hsub
    refine Set.Subsingleton.finite ?_
    intro q hq q' hq'
    exact Models.rel_eq hq hq'
  refine (MECD.hasKECD_iff_exists_localECDColouring hLfin).mpr ?_
  have hgex : ∃ g : Sym2 β × α → ℕ × Bool, ∀ q1 q,
      (A.Valid q1 ∧ Sym2.map e q1 = q.1 ∧ ∃ x ∈ q1, (A.at' x : α) = q.2) → g q = f q1 := by
    classical
    refine ⟨fun q => if hq : ∃ q1, A.Valid q1 ∧ Sym2.map e q1 = q.1 ∧
        ∃ x ∈ q1, (A.at' x : α) = q.2 then f (Classical.choose hq) else (0, false), ?_⟩
    intro q1 q hr
    have hex : ∃ q1', A.Valid q1' ∧ Sym2.map e q1' = q.1 ∧ ∃ x ∈ q1', (A.at' x : α) = q.2 :=
      ⟨q1, hr⟩
    dsimp only
    rw [dite_eq_left hex, h.rel_unique (Classical.choose_spec hex) hr]
  obtain ⟨g, hg⟩ := hgex
  have hAd : ∀ q (b : β), (MECD.lineMultigraph G).Inc q b → ∃ d, e d = b := by
    intro q b hi
    obtain ⟨c, hc⟩ := hi
    obtain ⟨-, -, hv, -⟩ := MECD.lineMultigraph_isLink_iff.1 hc
    obtain ⟨d, hd, -⟩ := h.exists_dart hv
    exact ⟨d, hd⟩
  refine ⟨g, ?_⟩
  unfold MECD.LocalECDColoring
  refine ⟨?_, ?_, ?_⟩
  · intro b q q' hq hq' hne hcls
    obtain ⟨d, hd⟩ := hAd q b hq
    have hqd : (MECD.lineMultigraph G).Inc q (e d) := by
      rw [hd]
      exact hq
    have hq'd : (MECD.lineMultigraph G).Inc q' (e d) := by
      rw [hd]
      exact hq'
    obtain ⟨q1, hr1⟩ := h.exists_rel hq.edge_mem
    obtain ⟨q2, hr2⟩ := h.exists_rel hq'.edge_mem
    have hs1 := (h.inc_iff hr1 d).mp hqd
    have hs2 := (h.inc_iff hr2 d).mp hq'd
    rw [hg q1 q hr1, hg q2 q' hr2] at hcls ⊢
    have hne12 : q1 ≠ q2 := by
      rintro rfl
      exact hne (Models.rel_eq hr1 hr2)
    exact hf.sep d q1 q2 hs1 hs2 trivial trivial hne12 hcls
  · intro b q hq
    obtain ⟨d, hd⟩ := hAd q b hq
    have hqd : (MECD.lineMultigraph G).Inc q (e d) := by
      rw [hd]
      exact hq
    obtain ⟨q1, hr1⟩ := h.exists_rel hq.edge_mem
    obtain ⟨q2, hs2, -, hne12, hcls⟩ := hf.part d q1 ((h.inc_iff hr1 d).mp hqd) trivial
    have hs2u : A.Valid q2 ∧ (d ∈ q2 ∨ A.inv d ∈ q2) := hs2
    obtain ⟨hv2, hdq⟩ := hs2u
    obtain ⟨x, hx, hxe⟩ : ∃ x ∈ q2, e x = e d := by
      rcases hdq with hdq | hdq
      · exact ⟨d, hdq, rfl⟩
      · exact ⟨A.inv d, hdq, h.e_inv d⟩
    have hr2 : A.Valid q2 ∧ Sym2.map e q2 = (Sym2.map e q2, (A.at' x : α)).1 ∧
        ∃ x' ∈ q2, (A.at' x' : α) = (Sym2.map e q2, (A.at' x : α)).2 :=
      ⟨hv2, rfl, x, hx, rfl⟩
    refine ⟨(Sym2.map e q2, (A.at' x : α)), ?_, ?_, ?_⟩
    · rw [← hd]
      exact (h.inc_iff hr2 d).mpr hs2
    · intro heq
      have hr2' : A.Valid q2 ∧ Sym2.map e q2 = q.1 ∧ ∃ x' ∈ q2, (A.at' x' : α) = q.2 := by
        rw [← heq]
        exact hr2
      exact hne12 (h.rel_unique hr2' hr1)
    · rw [hg q2 _ hr2, hg q1 q hr1]
      exact hcls
  · intro q hq
    obtain ⟨q1, hr1⟩ := h.exists_rel hq
    rw [hg q1 q hr1]
    exact hf.lt q1 hr1.1 trivial

end MECD.RLine
