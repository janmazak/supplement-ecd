module

public import MECD.ConnectivityPaper
public import Cubic.Multigraph.Bridge
public import Cubic.Multigraph.Degree

@[expose] public section

/-!
# Line graphs of multigraphs: claims from the running text of Sections 3 and 11
-/

namespace MECD

open Graph

universe u v

variable {α : Type u} {β : Type v}

/-- The line graph of a multigraph: vertices are the edges of `G`, and for every vertex `v` and every
pair of distinct edges at `v` there is one edge `(s(e, f), v)`. Parallel edges are joined twice. -/
def lineMultigraph (G : Graph α β) : Graph β (Sym2 β × α) where
  vertexSet := E(G)
  IsLink q e f := q.1 = s(e, f) ∧ e ≠ f ∧ G.Inc e q.2 ∧ G.Inc f q.2
  isLink_symm := by
    intro q _
    exact ⟨fun e f h => ⟨h.1.trans Sym2.eq_swap, h.2.1.symm, h.2.2.2, h.2.2.1⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro q x y z w h1 h2
    have h := h1.1.symm.trans h2.1
    rcases Sym2.eq_iff.mp h with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  left_mem_of_isLink := by
    intro q x y h
    exact h.2.2.1.edge_mem

variable {G : Graph α β}

instance lineMultigraph_loopless : (lineMultigraph G).Loopless := ⟨fun _ _ h => h.2.1 rfl⟩

/-- The links of the line graph, unfolded. -/
theorem lineMultigraph_isLink_iff {q : Sym2 β × α} {e f : β} :
    (lineMultigraph G).IsLink q e f ↔ q.1 = s(e, f) ∧ e ≠ f ∧ G.Inc e q.2 ∧ G.Inc f q.2 :=
  Iff.rfl

/-- The line graph of a `d`-regular graph is `(2d - 2)`-regular. -/
theorem degree_lineMultigraph [G.Loopless] (hE : E(G).Finite) {d : ℕ}
    (hreg : ∀ x ∈ V(G), G.degree x = d) {e : β} (he : e ∈ E(G)) :
    (lineMultigraph G).degree e = 2 * d - 2 := by
  classical
  obtain ⟨x, y, hxy⟩ := (G.edge_mem_iff_exists_isLink e).mp he
  have hfin : ∀ z : α, {f : β | G.Inc f z}.Finite := fun z => hE.subset (fun f hf => hf.edge_mem)
  have hcount : ∀ z : α, G.degree z = d → G.Inc e z →
      {f : β | G.Inc f z ∧ f ≠ e}.ncard = d - 1 := by
    intro z hz hez
    have hset : {f : β | G.Inc f z ∧ f ≠ e} = {f : β | G.Inc f z} \ {e} := by
      ext f
      simp [ne_eq]
    rw [hset, Set.ncard_sdiff_singleton_of_mem (show e ∈ {f : β | G.Inc f z} from hez),
      ncard_inc_eq_degree z, hz]
  have hxy' : x ≠ y := hxy.ne
  have hAx := hcount x (hreg x hxy.left_mem) hxy.inc_left
  have hAy := hcount y (hreg y hxy.right_mem) hxy.inc_right
  have hL : {q : Sym2 β × α | (lineMultigraph G).Inc q e} =
      (fun f : β => (s(e, f), x)) '' {f : β | G.Inc f x ∧ f ≠ e} ∪
        (fun f : β => (s(e, f), y)) '' {f : β | G.Inc f y ∧ f ≠ e} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image]
    constructor
    · rintro ⟨f, hq⟩
      obtain ⟨h1, h2, h3, h4⟩ := lineMultigraph_isLink_iff.1 hq
      rcases h3.eq_or_eq_of_isLink hxy with h5 | h5
      · exact Or.inl ⟨f, ⟨h5 ▸ h4, Ne.symm h2⟩, Prod.ext h1.symm h5.symm⟩
      · exact Or.inr ⟨f, ⟨h5 ▸ h4, Ne.symm h2⟩, Prod.ext h1.symm h5.symm⟩
    · rintro (⟨f, ⟨hf, hfe⟩, rfl⟩ | ⟨f, ⟨hf, hfe⟩, rfl⟩)
      · have hl : (lineMultigraph G).IsLink (s(e, f), x) e f :=
          lineMultigraph_isLink_iff.2 ⟨rfl, Ne.symm hfe, hxy.inc_left, hf⟩
        exact hl.inc_left
      · have hl : (lineMultigraph G).IsLink (s(e, f), y) e f :=
          lineMultigraph_isLink_iff.2 ⟨rfl, Ne.symm hfe, hxy.inc_right, hf⟩
        exact hl.inc_left
  have hdisj : Disjoint ((fun f : β => (s(e, f), x)) '' {f : β | G.Inc f x ∧ f ≠ e})
      ((fun f : β => (s(e, f), y)) '' {f : β | G.Inc f y ∧ f ≠ e}) := by
    rw [Set.disjoint_left]
    rintro q ⟨f, _, rfl⟩ ⟨g, _, hg⟩
    exact hxy' (congrArg Prod.snd hg).symm
  have hinj : ∀ z : α, Set.InjOn (fun f : β => (s(e, f), z)) {f : β | G.Inc f z ∧ f ≠ e} := by
    intro z f _ g _ hfg
    exact Sym2.congr_right.mp (congrArg Prod.fst hfg)
  have hfinA : {f : β | G.Inc f x ∧ f ≠ e}.Finite := (hfin x).subset (fun f hf => hf.1)
  have hfinB : {f : β | G.Inc f y ∧ f ≠ e}.Finite := (hfin y).subset (fun f hf => hf.1)
  have hdeg : (lineMultigraph G).degree e =
      {q : Sym2 β × α | (lineMultigraph G).Inc q e}.ncard := by
    rw [← Nat.card_coe_set_eq]
    exact Graph.degree_eq_incidence_card (lineMultigraph G) e
  rw [hdeg, hL, Set.ncard_union_eq hdisj (hfinA.image _) (hfinB.image _),
    (hinj x).ncard_image, (hinj y).ncard_image, hAx, hAy]
  omega

theorem lineMultigraph_connected (hconn : G.Connected) (hE : E(G).Nonempty) :
    (lineMultigraph G).Connected := by
  -- edges at a common vertex are equal or adjacent in the line graph
  have hstar : ∀ (w : α) (f g : β), G.Inc f w → G.Inc g w →
      Relation.ReflTransGen (lineMultigraph G).Adj f g := by
    intro w f g hf hg
    by_cases hfg : f = g
    · subst hfg
      exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single
        ⟨(s(f, g), w), lineMultigraph_isLink_iff.2 ⟨rfl, hfg, hf, hg⟩⟩
  -- along a walk of `G`, consecutive edges are joined in the line graph
  have hwalk : ∀ {u w : α} (p : G.Walk u w) (f g : β), G.Inc f u → G.Inc g w →
      Relation.ReflTransGen (lineMultigraph G).Adj f g := by
    intro u w p
    induction p with
    | nil x => intro f g hf hg; exact hstar x f g hf hg
    | @cons x y z e h q ih =>
        intro f g hf hg
        exact (hstar x f e hf h.inc_left).trans (ih e g h.inc_right hg)
  have hc : G.toSimpleGraph.Connected := hconn
  have hreach : ∀ f g : β, f ∈ E(G) → g ∈ E(G) →
      Relation.ReflTransGen (lineMultigraph G).Adj f g := by
    intro f g hf hg
    obtain ⟨xf, yf, hlf⟩ := (G.edge_mem_iff_exists_isLink f).mp hf
    obtain ⟨xg, yg, hlg⟩ := (G.edge_mem_iff_exists_isLink g).mp hg
    obtain ⟨p⟩ := (Graph.Walk.nonempty_iff_reachable hlf.left_mem hlg.left_mem).mpr
      (hc.preconnected ⟨xf, hlf.left_mem⟩ ⟨xg, hlg.left_mem⟩)
    exact hwalk p f g hlf.inc_left hlg.inc_left
  obtain ⟨e0, he0⟩ := hE
  rw [Graph.connected_iff_toSimpleGraph, SimpleGraph.connected_iff]
  refine ⟨?_, ⟨⟨e0, he0⟩⟩⟩
  intro u v
  exact Graph.reachable_of_reflTransGen (hreach u.1 v.1 u.2 v.2) u.2 v.2

/-- A bridge of a connected cubic graph is a cut vertex of the line graph. -/
theorem isCutVertex_lineMultigraph_of_isBridge [G.Loopless] (hE : E(G).Finite)
    (hreg : ∀ x ∈ V(G), G.degree x = 3) {e : β} (he : G.IsBridge e) :
    IsCutVertex (lineMultigraph G) e := by
  classical
  obtain ⟨x, y, hxy, hnot⟩ := he
  -- `X`: the vertices reachable from `x` in `G` minus `e`; `y` is not among them
  obtain ⟨X, hXdef⟩ : ∃ X : Set α, X = {z | Relation.ReflTransGen (G.deleteEdges {e}).Adj x z} :=
    ⟨_, rfl⟩
  have hmemX : ∀ z, z ∈ X ↔ Relation.ReflTransGen (G.deleteEdges {e}).Adj x z := fun z => by
    rw [hXdef]
    rfl
  have hxX : x ∈ X := (hmemX x).2 Relation.ReflTransGen.refl
  have hyX : y ∉ X := fun h => hnot ((hmemX y).1 h)
  -- an edge other than `e` with an end in `X` has all its ends in `X`
  have hside : ∀ (h : β) (w z : α), h ≠ e → G.Inc h w → w ∈ X → G.Inc h z → z ∈ X := by
    intro h w z hhe hw hwX hz
    obtain ⟨u, hu⟩ := hw
    rcases hz.eq_or_eq_of_isLink hu with h1 | h1
    · rw [h1]
      exact hwX
    · rw [h1]
      exact (hmemX u).2 (Relation.ReflTransGen.tail ((hmemX w).1 hwX)
        (deleteEdges_adj_iff.2 ⟨h, hu, fun hm => hhe (Set.mem_singleton_iff.mp hm)⟩))
  -- along a line-graph walk avoiding `e`, the side `X` is kept
  have hwalk : ∀ {a b : β} (p : (lineMultigraph G).Walk a b), e ∉ p.vertices →
      (∃ w, G.Inc a w ∧ w ∈ X) → (∃ w, G.Inc b w ∧ w ∈ X) := by
    intro a b p
    induction p with
    | nil _ => intro _ hZ; exact hZ
    | @cons a' c' b' q hq p ih =>
        intro hnot' hZ
        have hne : a' ≠ e := fun h => hnot' (by simp [Graph.Walk.vertices, h])
        have hnotp : e ∉ p.vertices := fun h => hnot' (by simp [Graph.Walk.vertices, h])
        obtain ⟨w, hwa, hwX⟩ := hZ
        have hq' := lineMultigraph_isLink_iff.1 hq
        exact ih hnotp ⟨q.2, hq'.2.2.2, hside a' w q.2 hne hwa hwX hq'.2.2.1⟩
  -- two edges at `x` and `y` other than `e`, which exist since `G` is cubic
  have hother : ∀ z : α, G.degree z = 3 → ∃ f, G.Inc f z ∧ f ≠ e := by
    intro z hz
    have hfinz : {f : β | G.Inc f z}.Finite := hE.subset (fun f hf => hf.edge_mem)
    have h3 : 1 < {f : β | G.Inc f z}.ncard := by
      rw [ncard_inc_eq_degree z, hz]
      decide
    obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff hfinz).mp h3
    by_cases hae : a = e
    · exact ⟨b, hb, fun hbe => hab (hae.trans hbe.symm)⟩
    · exact ⟨a, ha, hae⟩
  obtain ⟨f, hfx, hfe⟩ := hother x (hreg x hxy.left_mem)
  obtain ⟨g, hgy, hge⟩ := hother y (hreg y hxy.right_mem)
  unfold IsCutVertex
  refine ⟨f, g, hfx.edge_mem, hgy.edge_mem, hfe, hge, fun p => ?_⟩
  by_contra hnot'
  obtain ⟨w, hgw, hwX⟩ := hwalk p hnot' ⟨x, hfx, hxX⟩
  exact hyX (hside g w y hge hgw hwX hgy)

/-- The line graph of a connected cubic graph with a bridge has no ecd. -/
theorem lineMultigraph_no_ecd_of_isBridge [G.Loopless] (hconn : G.Connected)
    (hE : E(G).Finite) (hreg : ∀ x ∈ V(G), G.degree x = 3) {e : β} (he : G.IsBridge e) :
    ¬ Nonempty (EvenCycleDecomposition (lineMultigraph G)) := by
  have hedge : e ∈ E(G) := by
    obtain ⟨x, y, hxy, -⟩ := he
    exact hxy.edge_mem
  exact four_regular_cut_vertex_no_ecd (lineMultigraph_connected hconn ⟨e, hedge⟩) hE
    (fun q hq => (degree_lineMultigraph hE hreg hq).trans rfl)
    (isCutVertex_lineMultigraph_of_isBridge hE hreg he)

/-- Section 11: the line graph of a connected 4-regular graph with a cut vertex has no 3-ecd. -/
theorem lineMultigraph_not_hasKECD_three_of_cutVertex [G.Loopless] (hconn : G.Connected)
    (hV : V(G).Finite) (hE : E(G).Finite) (hreg : ∀ x ∈ V(G), G.degree x = 4) {v : α}
    (hv : IsCutVertex G v) : ¬ (lineMultigraph G).HasKECD 3 := by
  classical
  obtain ⟨A, B, hAV, hBV, hvA, hvB, hdisj, hcover, hAclose, hBclose,
    ⟨xA, hxA, eA, hlA⟩, ⟨xB, hxB, eB, hlB⟩⟩ := cutVertex_split hconn hv
  have hvV : v ∈ V(G) := hlA.right_mem
  have hAfin : A.Finite := hV.subset hAV
  have hBfin : B.Finite := hV.subset hBV
  have hfinInc : ∀ x ∈ V(G), {h : β | G.Inc h x}.Finite :=
    fun x _ => hE.subset (fun h hh => hh.edge_mem)
  have hinc : {h : β | G.Inc h v}.Finite := hfinInc v hvV
  have hAB : ∀ x, x ∈ A → x ∈ B → False := fun x hx hxB => Set.disjoint_left.mp hdisj hx hxB
  have hBv : ∀ x ∈ B, x ≠ v := fun x hx hxv => hvB (hxv ▸ hx)
  -- the edges at `v` going to `A` (set `JA`) and to `B` (set `JB`)
  set JA : Set β := {h : β | G.Inc h v ∧ h ∈ sideEdges G A} with hJA
  set JB : Set β := {h : β | G.Inc h v ∧ h ∈ sideEdges G B} with hJB
  have hmemJA : ∀ h, h ∈ JA ↔ G.Inc h v ∧ h ∈ sideEdges G A := fun h => Iff.rfl
  have hmemJB : ∀ h, h ∈ JB ↔ G.Inc h v ∧ h ∈ sideEdges G B := fun h => Iff.rfl
  have hJAfin : JA.Finite := hinc.subset (fun h hh => hh.1)
  have hJBfin : JB.Finite := hinc.subset (fun h hh => hh.1)
  -- parity: `2 |E(A)| = 4 |A| + |JA|`, and the same for `B`
  have hcA : 2 * (sideEdges G A).ncard = 4 * A.ncard + JA.ncard :=
    side_count hAfin hvA (fun x hx => hreg x (hAV hx)) hAclose (fun x hx => hfinInc x (hAV hx))
  have hcB : 2 * (sideEdges G B).ncard = 4 * B.ncard + JB.ncard :=
    side_count hBfin hvB (fun x hx => hreg x (hBV hx)) hBclose (fun x hx => hfinInc x (hBV hx))
  have hEv : {h : β | G.Inc h v}.ncard = 4 := by
    rw [ncard_inc_eq_degree v, hreg v hvV]
  have hsplit : {h : β | G.Inc h v} = JA ∪ JB := by
    ext h
    constructor
    · intro hh
      obtain ⟨y, hy⟩ := hh
      have hyv : y ≠ v := hy.ne.symm
      rcases hcover y hy.right_mem hyv with hyA | hyB
      · exact Set.mem_union_left _ ((hmemJA h).2 ⟨⟨y, hy⟩, y, hyA, hy.inc_right⟩)
      · exact Set.mem_union_right _ ((hmemJB h).2 ⟨⟨y, hy⟩, y, hyB, hy.inc_right⟩)
    · intro hh
      rcases hh with hh | hh
      · exact ((hmemJA h).1 hh).1
      · exact ((hmemJB h).1 hh).1
  have hdisjJ : Disjoint JA JB := by
    rw [Set.disjoint_left]
    intro h hA hB
    exact not_mem_sideEdges_both hAclose hAB hBv h ((hmemJA h).1 hA).2 ((hmemJB h).1 hB).2
  have hsum : JA.ncard + JB.ncard = 4 := by
    rw [← hEv, hsplit, Set.ncard_union_eq hdisjJ hJAfin hJBfin]
  have hJApos : 0 < JA.ncard :=
    (Set.ncard_pos hJAfin).mpr ⟨eA, (hmemJA eA).2 ⟨hlA.inc_right, xA, hxA, hlA.inc_left⟩⟩
  have hJBpos : 0 < JB.ncard :=
    (Set.ncard_pos hJBfin).mpr ⟨eB, (hmemJB eB).2 ⟨hlB.inc_right, xB, hxB, hlB.inc_left⟩⟩
  have hJA2 : JA.ncard = 2 := by omega
  have hJB2 : JB.ncard = 2 := by omega
  -- the side `S` of `A`, of odd size, and its boundary in the line graph
  have hodd : Odd (sideEdges G A).ncard := Nat.odd_iff.mpr (by omega)
  have hS : sideEdges G A ⊆ V(lineMultigraph G) := by
    rintro h ⟨x, _, hx⟩
    exact hx.edge_mem
  have hbd : (lineMultigraph G).edgeBoundary (sideEdges G A) ⊆
      (fun p : β × β => ((s(p.1, p.2), v) : Sym2 β × α)) '' (JA ×ˢ JB) := by
    rintro q ⟨h, hh, k, hk, hl⟩
    obtain ⟨hq1, -, hih, hik⟩ := lineMultigraph_isLink_iff.1 hl
    have hw : q.2 = v := by
      by_contra hwv
      rcases hcover q.2 hih.vertex_mem hwv with hwA | hwB
      · exact hk ⟨q.2, hwA, hik⟩
      · exact not_mem_sideEdges_both hAclose hAB hBv h hh ⟨q.2, hwB, hih⟩
    have hkJB : k ∈ JB := by
      have hkv : G.Inc k v := hw ▸ hik
      obtain ⟨y, hy⟩ := hkv
      have hyv : y ≠ v := hy.ne.symm
      rcases hcover y hy.right_mem hyv with hyA | hyB
      · exact absurd ⟨y, hyA, hy.inc_right⟩ hk
      · exact (hmemJB k).2 ⟨⟨y, hy⟩, y, hyB, hy.inc_right⟩
    have hhJA : h ∈ JA := (hmemJA h).2 ⟨hw ▸ hih, hh⟩
    exact ⟨(h, k), Set.mk_mem_prod hhJA hkJB, Prod.ext hq1.symm hw.symm⟩
  have hprodfin : (JA ×ˢ JB).Finite := hJAfin.prod hJBfin
  have hcut : ((lineMultigraph G).edgeBoundary (sideEdges G A)).ncard < 6 := by
    have h1 := Set.ncard_le_ncard hbd (hprodfin.image _)
    have h2 : ((fun p : β × β => ((s(p.1, p.2), v) : Sym2 β × α)) '' (JA ×ˢ JB)).ncard ≤
        (JA ×ˢ JB).ncard := Set.ncard_image_le hprodfin
    rw [Set.ncard_prod, hJA2, hJB2] at h2
    omega
  -- the line graph is 6-regular and its edge set is finite
  have hEL : (lineMultigraph G).edgeSet.Finite := by
    refine (((hE.prod hE).prod hV).image
      (fun p : (β × β) × α => ((s(p.1.1, p.1.2), p.2) : Sym2 β × α))).subset ?_
    intro q hq
    obtain ⟨e1, f1, hl⟩ := ((lineMultigraph G).edge_mem_iff_exists_isLink q).mp hq
    obtain ⟨hq1, -, hi1, hi2⟩ := lineMultigraph_isLink_iff.1 hl
    exact ⟨((e1, f1), q.2),
      Set.mk_mem_prod (Set.mk_mem_prod hi1.edge_mem hi2.edge_mem) hi1.vertex_mem,
      Prod.ext hq1.symm rfl⟩
  have hreg6 : ∀ x ∈ V(lineMultigraph G), (lineMultigraph G).degree x = 6 :=
    fun q hq => (degree_lineMultigraph hE hreg hq).trans rfl
  have hnot := not_properEdgeColouring_of_small_odd_boundary hEL hreg6 hS hodd hcut
  intro hk
  obtain ⟨f, hf⟩ := hasKECD_implies_localECDColouring hk
  obtain ⟨c, hclt, hpc⟩ := properColouring_of_localECDColouring hf
  refine hnot ⟨fun q => ⟨c q % (2 * 3), Nat.mod_lt _ (by decide)⟩,
    fun x q q' hq hq' hne hcc => ?_⟩
  have h1 : c q % (2 * 3) = c q' % (2 * 3) := congrArg Fin.val hcc
  rw [Nat.mod_eq_of_lt (hclt q hq.edge_mem), Nat.mod_eq_of_lt (hclt q' hq'.edge_mem)] at h1
  exact hpc x q q' hq hq' hne h1

end MECD
