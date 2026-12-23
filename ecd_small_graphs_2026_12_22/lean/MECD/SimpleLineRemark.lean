module

public import MECD.PoleChains
public import MECD.LineMultigraph
public import MECD.External.RGraphs
public import MECD.TextClaimsConnectivity
public import MECD.CayleyAbelian

@[expose] public section

/-!
# Remark 19: simple line graphs of multigraphs
-/

namespace MECD.SimpleLineRemark

open Graph

def twoVertexFive : Graph (Fin 2) (Fin 5) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink _ x y := x ≠ y
  isLink_symm := fun _ _ => ⟨fun _ _ h => h.symm⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro e x y z w h h'
    fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;> simp_all
  edge_mem_iff_exists_isLink := by
    intro e
    constructor
    · intro _
      exact ⟨0, 1, by decide⟩
    · intro _
      trivial
  left_mem_of_isLink := by intros; trivial

instance : twoVertexFive.Loopless := ⟨by intro e x h; exact h rfl⟩

theorem twoVertexFive_isRGraph : MECD.External.IsRGraph twoVertexFive 5 := by
  classical
  refine ⟨inferInstance, Set.toFinite _, Set.toFinite _, ?_, ?_⟩
  · intro v _
    have hinc : {e | twoVertexFive.Inc e v} = Set.univ := by
      apply Set.eq_univ_of_forall
      intro e
      change ∃ y : Fin 2, v ≠ y
      fin_cases v
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
    rw [← ncard_inc_eq_degree, hinc]
    simp
  · intro S _ hodd
    have hS : S = {0} ∨ S = {1} := by
      by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
      · have : S = Set.univ := by ext x; fin_cases x <;> simp [h0, h1]
        rw [this] at hodd
        exfalso
        rcases hodd with ⟨k, hk⟩
        norm_num at hk
      · left
        ext x
        fin_cases x <;> simp [h0, h1]
      · right
        ext x
        fin_cases x <;> simp [h0, h1]
      · have : S = ∅ := by ext x; fin_cases x <;> simp [h0, h1]
        rw [this] at hodd
        exfalso
        rcases hodd with ⟨k, hk⟩
        norm_num at hk
    rcases hS with hS | hS
    · rw [hS]
      norm_num [Graph.edgeBoundary, twoVertexFive]
    · rw [hS]
      norm_num [Graph.edgeBoundary, twoVertexFive]

variable {α β : Type*} {G : Graph α β}

noncomputable def edgeMultiplicity (G : Graph α β) (x y : α) : ℕ :=
  {f | G.IsLink f x y}.ncard

/-- Each of the five parallel edges has the same multiplicity. -/
theorem twoVertexFive_edgeMultiplicity {e : Fin 5} {x y : Fin 2} (he : twoVertexFive.IsLink e x y) :
    edgeMultiplicity twoVertexFive x y = 5 := by
  have hset : {f : Fin 5 | twoVertexFive.IsLink f x y} = Set.univ :=
    Set.eq_univ_of_forall (fun _ => he)
  simp [edgeMultiplicity, hset]

theorem simple_line_adj_iff [G.Loopless] {e f : β} (he : e ∈ E(G)) (hf : f ∈ E(G))
    {x y : α} (hxy : G.IsLink e x y) :
    (lineMultigraph G).toSimpleGraph.Adj ⟨e, he⟩ ⟨f, hf⟩ ↔
      f ≠ e ∧ (G.Inc f x ∨ G.Inc f y) := by
  rw [Graph.toSimpleGraph_adj_iff]
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨-, hfe, hqe, hqf⟩ := lineMultigraph_isLink_iff.mp hq
    have hqex := (Graph.inc_iff_of_isLink (G := G) hxy).mp hqe
    rcases hqex with hqex | hqey
    · rw [hqex] at hqf
      exact ⟨hfe.symm, Or.inl hqf⟩
    · rw [hqey] at hqf
      exact ⟨hfe.symm, Or.inr hqf⟩
  · rintro ⟨hfe, hfx | hfy⟩
    · have hne : (⟨e, he⟩ : V(lineMultigraph G)).val ≠ (⟨f, hf⟩ : V(lineMultigraph G)).val := by
        intro h
        exact hfe h.symm
      exact ⟨(s(e, f), x), lineMultigraph_isLink_iff.mpr ⟨rfl, hne, hxy.inc_left, hfx⟩⟩
    · have hne : (⟨e, he⟩ : V(lineMultigraph G)).val ≠ (⟨f, hf⟩ : V(lineMultigraph G)).val := by
        intro h
        exact hfe h.symm
      exact ⟨(s(e, f), y), lineMultigraph_isLink_iff.mpr ⟨rfl, hne, hxy.inc_right, hfy⟩⟩

/-- Remark 19. Parallel edges at the two ends of `e` give only one neighbour each. -/
theorem simple_line_degree [G.Loopless] (hE : E(G).Finite) {r : ℕ}
    (hreg : ∀ v ∈ V(G), G.degree v = r) {e : β} (he : e ∈ E(G))
    {x y : α} (hxy : G.IsLink e x y) :
    (ofSimpleGraph (lineMultigraph G).toSimpleGraph).degree ⟨e, he⟩ =
      2 * r - edgeMultiplicity G x y - 1 := by
  classical
  let L := (lineMultigraph G).toSimpleGraph
  let A : Set β := {f | G.Inc f x ∧ f ≠ e}
  let B : Set β := {f | G.Inc f y ∧ f ≠ e}
  let C : Set β := {f | G.IsLink f x y ∧ f ≠ e}
  have hxy_ne : x ≠ y := by
    intro h
    subst y
    exact Graph.not_isLoopAt (G := G) e x hxy
  have hfiniteInc : ∀ z, {f | G.Inc f z}.Finite := fun z => hE.subset fun f hf => hf.edge_mem
  have hAfinite : A.Finite := hfiniteInc x |>.subset (by intro f hf; exact hf.1)
  have hBfinite : B.Finite := hfiniteInc y |>.subset (by intro f hf; exact hf.1)
  have hAcard : A.ncard = r - 1 := by
    have hset : A = {f | G.Inc f x} \ {e} := by ext f; simp [A, ne_eq]
    rw [hset, Set.ncard_sdiff_singleton_of_mem (show e ∈ {f | G.Inc f x} from hxy.inc_left),
      ncard_inc_eq_degree, hreg x hxy.left_mem]
  have hBcard : B.ncard = r - 1 := by
    have hset : B = {f | G.Inc f y} \ {e} := by ext f; simp [B, ne_eq]
    rw [hset, Set.ncard_sdiff_singleton_of_mem (show e ∈ {f | G.Inc f y} from hxy.inc_right),
      ncard_inc_eq_degree, hreg y hxy.right_mem]
  have hCeq : C = {f | G.IsLink f x y} \ {e} := by
    ext f
    simp [C, ne_eq]
  have hCcard : C.ncard = edgeMultiplicity G x y - 1 := by
    rw [hCeq, Set.ncard_sdiff_singleton_of_mem
      (show e ∈ {f | G.IsLink f x y} from hxy), edgeMultiplicity]
  have hAB : A ∩ B = C := by
    ext f
    constructor
    · rintro ⟨⟨hfx, hfe⟩, ⟨hfy, -⟩⟩
      obtain ⟨z, hfz⟩ := hfx
      rcases hfy.eq_or_eq_of_isLink hfz with hyx | hyz
      · exact False.elim (hxy_ne hyx.symm)
      · subst z
        exact ⟨hfz, hfe⟩
    · rintro ⟨hlink, hfe⟩
      exact ⟨⟨hlink.inc_left, hfe⟩, ⟨hlink.inc_right, hfe⟩⟩
  have hNimage : (fun z : V(lineMultigraph G) => z.1) '' L.neighborSet ⟨e, he⟩ = A ∪ B := by
    ext f
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hAdj := (simple_line_adj_iff (G := G) he z.2 hxy).mp hz
      rcases hAdj with ⟨hfe, hfx | hfy⟩
      · exact Or.inl ⟨hfx, hfe⟩
      · exact Or.inr ⟨hfy, hfe⟩
    · intro hf
      rcases hf with ⟨hfx, hfe⟩ | ⟨hfy, hfe⟩
      · refine ⟨⟨f, hfx.edge_mem⟩, ?_, rfl⟩
        exact (simple_line_adj_iff (G := G) he hfx.edge_mem hxy).mpr ⟨hfe, Or.inl hfx⟩
      · refine ⟨⟨f, hfy.edge_mem⟩, ?_, rfl⟩
        exact (simple_line_adj_iff (G := G) he hfy.edge_mem hxy).mpr ⟨hfe, Or.inr hfy⟩
  have hcardN : (L.neighborSet ⟨e, he⟩).ncard = (A ∪ B).ncard := by
    rw [← hNimage, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hmpos : 0 < edgeMultiplicity G x y := by
    have hlinkfin : {f | G.IsLink f x y}.Finite :=
      (hfiniteInc x).subset (by intro f hf; exact hf.inc_left)
    rw [edgeMultiplicity, Set.ncard_pos hlinkfin]
    exact ⟨e, hxy⟩
  have hmle : edgeMultiplicity G x y ≤ r := by
    unfold edgeMultiplicity
    calc
      {f | G.IsLink f x y}.ncard ≤ {f | G.Inc f x}.ncard :=
        Set.ncard_le_ncard (by intro f hf; exact hf.inc_left) (hfiniteInc x)
      _ = G.degree x := by rw [ncard_inc_eq_degree]
      _ = r := hreg x hxy.left_mem
  have hunion := Set.ncard_union_add_ncard_inter A B hAfinite hBfinite
  have : (A ∪ B).ncard = (r - 1) + (r - 1) - (edgeMultiplicity G x y - 1) := by
    rw [hAB, hAcard, hBcard, hCcard] at hunion
    have hr : 1 ≤ r := by omega
    have hm : 1 ≤ edgeMultiplicity G x y := by omega
    omega
  rw [PoleChains.degree_ofSimpleGraph_eq_ncard]
  change (L.neighborSet ⟨e, he⟩).ncard = _
  rw [hcardN, this]
  omega

private def twoVertexFive_lineIso :
    (lineMultigraph twoVertexFive).toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 5)) where
  toEquiv := {
    toFun := fun e => e.1
    invFun := fun e => ⟨e, by trivial⟩
    left_inv := by intro e; cases e; rfl
    right_inv := by intro e; rfl }
  map_rel_iff' := by
    intro e f
    change e.1 ≠ f.1 ↔ (e ≠ f ∧ (lineMultigraph twoVertexFive).Adj e.1 f.1)
    constructor
    · intro hne
      refine ⟨fun heq => hne (congrArg Subtype.val heq), ?_⟩
      refine ⟨(s(e.1, f.1), (0 : Fin 2)), ?_⟩
      apply lineMultigraph_isLink_iff.mpr
      refine ⟨rfl, ?_, ?_, ?_⟩
      · exact fun h => hne h
      · change ∃ z : Fin 2, (0 : Fin 2) ≠ z
        exact ⟨1, by decide⟩
      · change ∃ z : Fin 2, (0 : Fin 2) ≠ z
        exact ⟨1, by decide⟩
    · rintro ⟨hne, -⟩
      exact fun heq => hne (Subtype.ext heq)

theorem twoVertexFive_simpleLineGraph_isK5 :
    Nonempty ((lineMultigraph twoVertexFive).toSimpleGraph ≃g
      (⊤ : SimpleGraph (Fin 5))) := ⟨twoVertexFive_lineIso⟩

theorem twoVertexFive_simpleLineGraph_noECD :
    ¬ Nonempty (Graph.EvenCycleDecomposition
      (Graph.ofSimpleGraph ((lineMultigraph twoVertexFive).toSimpleGraph))) := by
  rintro ⟨D⟩
  have hK : Graph.HasKECD (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 5))) D.count := by
    obtain ⟨φ⟩ := twoVertexFive_simpleLineGraph_isK5
    exact MECD.CayleyAbelian.hasKECD_of_iso φ (MECD.hasKECD_count D)
  exact MECD.complete_five_no_ecd ⟨hK.choose⟩

end MECD.SimpleLineRemark
