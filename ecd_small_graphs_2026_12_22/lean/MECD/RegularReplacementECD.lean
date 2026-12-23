module

public import MECD.ColoringTransport
public import MECD.TwoEdgeCutGlue
public import MECD.BipartiteECD
public import MECD.ThreeVertexFamily
public import MECD.RegularReplacement
public import MECD.RegularReplacementDegree
public import MECD.RegularReplacementCut
public import MECD.RegularReplacementConnectivity

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-! ECD-index arguments for the regular edge replacement construction.

The construction specializes `lem:regular-edge-replacement` to the three-vertex seeds.
Proof skeleton for `thm:simple-regular-large-index`: (i) identify both cut closures by incidence
bijections of their actual vertices and edges; (ii) apply the proper 2-edge-cut index formula and
induct over the replaced edge set; (iii) use the complete bipartite gadget index and the
three-vertex base graph index. -/

namespace MECD.RegularReplacement

open Graph
open Classical

private theorem sideClosure_loopless_of_ne {α : Type*} {β : Type*} {G : Graph α β}
    {A : Set α} {x₁ x₂ : α} {hx₁ : x₁ ∈ A} {hx₂ : x₂ ∈ A}
    [G.Loopless] (hne : x₁ ≠ x₂) : (sideClosure G A hx₁ hx₂).Loopless := by
  refine ⟨?_⟩
  intro f x h
  cases f with
  | inl e =>
    exact Graph.not_isLoopAt G e x h.1
  | inr u =>
    rcases h with ⟨hx₁', hx₂'⟩ | ⟨hx₂', hx₁'⟩
    · exact hne (hx₁'.symm.trans hx₂')
    · exact hne (hx₁'.symm.trans hx₂')

/-- The complete bipartite replacement gadget has ecd index `2 * t`. -/
theorem completeBipartite_ecdIndex (t : ℕ) (ht : 0 < t) :
    Graph.ecdIndex (completeBipartite t) = ((2 * t : ℕ) : ℕ∞) := by
  apply MECD.ecdIndex_eq_of_eulerian_bipartite (Set.toFinite _) ?_ ?_ (2 * t) ?_
  · intro v hv
    rw [completeBipartite_degree]
    exact ⟨2 * t, by omega⟩
  · refine ⟨fun v => v.1, ?_⟩
    intro e x y h
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂]
      change false ≠ true
      decide
    · rw [h₁, h₂]
      change true ≠ false
      decide
  · rw [completeBipartite_maxDegree t ht]
    have h : 2 * (2 * t) = 4 * t := by omega
    exact_mod_cast h.symm

/-- Actual vertices of the unreplaced stage are the three seed vertices. -/
def stageEmpty_vertexEquiv (t : ℕ) (ht : 0 < t) :
    {v : Vertex t // v ∈ V(stage t ht ∅)} ≃ {v : Fin 3 // v ∈ V(threeVertexGraph t)} where
  toFun v := ⟨v.1.elim id (fun _ => 0), Set.mem_univ _⟩
  invFun v := ⟨Sum.inl v.1, by simp [stage]⟩
  left_inv v := by
    rcases v with ⟨v, hv⟩
    apply Subtype.ext
    cases v with
    | inl a => rfl
    | inr p =>
      have hx := hv
      simp [stage] at hx
  right_inv v := by
    apply Subtype.ext
    rfl

/-- Actual edges of the unreplaced stage are the seed edges. -/
def stageEmpty_edgeEquiv (t : ℕ) (ht : 0 < t) :
    {e : Edge t // e ∈ E(stage t ht ∅)} ≃ {e : Fin 3 × Fin (2 * t) // e ∈ E(threeVertexGraph t)} where
  toFun e := ⟨e.1.elim id (fun _ => (0, ⟨0, by omega⟩)), Set.mem_univ _⟩
  invFun e := ⟨Sum.inl e.1, by simp [stage, active]⟩
  left_inv e := by
    rcases e with ⟨e, he⟩
    apply Subtype.ext
    cases e with
    | inl a => rfl
    | inr p =>
      rcases p with ⟨a, q⟩
      cases q <;> have hx := he <;> simp [stage, active] at hx
  right_inv e := by
    apply Subtype.ext
    rfl

/-- The empty stage and the three-vertex seed have the same actual incidence structure. -/
theorem stageEmpty_incidence (t : ℕ) (ht : 0 < t)
    (e : {e : Edge t // e ∈ E(stage t ht ∅)})
    (x : {x : Vertex t // x ∈ V(stage t ht ∅)}) :
    (threeVertexGraph t).Inc (stageEmpty_edgeEquiv t ht e).val
      (stageEmpty_vertexEquiv t ht x).val ↔ (stage t ht ∅).Inc e.val x.val := by
  rcases e with ⟨e, he⟩
  rcases x with ⟨x, hx⟩
  cases e with
  | inl e =>
    cases x with
    | inl x =>
      change (threeVertexGraph t).Inc e x ↔ (stage t ht ∅).Inc (.inl e) (.inl x)
      rw [threeVertexGraph_inc_iff, stage_inc_iff]
      simp [active, ends]
    | inr p => simp [stage] at hx
  | inr p =>
    rcases p with ⟨a, q⟩
    cases q <;> simp [stage, active] at he

/-- The unreplaced stage is exactly the three-vertex seed graph on its actual vertices and edges. -/
theorem stageEmpty_ecdIndex (t : ℕ) (ht : 0 < t) :
    Graph.ecdIndex (stage t ht ∅) = Graph.ecdIndex (threeVertexGraph t) :=
  MECD.ecdIndex_eq_of_actualIncidenceEquiv (Set.toFinite _) (Set.toFinite _)
    (stageEmpty_vertexEquiv t ht) (stageEmpty_edgeEquiv t ht) (stageEmpty_incidence t ht)

/-- The closure on the gadget shore of a replaced seed edge. -/
noncomputable def gadgetClosure (t : ℕ) (ht : 0 < t) (S : Finset (SeedEdge t))
    (e : SeedEdge t) (he : e ∈ S) : Graph (Vertex t) (Edge t ⊕ Unit) :=
  sideClosure (stage t ht S) (shore t e)
    (stage_properCut t ht S e he).x₁_mem (stage_properCut t ht S e he).x₂_mem

/-- The closure on the complementary side of a replaced seed edge. -/
noncomputable def outsideClosure (t : ℕ) (ht : 0 < t) (S : Finset (SeedEdge t))
    (e : SeedEdge t) (he : e ∈ S) : Graph (Vertex t) (Edge t ⊕ Unit) :=
  sideClosure (stage t ht S) (V(stage t ht S) \ shore t e)
    (stage_properCut t ht S e he).y₁_mem (stage_properCut t ht S e he).y₂_mem

/-- The gadget shore's actual vertices are precisely its Boolean side and port. -/
noncomputable def gadgetClosure_vertexEquiv (t : ℕ) (ht : 0 < t)
    (S : Finset (SeedEdge t)) (e : SeedEdge t) (he : e ∈ S) :
    {v : Bool × Port t // v ∈ V(completeBipartite t)} ≃
      {v : Vertex t // v ∈ V(gadgetClosure t ht S e he)} where
  toFun v := ⟨.inr (e, v.1), ⟨v.1.1, v.1.2, rfl⟩⟩
  invFun v := by
    rcases v with ⟨v, _⟩
    cases v with
    | inl _ => exact ⟨(false, zeroPort t ht), Set.mem_univ _⟩
    | inr p =>
      rcases p with ⟨_, b, i⟩
      exact ⟨(b, i), Set.mem_univ _⟩
  left_inv v := by
    rcases v with ⟨v, hv⟩
    apply Subtype.ext
    cases v with
    | mk b k => rfl
  right_inv v := by
    rcases v with ⟨v, hv⟩
    apply Subtype.ext
    change v ∈ shore t e at hv
    cases v with
    | inl a => simp [shore] at hv
    | inr p =>
      rcases p with ⟨e', b, i⟩
      rcases hv with ⟨b', i', hEq⟩
      have heq : e' = e := congrArg Prod.fst (Sum.inr.inj hEq)
      subst e'
      rfl

/-- The missing gadget edge `(0,0)` is the fresh closure edge; every other gadget edge remains
an internal edge. -/
noncomputable def gadgetClosure_edgeMap (t : ℕ) (ht : 0 < t) (S : Finset (SeedEdge t))
    (e : SeedEdge t) (he : e ∈ S) :
    {f : Port t × Port t // f ∈ E(completeBipartite t)} →
      {f : Edge t ⊕ Unit // f ∈ E(gadgetClosure t ht S e he)} := by
  classical
  intro f
  by_cases hzero : f.1 = (zeroPort t ht, zeroPort t ht)
  · refine ⟨Sum.inr (), ?_⟩
    apply Graph.IsLink.edge_mem
    change (gadgetClosure t ht S e he).IsLink (Sum.inr ())
      (stage_properCut t ht S e he).x₁ (stage_properCut t ht S e he).x₂
    simp [gadgetClosure, sideClosure]
  · let u : Vertex t := .inr (e, (false, f.1.1))
    let v : Vertex t := .inr (e, (true, f.1.2))
    have hG : (stage t ht S).IsLink (.inr (e, .inr f.1)) u v := by
      apply (stage_isLink_iff t ht S (.inr (e, .inr f.1)) u v).2
      exact ⟨⟨he, hzero⟩, Or.inl rfl⟩
    have hH : (gadgetClosure t ht S e he).IsLink
        (Sum.inl (.inr (e, .inr f.1))) u v := by
      change (stage t ht S).IsLink (.inr (e, .inr f.1)) u v ∧ u ∈ shore t e ∧ v ∈ shore t e
      exact ⟨hG, ⟨false, f.1.1, rfl⟩, ⟨true, f.1.2, rfl⟩⟩
    exact ⟨Sum.inl (.inr (e, .inr f.1)), Graph.IsLink.edge_mem hH⟩

/-- The actual edges of the gadget closure are in bijection with all port pairs. -/
noncomputable def gadgetClosure_edgeEquiv (t : ℕ) (ht : 0 < t)
    (S : Finset (SeedEdge t)) (e : SeedEdge t) (he : e ∈ S) :
    {f : Port t × Port t // f ∈ E(completeBipartite t)} ≃
      {f : Edge t ⊕ Unit // f ∈ E(gadgetClosure t ht S e he)} :=
  Equiv.ofBijective (gadgetClosure_edgeMap t ht S e he) ⟨by
    intro p q hpq
    have hv := congrArg Subtype.val hpq
    by_cases hp : p.1 = (zeroPort t ht, zeroPort t ht)
    · by_cases hq : q.1 = (zeroPort t ht, zeroPort t ht)
      · apply Subtype.ext
        exact hp.trans hq.symm
      · simp [gadgetClosure_edgeMap, hp, hq] at hv
    · by_cases hq : q.1 = (zeroPort t ht, zeroPort t ht)
      · simp [gadgetClosure_edgeMap, hp, hq] at hv
      · apply Subtype.ext
        simpa [gadgetClosure_edgeMap, hp, hq] using hv
  , by
    intro g
    rcases g with ⟨g, hg⟩
    cases g with
    | inr u =>
      refine ⟨⟨(zeroPort t ht, zeroPort t ht), Set.mem_univ _⟩, ?_⟩
      apply Subtype.ext
      simp [gadgetClosure_edgeMap]
    | inl f =>
      obtain ⟨x, y, hlink⟩ := Graph.exists_isLink_of_mem_edgeSet hg
      change (stage t ht S).IsLink f x y ∧ x ∈ shore t e ∧ y ∈ shore t e at hlink
      have hinner : f ∈ (stage t ht S).innerEdges (shore t e) :=
        ⟨x, hlink.2.1, y, hlink.2.2, hlink.1⟩
      obtain ⟨i, j, hij, rfl⟩ := stage_innerEdges_shore_iff t ht S e he f |>.mp hinner
      refine ⟨⟨(i, j), Set.mem_univ _⟩, ?_⟩
      apply Subtype.ext
      simp [gadgetClosure_edgeMap, hij]
  ⟩

private theorem sideClosure_inc_fresh_iff {α : Type*} {β : Type*} {G : Graph α β}
    {A : Set α} {x₁ x₂ : α} {hx₁ : x₁ ∈ A} {hx₂ : x₂ ∈ A} (x : α) :
    (sideClosure G A hx₁ hx₂).Inc (Sum.inr ()) x ↔ x = x₁ ∨ x = x₂ := by
  constructor
  · rintro ⟨y, hy⟩
    change (x = x₁ ∧ y = x₂) ∨ (x = x₂ ∧ y = x₁) at hy
    rcases hy with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  · intro h
    rcases h with h | h
    · subst x
      exact ⟨x₂, by change (x₁ = x₁ ∧ x₂ = x₂) ∨ (x₁ = x₂ ∧ x₂ = x₁); exact Or.inl ⟨rfl, rfl⟩⟩
    · subst x
      exact ⟨x₁, by change (x₂ = x₁ ∧ x₁ = x₂) ∨ (x₂ = x₂ ∧ x₁ = x₁); exact Or.inr ⟨rfl, rfl⟩⟩

private theorem sideClosure_inc_inl_iff {α : Type*} {β : Type*} {G : Graph α β}
    {A : Set α} {x₁ x₂ : α} {hx₁ : x₁ ∈ A} {hx₂ : x₂ ∈ A} {f : β}
    (hends : ∀ u v, G.IsLink f u v → u ∈ A ∧ v ∈ A) (x : α) :
    (sideClosure G A hx₁ hx₂).Inc (Sum.inl f) x ↔ G.Inc f x := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, hy.1⟩
  · rintro ⟨y, hy⟩
    obtain ⟨hu, hv⟩ := hends x y hy
    exact ⟨y, ⟨hy, hu, hv⟩⟩

private theorem gadgetClosure_internal_hends (t : ℕ) (ht : 0 < t)
    (S : Finset (SeedEdge t)) (e : SeedEdge t) (i j : Port t) :
    ∀ u v, (stage t ht S).IsLink (.inr (e, .inr (i, j))) u v →
      u ∈ shore t e ∧ v ∈ shore t e := by
  intro u v h
  have hshape := (stage_isLink_iff t ht S (.inr (e, .inr (i, j))) u v).mp h
  rcases hshape.2 with hshape | hshape
  · have hu : u = (ends t ht (.inr (e, .inr (i, j)))).1 := (congrArg Prod.fst hshape).symm
    have hv : v = (ends t ht (.inr (e, .inr (i, j)))).2 := (congrArg Prod.snd hshape).symm
    rw [hu, hv]
    exact ⟨⟨false, i, rfl⟩, ⟨true, j, rfl⟩⟩
  · have hv : v = (ends t ht (.inr (e, .inr (i, j)))).1 := (congrArg Prod.fst hshape).symm
    have hu : u = (ends t ht (.inr (e, .inr (i, j)))).2 := (congrArg Prod.snd hshape).symm
    rw [hu, hv]
    exact ⟨⟨true, j, rfl⟩, ⟨false, i, rfl⟩⟩

/-- The gadget closure and the complete bipartite graph have the same actual incidence. -/
theorem gadgetClosure_incidence (t : ℕ) (ht : 0 < t) (S : Finset (SeedEdge t))
    (e : SeedEdge t) (he : e ∈ S)
    (f : {f : Port t × Port t // f ∈ E(completeBipartite t)})
    (v : {v : Bool × Port t // v ∈ V(completeBipartite t)}) :
    (gadgetClosure t ht S e he).Inc (gadgetClosure_edgeEquiv t ht S e he f).val
      (gadgetClosure_vertexEquiv t ht S e he v).val ↔
        (completeBipartite t).Inc f.val v.val := by
  rcases f with ⟨f, hf⟩
  rcases v with ⟨v, hv⟩
  rcases f with ⟨i, j⟩
  rcases v with ⟨b, k⟩
  by_cases hzero : (i, j) = (zeroPort t ht, zeroPort t ht)
  · have hEdge : (gadgetClosure_edgeEquiv t ht S e he ⟨(i, j), hf⟩).val = Sum.inr () := by
      simp [Equiv.ofBijective, gadgetClosure_edgeEquiv, gadgetClosure_edgeMap, hzero]
    have hVert : (gadgetClosure_vertexEquiv t ht S e he ⟨(b, k), hv⟩).val =
        .inr (e, (b, k)) := rfl
    rw [hEdge, hVert]
    change (sideClosure (stage t ht S) (shore t e)
      (stage_properCut t ht S e he).x₁_mem (stage_properCut t ht S e he).x₂_mem).Inc
        (Sum.inr ()) (.inr (e, (b, k))) ↔ (completeBipartite t).Inc (i, j) (b, k)
    rw [sideClosure_inc_fresh_iff, completeBipartite_inc_iff]
    have hi : i = zeroPort t ht := congrArg Prod.fst hzero
    have hj : j = zeroPort t ht := congrArg Prod.snd hzero
    subst i
    subst j
    simp [stage_properCut, zeroPort]
  · have hends := gadgetClosure_internal_hends t ht S e i j
    have hEdge : (gadgetClosure_edgeEquiv t ht S e he ⟨(i, j), hf⟩).val =
        Sum.inl (.inr (e, .inr (i, j))) := by
      simp [Equiv.ofBijective, gadgetClosure_edgeEquiv, gadgetClosure_edgeMap, hzero]
    have hVert : (gadgetClosure_vertexEquiv t ht S e he ⟨(b, k), hv⟩).val =
        .inr (e, (b, k)) := rfl
    rw [hEdge, hVert]
    change (sideClosure (stage t ht S) (shore t e)
      (stage_properCut t ht S e he).x₁_mem (stage_properCut t ht S e he).x₂_mem).Inc
        (Sum.inl (.inr (e, .inr (i, j)))) (.inr (e, (b, k))) ↔
      (completeBipartite t).Inc (i, j) (b, k)
    rw [sideClosure_inc_inl_iff hends]
    rw [stage_inc_iff, completeBipartite_inc_iff]
    have hnonzero : (i, j) ≠ (zeroPort t ht, zeroPort t ht) := hzero
    simp [active, ends, he, hnonzero]

/-- The ecd index of the gadget-side closure is `2 * t`. -/
theorem gadgetClosure_ecdIndex (t : ℕ) (ht : 0 < t) (S : Finset (SeedEdge t))
    (e : SeedEdge t) (he : e ∈ S) :
    Graph.ecdIndex (gadgetClosure t ht S e he) = ((2 * t : ℕ) : ℕ∞) := by
  let T := stage_properCut t ht S e he
  have hloop : (gadgetClosure t ht S e he).Loopless :=
    sideClosure_loopless_of_ne (G := stage t ht S) T.x_ne
  have : (gadgetClosure t ht S e he).Loopless := hloop
  have hindex : Graph.ecdIndex (completeBipartite t) =
      Graph.ecdIndex (gadgetClosure t ht S e he) :=
    MECD.ecdIndex_eq_of_actualIncidenceEquiv
      (G := completeBipartite t) (H := gadgetClosure t ht S e he)
      (Set.toFinite _) (Set.toFinite _)
    (gadgetClosure_vertexEquiv t ht S e he) (gadgetClosure_edgeEquiv t ht S e he)
    (gadgetClosure_incidence t ht S e he)
  simpa [completeBipartite_ecdIndex t ht] using hindex.symm

/-- Outside a gadget shore, the stage's actual vertices are exactly those of the stage with that
seed edge erased from the replaced set. -/
noncomputable def outsideClosure_vertexEquiv (t : ℕ) (ht : 0 < t)
    (S : Finset (SeedEdge t)) (e : SeedEdge t) (he : e ∈ S) :
    {v : Vertex t // v ∈ V(stage t ht (S.erase e))} ≃
      {v : Vertex t // v ∈ V(outsideClosure t ht S e he)} where
  toFun v := by
    rcases v with ⟨v, hv⟩
    change v ∈ V(stage t ht (S.erase e)) at hv
    cases v with
    | inl a => exact ⟨.inl a, ⟨by simp [stage], by simp [shore]⟩⟩
    | inr p =>
      rcases p with ⟨e', b, i⟩
      have hp : e' ∈ S.erase e := by simpa [stage] using hv
      have hp' := Finset.mem_erase.mp hp
      refine ⟨.inr (e', (b, i)), ⟨?_, ?_⟩⟩
      · simp [stage, hp'.2]
      · simp only [shore, Set.mem_ofPred_eq, not_exists]
        intro b' i' hEq
        have heq : e' = e := congrArg Prod.fst (Sum.inr.inj hEq)
        exact hp'.1 heq
  invFun v := by
    rcases v with ⟨v, hv⟩
    change v ∈ V(stage t ht S) \ shore t e at hv
    cases v with
    | inl a => exact ⟨.inl a, by simp [stage]⟩
    | inr p =>
      rcases p with ⟨e', b, i⟩
      have heS : e' ∈ S := by simpa [stage] using hv.1
      have heNe : e' ≠ e := by
        intro heq
        apply hv.2
        subst e'
        exact ⟨b, i, rfl⟩
      exact ⟨.inr (e', (b, i)), by simp [stage, Finset.mem_erase, heNe, heS]⟩
  left_inv v := by
    rcases v with ⟨v, hv⟩
    apply Subtype.ext
    cases v with
    | inl a => rfl
    | inr p => rcases p with ⟨e', b, i⟩; rfl
  right_inv v := by
    rcases v with ⟨v, hv⟩
    apply Subtype.ext
    cases v with
    | inl a => rfl
    | inr p => rcases p with ⟨e', b, i⟩; rfl

theorem stageErase_active_to_stage (t : ℕ) (ht : 0 < t) (S : Finset (SeedEdge t))
    (e : SeedEdge t) {f : Edge t}
    (hf : active t ht (S.erase e) f) (hne : f ≠ .inl e) : active t ht S f := by
  cases f with
  | inl a =>
    change a ∉ S.erase e at hf
    change a ∉ S
    intro ha
    have hae : a ≠ e := by
      intro h
      apply hne
      simp [h]
    exact hf (Finset.mem_erase.mpr ⟨hae, ha⟩)
  | inr p =>
    rcases p with ⟨a, q⟩
    cases q with
    | inl b =>
      have hmem : a ∈ S.erase e := by simpa [active] using hf
      exact (Finset.mem_erase.mp hmem).2
    | inr ij =>
      have hmem : a ∈ S.erase e := hf.1
      exact ⟨(Finset.mem_erase.mp hmem).2, hf.2⟩

theorem stageErase_ends_outsideShore (t : ℕ) (ht : 0 < t)
    (S : Finset (SeedEdge t)) (e : SeedEdge t) {f : Edge t}
    (hf : active t ht (S.erase e) f) (hne : f ≠ .inl e) :
    (ends t ht f).1 ∉ shore t e ∧ (ends t ht f).2 ∉ shore t e := by
  cases f with
  | inl a =>
    simp [ends, shore]
  | inr p =>
    rcases p with ⟨a, q⟩
    cases q with
    | inl b =>
      have hmem : a ∈ S.erase e := by simpa [active] using hf
      have hae : a ≠ e := (Finset.mem_erase.mp hmem).1
      simp [ends, shore, hae]
    | inr ij =>
      have hmem : a ∈ S.erase e := hf.1
      have hae : a ≠ e := (Finset.mem_erase.mp hmem).1
      simp [ends, shore, hae]

/-- The erased seed edge becomes the fresh outside-closure edge; every other active edge is
retained. -/
noncomputable def outsideClosure_edgeMap (t : ℕ) (ht : 0 < t) (S : Finset (SeedEdge t))
    (e : SeedEdge t) (he : e ∈ S) :
    {f : Edge t // f ∈ E(stage t ht (S.erase e))} →
      {f : Edge t ⊕ Unit // f ∈ E(outsideClosure t ht S e he)} := by
  classical
  intro f
  by_cases hspecial : f.1 = .inl e
  · refine ⟨Sum.inr (), ?_⟩
    apply Graph.IsLink.edge_mem
    change (outsideClosure t ht S e he).IsLink (Sum.inr ())
      (stage_properCut t ht S e he).y₁ (stage_properCut t ht S e he).y₂
    simp [outsideClosure, sideClosure]
  · have hmem := f.property
    have hactiveErase : active t ht (S.erase e) f.1 := by
      simpa [stage] using hmem
    have hactiveStage := stageErase_active_to_stage t ht S e hactiveErase hspecial
    have hends := stageErase_ends_outsideShore t ht S e hactiveErase hspecial
    let u : Vertex t := (ends t ht f.1).1
    let v : Vertex t := (ends t ht f.1).2
    have hlink : (stage t ht S).IsLink f.1 u v :=
      (stage_isLink_iff t ht S f.1 u v).2 ⟨hactiveStage, Or.inl rfl⟩
    have hside : u ∈ V(stage t ht S) \ shore t e ∧ v ∈ V(stage t ht S) \ shore t e :=
      ⟨⟨Graph.IsLink.left_mem hlink, hends.1⟩, ⟨Graph.IsLink.right_mem hlink, hends.2⟩⟩
    have hclosure : (outsideClosure t ht S e he).IsLink (Sum.inl f.1) u v := by
      change (stage t ht S).IsLink f.1 u v ∧ u ∈ V(stage t ht S) \ shore t e ∧
        v ∈ V(stage t ht S) \ shore t e
      exact ⟨hlink, hside.1, hside.2⟩
    exact ⟨Sum.inl f.1, Graph.IsLink.edge_mem hclosure⟩

theorem stage_active_to_erase_of_ends_outside (t : ℕ) (ht : 0 < t)
    (S : Finset (SeedEdge t)) (e : SeedEdge t) {f : Edge t}
    (hf : active t ht S f)
    (hout : (ends t ht f).1 ∉ shore t e ∧ (ends t ht f).2 ∉ shore t e) :
    active t ht (S.erase e) f := by
  cases f with
  | inl a =>
    change a ∉ S at hf
    change a ∉ S.erase e
    intro ha
    exact hf (Finset.mem_erase.mp ha).2
  | inr p =>
    rcases p with ⟨a, q⟩
    cases q with
    | inl b =>
      have hmem : a ∈ S := by simpa [active] using hf
      have hae : a ≠ e := by
        intro h
        subst a
        have hshore : (ends t ht (.inr (e, .inl b))).2 ∈ shore t e := by
          cases b <;> simp [ends, shore]
        exact hout.2 hshore
      exact Finset.mem_erase.mpr ⟨hae, hmem⟩
    | inr ij =>
      have hmem : a ∈ S := hf.1
      have hae : a ≠ e := by
        intro h
        subst a
        have hshore : (ends t ht (.inr (e, .inr ij))).1 ∈ shore t e := by
          simp [ends, shore]
        exact hout.1 hshore
      exact ⟨Finset.mem_erase.mpr ⟨hae, hmem⟩, hf.2⟩

/-- The two actual edge sets of the outside closure and the erased stage are in bijection. -/
noncomputable def outsideClosure_edgeEquiv (t : ℕ) (ht : 0 < t)
    (S : Finset (SeedEdge t)) (e : SeedEdge t) (he : e ∈ S) :
    {f : Edge t // f ∈ E(stage t ht (S.erase e))} ≃
      {f : Edge t ⊕ Unit // f ∈ E(outsideClosure t ht S e he)} :=
  Equiv.ofBijective (outsideClosure_edgeMap t ht S e he) ⟨by
    intro f g hfg
    have hv := congrArg Subtype.val hfg
    by_cases hf : f.1 = .inl e
    · by_cases hg : g.1 = .inl e
      · apply Subtype.ext
        exact hf.trans hg.symm
      · simp [outsideClosure_edgeMap, hf, hg] at hv
    · by_cases hg : g.1 = .inl e
      · simp [outsideClosure_edgeMap, hf, hg] at hv
      · apply Subtype.ext
        simpa [outsideClosure_edgeMap, hf, hg] using hv
  , by
    intro g
    rcases g with ⟨g, hg⟩
    cases g with
    | inr u =>
      have hmem : active t ht (S.erase e) (.inl e) := by simp [active]
      refine ⟨⟨.inl e, by simpa [stage] using hmem⟩, ?_⟩
      apply Subtype.ext
      simp [outsideClosure_edgeMap]
    | inl f =>
      obtain ⟨x, y, hlink⟩ := Graph.exists_isLink_of_mem_edgeSet hg
      change (stage t ht S).IsLink f x y ∧
        x ∈ V(stage t ht S) \ shore t e ∧ y ∈ V(stage t ht S) \ shore t e at hlink
      have hstage := (stage_isLink_iff t ht S f x y).mp hlink.1
      have hends : (ends t ht f).1 ∉ shore t e ∧ (ends t ht f).2 ∉ shore t e := by
        rcases hstage.2 with hs | hs
        · have hx : x = (ends t ht f).1 := (congrArg Prod.fst hs).symm
          have hy : y = (ends t ht f).2 := (congrArg Prod.snd hs).symm
          constructor
          · intro hshore
            exact hlink.2.1.2 (hx.symm ▸ hshore)
          · intro hshore
            exact hlink.2.2.2 (hy.symm ▸ hshore)
        · have hy : y = (ends t ht f).1 := (congrArg Prod.fst hs).symm
          have hx : x = (ends t ht f).2 := (congrArg Prod.snd hs).symm
          constructor
          · intro hshore
            exact hlink.2.2.2 (hy.symm ▸ hshore)
          · intro hshore
            exact hlink.2.1.2 (hx.symm ▸ hshore)
      have hactiveErase := stage_active_to_erase_of_ends_outside t ht S e hstage.1 hends
      refine ⟨⟨f, by simpa [stage] using hactiveErase⟩, ?_⟩
      apply Subtype.ext
      have hne : f ≠ .inl e := by
        intro h
        subst f
        have : e ∉ S := by simpa [active] using hstage.1
        exact this he
      simp [outsideClosure_edgeMap, hne]
  ⟩

/-- The outside closure and the stage with the selected edge erased have the same actual incidence. -/
theorem outsideClosure_incidence (t : ℕ) (ht : 0 < t) (S : Finset (SeedEdge t))
    (e : SeedEdge t) (he : e ∈ S)
    (f : {f : Edge t // f ∈ E(stage t ht (S.erase e))})
    (v : {v : Vertex t // v ∈ V(stage t ht (S.erase e))}) :
    (outsideClosure t ht S e he).Inc (outsideClosure_edgeEquiv t ht S e he f).val
      (outsideClosure_vertexEquiv t ht S e he v).val ↔
        (stage t ht (S.erase e)).Inc f.val v.val := by
  rcases f with ⟨f, hf⟩
  rcases v with ⟨v, hv⟩
  have hvertex : (outsideClosure_vertexEquiv t ht S e he ⟨v, hv⟩).val = v := by
    cases v with
    | inl a => rfl
    | inr p => rcases p with ⟨e', b, i⟩; rfl
  by_cases hspecial : f = .inl e
  · have hedge : (outsideClosure_edgeEquiv t ht S e he ⟨f, hf⟩).val = Sum.inr () := by
      simp [Equiv.ofBijective, outsideClosure_edgeEquiv, outsideClosure_edgeMap, hspecial]
    rw [hedge, hvertex]
    subst f
    change (sideClosure (stage t ht S) (V(stage t ht S) \ shore t e)
        (stage_properCut t ht S e he).y₁_mem (stage_properCut t ht S e he).y₂_mem).Inc
        (Sum.inr ()) v ↔ (stage t ht (S.erase e)).Inc (.inl e) v
    rw [sideClosure_inc_fresh_iff, stage_inc_iff]
    simp [active, ends, stage_properCut]
  · have hactiveErase : active t ht (S.erase e) f := by simpa [stage] using hf
    have hends := stageErase_ends_outsideShore t ht S e hactiveErase hspecial
    have hstageEnds : ∀ u w, (stage t ht S).IsLink f u w →
        u ∈ V(stage t ht S) \ shore t e ∧ w ∈ V(stage t ht S) \ shore t e := by
      intro u w hlink
      have hshape := (stage_isLink_iff t ht S f u w).mp hlink
      rcases hshape.2 with hshape | hshape
      · have hu : u = (ends t ht f).1 := (congrArg Prod.fst hshape).symm
        have hw : w = (ends t ht f).2 := (congrArg Prod.snd hshape).symm
        refine ⟨⟨Graph.IsLink.left_mem hlink, ?_⟩, ⟨Graph.IsLink.right_mem hlink, ?_⟩⟩
        · intro huS
          exact hends.1 (by simpa [hu] using huS)
        · intro hwS
          exact hends.2 (by simpa [hw] using hwS)
      · have hw : w = (ends t ht f).1 := (congrArg Prod.fst hshape).symm
        have hu : u = (ends t ht f).2 := (congrArg Prod.snd hshape).symm
        refine ⟨⟨Graph.IsLink.left_mem hlink, ?_⟩, ⟨Graph.IsLink.right_mem hlink, ?_⟩⟩
        · intro huS
          exact hends.2 (by simpa [hu] using huS)
        · intro hwS
          exact hends.1 (by simpa [hw] using hwS)
    have hactiveIff : active t ht (S.erase e) f ↔ active t ht S f := by
      constructor
      · intro h
        exact stageErase_active_to_stage t ht S e h hspecial
      · intro h
        exact stage_active_to_erase_of_ends_outside t ht S e h hends
    have hinc : (stage t ht S).Inc f v ↔ (stage t ht (S.erase e)).Inc f v := by
      rw [stage_inc_iff, stage_inc_iff]
      exact and_congr hactiveIff.symm Iff.rfl
    have hedge : (outsideClosure_edgeEquiv t ht S e he ⟨f, hf⟩).val = Sum.inl f := by
      simp [Equiv.ofBijective, outsideClosure_edgeEquiv, outsideClosure_edgeMap, hspecial]
    rw [hedge, hvertex]
    change (sideClosure (stage t ht S) (V(stage t ht S) \ shore t e)
        (stage_properCut t ht S e he).y₁_mem (stage_properCut t ht S e he).y₂_mem).Inc
        (Sum.inl f) v ↔ (stage t ht (S.erase e)).Inc f v
    rw [sideClosure_inc_inl_iff hstageEnds]
    exact hinc

/-- The outside closure has the ecd index of the stage with its selected edge erased. -/
theorem outsideClosure_ecdIndex (t : ℕ) (ht : 0 < t) (S : Finset (SeedEdge t))
    (e : SeedEdge t) (he : e ∈ S) :
    Graph.ecdIndex (outsideClosure t ht S e he) =
      Graph.ecdIndex (stage t ht (S.erase e)) := by
  have hloop : (outsideClosure t ht S e he).Loopless := by
    apply sideClosure_loopless_of_ne (G := stage t ht S)
    exact (stage_properCut t ht S e he).y_ne
  have : (outsideClosure t ht S e he).Loopless := hloop
  have hindex := MECD.ecdIndex_eq_of_actualIncidenceEquiv (Set.toFinite _) (Set.toFinite _)
    (outsideClosure_vertexEquiv t ht S e he)
    (outsideClosure_edgeEquiv t ht S e he)
    (by
      intro f v
      exact outsideClosure_incidence t ht S e he f v)
  exact hindex.symm

/-- Every replacement stage has ecd index `3 * t`. -/
theorem stage_ecdIndex (t : ℕ) (ht : 0 < t) (S : Finset (SeedEdge t)) :
    Graph.ecdIndex (stage t ht S) = ((3 * t : ℕ) : ℕ∞) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      rw [stageEmpty_ecdIndex t ht, threeVertexGraph_ecdIndex]
  | @insert e S he ih =>
      let S' : Finset (SeedEdge t) := insert e S
      have heS' : e ∈ S' := by simp [S']
      have hdegree : ∀ v ∈ V(stage t ht S'),
          4 ∣ (stage t ht S').degree v := by
        intro v hv
        rw [stage_degree t ht S' v hv]
        exact ⟨t, rfl⟩
      let T := (stage_properCut t ht S' e heS').of_fourDivisibleDegrees hdegree
      have hcut := MECD.ecdIndex_twoEdgeCut T
      have hcut' : Graph.ecdIndex (stage t ht S') =
          max (Graph.ecdIndex (gadgetClosure t ht S' e heS'))
            (Graph.ecdIndex (outsideClosure t ht S' e heS')) := by
        simpa [gadgetClosure, outsideClosure, T,
          ProperTwoEdgeCutData.of_fourDivisibleDegrees] using hcut
      have herase : S'.erase e = S := by
        simp [S', he]
      rw [gadgetClosure_ecdIndex t ht S' e heS', outsideClosure_ecdIndex t ht S' e heS',
        herase, ih] at hcut'
      have hmax : ((2 * t : ℕ) : ℕ∞) ≤ ((3 * t : ℕ) : ℕ∞) := by
        exact_mod_cast (show 2 * t ≤ 3 * t by omega)
      rw [max_eq_right hmax] at hcut'
      exact hcut'

/-- The full replacement graph satisfies the degree, index, simplicity, and exact connectivity
conclusions of `thm:simple-regular-large-index`. Exact connectivity is stated as level two and
failure at level three. -/
theorem full_theorem18 (t : ℕ) (ht : 0 < t) :
    (full t ht).Simple ∧
    (∀ v ∈ V(full t ht), (full t ht).degree v = 4 * t) ∧
    Graph.ecdIndex (full t ht) = ((3 * t : ℕ) : ℕ∞) ∧
    MECD.Meredith.IsVertexConnectedAt (full t ht) 2 ∧
    ¬ MECD.Meredith.IsVertexConnectedAt (full t ht) 3 ∧
    (full t ht).EdgeConnAtLeast 2 ∧
    ¬ (full t ht).EdgeConnAtLeast 3 ∧
    (V(full t ht)).Finite ∧ (E(full t ht)).Finite := by
  refine ⟨full_simple t ht, ?_, ?_, full_vertexConnectedAt_two ht,
    full_not_vertexConnectedAt_three ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩,
    full_edgeConnAtLeast_two ht,
    full_not_edgeConnAtLeast_three ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩,
    full_finite_vertices t ht, full_finite_edges t ht⟩
  · intro v hv
    exact stage_degree t ht Finset.univ v (by simpa [full] using hv)
  · simpa [full] using stage_ecdIndex t ht Finset.univ

end MECD.RegularReplacement
