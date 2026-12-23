module

public import MECD.TwoEdgeCutGlue
public import MECD.ColoringTransport

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Edge insertion

The concrete graph obtained by deleting one edge from each of two disjoint graphs and joining
their endpoints crosswise. This module formalizes the edge-insertion application of
`thm:two-edge-cut-decomposition` in the paper.
The result uses actual finite vertex and edge sets; the ambient name types need not be finite.
-/

namespace MECD

open Graph

universe u v u' v'

variable {α : Type u} {β : Type v} {γ : Type u'} {δ : Type v'}

/-- The edge insertion graph. Old edges are retained except for `em` and `eh`; the two Boolean
edge names are the cross-edges `x-a` and `y-b`. -/
def edgeInsertionGraph (M : Graph α β) (H : Graph γ δ) (em : β) (eh : δ)
    (x y : α) (a b : γ) (hm : M.IsLink em x y) (hh : H.IsLink eh a b) :
    Graph (α ⊕ γ) ((β ⊕ δ) ⊕ Bool) where
  vertexSet := {z | (∃ v ∈ V(M), z = Sum.inl v) ∨ (∃ w ∈ V(H), z = Sum.inr w)}
  IsLink e u v := match e with
    | .inl (.inl f) => f ≠ em ∧ ∃ s t, M.IsLink f s t ∧ u = Sum.inl s ∧ v = Sum.inl t
    | .inl (.inr f) => f ≠ eh ∧ ∃ s t, H.IsLink f s t ∧ u = Sum.inr s ∧ v = Sum.inr t
    | .inr false => (u = Sum.inl x ∧ v = Sum.inr a) ∨ (u = Sum.inr a ∧ v = Sum.inl x)
    | .inr true => (u = Sum.inl y ∧ v = Sum.inr b) ∨ (u = Sum.inr b ∧ v = Sum.inl y)
  edgeSet := {e | match e with
    | .inl (.inl f) => f ∈ E(M) ∧ f ≠ em
    | .inl (.inr f) => f ∈ E(H) ∧ f ≠ eh
    | .inr _ => True}
  isLink_symm := by
    intro e _he
    refine ⟨?_⟩
    intro u v h
    cases e with
    | inl e =>
      cases e with
      | inl f =>
        rcases h with ⟨hne, s, t, hs, rfl, rfl⟩
        exact ⟨hne, t, s, hs.symm, rfl, rfl⟩
      | inr f =>
        rcases h with ⟨hne, s, t, hs, rfl, rfl⟩
        exact ⟨hne, t, s, hs.symm, rfl, rfl⟩
    | inr q =>
      cases q <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  eq_or_eq_of_isLink_of_isLink := by
    intro e u v s t h₁ h₂
    cases e with
    | inl e =>
      cases e with
      | inl f =>
        rcases h₁ with ⟨_, u₁, v₁, hu₁, rfl, rfl⟩
        rcases h₂ with ⟨_, u₂, v₂, hu₂, rfl, rfl⟩
        rcases M.eq_or_eq_of_isLink_of_isLink hu₁ hu₂ with h | h
        · exact Or.inl (congrArg Sum.inl h)
        · exact Or.inr (congrArg Sum.inl h)
      | inr f =>
        rcases h₁ with ⟨_, u₁, v₁, hu₁, rfl, rfl⟩
        rcases h₂ with ⟨_, u₂, v₂, hu₂, rfl, rfl⟩
        rcases H.eq_or_eq_of_isLink_of_isLink hu₁ hu₂ with h | h
        · exact Or.inl (congrArg Sum.inr h)
        · exact Or.inr (congrArg Sum.inr h)
    | inr q =>
      cases q <;>
        rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink := by
    intro e
    cases e with
    | inl e =>
      cases e with
      | inl f =>
        constructor
        · rintro ⟨hf, hne⟩
          obtain ⟨s, t, hst⟩ := (M.edge_mem_iff_exists_isLink f).mp hf
          exact ⟨Sum.inl s, Sum.inl t, hne, s, t, hst, rfl, rfl⟩
        · rintro ⟨u, v, h⟩
          rcases h with ⟨hne, s, t, hst, rfl, rfl⟩
          exact ⟨(M.edge_mem_iff_exists_isLink f).mpr ⟨s, t, hst⟩, hne⟩
      | inr f =>
        constructor
        · rintro ⟨hf, hne⟩
          obtain ⟨s, t, hst⟩ := (H.edge_mem_iff_exists_isLink f).mp hf
          exact ⟨Sum.inr s, Sum.inr t, hne, s, t, hst, rfl, rfl⟩
        · rintro ⟨u, v, h⟩
          rcases h with ⟨hne, s, t, hst, rfl, rfl⟩
          exact ⟨(H.edge_mem_iff_exists_isLink f).mpr ⟨s, t, hst⟩, hne⟩
    | inr q =>
      cases q with
      | false =>
        constructor
        · intro _
          exact ⟨Sum.inl x, Sum.inr a, Or.inl ⟨rfl, rfl⟩⟩
        · intro _
          trivial
      | true =>
        constructor
        · intro _
          exact ⟨Sum.inl y, Sum.inr b, Or.inl ⟨rfl, rfl⟩⟩
        · intro _
          trivial
  left_mem_of_isLink := by
    intro e u v h
    cases e with
    | inl e =>
      cases e with
      | inl f =>
        rcases h with ⟨_, s, t, hs, rfl, _⟩
        exact Or.inl ⟨s, hs.left_mem, rfl⟩
      | inr f =>
        rcases h with ⟨_, s, t, hs, rfl, _⟩
        exact Or.inr ⟨s, hs.left_mem, rfl⟩
    | inr q =>
      cases q with
      | false =>
        rcases h with ⟨hu, _⟩ | ⟨hu, _⟩
        · rw [hu]
          exact Or.inl ⟨x, hm.left_mem, rfl⟩
        · rw [hu]
          exact Or.inr ⟨a, hh.left_mem, rfl⟩
      | true =>
        rcases h with ⟨hu, _⟩ | ⟨hu, _⟩
        · rw [hu]
          exact Or.inl ⟨y, hm.right_mem, rfl⟩
        · rw [hu]
          exact Or.inr ⟨b, hh.right_mem, rfl⟩

/-- The edge insertion graph is loopless when both inputs are loopless. -/
theorem edgeInsertionGraph_loopless (M : Graph α β) (H : Graph γ δ) (em : β) (eh : δ)
    (x y : α) (a b : γ) (hm : M.IsLink em x y) (hh : H.IsLink eh a b)
    [M.Loopless] [H.Loopless] :
    (edgeInsertionGraph M H em eh x y a b hm hh).Loopless := by
  refine ⟨?_⟩
  intro e z hz
  cases e with
  | inl e =>
    cases e with
    | inl f =>
      rcases hz with ⟨_, s, t, hst, hleft, hright⟩
      have hst_eq : s = t := Sum.inl.inj (hleft.symm.trans hright)
      subst t
      exact (Graph.Loopless.not_isLoopAt f s hst).elim
    | inr f =>
      rcases hz with ⟨_, s, t, hst, hleft, hright⟩
      have hst_eq : s = t := Sum.inr.inj (hleft.symm.trans hright)
      subst t
      exact (Graph.Loopless.not_isLoopAt f s hst).elim
  | inr q =>
    cases q <;> rcases hz with ⟨hleft, hright⟩ | ⟨hleft, hright⟩ <;> simp_all

@[simp]
theorem edgeInsertionGraph_edgeSet_oldM (M : Graph α β) (H : Graph γ δ)
    (em : β) (eh : δ) (x y : α) (a b : γ)
    (hm : M.IsLink em x y) (hh : H.IsLink eh a b) (f : β) :
    (Sum.inl (Sum.inl f) : (β ⊕ δ) ⊕ Bool) ∈
      E(edgeInsertionGraph M H em eh x y a b hm hh) ↔ f ∈ E(M) ∧ f ≠ em := Iff.rfl

@[simp]
theorem edgeInsertionGraph_edgeSet_oldH (M : Graph α β) (H : Graph γ δ)
    (em : β) (eh : δ) (x y : α) (a b : γ)
    (hm : M.IsLink em x y) (hh : H.IsLink eh a b) (f : δ) :
    (Sum.inl (Sum.inr f) : (β ⊕ δ) ⊕ Bool) ∈
      E(edgeInsertionGraph M H em eh x y a b hm hh) ↔ f ∈ E(H) ∧ f ≠ eh := Iff.rfl

@[simp]
theorem edgeInsertionGraph_edgeSet_cross (M : Graph α β) (H : Graph γ δ)
    (em : β) (eh : δ) (x y : α) (a b : γ)
    (hm : M.IsLink em x y) (hh : H.IsLink eh a b) (q : Bool) :
    (Sum.inr q : (β ⊕ δ) ⊕ Bool) ∈
      E(edgeInsertionGraph M H em eh x y a b hm hh) := by
  simp [edgeInsertionGraph]

/-- The shore consisting of the vertices inherited from the first input graph. -/
def edgeInsertionShore (M : Graph α β) : Set (α ⊕ γ) :=
  {z | ∃ v ∈ V(M), z = Sum.inl v}

/-- The insertion construction has a proper two-edge cut separating the two input shores. -/
noncomputable def edgeInsertion_properCut (M : Graph α β) (H : Graph γ δ) (em : β) (eh : δ)
    (x y : α) (a b : γ) (hm : M.IsLink em x y) (hh : H.IsLink eh a b)
    [M.Loopless] [H.Loopless] (hVM : V(M).Finite) (hVH : V(H).Finite)
    (hEM : E(M).Finite) (hEH : E(H).Finite) :
    ProperTwoEdgeCutData (edgeInsertionGraph M H em eh x y a b hm hh)
      (edgeInsertionShore M) := by
  classical
  let G := edgeInsertionGraph M H em eh x y a b hm hh
  let A : Set (α ⊕ γ) := edgeInsertionShore (γ := γ) M
  have hxy : x ≠ y := by
    intro h
    subst y
    exact (Graph.Loopless.not_isLoopAt em x hm).elim
  have hab : a ≠ b := by
    intro h
    subst b
    exact (Graph.Loopless.not_isLoopAt eh a hh).elim
  refine
    { e₁ := Sum.inr false
      e₂ := Sum.inr true
      x₁ := Sum.inl x
      x₂ := Sum.inl y
      y₁ := Sum.inr a
      y₂ := Sum.inr b
      link₁ := ?_
      link₂ := ?_
      edges_ne := by simp
      x₁_mem := ?_
      x₂_mem := ?_
      y₁_mem := ?_
      y₂_mem := ?_
      x_ne := by intro h; exact hxy (Sum.inl.inj h)
      y_ne := by intro h; exact hab (Sum.inr.inj h)
      cut := ?_
      subset := ?_
      finite_vertices := ?_
      finite_edges := ?_
      loopless := edgeInsertionGraph_loopless M H em eh x y a b hm hh }
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact ⟨x, hm.left_mem, rfl⟩
  · exact ⟨y, hm.right_mem, rfl⟩
  · refine ⟨?_, ?_⟩
    · exact Or.inr ⟨a, hh.left_mem, rfl⟩
    · simp [edgeInsertionShore]
  · refine ⟨?_, ?_⟩
    · exact Or.inr ⟨b, hh.right_mem, rfl⟩
    · simp [edgeInsertionShore]
  · intro e u v hlink he₁ he₂
    cases e with
    | inl e =>
      cases e with
      | inl f =>
        rcases hlink with ⟨_, s, t, hst, rfl, rfl⟩
        constructor
        · intro _
          exact ⟨t, hst.right_mem, rfl⟩
        · intro _
          exact ⟨s, hst.left_mem, rfl⟩
      | inr f =>
        rcases hlink with ⟨_, s, t, hst, rfl, rfl⟩
        simp [edgeInsertionShore]
    | inr q =>
      cases q with
      | false => exact (he₁ rfl).elim
      | true => exact (he₂ rfl).elim
  · intro z hz
    rcases hz with ⟨v, hv, rfl⟩
    exact Or.inl ⟨v, hv, rfl⟩
  · apply Set.Finite.subset ((hVM.image Sum.inl).union (hVH.image Sum.inr))
    intro z hz
    change (∃ v ∈ V(M), z = Sum.inl v) ∨ (∃ w ∈ V(H), z = Sum.inr w) at hz
    rcases hz with ⟨v, hv, rfl⟩ | ⟨w, hw, rfl⟩
    · exact Set.mem_union_left _ (Set.mem_image_of_mem _ hv)
    · exact Set.mem_union_right _ (Set.mem_image_of_mem _ hw)
  · let EM : Set β := {f | f ∈ E(M) ∧ f ≠ em}
    let EH : Set δ := {f | f ∈ E(H) ∧ f ≠ eh}
    have hEM' : EM.Finite := hEM.subset (by intro f hf; exact hf.1)
    have hEH' : EH.Finite := hEH.subset (by intro f hf; exact hf.1)
    have hcross : ({Sum.inr false, Sum.inr true} : Set ((β ⊕ δ) ⊕ Bool)).Finite :=
      Set.toFinite _
    apply Set.Finite.subset ((hEM'.image (fun f : β => Sum.inl (Sum.inl f))).union
      ((hEH'.image (fun f : δ => Sum.inl (Sum.inr f))).union hcross))
    intro e he
    cases e with
    | inl e =>
      cases e with
      | inl f =>
        change f ∈ E(M) ∧ f ≠ em at he
        exact Or.inl ⟨f, he, rfl⟩
      | inr f =>
        change f ∈ E(H) ∧ f ≠ eh at he
        exact Or.inr (Or.inl ⟨f, he, rfl⟩)
    | inr q =>
      cases q <;> exact Or.inr (Or.inr (by simp))

/-- The actual vertices on the left closure are exactly the actual vertices of `M`, with the
vertex names tagged by `Sum.inl`. -/
noncomputable def edgeInsertion_leftVertexEquiv (M : Graph α β) (H : Graph γ δ) (em : β) (eh : δ)
    (x y : α) (a b : γ) (hm : M.IsLink em x y) (hh : H.IsLink eh a b) :
    {v : α // v ∈ V(M)} ≃
      {z : α ⊕ γ // z ∈ V(sideClosure
        (edgeInsertionGraph M H em eh x y a b hm hh) (edgeInsertionShore (γ := γ) M)
        (x₁ := Sum.inl x) (x₂ := Sum.inl y)
        (by exact ⟨x, hm.left_mem, rfl⟩) (by exact ⟨y, hm.right_mem, rfl⟩))} := by
  let G := edgeInsertionGraph M H em eh x y a b hm hh
  let A : Set (α ⊕ γ) := edgeInsertionShore (γ := γ) M
  let C := sideClosure G A (x₁ := Sum.inl x) (x₂ := Sum.inl y)
    (by exact ⟨x, hm.left_mem, rfl⟩) (by exact ⟨y, hm.right_mem, rfl⟩)
  let f := fun (v : {v : α // v ∈ V(M)}) =>
    (⟨Sum.inl v.val, by change Sum.inl v.val ∈ A; exact ⟨v.val, v.property, rfl⟩⟩ :
      {z : α ⊕ γ // z ∈ V(C)})
  apply Equiv.ofBijective f
  constructor
  · intro v w h
    apply Subtype.ext
    exact Sum.inl.inj (congrArg Subtype.val h)
  · intro w
    have hw := w.property
    change w.val ∈ A at hw
    rcases hw with ⟨v, hv, hval⟩
    refine ⟨⟨v, hv⟩, ?_⟩
    apply Subtype.ext
    exact hval.symm

/-- The corresponding actual-vertex equivalence for the right closure. -/
noncomputable def edgeInsertion_rightVertexEquiv (M : Graph α β) (H : Graph γ δ) (em : β) (eh : δ)
    (x y : α) (a b : γ) (hm : M.IsLink em x y) (hh : H.IsLink eh a b) :
    {w : γ // w ∈ V(H)} ≃
      {z : α ⊕ γ // z ∈ V(sideClosure
        (edgeInsertionGraph M H em eh x y a b hm hh)
          (V(edgeInsertionGraph M H em eh x y a b hm hh) \ edgeInsertionShore (γ := γ) M)
          (x₁ := Sum.inr a) (x₂ := Sum.inr b)
        (by
          refine ⟨Or.inr ⟨a, hh.left_mem, rfl⟩, ?_⟩
          simp [edgeInsertionShore])
        (by
          refine ⟨Or.inr ⟨b, hh.right_mem, rfl⟩, ?_⟩
          simp [edgeInsertionShore]))} := by
  let G := edgeInsertionGraph M H em eh x y a b hm hh
  let A : Set (α ⊕ γ) := V(G) \ edgeInsertionShore (γ := γ) M
  let C := sideClosure G A (x₁ := Sum.inr a) (x₂ := Sum.inr b)
    (by
      refine ⟨Or.inr ⟨a, hh.left_mem, rfl⟩, ?_⟩
      simp [edgeInsertionShore])
    (by
      refine ⟨Or.inr ⟨b, hh.right_mem, rfl⟩, ?_⟩
      simp [edgeInsertionShore])
  let f := fun (w : {w : γ // w ∈ V(H)}) =>
    (⟨Sum.inr w.val, by
      change Sum.inr w.val ∈ V(G) \ edgeInsertionShore (γ := γ) M
      refine ⟨Or.inr ⟨w.val, w.property, rfl⟩, ?_⟩
      simp [edgeInsertionShore]⟩ : {z : α ⊕ γ // z ∈ V(C)})
  apply Equiv.ofBijective f
  constructor
  · intro v w h
    apply Subtype.ext
    exact Sum.inr.inj (congrArg Subtype.val h)
  · intro w
    have hw := w.property
    change w.val ∈ V(G) \ edgeInsertionShore (γ := γ) M at hw
    rcases hw.1 with hleft | hright
    · rcases hleft with ⟨v, hv, hval⟩
      exact (hw.2 (by exact ⟨v, hv, hval⟩)).elim
    · rcases hright with ⟨v, hv, hval⟩
      refine ⟨⟨v, hv⟩, ?_⟩
      apply Subtype.ext
      exact hval.symm

/-- The actual edges in the left closure correspond to the edges of `M`: the deleted edge is
represented by the new closure edge, and every other edge keeps its name. -/
noncomputable def edgeInsertion_leftEdgeEquiv (M : Graph α β) (H : Graph γ δ) (em : β) (eh : δ)
    (x y : α) (a b : γ) (hm : M.IsLink em x y) (hh : H.IsLink eh a b) :
    {e : β // e ∈ E(M)} ≃
      {f : ((β ⊕ δ) ⊕ Bool) ⊕ Unit // f ∈ E(sideClosure
        (edgeInsertionGraph M H em eh x y a b hm hh) (edgeInsertionShore (γ := γ) M)
        (x₁ := Sum.inl x) (x₂ := Sum.inl y)
        (by exact ⟨x, hm.left_mem, rfl⟩) (by exact ⟨y, hm.right_mem, rfl⟩))} := by
  classical
  let G := edgeInsertionGraph M H em eh x y a b hm hh
  let A : Set (α ⊕ γ) := edgeInsertionShore (γ := γ) M
  let C := sideClosure G A (x₁ := Sum.inl x) (x₂ := Sum.inl y)
    (by exact ⟨x, hm.left_mem, rfl⟩) (by exact ⟨y, hm.right_mem, rfl⟩)
  let f := fun (e : {e : β // e ∈ E(M)}) =>
    if he : e.val = em then
      (⟨Sum.inr (), by
        apply (C.edge_mem_iff_exists_isLink _).mpr
        refine ⟨Sum.inl x, Sum.inl y, ?_⟩
        change (Sum.inl x = Sum.inl x ∧ Sum.inl y = Sum.inl y) ∨ _
        exact Or.inl ⟨rfl, rfl⟩⟩ : {f : ((β ⊕ δ) ⊕ Bool) ⊕ Unit // f ∈ E(C)})
    else
      (⟨Sum.inl (Sum.inl (Sum.inl e.val)), by
        obtain ⟨s, t, hst⟩ := (M.edge_mem_iff_exists_isLink e.val).mp e.property
        have hG : G.IsLink (Sum.inl (Sum.inl e.val)) (Sum.inl s) (Sum.inl t) :=
          ⟨he, s, t, hst, rfl, rfl⟩
        have hsA : Sum.inl s ∈ A := ⟨s, hst.left_mem, rfl⟩
        have htA : Sum.inl t ∈ A := ⟨t, hst.right_mem, rfl⟩
        apply (C.edge_mem_iff_exists_isLink _).mpr
        refine ⟨Sum.inl s, Sum.inl t, ?_⟩
        change G.IsLink (Sum.inl (Sum.inl e.val)) (Sum.inl s) (Sum.inl t) ∧
          Sum.inl s ∈ A ∧ Sum.inl t ∈ A
        exact ⟨hG, hsA, htA⟩⟩ : {f : ((β ⊕ δ) ⊕ Bool) ⊕ Unit // f ∈ E(C)})
  apply Equiv.ofBijective f
  constructor
  · intro e₁ e₂ h
    apply Subtype.ext
    by_cases h₁ : e₁.val = em
    · by_cases h₂ : e₂.val = em
      · exact h₁.trans h₂.symm
      · have hv := congrArg Subtype.val h
        simp [f, h₁, h₂] at hv
    · by_cases h₂ : e₂.val = em
      · have hv := congrArg Subtype.val h
        simp [f, h₁, h₂] at hv
      · have hv := congrArg Subtype.val h
        simp [f, h₁, h₂] at hv
        exact hv
  · intro g
    rcases g with ⟨g, hg⟩
    obtain ⟨u, v, hlink⟩ := (C.edge_mem_iff_exists_isLink g).mp hg
    cases g with
    | inr _ =>
      refine ⟨⟨em, hm.edge_mem⟩, ?_⟩
      apply Subtype.ext
      simp [f]
    | inl gedge =>
      cases gedge with
      | inl edge =>
        cases edge with
        | inl e =>
          change G.IsLink (Sum.inl (Sum.inl e)) u v ∧ u ∈ A ∧ v ∈ A at hlink
          rcases hlink with ⟨hG, _, _⟩
          rcases hG with ⟨hne, s, t, hst, rfl, rfl⟩
          have heM : e ∈ E(M) := hst.edge_mem
          refine ⟨⟨e, heM⟩, ?_⟩
          apply Subtype.ext
          simp [f, hne]
        | inr e =>
          change G.IsLink (Sum.inl (Sum.inr e)) u v ∧ u ∈ A ∧ v ∈ A at hlink
          rcases hlink with ⟨hG, huA, hvA⟩
          rcases hG with ⟨_, s, t, hst, rfl, _⟩
          simp [A, edgeInsertionShore] at huA
      | inr q =>
        change G.IsLink (Sum.inr q) u v ∧ u ∈ A ∧ v ∈ A at hlink
        rcases hlink with ⟨hG, huA, hvA⟩
        cases q with
        | false =>
          rcases hG with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · rw [hv] at hvA
            simp [A, edgeInsertionShore] at hvA
          · rw [hu] at huA
            simp [A, edgeInsertionShore] at huA
        | true =>
          rcases hG with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · rw [hv] at hvA
            simp [A, edgeInsertionShore] at hvA
          · rw [hu] at huA
            simp [A, edgeInsertionShore] at huA

/-- The actual edges in the right closure correspond to the edges of `H`, with the deleted edge
represented by the new closure edge. -/
noncomputable def edgeInsertion_rightEdgeEquiv (M : Graph α β) (H : Graph γ δ) (em : β) (eh : δ)
    (x y : α) (a b : γ) (hm : M.IsLink em x y) (hh : H.IsLink eh a b) :
    {e : δ // e ∈ E(H)} ≃
      {f : ((β ⊕ δ) ⊕ Bool) ⊕ Unit // f ∈ E(sideClosure
        (edgeInsertionGraph M H em eh x y a b hm hh)
          (V(edgeInsertionGraph M H em eh x y a b hm hh) \ edgeInsertionShore (γ := γ) M)
          (x₁ := Sum.inr a) (x₂ := Sum.inr b)
        (by
          refine ⟨Or.inr ⟨a, hh.left_mem, rfl⟩, ?_⟩
          simp [edgeInsertionShore])
        (by
          refine ⟨Or.inr ⟨b, hh.right_mem, rfl⟩, ?_⟩
          simp [edgeInsertionShore]))} := by
  classical
  let G := edgeInsertionGraph M H em eh x y a b hm hh
  let A : Set (α ⊕ γ) := V(G) \ edgeInsertionShore (γ := γ) M
  let C := sideClosure G A (x₁ := Sum.inr a) (x₂ := Sum.inr b)
    (by
      refine ⟨Or.inr ⟨a, hh.left_mem, rfl⟩, ?_⟩
      simp [edgeInsertionShore])
    (by
      refine ⟨Or.inr ⟨b, hh.right_mem, rfl⟩, ?_⟩
      simp [edgeInsertionShore])
  let f := fun (e : {e : δ // e ∈ E(H)}) =>
    if he : e.val = eh then
      (⟨Sum.inr (), by
        apply (C.edge_mem_iff_exists_isLink _).mpr
        refine ⟨Sum.inr a, Sum.inr b, ?_⟩
        change (Sum.inr a = Sum.inr a ∧ Sum.inr b = Sum.inr b) ∨ _
        exact Or.inl ⟨rfl, rfl⟩⟩ : {f : ((β ⊕ δ) ⊕ Bool) ⊕ Unit // f ∈ E(C)})
    else
      (⟨Sum.inl (Sum.inl (Sum.inr e.val)), by
        obtain ⟨s, t, hst⟩ := (H.edge_mem_iff_exists_isLink e.val).mp e.property
        have hG : G.IsLink (Sum.inl (Sum.inr e.val)) (Sum.inr s) (Sum.inr t) :=
          ⟨he, s, t, hst, rfl, rfl⟩
        have hsB : Sum.inr s ∈ A :=
          ⟨Or.inr ⟨s, hst.left_mem, rfl⟩, by simp [edgeInsertionShore]⟩
        have htB : Sum.inr t ∈ A :=
          ⟨Or.inr ⟨t, hst.right_mem, rfl⟩, by simp [edgeInsertionShore]⟩
        apply (C.edge_mem_iff_exists_isLink _).mpr
        refine ⟨Sum.inr s, Sum.inr t, ?_⟩
        change G.IsLink (Sum.inl (Sum.inr e.val)) (Sum.inr s) (Sum.inr t) ∧
          Sum.inr s ∈ A ∧ Sum.inr t ∈ A
        exact ⟨hG, hsB, htB⟩⟩ : {f : ((β ⊕ δ) ⊕ Bool) ⊕ Unit // f ∈ E(C)})
  apply Equiv.ofBijective f
  constructor
  · intro e₁ e₂ h
    apply Subtype.ext
    by_cases h₁ : e₁.val = eh
    · by_cases h₂ : e₂.val = eh
      · exact h₁.trans h₂.symm
      · have hv := congrArg Subtype.val h
        simp [f, h₁, h₂] at hv
    · by_cases h₂ : e₂.val = eh
      · have hv := congrArg Subtype.val h
        simp [f, h₁, h₂] at hv
      · have hv := congrArg Subtype.val h
        simp [f, h₁, h₂] at hv
        exact hv
  · intro g
    rcases g with ⟨g, hg⟩
    obtain ⟨u, v, hlink⟩ := (C.edge_mem_iff_exists_isLink g).mp hg
    cases g with
    | inr _ =>
      refine ⟨⟨eh, hh.edge_mem⟩, ?_⟩
      apply Subtype.ext
      simp [f]
    | inl gedge =>
      cases gedge with
      | inl edge =>
        cases edge with
        | inl e =>
          change G.IsLink (Sum.inl (Sum.inl e)) u v ∧ u ∈ A ∧ v ∈ A at hlink
          rcases hlink with ⟨hG, huA, hvA⟩
          rcases hG with ⟨_, s, t, hst, rfl, _⟩
          have hnotA := huA.2
          exact (hnotA ⟨s, hst.left_mem, rfl⟩).elim
        | inr e =>
          change G.IsLink (Sum.inl (Sum.inr e)) u v ∧ u ∈ A ∧ v ∈ A at hlink
          rcases hlink with ⟨hG, _, _⟩
          rcases hG with ⟨hne, s, t, hst, rfl, rfl⟩
          have heH : e ∈ E(H) := hst.edge_mem
          refine ⟨⟨e, heH⟩, ?_⟩
          apply Subtype.ext
          simp [f, hne]
      | inr q =>
        change G.IsLink (Sum.inr q) u v ∧ u ∈ A ∧ v ∈ A at hlink
        rcases hlink with ⟨hG, huA, hvA⟩
        cases q with
        | false =>
          rcases hG with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · rw [hu] at huA
            exact (huA.2 ⟨x, hm.left_mem, rfl⟩).elim
          · rw [hv] at hvA
            exact (hvA.2 ⟨x, hm.left_mem, rfl⟩).elim
        | true =>
          rcases hG with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · rw [hu] at huA
            exact (huA.2 ⟨y, hm.right_mem, rfl⟩).elim
          · rw [hv] at hvA
            exact (hvA.2 ⟨y, hm.right_mem, rfl⟩).elim

@[simp]
theorem edgeInsertion_leftVertexEquiv_val (M : Graph α β) (H : Graph γ δ)
    (em : β) (eh : δ) (x y : α) (a b : γ) (hm : M.IsLink em x y)
    (hh : H.IsLink eh a b) (v : {v : α // v ∈ V(M)}) :
    (edgeInsertion_leftVertexEquiv M H em eh x y a b hm hh v).val = Sum.inl v.val := rfl

@[simp]
theorem edgeInsertion_rightVertexEquiv_val (M : Graph α β) (H : Graph γ δ)
    (em : β) (eh : δ) (x y : α) (a b : γ) (hm : M.IsLink em x y)
    (hh : H.IsLink eh a b) (v : {v : γ // v ∈ V(H)}) :
    (edgeInsertion_rightVertexEquiv M H em eh x y a b hm hh v).val = Sum.inr v.val := rfl

@[simp]
theorem edgeInsertion_leftEdgeEquiv_val_deleted (M : Graph α β) (H : Graph γ δ)
    (em : β) (eh : δ) (x y : α) (a b : γ) (hm : M.IsLink em x y)
    (hh : H.IsLink eh a b) (e : {e : β // e ∈ E(M)}) (he : e.val = em) :
    (edgeInsertion_leftEdgeEquiv M H em eh x y a b hm hh e).val = Sum.inr () := by
  simp [edgeInsertion_leftEdgeEquiv, Equiv.ofBijective, he]

@[simp]
theorem edgeInsertion_leftEdgeEquiv_val_retained (M : Graph α β) (H : Graph γ δ)
    (em : β) (eh : δ) (x y : α) (a b : γ) (hm : M.IsLink em x y)
    (hh : H.IsLink eh a b) (e : {e : β // e ∈ E(M)}) (he : e.val ≠ em) :
    (edgeInsertion_leftEdgeEquiv M H em eh x y a b hm hh e).val =
      Sum.inl (Sum.inl (Sum.inl e.val)) := by
  simp [edgeInsertion_leftEdgeEquiv, Equiv.ofBijective, he]

@[simp]
theorem edgeInsertion_rightEdgeEquiv_val_deleted (M : Graph α β) (H : Graph γ δ)
    (em : β) (eh : δ) (x y : α) (a b : γ) (hm : M.IsLink em x y)
    (hh : H.IsLink eh a b) (e : {e : δ // e ∈ E(H)}) (he : e.val = eh) :
    (edgeInsertion_rightEdgeEquiv M H em eh x y a b hm hh e).val = Sum.inr () := by
  simp [edgeInsertion_rightEdgeEquiv, Equiv.ofBijective, he]

@[simp]
theorem edgeInsertion_rightEdgeEquiv_val_retained (M : Graph α β) (H : Graph γ δ)
    (em : β) (eh : δ) (x y : α) (a b : γ) (hm : M.IsLink em x y)
    (hh : H.IsLink eh a b) (e : {e : δ // e ∈ E(H)}) (he : e.val ≠ eh) :
    (edgeInsertion_rightEdgeEquiv M H em eh x y a b hm hh e).val =
      Sum.inl (Sum.inl (Sum.inr e.val)) := by
  simp [edgeInsertion_rightEdgeEquiv, Equiv.ofBijective, he]

/-- Incidence is preserved by the actual-vertex and actual-edge correspondences on the left. -/
theorem edgeInsertion_left_incidence (M : Graph α β) (H : Graph γ δ) (em : β) (eh : δ)
    (x y : α) (a b : γ) (hm : M.IsLink em x y) (hh : H.IsLink eh a b)
    (e : {e : β // e ∈ E(M)}) (v : {v : α // v ∈ V(M)}) :
    let G := edgeInsertionGraph M H em eh x y a b hm hh
    let C := sideClosure G (edgeInsertionShore (γ := γ) M)
      (x₁ := Sum.inl x) (x₂ := Sum.inl y)
      (by exact ⟨x, hm.left_mem, rfl⟩) (by exact ⟨y, hm.right_mem, rfl⟩)
    C.Inc (edgeInsertion_leftEdgeEquiv M H em eh x y a b hm hh e).val
      (edgeInsertion_leftVertexEquiv M H em eh x y a b hm hh v).val ↔ M.Inc e.val v.val := by
  classical
  let G := edgeInsertionGraph M H em eh x y a b hm hh
  let A : Set (α ⊕ γ) := edgeInsertionShore (γ := γ) M
  let C := sideClosure G A (x₁ := Sum.inl x) (x₂ := Sum.inl y)
    (by exact ⟨x, hm.left_mem, rfl⟩) (by exact ⟨y, hm.right_mem, rfl⟩)
  change (∃ z, C.IsLink
      (edgeInsertion_leftEdgeEquiv M H em eh x y a b hm hh e).val
      (edgeInsertion_leftVertexEquiv M H em eh x y a b hm hh v).val z) ↔
    (∃ z, M.IsLink e.val v.val z)
  by_cases hdel : e.val = em
  · rw [edgeInsertion_leftEdgeEquiv_val_deleted M H em eh x y a b hm hh e hdel,
      edgeInsertion_leftVertexEquiv_val]
    constructor
    · rintro ⟨z, hz⟩
      change (Sum.inl v.val = Sum.inl x ∧ z = Sum.inl y) ∨
        (Sum.inl v.val = Sum.inl y ∧ z = Sum.inl x) at hz
      rcases hz with ⟨hvx, _⟩ | ⟨hvy, _⟩
      · refine ⟨y, ?_⟩
        rw [Sum.inl.inj hvx]
        rw [hdel]
        exact hm
      · refine ⟨x, ?_⟩
        rw [Sum.inl.inj hvy]
        rw [hdel]
        exact hm.symm
    · rintro ⟨z, hz⟩
      rw [hdel] at hz
      rcases hm.eq_and_eq_or_eq_and_eq hz with ⟨hv, _⟩ | ⟨_, hv⟩
      · refine ⟨Sum.inl y, ?_⟩
        change (Sum.inl v.val = Sum.inl x ∧ Sum.inl y = Sum.inl y) ∨ _
        exact Or.inl ⟨congrArg Sum.inl hv.symm, rfl⟩
      · refine ⟨Sum.inl x, ?_⟩
        change (Sum.inl v.val = Sum.inl x ∧ Sum.inl x = Sum.inl y) ∨ _
        exact Or.inr ⟨congrArg Sum.inl hv.symm, rfl⟩
  · rw [edgeInsertion_leftEdgeEquiv_val_retained M H em eh x y a b hm hh e hdel,
      edgeInsertion_leftVertexEquiv_val]
    constructor
    · rintro ⟨z, hz⟩
      change G.IsLink (Sum.inl (Sum.inl e.val)) (Sum.inl v.val) z ∧
        Sum.inl v.val ∈ A ∧ z ∈ A at hz
      rcases hz with ⟨hG, _, _⟩
      rcases hG with ⟨_, s, t, hst, hv, hzt⟩
      refine ⟨t, ?_⟩
      have hs : s = v.val := Sum.inl.inj hv |>.symm
      subst s
      exact hst
    · rintro ⟨z, hz⟩
      have hG : G.IsLink (Sum.inl (Sum.inl e.val)) (Sum.inl v.val) (Sum.inl z) :=
        ⟨hdel, v.val, z, hz, rfl, rfl⟩
      have hvA : Sum.inl v.val ∈ A := ⟨v.val, v.property, rfl⟩
      have hzA : Sum.inl z ∈ A := ⟨z, hz.right_mem, rfl⟩
      refine ⟨Sum.inl z, ?_⟩
      change G.IsLink (Sum.inl (Sum.inl e.val)) (Sum.inl v.val) (Sum.inl z) ∧
        Sum.inl v.val ∈ A ∧ Sum.inl z ∈ A
      exact ⟨hG, hvA, hzA⟩

/-- Incidence is preserved by the actual-vertex and actual-edge correspondences on the right. -/
theorem edgeInsertion_right_incidence (M : Graph α β) (H : Graph γ δ) (em : β) (eh : δ)
    (x y : α) (a b : γ) (hm : M.IsLink em x y) (hh : H.IsLink eh a b)
    (e : {e : δ // e ∈ E(H)}) (v : {v : γ // v ∈ V(H)}) :
    let G := edgeInsertionGraph M H em eh x y a b hm hh
    let C := sideClosure G (V(G) \ edgeInsertionShore (γ := γ) M)
      (x₁ := Sum.inr a) (x₂ := Sum.inr b)
      (by
        refine ⟨Or.inr ⟨a, hh.left_mem, rfl⟩, ?_⟩
        simp [edgeInsertionShore])
      (by
        refine ⟨Or.inr ⟨b, hh.right_mem, rfl⟩, ?_⟩
        simp [edgeInsertionShore])
    C.Inc (edgeInsertion_rightEdgeEquiv M H em eh x y a b hm hh e).val
      (edgeInsertion_rightVertexEquiv M H em eh x y a b hm hh v).val ↔ H.Inc e.val v.val := by
  classical
  let G := edgeInsertionGraph M H em eh x y a b hm hh
  let A : Set (α ⊕ γ) := V(G) \ edgeInsertionShore (γ := γ) M
  let C := sideClosure G A (x₁ := Sum.inr a) (x₂ := Sum.inr b)
    (by
      refine ⟨Or.inr ⟨a, hh.left_mem, rfl⟩, ?_⟩
      simp [edgeInsertionShore])
    (by
      refine ⟨Or.inr ⟨b, hh.right_mem, rfl⟩, ?_⟩
      simp [edgeInsertionShore])
  change (∃ z, C.IsLink
      (edgeInsertion_rightEdgeEquiv M H em eh x y a b hm hh e).val
      (edgeInsertion_rightVertexEquiv M H em eh x y a b hm hh v).val z) ↔
    (∃ z, H.IsLink e.val v.val z)
  by_cases hdel : e.val = eh
  · rw [edgeInsertion_rightEdgeEquiv_val_deleted M H em eh x y a b hm hh e hdel,
      edgeInsertion_rightVertexEquiv_val]
    constructor
    · rintro ⟨z, hz⟩
      change (Sum.inr v.val = Sum.inr a ∧ z = Sum.inr b) ∨
        (Sum.inr v.val = Sum.inr b ∧ z = Sum.inr a) at hz
      rcases hz with ⟨hva, _⟩ | ⟨hvb, _⟩
      · refine ⟨b, ?_⟩
        rw [Sum.inr.inj hva]
        rw [hdel]
        exact hh
      · refine ⟨a, ?_⟩
        rw [Sum.inr.inj hvb]
        rw [hdel]
        exact hh.symm
    · rintro ⟨z, hz⟩
      rw [hdel] at hz
      rcases hh.eq_and_eq_or_eq_and_eq hz with ⟨hv, _⟩ | ⟨_, hv⟩
      · refine ⟨Sum.inr b, ?_⟩
        change (Sum.inr v.val = Sum.inr a ∧ Sum.inr b = Sum.inr b) ∨ _
        exact Or.inl ⟨congrArg Sum.inr hv.symm, rfl⟩
      · refine ⟨Sum.inr a, ?_⟩
        change (Sum.inr v.val = Sum.inr a ∧ Sum.inr a = Sum.inr b) ∨ _
        exact Or.inr ⟨congrArg Sum.inr hv.symm, rfl⟩
  · rw [edgeInsertion_rightEdgeEquiv_val_retained M H em eh x y a b hm hh e hdel,
      edgeInsertion_rightVertexEquiv_val]
    constructor
    · rintro ⟨z, hz⟩
      change G.IsLink (Sum.inl (Sum.inr e.val)) (Sum.inr v.val) z ∧
        Sum.inr v.val ∈ A ∧ z ∈ A at hz
      rcases hz with ⟨hG, _, _⟩
      rcases hG with ⟨_, s, t, hst, hv, hzt⟩
      refine ⟨t, ?_⟩
      have hs : s = v.val := Sum.inr.inj hv |>.symm
      subst s
      exact hst
    · rintro ⟨z, hz⟩
      have hG : G.IsLink (Sum.inl (Sum.inr e.val)) (Sum.inr v.val) (Sum.inr z) :=
        ⟨hdel, v.val, z, hz, rfl, rfl⟩
      have hvA : Sum.inr v.val ∈ A :=
        ⟨Or.inr ⟨v.val, v.property, rfl⟩, by simp [edgeInsertionShore]⟩
      have hzA : Sum.inr z ∈ A :=
        ⟨Or.inr ⟨z, hz.right_mem, rfl⟩, by simp [edgeInsertionShore]⟩
      refine ⟨Sum.inr z, ?_⟩
      change G.IsLink (Sum.inl (Sum.inr e.val)) (Sum.inr v.val) (Sum.inr z) ∧
        Sum.inr v.val ∈ A ∧ Sum.inr z ∈ A
      exact ⟨hG, hvA, hzA⟩

private theorem sideClosure_loopless_of_ne {κ : Type*} {ι : Type*} {K : Graph κ ι}
    {S : Set κ} {p q : κ} {hp : p ∈ S} {hq : q ∈ S} [K.Loopless] (hpq : p ≠ q) :
    (sideClosure K S hp hq).Loopless := by
  refine ⟨?_⟩
  intro f z h
  cases f with
  | inl e =>
    simp only [sideClosure] at h
    exact Graph.Loopless.not_isLoopAt e z h.1
  | inr _ =>
    simp only [sideClosure] at h
    rcases h with ⟨hp', hq'⟩ | ⟨hq', hp'⟩
    · exact hpq (hp'.symm.trans hq')
    · exact hpq (hp'.symm.trans hq')

/-- The edge-insertion formulation of the two-edge-cut theorem. An input graph with an even edge
count gives a side with an odd edge count after the chosen edge is deleted. The actual vertex and
edge sets are finite, while ambient name types may be infinite.
-/
theorem ecdIndex_edgeInsertion (M : Graph α β) (H : Graph γ δ)
    [M.Loopless] [H.Loopless]
    (hVM : V(M).Finite) (hVH : V(H).Finite) (hEM : E(M).Finite) (hEH : E(H).Finite)
    (em : β) (eh : δ) (x y : α) (a b : γ)
    (hm : M.IsLink em x y) (hh : H.IsLink eh a b)
    (hnotBothOdd : ¬ (Odd (Nat.card E(M)) ∧ Odd (Nat.card E(H)))) :
    Graph.ecdIndex (edgeInsertionGraph M H em eh x y a b hm hh) =
      max (Graph.ecdIndex M) (Graph.ecdIndex H) := by
  classical
  let G := edgeInsertionGraph M H em eh x y a b hm hh
  let A : Set (α ⊕ γ) := edgeInsertionShore (γ := γ) M
  let B : Set (α ⊕ γ) := V(G) \ A
  let Cleft := sideClosure G A (x₁ := Sum.inl x) (x₂ := Sum.inl y)
    (by exact ⟨x, hm.left_mem, rfl⟩) (by exact ⟨y, hm.right_mem, rfl⟩)
  let Cright := sideClosure G B (x₁ := Sum.inr a) (x₂ := Sum.inr b)
    (by
      refine ⟨Or.inr ⟨a, hh.left_mem, rfl⟩, ?_⟩
      change Sum.inr a ∉ edgeInsertionShore (γ := γ) M
      simp [edgeInsertionShore])
    (by
      refine ⟨Or.inr ⟨b, hh.right_mem, rfl⟩, ?_⟩
      change Sum.inr b ∉ edgeInsertionShore (γ := γ) M
      simp [edgeInsertionShore])
  have hxy : x ≠ y := by
    intro h
    subst y
    exact (Graph.Loopless.not_isLoopAt em x hm).elim
  have hab : a ≠ b := by
    intro h
    subst b
    exact (Graph.Loopless.not_isLoopAt eh a hh).elim
  have hGloop : G.Loopless := edgeInsertionGraph_loopless M H em eh x y a b hm hh
  have hCleftloop : Cleft.Loopless := @sideClosure_loopless_of_ne
    (α ⊕ γ) ((β ⊕ δ) ⊕ Bool) G A (Sum.inl x) (Sum.inl y)
    (by exact ⟨x, hm.left_mem, rfl⟩) (by exact ⟨y, hm.right_mem, rfl⟩)
    hGloop (by intro h; exact hxy (Sum.inl.inj h))
  have hCrightloop : Cright.Loopless := @sideClosure_loopless_of_ne
    (α ⊕ γ) ((β ⊕ δ) ⊕ Bool) G B (Sum.inr a) (Sum.inr b)
    (by
      refine ⟨Or.inr ⟨a, hh.left_mem, rfl⟩, ?_⟩
      change Sum.inr a ∉ edgeInsertionShore (γ := γ) M
      simp [edgeInsertionShore])
    (by
      refine ⟨Or.inr ⟨b, hh.right_mem, rfl⟩, ?_⟩
      change Sum.inr b ∉ edgeInsertionShore (γ := γ) M
      simp [edgeInsertionShore])
    hGloop (by intro h; exact hab (Sum.inr.inj h))
  have hleftIndex : Graph.ecdIndex M = Graph.ecdIndex Cleft := by
    have hCfinite : E(Cleft).Finite := by
      exact Set.finite_coe_iff.mp (@Finite.of_equiv
        {e : ((β ⊕ δ) ⊕ Bool) ⊕ Unit // e ∈ E(Cleft)}
        {e : β // e ∈ E(M)} hEM.to_subtype
        (edgeInsertion_leftEdgeEquiv M H em eh x y a b hm hh))
    exact @ecdIndex_eq_of_actualIncidenceEquiv α β (α ⊕ γ) (((β ⊕ δ) ⊕ Bool) ⊕ Unit)
      M Cleft ‹M.Loopless› hCleftloop hEM hCfinite
      (edgeInsertion_leftVertexEquiv M H em eh x y a b hm hh)
      (edgeInsertion_leftEdgeEquiv M H em eh x y a b hm hh)
      (by intro e v; exact edgeInsertion_left_incidence M H em eh x y a b hm hh e v)
  have hrightIndex : Graph.ecdIndex H = Graph.ecdIndex Cright := by
    have hCfinite : E(Cright).Finite := by
      exact Set.finite_coe_iff.mp (@Finite.of_equiv
        {e : ((β ⊕ δ) ⊕ Bool) ⊕ Unit // e ∈ E(Cright)}
        {e : δ // e ∈ E(H)} hEH.to_subtype
        (edgeInsertion_rightEdgeEquiv M H em eh x y a b hm hh))
    exact @ecdIndex_eq_of_actualIncidenceEquiv γ δ (α ⊕ γ) (((β ⊕ δ) ⊕ Bool) ⊕ Unit)
      H Cright ‹H.Loopless› hCrightloop hEH hCfinite
      (edgeInsertion_rightVertexEquiv M H em eh x y a b hm hh)
      (edgeInsertion_rightEdgeEquiv M H em eh x y a b hm hh)
      (by intro e v; exact edgeInsertion_right_incidence M H em eh x y a b hm hh e v)
  let T := edgeInsertion_properCut M H em eh x y a b hm hh hVM hVH hEM hEH
  by_cases hMeven : Even (Nat.card E(M))
  · have hoddA : (G.innerEdges A).ncard % 2 = 1 := by
      let hAfinite : (G.innerEdges A).Finite := T.finite_edges.subset (Graph.innerEdges_subset G A)
      have hcardClosure : Nat.card E(Cleft) = Nat.card E(M) :=
        Nat.card_congr (edgeInsertion_leftEdgeEquiv M H em eh x y a b hm hh).symm
      have hcard := sideClosure_edge_card hAfinite T.x₁_mem T.x₂_mem
      change Nat.card E(Cleft) = (G.innerEdges A).ncard + 1 at hcard
      change Nat.card E(Cleft) = Nat.card E(M) at hcardClosure
      rcases hMeven with ⟨n, hn⟩
      omega
    calc
      Graph.ecdIndex G = max (Graph.ecdIndex Cleft) (Graph.ecdIndex Cright) :=
        ecdIndex_twoEdgeCut_of_odd_inner T hoddA
      _ = max (Graph.ecdIndex M) (Graph.ecdIndex H) := by
        rw [← hleftIndex, ← hrightIndex]
  · have hModd : Odd (Nat.card E(M)) := Nat.not_even_iff_odd.mp hMeven
    have hHeven : Even (Nat.card E(H)) := by
      by_contra hHnotEven
      exact hnotBothOdd ⟨hModd, Nat.not_even_iff_odd.mp hHnotEven⟩
    let Tswap : ProperTwoEdgeCutData G B := {
      e₁ := T.e₁
      e₂ := T.e₂
      x₁ := T.y₁
      x₂ := T.y₂
      y₁ := T.x₁
      y₂ := T.x₂
      link₁ := T.link₁.symm
      link₂ := T.link₂.symm
      edges_ne := T.edges_ne
      x₁_mem := T.y₁_mem
      x₂_mem := T.y₂_mem
      y₁_mem := ⟨T.subset T.x₁_mem, fun h => h.2 T.x₁_mem⟩
      y₂_mem := ⟨T.subset T.x₂_mem, fun h => h.2 T.x₂_mem⟩
      x_ne := T.y_ne
      y_ne := T.x_ne
      cut := by
        intro e u v h hev1 hev2
        have hcut := T.cut e u v h hev1 hev2
        constructor
        · intro hu
          exact ⟨h.right_mem, fun hv => hu.2 (hcut.mpr hv)⟩
        · intro hv
          exact ⟨h.left_mem, fun hu => hv.2 (hcut.mp hu)⟩
      subset := Set.sdiff_subset
      finite_vertices := T.finite_vertices
      finite_edges := T.finite_edges
      loopless := T.loopless }
    have hoddB : (G.innerEdges B).ncard % 2 = 1 := by
      let hBfinite : (G.innerEdges B).Finite := T.finite_edges.subset (Graph.innerEdges_subset G B)
      have hcardClosure : Nat.card E(Cright) = Nat.card E(H) :=
        Nat.card_congr (edgeInsertion_rightEdgeEquiv M H em eh x y a b hm hh).symm
      have hcard := sideClosure_edge_card hBfinite Tswap.x₁_mem Tswap.x₂_mem
      change Nat.card E(Cright) = (G.innerEdges B).ncard + 1 at hcard
      change Nat.card E(Cright) = Nat.card E(H) at hcardClosure
      rcases hHeven with ⟨n, hn⟩
      omega
    have hBA : V(G) \ B = A := by
      ext z
      constructor
      · rintro ⟨hzG, hnotB⟩
        by_contra hzA
        exact hnotB ⟨hzG, hzA⟩
      · intro hzA
        exact ⟨T.subset hzA, fun hzB => hzB.2 hzA⟩
    have hcutSwap := ecdIndex_twoEdgeCut_of_odd_inner Tswap hoddB
    calc
      Graph.ecdIndex G = max (Graph.ecdIndex Cright) (Graph.ecdIndex Cleft) := by
        simpa [Cleft, Cright, Tswap, T, edgeInsertion_properCut, sideClosure, hBA] using hcutSwap
      _ = max (Graph.ecdIndex M) (Graph.ecdIndex H) := by
        rw [← hrightIndex, ← hleftIndex, max_comm]

end MECD
