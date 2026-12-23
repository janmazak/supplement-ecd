module

public import MECD.GeneralRegularReplacementEdgeEquiv

@[expose] public section

/-! Link transport for one step of `lem:regular-edge-replacement`. -/

namespace MECD.GeneralRegularReplacement

open Graph Classical

universe u v

variable {α : Type u} {β : Type v}

theorem insertion_isLink_to_stage (G : Graph α β) (k : ℕ) [NeZero (2 * k)]
    (S : Finset (SeedEdge G)) (e : SeedEdge G) (he : e ∉ S)
    {f : InsertionEdge G k} {x y : InsertionVertex G k}
    (h : (insertionGraph G k S e he).IsLink f x y) :
    (stage G k (insert e S)).IsLink (insertionEdgeMap G k e f)
      (Sum.elim id (fun p => Sum.inr (e, p)) x)
      (Sum.elim id (fun p => Sum.inr (e, p)) y) := by
  classical
  rcases f with (f | ⟨i, j⟩) | b
  · change f ≠ Sum.inl e ∧ ∃ s t, (stage G k S).IsLink f s t ∧
      x = Sum.inl s ∧ y = Sum.inl t at h
    rcases h with ⟨hf, s, t, hst, rfl, rfl⟩
    obtain ⟨ha, hends⟩ := (stage_isLink_iff G k S f s t).mp hst
    change (stage G k (insert e S)).IsLink f s t
    refine (stage_isLink_iff G k _ f s t).mpr ⟨?_, hends⟩
    rcases f with f | ⟨f, b | ⟨i, j⟩⟩
    · simpa [active, Finset.mem_insert] using And.intro
        (fun hfe : f = e => hf (congrArg Sum.inl hfe)) ha
    · exact Finset.mem_insert_of_mem ha
    · exact ⟨Finset.mem_insert_of_mem ha.1, ha.2⟩
  · change (i, j) ≠ (0, 0) ∧ ∃ s t, (gadget (2 * k)).IsLink (i, j) s t ∧
      x = Sum.inr s ∧ y = Sum.inr t at h
    rcases h with ⟨hij, s, t, hst, rfl, rfl⟩
    rcases (gadget_isLink_iff _ _ s t).mp hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨Finset.mem_insert_self _ _, hij⟩, Or.inl rfl⟩
    · exact ⟨⟨Finset.mem_insert_self _ _, hij⟩, Or.inr rfl⟩
  · cases b
    · change (x = Sum.inl (Sum.inl (seedEnds G e).1) ∧ y = Sum.inr (false, 0)) ∨
        (x = Sum.inr (false, 0) ∧ y = Sum.inl (Sum.inl (seedEnds G e).1)) at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Finset.mem_insert_self _ _, Or.inl rfl⟩
      · exact ⟨Finset.mem_insert_self _ _, Or.inr rfl⟩
    · change (x = Sum.inl (Sum.inl (seedEnds G e).2) ∧ y = Sum.inr (true, 0)) ∨
        (x = Sum.inr (true, 0) ∧ y = Sum.inl (Sum.inl (seedEnds G e).2)) at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Finset.mem_insert_self _ _, Or.inl rfl⟩
      · exact ⟨Finset.mem_insert_self _ _, Or.inr rfl⟩

/-- The one-step index formula, given the actual-vertex and actual-edge
equivalences and their specified forward maps. -/
theorem stage_ecdIndex_insert_of_equiv (G : Graph α β) (k : ℕ) [NeZero (2 * k)]
    [G.Loopless] (S : Finset (SeedEdge G)) (e : SeedEdge G)
    (hV : V(G).Finite) (hE : E(G).Finite) (hk : 0 < k) (he : e ∉ S)
    (ve : V(insertionGraph G k S e he) ≃ V(stage G k (insert e S)))
    (ee : E(insertionGraph G k S e he) ≃ E(stage G k (insert e S)))
    (hv : ∀ x, (ve x).val = Sum.elim id (fun p => Sum.inr (e, p)) x.val)
    (hf : ∀ f, (ee f).val = insertionEdgeMap G k e f.val) :
    Graph.ecdIndex (stage G k (insert e S)) =
      max (Graph.ecdIndex (stage G k S)) (k : ℕ∞) := by
  let I := insertionGraph G k S e he
  let J := stage G k (insert e S)
  let : (stage G k S).Loopless := stage_loopless G k S
  let : J.Loopless := stage_loopless G k _
  let : I.Loopless := by
    unfold I insertionGraph
    apply MECD.edgeInsertionGraph_loopless
  have hJE : E(J).Finite := stage_edges_finite G k _ hE
  have hIE : E(I).Finite := Set.finite_coe_iff.mpr
    (@Finite.of_equiv _ _ hJE.to_subtype ee.symm)
  have hinc (f : E(I)) (x : V(I)) : J.Inc (ee f).val (ve x).val ↔ I.Inc f.val x.val := by
    obtain ⟨a, b, hab⟩ := (I.edge_mem_iff_exists_isLink f.val).mp f.prop
    let a' : V(I) := ⟨a, hab.left_mem⟩
    let b' : V(I) := ⟨b, hab.right_mem⟩
    have h : J.IsLink (ee f).val (ve a').val (ve b').val := by
      rw [hf, hv, hv]
      exact insertion_isLink_to_stage G k S e he hab
    constructor
    · rintro ⟨y, hy⟩
      rcases J.eq_or_eq_of_isLink_of_isLink hy h with ha | hb
      · have hx : x = a' := ve.injective (Subtype.ext ha)
        exact hx ▸ hab.inc_left
      · have hx : x = b' := ve.injective (Subtype.ext hb)
        exact hx ▸ hab.inc_right
    · rintro ⟨y, hy⟩
      rcases I.eq_or_eq_of_isLink_of_isLink hy hab with ha | hb
      · have hx : x = a' := Subtype.ext ha
        exact hx ▸ h.inc_left
      · have hx : x = b' := Subtype.ext hb
        exact hx ▸ h.inc_right
  calc
    Graph.ecdIndex J = Graph.ecdIndex I :=
      (MECD.ecdIndex_eq_of_actualIncidenceEquiv hIE hJE ve ee hinc).symm
    _ = max (Graph.ecdIndex (stage G k S)) (k : ℕ∞) := by
      have hm : (stage G k S).IsLink (Sum.inl e)
          (Sum.inl (seedEnds G e).1) (Sum.inl (seedEnds G e).2) :=
        ⟨he, Or.inl rfl⟩
      have hh : (gadget (2 * k)).IsLink (0, 0) (false, 0) (true, 0) :=
        Or.inl ⟨rfl, rfl⟩
      have hnot : ¬ (Odd (Nat.card E(stage G k S)) ∧ Odd (Nat.card E(gadget (2 * k)))) :=
        fun h => (Nat.not_even_iff_odd.mpr h.2) (gadget_even_edges k)
      simpa only [I, insertionGraph, gadget_ecdIndex k hk] using
        MECD.ecdIndex_edgeInsertion (stage G k S) (gadget (2 * k))
          (stage_vertices_finite G k S hV hE) (Set.toFinite _)
          (stage_edges_finite G k S hE) (Set.toFinite _)
          (Sum.inl e) (0, 0) (Sum.inl (seedEnds G e).1) (Sum.inl (seedEnds G e).2)
          (false, 0) (true, 0) hm hh hnot

end MECD.GeneralRegularReplacement
