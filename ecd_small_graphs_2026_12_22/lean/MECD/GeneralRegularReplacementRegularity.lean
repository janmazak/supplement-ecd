module

public import MECD.GeneralRegularReplacement
public import MECD.RegularEdgeCount
public import Cubic.Multigraph.Handshake

@[expose] public section

/-!
# Simplicity, regularity and edge parity for `lem:regular-edge-replacement`

At an original vertex each incident seed edge contributes one attachment. At a gadget vertex
the incidences are the opposite ports, with the missing port pair replaced by one attachment.
-/

namespace MECD.GeneralRegularReplacement

open Graph

universe u v

variable {α : Type u} {β : Type v}
variable (G : Graph α β) (k : ℕ) [NeZero (2 * k)] [Fintype (SeedEdge G)]

private theorem full_inc_iff (f : Edge G k) (x : Vertex G k) :
    (full G k).Inc f x ↔
      active G k Finset.univ f ∧ (x = (ends G k f).1 ∨ x = (ends G k f).2) :=
  stage_inc_iff G k Finset.univ f x

omit [Fintype (SeedEdge G)] in
private theorem seedEnds_distinct [G.Loopless] (e : SeedEdge G) :
    (seedEnds G e).1 ≠ (seedEnds G e).2 := by
  intro he
  have h := seedEnds_isLink G e
  rw [← he] at h
  exact Graph.not_isLoopAt G _ _ h

/-- The full replacement has no loops or parallel edges. -/
theorem full_simple [G.Loopless] : (full G k).Simple where
  toLoopless := stage_loopless G k Finset.univ
  eq_of_isLink := by
    intro f g x y hf hg
    change (stage G k Finset.univ).IsLink f x y at hf
    change (stage G k Finset.univ).IsLink g x y at hg
    rw [stage_isLink_iff] at hf hg
    obtain ⟨hf_active, hf_ends⟩ := hf
    obtain ⟨hg_active, hg_ends⟩ := hg
    rcases f with f | ⟨f, b | ⟨i, j⟩⟩ <;> rcases g with g | ⟨g, c | ⟨p, q⟩⟩ <;>
      simp [active] at hf_active hg_active
    all_goals
      rcases hf_ends with h | h <;> rcases hg_ends with h' | h'
      all_goals
        simp only [ends, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp_all [ends, Prod.mk.injEq]

private def originalName (f : Edge G k) : SeedEdge G :=
  f.elim id Prod.fst

private noncomputable def originalIncidentEquiv [G.Loopless] (x : α) :
    {f : Edge G k // (full G k).Inc f (Sum.inl x)} ≃ {e : β // G.Inc e x} := by
  classical
  let tag (e : SeedEdge G) : Bool := if x = (seedEnds G e).1 then false else true
  refine
    { toFun := fun f => ⟨(originalName G k f.val).val, ?_⟩
      invFun := fun e => ⟨Sum.inr (⟨e.val, e.prop.edge_mem⟩,
        Sum.inl (tag ⟨e.val, e.prop.edge_mem⟩)), ?_⟩
      left_inv := ?_
      right_inv := fun _ => Subtype.ext rfl }
  · obtain ⟨f, hf⟩ := f
    rw [full_inc_iff] at hf
    rcases f with f | ⟨f, b | p⟩
    · simp [active] at hf
    · apply (seedEnds_inc_iff G f x).mpr
      cases b
      · exact Or.inl (by simpa [ends] using hf.2)
      · exact Or.inr (by simpa [ends] using hf.2)
    · simp [ends] at hf
  · obtain ⟨e, he⟩ := e
    let f : SeedEdge G := ⟨e, he.edge_mem⟩
    have hi : x = (seedEnds G f).1 ∨ x = (seedEnds G f).2 :=
      (seedEnds_inc_iff G f x).mp he
    by_cases hx : x = (seedEnds G f).1
    · simp [full_inc_iff, active, ends, tag, f, hx]
    · have hy := hi.resolve_left hx
      simp [full_inc_iff, active, ends, tag, f, hy]
  · rintro ⟨f, hf⟩
    apply Subtype.ext
    rw [full_inc_iff] at hf
    rcases f with f | ⟨f, b | p⟩
    · simp [active] at hf
    · cases b
      · have hx : x = (seedEnds G f).1 := by simpa [ends] using hf.2
        simp [originalName, tag, hx]
      · have hy : x = (seedEnds G f).2 := by simpa [ends] using hf.2
        have hx : x ≠ (seedEnds G f).1 := fun h =>
          seedEnds_distinct G f (h.symm.trans hy)
        simp [originalName, tag, hx]
    · simp [ends] at hf

private def portPair (b : Bool) (i j : Port k) : Port k × Port k :=
  if b then (j, i) else (i, j)

private def otherPort (b : Bool) (f : Edge G k) : Port k :=
  match f with
  | .inr (_, .inr (i, j)) => if b then i else j
  | _ => 0

private noncomputable def gadgetIncidentEquiv (e : SeedEdge G) (b : Bool) (i : Port k) :
    Port k ≃ {f : Edge G k // (full G k).Inc f (Sum.inr (e, (b, i)))} := by
  classical
  let f (j : Port k) : Edge G k :=
    if portPair k b i j = (0, 0) then Sum.inr (e, Sum.inl b)
    else Sum.inr (e, Sum.inr (portPair k b i j))
  refine
    { toFun := fun j => ⟨f j, ?_⟩
      invFun := fun x => otherPort G k b x.val
      left_inv := ?_
      right_inv := ?_ }
  · cases b <;> by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp [f, portPair, full_inc_iff, active, ends, hi, hj]
  · intro j
    cases b <;> by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp [f, portPair, otherPort, hi, hj]
  · rintro ⟨g, hg⟩
    apply Subtype.ext
    rw [full_inc_iff] at hg
    rcases g with g | ⟨g, c | ⟨p, q⟩⟩
    · simp [active] at hg
    · cases b <;> cases c <;> simp_all [f, portPair, otherPort, active, ends]
    · cases b <;> simp_all [f, portPair, otherPort, active, ends]

/-- The finished replacement preserves degree at seed vertices and has degree `2*k` at gadgets. -/
theorem full_degree [G.Loopless] (hreg : ∀ x ∈ V(G), G.degree x = 2 * k) :
    ∀ x ∈ V(full G k), (full G k).degree x = 2 * k := by
  let : (full G k).Loopless := (full_simple G k).toLoopless
  intro x hx
  rw [Graph.degree_eq_incidence_card]
  rcases x with x | ⟨e, b, i⟩
  · rw [Nat.card_congr (originalIncidentEquiv G k x), ← Graph.degree_eq_incidence_card]
    exact hreg x hx
  · exact (Nat.card_congr (gadgetIncidentEquiv G k e b i).symm).trans (Nat.card_fin _)

/-- The replacement preserves edge parity by the degree sum and the even gadget order. -/
theorem full_even_edges_iff [G.Loopless] (hV : V(G).Finite) (hE : E(G).Finite)
    (hreg : ∀ x ∈ V(G), G.degree x = 2 * k) :
    Even E(full G k).ncard ↔ Even E(G).ncard := by
  let : (full G k).Loopless := (full_simple G k).toLoopless
  have hVset : V(full G k) = Sum.inl '' V(G) ∪ Set.range (Sum.inr : _ → Vertex G k) := by
    ext x
    cases x <;> simp [full, stage]
  have hV' : V(full G k).Finite := stage_vertices_finite G k Finset.univ hV hE
  have hE' : E(full G k).Finite := stage_edges_finite G k Finset.univ hE
  have hnV : V(full G k).ncard = V(G).ncard + Nat.card (SeedEdge G × (Bool × Port k)) := by
    rw [hVset, Set.ncard_union_eq (by
        rw [Set.disjoint_left]
        rintro _ ⟨a, ha, rfl⟩ ⟨b, hb⟩
        cases hb) (hV.image _) (Set.finite_range _),
      Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_range_of_injective Sum.inr_injective]
  rw [edge_count_of_regular hV' hE' (full_degree G k hreg),
    edge_count_of_regular hV hE hreg, hnV, Nat.add_mul, Nat.even_add]
  have hEven : Even (Nat.card (SeedEdge G × (Bool × Port k)) * k) := by
    have hBool : Nat.card Bool = 2 := by simp
    rw [Nat.card_prod, Nat.card_prod, hBool]
    exact ((even_two.mul_right (Nat.card (Port k))).mul_left (Nat.card (SeedEdge G))).mul_right k
  simp only [hEven, iff_true]

end MECD.GeneralRegularReplacement
