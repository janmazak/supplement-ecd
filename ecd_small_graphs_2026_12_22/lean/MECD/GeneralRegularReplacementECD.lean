module

public import MECD.GeneralRegularReplacement
public import MECD.ColoringTransport
public import MECD.EdgeInsertion
public import MECD.EdgeColoring
public import MECD.GeneralRegularReplacementStep
public import MECD.GeneralRegularReplacementRegularity

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# ECD index of general regular edge replacement (`lem:regular-edge-replacement`)

The index is preserved at each stage by the edge-insertion formula: the complete bipartite gadget
has index `k`, while the original graph already has index at least `k` by its degree.
-/

namespace MECD.GeneralRegularReplacement

open Graph
open Classical

universe u v

variable {α : Type u} {β : Type v}

private noncomputable def emptyVertexEquiv (G : Graph α β) (k : ℕ) [NeZero (2 * k)] :
    {x : α // x ∈ V(G)} ≃ {x : Vertex G k // x ∈ V(stage G k ∅)} where
  toFun x := ⟨Sum.inl x.1, by simp [stage, x.2]⟩
  invFun x := by
    rcases x with ⟨x, hx⟩
    cases x with
    | inl x => exact ⟨x, by simpa [stage] using hx⟩
    | inr p => simp [stage] at hx
  left_inv := by intro x; apply Subtype.ext; rfl
  right_inv := by
    rintro ⟨x, hx⟩
    apply Subtype.ext
    cases x with
    | inl x => rfl
    | inr p => simp [stage] at hx

private noncomputable def emptyEdgeEquiv (G : Graph α β) (k : ℕ) [NeZero (2 * k)] :
    {e : β // e ∈ E(G)} ≃ {e : Edge G k // e ∈ E(stage G k ∅)} where
  toFun e := ⟨Sum.inl ⟨e.1, e.2⟩, by simp [stage, active]⟩
  invFun e := by
    rcases e with ⟨e, he⟩
    cases e with
    | inl e => exact ⟨e.1, e.2⟩
    | inr p =>
      rcases p with ⟨e, q⟩
      cases q with
      | inl b => simp [stage, active] at he
      | inr ij => simp [stage, active] at he
  left_inv := by intro e; apply Subtype.ext; rfl
  right_inv := by
    rintro ⟨e, he⟩
    apply Subtype.ext
    cases e with
    | inl e => rfl
    | inr p =>
      rcases p with ⟨e, q⟩
      cases q with
      | inl b => simp [stage, active] at he
      | inr ij => simp [stage, active] at he

private theorem empty_incidence (G : Graph α β) (k : ℕ) [NeZero (2 * k)]
    (e : {e : β // e ∈ E(G)}) (x : {x : α // x ∈ V(G)}) :
    (stage G k ∅).Inc (emptyEdgeEquiv G k e).val (emptyVertexEquiv G k x).val ↔
      G.Inc e.val x.val := by
  rcases e with ⟨e, he⟩
  rcases x with ⟨x, hx⟩
  change (stage G k ∅).Inc (Sum.inl ⟨e, he⟩) (Sum.inl x) ↔ G.Inc e x
  rw [stage_inc_iff]
  change (active G k ∅ (.inl ⟨e, he⟩) ∧
    (Sum.inl x = (ends G k (.inl ⟨e, he⟩)).1 ∨
      Sum.inl x = (ends G k (.inl ⟨e, he⟩)).2)) ↔ G.Inc e x
  simp [active, ends, Sum.inl.injEq]
  rw [seedEnds_inc_iff G ⟨e, he⟩ x]

/-- Replacing no seed edges leaves the same ECD index as the seed graph. -/
theorem stage_empty_ecdIndex (G : Graph α β) (k : ℕ) [NeZero (2 * k)] [G.Loopless]
    (hE : E(G).Finite) :
    Graph.ecdIndex (stage G k ∅) = Graph.ecdIndex G := by
  let hStageE : E(stage G k ∅).Finite := by
    apply Set.finite_coe_iff.mpr
    exact @Finite.of_equiv _ _ hE.to_subtype (emptyEdgeEquiv G k)
  exact (@MECD.ecdIndex_eq_of_actualIncidenceEquiv α β (Vertex G k) (Edge G k)
    G (stage G k ∅) (inferInstance) (stage_loopless G k ∅) hE hStageE
    (emptyVertexEquiv G k) (emptyEdgeEquiv G k)
    (by intro e x; exact empty_incidence G k e x)).symm

/-- The regular seed has ecd index at least half its degree. -/
theorem seed_half_degree_le_ecdIndex (G : Graph α β) (k : ℕ) (hne : (V(G)).Nonempty)
    (hreg : ∀ x ∈ V(G), G.degree x = 2 * k) :
    (k : ℕ∞) ≤ Graph.ecdIndex G := by
  apply Graph.le_ecdIndex
  intro l hl
  obtain ⟨x, hx⟩ := hne
  have hdeg := MECD.degree_le_two_mul_of_hasKECD hl x
  rw [hreg x hx] at hdeg
  omega

/-- Every fixed-carrier replacement stage has the ecd index of the original seed. -/
theorem stage_ecdIndex (G : Graph α β) (k : ℕ) [NeZero (2 * k)] [G.Loopless]
    (hV : V(G).Finite) (hE : E(G).Finite) (hk : 0 < k)
    (hbase : (k : ℕ∞) ≤ Graph.ecdIndex G) (S : Finset (SeedEdge G)) :
    Graph.ecdIndex (stage G k S) = Graph.ecdIndex G := by
  induction S using Finset.induction_on with
  | empty => exact stage_empty_ecdIndex G k hE
  | @insert e S he ih =>
      rw [stage_ecdIndex_insert G k S e hV hE hk he]
      rw [ih]
      exact max_eq_left hbase

/-- Replacing every edge preserves the ecd index of a nonempty regular seed. -/
theorem ecdIndex_full_of_regular_replacement (G : Graph α β) (k : ℕ)
    [NeZero (2 * k)] [Fintype (SeedEdge G)] [G.Loopless]
    (hk : 0 < k) (hV : V(G).Finite) (hE : E(G).Finite)
    (hne : (V(G)).Nonempty) (hreg : ∀ x ∈ V(G), G.degree x = 2 * k) :
    Graph.ecdIndex (full G k) = Graph.ecdIndex G := by
  exact stage_ecdIndex G k hV hE hk (seed_half_degree_le_ecdIndex G k hne hreg) Finset.univ

set_option linter.style.haveILetI false in
/-- Paper Lemma `lem:regular-edge-replacement`: replacing every edge by a fresh complete
bipartite gadget gives a simple regular graph, preserves edge parity, and preserves the ecd index. -/
theorem regular_edge_replacement (G : Graph α β) (k : ℕ) [G.Loopless]
    (hk : 2 ≤ k) (hV : V(G).Finite) (hE : E(G).Finite)
    (hne : (V(G)).Nonempty) (hreg : ∀ x ∈ V(G), G.degree x = 2 * k) :
    letI : NeZero (2 * k) := ⟨by omega⟩
    letI : Fintype (SeedEdge G) := hE.fintype
    let H := full G k
    V(H).Finite ∧ E(H).Finite ∧ H.Simple ∧
      (∀ x ∈ V(H), H.degree x = 2 * k) ∧
      (Even E(H).ncard ↔ Even E(G).ncard) ∧
      Graph.ecdIndex H = Graph.ecdIndex G := by
  letI : NeZero (2 * k) := ⟨by omega⟩
  letI : Fintype (SeedEdge G) := hE.fintype
  let H := full G k
  exact ⟨stage_vertices_finite G k Finset.univ hV hE,
    stage_edges_finite G k Finset.univ hE,
    full_simple G k,
    full_degree G k hreg,
    full_even_edges_iff G k hV hE hreg,
    ecdIndex_full_of_regular_replacement G k (by omega) hV hE hne hreg⟩

end MECD.GeneralRegularReplacement
