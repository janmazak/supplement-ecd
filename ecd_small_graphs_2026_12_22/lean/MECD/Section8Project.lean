module

public import MECD.Section8Fibre
public import MECD.Section8Replace
public import MECD.Section8Index

@[expose] public section

/-! The lower bound on the ecd index after the replacement (paper `lem:gadget-index-bound`). -/

namespace MECD.Section8.Gadgets

open Graph

variable {α β W F : Type*} {H : Graph α β} (R : Gadgets H W F)

/-- Membership in the fibre over `x`. -/
private theorem mem_fibre_iff' {x : α} {p : α × W} :
    p ∈ R.fibre x ↔ p.1 = x ∧ p.2 ∈ V(R.K x) := Iff.rfl

/-- The fibre over a vertex `x` of `H` lies in the vertex set of the replaced graph. -/
private theorem fibre_subset_vertexSet {x : α} (hx : x ∈ V(H)) : R.fibre x ⊆ V(R.graph) := by
  intro p hp
  obtain ⟨h1, h2⟩ := (R.mem_fibre_iff').1 hp
  exact R.mem_vertexSet.2 ⟨by rw [h1]; exact hx, by rw [h1]; exact h2⟩

/-- At a vertex `x` of `H` with an even gadget, the boundary of the fibre over `x` satisfies the
two local conditions of a colouring at `x`: this is `boundary_local` with the marked edge. -/
private theorem fibre_boundary_local [H.Loopless] (hK : ∀ x ∈ V(H), (R.K x).Loopless)
    (hEG : E(R.graph).Finite) {q : ℕ} {f : β ⊕ (α × F) → ℕ × Bool}
    (hf : MECD.LocalECDColoring R.graph q f) {x : α} (hx : x ∈ V(H))
    (heven : Even E(R.K x).ncard) :
    (∀ g ∈ R.graph.edgeBoundary (R.fibre x), ∀ h ∈ R.graph.edgeBoundary (R.fibre x), g ≠ h →
      (f g).1 = (f h).1 → (f g).2 ≠ (f h).2) ∧
    (∀ g ∈ R.graph.edgeBoundary (R.fibre x), ∃ h ∈ R.graph.edgeBoundary (R.fibre x),
      h ≠ g ∧ (f h).1 = (f g).1) := by
  have := R.graph_loopless hK
  have hbd : (Sum.inl (R.mark x) : β ⊕ (α × F)) ∈ R.graph.edgeBoundary (R.fibre x) :=
    (R.mem_edgeBoundary_fibre hx).2 ⟨R.mark x, rfl, R.mark_inc x hx⟩
  have hev : Even (R.graph.innerEdges (R.fibre x)).ncard := by
    rw [R.ncard_innerEdges_fibre hx]
    exact heven
  exact boundary_local hEG hf hbd (R.fibre_exceptional hx) hev

/-- If every gadget has an even number of edges, an ecd of `G` projects to `H`, with its colours. -/
theorem project [H.Loopless] (hV : V(H).Finite) (hE : E(H).Finite)
    (hK : ∀ x ∈ V(H), (R.K x).Loopless) (hKE : ∀ x ∈ V(H), E(R.K x).Finite)
    (heven : ∀ x ∈ V(H), Even E(R.K x).ncard) {q : ℕ} (hq : R.graph.HasKECD q) :
    H.HasKECD q := by
  have := R.graph_loopless hK
  have hEG : E(R.graph).Finite := R.graph_finite_edges hV hE hKE
  obtain ⟨f, hf⟩ := (MECD.hasKECD_iff_exists_localECDColouring hEG).1 hq
  have hloc := fun v (hv : v ∈ V(H)) => R.fibre_boundary_local hK hEG hf hv (heven v hv)
  obtain ⟨-, -, hf3⟩ := hf
  refine (MECD.hasKECD_iff_exists_localECDColouring hE).2 ⟨fun e => f (Sum.inl e), ?_⟩
  unfold MECD.LocalECDColoring
  refine ⟨?_, ?_, ?_⟩
  · intro v e h he hh hne hcls
    have hv : v ∈ V(H) := he.vertex_mem
    exact (hloc v hv).1 (Sum.inl e) ((R.mem_edgeBoundary_fibre hv).2 ⟨e, rfl, he⟩)
      (Sum.inl h) ((R.mem_edgeBoundary_fibre hv).2 ⟨h, rfl, hh⟩)
      (fun h' => hne (Sum.inl.inj h')) hcls
  · intro v e he
    have hv : v ∈ V(H) := he.vertex_mem
    obtain ⟨g, hg, hne, hcls⟩ :=
      (hloc v hv).2 (Sum.inl e) ((R.mem_edgeBoundary_fibre hv).2 ⟨e, rfl, he⟩)
    obtain ⟨h, rfl, hH⟩ := (R.mem_edgeBoundary_fibre hv).1 hg
    exact ⟨h, hH, fun h' => hne (congrArg Sum.inl h'), hcls⟩
  · intro e he
    exact hf3 (Sum.inl e) (R.inl_mem_edgeSet.2 he)

/-- The handshake calculation for a gadget at a vertex of degree divisible by four.
For odd gadget order it suffices that `k` is even. -/
theorem even_gadget_edges_of_even_product [H.Loopless] (hV : V(H).Finite) (hE : E(H).Finite)
    (hKE : ∀ x ∈ V(H), E(R.K x).Finite)
    (hKV : ∀ x ∈ V(H), V(R.K x).Finite) {k : ℕ}
    (hreg : ∀ p ∈ V(R.graph), R.graph.degree p = 2 * k) {x : α} (hx : x ∈ V(H))
    (h4 : 4 ∣ H.degree x) (heven : Even (V(R.K x).ncard * k)) : Even E(R.K x).ncard := by
  have hfin : (R.fibre x).Finite :=
    (R.graph_finite_vertices hV hKV).subset (R.fibre_subset_vertexSet hx)
  have hsum := Graph.sum_degree_eq_two_mul_inner_add_boundary (G := R.graph)
    (R.graph_finite_edges hV hE hKE) hfin
  have hdeg : ∑ p ∈ hfin.toFinset, R.graph.degree p = ∑ p ∈ hfin.toFinset, 2 * k :=
    Finset.sum_congr rfl fun p hp => hreg p (R.fibre_subset_vertexSet hx (hfin.mem_toFinset.1 hp))
  rw [hdeg, Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfin, R.ncard_fibre x,
    R.ncard_innerEdges_fibre hx, R.ncard_edgeBoundary_fibre hx] at hsum
  obtain ⟨a, ha⟩ := heven
  obtain ⟨b, hb⟩ := h4
  rw [← Nat.mul_left_comm 2 V(R.K x).ncard k, ha, hb] at hsum
  refine ⟨a - b, ?_⟩
  omega

theorem even_gadget_edges [H.Loopless] (hV : V(H).Finite) (hE : E(H).Finite)
    (hKE : ∀ x ∈ V(H), E(R.K x).Finite)
    (hKV : ∀ x ∈ V(H), V(R.K x).Finite) {k : ℕ}
    (hreg : ∀ p ∈ V(R.graph), R.graph.degree p = 2 * k) {x : α} (hx : x ∈ V(H))
    (h4 : 4 ∣ H.degree x) (heven : Even V(R.K x).ncard) : Even E(R.K x).ncard :=
  R.even_gadget_edges_of_even_product hV hE hKE hKV hreg hx h4 (heven.mul_right _)

/-- The bound `k + 1`, from one gadget of even order at a vertex of degree at least 4. -/
theorem palette [H.Loopless] (hV : V(H).Finite) (hE : E(H).Finite)
    (hK : ∀ x ∈ V(H), (R.K x).Loopless) (hKE : ∀ x ∈ V(H), E(R.K x).Finite)
    (hKV : ∀ x ∈ V(H), V(R.K x).Finite) {k : ℕ}
    (hreg : ∀ p ∈ V(R.graph), R.graph.degree p = 2 * k) {x : α} (hx : x ∈ V(H))
    (h4 : 4 ≤ H.degree x) (heven : Even V(R.K x).ncard) {q : ℕ} (hq : R.graph.HasKECD q) :
    k + 1 ≤ q := by
  have := R.graph_loopless hK
  have hEG : E(R.graph).Finite := R.graph_finite_edges hV hE hKE
  have hfin : (R.fibre x).Finite :=
    (R.graph_finite_vertices hV hKV).subset (R.fibre_subset_vertexSet hx)
  have hxR : (x, R.root x) ∈ R.fibre x := (R.mem_fibre_iff').2 ⟨rfl, R.root_mem x hx⟩
  have hbd : (Sum.inl (R.mark x) : β ⊕ (α × F)) ∈ R.graph.edgeBoundary (R.fibre x) :=
    (R.mem_edgeBoundary_fibre hx).2 ⟨R.mark x, rfl, R.mark_inc x hx⟩
  have hsize : 3 ≤ (R.graph.edgeBoundary (R.fibre x)).ncard := by
    rw [R.ncard_edgeBoundary_fibre hx]
    omega
  have hev : Even (R.fibre x).ncard := by
    rw [R.ncard_fibre x]
    exact heven
  exact MECD.Section8.gadget_palette_bound hEG hreg (R.fibre_subset_vertexSet hx) hfin hev hxR
    (R.fibre_exceptional hx) hbd hsize hq

/-- Paper `lem:gadget-index-bound`. -/
theorem ecdIndex_lower_bound [H.Loopless] (hV : V(H).Finite) (hne : V(H).Nonempty)
    (hE : E(H).Finite) (hmin : ∀ x ∈ V(H), 4 ≤ H.degree x) (hdvd : ∀ x ∈ V(H), 4 ∣ H.degree x)
    (hK : ∀ x ∈ V(H), (R.K x).Loopless) (hKE : ∀ x ∈ V(H), E(R.K x).Finite)
    (hKV : ∀ x ∈ V(H), V(R.K x).Finite) (heven : ∀ x ∈ V(H), Even V(R.K x).ncard) {k : ℕ}
    (hreg : ∀ p ∈ V(R.graph), R.graph.degree p = 2 * k) :
    max ((k + 1 : ℕ) : ℕ∞) H.ecdIndex ≤ R.graph.ecdIndex := by
  obtain ⟨x, hx⟩ := hne
  have hproj : ∀ q, R.graph.HasKECD q → H.HasKECD q := fun q hq =>
    R.project hV hE hK hKE
      (fun y hy => R.even_gadget_edges hV hE hKE hKV hreg hy (hdvd y hy) (heven y hy)) hq
  refine max_le ?_ ?_
  · refine Graph.le_ecdIndex fun q hq => ?_
    exact R.palette hV hE hK hKE hKV hreg hx (hmin x hx) (heven x hx) hq
  · show H.ecdIndex ≤ ⨅ (q : ℕ) (_ : R.graph.HasKECD q), (q : ℕ∞)
    exact le_iInf₂ fun q hq => Graph.ecdIndex_le_of_hasKECD (hproj q hq)

end MECD.Section8.Gadgets
