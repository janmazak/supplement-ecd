module

public import MECD.MeredithExactIndex
public import MECD.MeredithConnectivity
public import MECD.SharedLemmas.SharedLemmasE2
public import Cubic.Multigraph.VertexEdgeConnectivity

@[expose] public section

/-!
# P31: iterated Meredith expansion (paper `lem:iterated-expansion`, shared multigraph)

Paper statement (`lem:iterated-expansion`): for `k ≥ 2`, an even-order `2k`-regular,
`2k`-edge-connected loopless multigraph `G` that is not `2k`-edge-colourable; iterating the
expansion gives an infinite family of simple `2k`-regular, `2k`-vertex-connected graphs of even order
and ecd index `k + 1`.

Lean scope: finite graphs (the paper's graphs are finite). The iterates are `IterOf k G₀`, i.e.
`G_{i+1} = expansion G_i π` for incidence labellings `π` (the paper's `expand`). The orders are exact:
`|V(G_i)| = (4k - 1)^i |V(G_0)|`, so the family is infinite.

Invariant `IterGood k H`: loopless, finite vertex and edge sets, nonempty vertex set, `2k`-regular,
even vertex and edge counts, the cut form of `2k`-edge-connectivity, and no proper `2k`-edge-colouring.
Step: `expansion_isVertexConnectedAt` (P27) gives vertex connectivity of the expansion, and
`edgeConnAtLeast_of_vertexConnected` (E5h candidate) gives edge connectivity; parity from
`card_expansion_parity`; class 2 persists by P26 and the palette transfer `classOne_iff_fin`; the index
is `k + 1` by `exact_expand_ecd` applied to the predecessor.
-/

namespace MECD.Meredith

open Graph

universe u

section Counting

variable {α β : Type u}

/-- The vertices of the expansion are the incidence vertices and the auxiliary vertices over `V(G)`. -/
theorem vertexSet_expansion_eq (G : Graph α β) {d : ℕ} (π : IncidenceLabelling G d) :
    V(expansion G π) = (fun x : α × Fin d => incidenceVertex x.1 x.2) '' (V(G) ×ˢ Set.univ) ∪
      (fun x : α × Fin (d - 1) => auxiliary x.1 x.2) '' (V(G) ×ˢ Set.univ) := by
  ext x
  rcases x with ⟨a, i⟩ | ⟨a, j⟩
  · constructor
    · intro h
      exact Or.inl ⟨(a, i), ⟨h, Set.mem_univ _⟩, rfl⟩
    · rintro (⟨⟨b, l⟩, ⟨hb, _⟩, hx⟩ | ⟨⟨b, l⟩, _, hx⟩)
      · simp only [incidenceVertex, Sum.inl.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        exact hb
      · simp [auxiliary] at hx
  · constructor
    · intro h
      exact Or.inr ⟨(a, j), ⟨h, Set.mem_univ _⟩, rfl⟩
    · rintro (⟨⟨b, l⟩, _, hx⟩ | ⟨⟨b, l⟩, ⟨hb, _⟩, hx⟩)
      · simp [incidenceVertex] at hx
      · simp only [auxiliary, Sum.inr.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        exact hb

theorem vertexSet_expansion_finite (G : Graph α β) {d : ℕ} (π : IncidenceLabelling G d)
    (hV : V(G).Finite) : V(expansion G π).Finite := by
  rw [vertexSet_expansion_eq]
  exact ((hV.prod Set.finite_univ).image _).union ((hV.prod Set.finite_univ).image _)

/-- `|V(expansion G π)| = (d + (d - 1)) |V(G)|`, the order is multiplied by `2d - 1`-type gadget
counts: `d` incidence vertices and `d - 1` auxiliaries per vertex. -/
theorem ncard_vertexSet_expansion (G : Graph α β) {d : ℕ} (π : IncidenceLabelling G d)
    (hV : V(G).Finite) :
    V(expansion G π).ncard = d * V(G).ncard + (d - 1) * V(G).ncard := by
  have hinj1 : Function.Injective (fun x : α × Fin d => incidenceVertex x.1 x.2) := by
    rintro ⟨a, i⟩ ⟨b, j⟩ h
    simp only [incidenceVertex, Sum.inl.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  have hinj2 : Function.Injective (fun x : α × Fin (d - 1) => auxiliary x.1 x.2) := by
    rintro ⟨a, i⟩ ⟨b, j⟩ h
    simp only [auxiliary, Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  have hdisj : Disjoint ((fun x : α × Fin d => incidenceVertex x.1 x.2) '' (V(G) ×ˢ Set.univ))
      ((fun x : α × Fin (d - 1) => auxiliary x.1 x.2) '' (V(G) ×ˢ Set.univ)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨a, i⟩, _, rfl⟩ ⟨⟨b, j⟩, _, h⟩
    simp [incidenceVertex, auxiliary] at h
  have hf1 : ((fun x : α × Fin d => incidenceVertex x.1 x.2) '' (V(G) ×ˢ Set.univ)).Finite :=
    (hV.prod Set.finite_univ).image _
  have hf2 : ((fun x : α × Fin (d - 1) => auxiliary x.1 x.2) '' (V(G) ×ˢ Set.univ)).Finite :=
    (hV.prod Set.finite_univ).image _
  rw [vertexSet_expansion_eq, Set.ncard_union_eq hdisj hf1 hf2,
    Set.ncard_image_of_injective _ hinj1, Set.ncard_image_of_injective _ hinj2,
    Set.ncard_prod, Set.ncard_prod]
  simp only [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  ring

end Counting

section Invariant

variable {γ δ : Type u}

/-- Invariant of an iterate: loopless, finite vertex and edge sets, nonempty vertex set,
`2k`-regular, even vertex and edge counts, `2k`-edge-connected (cut form) and not
`2k`-edge-colourable (palette form). -/
def IterGood (k : ℕ) (H : Graph γ δ) : Prop :=
  H.Loopless ∧ V(H).Finite ∧ E(H).Finite ∧ V(H).Nonempty ∧ (∀ v ∈ V(H), H.degree v = 2 * k) ∧
    Even V(H).ncard ∧ Even E(H).ncard ∧ (∃ _ : Finite E(H), H.EdgeConnAtLeast (2 * k)) ∧
    ¬ ∃ c : δ → ℕ, (∀ e ∈ E(H), c e < 2 * k) ∧ ProperEdgeColoring H c

/-- The seed hypotheses of `lem:iterated-expansion` give the invariant. Parity of the edge count
follows from the handshake lemma: `2 |E| = ∑ deg = 2k |V|`. -/
theorem iterGood_of_seed {k : ℕ} (H : Graph γ δ) [H.Loopless] (hV : V(H).Finite)
    (hE : E(H).Finite) (hne : V(H).Nonempty) (hreg : ∀ v ∈ V(H), H.degree v = 2 * k)
    (hevV : Even V(H).ncard) (hec : ∃ _ : Finite E(H), H.EdgeConnAtLeast (2 * k))
    (hnc : ¬ ∃ c : δ → ℕ, (∀ e ∈ E(H), c e < 2 * k) ∧ ProperEdgeColoring H c) :
    IterGood k H := by
  have hsum := sum_degree_eq_two_mul_ncard hV hE
  rw [Finset.sum_congr rfl (fun x hx => hreg x (hV.mem_toFinset.1 hx)), Finset.sum_const,
    smul_eq_mul] at hsum
  have hcard : V(H).ncard = hV.toFinset.card := Set.ncard_eq_toFinset_card _ hV
  have hE2 : 2 * E(H).ncard = 2 * (hV.toFinset.card * k) := by
    rw [← hsum]
    ring
  have hEcard : E(H).ncard = hV.toFinset.card * k := Nat.eq_of_mul_eq_mul_left (by norm_num) hE2
  have hevE : Even E(H).ncard := by
    rw [hEcard]
    rw [hcard] at hevV
    exact hevV.mul_right k
  exact ⟨inferInstance, hV, hE, hne, hreg, hevV, hevE, hec, hnc⟩

/-- One expansion step preserves the invariant. -/
theorem iterGood_expansion {k : ℕ} (hk : 1 ≤ k) {H : Graph γ δ} (hH : IterGood k H)
    (π : IncidenceLabelling H (2 * k)) : IterGood k (expansion H π) := by
  obtain ⟨hL, hV, hE, hne, hreg, hevV, hevE, ⟨hEf, hec⟩, hnc⟩ := hH
  have := hL
  have := hEf
  have hEH : E(expansion H π).Finite := expansion_edge_finite hV hE
  have hVH : V(expansion H π).Finite := vertexSet_expansion_finite H π hV
  refine ⟨inferInstance, hVH, hEH, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hne
    exact ⟨Sum.inl (a, ⟨0, by omega⟩), ha⟩
  · intro v hv
    exact expansion.degree_eq (π := π) (by omega) hv
  · rw [ncard_vertexSet_expansion H π hV]
    exact (Even.mul_right (even_two_mul k) _).add (Even.mul_left hevV _)
  · have h := card_expansion_parity hV hE π hEH
    rw [Set.ncard_eq_toFinset_card _ hEH]
    rw [Set.ncard_eq_toFinset_card _ hE] at hevE
    exact h.2 hevE
  · have : Finite E(expansion H π) := hEH.to_subtype
    have hv := expansion_isVertexConnectedAt hE hV hne (by omega) hec π
    exact ⟨this, edgeConnAtLeast_of_vertexConnected
      (Set.finite_of_ncard_pos (by have := hv.1; omega)) hv.isVertexConnected⟩
  · rintro ⟨c, hc, hp⟩
    have : NeZero (2 * k) := ⟨by omega⟩
    obtain ⟨c', hc'⟩ := (classOne_iff_fin (G := expansion H π) (k := k) (by omega)).1 ⟨c, hc, hp⟩
    have hH' := (exists_properColouring_expansion_iff π).mpr ⟨c', hc'⟩
    exact hnc ((classOne_iff_fin (G := H) (k := k) (by omega)).2 hH')

/-- The ecd index of an expansion of an invariant graph is `k + 1`
(`exact_expand_ecd`, class 2 case). -/
theorem ecdIndex_expansion {k : ℕ} (hk : 1 ≤ k) {H : Graph γ δ} (hH : IterGood k H)
    (π : IncidenceLabelling H (2 * k)) : Graph.ecdIndex (expansion H π) = ((k + 1 : ℕ) : ℕ∞) := by
  obtain ⟨hL, hV, hE, hne, hreg, _, hevE, ⟨hEf, hec⟩, hnc⟩ := hH
  have := hL
  have := hEf
  have hconn : H.Connected := connected_of_edgeConnAtLeast (by omega) hne hec
  have hev : Even hE.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card _ hE]
    exact hevE
  exact ((exact_expand_ecd hV hE hconn hne (by omega) hreg π).2 hev).2 hnc

/-- Vertex connectivity of the expansion of an invariant graph (P27). -/
theorem isVertexConnectedAt_expansion {k : ℕ} (hk : 1 ≤ k) {H : Graph γ δ} (hH : IterGood k H)
    (π : IncidenceLabelling H (2 * k)) : IsVertexConnectedAt (expansion H π) (2 * k) := by
  obtain ⟨hL, hV, hE, hne, _, _, _, ⟨hEf, hec⟩, _⟩ := hH
  have := hL
  have := hEf
  exact expansion_isVertexConnectedAt hE hV hne (by omega) hec π

end Invariant

section Iterates

variable {α β : Type u}

/-- `H` is the `i`-fold iterate of the expansion of `G₀`, with all types in `Type u`. -/
inductive IterOf (k : ℕ) (G₀ : Graph α β) : (γ δ : Type u) → Graph γ δ → ℕ → Prop
  | base : IterOf k G₀ α β G₀ 0
  | step {γ δ : Type u} {H : Graph γ δ} {i : ℕ} (π : IncidenceLabelling H (2 * k)) :
      IterOf k G₀ γ δ H i →
        IterOf k G₀ (Vertex γ (2 * k)) (ExpEdge γ δ (2 * k)) (expansion H π) (i + 1)

/-- The iterates exist and have the exact order `(4k - 1)^i |V(G₀)|`. -/
theorem exists_iterOf {k : ℕ} (hk : 1 ≤ k) {G₀ : Graph α β} (hG : IterGood k G₀) (i : ℕ) :
    ∃ (γ δ : Type u) (H : Graph γ δ), IterOf k G₀ γ δ H i ∧ IterGood k H ∧
      V(H).ncard = (4 * k - 1) ^ i * V(G₀).ncard := by
  induction i with
  | zero => exact ⟨α, β, G₀, IterOf.base, hG, by simp⟩
  | succ i ih =>
    obtain ⟨γ, δ, H, hI, hGH, hcard⟩ := ih
    have hL := hGH.1
    have hV := hGH.2.1
    have hE := hGH.2.2.1
    have hreg := hGH.2.2.2.2.1
    have := hL
    obtain ⟨π⟩ := exists_incidenceLabelling (G := H) (d := 2 * k) hE hreg
    refine ⟨Vertex γ (2 * k), ExpEdge γ δ (2 * k), expansion H π, IterOf.step π hI,
      iterGood_expansion hk hGH π, ?_⟩
    rw [ncard_vertexSet_expansion H π hV, hcard]
    have key : ∀ m : ℕ, 2 * k * m + (2 * k - 1) * m = (4 * k - 1) * m := by
      intro m
      rw [← add_mul]
      congr 1
      omega
    rw [key, pow_succ]
    ring

/-- **Paper `lem:iterated-expansion` (P31).** For `k ≥ 2` and an invariant seed `G₀`, every
iterate `G_{i+1}` is a simple, `2k`-regular, `2k`-vertex-connected graph of even order and ecd index
`k + 1`, with exact order `(4k - 1)^(i+1) |V(G₀)|`. -/
theorem iterated_expansion_family {k : ℕ} (hk : 2 ≤ k) {G₀ : Graph α β} (hG : IterGood k G₀)
    (i : ℕ) :
    ∃ (γ δ : Type u) (H : Graph γ δ), IterOf k G₀ γ δ H (i + 1) ∧ IterGood k H ∧
      Graph.ecdIndex H = ((k + 1 : ℕ) : ℕ∞) ∧ IsVertexConnectedAt H (2 * k) ∧
      (∀ f g : δ, ∀ x y : γ, H.IsLink f x y → H.IsLink g x y → f = g) ∧
      V(H).ncard = (4 * k - 1) ^ (i + 1) * V(G₀).ncard := by
  obtain ⟨γ, δ, H, hI, hGH, hcard⟩ := exists_iterOf (by omega) hG i
  have hL := hGH.1
  have hV := hGH.2.1
  have hE := hGH.2.2.1
  have hreg := hGH.2.2.2.2.1
  have := hL
  obtain ⟨π⟩ := exists_incidenceLabelling (G := H) (d := 2 * k) hE hreg
  refine ⟨Vertex γ (2 * k), ExpEdge γ δ (2 * k), expansion H π, IterOf.step π hI,
    iterGood_expansion (by omega) hGH π, ecdIndex_expansion (by omega) hGH π,
    isVertexConnectedAt_expansion (by omega) hGH π, ?_, ?_⟩
  · intro f g x y hf hg
    have : (expansion H π).Simple := expansion.instSimple
    exact hf.eq hg
  · rw [ncard_vertexSet_expansion H π hV, hcard]
    have key : ∀ m : ℕ, 2 * k * m + (2 * k - 1) * m = (4 * k - 1) * m := by
      intro m
      rw [← add_mul]
      congr 1
      omega
    rw [key, pow_succ]
    ring

/-- The exact order formula in `lem:iterated-expansion` (P31) is strictly increasing with the iteration depth. -/
theorem iterated_expansion_order_strict {k : ℕ} (hk : 2 ≤ k) {G₀ : Graph α β}
    (hG : IterGood k G₀) :
    StrictMono (fun i : ℕ => (4 * k - 1) ^ (i + 1) * V(G₀).ncard) := by
  have hpos : 0 < V(G₀).ncard := (Set.ncard_pos hG.2.1).2 hG.2.2.2.1
  intro i j hij
  exact Nat.mul_lt_mul_of_pos_right
    (Nat.pow_lt_pow_right (by omega : 1 < 4 * k - 1) (by omega)) hpos

end Iterates

end MECD.Meredith
