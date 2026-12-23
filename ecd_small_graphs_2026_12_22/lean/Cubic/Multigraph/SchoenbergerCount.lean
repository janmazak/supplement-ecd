module
public import Cubic.Multigraph.Bridgeless
public import Cubic.Multigraph.CutParity
@[expose] public section

/-!
# Counting odd sides in a cubic bridgeless multigraph

The counting core of Schönberger's theorem (`Cubic/Multigraph/Schoenberger.lean`). Let `G` be a
finite cubic multigraph with no bridge (no vertex set has exactly one boundary edge), `S` a vertex set, and `𝒯` a finite family of pairwise disjoint
odd vertex sets, each disjoint from `S`, such that every edge outside a set `F` of at most two
edges that leaves a member of `𝒯` ends in that member or in `S`.

* `Graph.ncard_le_of_odd_disjoint_family`: then `|𝒯| ≤ |S| + 1`.

Each member `T` has an odd boundary by `edgeBoundary_ncard_mod_two_of_cubic`, which is not one by
the absence of bridges, hence at least three. Connectivity is not used, so disconnected graphs are
covered. Summing the boundaries over the family, every edge is
counted at most once unless it lies in `F` (at most twice), and an edge counted at all leaves
`S`; the boundary of `S` has at most `3 |S|` edges by the cut identity.
-/

namespace Graph

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Counting odd sides of a cubic multigraph without bridges: a family of pairwise disjoint odd vertex
sets, disjoint from `S`, with all edges outside `F` (at most two edges) leaving a member landing in
the member or in `S`, has at most `|S| + 1` members. -/
theorem ncard_le_of_odd_disjoint_family (hE : E(G).Finite) (hV : V(G).Finite)
    (hC : ∀ v ∈ V(G), G.degree v = 3)
    (hcut : ∀ T ⊆ V(G), (G.edgeBoundary T).ncard ≠ 1)
    {F : Set β} (hFE : F ⊆ E(G)) (hF2 : F.ncard ≤ 2)
    {S : Set α} (hS : S ⊆ V(G)) {𝒯 : Set (Set α)} (h𝒯 : 𝒯.Finite)
    (hsub : ∀ T ∈ 𝒯, T ⊆ V(G) ∧ Disjoint T S)
    (hodd : ∀ T ∈ 𝒯, Odd T.ncard)
    (hdisj : ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, T ≠ T' → Disjoint T T')
    (hcl : ∀ T ∈ 𝒯, ∀ x ∈ E(G), x ∉ F → ∀ a ∈ T, ∀ b, G.IsLink x a b → b ∈ T ∨ b ∈ S) :
    𝒯.ncard ≤ S.ncard + 1 := by
  classical
  -- each member of the family has at least three boundary edges
  have hbig : ∀ T ∈ 𝒯, 3 ≤ (G.edgeBoundary T).ncard := by
    intro T hT
    obtain ⟨hTV, _⟩ := hsub T hT
    have hpar := edgeBoundary_ncard_mod_two_of_cubic G hE (hV.subset hTV)
      (fun v hv => hC v (hTV hv))
    have hodd' := hodd T hT
    have hne1 := hcut T hTV
    rw [Nat.odd_iff] at hodd'
    omega
  -- the boundary of `S` has at most three edges per vertex
  have hSf := hV.subset hS
  have hSbd : (G.edgeBoundary S).ncard ≤ 3 * S.ncard := by
    have h := sum_degree_eq_two_mul_inner_add_boundary G hE hSf
    have hdeg : ∑ x ∈ hSf.toFinset, G.degree x = hSf.toFinset.card * 3 := by
      rw [Finset.sum_congr rfl (fun x hx => hC x (hS ((Set.Finite.mem_toFinset hSf).1 hx))),
        Finset.sum_const, smul_eq_mul]
    rw [hdeg, ← Set.ncard_eq_toFinset_card S hSf] at h
    omega
  -- indicator sums over the fixed finite edge set
  have hEsub : ∀ X : Set β, X ⊆ E(G) → X.ncard = ∑ x ∈ hE.toFinset, if x ∈ X then 1 else 0 :=
    fun X hX => ncard_eq_sum_ite hE.toFinset (by rw [Set.Finite.coe_toFinset]; exact hX)
  -- each edge is counted by at most `[x ∈ δS] + 2 [x ∈ F]` members of the family
  have hpoint : ∀ x ∈ hE.toFinset,
      (∑ T ∈ h𝒯.toFinset, if x ∈ G.edgeBoundary T then 1 else 0) ≤
        (if x ∈ G.edgeBoundary S then 1 else 0) + 2 * (if x ∈ F then 1 else 0) := by
    intro x hx
    have hxE : x ∈ E(G) := (Set.Finite.mem_toFinset hE).1 hx
    simp only [Finset.sum_boole, Nat.cast_id]
    by_cases hxF : x ∈ F
    · rw [ite_eq_left hxF]
      obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet hxE
      have hcover : h𝒯.toFinset.filter (fun T => x ∈ G.edgeBoundary T) ⊆
          h𝒯.toFinset.filter (fun T => a ∈ T) ∪ h𝒯.toFinset.filter (fun T => b ∈ T) := by
        intro T hT
        simp only [Finset.mem_filter] at hT
        obtain ⟨p, hp, q, hq, hl⟩ := hT.2
        rw [Finset.mem_union]
        rcases hl.inc_left.eq_or_eq_of_isLink hab with h | h
        · left
          simp only [Finset.mem_filter]
          exact ⟨hT.1, by rw [← h]; exact hp⟩
        · right
          simp only [Finset.mem_filter]
          exact ⟨hT.1, by rw [← h]; exact hp⟩
      have hIa : (h𝒯.toFinset.filter (fun T => a ∈ T)).card ≤ 1 := by
        apply Finset.card_le_one.2
        intro T hT T' hT'
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hT hT'
        by_contra hne
        exact Set.disjoint_left.1 (hdisj T hT.1 T' hT'.1 hne) hT.2 hT'.2
      have hIb : (h𝒯.toFinset.filter (fun T => b ∈ T)).card ≤ 1 := by
        apply Finset.card_le_one.2
        intro T hT T' hT'
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hT hT'
        by_contra hne
        exact Set.disjoint_left.1 (hdisj T hT.1 T' hT'.1 hne) hT.2 hT'.2
      have h1 := Finset.card_le_card hcover
      have h2 := Finset.card_union_le (h𝒯.toFinset.filter (fun T => a ∈ T))
        (h𝒯.toFinset.filter (fun T => b ∈ T))
      omega
    · rw [ite_eq_right hxF]
      by_cases hxS : x ∈ G.edgeBoundary S
      · rw [ite_eq_left hxS]
        have hI : (h𝒯.toFinset.filter (fun T => x ∈ G.edgeBoundary T)).card ≤ 1 := by
          apply Finset.card_le_one.2
          intro T hT T' hT'
          simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hT hT'
          by_contra hne
          obtain ⟨p, hp, q, hq, hl⟩ := hT.2
          have hqS : q ∈ S := (hcl T hT.1 x hxE hxF p hp q hl).resolve_left hq
          obtain ⟨p', hp', q', hq', hl'⟩ := hT'.2
          rcases hl'.inc_left.eq_or_eq_of_isLink hl with h | h
          · exact Set.disjoint_left.1 (hdisj T hT.1 T' hT'.1 hne) hp
              (by rw [← h]; exact hp')
          · exact Set.disjoint_left.1 (hsub T' hT'.1).2 hp'
              (by rw [h]; exact hqS)
        omega
      · rw [ite_eq_right hxS]
        have hI : (h𝒯.toFinset.filter (fun T => x ∈ G.edgeBoundary T)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro T hT hxT
          have hT' := (Set.Finite.mem_toFinset h𝒯).1 hT
          obtain ⟨p, hp, q, hq, hl⟩ := hxT
          have hqS := (hcl T hT' x hxE hxF p hp q hl).resolve_left hq
          exact hxS ⟨q, hqS, p, Set.disjoint_left.1 (hsub T hT').2 hp, hl.symm⟩
        omega
  -- summing over the family counts every edge of each boundary
  have hsumT : ∑ T ∈ h𝒯.toFinset, (G.edgeBoundary T).ncard =
      ∑ x ∈ hE.toFinset, ∑ T ∈ h𝒯.toFinset, if x ∈ G.edgeBoundary T then 1 else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro T _
    exact hEsub _ (edgeBoundary_subset (G := G) T)
  have hsumS : (G.edgeBoundary S).ncard =
      ∑ x ∈ hE.toFinset, if x ∈ G.edgeBoundary S then 1 else 0 :=
    hEsub _ (edgeBoundary_subset (G := G) S)
  have hsumF : F.ncard = ∑ x ∈ hE.toFinset, if x ∈ F then 1 else 0 := hEsub F hFE
  have htotal : ∑ T ∈ h𝒯.toFinset, (G.edgeBoundary T).ncard ≤
      (G.edgeBoundary S).ncard + 2 * F.ncard := by
    rw [hsumT, hsumS, hsumF, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hpoint
  -- every member contributes at least three
  have hlow : h𝒯.toFinset.card * 3 ≤ ∑ T ∈ h𝒯.toFinset, (G.edgeBoundary T).ncard := by
    have h := Finset.card_nsmul_le_sum h𝒯.toFinset (fun T => (G.edgeBoundary T).ncard) 3
      (fun T hT => hbig T ((Set.Finite.mem_toFinset h𝒯).1 hT))
    simpa [smul_eq_mul] using h
  rw [Set.ncard_eq_toFinset_card 𝒯 h𝒯]
  omega

end Graph
