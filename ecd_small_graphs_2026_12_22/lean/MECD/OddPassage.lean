module

public import MECD.PrereqE4

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Odd passages of the complete graph K4 (multigraph framework)

The inline odd-passage property of the gadget `K4` (P16/P17, `prop:odd-pole-substitution`).

* `MECD.TwoPathEvenCyclePartition G a b c d`: an edge partition of `G` into two paths with
  terminals `a → b` and `c → d` (vertex-nodup walks, edge identities pairwise disjoint) and a finite
  family of even elementary cycles, all edge-disjoint from each other and from the paths.
* `MECD.k4_two_path_even_cycle_partition_odd`: if `G` is simple on the four vertices `Fin 4` and
  every two distinct vertices are joined by an edge, then in every such partition both paths have
  odd length. The proof counts edges: `6 = |E(G)| = len₁ + len₂ + 4k`, and every cycle has length
  four.
-/

namespace MECD

open Graph

universe u v

/-- An edge partition of a multigraph into two paths `a → b` and `c → d` and a finite family of even
elementary cycles. Edge identities are the parts of the partition, so parallel edges are distinct
parts. -/
structure TwoPathEvenCyclePartition {α : Type u} {β : Type v} (G : Graph α β) (a b c d : α) where
  path₁ : G.Walk a b
  path₁_isPath : path₁.IsPath
  path₂ : G.Walk c d
  path₂_isPath : path₂.IsPath
  terminals_distinct : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
  cycleCount : ℕ
  cycle : Fin cycleCount → Graph.Walk.Cycle (G := G)
  cycles_even : ∀ i, Even (cycle i).walk.length
  paths_edge_disjoint : ∀ e, e ∈ path₁.edges → e ∉ path₂.edges
  path₁_cycle_edge_disjoint : ∀ i e, e ∈ path₁.edges → e ∉ (cycle i).walk.edges
  path₂_cycle_edge_disjoint : ∀ i e, e ∈ path₂.edges → e ∉ (cycle i).walk.edges
  cycles_edge_disjoint : ∀ i j e, i ≠ j → e ∈ (cycle i).walk.edges → e ∉ (cycle j).walk.edges
  edge_partition : ∀ e, e ∈ E(G) ↔
    (e ∈ path₁.edges ∨ e ∈ path₂.edges ∨ ∃ i, e ∈ (cycle i).walk.edges)

namespace K4

variable {β : Type v} {G : Graph (Fin 4) β}

open Classical in
/-- The unordered pair of ends of an edge, chosen from any incidence of the edge. -/
noncomputable def ends (G : Graph (Fin 4) β) (e : β) : Sym2 (Fin 4) :=
  if h : ∃ p : Fin 4 × Fin 4, G.IsLink e p.1 p.2 then s(h.choose.1, h.choose.2) else s(0, 0)

theorem ends_eq_of_isLink {e : β} {x y : Fin 4} (hl : G.IsLink e x y) :
    ends G e = s(x, y) := by
  have h : ∃ p : Fin 4 × Fin 4, G.IsLink e p.1 p.2 := ⟨(x, y), hl⟩
  unfold ends
  rw [dite_eq_left h]
  exact h.choose_spec.isLink_iff_sym2_eq.mp hl

/-- Every two distinct vertices of `G` are joined by an edge, and `G` is simple. The edge set of
such a graph has exactly six elements, the unordered pairs of distinct vertices of `Fin 4`. -/
theorem edgeSet_finite_and_ncard [G.Simple]
    (hK4 : ∀ x y : Fin 4, x ≠ y → ∃ e, G.IsLink e x y) :
    E(G).Finite ∧ E(G).ncard = 6 := by
  classical
  have hinj : Set.InjOn (ends G) E(G) := by
    intro e he f hf hef
    obtain ⟨x, y, hl⟩ := exists_isLink_of_mem_edgeSet he
    obtain ⟨x', y', hl'⟩ := exists_isLink_of_mem_edgeSet hf
    have h1 : ends G e = s(x, y) := ends_eq_of_isLink hl
    have h2 : ends G f = s(x', y') := ends_eq_of_isLink hl'
    have hsym : s(x, y) = s(x', y') := by rw [← h1, ← h2]; exact hef
    have hfl : G.IsLink f x y := (hl'.isLink_iff_sym2_eq).mpr hsym.symm
    exact hl.eq hfl
  have himg : ends G '' E(G) = {p : Sym2 (Fin 4) | ¬ p.IsDiag} := by
    ext p
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨x, y, hl⟩ := exists_isLink_of_mem_edgeSet he
      rw [ends_eq_of_isLink hl]
      intro hdiag
      exact hl.ne (Sym2.mk_isDiag_iff.mp hdiag)
    · intro hp
      induction p using Sym2.ind with
      | _ x y =>
        have hxy : x ≠ y := fun h => hp (Sym2.mk_isDiag_iff.mpr h)
        obtain ⟨e, he⟩ := hK4 x y hxy
        exact ⟨e, he.edge_mem, ends_eq_of_isLink he⟩
  have hfinImg : (ends G '' E(G)).Finite := by
    rw [himg]
    exact Set.toFinite _
  refine ⟨Set.Finite.of_finite_image hfinImg hinj, ?_⟩
  rw [← hinj.ncard_image, himg]
  rw [Set.ncard_eq_toFinset_card']
  decide

end K4

/-- A path in `Fin 4` with distinct terminals has length between one and three. -/
theorem path_length_bounds {β : Type v} {G : Graph (Fin 4) β} {a b : Fin 4}
    (p : G.Walk a b) (hp : p.IsPath) (hab : a ≠ b) :
    1 ≤ p.length ∧ p.length ≤ 3 := by
  have h := hp.length_lt_card
  simp only [Fintype.card_fin] at h
  have hpos : 0 < p.length := by
    rcases Nat.eq_zero_or_pos p.length with h0 | h0
    · cases p with
      | nil => exact absurd rfl hab
      | cons _ _ _ => simp [Graph.Walk.length] at h0
    · exact h0
  omega

/-- A closed elementary cycle in a simple graph on `Fin 4` has length four when its length is
even. -/
theorem cycle_length_eq_four {β : Type v} {G : Graph (Fin 4) β} [G.Simple]
    (C : Graph.Walk.Cycle (G := G)) (heven : Even C.walk.length) :
    C.walk.length = 4 := by
  have hpos := C.nonempty
  have hle := C.length_le_card
  have h1 := C.length_ne_one
  have h2 := C.length_ne_two
  obtain ⟨m, hm⟩ := heven
  simp only [Fintype.card_fin] at hle
  omega

/-- In `K4`, any edge partition into two simple paths joining four distinct terminals and a finite
family of even cycles has both paths of odd length. -/
theorem k4_two_path_even_cycle_partition_odd {β : Type v} {G : Graph (Fin 4) β} [G.Simple]
    (hK4 : ∀ x y : Fin 4, x ≠ y → ∃ e, G.IsLink e x y)
    {a b c d : Fin 4} (P : TwoPathEvenCyclePartition G a b c d) :
    Odd P.path₁.length ∧ Odd P.path₂.length := by
  classical
  obtain ⟨hfin, hcard⟩ := K4.edgeSet_finite_and_ncard hK4
  obtain ⟨hab, -, -, -, -, hcd⟩ := P.terminals_distinct
  have hl₁ := path_length_bounds P.path₁ P.path₁_isPath hab
  have hl₂ := path_length_bounds P.path₂ P.path₂_isPath hcd
  have hcyc : ∀ i, (P.cycle i).walk.length = 4 := fun i =>
    cycle_length_eq_four (P.cycle i) (P.cycles_even i)
  -- the finite edge set of `G` as a finset of edge identities
  set E : Finset β := hfin.toFinset with hEdef
  have hEmem : ∀ e, e ∈ E ↔
      (e ∈ P.path₁.edges ∨ e ∈ P.path₂.edges ∨ ∃ i, e ∈ (P.cycle i).walk.edges) := by
    intro e
    rw [hEdef, Set.Finite.mem_toFinset]
    exact P.edge_partition e
  have hEcard : E.card = 6 := by
    rw [hEdef, ← Set.ncard_eq_toFinset_card _ hfin]
    exact hcard
  have hS1 : P.path₁.edges.toFinset.card = P.path₁.length := by
    rw [List.toFinset_card_of_nodup P.path₁_isPath.edges_nodup, Graph.Walk.length_eq_edges_length]
  have hS2 : P.path₂.edges.toFinset.card = P.path₂.length := by
    rw [List.toFinset_card_of_nodup P.path₂_isPath.edges_nodup, Graph.Walk.length_eq_edges_length]
  have hC : ∀ i, ((P.cycle i).walk.edges.toFinset).card = 4 := fun i => by
    rw [List.toFinset_card_of_nodup (show (P.cycle i).walk.edges.Nodup from (P.cycle i).trail),
      ← Graph.Walk.length_eq_edges_length, hcyc i]
  have hpair : ((Finset.univ : Finset (Fin P.cycleCount)) : Set (Fin P.cycleCount)).PairwiseDisjoint
      (fun i => (P.cycle i).walk.edges.toFinset) := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun e hi hj =>
      P.cycles_edge_disjoint i j e hij (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj)
  have hUcard : (Finset.univ.biUnion
      (fun i : Fin P.cycleCount => (P.cycle i).walk.edges.toFinset)).card = 4 * P.cycleCount := by
    rw [Finset.card_biUnion hpair, Finset.sum_congr rfl (fun i _ => hC i)]
    simp [mul_comm]
  have hP12 : Disjoint P.path₁.edges.toFinset P.path₂.edges.toFinset :=
    Finset.disjoint_left.mpr fun e h1 h2 =>
      P.paths_edge_disjoint e (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
  have hPU : Disjoint (P.path₁.edges.toFinset ∪ P.path₂.edges.toFinset)
      (Finset.univ.biUnion (fun i : Fin P.cycleCount => (P.cycle i).walk.edges.toFinset)) := by
    rw [Finset.disjoint_left]
    intro e he hU
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hU
    rcases Finset.mem_union.mp he with h1 | h2
    · exact P.path₁_cycle_edge_disjoint i e (List.mem_toFinset.mp h1) (List.mem_toFinset.mp hi)
    · exact P.path₂_cycle_edge_disjoint i e (List.mem_toFinset.mp h2) (List.mem_toFinset.mp hi)
  have hEeq : E = (P.path₁.edges.toFinset ∪ P.path₂.edges.toFinset) ∪
      Finset.univ.biUnion (fun i : Fin P.cycleCount => (P.cycle i).walk.edges.toFinset) := by
    ext e
    rw [hEmem e, Finset.mem_union, Finset.mem_union, Finset.mem_biUnion]
    simp only [List.mem_toFinset, Finset.mem_univ, true_and]
    tauto
  have hEcount : E.card = P.path₁.length + P.path₂.length + 4 * P.cycleCount := by
    rw [hEeq, Finset.card_union_of_disjoint hPU, Finset.card_union_of_disjoint hP12, hUcard,
      hS1, hS2]
  have hodd₁ : P.path₁.length % 2 = 1 := by omega
  have hodd₂ : P.path₂.length % 2 = 1 := by omega
  exact ⟨Nat.odd_iff.mpr hodd₁, Nat.odd_iff.mpr hodd₂⟩

end MECD
