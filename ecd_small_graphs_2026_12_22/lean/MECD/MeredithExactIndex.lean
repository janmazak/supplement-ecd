module

public import MECD.MeredithEulerianECD
public import MECD.MeredithColouring
public import MECD.ColoringCharacterization
public import MECD.Degree
public import Mathlib.Algebra.Group.Nat.Even

@[expose] public section

/-!
# The exact ecd index of Eulerian expansions (paper `thm:exact-expand-ecd`, P30, E5d)

For a finite connected loopless `2k`-regular multigraph `G` (`k ≥ 1`, nonempty) and an incidence labelling:

* if `|E(G)|` is odd, the expansion has no ecd at all (its edge count has the same parity);
* if `|E(G)|` is even and `G` is class 1 (`ClassOne G k`: a proper colouring with `2k` colours), the
  expansion has ecd index `k`;
* if `|E(G)|` is even and `G` is class 2, the expansion has ecd index `k + 1`.

Ingredients: P29 (`eulerian_expand_ecd`) for the upper bound, P26 (`exists_properColouring_expansion_iff`)
for class 1 transfer, P04 (`isECDIndex_iff_exists_properEdgeColouring`) for the index, and the degree
bound `maxDegree_le_two_mul_of_hasKECD` for the lower bound.
-/

namespace MECD

open MECD.Meredith

open Graph

open scoped Classical

universe u v

variable {α : Type u} {β : Type v}

/-- The multipole without terminals: its properness is the usual proper edge colouring. -/
theorem toMultipole_isProperColouring_iff {G : Graph α β} [G.Loopless] {κ : Type*} (c : β → κ) :
    G.toMultipole.IsProperColouring c ↔ ProperEdgeColoring G c := by
  constructor
  · intro h v e f he hf hne hc
    have hv : v ∈ G.toMultipole.internal := ⟨he.vertex_mem, Set.notMem_empty _⟩
    exact hne ((h v hv).2 e f he hf hc)
  · intro hp x hx
    refine ⟨fun e hl => Graph.not_isLoopAt G e x hl, fun e f he hf hc => ?_⟩
    by_contra hne
    exact hp x e f he hf hne hc

/-- Class 1 with `2k` colours, in the palette form and in the `Fin (2k)` form of the multipole
colourings used by P26. -/
theorem classOne_iff_fin {G : Graph α β} [G.Loopless] {k : ℕ} (hk : 0 < k) :
    (∃ c : β → ℕ, (∀ e ∈ E(G), c e < 2 * k) ∧ ProperEdgeColoring G c) ↔
      ∃ c : β → Fin (2 * k), G.toMultipole.IsProperColouring c := by
  constructor
  · rintro ⟨c, hc, hp⟩
    refine ⟨fun e => ⟨c e % (2 * k), Nat.mod_lt _ (by omega)⟩, ?_⟩
    rw [toMultipole_isProperColouring_iff]
    intro v e f he hf hne heq
    apply hp v e f he hf hne
    have hval := congrArg Fin.val heq
    have he' := mem_edgeSet_of_inc he
    have hf' := mem_edgeSet_of_inc hf
    simp only at hval
    rwa [Nat.mod_eq_of_lt (hc e he'), Nat.mod_eq_of_lt (hc f hf')] at hval
  · rintro ⟨c, hc⟩
    rw [toMultipole_isProperColouring_iff] at hc
    refine ⟨fun e => (c e : ℕ), fun e _ => (c e).isLt, ?_⟩
    intro v e f he hf hne heq
    exact hc v e f he hf hne (Fin.ext heq)

/-- Every ecd has an even number of edges. -/
theorem hasKECD_even_card {G : Graph α β} (hE : E(G).Finite) {l : ℕ}
    (h : Graph.HasKECD G l) : Even hE.toFinset.card := by
  obtain ⟨D, -, -⟩ := h
  have hfin : hE.toFinset = (Finset.univ : Finset (Fin D.count)).biUnion
      (fun i => (D.cycles i).walk.edges.toFinset) := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
      Set.Finite.mem_toFinset]
    exact D.covers e
  have hlen : ∀ i : Fin D.count, (D.cycles i).walk.edges.toFinset.card = (D.cycles i).walk.length :=
    fun i => by
      rw [List.toFinset_card_of_nodup (Graph.EvenCycleDecomposition.edge_list_nodup D i),
        Graph.Walk.length_eq_edges_length]
  rw [hfin, Finset.card_biUnion]
  · apply Finset.sum_induction _ Even (fun a b ha hb => ha.add hb) ⟨0, rfl⟩
    intro i _
    rw [hlen i]
    exact D.even i
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro e he1 he2
    simp only [List.mem_toFinset] at he1 he2
    exact hij (D.unique he1 he2)

/-- Cross edges of the expansion: `inl e` is an edge exactly when `e` is an edge of `G`. -/
theorem mem_expansion_inl {G : Graph α β} {k : ℕ} (π : IncidenceLabelling G (2 * k))
    (e : β) : (Sum.inl e : ExpEdge α β (2 * k)) ∈ E(expansion G π) ↔ e ∈ E(G) := by
  constructor
  · intro hf
    obtain ⟨x, y, hl⟩ := exists_isLink_of_mem_edgeSet hf
    obtain ⟨p, q, hpq, _⟩ := hl
    exact hpq.edge_mem
  · intro he
    obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet he
    have hx : x ∈ V(G) := hxy.left_mem
    have hy : y ∈ V(G) := hxy.right_mem
    have hi : (lab π hx ((π ⟨x, hx⟩).symm ⟨e, hxy.inc_left⟩)).1 = e := by
      show ((π ⟨x, hx⟩) ((π ⟨x, hx⟩).symm ⟨e, hxy.inc_left⟩)).1 = e
      rw [Equiv.apply_symm_apply]
    have hj : (lab π hy ((π ⟨y, hy⟩).symm ⟨e, hxy.inc_right⟩)).1 = e := by
      show ((π ⟨y, hy⟩) ((π ⟨y, hy⟩).symm ⟨e, hxy.inc_right⟩)).1 = e
      rw [Equiv.apply_symm_apply]
    exact (expansion.isLink_incidenceVertex_incidenceVertex_iff (Sum.inl e) x y _ _).2
      ⟨e, rfl, hxy, hx, hy, hi, hj⟩ |>.edge_mem

/-- Gadget edges of the expansion: `inr (a, i, j)` is an edge exactly when `a ∈ V(G)`. -/
theorem mem_expansion_inr {G : Graph α β} {k : ℕ} (π : IncidenceLabelling G (2 * k)) {a : α}
    (i : Fin (2 * k)) (j : Fin (2 * k - 1)) :
    (Sum.inr (a, i, j) : ExpEdge α β (2 * k)) ∈ E(expansion G π) ↔ a ∈ V(G) := by
  constructor
  · intro hf
    obtain ⟨x, y, hl⟩ := exists_isLink_of_mem_edgeSet hf
    obtain ⟨ha, _⟩ := hl
    exact ha
  · intro ha
    exact (show (expansion G π).IsLink (Sum.inr (a, i, j)) (incidenceVertex a i) (auxiliary a j) from
      ⟨ha, Or.inl ⟨rfl, rfl⟩⟩).edge_mem

/-- The expansion has the edges of `G` and `|V(G)| · 2k(2k-1)` gadget edges, so its edge count has the
parity of `|E(G)|`. -/
theorem card_expansion_parity {G : Graph α β} (hV : V(G).Finite) (hE : E(G).Finite)
    {k : ℕ} (π : IncidenceLabelling G (2 * k)) (hEH : E(expansion G π).Finite) :
    Even hEH.toFinset.card ↔ Even hE.toFinset.card := by
  let A : Finset (ExpEdge α β (2 * k)) := hE.toFinset.map ⟨Sum.inl, Sum.inl_injective⟩
  let B : Finset (ExpEdge α β (2 * k)) := (hV.toFinset ×ˢ
      ((Finset.univ : Finset (Fin (2 * k))) ×ˢ (Finset.univ : Finset (Fin (2 * k - 1))))).map
      ⟨Sum.inr, Sum.inr_injective⟩
  have hmemA : ∀ e : β, (Sum.inl e : ExpEdge α β (2 * k)) ∈ A ∪ B ↔ e ∈ E(G) := by
    intro e
    simp [A, B]
  have hmemB : ∀ (a : α) (i : Fin (2 * k)) (j : Fin (2 * k - 1)),
      (Sum.inr (a, i, j) : ExpEdge α β (2 * k)) ∈ A ∪ B ↔ a ∈ V(G) := by
    intro a i j
    simp [A, B]
  have hset : hEH.toFinset = A ∪ B := by
    ext f
    rw [Set.Finite.mem_toFinset]
    rcases f with e | ⟨a, i, j⟩
    · rw [hmemA, mem_expansion_inl π]
    · rw [hmemB, mem_expansion_inr π]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro f hfA hfB
    obtain ⟨e, _, rfl⟩ := Finset.mem_map.1 hfA
    obtain ⟨p, _, hp⟩ := Finset.mem_map.1 hfB
    simp at hp
  have hBeven : Even B.card := by
    have hcard : B.card = hV.toFinset.card * (2 * k * (2 * k - 1)) := by
      simp only [B, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rw [hcard]
    exact Even.mul_left (Nat.even_mul.2 (Or.inl (even_two_mul k))) _
  rw [hset, Finset.card_union_of_disjoint hdisj, Nat.even_add]
  simp only [A, Finset.card_map]
  simp [hBeven]

/-- **Paper `thm:exact-expand-ecd` (P30), multigraph scope.** For a finite connected loopless
`2k`-regular multigraph `G` with `k ≥ 1` and nonempty vertex set and any incidence labelling:
the expansion has no ecd if `|E(G)|` is odd; if `|E(G)|` is even, its ecd index is `k` when `G` is
class 1 (`2k` colours suffice) and `k + 1` when `G` is class 2. -/
theorem exact_expand_ecd {G : Graph α β} [G.Loopless] (hV : V(G).Finite) (hE : E(G).Finite)
    (hconn : G.Connected) (hne : V(G).Nonempty) {k : ℕ} (hk : 0 < k)
    (hreg : ∀ v ∈ V(G), G.degree v = 2 * k) (π : IncidenceLabelling G (2 * k)) :
    (¬ Even hE.toFinset.card → Graph.ecdIndex (expansion G π) = ⊤) ∧
    (Even hE.toFinset.card →
      ((∃ c : β → ℕ, (∀ e ∈ E(G), c e < 2 * k) ∧ ProperEdgeColoring G c) →
        Graph.ecdIndex (expansion G π) = (k : ℕ∞)) ∧
      (¬ (∃ c : β → ℕ, (∀ e ∈ E(G), c e < 2 * k) ∧ ProperEdgeColoring G c) →
        Graph.ecdIndex (expansion G π) = ((k + 1 : ℕ) : ℕ∞))) := by
  have hEH : E(expansion G π).Finite := expansion_edge_finite hV hE
  have hVH : V(expansion G π).Nonempty := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨Sum.inl (a, ⟨0, by omega⟩), ha⟩
  have hregH : ∀ v ∈ V(expansion G π), (expansion G π).degree v = 2 * k :=
    fun v hv => expansion.degree_eq (π := π) (by omega) hv
  have hmin : ∀ l, Graph.HasKECD (expansion G π) l → k ≤ l := by
    intro l hl
    have h1 := maxDegree_le_two_mul_of_hasKECD hl
    obtain ⟨x, hx⟩ := hVH
    have h2 : ((expansion G π).degree x : ℕ∞) ≤ maxDegree (expansion G π) :=
      degree_le_maxDegree hx
    rw [hregH x hx] at h2
    have h3 : ((2 * k : ℕ) : ℕ∞) ≤ ((2 * l : ℕ) : ℕ∞) := h2.trans h1
    have h4 : 2 * k ≤ 2 * l := by exact_mod_cast h3
    omega
  have : NeZero (2 * k) := ⟨by omega⟩
  have hcls : (∃ c : β → ℕ, (∀ e ∈ E(G), c e < 2 * k) ∧ ProperEdgeColoring G c) ↔
      (∃ c : ExpEdge α β (2 * k) → ℕ, (∀ e ∈ E(expansion G π), c e < 2 * k) ∧
        ProperEdgeColoring (expansion G π) c) := by
    rw [classOne_iff_fin hk (G := G), classOne_iff_fin hk (G := expansion G π)]
    exact exists_properColouring_expansion_iff π
  have hpar := card_expansion_parity hV hE π hEH
  have hP04 := isECDIndex_iff_exists_properEdgeColouring hEH hVH hregH
  refine ⟨fun hodd => ?_, fun hev => ⟨fun hcl => ?_, fun hncl => ?_⟩⟩
  · have hno : ∀ l, ¬ Graph.HasKECD (expansion G π) l := fun l hl =>
      hodd (hpar.1 (hasKECD_even_card hEH hl))
    refine top_le_iff.1 ?_
    unfold Graph.ecdIndex
    exact le_iInf₂ fun l hl => absurd hl (hno l)
  · have hI : Graph.IsECDIndex (expansion G π) k := hP04.2 (hcls.1 hcl)
    exact Graph.ecdIndex_eq_of_isECDIndex hI
  · apply le_antisymm
    · exact Graph.ecdIndex_le_of_hasKECD
        (eulerian_expand_ecd hE hconn hk hreg hev π)
    · apply Graph.le_ecdIndex
      intro l hl
      have hkl := hmin l hl
      by_contra hlt
      have hlk : l = k := by omega
      have hI : Graph.IsECDIndex (expansion G π) k :=
        ⟨by rw [hlk] at hl; exact hl, fun l' hl' => hmin l' hl'⟩
      exact hncl (hcls.2 (hP04.1 hI))

end MECD
