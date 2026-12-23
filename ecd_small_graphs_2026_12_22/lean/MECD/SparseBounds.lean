module

public import MECD.Core
public import MECD.ConflictCounting
public import MECD.SharedLemmas.SharedLemmasE3
public import MECD.SharedLemmas.SharedLemmasE2
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Connected sparse conflict bounds (paper P06, `lem:degree-sum-bound`)

For a connected loopless multigraph `G` on at least two vertices with an ecd of index `k`:
`k (k - 1) <= S(G) <= (Delta/2)(|E| - |V|)`, where `S(G) = sum_v (d_v/2)(d_v/2 - 1)`.
The degree bound `d_v >= 2` at every vertex comes from connectivity and evenness of the
degrees; the lower bound is the conflict counting of `MECD.ConflictCounting`.
-/

namespace MECD

open Graph
open scoped Classical

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Connectivity with at least two vertices gives every vertex an incident edge. -/
theorem degree_pos_of_connected (D : Graph.EvenCycleDecomposition G) (hconn : G.toSimpleGraph.Connected)
    (horder : 2 ≤ Set.ncard V(G)) {x : α} (hx : x ∈ V(G)) : 1 ≤ G.degree x := by
  have hE := EvenCycleDecomposition.edgeSet_finite D
  have : G.Loopless := ⟨fun e y h => D.loopless h⟩
  obtain ⟨a, b, ha, hb, hab⟩ :=
    (Set.one_lt_ncard_iff (Set.finite_of_ncard_ne_zero (by omega))).mp
      (by omega : 1 < Set.ncard V(G))
  obtain ⟨w, hw, hwx⟩ : ∃ w ∈ V(G), w ≠ x := by
    by_cases hax : a = x
    · exact ⟨b, hb, fun h => hab (hax.trans h.symm)⟩
    · exact ⟨a, ha, fun h => hax h⟩
  have hr : G.toSimpleGraph.Reachable ⟨x, hx⟩ ⟨w, hw⟩ := hconn.preconnected _ _
  obtain ⟨p⟩ := (Graph.Walk.nonempty_iff_reachable hx hw).mpr hr
  obtain ⟨e, he⟩ := Walk.exists_inc_of_ne p (fun h => hwx h.symm)
  rw [degree_eq_sum_inc_ite hE x]
  have hmem : e ∈ hE.toFinset := (Set.Finite.mem_toFinset hE).mpr he.edge_mem
  calc 1 = (if G.Inc e x then 1 else 0) := by rw [ite_eq_left he]
    _ ≤ ∑ f ∈ hE.toFinset, if G.Inc f x then 1 else 0 :=
      Finset.single_le_sum (f := fun f => if G.Inc f x then 1 else 0)
        (fun _ _ => Nat.zero_le _) hmem

/-- Connected, `|V| >= 2`, and an ecd: every vertex has degree at least two. -/
theorem two_le_degree_of_connected (D : Graph.EvenCycleDecomposition G) (hconn : G.toSimpleGraph.Connected)
    (horder : 2 ≤ Set.ncard V(G)) {x : α} (hx : x ∈ V(G)) : 2 ≤ G.degree x := by
  have hpos := degree_pos_of_connected D hconn horder hx
  have heven := EvenCycleDecomposition.degree_eq_sum D x
  rw [degree_eq_two_mul_cyclesThrough D x] at hpos ⊢
  omega

/-- Colouring of the conflict graph from an actual `k`-palette colouring of the cycles. -/
theorem colorable_conflictGraph_of_colouring (D : Graph.EvenCycleDecomposition G) (k : ℕ)
    (c : Fin D.count → Fin k)
    (hc : ∀ i j : Fin D.count, i ≠ j → c i = c j →
      Disjoint (D.cycles i).vertexSupport (D.cycles j).vertexSupport) :
    (conflictGraph D).Colorable k :=
  ⟨SimpleGraph.Coloring.mk c (fun {i j} hadj heq => hadj.2 (hc i j hadj.1 heq))⟩

/-- A proper colouring of the conflict graph is a palette colouring of the cycles. -/
theorem hasKECD_of_conflictColoring (D : Graph.EvenCycleDecomposition G) (m : ℕ)
    (col : (conflictGraph D).Coloring (Fin m)) : Graph.HasKECD G m := by
  refine ⟨D, ⇑col, ?_⟩
  intro i j hne heq
  by_contra hnd
  exact (col.valid (show (conflictGraph D).Adj i j from ⟨hne, hnd⟩)) heq

/-- Paper P06: connected, `|V| >= 2`, finite vertex set, degrees bounded by `Δ`. -/
theorem sparse_conflict_counting_and_sparse_upper_of_connected {k : ℕ}
    (hidx : Graph.IsECDIndex G k) (hconn : G.toSimpleGraph.Connected) (horder : 2 ≤ Set.ncard V(G))
    (hV : V(G).Finite) (Δ : ℕ) (hΔ : ∀ x ∈ V(G), G.degree x ≤ Δ) :
    k * (k - 1) ≤ sparseStatistic G ∧
      sparseStatistic G ≤ (Δ / 2) * (Set.ncard E(G) - Set.ncard V(G)) := by
  obtain ⟨hk, hmin⟩ := hidx
  obtain ⟨D, c, hc⟩ := hk
  have hE := EvenCycleDecomposition.edgeSet_finite D
  have : G.Loopless := ⟨fun e y h => D.loopless h⟩
  -- lower bound: conflict counting
  have hcolor : (conflictGraph D).Colorable k := colorable_conflictGraph_of_colouring D k c hc
  have hminC : ∀ m, (conflictGraph D).Colorable m → k ≤ m := by
    intro m hm
    obtain ⟨col⟩ := hm
    exact hmin m (hasKECD_of_conflictColoring D m col)
  have hlower := sparse_conflict_counting D k hcolor hminC
  -- upper bound: sum over vertices of degree
  have hdeg2 : ∀ x ∈ V(G), 2 ≤ G.degree x := fun x hx =>
    two_le_degree_of_connected D hconn horder hx
  have hhalf : ∀ x, G.degree x = 2 * (G.degree x / 2) := by
    intro x
    have := degree_eq_two_mul_cyclesThrough D x
    omega
  have hhandshake := sum_degree_eq_two_mul_ncard hV hE
  have hsumHalf : ∑ x ∈ hV.toFinset, G.degree x / 2 = Set.ncard E(G) := by
    have h2 : ∑ x ∈ hV.toFinset, 2 * (G.degree x / 2) = 2 * Set.ncard E(G) := by
      rw [← hhandshake]
      apply Finset.sum_congr rfl
      intro x _
      exact (hhalf x).symm
    rw [← Finset.mul_sum] at h2
    omega
  have hsumOne : ∑ x ∈ hV.toFinset, (G.degree x / 2 - 1) + Set.ncard V(G) =
      Set.ncard E(G) := by
    have hterm : ∀ x ∈ hV.toFinset, (G.degree x / 2 - 1) + 1 = G.degree x / 2 := by
      intro x hx
      have hxV : x ∈ V(G) := (Set.Finite.mem_toFinset hV).mp hx
      have := hdeg2 x hxV
      omega
    have hcard : Set.ncard V(G) = hV.toFinset.card := Set.ncard_eq_toFinset_card V(G) hV
    have hsplit : ∑ x ∈ hV.toFinset, ((G.degree x / 2 - 1) + 1) =
        ∑ x ∈ hV.toFinset, (G.degree x / 2 - 1) + hV.toFinset.card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hcard, ← hsplit, Finset.sum_congr rfl hterm, hsumHalf]
  have hsupp : Function.support (fun x : α => (G.degree x / 2) * (G.degree x / 2 - 1)) ⊆
      ↑hV.toFinset := by
    intro x hx
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    by_contra hnot
    apply hx
    simp only [EvenCycleDecomposition.degree_eq_zero_of_not_mem D hnot]
    simp
  have hS : sparseStatistic G =
      ∑ x ∈ hV.toFinset, (G.degree x / 2) * (G.degree x / 2 - 1) := by
    unfold sparseStatistic
    exact finsum_eq_sum_of_support_subset _ hsupp
  refine ⟨hlower, ?_⟩
  rw [hS, ← hsumOne]
  rw [Nat.add_sub_cancel]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  have hxV : x ∈ V(G) := (Set.Finite.mem_toFinset hV).mp hx
  have hle : G.degree x / 2 ≤ Δ / 2 := Nat.div_le_div_right (hΔ x hxV)
  exact Nat.mul_le_mul_right _ hle

end MECD
