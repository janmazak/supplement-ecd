module

public import MECD.Core
public import MECD.BoundsArithmetic
public import MECD.ConflictCounting
public import MECD.SparseBounds
public import MECD.TwoRegularOneCycle
public import MECD.CriticalLengthBounds
public import MECD.SharedLemmas.SharedLemmasE1a
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Semifield

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Numerical upper bounds on the ecd index (paper P07, P08, P09)

Loopless multigraphs: parallel edges allowed, no loops; a cycle of an ecd may be a digon.

* P07 (proof of `thm:conflict-ecd-bound`): for `Delta >= 4`, `evenGirth * k <= |E|` and
  `parityEdgeCost k Delta = 2 k ceil((k-1)/(Delta-2)) <= |E|`. `Graph.evenGirth` (E1a) is the
  least length of an even elementary cycle, digons included.
* P08 (`thm:conflict-ecd-bound`): for `Delta >= 4` the index is bounded by the square-root bound,
  by `|E| / evenGirth` and by `b(G) = parityPaletteBound Delta |E|`. The case `Delta = 2`
  (connected, `|V| >= 2`) gives index one.
* P09 (4-regular case of `thm:conflict-ecd-bound`): a 4-regular loopless multigraph with finite
  vertex set and an ecd of index `k` has `k ceil((k-1)/2) <= |V|`.

Bounds come from the critical conflict core `J` (`ConflictCounting.exists_critical_conflict_core_bound`)
and the edge-disjointness of the cycles of one decomposition (`MECD.length_mul_card_subset_le_edge_card`).
Degrees are the shared `Graph.degree`; `Set.ncard` is used for `|E|` and `|V|`.
-/

namespace MECD

open Graph
open scoped Classical

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- `Δ` is the maximum degree of `G`: every vertex has degree at most `Δ`, and some vertex
attains it. -/
def IsMaxDegree (G : Graph α β) (Δ : ℕ) : Prop :=
  (∀ x ∈ V(G), G.degree x ≤ Δ) ∧ ∃ x ∈ V(G), G.degree x = Δ

/-- The real floor of the quadratic bound is the integer-square-root expression. -/
private theorem natFloor_quadratic_sqrt_eq (S : ℕ) :
    ⌊(1 + Real.sqrt (1 + 4 * (S : ℝ))) / 2⌋₊ = (1 + Nat.sqrt (1 + 4 * S)) / 2 := by
  have hx : 0 ≤ Real.sqrt (1 + 4 * (S : ℝ)) := Real.sqrt_nonneg _
  have h' : ⌊(Real.sqrt (1 + 4 * (S : ℝ)) + 1) / 2⌋₊ =
      (1 + Nat.sqrt (1 + 4 * S)) / 2 := by
    calc
    ⌊(Real.sqrt (1 + 4 * (S : ℝ)) + 1) / (2 : ℝ)⌋₊ =
        ⌊Real.sqrt (1 + 4 * (S : ℝ)) + 1⌋₊ / 2 :=
      Nat.floor_div_natCast _ _
    _ = (1 + Nat.sqrt (1 + 4 * S)) / 2 := by
      have hadd : ⌊Real.sqrt (1 + 4 * (S : ℝ)) + 1⌋₊ =
          ⌊Real.sqrt (1 + 4 * (S : ℝ))⌋₊ + 1 := by
        simpa using Nat.floor_add_natCast hx 1
      have hsqrt : ⌊Real.sqrt (1 + 4 * (S : ℝ))⌋₊ = Nat.sqrt (1 + 4 * S) := by
        have harg : (1 + 4 * (S : ℝ)) = ((1 + 4 * S : ℕ) : ℝ) := by
          push_cast
          ring
        rw [harg]
        exact Real.nat_floor_real_sqrt_eq_nat_sqrt
      rw [hadd, hsqrt]
      omega
  calc
    ⌊(1 + Real.sqrt (1 + 4 * (S : ℝ))) / 2⌋₊ =
        ⌊(Real.sqrt (1 + 4 * (S : ℝ)) + 1) / 2⌋₊ := by
      congr 1
      ring
    _ = _ := h'

/-- The number of departure vertices of a walk is its length. -/
theorem length_tails_eq {x y : α} (p : G.Walk x y) : p.tails.length = p.length := by
  induction p with
  | nil u => simp [Graph.Walk.tails, Graph.Walk.length]
  | @cons a b c e h p ih => simp [Graph.Walk.tails, Graph.Walk.length, ih]

/-- An elementary cycle has as many vertices as edges. -/
theorem cycleVertexFinset_card (D : Graph.EvenCycleDecomposition G) (i : Fin D.count) :
    (cycleVertexFinset D i).card = (D.cycles i).walk.length := by
  unfold cycleVertexFinset
  rw [List.toFinset_card_of_nodup (D.cycles i).simple, length_tails_eq]

/-- An even integer is `2 m`. -/
theorem even_as_two_mul {n : ℕ} (h : Even n) : ∃ m : ℕ, n = 2 * m := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r, by omega⟩

/-- Under an ecd every degree is even. -/
theorem even_degree_of_decomposition (D : Graph.EvenCycleDecomposition G) (v : α) :
    Even (G.degree v) := by
  have h2 := degree_eq_two_mul_cyclesThrough D v
  exact ⟨(cyclesThrough D v).card, by omega⟩

/-- An ecd of index `k` is realised by a decomposition whose conflict graph has chromatic
number exactly `k`: it is `k`-colourable, and no smaller palette works. -/
theorem exists_minimal_decomposition {k : ℕ} (hk : Graph.IsECDIndex G k) :
    ∃ D : Graph.EvenCycleDecomposition G, (conflictGraph D).Colorable k ∧
      ∀ m, (conflictGraph D).Colorable m → k ≤ m := by
  obtain ⟨hk1, hmin⟩ := hk
  obtain ⟨D, c, hc⟩ := hk1
  refine ⟨D, colorable_conflictGraph_of_colouring D k c hc, ?_⟩
  intro m hm
  obtain ⟨col⟩ := hm
  exact hmin m (hasKECD_of_conflictColoring D m col)

/-- Per-cycle parity bound (paper, proof of P07). If the critical core of `J` gives
`k - 1 <= d_J(C) <= sum_{v in C} (d_v/2 - 1)` for a cycle `C` of `J`, and all degrees are at most
`Delta >= 4`, then `2 ceil((k-1)/(Delta-2)) <= |E(C)|`. -/
theorem cycle_parity_bound {k Δ : ℕ} (D : Graph.EvenCycleDecomposition G)
    (hΔ : ∀ x ∈ V(G), G.degree x ≤ Δ) (h4 : 4 ≤ Δ) (J : Finset (Fin D.count))
    (i : Fin D.count)
    (hcrit : k - 1 ≤ (conflictNeighbors D i ∩ J).card)
    (hbound : (conflictNeighbors D i ∩ J).card ≤
      ∑ v ∈ cycleVertexFinset D i, (G.degree v / 2 - 1)) :
    2 * ((k - 1) ⌈/⌉ (Δ - 2)) ≤ (D.cycles i).walk.length := by
  have hlen := cycleVertexFinset_card D i
  refine twice_ceilDiv_le_of_even_length_of_mul_bound (a := k - 1) (d := Δ - 2)
    (length := (D.cycles i).walk.length) (by omega) (even_as_two_mul (D.even i)) ?_
  have hsum2 : 2 * ∑ v ∈ cycleVertexFinset D i, (G.degree v / 2 - 1) ≤
      ∑ _v ∈ cycleVertexFinset D i, (Δ - 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v hv
    have hvV : v ∈ V(G) :=
      (D.cycles i).vertexSupport_subset_vertexSet ((mem_cycleVertexFinset D i v).1 hv)
    exact twice_half_degree_sub_one_le (even_degree_of_decomposition D v) (hΔ v hvV) h4
  rw [Finset.sum_const, smul_eq_mul, hlen] at hsum2
  calc
    2 * (k - 1) ≤ 2 * ∑ v ∈ cycleVertexFinset D i, (G.degree v / 2 - 1) :=
      Nat.mul_le_mul_left 2 (hcrit.trans hbound)
    _ ≤ (D.cycles i).walk.length * (Δ - 2) := hsum2
    _ = (Δ - 2) * (D.cycles i).walk.length := Nat.mul_comm _ _

/-- The critical core `J` of an ecd of index `k` has at least `k` cycles. -/
theorem exists_core_of_isECDIndex {k : ℕ} (hk : Graph.IsECDIndex G k) :
    ∃ D : Graph.EvenCycleDecomposition G, ∃ J : Finset (Fin D.count), k ≤ J.card ∧
      ∀ i : {x // x ∈ (J : Set (Fin D.count))},
        k - 1 ≤ (conflictNeighbors D i.val ∩ J).card ∧
        (conflictNeighbors D i.val ∩ J).card ≤
          ∑ v ∈ cycleVertexFinset D i.val, (G.degree v / 2 - 1) := by
  obtain ⟨D, hcolor, hmin⟩ := exists_minimal_decomposition hk
  obtain ⟨J, hJ, hcrit⟩ := exists_critical_conflict_core_bound D k hcolor hmin
  exact ⟨D, J, hJ, hcrit⟩

/-- Even girth bound (paper P07, first inequality): `evenGirth * k <= |E(G)|`. -/
theorem evenGirth_mul_le_ncard {k : ℕ} (hk : Graph.IsECDIndex G k)
    (hg : ∃ n : ℕ, EvenCycleLengthOccurs G n) :
    evenGirth hg * k ≤ Set.ncard E(G) := by
  obtain ⟨D, J, hJ, _⟩ := exists_core_of_isECDIndex hk
  have hcard : Nat.card E(G) = Set.ncard E(G) := Nat.card_coe_set_eq _
  have hgirth : evenGirth hg * J.card ≤ Nat.card E(G) :=
    length_mul_card_subset_le_edge_card D J (evenGirth hg)
      (fun i _ => evenGirth_min hg (D.cycles i) (even_as_two_mul (D.even i)))
  calc
    evenGirth hg * k ≤ evenGirth hg * J.card := Nat.mul_le_mul_left _ hJ
    _ ≤ Nat.card E(G) := hgirth
    _ = Set.ncard E(G) := hcard

/-- Parity bound (paper P07, second inequality): `2 k ceil((k-1)/(Delta-2)) <= |E(G)|` when
all degrees are at most `Delta >= 4`. -/
theorem parityEdgeCost_le_ncard {k Δ : ℕ} (hk : Graph.IsECDIndex G k)
    (hΔ : ∀ x ∈ V(G), G.degree x ≤ Δ) (h4 : 4 ≤ Δ) :
    parityEdgeCost k Δ ≤ Set.ncard E(G) := by
  obtain ⟨D, J, hJ, hcrit⟩ := exists_core_of_isECDIndex hk
  have hcard : Nat.card E(G) = Set.ncard E(G) := Nat.card_coe_set_eq _
  have hpar : ∀ i ∈ J, 2 * ((k - 1) ⌈/⌉ (Δ - 2)) ≤ (D.cycles i).walk.length := by
    intro i hi
    have hc := hcrit ⟨i, Finset.mem_coe.mpr hi⟩
    exact cycle_parity_bound D hΔ h4 J i hc.1 hc.2
  have hparcard : (2 * ((k - 1) ⌈/⌉ (Δ - 2))) * J.card ≤ Nat.card E(G) :=
    length_mul_card_subset_le_edge_card D J _ hpar
  have hkey : parityEdgeCost k Δ = k * (2 * ((k - 1) ⌈/⌉ (Δ - 2))) := by
    unfold parityEdgeCost
    ring
  calc
    parityEdgeCost k Δ = k * (2 * ((k - 1) ⌈/⌉ (Δ - 2))) := hkey
    _ ≤ J.card * (2 * ((k - 1) ⌈/⌉ (Δ - 2))) := Nat.mul_le_mul_right _ hJ
    _ = (2 * ((k - 1) ⌈/⌉ (Δ - 2))) * J.card := Nat.mul_comm _ _
    _ ≤ Nat.card E(G) := hparcard
    _ = Set.ncard E(G) := hcard

/-- An ecd index and a vertex of degree at least two force an even cycle occurrence. -/
theorem exists_evenCycleLengthOccurs_of_isECDIndex {k : ℕ} (hk : Graph.IsECDIndex G k) {x : α}
    (hx : 2 ≤ G.degree x) : ∃ n : ℕ, EvenCycleLengthOccurs G n := by
  obtain ⟨D, _, _⟩ := hk.1
  have h2 := degree_eq_two_mul_cyclesThrough D x
  have hpos : 0 < (cyclesThrough D x).card := by omega
  obtain ⟨i, _⟩ := Finset.card_pos.mp hpos
  exact ⟨(D.cycles i).walk.length, D.cycles i, rfl, even_as_two_mul (D.even i)⟩

/-- Cycle-length inequalities in the proof of `thm:conflict-ecd-bound` (P07): for `Delta >= 4`
the even cycle occurrence exists, and
for every such witness `g_e * k <= |E|` and `2 k ceil((k-1)/(Delta-2)) <= |E|`. -/
theorem P07_cycle_length_bounds {k Δ : ℕ} (hk : Graph.IsECDIndex G k) (hΔ : IsMaxDegree G Δ)
    (h4 : 4 ≤ Δ) :
    (∃ n : ℕ, EvenCycleLengthOccurs G n) ∧
      ∀ hg : ∃ n : ℕ, EvenCycleLengthOccurs G n,
        evenGirth hg * k ≤ Set.ncard E(G) ∧ parityEdgeCost k Δ ≤ Set.ncard E(G) := by
  obtain ⟨x, _, hxd⟩ := hΔ.2
  refine ⟨exists_evenCycleLengthOccurs_of_isECDIndex hk (x := x) (by omega), fun hg => ⟨?_, ?_⟩⟩
  · exact evenGirth_mul_le_ncard hk hg
  · exact parityEdgeCost_le_ncard hk hΔ.1 h4

/-- Paper P08, `thm:conflict-ecd-bound`, case `Delta >= 4`: the three numerical bounds. -/
theorem P08_numerical_bounds {k Δ : ℕ} (hk : Graph.IsECDIndex G k) (hΔ : IsMaxDegree G Δ)
    (h4 : 4 ≤ Δ) :
    ∀ hg : ∃ n : ℕ, EvenCycleLengthOccurs G n,
      k ≤ ⌊(1 + Real.sqrt (1 + 4 * (sparseStatistic G : ℝ))) / 2⌋₊ ∧
        k ≤ Set.ncard E(G) / evenGirth hg ∧
        k ≤ parityPaletteBound Δ (Set.ncard E(G)) := by
  intro hg
  obtain ⟨D, hcolor, hmin⟩ := exists_minimal_decomposition hk
  have hsparse : k * (k - 1) ≤ sparseStatistic G :=
    sparse_conflict_counting D k hcolor hmin
  have hreal : k ≤ ⌊(1 + Real.sqrt (1 + 4 * (sparseStatistic G : ℝ))) / 2⌋₊ := by
    rw [natFloor_quadratic_sqrt_eq]
    exact quadratic_bound_to_nat_sqrt hsparse
  have hgirth := evenGirth_mul_le_ncard hk hg
  have hpar := parityEdgeCost_le_ncard hk hΔ.1 h4
  have hgpos := evenGirth_pos hg
  refine ⟨hreal, ?_, ?_⟩
  · exact (Nat.le_div_iff_mul_le hgpos).2 (by rw [Nat.mul_comm]; exact hgirth)
  · rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · simp [hk0]
    · exact (parityPaletteBound_spec h4 hkpos).2 hpar

/-- Paper P08, `thm:conflict-ecd-bound`, case `Delta = 2`: a connected multigraph on at least two
vertices with an ecd and maximum degree two has ecd index one. -/
theorem P08_two_regular_index_one {k : ℕ} (hk : Graph.IsECDIndex G k) (hconn : G.Connected)
    (horder : 2 ≤ Set.ncard V(G)) (hΔ : IsMaxDegree G 2) : k = 1 := by
  obtain ⟨hk1, hmin⟩ := hk
  obtain ⟨D, c, hc⟩ := hk1
  have hdeg2 : ∀ x ∈ V(G), G.degree x = 2 := fun x hx =>
    le_antisymm (hΔ.1 x hx) (two_le_degree_of_connected D hconn horder hx)
  have hnonempty : V(G).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Set.ncard_empty] at horder
    omega
  obtain ⟨x0, hx0⟩ := hnonempty
  have hcount : D.count = 1 := count_eq_one_of_two_regular hconn hdeg2 D hx0
  refine le_antisymm ?_ ?_
  · apply hmin 1
    refine ⟨D, fun _ => 0, ?_⟩
    intro i j hij _
    exact absurd (Fin.ext (by have := i.isLt; have := j.isLt; omega)) hij
  · by_contra hlt
    have hk0 : k = 0 := by omega
    subst hk0
    exact Fin.elim0 (c ⟨0, by omega⟩)

/-- The 4-regular case of `thm:conflict-ecd-bound` (P09): a 4-regular loopless multigraph with
a finite vertex set and an ecd of index `k` satisfies `k ceil((k-1)/2) <= |V|`. -/
theorem P09_four_regular_bound {k : ℕ} (hk : Graph.IsECDIndex G k) (hV : V(G).Finite)
    (hreg : ∀ v ∈ V(G), G.degree v = 4) :
    k * ((k - 1) ⌈/⌉ 2) ≤ Set.ncard V(G) := by
  obtain ⟨D, _, _⟩ := hk.1
  have : G.Loopless := ⟨fun _ _ h => D.loopless h⟩
  have hE : E(G).Finite := EvenCycleDecomposition.edgeSet_finite D
  have hhand := Graph.sum_degree_eq_two_mul_ncard hV hE
  have hsum4 : ∑ x ∈ hV.toFinset, G.degree x = 4 * Set.ncard V(G) := by
    have h4s : ∑ x ∈ hV.toFinset, G.degree x = ∑ _x ∈ hV.toFinset, 4 :=
      Finset.sum_congr rfl (fun x hx => hreg x ((Set.Finite.mem_toFinset hV).mp hx))
    rw [h4s, Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card V(G) hV, Nat.mul_comm]
  have hm : Set.ncard E(G) = 2 * Set.ncard V(G) := by omega
  have hpar := parityEdgeCost_le_ncard hk (Δ := 4) (fun x hx => (hreg x hx).le) le_rfl
  unfold parityEdgeCost at hpar
  rw [hm] at hpar
  exact four_regular_bound_from_parity_edge_bound hpar

end MECD
