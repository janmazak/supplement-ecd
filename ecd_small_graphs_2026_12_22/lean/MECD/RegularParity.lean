module

public import MECD.Core
public import MECD.RegularCounting
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.BigOperators.Ring.Nat
public import Mathlib.Algebra.Ring.Parity

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Palette classes of an even cycle decomposition

A palette class is the finite set of cycles of one
colour; its vertex support is the union of their vertex supports, stored as a finite set via the
departure list of each cycle (`List.toFinset` of `walk.tails`, which is nodup). Facts:

* cycles of one palette class are pairwise vertex-disjoint (`cyclesOfColor_supports_pairwise_disjoint`);
* in a `2 * r`-regular graph each palette class covers the whole vertex set
  (`vertexSupportOfColor_eq_vertexSet`);
* the vertex support of one palette class has even cardinality (`vertexSupportOfColor_card_even`);
* a `2 * r`-regular graph of odd order admits no `r`-ecd (`no_r_ecd_of_odd_order_regular`).
-/

namespace MECD

open Graph
open Classical

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- The cycles of one colour class. -/
noncomputable def cyclesOfColor {r : ℕ} (D : Graph.EvenCycleDecomposition G)
    (color : Fin D.count → Fin r) (a : Fin r) : Finset (Fin D.count) :=
  Finset.univ.filter (fun i => color i = a)

/-- The vertex support of one colour class, as a finite set of vertices. -/
noncomputable def vertexSupportOfColor [DecidableEq α] {r : ℕ} (D : Graph.EvenCycleDecomposition G)
    (color : Fin D.count → Fin r) (a : Fin r) : Finset α :=
  (cyclesOfColor D color a).biUnion (fun i => (D.cycles i).walk.tails.toFinset)

/-- OR01: membership in one palette class is exactly having that colour. -/
theorem mem_cyclesOfColor {r : ℕ} (D : Graph.EvenCycleDecomposition G)
    (color : Fin D.count → Fin r) (a : Fin r) (i : Fin D.count) :
    i ∈ cyclesOfColor D color a ↔ color i = a := by
  simp [cyclesOfColor]

/-- OR02: cycles of a common palette class have pairwise disjoint vertex supports, using only the
cross-cycle disjointness hypothesis (no cross-colour disjointness is required). -/
theorem cyclesOfColor_supports_pairwise_disjoint {r : ℕ} (D : Graph.EvenCycleDecomposition G)
    (color : Fin D.count → Fin r)
    (hdisj : ∀ i j : Fin D.count, i ≠ j → color i = color j →
      Disjoint (D.cycles i).vertexSupport (D.cycles j).vertexSupport)
    (a : Fin r) :
    (cyclesOfColor D color a : Set (Fin D.count)).PairwiseDisjoint
      (fun i => (D.cycles i).vertexSupport) := by
  intro i hi j hj hne
  have hci : color i = a := (mem_cyclesOfColor D color a i).mp (Finset.mem_coe.mp hi)
  have hcj : color j = a := (mem_cyclesOfColor D color a j).mp (Finset.mem_coe.mp hj)
  exact hdisj i j hne (hci.trans hcj.symm)

/-- OR03: when the graph is `2 * r`-regular on its vertex set, the vertex support of one palette
class is the whole (finite) vertex set, because the palette is a bijection at each vertex. -/
theorem vertexSupportOfColor_eq_vertexSet [DecidableEq α]
    {r : ℕ} (D : Graph.EvenCycleDecomposition G)
    (color : Fin D.count → Fin r)
    (hdisj : ∀ i j : Fin D.count, i ≠ j → color i = color j →
      Disjoint (D.cycles i).vertexSupport (D.cycles j).vertexSupport)
    (hV : V(G).Finite) (hreg : ∀ v ∈ V(G), G.degree v = 2 * r) (a : Fin r) :
    vertexSupportOfColor D color a = hV.toFinset := by
  ext v
  rw [Set.Finite.mem_toFinset]
  constructor
  · intro hv
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
    exact (D.cycles i).vertexSupport_subset_vertexSet
      ((D.cycles i).mem_vertexSupport_of_mem_tails (List.mem_toFinset.mp hvi))
  · intro hv
    have hbij := regular_ecd_palette_bijective_at_vertex D color hdisj hreg v hv
    obtain ⟨C, hC⟩ := hbij.2 a
    refine Finset.mem_biUnion.mpr ⟨C.1, (mem_cyclesOfColor D color a _).mpr hC, ?_⟩
    have hvC := (Finset.mem_filter.mp C.2).2
    rw [Graph.Walk.Cycle.vertexSupport_eq_tails, Set.mem_ofPred_eq] at hvC
    exact List.mem_toFinset.mpr hvC

/-- OR04: the vertex support of one palette class has even cardinality; it is a disjoint union of
even cycles. -/
theorem vertexSupportOfColor_card_even [DecidableEq α] {r : ℕ}
    (D : Graph.EvenCycleDecomposition G)
    (color : Fin D.count → Fin r)
    (hdisj : ∀ i j : Fin D.count, i ≠ j → color i = color j →
      Disjoint (D.cycles i).vertexSupport (D.cycles j).vertexSupport)
    (a : Fin r) :
    Even (vertexSupportOfColor D color a).card := by
  unfold vertexSupportOfColor
  have hpd : (cyclesOfColor D color a : Set (Fin D.count)).PairwiseDisjoint
      (fun i => (D.cycles i).walk.tails.toFinset) := by
    intro i hi j hj hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    have hci : color i = a := (mem_cyclesOfColor D color a i).mp (Finset.mem_coe.mp hi)
    have hcj : color j = a := (mem_cyclesOfColor D color a j).mp (Finset.mem_coe.mp hj)
    exact Set.disjoint_left.mp (hdisj i j hne (hci.trans hcj.symm))
      ((D.cycles i).mem_vertexSupport_of_mem_tails (List.mem_toFinset.mp hxi))
      ((D.cycles j).mem_vertexSupport_of_mem_tails (List.mem_toFinset.mp hxj))
  rw [Finset.card_biUnion hpd]
  refine Finset.even_sum _ fun i _ => ?_
  rw [List.toFinset_card_of_nodup (D.cycles i).simple, Graph.length_tails]
  exact D.even i

/-- OR05: a `2 * r`-regular graph whose vertex set has odd cardinality admits no `r`-ecd. -/
theorem no_r_ecd_of_odd_order_regular {r : ℕ} (hr : 0 < r) (hV : V(G).Finite)
    (hreg : ∀ v ∈ V(G), G.degree v = 2 * r) (hodd : Odd (Nat.card V(G))) :
    ¬ Graph.HasKECD G r := by
  rintro ⟨D, color, hdisj⟩
  have hsupp := vertexSupportOfColor_eq_vertexSet D color hdisj hV hreg ⟨0, hr⟩
  have heven := vertexSupportOfColor_card_even D color hdisj ⟨0, hr⟩
  rw [hsupp] at heven
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card V(G) hV] at hodd
  exact (Nat.not_even_iff_odd.mpr hodd) heven

end MECD
