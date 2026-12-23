module

public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Common
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-! P23: the four-step circulant and
its two spanning factors `C_n(1,3)`, `C_n(2,4)`, as simple graphs on `ZMod n`. The adjacency facts
are pure Mathlib `SimpleGraph` circulant facts; the ecd statements live on `Graph.ofSimpleGraph`. -/

namespace MECD.CirculantFourSteps

open SimpleGraph

variable {n : Nat}

abbrev circulantFourSteps : SimpleGraph (ZMod n) :=
  SimpleGraph.circulantGraph ({(1 : ZMod n), 2, 3, 4} : Set (ZMod n))

abbrev circulantOddSteps : SimpleGraph (ZMod n) :=
  SimpleGraph.circulantGraph ({(1 : ZMod n), 3} : Set (ZMod n))

abbrev circulantEvenSteps : SimpleGraph (ZMod n) :=
  SimpleGraph.circulantGraph ({(2 : ZMod n), 4} : Set (ZMod n))

abbrev twoStep12 : SimpleGraph (ZMod n) :=
  SimpleGraph.circulantGraph ({(1 : ZMod n), 2} : Set (ZMod n))

private def oddIntegerSteps : Finset ℤ := {1, 3, -1, -3}

private def evenIntegerSteps : Finset ℤ := {2, 4, -2, -4}

private def oddResidueSteps : Finset (ZMod n) :=
  oddIntegerSteps.image (fun a : ℤ => (a : ZMod n))

private def evenResidueSteps : Finset (ZMod n) :=
  evenIntegerSteps.image (fun a : ℤ => (a : ZMod n))

private theorem zmod_small_intCast_injective
    (hn : 8 < n) {a b : ℤ}
    (ha : -4 ≤ a ∧ a ≤ 4) (hb : -4 ≤ b ∧ b ≤ 4)
    (h : (a : ZMod n) = b) : a = b := by
  have hmod : a ≡ b [ZMOD (n : ℤ)] :=
    (ZMod.intCast_eq_intCast_iff a b n).mp h
  obtain ⟨q, hq⟩ := Int.modEq_iff_add_fac.mp hmod
  have hnpos : (0 : ℤ) < n := by omega
  by_cases hq0 : q = 0
  · simp [hq0] at hq
    omega
  · by_cases hqpos : 0 < q
    · have hlarge : (n : ℤ) ≤ n * q := by
        have hq' : 1 ≤ q := by omega
        nlinarith [mul_nonneg hnpos.le (show (0 : ℤ) ≤ q - 1 by omega)]
      omega

    · have hqneg : q ≤ -1 := by omega
      have hsmall : n * q ≤ -(n : ℤ) := by
        nlinarith [mul_nonneg hnpos.le (show (0 : ℤ) ≤ -q - 1 by omega)]
      omega

private theorem oddStep_adj_iff (u v : ZMod n) :
    (circulantOddSteps (n := n)).Adj u v ↔
      u ≠ v ∧ u - v ∈ oddResidueSteps (n := n) := by
  have hbase : (circulantOddSteps (n := n)).Adj u v ↔
      u ≠ v ∧ ((u - v = 1 ∨ u - v = 3) ∨ v - u = 1 ∨ v - u = 3) := by
    simp [circulantOddSteps, SimpleGraph.circulantGraph,
      SimpleGraph.fromRel_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [hbase]
  constructor
  · rintro ⟨hne, hsteps⟩
    rcases hsteps with hA | hB
    · rcases hA with h1 | h3
      · exact ⟨hne, Finset.mem_image.mpr ⟨1, by simp [oddIntegerSteps], by simpa using h1.symm⟩⟩
      · exact ⟨hne, Finset.mem_image.mpr ⟨3, by simp [oddIntegerSteps], by simpa using h3.symm⟩⟩
    · rcases hB with h1 | h3
      · have h' : u - v = -1 := by calc
          u - v = -(v - u) := by abel
          _ = -1 := by rw [h1]
        exact ⟨hne, Finset.mem_image.mpr ⟨-1, by simp [oddIntegerSteps], by simpa using h'.symm⟩⟩
      · have h' : u - v = -3 := by calc
          u - v = -(v - u) := by abel
          _ = -3 := by rw [h3]
        exact ⟨hne, Finset.mem_image.mpr ⟨-3, by simp [oddIntegerSteps], by simpa using h'.symm⟩⟩
  · rintro ⟨hne, hmem⟩
    refine ⟨hne, ?_⟩
    rcases Finset.mem_image.mp hmem with ⟨a, ha, hval⟩
    simp only [oddIntegerSteps, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha | ha | ha | ha
    · subst a
      exact Or.inl (Or.inl (by simpa using hval.symm))
    · subst a
      exact Or.inl (Or.inr (by simpa using hval.symm))
    · subst a
      exact Or.inr (Or.inl (by calc
        v - u = -(u - v) := by abel
        _ = - ((-1 : ℤ) : ZMod n) := by rw [hval]
        _ = 1 := by norm_num))
    · subst a
      exact Or.inr (Or.inr (by calc
        v - u = -(u - v) := by abel
        _ = - ((-3 : ℤ) : ZMod n) := by rw [hval]
        _ = 3 := by norm_num))

private theorem evenStep_adj_iff (u v : ZMod n) :
    (circulantEvenSteps (n := n)).Adj u v ↔
      u ≠ v ∧ u - v ∈ evenResidueSteps (n := n) := by
  have hbase : (circulantEvenSteps (n := n)).Adj u v ↔
      u ≠ v ∧ ((u - v = 2 ∨ u - v = 4) ∨ v - u = 2 ∨ v - u = 4) := by
    simp [circulantEvenSteps, SimpleGraph.circulantGraph,
      SimpleGraph.fromRel_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [hbase]
  constructor
  · rintro ⟨hne, hsteps⟩
    rcases hsteps with hA | hB
    · rcases hA with h2 | h4
      · exact ⟨hne, Finset.mem_image.mpr ⟨2, by simp [evenIntegerSteps], by simpa using h2.symm⟩⟩
      · exact ⟨hne, Finset.mem_image.mpr ⟨4, by simp [evenIntegerSteps], by simpa using h4.symm⟩⟩
    · rcases hB with h2 | h4
      · have h' : u - v = -2 := by calc
          u - v = -(v - u) := by abel
          _ = -2 := by rw [h2]
        exact ⟨hne, Finset.mem_image.mpr ⟨-2, by simp [evenIntegerSteps], by simpa using h'.symm⟩⟩
      · have h' : u - v = -4 := by calc
          u - v = -(v - u) := by abel
          _ = -4 := by rw [h4]
        exact ⟨hne, Finset.mem_image.mpr ⟨-4, by simp [evenIntegerSteps], by simpa using h'.symm⟩⟩
  · rintro ⟨hne, hmem⟩
    refine ⟨hne, ?_⟩
    rcases Finset.mem_image.mp hmem with ⟨a, ha, hval⟩
    simp only [evenIntegerSteps, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha | ha | ha | ha
    · subst a
      exact Or.inl (Or.inl (by simpa using hval.symm))
    · subst a
      exact Or.inl (Or.inr (by simpa using hval.symm))
    · subst a
      exact Or.inr (Or.inl (by calc
        v - u = -(u - v) := by abel
        _ = - ((-2 : ℤ) : ZMod n) := by rw [hval]
        _ = 2 := by norm_num))
    · subst a
      exact Or.inr (Or.inr (by calc
        v - u = -(u - v) := by abel
        _ = - ((-4 : ℤ) : ZMod n) := by rw [hval]
        _ = 4 := by norm_num))

private theorem odd_even_residue_steps_disjoint (hn : 8 < n) :
    Disjoint (oddResidueSteps (n := n)) (evenResidueSteps (n := n)) := by
  rw [Finset.disjoint_left]
  intro z hA hB
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨b, hb, hEq⟩ := Finset.mem_image.mp hB
  have haBounds : -4 ≤ a ∧ a ≤ 4 := by
    simp only [oddIntegerSteps, Finset.mem_insert, Finset.mem_singleton] at ha
    omega
  have hbBounds : -4 ≤ b ∧ b ≤ 4 := by
    simp only [evenIntegerSteps, Finset.mem_insert, Finset.mem_singleton] at hb
    omega
  have hab := zmod_small_intCast_injective hn haBounds hbBounds hEq.symm
  simp only [oddIntegerSteps, Finset.mem_insert, Finset.mem_singleton] at ha
  simp only [evenIntegerSteps, Finset.mem_insert, Finset.mem_singleton] at hb
  omega

/-- The two actual spanning factors have no common edge when `n > 8`. -/
theorem circulantOdd_even_edgeDisjoint (hn : 8 < n) :
    Disjoint (circulantOddSteps (n := n)).edgeSet
      (circulantEvenSteps (n := n)).edgeSet := by
  rw [Set.disjoint_left]
  intro e heo hee
  induction e using Sym2.inductionOn with
  | _ u v =>
      simp only [SimpleGraph.mem_edgeSet] at heo hee
      obtain ⟨_, hodd⟩ := (oddStep_adj_iff u v).mp heo
      obtain ⟨_, heven⟩ := (evenStep_adj_iff u v).mp hee
      exact (Finset.disjoint_left.mp (odd_even_residue_steps_disjoint hn)) hodd heven

/-- Adjacency in the four-step graph partitions into the two stated native
circulant factors. -/
theorem circulantFourSteps_adj_iff (u v : ZMod n) :
    (circulantFourSteps (n := n)).Adj u v ↔
      (circulantOddSteps (n := n)).Adj u v ∨
        (circulantEvenSteps (n := n)).Adj u v := by
  simp [circulantFourSteps, circulantOddSteps, circulantEvenSteps,
    SimpleGraph.circulantGraph, SimpleGraph.fromRel_adj,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- The actual edge set is the union of the 1,3 and 2,4 factor edge sets. -/
theorem circulantFourSteps_edgeSet_eq_union :
    (circulantFourSteps (n := n)).edgeSet =
      (circulantOddSteps (n := n)).edgeSet ∪
        (circulantEvenSteps (n := n)).edgeSet := by
  ext e
  induction e using Sym2.inductionOn with
  | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, Set.mem_union]
      exact circulantFourSteps_adj_iff u v

/-- Multiplication by two modulo an odd order is an isomorphism from the
native (1,2)-circulant to the actual (2,4)-factor. -/
noncomputable def twoStep12ScaleIso (hodd : Odd n) :
    twoStep12 (n := n) ≃g circulantEvenSteps (n := n) := by
  classical
  let hcop : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hodd
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime 2 hcop
  refine
    { toEquiv := u.mulLeft
      map_rel_iff' := ?_ }
  intro x y
  have hu : (u : ZMod n) = (2 : ZMod n) := by
    simp [u]
  have hsource : (twoStep12 (n := n)).Adj x y ↔
      x ≠ y ∧ (x - y = 1 ∨ x - y = 2 ∨ y - x = 1 ∨ y - x = 2) := by
    simp [twoStep12, SimpleGraph.circulantGraph,
      SimpleGraph.fromRel_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have htarget : (circulantEvenSteps (n := n)).Adj (u * x) (u * y) ↔
      x ≠ y ∧ ((u * x - u * y = 2 ∨ u * x - u * y = 4) ∨
        (u * y - u * x = 2 ∨ u * y - u * x = 4)) := by
    simp [circulantEvenSteps, SimpleGraph.circulantGraph,
      SimpleGraph.fromRel_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  apply Iff.symm
  change (twoStep12 (n := n)).Adj x y ↔
    (circulantEvenSteps (n := n)).Adj (u * x) (u * y)
  rw [hsource, htarget]
  constructor
  · rintro ⟨hne, hsteps⟩
    rcases hsteps with h | h | h | h
    · exact ⟨hne, Or.inl (Or.inl (by
        calc
        u * x - u * y = u * (x - y) := by ring
        _ = u * 1 := by rw [h]
        _ = 2 := by rw [hu]; norm_num))⟩
    · exact ⟨hne, Or.inl (Or.inr (by
        calc
        u * x - u * y = u * (x - y) := by ring
        _ = u * 2 := by rw [h]
        _ = 4 := by rw [hu]; norm_num))⟩
    · exact ⟨hne, Or.inr (Or.inl (by
        calc
        u * y - u * x = u * (y - x) := by ring
        _ = u * 1 := by rw [h]
        _ = 2 := by rw [hu]; norm_num))⟩
    · exact ⟨hne, Or.inr (Or.inr (by
        calc
        u * y - u * x = u * (y - x) := by ring
        _ = u * 2 := by rw [h]
        _ = 4 := by rw [hu]; norm_num))⟩
  · rintro ⟨hne, hsteps⟩
    rcases hsteps with hxy | hyx
    · rcases hxy with h | h
      · have hcancel : x - y = 1 := u.mulLeft.injective (by
          calc
        u * (x - y) = u * x - u * y := by ring
        _ = 2 := h
        _ = u * 1 := by rw [hu]; norm_num)
        exact ⟨hne, Or.inl hcancel⟩
      · have hcancel : x - y = 2 := u.mulLeft.injective (by
          calc
        u * (x - y) = u * x - u * y := by ring
        _ = 4 := h
        _ = u * 2 := by rw [hu]; norm_num)
        exact ⟨hne, Or.inr (Or.inl hcancel)⟩
    · rcases hyx with h | h
      · have hcancel : y - x = 1 := u.mulLeft.injective (by
          calc
        u * (y - x) = u * y - u * x := by ring
        _ = 2 := h
        _ = u * 1 := by rw [hu]; norm_num)
        exact ⟨hne, Or.inr (Or.inr (Or.inl hcancel))⟩
      · have hcancel : y - x = 2 := u.mulLeft.injective (by
          calc
        u * (y - x) = u * y - u * x := by ring
        _ = 4 := h
        _ = u * 2 := by rw [hu]; norm_num)
        exact ⟨hne, Or.inr (Or.inr (Or.inr hcancel))⟩

end MECD.CirculantFourSteps
