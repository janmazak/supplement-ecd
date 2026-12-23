module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Tactic.Common
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# Petersen pair data for the P32 seeds

The 15 edge pairs of the Petersen incidence graph on `Fin 10` (outer cycle `0..4`, inner pentagram `5..9`,
spokes `(j, 5 + j)`), indexed by `Fin 15`: indices `0..4` are the outer edges, `5..9` the inner edges and
`10..14` the spokes. The same edge lists as `MECD.petersenOuterEdges`, `petersenInnerEdges` and
`petersenSpokeEdges` in `MECD/PetersenWeightedCuts.lean`.

The classification of perfect matchings is proved by encoding the ten vertex constraints as a Boolean
formula on the fifteen membership bits, and checking all `2^15` bit patterns by a kernel-evaluated
Boolean function (`checkAll`, no instance search over the bits).
-/

namespace MECD.Seeds

/-- The two Petersen vertices of each of the 15 pair indices. -/
def pairEnds : Fin 15 → Fin 10 × Fin 10 :=
  ![(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 7), (6, 8), (7, 9), (8, 5), (9, 6),
    (0, 5), (1, 6), (2, 7), (3, 8), (4, 9)]

/-- A set of pair indices is a perfect matching of the Petersen incidence graph: every Petersen vertex
lies in exactly one of its pairs. -/
def IsPM (M : Finset (Fin 15)) : Prop :=
  ∀ v : Fin 10, (M.filter fun p => (pairEnds p).1 = v ∨ (pairEnds p).2 = v).card = 1

/-- Perfect matchings are decidable (unfolds to a finite conjunction). -/
instance (M : Finset (Fin 15)) : Decidable (IsPM M) := by
  unfold IsPM
  infer_instance

/-- The perfect matching made of the five spokes `10..14`. -/
def pmSpokes : Finset (Fin 15) := {10, 11, 12, 13, 14}

/-- Perfect matching with one spoke (pair `10`). -/
def pm0 : Finset (Fin 15) := {1, 3, 6, 7, 10}

/-- Perfect matching with one spoke (pair `11`). -/
def pm1 : Finset (Fin 15) := {2, 4, 7, 8, 11}

/-- Perfect matching with one spoke (pair `12`). -/
def pm2 : Finset (Fin 15) := {0, 3, 8, 9, 12}

/-- Perfect matching with one spoke (pair `13`). -/
def pm3 : Finset (Fin 15) := {1, 4, 5, 9, 13}

/-- Perfect matching with one spoke (pair `14`). -/
def pm4 : Finset (Fin 15) := {0, 2, 5, 6, 14}

/-- The six perfect matchings of the Petersen incidence graph. -/
def six : List (Finset (Fin 15)) := [pmSpokes, pm0, pm1, pm2, pm3, pm4]

/-- Exactly one of three Boolean values is `true`. -/
def ex1 (x y z : Bool) : Bool :=
  (x && !y && !z) || (!x && y && !z) || (!x && !y && z)

/-- The ten vertex constraints of a perfect matching, on the fifteen pair bits `b0 … b14`
(each vertex is incident to three pairs). -/
def formula (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 : Bool) : Bool :=
  ex1 b0 b4 b10 && ex1 b0 b1 b11 && ex1 b1 b2 b12 && ex1 b2 b3 b13 && ex1 b3 b4 b14 &&
    ex1 b5 b8 b10 && ex1 b6 b9 b11 && ex1 b5 b7 b12 && ex1 b6 b8 b13 && ex1 b7 b9 b14

/-- The six matchings as bit patterns: entry `k` is the membership bit of pair `k`. -/
def patterns : List (List Bool) := [
[false, false, false, false, false, false, false, false, false, false, true, true, true, true, true],
    [false, true, false, true, false, false, true, true, false, false, true, false, false, false, false],
    [false, false, true, false, true, false, false, true, true, false, false, true, false, false, false],
    [true, false, false, true, false, false, false, false, true, true, false, false, true, false, false],
    [false, true, false, false, true, true, false, false, false, true, false, false, false, true, false],
    [true, false, true, false, false, true, true, false, false, false, false, false, false, false, true]]

/-- Kernel-evaluated check over all `2^15` bit patterns: each pattern satisfying `formula` is one of
the six bit patterns. -/
def checkAll : Bool :=
  [false, true].all fun b0 => [false, true].all fun b1 => [false, true].all fun b2 => [false, true].all fun b3 => [false, true].all fun b4 => [false, true].all fun b5 => [false, true].all fun b6 => [false, true].all fun b7 => [false, true].all fun b8 => [false, true].all fun b9 => [false, true].all fun b10 => [false, true].all fun b11 => [false, true].all fun b12 => [false, true].all fun b13 => [false, true].all fun b14 =>
    !formula b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 || decide ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14] ∈ patterns)

/-- The Boolean check `checkAll` holds. -/
theorem checkAll_eq : checkAll = true := by
  decide +kernel

/-- Membership bit patterns of perfect matchings: a pattern satisfying `formula` is one of the six. -/
theorem formula_classify (b0 : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool) (b4 : Bool) (b5 : Bool) (b6 : Bool) (b7 : Bool) (b8 : Bool) (b9 : Bool) (b10 : Bool) (b11 : Bool) (b12 : Bool) (b13 : Bool) (b14 : Bool) (hf : formula b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 = true) :
    [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14] ∈ patterns := by
  have key := checkAll_eq
  unfold checkAll at key
  simp only [List.all_eq_true] at key
  have h := key b0 (by cases b0 <;> simp) b1 (by cases b1 <;> simp) b2 (by cases b2 <;> simp)
    b3 (by cases b3 <;> simp) b4 (by cases b4 <;> simp) b5 (by cases b5 <;> simp)
    b6 (by cases b6 <;> simp) b7 (by cases b7 <;> simp) b8 (by cases b8 <;> simp)
    b9 (by cases b9 <;> simp) b10 (by cases b10 <;> simp) b11 (by cases b11 <;> simp)
    b12 (by cases b12 <;> simp) b13 (by cases b13 <;> simp) b14 (by cases b14 <;> simp)
  simpa [hf] using h

/-- Cardinality of a filter by a predicate that is true exactly on three distinct points. -/
theorem card_filter_triple (M : Finset (Fin 15)) (a b c : Fin 15) (P : Fin 15 → Prop)
    [DecidablePred P] (hP : ∀ p, P p ↔ p ∈ ({a, b, c} : Finset (Fin 15)))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (M.filter P).card =
      (if a ∈ M then 1 else 0) + (if b ∈ M then 1 else 0) + (if c ∈ M then 1 else 0) := by
  have h : M.filter P = ({a, b, c} : Finset (Fin 15)).filter (fun p => p ∈ M) := by
    ext p
    simp only [Finset.mem_filter, hP]
    tauto
  rw [h]
  by_cases ha : a ∈ M <;> by_cases hb : b ∈ M <;> by_cases hc : c ∈ M <;>
    simp [ha, hb, hc, Finset.filter_insert, Finset.filter_singleton, hab, hac, hbc]

/-- A vertex whose three incident pairs `a, b, c` carry exactly one matched pair gives `ex1` on the
three membership bits. -/
theorem vertex_ex1 (M : Finset (Fin 15)) (a b c : Fin 15) (P : Fin 15 → Prop) [DecidablePred P]
    (hP : ∀ p, P p ↔ p ∈ ({a, b, c} : Finset (Fin 15)))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h : (M.filter P).card = 1) :
    ex1 (decide (a ∈ M)) (decide (b ∈ M)) (decide (c ∈ M)) = true := by
  rw [card_filter_triple M a b c P hP hab hac hbc] at h
  by_cases ha : a ∈ M <;> by_cases hb : b ∈ M <;> by_cases hc : c ∈ M <;> simp_all [ex1]

/-- A perfect matching satisfies the Boolean vertex formula on its membership bits. -/
theorem formula_of_isPM (M : Finset (Fin 15)) (hM : IsPM M) :
    formula (decide (0 ∈ M)) (decide (1 ∈ M)) (decide (2 ∈ M)) (decide (3 ∈ M))
      (decide (4 ∈ M)) (decide (5 ∈ M)) (decide (6 ∈ M)) (decide (7 ∈ M))
      (decide (8 ∈ M)) (decide (9 ∈ M)) (decide (10 ∈ M)) (decide (11 ∈ M))
      (decide (12 ∈ M)) (decide (13 ∈ M)) (decide (14 ∈ M)) = true := by
  have h0 := vertex_ex1 M 0 4 10 _ (by decide) (by decide) (by decide) (by decide) (hM 0)
  have h1 := vertex_ex1 M 0 1 11 _ (by decide) (by decide) (by decide) (by decide) (hM 1)
  have h2 := vertex_ex1 M 1 2 12 _ (by decide) (by decide) (by decide) (by decide) (hM 2)
  have h3 := vertex_ex1 M 2 3 13 _ (by decide) (by decide) (by decide) (by decide) (hM 3)
  have h4 := vertex_ex1 M 3 4 14 _ (by decide) (by decide) (by decide) (by decide) (hM 4)
  have h5 := vertex_ex1 M 5 8 10 _ (by decide) (by decide) (by decide) (by decide) (hM 5)
  have h6 := vertex_ex1 M 6 9 11 _ (by decide) (by decide) (by decide) (by decide) (hM 6)
  have h7 := vertex_ex1 M 5 7 12 _ (by decide) (by decide) (by decide) (by decide) (hM 7)
  have h8 := vertex_ex1 M 6 8 13 _ (by decide) (by decide) (by decide) (by decide) (hM 8)
  have h9 := vertex_ex1 M 7 9 14 _ (by decide) (by decide) (by decide) (by decide) (hM 9)
  unfold formula
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  rfl

set_option maxRecDepth 10000 in
/-- Each of the six listed sets is a perfect matching. -/
theorem six_isPM : ∀ M ∈ six, IsPM M := by
  decide +kernel

/-- Every perfect matching of the Petersen incidence graph is one of the six listed sets. -/
theorem isPM_mem_six (M : Finset (Fin 15)) (hM : IsPM M) : M ∈ six := by
  have hf := formula_of_isPM M hM
  have hmem := formula_classify _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf
  clear hf hM
  simp only [patterns, List.mem_cons, List.mem_nil_iff, or_false, List.cons.injEq, and_true] at hmem
  rcases hmem with h | h | h | h | h | h
  · have hEq : M = pmSpokes := by
      ext p
      fin_cases p <;> simp_all [pmSpokes]
    rw [hEq]
    decide +kernel
  · have hEq : M = pm0 := by
      ext p
      fin_cases p <;> simp_all [pm0]
    rw [hEq]
    decide +kernel
  · have hEq : M = pm1 := by
      ext p
      fin_cases p <;> simp_all [pm1]
    rw [hEq]
    decide +kernel
  · have hEq : M = pm2 := by
      ext p
      fin_cases p <;> simp_all [pm2]
    rw [hEq]
    decide +kernel
  · have hEq : M = pm3 := by
      ext p
      fin_cases p <;> simp_all [pm3]
    rw [hEq]
    decide +kernel
  · have hEq : M = pm4 := by
      ext p
      fin_cases p <;> simp_all [pm4]
    rw [hEq]
    decide +kernel

/-- The two ends of each pair are distinct (the incidence vertex graph is loopless). -/
theorem pairEnds_fst_ne_snd (p : Fin 15) : (pairEnds p).1 ≠ (pairEnds p).2 := by
  revert p
  decide +kernel

/-- The list `six` has exactly six entries. -/
theorem six_length : six.length = 6 := rfl

/-- The list `six` has no duplicates. -/
theorem six_nodup : six.Nodup := by
  decide +kernel

end MECD.Seeds
