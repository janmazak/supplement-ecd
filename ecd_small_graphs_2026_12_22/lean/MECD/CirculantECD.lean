module

public import MECD.External.Stong
public import MECD.EdgeParity
public import MECD.RegularOddOrderECD
public import MECD.CirculantGenerators
public import MECD.ColoringCharacterization
public import MECD.SharedLemmas.SharedLemmasE5fSimpleDegree
public import MECD.CirculantStrips
public import MECD.CirculantStrips13
public import MECD.CirculantFourStepsIndex
public import MECD.CompleteGraphIndex
public import MECD.CirculantTwoHamiltonian

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Circulant and complete-graph ecd results on the shared multigraph (E5e/E5i, paper P18–P21, P23, P24)

A circulant `C_n(S)` is the simple graph `SimpleGraph.circulantGraph S` on `ZMod n`, represented on the
shared framework as `Graph.ofSimpleGraph (SimpleGraph.circulantGraph S)`. The paper's circulants and
complete graphs are simple by definition (Section 6 of the paper), so simplicity is part of the
representation (`Graph.ofSimpleGraph` is simple), and the statements keep the paper's hypotheses.

Every upper bound is proved on the shared graph (E5i): the strip colourings of `C_n(1,2)`, `C_n(1,3)`
(`MECD.CirculantStrips`, `MECD.CirculantStrips13`), the four-step factors and the rotation merge
(`MECD.CirculantFourStepsIndex`), the complete-graph palette (`MECD.CompleteGraphIndex`), and the
two-Hamiltonian local colouring (`MECD.CirculantTwoHamiltonian`). The approved external inputs enter only
through the derived theorems `MECD.External.stong_cyclicCirculant_edgeColoring` and
`MECD.External.Alspach` (P18/P19 even order, P24). The P23 small orders use the stored witness table
`MECD.Computational.hasKECD_five_circulantFourSteps_oddOrder_small`, checked by `decide` (no axiom). Lower bounds are the shared odd-order theorems of
`MECD.RegularOddOrderECD` and `MECD.OddOrderIndex`, and the edge-count parity of `MECD.EdgeParity`.
No new axiom is introduced.
-/

open Graph

namespace MECD.CirculantECD

/-- P18, even order (`prop:circulant-parity`): a connected simple `4r`-regular circulant of
even order has ecd index `2r`. -/
theorem circulant_fourRegular_even_isECDIndex (n r : ℕ) [NeZero n] (heven : Even n) (_hr : 1 ≤ r)
    (S : Finset (ZMod n))
    (hconn : (Graph.ofSimpleGraph (SimpleGraph.circulantGraph (S : Set (ZMod n)))).Connected)
    (hreg : ∀ v, (Graph.ofSimpleGraph (SimpleGraph.circulantGraph (S : Set (ZMod n)))).degree v = 4 * r) :
    Graph.IsECDIndex (Graph.ofSimpleGraph (SimpleGraph.circulantGraph (S : Set (ZMod n)))) (2 * r) := by
  obtain ⟨c, hcb, hcp⟩ :=
    MECD.External.stong_cyclicCirculant_edgeColoring n (4 * r) heven S hconn hreg
  exact (MECD.isECDIndex_iff_exists_properEdgeColouring (k := 2 * r) (Set.toFinite _)
    ⟨0, Set.mem_univ _⟩ (fun v _ => by rw [hreg v]; ring)).mpr
    ⟨c, fun e he => by have := hcb e he; omega, hcp⟩

/-- P18, odd order (`prop:circulant-parity`): a simple `4r`-regular circulant of odd
order has ecd index `⊤` or at least `2r + 1`. -/
theorem circulant_fourRegular_odd_index (n r : ℕ) [NeZero n] (hodd : Odd n) (hr : 1 ≤ r)
    (S : Finset (ZMod n))
    (hreg : ∀ v, (Graph.ofSimpleGraph (SimpleGraph.circulantGraph (S : Set (ZMod n)))).degree v = 4 * r) :
    Graph.ecdIndex (Graph.ofSimpleGraph (SimpleGraph.circulantGraph (S : Set (ZMod n)))) = ⊤ ∨
      ((2 * r + 1 : ℕ) : ℕ∞) ≤
        Graph.ecdIndex (Graph.ofSimpleGraph (SimpleGraph.circulantGraph (S : Set (ZMod n)))) :=
  MECD.ecdIndex_ge_halfDegree_add_one_of_odd_order_of_fourRegular (by omega) (Set.toFinite _)
    (fun v _ => hreg v) (by simpa using hodd)

/-- P19, even order (`prop:circulant-parity`): a connected simple `(4r+2)`-regular circulant of
even order has ecd index `2r + 1`. -/
theorem circulant_fourPlusTwoRegular_even_isECDIndex (n r : ℕ) [NeZero n] (heven : Even n)
    (S : Finset (ZMod n))
    (hconn : (Graph.ofSimpleGraph (SimpleGraph.circulantGraph (S : Set (ZMod n)))).Connected)
    (hreg : ∀ v, (Graph.ofSimpleGraph (SimpleGraph.circulantGraph (S : Set (ZMod n)))).degree v =
      4 * r + 2) :
    Graph.IsECDIndex (Graph.ofSimpleGraph (SimpleGraph.circulantGraph (S : Set (ZMod n))))
      (2 * r + 1) := by
  obtain ⟨c, hcb, hcp⟩ :=
    MECD.External.stong_cyclicCirculant_edgeColoring n (4 * r + 2) heven S hconn hreg
  exact (MECD.isECDIndex_iff_exists_properEdgeColouring (k := 2 * r + 1) (Set.toFinite _)
    ⟨0, Set.mem_univ _⟩ (fun v _ => by rw [hreg v]; ring)).mpr
    ⟨c, fun e he => by have := hcb e he; omega, hcp⟩

/-- P19, odd order (`prop:circulant-parity`): a simple `(4r+2)`-regular circulant of
odd order has no ecd. Every ecd has an even number of edges, while the edge count is `n (2r+1)`. -/
theorem circulant_fourPlusTwoRegular_odd_noECD (n r : ℕ) [NeZero n] (hodd : Odd n)
    (S : Finset (ZMod n))
    (hreg : ∀ v, (Graph.ofSimpleGraph (SimpleGraph.circulantGraph (S : Set (ZMod n)))).degree v =
      4 * r + 2) (k : ℕ) :
    ¬ Graph.HasKECD (Graph.ofSimpleGraph (SimpleGraph.circulantGraph (S : Set (ZMod n)))) k := by
  classical
  set H := SimpleGraph.circulantGraph (S : Set (ZMod n)) with hH
  have hdeg : ∀ v, H.degree v = 4 * r + 2 := fun v =>
    (Graph.degree_ofSimpleGraph H v).symm.trans (hreg v)
  have hsum : ∑ v : ZMod n, H.degree v = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
  rw [Finset.sum_congr rfl (fun v _ => hdeg v), Finset.sum_const, Finset.card_univ, ZMod.card,
    smul_eq_mul] at hsum
  have h2 : 2 * H.edgeFinset.card = 2 * (n * (2 * r + 1)) := by
    rw [← hsum]
    ring
  have hcard : H.edgeFinset.card = n * (2 * r + 1) := Nat.eq_of_mul_eq_mul_left (by norm_num) h2
  have hedge : Nat.card E(Graph.ofSimpleGraph H) = n * (2 * r + 1) := by
    rw [← hcard, SimpleGraph.edgeFinset_card]
    exact @Nat.card_eq_fintype_card _ H.fintypeEdgeSet
  exact (MECD.no_ecd_of_odd_edge_card (G := Graph.ofSimpleGraph H)
    (by rw [hedge]; exact hodd.mul (odd_two_mul_add_one r))).2 k

/-- P20 (`thm:circulant-two-hamiltonian-cycles`): for a simple 4-regular circulant `C_n(a,b)` of odd
order with `a`, `b` invertible and `p ≡ b a⁻¹`, `q ≡ a b⁻¹` of equal parity, the ecd index is `3`. -/
theorem circulant_two_hamiltonian_isECDIndex {n : ℕ} [NeZero n] (a b : ZMod n) (haUnit : IsUnit a)
    (hbUnit : IsUnit b) (hn : Odd n)
    (hregular : ∀ v, (Graph.ofSimpleGraph (SimpleGraph.circulantGraph ({a, b} : Set (ZMod n)))).degree v = 4)
    (hpar : (b * a⁻¹).val % 2 = (a * b⁻¹).val % 2) :
    Graph.IsECDIndex (Graph.ofSimpleGraph (SimpleGraph.circulantGraph ({a, b} : Set (ZMod n)))) 3 := by
  exact MECD.CirculantTwoHamiltonian.two_hamiltonian_isECDIndex a b haUnit hbUnit hn
    (fun v => (Graph.degree_ofSimpleGraph _ v).symm.trans (hregular v)) hpar

/-- P20, moreover clause (`thm:circulant-two-hamiltonian-cycles`): under the same hypotheses, the
shared graph of `C_n(a, b)` has a 3-class local ecd colouring one of whose classes (class `2`) consists
exactly of the four edges of the 4-cycle `(0, a, a+b, b)`. -/
theorem circulant_two_hamiltonian_square_class (a b : ZMod n) [NeZero n] (haUnit : IsUnit a)
    (hbUnit : IsUnit b) (hn : Odd n)
    (hregular : ∀ v, (Graph.ofSimpleGraph (SimpleGraph.circulantGraph ({a, b} : Set (ZMod n)))).degree v = 4)
    (hpar : (b * a⁻¹).val % 2 = (a * b⁻¹).val % 2) :
    ∃ f : Sym2 (ZMod n) → ℕ × Bool,
      MECD.LocalECDColoring (Graph.ofSimpleGraph (SimpleGraph.circulantGraph ({a, b} : Set (ZMod n)))) 3 f ∧
      ∀ e ∈ (SimpleGraph.circulantGraph ({a, b} : Set (ZMod n))).edgeSet,
        ((f e).1 = 2 ↔
          e ∈ ({s(0, a), s(a, a + b), s(a + b, b), s(b, 0)} : Finset (Sym2 (ZMod n)))) :=
  MECD.CirculantTwoHamiltonian.two_hamiltonian_square_class a b haUnit hbUnit hn
    (fun v => (Graph.degree_ofSimpleGraph _ v).symm.trans (hregular v)) hpar

/-- P21 (`theorem:circulant_1_2`, first family): `C_n(1,2)` for odd `n ≥ 7` has ecd index `3`. -/
theorem circulant_12_isECDIndex (n : ℕ) [NeZero n] (hn : 7 ≤ n) (hodd : Odd n) :
    Graph.IsECDIndex (Graph.ofSimpleGraph (SimpleGraph.circulantGraph ({1, 2} : Set (ZMod n)))) 3 :=
  MECD.CirculantStrips.isECDIndex_circ12 hn hodd

/-- P21 (`theorem:circulant_1_2`, second family): `C_n(1,3)` for odd `n ≥ 7` has ecd index `3`. -/
theorem circulant_13_isECDIndex (n : ℕ) [NeZero n] (hn : 7 ≤ n) (hodd : Odd n) :
    Graph.IsECDIndex (Graph.ofSimpleGraph (SimpleGraph.circulantGraph ({1, 3} : Set (ZMod n)))) 3 :=
  MECD.CirculantStrips13.isECDIndex_circ13 hn hodd

/-- P23 (`theorem:circulant_1_2_3_4`), odd order `n ≥ 9`: `C_n(1,2,3,4)` has ecd index `5`. -/
theorem circulant_1234_isECDIndex (n : ℕ) [NeZero n] (hn : 9 ≤ n) (hodd : Odd n) :
    Graph.IsECDIndex (Graph.ofSimpleGraph (SimpleGraph.circulantGraph ({1, 2, 3, 4} : Set (ZMod n))))
      5 :=
  MECD.CirculantFourStepsIndex.isECDIndex_circFourSteps_odd_ge_nine hn hodd

/-- P24 (`thm:complete_index`): `K_{4n+1}` has ecd index `2n + 1` for `n ≥ 2`. -/
theorem complete_isECDIndex (n : ℕ) (hn : 2 ≤ n) :
    Graph.IsECDIndex (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin (4 * n + 1)))) (2 * n + 1) :=
  Graph.isECDIndex_of_ecdIndex_eq (MECD.CompleteGraphIndex.completeGraph_hasKECD n hn)
    (MECD.CompleteGraphIndex.ecdIndex_completeGraph_four_mul_add_one n hn)

end MECD.CirculantECD
