module

public import MECD.CirculantRotationMerging
public import MECD.CirculantGenerators
public import MECD.RegularOddOrderECD
public import MECD.SharedLemmas.SharedLemmasE5fSimpleDegree

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Paired circulant generators (paper P25, `cor:paired-circulant-factors`, E5f)

Let `g : Fin r × Bool → ℕ` list the `2r` generators `j_1, …, j_{2r}` of a circulant of odd order `n`,
distinct, positive and at most `(n-1)/2` (`2 g p < n`). The pair `(i, false), (i, true)` forms factor
`i`, the circulant with generators `g (i, false), g (i, true)`. Every factor is a 4-regular spanning
circulant, and the ambient circulant `C_n(j_1, …, j_{2r})` is their edge-disjoint union (the
generators are distinct and the edge-owner is determined by the generator, `signedNatGenerator`).

If every factor has a 3-ecd with one colour class supported on at most six vertices, and
`n > 36 (r - 1)`, then the ecd index of the ambient circulant is `2r + 1`.

Statement form. The factor ecds are given through their local ecd colourings (paper P02), and the
support of a class is its set of incident vertices (`CirculantRotationMerging.colourSupport`). The
upper bound is `MECD.CirculantRotationMerging.circulant_rotation_merging` with `k_i = 3`; the lower
bound is the odd-order four-regular bound `MECD.ecdIndex_ge_halfDegree_add_one_of_odd_order_of_fourRegular`.
No new axiom is used.
-/

namespace MECD.PairedCirculant

open Graph MECD.RotationMerge MECD.CirculantRotationMerging
open scoped Classical

variable {n r : ℕ}

/-- The steps of the ambient circulant of the `2r` listed generators. -/
def pairedSteps (g : Fin r × Bool → ℕ) : Set (ZMod n) :=
  Set.range fun p : Fin r × Bool => (g p : ZMod n)

/-- The two steps of factor `i`. -/
def pairedFactorSteps (g : Fin r × Bool → ℕ) (i : Fin r) : Set (ZMod n) :=
  Set.range fun b : Bool => (g (i, b) : ZMod n)

theorem pairedFactorSteps_subset (g : Fin r × Bool → ℕ) (i : Fin r) :
    pairedFactorSteps (n := n) g i ⊆ pairedSteps (n := n) g := by
  rintro x ⟨b, rfl⟩
  exact ⟨(i, b), rfl⟩

theorem pairedFactor_adj_ambient (g : Fin r × Bool → ℕ) (i : Fin r) {a b : ZMod n}
    (h : (SimpleGraph.circulantGraph (pairedFactorSteps (n := n) g i)).Adj a b) :
    (SimpleGraph.circulantGraph (pairedSteps (n := n) g)).Adj a b := by
  simp only [SimpleGraph.circulantGraph, SimpleGraph.fromRel_adj] at h ⊢
  rcases h with ⟨hne, h | h⟩
  · exact ⟨hne, Or.inl (pairedFactorSteps_subset g i h)⟩
  · exact ⟨hne, Or.inr (pairedFactorSteps_subset g i h)⟩

/-- An edge of factor `i` has difference `± g (i, b)`. -/
theorem pairedFactor_adj_signed (g : Fin r × Bool → ℕ) (i : Fin r) {a b : ZMod n}
    (h : (SimpleGraph.circulantGraph (pairedFactorSteps (n := n) g i)).Adj a b) :
    ∃ (b' s : Bool), a - b = signedNatGenerator (n := n) g ((i, b'), s) := by
  simp only [SimpleGraph.circulantGraph, SimpleGraph.fromRel_adj] at h
  rcases h with ⟨_, ⟨b', hb'⟩ | ⟨b', hb'⟩⟩
  · refine ⟨b', false, ?_⟩
    simpa [signedNatGenerator] using hb'.symm
  · refine ⟨b', true, ?_⟩
    have hb'' : ((g (i, b') : ℕ) : ZMod n) = b - a := hb'
    calc
      a - b = -(b - a) := by abel
      _ = -((g (i, b') : ℕ) : ZMod n) := by rw [hb'']
      _ = signedNatGenerator (n := n) g ((i, b'), true) := by simp [signedNatGenerator]

/-- An edge of the ambient circulant lies in some factor. -/
theorem pairedAmbient_adj_factor (g : Fin r × Bool → ℕ) {a b : ZMod n}
    (h : (SimpleGraph.circulantGraph (pairedSteps (n := n) g)).Adj a b) :
    ∃ i : Fin r, (SimpleGraph.circulantGraph (pairedFactorSteps (n := n) g i)).Adj a b := by
  simp only [SimpleGraph.circulantGraph, SimpleGraph.fromRel_adj] at h
  rcases h with ⟨hne, ⟨p, hp⟩ | ⟨p, hp⟩⟩
  · refine ⟨p.1, ?_⟩
    simp only [SimpleGraph.circulantGraph, SimpleGraph.fromRel_adj]
    exact ⟨hne, Or.inl ⟨p.2, hp⟩⟩
  · refine ⟨p.1, ?_⟩
    simp only [SimpleGraph.circulantGraph, SimpleGraph.fromRel_adj]
    exact ⟨hne, Or.inr ⟨p.2, hp⟩⟩

/-- Distinct factors share no edge. -/
theorem pairedFactor_adj_disjoint (g : Fin r × Bool → ℕ) (hinj : Function.Injective g)
    (hpos : ∀ p, 0 < g p) (hhalf : ∀ p, 2 * g p < n) {i j : Fin r} (hij : i ≠ j) {a b : ZMod n}
    (hi : (SimpleGraph.circulantGraph (pairedFactorSteps (n := n) g i)).Adj a b) :
    ¬ (SimpleGraph.circulantGraph (pairedFactorSteps (n := n) g j)).Adj a b := by
  intro hj
  obtain ⟨bi, si, hsi⟩ := pairedFactor_adj_signed g i hi
  obtain ⟨bj, sj, hsj⟩ := pairedFactor_adj_signed g j hj
  have hpair : ((i, bi), si) = ((j, bj), sj) :=
    signedNatGenerator_injective g hinj hpos hhalf (hsi.symm.trans hsj)
  exact hij (congrArg (fun q : (Fin r × Bool) × Bool => q.1.1) hpair)

/-- Degree of the ambient circulant: twice the number of listed generators. -/
theorem pairedSteps_degree [NeZero n] (g : Fin r × Bool → ℕ) (hinj : Function.Injective g)
    (hpos : ∀ p, 0 < g p) (hhalf : ∀ p, 2 * g p < n) (v : ZMod n) :
    (Graph.ofSimpleGraph (SimpleGraph.circulantGraph (pairedSteps (n := n) g))).degree v =
      2 * Fintype.card (Fin r × Bool) := by
  rw [Graph.degree_ofSimpleGraph]
  have hdeg := circulant_natCast_generator_degree (I := Fin r × Bool) (n := n) g hinj hpos hhalf v
  unfold pairedSteps
  convert hdeg using 2

/-- P25, `cor:paired-circulant-factors`: the ecd index of the ambient circulant of paired generators
is `2r + 1`. -/
theorem ecdIndex_pairedCirculant (hr : 0 < r) (hodd : Odd n) [NeZero n]
    (g : Fin r × Bool → ℕ) (hinj : Function.Injective g) (hpos : ∀ p, 0 < g p)
    (hhalf : ∀ p, 2 * g p < n) (hn : 36 * (r - 1) < n)
    (hfac : ∀ i : Fin r, ∃ (f : Sym2 (ZMod n) → ℕ × Bool) (c : ℕ), c < 3 ∧
      LocalECDColoring (Graph.ofSimpleGraph (SimpleGraph.circulantGraph
        (pairedFactorSteps (n := n) g i))) 3 f ∧
      (colourSupport (Graph.ofSimpleGraph (SimpleGraph.circulantGraph
        (pairedFactorSteps (n := n) g i))) f c).card ≤ 6) :
    Graph.ecdIndex (Graph.ofSimpleGraph (SimpleGraph.circulantGraph (pairedSteps (n := n) g))) =
      2 * r + 1 := by
  choose f c hc hf hs using hfac
  -- the support sizes are at most six, so the rotation bound holds
  have hsum : ∀ i : Fin r, (∑ j ∈ (Finset.univ : Finset (Fin r)).filter (· < i),
      (colourSupport (Graph.ofSimpleGraph (SimpleGraph.circulantGraph
        (pairedFactorSteps (n := n) g j))) (f j) (c j)).card) ≤ 6 * (r - 1) := by
    intro i
    calc
      _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin r)).filter (· < i), 6 :=
        Finset.sum_le_sum fun j _ => hs j
      _ = 6 * ((Finset.univ : Finset (Fin r)).filter (· < i)).card := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ 6 * (r - 1) := by
        apply Nat.mul_le_mul_left
        have hsub : (Finset.univ : Finset (Fin r)).filter (· < i) ⊆ Finset.univ.erase i := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          exact ne_of_lt hj
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin] at this
        exact this
  have hbound : ∀ i : Fin r,
      (colourSupport (Graph.ofSimpleGraph (SimpleGraph.circulantGraph
        (pairedFactorSteps (n := n) g i))) (f i) (c i)).card *
      (∑ j ∈ (Finset.univ : Finset (Fin r)).filter (· < i),
        (colourSupport (Graph.ofSimpleGraph (SimpleGraph.circulantGraph
          (pairedFactorSteps (n := n) g j))) (f j) (c j)).card) < n := by
    intro i
    have h1 := hs i
    have h2 := hsum i
    calc
      _ ≤ 6 * (6 * (r - 1)) := Nat.mul_le_mul h1 h2
      _ = 36 * (r - 1) := by ring
      _ < n := hn
  have hmerge : Graph.HasKECD (Graph.ofSimpleGraph (SimpleGraph.circulantGraph
      (pairedSteps (n := n) g))) (1 + ∑ _i : Fin r, (3 - 1)) :=
    circulant_rotation_merging (pairedSteps (n := n) g) (pairedFactorSteps (n := n) g)
      (fun a b h => pairedAmbient_adj_factor g h)
      (fun i a b h => pairedFactor_adj_ambient g i h)
      (fun i j a b hij hi hj => pairedFactor_adj_disjoint g hinj hpos hhalf hij hi hj)
      (fun _ => 3) c f hf (fun i => by have := hc i; omega) hbound
  have hcount : 1 + ∑ _i : Fin r, (3 - 1) = 2 * r + 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  rw [hcount] at hmerge
  have hupper := Graph.ecdIndex_le_of_hasKECD hmerge
  have hreg : ∀ v : ZMod n,
      (Graph.ofSimpleGraph (SimpleGraph.circulantGraph (pairedSteps (n := n) g))).degree v =
        4 * r := by
    intro v
    rw [pairedSteps_degree g hinj hpos hhalf v, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    ring
  have hlower := MECD.ecdIndex_ge_halfDegree_add_one_of_odd_order_of_fourRegular hr (Set.toFinite _)
    (fun v _ => hreg v) (by simpa using hodd)
  rcases hlower with htop | hlow
  · have hle : (⊤ : ℕ∞) ≤ ((2 * r + 1 : ℕ) : ℕ∞) := htop ▸ hupper
    exact absurd (le_antisymm hle le_top).symm (ENat.natCast_ne_top _)
  · exact le_antisymm hupper hlow

end MECD.PairedCirculant
