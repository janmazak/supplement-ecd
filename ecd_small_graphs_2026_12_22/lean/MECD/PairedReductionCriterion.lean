module

public import MECD.PairedReductionSwap
public import MECD.PairedReductionLocalParity
public import MECD.PairedReductionSameColour
public import MECD.PairedReductionDistinctColour
public import MECD.PairedReductionDegree

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# The paired-reduction criterion and index bounds (P17, `prop:paired-reduction`)

`G` is a loopless finite multigraph with the dangling
structure `D : FourPoleData G`. The paper's three paired reductions are
`G₁₂ = D.reduced (0,1) (2,3)`, `G₁₃ = D.reduced (0,2) (1,3)`, `G₁₄ = D.reduced (0,3) (1,2)`, and
`pairedMin D` is the minimum of these three indices.

* `exists_hasKECD_iff_reduced`: `G` has an ecd iff some paired reduction (over all ordered pairings) has one.
* `pairedMin_le_ecdIndex`: `q ≤ ecd(G)`.
* `ecdIndex_le_max_of_pairedMin`: `ecd(G) ≤ max {3, n}` whenever `q ≤ n`.

Every ordered pairing gives the index of one of the three reductions (`ecdIndex_mem_three`, pair swaps in
`PairedReductionSwap`), so the statements agree with the paper's three-graph minimum exactly.
The exact same-bound equivalence is proved by splitting on whether the two virtual edges
have the same colour class. The `k = 2` case uses a distinct-colour lift through the internal `K4`.
-/

namespace MECD

open Graph

universe u v

namespace FourPoleData

variable {α : Type u} {β : Type v} {G : Graph α β}
variable (D : FourPoleData G)

/-- The minimum ecd index of the three paired reductions `G₁₂, G₁₃, G₁₄`. -/
noncomputable def pairedMin : ℕ∞ :=
  min (Graph.ecdIndex (D.reduced (0, 1) (2, 3)))
    (min (Graph.ecdIndex (D.reduced (0, 2) (1, 3))) (Graph.ecdIndex (D.reduced (0, 3) (1, 2))))

theorem pairedMin_le_of_isPairing (hE : E(G).Finite) {p q : Fin 4 × Fin 4}
    (hp : IsPairing p q) : D.pairedMin ≤ Graph.ecdIndex (D.reduced p q) := by
  unfold pairedMin
  rcases D.ecdIndex_mem_three hE hp with h | h | h
  · rw [h]
    exact min_le_left _ _
  · rw [h]
    exact (min_le_right _ _).trans (min_le_left _ _)
  · rw [h]
    exact (min_le_right _ _).trans (min_le_right _ _)

/-- A `k`-ecd of `G` transfers to some paired reduction, and a `k`-ecd of any paired reduction lifts
to `G` for `k ≥ 2`. This is the palette-preserving endpoint of `prop:paired-reduction`. -/
theorem hasKECD_iff_exists_reduced_same_bound [G.Loopless] (hE : E(G).Finite)
    {k : ℕ} (hk : 2 ≤ k) :
    Graph.HasKECD G k ↔
      ∃ p q : Fin 4 × Fin 4, IsPairing p q ∧ Graph.HasKECD (D.reduced p q) k := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := (hasKECD_iff_exists_localECDColouring hE).mp h
    obtain ⟨p, q, hp, h1, h2⟩ := fourPole_local_pairing D hf
    exact ⟨p, q, hp, D.hasKECD_reduced_of_localColouring hE hp hf h1 h2⟩
  · rintro ⟨p, q, hp, h⟩
    have hloop : (D.reduced p q).Loopless := loopless_of_hasKECD h
    have hvp : D.v p.1 ≠ D.v p.2 := by
      intro heq
      exact hloop.not_isLoopAt (Sum.inr false) (D.v p.1)
        ((D.reduced_isLink_inr_false (p := p) (q := q)).mpr (Or.inl ⟨rfl, heq⟩))
    have hvq : D.v q.1 ≠ D.v q.2 := by
      intro heq
      exact hloop.not_isLoopAt (Sum.inr true) (D.v q.1)
        ((D.reduced_isLink_inr_true (p := p) (q := q)).mpr (Or.inl ⟨rfl, heq⟩))
    have : (D.reduced p q).Loopless := hloop
    obtain ⟨g, hg⟩ :=
      (hasKECD_iff_exists_localECDColouring (D.reduced_edgeSet_finite hE)).mp h
    by_cases hsame : (g (Sum.inr false)).1 = (g (Sum.inr true)).1
    · exact localECDColouringOn_implies_hasKECD hE
        (D.localECDColoring_lift_sameClass hp hk hvp hvq hsame hg)
    · obtain ⟨f, hf⟩ :=
        D.localECDColoring_lift_distinctClasses hp hvp hvq hsame hg
      exact localECDColouringOn_implies_hasKECD hE hf

/-- `G` has an ecd iff some paired reduction has one. The lift uses at most `max 3 k` classes. -/
theorem exists_hasKECD_iff_reduced [G.Loopless] (hE : E(G).Finite) :
    (∃ k : ℕ, Graph.HasKECD G k) ↔
      ∃ p q : Fin 4 × Fin 4, IsPairing p q ∧ ∃ k : ℕ, Graph.HasKECD (D.reduced p q) k := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨p, q, hp, h⟩ :=
      D.hasKECD_reduced_of_hasKECD hE (fun hf => fourPole_local_pairing D hf) hk
    exact ⟨p, q, hp, k, h⟩
  · rintro ⟨p, q, hp, k, h⟩
    exact ⟨max 3 k, D.hasKECD_of_reduced hE hp h⟩

/-- Lower bound: `pairedMin ≤ ecd(G)`. -/
theorem pairedMin_le_ecdIndex [G.Loopless] (hE : E(G).Finite) :
    D.pairedMin ≤ Graph.ecdIndex G := by
  unfold Graph.ecdIndex
  refine le_iInf₂ fun k hk => ?_
  obtain ⟨p, q, hp, h⟩ :=
    D.hasKECD_reduced_of_hasKECD hE (fun hf => fourPole_local_pairing D hf) hk
  exact (D.pairedMin_le_of_isPairing hE hp).trans (Graph.ecdIndex_le_of_hasKECD h)

/-- If one ordered pairing has reduction index `< n + 1`, then `ecd(G) ≤ max {3, n}`. -/
theorem ecdIndex_le_max_of_lt [G.Loopless] (hE : E(G).Finite) {p q : Fin 4 × Fin 4}
    (hp : IsPairing p q) {n : ℕ} (hlt : Graph.ecdIndex (D.reduced p q) < ((n + 1 : ℕ) : ℕ∞)) :
    Graph.ecdIndex G ≤ ((max 3 n : ℕ) : ℕ∞) := by
  unfold Graph.ecdIndex at hlt
  obtain ⟨k, hk⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hHk, hlt3⟩ := iInf_lt_iff.mp hk
  have hkn : k ≤ n := by
    have : (k : ℕ∞) < ((n + 1 : ℕ) : ℕ∞) := hlt3
    exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
  have hG : Graph.HasKECD G (max 3 n) :=
    Graph.hasKECD_mono (max_le_max le_rfl hkn) (D.hasKECD_of_reduced hE hp hHk)
  exact Graph.ecdIndex_le_of_hasKECD hG

/-- Reversing the two terminals in the first pair preserves `HasKECD`. -/
theorem hasKECD_reduced_swapP (hE : E(G).Finite) (p q : Fin 4 × Fin 4) (k : ℕ) :
    Graph.HasKECD (D.reduced p q) k ↔ Graph.HasKECD (D.reduced (p.2, p.1) q) k := by
  exact hasKECD_iff_of_rel (σ := id) (fun _ => rfl)
    (fun e x y => D.reduced_swapP_isLink p q e x y)
    (D.reduced_edgeSet_finite hE) (D.reduced_edgeSet_finite hE)

/-- Reversing the two terminals in the second pair preserves `HasKECD`. -/
theorem hasKECD_reduced_swapQ (hE : E(G).Finite) (p q : Fin 4 × Fin 4) (k : ℕ) :
    Graph.HasKECD (D.reduced p q) k ↔ Graph.HasKECD (D.reduced p (q.2, q.1)) k := by
  exact hasKECD_iff_of_rel (σ := id) (fun _ => rfl)
    (fun e x y => D.reduced_swapQ_isLink p q e x y)
    (D.reduced_edgeSet_finite hE) (D.reduced_edgeSet_finite hE)

/-- Sorting the first terminal pair does not change `HasKECD`. -/
theorem hasKECD_reduced_sortP (hE : E(G).Finite) (p q : Fin 4 × Fin 4) (k : ℕ) :
    Graph.HasKECD (D.reduced p q) k ↔
      Graph.HasKECD (D.reduced (min p.1 p.2, max p.1 p.2) q) k := by
  rcases le_total p.1 p.2 with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]
    exact D.hasKECD_reduced_swapP hE p q k

/-- Sorting the second terminal pair does not change `HasKECD`. -/
theorem hasKECD_reduced_sortQ (hE : E(G).Finite) (p q : Fin 4 × Fin 4) (k : ℕ) :
    Graph.HasKECD (D.reduced p q) k ↔
      Graph.HasKECD (D.reduced p (min q.1 q.2, max q.1 q.2)) k := by
  rcases le_total q.1 q.2 with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]
    exact D.hasKECD_reduced_swapQ hE p q k

/-- An ordered pairing has an ecd exactly when one of the three paper reductions does. -/
theorem hasKECD_iff_three_reductions (hE : E(G).Finite) {k : ℕ} :
    (∃ p q : Fin 4 × Fin 4, IsPairing p q ∧ Graph.HasKECD (D.reduced p q) k) ↔
      Graph.HasKECD (D.reduced (0, 1) (2, 3)) k ∨
        Graph.HasKECD (D.reduced (0, 2) (1, 3)) k ∨
          Graph.HasKECD (D.reduced (0, 3) (1, 2)) k := by
  constructor
  · rintro ⟨p, q, hp, hred⟩
    have hsort := (D.hasKECD_reduced_sortP hE p q k).trans
      (D.hasKECD_reduced_sortQ hE (min p.1 p.2, max p.1 p.2) q k)
    have hclass := sorted_pairings p q hp
    rcases hclass with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl (by simpa [a, b] using hsort.mp hred)
    · have h := hsort.mp hred
      have h' : Graph.HasKECD (D.reduced (2, 3) (0, 1)) k := by simpa [a, b] using h
      exact Or.inl ((D.reduced_hasKECD_flip hE (0, 1) (2, 3) k).mpr h')
    · exact Or.inr (Or.inl (by simpa [a, b] using hsort.mp hred))
    · have h := hsort.mp hred
      have h' : Graph.HasKECD (D.reduced (1, 3) (0, 2)) k := by simpa [a, b] using h
      exact Or.inr (Or.inl ((D.reduced_hasKECD_flip hE (0, 2) (1, 3) k).mpr h'))
    · exact Or.inr (Or.inr (by simpa [a, b] using hsort.mp hred))
    · have h := hsort.mp hred
      have h' : Graph.HasKECD (D.reduced (1, 2) (0, 3)) k := by simpa [a, b] using h
      exact Or.inr (Or.inr ((D.reduced_hasKECD_flip hE (0, 3) (1, 2) k).mpr h'))
  · rintro (h | h | h)
    · exact ⟨(0, 1), (2, 3), by unfold IsPairing; decide, h⟩
    · exact ⟨(0, 2), (1, 3), by unfold IsPairing; decide, h⟩
    · exact ⟨(0, 3), (1, 2), by unfold IsPairing; decide, h⟩

/-- The graph has a `k`-ecd exactly when one of its three paired reductions does (`k ≥ 2`). -/
theorem hasKECD_iff_three_reductions_of_ge_two [G.Loopless] (hE : E(G).Finite)
    {k : ℕ} (hk : 2 ≤ k) :
    Graph.HasKECD G k ↔
      Graph.HasKECD (D.reduced (0, 1) (2, 3)) k ∨
        Graph.HasKECD (D.reduced (0, 2) (1, 3)) k ∨
          Graph.HasKECD (D.reduced (0, 3) (1, 2)) k := by
  rw [D.hasKECD_iff_exists_reduced_same_bound hE hk]
  exact D.hasKECD_iff_three_reductions hE

/-- Upper bound: `ecd(G) ≤ max {3, n}` whenever `pairedMin ≤ n`. -/
theorem ecdIndex_le_max_of_pairedMin [G.Loopless] (hE : E(G).Finite) {n : ℕ}
    (hm : D.pairedMin ≤ n) : Graph.ecdIndex G ≤ ((max 3 n : ℕ) : ℕ∞) := by
  have hlt : D.pairedMin < ((n + 1 : ℕ) : ℕ∞) :=
    lt_of_le_of_lt hm (by exact_mod_cast Nat.lt_succ_self n)
  unfold pairedMin at hlt
  rcases min_lt_iff.mp hlt with h1 | h
  · exact D.ecdIndex_le_max_of_lt hE (p := (0, 1)) (q := (2, 3)) (by unfold IsPairing; decide) h1
  rcases min_lt_iff.mp h with h2 | h3
  · exact D.ecdIndex_le_max_of_lt hE (p := (0, 2)) (q := (1, 3)) (by unfold IsPairing; decide) h2
  · exact D.ecdIndex_le_max_of_lt hE (p := (0, 3)) (q := (1, 2)) (by unfold IsPairing; decide) h3

/-- For a 4-regular graph, its ecd index equals the minimum index of the three paired reductions.

The reductions retain degree four at an outside vertex, so each finite index is at least two;
the palette-preserving criterion then transfers each reduction's bound back to `G`. -/
theorem ecdIndex_eq_pairedMin_of_fourRegular [G.Loopless] (hE : E(G).Finite)
    (hreg : ∀ v ∈ V(G), G.degree v = 4) :
    Graph.ecdIndex G = D.pairedMin := by
  have hle (p q : Fin 4 × Fin 4) (hp : IsPairing p q) :
      Graph.ecdIndex G ≤ Graph.ecdIndex (D.reduced p q) := by
    unfold Graph.ecdIndex
    refine le_iInf₂ fun k hk => ?_
    have hk2 := D.two_le_of_fourRegular_reduced_hasKECD hp hreg hk
    have hG := (D.hasKECD_iff_exists_reduced_same_bound hE hk2).2 ⟨p, q, hp, hk⟩
    exact Graph.ecdIndex_le_of_hasKECD hG
  have h12 := hle (0, 1) (2, 3) (by unfold IsPairing; decide)
  have h13 := hle (0, 2) (1, 3) (by unfold IsPairing; decide)
  have h14 := hle (0, 3) (1, 2) (by unfold IsPairing; decide)
  apply le_antisymm
  · unfold pairedMin
    exact le_min h12 (le_min h13 h14)
  · exact D.pairedMin_le_ecdIndex hE

end FourPoleData

end MECD
