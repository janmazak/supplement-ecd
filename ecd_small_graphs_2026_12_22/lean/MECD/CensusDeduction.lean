module

public import MECD.TextClaimsConnectivity
public import MECD.PairedReductionCriterion
public import MECD.EmptyGraph

@[expose] public section

/-!
# `prop:census-index-three`: the deduction from the census

The computed facts are the hypothesis `CensusFacts`; they are not proved in Lean.
-/

namespace MECD

open Graph

/-- The range of the census: simple of order at most 20, or any multigraph of order at most 15. -/
def InCensusRange {α β : Type} (G : Graph α β) : Prop :=
  (G.Simple ∧ V(G).ncard ≤ 20) ∨ V(G).ncard ≤ 15

/-- The computed facts used in the proof: a connected 4-regular graph in the range with no 3-ecd, no
cut vertex and no 2-edge cut is simple, has order at most 17 and contains a `K_4`. -/
def CensusFacts : Prop :=
  ∀ (α β : Type) (G : Graph α β), G.Loopless → G.Connected → V(G).Finite → E(G).Finite →
    (∀ x ∈ V(G), G.degree x = 4) → InCensusRange G → ¬ G.HasKECD 3 →
    (∀ v, ¬ IsCutVertex G v) →
    (∀ A ⊆ V(G), A.Nonempty → (V(G) \ A).Nonempty → (G.edgeBoundary A).ncard ≠ 2) →
    G.Simple ∧ V(G).ncard ≤ 17 ∧ ∃ X : Fin 4 → α, ∀ i j, i ≠ j → G.Adj (X i) (X j)

/-! ### Auxiliary lemmas -/

/-- An ecd with `D.count` cycles gives a `D.count`-ecd: every cycle gets its own colour. -/
theorem census_hasKECD_count {α β : Type} {G : Graph α β} (D : Graph.EvenCycleDecomposition G) :
    G.HasKECD D.count :=
  ⟨D, fun i => i, fun _ _ hij h => absurd h hij⟩

theorem census_nonempty_of_hasKECD {α β : Type} {G : Graph α β} {k : ℕ} (h : G.HasKECD k) :
    Nonempty (Graph.EvenCycleDecomposition G) := by
  obtain ⟨D, -⟩ := h
  exact ⟨D⟩

theorem census_ncard_lt {α : Type} {V A : Set α} (hV : V.Finite) (hA : A ⊆ V)
    (hne : (V \ A).Nonempty) : A.ncard < V.ncard := by
  obtain ⟨y, hyV, hyA⟩ := hne
  exact Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset hA).mpr ⟨y, hyV, hyA⟩) hV

theorem census_ncard_diff_lt {α : Type} {V A : Set α} (hV : V.Finite) (hA : A ⊆ V)
    (hne : A.Nonempty) : (V \ A).ncard < V.ncard := by
  obtain ⟨x, hxA⟩ := hne
  exact Set.ncard_lt_ncard
    ((Set.ssubset_iff_of_subset Set.sdiff_subset).mpr ⟨x, hA hxA, fun h => h.2 hxA⟩) hV

/-- Inducing on a set `A` with no edge leaving `A` keeps the degree of each vertex of `A`. -/
theorem census_induce_degree {α β : Type} {G : Graph α β} {A : Set α}
    (hcross : ∀ e x y, G.IsLink e x y → (x ∈ A ↔ y ∈ A)) {x : α} (hx : x ∈ A) :
    (G.induce A).degree x = G.degree x := by
  have hinc : ∀ e, (G.induce A).Inc e x ↔ G.Inc e x := by
    intro e
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, hy.1⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, hy, hx, (hcross e x y hy).mp hx⟩
  have hloop : ∀ e, (G.induce A).IsLoopAt e x ↔ G.IsLoopAt e x :=
    fun e => ⟨fun h => h.1, fun h => ⟨h, hx, hx⟩⟩
  unfold Graph.degree
  rw [Nat.card_congr (Equiv.subtypeEquivRight hinc),
    Nat.card_congr (Equiv.subtypeEquivRight hloop)]

theorem census_induce_regular {α β : Type} {G : Graph α β} {A : Set α} (hA : A ⊆ V(G))
    (hcross : ∀ e x y, G.IsLink e x y → (x ∈ A ↔ y ∈ A)) (hreg : ∀ x ∈ V(G), G.degree x = 4) :
    ∀ x ∈ V(G.induce A), (G.induce A).degree x = 4 :=
  fun x hx => (census_induce_degree hcross hx).trans (hreg x (hA hx))

theorem census_range_induce {α β : Type} {G : Graph α β} (hV : V(G).Finite) {A : Set α}
    (hA : A ⊆ V(G)) (hrange : InCensusRange G) : InCensusRange (G.induce A) := by
  have hcard : A.ncard ≤ V(G).ncard := Set.ncard_le_ncard hA hV
  rcases hrange with ⟨hs, h20⟩ | h15
  · have := hs
    exact Or.inl ⟨Graph.Simple.anti (G.induce_le hA), le_trans hcard h20⟩
  · exact Or.inr (le_trans hcard h15)

theorem census_sideClosure_loopless {α β : Type} {G : Graph α β} [G.Loopless] {A : Set α}
    {x₁ x₂ : α} (h₁ : x₁ ∈ A) (h₂ : x₂ ∈ A) (hne : x₁ ≠ x₂) :
    (sideClosure G A h₁ h₂).Loopless := by
  refine ⟨fun f x hl => ?_⟩
  cases f with
  | inl e =>
    have hl' : G.IsLink e x x := hl.1
    exact G.not_isLoopAt e x hl'
  | inr _ =>
    rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne (h1.symm.trans h2)
    · exact hne (h2.symm.trans h1)

theorem census_sideClosure_finite_edges {α β : Type} {G : Graph α β} {A : Set α} {x₁ x₂ : α}
    (hE : E(G).Finite) (hx₁ : x₁ ∈ A) (hx₂ : x₂ ∈ A) : E(sideClosure G A hx₁ hx₂).Finite := by
  apply Set.finite_of_ncard_ne_zero
  rw [sideClosure_ncard_edges (hE.subset (innerEdges_subset G A)) hx₁ hx₂]
  omega

/-- The two sides of a 2-edge cut have the same boundary. -/
theorem census_edgeBoundary_diff {α β : Type} {G : Graph α β} {A : Set α} :
    G.edgeBoundary (V(G) \ A) = G.edgeBoundary A := by
  ext e
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    have hyA : y ∈ A := by
      by_contra hyA
      exact hy ⟨h.right_mem, hyA⟩
    exact ⟨y, hyA, x, fun hxA => hx.2 hxA, h.symm⟩
  · rintro ⟨x, hx, y, hy, h⟩
    exact ⟨y, ⟨h.right_mem, hy⟩, x, fun hxd => hxd.2 hx, h.symm⟩

/-- Section 2 counting for a 2-edge cut in a simple graph: both sides have at most fifteen
vertices, using the range of the census. -/
theorem census_side_ncard_le {α β : Type} {G : Graph α β} [G.Loopless] (hV : V(G).Finite)
    (hE : E(G).Finite) (hreg : ∀ x ∈ V(G), G.degree x = 4) (hrange : InCensusRange G)
    {A : Set α} (hA : A ⊆ V(G)) (hne : A.Nonempty) (hne' : (V(G) \ A).Nonempty)
    (hcut : (G.edgeBoundary A).ncard = 2) : A.ncard ≤ 15 ∧ (V(G) \ A).ncard ≤ 15 := by
  have hsum : (V(G) \ A).ncard + A.ncard = V(G).ncard :=
    Set.ncard_sdiff_add_ncard_of_subset hA hV
  rcases hrange with ⟨hs, h20⟩ | h15
  · have := hs
    have h5A : 5 ≤ A.ncard := five_le_ncard_of_two_edge_cut hV hE hreg hA hne hcut
    have hdiff : (G.edgeBoundary (V(G) \ A)).ncard = 2 := by
      rw [census_edgeBoundary_diff]
      exact hcut
    have h5B : 5 ≤ (V(G) \ A).ncard :=
      five_le_ncard_of_two_edge_cut hV hE hreg Set.sdiff_subset hne' hdiff
    omega
  · have h1 : A.ncard ≤ V(G).ncard := Set.ncard_le_ncard hA hV
    have h2 : (V(G) \ A).ncard ≤ V(G).ncard := Set.ncard_le_ncard Set.sdiff_subset hV
    omega

/-- A disconnected graph has a nonempty vertex set `A` containing `x` with no edge leaving `A`
and with a vertex outside `A`. -/
theorem census_component {α β : Type} {G : Graph α β} [G.Loopless] (hnc : ¬ G.Connected)
    {x : α} (hx : x ∈ V(G)) :
    ∃ A : Set α, A ⊆ V(G) ∧ x ∈ A ∧ (V(G) \ A).Nonempty ∧
      ∀ e a b, G.IsLink e a b → (a ∈ A ↔ b ∈ A) := by
  classical
  obtain ⟨A, hAdef⟩ : ∃ A : Set α,
      A = {y | ∃ hy : y ∈ V(G), G.toSimpleGraph.Reachable ⟨x, hx⟩ ⟨y, hy⟩} := ⟨_, rfl⟩
  have memA : ∀ y, y ∈ A ↔ ∃ hy : y ∈ V(G), G.toSimpleGraph.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro y
    rw [hAdef]
    rfl
  have step : ∀ {e : β} {a b : α}, G.IsLink e a b → a ∈ A → b ∈ A := by
    intro e a b h ha
    obtain ⟨_, hr⟩ := (memA a).mp ha
    exact (memA b).mpr ⟨h.right_mem,
      hr.trans (SimpleGraph.Adj.reachable
        ((toSimpleGraph_adj_iff ⟨a, h.left_mem⟩ ⟨b, h.right_mem⟩).mpr ⟨e, h⟩))⟩
  refine ⟨A, fun y hy => ((memA y).mp hy).1, (memA x).mpr ⟨hx, SimpleGraph.Reachable.refl _⟩,
    ?_, fun e a b h => ⟨fun ha => step h ha, fun hb => step h.symm hb⟩⟩
  by_contra hcon
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hcon
  apply hnc
  have hr : ∀ u : V(G), G.toSimpleGraph.Reachable ⟨x, hx⟩ u := by
    intro u
    obtain ⟨_, h⟩ := (memA u.1).mp (hcon u.2)
    exact h
  have : Nonempty V(G) := ⟨⟨x, hx⟩⟩
  exact (connected_iff_toSimpleGraph G).mpr ⟨fun u v => (hr u).symm.trans (hr v)⟩

/-- The strong induction behind `prop:census-index-three`: a 4-regular graph in the census range
with an ecd has a 3-ecd. -/
theorem census_three_of_ecd (hC : CensusFacts) : ∀ n : ℕ, ∀ (α β : Type) (G : Graph α β)
    [G.Loopless], V(G).ncard = n → V(G).Finite → E(G).Finite →
    (∀ x ∈ V(G), G.degree x = 4) → InCensusRange G → Nonempty (EvenCycleDecomposition G) →
    G.HasKECD 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro α β G _ hn hV hE hreg hrange hne
  obtain ⟨k0, hk0⟩ : ∃ k, G.HasKECD k := by
    obtain ⟨D⟩ := hne
    exact ⟨_, census_hasKECD_count D⟩
  by_cases hconn : G.Connected
  · by_cases hcv : ∃ v, IsCutVertex G v
    · obtain ⟨v, hv⟩ := hcv
      exact absurd hne (four_regular_cut_vertex_no_ecd hconn hV hreg hv)
    have hcv' : ∀ v, ¬ IsCutVertex G v := fun v hv => hcv ⟨v, hv⟩
    by_cases h2 : ∃ A : Set α, A ⊆ V(G) ∧ A.Nonempty ∧ (V(G) \ A).Nonempty ∧
        (G.edgeBoundary A).ncard = 2
    · obtain ⟨A, hA, hne1, hne2, hcut⟩ := h2
      obtain ⟨T⟩ := properTwoEdgeCut_of_no_cutVertex hconn hV hE hreg hcv' hA hne1 hne2 hcut
      have hdeg : ∀ x ∈ V(G), 4 ∣ G.degree x := fun x hx => by simp [hreg x hx]
      obtain ⟨hA0, hB0⟩ := (twoEdgeCut_hasKECD_iff_of_four_dvd T hdeg k0).mp hk0
      obtain ⟨hA15, hB15⟩ := census_side_ncard_le hV hE hreg hrange hA hne1 hne2 hcut
      have hlt1 : A.ncard < n := by
        rw [← hn]
        exact census_ncard_lt hV hA hne2
      have hlt2 : (V(G) \ A).ncard < n := by
        rw [← hn]
        exact census_ncard_diff_lt hV hA hne1
      have := census_sideClosure_loopless (G := G) (A := A) T.x₁_mem T.x₂_mem T.x_ne
      have := census_sideClosure_loopless (G := G) (A := V(G) \ A) T.y₁_mem T.y₂_mem T.y_ne
      have hfinA : V(sideClosure G A T.x₁_mem T.x₂_mem).Finite := hV.subset hA
      have hfinB : V(sideClosure G (V(G) \ A) T.y₁_mem T.y₂_mem).Finite := hV.sdiff
      have IHA : (sideClosure G A T.x₁_mem T.x₂_mem).HasKECD 3 :=
        ih A.ncard hlt1 α (β ⊕ Unit) (sideClosure G A T.x₁_mem T.x₂_mem) rfl hfinA
          (census_sideClosure_finite_edges hE T.x₁_mem T.x₂_mem)
          (fun x hx => (degree_sideClosure hE T hx).trans (hreg x (hA hx)))
          (Or.inr hA15) (census_nonempty_of_hasKECD hA0)
      have IHB : (sideClosure G (V(G) \ A) T.y₁_mem T.y₂_mem).HasKECD 3 :=
        ih (V(G) \ A).ncard hlt2 α (β ⊕ Unit) (sideClosure G (V(G) \ A) T.y₁_mem T.y₂_mem) rfl
          hfinB (census_sideClosure_finite_edges hE T.y₁_mem T.y₂_mem)
          (fun x hx => (degree_sideClosure hE T.swapSides hx).trans (hreg x hx.1))
          (Or.inr hB15) (census_nonempty_of_hasKECD hB0)
      exact (twoEdgeCut_hasKECD_iff_of_four_dvd T hdeg 3).mpr ⟨IHA, IHB⟩
    · by_contra h3
      have hno2 : ∀ A ⊆ V(G), A.Nonempty → (V(G) \ A).Nonempty →
          (G.edgeBoundary A).ncard ≠ 2 :=
        fun A hA hne1 hne2 hc => h2 ⟨A, hA, hne1, hne2, hc⟩
      obtain ⟨hsimp, h17, X, hX⟩ := hC α β G inferInstance hconn hV hE hreg hrange h3 hcv' hno2
      have := hsimp
      obtain ⟨D⟩ := nonempty_fourPoleData_of_K4 hE hreg X hX
      have hk2 : 2 ≤ max k0 2 := le_max_right _ _
      have hGk : G.HasKECD (max k0 2) := Graph.hasKECD_mono (le_max_left _ _) hk0
      have red : ∀ p q : Fin 4 × Fin 4,
          (p, q) ∈ ({((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))} :
            Set ((Fin 4 × Fin 4) × (Fin 4 × Fin 4))) →
          (D.reduced p q).HasKECD (max k0 2) → (D.reduced p q).HasKECD 3 := by
        intro p q hpq hk'
        have hne' := census_nonempty_of_hasKECD hk'
        have : (D.reduced p q).Loopless := ⟨fun e x hl => no_ecd_of_isLoopAt hl hne'⟩
        have hfinV : V(D.reduced p q).Finite := hV.sdiff
        have hEr : E(D.reduced p q).Finite := D.reduced_edgeSet_finite hE
        have hregr : ∀ x ∈ V(D.reduced p q), (D.reduced p q).degree x = 4 :=
          fun x hx => (FourPoleData.degree_reduced hE D hpq hx).trans (hreg x hx.1)
        have hrX : (Set.range D.X).ncard = 4 := by
          rw [Set.ncard_range_of_injective D.X_injective]
          simp
        have hsub : Set.range D.X ⊆ V(G) := by
          rintro _ ⟨i, rfl⟩
          exact (D.d_link i).right_mem
        have hsum : V(D.reduced p q).ncard + (Set.range D.X).ncard = V(G).ncard :=
          Set.ncard_sdiff_add_ncard_of_subset hsub hV
        have hlt : V(D.reduced p q).ncard < n := by omega
        exact ih (V(D.reduced p q)).ncard hlt α _ (D.reduced p q) rfl hfinV hEr hregr
          (Or.inr (by omega)) hne'
      rcases (D.hasKECD_iff_three_reductions_of_ge_two hE hk2).mp hGk with h | h | h
      · exact h3 ((D.hasKECD_iff_three_reductions_of_ge_two hE
          (show (2 : ℕ) ≤ 3 by decide)).mpr (Or.inl (red _ _ (by simp) h)))
      · exact h3 ((D.hasKECD_iff_three_reductions_of_ge_two hE
          (show (2 : ℕ) ≤ 3 by decide)).mpr (Or.inr (Or.inl (red _ _ (by simp) h))))
      · exact h3 ((D.hasKECD_iff_three_reductions_of_ge_two hE
          (show (2 : ℕ) ≤ 3 by decide)).mpr (Or.inr (Or.inr (red _ _ (by simp) h))))
  · by_cases hVe : V(G) = ∅
    · have hEe : IsEmpty E(G) := ⟨fun e => by
        obtain ⟨x, y, h⟩ := exists_isLink_of_mem_edgeSet e.2
        have hx := h.left_mem
        rw [hVe] at hx
        simp at hx⟩
      exact Graph.hasKECD_mono (show (0 : ℕ) ≤ 3 by decide) (emptyEdges_hasKECD_zero G hEe)
    · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hVe
      obtain ⟨A, hA, hxA, hne', hcross⟩ := census_component hconn hx
      obtain ⟨h1, h2⟩ := (hasKECD_iff_of_no_crossing_edges hA hcross k0).mp hk0
      have hlt1 : A.ncard < n := by
        rw [← hn]
        exact census_ncard_lt hV hA hne'
      have hlt2 : (V(G) \ A).ncard < n := by
        rw [← hn]
        exact census_ncard_diff_lt hV hA ⟨x, hxA⟩
      have hLA : (G.induce A).Loopless := Graph.Loopless.anti (G.induce_le hA)
      have hLB : (G.induce (V(G) \ A)).Loopless :=
        Graph.Loopless.anti (G.induce_le Set.sdiff_subset)
      have IH1 : (G.induce A).HasKECD 3 :=
        ih A.ncard hlt1 α β (G.induce A) rfl (hV.subset hA)
          (hE.subset (IsSubgraph.edgeSet_mono (G.induce_le hA)))
          (census_induce_regular hA hcross hreg) (census_range_induce hV hA hrange)
          (census_nonempty_of_hasKECD h1)
      have hcrossB : ∀ e a b, G.IsLink e a b → (a ∈ V(G) \ A ↔ b ∈ V(G) \ A) := by
        intro e a b h
        have hc := hcross e a b h
        constructor
        · intro ha
          exact ⟨h.right_mem, fun hbA => ha.2 (hc.mpr hbA)⟩
        · intro hb
          exact ⟨h.left_mem, fun haA => hb.2 (hc.mp haA)⟩
      have IH2 : (G.induce (V(G) \ A)).HasKECD 3 :=
        ih (V(G) \ A).ncard hlt2 α β (G.induce (V(G) \ A)) rfl (hV.subset Set.sdiff_subset)
          (hE.subset (IsSubgraph.edgeSet_mono (G.induce_le Set.sdiff_subset)))
          (census_induce_regular Set.sdiff_subset hcrossB hreg)
          (census_range_induce hV Set.sdiff_subset hrange)
          (census_nonempty_of_hasKECD h2)
      exact (hasKECD_iff_of_no_crossing_edges hA hcross 3).mpr ⟨IH1, IH2⟩

/-- `prop:census-index-three`, given the computed facts: every 4-regular graph in the census range
has a 3-ecd or no ecd. Connectedness is not needed. -/
theorem hasKECD_three_or_no_ecd (hC : CensusFacts) {α β : Type} (G : Graph α β) [G.Loopless]
    (hV : V(G).Finite) (hE : E(G).Finite) (hreg : ∀ x ∈ V(G), G.degree x = 4)
    (hrange : InCensusRange G) : G.HasKECD 3 ∨ ¬ Nonempty (EvenCycleDecomposition G) := by
  by_cases hne : Nonempty (EvenCycleDecomposition G)
  · exact Or.inl (census_three_of_ecd hC _ α β G rfl hV hE hreg hrange hne)
  · exact Or.inr hne

end MECD
