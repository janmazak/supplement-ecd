module

public import MECD.PaperUpperBounds
public import MECD.ElementaryBounds
public import MECD.ThreeVertexFamily
public import MECD.MeredithExactIndex
public import MECD.OddOrderIndex
public import MECD.PairedCirculantGenerators
public import MECD.CirculantECD

@[expose] public section

/-!
# Consequences stated in the running text of the paper

* Section 2: a simple graph with an ecd has index at most `|E|/4`.
* Section 5.2: the pairing condition of `cor:paired-circulant-factors` holds when every pair
  satisfies the hypotheses of `thm:circulant-two-hamiltonian-cycles`.
* Section 6: expansion decreases the index of the `t = 2` three-vertex multigraph from 6 to 5.
* Section 9: the index is at most 6 for 4-regular graphs of order at most 20, and
  `thm:conflict-ecd-bound` is tight for the three-vertex multigraphs.
-/

namespace MECD

open Graph

variable {α β : Type*} {G : Graph α β}

/-- In a simple graph no elementary cycle has length two: its two edges would be parallel. -/
private theorem walk_length_ne_two [G.Simple] {b : α} (w : G.Walk b b) (htrail : w.IsTrail) :
    w.length ≠ 2 := by
  intro hlen
  cases w with
  | nil => simp [Graph.Walk.length] at hlen
  | cons e h q =>
      cases q with
      | nil => simp [Graph.Walk.length] at hlen
      | cons f h' r =>
          cases r with
          | nil =>
              have hef : e ≠ f := by
                simpa [Graph.Walk.IsTrail, Graph.Walk.edges] using htrail
              exact hef (Simple.eq_of_isLink h (Graph.isLink_comm.1 h'))
          | cons _ _ _ =>
              simp only [Graph.Walk.length] at hlen
              omega

/-- In a simple graph an even elementary cycle has length at least four. -/
private theorem four_le_length_of_simple [G.Simple] (C : Graph.Walk.Cycle (G := G))
    (hev : Even C.walk.length) : 4 ≤ C.walk.length := by
  have h2 := two_le_length_of_even C hev
  have hne := walk_length_ne_two C.walk C.trail
  obtain ⟨m, hm⟩ := hev
  omega

/-- For a simple graph with an ecd, `ecd(G) ≤ |E(G)|/4`. -/
theorem simple_ecdIndex_le_quarter [G.Simple] (D : Graph.EvenCycleDecomposition G) :
    ∃ k, G.IsECDIndex k ∧ 4 * k ≤ E(G).ncard := by
  obtain ⟨k, hk⟩ := exists_ecd_index_of_decomposition D
  refine ⟨k, hk, ?_⟩
  have hle : k ≤ D.count := hk.2 _ (hasKECD_count D)
  have hsum : ∑ _i : Fin D.count, 4 ≤ ∑ i : Fin D.count, (D.cycles i).walk.length :=
    Finset.sum_le_sum fun i _ => four_le_length_of_simple (D.cycles i) (D.even i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hcard := card_edgeSet_eq_sum_lengths D
  have hnat := Nat.card_coe_set_eq E(G)
  omega

/-- A 4-regular graph of order at most 20 with an ecd has index at most 6. -/
theorem four_regular_order_le_twenty {k : ℕ} (hk : G.IsECDIndex k) (hV : V(G).Finite)
    (hreg : ∀ v ∈ V(G), G.degree v = 4) (hn : V(G).ncard ≤ 20) : k ≤ 6 := by
  have h := P09_four_regular_bound hk hV hreg
  by_contra hk6
  have hk7 : 7 ≤ k := by omega
  have h3 : 3 ≤ (k - 1) ⌈/⌉ 2 := by
    rw [Nat.ceilDiv_eq_add_pred_div]
    omega
  have hbig := le_trans (Nat.mul_le_mul hk7 h3) (h.trans hn)
  norm_num at hbig

/-- Every ecd of the three-vertex multigraph with `2t` parallel edges per pair consists of `3t`
pairwise intersecting 2-cycles. -/
theorem threeVertexGraph_ecd_structure (t : ℕ)
    (D : Graph.EvenCycleDecomposition (threeVertexGraph t)) :
    D.count = 3 * t ∧ (∀ i, (D.cycles i).walk.length = 2) ∧
      ∀ i j, ¬ Disjoint (D.cycles i).vertexSupport (D.cycles j).vertexSupport := by
  have hcard := card_edgeSet_eq_two_mul_count D
  rw [threeVertexGraph_edge_card] at hcard
  refine ⟨by omega, fun i => length_eq_two_of_decomposition D i, fun i j hd => ?_⟩
  have h := length_add_le_three_of_disjoint (D.cycles i) (D.cycles j) hd
  rw [length_eq_two_of_decomposition D i, length_eq_two_of_decomposition D j] at h
  omega

/-- The bound `|E|/g_e` of `thm:conflict-ecd-bound` is attained by the three-vertex multigraphs. -/
theorem threeVertexGraph_bound_tight (t : ℕ) (ht : 1 ≤ t)
    (hg : ∃ n, (threeVertexGraph t).EvenCycleLengthOccurs n) :
    (threeVertexGraph t).IsECDIndex (3 * t) ∧
      E(threeVertexGraph t).ncard / Graph.evenGirth hg = 3 * t := by
  refine ⟨threeVertexGraph_isECDIndex t, ?_⟩
  have hle : evenGirth hg ≤ 2 := by
    have h := evenGirth_min hg (threeVertexCycle t ⟨0, by omega⟩)
      ⟨1, by rw [threeVertexCycle_length]⟩
    rw [threeVertexCycle_length] at h
    exact h
  have hpos := evenGirth_pos hg
  obtain ⟨_, _, m, hm⟩ := evenGirth_spec hg
  have hg2 : evenGirth hg = 2 := by omega
  have hcard : E(threeVertexGraph t).ncard = 6 * t :=
    (Nat.card_coe_set_eq E(threeVertexGraph t)).symm.trans (threeVertexGraph_edge_card t)
  rw [hg2, hcard]
  omega

/-- Any two distinct vertices of `threeVertexGraph t` are joined by an edge, when `t > 0`. -/
private theorem threeVertexGraph_adj_of_ne (t : ℕ) (ht : 0 < t) (a b : Fin 3) (hab : a ≠ b) :
    (threeVertexGraph t).Adj a b := by
  have h3 : ∀ a b : Fin 3, a ≠ b → (b = a + 1 ∨ a = b + 1) := by decide
  rcases h3 a b hab with h | h
  · exact ⟨(a, ⟨0, by omega⟩), Or.inl ⟨rfl, h⟩⟩
  · exact ⟨(b, ⟨0, by omega⟩), Or.inr ⟨h, rfl⟩⟩

/-- `threeVertexGraph t` is connected when `t > 0`. -/
private theorem threeVertexGraph_connected (t : ℕ) (ht : 0 < t) :
    (threeVertexGraph t).Connected := by
  have hmem : ∀ a : Fin 3, a ∈ V(threeVertexGraph t) := fun a => Set.mem_univ a
  show (threeVertexGraph t).toSimpleGraph.Connected
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨0, hmem 0⟩, fun w => ?_⟩
  obtain ⟨x, hx⟩ := w
  by_cases hx0 : x = 0
  · subst hx0
    exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ((toSimpleGraph_adj_iff (G := threeVertexGraph t) _ _).mpr
      (threeVertexGraph_adj_of_ne t ht 0 x (Ne.symm hx0)))

/-- The `t = 2` three-vertex multigraph has ecd index 6, and its expansion has ecd index 5. -/
theorem threeVertexGraph_two_expansion (π : Meredith.IncidenceLabelling (threeVertexGraph 2) (2 * 4)) :
    (threeVertexGraph 2).ecdIndex = 6 ∧ (Meredith.expansion (threeVertexGraph 2) π).ecdIndex = 5 := by
  have hI : (threeVertexGraph 2).ecdIndex = 6 := by
    rw [threeVertexGraph_ecdIndex]
    norm_num
  refine ⟨hI, ?_⟩
  have hV : V(threeVertexGraph 2).Finite :=
    (Set.finite_univ (α := Fin 3)).subset (fun x _ => Set.mem_univ x)
  have hE : E(threeVertexGraph 2).Finite :=
    (Set.finite_univ (α := Fin 3 × Fin (2 * 2))).subset (fun x _ => Set.mem_univ x)
  have hVne : V(threeVertexGraph 2).Nonempty := ⟨0, Set.mem_univ _⟩
  have hreg : ∀ v ∈ V(threeVertexGraph 2), (threeVertexGraph 2).degree v = 2 * 4 :=
    fun v _ => (threeVertexGraph_degree 2 v).trans (by norm_num)
  have hconn : (threeVertexGraph 2).Connected := threeVertexGraph_connected 2 (by norm_num)
  have hcard : hE.toFinset.card = 12 := by
    rw [← Set.ncard_eq_toFinset_card _ hE, ← Nat.card_coe_set_eq, threeVertexGraph_edge_card]
  have hEven : Even hE.toFinset.card := by
    rw [hcard]
    exact ⟨6, rfl⟩
  have hno : ¬ ∃ c : Fin 3 × Fin (2 * 2) → ℕ,
      (∀ e ∈ E(threeVertexGraph 2), c e < 2 * 4) ∧ ProperEdgeColoring (threeVertexGraph 2) c := by
    rintro ⟨c, hc, hp⟩
    have h4 : (threeVertexGraph 2).IsECDIndex 4 :=
      (isECDIndex_iff_exists_properEdgeColouring hE hVne (k := 4) hreg).mpr ⟨c, hc, hp⟩
    have h4' := Graph.ecdIndex_eq_of_isECDIndex h4
    rw [hI] at h4'
    norm_num at h4'
  have key := MECD.exact_expand_ecd hV hE hconn hVne (k := 4) (by norm_num) hreg π
  rw [(key.2 hEven).2 hno]
  norm_num

/-- A two-generator circulant `C_n(a, b)` of odd order with a 3-ecd whose class `2` has at most six
support vertices: the support of class `2` lies in the 4-cycle `(0, a, a+b, b)`. -/
private theorem factor_support_card {n : ℕ} [NeZero n] (a b : ZMod n) (haUnit : IsUnit a)
    (hbUnit : IsUnit b) (hodd : Odd n)
    (hregular : ∀ v, (Graph.ofSimpleGraph
      (SimpleGraph.circulantGraph ({a, b} : Set (ZMod n)))).degree v = 4)
    (hpar : (b * a⁻¹).val % 2 = (a * b⁻¹).val % 2) :
    ∃ f : Sym2 (ZMod n) → ℕ × Bool,
      MECD.LocalECDColoring (Graph.ofSimpleGraph (SimpleGraph.circulantGraph
        ({a, b} : Set (ZMod n)))) 3 f ∧
      (MECD.CirculantRotationMerging.colourSupport (Graph.ofSimpleGraph
        (SimpleGraph.circulantGraph ({a, b} : Set (ZMod n)))) f 2).card ≤ 6 := by
  obtain ⟨f, hf, hsq⟩ :=
    MECD.CirculantECD.circulant_two_hamiltonian_square_class a b haUnit hbUnit hodd hregular hpar
  refine ⟨f, hf, ?_⟩
  have hsub : MECD.CirculantRotationMerging.colourSupport (Graph.ofSimpleGraph
      (SimpleGraph.circulantGraph ({a, b} : Set (ZMod n)))) f 2 ⊆
      ({0, a, a + b, b} : Finset (ZMod n)) := by
    intro v hv
    rw [MECD.CirculantRotationMerging.mem_colourSupport] at hv
    obtain ⟨e, hinc, hc⟩ := hv
    obtain ⟨he, hve⟩ := (Graph.ofSimpleGraph_inc _).mp hinc
    have hmem := (hsq e he).mp hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> simp only [Sym2.mem_iff] at hve <;>
      rcases hve with rfl | rfl <;> simp
  exact (Finset.card_le_card hsub).trans (Finset.card_le_four.trans (by norm_num))

/-- `cor:paired-circulant-factors` applies when every pair of generators satisfies the hypotheses of
`thm:circulant-two-hamiltonian-cycles`. -/
theorem ecdIndex_pairedCirculant_of_two_hamiltonian {n r : ℕ} (hr : 0 < r) (hodd : Odd n) [NeZero n]
    (g : Fin r × Bool → ℕ) (hinj : Function.Injective g) (hpos : ∀ p, 0 < g p)
    (hhalf : ∀ p, 2 * g p < n) (hn : 36 * (r - 1) < n)
    (hunit : ∀ p, IsUnit (g p : ZMod n))
    (hpar : ∀ i, ((g (i, true) : ZMod n) * (g (i, false) : ZMod n)⁻¹).val % 2 =
      ((g (i, false) : ZMod n) * (g (i, true) : ZMod n)⁻¹).val % 2) :
    (Graph.ofSimpleGraph (SimpleGraph.circulantGraph
      (PairedCirculant.pairedSteps (n := n) g))).ecdIndex = 2 * (r : ℕ∞) + 1 := by
  classical
  refine PairedCirculant.ecdIndex_pairedCirculant hr hodd g hinj hpos hhalf hn ?_
  intro i
  have hset : PairedCirculant.pairedFactorSteps (n := n) g i =
      ({(g (i, false) : ZMod n), (g (i, true) : ZMod n)} : Set (ZMod n)) := by
    ext x
    simp [PairedCirculant.pairedFactorSteps]
  have hinj' : Function.Injective (fun b : Bool => g (i, b)) := fun x y h => by
    have := hinj h
    simpa using this
  have hdeg : ∀ v : ZMod n,
      (Graph.ofSimpleGraph (SimpleGraph.circulantGraph
        (PairedCirculant.pairedFactorSteps (n := n) g i))).degree v = 4 := by
    intro v
    rw [Graph.degree_ofSimpleGraph]
    have hd := MECD.circulant_natCast_generator_degree (I := Bool) (n := n)
      (fun b => g (i, b)) hinj' (fun b => hpos (i, b)) (fun b => hhalf (i, b)) v
    have h4 : 2 * Fintype.card Bool = 4 := by simp
    unfold PairedCirculant.pairedFactorSteps
    convert hd.trans h4 using 2
  rw [hset] at hdeg ⊢
  obtain ⟨f, hf, hc⟩ := factor_support_card (g (i, false) : ZMod n) (g (i, true) : ZMod n)
    (hunit (i, false)) (hunit (i, true)) hodd hdeg (hpar i)
  exact ⟨f, 2, by norm_num, hf, hc⟩

end MECD
