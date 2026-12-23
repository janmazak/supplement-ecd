module

public import MECD.PaperUpperBounds
public import MECD.RegularReplacementECD
public import MECD.RegularReplacementDegree
public import MECD.MeredithIteration
public import MECD.CirculantECD
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

@[expose] public section

/-!
# Claims from the running text of Sections 6 and 9: orders, sizes and the conflict bound
-/

namespace MECD

open Graph Filter

universe u v

variable {α : Type u} {β : Type v}

/-- Auxiliary: the vertex set of an expansion as the two images of `V(G) × univ`. Re-proved for
independent universes of `α` and `β`; the library lemma `Meredith.vertexSet_expansion_eq` is stated
with `α` and `β` in one universe. -/
private theorem expansion_vertexSet_eq_image {G : Graph α β} {d : ℕ}
    (π : Meredith.IncidenceLabelling G d) :
    V(Meredith.expansion G π) =
      (fun x : α × Fin d => Meredith.incidenceVertex x.1 x.2) '' (V(G) ×ˢ Set.univ) ∪
        (fun x : α × Fin (d - 1) => Meredith.auxiliary x.1 x.2) '' (V(G) ×ˢ Set.univ) := by
  ext x
  rcases x with ⟨a, i⟩ | ⟨a, j⟩
  · constructor
    · intro h
      exact Or.inl ⟨(a, i), ⟨h, Set.mem_univ _⟩, rfl⟩
    · rintro (⟨⟨b, l⟩, ⟨hb, _⟩, hx⟩ | ⟨⟨b, l⟩, _, hx⟩)
      · simp only [Meredith.incidenceVertex, Sum.inl.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        exact hb
      · simp [Meredith.auxiliary] at hx
  · constructor
    · intro h
      exact Or.inr ⟨(a, j), ⟨h, Set.mem_univ _⟩, rfl⟩
    · rintro (⟨⟨b, l⟩, _, hx⟩ | ⟨⟨b, l⟩, ⟨hb, _⟩, hx⟩)
      · simp [Meredith.incidenceVertex] at hx
      · simp only [Meredith.auxiliary, Sum.inr.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        exact hb

/-- Auxiliary: finiteness of the vertex set of an expansion (mixed universes). -/
private theorem expansion_vertexSet_finite' {G : Graph α β} {d : ℕ}
    (π : Meredith.IncidenceLabelling G d) (hV : V(G).Finite) :
    V(Meredith.expansion G π).Finite := by
  rw [expansion_vertexSet_eq_image π]
  exact ((hV.prod Set.finite_univ).image _).union ((hV.prod Set.finite_univ).image _)

/-- Auxiliary: `|V(expansion G π)| = d |V(G)| + (d - 1) |V(G)|` (mixed universes). -/
private theorem expansion_vertexSet_ncard' {G : Graph α β} {d : ℕ}
    (π : Meredith.IncidenceLabelling G d) (hV : V(G).Finite) :
    V(Meredith.expansion G π).ncard = d * V(G).ncard + (d - 1) * V(G).ncard := by
  have hinj1 : Function.Injective (fun x : α × Fin d => Meredith.incidenceVertex x.1 x.2) := by
    rintro ⟨a, i⟩ ⟨b, j⟩ h
    simp only [Meredith.incidenceVertex, Sum.inl.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  have hinj2 : Function.Injective (fun x : α × Fin (d - 1) => Meredith.auxiliary x.1 x.2) := by
    rintro ⟨a, i⟩ ⟨b, j⟩ h
    simp only [Meredith.auxiliary, Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  have hdisj : Disjoint
      ((fun x : α × Fin d => Meredith.incidenceVertex x.1 x.2) '' (V(G) ×ˢ Set.univ))
      ((fun x : α × Fin (d - 1) => Meredith.auxiliary x.1 x.2) '' (V(G) ×ˢ Set.univ)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨a, i⟩, _, rfl⟩ ⟨⟨b, j⟩, _, h⟩
    simp [Meredith.incidenceVertex, Meredith.auxiliary] at h
  have hf1 : ((fun x : α × Fin d => Meredith.incidenceVertex x.1 x.2) ''
      (V(G) ×ˢ Set.univ)).Finite :=
    (hV.prod Set.finite_univ).image _
  have hf2 : ((fun x : α × Fin (d - 1) => Meredith.auxiliary x.1 x.2) ''
      (V(G) ×ˢ Set.univ)).Finite :=
    (hV.prod Set.finite_univ).image _
  rw [expansion_vertexSet_eq_image π, Set.ncard_union_eq hdisj hf1 hf2,
    Set.ncard_image_of_injective _ hinj1, Set.ncard_image_of_injective _ hinj2,
    Set.ncard_prod, Set.ncard_prod]
  simp only [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  ring

/-- Section 6: the expansion of a `d`-regular graph on `n` vertices is a simple `d`-regular graph on
`(2d - 1) n` vertices, with `(2d - 1) |E(G)|` edges. -/
theorem expansion_simple_regular_order_size {G : Graph α β} [G.Loopless] (hV : V(G).Finite)
    (hE : E(G).Finite) {d : ℕ} (hd : 1 ≤ d) (hreg : ∀ x ∈ V(G), G.degree x = d)
    (π : Meredith.IncidenceLabelling G d) :
    (Meredith.expansion G π).Simple ∧
      (∀ x ∈ V(Meredith.expansion G π), (Meredith.expansion G π).degree x = d) ∧
      V(Meredith.expansion G π).ncard = (2 * d - 1) * V(G).ncard ∧
      E(Meredith.expansion G π).ncard = (2 * d - 1) * E(G).ncard := by
  have hVexp : V(Meredith.expansion G π).Finite := expansion_vertexSet_finite' π hV
  have hEexp : E(Meredith.expansion G π).Finite := Meredith.expansion_edge_finite hV hE
  have hdeg : ∀ x ∈ V(Meredith.expansion G π), (Meredith.expansion G π).degree x = d :=
    fun x hx => Meredith.expansion.degree_eq (by omega) hx
  have hG : d * V(G).ncard = 2 * E(G).ncard := by
    have h := Graph.sum_degree_eq_two_mul_ncard hV hE
    rw [Finset.sum_congr rfl (fun x hx => hreg x (hV.mem_toFinset.1 hx)), Finset.sum_const,
      smul_eq_mul] at h
    rw [Set.ncard_eq_toFinset_card _ hV]
    linarith
  have hX : 2 * E(Meredith.expansion G π).ncard = d * V(Meredith.expansion G π).ncard := by
    have h := Graph.sum_degree_eq_two_mul_ncard hVexp hEexp
    rw [Finset.sum_congr rfl (fun x hx => hdeg x (hVexp.mem_toFinset.1 hx)), Finset.sum_const,
      smul_eq_mul] at h
    rw [Set.ncard_eq_toFinset_card _ hVexp]
    linarith
  have hVcard := expansion_vertexSet_ncard' π hV
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * d - 1 := ⟨_, rfl⟩
  have hsum : d + (d - 1) = k := by omega
  have hV' : V(Meredith.expansion G π).ncard = k * V(G).ncard := by
    rw [hVcard, ← hsum]
    ring
  have hE' : 2 * E(Meredith.expansion G π).ncard = 2 * (k * E(G).ncard) := by
    calc 2 * E(Meredith.expansion G π).ncard = d * V(Meredith.expansion G π).ncard := hX
      _ = k * (d * V(G).ncard) := by rw [hV']; ring
      _ = k * (2 * E(G).ncard) := by rw [hG]
      _ = 2 * (k * E(G).ncard) := by ring
  refine ⟨inferInstance, hdeg, ?_, ?_⟩
  · rw [← hk]
    exact hV'
  · rw [← hk]
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) hE'

/-- The vertex type of a regular replacement stage has `48 t^2 + 3` elements. -/
theorem vertex_card_full (t : ℕ) :
    Fintype.card (RegularReplacement.Vertex t) = 48 * t ^ 2 + 3 := by
  simp only [RegularReplacement.Vertex, RegularReplacement.SeedEdge, RegularReplacement.Port,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- Auxiliary: every element of the vertex type is a vertex of the full replacement graph. -/
theorem full_vertexSet_univ (t : ℕ) (ht : 0 < t) :
    V(RegularReplacement.full t ht) = Set.univ := by
  ext v
  exact ⟨fun _ => Set.mem_univ v, fun _ => RegularReplacement.full_vertex_mem v⟩

/-- Section 9: the graph `G_t*` of `thm:simple-regular-large-index` has order `48 t^2 + 3`. -/
theorem full_order (t : ℕ) (ht : 0 < t) :
    V(RegularReplacement.full t ht).ncard = 48 * t ^ 2 + 3 := by
  rw [full_vertexSet_univ t ht, Set.ncard_univ, Nat.card_eq_fintype_card, vertex_card_full]

/-- The right-hand side of `thm:conflict-ecd-bound`. -/
noncomputable def conflictBound (G : Graph α β) (hg : ∃ n : ℕ, EvenCycleLengthOccurs G n) (Δ : ℕ) :
    ℕ :=
  min ⌊(1 + Real.sqrt (1 + 4 * (sparseStatistic G : ℝ))) / 2⌋₊
    (min (E(G).ncard / evenGirth hg) (parityPaletteBound Δ E(G).ncard))

/-- Auxiliary: a closed walk of length four through four distinct vertices, using four distinct
edges, is an elementary cycle of length four. -/
private theorem exists_cycle_four_of_links {G : Graph α β} {a b c d : α} {e₁ e₂ e₃ e₄ : β}
    (h₁ : G.IsLink e₁ a b) (h₂ : G.IsLink e₂ b c) (h₃ : G.IsLink e₃ c d)
    (h₄ : G.IsLink e₄ d a) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (he₁₂ : e₁ ≠ e₂) (he₁₃ : e₁ ≠ e₃) (he₁₄ : e₁ ≠ e₄)
    (he₂₃ : e₂ ≠ e₃) (he₂₄ : e₂ ≠ e₄) (he₃₄ : e₃ ≠ e₄) :
    ∃ C : Graph.Walk.Cycle (G := G), C.walk.length = 4 := by
  refine ⟨⟨⟨a, .cons e₁ h₁ (.cons e₂ h₂ (.cons e₃ h₃ (.cons e₄ h₄ (.nil a)))),
    by simp [Graph.Walk.length], ?_⟩, ?_⟩, by simp [Graph.Walk.length]⟩
  · simp [Graph.Walk.IsTrail, Graph.Walk.edges, he₁₂, he₁₃, he₁₄, he₂₃, he₂₄, he₃₄]
  · simp [Graph.Walk.tails, hab, hac, had, hbc, hbd, hcd]

/-- Auxiliary: the full replacement graph has an elementary cycle of length four, inside the gadget
of the seed edge `(0, 0)`. -/
private theorem full_exists_four_cycle (t : ℕ) (ht : 0 < t) :
    ∃ C : Graph.Walk.Cycle (G := RegularReplacement.full t ht), C.walk.length = 4 := by
  have e0 : RegularReplacement.SeedEdge t := (0, ⟨0, by omega⟩)
  obtain ⟨p1, hp1⟩ : ∃ p : RegularReplacement.Port t, p = ⟨1, by omega⟩ := ⟨_, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ p : RegularReplacement.Port t, p = ⟨2, by omega⟩ := ⟨_, rfl⟩
  have hz : ∀ i j : RegularReplacement.Port t, (i : ℕ) ≠ 0 →
      (i, j) ≠ (RegularReplacement.zeroPort t ht, RegularReplacement.zeroPort t ht) := by
    intro i j hi h
    apply hi
    have := congrArg (fun x : RegularReplacement.Port t × RegularReplacement.Port t => (x.1 : ℕ)) h
    simpa [RegularReplacement.zeroPort] using this
  have hi1 : (p1 : ℕ) ≠ 0 := by simp [hp1]
  have hi2 : (p2 : ℕ) ≠ 0 := by simp [hp2]
  have hp12 : p1 ≠ p2 := by simp [hp1, hp2]
  have hp21 : p2 ≠ p1 := hp12.symm
  have h₁ := RegularReplacement.full_link_internal e0 p1 p1 (hz p1 p1 hi1)
  have h₂ := (RegularReplacement.full_link_internal e0 p2 p1 (hz p2 p1 hi2)).symm
  have h₃ := RegularReplacement.full_link_internal e0 p2 p2 (hz p2 p2 hi2)
  have h₄ := (RegularReplacement.full_link_internal e0 p1 p2 (hz p1 p2 hi1)).symm
  obtain ⟨C, hC⟩ := exists_cycle_four_of_links h₁ h₂ h₃ h₄
    (by simp) (by simp [hp12]) (by simp) (by simp) (by simp [hp12]) (by simp)
    (by simp [hp12]) (by simp [hp12]) (by simp [hp12]) (by simp [hp12])
    (by simp [hp21]) (by simp [hp21])
  exact ⟨C, hC⟩

/-- Auxiliary: distinct natural numbers below `n` have distinct residues in `ZMod n`. -/
private theorem zmod_natCast_ne {n a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    (a : ZMod n) ≠ (b : ZMod n) := by
  rw [ne_eq, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  exact hab

/-- Auxiliary: adjacency in the circulant `C_n(1,2)`. -/
private theorem circ12_adj_iff' {n : ℕ} (x y : ZMod n) :
    (SimpleGraph.circulantGraph ({1, 2} : Set (ZMod n))).Adj x y ↔
      x ≠ y ∧ (x - y = 1 ∨ x - y = 2 ∨ y - x = 1 ∨ y - x = 2) := by
  simp [SimpleGraph.circulantGraph, SimpleGraph.fromRel_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  tauto

/-- Auxiliary: the circulant `C_n(1,2)` (`n >= 7`) contains the elementary cycle `0,1,3,2`. -/
private theorem circ12_exists_four_cycle (n : ℕ) (hn : 7 ≤ n) :
    ∃ C : Graph.Walk.Cycle
        (G := Graph.ofSimpleGraph (SimpleGraph.circulantGraph ({1, 2} : Set (ZMod n)))),
      C.walk.length = 4 := by
  have hne : ∀ a b : ℕ, a < n → b < n → a ≠ b → ((a : ℕ) : ZMod n) ≠ ((b : ℕ) : ZMod n) :=
    fun a b ha hb hab => zmod_natCast_ne ha hb hab
  have h01 : (0 : ZMod n) ≠ 1 := by simpa using hne 0 1 (by omega) (by omega) (by omega)
  have h02 : (0 : ZMod n) ≠ 2 := by simpa using hne 0 2 (by omega) (by omega) (by omega)
  have h03 : (0 : ZMod n) ≠ 3 := by simpa using hne 0 3 (by omega) (by omega) (by omega)
  have h12 : (1 : ZMod n) ≠ 2 := by simpa using hne 1 2 (by omega) (by omega) (by omega)
  have h13 : (1 : ZMod n) ≠ 3 := by simpa using hne 1 3 (by omega) (by omega) (by omega)
  have h32 : (3 : ZMod n) ≠ 2 := by simpa using hne 3 2 (by omega) (by omega) (by omega)
  have hadj01 : (SimpleGraph.circulantGraph ({1, 2} : Set (ZMod n))).Adj 0 1 :=
    (circ12_adj_iff' _ _).2 ⟨h01, Or.inr (Or.inr (Or.inl (by ring)))⟩
  have hadj13 : (SimpleGraph.circulantGraph ({1, 2} : Set (ZMod n))).Adj 1 3 :=
    (circ12_adj_iff' _ _).2 ⟨h13, Or.inr (Or.inr (Or.inr (by ring)))⟩
  have hadj32 : (SimpleGraph.circulantGraph ({1, 2} : Set (ZMod n))).Adj 3 2 :=
    (circ12_adj_iff' _ _).2 ⟨h32, Or.inl (by ring)⟩
  have hadj20 : (SimpleGraph.circulantGraph ({1, 2} : Set (ZMod n))).Adj 2 0 :=
    (circ12_adj_iff' _ _).2 ⟨h02.symm, Or.inr (Or.inl (by ring))⟩
  have h₁ : (Graph.ofSimpleGraph (SimpleGraph.circulantGraph ({1, 2} : Set (ZMod n)))).IsLink
      s(0, 1) 0 1 := by
    rw [Graph.ofSimpleGraph_isLink]
    exact ⟨rfl, (SimpleGraph.mem_edgeSet _).2 hadj01⟩
  have h₂ : (Graph.ofSimpleGraph (SimpleGraph.circulantGraph ({1, 2} : Set (ZMod n)))).IsLink
      s(1, 3) 1 3 := by
    rw [Graph.ofSimpleGraph_isLink]
    exact ⟨rfl, (SimpleGraph.mem_edgeSet _).2 hadj13⟩
  have h₃ : (Graph.ofSimpleGraph (SimpleGraph.circulantGraph ({1, 2} : Set (ZMod n)))).IsLink
      s(3, 2) 3 2 := by
    rw [Graph.ofSimpleGraph_isLink]
    exact ⟨rfl, (SimpleGraph.mem_edgeSet _).2 hadj32⟩
  have h₄ : (Graph.ofSimpleGraph (SimpleGraph.circulantGraph ({1, 2} : Set (ZMod n)))).IsLink
      s(2, 0) 2 0 := by
    rw [Graph.ofSimpleGraph_isLink]
    exact ⟨rfl, (SimpleGraph.mem_edgeSet _).2 hadj20⟩
  obtain ⟨C, hC⟩ := exists_cycle_four_of_links h₁ h₂ h₃ h₄ h01 h03 h02 h13 h12 h32
    (by simp [h01, h03]) (by simp [h03, h02])
    (by simp [h02, h12]) (by simp [h13, h12])
    (by simp [h12, h01.symm]) (by simp [h32, h03.symm])
  exact ⟨C, hC⟩

/-- Auxiliary: the conflict bound of `C_n(1,2)` (`n >= 7`) lies within `1` of `√(2n)`. -/
private theorem circ12_conflict_sandwich (n : ℕ) (hn : 7 ≤ n)
    (hg : ∃ l : ℕ, EvenCycleLengthOccurs
      (Graph.ofSimpleGraph (SimpleGraph.circulantGraph ({1, 2} : Set (ZMod n)))) l) :
    Real.sqrt (2 * (n : ℝ)) - 1 ≤
        (conflictBound (Graph.ofSimpleGraph (SimpleGraph.circulantGraph ({1, 2} : Set (ZMod n))))
          hg 4 : ℝ) ∧
      (conflictBound (Graph.ofSimpleGraph (SimpleGraph.circulantGraph ({1, 2} : Set (ZMod n))))
          hg 4 : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) + 1 := by
  have : NeZero n := ⟨by omega⟩
  have hVuniv : V(Graph.ofSimpleGraph (SimpleGraph.circulantGraph ({1, 2} : Set (ZMod n)))) =
      Set.univ := by
    simp
  have hVfin : V(Graph.ofSimpleGraph (SimpleGraph.circulantGraph ({1, 2} : Set (ZMod n)))).Finite := by
    rw [hVuniv]
    exact Set.finite_univ
  have hEfin : E(Graph.ofSimpleGraph (SimpleGraph.circulantGraph ({1, 2} : Set (ZMod n)))).Finite :=
    Set.toFinite _
  have : (Graph.ofSimpleGraph (SimpleGraph.circulantGraph ({1, 2} : Set (ZMod n)))).Loopless :=
    ⟨fun e x hl => Graph.ofSimpleGraph_not_isLoopAt _ e x hl⟩
  have hne : ∀ a b : ℕ, a < n → b < n → a ≠ b → ((a : ℕ) : ZMod n) ≠ ((b : ℕ) : ZMod n) :=
    fun a b ha hb hab => zmod_natCast_ne ha hb hab
  have h1 : (1 : ZMod n) ≠ 0 := by simpa using hne 1 0 (by omega) (by omega) (by omega)
  have h2 : (2 : ZMod n) ≠ 0 := by simpa using hne 2 0 (by omega) (by omega) (by omega)
  have h3 : (3 : ZMod n) ≠ 0 := by simpa using hne 3 0 (by omega) (by omega) (by omega)
  have h4 : (4 : ZMod n) ≠ 0 := by simpa using hne 4 0 (by omega) (by omega) (by omega)
  have h12 : (1 : ZMod n) ≠ 2 := by simpa using hne 1 2 (by omega) (by omega) (by omega)
  have hdeg : ∀ v : ZMod n,
      (Graph.ofSimpleGraph (SimpleGraph.circulantGraph ({1, 2} : Set (ZMod n)))).degree v = 4 := by
    intro v
    rw [Graph.degree_ofSimpleGraph]
    exact twoStepCirculant_degree n 1 2 h1 h2 h12
      (fun h => h3 (by linear_combination h)) (fun h => h2 (by linear_combination h))
      (fun h => h4 (by linear_combination h)) v
  have hVcard : V(Graph.ofSimpleGraph (SimpleGraph.circulantGraph ({1, 2} : Set (ZMod n)))).ncard
      = n := by
    rw [hVuniv, Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card]
  have hE : E(Graph.ofSimpleGraph (SimpleGraph.circulantGraph ({1, 2} : Set (ZMod n)))).ncard
      = 2 * n := by
    have h := Graph.sum_degree_eq_two_mul_ncard hVfin hEfin
    rw [Finset.sum_congr rfl (fun x _ => hdeg x), Finset.sum_const, smul_eq_mul] at h
    have hc : hVfin.toFinset.card = n := by
      rw [← Set.ncard_eq_toFinset_card _ hVfin, hVcard]
    rw [hc] at h
    omega
  have hS : sparseStatistic
      (Graph.ofSimpleGraph (SimpleGraph.circulantGraph ({1, 2} : Set (ZMod n)))) = 2 * n := by
    unfold sparseStatistic
    rw [finsum_eq_sum_of_fintype]
    have hterm : ∀ v : ZMod n,
        (Graph.ofSimpleGraph (SimpleGraph.circulantGraph ({1, 2} : Set (ZMod n)))).degree v / 2 *
          ((Graph.ofSimpleGraph (SimpleGraph.circulantGraph ({1, 2} : Set (ZMod n)))).degree v / 2
            - 1) = 2 := by
      intro v
      simp [hdeg v]
    rw [Finset.sum_congr rfl (fun v _ => hterm v), Finset.sum_const, Finset.card_univ,
      smul_eq_mul, ZMod.card]
    ring
  have key : conflictBound
      (Graph.ofSimpleGraph (SimpleGraph.circulantGraph ({1, 2} : Set (ZMod n)))) hg 4 =
      min ⌊(1 + Real.sqrt (1 + 4 * (2 * (n : ℝ)))) / 2⌋₊
        (min ((2 * n) / evenGirth hg) (parityPaletteBound 4 (2 * n))) := by
    unfold conflictBound
    rw [hS, hE]
    push_cast
    rfl
  have hr0 : 0 ≤ Real.sqrt (2 * (n : ℝ)) := Real.sqrt_nonneg _
  have hr2 : Real.sqrt (2 * (n : ℝ)) ^ 2 = 2 * n := Real.sq_sqrt (by positivity)
  have hsl : 2 * Real.sqrt (2 * (n : ℝ)) ≤ Real.sqrt (1 + 4 * (2 * (n : ℝ))) :=
    (Real.le_sqrt (by positivity) (by positivity)).2 (by nlinarith)
  have hsu : Real.sqrt (1 + 4 * (2 * (n : ℝ))) ≤ 2 * Real.sqrt (2 * (n : ℝ)) + 1 :=
    (Real.sqrt_le_left (by positivity)).2 (by nlinarith)
  have hqr : ((Nat.sqrt (2 * n) : ℕ) : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := by
    have := Real.nat_sqrt_le_real_sqrt (a := 2 * n)
    push_cast at this
    exact this
  have hrq : Real.sqrt (2 * (n : ℝ)) < (Nat.sqrt (2 * n) : ℝ) + 1 := by
    have := Real.real_sqrt_lt_nat_sqrt_succ (a := 2 * n)
    push_cast at this
    exact this
  have hq1 : 1 ≤ Nat.sqrt (2 * n) := Nat.sqrt_pos.2 (by omega)
  have hq_sq : Nat.sqrt (2 * n) * Nat.sqrt (2 * n) ≤ 2 * n := Nat.sqrt_le (2 * n)
  have hq_half : 2 * Nat.sqrt (2 * n) ≤ n := by
    by_contra hcon
    have h' : n + 1 ≤ 2 * Nat.sqrt (2 * n) := by omega
    nlinarith [Nat.mul_le_mul h' h']
  have hq4 : Nat.sqrt (2 * n) * 4 ≤ 2 * n := by omega
  have hT1 : Nat.sqrt (2 * n) ≤ ⌊(1 + Real.sqrt (1 + 4 * (2 * (n : ℝ)))) / 2⌋₊ :=
    Nat.le_floor (by linarith)
  have hT2 : Nat.sqrt (2 * n) ≤ 2 * n / evenGirth hg := by
    have hg4 : evenGirth hg ≤ 4 := by
      obtain ⟨C, hC⟩ := circ12_exists_four_cycle n hn
      have := evenGirth_min hg C ⟨2, by omega⟩
      omega
    calc Nat.sqrt (2 * n) ≤ 2 * n / 4 := (Nat.le_div_iff_mul_le (by norm_num)).2 hq4
      _ ≤ 2 * n / evenGirth hg := Nat.div_le_div_left hg4 (evenGirth_pos hg)
  have hcost : parityEdgeCost (Nat.sqrt (2 * n)) 4 ≤ 2 * n := by
    unfold parityEdgeCost
    have hc : (Nat.sqrt (2 * n) - 1) ⌈/⌉ (4 - 2) = Nat.sqrt (2 * n) / 2 := by
      rw [show (4 : ℕ) - 2 = 2 from rfl, Nat.ceilDiv_eq_add_pred_div]
      omega
    rw [hc]
    have h2' : 2 * (Nat.sqrt (2 * n) / 2) ≤ Nat.sqrt (2 * n) := by omega
    calc 2 * Nat.sqrt (2 * n) * (Nat.sqrt (2 * n) / 2)
        = Nat.sqrt (2 * n) * (2 * (Nat.sqrt (2 * n) / 2)) := by ring
      _ ≤ Nat.sqrt (2 * n) * Nat.sqrt (2 * n) := Nat.mul_le_mul_left _ h2'
      _ ≤ 2 * n := hq_sq
  have hT3 : Nat.sqrt (2 * n) ≤ parityPaletteBound 4 (2 * n) :=
    (parityPaletteBound_spec (le_refl 4) hq1).2 hcost
  rw [key]
  constructor
  · calc Real.sqrt (2 * (n : ℝ)) - 1 ≤ (Nat.sqrt (2 * n) : ℝ) := by linarith
      _ ≤ _ := by exact_mod_cast le_min hT1 (le_min hT2 hT3)
  · calc _ ≤ (⌊(1 + Real.sqrt (1 + 4 * (2 * (n : ℝ)))) / 2⌋₊ : ℝ) := by
          exact_mod_cast min_le_left _ _
      _ ≤ (1 + Real.sqrt (1 + 4 * (2 * (n : ℝ)))) / 2 := Nat.floor_le (by positivity)
      _ ≤ Real.sqrt (2 * (n : ℝ)) + 1 := by linarith

/-- For the graphs `G_t*` the conflict bound grows quadratically with `t`. -/
theorem conflictBound_full_quadratic :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (t : ℕ) (ht : 0 < t)
      (hg : ∃ n : ℕ, EvenCycleLengthOccurs (RegularReplacement.full t ht) n),
      c * (t : ℝ) ^ 2 ≤ conflictBound (RegularReplacement.full t ht) hg (4 * t) ∧
        (conflictBound (RegularReplacement.full t ht) hg (4 * t) : ℝ) ≤ C * (t : ℝ) ^ 2 := by
  refine ⟨1, 15, one_pos, by norm_num, ?_⟩
  intro t ht hg
  have hfull := RegularReplacement.full_theorem18 t ht
  have hVfin : V(RegularReplacement.full t ht).Finite := RegularReplacement.full_finite_vertices t ht
  have hEfin : E(RegularReplacement.full t ht).Finite := RegularReplacement.full_finite_edges t ht
  have : (RegularReplacement.full t ht).Loopless := inferInstance
  have hdeg : ∀ v : RegularReplacement.Vertex t, (RegularReplacement.full t ht).degree v = 4 * t :=
    fun v => hfull.2.1 v (by rw [full_vertexSet_univ t ht]; exact Set.mem_univ v)
  have hN := full_order t ht
  obtain ⟨E, hEdef⟩ : ∃ E : ℕ, E = 2 * t * (48 * t ^ 2 + 3) := ⟨_, rfl⟩
  have hE : E(RegularReplacement.full t ht).ncard = E := by
    have h := Graph.sum_degree_eq_two_mul_ncard hVfin hEfin
    rw [Finset.sum_congr rfl (fun x _ => hdeg x), Finset.sum_const, smul_eq_mul] at h
    have hc : hVfin.toFinset.card = 48 * t ^ 2 + 3 := by
      rw [← Set.ncard_eq_toFinset_card _ hVfin, hN]
    rw [hc] at h
    have h2 : 2 * E(RegularReplacement.full t ht).ncard = 2 * E := by
      rw [← h, hEdef]
      ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h2
  obtain ⟨S, hSdef⟩ : ∃ S : ℕ, S = (48 * t ^ 2 + 3) * (2 * t * (2 * t - 1)) := ⟨_, rfl⟩
  have hS : sparseStatistic (RegularReplacement.full t ht) = S := by
    unfold sparseStatistic
    rw [finsum_eq_sum_of_fintype, hSdef]
    have hterm : ∀ v : RegularReplacement.Vertex t,
        (RegularReplacement.full t ht).degree v / 2 *
          ((RegularReplacement.full t ht).degree v / 2 - 1) = 2 * t * (2 * t - 1) := by
      intro v
      have e : 4 * t / 2 = 2 * t := by omega
      rw [hdeg v, e]
    rw [Finset.sum_congr rfl (fun v _ => hterm v), Finset.sum_const, Finset.card_univ,
      smul_eq_mul, vertex_card_full]
  have key : conflictBound (RegularReplacement.full t ht) hg (4 * t) =
      min ⌊(1 + Real.sqrt (1 + 4 * (S : ℝ))) / 2⌋₊
        (min (E / evenGirth hg) (parityPaletteBound (4 * t) E)) := by
    unfold conflictBound
    rw [hS, hE]
  have hk1 : t ≤ 2 * t - 1 := by omega
  have hk2 : 2 * t - 1 ≤ 2 * t := by omega
  have hS1 : 96 * t ^ 4 ≤ S := by
    rw [hSdef]
    calc 96 * t ^ 4 = (48 * t ^ 2) * (2 * t * t) := by ring
      _ ≤ (48 * t ^ 2 + 3) * (2 * t * (2 * t - 1)) :=
        Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.mul_le_mul_left _ hk1)
  have hS2 : S ≤ 204 * t ^ 4 := by
    have h51 : 48 * t ^ 2 + 3 ≤ 51 * t ^ 2 := by nlinarith
    rw [hSdef]
    calc (48 * t ^ 2 + 3) * (2 * t * (2 * t - 1)) ≤ (51 * t ^ 2) * (2 * t * (2 * t)) :=
        Nat.mul_le_mul h51 (Nat.mul_le_mul_left _ hk2)
      _ = 204 * t ^ 4 := by ring
  have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht
  have hSr1 : 96 * (t : ℝ) ^ 4 ≤ S := by exact_mod_cast hS1
  have hSr2 : (S : ℝ) ≤ 204 * (t : ℝ) ^ 4 := by exact_mod_cast hS2
  have ht4 : (1 : ℝ) ≤ (t : ℝ) ^ 4 := one_le_pow₀ ht1
  have ht2 : (1 : ℝ) ≤ (t : ℝ) ^ 2 := one_le_pow₀ ht1
  have hsq_lo : 2 * (t : ℝ) ^ 2 ≤ Real.sqrt (1 + 4 * (S : ℝ)) :=
    (Real.le_sqrt (by positivity) (by positivity)).2 (by nlinarith)
  have hsq_hi : Real.sqrt (1 + 4 * (S : ℝ)) ≤ 29 * (t : ℝ) ^ 2 :=
    (Real.sqrt_le_left (by positivity)).2 (by nlinarith)
  have hg4 : evenGirth hg ≤ 4 := by
    obtain ⟨C, hC⟩ := full_exists_four_cycle t ht
    have := evenGirth_min hg C ⟨2, by omega⟩
    omega
  have hgpos : 0 < evenGirth hg := evenGirth_pos hg
  have hT1 : t ^ 2 ≤ ⌊(1 + Real.sqrt (1 + 4 * (S : ℝ))) / 2⌋₊ :=
    Nat.le_floor (by push_cast; linarith)
  have hT2 : t ^ 2 ≤ E / evenGirth hg := by
    rw [Nat.le_div_iff_mul_le hgpos]
    have h1 : t ^ 2 * evenGirth hg ≤ t ^ 2 * 4 := Nat.mul_le_mul_left _ hg4
    have h2 : t ^ 2 * 4 ≤ E := by
      rw [hEdef]
      nlinarith
    exact le_trans h1 h2
  have hcost : parityEdgeCost (t ^ 2) (4 * t) ≤ E := by
    unfold parityEdgeCost
    have hc : (t ^ 2 - 1) ⌈/⌉ (4 * t - 2) ≤ t := by
      rw [ceilDiv_le_iff_le_mul (by omega : 0 < 4 * t - 2)]
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      have e : 4 * (s + 1) - 2 = 4 * s + 2 := by omega
      rw [e, Nat.sub_le_iff_le_add]
      nlinarith
    calc 2 * t ^ 2 * ((t ^ 2 - 1) ⌈/⌉ (4 * t - 2)) ≤ 2 * t ^ 2 * t := Nat.mul_le_mul_left _ hc
      _ = 2 * t ^ 3 := by ring
      _ ≤ E := by
        rw [hEdef]
        nlinarith
  have hT3 : t ^ 2 ≤ parityPaletteBound (4 * t) E :=
    (parityPaletteBound_spec (by omega) (Nat.one_le_pow _ _ ht)).2 hcost
  rw [key]
  constructor
  · rw [one_mul]
    exact_mod_cast le_min hT1 (le_min hT2 hT3)
  · calc _ ≤ (⌊(1 + Real.sqrt (1 + 4 * (S : ℝ))) / 2⌋₊ : ℝ) := by
          exact_mod_cast min_le_left _ _
      _ ≤ (1 + Real.sqrt (1 + 4 * (S : ℝ))) / 2 := Nat.floor_le (by positivity)
      _ ≤ 15 * (t : ℝ) ^ 2 := by linarith

/-- For the circulants `C_n(1,2)`, `n = 2m + 7`, the conflict bound is asymptotic to `√(2n)`. -/
theorem conflictBound_circulant_one_two
    (hg : ∀ m : ℕ, ∃ l : ℕ, EvenCycleLengthOccurs
      (ofSimpleGraph (SimpleGraph.circulantGraph ({1, 2} : Set (ZMod (2 * m + 7))))) l) :
    Tendsto (fun m : ℕ => (conflictBound
      (ofSimpleGraph (SimpleGraph.circulantGraph ({1, 2} : Set (ZMod (2 * m + 7))))) (hg m) 4 : ℝ) /
        Real.sqrt (2 * (2 * m + 7))) atTop (nhds 1) := by
  have hb : ∀ m : ℕ,
      1 - 1 / Real.sqrt (2 * (2 * (m : ℝ) + 7)) ≤
          (conflictBound
            (ofSimpleGraph (SimpleGraph.circulantGraph ({1, 2} : Set (ZMod (2 * m + 7)))))
            (hg m) 4 : ℝ) / Real.sqrt (2 * (2 * (m : ℝ) + 7)) ∧
        (conflictBound
            (ofSimpleGraph (SimpleGraph.circulantGraph ({1, 2} : Set (ZMod (2 * m + 7)))))
            (hg m) 4 : ℝ) / Real.sqrt (2 * (2 * (m : ℝ) + 7)) ≤
          1 + 1 / Real.sqrt (2 * (2 * (m : ℝ) + 7)) := by
    intro m
    obtain ⟨h1, h2⟩ := circ12_conflict_sandwich (2 * m + 7) (by omega) (hg m)
    push_cast at h1 h2
    have hpos : 0 < Real.sqrt (2 * (2 * (m : ℝ) + 7)) := Real.sqrt_pos.2 (by positivity)
    have hne := hpos.ne'
    constructor
    · rw [le_div_iff₀ hpos]
      have e : (1 - 1 / Real.sqrt (2 * (2 * (m : ℝ) + 7))) * Real.sqrt (2 * (2 * (m : ℝ) + 7))
          = Real.sqrt (2 * (2 * (m : ℝ) + 7)) - 1 := by
        field_simp
      linarith
    · rw [div_le_iff₀ hpos]
      have e : (1 + 1 / Real.sqrt (2 * (2 * (m : ℝ) + 7))) * Real.sqrt (2 * (2 * (m : ℝ) + 7))
          = Real.sqrt (2 * (2 * (m : ℝ) + 7)) + 1 := by
        field_simp
      linarith
  have hlin : Tendsto (fun m : ℕ => 2 * (2 * (m : ℝ) + 7)) atTop atTop := by
    refine Filter.tendsto_atTop_atTop.2 (fun b => ⟨⌈b⌉₊, fun m hm => ?_⟩)
    have h1 : b ≤ (⌈b⌉₊ : ℝ) := Nat.le_ceil b
    have h2 : (⌈b⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h3 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hsqrt : Tendsto (fun m : ℕ => Real.sqrt (2 * (2 * (m : ℝ) + 7))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlin
  have hlim : Tendsto (fun m : ℕ => 1 / Real.sqrt (2 * (2 * (m : ℝ) + 7))) atTop (nhds 0) := by
    have := tendsto_inv_atTop_zero.comp hsqrt
    refine this.congr (fun m => ?_)
    simp [one_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun m : ℕ => 1 - 1 / Real.sqrt (2 * (2 * (m : ℝ) + 7)))
    (h := fun m : ℕ => 1 + 1 / Real.sqrt (2 * (2 * (m : ℝ) + 7)))
    ?_ ?_ (fun m => (hb m).1) (fun m => (hb m).2)
  · have := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1)).sub hlim
    simpa using this
  · have := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1)).add hlim
    simpa using this

end MECD
