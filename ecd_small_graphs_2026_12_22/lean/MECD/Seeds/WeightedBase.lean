module

public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Set.Card
public import Cubic.Multigraph.Connectivity
public import Cubic.Multigraph.Degree
public import MECD.Core
public import MECD.Seeds.Petersen

@[expose] public section

/-!
# The weighted Petersen base multigraph

On the ten vertices `Fin 10` of the Petersen incidence graph, pair `p : Fin 15` joins the two ends
`pairEnds p` (see `MECD/Seeds/Petersen.lean`). The weighted base `wbase w` has `w p` parallel edges
`⟨p, i⟩`, `i : Fin (w p)`, for each pair `p`, so an edge is incident with exactly the two ends of its
pair. This file gives its loopless property, a closed degree formula, the size of edge boundaries,
and the colour-class lemmas for proper edge colourings with all degrees equal to `N`.
-/

namespace MECD.Seeds

open Graph

/-- The incidence relation of the weighted base: the edge `e` joins the two ends of its pair, in
either order. -/
def PairLink {w : Fin 15 → ℕ} (e : Σ p : Fin 15, Fin (w p)) (x y : Fin 10) : Prop :=
  (x, y) = pairEnds e.1 ∨ (y, x) = pairEnds e.1

/-- Swapping the ends of a pair edge keeps it a pair edge. -/
theorem pairLink_comm {w : Fin 15 → ℕ} {e : Σ p : Fin 15, Fin (w p)} {x y : Fin 10}
    (h : PairLink e x y) : PairLink e y x :=
  Or.symm h

/-- A pair edge has at most one end pair: two of its incidences share an end. -/
theorem pairLink_eq_or {w : Fin 15 → ℕ} {e : Σ p : Fin 15, Fin (w p)} {x y v u : Fin 10}
    (h1 : PairLink e x y) (h2 : PairLink e v u) : x = v ∨ x = u := by
  unfold PairLink at h1 h2
  generalize pairEnds e.1 = q at h1 h2
  obtain ⟨a, b⟩ := q
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp only [Prod.mk.injEq] at h1 h2
  · exact Or.inl (h1.1.trans h2.1.symm)
  · exact Or.inr (h1.1.trans h2.1.symm)
  · exact Or.inr (h1.2.trans h2.2.symm)
  · exact Or.inl (h1.2.trans h2.2.symm)

/-- The weighted Petersen base on `Fin 10`: pair `p` carries `w p` parallel edges `⟨p, i⟩`, all
joining the two ends `pairEnds p`. Every vertex is in the vertex set. -/
def wbase (w : Fin 15 → ℕ) : Graph (Fin 10) (Σ p : Fin 15, Fin (w p)) where
  vertexSet := Set.univ
  IsLink := PairLink
  isLink_symm := fun _ _ => ⟨fun _ _ h => pairLink_comm h⟩
  eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h1 h2 => pairLink_eq_or h1 h2
  left_mem_of_isLink := fun _ _ _ _ => Set.mem_univ _

/-- The link relation of the weighted base is the pair relation. -/
@[simp]
theorem wbase_isLink_iff {w : Fin 15 → ℕ} {e : Σ p : Fin 15, Fin (w p)} {x y : Fin 10} :
    (wbase w).IsLink e x y ↔ (x, y) = pairEnds e.1 ∨ (y, x) = pairEnds e.1 :=
  Iff.rfl

/-- The weighted base has no loops, since the two ends of each pair are distinct. -/
instance wbase_loopless (w : Fin 15 → ℕ) : (wbase w).Loopless where
  not_isLoopAt e x h := by
    have h' : (x, x) = pairEnds e.1 ∨ (x, x) = pairEnds e.1 := h
    apply pairEnds_fst_ne_snd e.1
    rcases h' with h' | h'
    · exact (congrArg Prod.fst h').symm.trans (congrArg Prod.snd h')
    · exact (congrArg Prod.fst h').symm.trans (congrArg Prod.snd h')

/-- The vertex set of the weighted base is finite. -/
instance wbase_vertexSet_finite (w : Fin 15 → ℕ) : Finite V(wbase w) := by
  change Finite (Set.univ : Set (Fin 10))
  infer_instance

/-- The edge set of the weighted base is finite. -/
instance wbase_edgeSet_finite (w : Fin 15 → ℕ) : Finite E(wbase w) :=
  Subtype.finite

/-- An edge is incident with a vertex exactly when the vertex is an end of its pair. -/
theorem wbase_inc_iff {w : Fin 15 → ℕ} {e : Σ p : Fin 15, Fin (w p)} {v : Fin 10} :
    (wbase w).Inc e v ↔ v = (pairEnds e.1).1 ∨ v = (pairEnds e.1).2 := by
  constructor
  · rintro ⟨y, h | h⟩
    · exact Or.inl (congrArg Prod.fst h)
    · exact Or.inr (congrArg Prod.snd h)
  · rintro (h | h)
    · exact Exists.intro (pairEnds e.1).2 (Or.inl (Prod.ext h rfl))
    · exact Exists.intro (pairEnds e.1).1 (Or.inr (Prod.ext rfl h))

/-- Counting a subtype of a finite type by a decidable predicate. -/
theorem natCard_subtype_eq_card_filter {β : Type*} [Fintype β] (P : β → Prop) [DecidablePred P] :
    Nat.card {e // P e} = (Finset.univ.filter P).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The number of edges of the sigma type whose pair satisfies `Q`, as a sum over pairs. -/
theorem natCard_sigma_filter (w : Fin 15 → ℕ) (Q : Fin 15 → Prop) [DecidablePred Q] :
    Nat.card {e : Σ p : Fin 15, Fin (w p) // Q e.1} = ∑ p : Fin 15, if Q p then w p else 0 := by
  rw [natCard_subtype_eq_card_filter, Finset.card_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hq : Q p <;> simp [hq]

/-- The degree of a vertex is the number of incident edges, since there are no loops. -/
theorem wbase_degree_natCard (w : Fin 15 → ℕ) (v : Fin 10) :
    (wbase w).degree v = Nat.card {e : Σ p : Fin 15, Fin (w p) // (wbase w).Inc e v} := by
  have hloop : IsEmpty {e : Σ p : Fin 15, Fin (w p) // (wbase w).IsLoopAt e v} :=
    ⟨fun e => (wbase w).not_isLoopAt e.1 v e.2⟩
  have h0 : Nat.card {e : Σ p : Fin 15, Fin (w p) // (wbase w).IsLoopAt e v} = 0 := by
    have := hloop
    exact Nat.card_of_isEmpty
  unfold Graph.degree
  rw [h0, add_zero]

/-- Closed degree formula: the degree of `v` is the total weight of the pairs containing `v`. -/
theorem wbase_degree (w : Fin 15 → ℕ) (v : Fin 10) :
    (wbase w).degree v =
      ∑ p : Fin 15, if (v = (pairEnds p).1 ∨ v = (pairEnds p).2) then w p else 0 := by
  rw [wbase_degree_natCard,
    Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun e : Σ p : Fin 15, Fin (w p) => v = (pairEnds e.1).1 ∨ v = (pairEnds e.1).2)
      (fun _ => wbase_inc_iff))]
  exact natCard_sigma_filter w (fun p => v = (pairEnds p).1 ∨ v = (pairEnds p).2)

/-- An edge lies in the boundary of `S` exactly when its pair crosses `S`. -/
theorem wbase_mem_edgeBoundary_iff {w : Fin 15 → ℕ} {S : Set (Fin 10)}
    {e : Σ p : Fin 15, Fin (w p)} :
    e ∈ (wbase w).edgeBoundary S ↔ ((pairEnds e.1).1 ∈ S) ≠ ((pairEnds e.1).2 ∈ S) := by
  classical
  constructor
  · rintro ⟨x, hx, y, hy, h⟩ hEq
    rcases h with h | h
    · have h1 : x = (pairEnds e.1).1 := congrArg Prod.fst h
      have h2 : y = (pairEnds e.1).2 := congrArg Prod.snd h
      rw [← h1, ← h2] at hEq
      exact hy (by rw [← hEq]; exact hx)
    · have h1 : y = (pairEnds e.1).1 := congrArg Prod.fst h
      have h2 : x = (pairEnds e.1).2 := congrArg Prod.snd h
      rw [← h1, ← h2] at hEq
      exact hy (by rw [hEq]; exact hx)
  · intro hne
    show ∃ x ∈ S, ∃ y ∉ S, (wbase w).IsLink e x y
    by_cases h1 : (pairEnds e.1).1 ∈ S
    · have h2 : (pairEnds e.1).2 ∉ S := fun h2 => hne (by simp [h1, h2])
      exact ⟨(pairEnds e.1).1, h1, (pairEnds e.1).2, h2, Or.inl rfl⟩
    · have h2 : (pairEnds e.1).2 ∈ S := by
        by_contra h2
        exact hne (by simp [h1, h2])
      exact ⟨(pairEnds e.1).2, h2, (pairEnds e.1).1, h1, Or.inr rfl⟩

/-- The edge boundary of any vertex set of the weighted base is finite. -/
theorem wbase_edgeBoundary_finite (w : Fin 15 → ℕ) (S : Set (Fin 10)) :
    ((wbase w).edgeBoundary S).Finite :=
  Set.toFinite _

/-- The size of the edge boundary of `S` is the total weight of the pairs crossing `S`. -/
theorem wbase_edgeBoundary_ncard (w : Fin 15 → ℕ) (S : Set (Fin 10)) :
    ((wbase w).edgeBoundary S).ncard =
      ∑ p : Fin 15,
        @ite ℕ (((pairEnds p).1 ∈ S) ≠ ((pairEnds p).2 ∈ S))
          (Classical.propDecidable _) (w p) 0 := by
  classical
  rw [← Nat.card_coe_set_eq,
    Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun e : Σ p : Fin 15, Fin (w p) =>
        ((pairEnds e.1).1 ∈ S) ≠ ((pairEnds e.1).2 ∈ S))
      (fun _ => wbase_mem_edgeBoundary_iff))]
  rw [natCard_sigma_filter w (fun p => ((pairEnds p).1 ∈ S) ≠ ((pairEnds p).2 ∈ S))]
  apply Finset.sum_congr rfl
  intro p _hp
  by_cases h : ((pairEnds p).1 ∈ S) ≠ ((pairEnds p).2 ∈ S) <;> simp [h]

/-- Existence of an edge of colour `t` at each vertex, for a proper colouring with colours below
`N` on a base in which every vertex has degree `N`: the colours at `v` are a bijection onto
`range N`. -/
theorem wbase_exists_edge_colour (w : Fin 15 → ℕ) (c : (Σ p : Fin 15, Fin (w p)) → ℕ)
    (hc : MECD.ProperEdgeColoring (wbase w) c) (N : ℕ) (hlt : ∀ e, c e < N)
    (hdeg : ∀ v : Fin 10, (wbase w).degree v = N) (v : Fin 10) (t : ℕ) (ht : t < N) :
    ∃ e : Σ p : Fin 15, Fin (w p), (wbase w).Inc e v ∧ c e = t := by
  classical
  have key : ∀ E : Finset (Σ p : Fin 15, Fin (w p)), (∀ e, e ∈ E ↔ (wbase w).Inc e v) →
      E.card = N → ∃ e : Σ p : Fin 15, Fin (w p), (wbase w).Inc e v ∧ c e = t := by
    intro E hE hEcard
    have hinj : Set.InjOn c (E : Set (Σ p : Fin 15, Fin (w p))) := by
      intro e he f hf hcol
      by_contra hne
      exact hc v e f ((hE e).mp (Finset.mem_coe.mp he)) ((hE f).mp (Finset.mem_coe.mp hf))
        hne hcol
    have hsub : E.image c ⊆ Finset.range N := by
      intro x hx
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (hlt e)
    have heq : E.image c = Finset.range N :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_image_of_injOn hinj, hEcard, Finset.card_range])
    have htm : t ∈ E.image c := by
      rw [heq]
      exact Finset.mem_range.mpr ht
    obtain ⟨e, he, hce⟩ := Finset.mem_image.mp htm
    exact ⟨e, (hE e).mp he, hce⟩
  have h1 := wbase_degree_natCard w v
  rw [hdeg v] at h1
  have hcard : (Finset.univ.filter fun e : Σ p : Fin 15, Fin (w p) => (wbase w).Inc e v).card
      = N := by
    rw [h1, natCard_subtype_eq_card_filter]
  exact key (Finset.univ.filter fun e : Σ p : Fin 15, Fin (w p) => (wbase w).Inc e v)
    (fun e => by simp) hcard

/-- Colour-class lemma: in a proper colouring with colours below `N` on the weighted base, with all
degrees `N`, the pairs carrying colour `t` (any edge of that pair having colour `t`) meet every
vertex in exactly one pair. -/
theorem wbase_colour_class_card (w : Fin 15 → ℕ) (c : (Σ p : Fin 15, Fin (w p)) → ℕ)
    (hc : MECD.ProperEdgeColoring (wbase w) c) (N : ℕ) (hlt : ∀ e, c e < N)
    (hdeg : ∀ v : Fin 10, (wbase w).degree v = N) (t : ℕ) (ht : t < N) (v : Fin 10) :
    ((Finset.univ.filter fun p : Fin 15 => ∃ i : Fin (w p), c ⟨p, i⟩ = t).filter
      (fun p => (pairEnds p).1 = v ∨ (pairEnds p).2 = v)).card = 1 := by
  obtain ⟨e0, he0, hce0⟩ := wbase_exists_edge_colour w c hc N hlt hdeg v t ht
  rw [Finset.card_eq_one]
  refine ⟨e0.1, ?_⟩
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨i, hi⟩, hpv⟩
    have hinc : (wbase w).Inc ⟨p, i⟩ v := wbase_inc_iff.mpr (Or.imp Eq.symm Eq.symm hpv)
    have heq : (⟨p, i⟩ : Σ q : Fin 15, Fin (w q)) = e0 := by
      by_contra hne
      exact hc v _ _ hinc he0 hne (hi.trans hce0.symm)
    exact congrArg Sigma.fst heq
  · rintro rfl
    exact ⟨⟨e0.2, hce0⟩, Or.imp Eq.symm Eq.symm (wbase_inc_iff.mp he0)⟩

/-- Colour-count lemma: in a proper colouring with colours below `N` on the weighted base, the
colours of the parallel edges of one pair `p` are pairwise distinct, so exactly `w p` colours
below `N` occur on `p`. -/
theorem wbase_colour_count (w : Fin 15 → ℕ) (c : (Σ p : Fin 15, Fin (w p)) → ℕ)
    (hc : MECD.ProperEdgeColoring (wbase w) c) (N : ℕ) (hlt : ∀ e, c e < N) (p : Fin 15) :
    ((Finset.range N).filter fun t => ∃ i : Fin (w p), c ⟨p, i⟩ = t).card = w p := by
  classical
  have hinj : Function.Injective (fun i : Fin (w p) => c ⟨p, i⟩) := by
    intro i j hij
    by_contra hne
    have hne' : (⟨p, i⟩ : Σ q : Fin 15, Fin (w q)) ≠ ⟨p, j⟩ := fun h =>
      hne (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    have hi : (wbase w).Inc ⟨p, i⟩ (pairEnds p).1 := wbase_inc_iff.mpr (Or.inl rfl)
    have hj : (wbase w).Inc ⟨p, j⟩ (pairEnds p).1 := wbase_inc_iff.mpr (Or.inl rfl)
    exact hc _ _ _ hi hj hne' hij
  have himg : (Finset.univ.image fun i : Fin (w p) => c ⟨p, i⟩) =
      (Finset.range N).filter fun t => ∃ i : Fin (w p), c ⟨p, i⟩ = t := by
    ext t
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
      Finset.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨hlt _, i, rfl⟩
    · rintro ⟨_, i, rfl⟩
      exact ⟨i, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

end MECD.Seeds
