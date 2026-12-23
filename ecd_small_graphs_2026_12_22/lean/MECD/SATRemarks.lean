module

public import MECD.SATEncoding
public import MECD.PairedReductionCriterion
public import Cubic.Multigraph.OfSimpleGraphView
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import MECD.PrereqE4
public import Cubic.Multigraph.EvenCycleCounts
public import MECD.CycleProperties

@[expose] public section

/-!
# Remarks on the SAT encodings (Section "Algorithms")
-/

namespace MECD.SATEncoding

open Graph

variable {α β : Type*} {G : Graph α β}

/-- Clauses 1 and 2 with transitivity required only for pairwise adjacent edges. -/
structure LocalExistenceClauses (G : Graph α β) (s : Sym2 β → Bool) (p : β → Bool) : Prop where
  opposite : ∀ v e f, G.Inc e v → G.Inc f v → e ≠ f →
    (!s s(e, f) || !p e || !p f) = true ∧ (!s s(e, f) || p e || p f) = true
  partner : ∀ v e, G.Inc e v → ∃ f, G.Inc f v ∧ f ≠ e ∧ s s(e, f) = true
  transitive : ∀ e f g, e ≠ f → f ≠ g → e ≠ g → (∃ v, G.Inc e v ∧ G.Inc f v) →
    (∃ v, G.Inc f v ∧ G.Inc g v) → (∃ v, G.Inc e v ∧ G.Inc g v) →
    (!s s(e, f) || !s s(f, g) || s s(e, g)) = true

private theorem sym2_mem_edgeSet_iff {V : Type*} (H : SimpleGraph V) (a b : V) :
    s(a, b) ∈ H.edgeSet ↔ H.Adj a b :=
  Iff.rfl

/-! #### The 9-vertex example

The graph is the thesis graph (Chapter 2, figure `fig:ecd-local-failure`), whose vertices are the
labels `0, 1, 2, 3, 4, 8, 9, 10, 11`; here the labels `8, 9, 10, 11` are renamed to `5, 6, 7, 8`.
Its 18 edges are the closed walk `0,3,4,2,1,5,7,0,4,1,3,2,6,8,0` (14 edges) and the 4-cycle `5,6,7,8`.
The pairing of the edges at each vertex is the set of consecutive pairs along the walk and along the
4-cycle; parity alternates along each of these cycles, which have even length. -/

private def thesis9Walk : List (Sym2 (Fin 9)) :=
  [s(0, 3), s(3, 4), s(4, 2), s(2, 1), s(1, 5), s(5, 7), s(7, 0), s(0, 4), s(4, 1), s(1, 3),
    s(3, 2), s(2, 6), s(6, 8), s(8, 0)]

private def thesis9Cycle : List (Sym2 (Fin 9)) := [s(5, 6), s(6, 7), s(7, 8), s(8, 5)]

private def thesis9Edges : List (Sym2 (Fin 9)) := thesis9Walk ++ thesis9Cycle

private def thesis9AdjB (a b : Fin 9) : Bool :=
  decide (a ≠ b) && decide (s(a, b) ∈ thesis9Edges)

private theorem thesis9AdjB_comm : ∀ a b : Fin 9, thesis9AdjB a b = thesis9AdjB b a := by
  decide

/-- The 4-regular connected graph of order 9 (thesis graph with vertices renamed). -/
private def thesis9G : SimpleGraph (Fin 9) where
  Adj a b := thesis9AdjB a b = true
  symm := ⟨fun a b h => by rw [← thesis9AdjB_comm a b]; exact h⟩
  loopless := ⟨fun a h => by simp [thesis9AdjB] at h⟩

private instance thesis9G_decidable : DecidableRel thesis9G.Adj :=
  fun a b => inferInstanceAs (Decidable (thesis9AdjB a b = true))

private theorem thesis9_mem_iff : ∀ a b : Fin 9, s(a, b) ∈ thesis9Edges ↔ thesis9G.Adj a b := by
  decide +kernel

private theorem thesis9_degree_all : ∀ x : Fin 9, thesis9G.degree x = 4 := by
  decide +kernel

private theorem thesis9_degree : ∀ x : Fin 9, (ofSimpleGraph thesis9G).degree x = 4 := by
  intro x
  rw [Graph.degree_ofSimpleGraph]
  exact thesis9_degree_all x

private theorem thesis9G_connected : thesis9G.Connected := by
  have hA : ∀ a b : Fin 9, thesis9G.Adj a b → thesis9G.Reachable a b := fun a b h => h.reachable
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun w => ?_⟩
  fin_cases w
  · exact SimpleGraph.Reachable.refl _
  · exact (hA 0 4 (by decide)).trans (hA 4 1 (by decide))
  · exact (hA 0 4 (by decide)).trans (hA 4 2 (by decide))
  · exact hA 0 3 (by decide)
  · exact hA 0 4 (by decide)
  · exact ((hA 0 4 (by decide)).trans (hA 4 1 (by decide))).trans (hA 1 5 (by decide))
  · exact ((hA 0 4 (by decide)).trans (hA 4 2 (by decide))).trans (hA 2 6 (by decide))
  · exact hA 0 7 (by decide)
  · exact hA 0 8 (by decide)

private theorem thesis9_connected : (ofSimpleGraph thesis9G).Connected :=
  (SimpleGraph.Iso.connected_iff (Graph.toSimpleGraphOfSimpleGraphIso thesis9G)).mpr
    thesis9G_connected

/-! ##### The local clauses -/

/-- Consecutive pairs of edges along the walk and along the 4-cycle (both cyclically). -/
private def thesis9Consec : List (Sym2 (Fin 9) × Sym2 (Fin 9)) :=
  List.zip thesis9Walk (thesis9Walk.rotate 1) ++ List.zip thesis9Cycle (thesis9Cycle.rotate 1)

private def thesis9SRel (e f : Sym2 (Fin 9)) : Bool :=
  decide ((e, f) ∈ thesis9Consec) || decide ((f, e) ∈ thesis9Consec)

/-- `thesis9S s(e, f)` is true exactly when `e` and `f` are consecutive on the walk or on the cycle. -/
private def thesis9S : Sym2 (Sym2 (Fin 9)) → Bool :=
  Sym2.lift ⟨thesis9SRel, fun e f => by unfold thesis9SRel; exact Bool.or_comm _ _⟩

private def thesis9EvenEdges : List (Sym2 (Fin 9)) :=
  [s(0, 3), s(4, 2), s(1, 5), s(7, 0), s(4, 1), s(3, 2), s(6, 8), s(5, 6), s(7, 8)]

/-- The parity bit: the edges at even positions of the walk and of the cycle are `true`. -/
private def thesis9P (e : Sym2 (Fin 9)) : Bool := decide (e ∈ thesis9EvenEdges)

private theorem thesis9_core_opp : ∀ v : Fin 9, ∀ e ∈ thesis9Edges, ∀ f ∈ thesis9Edges,
    v ∈ e → v ∈ f → e ≠ f →
      ((!thesis9S s(e, f)) || (!thesis9P e) || (!thesis9P f)) = true ∧
        ((!thesis9S s(e, f)) || thesis9P e || thesis9P f) = true := by
  decide +kernel

private theorem thesis9_core_partner : ∀ v : Fin 9, ∀ e ∈ thesis9Edges, v ∈ e →
    ∃ f ∈ thesis9Edges, v ∈ f ∧ f ≠ e ∧ thesis9S s(e, f) = true := by
  decide +kernel

private theorem thesis9_core_trans : ∀ e ∈ thesis9Edges, ∀ f ∈ thesis9Edges, ∀ g ∈ thesis9Edges,
    e ≠ f → f ≠ g → e ≠ g →
    (∃ v : Fin 9, v ∈ e ∧ v ∈ f) → (∃ v : Fin 9, v ∈ f ∧ v ∈ g) →
    (∃ v : Fin 9, v ∈ e ∧ v ∈ g) →
    ((!thesis9S s(e, f)) || (!thesis9S s(f, g)) || thesis9S s(e, g)) = true := by
  decide +kernel

private theorem thesis9_edge_mem (e : Sym2 (Fin 9)) (he : e ∈ (ofSimpleGraph thesis9G).edgeSet) :
    e ∈ thesis9Edges := by
  induction e using Sym2.ind with
  | h a b => exact (thesis9_mem_iff a b).mpr ((sym2_mem_edgeSet_iff thesis9G _ _).mp he)

private theorem thesis9_mem_edge (e : Sym2 (Fin 9)) (he : e ∈ thesis9Edges) :
    e ∈ (ofSimpleGraph thesis9G).edgeSet := by
  induction e using Sym2.ind with
  | h a b => exact (thesis9_mem_iff a b).mp he

private theorem thesis9_local : LocalExistenceClauses (ofSimpleGraph thesis9G) thesis9S thesis9P := by
  refine ⟨?_, ?_, ?_⟩
  · intro v e f he hf hef
    exact thesis9_core_opp v e (thesis9_edge_mem e ((ofSimpleGraph_inc thesis9G).mp he).1) f
      (thesis9_edge_mem f ((ofSimpleGraph_inc thesis9G).mp hf).1) ((ofSimpleGraph_inc thesis9G).mp he).2
      ((ofSimpleGraph_inc thesis9G).mp hf).2 hef
  · intro v e he
    obtain ⟨f, hf, hvf, hne, hs⟩ := thesis9_core_partner v e
      (thesis9_edge_mem e ((ofSimpleGraph_inc thesis9G).mp he).1) ((ofSimpleGraph_inc thesis9G).mp he).2
    exact ⟨f, (ofSimpleGraph_inc thesis9G).mpr ⟨thesis9_mem_edge f hf, hvf⟩, hne, hs⟩
  · intro e f g hef hfg heg h1 h2 h3
    obtain ⟨v1, hv1, hv1'⟩ := h1
    obtain ⟨v2, hv2, hv2'⟩ := h2
    obtain ⟨v3, hv3, hv3'⟩ := h3
    exact thesis9_core_trans e (thesis9_edge_mem e ((ofSimpleGraph_inc thesis9G).mp hv1).1) f
      (thesis9_edge_mem f ((ofSimpleGraph_inc thesis9G).mp hv1').1) g
      (thesis9_edge_mem g ((ofSimpleGraph_inc thesis9G).mp hv2').1) hef hfg heg
      ⟨v1, ((ofSimpleGraph_inc thesis9G).mp hv1).2, ((ofSimpleGraph_inc thesis9G).mp hv1').2⟩
      ⟨v2, ((ofSimpleGraph_inc thesis9G).mp hv2).2, ((ofSimpleGraph_inc thesis9G).mp hv2').2⟩
      ⟨v3, ((ofSimpleGraph_inc thesis9G).mp hv3).2, ((ofSimpleGraph_inc thesis9G).mp hv3').2⟩

/-! ##### The 4-pole of the K_4 on `5, 6, 7, 8` -/

private def thesis9X : Fin 4 → Fin 9 := ![5, 6, 7, 8]
private def thesis9V : Fin 4 → Fin 9 := ![1, 2, 0, 0]
private def thesis9D : Fin 4 → Sym2 (Fin 9) := fun i => s(thesis9V i, thesis9X i)
private def thesis9K : Fin 4 → Fin 4 → Sym2 (Fin 9) := fun i j => s(thesis9X i, thesis9X j)

/-- The simple-graph view of `H` has the adjacency of `H`. -/
private theorem thesis9_ofSimple_adj (u v : Fin 9) :
    (ofSimpleGraph thesis9G).Adj u v ↔ thesis9G.Adj u v := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨rfl, hm⟩ := (ofSimpleGraph_isLink_iff thesis9G e u v).mp he
    exact (sym2_mem_edgeSet_iff thesis9G u v).mp hm
  · intro h
    exact ⟨s(u, v), (ofSimpleGraph_isLink_iff thesis9G _ u v).mpr
      ⟨rfl, (sym2_mem_edgeSet_iff thesis9G u v).mpr h⟩⟩

private theorem thesis9_V_adj : ∀ i : Fin 4, thesis9G.Adj (thesis9V i) (thesis9X i) := by
  decide +kernel

private theorem thesis9_K_adj : ∀ i j : Fin 4, i ≠ j → thesis9G.Adj (thesis9X i) (thesis9X j) := by
  decide +kernel

private theorem thesis9_X_inj : Function.Injective thesis9X := by decide +kernel

private theorem thesis9_D_inj : Function.Injective thesis9D := by decide +kernel

private theorem thesis9_K_inj : ∀ i j l m : Fin 4, i ≠ j → l ≠ m → thesis9K i j = thesis9K l m →
    (i = l ∧ j = m) ∨ (i = m ∧ j = l) := by
  decide +kernel

private theorem thesis9_V_ne_X : ∀ i j : Fin 4, thesis9V i ≠ thesis9X j := by decide +kernel

private theorem thesis9_closure : ∀ i : Fin 4, ∀ y : Fin 9, thesis9G.Adj (thesis9X i) y →
    (s(thesis9X i, y) = thesis9D i ∨ ∃ j : Fin 4, j ≠ i ∧ s(thesis9X i, y) = thesis9K i j) := by
  decide +kernel

private def thesis9FP : FourPoleData (ofSimpleGraph thesis9G) where
  X := thesis9X
  v := thesis9V
  d := thesis9D
  k := thesis9K
  X_injective := thesis9_X_inj
  d_link := fun i => (ofSimpleGraph_isLink_iff _ _ _ _).mpr
    ⟨rfl, (sym2_mem_edgeSet_iff thesis9G _ _).mpr (thesis9_V_adj i)⟩
  k_link := fun i j hij => (ofSimpleGraph_isLink_iff _ _ _ _).mpr
    ⟨rfl, (sym2_mem_edgeSet_iff thesis9G _ _).mpr (thesis9_K_adj i j hij)⟩
  k_comm := fun i j => Sym2.eq_swap
  v_ne_X := thesis9_V_ne_X
  closure := fun i e y h => by
    obtain ⟨rfl, hm⟩ := (ofSimpleGraph_isLink_iff _ _ _ _).mp h
    exact thesis9_closure i y ((sym2_mem_edgeSet_iff thesis9G _ _).mp hm)
  d_inj := thesis9_D_inj
  k_inj := thesis9_K_inj

/-- The non-dangling edges of the 4-pole's graph inside `{0, ..., 4}`. -/
private def thesis9T8 : Finset (Sym2 (Fin 9)) :=
  {s(0, 3), s(3, 4), s(2, 4), s(1, 2), s(0, 4), s(1, 4), s(1, 3), s(2, 3)}

private theorem thesis9_T8_sub : ∀ a b : Fin 9, thesis9G.Adj a b →
    ¬((∃ i : Fin 4, s(a, b) = thesis9D i) ∨ ∃ i j : Fin 4, i ≠ j ∧ s(a, b) = thesis9K i j) →
      s(a, b) ∈ thesis9T8 := by
  decide +kernel

private theorem thesis9_T8_wit : ∀ f ∈ thesis9T8, ∃ x y : Fin 9, f = s(x, y) ∧ thesis9G.Adj x y ∧
    ¬((∃ i : Fin 4, f = thesis9D i) ∨ ∃ i j : Fin 4, i ≠ j ∧ f = thesis9K i j) := by
  decide +kernel

/-- The edges of a paired reduction: the eight non-dangling edges inside `{0, ..., 4}` and the two
virtual edges. -/
private def thesis9Ten : Finset (Sym2 (Fin 9) ⊕ Bool) :=
  (thesis9T8.map ⟨Sum.inl, Sum.inl_injective⟩) ∪ {Sum.inr false, Sum.inr true}

private def thesis9Five : Finset (Fin 9) := {0, 1, 2, 3, 4}

private theorem thesis9_ten_card : thesis9Ten.card = 10 := by decide +kernel

private theorem thesis9_five_card : thesis9Five.card = 5 := by decide +kernel

private theorem thesis9_vertexSet (p q : Fin 4 × Fin 4) :
    (thesis9FP.reduced p q).vertexSet = ↑thesis9Five := by
  have key : ∀ x : Fin 9, ¬(∃ i : Fin 4, thesis9X i = x) ↔ x ∈ thesis9Five := by
    decide +kernel
  ext x
  rw [Finset.mem_coe]
  show x ∈ Set.univ \ Set.range thesis9X ↔ x ∈ thesis9Five
  simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_range]
  exact key x

private theorem thesis9_edgeSet (p q : Fin 4 × Fin 4) :
    (thesis9FP.reduced p q).edgeSet = ↑thesis9Ten := by
  ext e
  rw [Finset.mem_coe]
  rw [(thesis9FP.reduced p q).edge_mem_iff_exists_isLink e]
  rcases e with f | b
  · constructor
    · rintro ⟨x, y, hl⟩
      obtain ⟨⟨rfl, hm⟩, hnh⟩ := hl
      have hadj : thesis9G.Adj x y := (sym2_mem_edgeSet_iff thesis9G _ _).mp hm
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_map.mpr ⟨s(x, y),
        thesis9_T8_sub x y hadj hnh, rfl⟩))
    · intro hmem
      obtain ⟨a, ha, hfa⟩ := Finset.mem_map.mp (Finset.mem_union.mp hmem |>.resolve_right
        (by simp))
      have hfa' : a = f := Sum.inl_injective hfa
      subst hfa'
      obtain ⟨x, y, hxy, hadj, hnh⟩ := thesis9_T8_wit a ha
      exact ⟨x, y, ⟨(ofSimpleGraph_isLink_iff _ _ _ _).mpr
        ⟨hxy, by rw [hxy]; exact (sym2_mem_edgeSet_iff thesis9G _ _).mpr hadj⟩, hnh⟩⟩
  · cases b
    · constructor
      · intro _
        exact Finset.mem_union.mpr (Or.inr (by simp))
      · intro _
        exact ⟨_, _, (thesis9FP.reduced_isLink_inr_false).mpr (Or.inl ⟨rfl, rfl⟩)⟩
    · constructor
      · intro _
        exact Finset.mem_union.mpr (Or.inr (by simp))
      · intro _
        exact ⟨_, _, (thesis9FP.reduced_isLink_inr_true).mpr (Or.inl ⟨rfl, rfl⟩)⟩

private theorem pair_of_two {γ : Type*} {x y a1 a2 b1 b2 : γ}
    (h1 : (x = a1 ∧ y = a2) ∨ (x = a2 ∧ y = a1)) (h2 : (x = b1 ∧ y = b2) ∨ (x = b2 ∧ y = b1)) :
    (a1 = b1 ∧ a2 = b2) ∨ (a1 = b2 ∧ a2 = b1) := by
  rcases h1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases h2 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩
  · exact Or.inl ⟨h1.symm.trans h2, h1'.symm.trans h2'⟩
  · exact Or.inr ⟨h1.symm.trans h2, h1'.symm.trans h2'⟩
  · exact Or.inr ⟨h1'.symm.trans h2', h1.symm.trans h2⟩
  · exact Or.inl ⟨h1'.symm.trans h2', h1.symm.trans h2⟩

/-- Two terminal pairs whose ends are not joined in `G` give a simple paired reduction. -/
private theorem reduced_simple_of_pairs {α β : Type*} {G : Graph α β} [G.Simple]
    (D : FourPoleData G) {p q : Fin 4 × Fin 4}
    (hp1 : D.v p.1 ≠ D.v p.2) (hq1 : D.v q.1 ≠ D.v q.2)
    (hp2 : ¬ G.Adj (D.v p.1) (D.v p.2)) (hq2 : ¬ G.Adj (D.v q.1) (D.v q.2))
    (hpq : ¬ ((D.v p.1 = D.v q.1 ∧ D.v p.2 = D.v q.2) ∨ (D.v p.1 = D.v q.2 ∧ D.v p.2 = D.v q.1))) :
    (D.reduced p q).Simple := by
  have hloop : (D.reduced p q).Loopless := by
    refine ⟨fun e x hl => ?_⟩
    cases e with
    | inl f => exact G.not_isLoopAt f x hl.1
    | inr b =>
      cases b with
      | false =>
        rcases D.reduced_isLink_inr_false.mp hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hp1 (h1.symm.trans h2)
        · exact hp1 (h2.symm.trans h1)
      | true =>
        rcases D.reduced_isLink_inr_true.mp hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hq1 (h1.symm.trans h2)
        · exact hq1 (h2.symm.trans h1)
  have mixed : ∀ (c : Bool) (x y : α), G.Adj x y → (D.reduced p q).IsLink (Sum.inr c) x y → False := by
    intro c x y hadj hl
    cases c with
    | false =>
      rcases D.reduced_isLink_inr_false.mp hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hp2 (by rw [← h1, ← h2]; exact hadj)
      · exact hp2 (by rw [← h1, ← h2]; exact hadj.symm)
    | true =>
      rcases D.reduced_isLink_inr_true.mp hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hq2 (by rw [← h1, ← h2]; exact hadj)
      · exact hq2 (by rw [← h1, ← h2]; exact hadj.symm)
  refine { toLoopless := hloop, eq_of_isLink := ?_ }
  intro e f x y he hf
  cases e with
  | inl e' =>
    cases f with
    | inl f' => exact congrArg Sum.inl (he.1.eq hf.1)
    | inr c => exact (mixed c x y he.1.adj hf).elim
  | inr b =>
    cases f with
    | inl f' => exact (mixed b x y hf.1.adj he).elim
    | inr c =>
      cases b <;> cases c
      · rfl
      · exact (hpq (pair_of_two (D.reduced_isLink_inr_false.mp he)
          (D.reduced_isLink_inr_true.mp hf))).elim
      · exact (hpq (by
          rcases pair_of_two (D.reduced_isLink_inr_true.mp he)
            (D.reduced_isLink_inr_false.mp hf) with ⟨a, b⟩ | ⟨a, b⟩
          · exact Or.inl ⟨a.symm, b.symm⟩
          · exact Or.inr ⟨b.symm, a.symm⟩)).elim
      · rfl

/-- A simple graph on at most five vertices with ten edges has no ecd: every even elementary cycle has
length `4` (length `2` is excluded by simplicity), and `4` does not divide `10`. -/
private theorem no_ecd_of_simple_five {γ δ : Type*} {R : Graph γ δ} [R.Simple]
    (hV : V(R).Finite) (h5 : V(R).ncard ≤ 5) (hE : E(R).ncard = 10) :
    ¬ Nonempty (Graph.EvenCycleDecomposition R) := by
  rintro ⟨D⟩
  have hlen : ∀ i, (D.cycles i).walk.length = 4 := by
    intro i
    have hev := D.even i
    have h2 := two_le_length_of_even (D.cycles i) hev
    have hne := Graph.Walk.Cycle.length_ne_two (D.cycles i)
    have hc := cycle_vertexSupport_ncard (D.cycles i)
    have hsub := Graph.Walk.Cycle.vertexSupport_subset_vertexSet (D.cycles i)
    have hle : Set.ncard (D.cycles i).vertexSupport ≤ V(R).ncard := Set.ncard_le_ncard hsub hV
    obtain ⟨m, hm⟩ := hev
    omega
  have hsum := Graph.card_edgeSet_eq_sum_lengths D
  simp only [hlen, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  rw [Nat.card_coe_set_eq, hE] at hsum
  omega

private theorem thesis9_reduced_no_ecd (p q : Fin 4 × Fin 4)
    (hp1 : thesis9V p.1 ≠ thesis9V p.2) (hq1 : thesis9V q.1 ≠ thesis9V q.2)
    (hp2 : ¬ thesis9G.Adj (thesis9V p.1) (thesis9V p.2))
    (hq2 : ¬ thesis9G.Adj (thesis9V q.1) (thesis9V q.2))
    (hpq : ¬ ((thesis9V p.1 = thesis9V q.1 ∧ thesis9V p.2 = thesis9V q.2) ∨
      (thesis9V p.1 = thesis9V q.2 ∧ thesis9V p.2 = thesis9V q.1))) :
    ¬ Nonempty (Graph.EvenCycleDecomposition (thesis9FP.reduced p q)) := by
  have := reduced_simple_of_pairs thesis9FP hp1 hq1 (fun h => hp2 ((thesis9_ofSimple_adj _ _).mp h))
    (fun h => hq2 ((thesis9_ofSimple_adj _ _).mp h)) hpq
  refine no_ecd_of_simple_five ?_ ?_ ?_
  · rw [thesis9_vertexSet]
    exact Finset.finite_toSet _
  · rw [thesis9_vertexSet, Set.ncard_coe_finset, thesis9_five_card]
  · rw [thesis9_edgeSet, Set.ncard_coe_finset, thesis9_ten_card]

private theorem thesis9_no_ecd : ¬ Nonempty (Graph.EvenCycleDecomposition (ofSimpleGraph thesis9G)) := by
  rintro ⟨D⟩
  obtain ⟨k, hk2, hkH⟩ : ∃ k : ℕ, 2 ≤ k ∧ Graph.HasKECD (ofSimpleGraph thesis9G) k :=
    ⟨max 2 D.count, le_max_left _ _, Graph.hasKECD_mono (le_max_right _ _) (hasKECD_count D)⟩
  rcases (thesis9FP.hasKECD_iff_three_reductions_of_ge_two (Set.toFinite _) hk2).mp hkH with
    h1 | h2 | h3
  · exact (loopless_of_hasKECD h1).not_isLoopAt (Sum.inr true) (thesis9V 2)
      (thesis9FP.reduced_isLink_inr_true.mpr (Or.inl ⟨rfl, by decide⟩))
  · obtain ⟨D2, -⟩ := h2
    exact thesis9_reduced_no_ecd (0, 2) (1, 3) (by decide) (by decide) (by decide) (by decide)
      (by decide) ⟨D2⟩
  · obtain ⟨D3, -⟩ := h3
    exact thesis9_reduced_no_ecd (0, 3) (1, 2) (by decide) (by decide) (by decide) (by decide)
      (by decide) ⟨D3⟩

/-- The transitivity clauses cannot be omitted or restricted to adjacent edges: for the 4-regular
graph of order 9 in Diko's thesis (Chapter 2, Section 2.1) the restricted clauses are satisfiable
although it has no ecd. -/
theorem localExistenceClauses_insufficient :
    ∃ G : SimpleGraph (Fin 9), (∀ x, (ofSimpleGraph G).degree x = 4) ∧
      (ofSimpleGraph G).Connected ∧ ¬ Nonempty (EvenCycleDecomposition (ofSimpleGraph G)) ∧
      ∃ s p, LocalExistenceClauses (ofSimpleGraph G) s p :=
  ⟨thesis9G, thesis9_degree, thesis9_connected, thesis9_no_ecd, thesis9S, thesis9P, thesis9_local⟩

/-- Three pairwise distinct Booleans do not exist. -/
private theorem bool_not_three_pairwise_ne : ∀ a b c : Bool, a ≠ b → a ≠ c → b ≠ c → False := by
  decide

/-- Clause 3 makes the partner edge required by clause 4 unique. -/
theorem BoundedClauses.partner_unique {k : ℕ} {c : β → Fin k → Bool} {p : β → Bool}
    (h : BoundedClauses G k c p) {v : α} {e f g : β} (he : G.Inc e v) (hf : G.Inc f v)
    (hg : G.Inc g v) (hfe : f ≠ e) (hge : g ≠ e) {i : Fin k} (hei : c e i = true)
    (hfi : c f i = true) (hgi : c g i = true) : f = g := by
  by_contra hfg
  have hef : p e ≠ p f :=
    ne_of_clauses hei hfi (h.opposite v e f he hf hfe.symm i).1
      (h.opposite v e f he hf hfe.symm i).2
  have heg : p e ≠ p g :=
    ne_of_clauses hei hgi (h.opposite v e g he hg hge.symm i).1
      (h.opposite v e g he hg hge.symm i).2
  have hfg' : p f ≠ p g :=
    ne_of_clauses hfi hgi (h.opposite v f g hf hg hfg i).1 (h.opposite v f g hf hg hfg i).2
  exact bool_not_three_pairwise_ne _ _ _ hef heg hfg'

/-- Clauses 5 and 6 force the smallest edge into class 1 with even parity. -/
theorem BoundedSymmetry.smallest_edge [LinearOrder β] {k : ℕ} {c : β → Fin k → Bool} {p : β → Bool}
    (h : BoundedClauses G k c p) (hs : BoundedSymmetry G k c p) {e : β} (he : e ∈ E(G))
    (hmin : ∀ f ∈ E(G), e ≤ f) : ∃ hk : 0 < k, c e ⟨0, hk⟩ = true ∧ p e = true := by
  obtain ⟨i, hi⟩ := h.some_class e he
  have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
  have hi0 : i.val = 0 := by
    by_contra hne
    have hpos : 0 < i.val := Nat.pos_of_ne_zero hne
    let i' : Fin k := ⟨i.val - 1, by omega⟩
    have hj : i.val = i'.val + 1 := by
      show i.val = i.val - 1 + 1
      omega
    rcases hs.class_order e he i' i hj with h1 | ⟨f, hf, hfe, -⟩
    · rw [hi] at h1
      exact Bool.noConfusion h1
    · exact absurd (hmin f hf) (not_le.mpr hfe)
  have hiz : i = ⟨0, hk⟩ := Fin.ext hi0
  refine ⟨hk, hiz ▸ hi, ?_⟩
  rcases hs.least_even e he i with h1 | h1 | ⟨f, hf, hfe, -⟩
  · rw [hi] at h1
    exact Bool.noConfusion h1
  · exact h1
  · exact absurd (hmin f hf) (not_le.mpr hfe)

/-- Number of clauses 1-3: two for each pair of edges at each vertex, one for each end of an edge,
three for each triple of edges. -/
noncomputable def existenceClauseCount (G : Graph α β) : ℕ :=
  (∑ᶠ v ∈ V(G), 2 * (G.degree v).choose 2) + (∑ᶠ v ∈ V(G), G.degree v) + 3 * E(G).ncard.choose 3

/-- Number of clauses 1-4 of the bounded encoding. -/
noncomputable def boundedClauseCount (G : Graph α β) (k : ℕ) : ℕ :=
  E(G).ncard + E(G).ncard * k.choose 2 + k * (∑ᶠ v ∈ V(G), 2 * (G.degree v).choose 2) +
    k * (∑ᶠ v ∈ V(G), G.degree v)

/-- `d (d - 1) + d = d²`, written with `choose`. -/
private theorem two_mul_choose_two_add_self (d : ℕ) : 2 * d.choose 2 + d = d * d := by
  rcases d with _ | n
  · simp
  · have h := Nat.add_one_mul_choose_eq n 1
    simp only [Nat.choose_one_right] at h
    have h2 : (n + 1).choose 2 * 2 = (n + 1) * n := by
      simpa using h.symm
    nlinarith [h2]

/-- `3 * C(m, 3) ≤ m³`. -/
private theorem three_mul_choose_three_le (m : ℕ) : 3 * m.choose 3 ≤ m ^ 3 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose m 3
  have h2 := Nat.descFactorial_le_pow m 3
  rw [h] at h2
  have h6 : (3 : ℕ).factorial = 6 := rfl
  rw [h6] at h2
  omega

/-- `2 * C(k, 2) ≤ k²`. -/
private theorem two_mul_choose_two_le_sq (k : ℕ) : 2 * k.choose 2 ≤ k ^ 2 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose k 2
  have h2 := Nat.descFactorial_le_pow k 2
  rw [h] at h2
  have h2f : (2 : ℕ).factorial = 2 := rfl
  rw [h2f] at h2
  omega

/-- The degree sums of clauses 2 and 3 over the vertices of `G` add up to `2 |E| Δ` after the
bound `d ≤ Δ`; this is the common estimate behind both counts. -/
private theorem sum_two_choose_add_degree_le [G.Loopless] (hV : V(G).Finite) (hE : E(G).Finite)
    {Δ : ℕ} (hΔ : ∀ v ∈ V(G), G.degree v ≤ Δ) :
    (∑ᶠ v ∈ V(G), 2 * (G.degree v).choose 2) + (∑ᶠ v ∈ V(G), G.degree v) ≤
      2 * E(G).ncard * Δ := by
  have eA : (∑ᶠ v ∈ V(G), 2 * (G.degree v).choose 2) =
      ∑ v ∈ hV.toFinset, 2 * (G.degree v).choose 2 :=
    finsum_mem_eq_finite_toFinset_sum _ hV
  have eB : (∑ᶠ v ∈ V(G), G.degree v) = ∑ v ∈ hV.toFinset, G.degree v :=
    finsum_mem_eq_finite_toFinset_sum _ hV
  have hsum := Graph.sum_degree_eq_two_mul_ncard hV hE
  rw [eA, eB, ← Finset.sum_add_distrib]
  have hpt : ∑ v ∈ hV.toFinset, (2 * (G.degree v).choose 2 + G.degree v) ≤
      ∑ v ∈ hV.toFinset, G.degree v * Δ := by
    apply Finset.sum_le_sum
    intro v hv
    rw [two_mul_choose_two_add_self]
    exact Nat.mul_le_mul_left _ (hΔ v (hV.mem_toFinset.mp hv))
  have hmul : ∑ v ∈ hV.toFinset, G.degree v * Δ = 2 * E(G).ncard * Δ := by
    rw [← Finset.sum_mul, hsum]
  exact hpt.trans_eq hmul

/-- `O(|E| Δ + |E|^3)` clauses with an explicit constant. -/
theorem existenceClauseCount_le [G.Loopless] (hV : V(G).Finite) (hE : E(G).Finite) {Δ : ℕ}
    (hΔ : ∀ v ∈ V(G), G.degree v ≤ Δ) :
    existenceClauseCount G ≤ 2 * (E(G).ncard * Δ + E(G).ncard ^ 3) := by
  have hS := sum_two_choose_add_degree_le hV hE hΔ
  have hC := three_mul_choose_three_le E(G).ncard
  unfold existenceClauseCount
  have hlin : (∑ᶠ v ∈ V(G), 2 * (G.degree v).choose 2) + (∑ᶠ v ∈ V(G), G.degree v) +
      3 * E(G).ncard.choose 3 ≤ 2 * E(G).ncard * Δ + E(G).ncard ^ 3 := by
    omega
  nlinarith [hlin]

/-- `O(k^2 |E| + k |E| Δ)` clauses with an explicit constant. -/
theorem boundedClauseCount_le [G.Loopless] (hV : V(G).Finite) (hE : E(G).Finite) {Δ k : ℕ}
    (hΔ : ∀ v ∈ V(G), G.degree v ≤ Δ) (hk : 1 ≤ k) :
    boundedClauseCount G k ≤ 2 * (k ^ 2 * E(G).ncard + k * E(G).ncard * Δ) := by
  have hS := sum_two_choose_add_degree_le hV hE hΔ
  have hC := two_mul_choose_two_le_sq k
  unfold boundedClauseCount
  set m := E(G).ncard with hm
  set A := ∑ᶠ v ∈ V(G), 2 * (G.degree v).choose 2 with hA
  set B := ∑ᶠ v ∈ V(G), G.degree v with hB
  have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ hk
  have hmk : m ≤ m * k ^ 2 := Nat.le_mul_of_pos_right m hk2
  have hCk : k.choose 2 ≤ k ^ 2 := by omega
  have hmC : m * k.choose 2 ≤ m * k ^ 2 := Nat.mul_le_mul_left m hCk
  have hkS : k * (A + B) ≤ k * (2 * m * Δ) := Nat.mul_le_mul_left k hS
  have hexp : k * A + k * B = k * (A + B) := by ring
  nlinarith [hmk, hmC, hkS, hexp]

end MECD.SATEncoding
