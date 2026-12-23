module

public import MECD.MeredithDegree
public import MECD.MeredithPairing
public import MECD.SplitColouring
public import MECD.BipartiteECD
public import MECD.ColoringCharacterization
public import Cubic.Multigraph.Coloring.Balanced
public import Mathlib.Algebra.Group.Nat.Even

@[expose] public section

/-!
# Eulerian expansions have `(k+1)`-ecds (paper `thm:eulerian-expand-ecd`, P29, E5d)

Let `G` be a finite connected loopless multigraph, `2k`-regular with `k ≥ 1` and with an even number
of edges, and let `π` be an incidence labelling. The Meredith expansion `expansion G π` has a `(k+1)`-ecd.

Proof route (local colourings instead of explicit cycles):

* A balanced edge 2-colouring `c` of `G` (Euler circuit, `Graph.exists_balanced_coloring`) gives at
  each vertex `k` edges of each colour. Pairing the `c`-false incidence vertices with the `c`-true incidence vertices
  (`exists_pairing_fibres`) gives `τ a : Fin (2k) → Fin k`, fibres of size two.
* The lifted set `Λ` consists of the cross edges and the gadget edges `(a, i, j)` with `j = τ a i`.
  Its edges get class `k` and bit `!c` (gadget) or `c` (cross edge). They form the Euler cycle.
* The residual graph `B = expansion - Λ` is bipartite, Eulerian and has maximum degree at most `2k`,
  so `hasKECD_of_eulerian_bipartite` gives it a `k`-ecd (its local colouring has classes `< k`).
* `localECDColoring_split` glues the two into a local ECD colouring with `k + 1` classes.
-/

namespace MECD.Meredith

open Graph

open scoped Classical

universe u v

variable {α : Type u} {β : Type v}

/-- The lifted edges: all cross edges, and the gadget edges `(a, i, j)` with `j = τ a i`. -/
def IsLift {k : ℕ} (G : Graph α β) (τ : α → Fin (2 * k) → Fin k) :
    ExpEdge α β (2 * k) → Prop
  | Sum.inl _ => True
  | Sum.inr (a, i, j) => a ∈ V(G) ∧ j.val = (τ a i).val

theorem isLift_inl {k : ℕ} {G : Graph α β} {τ : α → Fin (2 * k) → Fin k} (e : β) :
    IsLift G τ (Sum.inl e) ↔ True := Iff.rfl

theorem isLift_inr {k : ℕ} {G : Graph α β} {τ : α → Fin (2 * k) → Fin k} (a : α)
    (i : Fin (2 * k)) (j : Fin (2 * k - 1)) :
    IsLift G τ (Sum.inr (a, i, j)) ↔ a ∈ V(G) ∧ j.val = (τ a i).val := Iff.rfl

/-- The bit of an edge of the expansion: a cross edge keeps its bit `c e`, a gadget edge at the incidence vertex
`(a, i)` carries the negation of the bit of the edge labelling that incidence vertex. -/
noncomputable def liftBit {G : Graph α β} {k : ℕ} (π : IncidenceLabelling G (2 * k)) (c : β → Bool) :
    ExpEdge α β (2 * k) → Bool
  | Sum.inl e => c e
  | Sum.inr (a, i, _) => if h : a ∈ V(G) then !c (lab π h i).1 else false

theorem liftBit_inr {G : Graph α β} {k : ℕ} {π : IncidenceLabelling G (2 * k)} {c : β → Bool}
    {a : α} (ha : a ∈ V(G)) (i : Fin (2 * k)) (j : Fin (2 * k - 1)) :
    liftBit π c (Sum.inr (a, i, j)) = !c (lab π ha i).1 := by
  simp only [liftBit, dite_eq_left ha]

/-- The owner of an incident vertex is a vertex of `G`. -/
theorem owner_mem_of_inc {G : Graph α β} {d : ℕ} {π : IncidenceLabelling G d} {f : ExpEdge α β d}
    {x : Vertex α d} (h : (expansion G π).Inc f x) : owner x ∈ V(G) :=
  h.vertex_mem

section Incidence

variable {G : Graph α β} {k : ℕ} {π : IncidenceLabelling G (2 * k)} {τ : α → Fin (2 * k) → Fin k}

/-- The lifted edges at an incidence vertex `(a, i)`: the cross edge of the incidence vertex and the gadget edge to the
auxiliary vertex `τ a i`. -/
theorem lift_inc_incidenceVertex {a : α} (ha : a ∈ V(G)) (i : Fin (2 * k)) (f : ExpEdge α β (2 * k)) :
    ((expansion G π).Inc f (Sum.inl (a, i)) ∧ IsLift G τ f) ↔
      f = Sum.inl (lab π ha i).1 ∨
        ∃ l : Fin (2 * k - 1), f = Sum.inr (a, i, l) ∧ l.val = (τ a i).val := by
  rcases f with e | ⟨c, i', l⟩
  · constructor
    · rintro ⟨h1, _⟩
      exact Or.inl (congrArg Sum.inl ((expansion.inc_inl_incidenceVertex_iff ha i e).1 h1).symm)
    · rintro (h | ⟨l', h, _⟩)
      · obtain rfl := Sum.inl.inj h
        exact ⟨(expansion.inc_inl_incidenceVertex_iff ha i _).2 rfl, trivial⟩
      · cases h
  · constructor
    · rintro ⟨hinc, hlift⟩
      obtain ⟨hca, hki⟩ := (expansion.inc_inr_incidenceVertex_iff (π := π) (c := c) (k := i') (i := i) (l := l) ha).1
        hinc
      subst hca
      subst hki
      exact Or.inr ⟨l, rfl, ((isLift_inr _ _ _).1 hlift).2⟩
    · rintro (h | ⟨l', h, hl⟩)
      · cases h
      · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨(expansion.inc_inr_incidenceVertex_iff (π := π) ha).2 ⟨rfl, rfl⟩, (isLift_inr _ _ _).2 ⟨ha, hl⟩⟩

/-- The lifted edges at an auxiliary vertex `(a, l)`: the gadget edges `(a, i, l)` with
`τ a i = l`. -/
theorem lift_inc_aux {a : α} (ha : a ∈ V(G)) (l : Fin (2 * k - 1)) (f : ExpEdge α β (2 * k)) :
    ((expansion G π).Inc f (Sum.inr (a, l)) ∧ IsLift G τ f) ↔
      ∃ i : Fin (2 * k), f = Sum.inr (a, i, l) ∧ l.val = (τ a i).val := by
  rcases f with e | ⟨c, i, l'⟩
  · constructor
    · rintro ⟨h1, _⟩
      exact absurd h1 (expansion.not_inc_inl_auxiliary a l e)
    · rintro ⟨i, h, _⟩
      cases h
  · constructor
    · rintro ⟨hinc, hlift⟩
      obtain ⟨hca, hl⟩ := (expansion.inc_inr_auxiliary_iff (π := π) (c := c) (k := i) (l := l')
        (l' := l) ha).1 hinc
      subst hca
      subst hl
      exact ⟨i, rfl, ((isLift_inr _ _ _).1 hlift).2⟩
    · rintro ⟨i', h, hl⟩
      simp only [Sum.inr.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨(expansion.inc_inr_auxiliary_iff (π := π) ha).2 ⟨rfl, rfl⟩, (isLift_inr _ _ _).2 ⟨ha, hl⟩⟩

end Incidence

/-- The lifted edges of the expansion, as a set. -/
def liftSet {k : ℕ} (G : Graph α β) (τ : α → Fin (2 * k) → Fin k) : Set (ExpEdge α β (2 * k)) :=
  {f | IsLift G τ f}

theorem mem_liftSet {k : ℕ} {G : Graph α β} {τ : α → Fin (2 * k) → Fin k}
    {f : ExpEdge α β (2 * k)} : f ∈ liftSet G τ ↔ IsLift G τ f := Iff.rfl

theorem bool_ne_not (b : Bool) : b ≠ (!b) := by
  cases b <;> decide

theorem bool_not_ne_of_iff {b₁ b₂ : Bool} (h : b₁ = true ↔ ¬ b₂ = true) : (!b₁) ≠ (!b₂) := by
  cases b₁ <;> cases b₂ <;> simp_all

/-- Expansion edges: the edge set is contained in the cross edges and the gadget edges. -/
theorem expansion_edge_finite {G : Graph α β} {d : ℕ} {π : IncidenceLabelling G d}
    (hV : V(G).Finite) (hE : E(G).Finite) : E(expansion G π).Finite := by
  refine ((hE.image Sum.inl).union ((hV.prod (Set.finite_univ.prod Set.finite_univ)).image
    Sum.inr)).subset ?_
  intro f hf
  obtain ⟨x, y, hl⟩ := exists_isLink_of_mem_edgeSet hf
  rcases f with e | ⟨a, i, j⟩
  · obtain ⟨p, q, hpq, _⟩ := hl
    exact Or.inl (Set.mem_image_of_mem Sum.inl hpq.edge_mem)
  · obtain ⟨ha, _⟩ := hl
    exact Or.inr (Set.mem_image_of_mem Sum.inr ⟨ha, Set.mem_univ _, Set.mem_univ _⟩)

/-- The incidence sets of the expansion have even size at most `2k`. -/
theorem expansion_degree_even_le {G : Graph α β} [G.Loopless] {k : ℕ} {π : IncidenceLabelling G (2 * k)} (hk : 0 < k)
    (x : Vertex α (2 * k)) :
    Even ((expansion G π).degree x) ∧ (expansion G π).degree x ≤ 2 * k := by
  by_cases hx : owner x ∈ V(G)
  · rw [expansion.degree_eq (π := π) (by omega) (show x ∈ V(expansion G π) from hx)]
    exact ⟨even_two_mul k, le_refl _⟩
  · have : IsEmpty {f // (expansion G π).Inc f x} := ⟨fun f => hx (owner_mem_of_inc f.2)⟩
    rw [Graph.degree_eq_incidence_card, Nat.card_of_isEmpty]
    exact ⟨⟨0, rfl⟩, Nat.zero_le _⟩

section Local

variable {G : Graph α β} {k : ℕ} {π : IncidenceLabelling G (2 * k)} {τ : α → Fin (2 * k) → Fin k}

/-- Two distinct lifted edges at a vertex have different bits. -/
theorem lift_bit_ne (c : β → Bool)
    (hτ : ∀ (a : α) (ha : a ∈ V(G)) (i i' : Fin (2 * k)), i ≠ i' → τ a i = τ a i' →
      (c (lab π ha i).1 = true ↔ ¬ c (lab π ha i').1 = true)) :
    ∀ (v : Vertex α (2 * k)) (e h : ExpEdge α β (2 * k)), (expansion G π).Inc e v →
      (expansion G π).Inc h v → e ∈ liftSet G τ → h ∈ liftSet G τ → e ≠ h →
      liftBit π c e ≠ liftBit π c h := by
  rintro (⟨a, i⟩ | ⟨a, l⟩) e h he hh hel hhl hne
  · have ha : a ∈ V(G) := owner_mem_of_inc he
    rcases (lift_inc_incidenceVertex (π := π) (τ := τ) ha i e).1 ⟨he, hel⟩ with h1 | ⟨l1, h1, hl1⟩ <;>
      rcases (lift_inc_incidenceVertex (π := π) (τ := τ) ha i h).1 ⟨hh, hhl⟩ with h2 | ⟨l2, h2, hl2⟩
    · exact absurd (h1.trans h2.symm) hne
    · subst h1
      subst h2
      rw [liftBit_inr ha]
      exact bool_ne_not _
    · subst h1
      subst h2
      rw [liftBit_inr ha]
      exact (bool_ne_not _).symm
    · subst h1
      subst h2
      have hl12 : l1 = l2 := Fin.ext (hl1.trans hl2.symm)
      subst hl12
      exact absurd rfl hne
  · have ha : a ∈ V(G) := owner_mem_of_inc he
    obtain ⟨i, h1, hl1⟩ := (lift_inc_aux (π := π) (τ := τ) ha l e).1 ⟨he, hel⟩
    obtain ⟨i', h2, hl2⟩ := (lift_inc_aux (π := π) (τ := τ) ha l h).1 ⟨hh, hhl⟩
    subst h1
    subst h2
    have hii : i ≠ i' := fun hi => hne (by rw [hi])
    have hτe : τ a i = τ a i' := Fin.ext (hl1.symm.trans hl2)
    rw [liftBit_inr ha, liftBit_inr ha]
    exact bool_not_ne_of_iff (hτ a ha i i' hii hτe)

/-- Every lifted edge at a vertex has a distinct lifted partner at that vertex. -/
theorem lift_partner (hk : 0 < k) (hfib : ∀ (a : α) (_ha : a ∈ V(G)) (t : Fin k),
      (Finset.univ.filter (fun i => τ a i = t)).card = 2) :
    ∀ (v : Vertex α (2 * k)) (e : ExpEdge α β (2 * k)), (expansion G π).Inc e v →
      e ∈ liftSet G τ → ∃ h, (expansion G π).Inc h v ∧ h ≠ e ∧ h ∈ liftSet G τ := by
  rintro (⟨a, i⟩ | ⟨a, l⟩) e he hel
  · have ha : a ∈ V(G) := owner_mem_of_inc he
    have hlt : (τ a i).val < 2 * k - 1 := by
      have := (τ a i).isLt
      omega
    rcases (lift_inc_incidenceVertex (π := π) (τ := τ) ha i e).1 ⟨he, hel⟩ with h1 | ⟨l1, h1, hl1⟩
    · refine ⟨Sum.inr (a, i, ⟨(τ a i).val, hlt⟩), ?_, ?_, ?_⟩
      · exact ((lift_inc_incidenceVertex (π := π) (τ := τ) ha i _).2 (Or.inr ⟨_, rfl, rfl⟩)).1
      · rw [h1]
        simp
      · exact (isLift_inr _ _ _).2 ⟨ha, rfl⟩
    · refine ⟨Sum.inl (lab π ha i).1, ?_, ?_, mem_liftSet.2 trivial⟩
      · exact ((lift_inc_incidenceVertex (π := π) (τ := τ) ha i _).2 (Or.inl rfl)).1
      · rw [h1]
        simp
  · have ha : a ∈ V(G) := owner_mem_of_inc he
    obtain ⟨i, h1, hl1⟩ := (lift_inc_aux (π := π) (τ := τ) ha l e).1 ⟨he, hel⟩
    have hcard := hfib a ha (τ a i)
    have hgt1 : 1 < (Finset.univ.filter (fun j => τ a j = τ a i)).card := by
      rw [hcard]
      norm_num
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 hgt1
    have hpartner : ∃ i', i' ∈ Finset.univ.filter (fun j => τ a j = τ a i) ∧ i' ≠ i := by
      by_cases hpi : p = i
      · exact ⟨q, hq, fun h => hpq (hpi.trans h.symm)⟩
      · exact ⟨p, hp, hpi⟩
    obtain ⟨i', hi', hne'⟩ := hpartner
    have hτ' : τ a i' = τ a i := (Finset.mem_filter.1 hi').2
    refine ⟨Sum.inr (a, i', l), ?_, ?_, ?_⟩
    · exact ((lift_inc_aux (π := π) (τ := τ) ha l _).2 ⟨i', rfl, by rw [hτ']; exact hl1⟩).1
    · rw [h1]
      intro h
      apply hne'
      simp only [Sum.inr.injEq, Prod.mk.injEq] at h
      exact h.2.1
    · exact (isLift_inr _ _ _).2 ⟨ha, by rw [hτ']; exact hl1⟩

end Local


section Counting

variable {G : Graph α β} {k : ℕ} {π : IncidenceLabelling G (2 * k)} {τ : α → Fin (2 * k) → Fin k}

/-- The lifted incidences at a vertex of the expansion form an even set. -/
theorem lift_count_even (hk : 0 < k)
    (hfib : ∀ (a : α) (_ha : a ∈ V(G)) (t : Fin k),
      (Finset.univ.filter (fun i => τ a i = t)).card = 2)
    (hE : E(expansion G π).Finite) (x : Vertex α (2 * k)) :
    Even ((hE.toFinset.filter (fun f => (expansion G π).Inc f x ∧ f ∈ liftSet G τ)).card) := by
  rcases x with ⟨a, i⟩ | ⟨a, l⟩
  · by_cases ha : a ∈ V(G)
    · have hlt : (τ a i).val < 2 * k - 1 := by
        have := (τ a i).isLt
        omega
      have hset : hE.toFinset.filter (fun f => (expansion G π).Inc f (Sum.inl (a, i)) ∧
          f ∈ liftSet G τ) = {Sum.inl (lab π ha i).1, Sum.inr (a, i, ⟨(τ a i).val, hlt⟩)} := by
        ext f
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨_, hi⟩
          rcases (lift_inc_incidenceVertex (π := π) (τ := τ) ha i f).1 hi with h | ⟨l', h, hl'⟩
          · exact Or.inl h
          · exact Or.inr (by rw [h]; exact congrArg Sum.inr (Prod.ext rfl (Prod.ext rfl (Fin.ext hl'))))
        · rintro (h | h)
          · subst h
            have hIL := (lift_inc_incidenceVertex (π := π) (τ := τ) ha i (Sum.inl (lab π ha i).1)).2 (Or.inl rfl)
            exact ⟨mem_edgeSet_of_inc hIL.1, hIL⟩
          · subst h
            have hIL := (lift_inc_incidenceVertex (π := π) (τ := τ) ha i (Sum.inr (a, i, ⟨(τ a i).val, hlt⟩))).2
              (Or.inr ⟨_, rfl, rfl⟩)
            exact ⟨mem_edgeSet_of_inc hIL.1, hIL⟩
      rw [hset, Finset.card_pair (by simp)]
      exact even_two
    · have hz : hE.toFinset.filter (fun f => (expansion G π).Inc f (Sum.inl (a, i)) ∧
          f ∈ liftSet G τ) = ∅ :=
        Finset.filter_eq_empty_iff.2 (fun {f} _ hf => ha (owner_mem_of_inc hf.1))
      rw [hz, Finset.card_empty]
      exact ⟨0, rfl⟩
  · by_cases ha : a ∈ V(G)
    · by_cases hlk : l.val < k
      · have hinj : Function.Injective (fun i : Fin (2 * k) =>
            (Sum.inr (a, i, l) : ExpEdge α β (2 * k))) := by
          intro i j h
          simpa using h
        have hset : hE.toFinset.filter (fun f => (expansion G π).Inc f (Sum.inr (a, l)) ∧
            f ∈ liftSet G τ) = (Finset.univ.filter (fun i => τ a i = ⟨l.val, hlk⟩)).image
              (fun i => (Sum.inr (a, i, l) : ExpEdge α β (2 * k))) := by
          ext f
          simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_image,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨_, hi⟩
            obtain ⟨i, h, hl⟩ := (lift_inc_aux (π := π) (τ := τ) ha l f).1 hi
            exact ⟨i, Fin.ext hl.symm, h.symm⟩
          · rintro ⟨i, hi, rfl⟩
            have hτi : τ a i = ⟨l.val, hlk⟩ := hi
            have hIL := (lift_inc_aux (π := π) (τ := τ) ha l (Sum.inr (a, i, l))).2 ⟨i, rfl, by rw [hτi]⟩
            exact ⟨mem_edgeSet_of_inc hIL.1, hIL⟩
        rw [hset, Finset.card_image_of_injective _ hinj, hfib a ha]
        exact even_two
      · have hz : hE.toFinset.filter (fun f => (expansion G π).Inc f (Sum.inr (a, l)) ∧
            f ∈ liftSet G τ) = ∅ :=
          Finset.filter_eq_empty_iff.2 (fun {f} _ hf => by
            obtain ⟨i, _, hl⟩ := (lift_inc_aux (π := π) (τ := τ) ha l f).1 hf
            have := (τ a i).isLt
            omega)
        rw [hz, Finset.card_empty]
        exact ⟨0, rfl⟩
    · have hz : hE.toFinset.filter (fun f => (expansion G π).Inc f (Sum.inr (a, l)) ∧
          f ∈ liftSet G τ) = ∅ :=
        Finset.filter_eq_empty_iff.2 (fun {f} _ hf => ha (owner_mem_of_inc hf.1))
      rw [hz, Finset.card_empty]
      exact ⟨0, rfl⟩

end Counting

/-- The balanced colouring counts at a vertex, transported to the incidence labelling. -/
theorem card_filter_lab_eq {G : Graph α β} {d : ℕ} (hE : E(G).Finite) {a : α} (ha : a ∈ V(G))
    (π : IncidenceLabelling G d) (Q : β → Prop) [DecidablePred Q] :
    (Finset.univ.filter (fun i : Fin d => Q (lab π ha i).1)).card =
      ((hE.toFinset.filter (fun e => G.Inc e a)).filter Q).card := by
  apply Finset.card_bij (fun i _ => (lab π ha i).1)
  · intro i hi
    have h1 := (lab π ha i).2
    exact Finset.mem_filter.2 ⟨Finset.mem_filter.2
      ⟨(Set.Finite.mem_toFinset hE).2 (mem_edgeSet_of_inc h1), h1⟩, (Finset.mem_filter.1 hi).2⟩
  · intro i _ j _ hij
    exact (π ⟨a, ha⟩).injective (Subtype.ext hij)
  · intro e he
    obtain ⟨he1, hQ⟩ := Finset.mem_filter.1 he
    obtain ⟨_, hinc⟩ := Finset.mem_filter.1 he1
    refine ⟨(π ⟨a, ha⟩).symm ⟨e, hinc⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · show Q ((π ⟨a, ha⟩ ((π ⟨a, ha⟩).symm ⟨e, hinc⟩)).1)
      rw [Equiv.apply_symm_apply]
      exact hQ
    · show ((π ⟨a, ha⟩ ((π ⟨a, ha⟩).symm ⟨e, hinc⟩)).1) = e
      rw [Equiv.apply_symm_apply]

/-- **Paper `thm:eulerian-expand-ecd` (P29), multigraph scope.** A finite connected loopless
`2k`-regular multigraph (`k ≥ 1`) with an even number of edges has, for every incidence labelling, an
expansion admitting a `(k+1)`-ecd. -/
theorem eulerian_expand_ecd {G : Graph α β} [G.Loopless] (hE : E(G).Finite)
    (hconn : G.Connected) {k : ℕ} (hk : 0 < k) (hreg : ∀ v ∈ V(G), G.degree v = 2 * k)
    (hodd : Even hE.toFinset.card) (π : IncidenceLabelling G (2 * k)) :
    Graph.HasKECD (expansion G π) (k + 1) := by
  have hV : V(G).Finite := Graph.vertexSet_finite_of_connected hE hconn
  have heven : ∀ x ∈ V(G), Even (G.degree x) := fun x hx => by
    rw [hreg x hx]
    exact even_two_mul k
  obtain ⟨c, hc⟩ := Graph.exists_balanced_coloring hE hconn heven hodd
  have hpair : ∀ a : α, ∃ τa : Fin (2 * k) → Fin k, ∀ ha : a ∈ V(G),
      (∀ i i' : Fin (2 * k), i ≠ i' → τa i = τa i' →
        (c (lab π ha i).1 = true ↔ ¬ c (lab π ha i').1 = true)) ∧
      ∀ t : Fin k, (Finset.univ.filter (fun i => τa i = t)).card = 2 := by
    intro a
    by_cases ha : a ∈ V(G)
    · have hcard : (Finset.univ.filter (fun i : Fin (2 * k) => c (lab π ha i).1 = true)).card
          = k := by
        refine (card_filter_lab_eq hE ha π (fun e => c e = true)).trans ?_
        have hT := hc a
        have htot : (hE.toFinset.filter (fun e => G.Inc e a)).card = 2 * k := by
          rw [Graph.card_filter_inc_eq_degree hE a, hreg a ha]
        have hsplit : ((hE.toFinset.filter (fun e => G.Inc e a)).filter (fun e => c e = true)).card +
            ((hE.toFinset.filter (fun e => G.Inc e a)).filter (fun e => ¬ c e = true)).card =
            (hE.toFinset.filter (fun e => G.Inc e a)).card :=
          Finset.card_filter_add_card_filter_not (s := hE.toFinset.filter (fun e => G.Inc e a))
            (fun e => c e = true)
        have hfalse : (hE.toFinset.filter (fun e => G.Inc e a)).filter (fun e => ¬ c e = true) =
            (hE.toFinset.filter (fun e => G.Inc e a)).filter (fun e => c e = false) := by
          apply Finset.filter_congr
          intro e _
          simp
        rw [hfalse, htot] at hsplit
        omega
      obtain ⟨τa, hτa⟩ := exists_pairing_fibres k (fun i => c (lab π ha i).1 = true) hcard
      exact ⟨τa, fun _ => hτa⟩
    · exact ⟨fun _ => ⟨0, hk⟩, fun h => absurd h ha⟩
  choose τ hτ using hpair
  have hEH : E(expansion G π).Finite := expansion_edge_finite hV hE
  have hEB : E((expansion G π).deleteEdges (liftSet G τ)).Finite :=
    hEH.subset (fun e he => edge_mem_of_deleteEdges he)
  have hfib : ∀ (a : α) (_ha : a ∈ V(G)) (t : Fin k),
      (Finset.univ.filter (fun i => τ a i = t)).card = 2 :=
    fun a ha t => (hτ a ha).2 t
  have hBdeg : ∀ x, Even (((expansion G π).deleteEdges (liftSet G τ)).degree x) ∧
      ((expansion G π).deleteEdges (liftSet G τ)).degree x ≤ 2 * k := by
    intro x
    have hsplit := degree_deleteEdges_add (G := expansion G π) hEH (liftSet G τ) x
    have hl := lift_count_even (π := π) hk hfib hEH x
    obtain ⟨he, hle⟩ := expansion_degree_even_le (π := π) hk x
    refine ⟨?_, by omega⟩
    rw [Nat.even_iff] at he hl ⊢
    omega
  have hbip : ∃ col : Vertex α (2 * k) → Bool, ∀ (f : ExpEdge α β (2 * k))
      (x y : Vertex α (2 * k)), ((expansion G π).deleteEdges (liftSet G τ)).IsLink f x y →
        col x ≠ col y := by
    refine ⟨fun x => x.isRight, ?_⟩
    intro f x y hl
    have hl' : (expansion G π).IsLink f x y ∧ f ∉ liftSet G τ := hl
    rcases f with e | ⟨a, i, j⟩
    · exact absurd (mem_liftSet.2 ((isLift_inl e).2 trivial)) hl'.2
    · obtain ⟨_, hxy⟩ := hl'.1
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [incidenceVertex, auxiliary]
  have hkB : Graph.HasKECD ((expansion G π).deleteEdges (liftSet G τ)) k :=
    MECD.Bipartite.hasKECD_of_eulerian_bipartite hEB (fun x _ => (hBdeg x).1) hbip k
      (fun x _ => (hBdeg x).2)
  obtain ⟨g, hg⟩ := (hasKECD_iff_exists_localECDColouring hEB).1 hkB
  have hf := localECDColoring_split (liftSet G τ) k (liftBit π c) g hg
    (lift_bit_ne (π := π) c (fun a ha => (hτ a ha).1)) (lift_partner (π := π) hk hfib)
  exact localECDColouringOn_implies_hasKECD hEH hf

end MECD.Meredith
