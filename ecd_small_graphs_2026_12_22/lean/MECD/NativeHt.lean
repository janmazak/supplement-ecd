module

public import MECD.ThreeVertexFamily
public import MECD.SharedLemmas.SharedLemmasE1
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Set.Card
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section

/-!
# P33: the subdivided three-vertex multigraph `H_t` (shared multigraph, paper `thm:three-vertex-multigraphs`)

`subdivide G ends` replaces every edge `e` of `G` by a path `x — s₀ — s₁ — y` with two new vertices
`s₀ = (e, 0)`, `s₁ = (e, 1)`, where `ends e = (x, y)` fixes an orientation. Its edges are the
triples `(e, j)`, `j : Fin 3`, the three segments of the path of `e`. The vertex type is
`α ⊕ (β × Fin 2)`: branch vertices `inl v` and subdivision vertices `inr (e, i)`.

`H_t` is the subdivision of `G_t = threeVertexGraph t` with `ends e = (e.1, e.1 + 1)`:
* simple (loopless, no parallel edges), with branch degree `4t` and subdivision degree `2`;
* every cycle `C` of `H_t` has length `3 · |B(C)|`, where `B(C)` is its set of branch vertices
  (its middle edges `(e,1)` determine its paths, and the counting is done by double counting positions);
  hence an even cycle has exactly two branch vertices;
* `Graph.ecdIndex H_t = 3t`: lower bound by vertex-disjointness of the two branch vertices of each even
  cycle among three vertices; upper bound by the `3t` digons.
-/

namespace MECD.NativeHt

open Graph

section Subdivision

variable {α β : Type}

/-- The three segments of the subdivided edge `e`, as ordered pairs of vertices. -/
def seg (ends : β → α × α) (e : β) : Fin 3 → (α ⊕ (β × Fin 2)) × (α ⊕ (β × Fin 2))
  | 0 => (Sum.inl (ends e).1, Sum.inr (e, 0))
  | 1 => (Sum.inr (e, 0), Sum.inr (e, 1))
  | 2 => (Sum.inr (e, 1), Sum.inl (ends e).2)

/-- Two ordered pairs are equal up to the order of the second pair. -/
theorem pair_eq_or {γ : Type} {x y v w p q : γ} (h1 : (x, y) = (p, q) ∨ (y, x) = (p, q))
    (h2 : (v, w) = (p, q) ∨ (w, v) = (p, q)) : x = v ∨ x = w := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    simp only [Prod.mk.injEq] at h1 h2 <;> obtain ⟨h1a, h1b⟩ := h1 <;> obtain ⟨h2a, h2b⟩ := h2 <;>
    simp_all

/-- The subdivision of `G`, with the orientation `ends` of each edge. -/
def subdivide (G : Graph α β) (ends : β → α × α) : Graph (α ⊕ (β × Fin 2)) (β × Fin 3) where
  vertexSet := {x | Sum.elim (fun v => v ∈ V(G)) (fun p => p.1 ∈ E(G)) x}
  IsLink f x y := G.IsLink f.1 (ends f.1).1 (ends f.1).2 ∧
    ((x, y) = seg ends f.1 f.2 ∨ (y, x) = seg ends f.1 f.2)
  isLink_symm := by
    intro f _
    exact ⟨fun x y h => ⟨h.1, h.2.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro f x y v w h1 h2
    exact pair_eq_or h1.2 h2.2
  left_mem_of_isLink := by
    intro f x y h
    obtain ⟨hG, h⟩ := h
    have hl : (ends f.1).1 ∈ V(G) := hG.left_mem
    have hr : (ends f.1).2 ∈ V(G) := hG.right_mem
    have he : f.1 ∈ E(G) := hG.edge_mem
    have hx : x = (seg ends f.1 f.2).1 ∨ x = (seg ends f.1 f.2).2 := by
      rcases h with h | h
      · exact Or.inl (congrArg Prod.fst h)
      · exact Or.inr (congrArg Prod.snd h)
    show Sum.elim (fun v => v ∈ V(G)) (fun p => p.1 ∈ E(G)) x
    obtain ⟨e, j⟩ := f
    fin_cases j <;> rcases hx with rfl | rfl <;> simp_all [seg]

theorem seg_fst_ne_snd (ends : β → α × α) (e : β) (j : Fin 3) :
    (seg ends e j).1 ≠ (seg ends e j).2 := by
  fin_cases j <;> simp [seg]

variable {G : Graph α β} {ends : β → α × α}

theorem isLink_iff (f : β × Fin 3) (x y : α ⊕ (β × Fin 2)) :
    (subdivide G ends).IsLink f x y ↔ G.IsLink f.1 (ends f.1).1 (ends f.1).2 ∧
      ((x, y) = seg ends f.1 f.2 ∨ (y, x) = seg ends f.1 f.2) :=
  Iff.rfl

/-- The incidences of a subdivision edge are exactly the two ends of its segment. -/
theorem inc_iff (f : β × Fin 3) (x : α ⊕ (β × Fin 2)) :
    (subdivide G ends).Inc f x ↔ G.IsLink f.1 (ends f.1).1 (ends f.1).2 ∧
      (x = (seg ends f.1 f.2).1 ∨ x = (seg ends f.1 f.2).2) := by
  constructor
  · rintro ⟨y, hG, h⟩
    refine ⟨hG, ?_⟩
    rcases h with h | h
    · exact Or.inl (congrArg Prod.fst h)
    · exact Or.inr (congrArg Prod.snd h)
  · rintro ⟨hG, h⟩
    rcases h with rfl | rfl
    · exact ⟨_, hG, Or.inl rfl⟩
    · exact ⟨_, hG, Or.inr rfl⟩

instance subdivide_loopless : (subdivide G ends).Loopless where
  not_isLoopAt f x h := by
    obtain ⟨_, h⟩ := h
    rcases h with h | h <;> exact seg_fst_ne_snd ends f.1 f.2 (by rw [← h])

/-- Two distinct edges of the subdivision never join the same pair of vertices. -/
instance subdivide_simple : (subdivide G ends).Simple :=
  { toLoopless := subdivide_loopless
    eq_of_isLink := by
      intro f g x y hf hg
      obtain ⟨e, j⟩ := f
      obtain ⟨e', j'⟩ := g
      obtain ⟨_, hf⟩ := hf
      obtain ⟨_, hg⟩ := hg
      fin_cases j <;> fin_cases j' <;> simp [seg, Prod.mk.injEq] at hf hg <;>
        rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hg with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        simp_all }

section Degrees

open scoped Classical

variable {G : Graph α β} {ends : β → α × α}

theorem seg_inl_fst_iff (e : β) (j : Fin 3) (v : α) :
    Sum.inl v = (seg ends e j).1 ↔ j = 0 ∧ (ends e).1 = v := by
  fin_cases j <;> simp [seg, eq_comm]

theorem seg_inl_snd_iff (e : β) (j : Fin 3) (v : α) :
    Sum.inl v = (seg ends e j).2 ↔ j = 2 ∧ (ends e).2 = v := by
  fin_cases j <;> simp [seg, eq_comm]

/-- `G.Inc e v` for the end-labelled edges of `G`. -/
theorem inc_iff_ends (hends : ∀ e, G.IsLink e (ends e).1 (ends e).2) (e : β) (v : α) :
    G.Inc e v ↔ (ends e).1 = v ∨ (ends e).2 = v := by
  constructor
  · rintro ⟨y, hy⟩
    rcases (hy.left_eq_or_eq (hends e)) with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro (h | h)
    · exact ⟨_, h ▸ hends e⟩
    · exact ⟨_, h ▸ (hends e).symm⟩

theorem ends_ne [G.Loopless] (hends : ∀ e, G.IsLink e (ends e).1 (ends e).2) (e : β) :
    (ends e).1 ≠ (ends e).2 :=
  fun h => Graph.not_isLoopAt G e (ends e).1 (h ▸ hends e)

/-- The branch vertex `v` is incident with `(e, j)` exactly when `j` is the first (resp. last)
segment of `e` and `v` is the corresponding end. -/
theorem inc_inl_iff (hends : ∀ e, G.IsLink e (ends e).1 (ends e).2)
    (f : β × Fin 3) (v : α) :
    (subdivide G ends).Inc f (Sum.inl v) ↔ (f.2 = 0 ∧ (ends f.1).1 = v) ∨
      (f.2 = 2 ∧ (ends f.1).2 = v) := by
  rw [inc_iff]
  constructor
  · rintro ⟨_, h⟩
    rcases h with h | h
    · exact Or.inl ((seg_inl_fst_iff _ _ _).1 h)
    · exact Or.inr ((seg_inl_snd_iff _ _ _).1 h)
  · rintro (h | h)
    · exact ⟨hends f.1, Or.inl ((seg_inl_fst_iff _ _ _).2 h)⟩
    · exact ⟨hends f.1, Or.inr ((seg_inl_snd_iff _ _ _).2 h)⟩

/-- The subdivided edge-set of a branch vertex, as the image of its incident edges of `G`. -/
theorem inc_inl_set [G.Loopless] (hends : ∀ e, G.IsLink e (ends e).1 (ends e).2) (v : α) :
    {f : β × Fin 3 | (subdivide G ends).Inc f (Sum.inl v)} =
      (fun e : β => (e, if (ends e).1 = v then (0 : Fin 3) else 2)) '' {e | G.Inc e v} := by
  ext f
  simp only [Set.mem_image]
  rw [show f ∈ {f : β × Fin 3 | (subdivide G ends).Inc f (Sum.inl v)} ↔ _ from
    inc_inl_iff hends f v]
  constructor
  · rintro (⟨h2, h1⟩ | ⟨h2, h1⟩)
    · refine ⟨f.1, (inc_iff_ends hends f.1 v).2 (Or.inl h1), ?_⟩
      rw [ite_eq_left h1]
      exact Prod.ext rfl h2.symm
    · refine ⟨f.1, (inc_iff_ends hends f.1 v).2 (Or.inr h1), ?_⟩
      rw [ite_eq_right (show ¬ ((ends f.1).1 = v) from fun h => ends_ne hends f.1 (h.trans h1.symm))]
      exact Prod.ext rfl h2.symm
  · rintro ⟨e, he, rfl⟩
    rcases (inc_iff_ends hends e v).1 he with h | h
    · left
      exact ⟨by simp [h], h⟩
    · right
      refine ⟨?_, h⟩
      rw [ite_eq_right (show ¬ ((ends e).1 = v) from fun h' => ends_ne hends e (h'.trans h.symm))]

theorem inc_inr0_iff (hends : ∀ e, G.IsLink e (ends e).1 (ends e).2) (f : β × Fin 3) (e : β) :
    (subdivide G ends).Inc f (Sum.inr (e, 0)) ↔ f.1 = e ∧ (f.2 = 0 ∨ f.2 = 1) := by
  obtain ⟨e', j⟩ := f
  rw [inc_iff]
  constructor
  · rintro ⟨_, h⟩
    fin_cases j <;> simp [seg, Prod.ext_iff] at h ⊢ <;> exact h.symm
  · rintro ⟨h1, h2⟩
    subst h1
    refine ⟨hends _, ?_⟩
    rcases h2 with h2 | h2 <;> subst h2 <;> simp [seg]

theorem inc_inr1_iff (hends : ∀ e, G.IsLink e (ends e).1 (ends e).2) (f : β × Fin 3) (e : β) :
    (subdivide G ends).Inc f (Sum.inr (e, 1)) ↔ f.1 = e ∧ (f.2 = 1 ∨ f.2 = 2) := by
  obtain ⟨e', j⟩ := f
  rw [inc_iff]
  constructor
  · rintro ⟨_, h⟩
    fin_cases j <;> simp [seg, Prod.ext_iff] at h ⊢ <;> exact h.symm
  · rintro ⟨h1, h2⟩
    subst h1
    refine ⟨hends _, ?_⟩
    rcases h2 with h2 | h2 <;> subst h2 <;> simp [seg]

/-- Subdivision vertices `(e, 0)` and `(e, 1)` have exactly two incident segments. -/
theorem degree_inr0 (hends : ∀ e, G.IsLink e (ends e).1 (ends e).2) (e : β) :
    (subdivide G ends).degree (Sum.inr (e, 0)) = 2 := by
  unfold Graph.degree
  have hl : Nat.card {f : β × Fin 3 // (subdivide G ends).IsLoopAt f (Sum.inr (e, 0))} = 0 :=
    Nat.card_eq_zero.2 (Or.inl ⟨fun f => Graph.not_isLoopAt _ f.1 _ f.2⟩)
  have hS : {f : β × Fin 3 | (subdivide G ends).Inc f (Sum.inr (e, 0))} =
      ({(e, 0), (e, 1)} : Set (β × Fin 3)) := by
    ext f
    change (subdivide G ends).Inc f (Sum.inr (e, 0)) ↔ f ∈ ({(e, 0), (e, 1)} : Set _)
    rw [inc_inr0_iff hends f e]
    obtain ⟨e', j⟩ := f
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    fin_cases j <;> simp
  have hc : Nat.card {f : β × Fin 3 // (subdivide G ends).Inc f (Sum.inr (e, 0))} = 2 := by
    rw [show Nat.card {f : β × Fin 3 // (subdivide G ends).Inc f (Sum.inr (e, 0))} =
      Set.ncard {f : β × Fin 3 | (subdivide G ends).Inc f (Sum.inr (e, 0))} from
      Nat.card_coe_set_eq _, hS, Set.ncard_pair]
    simp
  rw [hl, hc]

theorem degree_inr1 (hends : ∀ e, G.IsLink e (ends e).1 (ends e).2) (e : β) :
    (subdivide G ends).degree (Sum.inr (e, 1)) = 2 := by
  unfold Graph.degree
  have hl : Nat.card {f : β × Fin 3 // (subdivide G ends).IsLoopAt f (Sum.inr (e, 1))} = 0 :=
    Nat.card_eq_zero.2 (Or.inl ⟨fun f => Graph.not_isLoopAt _ f.1 _ f.2⟩)
  have hS : {f : β × Fin 3 | (subdivide G ends).Inc f (Sum.inr (e, 1))} =
      ({(e, 1), (e, 2)} : Set (β × Fin 3)) := by
    ext f
    change (subdivide G ends).Inc f (Sum.inr (e, 1)) ↔ f ∈ ({(e, 1), (e, 2)} : Set _)
    rw [inc_inr1_iff hends f e]
    obtain ⟨e', j⟩ := f
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    fin_cases j <;> simp
  have hc : Nat.card {f : β × Fin 3 // (subdivide G ends).Inc f (Sum.inr (e, 1))} = 2 := by
    rw [show Nat.card {f : β × Fin 3 // (subdivide G ends).Inc f (Sum.inr (e, 1))} =
      Set.ncard {f : β × Fin 3 | (subdivide G ends).Inc f (Sum.inr (e, 1))} from
      Nat.card_coe_set_eq _, hS, Set.ncard_pair]
    simp
  rw [hl, hc]

/-- The branch vertices of the subdivision have the degree of `G`. -/
theorem card_inc_inl [G.Loopless] (hends : ∀ e, G.IsLink e (ends e).1 (ends e).2) (v : α) :
    Nat.card {f : β × Fin 3 // (subdivide G ends).Inc f (Sum.inl v)} =
      Nat.card {e : β // G.Inc e v} := by
  have hinj : Function.Injective (fun e : β => (e, if (ends e).1 = v then (0 : Fin 3) else 2)) :=
    fun e e' h => congrArg Prod.fst h
  rw [show Nat.card {f : β × Fin 3 // (subdivide G ends).Inc f (Sum.inl v)} =
      Set.ncard {f : β × Fin 3 | (subdivide G ends).Inc f (Sum.inl v)} from
      Nat.card_coe_set_eq _,
    show Nat.card {e : β // G.Inc e v} = Set.ncard {e : β | G.Inc e v} from
      Nat.card_coe_set_eq _,
    inc_inl_set hends v, Set.ncard_image_of_injective _ hinj]

theorem degree_inl [G.Loopless] (hends : ∀ e, G.IsLink e (ends e).1 (ends e).2) (v : α) :
    (subdivide G ends).degree (Sum.inl v) = G.degree v := by
  unfold Graph.degree
  have hl : Nat.card {f : β × Fin 3 // (subdivide G ends).IsLoopAt f (Sum.inl v)} = 0 :=
    Nat.card_eq_zero.2 (Or.inl ⟨fun f => Graph.not_isLoopAt _ f.1 _ f.2⟩)
  have hl' : Nat.card {e : β // G.IsLoopAt e v} = 0 :=
    Nat.card_eq_zero.2 (Or.inl ⟨fun f => Graph.not_isLoopAt G f.1 v f.2⟩)
  rw [hl, hl', card_inc_inl hends v]

end Degrees

end Subdivision

namespace NativeCycle

open Graph

section Cycle

variable {α β : Type} {G : Graph α β} {ends : β → α × α}

open scoped Classical

/-- Two distinct edges that are incident with a common vertex `x` of a cycle, both occur on
the cycle, provided the cycle has length at least two and every incident position carries one of
them. -/
theorem exists_both_of_card_two (C : Graph.Walk.Cycle (G := G)) {x : α}
    (hx : x ∈ C.vertexSupport) (hC : 2 ≤ C.walk.length) {f g : β}
    (hsub : ∀ k : Fin C.walk.length, (x = Graph.cvert C k ∨ x = Graph.cvert C (Graph.cycleNext k)) →
      Graph.cedge C k = f ∨ Graph.cedge C k = g) :
    (∃ k, Graph.cedge C k = f) ∧ (∃ k, Graph.cedge C k = g) := by
  obtain ⟨k1, k2, hne, hset⟩ := Finset.card_eq_two.1 (Graph.card_positions_eq_two C hC x hx)
  have m1 : k1 ∈ Finset.univ.filter (fun k : Fin C.walk.length =>
      x = Graph.cvert C k ∨ x = Graph.cvert C (Graph.cycleNext k)) := by
    rw [hset]; simp
  have m2 : k2 ∈ Finset.univ.filter (fun k : Fin C.walk.length =>
      x = Graph.cvert C k ∨ x = Graph.cvert C (Graph.cycleNext k)) := by
    rw [hset]; simp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at m1 m2
  have ne : Graph.cedge C k1 ≠ Graph.cedge C k2 := fun h => hne (Graph.cedge_injective C h)
  rcases hsub k1 m1 with c1 | c1 <;> rcases hsub k2 m2 with c2 | c2
  · exact absurd (c1.trans c2.symm) ne
  · exact ⟨⟨k1, c1⟩, ⟨k2, c2⟩⟩
  · exact ⟨⟨k2, c2⟩, ⟨k1, c1⟩⟩
  · exact absurd (c1.trans c2.symm) ne

/-- Incidence at a subdivision vertex `(e, 0)` (resp. `(e, 1)`) is only through segments of `e`. -/
theorem inc_inr0_cases (hends : ∀ e, G.IsLink e (ends e).1 (ends e).2) (f : β × Fin 3) (e : β)
    (h : (subdivide G ends).Inc f (Sum.inr (e, 0))) : f = (e, 0) ∨ f = (e, 1) := by
  obtain ⟨h1, h2⟩ := (inc_inr0_iff hends f e).1 h
  obtain ⟨e', j⟩ := f
  simp only at h1 h2
  subst h1
  rcases h2 with h2 | h2 <;> subst h2 <;> simp

theorem inc_inr1_cases (hends : ∀ e, G.IsLink e (ends e).1 (ends e).2) (f : β × Fin 3) (e : β)
    (h : (subdivide G ends).Inc f (Sum.inr (e, 1))) : f = (e, 1) ∨ f = (e, 2) := by
  obtain ⟨h1, h2⟩ := (inc_inr1_iff hends f e).1 h
  obtain ⟨e', j⟩ := f
  simp only at h1 h2
  subst h1
  rcases h2 with h2 | h2 <;> subst h2 <;> simp

/-- A cycle through the subdivision vertex `(e, 0)` contains both segments `(e, 0)` and `(e, 1)`. -/
theorem both_of_inr0 (hends : ∀ e, G.IsLink e (ends e).1 (ends e).2) (C : Graph.Walk.Cycle (G := subdivide G ends))
    (hC : 2 ≤ C.walk.length) (e : β) (hx : Sum.inr (e, 0) ∈ C.vertexSupport) :
    (∃ k, Graph.cedge C k = (e, 0)) ∧ (∃ k, Graph.cedge C k = (e, 1)) := by
  refine exists_both_of_card_two C hx hC (f := (e, 0)) (g := (e, 1)) ?_
  intro k hk
  exact inc_inr0_cases hends _ e ((Graph.inc_cedge_iff C k _).2 hk)

theorem both_of_inr1 (hends : ∀ e, G.IsLink e (ends e).1 (ends e).2) (C : Graph.Walk.Cycle (G := subdivide G ends))
    (hC : 2 ≤ C.walk.length) (e : β) (hx : Sum.inr (e, 1) ∈ C.vertexSupport) :
    (∃ k, Graph.cedge C k = (e, 1)) ∧ (∃ k, Graph.cedge C k = (e, 2)) := by
  refine exists_both_of_card_two C hx hC (f := (e, 1)) (g := (e, 2)) ?_
  intro k hk
  exact inc_inr1_cases hends _ e ((Graph.inc_cedge_iff C k _).2 hk)

/-- The two branch-type segments of `f` (with `f.2 ≠ 1`) have exactly one branch end, and that
branch end is a unique vertex. -/
theorem branch_end (f : β × Fin 3) (x y : α ⊕ (β × Fin 2))
    (h : (subdivide G ends).IsLink f x y) (hf : f.2 ≠ 1) :
    ∃ v : α, ∀ w : α, (Sum.inl w = x ∨ Sum.inl w = y) ↔ w = v := by
  obtain ⟨e, j⟩ := f
  obtain ⟨_, h⟩ := h
  fin_cases j
  · refine ⟨(ends e).1, fun w => ?_⟩
    simp only [seg, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · exact absurd rfl hf
  · refine ⟨(ends e).2, fun w => ?_⟩
    simp only [seg, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

theorem inc_inl_ne_one (f : β × Fin 3) (v : α) (h : (subdivide G ends).Inc f (Sum.inl v))
    (hends : ∀ e, G.IsLink e (ends e).1 (ends e).2) : f.2 ≠ 1 := by
  rw [inc_inl_iff hends] at h
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]

theorem edge_type_cases (f : β × Fin 3) (h : f.2 ≠ 1) : f = (f.1, 0) ∨ f = (f.1, 2) := by
  obtain ⟨e, b⟩ := f
  fin_cases b <;> simp_all

/-- The two ends of the segment of a position are vertices of the cycle. -/
theorem seg_mem (C : Graph.Walk.Cycle (G := subdivide G ends)) (k : Fin C.walk.length) (e : β)
    (j : Fin 3) (h : Graph.cedge C k = (e, j)) :
    (seg ends e j).1 ∈ C.vertexSupport ∧ (seg ends e j).2 ∈ C.vertexSupport := by
  have m1 : Graph.cvert C k ∈ C.vertexSupport := (Graph.mem_vertexSupport_iff C _).2 ⟨k, rfl⟩
  have m2 : Graph.cvert C (Graph.cycleNext k) ∈ C.vertexSupport :=
    (Graph.mem_vertexSupport_iff C _).2 ⟨_, rfl⟩
  have hL := Graph.isLink_cedge C k
  rw [h] at hL
  rcases hL.2 with h' | h'
  · have h1 := congrArg Prod.fst h'
    have h2 := congrArg Prod.snd h'
    exact ⟨h1 ▸ m1, h2 ▸ m2⟩
  · have h1 := congrArg Prod.fst h'
    have h2 := congrArg Prod.snd h'
    exact ⟨h1 ▸ m2, h2 ▸ m1⟩

/-- **Cycle counting.** On an even cycle of the subdivision of a loopless `G`, the length is three
times the number of branch vertices on the cycle. The proof double counts incidences: branch-type
positions against branch vertices (`|K0| = 2 |B|`) and branch-type positions against middle
positions (`|K0| = 2 |K1|`), where `K1` are the middle segments and `K0` the others. -/
theorem length_eq_three_mul [Fintype α] (hends : ∀ e, G.IsLink e (ends e).1 (ends e).2)
    (C : Graph.Walk.Cycle (G := subdivide G ends)) (hev : Even C.walk.length) :
    C.walk.length = 3 * (Finset.univ.filter (fun v : α => Sum.inl v ∈ C.vertexSupport)).card := by
  have hC : 2 ≤ C.walk.length := Graph.two_le_length_of_even C hev
  set B := Finset.univ.filter (fun v : α => Sum.inl v ∈ C.vertexSupport) with hB
  set K0 := Finset.univ.filter (fun k : Fin C.walk.length => ¬ (Graph.cedge C k).2 = 1) with hK0
  set K1 := Finset.univ.filter (fun k : Fin C.walk.length => (Graph.cedge C k).2 = 1) with hK1
  have hsplit : K1.card + K0.card = C.walk.length := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun k : Fin C.walk.length => (Graph.cedge C k).2 = 1)
    simpa [hK0, hK1, Finset.card_univ] using h
  -- branch-type positions against branch vertices
  have hc : B.card * 2 = K0.card * 1 := by
    refine Finset.card_mul_eq_card_mul (s := B) (t := K0) (m := 2) (n := 1)
      (r := fun (v : α) (k : Fin C.walk.length) => Sum.inl v = Graph.cvert C k ∨
        Sum.inl v = Graph.cvert C (Graph.cycleNext k)) ?_ ?_
    · intro v hv
      have hvS : Sum.inl v ∈ C.vertexSupport := (Finset.mem_filter.1 hv).2
      have hset : K0.filter (fun k : Fin C.walk.length => Sum.inl v = Graph.cvert C k ∨
          Sum.inl v = Graph.cvert C (Graph.cycleNext k)) =
          Finset.univ.filter (fun k : Fin C.walk.length => Sum.inl v = Graph.cvert C k ∨
          Sum.inl v = Graph.cvert C (Graph.cycleNext k)) := by
        ext k
        simp only [hK0, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro h
          exact ⟨inc_inl_ne_one (Graph.cedge C k) v ((Graph.inc_cedge_iff C k _).2 h) hends, h⟩
      show (K0.filter (fun k : Fin C.walk.length => Sum.inl v = Graph.cvert C k ∨
          Sum.inl v = Graph.cvert C (Graph.cycleNext k))).card = 2
      rw [hset]
      convert Graph.card_positions_eq_two C hC (Sum.inl v) hvS
    · intro k hk
      have hk' : ¬ (Graph.cedge C k).2 = 1 := (Finset.mem_filter.1 hk).2
      obtain ⟨v0, hv0⟩ := branch_end (Graph.cedge C k) (Graph.cvert C k)
        (Graph.cvert C (Graph.cycleNext k)) (Graph.isLink_cedge C k) hk'
      show (B.filter (fun v : α => Sum.inl v = Graph.cvert C k ∨
          Sum.inl v = Graph.cvert C (Graph.cycleNext k))).card = 1
      have hset : B.filter (fun v : α => Sum.inl v = Graph.cvert C k ∨
          Sum.inl v = Graph.cvert C (Graph.cycleNext k)) = {v0} := by
        ext w
        simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · exact fun h => (hv0 w).1 h.2
        · intro hw
          rw [hw]
          have hor := (hv0 v0).2 rfl
          refine ⟨?_, hor⟩
          rcases hor with h | h
          · rw [h]; exact (Graph.mem_vertexSupport_iff C _).2 ⟨k, rfl⟩
          · rw [h]; exact (Graph.mem_vertexSupport_iff C _).2 ⟨Graph.cycleNext k, rfl⟩
      rw [hset, Finset.card_singleton]
  -- branch-type positions against middle positions
  have hd : K1.card * 2 = K0.card * 1 := by
    refine Finset.card_mul_eq_card_mul (s := K1) (t := K0) (m := 2) (n := 1)
      (r := fun (k1 k0 : Fin C.walk.length) => (Graph.cedge C k1).1 = (Graph.cedge C k0).1) ?_ ?_
    · intro k1 hk1
      have hk1' : (Graph.cedge C k1).2 = 1 := (Finset.mem_filter.1 hk1).2
      have hcd : Graph.cedge C k1 = ((Graph.cedge C k1).1, 1) := Prod.ext rfl hk1'
      have hx0 := seg_mem C k1 _ 1 hcd
      obtain ⟨⟨p0, hp0⟩, _⟩ := both_of_inr0 hends C hC _ hx0.1
      obtain ⟨_, ⟨p2, hp2⟩⟩ := both_of_inr1 hends C hC _ hx0.2
      have hne : p0 ≠ p2 := by
        intro h
        rw [h] at hp0
        have := hp0.symm.trans hp2
        simp at this
      show (K0.filter (fun k0 : Fin C.walk.length => (Graph.cedge C k1).1 = (Graph.cedge C k0).1)).card = 2
      have hset : K0.filter (fun k0 : Fin C.walk.length => (Graph.cedge C k1).1 = (Graph.cedge C k0).1) =
          {p0, p2} := by
        ext k0
        simp only [hK0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hk0, he⟩
          rcases edge_type_cases (Graph.cedge C k0) hk0 with h | h
          · left
            apply Graph.cedge_injective C
            rw [hp0, h, ← he]
          · right
            apply Graph.cedge_injective C
            rw [hp2, h, ← he]
        · rintro (rfl | rfl)
          · refine ⟨?_, ?_⟩
            · rw [hp0]; simp
            · rw [hp0, hcd]
          · refine ⟨?_, ?_⟩
            · rw [hp2]; simp
            · rw [hp2, hcd]
      rw [hset, Finset.card_pair hne]
    · intro k0 hk0
      have hk0' : ¬ (Graph.cedge C k0).2 = 1 := (Finset.mem_filter.1 hk0).2
      have hcd := edge_type_cases (Graph.cedge C k0) hk0'
      obtain ⟨p1, hp1⟩ : ∃ p1 : Fin C.walk.length, Graph.cedge C p1 = ((Graph.cedge C k0).1, 1) := by
        rcases hcd with h | h
        · have hx := seg_mem C k0 _ 0 h
          exact (both_of_inr0 hends C hC _ hx.2).2
        · have hx := seg_mem C k0 _ 2 h
          exact (both_of_inr1 hends C hC _ hx.1).1
      show (K1.filter (fun k1 : Fin C.walk.length => (Graph.cedge C k1).1 = (Graph.cedge C k0).1)).card = 1
      have hset : K1.filter (fun k1 : Fin C.walk.length => (Graph.cedge C k1).1 = (Graph.cedge C k0).1) =
          {p1} := by
        ext k1
        simp only [hK1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hk1, he⟩
          apply Graph.cedge_injective C
          rw [hp1]
          have hk1e : Graph.cedge C k1 = ((Graph.cedge C k1).1, 1) := Prod.ext rfl hk1
          rw [hk1e, he]
        · rintro rfl
          refine ⟨?_, ?_⟩
          · rw [hp1]
          · rw [hp1]
      rw [hset, Finset.card_singleton]
  omega

end Cycle

end NativeCycle

/-- The three-vertex graph `G_t` of `threeVertexGraph t` subdivided twice on every edge, with the
orientation `(a, i) ↦ (a, a + 1)` (paper `H_t`). -/
abbrev nativeHt (t : ℕ) : Graph (Fin 3 ⊕ ((Fin 3 × Fin (2 * t)) × Fin 2))
    ((Fin 3 × Fin (2 * t)) × Fin 3) :=
  subdivide (threeVertexGraph t) (fun e => (e.1, e.1 + 1))

theorem threeVertex_ends (t : ℕ) : ∀ e : Fin 3 × Fin (2 * t),
    (threeVertexGraph t).IsLink e (e.1, e.1 + 1).1 (e.1, e.1 + 1).2 :=
  fun _ => Or.inl ⟨rfl, rfl⟩

theorem nativeHt_branch_degree (t : ℕ) (v : Fin 3) : (nativeHt t).degree (Sum.inl v) = 4 * t := by
  rw [degree_inl (threeVertex_ends t), threeVertexGraph_degree]

theorem nativeHt_sub_degree (t : ℕ) (e : (Fin 3 × Fin (2 * t))) (i : Fin 2) :
    (nativeHt t).degree (Sum.inr (e, i)) = 2 := by
  fin_cases i
  · exact degree_inr0 (threeVertex_ends t) e
  · exact degree_inr1 (threeVertex_ends t) e

/-- Every edge `f` of the subdivision joins the two vertices of its segment. -/
theorem isLink_seg {G : Graph α β} {ends : β → α × α} (hends : ∀ e, G.IsLink e (ends e).1 (ends e).2)
    (f : β × Fin 3) : (subdivide G ends).IsLink f (seg ends f.1 f.2).1 (seg ends f.1 f.2).2 :=
  ⟨hends f.1, Or.inl rfl⟩

theorem isLink_seg_symm {G : Graph α β} {ends : β → α × α}
    (hends : ∀ e, G.IsLink e (ends e).1 (ends e).2) (f : β × Fin 3) :
    (subdivide G ends).IsLink f (seg ends f.1 f.2).2 (seg ends f.1 f.2).1 :=
  ⟨hends f.1, Or.inr rfl⟩

/-- The `r`-th parallel edge index of the pair `p` (`r = 0, 1`). -/
def pairIdx (t : ℕ) (p : Fin t) (r : Fin 2) : Fin (2 * t) :=
  ⟨2 * p.val + r.val, by have := p.isLt; have := r.isLt; omega⟩

theorem ne_succ_fin3 (a : Fin 3) : a ≠ a + 1 := by
  fin_cases a <;> decide

/-- The digon of `G_t` at `a` with parallel pair `p`, subdivided: a six-edge cycle through the
branch vertices `a` and `a + 1`. -/
def digonWalk (t : ℕ) (a : Fin 3) (p : Fin t) :
    (nativeHt t).Walk (Sum.inl a) (Sum.inl a) :=
  Graph.Walk.cons (x := Sum.inl a) (y := Sum.inr ((a, pairIdx t p 0), 0))
      (z := Sum.inl a) ((a, pairIdx t p 0), 0) (isLink_seg (threeVertex_ends t) _)
    (Graph.Walk.cons (x := Sum.inr ((a, pairIdx t p 0), 0))
        (y := Sum.inr ((a, pairIdx t p 0), 1)) (z := Sum.inl a) ((a, pairIdx t p 0), 1)
        (isLink_seg (threeVertex_ends t) _)
      (Graph.Walk.cons (x := Sum.inr ((a, pairIdx t p 0), 1)) (y := Sum.inl (a + 1))
          (z := Sum.inl a) ((a, pairIdx t p 0), 2) (isLink_seg (threeVertex_ends t) _)
        (Graph.Walk.cons (x := Sum.inl (a + 1)) (y := Sum.inr ((a, pairIdx t p 1), 1))
            (z := Sum.inl a) ((a, pairIdx t p 1), 2) (isLink_seg_symm (threeVertex_ends t) _)
          (Graph.Walk.cons (x := Sum.inr ((a, pairIdx t p 1), 1))
              (y := Sum.inr ((a, pairIdx t p 1), 0)) (z := Sum.inl a) ((a, pairIdx t p 1), 1)
              (isLink_seg_symm (threeVertex_ends t) _)
            (Graph.Walk.cons (x := Sum.inr ((a, pairIdx t p 1), 0)) (y := Sum.inl a)
                (z := Sum.inl a) ((a, pairIdx t p 1), 0) (isLink_seg_symm (threeVertex_ends t) _)
              (Graph.Walk.nil (Sum.inl a)))))))

theorem digonWalk_edges (t : ℕ) (a : Fin 3) (p : Fin t) :
    (digonWalk t a p).edges =
      [((a, pairIdx t p 0), 0), ((a, pairIdx t p 0), 1), ((a, pairIdx t p 0), 2),
        ((a, pairIdx t p 1), 2), ((a, pairIdx t p 1), 1), ((a, pairIdx t p 1), 0)] :=
  rfl

theorem mem_digonWalk_edges_iff (t : ℕ) (a : Fin 3) (p : Fin t) (e : (Fin 3 × Fin (2 * t)) × Fin 3) :
    e ∈ (digonWalk t a p).edges ↔ e.1.1 = a ∧ e.1.2.val / 2 = p.val := by
  rw [digonWalk_edges]
  obtain ⟨⟨b, i⟩, j⟩ := e
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq, Fin.ext_iff, pairIdx]
  fin_cases j <;> simp <;> omega

/-- The digon cycle of `H_t` at `(a, p)`: it is a closed trail with six distinct vertices. -/
def digonCycle (t : ℕ) (a : Fin 3) (p : Fin t) : Graph.Walk.Cycle (G := nativeHt t) where
  base := Sum.inl a
  walk := digonWalk t a p
  nonempty := by simp [digonWalk, Graph.Walk.length]
  trail := by
    simp only [Graph.Walk.IsTrail, digonWalk_edges, List.nodup_cons, List.mem_cons,
      List.mem_nil_iff, or_false, not_or, List.nodup_nil, and_true, Prod.mk.injEq, Fin.ext_iff,
      pairIdx]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> simp
  simple := by
    have h3 : ((a : Fin 3) : ℕ) ≠ ((a + 1 : Fin 3) : ℕ) := fun h => ne_succ_fin3 a (Fin.ext h)
    simp only [Graph.Walk.tails, digonWalk, List.nodup_cons, List.mem_cons, List.mem_nil_iff,
      or_false, not_or, List.nodup_nil, and_true, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq, Fin.ext_iff, pairIdx]
    simp only [h3, not_false_eq_true, true_and, and_true, Fin.val_zero, Fin.val_one,
      Nat.zero_ne_one]
    omega

open scoped Classical in
/-- The `3 t` digons form an even-cycle decomposition of `H_t`. -/
def digonDecomp (t : ℕ) : Graph.EvenCycleDecomposition (nativeHt t) where
  count := 3 * t
  cycles k := digonCycle t (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  even _ := ⟨3, rfl⟩
  covers e := ⟨fun _ => by
      have hlt : e.1.2.val / 2 < t := by have := e.1.2.isLt; omega
      refine ⟨finProdFinEquiv (e.1.1, ⟨e.1.2.val / 2, hlt⟩), ?_⟩
      show e ∈ (digonWalk t _ _).edges
      rw [Equiv.symm_apply_apply]
      exact (mem_digonWalk_edges_iff t _ _ e).2 ⟨rfl, rfl⟩,
    fun ⟨_, hk⟩ => Graph.Walk.edge_mem_of_mem_edges _ hk⟩
  unique := by
    intro e i j hi hj
    have hi' := (mem_digonWalk_edges_iff t _ _ e).1 hi
    have hj' := (mem_digonWalk_edges_iff t _ _ e).1 hj
    have hsymm : finProdFinEquiv.symm i = finProdFinEquiv.symm j :=
      Prod.ext (hi'.1.symm.trans hj'.1) (Fin.ext (hi'.2.symm.trans hj'.2))
    exact finProdFinEquiv.symm.injective hsymm

theorem nativeHt_hasKECD (t : ℕ) : Graph.HasKECD (nativeHt t) (3 * t) :=
  hasKECD_count (digonDecomp t)

open scoped Classical in
/-- Every even cycle of `H_t` has exactly two branch vertices. -/
theorem card_branch_eq_two (t : ℕ) (D : Graph.EvenCycleDecomposition (nativeHt t))
    (i : Fin D.count) :
    (Finset.univ.filter (fun v : Fin 3 => Sum.inl v ∈ (D.cycles i).vertexSupport)).card = 2 := by
  have h := NativeCycle.length_eq_three_mul (threeVertex_ends t) (D.cycles i) (D.even i)
  obtain ⟨m, hm⟩ := D.even i
  have hpos := (D.cycles i).nonempty
  have hle := Finset.card_le_univ (Finset.univ.filter (fun v : Fin 3 =>
    Sum.inl v ∈ (D.cycles i).vertexSupport))
  simp only [Fintype.card_fin] at hle
  omega

open scoped Classical in
/-- **Lower bound.** Every `k`-ecd of `H_t` has `3 t ≤ k`: each colour class holds at most one
even cycle, since two even cycles have two branch vertices each among three. -/
theorem nativeHt_three_mul_le {t k : ℕ} (h : Graph.HasKECD (nativeHt t) k) : 3 * t ≤ k := by
  obtain ⟨D, c, hc⟩ := h
  have hdeg : ∀ v : Fin 3, (Finset.univ.filter (fun i : Fin D.count =>
      Sum.inl v ∈ (D.cycles i).vertexSupport)).card = 2 * t := by
    intro v
    have h1 := Graph.degree_eq_two_mul_card_through D (Sum.inl v)
    rw [nativeHt_branch_degree] at h1
    omega
  have hsum : ∑ i : Fin D.count, (Finset.univ.filter (fun v : Fin 3 =>
      Sum.inl v ∈ (D.cycles i).vertexSupport)).card = ∑ _v : Fin 3, 2 * t := by
    calc ∑ i : Fin D.count, (Finset.univ.filter (fun v : Fin 3 =>
          Sum.inl v ∈ (D.cycles i).vertexSupport)).card
        = ∑ i : Fin D.count, ∑ v : Fin 3, (if Sum.inl v ∈ (D.cycles i).vertexSupport then 1 else 0) :=
          Finset.sum_congr rfl (fun i _ => Finset.card_filter _ _)
      _ = ∑ v : Fin 3, ∑ i : Fin D.count, (if Sum.inl v ∈ (D.cycles i).vertexSupport then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ v : Fin 3, (Finset.univ.filter (fun i : Fin D.count =>
          Sum.inl v ∈ (D.cycles i).vertexSupport)).card :=
          Finset.sum_congr rfl (fun v _ => (Finset.card_filter _ _).symm)
      _ = ∑ _v : Fin 3, 2 * t := Finset.sum_congr rfl (fun v _ => hdeg v)
  have hcard2 : ∑ i : Fin D.count, (Finset.univ.filter (fun v : Fin 3 =>
      Sum.inl v ∈ (D.cycles i).vertexSupport)).card = ∑ _i : Fin D.count, 2 :=
    Finset.sum_congr rfl (fun i _ => card_branch_eq_two t D i)
  have hcount : D.count = 3 * t := by
    have h1 : ∑ _i : Fin D.count, (2 : ℕ) = D.count * 2 := by simp
    have h2 : ∑ _v : Fin 3, 2 * t = 6 * t := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    omega
  have hinj : Function.Injective c := by
    intro i j hij
    by_contra hne
    have hd := hc i j hne hij
    have hi2 := card_branch_eq_two t D i
    have hj2 := card_branch_eq_two t D j
    obtain ⟨v, hv⟩ : (Finset.univ.filter (fun v : Fin 3 => Sum.inl v ∈ (D.cycles i).vertexSupport) ∩
        Finset.univ.filter (fun v : Fin 3 => Sum.inl v ∈ (D.cycles j).vertexSupport)).Nonempty := by
      rw [← Finset.card_pos]
      have h1 := Finset.card_union_add_card_inter
        (Finset.univ.filter (fun v : Fin 3 => Sum.inl v ∈ (D.cycles i).vertexSupport))
        (Finset.univ.filter (fun v : Fin 3 => Sum.inl v ∈ (D.cycles j).vertexSupport))
      have h2 := Finset.card_le_univ (Finset.univ.filter (fun v : Fin 3 =>
          Sum.inl v ∈ (D.cycles i).vertexSupport) ∪
        Finset.univ.filter (fun v : Fin 3 => Sum.inl v ∈ (D.cycles j).vertexSupport))
      simp only [Fintype.card_fin] at h2
      omega
    rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hv
    exact Set.disjoint_left.1 hd hv.1.2 hv.2.2
  have hk := Fintype.card_le_of_injective c hinj
  simp only [Fintype.card_fin] at hk
  omega

open scoped Classical in
/-- **Paper `thm:three-vertex-multigraphs` (P33).** The subdivision `H_t` of the three-vertex
multigraph has ecd index exactly `3 t`. -/
theorem nativeHt_ecdIndex (t : ℕ) : Graph.ecdIndex (nativeHt t) = ((3 * t : ℕ) : ℕ∞) :=
  Graph.ecdIndex_eq_of_isECDIndex ⟨nativeHt_hasKECD t, fun _ hl => nativeHt_three_mul_le hl⟩

/-- P33 (simplicity, `thm:three-vertex-multigraphs`): `H_t` is loopless and has no two edges with the
same ends, i.e. it is a simple graph in the sense of `Graph.Simple`. -/
theorem nativeHt_simple (t : ℕ) : (nativeHt t).Simple := inferInstance

/-- P33 (maximum degree, `thm:three-vertex-multigraphs`): for `t ≥ 1` the maximum degree of `H_t` is
`4t`: the three branch vertices have degree `4t`, and every subdivision vertex has degree `2`. -/
theorem nativeHt_maxDegree {t : ℕ} (ht : 1 ≤ t) : maxDegree (nativeHt t) = ((4 * t : ℕ) : ℕ∞) := by
  apply le_antisymm
  · refine maxDegree_le_of_forall fun x _ => ?_
    rcases x with v | ⟨e, i⟩
    · exact (nativeHt_branch_degree t v).le
    · rw [nativeHt_sub_degree t e i]
      omega
  · have hmem : (Sum.inl (0 : Fin 3) : Fin 3 ⊕ ((Fin 3 × Fin (2 * t)) × Fin 2)) ∈ V(nativeHt t) := by
      show (0 : Fin 3) ∈ V(threeVertexGraph t)
      exact Set.mem_univ _
    have h := degree_le_maxDegree (G := nativeHt t) hmem
    rw [nativeHt_branch_degree] at h
    exact h

end MECD.NativeHt
