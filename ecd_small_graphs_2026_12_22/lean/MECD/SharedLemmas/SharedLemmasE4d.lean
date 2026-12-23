module

public import Cubic.Multigraph.Walk
public import Cubic.Multigraph.CycleIncidence

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Cycle rotation and run decomposition (E4d shared candidates)

General facts about edge-identified walks and elementary cycles of an arbitrary `Graph α β`,
without simplicity or degree assumptions. Each lemma is stated in the `Graph` namespace and
imports only Mathlib and `Cubic.*`, so the file can move into `Cubic/Multigraph/` unchanged.

* `Graph.Walk.exists_split_at_tail`: a walk through a tail splits there.
* `Graph.Walk.Cycle.exists_rotate`: a cycle can be rebased at any of its tails; the rotated
  cycle has the same edges and tails (as permutations).
* `Graph.InsideEdge G S e`: both ends of `e` lie in `S`.
* `Graph.Walk.exists_exit`: a walk starting in `S` and ending outside `S` leaves `S` through
  a non-inside edge after an inside path.
* `Graph.Walk.Cycle.exists_exit_run`: the same for an elementary cycle with base outside `S`,
  given one of its occurrences of an edge; the run is a path with distinct vertices.
-/

namespace Graph

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- An edge is internal to `S` when both of its ends lie in `S`. -/
def InsideEdge (G : Graph α β) (S : Set α) (e : β) : Prop :=
  ∀ u w, G.IsLink e u w → u ∈ S ∧ w ∈ S

namespace Walk

/-- A walk through a tail of itself splits at the tail. -/
theorem exists_split_at_tail {x y : α} (p : G.Walk x y) {a : α} (ha : a ∈ p.tails) :
    ∃ (q₁ : G.Walk x a) (q₂ : G.Walk a y), p = q₁.append q₂ := by
  induction p with
  | nil _ => simp [Graph.Walk.tails] at ha
  | @cons x' y' z e h q ih =>
    simp only [Graph.Walk.tails, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact ⟨Graph.Walk.nil _, Graph.Walk.cons e h q, rfl⟩
    · obtain ⟨q₁, q₂, hq⟩ := ih ha
      exact ⟨Graph.Walk.cons e h q₁, q₂, by rw [hq]; rfl⟩

/-- Rebasing a cycle at one of its tails: the new cycle has the same edges and tails as
permutations. -/
theorem Cycle.exists_rotate (C : Graph.Walk.Cycle (G := G)) {a : α} (ha : a ∈ C.walk.tails) :
    ∃ D : Graph.Walk.Cycle (G := G), D.base = a ∧
      D.walk.edges.Perm C.walk.edges ∧ D.walk.tails.Perm C.walk.tails := by
  obtain ⟨q₁, q₂, hp⟩ := exists_split_at_tail C.walk ha
  have hpos : 0 < (q₂.append q₁).length := by
    have h := C.nonempty
    rw [hp, Graph.Walk.length_append] at h
    rw [Graph.Walk.length_append]
    omega
  have hedges : C.walk.edges = q₁.edges ++ q₂.edges := by
    rw [hp, Graph.Walk.edges_append]
  have htails : C.walk.tails = q₁.tails ++ q₂.tails := by
    rw [hp, Graph.Walk.tails_append_split]
  have htrail : (q₂.append q₁).edges.Nodup := by
    have h := C.trail
    rw [Graph.Walk.IsTrail, hedges] at h
    rw [Graph.Walk.edges_append]
    exact (List.perm_append_comm).nodup_iff.mpr h
  have hsimple : (q₂.append q₁).tails.Nodup := by
    have h := C.simple
    rw [htails] at h
    rw [Graph.Walk.tails_append_split]
    exact (List.perm_append_comm).nodup_iff.mpr h
  refine ⟨⟨⟨a, q₂.append q₁, hpos, htrail⟩, hsimple⟩, rfl, ?_, ?_⟩
  · show (q₂.append q₁).edges.Perm C.walk.edges
    rw [Graph.Walk.edges_append, hedges]
    exact List.perm_append_comm
  · show (q₂.append q₁).tails.Perm C.walk.tails
    rw [Graph.Walk.tails_append_split, htails]
    exact List.perm_append_comm

/-- A walk that starts in `S` either stays in `S` along internal edges, or leaves through its
first non-internal edge after a walk inside `S`. -/
theorem exists_exit_or_stay {S : Set α} {b : α} :
    ∀ {y : α} (q : G.Walk y b), y ∈ S →
      ((∀ e ∈ q.edges, G.InsideEdge S e) ∧ (∀ z ∈ q.vertices, z ∈ S)) ∨
      ∃ (u w : α) (e : β) (h : G.IsLink e u w) (R : G.Walk y u) (q' : G.Walk w b),
        q = R.append (Graph.Walk.cons e h q') ∧
        (∀ f ∈ R.edges, G.InsideEdge S f) ∧ (∀ z ∈ R.vertices, z ∈ S) ∧
        ¬ G.InsideEdge S e := by
  intro y q
  induction q with
  | nil _ =>
    intro hy
    refine Or.inl ⟨by simp [Graph.Walk.edges], ?_⟩
    intro z hz
    simp only [Graph.Walk.vertices, List.mem_singleton] at hz
    subst hz
    exact hy
  | @cons y' w _ e h q' ih =>
    intro hy
    by_cases hI : G.InsideEdge S e
    · have hw : w ∈ S := (hI _ _ h).2
      rcases ih hw with ⟨hE, hV⟩ | ⟨u, w', f, hf, R, q'', hq, hRE, hRV, hnot⟩
      · refine Or.inl ⟨?_, ?_⟩
        · intro f hf
          simp only [Graph.Walk.edges, List.mem_cons] at hf
          rcases hf with rfl | hf
          · exact hI
          · exact hE f hf
        · intro z hz
          simp only [Graph.Walk.vertices, List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact hy
          · exact hV z hz
      · refine Or.inr ⟨u, w', f, hf, Graph.Walk.cons e h R, q'', ?_, ?_, ?_, hnot⟩
        · rw [hq]; rfl
        · intro g hg
          simp only [Graph.Walk.edges, List.mem_cons] at hg
          rcases hg with rfl | hg
          · exact hI
          · exact hRE g hg
        · intro z hz
          simp only [Graph.Walk.vertices, List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact hy
          · exact hRV z hz
    · refine Or.inr ⟨y', w, e, h, Graph.Walk.nil y', q', rfl, ?_, ?_, hI⟩
      · intro f hf
        simp [Graph.Walk.edges] at hf
      · intro z hz
        simp only [Graph.Walk.vertices, List.mem_singleton] at hz
        subst hz
        exact hy

/-- An elementary cycle, cut at an occurrence `e` from `x` to `y`, leaves the part after `e` as a
walk from `y` to the base. If the base lies outside `S` and `y` lies inside, that part leaves
`S` through a non-internal edge `e'` after an inside walk `R`, whose vertices are distinct. -/
theorem Cycle.exists_exit_run (C : Graph.Walk.Cycle (G := G)) {S : Set α} (hb : C.base ∉ S)
    {x y : α} {e : β} (h : G.IsLink e x y) {p : G.Walk C.base x}
    {q : G.Walk y C.base} (hC : C.walk = p.append (Graph.Walk.cons e h q)) (hy : y ∈ S) :
    ∃ (u w : α) (e' : β) (h' : G.IsLink e' u w) (R : G.Walk y u) (q' : G.Walk w C.base),
      q = R.append (Graph.Walk.cons e' h' q') ∧ R.vertices.Nodup ∧
      (∀ f ∈ R.edges, G.InsideEdge S f) ∧ (∀ z ∈ R.vertices, z ∈ S) ∧
      ¬ G.InsideEdge S e' ∧ e' ∈ q.edges ∧ e' ≠ e := by
  have hnodup : (p.tails ++ x :: q.tails).Nodup := by
    have h1 := C.simple
    rw [hC, Graph.Walk.tails_append_split] at h1
    simpa [Graph.Walk.tails] using h1
  have htrail : (p.edges ++ e :: q.edges).Nodup := by
    have h1 := C.trail
    rw [Graph.Walk.IsTrail, hC, Graph.Walk.edges_append] at h1
    simpa [Graph.Walk.edges] using h1
  have hfin : C.base ∈ q.vertices := Graph.Walk.finish_mem_vertices q
  rcases exists_exit_or_stay q hy with ⟨_, hV⟩ | ⟨u, w, e', h', R, q', hq, hRE, hRV, hnot⟩
  · exact absurd (hV _ hfin) hb
  · have hqn : q.tails.Nodup :=
      List.Nodup.sublist ((List.sublist_cons_self x q.tails).trans
        (List.sublist_append_right p.tails (x :: q.tails))) hnodup
    have hq' : q.tails = R.tails ++ u :: q'.tails := by
      rw [hq, Graph.Walk.tails_append_split]
      simp [Graph.Walk.tails]
    rw [hq'] at hqn
    have hsplit := List.nodup_append.mp hqn
    have hRv : R.vertices.Nodup := by
      rw [Graph.vertices_eq_tails_append]
      refine List.nodup_append.mpr ⟨hsplit.1, by simp, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb
      rw [hb]
      exact hsplit.2.2 a ha u List.mem_cons_self
    have hcons : e ∉ q.edges := by
      have h2 := (List.nodup_append.mp htrail).2.1
      exact (List.nodup_cons.mp h2).1
    have hmem : e' ∈ q.edges := by
      rw [hq, Graph.Walk.edges_append]
      simp [Graph.Walk.edges]
    refine ⟨u, w, e', h', R, q', hq, hRv, hRE, hRV, hnot, hmem, ?_⟩
    intro he'
    exact hcons (he' ▸ hmem)

/-- The start of a walk between distinct vertices is one of its tails. -/
theorem start_mem_tails_of_ne {x y : α} (p : G.Walk x y) (hxy : x ≠ y) : x ∈ p.tails := by
  cases p with
  | nil _ => exact absurd rfl hxy
  | cons e h q => simp [Graph.Walk.tails]

/-- Cutting an elementary cycle at two distinct vertices gives two vertex-nodup arcs whose edges
are the edges of the cycle. -/
theorem Cycle.exists_two_arcs (C : Graph.Walk.Cycle (G := G)) {x y : α}
    (hx : x ∈ C.walk.tails) (hy : y ∈ C.walk.tails) (hxy : x ≠ y) :
    ∃ (P : G.Walk x y) (Q : G.Walk y x), P.vertices.Nodup ∧ Q.vertices.Nodup ∧
      (P.edges ++ Q.edges).Perm C.walk.edges := by
  obtain ⟨D, hD, hDe, hDt⟩ := C.exists_rotate hx
  obtain ⟨⟨base, walk, hpos, htrail⟩, hsimple⟩ := D
  simp only at hD hDe hDt
  subst hD
  have hyW : y ∈ walk.tails := hDt.mem_iff.mpr hy
  obtain ⟨P, Q, hPQ⟩ := exists_split_at_tail walk hyW
  subst hPQ
  have hnd : (P.tails ++ Q.tails).Nodup := by
    rw [← tails_append_split]
    exact hsimple
  have hnd' := List.nodup_append.mp hnd
  have hPstart : base ∈ P.tails := start_mem_tails_of_ne P hxy
  have hQstart : y ∈ Q.tails := start_mem_tails_of_ne Q hxy.symm
  refine ⟨P, Q, ?_, ?_, ?_⟩
  · rw [Graph.vertices_eq_tails_append]
    refine List.nodup_append.mpr ⟨hnd'.1, by simp, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    rw [hb]
    exact hnd'.2.2 a ha y hQstart
  · rw [Graph.vertices_eq_tails_append]
    refine List.nodup_append.mpr ⟨hnd'.2.1, by simp, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    rw [hb]
    exact fun h => hnd'.2.2 base hPstart a ha h.symm
  · simpa [Graph.Walk.edges_append] using hDe

end Walk

/-- Splitting an edge list at a non-`χ` block versus a `χ` edge is determined by the first `χ` edge:
if `l₁ ++ e₁ :: m₁ = l₂ ++ e₂ :: m₂`, every element of `l₁` and `l₂` avoids `χ`, and `χ e₁`, `χ e₂`
hold, then the prefixes and the marked edges agree. -/
theorem edges_split_unique {χ : β → Prop} :
    ∀ (l₁ l₂ m₁ m₂ : List β) (e₁ e₂ : β), l₁ ++ e₁ :: m₁ = l₂ ++ e₂ :: m₂ →
      (∀ f ∈ l₁, ¬ χ f) → (∀ f ∈ l₂, ¬ χ f) → χ e₁ → χ e₂ →
      l₁ = l₂ ∧ e₁ = e₂ ∧ m₁ = m₂
  | [], [], m₁, m₂, e₁, e₂, h, _, _, _, _ => by
      simp only [List.nil_append, List.cons.injEq] at h
      exact ⟨rfl, h.1, h.2⟩
  | [], a :: l₂, m₁, m₂, e₁, e₂, h, _, hl₂, hχ₁, _ => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ hχ₁) (hl₂ a (by simp))
  | a :: l₁, [], m₁, m₂, e₁, e₂, h, hl₁, _, _, hχ₂ => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ hχ₂) (hl₁ a (by simp))
  | a :: l₁, b :: l₂, m₁, m₂, e₁, e₂, h, hl₁, hl₂, hχ₁, hχ₂ => by
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨hab, hrest⟩ := h
      subst hab
      obtain ⟨h1, h2, h3⟩ := edges_split_unique l₁ l₂ m₁ m₂ e₁ e₂ hrest
        (fun f hf => hl₁ f (by simp [hf])) (fun f hf => hl₂ f (by simp [hf])) hχ₁ hχ₂
      exact ⟨by rw [h1], h2, h3⟩

end Graph
