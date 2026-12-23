module

public import MECD.PoleRuns

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Cycles read from a base outside the pole (E4f, Lemma A, cycle layer)

* `inside_of_link_mem`: an edge with both ends in `P` is inside (any link has both ends in `P`).
* `Walk.Cycle.vertex_mem_tails`: every vertex of an elementary cycle is a tail of it.
* `exists_outBase`: a cycle with a cross edge has a rotation (same edges, same tails) based outside `P`.
* `outWalk D k`: the canonical base-outside rotation of the `k`-th cycle (the cycle itself when its base
  is already outside `P`), used to read all blocks of that cycle in one walk.
-/

namespace Graph

universe u v

variable {α : Type u} {β : Type v}

namespace PoleRuns

variable {X : Graph α β} {P : Set α}

/-- An edge with a link whose two ends lie in `P` is inside `P`. -/
theorem inside_of_link {e : β} {x y : α} (h : X.IsLink e x y) (hx : x ∈ P) (hy : y ∈ P) :
    InsideEdge X P e := by
  intro u w hu
  rcases h.left_eq_or_eq hu with h1 | h1
  · have hw : y = w := h.right_unique (by rw [h1]; exact hu)
    exact ⟨by rw [← h1]; exact hx, by rw [← hw]; exact hy⟩
  · have h' : X.IsLink e w y := by rw [← h1]; exact h
    have hyu : y = u := h'.right_unique hu.symm
    exact ⟨by rw [← hyu]; exact hy, by rw [← h1]; exact hx⟩

/-- Every vertex of a nonempty closed walk is one of its tails. -/
theorem vertex_mem_tails (C : Graph.Walk.Cycle (G := X)) {z : α}
    (hz : z ∈ C.walk.vertices) : z ∈ C.walk.tails := by
  rw [Graph.vertices_eq_tails_append] at hz
  rcases List.mem_append.mp hz with h | h
  · exact h
  · rw [List.mem_singleton] at h
    rw [h]
    exact Graph.base_mem_tails_of_pos C.walk C.nonempty

/-- Both ends of an edge of a cycle are tails of the cycle. -/
theorem tails_of_link {C : Graph.Walk.Cycle (G := X)} {e : β} {x y : α}
    (he : e ∈ C.walk.edges) (h : X.IsLink e x y) : x ∈ C.walk.tails ∧ y ∈ C.walk.tails := by
  obtain ⟨x0, y0, h0, p, q, hW⟩ := Graph.Walk.exists_split_edge C.walk he
  have hx0 : x0 ∈ C.walk.tails := by
    rw [hW]
    simp [Graph.Walk.tails_append_split, Graph.Walk.tails]
  have hy0 : y0 ∈ C.walk.tails := by
    apply vertex_mem_tails C
    rw [hW, Graph.Walk.mem_vertices_append]
    right
    simp only [Graph.Walk.vertices, List.mem_cons]
    exact Or.inr (Graph.Walk.start_mem_vertices q)
  rcases h.left_eq_or_eq h0 with h1 | h1
  · have h0' : X.IsLink e x y0 := by rw [h1]; exact h0
    have h2 : y = y0 := h.right_unique h0'
    exact ⟨by rw [h1]; exact hx0, by rw [h2]; exact hy0⟩
  · have hy' : X.IsLink e y0 y := by rw [← h1]; exact h
    have h2 : y = x0 := hy'.right_unique h0.symm
    exact ⟨by rw [h1]; exact hy0, by rw [h2]; exact hx0⟩

/-- A cycle with a cross edge has a rotation based outside `P`, with the same edges and tails. -/
theorem exists_outBase {C : Graph.Walk.Cycle (G := X)}
    (h : ∃ e ∈ C.walk.edges, ¬ InsideEdge X P e) :
    ∃ D : Graph.Walk.Cycle (G := X), D.base ∉ P ∧ D.walk.edges.Perm C.walk.edges ∧
      D.walk.tails.Perm C.walk.tails := by
  obtain ⟨e, he, hn⟩ := h
  have key : ∃ u w, X.IsLink e u w ∧ ¬ (u ∈ P ∧ w ∈ P) := by
    by_contra hc
    exact hn (fun u w hl => by_contra fun hne => hc ⟨u, w, hl, hne⟩)
  obtain ⟨u, w, hl, hnot⟩ := key
  have hb : ∃ b ∈ C.walk.tails, b ∉ P := by
    obtain ⟨hu, hw⟩ := tails_of_link he hl
    rcases not_and_or.mp hnot with h1 | h1
    · exact ⟨u, hu, h1⟩
    · exact ⟨w, hw, h1⟩
  obtain ⟨b, hbt, hbP⟩ := hb
  obtain ⟨D, hDb, hDe, hDt⟩ := Graph.Walk.Cycle.exists_rotate C hbt
  exact ⟨D, hDb ▸ hbP, hDe, hDt⟩

/-- The pole end of a cross edge is unique: its other end lies outside `P`. -/
theorem pole_end_unique (hcross : CrossOut X P) {e : β} {a x a' x' : α}
    (h : X.IsLink e a x) (h' : X.IsLink e a' x') (hx : x ∈ P) (hx' : x' ∈ P)
    (hn : ¬ InsideEdge X P e) : x = x' := by
  rcases h.left_eq_or_eq h' with h1 | h1
  · have h2 : X.IsLink e a x' := by rw [h1]; exact h'
    exact h.right_unique h2
  · have ha : a ∉ P := hcross e x a h.symm hx hn
    have haP : a ∈ P := by rw [h1]; exact hx'
    exact absurd haP ha

/-- A block of a walk with nodup tails has nodup vertices: its vertex list is a sublist of the tails. -/
theorem block_vertices_nodup {b : α} {W : X.Walk b b} (hnd : W.tails.Nodup) {t u : α}
    {R : X.Walk t u} {c₁ c₂ : β} (hB : IsBlock X P W R c₁ c₂) : R.vertices.Nodup := by
  obtain ⟨a, w, h₁, h₂, p, q, hW, -, -, -, -, -, -⟩ := hB
  have ht : W.tails = p.tails ++ (a :: (R.tails ++ (u :: q.tails))) := by
    rw [hW]
    simp [Graph.Walk.tails_append_split, Graph.Walk.tails]
  have hL : (R.tails ++ (u :: q.tails)).Sublist W.tails := by
    rw [ht]
    exact (List.sublist_cons_self a _).trans (List.sublist_append_right _ _)
  have hsub : (R.tails ++ [u]).Sublist (R.tails ++ (u :: q.tails)) :=
    List.Sublist.append (List.Sublist.refl _)
      (List.singleton_sublist.mpr (List.mem_cons_self))
  rw [Graph.vertices_eq_tails_append]
  exact List.Nodup.sublist (hsub.trans hL) hnd

end PoleRuns

end Graph
