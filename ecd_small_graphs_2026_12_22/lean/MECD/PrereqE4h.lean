module

public import MECD.SharedLemmas.SharedLemmasE4d

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Splitting walks along edge lists (E4h, general)

Graph-level facts with no paper content, written to be movable into `Cubic/Multigraph/` unchanged:

* `Graph.Walk.split_prefix_edges`: a walk whose edge list is `r ++ L` splits as a walk with edges
  `r` followed by a walk with edges `L`.
* `Graph.Walk.exists_cons_of_edges_cons`: a walk whose edge list starts with `e` is an `e`-step.
* `Graph.Walk.eq_of_edges_nil`: a walk without edges is trivial (its ends agree).
* `Graph.split_last_unique`: a list `l ++ c :: m` determines `c` from `m` when `m` avoids `χ`.
-/

namespace Graph

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

namespace Walk

/-- A walk whose edge list is `r ++ L` splits at the end of its first `r` edges. -/
theorem split_prefix_edges {x y : α} : ∀ (Q : G.Walk x y) (r L : List β), Q.edges = r ++ L →
    ∃ (z : α) (P₂ : G.Walk x z) (P₃ : G.Walk z y), Q = P₂.append P₃ ∧ P₂.edges = r ∧ P₃.edges = L
  | .nil x0, r, L, h => by
      simp only [Walk.edges] at h
      have hr : r = [] := (List.append_eq_nil_iff.mp h.symm).1
      have hL : L = [] := (List.append_eq_nil_iff.mp h.symm).2
      subst hr hL
      exact ⟨x0, .nil x0, .nil x0, rfl, rfl, rfl⟩
  | .cons (z := z) e h Q, r, L, hQ => by
      cases r with
      | nil =>
          exact ⟨_, .nil _, .cons e h Q, rfl, rfl, by simpa [Walk.edges] using hQ⟩
      | cons f r' =>
          simp only [Walk.edges, List.cons_append, List.cons.injEq] at hQ
          obtain ⟨rfl, hrest⟩ := hQ
          obtain ⟨w, P₂, P₃, hsplit, h2, h3⟩ := split_prefix_edges Q r' L hrest
          refine ⟨w, .cons e h P₂, P₃, ?_, ?_, h3⟩
          · rw [hsplit]; rfl
          · simp only [Walk.edges, h2]

/-- A walk whose edge list starts with `e` begins with an `e`-step. -/
theorem exists_cons_of_edges_cons {x y : α} {e : β} {L : List β} (Q : G.Walk x y)
    (hQ : Q.edges = e :: L) :
    ∃ (z : α) (h : G.IsLink e x z) (Q' : G.Walk z y), Q = Walk.cons e h Q' ∧ Q'.edges = L := by
  cases Q with
  | nil _ => simp [Walk.edges] at hQ
  | cons f h Q' =>
      simp only [Walk.edges, List.cons.injEq] at hQ
      obtain ⟨rfl, hL⟩ := hQ
      exact ⟨_, h, Q', rfl, hL⟩

/-- A walk without edges is trivial: its two ends agree. -/
theorem eq_of_edges_nil {x y : α} (Q : G.Walk x y) (hQ : Q.edges = []) : x = y := by
  cases Q with
  | nil _ => rfl
  | cons f h Q' => simp [Walk.edges] at hQ

/-- Vertices of a concatenation. -/
theorem vertices_append_eq {x y z : α} (p : G.Walk x y) (q : G.Walk y z) :
    (p.append q).vertices = p.vertices ++ q.vertices.tail := by
  induction p with
  | nil x' =>
    cases q with
    | nil _ => rfl
    | cons e h q' => simp [Graph.Walk.append, Graph.Walk.vertices]
  | cons e h p ih => simp [Graph.Walk.append, Graph.Walk.vertices, ih]

/-- Vertices of a reversed walk are those of the walk, reversed. -/
theorem vertices_reverse_eq {x y : α} (p : G.Walk x y) :
    p.reverse.vertices = p.vertices.reverse := by
  induction p with
  | nil x => rfl
  | cons e h p ih =>
    rw [Graph.Walk.reverse, vertices_append_eq]
    simp [Graph.Walk.vertices, ih]

/-- Reversing a vertex-simple walk keeps it vertex-simple. -/
theorem vertices_nodup_reverse {x y : α} {p : G.Walk x y} (hp : p.vertices.Nodup) :
    p.reverse.vertices.Nodup := by
  rw [vertices_reverse_eq]
  exact List.nodup_reverse.mpr hp

end Walk

/-- In a list `l ++ c :: m` whose tail `m` avoids `χ`, with `χ c`, the marked element and the
tail are determined by the list. -/
theorem split_last_unique {χ : β → Prop} :
    ∀ (l l' m m' : List β) (c c' : β), l ++ c :: m = l' ++ c' :: m' →
      (∀ f ∈ m, ¬ χ f) → (∀ f ∈ m', ¬ χ f) → χ c → χ c' →
      c = c' ∧ m = m' ∧ l = l' := by
  intro l l' m m' c c' h hm hm' hc hc'
  have h2 := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.append_assoc,
    List.singleton_append] at h2
  obtain ⟨h1, h2', h3⟩ := edges_split_unique m.reverse m'.reverse l.reverse l'.reverse c c'
    (by simpa using h2) (fun f hf => hm f (List.mem_reverse.mp hf))
    (fun f hf => hm' f (List.mem_reverse.mp hf)) hc hc'
  exact ⟨h2', List.reverse_injective h1, List.reverse_injective h3⟩

end Graph
