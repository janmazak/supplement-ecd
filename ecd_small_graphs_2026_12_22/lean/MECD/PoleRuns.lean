module

public import MECD.PrereqE4
public import MECD.SharedLemmas.SharedLemmasE4d

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Blocks of an elementary cycle through a vertex set (E4f, Lemma A machinery)

Let `P` be a set of vertices of `X` (a pole). An edge is *inside* when both ends lie in `P`
(`Graph.InsideEdge`); otherwise it is a *cross* edge. A *block* of a walk `W` is a
segment `c₁ R c₂` of `W` where `R` is a walk inside `P` and `c₁`, `c₂` are cross edges at the
two ends of `R` (`IsBlock`). This file proves the walk-level facts that the odd-passage argument
(Lemma A) uses:

* `exists_fwd`: a walk from a pole vertex to an outside vertex leaves `P` after an inside walk;
* `exists_block_of_inside`: every inside edge of a cycle lies in a block;
* `exists_block_of_cross`: every cross edge at a pole vertex is an end of a block.

The hypothesis `CrossOut`: a cross edge with one end in `P` has its other end outside `P`.
-/

namespace Graph

universe u v

variable {α : Type u} {β : Type v}

/-- A cross edge with one end in `P` has its other end outside `P`. -/
def CrossOut (X : Graph α β) (P : Set α) : Prop :=
  ∀ (e : β) (u w : α), X.IsLink e u w → u ∈ P → ¬ InsideEdge X P e → w ∉ P

/-- `IsBlock X P W R c₁ c₂`: the walk `W` contains the segment `c₁ R c₂` where `R` is a walk inside `P`
(its vertices lie in `P`, its edges are inside), `c₁` and `c₂` are cross edges with ends outside `P`
on the far side. -/
def IsBlock (X : Graph α β) (P : Set α) {b : α} (W : X.Walk b b) {t u : α} (R : X.Walk t u)
    (c₁ c₂ : β) : Prop :=
  ∃ (a w : α) (h₁ : X.IsLink c₁ a t) (h₂ : X.IsLink c₂ u w) (p : X.Walk b a) (q : X.Walk w b),
    W = p.append (Graph.Walk.cons c₁ h₁ (R.append (Graph.Walk.cons c₂ h₂ q))) ∧
    a ∉ P ∧ w ∉ P ∧ (∀ z ∈ R.vertices, z ∈ P) ∧ (∀ f ∈ R.edges, InsideEdge X P f) ∧
    ¬ InsideEdge X P c₁ ∧ ¬ InsideEdge X P c₂

namespace PoleRuns

variable {X : Graph α β} {P : Set α}

/-- A walk from a pole vertex to an outside vertex leaves the pole: it is an inside walk followed by a
cross edge. -/
theorem exists_fwd {b y : α} (hb : b ∉ P) (hy : y ∈ P) (q : X.Walk y b) :
    ∃ (u w : α) (e : β) (h : X.IsLink e u w) (R : X.Walk y u) (q' : X.Walk w b),
      q = R.append (Graph.Walk.cons e h q') ∧ (∀ f ∈ R.edges, InsideEdge X P f) ∧
      (∀ z ∈ R.vertices, z ∈ P) ∧ ¬ InsideEdge X P e := by
  rcases Graph.Walk.exists_exit_or_stay (G := X) (S := P) q hy with ⟨_, hV⟩ | h
  · exact absurd (hV b (Graph.Walk.finish_mem_vertices q)) hb
  · obtain ⟨u, w, e, h, R, q', hq, hR, hV, hn⟩ := h
    exact ⟨u, w, e, h, R, q', hq, hR, hV, hn⟩

/-- Reversing a split at a cross edge: if `p.reverse = R ++ f :: p₀` then
`p = p₀.reverse ++ f :: R.reverse`. -/
theorem eq_reverse_split {b x v w₀ : α} (p : X.Walk b x) (R : X.Walk x v) (f : β)
    (hf : X.IsLink f v w₀) (p₀ : X.Walk w₀ b) (hp : p.reverse = R.append (Graph.Walk.cons f hf p₀)) :
    p = p₀.reverse.append (Graph.Walk.cons f hf.symm R.reverse) := by
  rw [← Graph.Walk.reverse_reverse p, hp, Graph.Walk.reverse_append]
  show (p₀.reverse.append (Graph.Walk.cons f hf.symm (Graph.Walk.nil _))).append R.reverse = _
  rw [Graph.Walk.append_assoc]
  rfl

/-- Edge membership in a walk built from an inside walk and an inside edge. -/
theorem inside_edges_of_reverse {t u : α} (R : X.Walk t u) (hR : ∀ f ∈ R.edges, InsideEdge X P f) :
    ∀ f ∈ R.reverse.edges, InsideEdge X P f := by
  intro f hf
  rw [Graph.Walk.edges_reverse, List.mem_reverse] at hf
  exact hR f hf

/-- Every inside edge of a cycle walk based outside `P` lies in a block of the walk. -/
theorem exists_block_of_inside (hcross : CrossOut X P) {b : α} (hb : b ∉ P) (W : X.Walk b b)
    {g : β} (hg : g ∈ W.edges) (hgi : InsideEdge X P g) :
    ∃ (t u : α) (R : X.Walk t u) (c₁ c₂ : β), IsBlock X P W R c₁ c₂ ∧ g ∈ R.edges := by
  obtain ⟨x, y, h, p, q, hW⟩ := Graph.Walk.exists_split_edge W hg
  have hx : x ∈ P := (hgi x y h).1
  have hy : y ∈ P := (hgi x y h).2
  obtain ⟨u, w₁, f₁, hf₁, R₁, q₁, hq₁, hR₁, hV₁, hn₁⟩ := exists_fwd hb hy q
  obtain ⟨v, w₀, f₀, hf₀, R₀, p₀, hp₀, hR₀, hV₀, hn₀⟩ := exists_fwd hb hx p.reverse
  have hvP : v ∈ P := hV₀ v (Graph.Walk.finish_mem_vertices R₀)
  have huP : u ∈ P := hV₁ u (Graph.Walk.finish_mem_vertices R₁)
  have hw₀ : w₀ ∉ P := hcross f₀ v w₀ hf₀ hvP hn₀
  have hw₁ : w₁ ∉ P := hcross f₁ u w₁ hf₁ huP hn₁
  refine ⟨v, u, R₀.reverse.append (Graph.Walk.cons g h R₁), f₀, f₁, ⟨w₀, w₁, hf₀.symm, hf₁,
    p₀.reverse, q₁, ?_, hw₀, hw₁, ?_, ?_, hn₀, hn₁⟩, ?_⟩
  · rw [hW, hq₁, eq_reverse_split p R₀ f₀ hf₀ p₀ hp₀]
    simp only [Graph.Walk.append_assoc, Graph.Walk.append]
  · intro z hz
    rw [Graph.Walk.mem_vertices_append, Graph.Walk.mem_vertices_reverse] at hz
    rcases hz with hz | hz
    · exact hV₀ z hz
    · simp only [Graph.Walk.vertices, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hx
      · exact hV₁ z hz
  · intro f hf
    rw [Graph.Walk.edges_append, List.mem_append] at hf
    rcases hf with hf | hf
    · exact hR₀ f (by rw [Graph.Walk.edges_reverse, List.mem_reverse] at hf; exact hf)
    · simp only [Graph.Walk.edges, List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact hgi
      · exact hR₁ f hf
  · simp [Graph.Walk.edges_append, Graph.Walk.edges]

/-- In a nodup list `l ++ e :: m`, the prefix avoids `e`. -/
theorem ne_of_mem_prefix_of_nodup {β' : Type*} {l m : List β'} {e : β'}
    (h : (l ++ e :: m).Nodup) : ∀ f ∈ l, f ≠ e :=
  fun f hf hfe => (List.nodup_append.mp h).2.2 f hf e (List.mem_cons_self) hfe

/-- The edge list of a walk `p ++ c :: (R ++ d :: q)` (as used in `IsBlock`). -/
theorem edges_of_block {p : X.Walk b a} {c₁ c₂ : β} {h₁ : X.IsLink c₁ a t} {h₂ : X.IsLink c₂ u w}
    {R : X.Walk t u} {q : X.Walk w b} :
    (p.append (Graph.Walk.cons c₁ h₁ (R.append (Graph.Walk.cons c₂ h₂ q)))).edges =
      p.edges ++ c₁ :: (R.edges ++ c₂ :: q.edges) := by
  simp [Graph.Walk.edges_append, Graph.Walk.edges]

/-- Two blocks of a walk through the same entry occurrence `c₁ = c₁'` have the same other occurrence and
the same run. -/
theorem unique_entry {b : α} {W : X.Walk b b} (hnd : W.edges.Nodup) {t u t' u' : α}
    {R : X.Walk t u} {R' : X.Walk t' u'} {c₁ c₂ c₁' c₂' : β}
    (hB : IsBlock X P W R c₁ c₂) (hB' : IsBlock X P W R' c₁' c₂') (he : c₁ = c₁') :
    c₂ = c₂' ∧ R.edges = R'.edges := by
  obtain ⟨a, w, h₁, h₂, p, q, hW, -, -, -, hRE, -, hn₂⟩ := hB
  obtain ⟨a', w', h₁', h₂', p', q', hW', -, -, -, hRE', -, hn₂'⟩ := hB'
  have e1 : W.edges = p.edges ++ c₁ :: (R.edges ++ c₂ :: q.edges) := by
    rw [hW, edges_of_block]
  have e2 : W.edges = p'.edges ++ c₁ :: (R'.edges ++ c₂' :: q'.edges) := by
    rw [hW', edges_of_block, he]
  have hp1 : (p.edges ++ c₁ :: (R.edges ++ c₂ :: q.edges)).Nodup := by rw [← e1]; exact hnd
  have hp2 : (p'.edges ++ c₁ :: (R'.edges ++ c₂' :: q'.edges)).Nodup := by rw [← e2]; exact hnd
  obtain ⟨-, -, hM⟩ := edges_split_unique (χ := fun f => f = c₁) p.edges p'.edges
    (R.edges ++ c₂ :: q.edges) (R'.edges ++ c₂' :: q'.edges) c₁ c₁
    (e1.symm.trans e2) (fun f hf => ne_of_mem_prefix_of_nodup hp1 f hf)
    (fun f hf => ne_of_mem_prefix_of_nodup hp2 f hf) rfl rfl
  obtain ⟨hR, hc2, -⟩ := edges_split_unique (χ := fun f => ¬ InsideEdge X P f) R.edges R'.edges
    (q.edges) (q'.edges) c₂ c₂' hM
    (fun f hf h => h (hRE f hf)) (fun f hf h => h (hRE' f hf)) hn₂ hn₂'
  exact ⟨hc2, hR⟩

/-- Two blocks of a walk through the same exit occurrence `c₂ = c₂'` have the same entry occurrence and
the same run. -/
theorem unique_exit {b : α} {W : X.Walk b b} (hnd : W.edges.Nodup) {t u t' u' : α}
    {R : X.Walk t u} {R' : X.Walk t' u'} {c₁ c₂ c₁' c₂' : β}
    (hB : IsBlock X P W R c₁ c₂) (hB' : IsBlock X P W R' c₁' c₂') (he : c₂ = c₂') :
    c₁ = c₁' ∧ R.edges = R'.edges := by
  obtain ⟨a, w, h₁, h₂, p, q, hW, -, -, -, hRE, hn₁, -⟩ := hB
  obtain ⟨a', w', h₁', h₂', p', q', hW', -, -, -, hRE', hn₁', -⟩ := hB'
  have e1 : W.edges = (p.edges ++ c₁ :: R.edges) ++ c₂ :: q.edges := by
    rw [hW, edges_of_block]; simp
  have e2 : W.edges = (p'.edges ++ c₁' :: R'.edges) ++ c₂ :: q'.edges := by
    rw [hW', edges_of_block, he]; simp
  have hp1 : ((p.edges ++ c₁ :: R.edges) ++ c₂ :: q.edges).Nodup := by rw [← e1]; exact hnd
  have hp2 : ((p'.edges ++ c₁' :: R'.edges) ++ c₂ :: q'.edges).Nodup := by rw [← e2]; exact hnd
  obtain ⟨hL, -, -⟩ := edges_split_unique (χ := fun f => f = c₂) (p.edges ++ c₁ :: R.edges)
    (p'.edges ++ c₁' :: R'.edges) q.edges q'.edges c₂ c₂ (e1.symm.trans e2)
    (fun f hf => ne_of_mem_prefix_of_nodup hp1 f hf)
    (fun f hf => ne_of_mem_prefix_of_nodup hp2 f hf) rfl rfl
  have hrev := congrArg List.reverse hL
  simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.cons_append,
    List.nil_append] at hrev
  obtain ⟨hR, hc1, -⟩ := edges_split_unique (χ := fun f => ¬ InsideEdge X P f)
    R.edges.reverse R'.edges.reverse (p.edges.reverse) (p'.edges.reverse) c₁ c₁'
    (by simpa using hrev) (fun f hf h => h (hRE f (List.mem_reverse.mp hf)))
    (fun f hf h => h (hRE' f (List.mem_reverse.mp hf))) hn₁ hn₁'
  exact ⟨hc1, List.reverse_injective hR⟩

/-- A cross occurrence cannot be the entry of one block and the exit of another: the vertex before it
would be outside `P` and inside `P` at once. -/
theorem mixed_absurd {b : α} {W : X.Walk b b} (hnd : W.edges.Nodup) {t u t' u' : α}
    {R : X.Walk t u} {R' : X.Walk t' u'} {c₁ c₂ c₁' c₂' : β}
    (hB : IsBlock X P W R c₁ c₂) (hB' : IsBlock X P W R' c₁' c₂') (he : c₁ = c₂') : False := by
  obtain ⟨a, w, h₁, h₂, p, q, hW, ha, -, -, -, -, -⟩ := hB
  obtain ⟨a', w', h₁', h₂', p', q', hW', -, -, hRV', -, -, -⟩ := hB'
  have e1 : W.edges = p.edges ++ c₁ :: (R.edges ++ c₂ :: q.edges) := by
    rw [hW, edges_of_block]
  have e2 : W.edges = (p'.edges ++ c₁' :: R'.edges) ++ c₁ :: q'.edges := by
    rw [hW', edges_of_block, ← he]; simp
  have hp1 : (p.edges ++ c₁ :: (R.edges ++ c₂ :: q.edges)).Nodup := by rw [← e1]; exact hnd
  have hp2 : ((p'.edges ++ c₁' :: R'.edges) ++ c₁ :: q'.edges).Nodup := by rw [← e2]; exact hnd
  obtain ⟨hL, -, -⟩ := edges_split_unique (χ := fun f => f = c₁) p.edges
    (p'.edges ++ c₁' :: R'.edges) (R.edges ++ c₂ :: q.edges) q'.edges c₁ c₁ (e1.symm.trans e2)
    (fun f hf => ne_of_mem_prefix_of_nodup hp1 f hf)
    (fun f hf => ne_of_mem_prefix_of_nodup hp2 f hf) rfl rfl
  have tW1 : W.tails = p.tails ++ (a :: (R.tails ++ u :: q.tails)) := by
    rw [hW]; simp [Graph.Walk.tails_append_split, Graph.Walk.tails]
  have tW2 : W.tails = (p'.tails ++ a' :: R'.tails) ++ (u' :: q'.tails) := by
    rw [hW']; simp [Graph.Walk.tails_append_split, Graph.Walk.tails, List.append_assoc]
  have hlen : p.tails.length = (p'.tails ++ a' :: R'.tails).length := by
    have h1 := congrArg List.length hL
    have hp := Graph.Walk.length_eq_edges_length p
    have hp' := Graph.Walk.length_eq_edges_length p'
    have hr' := Graph.Walk.length_eq_edges_length R'
    simp only [List.length_append, List.length_cons] at h1
    simp only [List.length_append, List.length_cons, Graph.Walk.tails_length]
    omega
  have hsplit := List.append_inj (tW1.symm.trans tW2) hlen
  have hau : a = u' := by
    have := hsplit.2
    simp only [List.cons.injEq] at this
    exact this.1
  have hu'P := hRV' u' (Graph.Walk.finish_mem_vertices R')
  exact ha (hau ▸ hu'P)

/-- Two blocks of one walk sharing a cross occurrence coincide: same entry and exit occurrences,
same run. -/
theorem block_unique {b : α} {W : X.Walk b b} (hnd : W.edges.Nodup) {t u t' u' : α}
    {R : X.Walk t u} {R' : X.Walk t' u'} {c₁ c₂ c₁' c₂' c : β}
    (hB : IsBlock X P W R c₁ c₂) (hB' : IsBlock X P W R' c₁' c₂')
    (hc : c = c₁ ∨ c = c₂) (hc' : c = c₁' ∨ c = c₂') :
    c₁ = c₁' ∧ c₂ = c₂' ∧ R.edges = R'.edges := by
  rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl
  · obtain ⟨h2, hR⟩ := unique_entry hnd hB hB' rfl
    exact ⟨rfl, h2, hR⟩
  · exact (mixed_absurd hnd hB hB' rfl).elim
  · exact (mixed_absurd hnd hB' hB rfl).elim
  · obtain ⟨h1, hR⟩ := unique_exit hnd hB hB' rfl
    exact ⟨h1, rfl, hR⟩

/-- A cross occurrence `c` of a base-outside walk, with pole end `x`, is an end occurrence of a block
whose pole end at `c` is `x`. -/
theorem exists_block_of_cross (hcross : CrossOut X P) {b : α} (hb : b ∉ P) (W : X.Walk b b)
    {c : β} (hc : c ∈ W.edges) (hci : ¬ InsideEdge X P c) {a x : α} (h : X.IsLink c a x)
    (hx : x ∈ P) :
    ∃ (s u : α) (R : X.Walk s u) (c₁ c₂ : β), IsBlock X P W R c₁ c₂ ∧
      ((c₁ = c ∧ s = x) ∨ (c₂ = c ∧ u = x)) := by
  obtain ⟨x0, y0, h', p, q, hW⟩ := Graph.Walk.exists_split_edge W hc
  rcases h.right_eq_or_eq h' with hx0 | hy0
  · -- the walk leaves `P` through `c` at `x`: read the block backwards from `x`
    subst hx0
    obtain ⟨v, w0, f0, hf0, R0, p0, hp0, hR0i, hR0v, hf0n⟩ := exists_fwd hb hx p.reverse
    have hvP : v ∈ P := hR0v v (Graph.Walk.finish_mem_vertices R0)
    have hw0 : w0 ∉ P := hcross f0 v w0 hf0 hvP hf0n
    have hy0P : y0 ∉ P := hcross c x y0 h' hx hci
    refine ⟨v, x, R0.reverse, f0, c, ⟨w0, y0, hf0.symm, h', p0.reverse, q, ?_, hw0, hy0P, ?_,
      ?_, hf0n, hci⟩, Or.inr ⟨rfl, rfl⟩⟩
    · rw [hW, eq_reverse_split p R0 f0 hf0 p0 hp0]
      simp only [Graph.Walk.append_assoc, Graph.Walk.append]
    · intro z hz
      exact hR0v z ((Graph.Walk.mem_vertices_reverse R0 z).mp hz)
    · exact inside_edges_of_reverse R0 hR0i
  · -- the walk enters `P` through `c` at `x`: read the block forwards from `x`
    subst hy0
    obtain ⟨u, w, f, hf, R, q', hq, hRi, hRv, hfn⟩ := exists_fwd hb hx q
    have huP : u ∈ P := hRv u (Graph.Walk.finish_mem_vertices R)
    have hwP : w ∉ P := hcross f u w hf huP hfn
    have hx0P : x0 ∉ P := hcross c x x0 h'.symm hx hci
    refine ⟨x, u, R, c, f, ⟨x0, w, h', hf, p, q', ?_, hx0P, hwP, hRv, hRi, hci, hfn⟩,
      Or.inl ⟨rfl, rfl⟩⟩
    rw [hW, hq]

end PoleRuns

end Graph
