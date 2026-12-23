module
public import Cubic.Multigraph.Walk
public import Cubic.Multigraph.CycleIncidence
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Group.Nat.Even
@[expose] public section

/-!
# Alternating walks and closed walks with few incident edges

* `Graph.Walk.split`: splitting a walk at one of its vertices gives a factorisation of its edge list.
* `Graph.Walk.alt_even`: along a walk whose consecutive edges have opposite sides, the walk has even
  length iff its first and last edges have different sides.
* `Graph.Walk.tails_nodup_of_closed`: a closed walk whose traversed edges meet each vertex in at
  most two of them departs from each vertex at most once.
-/

namespace Graph

open scoped Classical

variable {α β : Type*}

variable {G : Graph α β}

/-! Parity of alternating lists and walks. -/

/-- Boolean helper: if `x ≠ y`, then `¬ (y ≠ z)` is equivalent to `x ≠ z`. -/
private theorem bool_key : ∀ x y z : Bool, x ≠ y → (¬ (y ≠ z) ↔ x ≠ z) := by
  decide

/-- Along a list whose consecutive entries have opposite sides, the list has even length iff its
first and last entries have different sides. -/
private theorem even_length_iff_head_last (s : β → Bool) (L : List β) :
    ∀ (e g : β), L.IsChain (fun a b => s a ≠ s b) → L.head? = some e →
      L.getLast? = some g → (Even L.length ↔ s e ≠ s g) := by
  induction L with
  | nil =>
    intro e g _ h _
    simp at h
  | cons a L ih =>
    intro e g hch he hg
    have hae : a = e := by simpa using he
    subst hae
    cases L with
    | nil =>
      have hag : a = g := by simpa using hg
      subst hag
      simp
    | cons b L =>
      have hg' : (b :: L).getLast? = some g := by simpa using hg
      have hch' := List.isChain_cons_cons.mp hch
      have hab : s a ≠ s b := hch'.1
      have hrec := ih b g hch'.2 rfl hg'
      rw [List.length_cons, Nat.even_add_one, hrec]
      exact bool_key (s a) (s b) (s g) hab

/-- Splitting a walk at one of its vertices: the edge list of the walk is the concatenation of the
edge lists of the two halves. -/
theorem Walk.split {u y : α} (p : G.Walk u y) (a : α) (ha : a ∈ p.vertices) :
    ∃ (q : G.Walk u a) (r : G.Walk a y), p.edges = q.edges ++ r.edges := by
  revert ha
  induction p with
  | nil x =>
    intro ha
    have hax : a = x := by simpa [Graph.Walk.vertices] using ha
    subst hax
    exact ⟨Graph.Walk.nil _, Graph.Walk.nil _, by simp [Graph.Walk.edges]⟩
  | @cons b c d e h p ih =>
    intro ha
    simp only [Graph.Walk.vertices, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact ⟨Graph.Walk.nil _, Graph.Walk.cons e h p, by simp [Graph.Walk.edges]⟩
    · obtain ⟨q, r, hqr⟩ := ih ha
      exact ⟨Graph.Walk.cons e h q, r, by simp [Graph.Walk.edges, hqr]⟩

/-- Along a walk whose consecutive edges have opposite sides under `s`, the walk has even length
iff its first and last edges have different sides. -/
theorem Walk.alt_even {x y : α} (p : G.Walk x y) (s : β → Bool)
    (hch : p.edges.IsChain (fun e f => s e ≠ s f)) (e g : β)
    (he : p.edges.head? = some e) (hg : p.edges.getLast? = some g) :
    Even p.length ↔ s e ≠ s g := by
  rw [Graph.Walk.length_eq_edges_length]
  exact even_length_iff_head_last s p.edges e g hch he hg

/-! Closed walks with few incident edges have distinct departure vertices. -/

/-- In a loopless multigraph, a closed walk whose traversed edges meet each vertex in at most two
of them (as counted in the edge list) departs from each vertex at most once. The edge-nodup
hypothesis is not needed for this conclusion; it is kept (unused) so the statement matches the
planned call sites. -/
theorem Walk.tails_nodup_of_closed [G.Loopless] {a : α} (p : G.Walk a a)
    (_hnodup : p.edges.Nodup)
    (hT : ∀ v, (p.edges.filter (fun e => decide (G.Inc e v))).length ≤ 2) :
    p.tails.Nodup := by
  have hnl : ∀ {e : β} {x z : α}, G.IsLink e x z → x ≠ z := by
    intro e x z h hxz
    subst hxz
    exact Graph.Loopless.not_isLoopAt e x h
  rw [List.nodup_iff_count_le_one]
  intro v
  have h1 := countP_incident_closed hnl p v
  have h2 := hT v
  rw [← List.countP_eq_length_filter] at h2
  have hcount : ∀ l : List α,
      l.count v = l.countP (fun u => decide (v = u)) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.count_cons, List.countP_cons, ih]
      by_cases hav : v = a
      · subst hav
        simp
      · have hva : a ≠ v := fun h => hav h.symm
        simp [hav, hva]
  have hc := hcount p.tails
  omega

end Graph
