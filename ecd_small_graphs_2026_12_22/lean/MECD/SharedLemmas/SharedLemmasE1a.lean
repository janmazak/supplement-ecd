module

public import Cubic.Multigraph.Decomposition
public import Cubic.Multigraph.Degree
public import Cubic.Multigraph.Transport
public import Cubic.Multigraph.TransportWalk
public import Cubic.Multigraph.EvenCycleCounts
public import Cubic.Multigraph.EvenCycleBounds
public import MECD.SharedLemmas.SharedLemmasE1
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Nat
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Data.Nat.Find

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Shared candidates: even-cycle counting, edge parity, even girth and relabelled cycles

General facts about `Graph.EvenCycleDecomposition` and `Graph.Walk.Cycle` on multigraphs, prepared
for promotion into `Cubic/Multigraph/`. They mention no palette, `Graph.HasKECD`, or ecd index. Content:

* `Graph.edge_subset_card_even_of_cycle_closed`: an edge set that is a union of whole cycles of a
  decomposition has even cardinality.
* `Graph.EvenCycleLengthOccurs`, `Graph.evenGirth` and its lemmas: the least length of an even
  elementary cycle, defined by `Nat.find`.
* `Graph.exists_cycle_inside_edge_subset`, `Graph.selected_cycle_supports_cover_edge_subset`:
  cycle-closed edge subsets are covered by the cycles inside them.
* `Graph.Walk.Cycle.edgeSupport_mapCycle`, `Graph.Walk.Cycle.vertexSupport_mapCycle`: supports of
  a cycle transported along a relabelling.
-/

namespace Graph

open Classical

universe u v u' v'

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- An edge set `s` of `G` that is a union of whole cycles of a decomposition has even cardinality:
every cycle either lies inside `s` or misses it, and the cycles inside `s` partition `s`. -/
theorem edge_subset_card_even_of_cycle_closed [DecidableEq β] (D : Graph.EvenCycleDecomposition G)
    (s : Finset β) (hs : (s : Set β) ⊆ E(G))
    (hclosed : ∀ i : Fin D.count, (D.cycles i).edgeSupport ⊆ (s : Set β) ∨
      Disjoint (D.cycles i).edgeSupport (s : Set β)) :
    Even s.card := by
  set inside : Finset (Fin D.count) :=
    Finset.univ.filter (fun i => (D.cycles i).edgeSupport ⊆ (s : Set β)) with hinside
  set edgesOf : Fin D.count → Finset β := fun i => (D.cycles i).walk.edges.toFinset with hedgesOf
  have hcard_edges : ∀ i, (edgesOf i).card = (D.cycles i).walk.length := by
    intro i
    rw [hedgesOf]
    simp only
    rw [List.toFinset_card_of_nodup (D.edge_list_nodup i), Graph.Walk.length_eq_edges_length]
  have hs_eq : s = inside.biUnion edgesOf := by
    ext e
    simp only [Finset.mem_biUnion]
    constructor
    · intro he
      obtain ⟨i, hi⟩ := (D.covers e).mp (hs he)
      refine ⟨i, ?_, ?_⟩
      · rw [hinside, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases hclosed i with hsub | hdisj
        · exact hsub
        · exact False.elim (Set.disjoint_left.mp hdisj (show e ∈ (D.cycles i).edgeSupport from hi)
            (show e ∈ (s : Set β) from he))
      · rw [hedgesOf]
        simp only
        exact List.mem_toFinset.mpr hi
    · rintro ⟨i, hi, he⟩
      rw [hinside, Finset.mem_filter] at hi
      exact hi.2 (List.mem_toFinset.mp he)
  have hdisj : (inside : Set (Fin D.count)).PairwiseDisjoint edgesOf := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro e hei hej
    exact hij (D.unique (List.mem_toFinset.mp hei) (List.mem_toFinset.mp hej))
  rw [hs_eq, Finset.card_biUnion hdisj]
  refine Finset.even_sum _ fun i _ => ?_
  rw [hcard_edges i]
  exact D.even i

/-- The graph has an elementary cycle of length `n`, and `n` is even. -/
def EvenCycleLengthOccurs (G : Graph α β) (n : ℕ) : Prop :=
  ∃ C : Graph.Walk.Cycle (G := G), C.walk.length = n ∧ ∃ m : ℕ, n = 2 * m

/-- The even girth: the least length of an even elementary cycle, defined from the actual cycles. -/
noncomputable def evenGirth {G : Graph α β} (h : ∃ n : ℕ, EvenCycleLengthOccurs G n) : ℕ := by
  classical
  exact Nat.find h

theorem evenGirth_spec {G : Graph α β} (h : ∃ n : ℕ, EvenCycleLengthOccurs G n) :
    EvenCycleLengthOccurs G (evenGirth h) := by
  classical
  exact Nat.find_spec h

theorem evenGirth_min {G : Graph α β} (h : ∃ n : ℕ, EvenCycleLengthOccurs G n)
    (C : Graph.Walk.Cycle (G := G)) (hm : ∃ m : ℕ, C.walk.length = 2 * m) :
    evenGirth h ≤ C.walk.length := by
  classical
  apply Nat.find_min' h
  exact ⟨C, rfl, hm⟩

theorem evenGirth_pos {G : Graph α β} (h : ∃ n : ℕ, EvenCycleLengthOccurs G n) :
    0 < evenGirth h := by
  obtain ⟨C, hlen, _⟩ := evenGirth_spec h
  rw [← hlen]
  exact C.nonempty

theorem evenGirth_proof_irrel {G : Graph α β} (h₁ h₂ : ∃ n : ℕ, EvenCycleLengthOccurs G n) :
    evenGirth h₁ = evenGirth h₂ := by
  rw [Subsingleton.elim h₁ h₂]

/-- Any even cycle decomposition of a graph with an edge contains an even cycle length. -/
theorem exists_even_cycle_length_occurs (D : Graph.EvenCycleDecomposition G)
    (hE : Nonempty E(G)) :
    ∃ n : ℕ, EvenCycleLengthOccurs G n := by
  rcases hE with ⟨e⟩
  obtain ⟨i, _⟩ := (D.covers e.1).mp e.2
  obtain ⟨m, hm⟩ := D.even i
  exact ⟨(D.cycles i).walk.length, D.cycles i, rfl, m, by omega⟩

/-- The even girth bounds the number of cycles of a decomposition by the edge count:
`evenGirth * count ≤ |E(G)|`. -/
theorem evenGirth_mul_card_le_edge_card (D : Graph.EvenCycleDecomposition G)
    (hG : ∃ n : ℕ, EvenCycleLengthOccurs G n) :
    evenGirth hG * D.count ≤ Nat.card E(G) := by
  apply card_mul_length_le_edge_card D
  intro i
  obtain ⟨m, hm⟩ := D.even i
  exact evenGirth_min hG (D.cycles i) ⟨m, by omega⟩

/-- A set `s` of edges such that each cycle of a decomposition lies inside `s` or misses it: an edge
of `s` lies on a cycle inside `s`. -/
theorem exists_cycle_inside_edge_subset (D : Graph.EvenCycleDecomposition G) (s : Set β)
    (hsE : s ⊆ E(G))
    (hclosed : ∀ i : Fin D.count,
      (D.cycles i).edgeSupport ⊆ s ∨ Disjoint (D.cycles i).edgeSupport s)
    {e : β} (he : e ∈ s) :
    ∃ i : Fin D.count, (D.cycles i).edgeSupport ⊆ s ∧ e ∈ (D.cycles i).edgeSupport := by
  obtain ⟨i, hi⟩ := (D.covers e).mp (hsE he)
  have hie : e ∈ (D.cycles i).edgeSupport := hi
  rcases hclosed i with hsub | hdisj
  · exact ⟨i, hsub, hie⟩
  · exact False.elim (Set.disjoint_left.mp hdisj hie he)

/-- The cycles of a decomposition lying inside a cycle-closed edge set `s` cover `s`. -/
theorem selected_cycle_supports_cover_edge_subset (D : Graph.EvenCycleDecomposition G)
    (s : Set β) (hsE : s ⊆ E(G))
    (hclosed : ∀ i : Fin D.count,
      (D.cycles i).edgeSupport ⊆ s ∨ Disjoint (D.cycles i).edgeSupport s) :
    (⋃ i ∈ Finset.univ.filter (fun i : Fin D.count => (D.cycles i).edgeSupport ⊆ s),
      (D.cycles i).edgeSupport) = s := by
  ext e
  simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
  constructor
  · rintro ⟨i, hi, heC⟩
    exact hi heC
  · intro he
    obtain ⟨i, hsub, heC⟩ := exists_cycle_inside_edge_subset D s hsE hclosed he
    exact ⟨i, hsub, heC⟩

section Relabel

variable {α' : Type u'} {β' : Type v'} {H : Graph α' β'}

/-- The edge support of a cycle transported along an isomorphism is the image of its edge support. -/
theorem Walk.Cycle.edgeSupport_mapCycle (f : Graph.Iso G H) (C : Graph.Walk.Cycle (G := G)) :
    (Graph.Iso.mapCycle f C).edgeSupport = f.edgeEquiv '' C.edgeSupport := by
  ext x
  constructor
  · intro hx
    change x ∈ (Walk.map f.toEmbedding C.walk).edges at hx
    rw [Walk.edges_map] at hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact ⟨e, he, rfl⟩
  · rintro ⟨e, he, rfl⟩
    change f.edgeEquiv e ∈ (Walk.map f.toEmbedding C.walk).edges
    rw [Walk.edges_map]
    exact List.mem_map.mpr ⟨e, he, rfl⟩

/-- The vertex support of a cycle transported along an isomorphism is the image of its vertex
support. -/
theorem Walk.Cycle.vertexSupport_mapCycle (f : Graph.Iso G H) (C : Graph.Walk.Cycle (G := G)) :
    (Graph.Iso.mapCycle f C).vertexSupport = f.vertexEquiv '' C.vertexSupport := by
  exact Walk.Cycle.vertexSupport_map f.toEmbedding C

end Relabel

end Graph
