module

public import MECD.PoleLemmaA
public import Cubic.Multigraph.Decomposition

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Base-outside rotations of the cycles of an ecd (E4h, Lemma A layer)

For a pole `P` (a vertex set of `X`) and an even cycle decomposition `D` of `X`, the cycle with index
`k` is read in its canonical walk `outWalk P D k`:

* if its base lies outside `P`, it is `D.cycles k` itself;
* otherwise, if it has an edge that is not inside `P`, it is a rotation with base outside `P`
  (`PoleRuns.exists_outBase`);
* otherwise it is a pure cycle (all edges inside `P`) and `D.cycles k` is used.

Its edge list and tail list are permutations of those of `D.cycles k`, so the decomposition facts
transfer. All blocks of one cross-containing cycle are read in this single walk.
-/

namespace Graph

universe u v

variable {α : Type u} {β : Type v} {X : Graph α β}

/-- A cycle has an edge that is not inside `P`. -/
def CrossIn (X : Graph α β) (P : Set α) (C : Graph.Walk.Cycle (G := X)) : Prop :=
  ∃ e ∈ C.walk.edges, ¬ InsideEdge X P e

open Classical in
/-- The canonical base-outside reading of the `k`-th cycle of `D` for the pole `P`. -/
noncomputable def outWalk (P : Set α) (D : Graph.EvenCycleDecomposition X) (k : Fin D.count) :
    Graph.Walk.Cycle (G := X) :=
  if (D.cycles k).base ∉ P then D.cycles k
  else if h : ∃ e ∈ (D.cycles k).walk.edges, ¬ InsideEdge X P e then
    (PoleRuns.exists_outBase h).choose
  else D.cycles k

variable {P : Set α} {D : Graph.EvenCycleDecomposition X} {k : Fin D.count}

theorem outWalk_eq_of_base_out (h : (D.cycles k).base ∉ P) : outWalk P D k = D.cycles k := by
  unfold outWalk
  rw [ite_eq_left h]

/-- A cycle with a cross edge is read from a base outside `P`. -/
theorem outWalk_base_out (h : ∃ e ∈ (D.cycles k).walk.edges, ¬ InsideEdge X P e) :
    (outWalk P D k).base ∉ P := by
  by_cases hb : (D.cycles k).base ∉ P
  · rw [outWalk_eq_of_base_out hb]
    exact hb
  · unfold outWalk
    rw [ite_eq_right hb, dite_eq_left h]
    exact (PoleRuns.exists_outBase h).choose_spec.1

theorem outWalk_edges_perm : (outWalk P D k).walk.edges.Perm (D.cycles k).walk.edges := by
  by_cases hb : (D.cycles k).base ∉ P
  · rw [outWalk_eq_of_base_out hb]
  · unfold outWalk
    by_cases h : ∃ e ∈ (D.cycles k).walk.edges, ¬ InsideEdge X P e
    · rw [ite_eq_right hb, dite_eq_left h]
      exact (PoleRuns.exists_outBase h).choose_spec.2.1
    · rw [ite_eq_right hb, dite_eq_right h]

theorem outWalk_tails_perm : (outWalk P D k).walk.tails.Perm (D.cycles k).walk.tails := by
  by_cases hb : (D.cycles k).base ∉ P
  · rw [outWalk_eq_of_base_out hb]
  · unfold outWalk
    by_cases h : ∃ e ∈ (D.cycles k).walk.edges, ¬ InsideEdge X P e
    · rw [ite_eq_right hb, dite_eq_left h]
      exact (PoleRuns.exists_outBase h).choose_spec.2.2
    · rw [ite_eq_right hb, dite_eq_right h]

theorem outWalk_trail : (outWalk P D k).walk.edges.Nodup :=
  (outWalk_edges_perm).nodup_iff.mpr (D.edge_list_nodup k)

theorem outWalk_tails_nodup : (outWalk P D k).walk.tails.Nodup :=
  (outWalk_tails_perm).nodup_iff.mpr (D.cycles k).simple

theorem mem_outWalk_edges_iff (e : β) :
    e ∈ (outWalk P D k).walk.edges ↔ e ∈ (D.cycles k).walk.edges :=
  outWalk_edges_perm.mem_iff

/-- The cross-containment of the rotation agrees with that of the cycle. -/
theorem crossIn_outWalk_iff : (∃ e ∈ (outWalk P D k).walk.edges, ¬ InsideEdge X P e) ↔
    (∃ e ∈ (D.cycles k).walk.edges, ¬ InsideEdge X P e) := by
  constructor
  · rintro ⟨e, he, hn⟩
    exact ⟨e, (mem_outWalk_edges_iff e).mp he, hn⟩
  · rintro ⟨e, he, hn⟩
    exact ⟨e, (mem_outWalk_edges_iff e).mpr he, hn⟩

/-- Every edge of the rotation of a cycle with a cross edge lies in the decomposition, with a unique
index. -/
theorem outWalk_unique {e : β} {j : Fin D.count} (he : e ∈ (outWalk P D k).walk.edges)
    (hj : e ∈ (outWalk P D j).walk.edges) : k = j := by
  rw [mem_outWalk_edges_iff] at he hj
  exact D.unique he hj

end Graph
