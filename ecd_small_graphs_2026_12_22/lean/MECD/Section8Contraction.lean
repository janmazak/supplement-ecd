module

public import MECD.TwoEdgeCutECD

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-! Reusable parity bookkeeping for the cycle contraction in Section 8. -/

namespace MECD

variable {α β ι : Type*}

/-- Map a vertex set `X` to its distinguished vertex `x`, fixing every vertex outside `X`. -/
noncomputable def contractVertex (X : Set α) (x : α) : α → α := by
  classical
  exact fun v => if v ∈ X then x else v

/-- Two vertices have the same image under contraction exactly when they were equal or both lie in
`X`. -/
theorem contractVertex_eq_iff (X : Set α) (x : α) (hx : x ∈ X) (a b : α) :
    contractVertex X x a = contractVertex X x b ↔ a = b ∨ (a ∈ X ∧ b ∈ X) := by
  classical
  by_cases ha : a ∈ X <;> by_cases hb : b ∈ X
  · simp [contractVertex, ha, hb]
  · simp [contractVertex, ha, hb]
    constructor
    · intro h
      exact (hb (h ▸ hx)).elim
    · intro h
      exact (hb (h ▸ ha)).elim
  · simp [contractVertex, ha, hb]
    constructor
    · intro h
      exact (ha (h ▸ hx)).elim
    · intro h
      exact (ha (h.symm ▸ hb)).elim
  · simp [contractVertex, ha, hb]

/-- The multigraph obtained by identifying `X` with `x` and deleting precisely its internal edges.
Parallel edges survive because `Graph.map` keeps the original edge identities. -/
noncomputable def contractSet (G : Graph α β) (X : Set α) (x : α) : Graph α β :=
  (G.map (contractVertex X x)).deleteEdges (G.innerEdges X)

/-- Deleting the edges internal to `X` removes every loop created by identifying `X`. -/
theorem contractSet_loopless {G : Graph α β} (X : Set α) (x : α) (hx : x ∈ X)
    [G.Loopless] : (contractSet G X x).Loopless := by
  refine ⟨?_⟩
  intro e v hlink
  change (G.map (contractVertex X x)).IsLink e v v ∧ e ∉ G.innerEdges X at hlink
  obtain ⟨hmap, hnot⟩ := hlink
  change Relation.Map (G.IsLink e) (contractVertex X x) (contractVertex X x) v v at hmap
  obtain ⟨a, b, hab, ha, hb⟩ := hmap
  rcases (contractVertex_eq_iff X x hx a b).mp (ha.trans hb.symm) with hab' | ⟨haX, hbX⟩
  · subst b
    exact (Graph.not_isLoopAt G e a hab)
  · exact hnot ⟨a, haX, b, hbX, hab⟩

/-- The surviving edge identities after contracting `X` are exactly the original edges not internal
 to `X`. -/
theorem mem_contractSet_edgeSet_iff (G : Graph α β) (X : Set α) (x : α) (e : β) :
    e ∈ (contractSet G X x).edgeSet ↔ e ∈ G.edgeSet ∧ e ∉ G.innerEdges X := by
  classical
  simp [contractSet]

/-- In a disjoint partition of a finite edge set, if the whole set and every piece except `P`
have even cardinality, then `P` also has even cardinality. -/
theorem even_card_partition_remainder [DecidableEq β] (E P : Finset β) (I : Finset ι) (F : ι → Finset β)
    (hE : E = P ∪ I.biUnion F)
    (hPF : Disjoint P (I.biUnion F))
    (hF : (I : Set ι).PairwiseDisjoint F)
    (hEvenE : Even E.card)
    (hEvenF : ∀ i ∈ I, Even (F i).card) : Even P.card := by
  have hcount := card_eq_add_sum_of_partition E P I F hE hPF hF
  have hsum : 2 ∣ ∑ i ∈ I, (F i).card := by
    apply Finset.dvd_sum
    intro i hi
    exact even_iff_two_dvd.mp (hEvenF i hi)
  rw [hcount] at hEvenE
  apply even_iff_two_dvd.mpr
  obtain ⟨a, ha⟩ := even_iff_two_dvd.mp hEvenE
  obtain ⟨b, hb⟩ := hsum
  omega

/-- A vertex-nodup path has even length whenever its edge set has even cardinality. -/
theorem even_length_of_path_of_even_edge_card [DecidableEq β] {G : Graph α β} {x y : α}
    (P : G.Walk x y) (hpath : P.IsPath)
    (heven : Even P.edges.toFinset.card) : Even P.length := by
  have hcard : P.edges.toFinset.card = P.length := by
    rw [List.toFinset_card_of_nodup hpath.edges_nodup, Graph.Walk.length_eq_edges_length]
  rw [hcard] at heven
  exact heven

end MECD
