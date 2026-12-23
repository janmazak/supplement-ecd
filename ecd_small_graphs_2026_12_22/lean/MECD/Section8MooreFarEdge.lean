module

public import MECD.GraphConnectivity
public import Cubic.Multigraph.Cycles.Veblen

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-! Finite counting for the prescribed-cycle switch. -/

namespace MECD

open Classical

/-- If fewer than `A.card` edges meet the forbidden vertices, some edge of `A` avoids them. -/
theorem exists_edge_avoiding_forbidden_vertices {α β : Type*} [DecidableEq β]
    (G : Graph α β) (A : Finset β) (S : Finset α)
    (hbad : (A.filter fun e => ∃ v ∈ S, G.Inc e v).card < A.card) :
    ∃ e ∈ A, ∀ v ∈ S, ¬ G.Inc e v := by
  have hnot : ∃ e ∈ A, e ∉ A.filter (fun e => ∃ v ∈ S, G.Inc e v) := by
    by_contra! h
    have hsub : A ⊆ A.filter (fun e => ∃ v ∈ S, G.Inc e v) := by
      intro e he
      simp only [Finset.mem_filter]
      exact Finset.mem_filter.mp (h e he)
    have hle := Finset.card_le_card hsub
    exact (Nat.not_lt_of_ge hle) hbad
  obtain ⟨e, heA, hebad⟩ := hnot
  refine ⟨e, heA, ?_⟩
  intro v hvS hev
  exact hebad (Finset.mem_filter.mpr ⟨heA, ⟨v, hvS, hev⟩⟩)

/-- Each forbidden vertex rules out at most two edge identities, even for
a digon. The cycle need not be spanning in the ambient graph. -/
theorem exists_cycle_edge_avoiding {α β : Type*} {G : Graph α β} [G.Loopless]
    (C : Graph.Walk.Cycle (G := G)) (S : Finset α) (h : 2 * S.card < C.walk.length) :
    ∃ e ∈ C.walk.edges, ∀ v ∈ S, ¬ G.Inc e v := by
  let A := C.walk.edges.toFinset
  let F := fun v => A.filter (fun e => G.Inc e v)
  have bound : ∀ v, (F v).card ≤ 2 := by
    intro v
    have hc := Graph.incCount_sdiff_add_cycle C A (fun _ he => List.mem_toFinset.mpr he) v
    have hz : A.filter (fun e => e ∉ C.walk.edges) = ∅ := by
      ext e
      simp [A]
    rw [hz] at hc
    change G.incCount A v ≤ 2
    rw [← hc]
    simp [Graph.incCount]
    split <;> decide
  have hsub : (A.filter fun e => ∃ v ∈ S, G.Inc e v) ⊆ S.biUnion F := by
    intro e he
    obtain ⟨hea, v, hv, hi⟩ := Finset.mem_filter.mp he
    exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hea, hi⟩⟩
  have ha : A.card = C.walk.length := by
    unfold A
    rw [List.toFinset_card_of_nodup C.trail,
      Graph.Walk.length_eq_edges_length]
  have hbad : (A.filter fun e => ∃ v ∈ S, G.Inc e v).card < A.card := by
    calc
      _ ≤ (S.biUnion F).card := Finset.card_le_card hsub
      _ ≤ ∑ v ∈ S, (F v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ S, 2 := Finset.sum_le_sum fun v _ => bound v
      _ = 2 * S.card := by simp [Nat.mul_comm]
      _ < A.card := ha.symm ▸ h
  obtain ⟨e, he, hf⟩ := exists_edge_avoiding_forbidden_vertices G A S hbad
  exact ⟨e, List.mem_toFinset.mp he, hf⟩

end MECD
