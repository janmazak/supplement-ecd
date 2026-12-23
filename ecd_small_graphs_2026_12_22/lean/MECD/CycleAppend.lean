module

public import MECD.Core
public import Cubic.Multigraph.Cycles.Veblen

@[expose] public section

/-! Coloured families of cycles give ecds.

A finite list of elementary even cycles,
each carrying a colour below `k`, that partitions the edge set and whose same-coloured members
are vertex-disjoint, is a `k`-ecd (`hasKECD_of_colouredCycles`). -/

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

namespace MECD

open Graph

universe u v
variable {α : Type u} {β : Type v}

/-- A list of coloured even cycles with the properties below is a `k`-ecd. Distinct list
positions give distinct decomposition indices. -/
theorem hasKECD_of_colouredCycles {G : Graph α β} (k : ℕ)
    (L : List (ℕ × Graph.Walk.Cycle (G := G)))
    (hcol : ∀ p ∈ L, p.1 < k)
    (heven : ∀ p ∈ L, Even p.2.walk.length)
    (hcov : ∀ e, e ∈ E(G) ↔ ∃ p ∈ L, e ∈ p.2.walk.edges)
    (hpair : L.Pairwise (fun p q =>
      (∀ e, e ∈ p.2.walk.edges → e ∈ q.2.walk.edges → False) ∧
        (p.1 = q.1 → ∀ x, x ∈ p.2.walk.tails → x ∈ q.2.walk.tails → False))) :
    Graph.HasKECD G k := by
  classical
  have hpos : ∀ (i j : Fin L.length), i.val < j.val →
      ((∀ e, e ∈ (L[i.val]'i.isLt).2.walk.edges → e ∈ (L[j.val]'j.isLt).2.walk.edges → False) ∧
        ((L[i.val]'i.isLt).1 = (L[j.val]'j.isLt).1 → ∀ x,
          x ∈ (L[i.val]'i.isLt).2.walk.tails → x ∈ (L[j.val]'j.isLt).2.walk.tails → False)) :=
    fun i j hij => List.pairwise_iff_getElem.mp hpair i.val j.val i.isLt j.isLt hij
  have hcovD : ∀ e, e ∈ E(G) ↔ ∃ i : Fin L.length, e ∈ (L[i.val]'i.isLt).2.walk.edges := by
    intro e
    constructor
    · intro he
      obtain ⟨p, hp, hep⟩ := (hcov e).mp he
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      exact ⟨⟨i, hi⟩, hep⟩
    · rintro ⟨i, hi⟩
      exact (hcov e).mpr ⟨_, List.getElem_mem _, hi⟩
  have huniqD : ∀ {e : β} {i j : Fin L.length},
      e ∈ (L[i.val]'i.isLt).2.walk.edges → e ∈ (L[j.val]'j.isLt).2.walk.edges → i = j := by
    intro e i j hi hj
    by_contra hij
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact (hpos i j hlt).1 e hi hj
    · exact (hpos j i hlt).1 e hj hi
  let D : Graph.EvenCycleDecomposition G := {
    count := L.length
    cycles := fun i => (L[i.val]'i.isLt).2
    even := fun i => heven _ (List.getElem_mem _)
    covers := hcovD
    unique := huniqD
  }
  refine ⟨D, fun i => ⟨(L[i.val]'i.isLt).1, hcol _ (List.getElem_mem _)⟩, ?_⟩
  intro i j hij hc
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hcv : (L[i.val]'i.isLt).1 = (L[j.val]'j.isLt).1 := congrArg Fin.val hc
  rw [Set.disjoint_left]
  intro x hxi hxj
  simp only [Graph.Walk.Cycle.vertexSupport_eq_tails, Set.mem_ofPred_eq] at hxi hxj
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact (hpos i j hlt).2 hcv x hxi hxj
  · exact (hpos j i hlt).2 hcv.symm x hxj hxi

end MECD
