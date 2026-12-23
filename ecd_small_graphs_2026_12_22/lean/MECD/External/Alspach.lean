module

public import SimpleECD.External.Alspach
public import MECD.CycleFamilyECD

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
## Alspach's complete-graph input on the shared graph (E5i, for P24)

No axiom is introduced. The approved external input is the original axiom
`SimpleECD.External.alspach_complete_cycleDecomposition` (file `SimpleECD/External/Alspach.lean`),
unchanged. Its ordinary cycle decomposition of `⊤` on `Fin N` is destructured into a family of
Mathlib cycles and transported to the shared `Graph.ofSimpleGraph ⊤` by
`MECD.hasKECD_ofSimpleGraph_of_cycleFamily`. The shared statement is therefore a theorem whose audit
reports only `SimpleECD.External.alspach_complete_cycleDecomposition`.
-/

namespace MECD.External

open Graph

/-- Alspach's input, shared form: when every prescribed cycle length is even, the complete graph
`K_N` has a `(number of lengths)`-ecd on `Graph.ofSimpleGraph ⊤`. -/
theorem alspach_complete_hasKECD (N : ℕ) (hOdd : Odd N) (hThree : 3 ≤ N)
    (lengths : List ℕ)
    (hLower : ∀ i : Fin lengths.length, 3 ≤ lengths.get i)
    (hUpper : ∀ i : Fin lengths.length, lengths.get i ≤ N)
    (hSum : lengths.sum = N * (N - 1) / 2)
    (heven : ∀ i : Fin lengths.length, Even (lengths.get i)) :
    Graph.HasKECD (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin N))) lengths.length := by
  classical
  obtain ⟨D, hCount, hLen⟩ :=
    SimpleECD.External.alspach_complete_cycleDecomposition N hOdd hThree lengths hLower hUpper hSum
  have hlen : ∀ j : Fin D.cycleCount,
      (D.cycle j).length = lengths.get (Fin.cast hCount j) := by
    intro j
    have hj' : Fin.cast hCount.symm (Fin.cast hCount j) = j := Fin.ext rfl
    have h := hLen (Fin.cast hCount j)
    rw [hj'] at h
    exact h
  have h := MECD.hasKECD_ofSimpleGraph_of_cycleFamily (H := (⊤ : SimpleGraph (Fin N)))
    (m := D.cycleCount) (fun j => (D.cycle j).start) (fun j => (D.cycle j).walk)
    (fun j => (D.cycle j).isCycle)
    (fun j => by
      have hj : (D.cycle j).length = lengths.get (Fin.cast hCount j) := hlen j
      have he := heven (Fin.cast hCount j)
      unfold SimpleECD.Cycle.length at hj
      rw [hj]
      exact he)
    (fun e he => by
      obtain ⟨j, hj⟩ := D.edge_cover e he
      exact ⟨j, List.mem_toFinset.mp hj⟩)
    (fun i j e hi hj => by
      by_contra hne
      exact Finset.disjoint_left.mp (D.edge_disjoint i j hne)
        (List.mem_toFinset.mpr hi) (List.mem_toFinset.mpr hj))
  rw [hCount] at h
  exact h

end MECD.External
