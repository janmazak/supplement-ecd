module

public import SimpleECD.Basic
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Algebra.Ring.Parity

@[expose] public section

/-! # Alspach's complete-graph cycle decomposition theorem

Bryant, Horsley and Pettersson, "Decompositions of complete graphs
into cycles of arbitrary lengths", arXiv:1204.3709v4, Theorem 1 (p. 1).
We use the odd-order case of their solution to Alspach's conjecture.
The parity and colouring arguments for P24 and P44 are separate Lean proofs.
-/

namespace SimpleECD.External

/-- An odd complete graph has a cycle decomposition with the prescribed
lengths whenever each length lies between 3 and the order of the graph
and the lengths sum to its number of edges. The decomposition partitions
the edge set into Mathlib walk cycles. -/
axiom alspach_complete_cycleDecomposition
    (N : Nat) (hOdd : Odd N) (hThree : 3 ≤ N)
    (lengths : List Nat)
    (hLower : ∀ i : Fin lengths.length, 3 ≤ lengths.get i)
    (hUpper : ∀ i : Fin lengths.length, lengths.get i ≤ N)
    (hSum : lengths.sum = N * (N - 1) / 2) :
    ∃ D : CycleDecomposition (⊤ : SimpleGraph (Fin N)),
      ∃ hCount : D.cycleCount = lengths.length,
      ∀ i : Fin lengths.length,
        (D.cycle (Fin.cast hCount.symm i)).length = lengths.get i

end SimpleECD.External
