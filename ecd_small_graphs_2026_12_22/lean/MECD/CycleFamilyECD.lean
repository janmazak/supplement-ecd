module

public import MECD.Core
public import MECD.SharedLemmas.SharedLemmasE5i

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Even-cycle families of a simple graph give shared ecds (E5i)

A finite family of even Mathlib cycles of a simple graph `H`, covering every edge of `H` exactly
once, is an even-cycle decomposition of `Graph.ofSimpleGraph H` (`Graph.ofSimpleCycle`). Colouring
each cycle by its own index gives a `m`-ecd, since distinct cycles then never share a colour.

This is the entry point used by the derived external inputs (`MECD.External.Alspach`): the legacy
ordinary cycle decompositions are destructured into such a family, and no legacy definition enters
the statement here.
-/

namespace MECD

open Graph

variable {V : Type*} {H : SimpleGraph V}

/-- Even cycles of a simple graph `H`, one per index, covering each edge of `H` exactly once,
give an `m`-ecd of `Graph.ofSimpleGraph H`. -/
theorem hasKECD_ofSimpleGraph_of_cycleFamily {m : ℕ} (x : Fin m → V)
    (w : ∀ i, H.Walk (x i) (x i)) (hcyc : ∀ i, (w i).IsCycle)
    (heven : ∀ i, Even (w i).length)
    (hcover : ∀ e ∈ H.edgeSet, ∃ i, e ∈ (w i).edges)
    (hdisj : ∀ i j : Fin m, ∀ e, e ∈ (w i).edges → e ∈ (w j).edges → i = j) :
    Graph.HasKECD (Graph.ofSimpleGraph H) m := by
  let D : Graph.EvenCycleDecomposition (Graph.ofSimpleGraph H) :=
    { count := m
      cycles := fun i => Graph.ofSimpleCycle (w i) (hcyc i)
      even := fun i => by
        change Even (ofSimpleWalk (w i)).length
        rw [ofSimpleWalk_length]
        exact heven i
      covers := fun e => by
        constructor
        · intro he
          obtain ⟨i, hi⟩ := hcover e he
          exact ⟨i, by change e ∈ (ofSimpleWalk (w i)).edges; rw [ofSimpleWalk_edges]; exact hi⟩
        · rintro ⟨i, hi⟩
          exact ofSimpleWalk_edge_mem (w i) (by
            change e ∈ (ofSimpleWalk (w i)).edges at hi
            exact hi)
      unique := fun {e i j} hi hj => by
        apply hdisj i j e
        · change e ∈ (ofSimpleWalk (w i)).edges at hi
          rw [ofSimpleWalk_edges] at hi
          exact hi
        · change e ∈ (ofSimpleWalk (w j)).edges at hj
          rw [ofSimpleWalk_edges] at hj
          exact hj }
  exact ⟨D, fun i => i, fun i j hij h => absurd (show i = j from h) hij⟩

/-- The shared vertex support of a transported cycle is the Mathlib support of the cycle. -/
theorem mem_vertexSupport_ofSimpleCycle {x : V} (p : H.Walk x x) (hp : p.IsCycle) (y : V) :
    y ∈ (Graph.ofSimpleCycle p hp).vertexSupport ↔ y ∈ p.support := by
  rw [Graph.Walk.Cycle.vertexSupport_eq_tails, Set.mem_ofPred_eq]
  change y ∈ (ofSimpleWalk p).tails ↔ y ∈ p.support
  rw [ofSimpleWalk_tails]
  have hsupp : p.support = p.support.dropLast ++ [x] := by
    calc p.support = p.support.dropLast ++ [p.support.getLast p.support_ne_nil] :=
          (List.dropLast_append_getLast _).symm
      _ = p.support.dropLast ++ [x] := by rw [SimpleGraph.Walk.getLast_support]
  have htne : p.support.tail ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    rw [List.length_tail, SimpleGraph.Walk.length_support, List.length_nil] at hlen
    have := hp.three_le_length
    omega
  have hx : x ∈ p.support.dropLast := by
    have hL : p.support = x :: p.support.tail := p.cons_tail_support.symm
    rw [hL, List.dropLast_cons_of_ne_nil htne]
    exact List.mem_cons_self
  constructor
  · intro hy
    exact (List.dropLast_sublist _).subset hy
  · intro hy
    rw [hsupp] at hy
    rcases List.mem_append.mp hy with h | h
    · exact h
    · rw [List.mem_singleton] at h
      rw [h]
      exact hx

/-- Even cycles of a simple graph `H`, one per index, covering each edge of `H` exactly once, and
coloured by `c` so that distinct cycles of one colour have disjoint vertex supports, give a
`k`-ecd of `Graph.ofSimpleGraph H`. -/
theorem hasKECD_ofSimpleGraph_of_colouredCycleFamily {m k : ℕ} (x : Fin m → V)
    (w : ∀ i, H.Walk (x i) (x i)) (hcyc : ∀ i, (w i).IsCycle)
    (heven : ∀ i, Even (w i).length)
    (hcover : ∀ e ∈ H.edgeSet, ∃ i, e ∈ (w i).edges)
    (hdisj : ∀ i j : Fin m, ∀ e, e ∈ (w i).edges → e ∈ (w j).edges → i = j)
    (c : Fin m → Fin k)
    (hcol : ∀ i j : Fin m, i ≠ j → c i = c j → ∀ y, y ∈ (w i).support → y ∉ (w j).support) :
    Graph.HasKECD (Graph.ofSimpleGraph H) k := by
  let D : Graph.EvenCycleDecomposition (Graph.ofSimpleGraph H) :=
    { count := m
      cycles := fun i => Graph.ofSimpleCycle (w i) (hcyc i)
      even := fun i => by
        change Even (ofSimpleWalk (w i)).length
        rw [ofSimpleWalk_length]
        exact heven i
      covers := fun e => by
        constructor
        · intro he
          obtain ⟨i, hi⟩ := hcover e he
          exact ⟨i, by change e ∈ (ofSimpleWalk (w i)).edges; rw [ofSimpleWalk_edges]; exact hi⟩
        · rintro ⟨i, hi⟩
          exact ofSimpleWalk_edge_mem (w i) (by
            change e ∈ (ofSimpleWalk (w i)).edges at hi
            exact hi)
      unique := fun {e i j} hi hj => by
        apply hdisj i j e
        · change e ∈ (ofSimpleWalk (w i)).edges at hi
          rw [ofSimpleWalk_edges] at hi
          exact hi
        · change e ∈ (ofSimpleWalk (w j)).edges at hj
          rw [ofSimpleWalk_edges] at hj
          exact hj }
  refine ⟨D, c, fun i j hij hc => ?_⟩
  rw [Set.disjoint_left]
  intro y hyi hyj
  change y ∈ (Graph.ofSimpleCycle (w i) (hcyc i)).vertexSupport at hyi
  change y ∈ (Graph.ofSimpleCycle (w j) (hcyc j)).vertexSupport at hyj
  rw [mem_vertexSupport_ofSimpleCycle] at hyi hyj
  exact hcol i j hij hc y hyi hyj

end MECD
