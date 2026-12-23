module

public import MECD.GraphConnectivity
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Cycle supports are connected

The vertex support of an elementary cycle induces
a connected subgraph of the underlying simple graph: consecutive positions of the cycle are
adjacent, and a path on the positions maps onto the support.
-/

namespace MECD

open Graph

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- The support of an elementary cycle of a loopless multigraph induces a connected subgraph of
`Graph.toSimpleGraph`. -/
theorem Cycle.vertexSupport_connected (C : Graph.Walk.Cycle (G := G))
    (hC : 2 ≤ C.walk.length) :
    (G.toSimpleGraph.induce {x : V(G) | (x : α) ∈ C.vertexSupport}).Connected := by
  have hmem : ∀ i : Fin C.walk.length, cvert C i ∈ V(G) := fun i =>
    C.vertexSupport_subset_vertexSet ((mem_vertexSupport_iff C _).mpr ⟨i, rfl⟩)
  have hsupp : ∀ i : Fin C.walk.length, cvert C i ∈ C.vertexSupport := fun i =>
    (mem_vertexSupport_iff C _).mpr ⟨i, rfl⟩
  let f : Fin C.walk.length → {x : V(G) | (x : α) ∈ C.vertexSupport} :=
    fun i => ⟨⟨cvert C i, hmem i⟩, hsupp i⟩
  have hf : Function.Surjective f := by
    rintro ⟨⟨x, hx⟩, hxs⟩
    obtain ⟨i, rfl⟩ := (mem_vertexSupport_iff C x).mp hxs
    exact ⟨i, rfl⟩
  let hom : SimpleGraph.pathGraph C.walk.length →g
      (G.toSimpleGraph.induce {x : V(G) | (x : α) ∈ C.vertexSupport}) := {
    toFun := f
    map_rel' := by
      intro i j hij
      rw [SimpleGraph.comap_adj]
      rcases SimpleGraph.pathGraph_adj.mp hij with hstep | hstep
      · have hlt : i.val + 1 < C.walk.length := by omega
        have hnext : cycleNext i = j := by
          apply Fin.ext
          simp only [cycleNext]
          rw [Nat.mod_eq_of_lt hlt]
          exact hstep
        have hne : cvert C i ≠ cvert C j := by
          intro heq
          have hij' := cvert_injective C heq
          rw [← hij'] at hnext
          exact cycleNext_ne hC i hnext
        have hlink : G.IsLink (cedge C i) (cvert C i) (cvert C j) := by
          have := isLink_cedge C i
          rwa [hnext] at this
        refine ⟨?_, ⟨cedge C i, hlink⟩⟩
        intro h
        exact hne (congrArg Subtype.val h)
      · have hlt : j.val + 1 < C.walk.length := by omega
        have hnext : cycleNext j = i := by
          apply Fin.ext
          simp only [cycleNext]
          rw [Nat.mod_eq_of_lt hlt]
          exact hstep
        have hne : cvert C j ≠ cvert C i := by
          intro heq
          have hji := cvert_injective C heq
          rw [← hji] at hnext
          exact cycleNext_ne hC j hnext
        have hlink : G.IsLink (cedge C j) (cvert C j) (cvert C i) := by
          have := isLink_cedge C j
          rwa [hnext] at this
        refine ⟨fun h => hne (congrArg Subtype.val h).symm, ⟨cedge C j, hlink.symm⟩⟩
  }
  have hpath : (SimpleGraph.pathGraph C.walk.length).Connected := by
    have hlen : 1 ≤ C.walk.length := by omega
    rw [← Nat.sub_add_cancel hlen]
    exact SimpleGraph.connected_pathGraph_add_one (C.walk.length - 1)
  exact hpath.map hom hf

end MECD
