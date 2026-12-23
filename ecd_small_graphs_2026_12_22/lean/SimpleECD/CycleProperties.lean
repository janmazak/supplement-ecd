module

public import SimpleECD.Basic
public import Mathlib.Combinatorics.SimpleGraph.Matching

@[expose] public section

/-! Finite support and incidence consequences of a native simple-graph cycle. -/
namespace SimpleECD

variable {V : Type*} {G : SimpleGraph V} [DecidableEq V]

theorem Cycle.edgeSupport_card (C : Cycle G) : C.edgeSupport.card = C.length := by
  have hc := (SimpleGraph.Walk.isCycle_def C.walk).mp C.isCycle
  rw [Cycle.edgeSupport, List.toFinset_card_of_nodup hc.1.edges_nodup,
    SimpleGraph.Walk.length_edges, Cycle.length]

theorem Cycle.vertexSupport_card (C : Cycle G) : C.vertexSupport.card = C.length := by
  have hc := (SimpleGraph.Walk.isCycle_def C.walk).mp C.isCycle
  have hsupp : C.walk.support = C.start :: C.walk.support.tail :=
    C.walk.cons_tail_support.symm
  have hstart : C.start ∈ C.walk.support.tail :=
    C.walk.end_mem_tail_support C.isCycle.not_nil
  have hfin : (C.start :: C.walk.support.tail).toFinset =
      C.walk.support.tail.toFinset := by
    ext v
    simp only [List.mem_toFinset, List.mem_cons]
    constructor
    · rintro (rfl | hv)
      · exact hstart
      · exact hv
    · exact Or.inr
  calc
    C.vertexSupport.card = C.walk.support.tail.toFinset.card := by
      change C.walk.support.toFinset.card = _
      rw [hsupp]
      exact congrArg Finset.card hfin
    _ = C.walk.support.tail.length := List.toFinset_card_of_nodup hc.2.2
    _ = C.length := by
      rw [List.length_tail, SimpleGraph.Walk.length_support, Cycle.length]
      omega

def Cycle.incidentEdgeSupport (C : Cycle G) (v : V) : Finset (Sym2 V) :=
  C.edgeSupport.filter (fun e => v ∈ e)

theorem Cycle.edgeSupport_coe_eq_walk_edgeSet (C : Cycle G) :
    (C.edgeSupport : Set (Sym2 V)) = C.walk.toSubgraph.edgeSet := by
  ext e
  simp [Cycle.edgeSupport]

theorem Cycle.incidentEdgeSupport_coe (C : Cycle G) (v : V) :
    (C.incidentEdgeSupport v : Set (Sym2 V)) = C.walk.toSubgraph.spanningCoe.incidenceSet v := by
  ext e
  simp only [Cycle.incidentEdgeSupport, Finset.mem_coe, Finset.mem_filter]
  have hmem : (e ∈ C.edgeSupport) ↔
      e ∈ C.walk.toSubgraph.spanningCoe.edgeSet := by
    calc
      e ∈ C.edgeSupport ↔ e ∈ C.walk.toSubgraph.edgeSet := by
        change e ∈ (C.edgeSupport : Set (Sym2 V)) ↔ _
        exact iff_of_eq (congrArg (fun s : Set (Sym2 V) => e ∈ s)
          C.edgeSupport_coe_eq_walk_edgeSet)
      _ ↔ e ∈ C.walk.toSubgraph.spanningCoe.edgeSet := by
        rw [SimpleGraph.Subgraph.edgeSet_spanningCoe]
  constructor
  · rintro ⟨he, hv⟩
    exact ⟨hmem.mp he, hv⟩
  · rintro ⟨he, hv⟩
    exact ⟨hmem.mpr he, hv⟩

theorem Cycle.incidentEdgeSupport_card_of_mem (C : Cycle G) {v : V}
    (hv : v ∈ C.vertexSupport) : (C.incidentEdgeSupport v).card = 2 := by
  classical
  let H : SimpleGraph V := C.walk.toSubgraph.spanningCoe
  have hv' : v ∈ C.walk.support := by
    simpa [Cycle.vertexSupport] using hv
  have hN : H.neighborSet v = C.walk.toSubgraph.neighborSet v := by
    ext w
    simp [H]
  have htwo : (H.neighborSet v).ncard = 2 := by
    rw [hN]
    exact C.isCycle.ncard_neighborSet_toSubgraph_eq_two hv'
  have hcoe : ((C.incidentEdgeSupport v : Finset (Sym2 V)) : Set (Sym2 V)) =
      H.incidenceSet v := by
    exact C.incidentEdgeSupport_coe v
  have hinc : (H.incidenceSet v).ncard = 2 := by
    calc
      (H.incidenceSet v).ncard = (H.neighborSet v).ncard :=
        Set.ncard_congr' (H.incidenceSetEquivNeighborSet v)
      _ = 2 := htwo
  have hcard : (C.incidentEdgeSupport v).card = (H.incidenceSet v).ncard := by
    calc
      (C.incidentEdgeSupport v).card =
          ((C.incidentEdgeSupport v : Finset (Sym2 V)) : Set (Sym2 V)).ncard := by simp
      _ = (H.incidenceSet v).ncard := congrArg Set.ncard hcoe
  calc
    (C.incidentEdgeSupport v).card = (H.incidenceSet v).ncard := hcard
    _ = 2 := hinc

theorem Cycle.incidentEdgeSupport_card_of_not_mem (C : Cycle G) {v : V}
    (hv : v ∉ C.vertexSupport) : (C.incidentEdgeSupport v).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  have he' : e ∈ C.edgeSupport := (Finset.mem_filter.mp he).1
  have hve : v ∈ e := (Finset.mem_filter.mp he).2
  have helist : e ∈ C.walk.edges := by simpa [Cycle.edgeSupport] using he'
  apply hv
  unfold Cycle.vertexSupport
  apply List.mem_toFinset.mpr
  exact C.walk.mem_support_of_mem_edges helist hve

end SimpleECD
