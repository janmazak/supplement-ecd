module

public import MECD.LineGraphPairs
public import MECD.LineGraphCounting
public import MECD.CompleteEdgeColoring
public import MECD.External.Jaeger
public import MECD.OddOrderIndex
public import MECD.EdgeColoring
public import MECD.ColoringCharacterization
public import Cubic.Multigraph.SimpleEdgeCorrespondence
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Line graphs of class-one regular graphs (E5i, paper P34 and P35), shared form

For a simple `d`-regular graph `G` with a proper `d`-edge-colouring, the line graph has a `(d-1)`-ecd (`d` even) or a `d`-ecd (`d` odd): the
colour-pair factors of `MECD.LineGraphPairs` are assembled with the complete-graph palette of
`MECD.CompleteEdgeColoring`. The Jaeger input enters
P35 through `MECD.External.jaeger_lineGraph_properColouring` only; the complete-graph palette uses no
external input.
-/

namespace MECD.LineGraphECD

open Graph

variable {α : Type*} {β : Type*}

open scoped Classical in
/-- The colour of a simple edge `e` of `G.toSimpleGraph`: the colour of the actual edge of `G` with
the same ends. -/
noncomputable def simpleColour (G : Graph α β) [G.Simple] {d : ℕ} (hd : 0 < d) (c : β → Fin d)
    (e : Sym2 V(G)) : Fin d :=
  if h : e ∈ G.toSimpleGraph.edgeSet then c (G.edgeEquivSimpleGraph.symm ⟨e, h⟩).1
  else ⟨0, hd⟩

/-- The actual edge of `G` corresponding to a simple edge `e` is incident with each of its ends. -/
theorem inc_of_mem_simple (G : Graph α β) [G.Simple] (u : V(G)) (e : Sym2 V(G))
    (he : e ∈ G.toSimpleGraph.edgeSet) (hu : u ∈ e) :
    G.Inc (G.edgeEquivSimpleGraph.symm ⟨e, he⟩).1 u.1 := by
  refine (G.edgeEquivSimpleGraph_incidence_iff (e := G.edgeEquivSimpleGraph.symm ⟨e, he⟩)
    (x := u)).mpr ?_
  rw [Equiv.apply_symm_apply]
  exact hu

/-- A proper edge colouring of `G` gives a proper colouring of the simple graph `G.toSimpleGraph`,
in the sense of `MECD.LineGraphPairs.ProperAt`. -/
theorem simpleColour_proper (G : Graph α β) [G.Simple] {d : ℕ} (hd : 0 < d) (c : β → Fin d)
    (hc : MECD.ProperEdgeColoring G c) :
    MECD.LineGraphPairs.ProperAt G.toSimpleGraph (simpleColour G hd c) := by
  intro u e e' he he' hu hu' hne
  simp only [simpleColour, dite_eq_left he, dite_eq_left he']
  refine hc u.1 _ _ (inc_of_mem_simple G u e he hu) (inc_of_mem_simple G u e' he' hu') ?_
  intro h
  apply hne
  have h1 : G.edgeEquivSimpleGraph.symm ⟨e, he⟩ = G.edgeEquivSimpleGraph.symm ⟨e', he'⟩ :=
    Subtype.ext h
  have h2 := congrArg G.edgeEquivSimpleGraph h1
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2
  exact congrArg Subtype.val h2

/-- A proper colouring of a simple graph in the sense of `ProperAt`, with `Fin d` values, is a proper
natural-valued colouring of the shared graph of the simple graph. -/
theorem properEdgeColouring_of_properAt {V : Type*} (H : SimpleGraph V) {d : ℕ}
    (c : Sym2 V → Fin d) (hc : MECD.LineGraphPairs.ProperAt H c) :
    MECD.ProperEdgeColoring (Graph.ofSimpleGraph H) (fun e => (c e : ℕ)) := by
  intro u e h hue hhu hne heq
  obtain ⟨he, hu⟩ := (Graph.ofSimpleGraph_inc H).mp hue
  obtain ⟨hh, hu'⟩ := (Graph.ofSimpleGraph_inc H).mp hhu
  exact hc u e h he hh hu hu' hne (Fin.ext heq)

/-- A non-diagonal colour pair is an edge of the complete graph on the colours. -/
theorem mem_top_edgeSet_of_not_isDiag {d : ℕ} (q : Sym2 (Fin d)) (hq : ¬ q.IsDiag) :
    q ∈ E(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin d))) := by
  obtain ⟨a, b, rfl⟩ := MECD.LineGraphPairs.exists_eq_mk q
  rw [Sym2.mk_isDiag_iff] at hq
  change s(a, b) ∈ (⊤ : SimpleGraph (Fin d)).edgeSet
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
  exact hq

/-- P34 (`lem:line-graphs`): for a simple `d`-regular graph with a proper `d`-edge-colouring and
`d ≥ 2`, the line graph has an ecd with `d - 1` (even `d`) or `d` (odd `d`) colours. -/
theorem hasKECD_lineGraph_of_properEdgeColouring [Finite α] (G : Graph α β) [G.Simple] {d : ℕ}
    (hd : 2 ≤ d) (hreg : ∀ v ∈ V(G), G.degree v = d) (c : β → Fin d)
    (hc : MECD.ProperEdgeColoring G c) :
    Graph.HasKECD (Graph.ofSimpleGraph G.toSimpleGraph.lineGraph) (if Even d then d - 1 else d) := by
  classical
  let _ : Fintype V(G) := Fintype.ofFinite _
  have hd0 : 0 < d := by omega
  have hreg' : ∀ u : V(G), G.toSimpleGraph.degree u = d := fun u => by
    rw [← Graph.degree_eq_toSimpleGraph_degree G u]
    exact hreg u.1 u.2
  obtain ⟨pc, hpcb, hpcp⟩ := MECD.CompleteEdgeColoring.exists_properEdgeColouring_completeGraph d hd
  refine MECD.LineGraphPairs.hasKECD_lineGraph_of_pairs G.toSimpleGraph (simpleColour G hd0 c)
    (simpleColour_proper G hd0 c hc) hreg' _ pc (fun q hq => hpcb q (mem_top_edgeSet_of_not_isDiag q hq))
    (fun q q' hq hq' hne hpc i hi hi' => ?_)
  have hqK := mem_top_edgeSet_of_not_isDiag q hq
  have hqK' := mem_top_edgeSet_of_not_isDiag q' hq'
  exact hpcp i q q' ((Graph.ofSimpleGraph_inc _).mpr ⟨hqK, hi⟩)
    ((Graph.ofSimpleGraph_inc _).mpr ⟨hqK', hi'⟩) hne hpc

/-- P35 (`thm:exact-class1-line-graph-index`): for a connected simple `k`-regular graph with a proper
`k`-edge-colouring and `k ≥ 2`, the ecd index of the line graph is `k - 1` if `k` is even, `k - 1`
if `k` is odd and `|E(G)|` is even, and `k` if `k` is odd and `|E(G)|` is odd. -/
theorem ecdIndex_lineGraph_of_connected_classOne_regular [Finite α] (G : Graph α β) [G.Simple]
    (hV : V(G).Nonempty) (hconn : G.Connected) {k : ℕ} (hk : 2 ≤ k)
    (hreg : ∀ v ∈ V(G), G.degree v = k) (c : β → Fin k) (hc : MECD.ProperEdgeColoring G c) :
    Graph.ecdIndex (Graph.ofSimpleGraph G.toSimpleGraph.lineGraph) =
      ((if Even k then k - 1 else if Even (Nat.card E(G)) then k - 1 else k : ℕ) : ℕ∞) := by
  classical
  let _ : Fintype V(G) := Fintype.ofFinite _
  have hk0 : 0 < k := by omega
  have hreg' : ∀ u : V(G), G.toSimpleGraph.degree u = k := fun u => by
    rw [← Graph.degree_eq_toSimpleGraph_degree G u]
    exact hreg u.1 u.2
  have hcard : Nat.card E(G) = Fintype.card G.toSimpleGraph.edgeSet :=
    (Nat.card_congr G.edgeEquivSimpleGraph).trans Nat.card_eq_fintype_card
  -- an edge of the simple graph, to start the lower bound
  obtain ⟨v, hv⟩ := hV
  have hdegv : 0 < G.toSimpleGraph.degree ⟨v, hv⟩ := by
    rw [hreg' ⟨v, hv⟩]
    omega
  obtain ⟨w, hvw⟩ := (SimpleGraph.degree_pos_iff_exists_adj G.toSimpleGraph _).mp hdegv
  let x0 : G.toSimpleGraph.edgeSet := ⟨s(⟨v, hv⟩, w), (SimpleGraph.mem_edgeSet _).mpr hvw⟩
  have hdeg := MECD.LineGraphCounting.degree_lineGraph_of_regular G.toSimpleGraph hreg'
  -- lower bound `k - 1` for every ecd of the line graph
  have hlow : ∀ l : ℕ, Graph.HasKECD (Graph.ofSimpleGraph G.toSimpleGraph.lineGraph) l →
      k - 1 ≤ l := by
    intro l hl
    have h := MECD.degree_le_two_mul_of_hasKECD hl x0
    rw [hdeg x0] at h
    omega
  have hP34 := hasKECD_lineGraph_of_properEdgeColouring G hk hreg c hc
  by_cases hk_even : Even k
  · rw [ite_eq_left hk_even]
    rw [ite_eq_left hk_even] at hP34
    exact le_antisymm (Graph.ecdIndex_le_of_hasKECD hP34) (Graph.le_ecdIndex hlow)
  · have hodd : Odd k := Nat.not_even_iff_odd.mp hk_even
    by_cases hEven : Even (Nat.card E(G))
    · rw [ite_eq_right hk_even, ite_eq_left hEven]
      have hk3 : 3 ≤ k := by
        obtain ⟨m, hm⟩ := hodd
        omega
      have hedges : Even G.toSimpleGraph.edgeFinset.card := by
        rw [SimpleGraph.edgeFinset_card, ← hcard]
        exact hEven
      have hclass : ∃ c' : Sym2 V(G) → ℕ, (∀ e ∈ G.toSimpleGraph.edgeSet, c' e < k) ∧
          MECD.ProperEdgeColoring (Graph.ofSimpleGraph G.toSimpleGraph) c' :=
        ⟨fun e => (simpleColour G hk0 c e : ℕ), fun e _ => (simpleColour G hk0 c e).isLt,
          properEdgeColouring_of_properAt G.toSimpleGraph _ (simpleColour_proper G hk0 c hc)⟩
      obtain ⟨c3, hc3b, hc3p⟩ := MECD.External.jaeger_lineGraph_properColouring G.toSimpleGraph
        hk3 hodd ((Graph.connected_iff_toSimpleGraph G).mp hconn) hreg' hclass hedges
      have hiff := MECD.isECDIndex_iff_exists_properEdgeColouring
        (G := Graph.ofSimpleGraph G.toSimpleGraph.lineGraph) (Set.toFinite _)
        ⟨x0, Set.mem_univ _⟩ (k := k - 1) (fun v _ => by rw [hdeg v]; omega)
      have hidx := hiff.mpr ⟨c3, fun e he => by have := hc3b e he; omega, hc3p⟩
      exact Graph.ecdIndex_eq_of_isECDIndex hidx
    · rw [ite_eq_right hk_even, ite_eq_right hEven]
      have hP : Graph.HasKECD (Graph.ofSimpleGraph G.toSimpleGraph.lineGraph) k := by
        rw [ite_eq_right hk_even] at hP34
        exact hP34
      have hodd' : Odd (Fintype.card G.toSimpleGraph.edgeSet) := by
        rw [← hcard]
        exact Nat.not_even_iff_odd.mp hEven
      have hlow' : ∀ l : ℕ, Graph.HasKECD (Graph.ofSimpleGraph G.toSimpleGraph.lineGraph) l →
          k ≤ l := by
        intro l hl
        have h := MECD.hasKECD_palette_lower_bound_odd_order_regular (r := k - 1) (by omega)
          (Set.toFinite _) (fun x _ => by rw [hdeg x]; omega)
          (by simpa [Nat.card_eq_fintype_card] using hodd') hl
        omega
      exact le_antisymm (Graph.ecdIndex_le_of_hasKECD hP) (Graph.le_ecdIndex hlow')

/-- Paper `thm:exact-class1-line-graph-index` (P35), stated using edge-count parity: under the same hypotheses, the line graph has ecd index
`k - 1` when `|E(G)|` is even and `k` when `|E(G)|` is odd. P04 and the even-edge-count lemma
show that if `k` is even, the odd-edge-count case cannot occur. -/
theorem ecdIndex_lineGraph_of_connected_classOne_regular_edgeParity [Finite α] (G : Graph α β)
    [G.Simple] (hV : V(G).Nonempty) (hconn : G.Connected) {k : ℕ} (hk : 2 ≤ k)
    (hreg : ∀ v ∈ V(G), G.degree v = k) (c : β → Fin k)
    (hc : MECD.ProperEdgeColoring G c) :
    Graph.ecdIndex (Graph.ofSimpleGraph G.toSimpleGraph.lineGraph) =
      ((if Even (Nat.card E(G)) then k - 1 else k : ℕ) : ℕ∞) := by
  rw [ecdIndex_lineGraph_of_connected_classOne_regular G hV hconn hk hreg c hc]
  by_cases hk_even : Even k
  · rw [ite_eq_left hk_even]
    obtain ⟨m, hm⟩ := hk_even
    have hk2 : k = 2 * m := by omega
    have hreg2 : ∀ v ∈ V(G), G.degree v = 2 * m := fun v hv => (hreg v hv).trans hk2
    have : Finite E(G) := Finite.of_equiv G.toSimpleGraph.edgeSet G.edgeEquivSimpleGraph.symm
    have hE : E(G).Finite := Set.toFinite _
    have hbaseECD : Graph.IsECDIndex G m := by
      apply (MECD.isECDIndex_iff_exists_properEdgeColouring (G := G) hE hV hreg2).mpr
      exact ⟨fun e => (c e : ℕ), fun e _ => by
          rw [← hk2]
          exact (c e).isLt,
        by
          intro x e f hxe hxf hne hEq
          exact (hc x e f hxe hxf hne) (Fin.ext hEq)⟩
    obtain ⟨D, _, _⟩ := hbaseECD.1
    rw [ite_eq_left (Graph.edge_card_even D)]
  · rw [ite_eq_right hk_even]

end MECD.LineGraphECD
