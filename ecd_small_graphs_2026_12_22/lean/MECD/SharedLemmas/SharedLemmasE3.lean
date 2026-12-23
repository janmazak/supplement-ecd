module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Finprod
public import Cubic.Multigraph.Decomposition
public import Cubic.Multigraph.Degree
public import Cubic.Multigraph.DegreeCongruence
public import Cubic.Multigraph.CycleIncidence

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-! Shared-library candidates proved by E3: critical subgraph of a chromatic-minimal
finite graph, and the chromatic counting inequality. Consumer-local; SimpleGraph namespace,
no multigraph content. -/


/-! A finite chromatic-critical induced vertex set. -/

namespace SimpleGraph

def mecdInduceInclusion {V : Type*} (G : SimpleGraph V) (s : Set V) :
    G.induce s →g G where
  toFun := Subtype.val
  map_rel' := fun h => h

noncomputable def mecdNeighborFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) : Finset V :=
  by classical exact Finset.univ.filter (fun w => G.Adj v w)

@[simp] theorem mem_mecdNeighborFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v w : V) :
    w ∈ G.mecdNeighborFinset v ↔ G.Adj v w := by
  classical simp [mecdNeighborFinset]

theorem mecd_exists_chromatic_critical_finset {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (q : Nat)
    (hcolor : G.Colorable q)
    (hmin : forall m, G.Colorable m -> q <= m) :
    Exists fun J : Finset V => And (q <= J.card)
      (forall v : {x // x ∈ (J : Set V)},
        q - 1 <= (G.mecdNeighborFinset v.val ∩ J).card) := by
  classical
  by_cases hq : q = 0
  · subst q
    have hV : IsEmpty V := SimpleGraph.Colorable.isEmpty hcolor
    refine ⟨∅, by simp, ?_⟩
    intro v
    exact isEmptyElim v
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq
    have hnot : Not (G.Colorable (q - 1)) := by
      intro h
      have := hmin (q - 1) h
      omega
    let bad : Finset V -> Prop := fun S =>
      Not ((G.induce (S : Set V)).Colorable (q - 1))
    let candidates : Finset (Finset V) := Finset.univ.filter bad
    have hcand : candidates.Nonempty := by
      refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro hcol
      have hset : (↑(Finset.univ : Finset V) : Set V) = Set.univ := by
        ext x
        simp
      rw [hset] at hcol
      have hcol' : (G.induce Set.univ).Colorable (q - 1) := hcol
      exact hnot (hcol'.of_hom (G.induceUnivIso).symm.toHom)
    obtain ⟨J, hJ, hJmin⟩ :=
      Finset.exists_min_image candidates (fun S => S.card) hcand
    have hbadJ : bad J := (Finset.mem_filter.mp hJ).2
    have hJcolor : (G.induce (J : Set V)).Colorable q :=
      ⟨hcolor.some.comap (G.mecdInduceInclusion (J : Set V))⟩
    have hminJ : forall m, (G.induce (J : Set V)).Colorable m -> q <= m := by
      intro m hm
      by_contra hmq
      have hmq' : m <= q - 1 := by omega
      exact hbadJ (hm.mono hmq')
    have hJcard : q <= J.card := by
      let : Fintype {x // x ∈ (J : Set V)} :=
        Fintype.ofFinset J (fun x => Iff.rfl)
      have hself := (G.induce (J : Set V)).selfColoring.colorable
      have hcard : Fintype.card {x // x ∈ (J : Set V)} = J.card :=
        Fintype.card_of_subtype J (fun x => Iff.rfl)
      rw [hcard] at hself
      exact hminJ J.card hself
    refine ⟨J, hJcard, ?_⟩
    intro v
    by_contra hdeg
    have hdeg' : (G.mecdNeighborFinset v.val ∩ J).card <= q - 2 := by omega
    let J' := J.erase v.val
    have hJ'not : Not (bad J') := by
      intro hbad'
      have hmem : J' ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad'⟩
      have hle := hJmin J' hmem
      have hcard : J'.card < J.card := by
        simpa [J'] using Finset.card_erase_lt_of_mem v.property
      omega
    have hJ'color : (G.induce (J' : Set V)).Colorable (q - 1) := by
      by_contra h
      exact hJ'not h
    let oldColor : (G.induce (J' : Set V)).Coloring (Fin (q - 1)) := hJ'color.some
    let vJ : {x // x ∈ (J : Set V)} := v
    have hqge2 : 2 <= q := by omega
    let defaultColor : Fin (q - 1) := ⟨0, by omega⟩
    let baseColor : {x // x ∈ (J : Set V)} -> Fin (q - 1) := fun x =>
      if hx : x.val = v.val then defaultColor else
        oldColor ⟨x.val, Finset.mem_erase.mpr ⟨hx, x.property⟩⟩
    let neighborSet : Finset V := G.mecdNeighborFinset v.val ∩ J
    let neighborColors : {x // x ∈ neighborSet} -> Fin (q - 1) :=
      fun x => baseColor ⟨x.val, (Finset.mem_inter.mp x.property).2⟩
    let usedColors : Finset (Fin (q - 1)) := Finset.univ.image neighborColors
    have hused : usedColors.card <= (G.mecdNeighborFinset v.val ∩ J).card := by
      calc
        usedColors.card <= Fintype.card {x // x ∈ neighborSet} := by
          dsimp [usedColors]
          exact Finset.card_image_le
        _ = neighborSet.card := Fintype.card_of_subtype neighborSet (fun _ => Iff.rfl)
        _ = (G.mecdNeighborFinset v.val ∩ J).card := by rfl
    have hlt : usedColors.card < Fintype.card (Fin (q - 1)) := by
      rw [Fintype.card_fin]
      omega
    obtain ⟨newColor, _, hnew_not_used⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card hlt
    let color : {x // x ∈ (J : Set V)} -> Fin (q - 1) := fun x =>
      if hx : x.val = v.val then newColor else baseColor x
    have hproper : (G.induce (J : Set V)).Coloring (Fin (q - 1)) := by
      refine SimpleGraph.Coloring.mk color ?_
      intro x y hxy
      by_cases hx : x.val = v.val
      · have hxv : x = vJ := Subtype.ext hx
        subst x
        have hyne : y.val ≠ v.val := by
          intro hy
          have hyv : y = vJ := Subtype.ext hy
          exact (G.induce (J : Set V)).ne_of_adj hxy hyv.symm
        have hyused : baseColor y ∈ usedColors := by
          apply Finset.mem_image.mpr
          refine ⟨⟨y.val, Finset.mem_inter.mpr ⟨?_, y.property⟩⟩,
            Finset.mem_univ _, rfl⟩
          exact (SimpleGraph.mem_mecdNeighborFinset G v.val y.val).2
            hxy
        have hneq : newColor ≠ baseColor y := by
          intro heq
          exact hnew_not_used (heq ▸ hyused)
        have hvJ : vJ.val = v.val := rfl
        simp only [color, dite_eq_left hvJ, dite_eq_right hyne]
        exact hneq
      · by_cases hy : y.val = v.val
        · have hyv : y = vJ := Subtype.ext hy
          subst y
          have hxne : x.val ≠ v.val := by
            intro hx'
            have hxv : x = vJ := Subtype.ext hx'
            exact (G.induce (J : Set V)).ne_of_adj hxy hxv
          have hxused : baseColor x ∈ usedColors := by
            apply Finset.mem_image.mpr
            refine ⟨⟨x.val, Finset.mem_inter.mpr ⟨?_, x.property⟩⟩,
              Finset.mem_univ _, rfl⟩
            exact (SimpleGraph.mem_mecdNeighborFinset G v.val x.val).2
              (G.adj_symm hxy)
          have hneq : newColor ≠ baseColor x := by
            intro heq
            exact hnew_not_used (heq ▸ hxused)
          have hvJ : vJ.val = v.val := rfl
          simp only [color, dite_eq_right hxne, dite_eq_left hvJ]
          exact hneq.symm
        · let x' : {x // x ∈ (J' : Set V)} :=
            ⟨x.val, Finset.mem_erase.mpr ⟨hx, x.property⟩⟩
          let y' : {x // x ∈ (J' : Set V)} :=
            ⟨y.val, Finset.mem_erase.mpr ⟨hy, y.property⟩⟩
          have hxy' : (G.induce (J' : Set V)).Adj x' y' := hxy
          change (if h : x.val = v.val then newColor else baseColor x) ≠
            (if h : y.val = v.val then newColor else baseColor y)
          rw [dite_eq_right hx, dite_eq_right hy]
          have hxneq : x ≠ vJ := by
            intro he
            apply hx
            exact congrArg Subtype.val he
          have hyneq : y ≠ vJ := by
            intro he
            apply hy
            exact congrArg Subtype.val he
          have hbX : baseColor x = oldColor x' := by
            dsimp [baseColor]
            rw [dite_eq_right hx]
          have hbY : baseColor y = oldColor y' := by
            dsimp [baseColor]
            rw [dite_eq_right hy]
          rw [hbX, hbY]
          exact oldColor.valid hxy'
    exact hbadJ ⟨hproper⟩

end SimpleGraph


/-! Elementary degree-sum consequences of a finite chromatic number. -/

namespace SimpleGraph

theorem mecd_chromatic_mul_pred_le_sum
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (q : Nat)
    (hcolor : G.Colorable q)
    (hmin : forall m, G.Colorable m -> q <= m) :
    q * (q - 1) <= ∑ v : V, (G.mecdNeighborFinset v).card := by
  classical
  obtain ⟨J, hJcard, hcritical⟩ :=
    G.mecd_exists_chromatic_critical_finset q hcolor hmin
  have hdegreeOnJ : forall v, v ∈ J ->
      q - 1 <= (G.mecdNeighborFinset v).card := by
    intro v hv
    have hv' : v ∈ (J : Set V) := hv
    calc
      q - 1 <= (G.mecdNeighborFinset v ∩ J).card := hcritical ⟨v, hv'⟩
      _ <= (G.mecdNeighborFinset v).card :=
        Finset.card_le_card Finset.inter_subset_left
  have hsumJ : J.card * (q - 1) <=
      ∑ v ∈ J, (G.mecdNeighborFinset v).card := by
    calc
      J.card * (q - 1) = ∑ _v ∈ J, (q - 1) := by simp
      _ <= ∑ v ∈ J, (G.mecdNeighborFinset v).card := by
        apply Finset.sum_le_sum
        intro v hv
        exact hdegreeOnJ v hv
  have hsumAll :
      (∑ v ∈ J, (G.mecdNeighborFinset v).card) <=
        ∑ v : V, (G.mecdNeighborFinset v).card := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
    intro v hv hnot
    exact Nat.zero_le _
  exact (Nat.mul_le_mul_right (q - 1) hJcard).trans (hsumJ.trans hsumAll)

end SimpleGraph


/-!
General multigraph facts about walks, elementary cycles and even-cycle decompositions
(Graph namespace, shared-library candidates by E3). Hypotheses are minimal: the walk-level
lemmas use only link-level looplessness `hnl`.
-/

namespace Graph

open scoped Classical

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- A nontrivial walk leaves its start along an edge. -/
theorem Walk.exists_inc_of_ne {x y : α} (p : G.Walk x y) (hne : x ≠ y) : ∃ e, G.Inc e x := by
  cases p with
  | nil => exact absurd rfl hne
  | cons e h q => exact ⟨e, h.inc_left⟩

namespace EvenCycleDecomposition

theorem link_ne (D : Graph.EvenCycleDecomposition G) {e : β} {x z : α}
    (h : G.IsLink e x z) : x ≠ z := by
  intro hxz
  subst hxz
  exact D.loopless h

/-- The edges of the cycles, listed by cycle index. -/
def edgeList (D : Graph.EvenCycleDecomposition G) : List β := (List.finRange D.count).flatMap fun i => (D.cycles i).walk.edges

theorem mem_edgeList (D : Graph.EvenCycleDecomposition G) (e : β) :
    e ∈ edgeList D ↔ e ∈ E(G) := by
  unfold edgeList
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨i, _, hi⟩
    exact (D.covers e).mpr ⟨i, hi⟩
  · intro he
    obtain ⟨i, hi⟩ := (D.covers e).mp he
    exact ⟨i, List.mem_finRange i, hi⟩

theorem edgeList_nodup (D : Graph.EvenCycleDecomposition G) :
    (edgeList D).Nodup := by
  unfold edgeList
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => D.edge_list_nodup i, ?_⟩
  apply List.Nodup.pairwise_of_forall_ne (List.nodup_finRange D.count)
  intro i _ j _ hij a ha hb
  exact hij (D.unique ha hb)

theorem edgeList_length (D : Graph.EvenCycleDecomposition G) :
    (edgeList D).length = ∑ i : Fin D.count, (D.cycles i).walk.length := by
  unfold edgeList
  rw [List.length_flatMap, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro i _
  exact (Graph.Walk.length_eq_edges_length (D.cycles i).walk).symm

/-- The degree of `v` counts the decomposition's incident edge ends at `v`. -/
theorem degree_eq_sum (D : Graph.EvenCycleDecomposition G) (v : α) :
    G.degree v = ∑ i : Fin D.count, (if v ∈ (D.cycles i).vertexSupport then 2 else 0) := by
  let L : List β := (List.finRange D.count).flatMap fun i =>
    (D.cycles i).walk.edges.filter (fun e => decide (G.Inc e v))
  have hnodup : L.Nodup := by
    unfold L
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => (D.edge_list_nodup i).filter _, ?_⟩
    apply List.Nodup.pairwise_of_forall_ne (List.nodup_finRange D.count)
    intro i _ j _ hij a ha hb
    have ha' := (List.mem_filter.mp ha).1
    have hb' := (List.mem_filter.mp hb).1
    exact hij (D.unique ha' hb')
  have hinc : ∀ e, G.Inc e v ↔ e ∈ L := by
    intro e
    unfold L
    rw [List.mem_flatMap]
    constructor
    · intro hi
      obtain ⟨i, hi'⟩ := (D.covers e).mp hi.edge_mem
      exact ⟨i, List.mem_finRange i, List.mem_filter.mpr ⟨hi', by simpa using hi⟩⟩
    · rintro ⟨i, _, hi⟩
      simpa using (List.mem_filter.mp hi).2
  have hloop : ∀ e, ¬ G.IsLoopAt e v := fun e h => D.loopless h
  rw [G.degree_eq_length_of_incident_list L hnodup hinc hloop]
  unfold L
  rw [List.length_flatMap, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [← List.countP_eq_length_filter]
  exact Walk.Cycle.countP_incident (fun {e x z} h => link_ne D h) (D.cycles i) v

/-- The edge set of a graph with an even-cycle decomposition is finite. -/
theorem edgeSet_finite (D : Graph.EvenCycleDecomposition G) : E(G).Finite :=
  (List.finite_toSet (edgeList D)).subset (fun e he => (mem_edgeList D e).mpr he)

/-- A vertex outside the vertex set has degree zero. -/
theorem degree_eq_zero_of_not_mem (D : Graph.EvenCycleDecomposition G) {x : α}
    (hx : x ∉ V(G)) : G.degree x = 0 := by
  rw [degree_eq_sum D x]
  apply Finset.sum_eq_zero
  intro i _
  rw [ite_eq_right]
  intro hmem
  exact hx ((D.cycles i).vertexSupport_subset_vertexSet hmem)

end EvenCycleDecomposition

end Graph
