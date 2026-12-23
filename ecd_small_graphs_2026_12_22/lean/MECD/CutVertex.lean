module

public import MECD.PrereqE4
public import Cubic.Multigraph.Degree
public import Cubic.Multigraph.Decomposition

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Cut vertices of 4-regular multigraphs have no ecd (paper P14)

Paper statement (`prop:4reg-cut-vertex-no-ecd`): a 4-regular graph with a cut vertex
has no even-cycle decomposition. The multigraph version: `G` is a connected, loopless, finite
4-regular multigraph (parallel edges allowed, digons allowed in the ecd); `v` is a cut vertex, in
the sense that two vertices `a`, `b` other than `v` are joined only by walks through `v`. Then `G`
has no ecd.

Proof. Let `A` be the set of vertices reachable from `a` by walks avoiding `v`, and `B` the
remaining vertices other than `v`. Every edge leaving `A` goes to `v`, and the same holds for `B`.
Counting incidences gives `2 |E(A)| = 4 |A| + |J_A|`, where `J_A` is the set of edges from `A`
to `v`, and similarly for `B`. Connectivity makes `|J_A|` and `|J_B|` positive, and they sum to
4, so both are 2 and `|E(A)|` is odd. But each cycle of an ecd lies entirely in the edges of `A`
or entirely in those of `B`, so `|E(A)|` is a sum of even cycle lengths.
-/

namespace MECD

open Graph

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- `v` is a cut vertex: two vertices other than `v` are joined only by walks through `v`. -/
def IsCutVertex (G : Graph α β) (v : α) : Prop :=
  ∃ a b : α, a ∈ V(G) ∧ b ∈ V(G) ∧ a ≠ v ∧ b ≠ v ∧ ∀ p : G.Walk a b, v ∈ p.vertices

/-- An edge cannot have an end in `A` and an end in `B`: the sides are closed except at `v`. -/
theorem not_mem_sideEdges_both {v : α} {A B : Set α}
    (hA : ∀ x ∈ A, ∀ (e : β) (y : α), G.IsLink e x y → y ∈ A ∨ y = v)
    (hAB : ∀ x, x ∈ A → x ∈ B → False) (hBv : ∀ x ∈ B, x ≠ v) (e : β)
    (h1 : e ∈ sideEdges G A) (h2 : e ∈ sideEdges G B) : False := by
  obtain ⟨x, hx, hxi⟩ := h1
  obtain ⟨z, hz, hzi⟩ := h2
  obtain ⟨y, hy⟩ := hxi
  rcases hzi.eq_or_eq_of_isLink hy with h | h
  · exact hAB x hx (h ▸ hz)
  · rcases hA x hx e y hy with hyA | hyv
    · exact hAB y hyA (h ▸ hz)
    · exact hBv z hz (h.trans hyv)

/-- Paper P14 on multigraphs: a connected loopless finite 4-regular multigraph with a cut vertex
has no even-cycle decomposition. -/
theorem four_regular_cut_vertex_no_ecd [G.Loopless] (hconn : G.Connected) (hV : V(G).Finite)
    (hreg : ∀ x ∈ V(G), G.degree x = 4) {v : α} (hcut : IsCutVertex G v) :
    ¬ Nonempty (Graph.EvenCycleDecomposition G) := by
  classical
  rintro ⟨D⟩
  obtain ⟨a, b, ha, hb, hav, hbv, hsep⟩ := hcut
  have hc : G.toSimpleGraph.Connected := hconn
  obtain ⟨pab⟩ := (Graph.Walk.nonempty_iff_reachable ha hb).mpr (hc.preconnected ⟨a, ha⟩ ⟨b, hb⟩)
  obtain ⟨pba⟩ := (Graph.Walk.nonempty_iff_reachable hb ha).mpr (hc.preconnected ⟨b, hb⟩ ⟨a, ha⟩)
  have hvV : v ∈ V(G) := Graph.Walk.vertices_subset_vertexSet pab ha v (hsep pab)
  -- the side `A` of walks from `a` avoiding `v`, and the other side `B`
  obtain ⟨A, hAdef⟩ : ∃ A : Set α, A = {x | ∃ p : G.Walk a x, v ∉ p.vertices} := ⟨_, rfl⟩
  have hmemA : ∀ x, x ∈ A ↔ ∃ p : G.Walk a x, v ∉ p.vertices := fun x => by rw [hAdef]; rfl
  obtain ⟨B, hBdef⟩ : ∃ B : Set α, B = {x | x ∈ V(G) ∧ x ≠ v ∧ x ∉ A} := ⟨_, rfl⟩
  have hmemB : ∀ x, x ∈ B ↔ x ∈ V(G) ∧ x ≠ v ∧ x ∉ A := fun x => by rw [hBdef]; rfl
  have hAV : ∀ x ∈ A, x ∈ V(G) := by
    intro x hx
    obtain ⟨p, _⟩ := (hmemA x).mp hx
    exact Graph.Walk.vertices_subset_vertexSet p ha x (Graph.Walk.finish_mem_vertices p)
  have haA : a ∈ A := (hmemA a).mpr ⟨Graph.Walk.nil a, by simpa [Graph.Walk.vertices] using hav.symm⟩
  have hvA : v ∉ A := by
    intro hv
    obtain ⟨p, hp⟩ := (hmemA v).mp hv
    exact hp (Graph.Walk.finish_mem_vertices p)
  have hbA : b ∉ A := by
    intro hb'
    obtain ⟨p, hp⟩ := (hmemA b).mp hb'
    exact hp (hsep p)
  have hAclose : ∀ x ∈ A, ∀ (e : β) (y : α), G.IsLink e x y → y ∈ A ∨ y = v := by
    intro x hx e y h
    obtain ⟨p, hp⟩ := (hmemA x).mp hx
    by_cases hy : y = v
    · exact Or.inr hy
    · left
      refine (hmemA y).mpr ⟨p.append (Graph.Walk.cons e h (Graph.Walk.nil y)), fun hv => ?_⟩
      rw [Graph.Walk.mem_vertices_append] at hv
      rcases hv with hv | hv
      · exact hp hv
      · simp [Graph.Walk.vertices] at hv
        rcases hv with h1 | h1
        · exact hp (by rw [h1]; exact Graph.Walk.finish_mem_vertices p)
        · exact hy h1.symm
  have hBclose : ∀ x ∈ B, ∀ (e : β) (y : α), G.IsLink e x y → y ∈ B ∨ y = v := by
    intro x hx e y h
    obtain ⟨_, hxv, hxA⟩ := (hmemB x).mp hx
    by_cases hy : y = v
    · exact Or.inr hy
    · left
      refine (hmemB y).mpr ⟨h.inc_right.vertex_mem, hy, fun hyA => ?_⟩
      rcases hAclose y hyA e x h.symm with h1 | h1
      · exact hxA h1
      · exact hxv h1
  have hBcov : ∀ x ∈ V(G), x ≠ v → x ∈ A ∨ x ∈ B := by
    intro x hx hxv
    by_cases hxA : x ∈ A
    · exact Or.inl hxA
    · exact Or.inr ((hmemB x).mpr ⟨hx, hxv, hxA⟩)
  have hBV : ∀ x ∈ B, x ∈ V(G) := fun x hx => ((hmemB x).mp hx).1
  have hAfin : A.Finite := hV.subset hAV
  have hBfin : B.Finite := hV.subset hBV
  have hinc : ∀ x ∈ V(G), {e : β | G.Inc e x}.Finite := by
    intro x hx
    have hne : Nat.card {e : β // G.Inc e x} ≠ 0 := by
      rw [← Graph.degree_eq_incidence_card, hreg x hx]
      simp
    exact Set.finite_coe_iff.mp (Nat.finite_of_card_ne_zero hne)
  -- the two edge counts at the sides
  have hJA := side_count hAfin hvA (fun x hx => hreg x (hAV x hx)) hAclose
    (fun x hx => hinc x (hAV x hx))
  have hJB := side_count hBfin (fun h => ((hmemB v).mp h).2.1 rfl)
    (fun x hx => hreg x (hBV x hx)) hBclose (fun x hx => hinc x (hBV x hx))
  -- the edges at `v` split into those going to `A` and those going to `B`
  have hEv : {e : β | G.Inc e v}.ncard = 4 := by
    rw [← Nat.card_coe_set_eq]
    show Nat.card {e : β // G.Inc e v} = 4
    rw [← Graph.degree_eq_incidence_card]
    exact hreg v hvV
  have hsplit : {e : β | G.Inc e v} = {e | G.Inc e v ∧ e ∈ sideEdges G A} ∪
      {e | G.Inc e v ∧ e ∈ sideEdges G B} := by
    ext e
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro he
      obtain ⟨y, hy⟩ := he
      have hyv : y ≠ v := fun h => Graph.not_isLoopAt G e v (h ▸ hy)
      have hyV : y ∈ V(G) := hy.inc_right.vertex_mem
      rcases hBcov y hyV hyv with hyA | hyB
      · exact Or.inl ⟨⟨y, hy⟩, y, hyA, hy.inc_right⟩
      · exact Or.inr ⟨⟨y, hy⟩, y, hyB, hy.inc_right⟩
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  have hAB : ∀ x, x ∈ A → x ∈ B → False := fun x hx hxB => ((hmemB x).mp hxB).2.2 hx
  have hBv : ∀ x ∈ B, x ≠ v := fun x hx => ((hmemB x).mp hx).2.1
  have hdisj : Disjoint {e : β | G.Inc e v ∧ e ∈ sideEdges G A}
      {e : β | G.Inc e v ∧ e ∈ sideEdges G B} := by
    rw [Set.disjoint_left]
    rintro e ⟨_, hEA⟩ ⟨_, hEB⟩
    exact not_mem_sideEdges_both hAclose hAB hBv e hEA hEB
  have hJAfin : {e : β | G.Inc e v ∧ e ∈ sideEdges G A}.Finite :=
    (hinc v hvV).subset (fun e he => he.1)
  have hJBfin : {e : β | G.Inc e v ∧ e ∈ sideEdges G B}.Finite :=
    (hinc v hvV).subset (fun e he => he.1)
  have hEvsplit : {e : β | G.Inc e v}.ncard =
      {e : β | G.Inc e v ∧ e ∈ sideEdges G A}.ncard + {e : β | G.Inc e v ∧ e ∈ sideEdges G B}.ncard := by
    rw [hsplit, Set.ncard_union_eq hdisj hJAfin hJBfin]
  -- both sides meet `v`: a side with no edge to `v` would be closed in `G`, contradicting connectivity
  have hJApos : {e : β | G.Inc e v ∧ e ∈ sideEdges G A}.ncard ≠ 0 := by
    intro h0
    have hempty := (Set.ncard_eq_zero hJAfin).mp h0
    have hcl : ∀ x ∈ A, ∀ (e : β) (y : α), G.IsLink e x y → y ∈ A := by
      intro x hx e y h
      rcases hAclose x hx e y h with h1 | h1
      · exact h1
      · exfalso
        have hmem : e ∈ {e : β | G.Inc e v ∧ e ∈ sideEdges G A} :=
          ⟨h1 ▸ h.inc_right, x, hx, h.inc_left⟩
        rw [hempty] at hmem
        simp at hmem
    exact hbA (Graph.walk_stay hcl pab haA)
  have hJBpos : {e : β | G.Inc e v ∧ e ∈ sideEdges G B}.ncard ≠ 0 := by
    intro h0
    have hempty := (Set.ncard_eq_zero hJBfin).mp h0
    have hcl : ∀ x ∈ B, ∀ (e : β) (y : α), G.IsLink e x y → y ∈ B := by
      intro x hx e y h
      rcases hBclose x hx e y h with h1 | h1
      · exact h1
      · exfalso
        have hmem : e ∈ {e : β | G.Inc e v ∧ e ∈ sideEdges G B} :=
          ⟨h1 ▸ h.inc_right, x, hx, h.inc_left⟩
        rw [hempty] at hmem
        simp at hmem
    have hbB : b ∈ B := (hmemB b).mpr ⟨hb, hbv, hbA⟩
    exact ((hmemB a).mp (Graph.walk_stay hcl pba hbB)).2.2 haA
  have hsum4 : {e : β | G.Inc e v ∧ e ∈ sideEdges G A}.ncard +
      {e : β | G.Inc e v ∧ e ∈ sideEdges G B}.ncard = 4 := by
    rw [← hEvsplit]; exact hEv
  have hodd : (sideEdges G A).ncard % 2 = 1 := by omega
  -- every cycle of an ecd lies on one side, so the edges of `A` are a sum of even cycle lengths
  have hpure : ∀ i : Fin D.count, (∀ e ∈ (D.cycles i).walk.edges, e ∈ sideEdges G A) ∨
      (∀ e ∈ (D.cycles i).walk.edges, e ∈ sideEdges G B) :=
    fun i => closed_walk_pure hAclose hBclose hBcov (D.cycles i).walk
      (D.cycles i).nonempty (D.cycles i).simple
  have hAEfin : (sideEdges G A).Finite := sideEdges_finite hAfin (fun x hx => hinc x (hAV x hx))
  obtain ⟨SA, hSA⟩ : ∃ S : Finset (Fin D.count),
      S = Finset.univ.filter (fun i => ∀ e ∈ (D.cycles i).walk.edges, e ∈ sideEdges G A) :=
    ⟨_, rfl⟩
  have hmemSA : ∀ i, i ∈ SA ↔ ∀ e ∈ (D.cycles i).walk.edges, e ∈ sideEdges G A := by
    intro i
    rw [hSA, Finset.mem_filter]
    simp
  have hunion : hAEfin.toFinset = SA.biUnion (fun i => (D.cycles i).walk.edges.toFinset) := by
    ext e
    rw [Set.Finite.mem_toFinset, Finset.mem_biUnion]
    constructor
    · intro he
      obtain ⟨x, hx, hxi⟩ := he
      obtain ⟨i, hi⟩ := (D.covers e).mp hxi.edge_mem
      refine ⟨i, ?_, List.mem_toFinset.mpr hi⟩
      rw [hmemSA]
      rcases hpure i with hA' | hB'
      · exact hA'
      · exact (not_mem_sideEdges_both hAclose hAB hBv e ⟨x, hx, hxi⟩ (hB' e hi)).elim
    · rintro ⟨i, hi, he⟩
      rw [hmemSA] at hi
      exact hi e (List.mem_toFinset.mp he)
  have hcard : hAEfin.toFinset.card = ∑ i ∈ SA, (D.cycles i).walk.length := by
    rw [hunion, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [List.toFinset_card_of_nodup (D.edge_list_nodup i)]
      exact (Graph.Walk.length_eq_edges_length _).symm
    · intro i _ j _ hij
      show Disjoint ((D.cycles i).walk.edges.toFinset) ((D.cycles j).walk.edges.toFinset)
      rw [Finset.disjoint_left]
      intro e hei hej
      exact hij (D.unique (List.mem_toFinset.mp hei) (List.mem_toFinset.mp hej))
  have hEvenSum : Even (∑ i ∈ SA, (D.cycles i).walk.length) :=
    Finset.sum_induction _ Even (fun a b ha hb => ha.add hb) ⟨0, rfl⟩ (fun i _ => D.even i)
  have hcontra : (sideEdges G A).ncard = hAEfin.toFinset.card :=
    Set.ncard_eq_toFinset_card _ hAEfin
  obtain ⟨r, hr⟩ := hEvenSum
  omega

end MECD
