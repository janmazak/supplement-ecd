module

public import MECD.BlockDecomposition
public import MECD.CycleProperties
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Nat.Even

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Block parity on the shared multigraph `Graph`

Paper result P01 (block parity). Vertex sets are subsets
of `V(G)`, and a set `s` is nonseparable when it induces a connected subgraph of
`G.toSimpleGraph` that stays preconnected after deleting any one of its vertices. Blocks are the
maximal nonseparable vertex sets. Parallel edges are counted separately; digon cycles (cycles of
length two) are allowed.

Main result: `block_edge_ncard_even`, the number of edges with both ends in a block of a loopless
multigraph with an even-cycle decomposition is even.
-/

namespace MECD

open Graph
open scoped Classical

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- A nonseparable vertex set: nonempty, inducing a connected subgraph of the underlying simple
graph, and preconnected after deleting any single vertex of the set. Deleting a vertex may leave
the empty set, which is preconnected. -/
def IsNonseparableSet (G : Graph α β) (s : Set V(G)) : Prop :=
  s.Nonempty ∧ (G.toSimpleGraph.induce s).Connected ∧
    ∀ x ∈ s, (G.toSimpleGraph.induce (s \ {x})).Preconnected

/-- A block: a maximal nonseparable vertex set. Single vertices and bridge blocks are blocks. -/
def IsBlockSet (G : Graph α β) (s : Set V(G)) : Prop :=
  IsNonseparableSet G s ∧ ∀ t : Set V(G), IsNonseparableSet G t → s ⊆ t → t ⊆ s

/-- The edges (identities) with both ends in the vertex set `s`. Parallel edges are all counted. -/
def blockEdges (G : Graph α β) (s : Set V(G)) : Set β :=
  {e | ∃ x y : V(G), G.IsLink e (x : α) (y : α) ∧ x ∈ s ∧ y ∈ s}

theorem mem_blockEdges_iff (G : Graph α β) (s : Set V(G)) (e : β) :
    e ∈ blockEdges G s ↔ ∃ x y : V(G), G.IsLink e (x : α) (y : α) ∧ x ∈ s ∧ y ∈ s :=
  Iff.rfl

/-- A preconnected induced subgraph criterion along a sequence: if consecutive terms of `q` are
adjacent and all terms lie in `T` and cover `T`, then `T` induces a preconnected subgraph. -/
theorem preconnected_induce_of_seq {W : Type*} (H : SimpleGraph W) (T : Set W) (m : ℕ)
    (q : ℕ → W) (hq : ∀ j, j < m → q j ∈ T)
    (hadj : ∀ j, j + 1 < m → H.Adj (q j) (q (j + 1)))
    (hsurj : ∀ w ∈ T, ∃ j, j < m ∧ q j = w) :
    (H.induce T).Preconnected := by
  have hstep : ∀ j (hj : j < m),
      (H.induce T).Reachable ⟨q 0, hq 0 (Nat.zero_lt_of_lt hj)⟩ ⟨q j, hq j hj⟩ := by
    intro j
    induction j with
    | zero => intro hj; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hj
      have hk : k < m := by omega
      have hadjk : (H.induce T).Adj ⟨q k, hq k hk⟩ ⟨q (k + 1), hq (k + 1) hj⟩ := hadj k hj
      exact (ih hk).trans hadjk.reachable
  have hall : ∀ u : T, ∃ j, ∃ hj : j < m, (⟨q j, hq j hj⟩ : T) = u := by
    rintro ⟨w, hw⟩
    obtain ⟨j, hj, hqj⟩ := hsurj w hw
    exact ⟨j, hj, Subtype.ext hqj⟩
  intro u v
  obtain ⟨a, ha, rfl⟩ := hall u
  obtain ⟨b, hb, rfl⟩ := hall v
  exact (hstep a ha).symm.trans (hstep b hb)

/-- The union of two nonseparable sets sharing two distinct vertices is nonseparable. -/
theorem isNonseparableSet_union {A B : Set V(G)} (hA : IsNonseparableSet G A)
    (hB : IsNonseparableSet G B) {a b : V(G)} (haA : a ∈ A) (haB : a ∈ B) (hbA : b ∈ A)
    (hbB : b ∈ B) (hab : a ≠ b) : IsNonseparableSet G (A ∪ B) := by
  refine ⟨⟨a, Set.mem_union_left B haA⟩, ?_, ?_⟩
  · exact G.toSimpleGraph.induce_union_connected hA.2.1.preconnected hB.2.1.preconnected
      ⟨a, haA, haB⟩
  · intro x hx
    have hA' : (G.toSimpleGraph.induce (A \ {x})).Preconnected := by
      by_cases hxa : x ∈ A
      · exact hA.2.2 x hxa
      · rw [Set.sdiff_singleton_eq_self hxa]
        exact hA.2.1.preconnected
    have hB' : (G.toSimpleGraph.induce (B \ {x})).Preconnected := by
      by_cases hxb : x ∈ B
      · exact hB.2.2 x hxb
      · rw [Set.sdiff_singleton_eq_self hxb]
        exact hB.2.1.preconnected
    have hex : ∃ y, y ∈ A ∧ y ∈ B ∧ y ≠ x := by
      by_cases hax : a = x
      · refine ⟨b, hbA, hbB, ?_⟩
        intro hbx
        exact hab (hax.trans hbx.symm)
      · exact ⟨a, haA, haB, hax⟩
    obtain ⟨y, hyA, hyB, hyx⟩ := hex
    have hinter : ((A \ {x}) ∩ (B \ {x})).Nonempty :=
      ⟨y, by simp [hyA, hyB, hyx]⟩
    have hconn := G.toSimpleGraph.induce_union_connected hA' hB' hinter
    rw [Set.union_sdiff_distrib]
    exact hconn.preconnected

/-- The `i`-th departure vertex of a cycle, as an element of `V(G)`. -/
def cycleVtx (C : Graph.Walk.Cycle (G := G)) (i : Fin C.walk.length) : V(G) :=
  ⟨cvert C i, C.vertexSupport_subset_vertexSet ((mem_vertexSupport_iff C (cvert C i)).mpr ⟨i, rfl⟩)⟩

/-- The position `k + 1 + j` (modulo `n`) of a cycle with a distinguished position `k`. -/
def shiftPos {n : ℕ} (hn : 0 < n) (k : Fin n) (j : ℕ) : Fin n :=
  ⟨(k.val + 1 + j) % n, Nat.mod_lt _ hn⟩

theorem shiftPos_cycleNext {n : ℕ} (hn : 0 < n) (k : Fin n) (j : ℕ) :
    cycleNext (shiftPos hn k j) = shiftPos hn k (j + 1) := by
  apply Fin.ext
  simp only [cycleNext, shiftPos]
  rw [Nat.mod_add_mod]
  rw [show k.val + 1 + (j + 1) = k.val + 1 + j + 1 by omega]

theorem shiftPos_ne {n : ℕ} (hn : 0 < n) (k : Fin n) {j : ℕ} (hj : j + 1 < n) :
    shiftPos hn k j ≠ k := by
  intro h
  have h' : (k.val + 1 + j) % n = k.val := congrArg Fin.val h
  have hdm := Nat.div_add_mod (k.val + 1 + j) n
  rw [h'] at hdm
  have hk := k.isLt
  have hq : (k.val + 1 + j) / n < 2 := by
    rw [Nat.div_lt_iff_lt_mul hn]
    omega
  generalize hQ : (k.val + 1 + j) / n = Q at hq hdm
  obtain h0 | h1 : Q = 0 ∨ Q = 1 := by omega
  · subst h0; omega
  · subst h1; omega

theorem exists_shiftPos {n : ℕ} (hn : 0 < n) (k i : Fin n) (hik : i ≠ k) :
    ∃ j, j + 1 < n ∧ shiftPos hn k j = i := by
  have hi := i.isLt
  have hk := k.isLt
  by_cases hgt : k.val < i.val
  · refine ⟨i.val - k.val - 1, by omega, ?_⟩
    apply Fin.ext
    simp only [shiftPos]
    have e : k.val + 1 + (i.val - k.val - 1) = i.val := by omega
    rw [e, Nat.mod_eq_of_lt i.isLt]
  · have hlt : i.val < k.val :=
      lt_of_le_of_ne (not_lt.mp hgt) (fun h => hik (Fin.ext h))
    refine ⟨i.val + n - k.val - 1, by omega, ?_⟩
    apply Fin.ext
    simp only [shiftPos]
    have e : k.val + 1 + (i.val + n - k.val - 1) = i.val + n := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- Deleting one vertex from the vertex support of a cycle of length at least two leaves a
preconnected induced subgraph: the remaining vertices form a path along the cycle. -/
theorem cycleDelete_preconnected (C : Graph.Walk.Cycle (G := G)) (hC : 2 ≤ C.walk.length)
    {x : V(G)} (hx : (x : α) ∈ C.vertexSupport) :
    (G.toSimpleGraph.induce ({v : V(G) | (v : α) ∈ C.vertexSupport} \ {x})).Preconnected := by
  have hn : 0 < C.walk.length := by omega
  obtain ⟨k, hk⟩ := (mem_vertexSupport_iff C (x : α)).mp hx
  have hqT : ∀ j, j + 1 < C.walk.length →
      cycleVtx C (shiftPos hn k j) ∈ {v : V(G) | (v : α) ∈ C.vertexSupport} \ {x} := by
    intro j hj
    refine Set.mem_sdiff_of_mem ?_ ?_
    · show cvert C (shiftPos hn k j) ∈ C.vertexSupport
      exact (mem_vertexSupport_iff C _).mpr ⟨_, rfl⟩
    · intro hmem
      have h1 : cycleVtx C (shiftPos hn k j) = x := Set.mem_singleton_iff.mp hmem
      have h2 : cvert C (shiftPos hn k j) = cvert C k := by
        rw [hk]
        exact congrArg Subtype.val h1
      exact shiftPos_ne hn k hj (cvert_injective C h2)
  have hadjq : ∀ j, j + 1 < C.walk.length →
      G.toSimpleGraph.Adj (cycleVtx C (shiftPos hn k j))
        (cycleVtx C (shiftPos hn k (j + 1))) := by
    intro j hj
    have hlink := isLink_cedge C (shiftPos hn k j)
    rw [shiftPos_cycleNext hn k j] at hlink
    refine ⟨?_, ⟨_, hlink⟩⟩
    intro h
    have h1 : cvert C (shiftPos hn k j) = cvert C (shiftPos hn k (j + 1)) :=
      congrArg Subtype.val h
    have h2 := cvert_injective C h1
    have h3 : cycleNext (shiftPos hn k j) = shiftPos hn k j := by
      rw [shiftPos_cycleNext]
      exact h2.symm
    exact cycleNext_ne hC _ h3
  have hsurj : ∀ w ∈ {v : V(G) | (v : α) ∈ C.vertexSupport} \ {x},
      ∃ j, j < C.walk.length - 1 ∧ cycleVtx C (shiftPos hn k j) = w := by
    intro w hw
    have hw1 : (w : α) ∈ C.vertexSupport :=
      (Set.mem_of_mem_sdiff hw : w ∈ {v : V(G) | (v : α) ∈ C.vertexSupport})
    have hw2 : w ≠ x := fun h => hw.2 (Set.mem_singleton_iff.mpr h)
    obtain ⟨i, hi⟩ := (mem_vertexSupport_iff C (w : α)).mp hw1
    have hik : i ≠ k := by
      intro h
      apply hw2
      apply Subtype.ext
      rw [← hi, h]
      exact hk
    obtain ⟨j, hj, hsp⟩ := exists_shiftPos hn k i hik
    refine ⟨j, by omega, ?_⟩
    apply Subtype.ext
    show cvert C (shiftPos hn k j) = (w : α)
    rw [hsp]
    exact hi
  exact preconnected_induce_of_seq G.toSimpleGraph
    ({v : V(G) | (v : α) ∈ C.vertexSupport} \ {x}) (C.walk.length - 1)
    (fun j => cycleVtx C (shiftPos hn k j))
    (fun j hj => hqT j (by omega)) (fun j hj => hadjq j (by omega)) hsurj

/-- A cycle of a loopless multigraph has length at least two. -/
theorem two_le_length_of_loopless [G.Loopless] (C : Graph.Walk.Cycle (G := G)) :
    2 ≤ C.walk.length := by
  rcases C with ⟨⟨base, walk, hpos, htrail⟩, hsimple⟩
  cases walk with
  | nil => simp [Graph.Walk.length] at hpos
  | cons e h p =>
    cases p with
    | nil => exact (Graph.Loopless.not_isLoopAt e _ h).elim
    | cons f hf q => simp only [Graph.Walk.length]; omega

/-- The vertex support of a cycle of a loopless multigraph is nonseparable. -/
theorem cycleSupport_nonseparable [G.Loopless] (C : Graph.Walk.Cycle (G := G)) :
    IsNonseparableSet G {v : V(G) | (v : α) ∈ C.vertexSupport} := by
  have hC := two_le_length_of_loopless C
  refine ⟨⟨⟨C.base, C.vertexSupport_subset_vertexSet C.base_mem_vertexSupport⟩,
    C.base_mem_vertexSupport⟩, ?_, ?_⟩
  · exact MECD.Cycle.vertexSupport_connected C hC
  · intro x hx
    exact cycleDelete_preconnected C hC hx

/-- Block confinement: if an edge of a block lies on an elementary cycle, the whole vertex
support of that cycle lies in the block. The two ends of the edge are distinct (looplessness)
and lie in both the cycle support and the block, so the union is nonseparable, and maximality
of the block absorbs it. -/
theorem cycle_subset_of_block_edge [G.Loopless] (C : Graph.Walk.Cycle (G := G)) {s : Set V(G)}
    (hs : IsBlockSet G s) {e : β} (heC : e ∈ C.walk.edges) {x y : V(G)}
    (hl : G.IsLink e (x : α) (y : α)) (hx : x ∈ s) (hy : y ∈ s) :
    {v : V(G) | (v : α) ∈ C.vertexSupport} ⊆ s := by
  have hxy : x ≠ y := by
    intro h
    subst h
    exact Graph.Loopless.not_isLoopAt e _ hl
  have hxC : (x : α) ∈ C.vertexSupport :=
    cycle_mem_vertexSupport_of_inc C heC ⟨(y : α), hl⟩
  have hyC : (y : α) ∈ C.vertexSupport :=
    cycle_mem_vertexSupport_of_inc C heC ⟨(x : α), hl.symm⟩
  have hunion := isNonseparableSet_union (cycleSupport_nonseparable C) hs.1 hxC hx hyC hy hxy
  have hsub := hs.2 _ hunion Set.subset_union_right
  exact Set.Subset.trans Set.subset_union_left hsub

/-- Every vertex of a cycle is in the cycle's vertex support, as a `V(G)`-valued membership. -/
theorem cycleVtx_mem (C : Graph.Walk.Cycle (G := G)) (i : Fin C.walk.length) :
    cycleVtx C i ∈ {v : V(G) | (v : α) ∈ C.vertexSupport} :=
  (mem_vertexSupport_iff C (cvert C i)).mpr ⟨i, rfl⟩

/-- Block parity (paper P01, `thm:block`): in a loopless multigraph with an even-cycle
decomposition, every block contains an even number of edges. -/
theorem block_edge_ncard_even [G.Loopless] (_hE : E(G).Finite) (D : Graph.EvenCycleDecomposition G)
    {s : Set V(G)} (hs : IsBlockSet G s) : Even (blockEdges G s).ncard := by
  let Sc : Fin D.count → Set V(G) := fun i => {v : V(G) | (v : α) ∈ (D.cycles i).vertexSupport}
  let I : Finset (Fin D.count) := Finset.univ.filter (fun i => Sc i ⊆ s)
  let F : Fin D.count → Finset β := fun i => (D.cycles i).walk.edges.toFinset
  have hset : blockEdges G s = ↑(I.biUnion F) := by
    ext e
    constructor
    · intro he
      rw [mem_blockEdges_iff] at he
      obtain ⟨x, y, hl, hx, hy⟩ := he
      obtain ⟨i, hi⟩ := (D.covers e).mp hl.edge_mem
      have hsub : Sc i ⊆ s := cycle_subset_of_block_edge (D.cycles i) hs hi hl hx hy
      rw [Finset.mem_coe, Finset.mem_biUnion]
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩, List.mem_toFinset.mpr hi⟩
    · intro he
      rw [Finset.mem_coe, Finset.mem_biUnion] at he
      obtain ⟨i, hi, hei⟩ := he
      have hsub : Sc i ⊆ s := (Finset.mem_filter.mp hi).2
      have heC : e ∈ (D.cycles i).walk.edges := List.mem_toFinset.mp hei
      obtain ⟨k, hk⟩ := (Graph.mem_edgeSupport_iff (D.cycles i) e).mp heC
      rw [mem_blockEdges_iff]
      refine ⟨cycleVtx (D.cycles i) k, cycleVtx (D.cycles i) (cycleNext k), ?_, ?_, ?_⟩
      · rw [← hk]
        exact isLink_cedge (D.cycles i) k
      · exact hsub (cycleVtx_mem (D.cycles i) k)
      · exact hsub (cycleVtx_mem (D.cycles i) (cycleNext k))
  rw [hset, Set.ncard_coe_finset, Finset.card_biUnion]
  · refine Finset.sum_induction _ Even (fun a b ha hb => ha.add hb) ⟨0, rfl⟩ ?_
    intro i _
    have hcard : (F i).card = (D.cycles i).walk.length := cycle_edges_toFinset_card (D.cycles i)
    rw [hcard]
    exact D.even i
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr ?_
    intro e he1 he2
    have h1 : e ∈ (D.cycles i).walk.edges := List.mem_toFinset.mp he1
    have h2 : e ∈ (D.cycles j).walk.edges := List.mem_toFinset.mp he2
    exact hij (D.unique h1 h2)

end MECD
