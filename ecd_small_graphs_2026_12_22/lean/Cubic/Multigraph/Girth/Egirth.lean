module

public import Cubic.Multigraph.SimpleView
public import Mathlib.Combinatorics.SimpleGraph.Girth

@[expose] public section

/-!
# Extended girth of a multigraph

For a multigraph `G`, the extended girth `G.egirth` is the least length of an elementary cycle
(`Graph.Walk.Cycle`), as an extended natural. A loop is a cycle of length one and a pair of distinct
parallel edges a cycle of length two, as in `Graph.GirthAtLeast`; the value is `⊤` when `G` has no
cycle. It is the multigraph counterpart of `SimpleGraph.egirth`.

* `Graph.egirth`: the definition, as an infimum over the elementary cycles;
* `Graph.le_egirth`, `Graph.egirth_le_length`: the lower and upper bounds it satisfies;
* `Graph.egirth_eq_top`: the value is `⊤` exactly when there is no elementary cycle;
* `Graph.exists_cycle_egirth_eq`: a finite value is attained by an elementary cycle;
* `Graph.egirth_eq_one_of_loop`, `Graph.egirth_eq_two_of_parallel`: the values with a loop, and
  with a parallel pair and no loop;
* `Graph.egirth_eq_toSimpleGraph_egirth`: on a simple multigraph, `G.egirth` is the egirth of the
  simple graph `G.toSimpleGraph`. The version `egirth_eq_toSimpleGraph_egirth_of_no_loop_no_parallel`
  states the same with the loop and parallel-edge hypotheses written out.
-/

namespace Graph

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- The extended girth of a multigraph: the least length of an elementary cycle (a loop has length
one, a parallel digon length two), and `⊤` when there is no cycle. -/
noncomputable def egirth (G : Graph α β) : ℕ∞ :=
  ⨅ C : Graph.Walk.Cycle (G := G), (C.walk.length : ℕ∞)

/-- A lower bound on the extended girth is a bound on every elementary cycle. -/
theorem le_egirth {n : ℕ∞} :
    n ≤ G.egirth ↔ ∀ C : Graph.Walk.Cycle (G := G), n ≤ (C.walk.length : ℕ∞) :=
  le_iInf_iff

/-- The extended girth is below the length of every elementary cycle. -/
theorem egirth_le_length (C : Graph.Walk.Cycle (G := G)) :
    G.egirth ≤ (C.walk.length : ℕ∞) :=
  iInf_le _ C

/-- The extended girth is `⊤` exactly when there is no elementary cycle. -/
theorem egirth_eq_top : G.egirth = ⊤ ↔ IsEmpty (Graph.Walk.Cycle (G := G)) := by
  constructor
  · intro h
    refine ⟨fun C => ?_⟩
    exact ENat.natCast_ne_top _ (iInf_eq_top.1 h C)
  · intro h
    rw [egirth, iInf_eq_top]
    intro C
    exact isEmptyElim C

/-- A finite extended girth is the length of an elementary cycle. -/
theorem exists_cycle_egirth_eq (h : G.egirth ≠ ⊤) :
    ∃ C : Graph.Walk.Cycle (G := G), (C.walk.length : ℕ∞) = G.egirth := by
  have hne : Set.Nonempty (Set.range fun C : Graph.Walk.Cycle (G := G) => (C.walk.length : ℕ∞)) := by
    by_contra hem
    exact h (egirth_eq_top.2 ⟨fun C => hem ⟨_, C, rfl⟩⟩)
  have hmem := csInf_mem hne
  rw [sInf_range] at hmem
  obtain ⟨C, hC⟩ := hmem
  exact ⟨C, hC⟩

/-- A cycle of length one is a loop. -/
private theorem exists_isLink_of_length_eq_one {x y : α} (p : G.Walk x y) (h : p.length = 1) :
    ∃ e, G.IsLink e x y := by
  cases p with
  | nil _ => simp [Graph.Walk.length] at h
  | cons e hl q =>
    cases q with
    | nil _ => exact ⟨e, hl⟩
    | cons _ _ r =>
        simp only [Graph.Walk.length] at h
        omega

/-- Without loops, every elementary cycle has length at least two. -/
theorem two_le_length_of_no_loop (hl : ∀ e x, ¬ G.IsLoopAt e x) (C : Graph.Walk.Cycle (G := G)) :
    2 ≤ C.walk.length := by
  have h1 : 1 ≤ C.walk.length := by
    have := C.nonempty
    omega
  by_contra hlt
  obtain ⟨e, he⟩ := exists_isLink_of_length_eq_one C.walk (by omega)
  exact hl e C.base he

/-- A loop gives extended girth one. -/
theorem egirth_eq_one_of_loop {e : β} {x : α} (h : G.IsLoopAt e x) : G.egirth = 1 := by
  have h1 : (loopCycle h).walk.length = 1 := rfl
  refine le_antisymm ?_ ?_
  · have := egirth_le_length (loopCycle h)
    rw [h1] at this
    exact_mod_cast this
  · rw [le_egirth]
    intro C
    have h2 : 1 ≤ C.walk.length := by
      have := C.nonempty
      omega
    exact_mod_cast h2

/-- Without loops, two distinct parallel edges give extended girth two. -/
theorem egirth_eq_two_of_parallel (hl : ∀ e x, ¬ G.IsLoopAt e x) {e f : β} {x y : α}
    (he : G.IsLink e x y) (hf : G.IsLink f x y) (hef : e ≠ f) : G.egirth = 2 := by
  have hxy : x ≠ y := fun h => by
    subst h
    exact hl e x he
  have h2 : (parallelDigonCycle he hf hef hxy).walk.length = 2 := rfl
  refine le_antisymm ?_ ?_
  · have := egirth_le_length (parallelDigonCycle he hf hef hxy)
    rw [h2] at this
    exact_mod_cast this
  · rw [le_egirth]
    intro C
    exact_mod_cast two_le_length_of_no_loop hl C

/-- The extended girth of a multigraph is at most that of its simplification: a cycle of the simple
graph transports to a cycle of the multigraph of the same length. -/
theorem egirth_le_toSimpleGraph_egirth : G.egirth ≤ G.toSimpleGraph.egirth := by
  rw [SimpleGraph.le_egirth]
  intro a w hw
  obtain ⟨C, -, hlen, -⟩ := exists_cycle_of_simpleCycle w hw
  rw [← hlen]
  exact egirth_le_length C

/-- On a simple multigraph, the simplification's extended girth is at most the extended girth. -/
theorem toSimpleGraph_egirth_le_egirth [G.Simple] : G.toSimpleGraph.egirth ≤ G.egirth := by
  rw [Graph.le_egirth]
  intro C
  obtain ⟨c, hc, hlen, -⟩ :=
    exists_simpleCycle_of_cycle C (mem_vertexSet_of_length_pos C.walk C.nonempty)
  rw [← hlen]
  exact hc.egirth_le_length

/-- On a simple multigraph, the extended girth is that of the simple graph `G.toSimpleGraph`. -/
theorem egirth_eq_toSimpleGraph_egirth [G.Simple] : G.egirth = G.toSimpleGraph.egirth :=
  le_antisymm egirth_le_toSimpleGraph_egirth toSimpleGraph_egirth_le_egirth

/-- Without loops and parallel edges, the extended girth is that of the simple graph
`G.toSimpleGraph`. -/
theorem egirth_eq_toSimpleGraph_egirth_of_no_loop_no_parallel (hl : ∀ e x, ¬ G.IsLoopAt e x)
    (hp : ∀ ⦃e f : β⦄ ⦃x y : α⦄, G.IsLink e x y → G.IsLink f x y → e = f) :
    G.egirth = G.toSimpleGraph.egirth := by
  have : G.Simple := { not_isLoopAt := hl, eq_of_isLink := hp }
  exact egirth_eq_toSimpleGraph_egirth

end Graph
