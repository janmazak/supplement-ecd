module

public import Cubic.Multigraph.Decomposition
public import Cubic.Multigraph.Simple
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Cubic.Multigraph.Connectivity

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-! Shared-library candidates (E5i): transport of Mathlib simple-graph walks and cycles to the
edge-identified walks of `Graph.ofSimpleGraph H`. Imports only `Cubic.*` and Mathlib, so the
file is movable into `Cubic/Multigraph/` unchanged.

A Mathlib walk `p : H.Walk u v` becomes the walk `Graph.ofSimpleWalk p` whose step over the
adjacency `H.Adj x y` carries the edge `s(x, y)`. Edge identities are therefore the `Sym2` edges
of `H`, and the edge list of the transported walk is the edge list of `p`. -/

namespace Graph

/-- A nonempty list whose last entry equals its first has no repetition in its `dropLast`
when its tail has none. -/
theorem nodup_dropLast_of_closed {V : Type*} (s : List V) (hs : s ≠ [])
    (hcl : s.getLast hs = s.head hs) (ht : s.tail.Nodup) : s.dropLast.Nodup := by
  match s, hs, hcl, ht with
  | [a], _, _, _ => simp
  | a :: b :: t, _, hcl, ht =>
    have hsplit : (b :: t) = (b :: t).dropLast ++ [(b :: t).getLast (by simp)] :=
      (List.dropLast_append_getLast (by simp)).symm
    have hlast : (b :: t).getLast (by simp) = a := by
      simpa [List.getLast_cons] using hcl
    rw [hlast] at hsplit
    rw [List.dropLast_cons_of_ne_nil (by simp)]
    have ht' : ((b :: t).dropLast ++ [a]).Nodup := by
      rw [← hsplit]; exact ht
    rw [List.nodup_append] at ht'
    rw [List.nodup_cons]
    refine ⟨fun hm => ?_, ht'.1⟩
    exact ht'.2.2 a hm a (by simp) rfl

variable {V : Type*} {H : SimpleGraph V}

/-- The edge-identified walk of `Graph.ofSimpleGraph H` along a Mathlib walk of `H`. -/
def ofSimpleWalk {u v : V} : H.Walk u v → (Graph.ofSimpleGraph H).Walk u v
  | .nil => .nil _
  | @SimpleGraph.Walk.cons _ _ x y _ h p =>
      .cons s(x, y) ⟨rfl, (SimpleGraph.mem_edgeSet H).2 h⟩ (ofSimpleWalk p)

variable {u v : V}

theorem ofSimpleWalk_length (p : H.Walk u v) :
    (ofSimpleWalk p).length = p.length := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    change (ofSimpleWalk p).length + 1 = p.length + 1
    rw [ih]

theorem ofSimpleWalk_edges (p : H.Walk u v) :
    (ofSimpleWalk p).edges = p.edges := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    change s(_, _) :: (ofSimpleWalk p).edges = _
    rw [ih]
    rfl

theorem ofSimpleWalk_tails (p : H.Walk u v) :
    (ofSimpleWalk p).tails = p.support.dropLast := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    change _ :: (ofSimpleWalk p).tails = _
    rw [ih, SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil p.support_ne_nil]

theorem ofSimpleWalk_isTrail (p : H.Walk u v) (hp : p.IsTrail) :
    (ofSimpleWalk p).IsTrail := by
  unfold Graph.Walk.IsTrail
  rw [ofSimpleWalk_edges]
  exact hp.edges_nodup

theorem ofSimpleWalk_edge_mem {e : Sym2 V} (p : H.Walk u v) (he : e ∈ (ofSimpleWalk p).edges) :
    e ∈ H.edgeSet := by
  rw [ofSimpleWalk_edges] at he
  exact p.edges_subset_edgeSet he

/-- A Mathlib cycle of `H` gives a cycle of the shared framework on `Graph.ofSimpleGraph H`. -/
def ofSimpleCycle {x : V} (p : H.Walk x x) (hp : p.IsCycle) :
    Graph.Walk.Cycle (G := Graph.ofSimpleGraph H) where
  base := x
  walk := ofSimpleWalk p
  nonempty := by
    have h3 := hp.three_le_length
    show 0 < (ofSimpleWalk p).length
    rw [ofSimpleWalk_length]
    omega
  trail := ofSimpleWalk_isTrail p hp.isTrail
  simple := by
    rw [ofSimpleWalk_tails]
    obtain ⟨_, _, hnodup⟩ := (SimpleGraph.Walk.isCycle_def p).mp hp
    refine nodup_dropLast_of_closed p.support p.support_ne_nil ?_ ?_
    · cases p with
      | nil => exact absurd SimpleGraph.Walk.Nil.nil hp.not_nil
      | cons h q => simp [SimpleGraph.Walk.getLast_support]
    · exact hnodup

/-- `Graph.ofSimpleGraph H` is connected exactly when `H` is. -/
theorem ofSimpleGraph_connected_iff' {V : Type*} (H : SimpleGraph V) :
    (Graph.ofSimpleGraph H).Connected ↔ H.Connected := by
  rw [Graph.connected_iff_toSimpleGraph]
  exact SimpleGraph.Iso.connected_iff (toSimpleGraphOfSimpleGraphIso H)

/-- An edge labelling of a simple graph `H` by `Fin m`, proper in the sense that two distinct edges
through a common vertex get distinct labels, gives a natural-valued colouring of
`Graph.ofSimpleGraph H` with the same palette, proper for the incidence relation of the shared
graph. -/
theorem properColouring_ofSimpleGraph_of_labelling (H : SimpleGraph V) {m : ℕ}
    (c : SimpleGraph.EdgeLabeling H (Fin m))
    (hc : ∀ v (e e' : H.edgeSet), v ∈ (e : Sym2 V) → v ∈ (e' : Sym2 V) → e ≠ e' → c e ≠ c e') :
    ∃ c' : Sym2 V → ℕ, (∀ e ∈ E(Graph.ofSimpleGraph H), c' e < m) ∧
      ∀ v e h, (Graph.ofSimpleGraph H).Inc e v → (Graph.ofSimpleGraph H).Inc h v → e ≠ h →
        c' e ≠ c' h := by
  classical
  refine ⟨fun e => if h : e ∈ H.edgeSet then ((c ⟨e, h⟩ : Fin m) : ℕ) else 0, ?_, ?_⟩
  · intro e he
    have he' : e ∈ H.edgeSet := he
    simp only [dite_eq_left he']
    exact (c ⟨e, he'⟩).isLt
  · intro v e h hev hhv hne heq
    obtain ⟨he, hve⟩ := (Graph.ofSimpleGraph_inc H).mp hev
    obtain ⟨hh, hvh⟩ := (Graph.ofSimpleGraph_inc H).mp hhv
    simp only [dite_eq_left he, dite_eq_left hh] at heq
    have hcol : c ⟨e, he⟩ = c ⟨h, hh⟩ := Fin.ext heq
    exact hc v ⟨e, he⟩ ⟨h, hh⟩ hve hvh (fun h' => hne (congrArg Subtype.val h')) hcol

/-- A natural-valued proper colouring of `Graph.ofSimpleGraph H` with palette `m` on `E(H)` gives a
labelling of `H` by `Fin m` that is proper in the sense of `properColouring_ofSimpleGraph_of_labelling`. -/
theorem labelling_of_properColouring_ofSimpleGraph (H : SimpleGraph V) {m : ℕ} {c : Sym2 V → ℕ}
    (hb : ∀ e ∈ E(Graph.ofSimpleGraph H), c e < m)
    (hc : ∀ v e h, (Graph.ofSimpleGraph H).Inc e v → (Graph.ofSimpleGraph H).Inc h v → e ≠ h →
      c e ≠ c h) :
    ∃ f : SimpleGraph.EdgeLabeling H (Fin m), ∀ v (e e' : H.edgeSet), v ∈ (e : Sym2 V) →
      v ∈ (e' : Sym2 V) → e ≠ e' → f e ≠ f e' := by
  refine ⟨fun x => ⟨c x.1, hb x.1 x.2⟩, ?_⟩
  intro v e e' hve hve' hne heq
  have hcol : c e.1 = c e'.1 := congrArg Fin.val heq
  exact hc v e.1 e'.1 ((Graph.ofSimpleGraph_inc H).mpr ⟨e.2, hve⟩)
    ((Graph.ofSimpleGraph_inc H).mpr ⟨e'.2, hve'⟩) (fun h' => hne (Subtype.ext h')) hcol

end Graph
