module

public import Cubic.Multigraph.Connectivity
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity

@[expose] public section

/-! # Edge `k`-connectivity of multigraphs

`Cubic.Connectivity.IsEdgeConnected G k` is the deletion form of `k`-edge-connectivity of a
multigraph `G : Graph α β`, shaped like Mathlib's `SimpleGraph.IsEdgeConnected`:
`IsEdgeReachable G k u v` says that the vertices `u v : V(G)` stay reachable after deleting any set
`F` of fewer than `k` edges, and `IsEdgeConnected G k` says this for all pairs. Parallel edges and
loops are allowed.

The cut form `Graph.EdgeConnAtLeast` is a different notion, which is kept under its old name.
For a finite edge set the two agree (`Cubic.Connectivity.isEdgeConnected_iff_edgeConnAtLeast`).
For an infinite edge set they need not agree, since `Graph.EdgeConnAtLeast` counts with `ncard`,
which is `0` on an infinite cut. The deletion form owns the name `IsEdgeConnected`. -/

namespace Cubic.Connectivity

open scoped Graph

variable {α β : Type*} {G : Graph α β}

/-- Two vertices of `G` are `k`-edge-reachable: they remain reachable after deleting any set of
fewer than `k` edges. Mirrors Mathlib's `SimpleGraph.IsEdgeReachable`. -/
def IsEdgeReachable (G : Graph α β) (k : ℕ) (u v : V(G)) : Prop :=
  ∀ ⦃F : Set β⦄, F.encard < k → (G.deleteEdges F).Reachable u v

/-- `G` is `k`-edge-connected in the deletion form: any two of its vertices are
`k`-edge-reachable. Mirrors Mathlib's `SimpleGraph.IsEdgeConnected`. -/
def IsEdgeConnected (G : Graph α β) (k : ℕ) : Prop :=
  ∀ u v : V(G), IsEdgeReachable G k u v

/-- `G` is `k`-edge-connected exactly when it stays preconnected after deleting any set of fewer
than `k` edges. -/
theorem isEdgeConnected_iff {k : ℕ} :
    IsEdgeConnected G k ↔ ∀ ⦃F : Set β⦄, F.encard < k → (G.deleteEdges F).Preconnected :=
  ⟨fun h _ hF u v => h u v hF, fun h u v _ hF => h hF u v⟩

section Basic

/-- Edge `k`-connectivity is inherited by every smaller `j`. -/
theorem IsEdgeConnected.anti {j k : ℕ} (h : IsEdgeConnected G k) (hjk : j ≤ k) :
    IsEdgeConnected G j :=
  fun u v _ hF => h u v (lt_of_lt_of_le hF (by exact_mod_cast hjk))

/-- Edge `0`-connectivity holds for every multigraph, since no set has fewer than `0` edges. -/
theorem isEdgeConnected_zero : IsEdgeConnected G 0 :=
  fun _ _ _ hF => absurd hF (by simp)

/-- Edge `1`-connectivity is preconnectedness. -/
theorem isEdgeConnected_one_iff : IsEdgeConnected G 1 ↔ G.Preconnected := by
  rw [isEdgeConnected_iff]
  constructor
  · intro h
    have h0 := h (F := ∅) (by simp)
    simpa using h0
  · intro h F hF
    have hF1 : F.encard < 1 := by simpa using hF
    have hF0 : F = ∅ := Set.encard_eq_zero.mp (Order.lt_one_iff.mp hF1)
    subst hF0
    simpa using h

end Basic

section OfSimpleGraph

private theorem deleteEdges_ofSimpleGraph_adj (H : SimpleGraph α) (F : Set (Sym2 α)) (u v : α) :
    ((Graph.ofSimpleGraph H).deleteEdges F).Adj u v ↔ H.Adj u v ∧ s(u, v) ∉ F := by
  constructor
  · rintro ⟨e, ⟨rfl, hm⟩, hF⟩
    exact ⟨by simpa using hm, hF⟩
  · rintro ⟨h1, h2⟩
    exact ⟨s(u, v), ⟨rfl, by simpa using h1⟩, h2⟩

/-- Deleting edges from `ofSimpleGraph H` gives the simple graph obtained by deleting them from
`H`; the vertex set of `ofSimpleGraph H` is the whole type. -/
private def deleteEdgesIso (H : SimpleGraph α) (F : Set (Sym2 α)) :
    ((Graph.ofSimpleGraph H).deleteEdges F).toSimpleGraph ≃g H.deleteEdges F where
  toFun a := a.1
  invFun x := ⟨x, show x ∈ (Set.univ : Set α) from Set.mem_univ x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro a b
    rw [SimpleGraph.deleteEdges_adj, Graph.toSimpleGraph_adj, deleteEdges_ofSimpleGraph_adj]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1.ne (congrArg Subtype.val h), h1, h2⟩
    · rintro ⟨_, h1, h2⟩
      exact ⟨h1, h2⟩

/-- Preconnectedness after deleting edges from `ofSimpleGraph H` is the simple-graph notion. -/
theorem ofSimpleGraph_deleteEdges_preconnected (H : SimpleGraph α) (F : Set (Sym2 α)) :
    ((Graph.ofSimpleGraph H).deleteEdges F).Preconnected ↔ (H.deleteEdges F).Preconnected :=
  SimpleGraph.Iso.preconnected_iff (deleteEdgesIso H F)

/-- The edge form on `ofSimpleGraph H` is Mathlib's `SimpleGraph.IsEdgeConnected` on `H`. -/
theorem ofSimpleGraph_isEdgeConnected (H : SimpleGraph α) (k : ℕ) :
    IsEdgeConnected (Graph.ofSimpleGraph H) k ↔ H.IsEdgeConnected k := by
  rw [isEdgeConnected_iff, SimpleGraph.isEdgeConnected_iff]
  exact forall_congr' fun F => imp_congr_right fun _ =>
    ofSimpleGraph_deleteEdges_preconnected H F

end OfSimpleGraph

section CutForm

private theorem deleteEdges_eq_inter_edgeSet (F : Set β) :
    G.deleteEdges F = G.deleteEdges (F ∩ E(G)) := by
  refine Graph.ext rfl fun e x y => ?_
  constructor
  · rintro ⟨h, hF⟩
    exact ⟨h, fun hm => hF hm.1⟩
  · rintro ⟨h, hm⟩
    exact ⟨h, fun hF => hm ⟨hF, h.edge_mem⟩⟩

variable [Finite E(G)]

/-- For finite edge sets, `k`-edge-connectivity in the deletion form is the cut form
`Graph.EdgeConnAtLeast k`. No nonemptiness hypothesis is needed: both sides hold trivially for
graphs with at most one vertex and for `k = 0`. For an infinite edge set this equivalence is not
claimed (see the module comment). -/
theorem isEdgeConnected_iff_edgeConnAtLeast (k : ℕ) :
    IsEdgeConnected G k ↔ G.EdgeConnAtLeast k := by
  rw [isEdgeConnected_iff, Graph.edgeConnAtLeast_iff_deleteEdges_preconnected]
  constructor
  · intro h F hFE hF
    have hFin : F.Finite := (Set.toFinite E(G)).subset hFE
    apply h
    rw [← hFin.cast_ncard_eq]
    exact_mod_cast hF
  · intro h F hF
    have hFin : (F ∩ E(G)).Finite := (Set.toFinite E(G)).subset Set.inter_subset_right
    rw [deleteEdges_eq_inter_edgeSet F]
    apply h _ Set.inter_subset_right
    have hle : (F ∩ E(G)).encard ≤ F.encard := Set.encard_le_encard Set.inter_subset_left
    have hlt : ((F ∩ E(G)).ncard : ℕ∞) < k := by
      rw [hFin.cast_ncard_eq]
      exact lt_of_le_of_lt hle hF
    exact_mod_cast hlt

end CutForm

end Cubic.Connectivity
