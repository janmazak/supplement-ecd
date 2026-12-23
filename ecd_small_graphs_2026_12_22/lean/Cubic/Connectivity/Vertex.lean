module

public import Cubic.Connectivity.Edge
public import Cubic.Multigraph.PairDeletionCriterion
public import Cubic.Simple.VertexConnectivity

@[expose] public section

/-! # Vertex `k`-connectivity of multigraphs

`Cubic.Connectivity.IsVertexConnected G k` is the deletion form of `k`-vertex-connectivity of a
multigraph `G : Graph α β`: `G` has more than `k` vertices, and deleting any set of fewer than `k`
vertices leaves a connected multigraph. Parallel edges and loops are not forbidden.

The vertex form on `Graph.ofSimpleGraph H` is the simple-graph notion
`Cubic.Simple.IsVertexConnected` on `H` (`Cubic.Connectivity.ofSimpleGraph_isVertexConnected`).
Vertex 2-connectivity is `Graph.IsTwoConnected` together with the vertex count `2 < |V(G)|`
(`Cubic.Connectivity.isVertexConnected_two_iff`); the count is needed, since `Graph.IsTwoConnected`
holds for `K_1` and `K_2`. -/

namespace Cubic.Connectivity

open scoped Graph

variable {α β : Type*} {G H : Graph α β}

/-- `G` is `k`-vertex-connected in the deletion form: `G` has more than `k` vertices, and deleting
any set of fewer than `k` vertices of `G` leaves a connected multigraph. For an infinite vertex set
the first conjunct holds for every `k`, and the second is still a real condition. -/
def IsVertexConnected (G : Graph α β) (k : ℕ) : Prop :=
  (k : ℕ∞) < V(G).encard ∧ ∀ S ⊆ V(G), S.encard < k → (G.deleteVerts S).Connected

section Basic

/-- Vertex `k`-connectivity is inherited by every smaller `j`. -/
theorem IsVertexConnected.anti {j k : ℕ} (h : IsVertexConnected G k) (hjk : j ≤ k) :
    IsVertexConnected G j := by
  unfold IsVertexConnected at h ⊢
  exact ⟨lt_of_le_of_lt (by exact_mod_cast hjk) h.1,
    fun S hS hSj => h.2 S hS (lt_of_lt_of_le hSj (by exact_mod_cast hjk))⟩

/-- Vertex `1`-connectivity is connectedness together with at least two vertices. -/
theorem isVertexConnected_one_iff :
    IsVertexConnected G 1 ↔ (1 : ℕ∞) < V(G).encard ∧ G.Connected := by
  constructor
  · intro h
    unfold IsVertexConnected at h
    obtain ⟨h1, hS⟩ := h
    refine ⟨by simpa using h1, ?_⟩
    have h0 := hS ∅ (Set.empty_subset _) (by simp)
    simpa using h0
  · rintro ⟨h1, hc⟩
    unfold IsVertexConnected
    refine ⟨by simpa using h1, fun S hS hSlt => ?_⟩
    have hS1 : S.encard < 1 := by simpa using hSlt
    have hS0 : S = ∅ := Set.encard_eq_zero.mp (Order.lt_one_iff.mp hS1)
    subst hS0
    simpa using hc

end Basic

section OfSimpleGraph

private theorem vertexSet_ofSimpleGraph' (H : SimpleGraph α) :
    V(Graph.ofSimpleGraph H) = Set.univ :=
  rfl

/-- Deleting vertices `S` from `ofSimpleGraph H` gives the subgraph of `H` induced by `Sᶜ`. -/
private def deleteVertsIso (H : SimpleGraph α) (S : Set α) :
    ((Graph.ofSimpleGraph H).deleteVerts S).toSimpleGraph ≃g H.induce Sᶜ where
  toFun a := ⟨a.1, (Set.mem_compl_iff S a.1).mpr
    ((Graph.mem_vertexSet_deleteVerts_iff S a.1).mp a.2).2⟩
  invFun x := ⟨x.1, (Graph.mem_vertexSet_deleteVerts_iff S x.1).mpr
    ⟨show x.1 ∈ (Set.univ : Set α) from Set.mem_univ _, (Set.mem_compl_iff S x.1).mp x.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro a b
    have ha := ((Graph.mem_vertexSet_deleteVerts_iff S a.1).mp a.2).2
    have hb := ((Graph.mem_vertexSet_deleteVerts_iff S b.1).mp b.2).2
    rw [SimpleGraph.induce_adj, Graph.toSimpleGraph_adj, Graph.deleteVerts_adj,
      Graph.ofSimpleGraph_adj_iff]
    constructor
    · intro h
      exact ⟨fun e => h.ne
        (congrArg (fun z : V((Graph.ofSimpleGraph H).deleteVerts S) => (z : α)) e), h, ha, hb⟩
    · rintro ⟨_, h, _, _⟩
      exact h

/-- Connectedness after deleting vertices from `ofSimpleGraph H` is the induced-subgraph notion. -/
theorem ofSimpleGraph_deleteVerts_connected (H : SimpleGraph α) (S : Set α) :
    ((Graph.ofSimpleGraph H).deleteVerts S).Connected ↔ (H.induce Sᶜ).Connected :=
  SimpleGraph.Iso.connected_iff (deleteVertsIso H S)

/-- The vertex form on `ofSimpleGraph H` is the simple-graph notion on `H`. -/
theorem ofSimpleGraph_isVertexConnected (H : SimpleGraph α) (k : ℕ) :
    IsVertexConnected (Graph.ofSimpleGraph H) k ↔ Cubic.Simple.IsVertexConnected H k := by
  unfold IsVertexConnected Cubic.Simple.IsVertexConnected
  simp only [vertexSet_ofSimpleGraph', Set.encard_univ, Set.subset_univ, true_implies]
  exact and_congr Iff.rfl
    (forall_congr' fun S => imp_congr_right fun _ => ofSimpleGraph_deleteVerts_connected H S)

end OfSimpleGraph

section TwoConnected

/-- Lift a walk of `G` avoiding `S` to a reachability statement in `G.deleteVerts S`. -/
private theorem reachable_deleteVerts_of_walk (S : Set α) {a b : V(G)}
    (p : G.toSimpleGraph.Walk a b) :
    (∀ z ∈ p.support, (z : α) ∉ S) →
      ∀ (ha : (a : α) ∈ V(G.deleteVerts S)) (hb : (b : α) ∈ V(G.deleteVerts S)),
        (G.deleteVerts S).toSimpleGraph.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction p with
  | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
  | @cons u v w h p ih =>
    intro hS ha hb
    have hv : (v : α) ∈ V(G.deleteVerts S) :=
      (Graph.mem_vertexSet_deleteVerts_iff S v).mpr ⟨v.2, hS v (by simp)⟩
    have hadj : (G.deleteVerts S).toSimpleGraph.Adj ⟨u, ha⟩ ⟨v, hv⟩ := by
      obtain ⟨e, he⟩ := h.2
      refine ⟨fun heq => h.1 (Subtype.ext (congrArg (fun z : V(G.deleteVerts S) => (z : α)) heq)),
        e, ?_⟩
      exact (Graph.deleteVerts_isLink G S).mpr ⟨he, hS u (by simp), hS v (by simp)⟩
    exact hadj.reachable.trans (ih (fun z hz => hS z (by simp [hz])) hv hb)

/-- Vertex 2-connectivity in the deletion form: the vertex count and `Graph.IsTwoConnected`. -/
theorem isVertexConnected_two_iff :
    IsVertexConnected G 2 ↔ (2 : ℕ∞) < V(G).encard ∧ G.IsTwoConnected := by
  constructor
  · intro h
    unfold IsVertexConnected at h
    obtain ⟨h2, hS⟩ := h
    refine ⟨by simpa using h2, ?_⟩
    unfold Graph.IsTwoConnected
    refine ⟨?_, fun v x y hvx hvy => ?_⟩
    · have h0 := hS ∅ (Set.empty_subset _) (by simp)
      simpa using h0
    · have hsub : ({(v : α)} : Set α) ⊆ V(G) := Set.singleton_subset_iff.mpr v.2
      have hK := hS {(v : α)} hsub (by rw [Set.encard_singleton]; simp)
      have hxK : (x : α) ∈ V(G.deleteVerts {(v : α)}) :=
        (Graph.mem_vertexSet_deleteVerts_iff _ _).mpr
          ⟨x.2, fun hx => hvx (Subtype.ext (Set.mem_singleton_iff.mp hx).symm)⟩
      have hyK : (y : α) ∈ V(G.deleteVerts {(v : α)}) :=
        (Graph.mem_vertexSet_deleteVerts_iff _ _).mpr
          ⟨y.2, fun hy => hvy (Subtype.ext (Set.mem_singleton_iff.mp hy).symm)⟩
      obtain ⟨q⟩ := SimpleGraph.Connected.preconnected hK ⟨x, hxK⟩ ⟨y, hyK⟩
      let f : (G.deleteVerts {(v : α)}).toSimpleGraph →g G.toSimpleGraph :=
        { toFun := fun u => ⟨u.1, ((Graph.mem_vertexSet_deleteVerts_iff _ _).mp u.2).1⟩
          map_rel' := by
            intro a b hab
            obtain ⟨hne, e, he⟩ := hab
            have he' := (Graph.deleteVerts_isLink G _).mp he
            refine ⟨fun heq => hne (Subtype.ext (congrArg (fun z : V(G) => (z : α)) heq)),
              e, he'.1⟩ }
      refine ⟨q.map f, ?_⟩
      rw [SimpleGraph.Walk.support_map, List.mem_map]
      rintro ⟨z, _, hzv⟩
      have hzv' : (z : α) = v := congrArg Subtype.val hzv
      exact ((Graph.mem_vertexSet_deleteVerts_iff _ _).mp z.2).2 (Set.mem_singleton_iff.mpr hzv')
  · rintro ⟨h2, hconn, hwalk⟩
    unfold IsVertexConnected
    refine ⟨by simpa using h2, fun S hS hSsmall => ?_⟩
    rcases Set.encard_le_one_iff_eq.mp (Order.le_of_lt_succ hSsmall) with rfl | ⟨w, rfl⟩
    · rw [Graph.deleteVerts_empty]
      exact hconn
    · have hwV : w ∈ V(G) := hS (Set.mem_singleton w)
      have hne : ∃ x : α, x ∈ V(G) ∧ x ≠ w := by
        by_contra! hcon
        have hsub : V(G) ⊆ {w} := fun x hx => hcon x hx
        have h1 := Set.encard_le_encard hsub
        rw [Set.encard_singleton] at h1
        exact absurd (lt_of_lt_of_le h2 h1) (by simp)
      obtain ⟨x, hxV, hxw⟩ := hne
      show SimpleGraph.Connected (G.deleteVerts {w}).toSimpleGraph
      rw [SimpleGraph.connected_iff]
      refine ⟨fun a b => ?_, ⟨⟨x, (Graph.mem_vertexSet_deleteVerts_iff _ _).mpr
        ⟨hxV, fun h => hxw (Set.mem_singleton_iff.mp h)⟩⟩⟩⟩
      have ha := (Graph.mem_vertexSet_deleteVerts_iff _ _).mp a.2
      have hb := (Graph.mem_vertexSet_deleteVerts_iff _ _).mp b.2
      obtain ⟨p, hp⟩ := hwalk ⟨w, hwV⟩ ⟨a.1, ha.1⟩ ⟨b.1, hb.1⟩
        (fun heq => ha.2 (Set.mem_singleton_iff.mpr (congrArg Subtype.val heq).symm))
        (fun heq => hb.2 (Set.mem_singleton_iff.mpr (congrArg Subtype.val heq).symm))
      have hsupp : ∀ z ∈ p.support, (z : α) ∉ ({w} : Set α) := by
        intro z hz hzw
        have hz' : z = ⟨w, hwV⟩ := Subtype.ext (Set.mem_singleton_iff.mp hzw)
        exact hp (by rw [hz'] at hz; exact hz)
      exact reachable_deleteVerts_of_walk {w} p hsupp a.2 b.2

end TwoConnected

end Cubic.Connectivity
