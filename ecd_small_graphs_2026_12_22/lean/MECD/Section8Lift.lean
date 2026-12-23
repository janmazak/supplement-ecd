module

public import MECD.Section8Defs
public import Cubic.Multigraph.TransportWalk

@[expose] public section

/-! A gadget can be placed in a larger ambient type. An embedding onto the actual vertices
and edges suffices to lift walks, even if the two ambient types have different cardinalities. -/

namespace MECD.Section8

open Graph

variable {α β γ δ : Type*} {G : Graph α β} {H : Graph γ δ}
  (f : Graph.Embedding G H)
  (hv : ∀ x ∈ V(H), ∃ y ∈ V(G), f.vertexMap y = x)
  (he : ∀ e ∈ E(H), ∃ a, f.edgeMap a = e)

include hv he

private theorem lift_walk {u v : γ} (q : H.Walk u v) {x y : α}
    (hx : f.vertexMap x = u) (hy : f.vertexMap y = v) :
    ∃ p : G.Walk x y, q.edges = p.edges.map f.edgeMap ∧
      q.tails = p.tails.map f.vertexMap ∧ q.length = p.length := by
  induction q generalizing x y with
  | nil =>
    obtain rfl := f.vertexMap_injective (hx.trans hy.symm)
    exact ⟨.nil _, rfl, rfl, rfl⟩
  | @cons u w v e l q ih =>
    obtain ⟨z, -, hz⟩ := hv _ l.right_mem
    obtain ⟨a, ha⟩ := he _ l.edge_mem
    have l' : G.IsLink a x z := (f.isLink_iff a x z).mpr (by rwa [hx, hz, ha])
    obtain ⟨p, hed, hta, hlen⟩ := ih hz hy
    refine ⟨.cons a l' p, ?_, ?_, ?_⟩
    · simp only [Walk.edges, List.map_cons, ha, hed]
    · simp only [Walk.tails, List.map_cons, hx, hta]
    · simp only [Walk.length, hlen]

/-- Every cycle of the copy lifts to an elementary cycle of the same length. -/
theorem lift_girth {g : ℕ} (hg : G.GirthAtLeast g) : H.GirthAtLeast g := by
  intro C
  obtain ⟨x, -, hx⟩ := hv _ (C.vertexSupport_subset_vertexSet C.base_mem_vertexSupport)
  obtain ⟨p, hed, hta, hlen⟩ := lift_walk f hv he C.walk hx hx
  have hn := C.nonempty
  have ht := C.trail
  have hs := C.simple
  rw [hlen] at hn ⊢
  rw [Walk.IsTrail, hed] at ht
  rw [hta] at hs
  exact hg ⟨⟨x, p, hn, List.Nodup.of_map _ ht⟩, List.Nodup.of_map _ hs⟩

/-- The copy introduces no shorter walk between the two ports. -/
theorem lift_far {x y : α} {g : ℕ} (h : ∀ p : G.Walk x y, g ≤ p.length + 1) :
    ∀ q : H.Walk (f.vertexMap x) (f.vertexMap y), g ≤ q.length + 1 := by
  intro q
  obtain ⟨p, -, -, hlen⟩ := lift_walk f hv he q (x := x) (y := y) rfl rfl
  rw [hlen]
  exact h p

end MECD.Section8
