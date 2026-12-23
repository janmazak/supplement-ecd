module

public import MECD.RegularEdgeCount
public import MECD.Section8Project
public import MECD.Section8Extend
public import MECD.Section8ShortCycles
public import MECD.Section8Connectivity
public import MECD.Section8Gadget
public import MECD.Section8Seed

@[expose] public section

/-! The ecd index transfer and the graphs of large girth without an ecd (paper `thm:index-transfer`
and `thm:large-girth`). -/

namespace MECD.Section8

open Graph

variable {α β : Type*}

theorem degree_pos_of_two_connected {H : Graph α β} [H.Loopless] (hV : V(H).Finite)
    (hE : E(H).Finite) (h2 : MECD.Meredith.IsVertexConnectedAt H 2) {x : α} (hx : x ∈ V(H)) :
    0 < H.degree x := by
  have h := card_adj_ge_of_vertexConnected hV h2.isVertexConnected hx
  obtain ⟨y, e, he⟩ : {b | H.Adj x b}.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  rw [← ncard_inc_eq_degree]
  exact (Set.ncard_pos (hE.subset fun _ (hf : H.Inc _ x) => hf.edge_mem)).mpr ⟨e, he.inc_left⟩

theorem even_ncard_edges_of_regular {G : Graph α β} (hV : V(G).Finite) (hE : E(G).Finite) {k : ℕ}
    (hreg : ∀ x ∈ V(G), G.degree x = 2 * k) (hev : Even V(G).ncard) : Even E(G).ncard := by
  rw [edge_count_of_regular hV hE hreg]
  exact hev.mul_right k

/-- The calculation of degrees in the replacement does not use the parity of the gadget orders. -/
theorem Gadgets.regular_of_core {H : Graph α β} [H.Loopless] {W F : Type*}
    (R : Gadgets H W F) (hE : E(H).Finite) (r : α → ℕ) {k g : ℕ}
    (hrk : ∀ x ∈ V(H), r x < k) (hrd : ∀ x ∈ V(H), H.degree x = 2 * r x)
    (hKR : ∀ x ∈ V(H), GadgetCore (R.K x) (R.root x) (R.s x) k (r x) g) :
    ∀ p ∈ V(R.graph), R.graph.degree p = 2 * k := by
  have hKl := fun x hx => (hKR x hx).simple.toLoopless
  have hKE := fun x hx => (hKR x hx).finite_edges
  rintro ⟨x, w⟩ ⟨hx, hw⟩
  dsimp only at hx hw
  by_cases h1 : w = R.root x
  · subst h1
    have := R.degree_root hKl hE hKE hx
    have := (hKR x hx).degree_root
    have := hrd x hx
    have := hrk x hx
    omega
  · by_cases h2 : w = R.s x
    · subst h2
      rw [R.degree_s hKl hE hKE hx]
      exact (hKR x hx).degree_s
    · rw [R.degree_other hKl hE hKE hx h1 h2]
      exact (hKR x hx).degree_other w hw h1 h2

/-- Paper `thm:index-transfer`. For every marking of `H`, suitable gadgets give a simple
`2k`-regular graph `G` of even order with the stated ecd index and connectivities. Its cycles
shorter than `g` are exactly the cycles of `H` avoiding all marked edges, where the vertex `x` of `H`
becomes `(x, root x)` and the edge `e` becomes `inl e`. -/
theorem index_transfer (H : Graph α β) [H.Simple] (hV : V(H).Finite) (hE : E(H).Finite)
    (h2 : MECD.Meredith.IsVertexConnectedAt H 2) (h4 : ∀ x ∈ V(H), 4 ∣ H.degree x)
    (mark : α → β) (hmark : ∀ x ∈ V(H), H.Inc (mark x) x) {k g d : ℕ} (hg : 3 ≤ g)
    (hmax : ∀ x ∈ V(H), H.degree x ≤ d) (hatt : ∃ x ∈ V(H), H.degree x = d) (hk : d < 2 * k) :
    ∃ (W F : Type) (R : Gadgets H W F), R.mark = mark ∧
      R.graph.Simple ∧ V(R.graph).Finite ∧ E(R.graph).Finite ∧
      (∀ p ∈ V(R.graph), R.graph.degree p = 2 * k) ∧ Even V(R.graph).ncard ∧
      R.graph.ecdIndex = max ((k + 1 : ℕ) : ℕ∞) H.ecdIndex ∧
      (∀ q, k + 1 ≤ q → H.HasKECD q → R.graph.HasKECD q) ∧
      MECD.Meredith.IsVertexConnectedAt R.graph 2 ∧
      ¬ MECD.Meredith.IsVertexConnectedAt R.graph 3 ∧
      (∀ l, IsEdgeConnectivity H l → IsEdgeConnectivity R.graph (min l (2 * k - d + 2))) ∧
      (∀ C : Graph.Walk.Cycle (G := R.graph), C.walk.length < g →
        ∃ D : Graph.Walk.Cycle (G := H), (∀ e ∈ D.walk.edges, ¬ ∃ x ∈ V(H), mark x = e) ∧
          C.walk.edges = D.walk.edges.map Sum.inl ∧
          C.walk.vertices = D.walk.vertices.map fun x => (x, R.root x)) ∧
      (∀ D : Graph.Walk.Cycle (G := H), (∀ e ∈ D.walk.edges, ¬ ∃ x ∈ V(H), mark x = e) →
        ∃ C : Graph.Walk.Cycle (G := R.graph), C.walk.edges = D.walk.edges.map Sum.inl ∧
          C.walk.vertices = D.walk.vertices.map fun x => (x, R.root x)) := by
  classical
  have hmin : ∀ x ∈ V(H), 2 ≤ H.degree x := fun x hx => by
    obtain ⟨c, hc⟩ := h4 x hx
    have := degree_pos_of_two_connected hV hE h2 hx
    omega
  let r : α → ℕ := fun x => H.degree x / 2
  have hrd : ∀ x ∈ V(H), H.degree x = 2 * r x := fun x hx => by
    obtain ⟨c, hc⟩ := h4 x hx
    simp only [r]; omega
  have hr2 : ∀ x ∈ V(H), 2 ≤ r x := fun x hx => by
    obtain ⟨c, hc⟩ := h4 x hx
    have := hmin x hx
    simp only [r]; omega
  have hre : ∀ x ∈ V(H), Even (r x) := fun x hx => by
    obtain ⟨c, hc⟩ := h4 x hx
    exact ⟨c, by simp only [r]; omega⟩
  have hrk : ∀ x ∈ V(H), r x < k := fun x hx => by
    have := hmax x hx
    have := hrd x hx
    omega
  let n := 2 * gadgetOrder k g
  have hn : gadgetOrder k g ≤ n := by simp only [n]; omega
  have hex : ∀ x : α, ∃ (K : SimpleGraph (Fin n)) (root s : Fin n), x ∈ V(H) →
      TransferGadget (ofSimpleGraph K) root s k (r x) g := by
    intro x
    by_cases hx : x ∈ V(H)
    · obtain ⟨K, a, b, h⟩ :=
        exists_transferGadget (hr2 x hx) (hrk x hx) (hre x hx) hg hn ⟨gadgetOrder k g, by simp only [n]; omega⟩
      exact ⟨K, a, b, fun _ => h⟩
    · have hpos : 0 < n := by simp only [n, gadgetOrder]; omega
      exact ⟨⊥, ⟨0, hpos⟩, ⟨0, hpos⟩, fun h => absurd h hx⟩
  choose K root s hK using hex
  let R : Gadgets H (Fin n) (Sym2 (Fin n)) :=
    { mark := mark, mark_inc := hmark, K := fun x => ofSimpleGraph (K x), root := root, s := s
      root_mem := fun x hx => (hK x hx).root_mem
      s_mem := fun x hx => (hK x hx).s_mem
      root_ne_s := fun x hx => (hK x hx).root_ne_s }
  have hKR : ∀ x ∈ V(H), TransferGadget (R.K x) (R.root x) (R.s x) k (r x) g := hK
  have hKs : ∀ x ∈ V(H), (R.K x).Simple := fun x hx => (hKR x hx).simple
  have hKl : ∀ x ∈ V(H), (R.K x).Loopless := fun x hx => (hKs x hx).toLoopless
  have hKV := fun x hx => (hKR x hx).finite_vertices
  have hKE := fun x hx => (hKR x hx).finite_edges
  have hKev := fun x hx => (hKR x hx).even_order
  have hreg := R.regular_of_core hE r hrk hrd (fun x hx => (hKR x hx).toGadgetCore)
  have hgev : ∀ x ∈ V(H), Even E(R.K x).ncard := fun x hx =>
    R.even_gadget_edges hV hE hKE hKV hreg hx (h4 x hx) (hKev x hx)
  obtain ⟨x₀, hx₀, hdx₀⟩ := hatt
  have hx₀4 : 4 ≤ H.degree x₀ := by
    have := hrd x₀ hx₀
    have := hr2 x₀ hx₀
    omega
  have hext : ∀ q, k + 1 ≤ q → H.HasKECD q → R.graph.HasKECD q := fun q hq h =>
    R.extend hV hE hKl hKE r (fun x hx => (hrk x hx).le) hrd (fun x hx => (hKR x hx).colouring) hq h
  have hgirth := fun x hx => (hKR x hx).girth
  have hfar := fun x hx => (hKR x hx).far
  obtain ⟨y₀, hy₀, hne⟩ : ∃ y ∈ V(H), y ≠ x₀ := by
    have := h2.1
    exact Set.exists_ne_of_one_lt_ncard (by omega) x₀
  exact ⟨Fin n, Sym2 (Fin n), R, rfl, R.graph_simple hKs, R.graph_finite_vertices hV hKV,
    R.graph_finite_edges hV hE hKE, hreg, R.even_ncard_vertexSet hV hKV hKev,
    index_from_palette_transfer
      (fun q hq => R.palette hV hE hKl hKE hKV hreg hx₀ hx₀4 (hKev x₀ hx₀) hq)
      (fun q hq => R.project hV hE hKl hKE hgev hq) hext,
    hext,
    R.isVertexConnectedAt_two hV h2 hKV (fun x hx => (hKR x hx).connected)
      (fun x hx => (hKR x hx).connected_delete),
    R.not_isVertexConnectedAt_three hKV hx₀ hy₀ hne.symm (hKR x₀ hx₀).three_le,
    fun l hl => R.isEdgeConnectivity hV hE r hrk hr2 hrd (fun x hx => (hKR x hx).toGadgetCore)
      hreg hmax ⟨x₀, hx₀, hdx₀⟩ hl,
    fun C hC => R.short_cycle_of_graph hKl hgirth hfar C hC, fun D hD => R.cycle_of_unmarked D hD⟩

/-- Paper `thm:large-girth`. -/
theorem large_girth {d g : ℕ} (hd : Even d) (hd6 : 6 ≤ d) (hg : 3 ≤ g) :
    ∃ (α β : Type) (G : Graph α β), G.Simple ∧ V(G).Finite ∧ E(G).Finite ∧
      (∀ x ∈ V(G), G.degree x = d) ∧ G.GirthAtLeast g ∧
      MECD.Meredith.IsVertexConnectedAt G 2 ∧ ¬ MECD.Meredith.IsVertexConnectedAt G 3 ∧
      IsEdgeConnectivity G 4 ∧ Even E(G).ncard ∧ ¬ Nonempty (EvenCycleDecomposition G) := by
  obtain ⟨α, β, H, mark, hs, hV, hE, hdeg, hmark, h2, h4, hno, hshort⟩ := exists_marked_seed g
  obtain ⟨k, rfl⟩ := hd
  have hne : V(H).Nonempty := Set.nonempty_of_ncard_ne_zero (by have := h2.1; omega)
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨W, F, R, -, hGs, hGV, hGE, hreg, hev, hidx, -, hc2, hc3, hl, hcyc, -⟩ :=
    index_transfer H hV hE h2 (fun x hx => by rw [hdeg x hx]) mark hmark (k := k) (d := 4) hg
      (fun x hx => (hdeg x hx).le) ⟨x₀, hx₀, hdeg x₀ hx₀⟩ (by omega)
  have _ : R.graph.Simple := hGs
  refine ⟨α × W, _, R.graph, hGs, hGV, hGE, fun p hp => by rw [hreg p hp]; omega, ?_, hc2, hc3, ?_,
    ?_, ?_⟩
  · intro C
    by_contra hlt
    obtain ⟨D, hD, hed, -⟩ := hcyc C (by omega)
    have h1 := hshort D hD
    have : C.walk.length = D.walk.length := by
      rw [C.walk.length_eq_edges_length, D.walk.length_eq_edges_length, hed, List.length_map]
    omega
  · have := hl 4 h4
    rwa [min_eq_left (by omega)] at this
  · exact even_ncard_edges_of_regular hGV hGE hreg hev
  · rintro ⟨D⟩
    have hG : R.graph.HasKECD D.count := ⟨D, id, fun i j hij h => absurd h hij⟩
    have h1 := ecdIndex_le_of_hasKECD hG
    have h2 : H.ecdIndex = ⊤ := by
      unfold Graph.ecdIndex
      rw [iInf₂_eq_top]
      intro q hq
      exact absurd ⟨hq.choose⟩ hno
    rw [hidx, h2] at h1
    simp at h1

end MECD.Section8
