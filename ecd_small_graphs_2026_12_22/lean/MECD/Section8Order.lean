module

public import MECD.Section8Main
public import MECD.Section8Growth
public import MECD.Section8Transport

@[expose] public section

/-! Order and girth (Remark 54). Vary the size of one gadget in the marked quartic seed.
The obstruction only uses contraction, so the gadgets need not all have even order. -/

namespace MECD.Section8

open Graph

/-- All excess vertices go in the gadget at `x₀`. Even for an odd total order,
the degree sum in each individual gadget must give an even number of edges. -/
private theorem assign_orders {α : Type*} (T : Finset α) {x₀ : α} (hx₀ : x₀ ∈ T)
    {k g n : ℕ} (hn : T.card * gadgetOrder k g ≤ n) (hev : Even (n * k)) :
    ∃ size : α → ℕ, (∀ x, gadgetOrder k g ≤ size x) ∧
      (∀ x, Even (size x * k)) ∧ ∑ x ∈ T, size x = n := by
  classical
  let N := gadgetOrder k g
  let extra := n - T.card * N
  have hN : Even N := Nat.even_iff.mpr (by unfold N gadgetOrder; omega)
  refine ⟨fun x => N + if x = x₀ then extra else 0, fun x => Nat.le_add_right _ _, ?_, ?_⟩
  · intro x
    rw [add_mul]
    apply (hN.mul_right k).add
    split
    · rw [show extra * k = n * k - T.card * N * k by rw [← Nat.sub_mul]]
      exact (Nat.even_sub (Nat.mul_le_mul_right k hn)).mpr
        (iff_of_true hev ((hN.mul_left T.card).mul_right k))
    · simp
  · rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_ite_eq',
      ite_eq_left hx₀]
    exact Nat.add_sub_of_le hn

private theorem realise_orders {k g n : ℕ} (hk : 3 ≤ k) (hg : 3 ≤ g)
    (hn : orderThreshold k g ≤ n) (hev : Even (n * k)) :
    ∃ (α β : Type) (G : Graph α β), G.Simple ∧ V(G).Finite ∧ E(G).Finite ∧ V(G).ncard = n ∧
      (∀ x ∈ V(G), G.degree x = 2 * k) ∧ G.GirthAtLeast g ∧
      MECD.Meredith.IsVertexConnectedAt G 2 ∧ ¬ MECD.Meredith.IsVertexConnectedAt G 3 ∧
      IsEdgeConnectivity G 4 ∧ Even E(G).ncard ∧ ¬ Nonempty (EvenCycleDecomposition G) := by
  classical
  obtain ⟨α, β, H, mark, hs, hV, hE, hcard, hdeg, hmark, h2, h4, hno, hblue⟩ :=
    exists_marked_seed_of_order (g - 1) (by omega)
  obtain ⟨x₀, hx₀⟩ : V(H).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨y₀, hy₀, hne⟩ := Set.exists_ne_of_one_lt_ncard
    (s := V(H)) (by omega) x₀
  have hsize : hV.toFinset.card * gadgetOrder k g ≤ n := by
    rw [← Set.ncard_eq_toFinset_card _ hV, show V(H).ncard = 4 * g - 3 by omega]
    exact hn
  obtain ⟨size, hmin, hpar, hsum⟩ := assign_orders _ (hV.mem_toFinset.mpr hx₀) hsize hev
  have hcore : ∀ t, gadgetOrder k g ≤ t →
      ∃ (K : Graph ℕ (Sym2 ℕ)) (a b : ℕ), GadgetCore K a b k 2 g ∧ V(K).ncard = t := by
    intro t ht
    obtain ⟨K, a, b, h, -⟩ := exists_gadget_core (r := 2) le_rfl hk (by decide) hg ht
    exact gadgetCore_on_nat h
  choose K root s hK hord using fun x => hcore (size x) (hmin x)
  let R : Gadgets H ℕ (Sym2 ℕ) :=
    { mark := mark, mark_inc := hmark, K := K, root := root, s := s
      root_mem := fun x _ => (hK x).root_mem
      s_mem := fun x _ => (hK x).s_mem
      root_ne_s := fun x _ => (hK x).root_ne_s }
  have hKR : ∀ x ∈ V(H), GadgetCore (R.K x) (R.root x) (R.s x) k 2 g := fun x _ => hK x
  have hKs := fun x hx => (hKR x hx).simple
  have hKl := fun x hx => (hKs x hx).toLoopless
  have hKV := fun x hx => (hKR x hx).finite_vertices
  have hKE := fun x hx => (hKR x hx).finite_edges
  have hGV := R.graph_finite_vertices hV hKV
  have hGE := R.graph_finite_edges hV hE hKE
  have hreg := R.regular_of_core hE (fun _ => 2) (fun _ _ => hk) hdeg hKR
  have horder : V(R.graph).ncard = n := by
    rw [R.ncard_vertexSet hV hKV]
    exact (Finset.sum_congr rfl fun x _ => hord x).trans hsum
  have hgev : ∀ x ∈ V(H), Even E(R.K x).ncard := fun x hx =>
    R.even_gadget_edges_of_even_product hV hE hKE hKV hreg hx (by rw [hdeg x hx])
      (by change Even (V(K x).ncard * k); rw [hord x]; exact hpar x)
  have := R.graph_simple hKs
  refine ⟨_, _, R.graph, this, hGV, hGE, horder, hreg, ?_,
    R.isVertexConnectedAt_two hV h2 hKV (fun x hx => (hKR x hx).connected)
      (fun x hx => (hKR x hx).connected_delete),
    R.not_isVertexConnectedAt_three hKV hx₀ hy₀ hne.symm (hKR x₀ hx₀).three_le, ?_, ?_, ?_⟩
  · intro C
    by_contra hlt
    obtain ⟨D, hD, hed, -⟩ := R.short_cycle_of_graph hKl
      (fun x hx => (hKR x hx).girth) (fun x hx => (hKR x hx).far) C (by omega)
    have hlen : C.walk.length = D.walk.length := by
      rw [C.walk.length_eq_edges_length, D.walk.length_eq_edges_length, hed, List.length_map]
    have := hblue D hD
    omega
  · have hc := R.isEdgeConnectivity hV hE (fun _ => 2) (fun _ _ => hk) (fun _ _ => le_rfl)
      hdeg hKR hreg (fun x hx => (hdeg x hx).le) ⟨x₀, hx₀, hdeg x₀ hx₀⟩ h4
    rwa [min_eq_left (by omega)] at hc
  · rwa [edge_count_of_regular hGV hGE hreg, horder]
  · rintro ⟨D⟩
    have hq : R.graph.HasKECD D.count := hasKECD_count D
    exact hno ⟨(R.project hV hE hKl hKE hgev hq).choose⟩

/-- Remark 54. Every admissible order at or above the paper's threshold is attained,
including odd orders when the degree is a multiple of four. -/
theorem large_girth_of_order {d g n : ℕ} (hd : Even d) (hd6 : 6 ≤ d) (hg : 3 ≤ g)
    (hn : orderThreshold (d / 2) g ≤ n) (hadm : 4 ∣ d * n) :
    ∃ (α β : Type) (G : Graph α β), G.Simple ∧ V(G).Finite ∧ E(G).Finite ∧ V(G).ncard = n ∧
      (∀ x ∈ V(G), G.degree x = d) ∧ G.GirthAtLeast g ∧
      MECD.Meredith.IsVertexConnectedAt G 2 ∧ ¬ MECD.Meredith.IsVertexConnectedAt G 3 ∧
      IsEdgeConnectivity G 4 ∧ Even E(G).ncard ∧ ¬ Nonempty (EvenCycleDecomposition G) := by
  let k := d / 2
  have hd' : d = 2 * k := by
    rw [Nat.even_iff] at hd
    unfold k
    omega
  have hk : 3 ≤ k := by omega
  have hev : Even (n * k) := by
    obtain ⟨t, ht⟩ := hadm
    rw [show d * n = 2 * (n * k) by rw [hd']; ac_rfl] at ht
    exact ⟨t, by omega⟩
  rw [hd']
  exact realise_orders hk hg hn hev

/-- At fixed even degree, take the base-`32 * (d / 2)` logarithm of the prescribed
order as the girth lower bound. -/
theorem large_girth_log_order {d n : ℕ} (hd : Even d) (hd6 : 6 ≤ d)
    (hn : growthBase (d / 2) ^ 3 ≤ n) (hadm : 4 ∣ d * n) :
    ∃ (α β : Type) (G : Graph α β), G.Simple ∧ V(G).Finite ∧ E(G).Finite ∧ V(G).ncard = n ∧
      (∀ x ∈ V(G), G.degree x = d) ∧ G.GirthAtLeast (Nat.log (growthBase (d / 2)) n) ∧
      MECD.Meredith.IsVertexConnectedAt G 2 ∧ ¬ MECD.Meredith.IsVertexConnectedAt G 3 ∧
      IsEdgeConnectivity G 4 ∧ Even E(G).ncard ∧ ¬ Nonempty (EvenCycleDecomposition G) := by
  obtain ⟨hg, hbound⟩ := orderThreshold_log_le (by omega) hn
  exact large_girth_of_order hd hd6 hg hbound hadm

end MECD.Section8
