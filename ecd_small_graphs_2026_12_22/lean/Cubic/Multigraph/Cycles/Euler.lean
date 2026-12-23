module

public import Cubic.Multigraph.Connectivity
public import Cubic.Multigraph.Cycles.Veblen

@[expose] public section

/-!
# Euler circuits in connected loopless multigraphs

A finite connected loopless multigraph with an even degree at every vertex and at least one edge
has a circuit that traverses every edge exactly once (`Graph.exists_eulerCircuit`). Parallel edges
and digons are allowed.

Caution: an Euler circuit is a single closed trail, not a decomposition into even cycles. Its
length is the number of edges, which need not be even.
-/

namespace Graph

open scoped Classical

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- A bounded nonempty set of natural numbers has a largest element, and it bounds the set. -/
theorem exists_max_of_bounded {P : ℕ → Prop} {m n : ℕ} (hm : P m) (hmn : m ≤ n)
    (hb : ∀ k, P k → k ≤ n) : ∃ N, P N ∧ ∀ k, P k → k ≤ N := by
  classical
  exact ⟨Nat.findGreatest P n, Nat.findGreatest_spec hmn hm,
    fun k hk => Nat.le_findGreatest (hb k hk) hk⟩

namespace Walk


/-- A closed walk meets every vertex an even number of times through its edge identities. -/
private theorem countP_incident_closed_even (hnl : ∀ {e : β} {x z : α}, G.IsLink e x z → x ≠ z)
    {b : α} (p : G.Walk b b) (v : α) :
    p.edges.countP (fun e => decide (G.Inc e v)) % 2 = 0 := by
  have h := Graph.countP_incident_add_ends hnl p v
  split_ifs at h <;> omega

/-- An edge traversed by a walk, incident with `a`, makes `a` a vertex of the walk. -/
theorem mem_vertices_of_inc_mem_edges {x y : α} (p : G.Walk x y) {e : β} {a : α}
    (he : e ∈ p.edges) (ha : G.Inc e a) : a ∈ p.vertices := by
  induction p with
  | nil u => simp [Graph.Walk.edges] at he
  | @cons s t r f h q ih =>
    simp only [Graph.Walk.edges, List.mem_cons] at he
    rcases he with rfl | he
    · rcases ha.eq_or_eq_of_isLink h with rfl | rfl
      · simp [Graph.Walk.vertices]
      · simp [Graph.Walk.vertices]
    · simp only [Graph.Walk.vertices, List.mem_cons]
      exact Or.inr (ih he)

end Walk

/-- Removing the edges of a trail `p` from a finite set `S` containing them subtracts exactly
the trail's incidences at each vertex. -/
theorem incCount_sdiff_add_trail {G : Graph α β} {x y : α} (p : G.Walk x y) (ht : p.IsTrail)
    (S : Finset β) (hsub : ∀ e ∈ p.edges, e ∈ S) (z : α) :
    incCount G (S.filter (fun e => e ∉ p.edges)) z +
      p.edges.countP (fun e => decide (G.Inc e z)) = incCount G S z := by
  unfold incCount
  rw [← Finset.card_filter_add_card_filter_not (s := S.filter (fun e => G.Inc e z))
    (fun e => e ∈ p.edges)]
  have h1 : (S.filter (fun e => G.Inc e z)).filter (fun e => e ∈ p.edges) =
      p.edges.toFinset.filter (fun e => G.Inc e z) := by
    ext e
    simp only [Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨⟨_, hI⟩, hC⟩
      exact ⟨hC, hI⟩
    · rintro ⟨hC, hI⟩
      exact ⟨⟨hsub e hC, hI⟩, hC⟩
  have h2 : (S.filter (fun e => G.Inc e z)).filter (fun e => ¬ (e ∈ p.edges)) =
      (S.filter (fun e => e ∉ p.edges)).filter (fun e => G.Inc e z) := by
    ext e
    simp only [Finset.mem_filter]
    tauto
  rw [h1, h2, card_toFinset_filter_eq_countP ht (fun e => G.Inc e z)]
  exact Nat.add_comm _ _

/-- An even edge set containing an edge `f` at `w` has a nonempty closed trail based at `w`
inside the set. A longest trail from `w` inside the set ends at `y`. If `y ≠ w`, the trail meets
`y` an odd number of times while the set meets `y` an even number of times, so some set-edge at
`y` is off the trail and extends it, contradicting maximality. So `y = w`; and the trail is
nonempty, since an edge `f` at `w` extends the empty trail. -/
theorem exists_circuit_at_of_even [G.Loopless] (S : Finset β)
    (heven : ∀ x, Even (incCount G S x)) {w : α} {f : β} (hf : f ∈ S) (hfw : G.Inc f w) :
    ∃ C : Graph.Walk.Circuit (G := G), C.base = w ∧ ∀ e ∈ C.walk.edges, e ∈ S := by
  classical
  have hnl : ∀ {e : β} {x z : α}, G.IsLink e x z → x ≠ z := fun h => h.ne
  -- lengths of trails from `w` inside `S` are bounded by `|S|`, and a maximal one exists
  have hP0 : ∃ (y : α) (p : G.Walk w y), p.IsTrail ∧ (∀ e ∈ p.edges, e ∈ S) ∧ p.length = 0 :=
    ⟨w, Graph.Walk.nil w, by simp [Graph.Walk.IsTrail, Graph.Walk.edges], by simp, rfl⟩
  obtain ⟨N, hmem, hle⟩ := exists_max_of_bounded (m := 0)
    (P := fun n => ∃ (y : α) (p : G.Walk w y), p.IsTrail ∧ (∀ e ∈ p.edges, e ∈ S) ∧
      p.length = n) hP0 (Nat.zero_le _) (by
        rintro k ⟨y, p, ht, hs, rfl⟩
        exact Walk.length_le_card_of_trail S p ht hs)
  -- a set-edge leaving the end of a trail of length `N` would extend it
  have hext : ∀ {z t : α} (q : G.Walk w z) (g : β) (h : G.IsLink g z t), q.IsTrail →
      (∀ e ∈ q.edges, e ∈ S) → g ∈ S → g ∉ q.edges → q.length = N → False := by
    intro z t q g h hq hqs gS gn hqN
    have hnd : ((q.append (Graph.Walk.cons g h (Graph.Walk.nil t))).edges).Nodup := by
      rw [Graph.Walk.edges_append, Graph.Walk.edges_cons, Graph.Walk.edges_nil]
      refine List.nodup_append.mpr ⟨hq, List.nodup_singleton g, ?_⟩
      intro a ha b hb hab
      have hbg : b = g := by simpa using hb
      subst hbg
      exact gn (hab ▸ ha)
    have hsub : ∀ e ∈ (q.append (Graph.Walk.cons g h (Graph.Walk.nil t))).edges, e ∈ S := by
      rw [Graph.Walk.edges_append, Graph.Walk.edges_cons, Graph.Walk.edges_nil]
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact hqs e he
      · rw [List.mem_singleton] at he
        rw [he]
        exact gS
    have hl := hle _ ⟨t, q.append (Graph.Walk.cons g h (Graph.Walk.nil t)), hnd, hsub, rfl⟩
    rw [Graph.Walk.length_append] at hl
    simp only [Graph.Walk.length] at hl
    omega
  obtain ⟨y, p, ht, hs, hn⟩ := hmem
  -- the end of the longest trail is `w`
  have hyw : y = w := by
    by_contra hyw
    have hodd := Graph.countP_incident_add_ends hnl p y
    have h1 : (if y = w then 1 else 0) = 0 := ite_eq_right hyw
    have h2 : (if y = y then 1 else 0) = 1 := ite_eq_left rfl
    rw [h1, h2] at hodd
    have hc : p.edges.countP (fun e => decide (G.Inc e y)) % 2 = 1 := by omega
    have hcardT : (p.edges.toFinset.filter (fun e => G.Inc e y)).card =
        p.edges.countP (fun e => decide (G.Inc e y)) :=
      card_toFinset_filter_eq_countP ht (fun e => G.Inc e y)
    have hU : (S.filter (fun e => G.Inc e y)).card % 2 = 0 := Nat.even_iff.mp (heven y)
    have hTU : p.edges.toFinset.filter (fun e => G.Inc e y) ⊆ S.filter (fun e => G.Inc e y) := by
      intro e he
      rw [Finset.mem_filter, List.mem_toFinset] at he
      exact Finset.mem_filter.mpr ⟨hs e he.1, he.2⟩
    obtain ⟨g, hgU, hgT⟩ : ∃ g ∈ S.filter (fun e => G.Inc e y),
        g ∉ p.edges.toFinset.filter (fun e => G.Inc e y) := by
      by_contra hcon
      push Not at hcon
      have heq : S.filter (fun e => G.Inc e y) = p.edges.toFinset.filter (fun e => G.Inc e y) :=
        Finset.Subset.antisymm (fun g hg => hcon g hg) hTU
      rw [heq, hcardT] at hU
      omega
    have hgS : g ∈ S := (Finset.mem_filter.mp hgU).1
    have hgI : G.Inc g y := (Finset.mem_filter.mp hgU).2
    have hgn : g ∉ p.edges := fun hm =>
      hgT (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hm, hgI⟩)
    obtain ⟨t, hgt⟩ := hgI
    exact hext p g hgt ht hs hgS hgn hn
  subst hyw
  -- the closed trail is nonempty, since `f` at `w` extends the empty trail
  have hpos : 0 < p.length := by
    rcases Nat.eq_zero_or_pos p.length with h0 | h0
    · exfalso
      obtain ⟨z, hz⟩ := hfw
      have hnil : p.edges = [] := by
        rw [Graph.Walk.length_eq_edges_length] at h0
        exact List.eq_nil_of_length_eq_zero h0
      exact hext p f hz ht hs hf (by rw [hnil]; simp) hn
    · exact h0
  exact ⟨⟨_, p, hpos, ht⟩, rfl, hs⟩

/-- The incidence count of a finite set `S` at `x` equals the degree when `S` is all of `E(G)`. -/
theorem card_filter_inc_eq_degree [G.Loopless] (hE : E(G).Finite) (x : α) :
    (hE.toFinset.filter (fun e => G.Inc e x)).card = G.degree x := by
  rw [Graph.degree_eq_incidence_card]
  have hset : {e : β | G.Inc e x} = ((hE.toFinset.filter (fun e => G.Inc e x) : Finset β) : Set β) := by
    ext e
    constructor
    · intro h
      exact Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset hE).mpr h.edge_mem, h⟩)
    · intro h
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp h)).2
  have h' : Nat.card {e : β // G.Inc e x} = Nat.card ({e : β | G.Inc e x} : Set β) := rfl
  rw [h', hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- A connected multigraph with finitely many edges has finitely many vertices: every vertex other
than a fixed one is an endpoint of an edge on a walk from it. -/
theorem vertexSet_finite_of_connected {G : Graph α β} (hE : E(G).Finite) (hconn : G.Connected) :
    V(G).Finite := by
  have hinc : ∀ e ∈ E(G), {x | G.Inc e x}.Finite := by
    intro e he
    obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet he
    refine (Set.toFinite ({a, b} : Set α)).subset ?_
    rintro x ⟨y, hxy⟩
    simpa using hxy.left_eq_or_eq hab
  have hc := (Graph.connected_iff_toSimpleGraph G).mp hconn
  obtain ⟨v0⟩ := hc.nonempty
  refine (Set.Finite.insert v0.1 (hE.biUnion fun e he => hinc e he)).subset ?_
  intro v hv
  by_cases hvv : v = v0.1
  · exact Or.inl hvv
  · right
    obtain ⟨p⟩ := (Walk.nonempty_iff_reachable v0.2 hv).mpr (hc.preconnected _ _)
    have hpos : 0 < p.length := by
      cases p with
      | nil => exact absurd rfl hvv
      | cons _ _ _ => simp [Graph.Walk.length]
    obtain ⟨g, hg, hgy⟩ := Walk.exists_mem_edges_inc_end p hpos
    exact Set.mem_iUnion₂.mpr ⟨g, Walk.edge_mem_of_mem_edges p hg, hgy⟩

/-- Euler's theorem for multigraphs: a finite connected loopless multigraph with all degrees even
at the vertices and at least one edge has a circuit that traverses every edge exactly once. -/
theorem exists_eulerCircuit [G.Loopless] (hE : E(G).Finite) (hconn : G.Connected)
    (heven : ∀ x ∈ V(G), Even (G.degree x)) (hne : E(G).Nonempty) :
    ∃ C : Graph.Walk.Circuit (G := G), C.walk.edges.Nodup ∧
      ∀ e, e ∈ E(G) → e ∈ C.walk.edges := by
  classical
  set S : Finset β := hE.toFinset
  have hS : ∀ e ∈ S, e ∈ E(G) := fun e he => (Set.Finite.mem_toFinset hE).mp he
  have hmemS : ∀ e, e ∈ E(G) → e ∈ S := fun e he => (Set.Finite.mem_toFinset hE).mpr he
  have hevenS' : ∀ x ∈ V(G), Even (incCount G S x) := by
    intro x hx
    unfold incCount
    rw [card_filter_inc_eq_degree hE x]
    exact heven x hx
  have hevenS : ∀ x, Even (incCount G S x) := even_incCount_of_forall_mem hevenS'
  have hcirc_le : ∀ D : Graph.Walk.Circuit (G := G), D.walk.length ≤ S.card := fun D =>
    Walk.length_le_card_of_trail S D.walk D.trail
      (fun e he => hmemS e (Walk.edge_mem_of_mem_edges D.walk he))
  obtain ⟨e0, he0⟩ := hne
  obtain ⟨x0, y0, hxy0⟩ := exists_isLink_of_mem_edgeSet he0
  obtain ⟨C0, -, -⟩ := exists_circuit_at_of_even S hevenS (hmemS e0 he0) (⟨y0, hxy0⟩ : G.Inc e0 x0)
  obtain ⟨N, hmem, hle⟩ := exists_max_of_bounded (m := C0.walk.length)
    (P := fun n => ∃ D : Graph.Walk.Circuit (G := G), D.walk.length = n) ⟨C0, rfl⟩
    (hcirc_le C0) (by
      rintro k ⟨D, rfl⟩
      exact hcirc_le D)
  obtain ⟨C, hClen⟩ := hmem
  refine ⟨C, C.trail, ?_⟩
  by_contra hcover
  push Not at hcover
  obtain ⟨g, hgE, hgC⟩ := hcover
  -- some edge off the circuit meets the circuit at a vertex (connectivity)
  have hstep : ∃ f, f ∈ E(G) ∧ f ∉ C.walk.edges ∧ ∃ w, G.Inc f w ∧ w ∈ C.walk.vertices := by
    by_contra hno
    push Not at hno
    have hvert : ∀ {a c : α} {e : β}, G.IsLink e a c → a ∈ C.walk.vertices →
        c ∈ C.walk.vertices := by
      intro a c e hac ha
      by_cases he : e ∈ C.walk.edges
      · exact Walk.mem_vertices_of_inc_mem_edges C.walk he hac.inc_right
      · exact absurd ha (hno e hac.edge_mem he a hac.inc_left)
    have hwalk : ∀ {a c : α} (p : G.Walk a c), a ∈ C.walk.vertices → c ∈ C.walk.vertices := by
      intro a c p
      induction p with
      | nil u => exact id
      | cons e h q ih => exact fun ha => ih (hvert h ha)
    have hb : C.base ∈ V(G) :=
      C.vertexSupport_subset_vertexSet (show C.base ∈ C.vertexSupport from C.walk.start_mem_vertices)
    obtain ⟨x, z, hgl⟩ := exists_isLink_of_mem_edgeSet hgE
    have hx : x ∈ V(G) := hgl.left_mem
    have hreach : G.toSimpleGraph.Reachable ⟨C.base, hb⟩ ⟨x, hx⟩ :=
      ((Graph.connected_iff_toSimpleGraph G).mp hconn).preconnected _ _
    obtain ⟨p⟩ := (Walk.nonempty_iff_reachable hb hx).mpr hreach
    exact hno g hgE hgC x hgl.inc_left (hwalk p C.walk.start_mem_vertices)
  obtain ⟨f, hfE, hfC, w, hfw, hwV⟩ := hstep
  have hsub : ∀ e ∈ C.walk.edges, e ∈ S := fun e he =>
    hmemS e (Walk.edge_mem_of_mem_edges C.walk he)
  have hevenS' : ∀ x, Even (incCount G (S.filter (fun e => e ∉ C.walk.edges)) x) := by
    intro x
    have h := incCount_sdiff_add_trail C.walk C.trail S hsub x
    have h2 : Even (incCount G S x) := hevenS x
    have h3 := Walk.countP_incident_closed_even (fun h => h.ne) C.walk x
    rw [Nat.even_iff] at h2 ⊢
    omega
  -- splice a closed trail through `w` off the circuit into the circuit
  obtain ⟨D, rfl, hDS⟩ := exists_circuit_at_of_even (S.filter (fun e => e ∉ C.walk.edges))
    hevenS'
    (Finset.mem_filter.mpr ⟨hmemS f hfE, hfC⟩) hfw
  obtain ⟨q, r, hqr, -⟩ := C.walk.exists_split_of_mem_vertices hwV
  obtain ⟨W, hWdef⟩ : ∃ W : G.Walk D.base D.base, W = (r.append q).append D.walk := ⟨_, rfl⟩
  have hperm : (r.edges ++ q.edges).Perm C.walk.edges := by
    rw [hqr]
    exact List.perm_append_comm
  have hWedges : W.edges = (r.edges ++ q.edges) ++ D.walk.edges := by
    rw [hWdef, Graph.Walk.edges_append, Graph.Walk.edges_append]
  have hWtrail : W.IsTrail := by
    show W.edges.Nodup
    rw [hWedges]
    refine List.nodup_append.mpr ⟨hperm.nodup_iff.mpr C.trail, D.trail, ?_⟩
    intro a ha b hb hab
    have haC : a ∈ C.walk.edges := hperm.subset ha
    have hbS := (Finset.mem_filter.mp (hDS b hb)).2
    exact hbS (hab ▸ haC)
  have hWlen : W.length = C.walk.length + D.walk.length := by
    have hl := hperm.length_eq
    rw [Graph.Walk.length_eq_edges_length W, Graph.Walk.length_eq_edges_length C.walk,
      Graph.Walk.length_eq_edges_length D.walk, hWedges]
    simp only [List.length_append] at hl ⊢
    omega
  have hDpos := D.nonempty
  have hWpos : 0 < W.length := by omega
  have hWN : W.length ≤ N := hle _ ⟨⟨D.base, W, hWpos, hWtrail⟩, rfl⟩
  omega

end Graph
