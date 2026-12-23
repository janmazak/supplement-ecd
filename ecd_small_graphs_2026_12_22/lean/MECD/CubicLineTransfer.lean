module

public import MECD.CubicLineDefs
public import MECD.LineMultigraph
public import MECD.ColoringCharacterization
public import MECD.BipartiteECD
public import Cubic.Multigraph.Matching
public import Cubic.Multigraph.Bridgeless

@[expose] public section

/-! A cubic multigraph with a perfect matching as a pair of permutations, and the transfer of local
colourings to its line graph. -/

namespace MECD.CubicLine

open Graph MECD.Bipartite

open scoped Classical

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- The pair of permutations `R` describes the graph `G` with the perfect matching `M`: `a v` is
the edge of `G - M` from `v` to `σ v`, and `m v` is the edge of `M` at `v`. -/
structure Represents (G : Graph α β) (M : Set β) (R : Rot V(G)) (a m : V(G) → β) : Prop where
  a_inj : Function.Injective a
  a_range : Set.range a = E(G) \ M
  a_link : ∀ v, G.IsLink (a v) v (R.σ v)
  m_mem : ∀ v, m v ∈ M
  m_link : ∀ v, G.IsLink (m v) v (R.p v)

/-- A list in which exactly one element has the property `P` has a unique such element. -/
theorem exists_unique_of_countP_eq_one {γ : Type*} {l : List γ} (P : γ → Prop) [DecidablePred P]
    (h : l.countP (fun t => decide (P t)) = 1) : ∃! t, t ∈ l ∧ P t := by
  rw [List.countP_eq_length_filter] at h
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h
  have hmem : ∀ t, (t ∈ l ∧ P t) ↔ t = a := by
    intro t
    have h' : t ∈ l.filter (fun t => decide (P t)) ↔ t ∈ l ∧ P t := by simp
    rw [← h', ha, List.mem_singleton]
  exact ⟨a, (hmem a).2 rfl, fun y hy => (hmem y).1 hy⟩

/-- A loopless finite multigraph in which every vertex has degree `2` has a list of arcs in which
every vertex is the tail of exactly one arc and the head of exactly one arc, every edge occurs as
the first coordinate of exactly one arc, and every edge occurs. The arcs come from a Veblen
decomposition into elementary cycles. -/
theorem exists_arcs_of_two_regular {H : Graph α β} [H.Loopless] (hE : E(H).Finite)
    (h2 : ∀ x ∈ V(H), H.degree x = 2) :
    ∃ A : List (β × α × α), (∀ t ∈ A, H.IsLink t.1 t.2.1 t.2.2) ∧ (A.map Prod.fst).Nodup ∧
      (∀ x ∈ V(H), ∃! t, t ∈ A ∧ t.2.1 = x) ∧ (∀ x ∈ V(H), ∃! t, t ∈ A ∧ t.2.2 = x) ∧
      (∀ e ∈ E(H), ∃ t ∈ A, t.1 = e) := by
  obtain ⟨D⟩ := exists_cycleDecomposition_of_even_degree hE
    (fun x hx => by rw [h2 x hx]; exact even_two)
  set L : List (Graph.Walk.Cycle (G := H)) := List.ofFn D.cycles with hLdef
  have hmemL : ∀ C, C ∈ L ↔ ∃ i, D.cycles i = C := by
    intro C
    rw [hLdef, List.mem_ofFn', Set.mem_range]
  have hpair : L.Pairwise (fun C C' => ∀ e, e ∈ C.walk.edges → e ∈ C'.walk.edges → False) := by
    rw [hLdef, List.pairwise_ofFn]
    intro i j hij e he1 he2
    exact (ne_of_lt hij) (D.unique he1 he2)
  have hsub : ∀ C ∈ L, ∀ e ∈ C.walk.edges, e ∈ hE.toFinset := by
    intro C hC e he
    obtain ⟨i, rfl⟩ := (hmemL C).mp hC
    rw [Set.Finite.mem_toFinset]
    exact (D.covers e).mpr ⟨i, he⟩
  have hcov : ∀ e ∈ hE.toFinset, ∃ C ∈ L, e ∈ C.walk.edges := by
    intro e he
    rw [Set.Finite.mem_toFinset] at he
    obtain ⟨i, hi⟩ := (D.covers e).mp he
    exact ⟨D.cycles i, (hmemL _).mpr ⟨i, rfl⟩, hi⟩
  have hpc : ∀ x ∈ V(H), pcount L x = 1 := by
    intro x hx
    have h1 := Graph.incCount_eq_sum_family (G := H) x L hE.toFinset hsub hcov hpair
    have h2' := incCount_toFinset_degree hE x
    have h3 := sum_ite_two_eq_pcount L x
    have key : 2 * pcount L x = 2 := by
      rw [← h3, ← h1, h2', h2 x hx]
    omega
  refine ⟨arcList L, fun t ht => arcList_isLink ht, arcList_fst_nodup hpair, ?_, ?_, ?_⟩
  · intro x hx
    exact exists_unique_of_countP_eq_one (fun t : β × α × α => t.2.1 = x)
      ((countP_arcList_tail x L).trans (hpc x hx))
  · intro x hx
    exact exists_unique_of_countP_eq_one (fun t : β × α × α => t.2.2 = x)
      ((countP_arcList_head x L).trans (hpc x hx))
  · intro e he
    obtain ⟨i, hi⟩ := (D.covers e).mp he
    have hmap : e ∈ (D.cycles i).walk.arcs.map Prod.fst := by
      rw [Graph.Walk.map_fst_arcs]
      exact hi
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hmap
    exact ⟨t, mem_arcList.mpr ⟨D.cycles i, (hmemL _).mpr ⟨i, rfl⟩, ht⟩, rfl⟩

/-- Removing a perfect matching from a cubic multigraph leaves every vertex of degree `2`. -/
theorem degree_deleteEdges_eq_two [G.Loopless] {M : Set β} (hM : G.IsPerfectMatching M)
    {x : α} (hx : x ∈ V(G)) (h3 : G.degree x = 3) : (G.deleteEdges M).degree x = 2 := by
  have : (G.deleteEdges M).Loopless := Graph.Loopless.anti Graph.deleteEdges_le
  obtain ⟨m, ⟨hmM, hminc⟩, huniq⟩ := hM.2.2 x hx
  have hset : {f : β | (G.deleteEdges M).Inc f x} = {f : β | G.Inc f x} \ {m} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff, Graph.deleteEdges_inc]
    constructor
    · rintro ⟨hinc, hfM⟩
      exact ⟨hinc, fun hfm => hfM (by rw [hfm]; exact hmM)⟩
    · rintro ⟨hinc, hfm⟩
      exact ⟨hinc, fun hfM => hfm (huniq f ⟨hfM, hinc⟩)⟩
  have h1 := MECD.ncard_inc_eq_degree (G := G.deleteEdges M) x
  have h2 := MECD.ncard_inc_eq_degree (G := G) x
  rw [hset, Set.ncard_sdiff_singleton_of_mem (show m ∈ {f : β | G.Inc f x} from hminc), h2, h3]
    at h1
  omega

/-- Arcs with one arc leaving and one arc entering each vertex of `G`, every edge used once, all
edges outside `M`, and every such edge occurring, give the permutation model of `G` with the
matching `M`. -/
theorem represents_of_arcs [G.Loopless] (hV : V(G).Finite) {M : Set β}
    (hM : G.IsPerfectMatching M) (A : List (β × α × α))
    (hlink : ∀ t ∈ A, G.IsLink t.1 t.2.1 t.2.2) (hnotM : ∀ t ∈ A, t.1 ∉ M)
    (hnd : (A.map Prod.fst).Nodup) (htail : ∀ x ∈ V(G), ∃! t, t ∈ A ∧ t.2.1 = x)
    (hhead : ∀ x ∈ V(G), ∃! t, t ∈ A ∧ t.2.2 = x)
    (hcov : ∀ e ∈ E(G), e ∉ M → ∃ t ∈ A, t.1 = e) :
    ∃ (R : Rot V(G)) (a m : V(G) → β), Represents G M R a m := by
  have : Finite V(G) := hV.to_subtype
  -- the arc leaving each vertex
  have hT : ∀ x : V(G), ∃ t, t ∈ A ∧ t.2.1 = x.1 := fun x => (htail x.1 x.2).exists
  choose T hTA hTt using hT
  have hTeq : ∀ (x : V(G)) (t : β × α × α), t ∈ A → t.2.1 = x.1 → T x = t := fun x t ht h =>
    (htail x.1 x.2).unique ⟨hTA x, hTt x⟩ ⟨ht, h⟩
  have hheadmem : ∀ x : V(G), (T x).2.2 ∈ V(G) := fun x => (hlink _ (hTA x)).right_mem
  have hheadeq : ∀ x x' : V(G), (T x).2.2 = (T x').2.2 → T x = T x' := fun x x' h =>
    (hhead _ (hheadmem x)).unique ⟨hTA x, rfl⟩ ⟨hTA x', h.symm⟩
  -- the successor permutation: `σ x` is the head of the arc leaving `x`
  let σf : V(G) → V(G) := fun x => ⟨(T x).2.2, hheadmem x⟩
  have hσinj : Function.Injective σf := by
    intro x x' h
    have h' : (T x).2.2 = (T x').2.2 := congrArg Subtype.val h
    have h2 : (T x).2.1 = (T x').2.1 := by rw [hheadeq x x' h']
    rw [hTt x, hTt x'] at h2
    exact Subtype.ext h2
  let σ : Equiv.Perm V(G) := Equiv.ofBijective σf (Finite.injective_iff_bijective.mp hσinj)
  have hσne : ∀ x, σ x ≠ x := by
    intro x h
    have h' : (T x).2.2 = x.1 := congrArg Subtype.val h
    have hl := hlink _ (hTA x)
    rw [hTt x, h'] at hl
    exact hl.ne rfl
  -- the matching edge at each vertex and its other end
  have hmat : ∀ x : V(G), ∃ e, e ∈ M ∧ G.Inc e x.1 := fun x => (hM.2.2 x.1 x.2).exists
  choose m hmM hminc using hmat
  have hother : ∀ x : V(G), ∃ y, G.IsLink (m x) x.1 y := fun x => hminc x
  choose py hpy using hother
  let pf : V(G) → V(G) := fun x => ⟨py x, (hpy x).right_mem⟩
  have hmu : ∀ (x : V(G)) (f : β), f ∈ M → G.Inc f x.1 → f = m x := fun x f hf hi =>
    (hM.2.2 x.1 x.2).unique ⟨hf, hi⟩ ⟨hmM x, hminc x⟩
  have hpinv : Function.Involutive pf := by
    intro x
    apply Subtype.ext
    have hm : m x = m (pf x) := hmu (pf x) (m x) (hmM x) (hpy x).inc_right
    have h2 : G.IsLink (m x) (py x) (py (pf x)) := by
      have := hpy (pf x)
      rw [← hm] at this
      exact this
    exact h2.right_unique (hpy x).symm
  let pe : Equiv.Perm V(G) := Function.Involutive.toPerm pf hpinv
  have hpne : ∀ x, pe x ≠ x := by
    intro x h
    have h' : py x = x.1 := congrArg Subtype.val h
    have hl := hpy x
    rw [h'] at hl
    exact hl.ne rfl
  refine ⟨⟨σ, pe, hσne, hpne, hpinv⟩, fun x => (T x).1, m, ?_, ?_, ?_, hmM, fun x => hpy x⟩
  · intro x x' h
    have h' : T x = T x' := List.inj_on_of_nodup_map hnd (hTA x) (hTA x') h
    apply Subtype.ext
    have h2 : (T x).2.1 = (T x').2.1 := by rw [h']
    rw [hTt x, hTt x'] at h2
    exact h2
  · ext e
    constructor
    · rintro ⟨x, rfl⟩
      exact Set.mem_sdiff_of_mem (hlink _ (hTA x)).edge_mem (hnotM _ (hTA x))
    · rintro ⟨he, hnM⟩
      obtain ⟨t, htA, rfl⟩ := hcov _ he hnM
      have hmem : t.2.1 ∈ V(G) := (hlink t htA).left_mem
      refine ⟨⟨t.2.1, hmem⟩, ?_⟩
      show (T ⟨t.2.1, hmem⟩).1 = t.1
      rw [hTeq ⟨t.2.1, hmem⟩ t htA rfl]
  · intro x
    have hl := hlink _ (hTA x)
    rw [hTt x] at hl
    exact hl

/-- The 2-factor complementary to a perfect matching of a cubic multigraph can be oriented. -/
theorem exists_represents [G.Loopless] (hV : V(G).Finite) (hE : E(G).Finite)
    (hC : ∀ v ∈ V(G), G.degree v = 3) {M : Set β} (hM : G.IsPerfectMatching M) :
    ∃ (R : Rot V(G)) (a m : V(G) → β), Represents G M R a m := by
  have : (G.deleteEdges M).Loopless := Graph.Loopless.anti Graph.deleteEdges_le
  have hEH : E(G.deleteEdges M).Finite :=
    hE.subset (Graph.deleteEdges_le (G := G) (F := M)).edgeSet_mono
  have hVH : V(G.deleteEdges M) = V(G) := by simp
  have h2 : ∀ x ∈ V(G.deleteEdges M), (G.deleteEdges M).degree x = 2 := by
    intro x hx
    rw [hVH] at hx
    exact degree_deleteEdges_eq_two hM hx (hC x hx)
  obtain ⟨A, hlinkH, hnd, htailH, headH, hcovH⟩ := exists_arcs_of_two_regular hEH h2
  rw [hVH] at htailH headH
  have hlink : ∀ t ∈ A, G.IsLink t.1 t.2.1 t.2.2 := fun t ht => by
    have h := hlinkH t ht
    rw [Graph.deleteEdges_isLink] at h
    exact h.1
  have hnotM : ∀ t ∈ A, t.1 ∉ M := fun t ht => by
    have h := hlinkH t ht
    rw [Graph.deleteEdges_isLink] at h
    exact h.2
  have hcov : ∀ e ∈ E(G), e ∉ M → ∃ t ∈ A, t.1 = e := fun e he hnM => by
    have hmem : e ∈ E(G.deleteEdges M) := by simp [he, hnM]
    exact hcovH e hmem
  exact represents_of_arcs hV hM A hlink hnotM hnd htailH headH hcov

/-! ### The local colouring of the line graph -/

/-- Every `i : Fin 3` is `0`, `1` or `2`. -/
theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

/-- The three edges of the line graph at the triangle of the vertex `w`. Index `0` joins the arcs
`σ⁻¹ w` and `w`, index `1` joins the arc `σ⁻¹ w` to the matching edge at `w`, and index `2` joins
the arc `w` to the matching edge at `w`. All three have second end `w`. -/
def triEdge (R : Rot V(G)) (a m : V(G) → β) (w : V(G)) : Fin 3 → Sym2 β × α :=
  ![(s(a (R.σ.symm w), a w), w.1), (s(a (R.σ.symm w), m w), w.1), (s(a w, m w), w.1)]

theorem triEdge_snd (R : Rot V(G)) (a m : V(G) → β) (w : V(G)) (i : Fin 3) :
    (triEdge R a m w i).2 = w.1 := by
  rcases fin3_cases i with rfl | rfl | rfl <;> rfl

theorem symm_ne_self (R : Rot V(G)) (w : V(G)) : R.σ.symm w ≠ w := fun h =>
  R.σ_ne w ((congrArg R.σ h).symm.trans (R.σ.apply_symm_apply w))

theorem a_notM {M : Set β} {R : Rot V(G)} {a m : V(G) → β} (hR : Represents G M R a m)
    (u : V(G)) : a u ∉ M := by
  have h : a u ∈ E(G) \ M := by
    rw [← hR.a_range]
    exact Set.mem_range_self u
  exact h.2

theorem a_ne_m {M : Set β} {R : Rot V(G)} {a m : V(G) → β} (hR : Represents G M R a m)
    (u w : V(G)) : a u ≠ m w := fun h => a_notM hR u (by rw [h]; exact hR.m_mem w)

theorem inc_a_self {M : Set β} {R : Rot V(G)} {a m : V(G) → β} (hR : Represents G M R a m)
    (u : V(G)) : G.Inc (a u) u.1 :=
  (hR.a_link u).inc_left

theorem inc_a_pred {M : Set β} {R : Rot V(G)} {a m : V(G) → β} (hR : Represents G M R a m)
    (w : V(G)) : G.Inc (a (R.σ.symm w)) w.1 := by
  have h := (hR.a_link (R.σ.symm w)).inc_right
  rwa [Equiv.apply_symm_apply] at h

theorem inc_m {M : Set β} {R : Rot V(G)} {a m : V(G) → β} (hR : Represents G M R a m)
    (w : V(G)) : G.Inc (m w) w.1 :=
  (hR.m_link w).inc_left

/-- The line-graph edge `(s(x, y), w)` is incident with exactly the two distinct edges `x` and `y`
of `G` at `w`. -/
theorem inc_pair_iff {x y : β} {w : α} (hxy : x ≠ y) (hx : G.Inc x w) (hy : G.Inc y w) (e : β) :
    (lineMultigraph G).Inc (s(x, y), w) e ↔ e = x ∨ e = y := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨h1, -⟩ := lineMultigraph_isLink_iff.1 hf
    rcases Sym2.eq_iff.mp h1 with ⟨h, -⟩ | ⟨-, h⟩
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro (rfl | rfl)
    · exact ⟨y, lineMultigraph_isLink_iff.2 ⟨rfl, hxy, hx, hy⟩⟩
    · exact ⟨x, lineMultigraph_isLink_iff.2 ⟨Sym2.eq_swap, hxy.symm, hy, hx⟩⟩

theorem inc_tri0 {M : Set β} {R : Rot V(G)} {a m : V(G) → β} (hR : Represents G M R a m)
    (w : V(G)) (e : β) :
    (lineMultigraph G).Inc (triEdge R a m w 0) e ↔ e = a (R.σ.symm w) ∨ e = a w := by
  have hxy : a (R.σ.symm w) ≠ a w := fun h => symm_ne_self R w (hR.a_inj h)
  exact inc_pair_iff hxy (inc_a_pred hR w) (inc_a_self hR w) e

theorem inc_tri1 {M : Set β} {R : Rot V(G)} {a m : V(G) → β} (hR : Represents G M R a m)
    (w : V(G)) (e : β) :
    (lineMultigraph G).Inc (triEdge R a m w 1) e ↔ e = a (R.σ.symm w) ∨ e = m w :=
  inc_pair_iff (a_ne_m hR (R.σ.symm w) w) (inc_a_pred hR w) (inc_m hR w) e

theorem inc_tri2 {M : Set β} {R : Rot V(G)} {a m : V(G) → β} (hR : Represents G M R a m)
    (w : V(G)) (e : β) :
    (lineMultigraph G).Inc (triEdge R a m w 2) e ↔ e = a w ∨ e = m w :=
  inc_pair_iff (a_ne_m hR w w) (inc_a_self hR w) (inc_m hR w) e

theorem inc_snd {q : Sym2 β × α} {e : β} (h : (lineMultigraph G).Inc q e) : G.Inc e q.2 := by
  obtain ⟨f, hf⟩ := h
  exact (lineMultigraph_isLink_iff.1 hf).2.2.1

/-- The edges of `G` at a vertex `w`: the arc `w`, the arc `σ⁻¹ w` and the matching edge at `w`. -/
theorem edges_at {M : Set β} {R : Rot V(G)} {a m : V(G) → β} (hM : G.IsPerfectMatching M)
    (hR : Represents G M R a m) (w : V(G)) {f : β} (hf : G.Inc f w.1) :
    f = a w ∨ f = a (R.σ.symm w) ∨ f = m w := by
  by_cases hfM : f ∈ M
  · exact Or.inr (Or.inr ((hM.2.2 w.1 w.2).unique ⟨hfM, hf⟩ ⟨hR.m_mem w, inc_m hR w⟩))
  · have hfa : f ∈ Set.range a := by
      rw [hR.a_range]
      exact Set.mem_sdiff_of_mem hf.edge_mem hfM
    obtain ⟨u, rfl⟩ := hfa
    rcases hf.eq_or_eq_of_isLink (hR.a_link u) with h | h
    · left
      rw [Subtype.ext h]
    · right
      left
      have hu : R.σ.symm w = u := by
        rw [Subtype.ext h, Equiv.symm_apply_apply]
      rw [hu]

/-- An arc `a v` at the vertex `w` of its triangle: `w` is `v` or `σ v`. -/
theorem inc_a_iff {M : Set β} {R : Rot V(G)} {a m : V(G) → β} (hR : Represents G M R a m)
    (v w : V(G)) (h : G.Inc (a v) w.1) : w = v ∨ w = R.σ v := by
  rcases h.eq_or_eq_of_isLink (hR.a_link v) with h' | h'
  · exact Or.inl (Subtype.ext h')
  · exact Or.inr (Subtype.ext h')

/-- A matching edge `m v` at the vertex `w`: `w` is `v` or `p v`. -/
theorem inc_m_iff {M : Set β} {R : Rot V(G)} {a m : V(G) → β} (hR : Represents G M R a m)
    (v w : V(G)) (h : G.Inc (m v) w.1) : w = v ∨ w = R.p v := by
  rcases h.eq_or_eq_of_isLink (hR.m_link v) with h' | h'
  · exact Or.inl (Subtype.ext h')
  · exact Or.inr (Subtype.ext h')

/-- The matching edge at `p v` is the matching edge at `v`. -/
theorem m_p {M : Set β} {R : Rot V(G)} {a m : V(G) → β} (hM : G.IsPerfectMatching M)
    (hR : Represents G M R a m) (v : V(G)) : m (R.p v) = m v :=
  (hM.2.2 (R.p v).1 (R.p v).2).unique ⟨hR.m_mem _, inc_m hR (R.p v)⟩
    ⟨hR.m_mem v, (hR.m_link v).inc_right⟩

/-- Every edge of `G` is an arc or a matching edge at some vertex. -/
theorem edge_cases {M : Set β} {R : Rot V(G)} {a m : V(G) → β} (hM : G.IsPerfectMatching M)
    (hR : Represents G M R a m) {e0 : β} (he : e0 ∈ E(G)) :
    (∃ v : V(G), a v = e0) ∨ (∃ v : V(G), m v = e0) := by
  by_cases h : e0 ∈ M
  · obtain ⟨x, y, hl⟩ := (G.edge_mem_iff_exists_isLink e0).mp he
    have hx : x ∈ V(G) := hl.left_mem
    refine Or.inr ⟨⟨x, hx⟩, ?_⟩
    exact (hM.2.2 x hx).unique ⟨hR.m_mem ⟨x, hx⟩, inc_m hR ⟨x, hx⟩⟩ ⟨h, hl.inc_left⟩
  · have hmem : e0 ∈ Set.range a := by
      rw [hR.a_range]
      exact Set.mem_sdiff_of_mem he h
    exact Or.inl hmem

/-- The three edges at the triangle of `w` are all of the line-graph edges of `G`. -/
theorem triEdge_of_inc {M : Set β} {R : Rot V(G)} {a m : V(G) → β} (hM : G.IsPerfectMatching M)
    (hR : Represents G M R a m) {x y : β} {w : V(G)} (hxy : x ≠ y) (hx : G.Inc x w.1)
    (hy : G.Inc y w.1) : ∃ i, (s(x, y), w.1) = triEdge R a m w i := by
  rcases edges_at hM hR w hx with rfl | rfl | rfl <;>
    rcases edges_at hM hR w hy with rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact ⟨0, Prod.ext Sym2.eq_swap rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨0, rfl⟩
  · exact absurd rfl hxy
  · exact ⟨1, rfl⟩
  · exact ⟨2, Prod.ext Sym2.eq_swap rfl⟩
  · exact ⟨1, Prod.ext Sym2.eq_swap rfl⟩
  · exact absurd rfl hxy

/-- Every line-graph edge is a triangle edge `triEdge w i`. -/
theorem triEdge_cover {M : Set β} {R : Rot V(G)} {a m : V(G) → β} (hM : G.IsPerfectMatching M)
    (hR : Represents G M R a m) {q : Sym2 β × α} (hq : q ∈ E(lineMultigraph G)) :
    ∃ (w : V(G)) (i : Fin 3), triEdge R a m w i = q := by
  obtain ⟨e, f, hl⟩ := ((lineMultigraph G).edge_mem_iff_exists_isLink q).mp hq
  obtain ⟨h1, hef, hi1, hi2⟩ := lineMultigraph_isLink_iff.1 hl
  obtain ⟨i, hi⟩ := triEdge_of_inc (w := ⟨q.2, hi1.vertex_mem⟩) hM hR hef hi1 hi2
  exact ⟨⟨q.2, hi1.vertex_mem⟩, i, hi.symm.trans (Prod.ext h1.symm rfl)⟩

/-- Two triangle edges at the same vertex are distinct. -/
theorem triEdge_index_eq {M : Set β} {R : Rot V(G)} {a m : V(G) → β} (hR : Represents G M R a m)
    (w : V(G)) {i j : Fin 3} (h : triEdge R a m w i = triEdge R a m w j) : i = j := by
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
  · rfl
  · rcases Sym2.eq_iff.mp (congrArg Prod.fst h) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (a_ne_m hR _ _ h2).elim
    · exact (a_ne_m hR _ _ h1).elim
  · rcases Sym2.eq_iff.mp (congrArg Prod.fst h) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (a_ne_m hR _ _ h2).elim
    · exact (a_ne_m hR _ _ h1).elim
  · rcases Sym2.eq_iff.mp (congrArg Prod.fst h) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (a_ne_m hR _ _ h2.symm).elim
    · exact (symm_ne_self R w (hR.a_inj h1)).elim
  · rfl
  · rcases Sym2.eq_iff.mp (congrArg Prod.fst h) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (symm_ne_self R w (hR.a_inj h1)).elim
    · exact (a_ne_m hR _ _ h1).elim
  · rcases Sym2.eq_iff.mp (congrArg Prod.fst h) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (symm_ne_self R w (hR.a_inj h1.symm)).elim
    · exact (a_ne_m hR _ _ h2.symm).elim
  · rcases Sym2.eq_iff.mp (congrArg Prod.fst h) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (symm_ne_self R w (hR.a_inj h1.symm)).elim
    · exact (a_ne_m hR _ _ h1).elim
  · rfl

/-- The map `(w, i) ↦ triEdge w i` is injective. -/
theorem triEdge_inj {M : Set β} {R : Rot V(G)} {a m : V(G) → β} (hR : Represents G M R a m)
    {w w' : V(G)} {i j : Fin 3} (h : triEdge R a m w i = triEdge R a m w' j) :
    w = w' ∧ i = j := by
  have hw : w.1 = w'.1 := by
    have h' := congrArg Prod.snd h
    rwa [triEdge_snd, triEdge_snd] at h'
  have hww : w = w' := Subtype.ext hw
  subst hww
  exact ⟨rfl, triEdge_index_eq hR w h⟩

theorem triEdge_qinj {M : Set β} {R : Rot V(G)} {a m : V(G) → β} (hR : Represents G M R a m) :
    Function.Injective (fun p : V(G) × Fin 3 => triEdge R a m p.1 p.2) := by
  rintro ⟨w, i⟩ ⟨w', j⟩ h
  obtain ⟨rfl, rfl⟩ := triEdge_inj hR h
  rfl

/-- The four line edges at the arc `a v`, in the order of `Rot.IsLineColouring.arc`. -/
def fourA (R : Rot V(G)) (a m : V(G) → β) (v : V(G)) : Fin 4 → Sym2 β × α :=
  ![triEdge R a m v 0, triEdge R a m v 2, triEdge R a m (R.σ v) 0, triEdge R a m (R.σ v) 1]

/-- The four line edges at the matching edge `m v`, in the order of
`Rot.IsLineColouring.matching`. -/
def fourM (R : Rot V(G)) (a m : V(G) → β) (v : V(G)) : Fin 4 → Sym2 β × α :=
  ![triEdge R a m v 1, triEdge R a m v 2, triEdge R a m (R.p v) 1, triEdge R a m (R.p v) 2]

theorem fourA_injective {M : Set β} {R : Rot V(G)} {a m : V(G) → β} (hR : Represents G M R a m)
    (v : V(G)) : Function.Injective (fourA R a m v) := by
  have hne : v ≠ R.σ v := fun h => R.σ_ne v h.symm
  have hP : Function.Injective
      (![(v, 0), (v, 2), (R.σ v, 0), (R.σ v, 1)] : Fin 4 → V(G) × Fin 3) := by
    intro k l h
    fin_cases k <;> fin_cases l <;> (first | rfl | simp [Prod.ext_iff, hne, hne.symm] at h)
  have e : fourA R a m v = (fun p : V(G) × Fin 3 => triEdge R a m p.1 p.2) ∘
      ![(v, 0), (v, 2), (R.σ v, 0), (R.σ v, 1)] := by
    funext k
    fin_cases k <;> rfl
  rw [e]
  exact (triEdge_qinj hR).comp hP

theorem fourM_injective {M : Set β} {R : Rot V(G)} {a m : V(G) → β} (hR : Represents G M R a m)
    (v : V(G)) : Function.Injective (fourM R a m v) := by
  have hne : v ≠ R.p v := fun h => R.p_ne v h.symm
  have hP : Function.Injective
      (![(v, 1), (v, 2), (R.p v, 1), (R.p v, 2)] : Fin 4 → V(G) × Fin 3) := by
    intro k l h
    fin_cases k <;> fin_cases l <;> (first | rfl | simp [Prod.ext_iff, hne, hne.symm] at h)
  have e : fourM R a m v = (fun p : V(G) × Fin 3 => triEdge R a m p.1 p.2) ∘
      ![(v, 1), (v, 2), (R.p v, 1), (R.p v, 2)] := by
    funext k
    fin_cases k <;> rfl
  rw [e]
  exact (triEdge_qinj hR).comp hP

theorem inc_fourA {M : Set β} {R : Rot V(G)} {a m : V(G) → β} (hR : Represents G M R a m)
    (v : V(G)) : ∀ k, (lineMultigraph G).Inc (fourA R a m v k) (a v) := by
  intro k
  fin_cases k
  · exact (inc_tri0 hR v (a v)).2 (Or.inr rfl)
  · exact (inc_tri2 hR v (a v)).2 (Or.inl rfl)
  · exact (inc_tri0 hR (R.σ v) (a v)).2 (Or.inl (by rw [Equiv.symm_apply_apply]))
  · exact (inc_tri1 hR (R.σ v) (a v)).2 (Or.inl (by rw [Equiv.symm_apply_apply]))

theorem inc_fourM {M : Set β} {R : Rot V(G)} {a m : V(G) → β} (hM : G.IsPerfectMatching M)
    (hR : Represents G M R a m) (v : V(G)) :
    ∀ k, (lineMultigraph G).Inc (fourM R a m v k) (m v) := by
  intro k
  fin_cases k
  · exact (inc_tri1 hR v (m v)).2 (Or.inr rfl)
  · exact (inc_tri2 hR v (m v)).2 (Or.inr rfl)
  · exact (inc_tri1 hR (R.p v) (m v)).2 (Or.inr (m_p hM hR v).symm)
  · exact (inc_tri2 hR (R.p v) (m v)).2 (Or.inr (m_p hM hR v).symm)

/-- The line-graph edges at the arc `a v` are among the four of `fourA`. -/
theorem fourA_cover {M : Set β} {R : Rot V(G)} {a m : V(G) → β} (hM : G.IsPerfectMatching M)
    (hR : Represents G M R a m) (v : V(G)) :
    ∀ q : Sym2 β × α, (lineMultigraph G).Inc q (a v) → ∃ k, fourA R a m v k = q := by
  intro q hq
  obtain ⟨w, i, rfl⟩ := triEdge_cover hM hR hq.edge_mem
  have hw : G.Inc (a v) w.1 := by
    have h := inc_snd hq
    rwa [triEdge_snd] at h
  rcases inc_a_iff hR v w hw with h | h
  · subst w
    rcases fin3_cases i with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact (((inc_tri1 hR v (a v)).1 hq).elim
        (fun h' => absurd (hR.a_inj h').symm (symm_ne_self R v)) (fun h' => a_ne_m hR v v h')).elim
    · exact ⟨1, rfl⟩
  · subst w
    rcases fin3_cases i with rfl | rfl | rfl
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact (((inc_tri2 hR (R.σ v) (a v)).1 hq).elim
        (fun h' => R.σ_ne v (hR.a_inj h').symm) (fun h' => a_ne_m hR v (R.σ v) h')).elim

/-- The line-graph edges at the matching edge `m v` are among the four of `fourM`. -/
theorem fourM_cover {M : Set β} {R : Rot V(G)} {a m : V(G) → β} (hM : G.IsPerfectMatching M)
    (hR : Represents G M R a m) (v : V(G)) :
    ∀ q : Sym2 β × α, (lineMultigraph G).Inc q (m v) → ∃ k, fourM R a m v k = q := by
  intro q hq
  obtain ⟨w, i, rfl⟩ := triEdge_cover hM hR hq.edge_mem
  have hw : G.Inc (m v) w.1 := by
    have h := inc_snd hq
    rwa [triEdge_snd] at h
  rcases inc_m_iff hR v w hw with h | h
  · subst w
    rcases fin3_cases i with rfl | rfl | rfl
    · exact (((inc_tri0 hR v (m v)).1 hq).elim
        (fun h' => a_ne_m hR (R.σ.symm v) v h'.symm) (fun h' => a_ne_m hR v v h'.symm)).elim
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · subst w
    rcases fin3_cases i with rfl | rfl | rfl
    · exact (((inc_tri0 hR (R.p v) (m v)).1 hq).elim
        (fun h' => a_ne_m hR (R.σ.symm (R.p v)) v h'.symm)
        (fun h' => a_ne_m hR (R.p v) v h'.symm)).elim
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

/-- Local conditions at a vertex of a graph from four distinct incident edges `x i` that carry an
alternating class pattern. -/
theorem local_of_four {Q : Type*} (P : Q → Prop) (x : Fin 4 → Q) (hx : Function.Injective x)
    (hcov : ∀ q, P q → ∃ i, x i = q) (hP : ∀ i, P (x i)) (g : Q → ℕ × Bool)
    (hA : IsAlt (fun i => g (x i))) :
    (∀ q q', P q → P q' → q ≠ q' → (g q).1 = (g q').1 → (g q).2 ≠ (g q').2) ∧
      (∀ q, P q → ∃ q', P q' ∧ q' ≠ q ∧ (g q').1 = (g q).1) := by
  refine ⟨fun q q' hq hq' hne hcls hb => ?_, fun q hq => ?_⟩
  · obtain ⟨i, rfl⟩ := hcov q hq
    obtain ⟨j, rfl⟩ := hcov q' hq'
    have hij : i ≠ j := fun h => hne (congrArg x h)
    exact hA.1 i j hij hcls hb
  · obtain ⟨i, rfl⟩ := hcov q hq
    obtain ⟨j, hji, hcls⟩ := hA.2 i
    exact ⟨x j, hP j, fun h => hji (hx h), hcls⟩

/-- The local condition of the colouring `g` at a vertex `e0` of the line graph. -/
theorem local_at_vertex {M : Set β} {R : Rot V(G)} {a m : V(G) → β}
    (hM : G.IsPerfectMatching M) (hR : Represents G M R a m) {f : V(G) → Fin 3 → ℕ × Bool}
    (hf : R.IsLineColouring f) {g : Sym2 β × α → ℕ × Bool}
    (hg : ∀ (w : V(G)) (i : Fin 3), g (triEdge R a m w i) = f w i) {e0 : β} (he0 : e0 ∈ E(G)) :
    (∀ q q' : Sym2 β × α, (lineMultigraph G).Inc q e0 → (lineMultigraph G).Inc q' e0 → q ≠ q' →
      (g q).1 = (g q').1 → (g q).2 ≠ (g q').2) ∧
    (∀ q : Sym2 β × α, (lineMultigraph G).Inc q e0 → ∃ q' : Sym2 β × α,
      (lineMultigraph G).Inc q' e0 ∧ q' ≠ q ∧ (g q').1 = (g q).1) := by
  rcases edge_cases hM hR he0 with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · refine local_of_four (fun q => (lineMultigraph G).Inc q (a v)) (fourA R a m v)
      (fourA_injective hR v) (fourA_cover hM hR v) (inc_fourA hR v) g ?_
    have e : (fun k => g (fourA R a m v k)) = ![f v 0, f v 2, f (R.σ v) 0, f (R.σ v) 1] := by
      funext k
      fin_cases k
      exacts [hg v 0, hg v 2, hg (R.σ v) 0, hg (R.σ v) 1]
    rw [e]
    exact hf.arc v
  · refine local_of_four (fun q => (lineMultigraph G).Inc q (m v)) (fourM R a m v)
      (fourM_injective hR v) (fourM_cover hM hR v) (inc_fourM hM hR v) g ?_
    have e : (fun k => g (fourM R a m v k)) = ![f v 1, f v 2, f (R.p v) 1, f (R.p v) 2] := by
      funext k
      fin_cases k
      exacts [hg v 1, hg v 2, hg (R.p v) 1, hg (R.p v) 2]
    rw [e]
    exact hf.matching v

/-- **The line graph of a cubic multigraph with a perfect matching has a 4-ecd.** A local colouring
of the permutation model gives a local ecd colouring of the line graph with four classes. -/
theorem hasKECD_of_isLineColouring [G.Loopless] (hV : V(G).Finite)
    {M : Set β} (hM : G.IsPerfectMatching M) {R : Rot V(G)} {a m : V(G) → β}
    (hR : Represents G M R a m) {f : V(G) → Fin 3 → ℕ × Bool} (hf : R.IsLineColouring f) :
    (lineMultigraph G).HasKECD 4 := by
  have hVfin : Finite V(G) := hV.to_subtype
  have hqinj := triEdge_qinj hR
  have hLfin : E(lineMultigraph G).Finite := by
    refine (Set.finite_range (fun p : V(G) × Fin 3 => triEdge R a m p.1 p.2)).subset ?_
    intro q hq
    obtain ⟨w, i, rfl⟩ := triEdge_cover hM hR hq
    exact ⟨(w, i), rfl⟩
  let g : Sym2 β × α → ℕ × Bool :=
    Function.extend (fun p : V(G) × Fin 3 => triEdge R a m p.1 p.2) (fun p => f p.1 p.2)
      (fun _ => (0, false))
  have hg : ∀ (w : V(G)) (i : Fin 3), g (triEdge R a m w i) = f w i :=
    fun w i => hqinj.extend_apply _ _ (w, i)
  have hloc : LocalECDColoring (lineMultigraph G) 4 g := by
    unfold LocalECDColoring
    refine ⟨fun e0 q q' hq hq' hne hcls =>
      (local_at_vertex hM hR hf hg hq.vertex_mem).1 q q' hq hq' hne hcls,
      fun e0 q hq => (local_at_vertex hM hR hf hg hq.vertex_mem).2 q hq, fun q hq => ?_⟩
    obtain ⟨w, i, rfl⟩ := triEdge_cover hM hR hq
    rw [hg]
    exact hf.lt w i
  exact (MECD.hasKECD_iff_exists_localECDColouring hLfin).mpr ⟨g, hloc⟩

end MECD.CubicLine
