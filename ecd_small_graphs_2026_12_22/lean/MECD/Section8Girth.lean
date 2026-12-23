module

public import MECD.Section8Defs
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Metric

@[expose] public section

/-! The Moore bound and girth after adding or switching edges (paper `lem:prescribed-cycle`). -/

namespace MECD.Section8

variable {V : Type*}

/-- A union over `T` of sets of size at most `k` has at most `T.ncard * k` elements. -/
private lemma ncard_biUnion_le_mul [Finite V] {T : Set V} {A : V → Set V} {k : ℕ}
    (hA : ∀ u ∈ T, (A u).ncard ≤ k) : (⋃ u ∈ T, A u).ncard ≤ T.ncard * k := by
  classical
  have hT := T.toFinite
  have hfin : ∀ u, (A u).Finite := fun u => Set.toFinite _
  calc (⋃ u ∈ T, A u).ncard
        = ((hT.toFinset.biUnion fun u => (hfin u).toFinset : Finset V) : Set V).ncard := by
          congr 1
          ext x
          simp
    _ = (hT.toFinset.biUnion fun u => (hfin u).toFinset).card := Set.ncard_coe_finset _
    _ ≤ ∑ u ∈ hT.toFinset, ((hfin u).toFinset).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ hT.toFinset, k := by
          refine Finset.sum_le_sum fun u hu => ?_
          rw [← Set.ncard_eq_toFinset_card _ (hfin u)]
          exact hA u ((Set.Finite.mem_toFinset hT).mp hu)
    _ = T.ncard * k := by
          rw [Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card T hT]

/-- A vertex at distance `k + 1` from `a` has a neighbour at distance `k` from `a`. -/
private lemma exists_adj_dist_eq {G : SimpleGraph V} {a v : V} {k : ℕ}
    (hr : G.Reachable a v) (hv : G.dist a v = k + 1) :
    ∃ u, G.Adj v u ∧ G.dist a u = k := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have hrev : p.reverse.length = k + 1 := by
    rw [SimpleGraph.Walk.length_reverse, hp, hv]
  generalize p.reverse = r at hrev
  cases r with
  | nil => simp at hrev
  | @cons _ x _ h q =>
    have hlen : q.length = k := by
      simp only [SimpleGraph.Walk.length_cons] at hrev
      omega
    have hxa : G.dist a x ≤ k := by
      have h1 := SimpleGraph.dist_le q.reverse
      rw [SimpleGraph.Walk.length_reverse, hlen] at h1
      exact h1
    have hrx : G.Reachable a x := ⟨q.reverse⟩
    obtain ⟨p', hp'⟩ := hrx.exists_walk_length_eq_dist
    have htri := SimpleGraph.dist_le (p'.concat h.symm)
    rw [SimpleGraph.Walk.length_concat] at htri
    exact ⟨x, h, by omega⟩

/-- The vertices at distance `k + 2` from `a` are at most `d - 1` times those at distance
`k + 1`: each vertex at distance `k + 1` has a neighbour at distance `k`, which is not at
distance `k + 2`. -/
private lemma ncard_sphere_succ_le [Finite V] {G : SimpleGraph V} {d : ℕ}
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ d) (a : V) (k : ℕ) :
    {v | G.Reachable a v ∧ G.dist a v = k + 2}.ncard ≤
      (d - 1) * {v | G.Reachable a v ∧ G.dist a v = k + 1}.ncard := by
  have hsub : {v | G.Reachable a v ∧ G.dist a v = k + 2} ⊆
      ⋃ u ∈ {v | G.Reachable a v ∧ G.dist a v = k + 1},
        (G.neighborSet u ∩ {v | G.Reachable a v ∧ G.dist a v = k + 2}) := by
    rintro v ⟨hr, hd⟩
    obtain ⟨u, hadj, hu⟩ := exists_adj_dist_eq hr (k := k + 1) (by omega)
    exact Set.mem_iUnion₂.mpr ⟨u, ⟨hr.trans hadj.reachable, hu⟩, hadj.symm, hr, hd⟩
  have hA : ∀ u ∈ {v | G.Reachable a v ∧ G.dist a v = k + 1},
      (G.neighborSet u ∩ {v | G.Reachable a v ∧ G.dist a v = k + 2}).ncard ≤ d - 1 := by
    rintro u ⟨hr, hu⟩
    obtain ⟨w, hadj, hw⟩ := exists_adj_dist_eq hr hu
    have hwmem : w ∈ G.neighborSet u := hadj
    calc (G.neighborSet u ∩ {v | G.Reachable a v ∧ G.dist a v = k + 2}).ncard
        ≤ (G.neighborSet u \ {w}).ncard := by
          refine Set.ncard_le_ncard ?_ (Set.toFinite _)
          rintro x ⟨hx1, _, hx3⟩
          refine ⟨hx1, fun hxw => ?_⟩
          rw [Set.mem_singleton_iff] at hxw
          rw [hxw, hw] at hx3
          omega
      _ = (G.neighborSet u).ncard - 1 := Set.ncard_sdiff_singleton_of_mem hwmem
      _ ≤ d - 1 := Nat.sub_le_sub_right (hdeg u) 1
  calc _ ≤ (⋃ u ∈ {v | G.Reachable a v ∧ G.dist a v = k + 1},
          (G.neighborSet u ∩ {v | G.Reachable a v ∧ G.dist a v = k + 2})).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ {v | G.Reachable a v ∧ G.dist a v = k + 1}.ncard * (d - 1) :=
        ncard_biUnion_le_mul hA
    _ = (d - 1) * {v | G.Reachable a v ∧ G.dist a v = k + 1}.ncard := Nat.mul_comm _ _

/-- The vertices at distance `n + 1` from `a` are at most `d * (d - 1) ^ n`. -/
private lemma ncard_sphere_le [Finite V] {G : SimpleGraph V} {d : ℕ}
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ d) (a : V) (n : ℕ) :
    {v | G.Reachable a v ∧ G.dist a v = n + 1}.ncard ≤ d * (d - 1) ^ n := by
  induction n with
  | zero =>
    have hsub : {v | G.Reachable a v ∧ G.dist a v = 0 + 1} ⊆ G.neighborSet a := by
      rintro v ⟨hr, hd⟩
      obtain ⟨u, hadj, hu⟩ := exists_adj_dist_eq hr hd
      have hua : a = u := (hr.trans hadj.reachable).dist_eq_zero_iff.mp hu
      subst hua
      exact hadj.symm
    calc _ ≤ (G.neighborSet a).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ d := hdeg a
      _ = d * (d - 1) ^ 0 := by simp
  | succ n ih =>
    calc _ ≤ (d - 1) * {v | G.Reachable a v ∧ G.dist a v = n + 1}.ncard :=
          ncard_sphere_succ_le hdeg a n
      _ ≤ (d - 1) * (d * (d - 1) ^ n) := Nat.mul_le_mul_left _ ih
      _ = d * (d - 1) ^ (n + 1) := by rw [pow_succ]; ac_rfl

/-- Moore bound: at most `M(d, R)` vertices are within distance `R` of a vertex. -/
theorem ncard_ball_le [Finite V] (G : SimpleGraph V) {d R : ℕ}
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ d) (a : V) :
    {v | ∃ p : G.Walk a v, p.length ≤ R}.ncard ≤ moore d R := by
  have key : ∀ m : ℕ, {v | ∃ p : G.Walk a v, p.length ≤ m}.ncard ≤ moore d m := by
    intro m
    induction m with
    | zero =>
      have hset : {v | ∃ p : G.Walk a v, p.length ≤ 0} = {a} := by
        ext v
        constructor
        · rintro ⟨p, hp⟩
          exact (SimpleGraph.Walk.eq_of_length_eq_zero (by omega : p.length = 0)).symm
        · rintro rfl
          exact ⟨SimpleGraph.Walk.nil, by simp⟩
      rw [hset, Set.ncard_singleton]
      simp [moore]
    | succ m ih =>
      have hsub : {v | ∃ p : G.Walk a v, p.length ≤ m + 1} ⊆
          {v | ∃ p : G.Walk a v, p.length ≤ m} ∪
            {v | G.Reachable a v ∧ G.dist a v = m + 1} := by
        rintro v ⟨p, hp⟩
        have hr : G.Reachable a v := ⟨p⟩
        have hd1 : G.dist a v ≤ p.length := SimpleGraph.dist_le p
        by_cases hd : G.dist a v ≤ m
        · obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
          exact Or.inl ⟨q, by omega⟩
        · exact Or.inr ⟨hr, by omega⟩
      have hm : moore d (m + 1) = moore d m + d * (d - 1) ^ m := by
        unfold moore
        rw [Finset.sum_range_succ, mul_add, Nat.add_assoc]
      calc _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ _ := Set.ncard_union_le _ _
        _ ≤ moore d m + d * (d - 1) ^ m := Nat.add_le_add ih (ncard_sphere_le hdeg a m)
        _ = moore d (m + 1) := hm.symm
  exact key R

/-- An edge of `H ⊔ edge a c` other than `s(a, c)` is an edge of `H`. -/
private lemma mem_edgeSet_of_mem_sup_edge {H : SimpleGraph V} {a c : V} {e : Sym2 V}
    (h : e ∈ (H ⊔ SimpleGraph.edge a c).edgeSet) (hne : e ≠ s(a, c)) : e ∈ H.edgeSet := by
  rw [SimpleGraph.edgeSet_sup] at h
  rcases h with h | h
  · exact h
  · rw [SimpleGraph.edgeSet_edge] at h
    exact absurd (Set.mem_singleton_iff.mp h.1) hne

/-- An adjacency of `H ⊔ edge a c` other than the edge `s(a, c)` is an adjacency of `H`. -/
private lemma adj_of_sup_edge {H : SimpleGraph V} {a c x y : V}
    (h : (H ⊔ SimpleGraph.edge a c).Adj x y) (hne : s(x, y) ≠ s(a, c)) : H.Adj x y := by
  rcases (SimpleGraph.sup_adj _ _ _ _).mp h with h' | h'
  · exact h'
  · rw [SimpleGraph.edge_adj] at h'
    obtain ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩ := h'
    · exact (hne rfl).elim
    · exact (hne Sym2.eq_swap).elim

/-- A path in `H ⊔ edge a c` through the edge `s(a, c)` splits at that edge into two walks in `H`:
either from the start to `a` and from `c` to the end, or from the start to `c` and from `a` to the
end. -/
private lemma split_path_edge {H : SimpleGraph V} {a c : V} {u v : V}
    (p : (H ⊔ SimpleGraph.edge a c).Walk u v) :
    p.IsPath → s(a, c) ∈ p.edges →
      (∃ (q1 : H.Walk u a) (q2 : H.Walk c v), q2.IsPath ∧ a ∉ q2.support ∧
        q1.length + 1 + q2.length = p.length) ∨
      (∃ (q1 : H.Walk u c) (q2 : H.Walk a v), q2.IsPath ∧ c ∉ q2.support ∧
        q1.length + 1 + q2.length = p.length) := by
  induction p with
  | nil => intro _ he; simp at he
  | @cons x y z h p' ih =>
    intro hp he
    have hp' := (SimpleGraph.Walk.cons_isPath_iff h p').mp hp
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    by_cases huw : s(x, y) = s(a, c)
    · rcases Sym2.eq_iff.mp huw with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · subst x
        subst y
        have hT : ∀ e ∈ p'.edges, e ∈ H.edgeSet := fun e he' =>
          mem_edgeSet_of_mem_sup_edge (p'.edges_subset_edgeSet he') fun hes =>
            hp'.2 (p'.fst_mem_support_of_mem_edges (by rw [← hes]; exact he'))
        refine Or.inl ⟨SimpleGraph.Walk.nil, p'.transfer H hT, (hp'.1.transfer hT), ?_, ?_⟩
        · rw [SimpleGraph.Walk.support_transfer]
          exact hp'.2
        · simp only [SimpleGraph.Walk.length_transfer, SimpleGraph.Walk.length_nil,
            SimpleGraph.Walk.length_cons]
          omega
      · subst x
        subst y
        have hT : ∀ e ∈ p'.edges, e ∈ H.edgeSet := fun e he' =>
          mem_edgeSet_of_mem_sup_edge (p'.edges_subset_edgeSet he') fun hes =>
            hp'.2 (p'.snd_mem_support_of_mem_edges (by rw [← hes]; exact he'))
        refine Or.inr ⟨SimpleGraph.Walk.nil, p'.transfer H hT, (hp'.1.transfer hT), ?_, ?_⟩
        · rw [SimpleGraph.Walk.support_transfer]
          exact hp'.2
        · simp only [SimpleGraph.Walk.length_transfer, SimpleGraph.Walk.length_nil,
            SimpleGraph.Walk.length_cons]
          omega
    · have hs' : s(a, c) ∈ p'.edges := he.resolve_left fun h' => huw h'.symm
      have hHadj : H.Adj x y := adj_of_sup_edge h huw
      rcases ih hp'.1 hs' with ⟨q1, q2, h2, h3, h4⟩ | ⟨q1, q2, h2, h3, h4⟩
      · refine Or.inl ⟨SimpleGraph.Walk.cons hHadj q1, q2, h2, h3, ?_⟩
        simp only [SimpleGraph.Walk.length_cons]
        omega
      · refine Or.inr ⟨SimpleGraph.Walk.cons hHadj q1, q2, h2, h3, ?_⟩
        simp only [SimpleGraph.Walk.length_cons]
        omega

/-- A cycle through the new edge `s(a, c)` gives a walk from `a` to `c` in `G`, one edge shorter. -/
private lemma exists_walk_of_cycle_edge {G : SimpleGraph V} {a c : V} (hac : a ≠ c)
    (w : (G ⊔ SimpleGraph.edge a c).Walk a a) (hw : w.IsCycle) (he : s(a, c) ∈ w.edges) :
    ∃ q : G.Walk a c, q.length + 1 = w.length := by
  cases w with
  | nil => simp at he
  | @cons _ u _ h p =>
    rw [SimpleGraph.Walk.cons_isCycle_iff] at hw
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    by_cases hsp : s(a, c) ∈ p.edges
    · rcases split_path_edge p hw.1 hsp with ⟨q1, q2, h2, h3, h4⟩ | ⟨q1, q2, h2, h3, h4⟩
      · exact absurd q2.end_mem_support h3
      · have hl : q2.length = 0 :=
          SimpleGraph.Walk.length_eq_zero_iff.mpr (SimpleGraph.Walk.isPath_iff_nil.mp h2)
        have hau : s(a, u) ≠ s(a, c) := fun heq => hw.2 (by rw [heq]; exact hsp)
        refine ⟨SimpleGraph.Walk.cons (adj_of_sup_edge h hau) q1, ?_⟩
        simp only [SimpleGraph.Walk.length_cons]
        omega
    · have huc : u = c := by
        rcases he with he | he
        · rcases Sym2.eq_iff.mp he with ⟨-, h'⟩ | ⟨-, h'⟩
          · exact h'.symm
          · exact (hac h'.symm).elim
        · exact (hsp he).elim
      subst u
      have hT : ∀ e ∈ p.reverse.edges, e ∈ G.edgeSet := fun e he' => by
        have he2 : e ∈ p.edges := by
          rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he'
          exact he'
        exact mem_edgeSet_of_mem_sup_edge (p.edges_subset_edgeSet he2) fun hes =>
          hsp (by rw [← hes]; exact he2)
      refine ⟨p.reverse.transfer G hT, ?_⟩
      rw [SimpleGraph.Walk.length_transfer, SimpleGraph.Walk.length_reverse,
        SimpleGraph.Walk.length_cons]

/-- Adding an edge between vertices at distance at least `g - 1` keeps girth at least `g`. -/
theorem le_egirth_sup_edge (G : SimpleGraph V) {g : ℕ} (hG : (g : ℕ∞) ≤ G.egirth)
    {a c : V} (hac : a ≠ c) (hfar : ∀ p : G.Walk a c, g ≤ p.length + 1) :
    (g : ℕ∞) ≤ (G ⊔ SimpleGraph.edge a c).egirth := by
  classical
  rw [SimpleGraph.le_egirth]
  intro x w hw
  by_cases hs : s(a, c) ∈ w.edges
  · have ha : a ∈ w.support := w.fst_mem_support_of_mem_edges hs
    obtain ⟨q, hq⟩ := exists_walk_of_cycle_edge hac (w.rotate a ha) (hw.rotate ha)
      ((w.rotate_edges a ha).perm.mem_iff.mpr hs)
    rw [SimpleGraph.Walk.length_rotate] at hq
    have h1 := hfar q
    have h2 : g ≤ w.length := by omega
    exact_mod_cast h2
  · have hT : ∀ e ∈ w.edges, e ∈ G.edgeSet := fun e he =>
      mem_edgeSet_of_mem_sup_edge (w.edges_subset_edgeSet he) fun hes =>
        hs (by rw [← hes]; exact he)
    have h1 := SimpleGraph.le_egirth.mp hG x (w.transfer G hT) (hw.transfer hT)
    rw [SimpleGraph.Walk.length_transfer] at h1
    exact h1

/-- The switch: `cd` is removed, and `ac`, `bd` are added. -/
theorem le_egirth_switch (G : SimpleGraph V) {g : ℕ} (hG : (g : ℕ∞) ≤ G.egirth)
    {a b c d : V} (hac : a ≠ c) (hbd : b ≠ d) (hcd : G.Adj c d)
    (h1 : ∀ p : G.Walk a c, g ≤ p.length) (h2 : ∀ p : G.Walk b d, g ≤ p.length)
    (h3 : ∀ p : G.Walk a d, g ≤ p.length) :
    (g : ℕ∞) ≤ (G.deleteEdges {s(c, d)} ⊔ SimpleGraph.edge a c ⊔ SimpleGraph.edge b d).egirth := by
  classical
  have hHG : ∀ e ∈ (G.deleteEdges {s(c, d)}).edgeSet, e ∈ G.edgeSet := fun e he => by
    rw [SimpleGraph.edgeSet_deleteEdges] at he
    exact he.1
  have hG0 : (g : ℕ∞) ≤ (G.deleteEdges {s(c, d)}).egirth :=
    hG.trans (SimpleGraph.egirth_anti (SimpleGraph.deleteEdges_le _))
  have hfar1 : ∀ p : (G.deleteEdges {s(c, d)}).Walk a c, g ≤ p.length + 1 := fun p => by
    have h := h1 (p.mapLe (SimpleGraph.deleteEdges_le _))
    rw [SimpleGraph.Walk.length_mapLe] at h
    omega
  have hG1 := le_egirth_sup_edge (G.deleteEdges {s(c, d)}) hG0 hac hfar1
  refine le_egirth_sup_edge (G.deleteEdges {s(c, d)} ⊔ SimpleGraph.edge a c) hG1 hbd ?_
  intro p
  obtain ⟨r, hr, hrlen⟩ : ∃ r : ((G.deleteEdges {s(c, d)}) ⊔ SimpleGraph.edge a c).Walk b d,
      r.IsPath ∧ r.length ≤ p.length :=
    ⟨p.bypass, p.bypass_isPath, p.length_bypass_le_length⟩
  suffices hg' : g ≤ r.length by omega
  by_cases hs : s(a, c) ∈ r.edges
  · rcases split_path_edge r hr hs with ⟨q1, q2, hq2, -, hlen⟩ | ⟨q1, q2, hq2, -, hlen⟩
    · have hT : ∀ e ∈ q2.edges, e ∈ G.edgeSet := fun e he =>
        hHG e (q2.edges_subset_edgeSet he)
      have hne : s(c, d) ∉ q2.edges := fun hm => by
        have hm' := q2.edges_subset_edgeSet hm
        rw [SimpleGraph.edgeSet_deleteEdges] at hm'
        exact hm'.2 (Set.mem_singleton _)
      have hcyc : (SimpleGraph.Walk.cons hcd.symm (q2.transfer G hT)).IsCycle := by
        rw [SimpleGraph.Walk.cons_isCycle_iff]
        refine ⟨hq2.transfer hT, ?_⟩
        rw [SimpleGraph.Walk.edges_transfer]
        intro hdc
        rw [show s(d, c) = s(c, d) from Sym2.eq_swap] at hdc
        exact hne hdc
      have hcl := SimpleGraph.le_egirth.mp hG d _ hcyc
      rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_transfer] at hcl
      have hcl' : g ≤ q2.length + 1 := by exact_mod_cast hcl
      omega
    · have hT : ∀ e ∈ q2.edges, e ∈ G.edgeSet := fun e he =>
        hHG e (q2.edges_subset_edgeSet he)
      have h := h3 (q2.transfer G hT)
      rw [SimpleGraph.Walk.length_transfer] at h
      omega
  · have hT : ∀ e ∈ r.edges, e ∈ G.edgeSet := fun e he =>
      hHG e (mem_edgeSet_of_mem_sup_edge (r.edges_subset_edgeSet he) fun hes =>
        hs (by rw [← hes]; exact he))
    have h := h2 (r.transfer G hT)
    rw [SimpleGraph.Walk.length_transfer] at h
    exact h

end MECD.Section8
