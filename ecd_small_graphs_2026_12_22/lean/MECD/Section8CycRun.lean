module

public import MECD.Section8Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Cycles given by cyclic sequences: cuts, connectivity, degrees and alternating bits. -/

namespace MECD.Section8

open Graph

variable {α β : Type*} {G : Graph α β}

/-- A predicate on `ZMod m` true at `i` and false at `j` has a true index followed by a false
one. -/
private theorem exists_true_false {m : ℕ} [NeZero m] (P : ZMod m → Prop) {i j : ZMod m}
    (hi : P i) (hj : ¬ P j) : ∃ a, P a ∧ ¬ P (a + 1) := by
  have key : ∀ n : ℕ, ∀ k : ZMod m, P k → ¬ P (k + n) → ∃ a, P a ∧ ¬ P (a + 1) := by
    intro n
    induction n with
    | zero =>
      intro k hk hkn
      simp only [Nat.cast_zero, add_zero] at hkn
      exact absurd hk hkn
    | succ n ih =>
      intro k hk hkn
      by_cases h1 : P (k + 1)
      · refine ih (k + 1) h1 ?_
        rwa [show k + 1 + (n : ZMod m) = k + ((n + 1 : ℕ) : ZMod m) by push_cast; ring]
      · exact ⟨k, hk, h1⟩
  have hjk : i + (((j - i).val : ℕ) : ZMod m) = j := by
    rw [ZMod.natCast_zmod_val]
    ring
  exact key (j - i).val i hi (by rwa [hjk])

/-- A nonzero natural number below the modulus is nonzero in `ZMod m`. -/
private theorem natCast_ne_zero_of_lt {m : ℕ} [NeZero m] {n : ℕ} (h0 : 0 < n) (hm : n < m) :
    (n : ZMod m) ≠ 0 := by
  intro hz
  have h := ZMod.val_natCast m n
  rw [hz, ZMod.val_zero, Nat.mod_eq_of_lt hm] at h
  omega

/-- Along a cyclic run, consecutive vertices inside `S` give a walk in the induced graph. -/
private theorem walk_chain {m : ℕ} [NeZero m] {φ : ZMod m → α} {ε : ZMod m → β}
    (h : CycRun G φ ε) (S : Set α) (c : ZMod m) : ∀ n : ℕ, (∀ j ≤ n, φ (c + j) ∈ S) →
      Nonempty ((G.induce S).Walk (φ c) (φ (c + n))) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp only [Nat.cast_zero, add_zero]
    exact ⟨Graph.Walk.nil _⟩
  | succ n ih =>
    intro hS
    obtain ⟨p⟩ := ih (fun j hj => hS j (by omega))
    have hx : φ (c + n) ∈ S := hS n (by omega)
    have hcast : c + ((n + 1 : ℕ) : ZMod m) = c + n + 1 := by
      push_cast
      ring
    have hy : φ (c + n + 1) ∈ S := by
      have := hS (n + 1) le_rfl
      rwa [hcast] at this
    have hl : (G.induce S).IsLink (ε (c + n)) (φ (c + n)) (φ (c + n + 1)) := by
      rw [Graph.induce_isLink]
      exact ⟨h.link (c + n), hx, hy⟩
    rw [hcast]
    exact ⟨p.append (Graph.Walk.cons (ε (c + n)) hl (Graph.Walk.nil _))⟩

/-- A set with a base point joined to each of its vertices inside the set induces a connected
graph. -/
private theorem connected_of_walks {S : Set α} {b : α} (hb : b ∈ S)
    (hw : ∀ x ∈ S, Nonempty ((G.induce S).Walk b x)) : (G.induce S).Connected := by
  rw [Graph.connected_iff_toSimpleGraph]
  have : Nonempty V(G.induce S) := ⟨⟨b, hb⟩⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨p⟩ := hw u.1 u.2
  obtain ⟨q⟩ := hw v.1 v.2
  have hu := (Graph.Walk.nonempty_iff_reachable (G := G.induce S) hb u.2).1 ⟨p⟩
  have hv := (Graph.Walk.nonempty_iff_reachable (G := G.induce S) hb v.2).1 ⟨q⟩
  exact hu.symm.trans hv

/-- A cyclic run through every vertex of `S` makes the induced graph on `S` connected. -/
private theorem connected_of_run {m : ℕ} [NeZero m] {φ : ZMod m → α} {ε : ZMod m → β}
    (h : CycRun G φ ε) (S : Set α) (hS : ∀ i, φ i ∈ S) (hrange : ∀ x ∈ S, ∃ i, φ i = x) :
    (G.induce S).Connected := by
  refine connected_of_walks (hS 0) fun x hx => ?_
  obtain ⟨i, rfl⟩ := hrange x hx
  have hw := walk_chain h S 0 i.val (fun j _ => hS _)
  rwa [zero_add, ZMod.natCast_zmod_val] at hw

/-- Offsets of the vertices other than `a` from `a + 1`, avoiding `a` on the way. -/
private theorem offset_avoid {m : ℕ} [NeZero m] (a i : ZMod m) (hi : i ≠ a) :
    ∃ k : ℕ, a + 1 + (k : ZMod m) = i ∧ ∀ j : ℕ, j ≤ k → a + 1 + (j : ZMod m) ≠ a := by
  obtain ⟨k, hkdef⟩ : ∃ k : ℕ, k = (i - (a + 1)).val := ⟨_, rfl⟩
  have hk : (k : ZMod m) = i - (a + 1) := by
    rw [hkdef, ZMod.natCast_zmod_val]
  have hkm : k < m := by
    rw [hkdef]
    exact ZMod.val_lt _
  have hk1 : k + 1 < m := by
    by_contra hcon
    have hkm' : k + 1 = m := by omega
    have h0 : ((k + 1 : ℕ) : ZMod m) = 0 := by
      rw [hkm', ZMod.natCast_self]
    push_cast at h0
    exact hi (by linear_combination h0 - hk)
  refine ⟨k, by linear_combination hk, fun j hj heq => ?_⟩
  have h1 : ((j + 1 : ℕ) : ZMod m) = 0 := by
    push_cast
    linear_combination heq
  exact natCast_ne_zero_of_lt (n := j + 1) (Nat.succ_pos j) (by omega) h1

theorem CycRun.two_cut_edges {m : ℕ} [NeZero m] {φ : ZMod m → α} {ε : ZMod m → β}
    (h : CycRun G φ ε) {A : Set α} {i j : ZMod m} (hi : φ i ∈ A) (hj : φ j ∉ A) :
    ∃ a b, a ≠ b ∧ ε a ∈ G.edgeBoundary A ∧ ε b ∈ G.edgeBoundary A := by
  obtain ⟨a, ha, ha'⟩ := exists_true_false (fun k => φ k ∈ A) hi hj
  obtain ⟨b, hb, hb'⟩ := exists_true_false (fun k => φ k ∉ A) hj (not_not.2 hi)
  have hb1 : φ (b + 1) ∈ A := not_not.1 hb'
  exact ⟨a, b, fun hab => hb (by rw [← hab]; exact ha),
    ⟨φ a, ha, φ (a + 1), ha', h.link a⟩, ⟨φ (b + 1), hb1, φ b, hb, (h.link b).symm⟩⟩

theorem CycRun.connected {m : ℕ} [NeZero m] {φ : ZMod m → α} {ε : ZMod m → β}
    (h : CycRun G φ ε) (hr : Set.range φ = V(G)) : G.Connected := by
  have hc := connected_of_run h V(G) (fun i => (h.link i).left_mem)
    (fun x hx => by rw [← hr] at hx; exact hx)
  rwa [Graph.induce_vertexSet] at hc

/-- A graph with a Hamilton cycle stays connected after the deletion of a vertex. -/
theorem CycRun.connected_delete {m : ℕ} [NeZero m] (hm : 2 ≤ m) {φ : ZMod m → α} {ε : ZMod m → β}
    (h : CycRun G φ ε) (hr : Set.range φ = V(G)) (v : α) :
    (G.induce (V(G) \ {v})).Connected := by
  have hmem : ∀ x, x ∈ V(G) ↔ ∃ i, φ i = x := fun x => by rw [← hr, Set.mem_range]
  have hne1 : (1 : ZMod m) ≠ 0 := by
    have := natCast_ne_zero_of_lt (m := m) (n := 1) one_pos (by omega)
    exact_mod_cast this
  by_cases hv : v ∈ V(G)
  · obtain ⟨a, rfl⟩ := (hmem v).1 hv
    have hb : φ (a + 1) ∈ V(G) \ {φ a} := by
      refine ⟨(h.link (a + 1)).left_mem, fun hs => hne1 ?_⟩
      have h1 := h.vertex_inj (Set.mem_singleton_iff.1 hs)
      linear_combination h1
    refine connected_of_walks hb fun x hx => ?_
    obtain ⟨i, rfl⟩ := (hmem x).1 hx.1
    have hi : i ≠ a := fun hia => hx.2 (Set.mem_singleton_iff.2 (by rw [hia]))
    obtain ⟨k, hk, hav⟩ := offset_avoid a i hi
    have hw := walk_chain h (V(G) \ {φ a}) (a + 1) k (fun j hj =>
      ⟨(h.link _).left_mem, fun hs => hav j hj (h.vertex_inj (Set.mem_singleton_iff.1 hs))⟩)
    rwa [hk] at hw
  · have hS : ∀ i, φ i ∈ V(G) \ {v} := fun i =>
      ⟨(h.link i).left_mem, fun hs => hv (by
        rw [← Set.mem_singleton_iff.1 hs]
        exact (h.link i).left_mem)⟩
    exact connected_of_run h _ hS fun x hx => (hmem x).1 hx.1

theorem CycRun.isVertexConnectedAt_two {m : ℕ} [NeZero m] (hm : 3 ≤ m) {φ : ZMod m → α}
    {ε : ZMod m → β} (h : CycRun G φ ε) (hr : Set.range φ = V(G)) :
    MECD.Meredith.IsVertexConnectedAt G 2 := by
  have hcard : V(G).ncard = m := by
    rw [← hr, ← Set.image_univ, Set.ncard_image_of_injective _ h.vertex_inj, Set.ncard_univ,
      Nat.card_zmod]
  have hfin : V(G).Finite := by
    rw [← hr]
    exact Set.finite_range φ
  unfold MECD.Meredith.IsVertexConnectedAt
  refine ⟨by rw [hcard]; omega, fun S hS hS2 => ?_⟩
  rcases Set.eq_empty_or_nonempty S with rfl | hne
  · rw [Set.sdiff_empty, Graph.induce_vertexSet]
    exact h.connected hr
  · have hSfin : S.Finite := hfin.subset hS
    have hpos : 0 < S.ncard := (Set.ncard_pos hSfin).2 hne
    obtain ⟨x, rfl⟩ := Set.ncard_eq_one.1 (by omega : S.ncard = 1)
    exact h.connected_delete (by omega) hr x

section SimpleGraph

variable {V : Type*} {C : SimpleGraph V} {U : Set V}

/-- Two edges `s(φ i, φ (i + 1))` of a cycle of length at least three with the same ends have
the same index. -/
private theorem cyc_edge_index {m : ℕ} [NeZero m] (hm : 3 ≤ m) {φ : ZMod m → V}
    (hinj : Function.Injective φ) {i j : ZMod m}
    (h : s(φ i, φ (i + 1)) = s(φ j, φ (j + 1))) : i = j := by
  rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact hinj h1
  · have h1' : i = j + 1 := hinj h1
    have h2' : i + 1 = j := hinj h2
    have h2z : ((2 : ℕ) : ZMod m) = 0 := by
      push_cast
      linear_combination h2' - h1'
    exact absurd h2z (natCast_ne_zero_of_lt (n := 2) (by norm_num) (by omega))

/-- The neighbours of `φ k` along a cycle run are `φ (k + 1)` and `φ (k - 1)`. -/
private theorem adj_run_iff {m : ℕ} [NeZero m] {φ : ZMod m → V} (hinj : Function.Injective φ)
    (hadj : ∀ a b, C.Adj a b ↔ ∃ i, (a = φ i ∧ b = φ (i + 1)) ∨ (b = φ i ∧ a = φ (i + 1)))
    (k : ZMod m) (x : V) : C.Adj (φ k) x ↔ x = φ (k + 1) ∨ x = φ (k - 1) := by
  rw [hadj]
  constructor
  · rintro ⟨j, ⟨hk, hx⟩ | ⟨hx, hk⟩⟩
    · have hkj : k = j := hinj hk
      subst hkj
      exact Or.inl hx
    · have hkj : k = j + 1 := hinj hk
      refine Or.inr ?_
      rw [hx, hkj, add_sub_cancel_right]
  · rintro (rfl | rfl)
    · exact ⟨k, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨k - 1, Or.inr ⟨rfl, by rw [sub_add_cancel]⟩⟩

/-- Every endpoint of an edge of a cycle run is a vertex of the run. -/
private theorem run_vertex_of_adj {m : ℕ} {φ : ZMod m → V}
    (hadj : ∀ a b, C.Adj a b ↔ ∃ i, (a = φ i ∧ b = φ (i + 1)) ∨ (b = φ i ∧ a = φ (i + 1)))
    {v x : V} (hvx : C.Adj v x) : ∃ k, φ k = v := by
  obtain ⟨i, hi | hi⟩ := (hadj v x).1 hvx
  · exact ⟨i, hi.1.symm⟩
  · exact ⟨i + 1, hi.2.symm⟩

/-- The two neighbours of `φ k` on a cycle of length at least three are distinct. -/
private theorem two_ne_zero_of_run {m : ℕ} [NeZero m] (hm : 3 ≤ m) : ((2 : ℕ) : ZMod m) ≠ 0 :=
  natCast_ne_zero_of_lt (by norm_num) (by omega)

/-- The neighbourhood of `φ k` in a cycle run. -/
private theorem neighborSet_run {m : ℕ} [NeZero m] {φ : ZMod m → V}
    (hinj : Function.Injective φ)
    (hadj : ∀ a b, C.Adj a b ↔ ∃ i, (a = φ i ∧ b = φ (i + 1)) ∨ (b = φ i ∧ a = φ (i + 1)))
    (k : ZMod m) : C.neighborSet (φ k) = {φ (k + 1), φ (k - 1)} := by
  ext x
  rw [SimpleGraph.mem_neighborSet, adj_run_iff hinj hadj k x, Set.mem_insert_iff,
    Set.mem_singleton_iff]

/-- The parities of `(k - s).val` and `(k - 1 - s).val` differ, unless `k = s` and `m` is odd. -/
private theorem val_parity_pair {m : ℕ} [NeZero m] (k s : ZMod m) (hk : k ≠ s ∨ m % 2 = 0) :
    decide ((k - s).val % 2 = 0) ≠ decide ((k - 1 - s).val % 2 = 0) := by
  have hm0 : 0 < m := NeZero.pos m
  have e : k - 1 - s = (k - s) - 1 := by ring
  rw [e]
  generalize hd : k - s = d
  by_cases hd0 : d = 0
  · subst hd0
    have hks : k = s := sub_eq_zero.1 hd
    have hm2 : m % 2 = 0 := by
      rcases hk with h | h
      · exact absurd hks h
      · exact h
    have hneg : ((m - 1 : ℕ) : ZMod m) = 0 - 1 := by
      rw [Nat.cast_sub (show 1 ≤ m by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
    have hval : ((0 : ZMod m) - 1).val = m - 1 := by
      rw [← hneg, ZMod.val_natCast, Nat.mod_eq_of_lt (show m - 1 < m by omega)]
    rw [hval, ZMod.val_zero]
    have hodd : (m - 1) % 2 ≠ 0 := by omega
    simp [hodd]
  · have ht : d.val ≠ 0 := fun h => hd0 ((ZMod.val_eq_zero d).1 h)
    have hd1 : (d - 1).val = d.val - 1 := by
      have : d - 1 = ((d.val - 1 : ℕ) : ZMod m) := by
        rw [Nat.cast_sub (show 1 ≤ d.val by omega), Nat.cast_one, ZMod.natCast_zmod_val]
      rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (show d.val - 1 < m by
        have := ZMod.val_lt d
        omega)]
    rw [hd1]
    by_cases hc : d.val % 2 = 0
    · have hc' : ¬ ((d.val - 1) % 2 = 0) := by omega
      simp [hc, hc']
    · have hc' : (d.val - 1) % 2 = 0 := by omega
      simp [hc, hc']

/-- Bits of the edges `s(φ j, φ (j + 1))`: edge `j` gets the parity of `j - s`. -/
private theorem exists_run_bits {m : ℕ} [NeZero m] (hm : 3 ≤ m) {φ : ZMod m → V}
    (hinj : Function.Injective φ) (s : ZMod m) :
    ∃ b : Sym2 V → Bool, ∀ j : ZMod m, b s(φ j, φ (j + 1)) = decide ((j - s).val % 2 = 0) := by
  classical
  refine ⟨fun e => decide (∃ j : ZMod m, e = s(φ j, φ (j + 1)) ∧ (j - s).val % 2 = 0),
    fun j => ?_⟩
  refine decide_eq_decide.mpr ⟨fun hj' => ?_, fun hpar => ⟨j, rfl, hpar⟩⟩
  obtain ⟨j', hj'', hpar⟩ := hj'
  obtain rfl := cyc_edge_index hm hinj hj''
  exact hpar

/-- At a vertex `φ k` of a cycle run, the two edges have different bits, unless `k = s` and
`m` is odd. -/
private theorem run_bits_ne {m : ℕ} [NeZero m] {φ : ZMod m → V}
    {b : Sym2 V → Bool} {s : ZMod m}
    (hb : ∀ j : ZMod m, b s(φ j, φ (j + 1)) = decide ((j - s).val % 2 = 0))
    {k : ZMod m} (hk : k ≠ s ∨ m % 2 = 0) :
    b s(φ k, φ (k + 1)) ≠ b s(φ k, φ (k - 1)) := by
  have hb' : b s(φ k, φ (k - 1)) = decide ((k - 1 - s).val % 2 = 0) := by
    rw [Sym2.eq_swap, show φ k = φ (k - 1 + 1) by rw [sub_add_cancel], hb (k - 1)]
  rw [hb k, hb']
  exact val_parity_pair k s hk

/-- A cycle on `U` gives a run of its edges in every simple graph containing it. -/
theorem IsCycleOn.exists_cycRun (h : IsCycleOn C U) {K : SimpleGraph V} (hCK : C ≤ K) :
    ∃ (m : ℕ) (φ : ZMod m → V) (ε : ZMod m → Sym2 V), 3 ≤ m ∧ CycRun (ofSimpleGraph K) φ ε ∧
      Set.range φ = U ∧ Set.range ε = C.edgeSet := by
  obtain ⟨m, φ, hm, hinj, hrange, hadj⟩ := h
  have : NeZero m := ⟨by omega⟩
  refine ⟨m, φ, fun i => s(φ i, φ (i + 1)), hm,
    ⟨hinj, fun i j hij => cyc_edge_index hm hinj hij, fun i => ?_⟩, hrange, ?_⟩
  · exact (Graph.ofSimpleGraph_isLink_iff K _ _ _).2
      ⟨rfl, (SimpleGraph.mem_edgeSet K).2 (hCK ((hadj (φ i) (φ (i + 1))).2
        ⟨i, Or.inl ⟨rfl, rfl⟩⟩))⟩
  · ext e
    induction e using Sym2.ind
    rename_i x y
    simp only [Set.mem_range, SimpleGraph.mem_edgeSet, hadj]
    constructor
    · rintro ⟨i, hi⟩
      rcases Sym2.eq_iff.1 hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨i, Or.inl ⟨h1.symm, h2.symm⟩⟩
      · exact ⟨i, Or.inr ⟨h1.symm, h2.symm⟩⟩
    · rintro ⟨i, hi | hi⟩
      · exact ⟨i, by rw [hi.1, hi.2]⟩
      · exact ⟨i, by rw [hi.1, hi.2]; exact Sym2.eq_swap⟩

theorem IsCycleOn.ncard_neighborSet (h : IsCycleOn C U) (v : V) (hv : v ∈ U) :
    (C.neighborSet v).ncard = 2 := by
  obtain ⟨m, φ, hm, hinj, hrange, hadj⟩ := h
  have : NeZero m := ⟨by omega⟩
  have hv' : v ∈ Set.range φ := by
    rw [hrange]
    exact hv
  obtain ⟨k, rfl⟩ := hv'
  rw [neighborSet_run hinj hadj k]
  apply Set.ncard_pair
  intro h2
  have hk2 : k + 1 = k - 1 := hinj h2
  exact two_ne_zero_of_run hm (by push_cast; linear_combination hk2)

theorem IsCycleOn.neighborSet_eq_empty (h : IsCycleOn C U) (v : V) (hv : v ∉ U) :
    C.neighborSet v = ∅ := by
  obtain ⟨m, φ, hm, hinj, hrange, hadj⟩ := h
  ext x
  simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
  intro hvx
  obtain ⟨k, hk⟩ := run_vertex_of_adj hadj hvx
  exact hv (by rw [← hrange]; exact ⟨k, hk⟩)

/-- The edges of an even cycle have alternating bits. -/
theorem IsCycleOn.exists_bits (h : IsCycleOn C U) (heven : Even U.ncard) :
    ∃ b : Sym2 V → Bool, ∀ v x y, C.Adj v x → C.Adj v y → x ≠ y → b s(v, x) ≠ b s(v, y) := by
  obtain ⟨m, φ, hm, hinj, hrange, hadj⟩ := h
  have : NeZero m := ⟨by omega⟩
  have hcard : U.ncard = m := by
    rw [← hrange, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
      Nat.card_zmod]
  have hmeven : m % 2 = 0 := Nat.even_iff.mp (by rw [← hcard]; exact heven)
  obtain ⟨b, hb⟩ := exists_run_bits hm hinj 0
  refine ⟨b, fun v x y hvx hvy hxy => ?_⟩
  obtain ⟨k, rfl⟩ := run_vertex_of_adj hadj hvx
  have hx := (adj_run_iff hinj hadj k x).1 hvx
  have hy := (adj_run_iff hinj hadj k y).1 hvy
  have key := run_bits_ne hb (k := k) (Or.inr hmeven)
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · exact key
  · exact key.symm
  · exact absurd rfl hxy

/-- The edges of an odd cycle have bits alternating everywhere except at one chosen vertex, where
the two edges have equal bits. -/
theorem IsCycleOn.exists_bits_odd (h : IsCycleOn C U) (hodd : Odd U.ncard) {a : V} (ha : a ∈ U) :
    ∃ b : Sym2 V → Bool,
      (∀ v x y, v ≠ a → C.Adj v x → C.Adj v y → x ≠ y → b s(v, x) ≠ b s(v, y)) ∧
      ∀ x y, C.Adj a x → C.Adj a y → b s(a, x) = b s(a, y) := by
  obtain ⟨m, φ, hm, hinj, hrange, hadj⟩ := h
  have : NeZero m := ⟨by omega⟩
  have hcard : U.ncard = m := by
    rw [← hrange, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
      Nat.card_zmod]
  have hmodd : m % 2 = 1 := Nat.odd_iff.mp (by rw [← hcard]; exact hodd)
  have ha' : a ∈ Set.range φ := by
    rw [hrange]
    exact ha
  obtain ⟨i0, rfl⟩ := ha'
  obtain ⟨b, hb⟩ := exists_run_bits hm hinj i0
  refine ⟨b, fun v x y hva hvx hvy hxy => ?_, fun x y hx hy => ?_⟩
  · obtain ⟨k, rfl⟩ := run_vertex_of_adj hadj hvx
    have hk : k ≠ i0 := fun hk => hva (by rw [hk])
    have key := run_bits_ne hb (k := k) (Or.inl hk)
    have hx := (adj_run_iff hinj hadj k x).1 hvx
    have hy := (adj_run_iff hinj hadj k y).1 hvy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact key
    · exact key.symm
    · exact absurd rfl hxy
  · have hbt : ∀ z, C.Adj (φ i0) z → b s(φ i0, z) = true := by
      intro z hz
      rcases (adj_run_iff hinj hadj i0 z).1 hz with rfl | rfl
      · rw [hb i0]
        simp
      · rw [Sym2.eq_swap, show φ i0 = φ (i0 - 1 + 1) by rw [sub_add_cancel], hb (i0 - 1)]
        have hneg : i0 - 1 - i0 = ((m - 1 : ℕ) : ZMod m) := by
          rw [Nat.cast_sub (show 1 ≤ m by omega), ZMod.natCast_self, Nat.cast_one]
          ring
        rw [hneg, ZMod.val_natCast, Nat.mod_eq_of_lt (show m - 1 < m by omega)]
        have hev : (m - 1) % 2 = 0 := by omega
        simp [hev]
    rw [hbt x hx, hbt y hy]

theorem IsCycleOn.two_le_cut (h : IsCycleOn C U) {A : Set V} {u v : V}
    (hu : u ∈ U) (hv : v ∈ U) (huA : u ∈ A) (hvA : v ∉ A) :
    2 ≤ {e ∈ C.edgeSet | ∃ x ∈ A, ∃ y ∉ A, e = s(x, y)}.ncard := by
  obtain ⟨m, φ, ε, hm, hrun, hrange, hedge⟩ := h.exists_cycRun (le_refl C)
  have : NeZero m := ⟨by omega⟩
  have hu' : u ∈ Set.range φ := by
    rw [hrange]
    exact hu
  have hv' : v ∈ Set.range φ := by
    rw [hrange]
    exact hv
  obtain ⟨i, rfl⟩ := hu'
  obtain ⟨j, rfl⟩ := hv'
  obtain ⟨a, b, hab, ha, hb⟩ := hrun.two_cut_edges huA hvA
  have key : ∀ e ∈ (ofSimpleGraph C).edgeBoundary A,
      e ∈ {e ∈ C.edgeSet | ∃ x ∈ A, ∃ y ∉ A, e = s(x, y)} := by
    rintro e ⟨x, hx, y, hy, hl⟩
    obtain ⟨h1, hE⟩ := (Graph.ofSimpleGraph_isLink_iff C e x y).1 hl
    exact ⟨hE, x, hx, y, hy, h1⟩
  have hsub : ({ε a, ε b} : Set (Sym2 V)) ⊆
      {e ∈ C.edgeSet | ∃ x ∈ A, ∃ y ∉ A, e = s(x, y)} := by
    intro e he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl
    · exact key _ ha
    · exact key _ hb
  have hfinS : {e ∈ C.edgeSet | ∃ x ∈ A, ∃ y ∉ A, e = s(x, y)}.Finite :=
    (Set.finite_range ε).subset (fun e he => by
      rw [hedge]
      exact he.1)
  calc 2 = ({ε a, ε b} : Set (Sym2 V)).ncard := (Set.ncard_pair (hrun.edge_inj.ne hab)).symm
    _ ≤ _ := Set.ncard_le_ncard hsub hfinS

/-- A cycle on `U` has girth `|U|`. -/
theorem IsCycleOn.le_egirth (h : IsCycleOn C U) :
    (U.ncard : ℕ∞) ≤ C.egirth := by
  classical
  have hn : ∀ x ∈ U, (C.neighborSet x).ncard = 2 := fun x hx => h.ncard_neighborSet x hx
  obtain ⟨m, φ, hm, hinj, hrange, hadj⟩ := h
  have : NeZero m := ⟨by omega⟩
  rw [SimpleGraph.le_egirth]
  intro a w hw
  -- every vertex of the cycle lies in `U`
  have hsupU : ∀ x ∈ w.support, x ∈ U := by
    intro x hx
    have hne : (w.toSubgraph.neighborSet x).ncard ≠ 0 := by
      rw [hw.ncard_neighborSet_toSubgraph_eq_two hx]
      norm_num
    obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero hne
    have hC : C.Adj x y := w.toSubgraph.adj_sub hy
    obtain ⟨k, rfl⟩ := run_vertex_of_adj hadj hC
    rw [← hrange]
    exact ⟨k, rfl⟩
  -- the support is closed under the adjacency of `C`, since both sides have two neighbours
  have hclos : ∀ x ∈ w.support, ∀ y, C.Adj x y → y ∈ w.support := by
    intro x hx y hxy
    have hsub : w.toSubgraph.neighborSet x ⊆ C.neighborSet x := fun z hz =>
      w.toSubgraph.adj_sub hz
    have hfinN : (C.neighborSet x).Finite :=
      Set.finite_of_ncard_ne_zero (by rw [hn x (hsupU x hx)]; norm_num)
    have heq : w.toSubgraph.neighborSet x = C.neighborSet x :=
      Set.eq_of_subset_of_ncard_le hsub
        (le_of_eq (by rw [hn x (hsupU x hx), hw.ncard_neighborSet_toSubgraph_eq_two hx])) hfinN
    have hy : y ∈ w.toSubgraph.neighborSet x := by
      rw [heq]
      exact hxy
    exact SimpleGraph.Walk.mem_support_of_adj_toSubgraph ((w.toSubgraph.adj_comm x y).1 hy)
  have haU : a ∈ Set.range φ := by
    rw [hrange]
    exact hsupU a w.start_mem_support
  obtain ⟨i0, hi0⟩ := haU
  have hall : ∀ n : ℕ, φ (i0 + n) ∈ w.support := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, add_zero, hi0]
      exact w.start_mem_support
    | succ n ih =>
      have hadjn : C.Adj (φ (i0 + n)) (φ (i0 + n + 1)) :=
        (hadj (φ (i0 + n)) (φ (i0 + n + 1))).2 ⟨i0 + n, Or.inl ⟨rfl, rfl⟩⟩
      have hstep := hclos _ ih _ hadjn
      rwa [show i0 + ((n + 1 : ℕ) : ZMod m) = i0 + n + 1 by push_cast; ring]
  have htail : ∀ x ∈ w.support, x ∈ w.support.tail := by
    intro x hx
    rcases (SimpleGraph.Walk.mem_support_iff w).1 hx with rfl | hx'
    · exact SimpleGraph.Walk.end_mem_tail_support (p := w) hw.not_nil
    · exact hx'
  have hUsub : U ⊆ ↑(w.support.tail.toFinset) := by
    intro x hx
    rw [← hrange] at hx
    obtain ⟨k, rfl⟩ := hx
    have hk : φ (i0 + (((k - i0).val : ℕ) : ZMod m)) ∈ w.support := hall _
    have hik : i0 + (k - i0) = k := by ring
    rw [ZMod.natCast_zmod_val, hik] at hk
    rw [Finset.mem_coe, List.mem_toFinset]
    exact htail _ hk
  have hcardle : U.ncard ≤ w.support.tail.toFinset.card :=
    calc U.ncard ≤ (↑(w.support.tail.toFinset) : Set V).ncard :=
          Set.ncard_le_ncard hUsub (Finset.finite_toSet _)
      _ = w.support.tail.toFinset.card := Set.ncard_coe_finset _
  have hlen : w.support.tail.toFinset.card = w.length := by
    rw [List.toFinset_card_of_nodup hw.support_nodup, List.length_tail, w.length_support,
      Nat.add_sub_cancel]
  exact_mod_cast (hcardle.trans hlen.le)

end SimpleGraph

end MECD.Section8
