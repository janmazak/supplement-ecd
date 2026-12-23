module

public import MECD.PinchECD
public import MECD.External.Alspach
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-!
# Regular graphs with a cut vertex and ecd index `k + 1`: the decomposition

For every `k ≥ 3`: `m` copies of `K_{2k+1}` with `s` edges subdivided in each, where `s = 1`,
`m = k` for odd `k` and `s = 2`, `m = k / 2` for even `k`, all subdivision vertices identified.
Alspach's conjecture (Bryant, Horsley and Pettersson) supplies the cycles of `K_{2k+1}`.
-/

namespace MECD

open Graph

/-! ### Auxiliary lemmas -/

section Helpers

variable {V : Type*} [Finite V]

/-- At most two edges of a cycle contain a given vertex. -/
theorem cycle_edges_at_vertex_ncard_le {G : SimpleGraph V} {u : V} {C : G.Walk u u}
    (hC : C.IsCycle) (a : V) : {f : Sym2 V | f ∈ C.edges ∧ a ∈ f}.ncard ≤ 2 := by
  classical
  by_cases ha : a ∈ C.support
  · have hsub : {f : Sym2 V | f ∈ C.edges ∧ a ∈ f} ⊆
        (fun y => s(a, y)) '' (C.toSubgraph.neighborSet a) := by
      rintro f ⟨hf, haf⟩
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp haf
      refine ⟨y, ?_, rfl⟩
      exact SimpleGraph.Subgraph.mem_edgeSet.mp ((C.mem_edges_toSubgraph).mpr hf)
    calc {f : Sym2 V | f ∈ C.edges ∧ a ∈ f}.ncard
        ≤ ((fun y => s(a, y)) '' (C.toSubgraph.neighborSet a)).ncard :=
          Set.ncard_le_ncard hsub
      _ ≤ (C.toSubgraph.neighborSet a).ncard := Set.ncard_image_le
      _ = 2 := hC.ncard_neighborSet_toSubgraph_eq_two ha
  · have hempty : {f : Sym2 V | f ∈ C.edges ∧ a ∈ f} = ∅ := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hf haf
      exact ha (SimpleGraph.Walk.mem_support_of_mem_edges hf haf)
    rw [hempty, Set.ncard_empty]
    exact Nat.zero_le 2

/-- A cycle of length at least five has an edge avoiding two prescribed vertices. -/
theorem exists_edge_avoiding_pair {G : SimpleGraph V} {u : V} {C : G.Walk u u}
    (hC : C.IsCycle) (hlen : 5 ≤ C.length) (p q : V) :
    ∃ f ∈ C.edges, p ∉ f ∧ q ∉ f := by
  classical
  by_contra hcon
  have hcov : ∀ f ∈ C.edges, p ∈ f ∨ q ∈ f := by
    intro f hf
    by_contra h
    exact hcon ⟨f, hf, not_or.mp h⟩
  have hsub : (C.edges.toFinset : Set (Sym2 V)) ⊆
      {f : Sym2 V | f ∈ C.edges ∧ p ∈ f} ∪ {f : Sym2 V | f ∈ C.edges ∧ q ∈ f} := by
    intro f hf
    have hf' : f ∈ C.edges := List.mem_toFinset.mp hf
    rcases hcov f hf' with h | h
    · exact Or.inl ⟨hf', h⟩
    · exact Or.inr ⟨hf', h⟩
  have hcard : (C.edges.toFinset : Set (Sym2 V)).ncard = C.length := by
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hC.edges_nodup,
      SimpleGraph.Walk.length_edges]
  have h1 := Set.ncard_le_ncard hsub
  have h2 := Set.ncard_union_le {f : Sym2 V | f ∈ C.edges ∧ p ∈ f}
    {f : Sym2 V | f ∈ C.edges ∧ q ∈ f}
  have h3 := cycle_edges_at_vertex_ncard_le hC p
  have h4 := cycle_edges_at_vertex_ncard_le hC q
  omega

end Helpers

section CopyHelpers

/-- The `i`-th copy embedding of `K` into `copies m K`. -/
def copyHom {m : ℕ} {U : Type*} (K : SimpleGraph U) (i : Fin m) : K →g copies m K where
  toFun y := (i, y)
  map_rel' h := ⟨rfl, h⟩

theorem copyHom_injective {m : ℕ} {U : Type*} (K : SimpleGraph U) (i : Fin m) :
    Function.Injective (copyHom K i) :=
  fun _ _ h => congrArg Prod.snd h

theorem exists_mem_sym2 {α : Type*} (g : Sym2 α) : ∃ y, y ∈ g :=
  Sym2.ind (f := fun z => ∃ y, y ∈ z) (fun x _ => ⟨x, Sym2.mem_mk_left x _⟩) g

theorem nat_digits_unique {s a a' i i' : ℕ} (hs : 0 < s) (ha : a < s) (ha' : a' < s)
    (h : a + i * s = a' + i' * s) : a = a' ∧ i = i' := by
  have hdiv : ∀ b j : ℕ, b < s → (b + j * s) / s = j := fun b j hb => by
    rw [Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hb, zero_add]
  have hmod : ∀ b j : ℕ, b < s → (b + j * s) % s = b := fun b j hb => by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  constructor
  · have h1 := hmod a i ha
    rw [h, hmod a' i' ha'] at h1
    exact h1.symm
  · have h1 := hdiv a i ha
    rw [h, hdiv a' i' ha'] at h1
    exact h1.symm

theorem sym2_map_copy_inj {m : ℕ} {U : Type*} {K : SimpleGraph U} (i i' : Fin m) (g g' : Sym2 U)
    (h : Sym2.map (copyHom K i) g = Sym2.map (copyHom K i') g') : i = i' ∧ g = g' := by
  obtain ⟨y, hy⟩ := exists_mem_sym2 g
  have hmem : (i, y) ∈ Sym2.map (copyHom K i') g' := by
    rw [← h]
    exact Sym2.mem_map.mpr ⟨y, hy, rfl⟩
  obtain ⟨z, _, hz⟩ := Sym2.mem_map.mp hmem
  have hii : i = i' := (congrArg Prod.fst hz).symm
  subst hii
  exact ⟨rfl, Sym2.map.injective (copyHom_injective K i) h⟩

theorem copy_walk_edges_iff {m : ℕ} {U : Type*} {K : SimpleGraph U} {u : U} (p : K.Walk u u)
    (i i' : Fin m) (g : Sym2 U) :
    Sym2.map (copyHom K i') g ∈ (p.map (copyHom K i)).edges ↔ i' = i ∧ g ∈ p.edges := by
  rw [SimpleGraph.Walk.edges_map, List.mem_map]
  constructor
  · rintro ⟨g', hg', hgg⟩
    obtain ⟨hii, rfl⟩ := sym2_map_copy_inj i i' g' g hgg
    exact ⟨hii.symm, hg'⟩
  · rintro ⟨rfl, hg⟩
    exact ⟨g, hg, rfl⟩

theorem copy_walk_support_fst {m : ℕ} {U : Type*} {K : SimpleGraph U} {u : U} (p : K.Walk u u)
    (i : Fin m) {z : Fin m × U} (hz : z ∈ (p.map (copyHom K i)).support) : z.1 = i := by
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
  obtain ⟨y, _, rfl⟩ := hz
  rfl

theorem copy_walk_isCycle {m : ℕ} {U : Type*} {K : SimpleGraph U} {u : U} {p : K.Walk u u}
    (hp : p.IsCycle) (i : Fin m) : (p.map (copyHom K i)).IsCycle :=
  (SimpleGraph.Walk.isCycle_map_iff_of_injective (copyHom_injective K i)).mpr hp

theorem copy_walk_length {m : ℕ} {U : Type*} {K : SimpleGraph U} {u : U} (p : K.Walk u u)
    (i : Fin m) : (p.map (copyHom K i)).length = p.length := by
  simp

theorem copy_mem_edgeSet {m : ℕ} {U : Type*} {K : SimpleGraph U} (i : Fin m) {g : Sym2 U}
    (hg : g ∈ K.edgeSet) : Sym2.map (copyHom K i) g ∈ (copies m K).edgeSet := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, g = s(a, b) :=
    Sym2.ind (f := fun z => ∃ a b, z = s(a, b)) (fun x y => ⟨x, y, rfl⟩) g
  rw [SimpleGraph.mem_edgeSet] at hg
  rw [Sym2.map_mk, SimpleGraph.mem_edgeSet]
  exact ⟨rfl, hg⟩

end CopyHelpers

/-- Alspach's theorem (external axiom) for `K_{2k+1}`, with prescribed cycle lengths in
`[3, 2k+1]` summing to `k (2k+1)`, gives `k + 1` cycles of those lengths covering each edge once. -/
theorem exists_cycles_of_lengths (k : ℕ) (hk : 1 ≤ k) (ℓ : Fin (k + 1) → ℕ)
    (hlo : ∀ i, 3 ≤ ℓ i) (hhi : ∀ i, ℓ i ≤ 2 * k + 1) (hsum : ∑ i, ℓ i = k * (2 * k + 1)) :
    ∃ (x : Fin (k + 1) → Fin (2 * k + 1))
      (w : ∀ i, (⊤ : SimpleGraph (Fin (2 * k + 1))).Walk (x i) (x i)),
      (∀ i, (w i).IsCycle) ∧
      (∀ f ∈ (⊤ : SimpleGraph (Fin (2 * k + 1))).edgeSet, ∃ i, f ∈ (w i).edges) ∧
      (∀ i i' f, f ∈ (w i).edges → f ∈ (w i').edges → i = i') ∧
      ∀ i, (w i).length = ℓ i := by
  classical
  have hLlen : (List.ofFn ℓ).length = k + 1 := List.length_ofFn
  have hLget : ∀ i : Fin (List.ofFn ℓ).length,
      (List.ofFn ℓ).get i = ℓ (Fin.cast hLlen i) := fun i => List.get_ofFn ℓ i
  have hN : (2 * k + 1) * (2 * k + 1 - 1) / 2 = k * (2 * k + 1) := by
    rw [show 2 * k + 1 - 1 = 2 * k by omega,
      show (2 * k + 1) * (2 * k) = 2 * (k * (2 * k + 1)) by ring]
    exact Nat.mul_div_cancel_left _ (by omega)
  obtain ⟨D, hCount, hLen⟩ :=
    SimpleECD.External.alspach_complete_cycleDecomposition (2 * k + 1)
      (odd_two_mul_add_one k) (by omega) (List.ofFn ℓ)
      (fun i => by rw [hLget i]; exact hlo _)
      (fun i => by rw [hLget i]; exact hhi _)
      (by rw [List.sum_ofFn, hsum, hN])
  have hD : D.cycleCount = k + 1 := hCount.trans hLlen
  refine ⟨fun i => (D.cycle (Fin.cast hD.symm i)).start,
    fun i => (D.cycle (Fin.cast hD.symm i)).walk, fun i => (D.cycle _).isCycle, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨j, hj⟩ := D.edge_cover f hf
    refine ⟨Fin.cast hD j, ?_⟩
    have hjj : Fin.cast hD.symm (Fin.cast hD j) = j := Fin.ext rfl
    show f ∈ (D.cycle (Fin.cast hD.symm (Fin.cast hD j))).walk.edges
    rw [hjj]
    exact List.mem_toFinset.mp hj
  · intro i i' f hi hi'
    by_contra hne
    have hne' : Fin.cast hD.symm i ≠ Fin.cast hD.symm i' :=
      fun h => hne (Fin.ext (by have := congrArg Fin.val h; simpa using this))
    exact Finset.disjoint_left.mp (D.edge_disjoint _ _ hne')
      (List.mem_toFinset.mpr hi) (List.mem_toFinset.mpr hi')
  · intro i
    show (D.cycle (Fin.cast hD.symm i)).length = ℓ i
    have h := hLen (Fin.cast hLlen.symm i)
    have hj : Fin.cast hCount.symm (Fin.cast hLlen.symm i) = Fin.cast hD.symm i := Fin.ext rfl
    rw [hj] at h
    rw [h, hLget, show Fin.cast hLlen (Fin.cast hLlen.symm i) = i from Fin.ext rfl]

/-- The decomposition of one copy: `K_{2k+1}` has a decomposition into `k + 1` cycles, exactly `s`
of them odd, and `s` pairwise disjoint edges, one on each odd cycle. -/
theorem complete_cycles_with_marked_edges (k s : ℕ) (hk : 3 ≤ k)
    (hs : (Odd k ∧ s = 1) ∨ (Even k ∧ s = 2)) :
    ∃ (x : Fin (k + 1) → Fin (2 * k + 1))
      (w : ∀ i, (⊤ : SimpleGraph (Fin (2 * k + 1))).Walk (x i) (x i))
      (j : Fin s → Fin (k + 1)) (e : Fin s → Sym2 (Fin (2 * k + 1))),
      (∀ i, (w i).IsCycle) ∧
      (∀ f ∈ (⊤ : SimpleGraph (Fin (2 * k + 1))).edgeSet, ∃ i, f ∈ (w i).edges) ∧
      (∀ i i' f, f ∈ (w i).edges → f ∈ (w i').edges → i = i') ∧
      Function.Injective j ∧ (∀ i, Odd (w i).length ↔ i ∈ Set.range j) ∧
      (∀ a, e a ∈ (w (j a)).edges) ∧ (∀ a b y, y ∈ e a → y ∈ e b → a = b) := by
  rcases hs with ⟨hodd, rfl⟩ | ⟨heven, rfl⟩
  · -- `s = 1`: one odd cycle of length `k`; the other `k` cycles have length `2k`
    have hsum : ∑ i : Fin (k + 1), (if i.val = 0 then k else 2 * k) = k * (2 * k + 1) := by
      rw [Fin.sum_univ_succ]
      simp [Finset.sum_const]
      ring
    obtain ⟨x, w, hcyc, hcov, hdisj, hlen⟩ := exists_cycles_of_lengths k (by omega)
      (fun i => if i.val = 0 then k else 2 * k)
      (fun i => by split_ifs <;> omega)
      (fun i => by split_ifs <;> omega) hsum
    have hlen' : ∀ i : Fin (k + 1), (w i).length = if i.val = 0 then k else 2 * k := hlen
    obtain ⟨i0, hi0⟩ : ∃ i0 : Fin (k + 1), i0.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
    obtain ⟨f0, hf0⟩ := List.exists_mem_of_length_pos
      (show 0 < (w i0).edges.length by
        rw [SimpleGraph.Walk.length_edges, hlen', ite_eq_left hi0]; omega)
    obtain ⟨j, hj⟩ : ∃ j : Fin 1 → Fin (k + 1), ∀ a, j a = i0 :=
      ⟨fun _ => i0, fun _ => rfl⟩
    refine ⟨x, w, j, fun _ => f0, hcyc, hcov, hdisj, fun a b _ => Subsingleton.elim a b,
      ?_, ?_, ?_⟩
    · intro i
      have hrange : i ∈ Set.range j ↔ i.val = 0 := by
        constructor
        · rintro ⟨a, rfl⟩
          rw [hj]
          exact hi0
        · intro h
          exact ⟨0, by rw [hj]; exact Fin.ext (by omega)⟩
      rw [hlen' i, hrange]
      by_cases h0 : i.val = 0
      · rw [ite_eq_left h0]
        exact iff_of_true hodd h0
      · rw [ite_eq_right h0]
        exact iff_of_false (by rw [Nat.odd_iff]; omega) h0
    · intro a
      show f0 ∈ (w (j a)).edges
      rw [hj]
      exact hf0
    · intro a b y _ _
      exact Subsingleton.elim a b
  · -- `s = 2`: two odd cycles of lengths `k + 1` and `2k - 1`; the others have length `2k`
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have hev : (n + 1) % 2 = 0 := by
      obtain ⟨r, hr⟩ := heven
      omega
    have hsum : ∑ i : Fin (n + 1 + 1), (if i.val = 0 then n + 1 + 1 else
        if i.val = 1 then 2 * n + 1 else 2 * (n + 1)) = (n + 1) * (2 * (n + 1) + 1) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp [Finset.sum_const]
      ring
    obtain ⟨x, w, hcyc, hcov, hdisj, hlen⟩ := exists_cycles_of_lengths (n + 1) (by omega)
      (fun i => if i.val = 0 then n + 1 + 1 else if i.val = 1 then 2 * n + 1 else 2 * (n + 1))
      (fun i => by split_ifs <;> omega)
      (fun i => by split_ifs <;> omega) hsum
    have hlen' : ∀ i : Fin (n + 1 + 1), (w i).length =
        if i.val = 0 then n + 1 + 1 else if i.val = 1 then 2 * n + 1 else 2 * (n + 1) := hlen
    obtain ⟨i0, hi0⟩ : ∃ i0 : Fin (n + 1 + 1), i0.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
    obtain ⟨i1, hi1⟩ : ∃ i1 : Fin (n + 1 + 1), i1.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
    obtain ⟨f0, hf0⟩ := List.exists_mem_of_length_pos
      (show 0 < (w i0).edges.length by
        rw [SimpleGraph.Walk.length_edges, hlen', ite_eq_left hi0]; omega)
    have hl1 : (w i1).length = 2 * n + 1 := by
      rw [hlen', ite_eq_right (show ¬ i1.val = 0 by omega), ite_eq_left hi1]
    obtain ⟨p, q, hpq⟩ : ∃ p q : Fin (2 * (n + 1) + 1), f0 = s(p, q) :=
      Sym2.ind (f := fun z => ∃ p q, z = s(p, q)) (fun x y => ⟨x, y, rfl⟩) f0
    obtain ⟨f1, hf1, hp1, hq1⟩ := exists_edge_avoiding_pair (hcyc i1)
      (by rw [hl1]; omega) p q
    obtain ⟨j, hj⟩ : ∃ j : Fin 2 → Fin (n + 1 + 1), ∀ a, (j a).val = a.val :=
      ⟨fun a => ⟨a.val, lt_of_lt_of_le a.isLt (by omega)⟩, fun _ => rfl⟩
    obtain ⟨e, he⟩ : ∃ e : Fin 2 → Sym2 (Fin (2 * (n + 1) + 1)),
        ∀ a, e a = if a.val = 0 then f0 else f1 := ⟨_, fun _ => rfl⟩
    have hmark : ∀ a, e a ∈ (w (j a)).edges := by
      intro a
      rw [he a]
      by_cases ha : a.val = 0
      · rw [ite_eq_left ha]
        have hja : j a = i0 := Fin.ext (by rw [hj, hi0]; exact ha)
        rw [hja]
        exact hf0
      · rw [ite_eq_right ha]
        have hja : j a = i1 := Fin.ext (by rw [hj, hi1]; have := a.isLt; omega)
        rw [hja]
        exact hf1
    have hsep' : ∀ a b : Fin 2, ∀ y, y ∈ e a → y ∈ e b → a = b := by
      intro a b y ha hb
      rw [he a] at ha
      rw [he b] at hb
      have ha2 := a.isLt
      have hb2 := b.isLt
      by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
      · exact Fin.ext (by omega)
      · exfalso
        rw [ite_eq_left ha0, hpq] at ha
        rw [ite_eq_right hb0] at hb
        rcases Sym2.mem_iff.mp ha with rfl | rfl
        · exact hp1 hb
        · exact hq1 hb
      · exfalso
        rw [ite_eq_right ha0] at ha
        rw [ite_eq_left hb0, hpq] at hb
        rcases Sym2.mem_iff.mp hb with rfl | rfl
        · exact hp1 ha
        · exact hq1 ha
      · exact Fin.ext (by omega)
    have hrange : ∀ i : Fin (n + 1 + 1), i ∈ Set.range j ↔ i.val < 2 := by
      intro i
      constructor
      · rintro ⟨a, rfl⟩
        rw [hj]
        exact a.isLt
      · intro hi
        exact ⟨⟨i.val, hi⟩, Fin.ext (hj _)⟩
    have hodd_iff : ∀ i : Fin (n + 1 + 1), Odd (w i).length ↔ i ∈ Set.range j := by
      intro i
      rw [hlen' i, hrange i, Nat.odd_iff]
      split_ifs with h0 h1 <;> omega
    refine ⟨x, w, j, e, hcyc, hcov, hdisj, ?_, hodd_iff, hmark, hsep'⟩
    intro a b h
    apply Fin.ext
    have h' := congrArg Fin.val h
    rw [hj, hj] at h'
    exact h'

/-- The `(k + 1)`-ecd: `m` copies of `K_{2k+1}`, `s` edges subdivided in each, `m * s = k`. -/
theorem exists_pinched_complete_hasKECD (k s m : ℕ) (hk : 3 ≤ k)
    (hs : (Odd k ∧ s = 1) ∨ (Even k ∧ s = 2)) (hm : m * s = k) :
    ∃ M, IsEdgeMatching (copies m (⊤ : SimpleGraph (Fin (2 * k + 1)))) M ∧ M.ncard = k ∧
      (∀ i : Fin m, ∃ e ∈ M, ∃ y, (i, y) ∈ e) ∧
      (ofSimpleGraph (pinch (copies m (⊤ : SimpleGraph (Fin (2 * k + 1)))) M)).HasKECD (k + 1) := by
  classical
  obtain ⟨x, w, j, e, hcyc, hcov, hdisj, hinj, hodd, hmark, hsep⟩ :=
    complete_cycles_with_marked_edges k s hk hs
  have hs1 : 0 < s := by rcases hs with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega
  have hsk : s ≤ k + 1 := by rcases hs with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega
  -- a colour permutation sending the index of the `a`-th marked cycle to `a`
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair j (fun a : Fin s => Fin.castLE hsk a) hinj
    (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))
  have hτ' : ∀ a : Fin s, τ (j a) = Fin.castLE hsk a := hτ
  -- in copy `i`, cycle `t` gets colour `τ t + i s`
  open Fin.NatCast in
  obtain ⟨col, hcol⟩ : ∃ col : Fin m → Fin (k + 1) → Fin (k + 1),
      ∀ i t, col i t = τ t + (Nat.cast (i.val * s) : Fin (k + 1)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨ψ⟩ : Nonempty (Fin (m * (k + 1)) ≃ Fin m × Fin (k + 1)) := ⟨finProdFinEquiv.symm⟩
  have hbound : ∀ (i : Fin m) (a : Fin s), a.val + i.val * s < k + 1 := by
    intro i a
    have h1 : (i.val + 1) * s ≤ m * s :=
      Nat.mul_le_mul_right s (show i.val + 1 ≤ m from i.isLt)
    have h2 : (i.val + 1) * s = i.val * s + s := by ring
    have h3 := a.isLt
    omega
  have hcol_val : ∀ (i : Fin m) (a : Fin s), (col i (j a)).val = a.val + i.val * s := by
    intro i a
    have hI : i.val * s < k + 1 := lt_of_le_of_lt (Nat.le_add_left _ _) (hbound i a)
    rw [hcol, hτ', Fin.val_add, Fin.val_natCast, Fin.val_castLE, Nat.mod_eq_of_lt hI,
      Nat.mod_eq_of_lt (hbound i a)]
  have hcol_inj : ∀ (i i' : Fin m) (a a' : Fin s),
      col i (j a) = col i' (j a') → i = i' ∧ a = a' := by
    intro i i' a a' h
    have hv := congrArg Fin.val h
    rw [hcol_val, hcol_val] at hv
    obtain ⟨h1, h2⟩ := nat_digits_unique hs1 a.isLt a'.isLt hv
    exact ⟨Fin.ext h2, Fin.ext h1⟩
  -- the matching: the `a`-th marked edge in copy `i`
  obtain ⟨F, hF⟩ : ∃ F : Fin m × Fin s → Sym2 (Fin m × Fin (2 * k + 1)),
      ∀ p, F p = Sym2.map (copyHom (⊤ : SimpleGraph (Fin (2 * k + 1))) p.1) (e p.2) :=
    ⟨_, fun _ => rfl⟩
  have hemem : ∀ a : Fin s, e a ∈ (⊤ : SimpleGraph (Fin (2 * k + 1))).edgeSet := fun a =>
    SimpleGraph.Walk.edges_subset_edgeSet (w (j a)) (hmark a)
  have hFeq : ∀ (p p' : Fin m × Fin s) (y y' : Fin (2 * k + 1)), y ∈ e p.2 → y' ∈ e p'.2 →
      (p.1, y) = (p'.1, y') → p = p' := by
    intro p p' y y' hy hy' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hy'' : y ∈ e p'.2 := by rw [h2]; exact hy'
    exact Prod.ext h1 (hsep p.2 p'.2 y hy hy'')
  have hM : IsEdgeMatching (copies m (⊤ : SimpleGraph (Fin (2 * k + 1)))) (Set.range F) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨p, rfl⟩
      rw [hF]
      exact copy_mem_edgeSet p.1 (hemem p.2)
    · rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩ z hz hz'
      rw [hF] at hz hz'
      obtain ⟨y, hy, hyz⟩ := Sym2.mem_map.mp hz
      obtain ⟨y', hy', hyz'⟩ := Sym2.mem_map.mp hz'
      have h : (p.1, y) = (p'.1, y') := hyz.trans hyz'.symm
      rw [hFeq p p' y y' hy hy' h]
  have hFinj : Function.Injective F := by
    intro p p' hpp
    obtain ⟨y, hy⟩ := exists_mem_sym2 (e p.2)
    have hmem : (p.1, y) ∈ F p' := by
      rw [← hpp, hF]
      exact Sym2.mem_map.mpr ⟨y, hy, rfl⟩
    rw [hF] at hmem
    obtain ⟨y', hy', hyy⟩ := Sym2.mem_map.mp hmem
    exact hFeq p p' y y' hy hy' hyy.symm
  have hMcard : (Set.range F).ncard = k := by
    rw [Set.ncard_range_of_injective hFinj]
    simp [hm]
  have hMcopy : ∀ i : Fin m, ∃ f ∈ Set.range F, ∃ y, (i, y) ∈ f := by
    intro i
    obtain ⟨y, hy⟩ := exists_mem_sym2 (e ⟨0, hs1⟩)
    refine ⟨F (i, ⟨0, hs1⟩), ⟨(i, ⟨0, hs1⟩), rfl⟩, y, ?_⟩
    rw [hF]
    exact Sym2.mem_map.mpr ⟨y, hy, rfl⟩
  refine ⟨Set.range F, hM, hMcard, hMcopy, ?_⟩
  refine hasKECD_pinch hM
    (fun q => copyHom (⊤ : SimpleGraph (Fin (2 * k + 1))) (ψ q).1 (x (ψ q).2))
    (fun q => (w (ψ q).2).map (copyHom (⊤ : SimpleGraph (Fin (2 * k + 1))) (ψ q).1))
    (fun q => copy_walk_isCycle (hcyc (ψ q).2) (ψ q).1) ?_ ?_ ?_ ?_
    (fun q => col (ψ q).1 (ψ q).2) ?_ ?_
  · -- every edge of a copy lies on a cycle of that copy
    intro f hf
    obtain ⟨a, b, rfl⟩ : ∃ a b, f = s(a, b) :=
      Sym2.ind (f := fun z => ∃ a b, z = s(a, b)) (fun x y => ⟨x, y, rfl⟩) f
    rw [SimpleGraph.mem_edgeSet] at hf
    obtain ⟨hab1, hab2⟩ := hf
    obtain ⟨t, ht⟩ := hcov s(a.2, b.2) (by rw [SimpleGraph.mem_edgeSet]; exact hab2)
    have hb : b = (a.1, b.2) := Prod.ext hab1.symm rfl
    have hfe : s(a, b) = Sym2.map (copyHom (⊤ : SimpleGraph (Fin (2 * k + 1))) a.1) s(a.2, b.2) := by
      rw [Sym2.map_mk]
      conv_lhs => rw [hb]
      rfl
    refine ⟨ψ.symm (a.1, t), ?_⟩
    rw [Equiv.apply_symm_apply, hfe, copy_walk_edges_iff]
    exact ⟨rfl, ht⟩
  · -- distinct cycles sharing an edge are equal
    intro q1 q2 f h1 h2
    rw [SimpleGraph.Walk.edges_map, List.mem_map] at h1 h2
    obtain ⟨g1, hg1, hf1⟩ := h1
    obtain ⟨g2, hg2, hf2⟩ := h2
    obtain ⟨hi, hg⟩ := sym2_map_copy_inj _ _ g1 g2 (hf1.trans hf2.symm)
    subst hg
    exact ψ.injective (Prod.ext hi (hdisj _ _ g1 hg1 hg2))
  · -- at most one marked edge on each cycle, and it is the edge of the cycle's index
    intro q f hf g hg hfq hgq
    obtain ⟨p, rfl⟩ := hf
    obtain ⟨p', rfl⟩ := hg
    rw [hF, copy_walk_edges_iff] at hfq hgq
    obtain ⟨h1, hfq⟩ := hfq
    obtain ⟨h1', hgq⟩ := hgq
    have ht : (ψ q).2 = j p.2 := hdisj _ _ _ hfq (hmark p.2)
    have ht' : (ψ q).2 = j p'.2 := hdisj _ _ _ hgq (hmark p'.2)
    have h2 : p.2 = p'.2 := hinj (ht.symm.trans ht')
    have hpp : p = p' := Prod.ext (h1.trans h1'.symm) h2
    rw [hpp]
  · -- a cycle is even iff it carries no marked edge
    intro q
    rw [copy_walk_length]
    constructor
    · intro hev f hf hmem
      obtain ⟨p, rfl⟩ := hf
      rw [hF, copy_walk_edges_iff] at hmem
      obtain ⟨_, hmem⟩ := hmem
      have ht : (ψ q).2 = j p.2 := hdisj _ _ _ hmem (hmark p.2)
      exact (Nat.not_even_iff_odd.mpr ((hodd (ψ q).2).mpr ⟨p.2, ht.symm⟩)) hev
    · intro hno
      by_contra hnev
      obtain ⟨a, ha⟩ := (hodd (ψ q).2).mp (Nat.not_even_iff_odd.mp hnev)
      apply hno (F ((ψ q).1, a)) ⟨_, rfl⟩
      rw [hF, copy_walk_edges_iff]
      refine ⟨rfl, ?_⟩
      rw [← ha]
      exact hmark a
  · -- cycles of one colour in different copies are disjoint
    intro q1 q2 hne hcolq
    have hcolq' : col (ψ q1).1 (ψ q1).2 = col (ψ q2).1 (ψ q2).2 := hcolq
    by_cases hi : (ψ q1).1 = (ψ q2).1
    · exfalso
      rw [← hi, hcol, hcol] at hcolq'
      have ht : (ψ q1).2 = (ψ q2).2 := τ.injective (add_right_cancel hcolq')
      exact hne (ψ.injective (Prod.ext hi ht))
    · rw [Set.disjoint_left]
      intro z hz1 hz2
      have h1 : z.1 = (ψ q1).1 := copy_walk_support_fst (w (ψ q1).2) (ψ q1).1 hz1
      have h2 : z.1 = (ψ q2).1 := copy_walk_support_fst (w (ψ q2).2) (ψ q2).1 hz2
      exact hi (h1.symm.trans h2)
  · -- two marked cycles of one colour are equal
    rintro q1 q2 hcolq ⟨f1, ⟨p1, rfl⟩, hf1⟩ ⟨f2, ⟨p2, rfl⟩, hf2⟩
    have hcolq' : col (ψ q1).1 (ψ q1).2 = col (ψ q2).1 (ψ q2).2 := hcolq
    rw [hF, copy_walk_edges_iff] at hf1 hf2
    obtain ⟨h1, hf1⟩ := hf1
    obtain ⟨h2, hf2⟩ := hf2
    have ht1 : (ψ q1).2 = j p1.2 := hdisj _ _ _ hf1 (hmark p1.2)
    have ht2 : (ψ q2).2 = j p2.2 := hdisj _ _ _ hf2 (hmark p2.2)
    have hv : col p1.1 (j p1.2) = col p2.1 (j p2.2) := by
      rw [h1, h2, ← ht1, ← ht2]
      exact hcolq'
    obtain ⟨hA, hB⟩ := hcol_inj _ _ _ _ hv
    apply ψ.injective
    exact Prod.ext (h1.symm.trans (hA.trans h2)) (ht1.trans ((congrArg j hB).trans ht2.symm))

end MECD
