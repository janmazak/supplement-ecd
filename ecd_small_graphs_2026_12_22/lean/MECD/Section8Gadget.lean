module

public import Mathlib.Data.Set.Card.Arithmetic
public import MECD.Section8Prescribed
public import MECD.Section8CycRun
public import MECD.Section8GadgetPath
public import MECD.PoleChains
public import Cubic.Multigraph.OfSimpleGraphCycles

@[expose] public section

/-! The gadgets of the index transfer (paper `thm:index-transfer`, "The gadget at `x`"). -/

namespace MECD.Section8

open Graph

/-- The order `N(k, g)` from which the gadgets exist. -/
def gadgetOrder (k g : ℕ) : ℕ := 4 * moore (2 * k) (g - 1) + 2 * (k + g)

open Classical in
/-- The number of indices whose set contains `v`, as a sum of indicators. -/
private lemma ncard_setOf_mem_eq_sum {V : Type*} {k : ℕ} (U : Fin k → Set V) (v : V) :
    {i | v ∈ U i}.ncard = ∑ i, if v ∈ U i then 1 else 0 := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  have h : {i | v ∈ U i}.toFinset = Finset.univ.filter (fun i => v ∈ U i) := by
    ext i
    simp
  rw [h, Finset.card_filter]

/-- The neighbourhood of a vertex in the union of two edge-disjoint graphs. -/
private lemma ncard_neighborSet_sup_of_disjoint {V : Type*} [Finite V] {G H : SimpleGraph V}
    (hGH : Disjoint G.edgeSet H.edgeSet) (v : V) :
    ((G ⊔ H).neighborSet v).ncard = (G.neighborSet v).ncard + (H.neighborSet v).ncard := by
  rw [SimpleGraph.neighborSet_sup, Set.ncard_union_eq]
  rw [Set.disjoint_left]
  intro x hx hx'
  have hxe : s(v, x) ∈ G.edgeSet := (SimpleGraph.mem_edgeSet G).2 hx
  have hxf : s(v, x) ∈ H.edgeSet := (SimpleGraph.mem_edgeSet H).2 hx'
  exact Set.disjoint_left.1 hGH hxe hxf

open Classical in
/-- The number of neighbours of `v` in a cycle on `U`. -/
private lemma ncard_neighborSet_cycle {V : Type*} {C : SimpleGraph V} {U : Set V}
    (h : IsCycleOn C U) (v : V) :
    (C.neighborSet v).ncard = if v ∈ U then 2 else 0 := by
  split_ifs with hv
  · exact h.ncard_neighborSet v hv
  · rw [h.neighborSet_eq_empty v hv, Set.ncard_empty]

/-- Adding the first graph in front of a family commutes with the supremum. -/
private lemma sup_iSup_fin_cons {V : Type*} {k : ℕ} (A C0 : SimpleGraph V)
    (C : Fin k → SimpleGraph V) :
    A ⊔ ⨆ i, (Fin.cons C0 C : Fin (k + 1) → SimpleGraph V) i = (A ⊔ C0) ⊔ ⨆ i, C i := by
  apply le_antisymm
  · refine sup_le (le_sup_of_le_left le_sup_left) (iSup_le fun i => ?_)
    induction i using Fin.cases with
    | zero => exact le_sup_of_le_left le_sup_right
    | succ j => exact le_sup_of_le_right (le_iSup C j)
  · refine sup_le (sup_le le_sup_left (le_sup_of_le_right (le_iSup_of_le 0 (by simp))))
      (iSup_le fun j => le_sup_of_le_right (le_iSup_of_le j.succ (by simp)))

open Classical in
/-- Edge-disjoint cycles on prescribed sets, added one at a time, with the degree count written
as a sum of indicators. -/
private theorem exists_prescribed_cycles_aux {V : Type*} [Finite V] {D g : ℕ} (hD : 2 ≤ D)
    (hg : 3 ≤ g) (k : ℕ) :
    ∀ (A : SimpleGraph V) (U : Fin k → Set V), (g : ℕ∞) ≤ A.egirth →
      (∀ i, 4 * moore D (g - 1) < (U i).ncard) →
      (∀ v, (A.neighborSet v).ncard + 2 * ∑ i, (if v ∈ U i then 1 else 0) ≤ D) →
      ∃ C : Fin k → SimpleGraph V, (∀ i, IsCycleOn (C i) (U i)) ∧
        (∀ i, Disjoint (C i).edgeSet A.edgeSet) ∧
        (∀ i j, i ≠ j → Disjoint (C i).edgeSet (C j).edgeSet) ∧
        (g : ℕ∞) ≤ (A ⊔ ⨆ i, C i).egirth := by
  induction k with
  | zero =>
    intro A U hA _ _
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i j _ => i.elim0, ?_⟩
    simpa using hA
  | succ k ih =>
    intro A U hA hcard hdeg
    have hdeg0 : ∀ v ∈ U 0, (A.neighborSet v).ncard + 2 ≤ D := by
      intro v hv
      have h := hdeg v
      rw [Fin.sum_univ_succ] at h
      simp only [hv, ↓reduceIte] at h
      omega
    obtain ⟨C0, hC0U, hC0A, hC0g⟩ := exists_prescribed_cycle hD hg A hA
      (fun v => by have := hdeg v; omega) (U := U 0) hdeg0 (hcard 0)
    have hsum : ∀ v, ((A ⊔ C0).neighborSet v).ncard +
        2 * ∑ i : Fin k, (if v ∈ U i.succ then 1 else 0) ≤ D := by
      intro v
      have h := hdeg v
      rw [Fin.sum_univ_succ] at h
      rw [ncard_neighborSet_sup_of_disjoint hC0A.symm, ncard_neighborSet_cycle hC0U v]
      by_cases hv : v ∈ U 0
      · simp only [hv, ↓reduceIte] at h ⊢
        omega
      · simp only [hv, ↓reduceIte] at h ⊢
        omega
    obtain ⟨C, hCU, hCA, hCC, hCg⟩ := ih (A ⊔ C0) (fun i => U i.succ) hC0g
      (fun i => hcard i.succ) hsum
    have hle : C0.edgeSet ≤ (A ⊔ C0).edgeSet := by
      rw [SimpleGraph.edgeSet_sup]
      exact fun e he => Or.inr he
    have hleA : A.edgeSet ≤ (A ⊔ C0).edgeSet := by
      rw [SimpleGraph.edgeSet_sup]
      exact fun e he => Or.inl he
    refine ⟨Fin.cons C0 C, ?_, ?_, ?_, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero => simpa using hC0U
      | succ j => simpa using hCU j
    · intro i
      induction i using Fin.cases with
      | zero => simpa using hC0A
      | succ j =>
        simp only [Fin.cons_succ]
        exact Disjoint.mono_right hleA (hCA j)
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact Disjoint.mono_left hle (hCA j).symm
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact Disjoint.mono_right hle (hCA i)
        | succ j =>
          simp only [Fin.cons_succ]
          exact hCC i j (fun h => hij (congrArg Fin.succ h))
    · rw [sup_iSup_fin_cons]
      exact hCg

/-- Edge-disjoint cycles on prescribed sets, added one at a time to a graph `A`. -/
theorem exists_prescribed_cycles {V : Type*} [Finite V] {D g : ℕ} (hD : 2 ≤ D) (hg : 3 ≤ g)
    (A : SimpleGraph V) (hA : (g : ℕ∞) ≤ A.egirth) {k : ℕ} (U : Fin k → Set V)
    (hcard : ∀ i, 4 * moore D (g - 1) < (U i).ncard)
    (hdeg : ∀ v, (A.neighborSet v).ncard + 2 * {i | v ∈ U i}.ncard ≤ D) :
    ∃ C : Fin k → SimpleGraph V, (∀ i, IsCycleOn (C i) (U i)) ∧
      (∀ i, Disjoint (C i).edgeSet A.edgeSet) ∧
      (∀ i j, i ≠ j → Disjoint (C i).edgeSet (C j).edgeSet) ∧
      (g : ℕ∞) ≤ (A ⊔ ⨆ i, C i).egirth := by
  refine exists_prescribed_cycles_aux hD hg k A U hA hcard fun v => ?_
  have h := hdeg v
  rwa [ncard_setOf_mem_eq_sum] at h

/-- The label of the vertex with value `x`: its own value up to `r`, then `1` up to `b`,
then `0`. -/
private def missVal (r b x : ℕ) : ℕ := if x ≤ r then x else if x ≤ b then 1 else 0

/-- Counting the elements of `Fin n` whose value lies in `s` (with `s` inside `{0, ..., n - 1}`). -/
private lemma ncard_val_preimage {n : ℕ} (s : Set ℕ) (hs : ∀ x ∈ s, x < n) :
    {v : Fin n | v.val ∈ s}.ncard = s.ncard :=
  Set.ncard_preimage_of_injective_subset_range Fin.val_injective
    (fun x hx => ⟨⟨x, hs x hx⟩, rfl⟩)

/-- An even number `b` with `r ≤ b`, `g ≤ b` and `b ≤ g + k`. -/
private lemma exists_even_between {k r g : ℕ} (hrk : r < k) (hre : Even r) :
    ∃ b, b % 2 = 0 ∧ r ≤ b ∧ g ≤ b ∧ b ≤ g + k := by
  have h2 := Nat.even_iff.1 hre
  by_cases h : g ≤ r
  · exact ⟨r, h2, le_rfl, h, by omega⟩
  · exact ⟨g + g % 2, by omega, by omega, by omega, by omega⟩

/-- The vertices with a nonzero label are the values `1, ..., b`. -/
private lemma ncard_missVal_ne_zero {n r b : ℕ} (hrb : r ≤ b) (hbn : b < n) :
    {v : Fin n | missVal r b v.val ≠ 0}.ncard = b := by
  have h : {v : Fin n | missVal r b v.val ≠ 0} = {v | v.val ∈ Set.Icc 1 b} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, missVal]
    split_ifs <;> omega
  rw [h, ncard_val_preimage _ (fun x hx => by simp only [Set.mem_Icc] at hx; omega)]
  rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
  omega

/-- The neighbourhood of a vertex in `G ⊔ ⨆ i, C i` counts the neighbours in each piece, when
the pieces are edge-disjoint from `G` and from each other. -/
private lemma ncard_neighborSet_sup_iSup {V : Type*} [Finite V] {k : ℕ} :
    ∀ (G : SimpleGraph V) (C : Fin k → SimpleGraph V), (∀ i, Disjoint G.edgeSet (C i).edgeSet) →
      (∀ i j, i ≠ j → Disjoint (C i).edgeSet (C j).edgeSet) → ∀ v : V,
      ((G ⊔ ⨆ i, C i).neighborSet v).ncard =
        (G.neighborSet v).ncard + ∑ i, ((C i).neighborSet v).ncard := by
  induction k with
  | zero =>
    intro G C _ _ v
    simp
  | succ k ih =>
    intro G C hG hC v
    have hc : (Fin.cons (C 0) (fun i : Fin k => C i.succ) : Fin (k + 1) → SimpleGraph V) = C := by
      funext i
      induction i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    have hsplit : G ⊔ ⨆ i, C i = (G ⊔ C 0) ⊔ ⨆ i : Fin k, C i.succ := by
      have h := sup_iSup_fin_cons G (C 0) (fun i : Fin k => C i.succ)
      rwa [hc] at h
    have hdisj : ∀ i : Fin k, Disjoint (G ⊔ C 0).edgeSet (C i.succ).edgeSet := by
      intro i
      rw [SimpleGraph.edgeSet_sup, Set.disjoint_union_left]
      exact ⟨hG _, hC 0 i.succ (Fin.succ_ne_zero i).symm⟩
    have hih : (((G ⊔ C 0) ⊔ ⨆ i : Fin k, C i.succ).neighborSet v).ncard =
        ((G ⊔ C 0).neighborSet v).ncard + ∑ i : Fin k, ((C i.succ).neighborSet v).ncard :=
      ih (G ⊔ C 0) (fun i : Fin k => C i.succ) hdisj
        (fun i j hij => hC _ _ (fun h => hij (Fin.succ_injective _ h))) v
    rw [hsplit, hih, ncard_neighborSet_sup_of_disjoint (hG 0), Fin.sum_univ_succ]
    omega

/-- A walk of the simple-graph view of `H` is the image of a walk of `H` of the same length. -/
private lemma exists_simpleWalk_of_ofSimpleGraph {V : Type*} {H : SimpleGraph V} :
    ∀ {x y : V} (p : (Graph.ofSimpleGraph H).Walk x y), ∃ q : H.Walk x y, q.length = p.length
  | _, _, .nil _ => ⟨.nil, rfl⟩
  | _, _, .cons e h p => by
    obtain ⟨q, hq⟩ := exists_simpleWalk_of_ofSimpleGraph p
    obtain ⟨rfl, he⟩ := (Graph.ofSimpleGraph_isLink_iff H _ _ _).1 h
    exact ⟨.cons ((SimpleGraph.mem_edgeSet H).1 he) q, by simp [hq]⟩

/-- Walks from `a` to `c` in `K` have length at least `g - 1`, when `K'` has girth at least `g`,
contains `K`, and the edge `ca` of `K'` is missing from `K`. -/
private lemma far_of_egirth {V : Type*} {K K' : SimpleGraph V} {g : ℕ} {a c : V}
    (hKK : K ≤ K') (hac : K'.Adj c a) (hnot : ¬ K.Adj c a) (hg : (g : ℕ∞) ≤ K'.egirth)
    (p : (Graph.ofSimpleGraph K).Walk a c) : g ≤ p.length + 1 := by
  classical
  obtain ⟨q, hq⟩ := exists_simpleWalk_of_ofSimpleGraph p
  have hqp : (q.bypass).IsPath := q.bypass_isPath
  have hcyc : (SimpleGraph.Walk.cons hac (q.bypass.mapLe hKK)).IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨(SimpleGraph.Walk.isPath_mapLe hKK).2 hqp, fun hmem => hnot ?_⟩
    rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at hmem
    exact (SimpleGraph.mem_edgeSet K).1 (q.bypass.edges_subset_edgeSet hmem)
  have h1 := hcyc.egirth_le_length
  rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_mapLe] at h1
  have h2 : (g : ℕ∞) ≤ ((q.bypass.length + 1 : ℕ) : ℕ∞) := hg.trans h1
  have h3 : q.bypass.length ≤ q.length := q.length_bypass_le_length
  have h4 : g ≤ q.bypass.length + 1 := by exact_mod_cast h2
  omega

/-- The prescribed set of the `i`-th cycle of a gadget with `m + r` cycles: all vertices for the
first `m` indices; for the last `r` indices `i = m + (j - 1)`, the vertices other than the root `0`
and the block `{v | miss v = j}`. -/
private def gadgetU {n m r : ℕ} [NeZero n] (miss : Fin n → ℕ) (i : Fin (m + r)) : Set (Fin n) :=
  if (i : ℕ) < m then Set.univ else {v | v ≠ 0 ∧ miss v ≠ (i : ℕ) - m + 1}

private lemma gadgetU_of_lt {n m r : ℕ} [NeZero n] (miss : Fin n → ℕ) {i : Fin (m + r)}
    (hi : (i : ℕ) < m) : gadgetU miss i = Set.univ := by
  unfold gadgetU
  simp only [hi, ↓reduceIte]

private lemma gadgetU_of_le {n m r : ℕ} [NeZero n] (miss : Fin n → ℕ) {i : Fin (m + r)}
    (hi : m ≤ (i : ℕ)) : gadgetU miss i = {v | v ≠ 0 ∧ miss v ≠ (i : ℕ) - m + 1} := by
  have hn : ¬ (i : ℕ) < m := by omega
  unfold gadgetU
  simp only [hn, ↓reduceIte]

/-- Counting the values `x ≠ j` over `j = 1, ..., r`, together with the value `x` itself. -/
private lemma sum_fin_ne (r x : ℕ) :
    (∑ i : Fin r, if x ≠ (i : ℕ) + 1 then 1 else 0) + (if 1 ≤ x ∧ x ≤ r then 1 else 0) = r := by
  induction r with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    split_ifs <;> omega
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    split_ifs at ih ⊢ <;> omega

open Classical in
/-- For every vertex `v`, the number of indices `i` with `v ∈ U_i`, corrected by the root and by
the label of `v`, is `m + r`. -/
private lemma cnt_identity {n m r : ℕ} [NeZero n] (miss : Fin n → ℕ) (h0 : miss 0 = 0)
    (hle : ∀ v, miss v ≤ r) (v : Fin n) :
    (∑ i : Fin (m + r), if v ∈ gadgetU miss i then 1 else 0) + (if v = 0 then r else 0) +
      (if miss v = 0 then 0 else 1) = m + r := by
  rw [Fin.sum_univ_add]
  have h1 : ∀ i : Fin m, (if v ∈ gadgetU miss (Fin.castAdd r i) then 1 else 0) = 1 := by
    intro i
    rw [gadgetU_of_lt miss (by simp)]
    simp
  rw [Finset.sum_congr rfl (fun i _ => h1 i)]
  by_cases hv : v = 0
  · subst hv
    have h2 : ∀ i : Fin r, (if (0 : Fin n) ∈ gadgetU miss (Fin.natAdd m i) then 1 else 0) = 0 := by
      intro i
      rw [gadgetU_of_le miss (by simp)]
      simp
    rw [Finset.sum_congr rfl (fun i _ => h2 i)]
    simp [h0]
  · have h2 : ∀ i : Fin r, (if v ∈ gadgetU miss (Fin.natAdd m i) then 1 else 0) =
        if miss v ≠ (i : ℕ) + 1 then 1 else 0 := by
      intro i
      rw [gadgetU_of_le miss (by simp)]
      simp [hv]
    rw [Finset.sum_congr rfl (fun i _ => h2 i)]
    simp only [hv, ↓reduceIte]
    have hs := sum_fin_ne r (miss v)
    have hm := hle v
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    split_ifs at hs ⊢ <;> omega

open Classical in
/-- The complement of `{0} ∪ {miss = j}` has `n - 1 - |{miss = j}|` elements. -/
private lemma gadgetU_add_ncard {n m r : ℕ} [NeZero n] (miss : Fin n → ℕ) (h0 : miss 0 = 0)
    {i : Fin (m + r)} (hi : m ≤ (i : ℕ)) :
    (gadgetU miss i).ncard + (1 + {v : Fin n | miss v = (i : ℕ) - m + 1}.ncard) = n := by
  have hX : ({0} ∪ {v : Fin n | miss v = (i : ℕ) - m + 1} : Set (Fin n)) =
      (gadgetU miss i)ᶜ := by
    rw [gadgetU_of_le miss hi]
    ext v
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_compl_iff]
    by_cases h : v = 0 <;> by_cases h' : miss v = (i : ℕ) - m + 1 <;> simp [h, h']
  have hdisj : Disjoint ({0} : Set (Fin n)) {v : Fin n | miss v = (i : ℕ) - m + 1} := by
    refine Set.disjoint_singleton_left.2 (fun h => ?_)
    have h1 : miss 0 = (i : ℕ) - m + 1 := h
    omega
  have h1 := Set.ncard_compl_add_ncard (gadgetU miss i)
  rw [← hX, Set.ncard_union_eq hdisj, Set.ncard_singleton] at h1
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h1
  omega

/-- Each added cycle has the parity of the order. The non-Hamilton cycles miss the root and an odd block. -/
private lemma parity_gadgetU {n m r : ℕ} [NeZero n] (miss : Fin n → ℕ) (h0 : miss 0 = 0)
    (hodd : ∀ j, 1 ≤ j → j ≤ r → Odd {v : Fin n | miss v = j}.ncard)
    (i : Fin (m + r)) : (gadgetU miss i).ncard % 2 = n % 2 := by
  have hlt := i.isLt
  by_cases hi : (i : ℕ) < m
  · rw [gadgetU_of_lt miss hi, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  · have hi' : m ≤ (i : ℕ) := not_lt.1 hi
    have h := gadgetU_add_ncard miss h0 hi'
    have ho := hodd ((i : ℕ) - m + 1) (by omega) (by omega)
    rw [Nat.odd_iff] at ho
    omega

/-- Each `U_i` misses at most `1 + |{miss ≠ 0}|` vertices. -/
private lemma card_le_gadgetU {n m r : ℕ} [NeZero n] (miss : Fin n → ℕ) (h0 : miss 0 = 0)
    (i : Fin (m + r)) : n ≤ (gadgetU miss i).ncard + (1 + {v : Fin n | miss v ≠ 0}.ncard) := by
  by_cases hi : (i : ℕ) < m
  · rw [gadgetU_of_lt miss hi, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  · have hi' : m ≤ (i : ℕ) := not_lt.1 hi
    have h := gadgetU_add_ncard miss h0 hi'
    have hsub : {v : Fin n | miss v = (i : ℕ) - m + 1} ⊆ {v : Fin n | miss v ≠ 0} := by
      intro v hv
      simp only [Set.mem_ofPred_eq] at hv ⊢
      omega
    have := Set.ncard_le_ncard hsub
    omega

/-- A cycle on a finite set of at least three vertices. -/
private lemma exists_isCycleOn {V : Type*} (W : Set V) (hW : W.Finite) (h3 : 3 ≤ W.ncard) :
    ∃ A : SimpleGraph V, IsCycleOn A W := by
  classical
  let L : List V := hW.toFinset.toList
  have hL : L.Nodup := Finset.nodup_toList _
  have hmemL : ∀ v, v ∈ L ↔ v ∈ W := fun v => by simp [L]
  have hlen : L.length = W.ncard := by
    simp only [L, Finset.length_toList]
    rw [Set.ncard_eq_toFinset_card W hW]
  have hmem : {v | v ∈ L} = W := Set.ext hmemL
  refine ⟨SimpleGraph.fromEdgeSet (cycPairs L), ?_⟩
  have h := isCycleOn_cycPairs L hL (by omega)
  rwa [hmem] at h

/-- The ends of an edge of a cycle lie in its vertex set. -/
private lemma isCycleOn_mem_of_adj {V : Type*} {C : SimpleGraph V} {U : Set V}
    (h : IsCycleOn C U) {a b : V} (hab : C.Adj a b) : a ∈ U ∧ b ∈ U := by
  obtain ⟨m, φ, hm, hinj, hrange, hadj⟩ := h
  have hmem : ∀ x, x ∈ U ↔ ∃ i, φ i = x := fun x => by rw [← hrange, Set.mem_range]
  obtain ⟨i, hi⟩ := (hadj a b).1 hab
  rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨(hmem _).2 ⟨i, rfl⟩, (hmem _).2 ⟨i + 1, rfl⟩⟩
  · exact ⟨(hmem _).2 ⟨i + 1, rfl⟩, (hmem _).2 ⟨i, rfl⟩⟩

/-- A neighbour of a vertex of a cycle, other than a given one, exists. -/
private lemma exists_other_adj {V : Type*} {C : SimpleGraph V} {U : Set V}
    (h : IsCycleOn C U) {v u : V} (hv : v ∈ U) (hu : C.Adj v u) : ∃ w, C.Adj v w ∧ w ≠ u := by
  obtain ⟨x, y, hxy, hset⟩ := Set.ncard_eq_two.1 (h.ncard_neighborSet v hv)
  have key : ∀ w, C.Adj v w ↔ w = x ∨ w = y := by
    intro w
    rw [← SimpleGraph.mem_neighborSet, hset]
    simp
  obtain h1 | h1 := (key u).1 hu
  · exact ⟨y, (key y).2 (Or.inr rfl), fun h' => hxy (h1.symm.trans h'.symm)⟩
  · exact ⟨x, (key x).2 (Or.inl rfl), fun h' => hxy (h'.trans h1)⟩

/-- Deleting the edge `zs` leaves the neighbourhood of `z` with one vertex fewer. -/
private lemma ncard_nbr_delete_left {V : Type*} [Finite V] (A : SimpleGraph V) {z s : V}
    (hzs : A.Adj z s) :
    ((A.deleteEdges {s(z, s)}).neighborSet z).ncard = (A.neighborSet z).ncard - 1 := by
  have hset : (A.deleteEdges {s(z, s)}).neighborSet z = A.neighborSet z \ {s} := by
    ext w
    simp [SimpleGraph.deleteEdges_adj, hzs.ne]
  have hmem : s ∈ A.neighborSet z := hzs
  rw [hset, Set.ncard_sdiff_singleton_of_mem hmem]

/-- Deleting the edge `zs` leaves the neighbourhood of `s` with one vertex fewer. -/
private lemma ncard_nbr_delete_right {V : Type*} [Finite V] (A : SimpleGraph V) {z s : V}
    (hzs : A.Adj z s) :
    ((A.deleteEdges {s(z, s)}).neighborSet s).ncard = (A.neighborSet s).ncard - 1 := by
  have hset : (A.deleteEdges {s(z, s)}).neighborSet s = A.neighborSet s \ {z} := by
    ext w
    simp [SimpleGraph.deleteEdges_adj, hzs.ne.symm]
  have hmem : z ∈ A.neighborSet s := hzs.symm
  rw [hset, Set.ncard_sdiff_singleton_of_mem hmem]

/-- Deleting the edge `zs` does not change the neighbourhood of other vertices. -/
private lemma ncard_nbr_delete_other {V : Type*} (A : SimpleGraph V) {z s v : V}
    (hvz : v ≠ z) (hvs : v ≠ s) :
    (A.deleteEdges {s(z, s)}).neighborSet v = A.neighborSet v := by
  ext w
  simp [SimpleGraph.deleteEdges_adj, hvz, hvs]

open Classical in
/-- The neighbourhood of a vertex in `K = (A minus zs) ⊔ ⨆ C i` counts the prescribed cycles through
it twice. -/
private lemma ncard_nbr_K {V : Type*} [Finite V] {m : ℕ} (A : SimpleGraph V) {z s : V}
    (U : Fin m → Set V) (C : Fin m → SimpleGraph V) (hC : ∀ i, IsCycleOn (C i) (U i))
    (hCA : ∀ i, Disjoint (C i).edgeSet A.edgeSet)
    (hCC : ∀ i j, i ≠ j → Disjoint (C i).edgeSet (C j).edgeSet) (v : V) :
    (((A.deleteEdges {s(z, s)}) ⊔ ⨆ i, C i).neighborSet v).ncard =
      ((A.deleteEdges {s(z, s)}).neighborSet v).ncard + 2 * {i | v ∈ U i}.ncard := by
  have hdisj : ∀ i, Disjoint (A.deleteEdges {s(z, s)}).edgeSet (C i).edgeSet := fun i =>
    ((hCA i).mono_right (by rw [SimpleGraph.edgeSet_deleteEdges]; exact Set.sdiff_subset)).symm
  rw [ncard_neighborSet_sup_iSup _ C hdisj hCC v]
  congr 1
  rw [ncard_setOf_mem_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ncard_neighborSet_cycle (hC i) v]
  split_ifs <;> norm_num

open Classical in
/-- The class of an edge of `A ∪ ⋃ C i`: `0` on `A`, and `i + 1` on the `i`-th cycle. -/
private noncomputable def gcls {V : Type*} {k : ℕ} (A : SimpleGraph V) (C : Fin k → SimpleGraph V)
    (e : Sym2 V) : ℕ :=
  if e ∈ A.edgeSet then 0
  else if h : ∃ i, e ∈ (C i).edgeSet then (Classical.choose h).val + 1 else 0

open Classical in
/-- The alternating bit of an edge of `A ∪ ⋃ C i`, taken from the cycle that contains it. -/
private noncomputable def gbit {V : Type*} {k : ℕ} (A : SimpleGraph V) (bA : Sym2 V → Bool)
    (C : Fin k → SimpleGraph V) (bC : Fin k → Sym2 V → Bool) (e : Sym2 V) : Bool :=
  if e ∈ A.edgeSet then bA e
  else if h : ∃ i, e ∈ (C i).edgeSet then bC (Classical.choose h) e else false

private lemma gcls_of_mem_A {V : Type*} {k : ℕ} {A : SimpleGraph V} {C : Fin k → SimpleGraph V}
    {e : Sym2 V} (he : e ∈ A.edgeSet) : gcls A C e = 0 := by
  simp [gcls, he]

private lemma gcls_of_mem_C {V : Type*} {k : ℕ} {A : SimpleGraph V} {C : Fin k → SimpleGraph V}
    (hCC : ∀ i j, i ≠ j → Disjoint (C i).edgeSet (C j).edgeSet) {e : Sym2 V} {i : Fin k}
    (he : e ∈ (C i).edgeSet) (hA : e ∉ A.edgeSet) : gcls A C e = i.val + 1 := by
  have hex : ∃ j, e ∈ (C j).edgeSet := ⟨i, he⟩
  have hch : Classical.choose hex = i := by
    by_contra hne
    exact Set.disjoint_left.1 (hCC _ _ hne) (Classical.choose_spec hex) he
  simp only [gcls, hA, ↓reduceIte]
  rw [dite_eq_left_of_eq_true (eq_true hex), hch]

private lemma gbit_of_mem_A {V : Type*} {k : ℕ} {A : SimpleGraph V} (bA : Sym2 V → Bool)
    (C : Fin k → SimpleGraph V) (bC : Fin k → Sym2 V → Bool) {e : Sym2 V}
    (he : e ∈ A.edgeSet) : gbit A bA C bC e = bA e := by
  simp [gbit, he]

private lemma gbit_of_mem_C {V : Type*} {k : ℕ} {A : SimpleGraph V} (bA : Sym2 V → Bool)
    (C : Fin k → SimpleGraph V) (bC : Fin k → Sym2 V → Bool)
    (hCC : ∀ i j, i ≠ j → Disjoint (C i).edgeSet (C j).edgeSet) {e : Sym2 V} {i : Fin k}
    (he : e ∈ (C i).edgeSet) (hA : e ∉ A.edgeSet) : gbit A bA C bC e = bC i e := by
  have hex : ∃ j, e ∈ (C j).edgeSet := ⟨i, he⟩
  have hch : Classical.choose hex = i := by
    by_contra hne
    exact Set.disjoint_left.1 (hCC _ _ hne) (Classical.choose_spec hex) he
  simp only [gbit, hA, ↓reduceIte]
  rw [dite_eq_left_of_eq_true (eq_true hex), hch]

/-- In a graph with two neighbours `x ≠ y` of `v`, every other neighbour is `x` or `y`. -/
private lemma eq_of_ncard_two_nbr {V : Type*} {G : SimpleGraph V} {v x y w : V}
    (h2 : (G.neighborSet v).ncard = 2) (hxy : x ≠ y) (hx : G.Adj v x) (hy : G.Adj v y)
    (hw : G.Adj v w) : w = x ∨ w = y := by
  obtain ⟨a, b, -, hset⟩ := Set.ncard_eq_two.1 h2
  have key : ∀ u, G.Adj v u ↔ u = a ∨ u = b := by
    intro u
    rw [← SimpleGraph.mem_neighborSet, hset]
    simp
  rcases (key x).1 hx with rfl | rfl <;> rcases (key y).1 hy with rfl | rfl <;>
    rcases (key w).1 hw with rfl | rfl <;> simp_all

/-- A vertex of an edge of a cycle lies in the vertex set of the cycle. -/
private lemma mem_of_edge_mem {V : Type*} {C : SimpleGraph V} {U : Set V} (hC : IsCycleOn C U)
    {e : Sym2 V} (he : e ∈ C.edgeSet) {v : V} (hv : v ∈ e) : v ∈ U := by
  obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.1 hv
  exact (isCycleOn_mem_of_adj hC ((SimpleGraph.mem_edgeSet C).1 he)).1

open Classical in
/-- The colouring of a gadget built from the cycle `A` (through `z` and `s`) and the cycles `C i`:
it satisfies the colouring conditions of `GadgetColouring`. -/
private lemma exists_gadgetColouring {V : Type*} [Finite V] {m r : ℕ} {z s : V}
    {W : Set V} {A : SimpleGraph V} (hA : IsCycleOn A W) (hWodd : Odd W.ncard)
    {U : Fin (m + r) → Set V} {C : Fin (m + r) → SimpleGraph V} (hC : ∀ i, IsCycleOn (C i) (U i))
    (hCA : ∀ i, Disjoint (C i).edgeSet A.edgeSet)
    (hCC : ∀ i j, i ≠ j → Disjoint (C i).edgeSet (C j).edgeSet)
    (heven : ∀ i, Even (U i).ncard) (hzU : ∀ i, z ∈ U i → (i : ℕ) < m)
    {K : SimpleGraph V} (hzs : A.Adj z s)
    (hK : ∀ e, e ∈ K.edgeSet ↔ (e ∈ A.edgeSet ∧ e ≠ s(z, s)) ∨ ∃ i, e ∈ (C i).edgeSet) :
    ∃ col : Sym2 V → ℕ × Bool, GadgetColouring (Graph.ofSimpleGraph K) z s (m + r) r col := by
  have hzW : z ∈ W := (isCycleOn_mem_of_adj hA hzs).1
  have hsW : s ∈ W := (isCycleOn_mem_of_adj hA hzs).2
  obtain ⟨bA, hbA1, hbA2⟩ := hA.exists_bits_odd hWodd hzW
  choose bC hbC using fun i => (hC i).exists_bits (heven i)
  obtain ⟨p0, hp0, hp0s⟩ := exists_other_adj hA hzW hzs
  obtain ⟨p1, hp1, hp1z⟩ := exists_other_adj hA hsW hzs.symm
  have h2z : (A.neighborSet z).ncard = 2 := hA.ncard_neighborSet z hzW
  have h2s : (A.neighborSet s).ncard = 2 := hA.ncard_neighborSet s hsW
  have hsz : s ≠ z := hzs.ne.symm
  have hA0 : ∀ e, gcls A C e = 0 → e ∈ K.edgeSet → e ∈ A.edgeSet ∧ e ≠ s(z, s) := by
    intro e h0 he
    rcases (hK e).1 he with h | ⟨i, hi⟩
    · exact h
    · exfalso
      have hnA : e ∉ A.edgeSet := fun hA' => Set.disjoint_left.1 (hCA i) hi hA'
      rw [gcls_of_mem_C hCC hi hnA] at h0
      omega
  have hgle : ∀ e, e ∈ K.edgeSet → gcls A C e ≤ m + r := by
    intro e he
    rcases (hK e).1 he with ⟨h1, _⟩ | ⟨i, hi⟩
    · rw [gcls_of_mem_A h1]
      omega
    · have hnA : e ∉ A.edgeSet := fun hA' => Set.disjoint_left.1 (hCA i) hi hA'
      rw [gcls_of_mem_C hCC hi hnA]
      have := i.isLt
      omega
  have hmemC : ∀ e, e ∈ K.edgeSet → gcls A C e ≠ 0 → ∃ j, e ∈ (C j).edgeSet := by
    intro e he hne
    rcases (hK e).1 he with ⟨h1, _⟩ | ⟨i, hi⟩
    · exact absurd (gcls_of_mem_A h1) hne
    · exact ⟨i, hi⟩
  refine ⟨fun e => (gcls A C e, gbit A bA C bC e), ?_⟩
  refine { lt := ?_, alt := ?_, partner := ?_, root_class := ?_, path_ends := ?_ }
  · intro e he
    exact Nat.lt_succ_of_le (hgle e he)
  · intro v e h he hh hne hcls
    obtain ⟨he', hve⟩ := (Graph.ofSimpleGraph_inc K).1 he
    obtain ⟨hh', hvh⟩ := (Graph.ofSimpleGraph_inc K).1 hh
    obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.1 hve
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hvh
    have hxy : x ≠ y := fun hxy => hne (by rw [hxy])
    dsimp only at hcls ⊢
    by_cases h0 : gcls A C (s(v, x)) = 0
    · obtain ⟨heA, heZ⟩ := hA0 _ h0 he'
      have hcls0 : gcls A C (s(v, y)) = 0 := by rw [← hcls]; exact h0
      obtain ⟨hhA, _⟩ := hA0 _ hcls0 hh'
      rw [gbit_of_mem_A bA C bC heA, gbit_of_mem_A bA C bC hhA]
      have hadjx : A.Adj v x := (SimpleGraph.mem_edgeSet A).1 heA
      have hadjy : A.Adj v y := (SimpleGraph.mem_edgeSet A).1 hhA
      by_cases hvz : v = z
      · exfalso
        have hxs : x ≠ s := fun h' => heZ (by rw [hvz, h'])
        have hys : y ≠ s := fun h' => by
          have hyy := hhA
          exact (hA0 _ hcls0 hh').2 (by rw [hvz, h'])
        have hadjx' : A.Adj z x := hvz ▸ hadjx
        have hadjy' : A.Adj z y := hvz ▸ hadjy
        have hxp := (eq_of_ncard_two_nbr h2z hp0s.symm hzs hp0 hadjx').resolve_left hxs
        have hyp := (eq_of_ncard_two_nbr h2z hp0s.symm hzs hp0 hadjy').resolve_left hys
        exact hxy (hxp.trans hyp.symm)
      · exact hbA1 v x y hvz hadjx hadjy hxy
    · obtain ⟨j, hj⟩ := hmemC _ he' h0
      have heA : s(v, x) ∉ A.edgeSet := fun h' => Set.disjoint_left.1 (hCA j) hj h'
      have hcj : gcls A C (s(v, x)) = j.val + 1 := gcls_of_mem_C hCC hj heA
      obtain ⟨j', hj'⟩ := hmemC _ hh' (by rw [← hcls]; exact h0)
      have hhA : s(v, y) ∉ A.edgeSet := fun h' => Set.disjoint_left.1 (hCA j') hj' h'
      have hcj' : gcls A C (s(v, y)) = j'.val + 1 := gcls_of_mem_C hCC hj' hhA
      have hjj : j' = j := Fin.ext (by omega)
      subst hjj
      rw [gbit_of_mem_C bA C bC hCC hj heA, gbit_of_mem_C bA C bC hCC hj' hhA]
      exact hbC j' v x y ((SimpleGraph.mem_edgeSet _).1 hj) ((SimpleGraph.mem_edgeSet _).1 hj') hxy
  · intro v e he hcond
    obtain ⟨he', hve⟩ := (Graph.ofSimpleGraph_inc K).1 he
    obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.1 hve
    dsimp only at hcond ⊢
    by_cases h0 : gcls A C (s(v, x)) = 0
    · obtain ⟨hA', _⟩ := hA0 _ h0 he'
      have hadj : A.Adj v x := (SimpleGraph.mem_edgeSet A).1 hA'
      have hvW : v ∈ W := (isCycleOn_mem_of_adj hA hadj).1
      have hv : v ≠ z ∧ v ≠ s := by
        rcases hcond with h | h
        · exact absurd h0 h
        · exact h
      obtain ⟨y, hy, hyx⟩ := exists_other_adj hA hvW hadj
      have hyA : s(v, y) ∈ A.edgeSet := (SimpleGraph.mem_edgeSet A).2 hy
      have hyZ : s(v, y) ≠ s(z, s) := by
        intro h'
        have hm : v ∈ s(z, s) := by
          rw [← h']
          exact Sym2.mem_mk_left v y
        rcases Sym2.mem_iff.1 hm with h'' | h''
        · exact hv.1 h''
        · exact hv.2 h''
      refine ⟨s(v, y), (Graph.ofSimpleGraph_inc K).2
        ⟨(hK _).2 (Or.inl ⟨hyA, hyZ⟩), Sym2.mem_mk_left v y⟩, ?_, ?_⟩
      · intro h'
        exact hyx (Sym2.congr_right.1 h')
      · rw [gcls_of_mem_A hyA, h0]
    · obtain ⟨j, hj⟩ := hmemC _ he' h0
      have heA : s(v, x) ∉ A.edgeSet := fun h' => Set.disjoint_left.1 (hCA j) hj h'
      have hcj : gcls A C (s(v, x)) = j.val + 1 := gcls_of_mem_C hCC hj heA
      have hadj : (C j).Adj v x := (SimpleGraph.mem_edgeSet _).1 hj
      have hvU : v ∈ U j := (isCycleOn_mem_of_adj (hC j) hadj).1
      obtain ⟨y, hy, hyx⟩ := exists_other_adj (hC j) hvU hadj
      have hyC : s(v, y) ∈ (C j).edgeSet := (SimpleGraph.mem_edgeSet _).2 hy
      have hyA : s(v, y) ∉ A.edgeSet := fun h' => Set.disjoint_left.1 (hCA j) hyC h'
      refine ⟨s(v, y), (Graph.ofSimpleGraph_inc K).2
        ⟨(hK _).2 (Or.inr ⟨j, hyC⟩), Sym2.mem_mk_left v y⟩, ?_, ?_⟩
      · intro h'
        exact hyx (Sym2.congr_right.1 h')
      · rw [gcls_of_mem_C hCC hyC hyA, hcj]
  · intro e he
    obtain ⟨he', hze⟩ := (Graph.ofSimpleGraph_inc K).1 he
    dsimp only
    rw [Nat.add_sub_cancel]
    by_cases h0 : gcls A C e = 0
    · rw [h0]
      exact Nat.zero_le _
    · obtain ⟨j, hj⟩ := hmemC e he' h0
      have hzU' : z ∈ U j := mem_of_edge_mem (hC j) hj hze
      have hjm := hzU j hzU'
      have hnA : e ∉ A.edgeSet := fun h' => Set.disjoint_left.1 (hCA j) hj h'
      rw [gcls_of_mem_C hCC hj hnA]
      omega
  · have hp0A : s(z, p0) ∈ A.edgeSet := (SimpleGraph.mem_edgeSet A).2 hp0
    have hp0Z : s(z, p0) ≠ s(z, s) := fun h' => hp0s (Sym2.congr_right.1 h')
    have hp1A : s(s, p1) ∈ A.edgeSet := (SimpleGraph.mem_edgeSet A).2 hp1
    have hp1Z : s(s, p1) ≠ s(z, s) := by
      intro h'
      have hm : p1 ∈ s(z, s) := by
        rw [← h']
        exact Sym2.mem_mk_right s p1
      rcases Sym2.mem_iff.1 hm with h'' | h''
      · exact hp1z h''
      · exact hp1.ne h''.symm
    refine ⟨s(z, p0), s(s, p1), (Graph.ofSimpleGraph_inc K).2
      ⟨(hK _).2 (Or.inl ⟨hp0A, hp0Z⟩), Sym2.mem_mk_left z p0⟩, ?_, ?_,
      (Graph.ofSimpleGraph_inc K).2 ⟨(hK _).2 (Or.inl ⟨hp1A, hp1Z⟩), Sym2.mem_mk_left s p1⟩,
      ?_, ?_, ?_⟩
    · dsimp only
      exact gcls_of_mem_A hp0A
    · intro e he h0
      obtain ⟨he', hze⟩ := (Graph.ofSimpleGraph_inc K).1 he
      obtain ⟨hA', hZ⟩ := hA0 e h0 he'
      obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.1 hze
      have hadj : A.Adj z x := (SimpleGraph.mem_edgeSet A).1 hA'
      have hxs : x ≠ s := fun h' => hZ (by rw [h'])
      have hxp := (eq_of_ncard_two_nbr h2z hp0s.symm hzs hp0 hadj).resolve_left hxs
      rw [hxp]
    · dsimp only
      exact gcls_of_mem_A hp1A
    · intro e he h0
      obtain ⟨he', hse⟩ := (Graph.ofSimpleGraph_inc K).1 he
      obtain ⟨hA', hZ⟩ := hA0 e h0 he'
      obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.1 hse
      have hadj : A.Adj s x := (SimpleGraph.mem_edgeSet A).1 hA'
      have hxz : x ≠ z := fun h' => hZ (by rw [h']; exact Sym2.eq_swap)
      have hxp := (eq_of_ncard_two_nbr h2s hp1z.symm hzs.symm hp1 hadj).resolve_left hxz
      rw [hxp]
    · dsimp only
      rw [gbit_of_mem_A bA C bC (show s(z, p0) ∈ A.edgeSet from hp0A),
        gbit_of_mem_A bA C bC (show s(s, p1) ∈ A.edgeSet from hp1A)]
      have e1 : bA s(z, s) = bA s(z, p0) := hbA2 s p0 hzs hp0
      have e2 : bA s(s, z) ≠ bA s(s, p1) := hbA1 s z p1 hsz hzs.symm hp1 hp1z.symm
      have hsz' : s(s, z) = s(z, s) := Sym2.eq_swap
      rw [hsz'] at e2
      rw [← e1]
      exact e2


/-- The cardinality of a finite disjoint family is the cardinality of its union. -/
private lemma sum_ncard_eq_ncard_biUnion {α ι : Type*} [Finite α] (I : Finset ι) (T : ι → Set α)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (T i) (T j)) :
    ∑ i ∈ I, (T i).ncard = (⋃ i ∈ I, T i).ncard := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    have hd' : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (T i) (T j) := fun i hi j hj hij =>
      hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hdisj : Disjoint (T a) (⋃ i ∈ I, T i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hd a (Finset.mem_insert_self a I) i (Finset.mem_insert_of_mem hi)
        (fun h => ha (by rw [h]; exact hi))
    rw [Finset.sum_insert ha, Finset.set_biUnion_insert, Set.ncard_union_eq hdisj, ih hd']

/-- The root lies in the sets `U i` only for the first `m` indices. -/
private lemma zero_mem_gadgetU {n m r : ℕ} [NeZero n] (miss : Fin n → ℕ) {i : Fin (m + r)}
    (h : (0 : Fin n) ∈ gadgetU miss i) : (i : ℕ) < m := by
  by_contra hi
  rw [gadgetU_of_le miss (not_lt.1 hi)] at h
  exact (show (0 : Fin n) ≠ 0 ∧ _ from h).1 rfl

/-- The combinatorial choice of the sets: `miss v = j` when `v ∈ B_j`, for `1 ≤ j ≤ r`, and
`miss v = 0` for the other vertices. The union `B` has even size between `g` and `g + k`. -/
theorem exists_miss {k r g n : ℕ} [NeZero n] (hr : 2 ≤ r) (hrk : r < k) (hre : Even r)
    (hn : 2 * (k + g) ≤ n) :
    ∃ miss : Fin n → ℕ, miss 0 = 0 ∧ (∀ v, miss v ≤ r) ∧
      (∀ j, 1 ≤ j → j ≤ r → Odd {v | miss v = j}.ncard) ∧
      Even {v | miss v ≠ 0}.ncard ∧ g ≤ {v | miss v ≠ 0}.ncard ∧
      {v | miss v ≠ 0}.ncard ≤ g + k := by
  obtain ⟨b, hb2, hrb, hgb, hbk⟩ := exists_even_between (g := g) hrk hre
  have hr2 := Nat.even_iff.1 hre
  have hbn : b < n := by omega
  have hn1 : 1 < n := by omega
  refine ⟨fun v => missVal r b v.val, by simp [missVal], fun v => ?_, fun j hj1 hjr => ?_,
    ?_, ?_, ?_⟩
  · dsimp only [missVal]
    split_ifs <;> omega
  · by_cases hj : j = 1
    · subst hj
      have h : {v : Fin n | missVal r b v.val = 1} = {v | v.val ∈ ({1} ∪ Set.Ioc r b : Set ℕ)} := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc, missVal]
        split_ifs <;> constructor <;> intro hh <;> first | exact hh.elim | omega
      rw [h, ncard_val_preimage _ (fun x hx => by
        simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc] at hx
        omega)]
      rw [Set.ncard_union_eq (Set.disjoint_left.2 (fun x hx hx' => by
        simp only [Set.mem_singleton_iff, Set.mem_Ioc] at hx hx'
        omega))]
      rw [Set.ncard_singleton, ← Finset.coe_Ioc, Set.ncard_coe_finset, Nat.card_Ioc]
      exact Nat.odd_iff.2 (by omega)
    · have h : {v : Fin n | missVal r b v.val = j} = {v | v.val ∈ ({j} : Set ℕ)} := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, missVal]
        split_ifs <;> omega
      rw [h, ncard_val_preimage _ (fun x hx => by
        simp only [Set.mem_singleton_iff] at hx
        omega), Set.ncard_singleton]
      exact odd_one
  · rw [ncard_missVal_ne_zero hrb hbn]
    exact Nat.even_iff.2 hb2
  · rw [ncard_missVal_ne_zero hrb hbn]
    exact hgb
  · rw [ncard_missVal_ne_zero hrb hbn]
    exact hbk

open Classical in
/-- The number of indices whose set contains `v`, corrected by the root and by the label of
`v`, is `m + r`. -/
private lemma cnt_identity_set {n m r : ℕ} [NeZero n] (miss : Fin n → ℕ) (h0 : miss 0 = 0)
    (hle : ∀ v, miss v ≤ r) (v : Fin n) :
    {i : Fin (m + r) | v ∈ gadgetU miss i}.ncard + (if v = 0 then r else 0) +
      (if miss v = 0 then 0 else 1) = m + r := by
  rw [ncard_setOf_mem_eq_sum]
  exact cnt_identity miss h0 hle v

open Classical in
/-- The degree of a vertex `v ≠ 0` of `A` plus twice the number of cycles through it is
`2 (m + r)`. -/
private lemma nbr_add_cnt_of_ne_zero {n m r : ℕ} [NeZero n] (miss : Fin n → ℕ) (h0 : miss 0 = 0)
    (hle : ∀ v, miss v ≤ r) (W : Set (Fin n)) (hmemW : ∀ v, v ∈ W ↔ (v = 0 ∨ miss v ≠ 0))
    (A : SimpleGraph (Fin n)) (hA : IsCycleOn A W) {v : Fin n} (hv : v ≠ 0) :
    (A.neighborSet v).ncard + 2 * {i : Fin (m + r) | v ∈ gadgetU miss i}.ncard = 2 * (m + r) := by
  have hc := cnt_identity_set (m := m) miss h0 hle v
  rw [ncard_neighborSet_cycle hA v]
  by_cases hm : miss v = 0
  · have hWv : v ∉ W := fun h => by
      rcases (hmemW v).1 h with h' | h'
      · exact hv h'
      · exact h' hm
    have e1 : (if v ∈ W then 2 else 0) = 0 := by simp [hWv]
    have e2 : (if v = 0 then r else 0) = 0 := by simp [hv]
    have e3 : (if miss v = 0 then 0 else 1) = 0 := by simp [hm]
    omega
  · have hWv : v ∈ W := (hmemW v).2 (Or.inr hm)
    have e1 : (if v ∈ W then 2 else 0) = 2 := by simp [hWv]
    have e2 : (if v = 0 then r else 0) = 0 := by simp [hv]
    have e3 : (if miss v = 0 then 0 else 1) = 1 := by simp [hm]
    omega

/-- The edges of `(A minus zs) ⊔ ⨆ C i`. -/
private lemma mem_edgeSet_del_sup {V : Type*} {m : ℕ} (A : SimpleGraph V) (z s : V)
    (C : Fin m → SimpleGraph V) (e : Sym2 V) :
    e ∈ ((A.deleteEdges {s(z, s)}) ⊔ ⨆ i, C i).edgeSet ↔
      (e ∈ A.edgeSet ∧ e ≠ s(z, s)) ∨ ∃ i, e ∈ (C i).edgeSet := by
  simp [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_iSup, SimpleGraph.edgeSet_deleteEdges]


/-- The deleted edge `s z` is not an edge of `(A minus z s) ⊔ ⨆ C i` in the reverse direction. -/
private lemma not_adj_K_back {V : Type*} {m : ℕ} (A : SimpleGraph V) {z s : V}
    (C : Fin m → SimpleGraph V) (hCA : ∀ i, Disjoint (C i).edgeSet A.edgeSet)
    (hA : A.Adj z s) : ¬ ((A.deleteEdges {s(z, s)}) ⊔ ⨆ i, C i).Adj s z := by
  intro h
  rcases (SimpleGraph.sup_adj _ _ _ _).1 h with h1 | h1
  · rw [SimpleGraph.deleteEdges_adj] at h1
    exact h1.2 (Set.mem_singleton_iff.2 Sym2.eq_swap)
  · obtain ⟨i, hi⟩ := SimpleGraph.iSup_adj.1 h1
    exact Set.disjoint_left.1 (hCA i) ((SimpleGraph.mem_edgeSet (C i)).2 hi)
      ((SimpleGraph.mem_edgeSet A).2 hA.symm)

/-- The degree in `ofSimpleGraph K` is the number of neighbours in `K`. -/
private lemma degree_eq_nbr {V : Type*} (K : SimpleGraph V) (x : V) :
    (Graph.ofSimpleGraph K).degree x = (K.neighborSet x).ncard :=
  MECD.PoleChains.degree_ofSimpleGraph_eq_ncard K x

/-- The vertex count of `ofSimpleGraph K` on `Fin n`. -/
private lemma vertexSet_ncard_ofSimpleGraph {n : ℕ} (K : SimpleGraph (Fin n)) :
    (Graph.ofSimpleGraph K).vertexSet.ncard = n := by
  rw [show (Graph.ofSimpleGraph K).vertexSet = Set.univ from rfl]
  simp

/-- The cut bound works for either parity of the cycles avoiding the root. -/
def HasGadgetPartition {V : Type*} (K : SimpleGraph V) (x s : V) (m r : ℕ) (lengths : ℕ → Prop) :
    Prop :=
  ∃ (P : K.Walk x s) (H : Fin m → SimpleGraph V) (C : Fin r → SimpleGraph V),
    P.IsPath ∧ Even P.length ∧ (∀ i, IsCycleOn (H i) Set.univ) ∧
    (∀ j, ∃ U : Set V, IsCycleOn (C j) U ∧ lengths U.ncard ∧ x ∉ U) ∧
    (∀ i, Disjoint (H i).edgeSet {e | e ∈ P.edges}) ∧
    (∀ j, Disjoint (C j).edgeSet {e | e ∈ P.edges}) ∧
    (∀ i i', i ≠ i' → Disjoint (H i).edgeSet (H i').edgeSet) ∧
    (∀ j j', j ≠ j' → Disjoint (C j).edgeSet (C j').edgeSet) ∧
    (∀ i j, Disjoint (H i).edgeSet (C j).edgeSet) ∧
    K.edgeSet = {e | e ∈ P.edges} ∪ (⋃ i, (H i).edgeSet) ∪ ⋃ j, (C j).edgeSet

/-- In part (iii) of the gadget lemma the cycles avoiding the root have even length. -/
def HasGadgetDecomposition {V : Type*} (K : SimpleGraph V) (x s : V) (m r : ℕ) : Prop :=
  HasGadgetPartition K x s m r Even

/-- The edges of `C` crossing `S`. -/
private def crossing {V : Type*} (C : SimpleGraph V) (S : Set V) : Set (Sym2 V) :=
  {e ∈ C.edgeSet | ∃ p ∈ S, ∃ q ∉ S, e = s(p, q)}

/-- A path has at most one edge at its last vertex. -/
private lemma ncard_path_end_le {V : Type*} [Finite V] {K : SimpleGraph V} {x s : V}
    (P : K.Walk x s) (hP : P.IsPath) : {y | s(s, y) ∈ P.edges}.ncard ≤ 1 := by
  have h : ∀ {a b : V} (Q : K.Walk a b), Q.IsPath → {y | s(a, y) ∈ Q.edges}.ncard ≤ 1 := by
    intro a b Q hQ
    cases Q with
    | nil => simp
    | @cons _ c _ hac Q =>
      have hsub : {y | s(a, y) ∈ (SimpleGraph.Walk.cons hac Q).edges} ⊆ {c} := by
        intro y hy
        rw [Set.mem_ofPred_eq, SimpleGraph.Walk.edges_cons, List.mem_cons] at hy
        rcases hy with hy | hy
        · exact Sym2.congr_right.1 hy
        · exact absurd (Q.fst_mem_support_of_mem_edges hy) ((SimpleGraph.Walk.cons_isPath_iff _ _).1 hQ).2
      exact (Set.ncard_le_ncard hsub).trans (Set.ncard_singleton c).le
  simpa using h P.reverse hP.reverse

/-- The cut bound in the proof of paper `thm:index-transfer`. By the degrees (i), every vertex
outside the path `P` lies on all `r` cycles avoiding `x`, and `s` lies on one of them, say `C`. So a
cut splitting the gadget contains an edge of `P ∪ C` and two edges of each Hamilton cycle. -/
theorem HasGadgetPartition.cut {V : Type*} [Finite V] {K : SimpleGraph V} {x s : V} {m r : ℕ}
    {lengths : ℕ → Prop} (h : HasGadgetPartition K x s m r lengths) (hr : 2 ≤ r)
    (hs : (K.neighborSet s).ncard + 1 = 2 * (m + r))
    (ho : ∀ v, v ≠ x → v ≠ s → (K.neighborSet v).ncard = 2 * (m + r))
    {S : Set V} {u v : V} (hu : u ∈ S) (hv : v ∉ S) :
    2 * m + 1 ≤ ((Graph.ofSimpleGraph K).edgeBoundary S).ncard := by
  classical
  obtain ⟨P, H, C, hP, -, hH, hC, hHP, -, hHH, -, HC, hK⟩ := h
  choose U hU _ _ using hC
  have hHK : ∀ i, (H i).edgeSet ⊆ K.edgeSet := fun i e he => by
    rw [hK]; exact Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i, he⟩))
  have hCK : ∀ j, (C j).edgeSet ⊆ K.edgeSet := fun j e he => by
    rw [hK]; exact Or.inr (Set.mem_iUnion.2 ⟨j, he⟩)
  -- the degree of a vertex counted along the pieces
  have hdeg : ∀ w, (K.neighborSet w).ncard ≤ {y | s(w, y) ∈ P.edges}.ncard + 2 * m +
      2 * (Finset.univ.filter fun j => w ∈ U j).card := by
    intro w
    have hsub : K.neighborSet w ⊆ {y | s(w, y) ∈ P.edges} ∪ (⋃ i, (H i).neighborSet w) ∪
        ⋃ j, (C j).neighborSet w := by
      intro y hy
      have hy' : s(w, y) ∈ K.edgeSet := hy
      rw [hK] at hy'
      rcases hy' with (hy' | hy') | hy'
      · exact Or.inl (Or.inl hy')
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hy'
        exact Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i, hi⟩))
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hy'
        exact Or.inr (Set.mem_iUnion.2 ⟨j, hj⟩)
    have h1 : (⋃ i, (H i).neighborSet w).ncard ≤ 2 * m := by
      refine (Set.ncard_iUnion_le_of_fintype _).trans ?_
      rw [Finset.sum_congr rfl fun i _ => (hH i).ncard_neighborSet w (Set.mem_univ w)]
      simp [mul_comm]
    have h2 : (⋃ j, (C j).neighborSet w).ncard ≤
        2 * (Finset.univ.filter fun j => w ∈ U j).card := by
      refine (Set.ncard_iUnion_le_of_fintype _).trans ?_
      rw [Finset.sum_congr rfl fun j _ => ncard_neighborSet_cycle (hU j) w, ← Finset.sum_filter]
      simp [mul_comm]
    have h3 := Set.ncard_le_ncard hsub
    have h4 := Set.ncard_union_le ({y | s(w, y) ∈ P.edges} ∪ ⋃ i, (H i).neighborSet w)
      (⋃ j, (C j).neighborSet w)
    have h5 := Set.ncard_union_le {y | s(w, y) ∈ P.edges} (⋃ i, (H i).neighborSet w)
    omega
  obtain ⟨j₀, hj₀⟩ : ∃ j, s ∈ U j := by
    have h1 := hdeg s
    have h2 := ncard_path_end_le P hP
    obtain ⟨j, hj⟩ := Finset.card_pos.1
      (show 0 < (Finset.univ.filter fun j => s ∈ U j).card by omega)
    exact ⟨j, (Finset.mem_filter.1 hj).2⟩
  have hout : ∀ w, w ∉ P.support → w ∈ U j₀ := by
    intro w hw
    have h1 := hdeg w
    have h2 : {y | s(w, y) ∈ P.edges} = ∅ := Set.eq_empty_of_forall_notMem fun y hy =>
      hw (P.fst_mem_support_of_mem_edges hy)
    rw [h2, Set.ncard_empty, ho w (fun h => hw (h ▸ P.start_mem_support))
      (fun h => hw (h ▸ P.end_mem_support))] at h1
    have h3 : (Finset.univ.filter fun j => w ∈ U j) = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by
        rw [Fintype.card_fin]; omega))
    have h4 := Finset.mem_univ j₀
    rw [← h3] at h4
    exact (Finset.mem_filter.1 h4).2
  -- an edge of `P ∪ C` in the cut
  obtain ⟨e₀, he₀K, he₀H, he₀S⟩ : ∃ e ∈ K.edgeSet, (∀ i, e ∉ (H i).edgeSet) ∧
      ∃ p ∈ S, ∃ q ∉ S, e = s(p, q) := by
    by_cases hsplit : ∃ w ∈ P.support, ¬ (w ∈ S ↔ x ∈ S)
    · obtain ⟨w, hw, hwx⟩ := hsplit
      have hPe : ∀ {e}, e ∈ P.edges → e ∈ K.edgeSet ∧ ∀ i, e ∉ (H i).edgeSet := fun he =>
        ⟨P.edges_subset_edgeSet he, fun i hi => Set.disjoint_left.1 (hHP i) hi he⟩
      have hd : ∀ d ∈ (P.takeUntil w hw).darts, s(d.fst, d.snd) ∈ P.edges := fun d hd =>
        P.edges_takeUntil_subset_edges hw (List.mem_map_of_mem (f := SimpleGraph.Dart.edge) hd)
      by_cases hx : x ∈ S
      · obtain ⟨d, hd1, h1, h2⟩ := (P.takeUntil w hw).exists_boundary_dart S hx (by tauto)
        exact ⟨_, (hPe (hd d hd1)).1, (hPe (hd d hd1)).2, _, h1, _, h2, rfl⟩
      · obtain ⟨d, hd1, h1, h2⟩ := (P.takeUntil w hw).exists_boundary_dart Sᶜ hx (by
          simp only [Set.mem_compl_iff, not_not]; tauto)
        exact ⟨_, (hPe (hd d hd1)).1, (hPe (hd d hd1)).2, _, not_not.1 h2, _, h1, Sym2.eq_swap⟩
    · push Not at hsplit
      have hsx := hsplit s P.end_mem_support
      have hcyc : (crossing (C j₀) S).Nonempty := by
        refine Set.nonempty_of_ncard_ne_zero ?_
        by_cases hx : x ∈ S
        · have h1 := (hU j₀).two_le_cut hj₀ (hout v fun h => hv ((hsplit v h).2 hx)) (hsx.2 hx) hv
          exact fun h => by unfold crossing at h; omega
        · have h1 := (hU j₀).two_le_cut (hout u fun h => hx ((hsplit u h).1 hu)) hj₀ hu
            (fun h => hx (hsx.1 h))
          exact fun h => by unfold crossing at h; omega
      obtain ⟨e, he, hS⟩ := hcyc
      exact ⟨e, hCK j₀ he, fun i hi => Set.disjoint_left.1 (HC i j₀) hi he, hS⟩
  have hbd : ∀ e ∈ K.edgeSet, (∃ p ∈ S, ∃ q ∉ S, e = s(p, q)) →
      e ∈ (Graph.ofSimpleGraph K).edgeBoundary S := by
    rintro e he ⟨p, hp, q, hq, rfl⟩
    exact ⟨p, hp, q, hq, (Graph.ofSimpleGraph_isLink_iff K _ p q).2 ⟨rfl, he⟩⟩
  have hsum : 2 * m ≤ (⋃ i ∈ Finset.univ, crossing (H i) S).ncard := by
    rw [← sum_ncard_eq_ncard_biUnion Finset.univ (fun i => crossing (H i) S) fun i _ j _ hij =>
      Set.disjoint_left.2 fun e he he' => Set.disjoint_left.1 (hHH i j hij) he.1 he'.1]
    calc 2 * m = ∑ _i : Fin m, 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        (hH i).two_le_cut (Set.mem_univ u) (Set.mem_univ v) hu hv
  have hnot : e₀ ∉ ⋃ i ∈ Finset.univ, crossing (H i) S := fun h => by
    obtain ⟨i, -, hi⟩ := Set.mem_iUnion₂.1 h
    exact he₀H i hi.1
  have hins := Set.ncard_insert_of_notMem hnot
  have hle := Set.ncard_le_ncard (Set.insert_subset (hbd e₀ he₀K he₀S)
    (Set.iUnion₂_subset fun i _ e he => hbd e (hHK i he.1) he.2) :
    insert e₀ (⋃ i ∈ Finset.univ, crossing (H i) S) ⊆ (Graph.ofSimpleGraph K).edgeBoundary S)
  omega

/-- The construction works for either order parity. The cycles added to the auxiliary cycle have
the parity of `n`. Only the colouring needs `n` even. -/
theorem exists_gadget_core {k r g n : ℕ} (hr : 2 ≤ r) (hrk : r < k) (hre : Even r) (hg : 3 ≤ g)
    (hn : gadgetOrder k g ≤ n) :
    ∃ (K : SimpleGraph (Fin n)) (x s : Fin n),
      GadgetCore (ofSimpleGraph K) x s k r g ∧ ¬ K.Adj x s ∧
      (g : ℕ∞) ≤ (K ⊔ SimpleGraph.edge x s).egirth ∧
      HasGadgetPartition K x s (k - r) r (fun l => l % 2 = n % 2) ∧
      (Even n → ∃ col, GadgetColouring (ofSimpleGraph K) x s k r col) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + r := ⟨k - r, by omega⟩
  have hnord : 4 * moore (2 * (m + r)) (g - 1) + 2 * (m + r + g) ≤ n := hn
  have : NeZero n := ⟨by omega⟩
  obtain ⟨miss, h0, hle, hodd, hBeven, hBg, hBk⟩ :=
    exists_miss (k := m + r) (g := g) (n := n) hr hrk hre (by omega)
  -- the auxiliary cycle on the root and the vertices with non-zero label
  obtain ⟨W, hmemW⟩ : ∃ W : Set (Fin n), ∀ v, v ∈ W ↔ (v = 0 ∨ miss v ≠ 0) :=
    ⟨{v | v = 0 ∨ miss v ≠ 0}, fun _ => Iff.rfl⟩
  have h0W : (0 : Fin n) ∈ W := (hmemW 0).2 (Or.inl rfl)
  have hWeq : W = insert 0 {v : Fin n | miss v ≠ 0} := by
    ext v
    rw [hmemW]
    simp
  have hW0 : (0 : Fin n) ∉ {v : Fin n | miss v ≠ 0} := by simp [h0]
  have hWcard : W.ncard = {v : Fin n | miss v ≠ 0}.ncard + 1 := by
    rw [hWeq, Set.ncard_insert_of_notMem hW0]
  have hWodd : Odd W.ncard := Nat.odd_iff.2 (by have := Nat.even_iff.1 hBeven; omega)
  obtain ⟨A, hA⟩ := exists_isCycleOn W (Set.toFinite W) (by omega)
  have hgW : (g : ℕ∞) ≤ (W.ncard : ℕ∞) := by exact_mod_cast (show g ≤ W.ncard by omega)
  have hAg : (g : ℕ∞) ≤ A.egirth := hgW.trans hA.le_egirth
  have hnbr0 : (A.neighborSet 0).ncard = 2 := by
    rw [ncard_neighborSet_cycle hA 0]
    simp [h0W]
  obtain ⟨s, hs⟩ := Set.nonempty_of_ncard_ne_zero (s := A.neighborSet 0) (by omega)
  have hAs : A.Adj 0 s := hs
  have hs0 : s ≠ 0 := hAs.ne.symm
  have hsW : s ∈ W := (isCycleOn_mem_of_adj hA hAs).2
  have hnbrs : (A.neighborSet s).ncard = 2 := by
    rw [ncard_neighborSet_cycle hA s]
    simp [hsW]
  have hdeg : ∀ v, (A.neighborSet v).ncard +
      2 * {i | v ∈ gadgetU (m := m) (r := r) miss i}.ncard ≤ 2 * (m + r) := by
    intro v
    by_cases hv : v = 0
    · subst hv
      have hc := cnt_identity_set (m := m) miss h0 hle 0
      have e1 : (if (0 : Fin n) = 0 then r else 0) = r := by simp
      have e2 : (if miss 0 = 0 then 0 else 1) = 0 := by simp [h0]
      omega
    · exact le_of_eq (nbr_add_cnt_of_ne_zero (m := m) miss h0 hle W hmemW A hA hv)
  have hcard : ∀ i : Fin (m + r),
      4 * moore (2 * (m + r)) (g - 1) < (gadgetU (m := m) (r := r) miss i).ncard := by
    intro i
    have := card_le_gadgetU (m := m) (r := r) miss h0 i
    omega
  obtain ⟨C, hC, hCA, hCC, hgK⟩ := exists_prescribed_cycles (D := 2 * (m + r)) (g := g)
    (by omega) hg A hAg (gadgetU (m := m) (r := r) miss) hcard hdeg
  obtain ⟨K, hK⟩ : ∃ K : SimpleGraph (Fin n),
      K = (A.deleteEdges {s(0, s)}) ⊔ ⨆ i, C i := ⟨_, rfl⟩
  have hKK : K ≤ A ⊔ ⨆ i, C i := by
    rw [hK]
    exact sup_le_sup (SimpleGraph.deleteEdges_le _) le_rfl
  have hCK : ∀ i, C i ≤ K := fun i => by
    rw [hK]
    exact le_sup_of_le_right (le_iSup C i)
  have hKnbr : ∀ v, (K.neighborSet v).ncard =
      ((A.deleteEdges {s(0, s)}).neighborSet v).ncard +
        2 * {i | v ∈ gadgetU (m := m) (r := r) miss i}.ncard := by
    intro v
    rw [hK]
    exact ncard_nbr_K A (gadgetU (m := m) (r := r) miss) C hC hCA hCC v
  have hKedge : ∀ e, e ∈ K.edgeSet ↔
      (e ∈ A.edgeSet ∧ e ≠ s(0, s)) ∨ ∃ i, e ∈ (C i).edgeSet := by
    intro e
    rw [hK]
    exact mem_edgeSet_del_sup A 0 s C e
  have hnotadj : ¬ K.Adj s 0 := by
    rw [hK]
    exact not_adj_K_back A C hCA hAs
  have hKs0 : (A ⊔ ⨆ i, C i).Adj s 0 := (SimpleGraph.sup_adj _ _ _ _).2 (Or.inl hAs.symm)
  have hgirth : (Graph.ofSimpleGraph K).GirthAtLeast g :=
    (Graph.girthAtLeast_ofSimpleGraph_iff_le_egirth K g).2
      (hgK.trans (SimpleGraph.egirth_anti hKK))
  have hfar : ∀ p : (Graph.ofSimpleGraph K).Walk 0 s, g ≤ p.length + 1 :=
    fun p => far_of_egirth hKK hKs0 hnotadj hgK p
  -- connectivity from a Hamilton cycle on the first index set
  obtain ⟨i0, hi0v⟩ : ∃ i0 : Fin (m + r), (i0 : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hi0lt : (i0 : ℕ) < m := by omega
  have hC0 : IsCycleOn (C i0) Set.univ := by
    have h := hC i0
    rwa [gadgetU_of_lt miss hi0lt] at h
  obtain ⟨M, φ, ε, hM, hrun, hrφ, -⟩ := hC0.exists_cycRun (hCK i0)
  have : NeZero M := ⟨by omega⟩
  have hconn : (Graph.ofSimpleGraph K).Connected := hrun.connected hrφ
  have hconn_del : ∀ v ∈ (Graph.ofSimpleGraph K).vertexSet,
      ((Graph.ofSimpleGraph K).induce ((Graph.ofSimpleGraph K).vertexSet \ {v})).Connected :=
    fun v _ => hrun.connected_delete (by omega) hrφ v
  -- degrees
  have hVn : (Graph.ofSimpleGraph K).vertexSet.ncard = n := vertexSet_ncard_ofSimpleGraph K
  have hcnt0 : {i : Fin (m + r) | (0 : Fin n) ∈ gadgetU (m := m) (r := r) miss i}.ncard = m := by
    have hc := cnt_identity_set (m := m) miss h0 hle 0
    have e1 : (if (0 : Fin n) = 0 then r else 0) = r := by simp
    have e2 : (if miss 0 = 0 then 0 else 1) = 0 := by simp [h0]
    omega
  have hdr : (Graph.ofSimpleGraph K).degree 0 = 2 * (m + r - r) + 1 := by
    rw [degree_eq_nbr, hKnbr 0, ncard_nbr_delete_left A hAs, hnbr0, hcnt0]
    omega
  have hds : (Graph.ofSimpleGraph K).degree s + 1 = 2 * (m + r) := by
    have hc := nbr_add_cnt_of_ne_zero (m := m) miss h0 hle W hmemW A hA hs0
    rw [degree_eq_nbr, hKnbr s, ncard_nbr_delete_right A hAs]
    omega
  have hdo : ∀ v, v ≠ 0 → v ≠ s → (Graph.ofSimpleGraph K).degree v = 2 * (m + r) := by
    intro v hv0 hvs
    rw [degree_eq_nbr, hKnbr v, ncard_nbr_delete_other A hv0 hvs]
    exact nbr_add_cnt_of_ne_zero (m := m) miss h0 hle W hmemW A hA hv0
  -- The structural properties do not use a colouring.
  have hfin_v : (Graph.ofSimpleGraph K).vertexSet.Finite := Set.toFinite _
  have hfin_e : (Graph.ofSimpleGraph K).edgeSet.Finite := Set.toFinite _
  -- the path left by the auxiliary cycle, and the decomposition
  obtain ⟨P, hP, hPl, hPe⟩ := hA.exists_path_of_adj hAs (K := K)
    (fun e he hne' => (hKedge e).2 (Or.inl ⟨he, hne'⟩))
  have hPC : ∀ i, Disjoint (C i).edgeSet {e | e ∈ P.edges} := fun i =>
    (hCA i).mono_right fun e he => ((hPe e).1 he).1
  have hdec : HasGadgetPartition K 0 s m r (fun l => l % 2 = n % 2) := by
    refine ⟨P, fun i => C (Fin.castAdd r i), fun j => C (Fin.natAdd m j), hP, ?_, fun i => ?_,
      fun j => ⟨_, hC _, parity_gadgetU miss h0 hodd _, fun h => ?_⟩, fun i => hPC _,
      fun j => hPC _, fun i i' h => hCC _ _ (fun h' => h (Fin.castAdd_injective m r h')),
      fun j j' h => hCC _ _ (fun h' => h (Fin.natAdd_injective r m h')),
      fun i j => hCC _ _ (fun h' => ?_), ?_⟩
    · have := Nat.odd_iff.1 hWodd
      exact Nat.even_iff.2 (by omega)
    · have h := hC (Fin.castAdd r i)
      rwa [gadgetU_of_lt miss (by simp)] at h
    · have := zero_mem_gadgetU miss h
      simp at this
    · have h2 := congrArg Fin.val h'
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h2
      omega
    · ext e
      rw [hKedge, ← hPe]
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro (h | ⟨i, hi⟩)
        · exact Or.inl (Or.inl h)
        · induction i using Fin.addCases with
          | left i => exact Or.inl (Or.inr ⟨i, hi⟩)
          | right j => exact Or.inr ⟨j, hi⟩
      · rintro ((h | ⟨i, hi⟩) | ⟨j, hj⟩)
        · exact Or.inl h
        · exact Or.inr ⟨_, hi⟩
        · exact Or.inr ⟨_, hj⟩
  have hcut : ∀ S : Set (Fin n), ∀ u ∈ (Graph.ofSimpleGraph K).vertexSet,
      ∀ v ∈ (Graph.ofSimpleGraph K).vertexSet, u ∈ S → v ∉ S →
      2 * (m + r - r) + 1 ≤ ((Graph.ofSimpleGraph K).edgeBoundary S).ncard := by
    intro S u _ v _ hu hv
    rw [Nat.add_sub_cancel]
    exact hdec.cut hr (by rw [← degree_eq_nbr, hds])
      (fun w h1 h2 => by rw [← degree_eq_nbr, hdo w h1 h2]) hu hv
  have hKplus : K ⊔ SimpleGraph.edge 0 s ≤ A ⊔ ⨆ i, C i := by
    refine sup_le hKK fun a b hab => ?_
    rw [SimpleGraph.edge_adj] at hab
    rcases hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hKs0.symm
    · exact hKs0
  refine ⟨K, 0, s, ?_, fun h => hnotadj h.symm, hgK.trans (SimpleGraph.egirth_anti hKplus),
    by rwa [Nat.add_sub_cancel], ?_⟩
  · exact ⟨inferInstance, hfin_v, hfin_e, by rw [hVn]; omega, Set.mem_univ _, Set.mem_univ _,
      hAs.ne, hdr, hds, fun v _ hv0 hvs => hdo v hv0 hvs, hgirth, hfar, hconn, hconn_del, hcut⟩
  · intro hne
    exact exists_gadgetColouring (m := m) (r := r) (z := 0) (s := s) hA hWodd hC hCA hCC
      (fun i => Nat.even_iff.mpr ((parity_gadgetU miss h0 hodd i).trans (Nat.even_iff.mp hne)))
      (fun i h => zero_mem_gadgetU (m := m) (r := r) miss h) hAs hKedge

/-- A gadget of every even order at least `N(k, g)` with the properties for index transfer. -/
theorem exists_gadget {k r g n : ℕ} (hr : 2 ≤ r) (hrk : r < k) (hre : Even r) (hg : 3 ≤ g)
    (hn : gadgetOrder k g ≤ n) (hne : Even n) :
    ∃ (K : SimpleGraph (Fin n)) (x s : Fin n),
      TransferGadget (ofSimpleGraph K) x s k r g ∧ ¬ K.Adj x s ∧
      (g : ℕ∞) ≤ (K ⊔ SimpleGraph.edge x s).egirth ∧ HasGadgetDecomposition K x s (k - r) r := by
  obtain ⟨K, x, s, h, ha, hgK, hdec, hc⟩ := exists_gadget_core hr hrk hre hg hn
  refine ⟨K, x, s, ⟨h, by rw [vertexSet_ncard_ofSimpleGraph]; exact hne, hc hne⟩, ha, hgK, ?_⟩
  have heq : (fun l : ℕ => l % 2 = n % 2) = Even := by
    funext l
    exact propext (by rw [Nat.even_iff, Nat.even_iff.mp hne])
  rw [heq] at hdec
  exact hdec

/-- A gadget exists for every even order at least `N(k, g)`: the form used in the index transfer. -/
theorem exists_transferGadget {k r g n : ℕ} (hr : 2 ≤ r) (hrk : r < k) (hre : Even r) (hg : 3 ≤ g)
    (hn : gadgetOrder k g ≤ n) (hne : Even n) :
    ∃ (K : SimpleGraph (Fin n)) (root s : Fin n),
      TransferGadget (ofSimpleGraph K) root s k r g := by
  obtain ⟨K, x, s, h, -⟩ := exists_gadget hr hrk hre hg hn hne
  exact ⟨K, x, s, h⟩

/-- Paper `lem:transfer-gadget` (the gadget lemma). The hypothesis `3 ≤ k` of the paper follows from
`2 ≤ r < k`. -/
theorem gadget_lemma (k : ℕ) {g : ℕ} (hg : 3 ≤ g) :
    ∃ N : ℕ, ∀ n, N ≤ n → Even n → ∀ r, Even r → 2 ≤ r → r < k →
      ∃ (K : SimpleGraph (Fin n)) (x s : Fin n), x ≠ s ∧ ¬ K.Adj x s ∧
        ((K.neighborSet x).ncard = 2 * k - 2 * r + 1 ∧ (K.neighborSet s).ncard = 2 * k - 1 ∧
          ∀ v, v ≠ x → v ≠ s → (K.neighborSet v).ncard = 2 * k) ∧
        (g : ℕ∞) ≤ (K ⊔ SimpleGraph.edge x s).egirth ∧
        HasGadgetDecomposition K x s (k - r) r := by
  refine ⟨gadgetOrder k g, fun n hn hne r hre hr hrk => ?_⟩
  obtain ⟨K, x, s, h, hadj, hgirth, hdec⟩ := exists_gadget hr hrk hre hg hn hne
  refine ⟨K, x, s, h.root_ne_s, hadj, ⟨?_, ?_, fun v hvx hvs => ?_⟩, hgirth, hdec⟩
  · rw [← degree_eq_nbr, h.degree_root]
    omega
  · have := h.degree_s
    rw [← degree_eq_nbr]
    omega
  · rw [← degree_eq_nbr]
    exact h.degree_other v (Set.mem_univ v) hvx hvs

end MECD.Section8
