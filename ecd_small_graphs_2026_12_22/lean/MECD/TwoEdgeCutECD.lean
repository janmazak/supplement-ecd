module

public import MECD.Core
public import MECD.TwoEdgeCutWalk

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Palette bookkeeping for a 2-edge cut (P15)

General facts about `Graph.HasKECD` used by the decomposition at a proper 2-edge cut:

* `MECD.hasKECD_of_family`: a finite indexed family of elementary even cycles that covers and
  uniquely determines the edges, with a colouring whose colour classes are vertex-disjoint, is a
  `k`-ecd.
* `MECD.ecdIndex_eq_max`: for up-closed palette predicates `P, Q`, the index of the conjunction is
  the maximum of the two indices.
-/

namespace MECD

open Graph

universe u v

variable {α : Type u} {β : Type v}

/-- A finite family of even elementary cycles covering each edge exactly once, with colours in
`Fin k` such that cycles of equal colour are vertex-disjoint, is a `k`-ecd. -/
theorem hasKECD_of_family {G : Graph α β} {k : ℕ} {ι : Type*} [Finite ι]
    (cyc : ι → Graph.Walk.Cycle (G := G)) (heven : ∀ i, Even (cyc i).walk.length)
    (hcov : ∀ e, e ∈ E(G) ↔ ∃ i, e ∈ (cyc i).walk.edges)
    (huniq : ∀ {e : β} {i j : ι}, e ∈ (cyc i).walk.edges → e ∈ (cyc j).walk.edges → i = j)
    (col : ι → Fin k)
    (hcol : ∀ i j, i ≠ j → col i = col j → Disjoint (cyc i).vertexSupport (cyc j).vertexSupport) :
    Graph.HasKECD G k := by
  have := Fintype.ofFinite ι
  let eq := Fintype.equivFin ι
  have hcovD : ∀ e, e ∈ E(G) ↔
      ∃ j : Fin (Fintype.card ι), e ∈ (cyc (eq.symm j)).walk.edges := by
    intro e
    rw [hcov e]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨eq i, by rw [Equiv.symm_apply_apply]; exact hi⟩
    · rintro ⟨j, hj⟩
      exact ⟨eq.symm j, hj⟩
  have huniqD : ∀ {e : β} {i j : Fin (Fintype.card ι)},
      e ∈ (cyc (eq.symm i)).walk.edges → e ∈ (cyc (eq.symm j)).walk.edges → i = j :=
    fun hi hj => eq.symm.injective (huniq hi hj)
  let D : Graph.EvenCycleDecomposition G :=
    { count := Fintype.card ι, cycles := fun j => cyc (eq.symm j),
      even := fun j => heven _, covers := hcovD, unique := huniqD }
  refine ⟨D, fun j => col (eq.symm j), ?_⟩
  intro i j hij hc
  exact hcol _ _ (fun h => hij (eq.symm.injective h)) hc

/-- The index of a conjunction of two up-closed palette predicates is the maximum of the two
indices. -/
theorem iInf_and_eq_max (P Q : ℕ → Prop) (hP : ∀ k l, k ≤ l → P k → P l)
    (hQ : ∀ k l, k ≤ l → Q k → Q l) :
    (⨅ (k : ℕ) (_ : P k ∧ Q k), (k : ℕ∞)) =
      max (⨅ (k : ℕ) (_ : P k), (k : ℕ∞)) (⨅ (k : ℕ) (_ : Q k), (k : ℕ∞)) := by
  apply le_antisymm
  · by_cases hm : max (⨅ (k : ℕ) (_ : P k), (k : ℕ∞)) (⨅ (k : ℕ) (_ : Q k), (k : ℕ∞)) = ⊤
    · rw [hm]; exact le_top
    obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.mp hm
    have ha : (⨅ (k : ℕ) (_ : P k), (k : ℕ∞)) ≤ N := by
      rw [hN]; exact le_max_left _ _
    have hb : (⨅ (k : ℕ) (_ : Q k), (k : ℕ∞)) ≤ N := by
      rw [hN]; exact le_max_right _ _
    -- some palette `k ≤ N` works for `P`, and some for `Q`
    have hkP : ∃ k, P k ∧ k ≤ N := by
      by_contra hno
      have hno' : ∀ k, P k → N < k := fun k hk =>
        lt_of_not_ge (fun hle => hno ⟨k, hk, hle⟩)
      have hge : ((N + 1 : ℕ) : ℕ∞) ≤ ⨅ (k : ℕ) (_ : P k), (k : ℕ∞) :=
        le_iInf₂ fun k hk => by exact_mod_cast (hno' k hk)
      have hlt : (N : ℕ∞) < ((N + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self N
      exact absurd (lt_of_lt_of_le hlt (hge.trans ha)) (lt_irrefl _)
    have hkQ : ∃ k, Q k ∧ k ≤ N := by
      by_contra hno
      have hno' : ∀ k, Q k → N < k := fun k hk =>
        lt_of_not_ge (fun hle => hno ⟨k, hk, hle⟩)
      have hge : ((N + 1 : ℕ) : ℕ∞) ≤ ⨅ (k : ℕ) (_ : Q k), (k : ℕ∞) :=
        le_iInf₂ fun k hk => by exact_mod_cast (hno' k hk)
      have hlt : (N : ℕ∞) < ((N + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self N
      exact absurd (lt_of_lt_of_le hlt (hge.trans hb)) (lt_irrefl _)
    obtain ⟨k₁, hk₁, hk₁N⟩ := hkP
    obtain ⟨k₂, hk₂, hk₂N⟩ := hkQ
    have hPN : P N := hP k₁ N hk₁N hk₁
    have hQN : Q N := hQ k₂ N hk₂N hk₂
    rw [← hN]
    exact iInf₂_le N ⟨hPN, hQN⟩
  · exact le_iInf₂ fun k hk =>
      max_le (iInf₂_le k hk.1) (iInf₂_le k hk.2)

namespace ProperTwoEdgeCut

variable {G : Graph α β} {A : Set α}

/-- A walk avoiding `e₁` whose ends lie on opposite sides of the cut uses `e₂`. -/
theorem cut_edge_on_path (T : ProperTwoEdgeCut G A) {s t : α} (R : G.Walk s t)
    (hnot : T.e₁ ∉ R.edges) (hst : s ∈ A ↔ t ∉ A) : T.e₂ ∈ R.edges := by
  by_contra hno
  have hav : ∀ f ∈ R.edges, f ≠ T.e₁ ∧ f ≠ T.e₂ := fun f hf =>
    ⟨fun h => hnot (h ▸ hf), fun h => hno (h ▸ hf)⟩
  have hside := T.mem_side_iff_of_avoid R hav t (Graph.Walk.finish_mem_vertices R)
  by_cases hs : s ∈ A
  · exact (hst.mp hs) (hside.mpr hs)
  · exact hs (hst.mpr (fun ht => hs (hside.mp ht)))

/-- An elementary cycle through the cut edge `e₁` contains `e₂`, and its A-side part is a
vertex-nodup path inside `A` between `x₁` and `x₂`. The path contains every edge of the cycle that
lies inside `A`. -/
theorem cycle_piece (T : ProperTwoEdgeCut G A) (C : Graph.Walk.Cycle (G := G))
    (hC : T.e₁ ∈ C.walk.edges) :
    ∃ (a b : α) (PA : G.Walk a b), PA.IsPath ∧ (∀ z ∈ PA.vertices, z ∈ A) ∧
      ((a = T.x₁ ∧ b = T.x₂) ∨ (a = T.x₂ ∧ b = T.x₁)) ∧
      (∀ f ∈ PA.edges, f ∈ C.walk.edges) ∧
      (∀ f ∈ C.walk.edges, f ∈ G.innerEdges A → f ∈ PA.edges) ∧
      (∀ z ∈ PA.vertices, z ∈ C.walk.tails) := by
  obtain ⟨x, y, hl, R, hRp, hmem, hnot, _, hRtails⟩ := C.exists_path_of_mem_edges hC
  have hxy : (x = T.x₁ ∧ y = T.y₁) ∨ (x = T.y₁ ∧ y = T.x₁) :=
    Sym2.eq_iff.mp (((Graph.IsLink.isLink_iff_sym2_eq T.link₁).mp hl).symm)
  have hst : y ∈ A ↔ x ∉ A := by
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      exact ⟨fun h => absurd h T.y₁_mem.2, fun h => absurd T.x₁_mem h⟩
    · rw [h1, h2]
      exact ⟨fun _ => T.y₁_mem.2, fun _ => T.x₁_mem⟩
  have hinR : T.e₂ ∈ R.edges := T.cut_edge_on_path R hnot hst
  obtain ⟨u, v, hl2, p, q, hRe, hp, hq, hpe, hqe, hfe, hfq, hpside, hqside, htv⟩ :=
    T.split_path R hRp hnot hinR
  have huv : (u = T.x₂ ∧ v = T.y₂) ∨ (u = T.y₂ ∧ v = T.x₂) :=
    Sym2.eq_iff.mp (((Graph.IsLink.isLink_iff_sym2_eq T.link₂).mp hl2).symm)
  have hy₂ : T.y₂ ∉ A := T.y₂_mem.2
  have hx₂ : T.x₂ ∈ A := T.x₂_mem
  -- every edge of `R` lies in `p`, is `e₂`, or lies in `q`
  have hRv_p : ∀ z ∈ p.vertices, z ∈ R.vertices := fun z hz => by
    rw [hRe, Graph.Walk.vertices_append_eq]
    exact List.mem_append_left _ hz
  have hRv_q : ∀ z ∈ q.vertices, z ∈ R.vertices := fun z hz => by
    rw [hRe, Graph.Walk.vertices_append_eq]
    exact List.mem_append_right _ (by simpa [Graph.Walk.vertices] using hz)
  have hRsplit : ∀ f ∈ R.edges, f ∈ p.edges ∨ f = T.e₂ ∨ f ∈ q.edges := by
    intro f hf
    rw [hRe] at hf
    simpa [Graph.Walk.edges_append, Graph.Walk.edges] using hf
  by_cases hyA : y ∈ A
  · -- `y ∈ A`, so `y = x₁`, `x = y₁`: the A-piece is `p`, from `x₁` to `x₂`
    have hy1 : y = T.x₁ := by
      rcases hxy with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact absurd (h2 ▸ hyA) T.y₁_mem.2
      · exact h2
    have hx1 : x = T.y₁ := by
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact absurd (h2 ▸ hyA) T.y₁_mem.2
      · exact h1
    have hu_in : u ∈ A := (hpside u (Graph.Walk.finish_mem_vertices p)).mpr hyA
    have hu2 : u = T.x₂ := by
      rcases huv with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1
      · exact absurd (h1 ▸ hu_in) hy₂
    refine ⟨y, u, p, hp, fun z hz => (hpside z hz).mpr hyA, Or.inl ⟨hy1, hu2⟩, ?_, ?_, ?_⟩
    · intro f hf
      exact (hmem f).mpr (Or.inr (hfe f hf))
    swap
    · intro z hz
      exact hRtails z (hRv_p z hz)
    · intro f hfC hfin
      rcases (hmem f).mp hfC with h | h
      · exfalso
        have hin1 := (Graph.mem_innerEdges_iff G T.link₁ _).mp (h ▸ hfin)
        exact T.y₁_mem.2 hin1.2
      · rcases hRsplit f h with h' | h' | h'
        · exact h'
        · exfalso
          have hin2 := (Graph.mem_innerEdges_iff G T.link₂ _).mp (h' ▸ hfin)
          exact hy₂ hin2.2
        · exfalso
          have hv_out : v ∉ A := fun hvA => T.y₁_mem.2 (hx1 ▸ htv.mpr hvA)
          exact not_mem_innerEdges_of_vertices_outside q
            (fun z hz hzA => hv_out ((hqside z hz).mp hzA)) h' hfin
  · -- `y ∉ A`, so `y = y₁`, `x = x₁`: the A-piece is `q`, from `x₂` to `x₁`
    have hy1 : y = T.y₁ := by
      rcases hxy with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2
      · exact absurd (h2 ▸ T.x₁_mem) hyA
    have hx1 : x = T.x₁ := by
      rcases hxy with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · exact absurd (h2 ▸ T.x₁_mem) hyA
    have hv_in : v ∈ A := htv.mp (hx1 ▸ T.x₁_mem)
    have hv2 : v = T.x₂ := by
      rcases huv with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact absurd (h2 ▸ hv_in) hy₂
      · exact h2
    refine ⟨v, x, q, hq, fun z hz => (hqside z hz).mpr hv_in, Or.inr ⟨hv2, hx1⟩, ?_, ?_, ?_⟩
    · intro f hf
      exact (hmem f).mpr (Or.inr (hfq f hf))
    swap
    · intro z hz
      exact hRtails z (hRv_q z hz)
    · intro f hfC hfin
      rcases (hmem f).mp hfC with h | h
      · exfalso
        have hin1 := (Graph.mem_innerEdges_iff G T.link₁ _).mp (h ▸ hfin)
        exact T.y₁_mem.2 hin1.2
      · rcases hRsplit f h with h' | h' | h'
        · exfalso
          have hpout : ∀ z ∈ p.vertices, z ∉ A := fun z hz hzA =>
            hyA ((hpside z hz).mp hzA)
          exact not_mem_innerEdges_of_vertices_outside p hpout h' hfin
        · exfalso
          have hin2 := (Graph.mem_innerEdges_iff G T.link₂ _).mp (h' ▸ hfin)
          exact hy₂ hin2.2
        · exact h'

end ProperTwoEdgeCut


/-! ### Transport of cycles and the restriction to a side -/

section Transport

variable {G : Graph α β} {A : Set α} {x₁ x₂ : α} {hx₁ : x₁ ∈ A} {hx₂ : x₂ ∈ A}

theorem card_eq_add_sum_of_partition {ι : Type*} [DecidableEq β] (E P : Finset β)
    (I : Finset ι) (F : ι → Finset β) (hE : E = P ∪ I.biUnion F)
    (hPF : Disjoint P (I.biUnion F)) (hF : (I : Set ι).PairwiseDisjoint F) :
    E.card = P.card + ∑ i ∈ I, (F i).card := by
  rw [hE, Finset.card_union_of_disjoint hPF, Finset.card_biUnion hF]

/-- Edges of a transported cycle are the images of the edges of the original cycle. -/
theorem mem_edges_cycleToSide_iff (C : Graph.Walk.Cycle (G := G)) (hA : ∀ z ∈ C.walk.vertices, z ∈ A)
    (e : β ⊕ Unit) :
    e ∈ (walkToSide (hx₁ := hx₁) (hx₂ := hx₂) C.walk hA).edges ↔
      ∃ f ∈ C.walk.edges, e = Sum.inl f := by
  rw [edges_walkToSide, List.mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩; exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩; exact ⟨f, hf, rfl⟩

/-- A cycle of `G` inside `A` is a cycle of the side closure, with the same base and tails. -/
def cycleToSide (C : Graph.Walk.Cycle (G := G)) (hA : ∀ z ∈ C.walk.vertices, z ∈ A) :
    Graph.Walk.Cycle (G := sideClosure G A hx₁ hx₂) where
  base := C.base
  walk := walkToSide C.walk hA
  nonempty := by
    rw [Graph.Walk.length_eq_edges_length, edges_walkToSide, List.length_map,
      ← Graph.Walk.length_eq_edges_length]
    exact C.nonempty
  trail := by
    show (walkToSide C.walk hA).edges.Nodup
    rw [edges_walkToSide]
    exact List.Nodup.map Sum.inl_injective (show C.walk.edges.Nodup from C.trail)
  simple := by
    show (walkToSide C.walk hA).tails.Nodup
    rw [tails_walkToSide]
    exact C.simple

theorem vertexSupport_cycleToSide (C : Graph.Walk.Cycle (G := G)) (hA : ∀ z ∈ C.walk.vertices, z ∈ A) :
    (cycleToSide (hx₁ := hx₁) (hx₂ := hx₂) C hA).vertexSupport = C.vertexSupport := by
  rw [Graph.Walk.Cycle.vertexSupport_eq_tails, Graph.Walk.Cycle.vertexSupport_eq_tails]
  show {x | x ∈ (walkToSide C.walk hA).tails} = {x | x ∈ C.walk.tails}
  rw [tails_walkToSide]

theorem length_cycleToSide (C : Graph.Walk.Cycle (G := G)) (hA : ∀ z ∈ C.walk.vertices, z ∈ A) :
    (cycleToSide (hx₁ := hx₁) (hx₂ := hx₂) C hA).walk.length = C.walk.length := by
  show (walkToSide C.walk hA).length = C.walk.length
  rw [Graph.Walk.length_eq_edges_length, edges_walkToSide, List.length_map,
    ← Graph.Walk.length_eq_edges_length]

/-- The closing cycle through the fresh edge: the fresh edge followed by a vertex-nodup path of `A`
between its two ends. -/
def cycleOfPathA {a b : α} (PA : G.Walk a b) (hpath : PA.IsPath) (hA : ∀ z ∈ PA.vertices, z ∈ A)
    (hab : (a = x₁ ∧ b = x₂) ∨ (a = x₂ ∧ b = x₁)) :
    Graph.Walk.Cycle (G := sideClosure G A hx₁ hx₂) where
  base := b
  walk := Graph.Walk.cons (Sum.inr ())
    (show (b = x₁ ∧ a = x₂) ∨ (b = x₂ ∧ a = x₁) from (Or.imp And.symm And.symm hab).symm)
    (walkToSide PA hA)
  nonempty := by simp [Graph.Walk.length]
  trail := by
    show (Graph.Walk.cons (Sum.inr ())
      (show (b = x₁ ∧ a = x₂) ∨ (b = x₂ ∧ a = x₁) from (Or.imp And.symm And.symm hab).symm)
      (walkToSide PA hA)).edges.Nodup
    simp only [Graph.Walk.edges, edges_walkToSide, List.nodup_cons]
    refine ⟨?_, List.Nodup.map Sum.inl_injective (show PA.edges.Nodup from hpath.edges_nodup)⟩
    simp
  simple := by
    show (Graph.Walk.cons (Sum.inr ())
      (show (b = x₁ ∧ a = x₂) ∨ (b = x₂ ∧ a = x₁) from (Or.imp And.symm And.symm hab).symm)
      (walkToSide PA hA)).tails.Nodup
    simp only [Graph.Walk.tails, tails_walkToSide, List.nodup_cons]
    have hv : (PA.tails ++ [b]).Nodup := by
      rw [← Graph.vertices_eq_tails_append]
      exact hpath
    have hsplit := List.nodup_append.mp hv
    refine ⟨fun hb => hsplit.2.2 b hb b (by simp) rfl, hsplit.1⟩

/-- Edges of the closing cycle: the fresh edge and the edges of the path. -/
theorem mem_edges_cycleOfPathA_iff {a b : α} (PA : G.Walk a b) (hpath : PA.IsPath)
    (hA : ∀ z ∈ PA.vertices, z ∈ A) (hab : (a = x₁ ∧ b = x₂) ∨ (a = x₂ ∧ b = x₁)) (e : β ⊕ Unit) :
    e ∈ (cycleOfPathA (hx₁ := hx₁) (hx₂ := hx₂) PA hpath hA hab).walk.edges ↔
      e = Sum.inr () ∨ ∃ f ∈ PA.edges, e = Sum.inl f := by
  show e ∈ (Graph.Walk.cons (Sum.inr ()) _ (walkToSide PA hA)).edges ↔ _
  simp only [Graph.Walk.edges, List.mem_cons, edges_walkToSide, List.mem_map]
  constructor
  · rintro (h | ⟨f, hf, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨f, hf, rfl⟩
  · rintro (h | ⟨f, hf, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨f, hf, rfl⟩

theorem length_walkToSide {u v : α} (p : G.Walk u v) (hA : ∀ z ∈ p.vertices, z ∈ A) :
    (walkToSide (hx₁ := hx₁) (hx₂ := hx₂) p hA).length = p.length := by
  rw [Graph.Walk.length_eq_edges_length, edges_walkToSide, List.length_map,
    ← Graph.Walk.length_eq_edges_length]

theorem length_cycleOfPathA {a b : α} (PA : G.Walk a b) (hpath : PA.IsPath)
    (hA : ∀ z ∈ PA.vertices, z ∈ A) (hab : (a = x₁ ∧ b = x₂) ∨ (a = x₂ ∧ b = x₁)) :
    (cycleOfPathA (hx₁ := hx₁) (hx₂ := hx₂) PA hpath hA hab).walk.length = PA.length + 1 := by
  show (walkToSide PA hA).length + 1 = PA.length + 1
  rw [length_walkToSide]

theorem tails_subset_vertices {u v : α} (p : G.Walk u v) : ∀ z ∈ p.tails, z ∈ p.vertices := by
  intro z hz
  rw [Graph.vertices_eq_tails_append]
  exact List.mem_append_left _ hz

end Transport

/-! ### Restriction of an ecd to a side -/

section Restriction

variable {G : Graph α β} {A : Set α}

/-- Every elementary cycle through `e₁` also passes through `e₂`. -/
theorem cycle_contains_e2 (T : ProperTwoEdgeCut G A) (C : Graph.Walk.Cycle (G := G))
    (hC : T.e₁ ∈ C.walk.edges) : T.e₂ ∈ C.walk.edges := by
  obtain ⟨x, y, hl, R, _, hmem, hnot, _, _⟩ := C.exists_path_of_mem_edges hC
  have hst : y ∈ A ↔ x ∉ A := by
    have hxy : (x = T.x₁ ∧ y = T.y₁) ∨ (x = T.y₁ ∧ y = T.x₁) :=
      Sym2.eq_iff.mp (((Graph.IsLink.isLink_iff_sym2_eq T.link₁).mp hl).symm)
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      exact ⟨fun h => absurd h T.y₁_mem.2, fun h => absurd T.x₁_mem h⟩
    · rw [h1, h2]
      exact ⟨fun _ => T.y₁_mem.2, fun _ => T.x₁_mem⟩
  exact (hmem T.e₂).mpr (Or.inr (T.cut_edge_on_path R hnot hst))

theorem cycle_avoids_cut (T : ProperTwoEdgeCut G A) (D : Graph.EvenCycleDecomposition G)
    {i₀ i : Fin D.count} (he₁ : T.e₁ ∈ (D.cycles i₀).walk.edges)
    (he₂ : T.e₂ ∈ (D.cycles i₀).walk.edges) (hi : i ≠ i₀) :
    ∀ f ∈ (D.cycles i).walk.edges, f ≠ T.e₁ ∧ f ≠ T.e₂ := by
  intro f hf
  constructor
  · intro h; exact hi (D.unique (h ▸ hf) he₁)
  · intro h; exact hi (D.unique (h ▸ hf) he₂)

/-- The inner edges of `A` are the edges of the A-piece together with the edges of the other cycles
based in `A`. -/
theorem mem_innerEdges_iff_partition (T : ProperTwoEdgeCut G A) (D : Graph.EvenCycleDecomposition G)
    {i₀ : Fin D.count} (he₁ : T.e₁ ∈ (D.cycles i₀).walk.edges)
    (he₂ : T.e₂ ∈ (D.cycles i₀).walk.edges) {a b : α} (PA : G.Walk a b) (_hPA : PA.IsPath)
    (hPAA : ∀ z ∈ PA.vertices, z ∈ A) (hsub : ∀ f ∈ PA.edges, f ∈ (D.cycles i₀).walk.edges)
    (hin : ∀ f ∈ (D.cycles i₀).walk.edges, f ∈ G.innerEdges A → f ∈ PA.edges) (f : β) :
    f ∈ G.innerEdges A ↔
      f ∈ PA.edges ∨ ∃ i : Fin D.count, i ≠ i₀ ∧ (D.cycles i).base ∈ A ∧
        f ∈ (D.cycles i).walk.edges := by
  constructor
  · intro hf
    obtain ⟨i, hi⟩ := (D.covers f).mp (Graph.innerEdges_subset G A hf)
    by_cases hii : i = i₀
    · subst hii
      exact Or.inl (hin f hi hf)
    · refine Or.inr ⟨i, hii, ?_, hi⟩
      by_contra hbase
      have hav := cycle_avoids_cut T D he₁ he₂ hii
      have hout : ∀ z ∈ (D.cycles i).walk.vertices, z ∉ A := fun z hz hzA =>
        hbase ((T.mem_side_iff_of_avoid (D.cycles i).walk hav z hz).mp hzA)
      exact not_mem_innerEdges_of_vertices_outside (D.cycles i).walk hout hi hf
  · rintro (hf | ⟨i, hii, hbase, hi⟩)
    · obtain ⟨u, w, hu, hw, hl⟩ := Graph.Walk.mem_edges_ends PA hf
      exact ⟨u, hPAA u hu, w, hPAA w hw, hl⟩
    · have hav := cycle_avoids_cut T D he₁ he₂ hii
      obtain ⟨u, w, hu, hw, hl⟩ := Graph.Walk.mem_edges_ends (D.cycles i).walk hi
      exact ⟨u, (T.mem_side_iff_of_avoid _ hav u hu).mpr hbase, w,
        (T.mem_side_iff_of_avoid _ hav w hw).mpr hbase, hl⟩

/-- The A-piece of a cut cycle has odd length: the inner edges of `A` have odd count, and the
other cycles inside `A` contribute even lengths. -/
theorem piece_length_odd (T : ProperTwoEdgeCut G A) (D : Graph.EvenCycleDecomposition G)
    {i₀ : Fin D.count} (he₁ : T.e₁ ∈ (D.cycles i₀).walk.edges)
    (he₂ : T.e₂ ∈ (D.cycles i₀).walk.edges) {a b : α} (PA : G.Walk a b) (hPA : PA.IsPath)
    (hPAA : ∀ z ∈ PA.vertices, z ∈ A) (hsub : ∀ f ∈ PA.edges, f ∈ (D.cycles i₀).walk.edges)
    (hin : ∀ f ∈ (D.cycles i₀).walk.edges, f ∈ G.innerEdges A → f ∈ PA.edges) :
    PA.length % 2 = 1 := by
  classical
  have hfin : (G.innerEdges A).Finite :=
    T.finite_edges.subset (Graph.innerEdges_subset G A)
  have := T.loopless
  have := T.finite_edges.to_subtype
  have hE : hfin.toFinset = PA.edges.toFinset ∪
      (Finset.univ.filter (fun i : Fin D.count => i ≠ i₀ ∧ (D.cycles i).base ∈ A)).biUnion
        (fun i => (D.cycles i).walk.edges.toFinset) := by
    ext f
    rw [Set.Finite.mem_toFinset, Finset.mem_union, Finset.mem_biUnion,
      mem_innerEdges_iff_partition T D he₁ he₂ PA hPA hPAA hsub hin f]
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  have hPF : Disjoint PA.edges.toFinset
      ((Finset.univ.filter (fun i : Fin D.count => i ≠ i₀ ∧ (D.cycles i).base ∈ A)).biUnion
        (fun i => (D.cycles i).walk.edges.toFinset)) := by
    rw [Finset.disjoint_left]
    intro f hfP hfU
    obtain ⟨i, hi, hfi⟩ := Finset.mem_biUnion.mp hfU
    have h0 : f ∈ (D.cycles i₀).walk.edges := hsub f (List.mem_toFinset.mp hfP)
    have hii : i₀ = i := D.unique h0 (List.mem_toFinset.mp hfi)
    exact (Finset.mem_filter.mp hi).2.1 hii.symm
  have hF : ((Finset.univ.filter (fun i : Fin D.count => i ≠ i₀ ∧ (D.cycles i).base ∈ A) :
      Finset (Fin D.count)) : Set (Fin D.count)).PairwiseDisjoint
      (fun i => (D.cycles i).walk.edges.toFinset) := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun f hi hj =>
      hij (D.unique (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj))
  have hcount := card_eq_add_sum_of_partition _ _ _ _ hE hPF hF
  have hnc : (G.innerEdges A).ncard = hfin.toFinset.card :=
    Set.ncard_eq_toFinset_card _ hfin
  have hodd := T.ncard_innerEdges_A_odd
  have hPl : PA.edges.toFinset.card = PA.length := by
    rw [List.toFinset_card_of_nodup hPA.edges_nodup, Graph.Walk.length_eq_edges_length]
  have hsum : 2 ∣ ∑ i ∈ Finset.univ.filter (fun i : Fin D.count => i ≠ i₀ ∧ (D.cycles i).base ∈ A),
      ((D.cycles i).walk.edges.toFinset).card := by
    apply Finset.dvd_sum
    intro i _
    rw [List.toFinset_card_of_nodup (show (D.cycles i).walk.edges.Nodup from (D.cycles i).trail),
      ← Graph.Walk.length_eq_edges_length]
    exact even_iff_two_dvd.mp (D.even i)
  omega

end Restriction

section Restriction2

variable {G : Graph α β} {A : Set α}

/-- Restriction: an ecd of `G` with `k` colours gives an ecd of the side closure `G_A` with `k`
colours. The cycle through the cut edges becomes the closing cycle through the fresh edge. -/
theorem hasKECD_restrict (T : ProperTwoEdgeCut G A) {k : ℕ} (h : Graph.HasKECD G k) :
    Graph.HasKECD (sideClosure G A T.x₁_mem T.x₂_mem) k := by
  classical
  obtain ⟨D, c, hc⟩ := h
  obtain ⟨i₀, hi₀⟩ := (D.covers T.e₁).mp (Graph.IsLink.edge_mem T.link₁)
  have he₂ : T.e₂ ∈ (D.cycles i₀).walk.edges := cycle_contains_e2 T (D.cycles i₀) hi₀
  obtain ⟨a, b, PA, hPA, hPAA, hab, hsub, hin, htails⟩ := T.cycle_piece (D.cycles i₀) hi₀
  have hodd := piece_length_odd T D hi₀ he₂ PA hPA hPAA hsub hin
  have hAof : ∀ i : Fin D.count, i ≠ i₀ → (D.cycles i).base ∈ A →
      ∀ z ∈ (D.cycles i).walk.vertices, z ∈ A := fun i hi hb z hz =>
    (T.mem_side_iff_of_avoid _ (cycle_avoids_cut T D hi₀ he₂ hi) z hz).mpr hb
  let cyc : ({i : Fin D.count // i ≠ i₀ ∧ (D.cycles i).base ∈ A} ⊕ Unit) →
      Graph.Walk.Cycle (G := sideClosure G A T.x₁_mem T.x₂_mem) :=
    Sum.elim (fun p => cycleToSide (D.cycles p.1) (hAof p.1 p.2.1 p.2.2))
      (fun _ => cycleOfPathA PA hPA hPAA hab)
  have heven : ∀ j, Even (cyc j).walk.length := by
    rintro (⟨i, hi⟩ | _)
    · show Even (cycleToSide (D.cycles i) _).walk.length
      rw [length_cycleToSide]
      exact D.even i
    · show Even (cycleOfPathA (hx₁ := T.x₁_mem) (hx₂ := T.x₂_mem) PA hPA hPAA hab).walk.length
      rw [length_cycleOfPathA, Nat.even_iff]
      omega
  have hcov : ∀ e : β ⊕ Unit,
      e ∈ (sideClosure G A T.x₁_mem T.x₂_mem).edgeSet ↔ ∃ j, e ∈ (cyc j).walk.edges := by
    intro e
    constructor
    · intro he
      rcases e with f | u
      · obtain ⟨x, y, hl⟩ :=
          ((sideClosure G A T.x₁_mem T.x₂_mem).edge_mem_iff_exists_isLink _).mp he
        obtain ⟨hl', hxA, hyA⟩ : G.IsLink f x y ∧ x ∈ A ∧ y ∈ A := hl
        have hfin : f ∈ G.innerEdges A := ⟨x, hxA, y, hyA, hl'⟩
        rcases (mem_innerEdges_iff_partition T D hi₀ he₂ PA hPA hPAA hsub hin f).mp hfin with
          hfP | ⟨i, hii, hbase, hfi⟩
        · exact ⟨Sum.inr (), (mem_edges_cycleOfPathA_iff (hx₁ := T.x₁_mem) (hx₂ := T.x₂_mem)
            PA hPA hPAA hab _).mpr (Or.inr ⟨f, hfP, rfl⟩)⟩
        · exact ⟨Sum.inl ⟨i, hii, hbase⟩, (mem_edges_cycleToSide_iff (hx₁ := T.x₁_mem)
            (hx₂ := T.x₂_mem) (D.cycles i) (hAof i hii hbase) (Sum.inl f)).mpr ⟨f, hfi, rfl⟩⟩
      · cases u
        exact ⟨Sum.inr (), (mem_edges_cycleOfPathA_iff (hx₁ := T.x₁_mem) (hx₂ := T.x₂_mem)
          PA hPA hPAA hab _).mpr (Or.inl rfl)⟩
    · rintro ⟨j, hj⟩
      exact Graph.Walk.edge_mem_of_mem_edges (cyc j).walk hj
  have huniq : ∀ {e : β ⊕ Unit} {j j' : {i : Fin D.count // i ≠ i₀ ∧
      (D.cycles i).base ∈ A} ⊕ Unit}, e ∈ (cyc j).walk.edges → e ∈ (cyc j').walk.edges → j = j' := by
    intro e j j' hj hj'
    rcases j with ⟨i, hi⟩ | _ <;> rcases j' with ⟨i', hi'⟩ | _
    · obtain ⟨f, hf, rfl⟩ := (mem_edges_cycleToSide_iff (hx₁ := T.x₁_mem) (hx₂ := T.x₂_mem)
        (D.cycles i) (hAof i hi.1 hi.2) (e)).mp hj
      obtain ⟨f', hf', hfe⟩ := (mem_edges_cycleToSide_iff (hx₁ := T.x₁_mem) (hx₂ := T.x₂_mem)
        (D.cycles i') (hAof i' hi'.1 hi'.2) _).mp hj'
      have hff : f = f' := Sum.inl_injective hfe
      have hii : i = i' := D.unique hf (by rw [hff]; exact hf')
      subst hii
      rfl
    · obtain ⟨f, hf, rfl⟩ := (mem_edges_cycleToSide_iff (hx₁ := T.x₁_mem) (hx₂ := T.x₂_mem)
        (D.cycles i) (hAof i hi.1 hi.2) (e)).mp hj
      rcases (mem_edges_cycleOfPathA_iff (hx₁ := T.x₁_mem) (hx₂ := T.x₂_mem) PA hPA hPAA hab _).mp
        hj' with h | ⟨f', hf', hfe⟩
      · cases h
      · have hff : f = f' := Sum.inl_injective hfe
        have h1 : f ∈ (D.cycles i₀).walk.edges := by rw [hff]; exact hsub f' hf'
        exact absurd (D.unique h1 hf).symm hi.1
    · obtain ⟨f', hf', hfe⟩ := (mem_edges_cycleToSide_iff (hx₁ := T.x₁_mem) (hx₂ := T.x₂_mem)
        (D.cycles i') (hAof i' hi'.1 hi'.2) _).mp hj'
      rcases (mem_edges_cycleOfPathA_iff (hx₁ := T.x₁_mem) (hx₂ := T.x₂_mem) PA hPA hPAA hab _).mp
        hj with h | ⟨f, hf, hfe'⟩
      · rw [h] at hfe
        cases hfe
      · have hff : f = f' := Sum.inl_injective (hfe'.symm.trans hfe)
        have h1 : f' ∈ (D.cycles i₀).walk.edges := by rw [← hff]; exact hsub f hf
        exact absurd (D.unique h1 hf').symm hi'.1
    · rfl
  -- the closing cycle has its vertices on the cycle through `e₁`
  have h2 : (cyc (Sum.inr ())).vertexSupport ⊆ (D.cycles i₀).vertexSupport := by
    intro x hx
    have hx' : x = b ∨ x ∈ PA.tails := by
      rw [Graph.Walk.Cycle.vertexSupport_eq_tails, Set.mem_ofPred_eq] at hx
      have hx2 : x ∈ (Graph.Walk.cons (Sum.inr ()) _ (walkToSide PA hPAA)).tails := hx
      simp only [Graph.Walk.tails, tails_walkToSide, List.mem_cons] at hx2
      exact hx2
    rcases hx' with rfl | hx'
    · exact (D.cycles i₀).mem_vertexSupport_of_mem_tails (htails x (Graph.Walk.finish_mem_vertices PA))
    · exact (D.cycles i₀).mem_vertexSupport_of_mem_tails (htails x (tails_subset_vertices PA x hx'))
  let col : ({i : Fin D.count // i ≠ i₀ ∧ (D.cycles i).base ∈ A} ⊕ Unit) → Fin k :=
    Sum.elim (fun p => c p.1) (fun _ => c i₀)
  have hcol : ∀ j j', j ≠ j' → col j = col j' →
      Disjoint (cyc j).vertexSupport (cyc j').vertexSupport := by
    intro j j' hne hcc
    rcases j with ⟨i, hi⟩ | _ <;> rcases j' with ⟨i', hi'⟩ | _
    · have hne' : i ≠ i' := fun h => hne (by subst h; rfl)
      show Disjoint (cycleToSide (D.cycles i) _).vertexSupport
        (cycleToSide (D.cycles i') _).vertexSupport
      rw [vertexSupport_cycleToSide, vertexSupport_cycleToSide]
      exact hc i i' hne' hcc
    · have h1 := hc i₀ i hi.1.symm hcc.symm
      show Disjoint (cycleToSide (D.cycles i) _).vertexSupport (cyc (Sum.inr ())).vertexSupport
      rw [vertexSupport_cycleToSide]
      exact Disjoint.mono_right h2 h1.symm
    · have h1 := hc i₀ i' hi'.1.symm hcc
      show Disjoint (cyc (Sum.inr ())).vertexSupport (cycleToSide (D.cycles i') _).vertexSupport
      rw [vertexSupport_cycleToSide]
      exact (Disjoint.mono_right h2 h1.symm).symm
    · exact absurd rfl hne
  exact hasKECD_of_family cyc heven hcov huniq col hcol

/-- The swapped cut: the other side `V(G) ∖ A` with the roles of the ends exchanged. -/
def ProperTwoEdgeCut.swap (T : ProperTwoEdgeCut G A) : ProperTwoEdgeCut G (V(G) \ A) where
  e₁ := T.e₁
  e₂ := T.e₂
  x₁ := T.y₁
  x₂ := T.y₂
  y₁ := T.x₁
  y₂ := T.x₂
  link₁ := Graph.IsLink.symm T.link₁
  link₂ := Graph.IsLink.symm T.link₂
  edges_ne := T.edges_ne
  x₁_mem := T.y₁_mem
  x₂_mem := T.y₂_mem
  y₁_mem := ⟨Graph.IsLink.left_mem T.link₁, fun h => h.2 T.x₁_mem⟩
  y₂_mem := ⟨Graph.IsLink.left_mem T.link₂, fun h => h.2 T.x₂_mem⟩
  x_ne := T.y_ne
  y_ne := T.x_ne
  cut := fun e u v h h1 h2 =>
    ⟨fun hu => ⟨Graph.IsLink.right_mem h, fun hv => hu.2 ((T.cut e u v h h1 h2).mpr hv)⟩,
      fun hv => ⟨Graph.IsLink.left_mem h, fun hu => hv.2 ((T.cut e u v h h1 h2).mp hu)⟩⟩
  subset := Set.sdiff_subset
  finite_vertices := T.finite_vertices
  finite_edges := T.finite_edges
  loopless := T.loopless
  odd_left := T.odd_right
  odd_right := by
    have hcompl : V(G) \ (V(G) \ A) = A := by ext z; simp [T.subset]
    simpa [hcompl] using T.odd_left


end Restriction2

end MECD
