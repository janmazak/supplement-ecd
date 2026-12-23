module

public import MECD.ConnectivityPaper
public import MECD.EdgeColoring
public import MECD.TwoEdgeCutECD

@[expose] public section

namespace MECD.Section8

open Graph

variable {α β γ δ : Type*} {G : Graph α β} {H : Graph γ δ}

/-- Removing the retained vertex exchanges ordinary cut edges for internal
edges at that vertex. Only the exceptional edge remains in both cuts. -/
theorem gadget_boundary [G.Loopless] (hE : E(G).Finite)
    {X : Set α} {x : α} (hx : x ∈ X) {e : β}
    (hex : ∀ f u v, G.IsLink f u v → u ∈ X → v ∉ X → (u ≠ x ↔ f = e))
    (he : e ∈ G.edgeBoundary X) :
    (G.edgeBoundary (X \ {x})).ncard + (G.edgeBoundary X).ncard = G.degree x + 2 := by
  let A := X \ {x}
  let I := {f | G.Inc f x}
  have hI : I.Finite := hE.subset (fun _ (hf : G.Inc _ x) => hf.edge_mem)
  obtain ⟨s, hs, t, ht, hst⟩ := he
  have hsx := (hex e s t hst hs ht).mpr rfl
  have hne : e ∉ I := by
    intro hi
    rcases (show G.Inc e x from hi).eq_or_eq_of_isLink hst with h | h
    · exact hsx h.symm
    · exact ht (h ▸ hx)
  have hu : G.edgeBoundary A ∪ G.edgeBoundary X = insert e I := by
    ext f
    constructor
    · rintro (⟨u, hu, v, hv, hl⟩ | ⟨u, hu, v, hv, hl⟩)
      · by_cases hvX : v ∈ X
        · have hvx : v = x := Classical.byContradiction fun h => hv ⟨hvX, h⟩
          subst v
          exact Or.inr hl.inc_right
        · exact Or.inl ((hex f u v hl hu.1 hvX).mp hu.2)
      · by_cases h : u = x
        · subst u
          exact Or.inr hl.inc_left
        · exact Or.inl ((hex f u v hl hu hv).mp h)
    · rintro (rfl | hi)
      · exact Or.inr ⟨s, hs, t, ht, hst⟩
      · obtain ⟨v, hl⟩ := (show G.Inc f x from hi)
        by_cases hv : v ∈ X
        · exact Or.inl ⟨v, ⟨hv, hl.ne.symm⟩, x, fun h => h.2 rfl, hl.symm⟩
        · exact Or.inr ⟨x, hx, v, hv, hl⟩
  have hi : G.edgeBoundary A ∩ G.edgeBoundary X = {e} := by
    ext f
    constructor
    · rintro ⟨ha, u, hu, v, hv, hl⟩
      rcases (G.mem_edgeBoundary_iff_of_isLink hl A).mp ha with h | h
      · exact (hex f u v hl hu hv).mp h.1.2
      · exact (hv h.1.1).elim
    · rintro rfl
      exact ⟨⟨s, ⟨hs, hsx⟩, t, fun h => ht h.1, hst⟩, s, hs, t, ht, hst⟩
  rw [← Set.ncard_union_add_ncard_inter _ _ (hE.subset (Graph.edgeBoundary_subset _))
    (hE.subset (Graph.edgeBoundary_subset _)), hu, hi, Set.ncard_singleton,
    Set.ncard_insert_of_notMem hne hI, ncard_inc_eq_degree]

/-- The lower bound needs just one even gadget with at least three external edges. -/
theorem gadget_palette_bound [G.Loopless] (hE : E(G).Finite)
    {k : ℕ} (hreg : ∀ u ∈ V(G), G.degree u = 2 * k)
    {X : Set α} (hX : X ⊆ V(G)) (hf : X.Finite) (heven : Even X.ncard)
    {x : α} (hx : x ∈ X) {e : β}
    (hex : ∀ f u v, G.IsLink f u v → u ∈ X → v ∉ X → (u ≠ x ↔ f = e))
    (he : e ∈ G.edgeBoundary X) (hsize : 3 ≤ (G.edgeBoundary X).ncard)
    {q : ℕ} (hq : G.HasKECD q) : k + 1 ≤ q := by
  have hb := gadget_boundary hE hx hex he
  rw [hreg x (hX hx)] at hb
  have hpos : 0 < 2 * k := by omega
  have hodd : Odd (X \ {x}).ncard := by
    have := Set.ncard_sdiff_singleton_add_one hx hf
    obtain ⟨n, hn⟩ := heven
    exact Nat.odd_iff.mpr (by omega)
  by_contra! h
  obtain ⟨c, hc, hp⟩ := hasKECD_exists_properColouring
    (Graph.hasKECD_mono (show q ≤ k by omega) hq)
  refine not_properEdgeColouring_of_small_odd_boundary hE hreg
    (fun _ hu => hX hu.1) hodd (by omega)
    ⟨fun f => ⟨c f % (2 * k), Nat.mod_lt _ hpos⟩, fun u a b ha hb' hne heq => ?_⟩
  have hval : c a % (2 * k) = c b % (2 * k) := congrArg Fin.val heq
  rw [Nat.mod_eq_of_lt (hc a ha.edge_mem), Nat.mod_eq_of_lt (hc b hb'.edge_mem)] at hval
  exact hp u a b ha hb' hne hval

/-- Assemble the index from the odd cut, successive projections, and the
colour extension. The infimum argument includes graphs without any ecd. -/
theorem index_from_palette_transfer {k : ℕ}
    (lower : ∀ q, G.HasKECD q → k + 1 ≤ q)
    (project : ∀ q, G.HasKECD q → H.HasKECD q)
    (extend : ∀ q, k + 1 ≤ q → H.HasKECD q → G.HasKECD q) :
    G.ecdIndex = max (↑(k + 1 : ℕ)) H.ecdIndex := by
  have iff' : ∀ q, G.HasKECD q ↔ k + 1 ≤ q ∧ H.HasKECD q :=
    fun q => ⟨fun h => ⟨lower q h, project q h⟩, fun h => extend q h.1 h.2⟩
  have floor_eq : (⨅ (q : ℕ) (_ : k + 1 ≤ q), (q : ℕ∞)) = ↑(k + 1 : ℕ) := by
    apply le_antisymm
    · exact iInf₂_le (k+1) le_rfl
    · exact le_iInf₂ fun q h => Nat.cast_le.mpr h
  unfold Graph.ecdIndex
  simp only [iff']
  rw [iInf_and_eq_max (fun q => k + 1 ≤ q) H.HasKECD
    (fun _ _ h h' => h'.trans h) (fun _ _ h => Graph.hasKECD_mono h), floor_eq]

end MECD.Section8
