module

public import MECD.Seeds.WeightedUniform
public import MECD.Seeds.DegreeSixBase
public import MECD.MeredithIteration

@[expose] public section

/-!
# Seeds for `thm:maximally-vertex-connected-families` (P32)

* `w3_iterGood : IterGood 3 (wbase w3)`: the degree-six seed cited from Diko's thesis.
* `wWP_iterGood`: `IterGood k (wbase (wWP a b))` for `k ≥ 2`, `k ≠ 3`, with `a = 2⌊(k+1)/4⌋+1`, `b = 2k - 2a`.
* `exists_seed_of_base`: an `IterGood` base gives an `IterGood` seed by taking its first expansion
  (`iterGood_expansion`, with an incidence labelling from `exists_incidenceLabelling`).
* `seed_three`: the degree-six weighted base itself is the `IterGood 3` seed.
* `seed_uniform`: an `IterGood k` seed for every `k ≥ 2`, `k ≠ 3`, obtained by expanding its base.
-/

namespace MECD.Seeds

open Graph MECD.Meredith

/-- Every edge of a weighted base is an edge of the graph. -/
theorem wbase_mem_edgeSet (w : Fin 15 → ℕ) (e : Σ p : Fin 15, Fin (w p)) :
    e ∈ E(wbase w) :=
  (wbase w).edge_mem_iff_exists_isLink e |>.2 ⟨(pairEnds e.1).1, (pairEnds e.1).2, Or.inl rfl⟩

/-- The vertex set of a weighted base has ten elements. -/
theorem wbase_ncard_vertexSet (w : Fin 15 → ℕ) : Even V(wbase w).ncard := by
  show Even (Set.univ : Set (Fin 10)).ncard
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

/-- Every vertex of a weighted base is in the vertex set. -/
theorem wbase_vertexSet_nonempty (w : Fin 15 → ℕ) : V(wbase w).Nonempty :=
  ⟨0, Set.mem_univ 0⟩

/-- The degree-six base is an `IterGood 3` base. -/
theorem w3_iterGood : IterGood 3 (wbase w3) := by
  refine iterGood_of_seed (k := 3) (wbase w3) (Set.toFinite _) (Set.toFinite _)
    (wbase_vertexSet_nonempty w3) ?_ (wbase_ncard_vertexSet w3)
    ⟨inferInstance, w3_edgeConn⟩ ?_
  · intro v _
    rw [wbase_degree]
    exact w3_regular v
  · rintro ⟨c, hc1, hc2⟩
    exact w3_class2 ⟨c, fun e => hc1 e (wbase_mem_edgeSet w3 e), hc2⟩

/-- The uniform weighted base is an `IterGood k` base for `k ≥ 2`, `k ≠ 3`. -/
theorem wWP_iterGood (k : ℕ) (hk : 2 ≤ k) (hk3 : k ≠ 3) :
    IterGood k (wbase (wWP (2 * ((k + 1) / 4) + 1) (2 * k - 2 * (2 * ((k + 1) / 4) + 1)))) := by
  refine iterGood_of_seed (k := k) _ (Set.toFinite _) (Set.toFinite _)
    (wbase_vertexSet_nonempty _) ?_ (wbase_ncard_vertexSet _)
    ⟨inferInstance, wWP_edgeConn k hk hk3⟩ ?_
  · intro v _
    rw [wbase_degree]
    exact wWP_regular k hk v
  · rintro ⟨c, hc1, hc2⟩
    exact wWP_class2 k hk ⟨c, fun e => hc1 e (wbase_mem_edgeSet _ e), hc2⟩

/-- An `IterGood` base has an `IterGood` seed: its first expansion, with an incidence labelling of the base.
-/
theorem exists_seed_of_base {k : ℕ} (hk : 1 ≤ k) {w : Fin 15 → ℕ}
    (hB : IterGood k (wbase w)) :
    ∃ (α β : Type) (G₀ : Graph α β), IterGood k G₀ := by
  have hreg : ∀ v ∈ V(wbase w), (wbase w).degree v = 2 * k := hB.2.2.2.2.1
  obtain ⟨π⟩ := exists_incidenceLabelling (G := wbase w) (d := 2 * k) (Set.toFinite _) hreg
  exact ⟨_, _, expansion (wbase w) π, iterGood_expansion hk hB π⟩

/-- The degree-six base from Diko's thesis is itself an `IterGood 3` seed. -/
theorem seed_three : ∃ (α β : Type) (G₀ : Graph α β), IterGood 3 G₀ :=
  ⟨_, _, wbase w3, w3_iterGood⟩

/-- Seed for `k ≥ 2`, `k ≠ 3` (the uniform weighted base). -/
theorem seed_uniform (k : ℕ) (hk : 2 ≤ k) (hk3 : k ≠ 3) :
    ∃ (α β : Type) (G₀ : Graph α β), IterGood k G₀ :=
  exists_seed_of_base (by omega) (wWP_iterGood k hk hk3)

end MECD.Seeds
