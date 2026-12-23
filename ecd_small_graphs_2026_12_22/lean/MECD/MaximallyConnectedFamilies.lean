module

public import MECD.Seeds.Assembly

@[expose] public section

/-!
# P32: maximally vertex-connected families (paper `thm:maximally-vertex-connected-families`)

Paper: for every `k ≥ 2` there is an infinite family of simple `2k`-regular, `2k`-vertex-connected
graphs of even order and ecd index `k + 1`.

The paper's proof has two parts: a seed `G₀` (an even-order `2k`-regular `2k`-edge-connected loopless
multigraph that is not `2k`-edge-colourable), and the iteration `lem:iterated-expansion`. The iteration
is proved in `MECD/MeredithIteration.lean` (`iterated_expansion_family`). This module packages it:

* `maximallyConnectedFamily_of_seed`: for every `k ≥ 2`, a seed `IterGood k G₀` yields, for every
  `n`, a graph in the family with at least `n` vertices. This is a complete proof of the family
  statement conditional on the seed.

The seeds are constructed in `MECD/Seeds/Assembly.lean` (the degree-six base `w3` for `k = 3`, which is
the seed cited from Diko's thesis, and the uniform weighted Petersen base for `k ≠ 3`); `maximallyConnectedFamily` below
combines them with `maximallyConnectedFamily_of_seed` into the unconditional statement.
-/

namespace MECD.Meredith

open Graph

/-- **Paper `thm:maximally-vertex-connected-families` (P32), conditional on a seed.** Given a seed
`G₀` with the invariant of `lem:iterated-expansion` for `k ≥ 2`, the iterates give a simple
`2k`-regular, `2k`-vertex-connected graph of even order and ecd index `k + 1` with at least `n`
vertices, for every `n`. -/
theorem maximallyConnectedFamily_of_seed {k : ℕ} (hk : 2 ≤ k)
    {α β : Type} {G₀ : Graph α β} (hG : IterGood k G₀) (n : ℕ) :
    ∃ (γ δ : Type) (H : Graph γ δ), H.Loopless ∧
      (∀ f g : δ, ∀ x y : γ, H.IsLink f x y → H.IsLink g x y → f = g) ∧
      V(H).Finite ∧ E(H).Finite ∧
      (∀ v ∈ V(H), H.degree v = 2 * k) ∧ Even V(H).ncard ∧
      IsVertexConnectedAt H (2 * k) ∧ Graph.ecdIndex H = ((k + 1 : ℕ) : ℕ∞) ∧
      n ≤ V(H).ncard := by
  have hpos : 0 < V(G₀).ncard := (Set.ncard_pos hG.2.1).2 hG.2.2.2.1
  obtain ⟨γ, δ, H, _, hH, hindex, hvc, hsimple, hcard⟩ := iterated_expansion_family hk hG n
  obtain ⟨hL, hV, hE, _, hreg, hevV, _, _, _⟩ := hH
  have h1 : n < (4 * k - 1) ^ n := Nat.lt_pow_self (by omega)
  have h2 : (4 * k - 1) ^ n ≤ (4 * k - 1) ^ (n + 1) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_succ n)
  refine ⟨γ, δ, H, hL, hsimple, hV, hE, hreg, hevV, hvc, hindex, ?_⟩
  rw [hcard]
  have h3 : (4 * k - 1) ^ (n + 1) ≤ (4 * k - 1) ^ (n + 1) * V(G₀).ncard :=
    Nat.le_mul_of_pos_right _ hpos
  omega

/-- **Paper `thm:maximally-vertex-connected-families` (P32), unconditional.** For every `k ≥ 2` and
every `n` there is a simple, loopless, finite `2k`-regular, `2k`-vertex-connected graph of even order
and ecd index `k + 1` with at least `n` vertices (the members of the infinite family). -/
theorem maximallyConnectedFamily {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ∃ (γ δ : Type) (H : Graph γ δ), H.Loopless ∧
      (∀ f g : δ, ∀ x y : γ, H.IsLink f x y → H.IsLink g x y → f = g) ∧
      V(H).Finite ∧ E(H).Finite ∧
      (∀ v ∈ V(H), H.degree v = 2 * k) ∧ Even V(H).ncard ∧
      IsVertexConnectedAt H (2 * k) ∧ Graph.ecdIndex H = ((k + 1 : ℕ) : ℕ∞) ∧
      n ≤ V(H).ncard := by
  by_cases h3 : k = 3
  · subst h3
    obtain ⟨α, β, G₀, hG⟩ := MECD.Seeds.seed_three
    exact maximallyConnectedFamily_of_seed hk hG n
  · obtain ⟨α, β, G₀, hG⟩ := MECD.Seeds.seed_uniform k hk h3
    exact maximallyConnectedFamily_of_seed hk hG n

end MECD.Meredith
