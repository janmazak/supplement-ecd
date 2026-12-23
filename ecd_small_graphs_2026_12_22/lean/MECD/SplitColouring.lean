module

public import MECD.Core
public import MECD.CycleAssembly
public import Cubic.Multigraph.Cycles.Euler
public import Mathlib.Combinatorics.Graph.Delete

@[expose] public section

/-!
# Splitting a local ECD colouring along a set of edges (E5d)

For a finite loopless multigraph `G` and a set `Λ` of edges, the graph `G.deleteEdges Λ` keeps the
other edges. A local ECD colouring of `G` can be assembled from

* a local ECD colouring `g` of `G.deleteEdges Λ` with `k` classes, and
* the edges of `Λ` placed in a new class `k`, with bits that separate the `Λ`-edges at each vertex.

This is the bookkeeping behind `thm:eulerian-expand-ecd`: the residual bipartite graph gets the
`k` classes of `lem:bipartite-ecd-index`, and the routed edges from the balanced-colouring construction get class `k`.
-/

namespace MECD

open Graph

open scoped Classical

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Deleting edges keeps looplessness. -/
instance deleteEdges_loopless (G : Graph α β) [G.Loopless] (F : Set β) :
    (G.deleteEdges F).Loopless where
  not_isLoopAt f x h := Graph.not_isLoopAt G f x ((Graph.deleteEdges_isLoopAt).1 h).1

/-- Edges of a deletion are edges of the original graph. -/
theorem edge_mem_of_deleteEdges {G : Graph α β} {F : Set β} {e : β}
    (he : e ∈ E(G.deleteEdges F)) : e ∈ E(G) := by
  obtain ⟨x, y, h⟩ := (Graph.edge_mem_iff_exists_isLink _ _).1 he
  exact ((Graph.deleteEdges_le (G := G) (F := F)).2 h).edge_mem

/-- The incidences of a finite loopless multigraph at `x`, split by a set `F` of edges. -/
theorem degree_deleteEdges_add [G.Loopless] (hE : E(G).Finite) (F : Set β) (x : α) :
    (G.deleteEdges F).degree x +
      (hE.toFinset.filter (fun e => G.Inc e x ∧ e ∈ F)).card = G.degree x := by
  have hEB : E(G.deleteEdges F).Finite := hE.subset (fun e he => edge_mem_of_deleteEdges he)
  rw [← Graph.card_filter_inc_eq_degree hE x, ← Graph.card_filter_inc_eq_degree hEB x]
  have h1 : hEB.toFinset.filter (fun e => (G.deleteEdges F).Inc e x) =
      (hE.toFinset.filter (fun e => G.Inc e x)).filter (fun e => e ∉ F) := by
    ext e
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, deleteEdges_inc]
    constructor
    · rintro ⟨_, hi, hF⟩
      exact ⟨⟨mem_edgeSet_of_inc hi, hi⟩, hF⟩
    · rintro ⟨⟨_, hi⟩, hF⟩
      exact ⟨mem_edgeSet_of_inc ((deleteEdges_inc).2 ⟨hi, hF⟩), hi, hF⟩
  have h2 : hE.toFinset.filter (fun e => G.Inc e x ∧ e ∈ F) =
      (hE.toFinset.filter (fun e => G.Inc e x)).filter (fun e => e ∈ F) := by
    ext e
    simp only [Finset.mem_filter]
    tauto
  rw [h1, h2, add_comm]
  exact Finset.card_filter_add_card_filter_not (s := hE.toFinset.filter (fun e => G.Inc e x))
    (fun e => e ∈ F)

/-- **Local colouring by splitting.** A local ECD colouring of `G - Λ` with `k` classes, together
with bits on `Λ` that separate the `Λ`-edges at each vertex, gives a local ECD colouring of `G`
with `k + 1` classes, the `Λ`-edges forming class `k`. -/
theorem localECDColoring_split (Λ : Set β) (k : ℕ) (bit : β → Bool)
    (g : β → ℕ × Bool) (hg : LocalECDColoring (G.deleteEdges Λ) k g)
    (h1 : ∀ (v : α) (e h : β), G.Inc e v → G.Inc h v → e ∈ Λ → h ∈ Λ → e ≠ h → bit e ≠ bit h)
    (h2 : ∀ (v : α) (e : β), G.Inc e v → e ∈ Λ → ∃ h, G.Inc h v ∧ h ≠ e ∧ h ∈ Λ) :
    LocalECDColoring G (k + 1) (fun e => if e ∈ Λ then (k, bit e) else g e) := by
  obtain ⟨hc1, hc2, hc3⟩ := hg
  refine ⟨?_, ?_, ?_⟩
  · intro v e h he hh hne heq
    dsimp only at heq ⊢
    by_cases hel : e ∈ Λ <;> by_cases hhl : h ∈ Λ
    · rw [ite_eq_left hel, ite_eq_left hhl]
      exact fun hb => h1 v e h he hh hel hhl hne hb
    · exfalso
      rw [ite_eq_left hel, ite_eq_right hhl] at heq
      have hhB : G.Inc h v := hh
      have hlt := hc3 h (mem_edgeSet_of_inc ((deleteEdges_inc).2 ⟨hhB, hhl⟩))
      simp only at heq
      omega
    · exfalso
      rw [ite_eq_right hel, ite_eq_left hhl] at heq
      have hlt := hc3 e (mem_edgeSet_of_inc ((deleteEdges_inc).2 ⟨he, hel⟩))
      simp only at heq
      omega
    · rw [ite_eq_right hel, ite_eq_right hhl] at heq ⊢
      exact hc1 v e h ((deleteEdges_inc).2 ⟨he, hel⟩) ((deleteEdges_inc).2 ⟨hh, hhl⟩) hne heq
  · intro v e he
    by_cases hel : e ∈ Λ
    · obtain ⟨h', hh', hne', hΛ'⟩ := h2 v e he hel
      refine ⟨h', hh', hne', ?_⟩
      dsimp only
      rw [ite_eq_left hel, ite_eq_left hΛ']
    · obtain ⟨h', hh', hne', hc⟩ := hc2 v e ((deleteEdges_inc).2 ⟨he, hel⟩)
      have hΛ' : h' ∉ Λ := (deleteEdges_inc.1 hh').2
      refine ⟨h', (deleteEdges_inc.1 hh').1, hne', ?_⟩
      dsimp only
      rw [ite_eq_right hel, ite_eq_right hΛ']
      exact hc
  · intro e he
    dsimp only
    by_cases hel : e ∈ Λ
    · rw [ite_eq_left hel]
      omega
    · rw [ite_eq_right hel]
      obtain ⟨x0, y0, hxy0⟩ := exists_isLink_of_mem_edgeSet he
      have hB : e ∈ E(G.deleteEdges Λ) := mem_edgeSet_of_inc ((deleteEdges_inc).2 ⟨⟨y0, hxy0⟩, hel⟩)
      have := hc3 e hB
      omega

end MECD
