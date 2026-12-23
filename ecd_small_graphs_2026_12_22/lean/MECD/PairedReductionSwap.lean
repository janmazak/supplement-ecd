module

public import MECD.PairedReductionReverse

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Pair swaps of the paired reductions (P17, closing item)

The three paper reductions `G₁₂, G₁₃, G₁₄` are `D.reduced` of the three unordered pairings. The
ordered pairings `(p,q)` and their swaps give graphs that differ only by relabelling the virtual edges:

* `flipVirt`: the relabelling `inr b ↦ inr (!b)` of the virtual edges; `D.reduced q p` is `D.reduced p q` with
  the labels flipped.
* `D.reduced (p.2,p.1) q` and `D.reduced p (q.2,q.1)` have the same incidences (up to `Or.comm`), so the
  identity relabelling works for them.

A relabelling preserving the incidence relation transports `LocalECDColoring` and loopless-ness, hence
`Graph.HasKECD` (for finite graphs), hence `Graph.ecdIndex`. The module ends with the classification of all ordered
pairings into the three unordered ones (`ecdIndex_mem_three`).
-/

namespace MECD

open Graph
open scoped Classical

universe u v w

section Transport

variable {α : Type u} {γ : Type w}

theorem rel_symm {H H' : Graph α γ} {σ : γ → γ} (hσ : ∀ e, σ (σ e) = e)
    (hrel : ∀ e x y, H'.IsLink e x y ↔ H.IsLink (σ e) x y) :
    ∀ e x y, H.IsLink e x y ↔ H'.IsLink (σ e) x y := by
  intro e x y
  have h := hrel (σ e) x y
  rw [hσ e] at h
  exact h.symm

theorem loopless_transport {H H' : Graph α γ} {σ : γ → γ}
    (hrel : ∀ e x y, H'.IsLink e x y ↔ H.IsLink (σ e) x y) [H.Loopless] : H'.Loopless :=
  ⟨fun e x hl => Graph.not_isLoopAt H (σ e) x ((hrel e x x).mp hl)⟩

theorem localECDColoring_transport {H H' : Graph α γ} {σ : γ → γ} (hσ : ∀ e, σ (σ e) = e)
    (hrel : ∀ e x y, H'.IsLink e x y ↔ H.IsLink (σ e) x y) {k : ℕ} {g : γ → ℕ × Bool}
    (hg : LocalECDColoring H k g) : LocalECDColoring H' k (fun e => g (σ e)) := by
  have hinc : ∀ e v, H'.Inc e v ↔ H.Inc (σ e) v := by
    intro e v
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, (hrel e v y).mp hy⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, (hrel e v y).mpr hy⟩
  have hinj : ∀ a b, σ a = σ b → a = b := fun a b h => by rw [← hσ a, h, hσ b]
  refine ⟨fun v e h he hh hne hc => ?_, fun v e he => ?_, fun e he => ?_⟩
  · exact hg.1 v (σ e) (σ h) ((hinc e v).mp he) ((hinc h v).mp hh)
      (fun h' => hne (hinj e h h')) hc
  · obtain ⟨h', hh', hne', hc'⟩ := hg.2.1 v (σ e) ((hinc e v).mp he)
    refine ⟨σ h', (hinc _ v).mpr (by rw [hσ]; exact hh'), fun hs => hne' (by rw [← hs, hσ]), ?_⟩
    show (g (σ (σ h'))).1 = (g (σ e)).1
    rw [hσ]
    exact hc'
  · obtain ⟨x, y, hxy⟩ := Graph.exists_isLink_of_mem_edgeSet he
    exact hg.2.2 (σ e) (Graph.IsLink.edge_mem ((hrel e x y).mp hxy))

theorem hasKECD_of_rel {H H' : Graph α γ} {σ : γ → γ} (hσ : ∀ e, σ (σ e) = e)
    (hrel : ∀ e x y, H'.IsLink e x y ↔ H.IsLink (σ e) x y) [H.Loopless] {k : ℕ}
    (hE : E(H).Finite) (hE' : E(H').Finite) (h : Graph.HasKECD H k) : Graph.HasKECD H' k := by
  have : H'.Loopless := loopless_transport hrel
  obtain ⟨g, hg⟩ := (hasKECD_iff_exists_localECDColouring hE).mp h
  exact (hasKECD_iff_exists_localECDColouring hE').mpr ⟨_, localECDColoring_transport hσ hrel hg⟩

theorem loopless_of_hasKECD {H : Graph α γ} {k : ℕ} (h : Graph.HasKECD H k) : H.Loopless := by
  obtain ⟨Dd, -, -⟩ := h
  exact ⟨fun e x hl => Dd.loopless hl⟩

/-- A relabelling of the edges preserving incidence gives the same `Graph.HasKECD` for all palettes. -/
theorem hasKECD_iff_of_rel {H H' : Graph α γ} {σ : γ → γ} (hσ : ∀ e, σ (σ e) = e)
    (hrel : ∀ e x y, H'.IsLink e x y ↔ H.IsLink (σ e) x y) {k : ℕ}
    (hE : E(H).Finite) (hE' : E(H').Finite) : Graph.HasKECD H k ↔ Graph.HasKECD H' k := by
  have hrel' := rel_symm hσ hrel
  by_cases hl : H.Loopless
  · have := hl
    have : H'.Loopless := loopless_transport hrel
    exact ⟨hasKECD_of_rel hσ hrel hE hE', fun h => hasKECD_of_rel hσ hrel' hE' hE h⟩
  · constructor
    · intro h
      exact absurd (loopless_of_hasKECD h) hl
    · intro h
      have := loopless_of_hasKECD h
      exact absurd (loopless_transport hrel') hl

theorem ecdIndex_eq_of_iff {H H' : Graph α γ} (h : ∀ k : ℕ, Graph.HasKECD H k ↔ Graph.HasKECD H' k) :
    Graph.ecdIndex H = Graph.ecdIndex H' := by
  apply le_antisymm
  · exact le_iInf₂ fun k hk => Graph.ecdIndex_le_of_hasKECD ((h k).mpr hk)
  · exact le_iInf₂ fun k hk => Graph.ecdIndex_le_of_hasKECD ((h k).mp hk)

end Transport

namespace FourPoleData

variable {α : Type u} {β : Type v} {G : Graph α β}
variable (D : FourPoleData G)

/-- The relabelling of the virtual edges: `inr b ↦ inr (!b)`; `inl` is fixed. -/
def flipVirt : β ⊕ Bool → β ⊕ Bool
  | Sum.inl e => Sum.inl e
  | Sum.inr b => Sum.inr (!b)

theorem flipVirt_flipVirt (h : β ⊕ Bool) : flipVirt (flipVirt h) = h := by
  cases h with
  | inl e => rfl
  | inr b => cases b <;> rfl

theorem reduced_flip_isLink (p q : Fin 4 × Fin 4) (e : β ⊕ Bool) (x y : α) :
    (D.reduced q p).IsLink e x y ↔ (D.reduced p q).IsLink (flipVirt e) x y := by
  cases e with
  | inl e0 => exact Iff.rfl
  | inr b =>
    cases b with
    | false =>
      show (D.reduced q p).IsLink (Sum.inr false) x y ↔ (D.reduced p q).IsLink (Sum.inr true) x y
      rw [D.reduced_isLink_inr_false, D.reduced_isLink_inr_true]
    | true =>
      show (D.reduced q p).IsLink (Sum.inr true) x y ↔ (D.reduced p q).IsLink (Sum.inr false) x y
      rw [D.reduced_isLink_inr_true, D.reduced_isLink_inr_false]

theorem reduced_swapP_isLink (p q : Fin 4 × Fin 4) (e : β ⊕ Bool) (x y : α) :
    (D.reduced (p.2, p.1) q).IsLink e x y ↔ (D.reduced p q).IsLink e x y := by
  cases e with
  | inl e0 => exact Iff.rfl
  | inr b =>
    cases b with
    | false =>
      rw [D.reduced_isLink_inr_false, D.reduced_isLink_inr_false]
      exact or_comm
    | true => exact Iff.rfl

theorem reduced_swapQ_isLink (p q : Fin 4 × Fin 4) (e : β ⊕ Bool) (x y : α) :
    (D.reduced p (q.2, q.1)).IsLink e x y ↔ (D.reduced p q).IsLink e x y := by
  cases e with
  | inl e0 => exact Iff.rfl
  | inr b =>
    cases b with
    | false => exact Iff.rfl
    | true =>
      rw [D.reduced_isLink_inr_true, D.reduced_isLink_inr_true]
      exact or_comm

theorem reduced_hasKECD_flip (hE : E(G).Finite) (p q : Fin 4 × Fin 4) (k : ℕ) :
    Graph.HasKECD (D.reduced p q) k ↔ Graph.HasKECD (D.reduced q p) k :=
  (hasKECD_iff_of_rel flipVirt_flipVirt (D.reduced_flip_isLink p q) (D.reduced_edgeSet_finite hE)
    (D.reduced_edgeSet_finite hE))

theorem ecdIndex_flip (hE : E(G).Finite) (p q : Fin 4 × Fin 4) :
    Graph.ecdIndex (D.reduced p q) = Graph.ecdIndex (D.reduced q p) :=
  ecdIndex_eq_of_iff fun k => D.reduced_hasKECD_flip hE p q k

theorem ecdIndex_swapP (hE : E(G).Finite) (p q : Fin 4 × Fin 4) :
    Graph.ecdIndex (D.reduced (p.2, p.1) q) = Graph.ecdIndex (D.reduced p q) :=
  ecdIndex_eq_of_iff fun _ =>
    (hasKECD_iff_of_rel (σ := id) (fun _ => rfl) (fun e x y => D.reduced_swapP_isLink p q e x y)
      (D.reduced_edgeSet_finite hE) (D.reduced_edgeSet_finite hE)).symm

theorem ecdIndex_swapQ (hE : E(G).Finite) (p q : Fin 4 × Fin 4) :
    Graph.ecdIndex (D.reduced p (q.2, q.1)) = Graph.ecdIndex (D.reduced p q) :=
  ecdIndex_eq_of_iff fun _ =>
    (hasKECD_iff_of_rel (σ := id) (fun _ => rfl) (fun e x y => D.reduced_swapQ_isLink p q e x y)
      (D.reduced_edgeSet_finite hE) (D.reduced_edgeSet_finite hE)).symm

/-- The ordered pairing is replaced by its sorted form in the first coordinate. -/
theorem ecdIndex_sortP (hE : E(G).Finite) (p q : Fin 4 × Fin 4) :
    Graph.ecdIndex (D.reduced p q) =
      Graph.ecdIndex (D.reduced (min p.1 p.2, max p.1 p.2) q) := by
  rcases le_total p.1 p.2 with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]
    exact (D.ecdIndex_swapP hE p q).symm

theorem ecdIndex_sortQ (hE : E(G).Finite) (p q : Fin 4 × Fin 4) :
    Graph.ecdIndex (D.reduced p q) =
      Graph.ecdIndex (D.reduced p (min q.1 q.2, max q.1 q.2)) := by
  rcases le_total q.1 q.2 with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]
    exact (D.ecdIndex_swapQ hE p q).symm

/-- The sorted pairs of an ordered pairing with `IsPairing` are one of the three unordered pairings. -/
theorem sorted_pairings : ∀ p q : Fin 4 × Fin 4,
    (p.1 ≠ p.2 ∧ q.1 ≠ q.2 ∧ p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) →
      ((min p.1 p.2, max p.1 p.2) = (0, 1) ∧ (min q.1 q.2, max q.1 q.2) = (2, 3)) ∨
      ((min p.1 p.2, max p.1 p.2) = (2, 3) ∧ (min q.1 q.2, max q.1 q.2) = (0, 1)) ∨
      ((min p.1 p.2, max p.1 p.2) = (0, 2) ∧ (min q.1 q.2, max q.1 q.2) = (1, 3)) ∨
      ((min p.1 p.2, max p.1 p.2) = (1, 3) ∧ (min q.1 q.2, max q.1 q.2) = (0, 2)) ∨
      ((min p.1 p.2, max p.1 p.2) = (0, 3) ∧ (min q.1 q.2, max q.1 q.2) = (1, 2)) ∨
      ((min p.1 p.2, max p.1 p.2) = (1, 2) ∧ (min q.1 q.2, max q.1 q.2) = (0, 3)) := by
  decide

/-- Every ordered pairing gives the index of one of the three paper reductions `G₁₂, G₁₃, G₁₄`. -/
theorem ecdIndex_mem_three (hE : E(G).Finite) {p q : Fin 4 × Fin 4}
    (hp : IsPairing p q) :
    Graph.ecdIndex (D.reduced p q) = Graph.ecdIndex (D.reduced (0, 1) (2, 3)) ∨
      Graph.ecdIndex (D.reduced p q) = Graph.ecdIndex (D.reduced (0, 2) (1, 3)) ∨
      Graph.ecdIndex (D.reduced p q) = Graph.ecdIndex (D.reduced (0, 3) (1, 2)) := by
  have e1 := (D.ecdIndex_sortP hE p q).trans (D.ecdIndex_sortQ hE _ q)
  have key := sorted_pairings p q hp
  rcases key with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl (by rw [e1, a, b])
  · exact Or.inl (by rw [e1, a, b, D.ecdIndex_flip hE])
  · exact Or.inr (Or.inl (by rw [e1, a, b]))
  · exact Or.inr (Or.inl (by rw [e1, a, b, D.ecdIndex_flip hE]))
  · exact Or.inr (Or.inr (by rw [e1, a, b]))
  · exact Or.inr (Or.inr (by rw [e1, a, b, D.ecdIndex_flip hE]))

end FourPoleData

end MECD
