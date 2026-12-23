module

public import MECD.PairedReductionForward
public import MECD.ColoringCharacterization

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Paired reductions, reverse direction and the two-way transfer (P17, `prop:paired-reduction`)

The reverse direction of the paired-reduction criterion: a local ecd colouring of `G` whose
dangling pairs `p` and `q` carry equal colours gives a local ecd colouring of `D.reduced p q` with the same
palette. The equal-colour condition is produced by the local parity lemma (`PairedReductionLocalParity`).

* `reverseColour`: the colouring of the reduction, read off `f` at the dangling edges.
* `reducedEdges_finite`, `reduced_loopless`: finiteness and looplessness of the reduction.
* `hasKECD_reduced_of_localColouring`: the reverse transfer for one pairing.
* `hasKECD_reduced_of_hasKECD`: the reverse direction, from the local parity lemma as a hypothesis.
* `hasKECD_of_reduced`: the forward direction (lift), in `Graph.HasKECD` form.
-/

namespace MECD

open Graph
open scoped Classical

universe u v w

namespace FourPoleData

variable {α : Type u} {β : Type v} {G : Graph α β}
variable (D : FourPoleData G)

/-- The colouring of `D.reduced p q` read off a colouring `f` of `G`: the virtual edge of a pair takes the
colour of its first dangling edge. -/
def reverseColour (p q : Fin 4 × Fin 4) (f : β → ℕ × Bool) : β ⊕ Bool → ℕ × Bool
  | Sum.inl e => f e
  | Sum.inr false => f (D.d p.1)
  | Sum.inr true => f (D.d q.1)

theorem reverseColour_compat (p q : Fin 4 × Fin 4) (hp : IsPairing p q) {f : β → ℕ × Bool}
    (h1 : f (D.d p.1) = f (D.d p.2)) (h2 : f (D.d q.1) = f (D.d q.2)) (e : β) :
    f e = D.reverseColour p q f (D.liftPhi p q e) := by
  have hp0 := hp
  unfold liftPhi
  by_cases c1 : e = D.d p.1 ∨ e = D.d p.2
  · rw [ite_eq_left c1]
    rcases c1 with rfl | rfl
    · rfl
    · exact h1.symm
  · rw [ite_eq_right c1]
    by_cases c2 : e = D.d q.1 ∨ e = D.d q.2
    · rw [ite_eq_left c2]
      rcases c2 with rfl | rfl
      · rfl
      · exact h2.symm
    · rw [ite_eq_right c2]
      rfl

/-- Two dangling edges of one colour have distinct ends, by clause 1 at the common end. -/
theorem v_ne_of_colour_eq {p : Fin 4 × Fin 4} {f : β → ℕ × Bool} {k : ℕ}
    (hf : LocalECDColoring G k f) (hne : p.1 ≠ p.2) (h1 : f (D.d p.1) = f (D.d p.2)) :
    D.v p.1 ≠ D.v p.2 := by
  intro heq
  have hdne : D.d p.1 ≠ D.d p.2 := D.d_ne_d hne
  have hin : G.Inc (D.d p.2) (D.v p.1) := by
    rw [heq]; exact D.inc_d_v p.2
  exact hf.1 (D.v p.1) (D.d p.1) (D.d p.2) (D.inc_d_v p.1) hin hdne
    (congrArg Prod.fst h1) (congrArg Prod.snd h1)

/-- Edges of the reduction at an outside vertex: the reduction has no incidences on `X`. -/
theorem reduced_inc_outside {p q : Fin 4 × Fin 4} {e : β ⊕ Bool} {x : α}
    (h : (D.reduced p q).Inc e x) : x ∉ Set.range D.X :=
  (h.vertex_mem : x ∈ (D.reduced p q).vertexSet).2

/-- The reduction of a graph with finitely many edges has finitely many edges. -/
theorem reduced_edgeSet_finite {p q : Fin 4 × Fin 4} (hE : E(G).Finite) :
    E(D.reduced p q).Finite := by
  refine Set.Finite.subset ((hE.image Sum.inl).union (Set.toFinite {Sum.inr false, Sum.inr true}))
    ?_
  intro e he
  obtain ⟨x, y, hxy⟩ := Graph.exists_isLink_of_mem_edgeSet he
  cases e with
  | inl e0 =>
    left
    exact ⟨e0, ((D.reduced_isLink_inl (p := p) (q := q)).mp hxy).1.edge_mem, rfl⟩
  | inr b =>
    right
    cases b <;> simp

/-- Looplessness of the reduction, from the distinctness of the ends of both pairs. -/
theorem reduced_loopless [G.Loopless] {p q : Fin 4 × Fin 4} (hvp : D.v p.1 ≠ D.v p.2)
    (hvq : D.v q.1 ≠ D.v q.2) : (D.reduced p q).Loopless := by
  refine ⟨fun e x hl => ?_⟩
  cases e with
  | inl e0 =>
    exact Graph.not_isLoopAt G e0 x ((D.reduced_isLink_inl (p := p) (q := q)).mp hl).1
  | inr b =>
    cases b with
    | false =>
      rcases (D.reduced_isLink_inr_false (p := p) (q := q)).mp hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hvp (h1.symm.trans h2)
      · exact hvp (h2.symm.trans h1)
    | true =>
      rcases (D.reduced_isLink_inr_true (p := p) (q := q)).mp hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hvq (h1.symm.trans h2)
      · exact hvq (h2.symm.trans h1)

/-- The reverse transfer: a local ecd colouring of `G` with equal colours on both pairs gives a local ecd
colouring of the reduction with the same palette. -/
theorem localECDColoring_reverse {p q : Fin 4 × Fin 4} (hp : IsPairing p q) {k : ℕ}
    {f : β → ℕ × Bool} (hf : LocalECDColoring G k f)
    (h1 : f (D.d p.1) = f (D.d p.2)) (h2 : f (D.d q.1) = f (D.d q.2)) :
    LocalECDColoring (D.reduced p q) k (D.reverseColour p q f) := by
  have hvp : D.v p.1 ≠ D.v p.2 := D.v_ne_of_colour_eq hf hp.1 h1
  have hvq : D.v q.1 ≠ D.v q.2 := D.v_ne_of_colour_eq hf hp.2.1 h2
  have hcl : ∀ v, ClausesAt (D.reduced p q) (D.reverseColour p q f) v := by
    intro v
    by_cases hX : v ∈ Set.range D.X
    · refine ⟨fun e h he hh _ _ => ?_, fun e he => ?_⟩
      · exact absurd hX (D.reduced_inc_outside he)
      · exact absurd hX (D.reduced_inc_outside he)
    · exact (clauses_transfer (φ := D.liftPhi p q)
        (fun e he => ⟨D.liftPhi_inc hp hX e he, D.reverseColour_compat p q hp h1 h2 e⟩)
        (fun h hh => D.liftPhi_surj hp h hh)
        (fun _ _ he he' hφ => D.liftPhi_inj hp hX hvp hvq he he' hφ)).mp
        ⟨fun e h he hh hne hc => hf.1 v e h he hh hne hc, fun e he => hf.2.1 v e he⟩
  refine ⟨fun v e h he hh hne hc => (hcl v).1 e h he hh hne hc, fun v e he => (hcl v).2 e he, ?_⟩
  intro e he
  obtain ⟨x, y, hxy⟩ := Graph.exists_isLink_of_mem_edgeSet he
  cases e with
  | inl e0 =>
    exact hf.2.2 e0 (((D.reduced_isLink_inl (p := p) (q := q)).mp hxy).1.edge_mem)
  | inr b =>
    cases b with
    | false => exact hf.2.2 (D.d p.1) (D.inc_d_v p.1 |>.edge_mem)
    | true => exact hf.2.2 (D.d q.1) (D.inc_d_X q.1 |>.edge_mem)

/-- The reverse transfer in `Graph.HasKECD` form, for one pairing. -/
theorem hasKECD_reduced_of_localColouring [G.Loopless] (hE : E(G).Finite) {p q : Fin 4 × Fin 4}
    (hp : IsPairing p q) {k : ℕ} {f : β → ℕ × Bool} (hf : LocalECDColoring G k f)
    (h1 : f (D.d p.1) = f (D.d p.2)) (h2 : f (D.d q.1) = f (D.d q.2)) :
    Graph.HasKECD (D.reduced p q) k := by
  have hvp : D.v p.1 ≠ D.v p.2 := D.v_ne_of_colour_eq hf hp.1 h1
  have hvq : D.v q.1 ≠ D.v q.2 := D.v_ne_of_colour_eq hf hp.2.1 h2
  have : (D.reduced p q).Loopless := D.reduced_loopless hvp hvq
  exact localECDColouringOn_implies_hasKECD (D.reduced_edgeSet_finite hE)
    (D.localECDColoring_reverse hp hf h1 h2)

/-- Reverse direction of the criterion, given the local parity lemma `hL` on colourings of `G`. -/
theorem hasKECD_reduced_of_hasKECD [G.Loopless] (hE : E(G).Finite)
    (hL : ∀ {k : ℕ} {f : β → ℕ × Bool}, LocalECDColoring G k f →
      ∃ p q : Fin 4 × Fin 4, IsPairing p q ∧ f (D.d p.1) = f (D.d p.2) ∧
        f (D.d q.1) = f (D.d q.2))
    {k : ℕ} (h : Graph.HasKECD G k) :
    ∃ p q : Fin 4 × Fin 4, IsPairing p q ∧ Graph.HasKECD (D.reduced p q) k := by
  obtain ⟨f, hf⟩ := (hasKECD_iff_exists_localECDColouring hE).mp h
  obtain ⟨p, q, hp, h1, h2⟩ := hL hf
  exact ⟨p, q, hp, D.hasKECD_reduced_of_localColouring hE hp hf h1 h2⟩

/-- The forward direction of the criterion: an ecd of the reduction with `k` classes gives an ecd of `G`
with `max 3 k` classes. No parity input is needed. -/
theorem hasKECD_of_reduced [G.Loopless] (hE : E(G).Finite) {p q : Fin 4 × Fin 4}
    (hp : IsPairing p q) {k : ℕ} (h : Graph.HasKECD (D.reduced p q) k) :
    Graph.HasKECD G (max 3 k) := by
  have hloop : ∀ e x, ¬ (D.reduced p q).IsLoopAt e x := by
    intro e x hl
    obtain ⟨Dd, -, -⟩ := h
    exact Dd.loopless hl
  have hvp : D.v p.1 ≠ D.v p.2 := fun heq =>
    hloop (Sum.inr false) (D.v p.1) ((D.reduced_isLink_inr_false (p := p) (q := q)).mpr
      (Or.inl ⟨rfl, heq⟩))
  have hvq : D.v q.1 ≠ D.v q.2 := fun heq =>
    hloop (Sum.inr true) (D.v q.1) ((D.reduced_isLink_inr_true (p := p) (q := q)).mpr
      (Or.inl ⟨rfl, heq⟩))
  have : (D.reduced p q).Loopless := ⟨hloop⟩
  obtain ⟨g, hg⟩ := (hasKECD_iff_exists_localECDColouring (D.reduced_edgeSet_finite hE)).mp h
  exact localECDColouringOn_implies_hasKECD hE (D.localECDColoring_lift hp hvp hvq hg)

end FourPoleData

end MECD
