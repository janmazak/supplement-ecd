module

public import MECD.Core

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Local even-cycle colourings

A local coloring `f : β → ℕ × Bool` (classes bounded by `k` on `E(G)`) assigns to
each edge a class and a parity bit (`LocalECDColoring` in `MECD.Core`). Its class-and-bit pairs
form a proper edge colouring; the bit can be complemented; the palette can be enlarged by an
embedding; and at each vertex every incident edge has a unique mate of its class.
-/

namespace MECD

open Graph

universe u v

variable {α : Type u} {β : Type v}

theorem localECD_pairColoring_proper {k : ℕ} {G : Graph α β} (f : β → ℕ × Bool)
    (h : LocalECDColoring G k f) :
    ProperEdgeColoring G (fun e => ((f e).1, (f e).2)) := by
  intro v e e' hev he'v hne hcolorEq
  have hclass : (f e).1 = (f e').1 := congrArg Prod.fst hcolorEq
  have hparity : (f e).2 = (f e').2 := congrArg Prod.snd hcolorEq
  exact (h.1 v e e' hev he'v hne hclass) hparity

theorem localECD_mate_existsUnique {k : ℕ} {G : Graph α β} (f : β → ℕ × Bool)
    (h : LocalECDColoring G k f) (v : α) (e : β)
    (he : G.Inc e v) :
    ∃! e', G.Inc e' v ∧ e' ≠ e ∧ (f e').1 = (f e).1 := by
  obtain ⟨e', he', hne, hclass⟩ := h.2.1 v e he
  refine ⟨e', ⟨he', hne, hclass⟩, ?_⟩
  intro e'' he''
  rcases he'' with ⟨he'', hne'', hclass''⟩
  have hparity' : (f e').2 ≠ (f e).2 :=
    h.1 v e' e he' he hne hclass
  have hparity'' : (f e'').2 ≠ (f e).2 :=
    h.1 v e'' e he'' he hne'' hclass''
  have hparities : (f e').2 = (f e'').2 := by
    cases hebit : (f e).2 <;>
      cases hebit' : (f e').2 <;>
      cases hebit'' : (f e'').2 <;> simp_all
  have hclasses : (f e').1 = (f e'').1 := hclass.trans hclass''.symm
  have hcolors : f e' = f e'' := Prod.ext hclasses hparities
  have hpairinjective := localECD_pairColoring_proper f h
  by_contra hne'
  exact hpairinjective v e' e'' he' he'' (fun heq => hne' heq.symm) hcolors

theorem localECD_mono_palette {k l : ℕ} {G : Graph α β} (f : β → ℕ × Bool)
    (h : LocalECDColoring G k f) (emb : ℕ ↪ ℕ) (hl : ∀ a < k, emb a < l) :
    LocalECDColoring G l (fun e => (emb (f e).1, (f e).2)) := by
  constructor
  · intro v e e' hev he'v heq hclass
    apply h.1 v e e' hev he'v heq
    apply emb.injective
    exact hclass
  constructor
  · intro v e hev
    obtain ⟨e', he'v, hne, hclass⟩ := h.2.1 v e hev
    exact ⟨e', he'v, hne, congrArg emb hclass⟩
  · intro e he
    exact hl _ (h.2.2 e he)

theorem localECD_complement_parity {k : ℕ} {G : Graph α β} (f : β → ℕ × Bool)
    (h : LocalECDColoring G k f) :
    LocalECDColoring G k (fun e => ((f e).1, !(f e).2)) := by
  constructor
  · intro v e e' hev he'v hne hclass
    have hclass' : (f e).1 = (f e').1 := hclass
    have hdiff : Ne (f e).2 (f e').2 := h.1 v e e' hev he'v hne hclass'
    show Ne (!(f e).2) (!(f e').2)
    cases hb : (f e).2 <;> cases hb' : (f e').2 <;> simp_all
  constructor
  · intro v e hev
    have hex := h.2.1 v e hev
    refine Exists.elim hex ?_
    intro e' he'
    refine Exists.intro e' ?_
    refine And.intro he'.left ?_
    refine And.intro he'.right.left ?_
    exact he'.right.right
  · intro e he
    exact h.2.2 e he

end MECD
