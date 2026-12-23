module

public import MECD.Core
public import MECD.CycleAssembly
public import MECD.SharedLemmas.SharedLemmasE5f
public import Cubic.Multigraph.Simple

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Merging local ecd colourings by translation (paper P22, E5f)

Graph-level form of the rotation argument behind `lem:circulant-rotation-merging`.

* `MECD.mergedColour`: the merged colouring of an ambient edge. An edge of factor `i` gets the
  palette code `rotCode k a i c` of its factor class `c`, and the bit of its factor. The selected
  classes `a i` of all factors receive the common code `0`.
* `MECD.localECDColoring_rotation_merge`: if the factors are edge-disjoint, cover the ambient
  graph, and have pairwise disjoint supports of their selected classes, the merged colouring is a
  local ecd colouring of the ambient graph with `1 + ∑ (k i - 1)` classes.
* `MECD.localECDColoring_translate`: translating a local ecd colouring of a translation-invariant
  graph gives a local ecd colouring whose selected support is the translated support.

The support of a colour class is the set of vertices incident with its edges; for an ecd this is
the union of the vertex supports of the cycles of that class.
-/

namespace MECD

open Graph MECD.RotationMerge
open scoped Classical

variable {α β : Type*}

/-- The merged colouring of the edges of an ambient graph from the factor colourings `g i`. -/
noncomputable def mergedColour {m : ℕ} (F : Fin m → Graph α β) (k a : Fin m → ℕ)
    (g : Fin m → β → ℕ × Bool) (e : β) : ℕ × Bool :=
  if h : ∃ i, e ∈ E(F i) then
    (rotCode k a (Classical.choose h) (g (Classical.choose h) e).1,
      (g (Classical.choose h) e).2)
  else (0, false)

theorem mergedColour_of_mem {m : ℕ} (F : Fin m → Graph α β) (k a : Fin m → ℕ)
    (g : Fin m → β → ℕ × Bool) {i : Fin m} {e : β} (he : e ∈ E(F i))
    (hunique : ∀ j, e ∈ E(F j) → j = i) :
    mergedColour F k a g e = (rotCode k a i (g i e).1, (g i e).2) := by
  have h : ∃ j, e ∈ E(F j) := ⟨i, he⟩
  have hch : Classical.choose h = i := hunique _ (Classical.choose_spec h)
  rw [mergedColour, dite_eq_left h, hch]

/-- Gluing of edge-disjoint factor colourings with pairwise disjoint selected supports. -/
theorem localECDColoring_rotation_merge {m : ℕ} (A : Graph α β) (F : Fin m → Graph α β)
    (k a : Fin m → ℕ) (g : Fin m → β → ℕ × Bool)
    (hlocal : ∀ i, LocalECDColoring (F i) (k i) (g i))
    (ha : ∀ i, a i < k i)
    (hcover : ∀ e ∈ E(A), ∃ i, e ∈ E(F i))
    (hdisjE : ∀ i j, i ≠ j → ∀ e, e ∈ E(F i) → e ∈ E(F j) → False)
    (hinc : ∀ i, ∀ e ∈ E(F i), ∀ v, ((F i).Inc e v ↔ A.Inc e v))
    (hsupp : ∀ i j, i ≠ j → ∀ v,
      (∃ e, (F i).Inc e v ∧ (g i e).1 = a i) → (∃ e, (F j).Inc e v ∧ (g j e).1 = a j) → False) :
    LocalECDColoring A (1 + ∑ i, (k i - 1)) (mergedColour F k a g) := by
  have hunique : ∀ e i j, e ∈ E(F i) → e ∈ E(F j) → i = j := by
    intro e i j hi hj
    by_contra hne
    exact hdisjE i j hne e hi hj
  have hM : ∀ i, ∀ e ∈ E(F i), mergedColour F k a g e = (rotCode k a i (g i e).1, (g i e).2) :=
    fun i e he => mergedColour_of_mem F k a g he (fun j hj => hunique e j i hj he)
  have hclass_lt : ∀ i, ∀ e ∈ E(F i), (g i e).1 < k i := fun i e he => (hlocal i).2.2 e he
  refine ⟨?_, ?_, ?_⟩
  · -- two distinct edges at a vertex with equal merged class have opposite bits
    intro v e h hve hvh hne hsame
    obtain ⟨i, hi⟩ := hcover e hve.edge_mem
    obtain ⟨j, hj⟩ := hcover h hvh.edge_mem
    have hei : (F i).Inc e v := (hinc i e hi v).mpr hve
    have hhj : (F j).Inc h v := (hinc j h hj v).mpr hvh
    rw [hM i e hi, hM j h hj] at hsame ⊢
    by_cases hij : i = j
    · subst hij
      have hc : (g i e).1 = (g i h).1 := by
        rcases rotCode_eq_cases k a (hclass_lt i e hi) (hclass_lt i h hj) (ha i) (ha i) hsame with
          ⟨h1, h2⟩ | ⟨_, h2⟩
        · rw [h1, h2]
        · exact h2
      exact (hlocal i).1 v e h hei hhj hne hc
    · exfalso
      rcases rotCode_eq_cases k a (hclass_lt i e hi) (hclass_lt j h hj) (ha i) (ha j) hsame with
        ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact hsupp i j hij v ⟨e, hei, h1⟩ ⟨h, hhj, h2⟩
      · exact hij h1
  · -- every edge has a partner with the same merged class at each incidence
    intro v e hve
    obtain ⟨i, hi⟩ := hcover e hve.edge_mem
    have hei : (F i).Inc e v := (hinc i e hi v).mpr hve
    obtain ⟨h, hhv, hne, hc⟩ := (hlocal i).2.1 v e hei
    have hh : h ∈ E(F i) := hhv.edge_mem
    refine ⟨h, (hinc i h hh v).mp hhv, hne, ?_⟩
    rw [hM i h hh, hM i e hi, hc]
  · intro e he
    obtain ⟨i, hi⟩ := hcover e he
    rw [hM i e hi]
    exact rotCode_lt k a (hclass_lt i e hi) (ha i)

/-- The merged colouring gives an ecd of the ambient finite loopless graph. -/
theorem hasKECD_rotation_merge [(A : Graph α β).Loopless] (hE : E(A).Finite) {m : ℕ}
    (F : Fin m → Graph α β) (k a : Fin m → ℕ) (g : Fin m → β → ℕ × Bool)
    (hlocal : ∀ i, LocalECDColoring (F i) (k i) (g i))
    (ha : ∀ i, a i < k i)
    (hcover : ∀ e ∈ E(A), ∃ i, e ∈ E(F i))
    (hdisjE : ∀ i j, i ≠ j → ∀ e, e ∈ E(F i) → e ∈ E(F j) → False)
    (hinc : ∀ i, ∀ e ∈ E(F i), ∀ v, ((F i).Inc e v ↔ A.Inc e v))
    (hsupp : ∀ i j, i ≠ j → ∀ v,
      (∃ e, (F i).Inc e v ∧ (g i e).1 = a i) → (∃ e, (F j).Inc e v ∧ (g j e).1 = a j) → False) :
    Graph.HasKECD A (1 + ∑ i, (k i - 1)) :=
  localECDColouringOn_implies_hasKECD hE
    (localECDColoring_rotation_merge A F k a g hlocal ha hcover hdisjE hinc hsupp)

/-! ### Translation of a local colouring -/

section Translate

variable {γ : Type*} [AddCommGroup γ]

/-- Translation invariance of the incidence relation of a graph on `Sym2 γ` edges. -/
def TranslationInvariant (F : Graph γ (Sym2 γ)) : Prop :=
  ∀ (x : γ) (e : Sym2 γ) (v : γ), F.Inc (Sym2.map (· + x) e) (v + x) ↔ F.Inc e v

/-- Translating a local ecd colouring by `x`: the colour of `e` is the colour of `e - x`. -/
theorem localECDColoring_translate (F : Graph γ (Sym2 γ)) (hF : TranslationInvariant F)
    (k : ℕ) (f : Sym2 γ → ℕ × Bool) (hf : LocalECDColoring F k f) (x : γ) :
    LocalECDColoring F k (fun e => f (Sym2.map (· + -x) e)) := by
  have hinj : ∀ y : γ, Function.Injective (fun e : Sym2 γ => Sym2.map (· + y) e) :=
    fun y => Sym2.map.injective (add_left_injective y)
  refine ⟨?_, ?_, ?_⟩
  · intro v e h hve hvh hne hsame
    have hve' : F.Inc (Sym2.map (· + -x) e) (v + -x) := (hF (-x) e v).mpr hve
    have hvh' : F.Inc (Sym2.map (· + -x) h) (v + -x) := (hF (-x) h v).mpr hvh
    have hne' : Sym2.map (· + -x) e ≠ Sym2.map (· + -x) h := fun heq => hne (hinj (-x) heq)
    exact hf.1 (v + -x) _ _ hve' hvh' hne' hsame
  · intro v e hve
    have hve' : F.Inc (Sym2.map (· + -x) e) (v + -x) := (hF (-x) e v).mpr hve
    obtain ⟨h', hh'v, hne', hc⟩ := hf.2.1 (v + -x) _ hve'
    refine ⟨Sym2.map (· + x) h', ?_, ?_, ?_⟩
    · have := (hF x h' (v + -x)).mpr hh'v
      simpa [neg_add_cancel_right, add_assoc] using this
    · intro heq
      apply hne'
      have := congrArg (Sym2.map (· + -x)) heq
      simpa [Sym2.map_map] using this
    · simp only [Sym2.map_map]
      simpa [Sym2.map_map] using hc
  · intro e he
    obtain ⟨y, z, hyz⟩ := Graph.exists_isLink_of_mem_edgeSet he
    have hinc : F.Inc e y := hyz.inc_left
    have hmem : Sym2.map (· + -x) e ∈ E(F) := by
      have := (hF (-x) e (y)).mpr hinc
      exact this.edge_mem
    exact hf.2.2 _ hmem

end Translate

end MECD
