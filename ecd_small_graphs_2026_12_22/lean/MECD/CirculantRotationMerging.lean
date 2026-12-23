module

public import MECD.RotationMerging
public import MECD.SharedLemmas.SharedLemmasE5fSimpleDegree
public import Mathlib.Combinatorics.SimpleGraph.Circulant

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Merging by rotation for circulants (paper P22, `lem:circulant-rotation-merging`, E5f)

A circulant `C_n(S)` is the simple graph `SimpleGraph.circulantGraph S` on `ZMod n`, represented on
the shared framework as `Graph.ofSimpleGraph`. The paper's statement: if `C_n(S)` is the
edge-disjoint union of spanning circulants `C_n(T_1), …, C_n(T_r)`, each factor has a `k_i`-ecd
with a selected colour class of support size `s_i`, and `n > s_i ∑_{j<i} s_j`, then
`ecd(C_n(S)) ≤ 1 + ∑ (k_i - 1)`.

Statement form. A `k_i`-ecd of a factor is given through its local ecd colouring (paper P02,
`MECD.hasKECD_iff_exists_localECDColouring`). The support of the selected class `a_i` is
`MECD.CirculantRotationMerging.colourSupport`: the vertices incident with its edges, which is the
union of the vertex supports of the cycles of that class.

Translations are automorphisms of every circulant, so the factors can be rotated independently.
The proof translates the selected supports apart (`exists_translate_family_fin`), then glues the
translated colourings (`hasKECD_rotation_merge`). No new axiom is used.
-/

namespace MECD.CirculantRotationMerging

open Graph MECD.RotationMerge
open scoped Classical

section Support

variable {γ : Type*} [Fintype γ]

/-- The vertices incident with an edge of colour class `c`. -/
noncomputable def colourSupport (F : Graph γ (Sym2 γ)) (f : Sym2 γ → ℕ × Bool) (c : ℕ) :
    Finset γ :=
  Finset.univ.filter (fun v => ∃ e, F.Inc e v ∧ (f e).1 = c)

theorem mem_colourSupport {F : Graph γ (Sym2 γ)} {f : Sym2 γ → ℕ × Bool} {c : ℕ} {v : γ} :
    v ∈ colourSupport F f c ↔ ∃ e, F.Inc e v ∧ (f e).1 = c := by
  unfold colourSupport
  simp

end Support

section General

variable {γ : Type*} [AddCommGroup γ] [Fintype γ]

/-- The support of the translated colouring is the translated support. -/
theorem colourSupport_translate [DecidableEq γ] {F : Graph γ (Sym2 γ)} (hF : TranslationInvariant F)
    (f : Sym2 γ → ℕ × Bool) (c : ℕ) (x : γ) :
    colourSupport F (fun e => f (Sym2.map (· + -x) e)) c =
      (colourSupport F f c).image (· + x) := by
  ext v
  rw [Finset.mem_image, mem_colourSupport]
  constructor
  · rintro ⟨e, hev, hc⟩
    refine ⟨v + -x, ?_, by simp⟩
    rw [mem_colourSupport]
    exact ⟨Sym2.map (· + -x) e, (hF (-x) e v).mpr hev, hc⟩
  · rintro ⟨u, hu, rfl⟩
    rw [mem_colourSupport] at hu
    obtain ⟨e', hinc, hc⟩ := hu
    refine ⟨Sym2.map (· + x) e', ?_, ?_⟩
    · have := (hF x e' u).mpr hinc
      exact this
    · simpa [Sym2.map_map] using hc

end General

section Circulant

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
/-- Translation invariance of the incidence relation of a circulant. -/
theorem circulant_translationInvariant (T : Set (ZMod n)) :
    TranslationInvariant (Graph.ofSimpleGraph (SimpleGraph.circulantGraph T)) := by
  intro x e v
  have hedge : ∀ e : Sym2 (ZMod n), Sym2.map (· + x) e ∈ (SimpleGraph.circulantGraph T).edgeSet ↔
      e ∈ (SimpleGraph.circulantGraph T).edgeSet := by
    intro e
    induction e using Sym2.ind with
    | _ a b => simp [SimpleGraph.mem_edgeSet]
  have hvert : ∀ e : Sym2 (ZMod n), (v + x) ∈ Sym2.map (· + x) e ↔ v ∈ e := by
    intro e
    rw [Sym2.mem_map]
    constructor
    · rintro ⟨w, hw, hwv⟩
      have : w = v := add_right_cancel hwv
      exact this ▸ hw
    · intro hv
      exact ⟨v, hv, rfl⟩
  rw [Graph.ofSimpleGraph_inc, Graph.ofSimpleGraph_inc, hedge, hvert]

omit [NeZero n] in
/-- Edges of the circulant of a subset are edges of the circulant of a superset. -/
theorem circulant_edge_of_adj_factor {T S : Set (ZMod n)} (hTS : ∀ a b : ZMod n,
      (SimpleGraph.circulantGraph T).Adj a b → (SimpleGraph.circulantGraph S).Adj a b)
    (e : Sym2 (ZMod n)) (he : e ∈ (SimpleGraph.circulantGraph T).edgeSet) :
    e ∈ (SimpleGraph.circulantGraph S).edgeSet := by
  induction e using Sym2.ind with
  | _ a b => exact hTS a b ((SimpleGraph.mem_edgeSet _).mp he)

/-- P22, circulant form: an edge-disjoint union of circulant factors whose selected supports can be
rotated apart has ecd index at most `1 + ∑ (k_i - 1)`. -/
theorem circulant_rotation_merging {r : ℕ} (S : Set (ZMod n)) (T : Fin r → Set (ZMod n))
    (hcover : ∀ a b : ZMod n, (SimpleGraph.circulantGraph S).Adj a b →
      ∃ i, (SimpleGraph.circulantGraph (T i)).Adj a b)
    (hsub : ∀ (i : Fin r) (a b : ZMod n), (SimpleGraph.circulantGraph (T i)).Adj a b →
      (SimpleGraph.circulantGraph S).Adj a b)
    (hdisj : ∀ (i j : Fin r) (a b : ZMod n), i ≠ j → (SimpleGraph.circulantGraph (T i)).Adj a b →
      ¬ (SimpleGraph.circulantGraph (T j)).Adj a b)
    (k a : Fin r → ℕ) (f : Fin r → Sym2 (ZMod n) → ℕ × Bool)
    (hf : ∀ i, LocalECDColoring (Graph.ofSimpleGraph (SimpleGraph.circulantGraph (T i)))
      (k i) (f i))
    (ha : ∀ i, a i < k i)
    (hbound : ∀ i : Fin r,
      (colourSupport (Graph.ofSimpleGraph (SimpleGraph.circulantGraph (T i))) (f i) (a i)).card *
        (∑ j ∈ (Finset.univ : Finset (Fin r)).filter (· < i),
          (colourSupport (Graph.ofSimpleGraph (SimpleGraph.circulantGraph (T j))) (f j)
            (a j)).card) < n) :
    Graph.HasKECD (Graph.ofSimpleGraph (SimpleGraph.circulantGraph S)) (1 + ∑ i, (k i - 1)) := by
  let F : Fin r → Graph (ZMod n) (Sym2 (ZMod n)) :=
    fun i => Graph.ofSimpleGraph (SimpleGraph.circulantGraph (T i))
  let A : Graph (ZMod n) (Sym2 (ZMod n)) := Graph.ofSimpleGraph (SimpleGraph.circulantGraph S)
  let supp : Fin r → Finset (ZMod n) := fun i => colourSupport (F i) (f i) (a i)
  have hbound' : ∀ i : Fin r, (supp i).card *
      (∑ j ∈ (Finset.univ : Finset (Fin r)).filter (· < i), (supp j).card) <
      Fintype.card (ZMod n) := by
    intro i
    rw [ZMod.card]
    exact hbound i
  obtain ⟨x, hx⟩ := exists_translate_family_fin supp hbound'
  let g : Fin r → Sym2 (ZMod n) → ℕ × Bool := fun i e => f i (Sym2.map (· + -x i) e)
  have hlocal : ∀ i, LocalECDColoring (F i) (k i) (g i) := fun i =>
    localECDColoring_translate (F i) (circulant_translationInvariant (T i)) (k i) (f i) (hf i)
      (x i)
  have hsubE : ∀ (i : Fin r) (e : Sym2 (ZMod n)), e ∈ E(F i) → e ∈ E(A) := by
    intro i e he
    exact circulant_edge_of_adj_factor (hsub i) e he
  have hcoverE : ∀ e ∈ E(A), ∃ i, e ∈ E(F i) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨i, hi⟩ := hcover a b ((SimpleGraph.mem_edgeSet _).mp (show _ ∈ (SimpleGraph.circulantGraph S).edgeSet from he))
      exact ⟨i, show _ ∈ (SimpleGraph.circulantGraph (T i)).edgeSet from (SimpleGraph.mem_edgeSet _).mpr hi⟩
  have hdisjE : ∀ i j, i ≠ j → ∀ e, e ∈ E(F i) → e ∈ E(F j) → False := by
    intro i j hij e hi hj
    induction e using Sym2.ind with
    | _ a b =>
      exact hdisj i j a b hij
        ((SimpleGraph.mem_edgeSet _).mp (show _ ∈ (SimpleGraph.circulantGraph (T i)).edgeSet from hi))
        ((SimpleGraph.mem_edgeSet _).mp (show _ ∈ (SimpleGraph.circulantGraph (T j)).edgeSet from hj))
  have hinc : ∀ i, ∀ e ∈ E(F i), ∀ v, ((F i).Inc e v ↔ A.Inc e v) := by
    intro i e he v
    show (Graph.ofSimpleGraph (SimpleGraph.circulantGraph (T i))).Inc e v ↔
      (Graph.ofSimpleGraph (SimpleGraph.circulantGraph S)).Inc e v
    rw [Graph.ofSimpleGraph_inc, Graph.ofSimpleGraph_inc]
    exact ⟨fun h => ⟨hsubE i e he, h.2⟩, fun h => ⟨he, h.2⟩⟩
  have hsupp : ∀ i j, i ≠ j → ∀ v,
      (∃ e, (F i).Inc e v ∧ (g i e).1 = a i) → (∃ e, (F j).Inc e v ∧ (g j e).1 = a j) → False := by
    intro i j hij v hi hj
    have hi0 : v ∈ colourSupport (Graph.ofSimpleGraph (SimpleGraph.circulantGraph (T i)))
        (fun e => f i (Sym2.map (· + -x i) e)) (a i) := mem_colourSupport.mpr hi
    have hj0 : v ∈ colourSupport (Graph.ofSimpleGraph (SimpleGraph.circulantGraph (T j)))
        (fun e => f j (Sym2.map (· + -x j) e)) (a j) := mem_colourSupport.mpr hj
    rw [colourSupport_translate (circulant_translationInvariant (T i)) (f i) (a i) (x i)] at hi0
    rw [colourSupport_translate (circulant_translationInvariant (T j)) (f j) (a j) (x j)] at hj0
    exact Finset.disjoint_left.mp (hx i j hij) hi0 hj0
  exact hasKECD_rotation_merge (Set.toFinite _) F k a g hlocal ha hcoverE hdisjE hinc hsupp

end Circulant

end MECD.CirculantRotationMerging
