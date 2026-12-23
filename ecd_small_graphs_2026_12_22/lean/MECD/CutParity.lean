module

public import Cubic.Multigraph.Degree
public import MECD.Core
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Lattice

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Small edge-cut obstruction on loopless multigraphs (paper P13)

Paper statement (`prop:edge-cut-no-d-edge-colouring`): if `G` is `k`-regular, `F` is an
edge cut with `|F| < k`, and some component of `G - F` has odd order, then `G` is not
`k`-edge-colourable. The multigraph version is stated on the shared `Graph`: parallel edges
receive distinct colours, edges are actual edge identities, and the graph is loopless (the paper's
global convention).

The component hypothesis is used only through its closure property: no edge of `G - F` leaves `A`.
This is implied by `A` being the vertex set of a component of `G - F`, so the theorem holds in
that case and in the more general case.
-/

namespace MECD

open Graph

universe u v

variable {α : Type u} {β : Type v}

/-- Paper P13 on loopless multigraphs: a `k`-regular loopless multigraph with an odd closed
vertex set `A` whose boundary edges all lie in a set `F` of fewer than `k` edges is not
properly `k`-edge-colourable. -/
theorem not_properEdgeColouring_of_small_odd_cut {G : Graph α β} [G.Loopless] {k : ℕ}
    (hreg : ∀ x ∈ V(G), G.degree x = k) {F : Set β} (hF : F.Finite) (hsmall : F.ncard < k)
    {A : Set α} (hAV : A ⊆ V(G)) (hodd : Odd (Nat.card A))
    (hcut : ∀ x ∈ A, ∀ (y : α) (e : β), (G.deleteEdges F).IsLink e x y → y ∈ A) :
    ¬ ∃ c : β → Fin k, ProperEdgeColoring G c := by
  classical
  rintro ⟨c, hc⟩
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) hsmall
  have hA0 : Nat.card A ≠ 0 := by
    intro h
    rw [h] at hodd
    exact absurd hodd (by decide)
  have hAfin : A.Finite := Set.finite_coe_iff.mp (Nat.finite_of_card_ne_zero hA0)
  have hdegCard : ∀ x ∈ A, Nat.card {e : β // G.Inc e x} = k := by
    intro x hx
    rw [← Graph.degree_eq_incidence_card]
    exact hreg x (hAV hx)
  have hincFin : ∀ x ∈ A, {e : β | G.Inc e x}.Finite := by
    intro x hx
    have hfin : Finite {e : β // G.Inc e x} :=
      Nat.finite_of_card_ne_zero (by rw [hdegCard x hx]; omega)
    exact Set.finite_coe_iff.mp hfin
  -- colours of the set of edges at a vertex are onto `Fin k`
  have hcolourUnique : ∀ x ∈ A, ∀ i : Fin k, ∃ e : β, G.Inc e x ∧ c e = i ∧
      ∀ f : β, G.Inc f x → c f = i → f = e := by
    intro x hx i
    have hfin : Finite {e : β // G.Inc e x} :=
      Nat.finite_of_card_ne_zero (by rw [hdegCard x hx]; omega)
    have : Fintype {e : β // G.Inc e x} := Fintype.ofFinite _
    let φ : {e : β // G.Inc e x} → Fin k := fun e => c e.1
    have hφinj : Function.Injective φ := by
      intro e f hef
      by_contra hne
      exact hc x e.1 f.1 e.2 f.2 (fun h => hne (Subtype.ext h)) hef
    have hcard : Fintype.card {e : β // G.Inc e x} = Fintype.card (Fin k) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hdegCard x hx, Nat.card_fin]
    have hbij := (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφinj, hcard⟩
    obtain ⟨e, he⟩ := hbij.2 i
    refine ⟨e.1, e.2, he, fun f hf hfi => ?_⟩
    have := hφinj (show φ ⟨f, hf⟩ = φ e from by simp [φ, he, hfi])
    exact congrArg Subtype.val this
  -- the edges of colour `i` that meet `A`
  have hEi : ∀ i : Fin k, {e : β | c e = i ∧ ∃ x ∈ A, G.Inc e x}.Finite := by
    intro i
    refine Set.Finite.subset (Set.Finite.biUnion hAfin fun x hx => hincFin x hx) ?_
    rintro e ⟨_, x, hx, hinc⟩
    exact Set.mem_biUnion hx hinc
  -- each vertex of `A` meets exactly one edge of colour `i`
  have hone : ∀ i : Fin k, ∀ x ∈ A,
      ∑ e ∈ (hEi i).toFinset, (if G.Inc e x then 1 else 0 : ℕ) = 1 := by
    intro i x hx
    obtain ⟨e0, he0inc, he0c, huniq⟩ := hcolourUnique x hx i
    rw [Finset.sum_eq_single e0]
    · simp [he0inc]
    · intro e he hne
      have hmem := (Set.Finite.mem_toFinset _).mp he
      rw [ite_eq_right]
      intro hinc
      exact hne (huniq e hinc hmem.1)
    · intro h
      have hmem0 : e0 ∈ {e : β | c e = i ∧ ∃ x ∈ A, G.Inc e x} := ⟨he0c, x, hx, he0inc⟩
      exact absurd ((Set.Finite.mem_toFinset _).mpr hmem0) h
  -- a colour-`i` edge meeting `A` in both ends is counted twice; one not in `F` has two ends in `A`
  have heven : ∀ e : β, e ∉ F → (∃ x ∈ A, G.Inc e x) →
      Even (∑ x ∈ hAfin.toFinset, (if G.Inc e x then 1 else 0 : ℕ)) := by
    rintro e hnF ⟨x, hx, hinc⟩
    obtain ⟨y, hxy⟩ := hinc
    have hyA : y ∈ A := hcut x hx y e (by
      rw [Graph.deleteEdges_isLink]
      exact ⟨hxy, hnF⟩)
    have hxy' : x ≠ y := by
      intro h
      subst h
      exact Graph.not_isLoopAt G e x hxy
    have hfilt : hAfin.toFinset.filter (fun z => G.Inc e z) = {x, y} := by
      ext z
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨_, hz⟩
        rcases hz.eq_or_eq_of_isLink hxy with h | h
        · exact Or.inl h
        · exact Or.inr h
      · rintro (rfl | rfl)
        · exact ⟨hx, ⟨y, hxy⟩⟩
        · exact ⟨hyA, hxy.inc_right⟩
    rw [Finset.sum_boole, hfilt, Finset.card_pair hxy']
    exact ⟨1, rfl⟩
  -- each colour class has an edge in `F`
  have hall : ∀ i : Fin k, ∃ e ∈ F, c e = i := by
    intro i
    by_contra hno
    push Not at hno
    have hnF : ∀ e ∈ (hEi i).toFinset, e ∉ F := by
      intro e he hF'
      exact hno e hF' ((Set.Finite.mem_toFinset _).mp he).1
    -- double counting incidences between `A` and colour-`i` edges
    have hsum :
        ∑ x ∈ hAfin.toFinset, ∑ e ∈ (hEi i).toFinset, (if G.Inc e x then 1 else 0 : ℕ)
          = ∑ e ∈ (hEi i).toFinset, ∑ x ∈ hAfin.toFinset, (if G.Inc e x then 1 else 0 : ℕ) :=
      Finset.sum_comm
    rw [Finset.sum_congr rfl (fun x hx => hone i x ((Set.Finite.mem_toFinset _).mp hx))] at hsum
    have hsumEven : Even (∑ e ∈ (hEi i).toFinset,
        ∑ x ∈ hAfin.toFinset, (if G.Inc e x then 1 else 0 : ℕ)) := by
      refine Finset.sum_induction _ (fun n : ℕ => Even n) (fun a b ha hb => ha.add hb)
        (⟨0, rfl⟩ : Even (0 : ℕ)) ?_
      intro e he
      exact heven e (hnF e he) (by
        obtain ⟨_, x, hx, hinc⟩ := (Set.Finite.mem_toFinset _).mp he
        exact ⟨x, hx, hinc⟩)
    rw [← hsum] at hsumEven
    have hAcard : (∑ x ∈ hAfin.toFinset, (1 : ℕ)) = Nat.card A := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, Nat.card_coe_set_eq,
        Set.ncard_eq_toFinset_card A hAfin]
    rw [hAcard] at hsumEven
    exact (Nat.not_even_iff_odd.mpr hodd) hsumEven
  -- an injection `Fin k → F`
  choose f hfF hfc using hall
  have hinj : Function.Injective f := fun i j h => by
    rw [← hfc i, ← hfc j, h]
  have hsub : (Finset.univ.image f) ⊆ hF.toFinset := by
    intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact (Set.Finite.mem_toFinset _).mpr (hfF i)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hle
  rw [Set.ncard_eq_toFinset_card F hF] at hsmall
  omega

end MECD
