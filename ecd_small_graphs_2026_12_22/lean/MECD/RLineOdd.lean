module

public import MECD.RLineTours
public import MECD.RLineCount
public import MECD.RLineDetours
public import MECD.RLineCorrection
public import MECD.RLineTourColouring

@[expose] public section

/-! Graphs with a flow and degrees congruent to 3 modulo 4 (paper `prop:odd-colours-line`). -/

namespace MECD.RLine

variable {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] (A : DG V D)

omit [Fintype V] in
/-- Paper `lem:tours-at-vertex`. For arbitrary Euler tours there is exactly
one tour of each type at each vertex. At a dart the incident transitions
are indexed by the two other labels. Each is paired with a distinct dart
at the same vertex, and the pairing is reciprocal. The two labels may
give parallel edges of the transition multigraph. -/
theorem tours_at_vertex {val : D → Fin 3} {τ : Fin 3 → D → D}
    (hF : A.Flow val) (hτ : TourPre A val τ) :
    (∀ v i, ∃! C, ∃ d, A.at' d = v ∧ val d ≠ i ∧ C = A.clo val τ i d) ∧
    (∀ d, (Finset.univ.filter fun i => val d ≠ i).card = 2 ∧
      ∀ i, val d ≠ i → A.at' (τ i d) = A.at' d ∧ val (τ i d) ≠ i ∧
        τ i d ≠ d ∧ τ i (τ i d) = d) := by
  obtain ⟨hat, hval, hne, hinv, heuler⟩ := hτ
  constructor
  · intro v i
    obtain ⟨d, hd, hi⟩ := A.exists_dart val hF v i
    refine ⟨A.clo val τ i d, ⟨d, hd, hi, rfl⟩, ?_⟩
    rintro _ ⟨e, he, hj, rfl⟩
    -- The same closed sets contain either dart, hence their closures agree.
    ext x
    simp only [DG.clo, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h S hS hmem => h S hS ((heuler i S hS d e (hd.trans he.symm) hi hj).mp hmem),
      fun h S hS hmem => h S hS ((heuler i S hS d e (hd.trans he.symm) hi hj).mpr hmem)⟩
  · intro d
    have two : ∀ a : Fin 3, (Finset.univ.filter fun i => a ≠ i).card = 2 := by decide
    exact ⟨two (val d), fun i hi => ⟨hat i d hi, hval i d hi, hne i d hi, hinv i d hi⟩⟩

theorem exists_isPartial_odd {val : D → Fin 3} (hF : A.Flow val) {Δ : ℕ} (hΔ : 7 ≤ Δ)
    (h7 : ∀ v, 7 ≤ A.deg v) (h4 : ∀ v, A.deg v % 4 = 3) (hdeg : ∀ v, A.deg v ≤ Δ) :
    ∃ f, A.IsPartial (fun _ => True) (4 * Δ - 9) f := by
  classical
  obtain ⟨τ, hτ⟩ := exists_tours A hF
  obtain ⟨ord, ho⟩ := exists_isOrder A
  obtain ⟨det, hc⟩ := exists_correction A hF hτ ho
  obtain ⟨x, z, cyc, hD, hL, h6⟩ := exists_detours A hF hτ h7 h4 hc.card
  obtain ⟨κ, hκ⟩ := exists_tourClasses A hF hτ ho hc fun v i hi => ⟨hD.z_at v i hi, hD.z_val v i hi⟩
  obtain ⟨f, hf⟩ := exists_isPartial_tours A hF hτ hc hD hκ
  obtain ⟨g, hg⟩ := exists_isPartial_local A hL hΔ hdeg h6 (Detours.two_used A hτ hD)
  obtain ⟨h, hh⟩ := IsPartial.combine A hf hg fun q hq hq' => hq' hq
  refine ⟨h, ⟨fun q hq _ => ?_, fun d q q' h1 h2 _ _ => ?_, fun d q h1 _ => ?_⟩⟩
  · have := hh.lt q hq (em _); omega
  · exact hh.sep d q q' h1 h2 (em _) (em _)
  · obtain ⟨q', a, _, b⟩ := hh.part d q h1 (em _)
    exact ⟨q', a, trivial, b⟩

end MECD.RLine
