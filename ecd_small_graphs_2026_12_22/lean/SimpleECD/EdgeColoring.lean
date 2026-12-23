module

public import SimpleECD.GeometricColoring
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! Proper edge coloring consequences of a native even cycle decomposition. -/

namespace SimpleECD

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

def IsProperEdgeColoring {m : Nat}
    (f : SimpleGraph.EdgeLabeling G (Fin m)) : Prop :=
  ∀ v e e', v ∈ e.val → v ∈ e'.val → e ≠ e' → f e ≠ f e'

private def pairColorToFin {k : Nat} (x : Fin k × Bool) : Fin (2 * k) := by
  by_cases hb : x.2
  · exact ⟨2 * x.1.val + 1, by have hx := x.1.isLt; omega⟩
  · exact ⟨2 * x.1.val, by have hx := x.1.isLt; omega⟩

private theorem pairColorToFin_val {k : Nat} (x : Fin k × Bool) :
    (pairColorToFin x).val = 2 * x.1.val + if x.2 then 1 else 0 := by
  by_cases hb : x.2 <;> simp [pairColorToFin, hb]

private theorem pairColorToFin_injective {k : Nat} :
    Function.Injective (pairColorToFin (k := k)) := by
  intro x y hxy
  have hval := congrArg Fin.val hxy
  rw [pairColorToFin_val, pairColorToFin_val] at hval
  cases hx : x.2 <;> cases hy : y.2
  · simp [hx, hy] at hval ⊢
    apply Prod.ext
    · apply Fin.ext
      omega
    · exact hx.trans hy.symm
  · simp [hx, hy] at hval
    omega
  · simp [hx, hy] at hval
    omega
  · simp [hx, hy] at hval ⊢
    apply Prod.ext
    · apply Fin.ext
      omega
    · exact hx.trans hy.symm

theorem localECD_to_properEdgeColoring {k : Nat}
    (f : GraphEdge G → Fin k × Bool) (hlocal : LocalECDColoring G k f) :
    ∃ c : SimpleGraph.EdgeLabeling G (Fin (2 * k)), IsProperEdgeColoring c := by
  let c := fun e => pairColorToFin (f e)
  refine ⟨c, ?_⟩
  change ∀ v e e', v ∈ e.val → v ∈ e'.val → e ≠ e' → c e ≠ c e'
  intro v e e' hve hve' hne hcolor
  have hpair : f e = f e' := pairColorToFin_injective hcolor
  have hclass : (f e).1 = (f e').1 := congrArg Prod.fst hpair
  have hbit : (f e).2 = (f e').2 := congrArg Prod.snd hpair
  exact hlocal.1 v e e' hve hve' hne hclass hbit

theorem hasKECD_to_properEdgeColoring {k : Nat}
    [DecidableEq V] (h : HasKECD G k) :
    ∃ c : SimpleGraph.EdgeLabeling G (Fin (2 * k)), IsProperEdgeColoring c := by
  obtain ⟨f, hlocal⟩ := hasKECD_implies_exists_localECDColoring h
  exact localECD_to_properEdgeColoring f hlocal

def incidentColor {m : Nat} (f : SimpleGraph.EdgeLabeling G (Fin m))
    (v : V) (e : G.incidenceSet v) : Fin m := f ⟨e.val, e.property.1⟩

private theorem incidentColor_injective [DecidableEq V] {m : Nat}
    (f : SimpleGraph.EdgeLabeling G (Fin m)) (hproper : IsProperEdgeColoring f)
    (v : V) : Function.Injective (incidentColor f v) := by
  intro e e' hcolor
  apply Subtype.ext
  by_contra hne
  have hEdgeNe : (⟨e.val, e.property.1⟩ : GraphEdge G) ≠ ⟨e'.val, e'.property.1⟩ := by
    intro heq
    apply hne
    exact congrArg (fun a : GraphEdge G => a.val) heq
  exact hproper v _ _ e.property.2 e'.property.2 hEdgeNe hcolor

theorem incidentColor_bijective [Fintype V] [DecidableEq V]
    [∀ v : V, Fintype (G.neighborSet v)] {m : Nat}
    (f : SimpleGraph.EdgeLabeling G (Fin m)) (hproper : IsProperEdgeColoring f)
    (v : V) (hdegree : G.degree v = m) : Function.Bijective (incidentColor f v) := by
  let e : G.incidenceSet v ≃ Fin m := Fintype.equivOfCardEq (by
    rw [G.card_incidenceSet_eq_degree, hdegree, Fintype.card_fin])
  exact ⟨incidentColor_injective f hproper v,
    (Finite.injective_iff_surjective_of_equiv e).mp (incidentColor_injective f hproper v)⟩

private theorem incidentColor_surjective [Fintype V] [DecidableEq V]
    [∀ v : V, Fintype (G.neighborSet v)]
    {k : Nat} (f : SimpleGraph.EdgeLabeling G (Fin (2 * k)))
    (hproper : IsProperEdgeColoring f) (hregular : ∀ v, G.degree v = 2 * k)
    (v : V) : Function.Surjective (incidentColor f v) := by
  exact (incidentColor_bijective f hproper v (hregular v)).2

private def pairedColor {k : Nat} (c : Fin (2 * k)) : Fin (2 * k) :=
  if heven : c.val % 2 = 0 then
    ⟨c.val + 1, by have hc := c.isLt; omega⟩
  else
    ⟨c.val - 1, by have hc := c.isLt; omega⟩

private theorem pairedColor_val {k : Nat} (c : Fin (2 * k)) :
    (pairedColor c).val = if c.val % 2 = 0 then c.val + 1 else c.val - 1 := by
  by_cases h : c.val % 2 = 0 <;> simp [pairedColor, h]

private theorem pairedColor_ne {k : Nat} (c : Fin (2 * k)) : pairedColor c ≠ c := by
  intro h
  have hv := congrArg Fin.val h
  rw [pairedColor_val] at hv
  by_cases hc : c.val % 2 = 0
  · simp [hc] at hv
  · simp [hc] at hv
    omega

private theorem pairedColor_sameClass {k : Nat} (c : Fin (2 * k)) :
    (pairedColor c).val / 2 = c.val / 2 := by
  rw [pairedColor_val]
  by_cases hc : c.val % 2 = 0 <;> simp [hc] <;> omega

private theorem pairedColor_oppositeParity {k : Nat} (c : Fin (2 * k)) :
    decide ((pairedColor c).val % 2 = 0) ≠ decide (c.val % 2 = 0) := by
  rw [pairedColor_val]
  by_cases hc : c.val % 2 = 0 <;> simp [hc] <;> omega

theorem properEdgeColoring_to_localECDColoring [Fintype V] [DecidableEq V]
    [∀ v : V, Fintype (G.neighborSet v)]
    {k : Nat} (f : SimpleGraph.EdgeLabeling G (Fin (2 * k)))
    (hproper : IsProperEdgeColoring f) (hregular : ∀ v, G.degree v = 2 * k) :
    LocalECDColoring G k (fun e =>
      (⟨⟨(f e).val / 2, by omega⟩, decide ((f e).val % 2 = 0)⟩ : Fin k × Bool)) := by
  classical
  constructor
  · intro v e e' hve hve' hne hclass hbit
    have hcolors : f e ≠ f e' := hproper v e e' hve hve' hne
    have hquot : (f e).val / 2 = (f e').val / 2 := by
      change (⟨(f e).val / 2, by omega⟩ : Fin k) =
        (⟨(f e').val / 2, by omega⟩ : Fin k) at hclass
      have hq := congrArg Fin.val hclass
      simpa using hq
    have hvalue : (f e).val = (f e').val := by
      by_cases hleft : (f e).val % 2 = 0 <;>
        by_cases hright : (f e').val % 2 = 0
      · omega
      · simp [hleft, hright] at hbit
      · simp [hleft, hright] at hbit
      · omega
    exact hcolors (Fin.ext hvalue)
  · intro v e hve
    let c := f e
    let c' := pairedColor c
    obtain ⟨x, hx⟩ := incidentColor_surjective f hproper hregular v c'
    let e' : GraphEdge G := ⟨x.val, x.property.1⟩
    have hincident : v ∈ e'.val := x.property.2
    have hcolor : f e' = c' := by simpa [e', c', incidentColor] using hx
    refine ⟨e', hincident, ?_, ?_⟩
    · intro heq
      have hceq : c' = c := by
        calc
          c' = f e' := hcolor.symm
          _ = f e := congrArg f heq
          _ = c := rfl
      exact pairedColor_ne c hceq
    · change (⟨(f e').val / 2, by omega⟩ : Fin k) =
        (⟨(f e).val / 2, by omega⟩ : Fin k)
      apply Fin.ext
      have hcolorVal := congrArg Fin.val hcolor
      calc
        (f e').val / 2 = c'.val / 2 := by rw [hcolorVal]
        _ = c.val / 2 := pairedColor_sameClass c
        _ = (f e).val / 2 := rfl

end SimpleECD
