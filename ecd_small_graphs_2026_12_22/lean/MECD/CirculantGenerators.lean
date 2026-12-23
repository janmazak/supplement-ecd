module

public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Common
public import Mathlib.Tactic.Abel

@[expose] public section

/-! Degree formula for native circulants with distinct positive integer generators. -/

namespace MECD

open SimpleGraph

def signedNatGenerator {I : Type*} {n : Nat} (g : I → Nat)
    (x : I × Bool) : ZMod n :=
  if x.2 then -(g x.1 : ZMod n) else (g x.1 : ZMod n)

private theorem natCast_injective_of_lt {n a b : Nat}
    (ha : a < n) (hb : b < n) (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
  exact hv

private theorem natCast_ne_zero_of_pos_of_lt {n a : Nat}
    (ha : 0 < a) (han : a < n) : (a : ZMod n) ≠ 0 := by
  intro h
  have hdvd : n ∣ a := (ZMod.natCast_eq_zero_iff a n).mp h
  have hle : n ≤ a := Nat.le_of_dvd (by omega) hdvd
  omega

/-- Integer generators and their negatives are pairwise distinct modulo `n`
when the positive generators are distinct and lie strictly below `n / 2`. -/
theorem signedNatGenerator_injective
    {I : Type*} {n : Nat} (g : I → Nat)
    (hinj : Function.Injective g) (hpos : ∀ i, 0 < g i)
    (hhalf : ∀ i, 2 * g i < n) :
    Function.Injective (signedNatGenerator (n := n) g) := by
  have hlt (i : I) : g i < n := by have := hhalf i; omega
  intro x y hxy
  rcases x with ⟨i, si⟩
  rcases y with ⟨j, sj⟩
  cases si <;> cases sj
  · have hcast : (g i : ZMod n) = (g j : ZMod n) := by
      simpa [signedNatGenerator] using hxy
    have hij : i = j := hinj (natCast_injective_of_lt (hlt i) (hlt j) hcast)
    subst j
    rfl
  · have hzero : (g i : ZMod n) + (g j : ZMod n) = 0 := by
      have h' : (g i : ZMod n) = -(g j : ZMod n) := by
        simpa [signedNatGenerator] using hxy
      rw [h']
      simp
    have hcast : ((g i + g j : Nat) : ZMod n) = 0 := by norm_cast at hzero ⊢
    have hdvd : n ∣ g i + g j := (ZMod.natCast_eq_zero_iff _ _).mp hcast
    have hpos' : 0 < g i + g j := by have := hpos i; have := hpos j; omega
    have hlt' : g i + g j < n := by have := hhalf i; have := hhalf j; omega
    have hle : n ≤ g i + g j := Nat.le_of_dvd hpos' hdvd
    omega
  · have hzero : (g j : ZMod n) + (g i : ZMod n) = 0 := by
      have h' : (g j : ZMod n) = -(g i : ZMod n) := by
        simpa [signedNatGenerator] using hxy.symm
      rw [h']
      simp
    have hcast : ((g j + g i : Nat) : ZMod n) = 0 := by norm_cast at hzero ⊢
    have hdvd : n ∣ g j + g i := (ZMod.natCast_eq_zero_iff _ _).mp hcast
    have hpos' : 0 < g j + g i := by have := hpos i; have := hpos j; omega
    have hlt' : g j + g i < n := by have := hhalf i; have := hhalf j; omega
    have hle : n ≤ g j + g i := Nat.le_of_dvd hpos' hdvd
    omega
  · have hcast : -(g i : ZMod n) = -(g j : ZMod n) := by
      simpa [signedNatGenerator] using hxy
    have hcast' : (g i : ZMod n) = (g j : ZMod n) := neg_injective hcast
    have hij : i = j := hinj (natCast_injective_of_lt (hlt i) (hlt j) hcast')
    subst j
    rfl

/-- Distinct positive generators below half the modulus give exactly two
neighbors per generator in the native undirected circulant graph. -/
theorem circulant_natCast_generator_degree
    {I : Type*} [Fintype I]
    {n : Nat} (g : I → Nat)
    (hinj : Function.Injective g)
    (hpos : ∀ i, 0 < g i)
    (hhalf : ∀ i, 2 * g i < n)
    [∀ v : ZMod n, Fintype ((SimpleGraph.circulantGraph
      (Set.range fun i : I => (g i : ZMod n))).neighborSet v)]
    (v : ZMod n) :
    (SimpleGraph.circulantGraph
      (Set.range fun i : I => (g i : ZMod n))).degree v = 2 * Fintype.card I := by
  classical
  let steps : Set (ZMod n) := Set.range fun i : I => (g i : ZMod n)
  let signed : I × Bool → ZMod n := signedNatGenerator g
  have hlt (i : I) : g i < n := by have := hhalf i; omega
  have hsigned_inj : Function.Injective signed :=
    signedNatGenerator_injective g hinj hpos hhalf
  have hsigned_ne (x : I × Bool) : signed x ≠ 0 := by
    rcases x with ⟨i, b⟩
    cases b
    · exact natCast_ne_zero_of_pos_of_lt (hpos i) (hlt i)
    · intro h
      apply natCast_ne_zero_of_pos_of_lt (hpos i) (hlt i)
      exact neg_eq_zero.mp (by simpa [signed, signedNatGenerator] using h)
  let neighbor : I × Bool → ZMod n := fun x => v + signed x
  have hneighbor_inj : Function.Injective neighbor := by
    intro x y hxy
    apply hsigned_inj
    exact add_left_cancel hxy
  have hneighbors :
      (SimpleGraph.circulantGraph steps).neighborSet v = Set.range neighbor := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.circulantGraph,
      SimpleGraph.fromRel_adj, steps, Set.mem_range]
    constructor
    · rintro ⟨hne, hrel⟩
      rcases hrel with hrel | hrel
      · obtain ⟨i, hi⟩ := hrel
        refine ⟨(i, true), ?_⟩
        dsimp [neighbor, signed, signedNatGenerator]
        calc
          v + -(g i : ZMod n) = v - (g i : ZMod n) := by abel
          _ = v - (v - w) := by rw [← hi]
          _ = w := by abel
      · obtain ⟨i, hi⟩ := hrel
        refine ⟨(i, false), ?_⟩
        dsimp [neighbor, signed, signedNatGenerator]
        calc
          v + (g i : ZMod n) = (g i : ZMod n) + v := by abel
          _ = (w - v) + v := by rw [← hi]
          _ = w := by abel
    · rintro ⟨⟨i, b⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · intro hv
        have hz : signed (i, b) = 0 := by
          have hv' := congrArg (fun x : ZMod n => x - v) hv
          simpa [neighbor] using hv'.symm
        exact (hsigned_ne (i, b) hz).elim
      · cases b <;> simp [neighbor, signed, signedNatGenerator]
  calc
    (SimpleGraph.circulantGraph steps).degree v =
        Fintype.card ((SimpleGraph.circulantGraph steps).neighborSet v) :=
      (SimpleGraph.card_neighborSet_eq_degree _ _).symm
    _ = Fintype.card (Set.range neighbor) :=
      Fintype.card_congr (Set.equivOfEq hneighbors)
    _ = Fintype.card (I × Bool) :=
      (Fintype.card_congr (Equiv.ofInjective neighbor hneighbor_inj)).symm
    _ = 2 * Fintype.card I := by simp [Fintype.card_prod, Nat.mul_comm]

end MECD
