module

public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Common
public import Mathlib.Tactic.Abel

@[expose] public section

/-! Exact neighbor and degree formulas for native two-step circulants. -/

namespace MECD

open SimpleGraph

/-- The two-generator circulant has exactly the four expected neighbors. -/
theorem twoStepCirculant_neighborSet (n : Nat)
    (a b : ZMod n) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (v : ZMod n) :
    (SimpleGraph.circulantGraph ({a, b} : Set (ZMod n))).neighborSet v =
      {v + a, v - a, v + b, v - b} := by
  classical
  let G := SimpleGraph.circulantGraph ({a, b} : Set (ZMod n))
  ext w
  simp only [SimpleGraph.mem_neighborSet, SimpleGraph.circulantGraph,
    SimpleGraph.fromRel_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hne, habs⟩
    rcases habs with (ha | hb) | (ha | hb)
    · right; left
      calc
        w = v - (v - w) := by abel
        _ = v - a := by rw [ha]
    · right; right; right
      calc
        w = v - (v - w) := by abel
        _ = v - b := by rw [hb]
    · left
      calc
        w = (w - v) + v := by abel
        _ = a + v := by rw [ha]
        _ = v + a := by abel
    · right; right; left
      calc
        w = (w - v) + v := by abel
        _ = b + v := by rw [hb]
        _ = v + b := by abel
  · rintro (h | h | h | h)
    · have hne : v ≠ w := by
        intro hvw
        apply ha0
        calc
          a = w - v := by rw [h, hvw]; simp
          _ = 0 := by simp [hvw]
      refine ⟨hne, Or.inr (Or.inl ?_)⟩
      rw [h]
      abel
    · have hne : v ≠ w := by
        intro hvw
        apply ha0
        calc
          a = v - w := by rw [h, hvw]; simp
          _ = 0 := by simp [hvw]
      refine ⟨hne, Or.inl (Or.inl ?_)⟩
      rw [h]
      abel
    · have hne : v ≠ w := by
        intro hvw
        apply hb0
        calc
          b = w - v := by rw [h, hvw]; simp
          _ = 0 := by simp [hvw]
      refine ⟨hne, Or.inr (Or.inr ?_)⟩
      rw [h]
      abel
    · have hne : v ≠ w := by
        intro hvw
        apply hb0
        calc
          b = v - w := by rw [h, hvw]; simp
          _ = 0 := by simp [hvw]
      refine ⟨hne, Or.inl (Or.inr ?_)⟩
      rw [h]
      abel

/-- The two-generator circulant is 4-regular when the four steps are distinct. -/
theorem twoStepCirculant_degree (n : Nat) [NeZero n]
    (a b : ZMod n) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hab : a ≠ b) (haneghb : a ≠ -b)
    (ha2 : a ≠ -a) (hb2 : b ≠ -b) (v : ZMod n) :
    (SimpleGraph.circulantGraph ({a, b} : Set (ZMod n))).degree v = 4 := by
  classical
  let G := SimpleGraph.circulantGraph ({a, b} : Set (ZMod n))
  let f : Fin 4 → ZMod n := fun i =>
    if i = 0 then v + a else if i = 1 then v - a else
      if i = 2 then v + b else v - b
  have hfinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f, sub_eq_add_neg]
    have hh := congrArg (fun x : ZMod n => -x) hij
    have h : a = -b := by simpa using hh
    exact (haneghb h).elim
  have hrange : ({v + a, v - a, v + b, v - b} : Set (ZMod n)) = Set.range f := by
    ext z
    constructor
    · rintro (h | h | h | h)
      · exact ⟨0, by simpa [f] using h.symm⟩
      · exact ⟨1, by simpa [f] using h.symm⟩
      · exact ⟨2, by simpa [f] using h.symm⟩
      · exact ⟨3, by simpa [f] using h.symm⟩
    · rintro ⟨i, hi⟩
      fin_cases i <;> simp [f] at hi ⊢ <;> tauto
  have hset : G.neighborSet v = Set.range f := by
    rw [twoStepCirculant_neighborSet n a b ha0 hb0 v]
    exact hrange
  calc
    G.degree v = Fintype.card (G.neighborSet v) :=
      (SimpleGraph.card_neighborSet_eq_degree G v).symm
    _ = Fintype.card (Set.range f) := Fintype.card_congr (Set.equivOfEq hset)
    _ = Fintype.card (Fin 4) :=
      (Fintype.card_congr (Equiv.ofInjective f hfinj)).symm
    _ = 4 := by simp

end MECD
