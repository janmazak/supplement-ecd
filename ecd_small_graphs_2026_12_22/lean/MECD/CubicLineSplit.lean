module

public import MECD.CubicLineMarks

@[expose] public section

/-! Splitting the factor trails in Lemma 21. At a double mark on the same
factor cycle we exchange the two continuations. Each of the two arc colours
present on a factor cycle is then a single orbit. -/

namespace MECD.CubicLine

open Equiv.Perm
open scoped Classical

variable {V : Type*} (R : Rot V)

/-- The transition at `v` is split when the two consecutive arcs have different colours. -/
def Rot.splitAt (κ : V → ZMod 2) (v : V) : Prop := κ v ≠ κ (R.σ.symm v)

theorem splitAt_partner {D : Finset V} {κ : V → ZMod 2}
    (ho : R.HasOneSplit D κ) (v : V) :
    R.splitAt κ v ↔ R.splitAt κ (R.p v) := by
  rw [Rot.splitAt, ho.1, Rot.splitAt, ho.1, R.p_p]
  exact ⟨fun h => ⟨h.2.1, h.1, h.2.2.symm⟩, fun h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩

/-- At each split, the successor follows the matching chord to the other marked end. -/
noncomputable def Rot.splitNext {D : Finset V} (κ : V → ZMod 2) (ho : R.HasOneSplit D κ) :
    Equiv.Perm V := by
  let t (v : V) := if R.splitAt κ v then R.p v else v
  have ht : Function.Involutive t := by
    intro v
    by_cases h : R.splitAt κ v
    · simp [t, h, (splitAt_partner R ho v).mp h, R.p_p]
    · simp [t, h]
  exact ht.toPerm t * R.σ

theorem splitNext_apply {D : Finset V} (κ : V → ZMod 2)
    (ho : R.HasOneSplit D κ) (v : V) :
    R.splitNext κ ho v = if R.splitAt κ (R.σ v) then R.p (R.σ v) else R.σ v := rfl

variable [DecidableEq V]

private theorem zmod2_eq_of_ne_of_ne (a b c : ZMod 2) (hab : a ≠ b) (hac : a ≠ c) : b = c := by
  revert a b c
  decide

private theorem splitNext_class {W D : Finset V} {κ : V → ZMod 2}
    (hM : R.Marks W D κ) (ho : R.HasOneSplit D κ) (v : V) :
    κ (R.splitNext κ ho v) = κ v := by
  rw [splitNext_apply]
  by_cases hs : R.splitAt κ (R.σ v)
  · simp only [hs]
    have hD := (ho.1 (R.σ v)).mp hs
    obtain ⟨hwD, hpwD, -⟩ := hD
    have hdiff := (hM.both (R.σ v) hwD hpwD).1
    have hs' : κ (R.σ v) ≠ κ v := by simpa [Rot.splitAt] using hs
    have heq : κ v = κ (R.p (R.σ v)) :=
      zmod2_eq_of_ne_of_ne (κ (R.σ v)) (κ v) (κ (R.p (R.σ v))) hs' hdiff
    exact heq.symm
  · have heq : κ (R.σ v) = κ v := by simpa [Rot.splitAt] using hs
    simp [hs, heq]

omit [DecidableEq V] in
private theorem splitNext_maps_cycle {D O : Finset V} {κ : V → ZMod 2}
    (ho : R.HasOneSplit D κ) (hO : R.σ.IsCycleOn (O : Set V)) :
    Set.MapsTo (R.splitNext κ ho) (O : Set V) (O : Set V) := by
  intro v hv
  rw [splitNext_apply]
  by_cases hs : R.splitAt κ (R.σ v)
  · simp only [hs]
    obtain ⟨-, -, hsc⟩ := (ho.1 (R.σ v)).mp hs
    have hσvO : R.σ v ∈ O := hO.1.mapsTo hv
    obtain ⟨n, hn⟩ := hsc
    rw [← hn]
    exact (hO.1.perm_zpow n).mapsTo hσvO
  · simp only [hs]
    exact hO.1.mapsTo hv

private theorem splitNext_maps_class {W D O : Finset V} {κ : V → ZMod 2} {c : ZMod 2}
    (hM : R.Marks W D κ) (ho : R.HasOneSplit D κ) (hO : R.σ.IsCycleOn (O : Set V)) :
    Set.MapsTo (R.splitNext κ ho) ((O.filter fun v => κ v = c) : Set V)
      ((O.filter fun v => κ v = c) : Set V) := by
  intro v hv
  rcases Finset.mem_filter.mp (Finset.mem_coe.mp hv) with ⟨hvO, hvc⟩
  apply Finset.mem_coe.mpr
  exact Finset.mem_filter.mpr ⟨splitNext_maps_cycle R ho hO hvO,
    (splitNext_class R hM ho v).trans hvc⟩

/-- An orbit either covers the original cycle or reaches a split. In the first
case the backward steps can all be taken on the original cycle. -/
private theorem orbit_or_split [Fintype V] {W D O : Finset V} {κ : V → ZMod 2}
    (hM : R.Marks W D κ) (ho : R.HasOneSplit D κ) (hO : R.σ.IsCycleOn (O : Set V))
    {c : ZMod 2} {x : V} (hx : x ∈ O.filter fun v => κ v = c) :
    let f := R.splitNext κ ho
    (∀ y ∈ O, f.SameCycle x y) ∨ ∃ a ∈ O, κ a = c ∧ f.SameCycle x a ∧ R.splitAt κ a := by
  let f := R.splitNext κ ho
  by_cases h : ∃ a, f.SameCycle x a ∧ R.splitAt κ a
  · obtain ⟨a, hxa, ha⟩ := h
    obtain ⟨i, hi⟩ := hxa.exists_nat_pow_eq
    have hmem : a ∈ O.filter (fun v => κ v = c) := by
      rw [← hi]
      exact (splitNext_maps_class R hM ho hO (c := c)).perm_pow i hx
    obtain ⟨haO, hac⟩ := Finset.mem_filter.mp hmem
    exact Or.inr ⟨a, haO, hac, hxa, ha⟩
  left
  intro y hy
  obtain ⟨n, -, hn⟩ := (isCycleOn_inv.mpr hO).exists_pow_eq (Finset.mem_filter.mp hx).1 hy
  rw [← hn]
  suffices ∀ i : ℕ, f.SameCycle x ((R.σ⁻¹ ^ i) x) from this n
  intro i
  induction i with
  | zero => simpa using (SameCycle.rfl : f.SameCycle x x)
  | succ i ih =>
    let v := (R.σ⁻¹ ^ i) x
    have hns : ¬ R.splitAt κ v := fun hv => h ⟨v, ih, hv⟩
    have hp : f (R.σ.symm v) = v := by
      rw [splitNext_apply, Equiv.apply_symm_apply, ite_eq_right hns]
    rw [pow_succ', mul_apply]
    change f.SameCycle x (R.σ.symm v)
    rwa [← sameCycle_apply_right, hp]

/-- On each factor cycle, the arcs of each nonempty colour form one cycle
after the split. Counting the detours gives even length, and no matching
edge is visited twice in the same piece. -/
theorem split_cycles [Fintype V] {W D : Finset V} {κ : V → ZMod 2}
    (hM : R.Marks W D κ) (ho : R.HasOneSplit D κ)
    (O : Finset V) (hO : R.σ.IsCycleOn (O : Set V)) (c : ZMod 2) :
    let S := O.filter (fun v => κ v = c)
    (R.splitNext κ ho).IsCycleOn (S : Set V) ∧
      Even (S.card + (S ∩ D).card) ∧
      ∀ v ∈ S, v ∈ D → R.p v ∈ D → R.p v ∉ S := by
  let S := O.filter (fun v => κ v = c)
  let f := R.splitNext κ ho
  have hmap := splitNext_maps_class R hM ho hO (c := c)
  have hbij := (S.finite_toSet.injOn_iff_bijOn_of_mapsTo hmap).mp f.injective.injOn
  refine ⟨⟨hbij, ?_⟩, hM.even S ?_, ?_⟩
  · intro x hx y hy
    rcases orbit_or_split R hM ho hO (c := c) hx with h | ⟨a, ha, hac, hxa, hsa⟩
    · exact h y (Finset.mem_filter.mp hy).1
    rcases orbit_or_split R hM ho hO (c := c) hy with h | ⟨b, hb, hbc, hyb, hsb⟩
    · exact (h x (Finset.mem_filter.mp hx).1).symm
    rcases ho.2 a b (hO.2 ha hb) hsa hsb with rfl | rfl
    · exact hxa.trans hyb.symm
    · obtain ⟨haD, hpD, -⟩ := (ho.1 a).mp hsa
      exact ((hM.both a haD hpD).1 (hac.trans hbc.symm)).elim
  · intro v heq
    have hv : R.σ.symm v ∈ O ↔ v ∈ O := (isCycleOn_inv.mpr hO).apply_mem_iff
    simp [S, hv, heq]
  · intro v hv hvD hpvD hpvS
    exact (hM.both v hvD hpvD).1
      ((Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hpvS).2.symm)

end MECD.CubicLine
