module

public import MECD.CubicLineForests
public import MECD.CubicLineDuality

@[expose] public section

/-! Choosing the arc colours (paper `lem:arc-colours`). -/

namespace MECD.CubicLine

variable {V : Type*} [Fintype V] [DecidableEq V] (R : Rot V)

open scoped symmDiff

/-- The arcs can be coloured so that the colour changes exactly at the vertices in W. -/
theorem exists_isArcColouring {W : Finset V} (h : ∀ S, R.Inv S → Even (S ∩ W).card) :
    ∃ c, R.IsArcColouring W c := by
  obtain ⟨c, hc⟩ := exists_solution (I := V) (X := V) (fun i => i) R.σ.symm
    (fun v => if v ∈ W then 1 else 0) (by
      intro S hS
      have hf1 : ∀ x, (S.filter fun i => i = x).card = if x ∈ S then 1 else 0 := by
        intro x
        by_cases hx : x ∈ S
        · simp [Finset.filter_eq', hx]
        · simp [Finset.filter_eq', hx]
      have hf2 : ∀ x, (S.filter fun i => R.σ.symm i = x).card =
          if R.σ x ∈ S then 1 else 0 := by
        intro x
        have e : S.filter (fun i => R.σ.symm i = x) = S.filter (fun i => i = R.σ x) :=
          Finset.filter_congr (fun i _ => Equiv.symm_apply_eq R.σ)
        rw [e]
        exact hf1 (R.σ x)
      have hinv : R.Inv S := by
        intro x
        have hx := hS x
        rw [hf1 x, hf2 x] at hx
        by_cases h1 : x ∈ S <;> by_cases h2 : R.σ x ∈ S <;> simp [h1, h2] at hx ⊢
      show ∑ i ∈ S, (if i ∈ W then (1 : ZMod 2) else 0) = 0
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter]
      exact ZMod.natCast_eq_zero_iff_even.mpr (h S hinv))
  exact ⟨c, fun v => hc v⟩

private def ind (T : Finset V) (v : V) : ZMod 2 := if v ∈ T then 1 else 0

private lemma twice (a : ZMod 2) : a + a = 0 := by revert a; decide

variable {X Y D : Finset V}

/-- The x column of the table. First propagate the changes around each cycle,
then flip entire cycles to agree across the forest X. Interchange X,Y for y.
We allow even a mark on a matching end by counting it on the outgoing arc. -/
private theorem choose_sign (hx : R.RainbowClass X) (hy : R.RainbowClass Y)
    (hf : R.ContractedForest X) (hd : ∀ S, R.Inv S → Even ((S ∩ D).card + S.card)) :
    ∃ x : V → ZMod 2, (∀ v, x v + x (R.σ.symm v) = ind D v + ind Y v) ∧
      ∀ v ∈ X, x (R.σ.symm v) = x (R.σ.symm (R.p v)) := by
  have he (S : Finset V) (hs : R.Inv S) : Even (S ∩ (D ∆ Y)).card := by
    have e := sum_symmDiff_mod_two D Y (ind S)
    unfold ind at e
    simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_comm _ S] at e
    rw [← ZMod.natCast_eq_zero_iff_even, e, ← Nat.cast_add, ZMod.natCast_eq_zero_iff_even,
      Nat.even_add]
    exact (Nat.even_add.mp (hd S hs)).trans (Nat.even_add.mp (hy.parity S hs)).symm
  obtain ⟨a, ha⟩ := exists_isArcColouring R he
  obtain ⟨f, hconst, hagree⟩ := forest_flips R hx hf (fun v => a (R.σ.symm v))
  refine ⟨fun v => a v + f v, fun v => ?_, fun v hv => ?_⟩
  · dsimp only
    rw [add_add_add_comm, hconst v, twice, add_zero, ha v]
    by_cases h : v ∈ D <;> by_cases k : v ∈ Y <;> simp [Finset.mem_symmDiff, ind, h, k, twice]
  · dsimp only
    rw [← hconst v, ← hconst (R.p v)]
    exact hagree v hv

omit [Fintype V] in
/-- Two arcs at each end have different colours. Pairing equal colours also
pairs their labels, so the weighted sums at the two ends are identical. -/
private theorem pair_labels {W : Finset V} {c l : V → ZMod 2}
    (hc : R.IsArcColouring W c) (hl : R.IsLabelling W c l) (v : V)
    (hv : v ∈ W) (hp : R.p v ∈ W) (s : ZMod 2 → ZMod 2) :
    s (c v) * l v + s (c (R.σ.symm v)) * l (R.σ.symm v) =
    s (c (R.p v)) * l (R.p v) + s (c (R.σ.symm (R.p v))) * l (R.σ.symm (R.p v)) := by
  have ha := hc v
  have hb := hc (R.p v)
  rw [ite_eq_left hv] at ha
  rw [ite_eq_left hp] at hb
  have pair (a b d e : ZMod 2) (h : a + b = 1) (k : d + e = 1) :
      a = d ∧ b = e ∨ a = e ∧ b = d := by revert a b d e; decide
  have eq := hl.2 v hv
  rcases pair _ _ _ _ ha hb with ⟨h, k⟩ | ⟨h, k⟩
  · rw [eq _ (.inl rfl) _ (.inl rfl) h, eq _ (.inr rfl) _ (.inr rfl) k, h, k]
  · rw [eq _ (.inl rfl) _ (.inr rfl) h, eq _ (.inr rfl) _ (.inl rfl) k, h, k, add_comm]

/-- Paper lem:arc-colours. The bit x+y gives the arc colour. Sum sign changes
against any labelling constant along the tours, in particular the indicator
of a single tour. Each matching edge cancels in pairs, leaving just the marks. -/
theorem exists_arcColours (h : R.Rainbow X Y) (hm : R.MinimalUnion X Y)
    (hD : ∀ S, R.Inv S → Even ((S ∩ D).card + S.card)) :
    ∃ c, R.IsArcColouring (X ∪ Y) c ∧
      ∀ l, R.IsLabelling (X ∪ Y) c l → ∑ v ∈ D, l v = 0 := by
  obtain ⟨fx, fy⟩ := matching_forests R h hm
  obtain ⟨x, hx, ex⟩ := choose_sign R h.left h.right fx hD
  obtain ⟨y, hy, ey⟩ := choose_sign R h.right h.left fy hD
  let c (v : V) := x v + y v
  have hc : R.IsArcColouring (X ∪ Y) c := by
    intro v
    unfold c
    rw [add_add_add_comm, hx v, hy v, add_add_add_comm, twice, zero_add]
    by_cases hv : v ∈ X
    · simp [ind, hv, Finset.disjoint_left.mp h.disj hv]
    · simp [ind, hv]
  refine ⟨c, hc, fun l hl => ?_⟩
  -- On X, x determines the sign on both arcs. On Y, use y and the arc colour.
  let sign (v : V) (b : ZMod 2) := if v ∈ Y then y (R.σ.symm v) + b else x (R.σ.symm v)
  have incoming (v : V) : sign v (c (R.σ.symm v)) = x (R.σ.symm v) := by
    unfold sign c
    split
    · rw [add_left_comm, twice, add_zero]
    · rfl
  have outgoing (v : V) : sign v (c v) = x v + ind D v := by
    by_cases hv : v ∈ Y
    · have hnot := Finset.disjoint_right.mp h.disj hv
      have e := hy v
      simp only [ind, hnot, ite_false, add_zero] at e
      simp only [sign, hv, ite_true, c, add_left_comm (y (R.σ.symm v)) (x v), ind]
      rw [add_comm (y (R.σ.symm v)), e]
    · have e := hx v
      rw [show ind Y v = 0 by simp [ind, hv], add_zero] at e
      simp only [sign, hv, ite_false, ← e, ← add_assoc, twice, zero_add]
  let t (v : V) := sign v (c v) * l v + sign v (c (R.σ.symm v)) * l (R.σ.symm v)
  have total : ∑ v, t v = 0 := by
    refine Finset.sum_involution (fun v _ => R.p v) ?_ (fun v _ _ => R.p_ne v)
      (fun _ _ => Finset.mem_univ _) (fun v _ => R.p_p v)
    intro v _
    have same (u : V) (hu : u ∉ X ∪ Y) : t u = 0 := by
      have e := hc u
      rw [ite_eq_right hu] at e
      have e' : c u = c (R.σ.symm u) := add_right_cancel (e.trans (twice _).symm)
      unfold t
      rw [e', hl.1 u hu, twice]
    by_cases hv : v ∈ X ∪ Y
    · have eq : sign v = sign (R.p v) := by
        funext b
        rcases Finset.mem_union.mp hv with h1 | h2
        · simp only [sign, Finset.disjoint_left.mp h.disj h1,
            Finset.disjoint_left.mp h.disj (h.left.closed _ h1), ite_false, ex v h1]
        · simp only [sign, h2, h.right.closed v h2, ite_true, ey v h2]
      have ht : t v = t (R.p v) := by
        unfold t
        rw [eq]
        exact pair_labels R hc hl v hv (h.closed v hv) _
      rw [ht, twice]
    · have hp : R.p v ∉ X ∪ Y := fun hh => hv (by simpa only [R.p_p] using h.closed _ hh)
      rw [same v hv, same _ hp, zero_add]
  -- Each arc contributes twice. The single remaining terms count marked visits.
  have e : ∑ v, x (R.σ.symm v) * l (R.σ.symm v) = ∑ v, x v * l v :=
    Equiv.sum_comp R.σ.symm (fun i => x i * l i)
  have m : ∑ v, ind D v * l v = ∑ v ∈ D, l v := by
    simp [ind, ite_mul, Finset.sum_ite_mem]
  simp only [t, incoming, outgoing, add_mul, Finset.sum_add_distrib, e, m] at total
  rwa [add_right_comm, twice, zero_add] at total

end MECD.CubicLine
