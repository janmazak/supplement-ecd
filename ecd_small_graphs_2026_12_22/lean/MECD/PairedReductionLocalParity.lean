module

public import MECD.PairedReductionForward

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Local parity lemma for the four-pole (P17, `prop:paired-reduction`)

For a local ecd colouring `f` of `G` (clauses 1 and 2 at every vertex), the four dangling
edges of a four-pole carry a pairing `{p, q}` with equal colours on both pairs.

Method. At each internal vertex `X i` the four hedges (the dangling edge and the three `K₄` edges) split into
two pairs of equal class with opposite bits (`local_four_matching`: the dangling edge pairs with one `K₄`
edge, and the other two `K₄` edges pair with each other). Using the bit parities as `ℕ` values
(`Bool.toNat`), the pairing conditions at the four vertices form a finite linear system, which is closed by
`omega` after the 81 combinations of pairing choices. Odd passages through the four-pole are exactly what the
bit system forces.
-/

namespace MECD

open Graph

universe u v

section Local

variable {α : Type u} {β : Type v} {G : Graph α β}

theorem bool_toNat_sum_one {a b : Bool} (h : a ≠ b) : a.toNat + b.toNat = 1 := by
  cases a <;> cases b <;> simp_all

theorem bool_toNat_le_one (a : Bool) : a.toNat ≤ 1 := by
  cases a <;> decide

/-- Three distinct incidences at one vertex of one class are impossible under clause 1. -/
theorem three_same_class_false {f : β → ℕ × Bool} {v : α} (hcl : ClausesAt G f v)
    {x y z : β} (hx : G.Inc x v) (hy : G.Inc y v) (hz : G.Inc z v)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (c1 : (f x).1 = (f y).1) (c2 : (f y).1 = (f z).1) : False := by
  have b1 := hcl.1 x y hx hy hxy c1
  have b2 := hcl.1 y z hy hz hyz c2
  have b3 := hcl.1 x z hx hz hxz (c1.trans c2)
  generalize (f x).2 = a at b1 b3
  generalize (f y).2 = b at b1 b2
  generalize (f z).2 = c at b2 b3
  revert a b c
  decide

/-- A partner of an incidence at a vertex with the same class has opposite bit, so the bit sums to one. -/
theorem sum_one_of_partner {f : β → ℕ × Bool} {v : α} (hcl : ClausesAt G f v)
    {x y : β} (hx : G.Inc x v) (hy : G.Inc y v) (hxy : x ≠ y) (c : (f x).1 = (f y).1) :
    (f x).2.toNat + (f y).2.toNat = 1 :=
  bool_toNat_sum_one (hcl.1 x y hx hy hxy c)

/-- Given that the slot `0` pairs with the slot `j`, the slots `k`, `l` pair with each other and avoid the
class of slot `0`. -/
theorem pair_option {f : β → ℕ × Bool} {v : α} (hcl : ClausesAt G f v) (e : Fin 4 → β)
    (hinj : Function.Injective e) (hinc : ∀ x, G.Inc x v ↔ ∃ a, x = e a)
    {j k l : Fin 4} (hj : j ≠ 0) (hk : k ≠ 0) (hl : l ≠ 0) (hkl : k ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (hpart : (f (e 0)).1 = (f (e j)).1) :
    (f (e k)).1 = (f (e l)).1 ∧ (f (e k)).2.toNat + (f (e l)).2.toNat = 1 ∧
      (f (e 0)).1 ≠ (f (e k)).1 ∧ (f (e 0)).1 ≠ (f (e l)).1 := by
  have h0 : G.Inc (e 0) v := (hinc _).mpr ⟨0, rfl⟩
  have hjv : G.Inc (e j) v := (hinc _).mpr ⟨j, rfl⟩
  have hkv : G.Inc (e k) v := (hinc _).mpr ⟨k, rfl⟩
  have hlv : G.Inc (e l) v := (hinc _).mpr ⟨l, rfl⟩
  have hne : ∀ a b : Fin 4, a ≠ b → e a ≠ e b := fun a b h he => h (hinj he)
  -- the partner of slot `k` lies in slot `0`, `j` or `l`
  obtain ⟨h, hh, hne', hc⟩ := hcl.2 (e k) hkv
  obtain ⟨b, rfl⟩ := (hinc h).mp hh
  have hbk : b ≠ k := by
    rintro rfl
    exact hne' rfl
  have hb : b = 0 ∨ b = j ∨ b = l := by
    rcases fin4_others 0 j k l b (Ne.symm hj) hkl (Ne.symm hk) (Ne.symm hl) hjk hjl with
      h4 | h4 | h4 | h4
    · exact Or.inl h4
    · exact Or.inr (Or.inl h4)
    · exact absurd h4 hbk
    · exact Or.inr (Or.inr h4)
  rcases hb with hb0 | hbj | hbl
  · rw [hb0] at hc
    exact (three_same_class_false hcl h0 hjv hkv (hne 0 j (Ne.symm hj)) (hne j k hjk)
      (hne 0 k (Ne.symm hk)) hpart (hpart.symm.trans hc)).elim
  · rw [hbj] at hc
    exact (three_same_class_false hcl h0 hjv hkv (hne 0 j (Ne.symm hj)) (hne j k hjk)
      (hne 0 k (Ne.symm hk)) hpart hc).elim
  · rw [hbl] at hc
    refine ⟨hc.symm, sum_one_of_partner hcl hkv hlv (hne k l hkl) hc.symm, ?_, ?_⟩
    · intro h'
      exact (three_same_class_false hcl h0 hjv hkv (hne 0 j (Ne.symm hj)) (hne j k hjk)
        (hne 0 k (Ne.symm hk)) hpart (hpart.symm.trans h')).elim
    · intro h'
      exact (three_same_class_false hcl h0 hjv hlv (hne 0 j (Ne.symm hj)) (hne j l hjl)
        (hne 0 l (Ne.symm hl)) hpart (hpart.symm.trans h')).elim

/-- The dangling slot `0` pairs with exactly one of the other three slots, and the remaining two pair. -/
theorem local_four_matching {f : β → ℕ × Bool} {v : α} (hcl : ClausesAt G f v) (e : Fin 4 → β)
    (hinj : Function.Injective e) (hinc : ∀ x, G.Inc x v ↔ ∃ a, x = e a) :
    ((f (e 0)).1 = (f (e 1)).1 ∧ (f (e 0)).2.toNat + (f (e 1)).2.toNat = 1 ∧
        (f (e 2)).1 = (f (e 3)).1 ∧ (f (e 2)).2.toNat + (f (e 3)).2.toNat = 1 ∧
        (f (e 0)).1 ≠ (f (e 2)).1 ∧ (f (e 0)).1 ≠ (f (e 3)).1) ∨
      ((f (e 0)).1 = (f (e 2)).1 ∧ (f (e 0)).2.toNat + (f (e 2)).2.toNat = 1 ∧
        (f (e 1)).1 = (f (e 3)).1 ∧ (f (e 1)).2.toNat + (f (e 3)).2.toNat = 1 ∧
        (f (e 0)).1 ≠ (f (e 1)).1 ∧ (f (e 0)).1 ≠ (f (e 3)).1) ∨
      ((f (e 0)).1 = (f (e 3)).1 ∧ (f (e 0)).2.toNat + (f (e 3)).2.toNat = 1 ∧
        (f (e 1)).1 = (f (e 2)).1 ∧ (f (e 1)).2.toNat + (f (e 2)).2.toNat = 1 ∧
        (f (e 0)).1 ≠ (f (e 1)).1 ∧ (f (e 0)).1 ≠ (f (e 2)).1) := by
  have h0 : G.Inc (e 0) v := (hinc _).mpr ⟨0, rfl⟩
  have hne : ∀ a b : Fin 4, a ≠ b → e a ≠ e b := fun a b h he => h (hinj he)
  obtain ⟨h, hh, hne', hc⟩ := hcl.2 (e 0) h0
  obtain ⟨a, rfl⟩ := (hinc h).mp hh
  have ha : a ≠ 0 := by
    rintro rfl
    exact hne' rfl
  have hA : ∀ a : Fin 4, a ≠ 0 → a = 1 ∨ a = 2 ∨ a = 3 := by decide
  have hcls : (f (e 0)).1 = (f (e a)).1 := hc.symm
  have hsum : (f (e 0)).2.toNat + (f (e a)).2.toNat = 1 :=
    sum_one_of_partner hcl h0 ((hinc _).mpr ⟨a, rfl⟩) (hne 0 a (Ne.symm ha)) hcls
  rcases hA a ha with rfl | rfl | rfl
  · obtain ⟨c1, c2, c3, c4⟩ := pair_option hcl e hinj hinc (j := 1) (k := 2) (l := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hcls
    exact Or.inl ⟨hcls, hsum, c1, c2, c3, c4⟩
  · obtain ⟨c1, c2, c3, c4⟩ := pair_option hcl e hinj hinc (j := 2) (k := 1) (l := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hcls
    exact Or.inr (Or.inl ⟨hcls, hsum, c1, c2, c3, c4⟩)
  · obtain ⟨c1, c2, c3, c4⟩ := pair_option hcl e hinj hinc (j := 3) (k := 1) (l := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hcls
    exact Or.inr (Or.inr ⟨hcls, hsum, c1, c2, c3, c4⟩)

/-- The four edges of the vertex `X i` listed as slots `0,1,2,3` (dangling edge first). -/
def slots4 {β : Type v} (x y z w : β) : Fin 4 → β :=
  fun a => if a = 0 then x else if a = 1 then y else if a = 2 then z else w

theorem slots4_zero {β : Type v} (x y z w : β) : slots4 x y z w 0 = x := rfl
theorem slots4_one {β : Type v} (x y z w : β) : slots4 x y z w 1 = y := rfl
theorem slots4_two {β : Type v} (x y z w : β) : slots4 x y z w 2 = z := rfl
theorem slots4_three {β : Type v} (x y z w : β) : slots4 x y z w 3 = w := rfl

theorem bool_eq_of_toNat_eq {a b : Bool} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp_all

end Local

section Four

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- The local parity lemma for the four-pole: the dangling edges carry a pairing with equal colours on
both pairs. This is the mathematical core of the reverse direction (paper: the two paths of a four-pole
restriction are odd). -/
theorem fourPole_local_pairing (D : FourPoleData G) {k : ℕ} {f : β → ℕ × Bool}
    (hf : LocalECDColoring G k f) :
    ∃ p q : Fin 4 × Fin 4, IsPairing p q ∧ f (D.d p.1) = f (D.d p.2) ∧ f (D.d q.1) = f (D.d q.2) := by
  have hv : ∀ i : Fin 4, ClausesAt G f (D.X i) := fun i =>
    ⟨fun e h he hh hne hc => hf.1 _ e h he hh hne hc, fun e he => hf.2.1 _ e he⟩
  have hinj0 : Function.Injective (slots4 (D.d 0) (D.k 0 1) (D.k 0 2) (D.k 0 3)) :=
    FourPoleData.inj_ite (D.d 0) (D.k 0 1) (D.k 0 2) (D.k 0 3)
      (D.d_ne_k 0 0 1 (by decide)) (D.d_ne_k 0 0 2 (by decide)) (D.d_ne_k 0 0 3 (by decide))
      (D.k_ne_pair (i := 0) (j := 1) (l := 0) (m := 2) (by decide) (by decide) (by decide) (by decide)) (D.k_ne_pair (i := 0) (j := 1) (l := 0) (m := 3) (by decide) (by decide) (by decide) (by decide)) (D.k_ne_pair (i := 0) (j := 2) (l := 0) (m := 3) (by decide) (by decide) (by decide) (by decide))
  have hinc0 : ∀ x, G.Inc x (D.X 0) ↔ ∃ a : Fin 4, x = slots4 (D.d 0) (D.k 0 1) (D.k 0 2) (D.k 0 3) a := by
    intro x
    refine ⟨fun hx => ?_, fun ⟨a, ha⟩ => ?_⟩
    · rcases D.inc_X_closure hx with rfl | ⟨j, hj, rfl⟩
      · exact ⟨0, by simp [slots4]⟩
      · fin_cases j
        · exact absurd rfl hj
        · exact ⟨1, by simp [slots4]⟩
        · exact ⟨2, by simp [slots4]⟩
        · exact ⟨3, by simp [slots4]⟩
    · subst ha
      fin_cases a
      · exact D.inc_d_X 0
      · exact (D.k_link 0 1 (by decide)).inc_left
      · exact (D.k_link 0 2 (by decide)).inc_left
      · exact (D.k_link 0 3 (by decide)).inc_left

  have hinj1 : Function.Injective (slots4 (D.d 1) (D.k 0 1) (D.k 1 2) (D.k 1 3)) :=
    FourPoleData.inj_ite (D.d 1) (D.k 0 1) (D.k 1 2) (D.k 1 3)
      (D.d_ne_k 1 0 1 (by decide)) (D.d_ne_k 1 1 2 (by decide)) (D.d_ne_k 1 1 3 (by decide))
      (D.k_ne_pair (i := 0) (j := 1) (l := 1) (m := 2) (by decide) (by decide) (by decide) (by decide)) (D.k_ne_pair (i := 0) (j := 1) (l := 1) (m := 3) (by decide) (by decide) (by decide) (by decide)) (D.k_ne_pair (i := 1) (j := 2) (l := 1) (m := 3) (by decide) (by decide) (by decide) (by decide))
  have hinc1 : ∀ x, G.Inc x (D.X 1) ↔ ∃ a : Fin 4, x = slots4 (D.d 1) (D.k 0 1) (D.k 1 2) (D.k 1 3) a := by
    intro x
    refine ⟨fun hx => ?_, fun ⟨a, ha⟩ => ?_⟩
    · rcases D.inc_X_closure hx with rfl | ⟨j, hj, rfl⟩
      · exact ⟨0, by simp [slots4]⟩
      · fin_cases j
        · exact ⟨1, (D.k_comm 1 0).trans (by simp [slots4])⟩
        · exact absurd rfl hj
        · exact ⟨2, by simp [slots4]⟩
        · exact ⟨3, by simp [slots4]⟩
    · subst ha
      fin_cases a
      · exact D.inc_d_X 1
      · exact (D.k_link 0 1 (by decide)).inc_right
      · exact (D.k_link 1 2 (by decide)).inc_left
      · exact (D.k_link 1 3 (by decide)).inc_left

  have hinj2 : Function.Injective (slots4 (D.d 2) (D.k 0 2) (D.k 1 2) (D.k 2 3)) :=
    FourPoleData.inj_ite (D.d 2) (D.k 0 2) (D.k 1 2) (D.k 2 3)
      (D.d_ne_k 2 0 2 (by decide)) (D.d_ne_k 2 1 2 (by decide)) (D.d_ne_k 2 2 3 (by decide))
      (D.k_ne_pair (i := 0) (j := 2) (l := 1) (m := 2) (by decide) (by decide) (by decide) (by decide)) (D.k_ne_pair (i := 0) (j := 2) (l := 2) (m := 3) (by decide) (by decide) (by decide) (by decide)) (D.k_ne_pair (i := 1) (j := 2) (l := 2) (m := 3) (by decide) (by decide) (by decide) (by decide))
  have hinc2 : ∀ x, G.Inc x (D.X 2) ↔ ∃ a : Fin 4, x = slots4 (D.d 2) (D.k 0 2) (D.k 1 2) (D.k 2 3) a := by
    intro x
    refine ⟨fun hx => ?_, fun ⟨a, ha⟩ => ?_⟩
    · rcases D.inc_X_closure hx with rfl | ⟨j, hj, rfl⟩
      · exact ⟨0, by simp [slots4]⟩
      · fin_cases j
        · exact ⟨1, (D.k_comm 2 0).trans (by simp [slots4])⟩
        · exact ⟨2, (D.k_comm 2 1).trans (by simp [slots4])⟩
        · exact absurd rfl hj
        · exact ⟨3, by simp [slots4]⟩
    · subst ha
      fin_cases a
      · exact D.inc_d_X 2
      · exact (D.k_link 0 2 (by decide)).inc_right
      · exact (D.k_link 1 2 (by decide)).inc_right
      · exact (D.k_link 2 3 (by decide)).inc_left

  have hinj3 : Function.Injective (slots4 (D.d 3) (D.k 0 3) (D.k 1 3) (D.k 2 3)) :=
    FourPoleData.inj_ite (D.d 3) (D.k 0 3) (D.k 1 3) (D.k 2 3)
      (D.d_ne_k 3 0 3 (by decide)) (D.d_ne_k 3 1 3 (by decide)) (D.d_ne_k 3 2 3 (by decide))
      (D.k_ne_pair (i := 0) (j := 3) (l := 1) (m := 3) (by decide) (by decide) (by decide) (by decide)) (D.k_ne_pair (i := 0) (j := 3) (l := 2) (m := 3) (by decide) (by decide) (by decide) (by decide)) (D.k_ne_pair (i := 1) (j := 3) (l := 2) (m := 3) (by decide) (by decide) (by decide) (by decide))
  have hinc3 : ∀ x, G.Inc x (D.X 3) ↔ ∃ a : Fin 4, x = slots4 (D.d 3) (D.k 0 3) (D.k 1 3) (D.k 2 3) a := by
    intro x
    refine ⟨fun hx => ?_, fun ⟨a, ha⟩ => ?_⟩
    · rcases D.inc_X_closure hx with rfl | ⟨j, hj, rfl⟩
      · exact ⟨0, by simp [slots4]⟩
      · fin_cases j
        · exact ⟨1, (D.k_comm 3 0).trans (by simp [slots4])⟩
        · exact ⟨2, (D.k_comm 3 1).trans (by simp [slots4])⟩
        · exact ⟨3, (D.k_comm 3 2).trans (by simp [slots4])⟩
        · exact absurd rfl hj
    · subst ha
      fin_cases a
      · exact D.inc_d_X 3
      · exact (D.k_link 0 3 (by decide)).inc_right
      · exact (D.k_link 1 3 (by decide)).inc_right
      · exact (D.k_link 2 3 (by decide)).inc_right

  have V0 := local_four_matching (hv 0) _ hinj0 hinc0
  have V1 := local_four_matching (hv 1) _ hinj1 hinc1
  have V2 := local_four_matching (hv 2) _ hinj2 hinc2
  have V3 := local_four_matching (hv 3) _ hinj3 hinc3
  rw [slots4_zero, slots4_one, slots4_two, slots4_three] at V0 V1 V2 V3
  have b0 := bool_toNat_le_one (f (D.d 0)).2
  have b1 := bool_toNat_le_one (f (D.d 1)).2
  have b2 := bool_toNat_le_one (f (D.d 2)).2
  have b3 := bool_toNat_le_one (f (D.d 3)).2
  have c01 := bool_toNat_le_one (f (D.k 0 1)).2
  have c02 := bool_toNat_le_one (f (D.k 0 2)).2
  have c03 := bool_toNat_le_one (f (D.k 0 3)).2
  have c12 := bool_toNat_le_one (f (D.k 1 2)).2
  have c13 := bool_toNat_le_one (f (D.k 1 3)).2
  have c23 := bool_toNat_le_one (f (D.k 2 3)).2
  have key : ((f (D.d 0)).1 = (f (D.d 1)).1 ∧ (f (D.d 0)).2.toNat = (f (D.d 1)).2.toNat ∧
        (f (D.d 2)).1 = (f (D.d 3)).1 ∧ (f (D.d 2)).2.toNat = (f (D.d 3)).2.toNat) ∨
      ((f (D.d 0)).1 = (f (D.d 2)).1 ∧ (f (D.d 0)).2.toNat = (f (D.d 2)).2.toNat ∧
        (f (D.d 1)).1 = (f (D.d 3)).1 ∧ (f (D.d 1)).2.toNat = (f (D.d 3)).2.toNat) ∨
      ((f (D.d 0)).1 = (f (D.d 3)).1 ∧ (f (D.d 0)).2.toNat = (f (D.d 3)).2.toNat ∧
        (f (D.d 1)).1 = (f (D.d 2)).1 ∧ (f (D.d 1)).2.toNat = (f (D.d 2)).2.toNat) := by
    rcases V0 with h0 | h0 | h0 <;> rcases V1 with h1 | h1 | h1 <;>
      rcases V2 with h2 | h2 | h2 <;> rcases V3 with h3 | h3 | h3 <;>
      first
        | exact Or.inl (by omega)
        | exact Or.inr (Or.inl (by omega))
        | exact Or.inr (Or.inr (by omega))
  rcases key with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
  · exact ⟨(0, 1), (2, 3), by unfold IsPairing; decide, Prod.ext a1 (bool_eq_of_toNat_eq a2),
      Prod.ext a3 (bool_eq_of_toNat_eq a4)⟩
  · exact ⟨(0, 2), (1, 3), by unfold IsPairing; decide, Prod.ext a1 (bool_eq_of_toNat_eq a2),
      Prod.ext a3 (bool_eq_of_toNat_eq a4)⟩
  · exact ⟨(0, 3), (1, 2), by unfold IsPairing; decide, Prod.ext a1 (bool_eq_of_toNat_eq a2),
      Prod.ext a3 (bool_eq_of_toNat_eq a4)⟩

end Four

end MECD
