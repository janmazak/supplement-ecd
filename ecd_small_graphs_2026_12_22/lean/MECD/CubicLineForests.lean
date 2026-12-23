module

public import MECD.CubicLineDefs
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-! The two forests of matching edges and propagation of a sign from each root. -/

namespace MECD.CubicLine

open scoped symmDiff

variable {V : Type*} [DecidableEq V] (R : Rot V) {X Y : Finset V}

variable {R} in
theorem Rot.Rainbow.closed (h : R.Rainbow X Y) : ∀ v ∈ X ∪ Y, R.p v ∈ X ∪ Y := by
  intro v hv
  exact Finset.mem_union.mpr ((Finset.mem_union.mp hv).imp (h.left.closed v) (h.right.closed v))

variable {R} in
theorem Rot.Rainbow.even_ends (h : R.Rainbow X Y) (S : Finset V) (hs : R.Inv S) :
    Even (S ∩ (X ∪ Y)).card := by
  rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint
    (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right h.disj), Nat.even_add]
  exact (Nat.even_add.mp (h.left.parity S hs)).trans (Nat.even_add.mp (h.right.parity S hs)).symm

/-- Move an even subgraph of X to the third class. The parity at each contracted
vertex is unchanged, so minimality forces the moved set to be empty. -/
private theorem left_forest (h : R.Rainbow X Y) (hm : R.MinimalUnion X Y) :
    R.ContractedForest X := by
  intro T ht hp he
  have hx : R.RainbowClass (X \ T) := by
    constructor
    · intro v hv
      obtain ⟨hvx, hvt⟩ := Finset.mem_sdiff.mp hv
      exact Finset.mem_sdiff.mpr ⟨h.left.closed _ hvx, fun hvp =>
        hvt (by simpa only [R.p_p] using hp _ hvp)⟩
    · intro S hs
      have ha := Nat.even_iff.mp (h.left.parity S hs)
      have hb := Nat.even_iff.mp (he S hs)
      have hc : S ∩ (X \ T) = (S ∩ X) \ (S ∩ T) := by ext; simp; tauto
      rw [hc, Finset.card_sdiff_of_subset (Finset.inter_subset_inter (by rfl) ht), Nat.even_iff]
      have hd : (S ∩ T).card ≤ (S ∩ X).card :=
        Finset.card_le_card (Finset.inter_subset_inter (by rfl) ht)
      omega
  have hu := hm (X \ T) Y ⟨hx, h.right, h.disj.mono_left Finset.sdiff_subset⟩
    (Finset.union_subset_union Finset.sdiff_subset (by rfl))
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  have hv' : v ∈ (X \ T) ∪ Y := hu.symm ▸ Finset.mem_union_left _ (ht hv)
  exact (Finset.mem_union.mp hv').elim (fun ha => (Finset.mem_sdiff.mp ha).2 hv)
    (Finset.disjoint_left.mp h.disj (ht hv))

/-- Paper lem:matching-forests. After contraction each class separately is a forest. -/
theorem matching_forests (h : R.Rainbow X Y) (hm : R.MinimalUnion X Y) :
    R.ContractedForest X ∧ R.ContractedForest Y := by
  refine ⟨left_forest R h hm, left_forest R ⟨h.right, h.left, h.disj.symm⟩ ?_⟩
  intro A B hab hsub
  rw [Finset.union_comm Y X] at hsub ⊢
  exact hm A B hab hsub

private lemma twice (a : ZMod 2) : a + a = 0 := by revert a; decide

variable [Fintype V]

/-- Summing over the symmetric difference adds the two sums modulo two. -/
lemma sum_symmDiff_mod_two (A B : Finset V) (f : V → ZMod 2) :
    ∑ i ∈ A ∆ B, f i = (∑ i ∈ A, f i) + ∑ i ∈ B, f i := by
  have hu (T : Finset V) : ∑ i ∈ T, f i = ∑ i, if i ∈ T then f i else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hu (A ∆ B), hu A, hu B, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases ha : v ∈ A <;> by_cases hb : v ∈ B <;> simp [Finset.mem_symmDiff, ha, hb, twice]

private def bit (S : Finset V) (v : V) : ZMod 2 := if v ∈ S then 1 else 0

/-- A path in the contracted forest, specified by its boundary. Its edges are given
by their ends T. Testing a union of cycles counts one end for each edge leaving it. -/
private def PathEnds (X : Finset V) (u v : V) (T : Finset V) : Prop :=
  T ⊆ X ∧ (∀ w ∈ T, R.p w ∈ T) ∧
    ∀ S, R.Inv S → ∑ w ∈ T, bit S w = bit S u + bit S v

private lemma join_paths {u v w : V} {A B : Finset V}
    (ha : PathEnds R X u v A) (hb : PathEnds R X v w B) :
    PathEnds R X u w (A ∆ B) := by
  refine ⟨Finset.symmDiff_subset_union.trans (Finset.union_subset ha.1 hb.1), ?_, ?_⟩
  · intro i hi
    rw [Finset.mem_symmDiff] at hi ⊢
    rcases hi with ⟨ha', hb'⟩ | ⟨hb', ha'⟩
    · exact Or.inl ⟨ha.2.1 i ha', fun h => hb' (by simpa only [R.p_p] using hb.2.1 _ h)⟩
    · exact Or.inr ⟨hb.2.1 i hb', fun h => ha' (by simpa only [R.p_p] using ha.2.1 _ h)⟩
  · intro S hs
    rw [sum_symmDiff_mod_two, ha.2.2 S hs, hb.2.2 S hs, ← add_assoc, add_assoc (bit S u) (bit S v) (bit S v),
      twice, add_zero]

omit [Fintype V] in
private lemma reverse_path {u v : V} {A : Finset V} (ha : PathEnds R X u v A) :
    PathEnds R X v u A :=
  ⟨ha.1, ha.2.1, fun S hs => (ha.2.2 S hs).trans (add_comm _ _)⟩

/-- Two paths with the same ends differ by an even subgraph. -/
private lemma unique_path (hf : R.ContractedForest X) {u v : V} {A B : Finset V}
    (ha : PathEnds R X u v A) (hb : PathEnds R X u v B) : A = B := by
  have h := join_paths R ha (reverse_path R hb)
  refine Finset.symmDiff_eq_empty.mp (hf _ h.1 h.2.1 fun S hs => ?_)
  have he := h.2.2 S hs
  rw [twice] at he
  unfold bit at he
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_comm] at he
  exact ZMod.natCast_eq_zero_iff_even.mp he

/-- Root each component and accumulate discrepancies along its unique paths.
The resulting flip is constant on each cycle, and fixes the sign on every X-edge. -/
theorem forest_flips (hx : R.RainbowClass X) (hf : R.ContractedForest X) (x : V → ZMod 2) :
    ∃ f : V → ZMod 2, (∀ v, f v = f (R.σ.symm v)) ∧
      ∀ v ∈ X, x v + f v = x (R.p v) + f (R.p v) := by
  classical
  let comp : Setoid V := {
    r := fun u v => ∃ T, PathEnds R X u v T
    iseqv := {
      refl := fun v => ⟨∅, Finset.empty_subset _, by simp, fun S _ => by rw [twice]; simp⟩
      symm := fun ⟨T, ht⟩ => ⟨T, reverse_path R ht⟩
      trans := fun ⟨_, ha⟩ ⟨_, hb⟩ => ⟨_, join_paths R ha hb⟩ } }
  let root (v : V) := (Quotient.mk comp v).out
  have hr (v : V) : ∃ T, PathEnds R X (root v) v T :=
    Quotient.exact (Quotient.out_eq (Quotient.mk comp v))
  choose P hP using hr
  have step {u v : V} {T : Finset V} (h : PathEnds R X u v T) : P v = P u ∆ T := by
    have e : Quotient.mk comp u = Quotient.mk comp v := Quotient.sound ⟨T, h⟩
    have he : root u = root v := congrArg Quotient.out e
    have h' := join_paths R (hP u) h
    rw [he] at h'
    exact unique_path R hf (hP v) h'
  refine ⟨fun v => ∑ i ∈ P v, x i, fun v => ?_, fun v hv => ?_⟩
  · have h : PathEnds R X v (R.σ.symm v) ∅ := by
      refine ⟨Finset.empty_subset _, by simp, fun S hs => ?_⟩
      have e := hs (R.σ.symm v)
      rw [Equiv.apply_symm_apply] at e
      simp only [bit, e, twice, Finset.sum_empty]
    dsimp only
    rw [step h, sum_symmDiff_mod_two, Finset.sum_empty, add_zero]
  · have h : PathEnds R X v (R.p v) {v, R.p v} := by
      refine ⟨?_, ?_, fun S _ => Finset.sum_pair (R.p_ne v).symm⟩
      · intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact hv
        · exact hx.closed _ hv
      · intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp [R.p_p]
    dsimp only
    rw [step h, sum_symmDiff_mod_two, Finset.sum_pair (R.p_ne v).symm]
    have cancel (a b c : ZMod 2) : a + b = c + (b + (a + c)) := by revert a b c; decide
    exact cancel _ _ _

end MECD.CubicLine
