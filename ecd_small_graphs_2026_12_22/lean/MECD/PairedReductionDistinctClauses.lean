module

public import MECD.PairedReductionForward

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

namespace MECD

open Graph
open scoped Classical

universe u v

namespace FourPoleData

variable {α : Type u} {β : Type v} {G : Graph α β}
variable (D : FourPoleData G)

private theorem clausesAt_distinctLift_row {f : β → ℕ × Bool} {v : α}
    (e : Fin 4 → β) (hinj : Function.Injective e)
    (hinc : ∀ x, G.Inc x v ↔ ∃ i, x = e i)
    {a b : ℕ × Bool} (hdist : a.1 ≠ b.1)
    (hf : ∀ i, f (e i) = fourPattern a.1 b.1 a.2 b.2 i) : ClausesAt G f v := by
  exact clausesAt_of_four e hinj hinc hf
    ((fourPattern_clauses (by simpa using hdist.symm) _ _).1)
    ((fourPattern_clauses (by simpa using hdist.symm) _ _).2)

private theorem clausesAt_distinctLift_Xp1 {p q : Fin 4 × Fin 4}
    (hp : IsPairing p q) {f : β → ℕ × Bool} {a b : ℕ × Bool}
    (hdist : a.1 ≠ b.1)
    (hd : f (D.d p.1) = a ∧ f (D.d p.2) = a ∧ f (D.d q.1) = b ∧ f (D.d q.2) = b)
    (hc : f (D.k p.1 q.1) = (a.1,!a.2) ∧ f (D.k q.1 q.2) = a ∧
      f (D.k p.2 q.2) = (a.1,!a.2) ∧ f (D.k p.1 q.2) = (b.1,!b.2) ∧
      f (D.k p.1 p.2) = b ∧ f (D.k p.2 q.1) = (b.1,!b.2)) :
    ClausesAt G f (D.X p.1) := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hp
  obtain ⟨hd1,_,_,_⟩ := hd
  obtain ⟨hc1,_,_,hc4,hc5,_⟩ := hc
  let e : Fin 4 → β := fun i => if i = 0 then D.d p.1 else if i = 1 then D.k p.1 q.1
    else if i = 2 then D.k p.1 p.2 else D.k p.1 q.2
  have f01 : D.d p.1 ≠ D.k p.1 q.1 := D.d_ne_k _ _ _ h3
  have f02 : D.d p.1 ≠ D.k p.1 p.2 := D.d_ne_k _ _ _ h1
  have f03 : D.d p.1 ≠ D.k p.1 q.2 := D.d_ne_k _ _ _ h4
  have f12 : D.k p.1 q.1 ≠ D.k p.1 p.2 := fun h => by
    rcases D.k_inj _ _ _ _ h3 h1 h with ⟨x,y⟩ | ⟨x,y⟩ <;> simp_all
  have f13 : D.k p.1 q.1 ≠ D.k p.1 q.2 := fun h => by
    rcases D.k_inj _ _ _ _ h3 h4 h with ⟨x,y⟩ | ⟨x,y⟩ <;> simp_all
  have f23 : D.k p.1 p.2 ≠ D.k p.1 q.2 := fun h => by
    rcases D.k_inj _ _ _ _ h1 h4 h with ⟨x,y⟩ | ⟨x,y⟩ <;> simp_all
  refine clausesAt_distinctLift_row e (inj_ite _ _ _ _ f01 f02 f03 f12 f13 f23) ?_ hdist ?_
  · intro x
    refine ⟨fun hx => ?_, fun ⟨i,hi⟩ => ?_⟩
    · rcases D.inc_X_closure hx with rfl | ⟨j,hj,rfl⟩
      · exact ⟨0, by simp [e]⟩
      · rcases fin4_others p.1 p.2 q.1 q.2 j h1 h2 h3 h4 h5 h6 with rfl | rfl | rfl | rfl
        · exact absurd rfl hj
        · exact ⟨2, by simp [e]⟩
        · exact ⟨1, by simp [e]⟩
        · exact ⟨3, by simp [e]⟩
    · subst hi
      fin_cases i
      · exact D.inc_d_X p.1
      · exact D.inc_k_X h3
      · exact D.inc_k_X h1
      · exact D.inc_k_X h4
  · intro i
    fin_cases i <;> simp [e, fourPattern, hd1, hc1, hc4, hc5]

private theorem clausesAt_distinctLift_Xp2 {p q : Fin 4 × Fin 4}
    (hp : IsPairing p q) {f : β → ℕ × Bool} {a b : ℕ × Bool}
    (hdist : a.1 ≠ b.1)
    (hd : f (D.d p.1) = a ∧ f (D.d p.2) = a ∧ f (D.d q.1) = b ∧ f (D.d q.2) = b)
    (hc : f (D.k p.1 q.1) = (a.1,!a.2) ∧ f (D.k q.1 q.2) = a ∧
      f (D.k p.2 q.2) = (a.1,!a.2) ∧ f (D.k p.1 q.2) = (b.1,!b.2) ∧
      f (D.k p.1 p.2) = b ∧ f (D.k p.2 q.1) = (b.1,!b.2)) :
    ClausesAt G f (D.X p.2) := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hp
  obtain ⟨_,hd2,_,_⟩ := hd
  obtain ⟨_,_,hc3,_,hc5,hc6⟩ := hc
  let e : Fin 4 → β := fun i => if i = 0 then D.d p.2 else if i = 1 then D.k p.2 q.2
    else if i = 2 then D.k p.1 p.2 else D.k p.2 q.1
  have f01 : D.d p.2 ≠ D.k p.2 q.2 := D.d_ne_k _ _ _ h6
  have f02 : D.d p.2 ≠ D.k p.1 p.2 := D.d_ne_k _ _ _ h1
  have f03 : D.d p.2 ≠ D.k p.2 q.1 := D.d_ne_k _ _ _ h5
  have f12 : D.k p.2 q.2 ≠ D.k p.1 p.2 := fun h => by
    rcases D.k_inj _ _ _ _ h6 h1 h with ⟨x,y⟩ | ⟨x,y⟩ <;> simp_all
  have f13 : D.k p.2 q.2 ≠ D.k p.2 q.1 := fun h => by
    rcases D.k_inj _ _ _ _ h6 h5 h with ⟨x,y⟩ | ⟨x,y⟩ <;> simp_all
  have f23 : D.k p.1 p.2 ≠ D.k p.2 q.1 := fun h => by
    rcases D.k_inj _ _ _ _ h1 h5 h with ⟨x,y⟩ | ⟨x,y⟩ <;> simp_all
  refine clausesAt_distinctLift_row e (inj_ite _ _ _ _ f01 f02 f03 f12 f13 f23) ?_ hdist ?_
  · intro x
    refine ⟨fun hx => ?_, fun ⟨i,hi⟩ => ?_⟩
    · rcases D.inc_X_closure hx with rfl | ⟨j,hj,rfl⟩
      · exact ⟨0, by simp [e]⟩
      · rcases fin4_others p.2 p.1 q.1 q.2 j h1.symm h2 h5 h6 h3 h4 with rfl | rfl | rfl | rfl
        · exact absurd rfl hj
        · exact ⟨2, by simp [e, D.k_comm]⟩
        · exact ⟨3, by simp [e, D.k_comm]⟩
        · exact ⟨1, by simp [e]⟩
    · subst hi
      fin_cases i
      · exact D.inc_d_X p.2
      · exact (D.k_link p.2 q.2 h6).inc_left
      · exact (D.k_link p.1 p.2 h1).inc_right
      · exact D.inc_k_X h5
  · intro i
    fin_cases i <;> simp_all [e, fourPattern, D.k_comm]

private theorem clausesAt_distinctLift_Xq1 {p q : Fin 4 × Fin 4}
    (hp : IsPairing p q) {f : β → ℕ × Bool} {a b : ℕ × Bool}
    (hdist : a.1 ≠ b.1)
    (hd : f (D.d p.1) = a ∧ f (D.d p.2) = a ∧ f (D.d q.1) = b ∧ f (D.d q.2) = b)
    (hc : f (D.k p.1 q.1) = (a.1,!a.2) ∧ f (D.k q.1 q.2) = a ∧
      f (D.k p.2 q.2) = (a.1,!a.2) ∧ f (D.k p.1 q.2) = (b.1,!b.2) ∧
      f (D.k p.1 p.2) = b ∧ f (D.k p.2 q.1) = (b.1,!b.2)) :
    ClausesAt G f (D.X q.1) := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hp
  obtain ⟨_,_,hd3,_⟩ := hd
  obtain ⟨hc1,hc2,_,_,_,hc6⟩ := hc
  let e : Fin 4 → β := fun i => if i = 0 then D.k q.1 q.2 else if i = 1 then D.k p.1 q.1
    else if i = 2 then D.d q.1 else D.k p.2 q.1
  have f01 : D.k q.1 q.2 ≠ D.k p.1 q.1 := fun h => by
    rcases D.k_inj _ _ _ _ h2 h3 h with ⟨x,y⟩ | ⟨x,y⟩ <;> simp_all
  have f02 : D.k q.1 q.2 ≠ D.d q.1 := (D.d_ne_k _ _ _ h2).symm
  have f03 : D.k q.1 q.2 ≠ D.k p.2 q.1 := fun h => by
    rcases D.k_inj _ _ _ _ h2 h5 h with ⟨x,y⟩ | ⟨x,y⟩ <;> simp_all
  have f12 : D.k p.1 q.1 ≠ D.d q.1 := (D.d_ne_k _ _ _ h3).symm
  have f13 : D.k p.1 q.1 ≠ D.k p.2 q.1 := fun h => by
    rcases D.k_inj _ _ _ _ h3 h5 h with ⟨x,y⟩ | ⟨x,y⟩ <;> simp_all
  have f23 : D.d q.1 ≠ D.k p.2 q.1 := D.d_ne_k _ _ _ h5
  refine clausesAt_distinctLift_row e (inj_ite _ _ _ _ f01 f02 f03 f12 f13 f23) ?_ hdist ?_
  · intro x
    refine ⟨fun hx => ?_, fun ⟨i,hi⟩ => ?_⟩
    · rcases D.inc_X_closure hx with rfl | ⟨j,hj,rfl⟩
      · exact ⟨2, by simp [e]⟩
      · rcases fin4_others q.1 q.2 p.1 p.2 j h2 h1 h3.symm h5.symm h4.symm h6.symm with
          rfl | rfl | rfl | rfl
        · exact absurd rfl hj
        · exact ⟨0, by simp [e]⟩
        · exact ⟨1, by simp [e, D.k_comm]⟩
        · exact ⟨3, by simp [e, D.k_comm]⟩
    · subst hi
      fin_cases i
      · exact D.inc_k_X h2
      · exact (D.k_link p.1 q.1 h3).inc_right
      · exact D.inc_d_X q.1
      · exact (D.k_link p.2 q.1 h5).inc_right
  · intro i
    fin_cases i <;> simp_all [e, fourPattern, D.k_comm]

private theorem clausesAt_distinctLift_Xq2 {p q : Fin 4 × Fin 4}
    (hp : IsPairing p q) {f : β → ℕ × Bool} {a b : ℕ × Bool}
    (hdist : a.1 ≠ b.1)
    (hd : f (D.d p.1) = a ∧ f (D.d p.2) = a ∧ f (D.d q.1) = b ∧ f (D.d q.2) = b)
    (hc : f (D.k p.1 q.1) = (a.1,!a.2) ∧ f (D.k q.1 q.2) = a ∧
      f (D.k p.2 q.2) = (a.1,!a.2) ∧ f (D.k p.1 q.2) = (b.1,!b.2) ∧
      f (D.k p.1 p.2) = b ∧ f (D.k p.2 q.1) = (b.1,!b.2)) :
    ClausesAt G f (D.X q.2) := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hp
  obtain ⟨_,_,_,hd4⟩ := hd
  obtain ⟨hc1,hc2,hc3,hc4,_,_⟩ := hc
  let e : Fin 4 → β := fun i => if i = 0 then D.k q.1 q.2 else if i = 1 then D.k p.2 q.2
    else if i = 2 then D.d q.2 else D.k p.1 q.2
  have f01 : D.k q.1 q.2 ≠ D.k p.2 q.2 := fun h => by
    rcases D.k_inj _ _ _ _ h2 h6 h with ⟨x,y⟩ | ⟨x,y⟩ <;> simp_all
  have f02 : D.k q.1 q.2 ≠ D.d q.2 := (D.d_ne_k _ _ _ h2).symm
  have f03 : D.k q.1 q.2 ≠ D.k p.1 q.2 := fun h => by
    rcases D.k_inj _ _ _ _ h2 h4 h with ⟨x,y⟩ | ⟨x,y⟩ <;> simp_all
  have f12 : D.k p.2 q.2 ≠ D.d q.2 := (D.d_ne_k _ _ _ h6).symm
  have f13 : D.k p.2 q.2 ≠ D.k p.1 q.2 := fun h => by
    rcases D.k_inj _ _ _ _ h6 h4 h with ⟨x,y⟩ | ⟨x,y⟩ <;> simp_all
  have f23 : D.d q.2 ≠ D.k p.1 q.2 := D.d_ne_k _ _ _ h4
  refine clausesAt_distinctLift_row e (inj_ite _ _ _ _ f01 f02 f03 f12 f13 f23) ?_ hdist ?_
  · intro x
    refine ⟨fun hx => ?_, fun ⟨i,hi⟩ => ?_⟩
    · rcases D.inc_X_closure hx with rfl | ⟨j,hj,rfl⟩
      · exact ⟨2, by simp [e]⟩
      · rcases fin4_others q.2 q.1 p.1 p.2 j h2.symm h1 h4.symm h6.symm h3.symm h5.symm with
          rfl | rfl | rfl | rfl
        · exact absurd rfl hj
        · exact ⟨0, by simp [e, D.k_comm]⟩
        · exact ⟨3, by simp [e, D.k_comm]⟩
        · exact ⟨1, by simp [e, D.k_comm]⟩
    · subst hi
      fin_cases i
      · exact (D.k_link q.1 q.2 h2).inc_right
      · exact (D.k_link p.2 q.2 h6).inc_right
      · exact D.inc_d_X q.2
      · exact (D.k_link p.1 q.2 h4).inc_right
  · intro i
    fin_cases i <;> simp_all [e, fourPattern, D.k_comm]

/-- If the two virtual classes are distinct, every internal K4 vertex still satisfies both local
edge-colouring clauses under the prescribed lift. -/
theorem clausesAt_distinctLift_internal (D : FourPoleData G) {p q : Fin 4 × Fin 4}
    (hp : IsPairing p q) {f : β → ℕ × Bool} {a b : ℕ × Bool} (hdist : a.1 ≠ b.1)
    (hd : f (D.d p.1) = a ∧ f (D.d p.2) = a ∧ f (D.d q.1) = b ∧ f (D.d q.2) = b)
    (hc : f (D.k p.1 q.1) = (a.1,!a.2) ∧ f (D.k q.1 q.2) = a ∧
      f (D.k p.2 q.2) = (a.1,!a.2) ∧ f (D.k p.1 q.2) = (b.1,!b.2) ∧
      f (D.k p.1 p.2) = b ∧ f (D.k p.2 q.1) = (b.1,!b.2)) (i : Fin 4) : ClausesAt G f (D.X i) := by
  have hp0 := hp
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hp
  rcases fin4_others p.1 p.2 q.1 q.2 i h1 h2 h3 h4 h5 h6 with rfl | rfl | rfl | rfl
  · exact clausesAt_distinctLift_Xp1 D hp0 hdist hd hc
  · exact clausesAt_distinctLift_Xp2 D hp0 hdist hd hc
  · exact clausesAt_distinctLift_Xq1 D hp0 hdist hd hc
  · exact clausesAt_distinctLift_Xq2 D hp0 hdist hd hc

end FourPoleData

end MECD
