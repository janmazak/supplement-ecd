module

public import Mathlib.Data.List.Chain
public import Mathlib.Tactic.Common

@[expose] public section

/-! A Boolean list with adjacent unequal entries is determined by its first
entry and the parity of the position. -/

namespace MECD.AlternatingBoolList

theorem exists_phase_of_bool_isChain {l : List Bool}
    (h : l.IsChain (fun a b : Bool => a ≠ b)) :
    ∃ phase : Bool, ∀ j : Fin l.length,
      l[j.val] = Bool.xor phase (decide (j.val % 2 = 1)) := by
  revert h
  induction l with
  | nil =>
      intro _
      refine ⟨false, ?_⟩
      intro j
      exact Fin.elim0 j
  | cons a t ih =>
      intro h
      cases t with
      | nil =>
        refine ⟨a, ?_⟩
        intro j
        have hval : j.val = 0 := by
          have hjlt := j.isLt
          change j.val < 1 at hjlt
          omega
        have hj : j = (⟨0, by simp⟩ : Fin [a].length) := Fin.ext hval
        subst j
        simp
      | cons b u =>
        have hcons := List.isChain_cons_cons.mp h
        have ht : (b :: u).IsChain (fun x y : Bool => x ≠ y) := hcons.2
        obtain ⟨phaseT, hT⟩ := ih ht
        have hrel : a ≠ b := hcons.1
        let j0 : Fin (b :: u).length := ⟨0, by simp⟩
        have hhead : b = phaseT := by
          have hzero := hT j0
          simpa [j0] using hzero
        have hphase : phaseT = !a := by
          cases a <;> cases phaseT <;> simp_all
        refine ⟨a, ?_⟩
        intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · simp
        · have htail := hT j
          have hpar : decide ((j.val + 1) % 2 = 1) = !decide (j.val % 2 = 1) := by
            by_cases hmod : j.val % 2 = 1
            · have hnext : (j.val + 1) % 2 ≠ 1 := by omega
              simp [hmod, hnext]
            · have hnext : (j.val + 1) % 2 = 1 := by omega
              simp [hmod, hnext]
          calc
            (a :: b :: u)[j.succ.val] = (b :: u)[j.val] := by simp
            _ = Bool.xor phaseT (decide (j.val % 2 = 1)) := htail
            _ = Bool.xor a (decide (j.succ.val % 2 = 1)) := by
              rw [Fin.val_succ, hpar, hphase]
              cases a <;> cases (decide (j.val % 2 = 1)) <;> simp [Bool.xor]

end MECD.AlternatingBoolList
