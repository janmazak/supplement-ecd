module


@[expose] public section

/-! Small Boolean facts matching individual clauses in the two SAT
encodings in Appendix B.1 of the paper. These results do not
establish graph-to-CNF reflection or census coverage. -/
namespace MECD.SATLocal

/-- The two unrestricted-encoding clauses for a same-class incident pair. -/
def oppositeParityClauses (same p q : Bool) : Prop :=
  ((!same || !p || !q) = true) ∧ ((!same || p || q) = true)

/-- The unrestricted pair of CNF clauses says that different-class edges are
unconstrained, and same-class edges have opposite parity bits. -/
theorem oppositeParityClauses_iff (same p q : Bool) :
    oppositeParityClauses same p q ↔ (same = false ∨ p ≠ q) := by
  cases same <;> cases p <;> cases q <;> simp [oppositeParityClauses]

/-- A same-class pair cannot receive equal parity bits. -/
theorem same_class_equal_parity_forbidden (p : Bool)
    (h : oppositeParityClauses true p p) : False := by
  cases p <;> simp [oppositeParityClauses] at h

/-- Three pairwise-opposite parity bits cannot occur. This is the local
Boolean fact behind uniqueness of the other same-class edge at a vertex. -/
theorem no_three_pairwise_opposite (a b c : Bool)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : False := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- The bounded encoding's edge-membership clauses assert exactly one class,
when its class-membership variables are represented by Booleans. -/
def exactlyOneClass2 (left right : Bool) : Prop :=
  (left || right) = true ∧ ¬ (left = true ∧ right = true)

theorem exactlyOneClass2_iff (left right : Bool) :
    exactlyOneClass2 left right ↔ (left = true ∧ right = false) ∨
      (left = false ∧ right = true) := by
  cases left <;> cases right <;> simp [exactlyOneClass2]

/-- The bounded symmetry clause for the least edge of a class: if the edge is
in the class and there is no smaller member, then its parity is even. -/
theorem least_member_even_clause (member even smaller : Bool)
    (h : ((!member || even || smaller) = true))
    (hm : member = true) (hs : smaller = false) : even = true := by
  cases even <;> simp_all

/-- A non-first-class member requires some smaller edge in the preceding
class; if no such edge exists, the clause forbids membership. -/
theorem preceding_class_clause (member smallerPreceding : Bool)
    (h : ((!member || smallerPreceding) = true))
    (hm : member = true) : smallerPreceding = true := by
  cases smallerPreceding <;> simp_all

/-- Truth condition of the bounded endpoint clause `!c_{e,i} || OR_{f} c_{f,i}`
after the finite disjunction is summarized by the Boolean `partnerExists`.
This is a pure truth-table identity: it does not assert that an actual incident
partner edge exists. -/
theorem bounded_endpoint_clause_iff (member partnerExists : Bool) :
    Iff ((!member || partnerExists) = true)
      (Or (member = false) (partnerExists = true)) := by
  cases member <;> cases partnerExists <;> simp

/-- The symmetry-breaking clause `!member || even || smaller` is falsified by an
odd least member with no smaller member. Direct truth-table refutation form of
`least_member_even_clause`. -/
theorem least_member_clause_false_when_odd
    (member even smaller : Bool)
    (hm : member = true) (he : even = false) (hs : smaller = false) :
    ((!member || even || smaller) = false) := by
  simp [hm, he, hs]

end MECD.SATLocal
