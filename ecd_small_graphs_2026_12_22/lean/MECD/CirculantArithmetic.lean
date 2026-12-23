module

/-
  Pure arithmetic lemmas used by the circulant-graph constructions.

  These statements are numerical only: they describe the residue classes of an
  odd order `n` with respect to the moduli 4 and 6. They carry no graph
  claims, so they are proved directly by case-splitting on the relevant residue
  and closing each branch with `omega`.
-/
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace MECD.Circulants

/-- Every odd `n >= 7` lies in the class `7 + 4k` or `9 + 4k` (i.e. is
congruent to `3` or `1` modulo `4`). -/
theorem odd_ge_seven_eq_seven_add_four_or_nine_add_four {n : Nat}
    (hodd : n % 2 = 1) (hbound : 7 <= n) :
    Or (Exists fun k : Nat => n = 7 + 4 * k)
      (Exists fun k : Nat => n = 9 + 4 * k) := by
  have h4 : n % 4 = 0 \/ n % 4 = 1 \/ n % 4 = 2 \/ n % 4 = 3 := by omega
  rcases h4 with h0 | h1 | h2 | h3 <;>
    first
      | (right; exact Exists.intro ((n - 9) / 4) (by omega))
      | (left; exact Exists.intro ((n - 7) / 4) (by omega))
      | omega

/-- Every odd `n >= 7` lies in one of the classes `7 + 6k`, `9 + 6k`,
`11 + 6k` (i.e. is congruent to `1`, `3` or `5` modulo `6`). -/
theorem odd_ge_seven_eq_seven_nine_or_eleven_add_six {n : Nat}
    (hodd : n % 2 = 1) (hbound : 7 <= n) :
    Or (Exists fun k : Nat => n = 7 + 6 * k)
      (Or (Exists fun k : Nat => n = 9 + 6 * k)
        (Exists fun k : Nat => n = 11 + 6 * k)) := by
  have h6 : n % 6 = 0 \/ n % 6 = 1 \/ n % 6 = 2 \/ n % 6 = 3 \/ n % 6 = 4
      \/ n % 6 = 5 := by omega
  rcases h6 with h0 | h1 | h2 | h3 | h4 | h5 <;>
    first
      | (left; exact Exists.intro ((n - 7) / 6) (by omega))
      | (right; left; exact Exists.intro ((n - 9) / 6) (by omega))
      | (right; right; exact Exists.intro ((n - 11) / 6) (by omega))
      | omega

/-- The numeric threshold `4 * 6 = 24` is below every `n >= 25`. -/
theorem four_mul_six_lt_of_twentyfive_le {n : Nat} (h : 25 <= n) :
    4 * 6 < n := by
  omega

end MECD.Circulants
