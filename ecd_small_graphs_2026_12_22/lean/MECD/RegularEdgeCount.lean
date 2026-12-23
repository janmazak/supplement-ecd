module

public import Cubic.Multigraph.CutIdentity

@[expose] public section

namespace MECD

open Graph

/-- The degree sum for the paper's even regular degrees, including degree zero. -/
theorem edge_count_of_regular {α β : Type*} {H : Graph α β} {r : ℕ}
    (hV : V(H).Finite) (hE : E(H).Finite)
    (hreg : ∀ x ∈ V(H), H.degree x = 2 * r) :
    E(H).ncard = V(H).ncard * r := by
  have hsum := H.sum_degree_eq_two_mul_ncard_edgeSet hV hE
  rw [Finset.sum_congr rfl (fun x hx => hreg x (hV.mem_toFinset.mp hx)),
    Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card _ hV] at hsum
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2)
  rw [← hsum]
  exact Nat.mul_left_comm _ _ _

end MECD
