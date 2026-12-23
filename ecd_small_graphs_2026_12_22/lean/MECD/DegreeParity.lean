module

public import MECD.Core
public import MECD.SharedLemmas.SharedLemmasE2
public import MECD.SharedLemmas.SharedLemmasE3

@[expose] public section

/-! Degree parity of loopless multigraphs with an even-cycle decomposition (E2). -/

namespace MECD

open Graph

variable {α β : Type*}

open Classical in
/-- The number of incidences of `x` along the edge list of a walk. -/
noncomputable def walkIncSum {G : Graph α β} {u v : α} (p : G.Walk u v) (x : α) : ℕ :=
  (p.edges.map (fun e => if G.Inc e x then 1 else 0)).sum

set_option linter.unusedSimpArgs false in
open Classical in
/-- For a walk from `u` to `v` in a loopless graph, the incidences of `x` along the walk plus the
endpoint indicators of `x` form an even count. -/
theorem walkIncSum_parity {G : Graph α β} [G.Loopless] {u v : α} (p : G.Walk u v) (x : α) :
    (walkIncSum p x + (if x = u then 1 else 0) + (if x = v then 1 else 0)) % 2 = 0 := by
  induction p with
  | nil =>
    simp only [walkIncSum, Graph.Walk.edges, List.map_nil, List.sum_nil]
    split_ifs <;> omega
  | @cons a m _ e h p ih =>
    have hne : a ≠ m := by
      rintro rfl
      exact Graph.Loopless.not_isLoopAt e _ h
    have hkey : ∀ y, G.Inc e y ↔ (y = a ∨ y = m) := fun y =>
      ⟨fun hi => hi.eq_or_eq_of_isLink h, fun hy => by
        rcases hy with rfl | rfl
        · exact h.inc_left
        · exact h.inc_right⟩
    have hinc : (if G.Inc e x then 1 else 0) =
        (if x = a then 1 else 0) + (if x = m then 1 else 0) := by
      by_cases h1 : x = a <;> by_cases h2 : x = m
      · exact absurd (h1.symm.trans h2) hne
      · simp [hkey, h1, h2, hne]
      · simp [hkey, h1, h2, hne, hne.symm]
      · simp [hkey, h1, h2]
    have hcons : walkIncSum (Graph.Walk.cons e h p) x =
        (if G.Inc e x then 1 else 0) + walkIncSum p x := by
      simp [walkIncSum, Graph.Walk.edges]
    rw [hcons, hinc]
    omega

open Classical in
/-- An elementary closed walk meets each vertex in an even number of edge incidences. -/
theorem walkIncSum_closed_even {G : Graph α β} [G.Loopless] {u : α} (p : G.Walk u u) (x : α) :
    Even (walkIncSum p x) := by
  have h := walkIncSum_parity p x
  rw [Nat.even_iff]
  omega

open Classical in
/-- Every vertex of a graph with an even-cycle decomposition has even degree (looplessness is not needed). -/
theorem even_degree_of_evenCycleDecomposition {G : Graph α β}
    (_hE : E(G).Finite) (D : Graph.EvenCycleDecomposition G) (x : α) :
    Even (G.degree x) := by
  rw [Graph.EvenCycleDecomposition.degree_eq_sum D x]
  exact Finset.even_sum _ fun i _ => by split_ifs <;> simp

end MECD
