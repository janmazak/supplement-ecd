module

public import MECD.BipartiteECD
public import Cubic.Multigraph.TailHead

@[expose] public section

/-!
# The complete bipartite closure in `lem:regular-edge-replacement`

The two parts are distinguished by a Boolean, and each edge is named by its pair of ports.
-/

namespace MECD.GeneralRegularReplacement

open Graph

/-- The complete bipartite graph with `d` vertices in each part. -/
def gadget (d : ℕ) : Graph (Bool × Fin d) (Fin d × Fin d) :=
  Graph.ofTailHead (fun e => (false, e.1)) (fun e => (true, e.2))

@[simp] theorem gadget_vertexSet (d : ℕ) : V(gadget d) = Set.univ := rfl

@[simp] theorem gadget_edgeSet (d : ℕ) : E(gadget d) = Set.univ := rfl

theorem gadget_isLink_iff (d : ℕ) (e : Fin d × Fin d) (x y : Bool × Fin d) :
    (gadget d).IsLink e x y ↔
      (x = (false, e.1) ∧ y = (true, e.2)) ∨
      (x = (true, e.2) ∧ y = (false, e.1)) :=
  Iff.rfl

instance gadget_simple (d : ℕ) : (gadget d).Simple where
  toLoopless := ⟨fun e x h => by
    change (gadget d).IsLink e x x at h
    rcases (gadget_isLink_iff d e x x).mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      cases h₁.symm.trans h₂⟩
  eq_of_isLink := by
    intro e f x y he hf
    rcases (gadget_isLink_iff d e x y).mp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      rcases (gadget_isLink_iff d f x y).mp hf with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;>
      simp_all [Prod.mk.injEq] <;> cases e <;> cases f <;> simp_all

private theorem gadget_inc_iff (d : ℕ) (e : Fin d × Fin d) (x : Bool × Fin d) :
    (gadget d).Inc e x ↔ x = (false, e.1) ∨ x = (true, e.2) :=
  Graph.ofTailHead_inc_iff _ _ _ _

/-- The edges incident with a vertex are indexed by the ports in the opposite part. -/
theorem gadget_degree (d : ℕ) (v : Bool × Fin d) : (gadget d).degree v = d := by
  rw [Graph.degree_eq_incidence_card]
  suffices Nat.card {e // (gadget d).Inc e v} = Nat.card (Fin d) by
    simpa only [Nat.card_fin] using this
  rcases v with ⟨b, i⟩
  cases b
  · refine Nat.card_congr ⟨fun e => e.1.2, fun j => ⟨(i, j), ?_⟩, ?_, fun _ => rfl⟩
    · exact (gadget_inc_iff d (i, _) _).mpr (Or.inl rfl)
    · intro e
      apply Subtype.ext
      have h := (gadget_inc_iff d e.1 (false, i)).mp e.2
      exact Prod.ext (by simpa using h) rfl
  · refine Nat.card_congr ⟨fun e => e.1.1, fun j => ⟨(j, i), ?_⟩, ?_, fun _ => rfl⟩
    · exact (gadget_inc_iff d (_, i) _).mpr (Or.inr rfl)
    · intro e
      apply Subtype.ext
      have h := (gadget_inc_iff d e.1 (true, i)).mp e.2
      exact Prod.ext rfl (by simpa using h)

/-- The closure `K_{2k,2k}` has ecd index `k` by `lem:bipartite-ecd-index`. -/
theorem gadget_ecdIndex (k : ℕ) (hk : 0 < k) :
    Graph.ecdIndex (gadget (2 * k)) = (k : ℕ∞) := by
  apply MECD.ecdIndex_eq_of_eulerian_bipartite (Set.toFinite _) ?_ ?_ k ?_
  · intro v _
    rw [gadget_degree]
    exact even_two_mul k
  · refine ⟨Prod.fst, fun e x y h => ?_⟩
    rcases (gadget_isLink_iff _ e x y).mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · apply le_antisymm
    · exact maxDegree_le_of_forall (fun v _ => (gadget_degree (2 * k) v).le)
    · have h := degree_le_maxDegree (G := gadget (2 * k))
        (x := (false, ⟨0, by omega⟩)) (by simp)
      simpa only [gadget_degree] using h

/-- The complete bipartite closure has even size, irrespective of the input edge parity. -/
theorem gadget_even_edges (k : ℕ) : Even (Nat.card E(gadget (2 * k))) := by
  simp [Set.ncard_univ]

end MECD.GeneralRegularReplacement
