module

public import MECD.CutVertexIndex
public import MECD.CutVertexNoECD
public import MECD.ConnectivityPaper
public import Cubic.Multigraph.OfSimpleGraphView

@[expose] public section

/-!
# Regular graphs with a cut vertex and ecd index `k + 1`

The decomposition of `MECD.CutVertexIndex` with the lower bound of `cor:cut-vertex-no-k-ecd`.
-/

namespace MECD

open Graph

/-- The construction with `m` copies and `s` subdivided edges in each, `m * s = k`. -/
theorem pinched_complete_index_succ (k s m : ℕ) (hk : 3 ≤ k)
    (hs : (Odd k ∧ s = 1) ∨ (Even k ∧ s = 2)) (hms : m * s = k) :
    let K := copies m (⊤ : SimpleGraph (Fin (2 * k + 1)))
    ∃ M, IsEdgeMatching K M ∧
      let G := ofSimpleGraph (pinch K M)
      G.Connected ∧ IsCutVertex G none ∧ (∀ x ∈ V(G), G.degree x = 2 * k) ∧
        G.IsECDIndex (k + 1) := by
  classical
  have hm2 : 2 ≤ m := by
    rcases hs with ⟨-, rfl⟩ | ⟨⟨a, ha⟩, rfl⟩ <;> omega
  obtain ⟨M, hM, hcard, hcop, hecd⟩ := exists_pinched_complete_hasKECD k s m hk hs hms
  have hreach : ∀ (i : Fin m) (x y : Fin (2 * k + 1)),
      (copies m (⊤ : SimpleGraph (Fin (2 * k + 1)))).Reachable (i, x) (i, y) := by
    intro i x y
    by_cases h : x = y
    · rw [h]
    · exact SimpleGraph.Adj.reachable ⟨rfl, h⟩
  have hconn := pinch_connected (K := copies m ⊤) (M := M) (by
    rintro ⟨i, x⟩
    obtain ⟨e, he, y, hy⟩ := hcop i
    exact ⟨e, he, (i, y), hy, hreach i x y⟩)
  have hcut := pinch_isCutVertex (K := copies m (⊤ : SimpleGraph (Fin (2 * k + 1)))) (M := M)
    (a := (⟨0, by omega⟩, 0)) (b := (⟨1, by omega⟩, 0)) (by
      rintro ⟨p⟩
      have hfst : ∀ {x y : Fin m × Fin (2 * k + 1)}
          (_ : (copies m (⊤ : SimpleGraph (Fin (2 * k + 1)))).Walk x y), x.1 = y.1 := by
        intro x y p
        induction p with
        | nil => rfl
        | cons h _ ih => exact h.1.trans ih
      simpa using hfst p)
  have hreg : ∀ x ∈ V(ofSimpleGraph (pinch (copies m (⊤ : SimpleGraph (Fin (2 * k + 1)))) M)),
      (ofSimpleGraph (pinch (copies m (⊤ : SimpleGraph (Fin (2 * k + 1)))) M)).degree x = 2 * k := by
    rintro (_ | a) -
    · rw [pinch_degree_none hM, hcard]
    · rw [pinch_degree_some hM, degree_ofSimpleGraph, copies_degree]
      exact top_degree k a.2
  refine ⟨M, hM, hconn, hcut, hreg, hecd, fun l hl => ?_⟩
  by_contra hlt
  exact cutVertex_not_hasKECD hconn (Set.toFinite _) (Set.toFinite _) hreg hcut
    (hasKECD_mono (by omega) hl)

/-- For every `k ≥ 3` there is a simple connected `2k`-regular graph with a cut vertex and ecd index
`k + 1`: `m` copies of `K_{2k+1}` with `k / m` disjoint edges subdivided in each and all subdivision
vertices identified, where `m = k` for odd `k` and `m = k / 2` for even `k`. -/
theorem exists_cutVertex_index_succ (k : ℕ) (hk : 3 ≤ k) :
    let K := copies (if Odd k then k else k / 2) (⊤ : SimpleGraph (Fin (2 * k + 1)))
    ∃ M, IsEdgeMatching K M ∧
      let G := ofSimpleGraph (pinch K M)
      G.Connected ∧ IsCutVertex G none ∧ (∀ x ∈ V(G), G.degree x = 2 * k) ∧
        G.IsECDIndex (k + 1) := by
  by_cases ho : Odd k
  · exact pinched_complete_index_succ k 1 _ hk (Or.inl ⟨ho, rfl⟩) (by simp [ho])
  · have he : Even k := Nat.not_odd_iff_even.mp ho
    exact pinched_complete_index_succ k 2 _ hk (Or.inr ⟨he, rfl⟩) (by
      rw [ite_eq_right ho]
      exact Nat.div_mul_cancel he.two_dvd)

end MECD
