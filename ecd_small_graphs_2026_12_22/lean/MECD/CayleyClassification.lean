module

public import MECD.CayleyEven
public import MECD.CayleyOddSteps
public import MECD.DegreeParity
public import MECD.EmptyGraph
public import MECD.RegularEdgeCount
public import MECD.TextClaimsConnectivity
public import Cubic.Multigraph.EvenCycleBounds

@[expose] public section

/-! The abelian Cayley graph assertions of the abstract, in the native Mathlib representation
for a simple undirected Cayley graph. The connection set may have redundant steps. -/

namespace MECD.CayleySteps

open Graph

/-- At order five, minimum degree at least four forces the exceptional graph. -/
private theorem iso_five_of_degree {V : Type*} [Finite V] {G : SimpleGraph V}
    (h5 : Nat.card V = 5) (hd : ∀ v, 4 ≤ (ofSimpleGraph G).degree v) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin 5))) := by
  classical
  let _ := Fintype.ofFinite V
  have hc : Fintype.card V = 5 := by rwa [← Nat.card_eq_fintype_card]
  have htop : G = ⊤ := by
    apply SimpleGraph.eq_top_iff_forall_isUniversal.mpr
    intro v
    apply (G.degree_eq_card_sub_one v).mp
    have := G.degree_lt_card_verts v
    have hv := hd v
    rw [degree_ofSimpleGraph] at hv
    omega
  rw [htop]
  exact ⟨SimpleGraph.Iso.completeGraph (Fintype.equivFinOfCardEq hc)⟩

variable {A : Type*} [AddCommGroup A] [Finite A]

/-- Theorem 3, with only the graph-theoretic hypotheses from the paper. -/
theorem ecdIndex_abelian_odd (S : Set A) {r : ℕ} (hr : 1 ≤ r) (hodd : Odd (Nat.card A))
    (hconn : (ofSimpleGraph (SimpleGraph.circulantGraph S)).Connected)
    (hreg : ∀ v, (ofSimpleGraph (SimpleGraph.circulantGraph S)).degree v = 4 * r)
    (hnot5 : ¬ Nonempty (SimpleGraph.circulantGraph S ≃g (⊤ : SimpleGraph (Fin 5)))) :
    2 * (r : ℕ∞) + 1 ≤ (ofSimpleGraph (SimpleGraph.circulantGraph S)).ecdIndex ∧
      (ofSimpleGraph (SimpleGraph.circulantGraph S)).ecdIndex ≤ 3 * (r : ℕ∞) := by
  have h5 : Nat.card A ≠ 5 := fun h =>
    hnot5 (iso_five_of_degree h (fun v => by rw [hreg v]; omega))
  exact ecdIndex_cayley_odd_bounds S hr hodd h5 hconn hreg

/-- The degree-four conclusion in the abstract holds for all finite abelian groups of odd order. -/
theorem isECDIndex_cayley_four_odd (S : Set A) (hodd : Odd (Nat.card A))
    (hconn : (ofSimpleGraph (SimpleGraph.circulantGraph S)).Connected)
    (hreg : ∀ v, (ofSimpleGraph (SimpleGraph.circulantGraph S)).degree v = 4)
    (hnot5 : ¬ Nonempty (SimpleGraph.circulantGraph S ≃g (⊤ : SimpleGraph (Fin 5)))) :
    (ofSimpleGraph (SimpleGraph.circulantGraph S)).IsECDIndex 3 := by
  obtain ⟨hl, hu⟩ := ecdIndex_abelian_odd S (r := 1) le_rfl hodd hconn hreg hnot5
  have heq : (ofSimpleGraph (SimpleGraph.circulantGraph S)).ecdIndex = ((3 : ℕ) : ℕ∞) := by
    norm_num at hl hu ⊢
    exact le_antisymm hu hl
  exact isECDIndex_of_ecdIndex_eq (hasKECD_of_ecdIndex_eq heq) heq

/-- The classification in the abstract. The common degree is evaluated at zero.
The exceptional graph is excluded up to graph isomorphism. -/
theorem hasECD_cayley_iff (S : Set A)
    (hconn : (ofSimpleGraph (SimpleGraph.circulantGraph S)).Connected) :
    Nonempty (ofSimpleGraph (SimpleGraph.circulantGraph S)).EvenCycleDecomposition ↔
      Even ((ofSimpleGraph (SimpleGraph.circulantGraph S)).degree 0) ∧
      Even E(ofSimpleGraph (SimpleGraph.circulantGraph S)).ncard ∧
      ¬ Nonempty (SimpleGraph.circulantGraph S ≃g (⊤ : SimpleGraph (Fin 5))) := by
  let G := ofSimpleGraph (SimpleGraph.circulantGraph S)
  have hE : E(G).Finite := Set.toFinite _
  constructor
  · rintro ⟨D⟩
    refine ⟨even_degree_of_evenCycleDecomposition hE D 0, edge_card_even D, ?_⟩
    rintro ⟨φ⟩
    have hq : G.HasKECD D.count := hasKECD_count D
    exact complete_five_no_ecd ⟨(CayleyAbelian.hasKECD_of_iso φ hq).choose⟩
  · rintro ⟨⟨k, hk⟩, he, hnot5⟩
    have hreg : ∀ v, G.degree v = 2 * k := fun v =>
      (cayley_degree S v).trans (hk.trans (two_mul k).symm)
    by_cases h : Even (Nat.card A)
    · exact ⟨(isECDIndex_cayley_even S h hconn hreg).1.choose⟩
    have hcount : E(G).ncard = Nat.card A * k := by
      rw [edge_count_of_regular (Set.toFinite _) hE (fun v _ => hreg v)]
      exact congrArg (· * k) (Set.ncard_univ A)
    change Even E(G).ncard at he
    rw [hcount, Nat.even_mul] at he
    obtain ⟨r, hr⟩ := he.resolve_left h
    by_cases hr0 : r = 0
    · have hzero : E(G).ncard = 0 := by simp [hcount, hr, hr0]
      exact ⟨(emptyEdges_hasKECD_zero G
        (Set.isEmpty_coe_sort.mpr ((Set.ncard_eq_zero hE).mp hzero))).choose⟩
    have hreg' : ∀ v, G.degree v = 4 * r := by
      intro v
      rw [hreg]
      omega
    have hu := (ecdIndex_abelian_odd S (r := r) (by omega)
      (Nat.not_even_iff_odd.mp h) hconn hreg' hnot5).2
    by_contra hno
    have ht : G.ecdIndex = ⊤ := by
      unfold Graph.ecdIndex
      rw [iInf₂_eq_top]
      intro q hq
      exact absurd ⟨hq.choose⟩ hno
    change G.ecdIndex ≤ _ at hu
    rw [ht] at hu
    exact ENat.natCast_ne_top (3 * r) (by simpa using top_unique hu)

end MECD.CayleySteps
