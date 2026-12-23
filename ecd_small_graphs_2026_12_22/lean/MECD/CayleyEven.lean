module

public import Mathlib.GroupTheory.Nilpotent
public import Cubic.Multigraph.Coloring.Konig
public import MECD.CayleyNeighbours
public import MECD.CayleyMatching
public import MECD.ColoringCharacterization
public import MECD.SharedLemmas.SharedLemmasE5fSimpleDegree

@[expose] public section

/-!
# Connected abelian Cayley graphs of even order

Take a subgroup of index two and a step outside it. Translation by that step identifies
the two induced graphs on the cosets and pairs their vertices. Colour their edges and
the pairing together by Vizing's theorem, and the remaining regular bipartite graph by
Koenig's theorem. This gives the abelian case directly from the existing inputs.
-/

namespace MECD.CayleySteps

open Graph

/-- After removing the edges within each side and a matching between the sides,
the remaining graph is regular and bipartite. Use disjoint palettes for the two parts. -/
private theorem colour_two_sides {A : Type*} [Finite A] (G I : SimpleGraph A)
    (b : A → Bool) (p : A → A) {m d : ℕ}
    (hG : ∀ v, (G.neighborSet v).ncard = d) (hI : ∀ v, (I.neighborSet v).ncard = m)
    (hi : ∀ v w, I.Adj v w ↔ G.Adj v w ∧ b v = b w)
    (hp : Function.Involutive p) (hb : ∀ v, b (p v) ≠ b v)
    (he : ∀ v, G.Adj v (p v)) (ha : ∀ v w, I.Adj v w → I.Adj (p v) (p w)) :
    ∃ c : Sym2 A → ℕ, (∀ e ∈ E(ofSimpleGraph G), c e < d) ∧ ProperEdgeColoring (ofSimpleGraph G) c := by
  classical
  let J : SimpleGraph A :=
    { Adj := fun v w => G.Adj v w ∧ b v ≠ b w ∧ w ≠ p v
      symm := ⟨fun v w h => ⟨h.1.symm, Ne.symm h.2.1, fun h' => h.2.2 (by rw [h', hp w])⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hpart : ∀ v, d = (m + 1) + (J.neighborSet v).ncard := by
    intro v
    have hset : G.neighborSet v = insert (p v) (I.neighborSet v) ∪ J.neighborSet v := by
      ext w
      change G.Adj v w ↔ (w = p v ∨ I.Adj v w) ∨ G.Adj v w ∧ b v ≠ b w ∧ w ≠ p v
      rw [hi]
      by_cases hw : w = p v
      · simp [hw, he]
      · by_cases h : b v = b w <;> simp [h, hw]
    have hdis : Disjoint (insert (p v) (I.neighborSet v)) (J.neighborSet v) := by
      rw [Set.disjoint_left]
      rintro w (hw | hw) hJ
      · exact hJ.2.2 hw
      · exact hJ.2.1 ((hi v w).mp hw).2
    have hpm : p v ∉ I.neighborSet v := fun h => hb v ((hi v _).mp h).2.symm
    rw [← hG v, hset, Set.ncard_union_eq hdis, Set.ncard_insert_of_notMem hpm, hI]
  have hJ : ∀ v ∈ V(ofSimpleGraph J), (ofSimpleGraph J).degree v = d - (m + 1) := by
    intro v _
    rw [PoleChains.degree_ofSimpleGraph_eq_ncard]
    change (J.neighborSet v).ncard = _
    have := hpart v
    omega
  have hbip : ∀ e v w, (ofSimpleGraph J).IsLink e v w → b v ≠ b w := by
    intro e v w h
    obtain ⟨rfl, hmem⟩ := (ofSimpleGraph_isLink_iff J e v w).mp h
    exact ((SimpleGraph.mem_edgeSet J).mp hmem).2.1
  obtain ⟨j, hj, hjp⟩ := Konig.exists_properColouring_of_regular b hbip hJ (Set.toFinite _)
  obtain ⟨i, hip⟩ := colour_matched_layers I b p hI (fun v w h => ((hi v w).mp h).2) hp hb ha
  have hrest : ∀ v w, G.Adj v w → s(v, w) ∉ J.edgeSet → I.Adj v w ∨ w = p v := by
    intro v w h hw
    by_cases h' : w = p v
    · exact Or.inr h'
    · exact Or.inl ((hi v w).mpr ⟨h, by_contra fun hne =>
        hw ((SimpleGraph.mem_edgeSet J).mpr ⟨h, hne, h'⟩)⟩)
  let c : Sym2 A → ℕ := fun e => if e ∈ J.edgeSet then m + 1 + j e else (i e).val
  refine ⟨c, ?_, ?_⟩
  · intro e heG
    obtain ⟨v, _, -⟩ := (ofSimpleGraph G).exists_isLink_of_mem_edgeSet heG
    have := hpart v
    unfold c
    split
    · next heJ => have := hj e heJ; omega
    · exact lt_of_lt_of_le (i e).isLt (by omega)
  · intro v e f heG hfG hne hcol
    have hin {a : Sym2 A} (ha : (ofSimpleGraph G).Inc a v) (h : a ∈ J.edgeSet) :
        (ofSimpleGraph J).Inc a v :=
      (ofSimpleGraph_inc J).mpr ⟨h, ((ofSimpleGraph_inc G).mp ha).2⟩
    unfold c at hcol
    split_ifs at hcol with he hf hf
    · exact hne ((hjp v ⟨(hin heG he).vertex_mem, Set.notMem_empty _⟩).2 e f (hin heG he) (hin hfG hf) (by omega))
    · have := (i f).isLt
      omega
    · have := (i e).isLt
      omega
    · obtain ⟨x, hx, rfl⟩ := exists_adj_of_inc_ofSimpleGraph G heG
      obtain ⟨y, hy, rfl⟩ := exists_adj_of_inc_ofSimpleGraph G hfG
      exact hip v x y (fun h => hne (by rw [h])) (hrest _ _ hx he) (hrest _ _ hy hf)
        (Fin.ext hcol)

variable {A : Type*} [AddCommGroup A] [Finite A]

/-- Every connected abelian Cayley graph of even order has a proper edge colouring
with as many colours as its degree. -/
theorem cayley_even_edge_colouring (S : Set A) (heven : Even (Nat.card A))
    (hconn : (ofSimpleGraph (SimpleGraph.circulantGraph S)).Connected) {d : ℕ}
    (hreg : ∀ v, (ofSimpleGraph (SimpleGraph.circulantGraph S)).degree v = d) :
    ∃ c : Sym2 A → ℕ, (∀ e ∈ E(ofSimpleGraph (SimpleGraph.circulantGraph S)), c e < d) ∧
      ProperEdgeColoring (ofSimpleGraph (SimpleGraph.circulantGraph S)) c := by
  classical
  let G := SimpleGraph.circulantGraph S
  have hdvd : 2 ∣ Nat.card (Multiplicative A) := by
    rw [← Nat.card_congr Multiplicative.ofAdd]
    exact even_iff_two_dvd.mp heven
  obtain ⟨H, hH⟩ : ∃ H : AddSubgroup A, H.index = 2 := by
    obtain ⟨K, hK, -⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card hdvd
    exact ⟨Subgroup.toAddSubgroup' K, hK⟩
  obtain ⟨a, ha, haH⟩ : ∃ a, G.Adj 0 a ∧ a ∉ H := by
    by_contra! h
    have := AddSubgroup.index_eq_one.mpr (eq_top_of_contains_neighbours hconn h)
    omega
  let b := fun v : A => decide (v ∈ H)
  have hsame : ∀ u v x, b (u + x) = b (v + x) ↔ b u = b v := by
    intro u v x
    by_cases hx : x ∈ H <;> simp [b, AddSubgroup.add_mem_iff_of_index_two hH, hx]
  let I : SimpleGraph A :=
    { Adj := fun v w => G.Adj v w ∧ b v = b w
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hI : ∀ v w x, I.Adj (v + x) (w + x) ↔ I.Adj v w :=
    fun v w x => and_congr SimpleGraph.circulantGraph_adj_translate (hsame v w x)
  let p := fun v : A => if v ∈ H then v + a else v - a
  have hplus (v : A) : v + a ∈ H ↔ v ∉ H := by
    simp [AddSubgroup.add_mem_iff_of_index_two hH, haH]
  have hminus (v : A) : v - a ∈ H ↔ v ∉ H := by
    simp [sub_eq_add_neg, AddSubgroup.add_mem_iff_of_index_two hH, haH]
  have hp : Function.Involutive p := by
    intro v
    by_cases hv : v ∈ H <;> simp [p, hv, hplus, hminus]
  have hb : ∀ v, b (p v) ≠ b v := by
    intro v
    by_cases hv : v ∈ H <;> simp [b, p, hv, hplus, hminus]
  have he : ∀ v, G.Adj v (p v) := by
    intro v
    unfold p
    split
    · simpa only [zero_add, add_comm a v] using
        (SimpleGraph.circulantGraph_adj_translate (d := v)).mpr ha
    · simpa only [zero_add, show a + (v - a) = v by abel] using
        (SimpleGraph.circulantGraph_adj_translate (d := v - a)).mpr ha.symm
  have haI : ∀ v w, I.Adj v w → I.Adj (p v) (p w) := by
    intro v w h
    have hmem : v ∈ H ↔ w ∈ H := by simpa [b] using (show b v = b w from h.2)
    by_cases hv : v ∈ H
    · simpa only [p, ite_eq_left hv, ite_eq_left (hmem.mp hv)] using (hI v w a).mpr h
    · have hw : w ∉ H := mt hmem.mpr hv
      simpa only [p, ite_eq_right hv, ite_eq_right hw, sub_eq_add_neg] using (hI v w (-a)).mpr h
  have hG : ∀ v, (G.neighborSet v).ncard = d := fun v => by
    have := hreg v
    rw [PoleChains.degree_ofSimpleGraph_eq_ncard] at this
    exact this
  exact colour_two_sides G I b p hG (ncard_neighbours_of_translate I hI)
    (fun _ _ => Iff.rfl) hp hb he haI

/-- Proposition 8 gives the exact index in the even-order abelian case. -/
theorem isECDIndex_cayley_even (S : Set A) (heven : Even (Nat.card A))
    (hconn : (ofSimpleGraph (SimpleGraph.circulantGraph S)).Connected) {k : ℕ}
    (hreg : ∀ v, (ofSimpleGraph (SimpleGraph.circulantGraph S)).degree v = 2 * k) :
    (ofSimpleGraph (SimpleGraph.circulantGraph S)).IsECDIndex k := by
  apply (isECDIndex_iff_exists_properEdgeColouring (Set.toFinite _) ⟨0, Set.mem_univ _⟩
    (fun v _ => hreg v)).mpr
  exact cayley_even_edge_colouring S heven hconn hreg

end MECD.CayleySteps
