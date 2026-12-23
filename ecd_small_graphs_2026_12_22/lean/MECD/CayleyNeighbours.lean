module

public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import MECD.SharedLemmas.SharedLemmasE5i
public import MECD.PoleChains

@[expose] public section

namespace MECD.CayleySteps

open Graph

variable {A : Type*} [AddCommGroup A]

/-- Every subgroup containing the neighbours of zero contains the entire connected component of
zero. In a connected Cayley graph it is the whole group. -/
theorem eq_top_of_contains_neighbours {S : Set A} {H : AddSubgroup A}
    (hconn : (ofSimpleGraph (SimpleGraph.circulantGraph S)).Connected)
    (hH : ∀ a, (SimpleGraph.circulantGraph S).Adj 0 a → a ∈ H) : H = ⊤ := by
  let G := SimpleGraph.circulantGraph S
  have hw : ∀ {u v : A}, G.Walk u v → u ∈ H → v ∈ H := by
    intro u v w
    induction w with
    | nil => exact id
    | @cons u v _ hadj _ ih =>
      intro hu
      have hstep : v - u ∈ H := hH _ (by
        simpa [sub_eq_add_neg] using
          (SimpleGraph.circulantGraph_adj_translate (d := -u)).mpr hadj)
      exact ih (by simpa using H.add_mem hstep hu)
  exact top_unique fun a _ => hw (((ofSimpleGraph_connected_iff' G).mp hconn) 0 a).some H.zero_mem

/-- Translation preserves the size of the neighbourhood. Also used for the edges lying within
the cosets of the chosen subgroup. -/
theorem ncard_neighbours_of_translate (G : SimpleGraph A)
    (h : ∀ u v x, G.Adj (u + x) (v + x) ↔ G.Adj u v) (x : A) :
    (G.neighborSet x).ncard = (G.neighborSet 0).ncard := by
  have him : G.neighborSet x = (· + x) '' G.neighborSet 0 := by
    ext y
    constructor
    · intro hy
      exact ⟨y - x, (h 0 (y - x) x).mp (by simpa using (show G.Adj x y from hy)),
        sub_add_cancel _ _⟩
    · rintro ⟨z, hz, rfl⟩
      simpa using (h 0 z x).mpr hz
  rw [him]
  exact Set.ncard_image_of_injective _ (Equiv.addRight x).injective

/-- Regularity for a connection set in Mathlib's native representation, without constraints on
zero, inverse pairs or involutions. -/
theorem cayley_degree (S : Set A) (x : A) :
    (ofSimpleGraph (SimpleGraph.circulantGraph S)).degree x =
      (ofSimpleGraph (SimpleGraph.circulantGraph S)).degree 0 := by
  rw [PoleChains.degree_ofSimpleGraph_eq_ncard, PoleChains.degree_ofSimpleGraph_eq_ncard]
  exact ncard_neighbours_of_translate _ (fun _ _ _ =>
    SimpleGraph.circulantGraph_adj_translate) x

end MECD.CayleySteps
