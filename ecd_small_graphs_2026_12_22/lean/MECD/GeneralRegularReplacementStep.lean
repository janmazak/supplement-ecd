module

public import MECD.GeneralRegularReplacementInsertion
public import MECD.GeneralRegularReplacementLink

@[expose] public section

/-! One edge-replacement step in `lem:regular-edge-replacement`. -/

namespace MECD.GeneralRegularReplacement

open Graph Classical

universe u v

variable {α : Type u} {β : Type v}

/-- At one stage, the index is the maximum of the old index and the gadget index. -/
theorem stage_ecdIndex_insert (G : Graph α β) (k : ℕ) [NeZero (2 * k)] [G.Loopless]
    (S : Finset (SeedEdge G)) (e : SeedEdge G) (hV : V(G).Finite) (hE : E(G).Finite)
    (hk : 0 < k) (he : e ∉ S) :
    Graph.ecdIndex (stage G k (insert e S)) =
      max (Graph.ecdIndex (stage G k S)) (k : ℕ∞) := by
  have hm : (stage G k S).IsLink (Sum.inl e)
      (Sum.inl (seedEnds G e).1) (Sum.inl (seedEnds G e).2) :=
    ⟨he, Or.inl rfl⟩
  refine stage_ecdIndex_insert_of_equiv G k S e hV hE hk he
    (insertionVertexEquiv G k S e he hm) (insertionEdgeEquiv G k S e he).symm ?_ ?_
  · exact insertionVertexEquiv_apply_val G k S e he hm
  · rintro ⟨f, hf⟩
    rcases f with ((f | p) | b)
    · rcases f with a | ⟨a, c | ij⟩ <;> rfl
    · rfl
    · rfl

end MECD.GeneralRegularReplacement
