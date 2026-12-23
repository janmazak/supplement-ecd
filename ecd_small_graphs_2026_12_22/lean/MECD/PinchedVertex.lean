module

public import MECD.CutVertex
public import MECD.CycleFamilyECD

@[expose] public section

/-!
# Subdividing a matching and identifying the subdivision vertices

`pinch K M` subdivides the edges of `K` that lie in `M` and identifies all subdivision vertices to
the single vertex `none`. For a matching `M` the result is simple. The paper uses this for the
regular graphs with a cut vertex in Section "Connectivity and the ecd index".
-/

namespace MECD

/-- Subdivide the edges of `K` in `M` and identify the subdivision vertices to `none`. -/
def pinch {W : Type*} (K : SimpleGraph W) (M : Set (Sym2 W)) : SimpleGraph (Option W) where
  Adj
    | some a, some b => K.Adj a b ∧ s(a, b) ∉ M
    | none, some a => ∃ e ∈ M, a ∈ e
    | some a, none => ∃ e ∈ M, a ∈ e
    | none, none => False
  symm := ⟨by
    rintro (_ | a) (_ | b) h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨by
    rintro (_ | a) h
    · exact h
    · exact K.loopless.irrefl a h.1⟩

/-- `m` disjoint copies of `K`. -/
def copies {U : Type*} (m : ℕ) (K : SimpleGraph U) : SimpleGraph (Fin m × U) where
  Adj x y := x.1 = y.1 ∧ K.Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => K.loopless.irrefl x.2 h.2⟩

/-- A set of pairwise disjoint edges of `K`. -/
def IsEdgeMatching {W : Type*} (K : SimpleGraph W) (M : Set (Sym2 W)) : Prop :=
  M ⊆ K.edgeSet ∧ ∀ e ∈ M, ∀ f ∈ M, ∀ x, x ∈ e → x ∈ f → e = f

end MECD
