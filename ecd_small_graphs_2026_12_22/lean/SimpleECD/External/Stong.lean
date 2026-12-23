module

public import SimpleECD.EdgeColoring
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! Stong's 1-factorization theorem, in the cyclic specialization needed for
the paper's finite circulant arguments. -/

namespace SimpleECD.External

/-- A connected d-regular circulant of even order has a proper edge
colouring with d colours. This is the cyclic case of R. A. Stong,
"On 1-factorizability of Cayley graphs", J. Combin. Theory Ser. B 39
(1985), Corollary 2.3.1, p. 300. The nonzero steps generate the group
by connectedness. Each perfect matching gives one colour class. -/
axiom stong_cyclicCirculant_edgeColoring
    (n d : Nat) [NeZero n] (heven : Even n)
    (S : Finset (ZMod n))
    (hconn : (SimpleGraph.circulantGraph (S : Set (ZMod n))).Connected)
    (hregular : ∀ v,
      (SimpleGraph.circulantGraph (S : Set (ZMod n))).degree v = d) :
    ∃ c : SimpleGraph.EdgeLabeling
      (SimpleGraph.circulantGraph (S : Set (ZMod n))) (Fin d),
      SimpleECD.IsProperEdgeColoring c

end SimpleECD.External
