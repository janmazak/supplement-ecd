module

public import MECD.Core
public import Cubic.Multigraph.Simple
public import MECD.SharedLemmas.SharedLemmasE5i
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Option

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Complete-graph edge colourings for `lem:line-graphs`

The complete graph `K_d` (`d >= 2`) has a proper
edge colouring with the chromatic-index palette `d - 1` (even `d`) or `d` (odd `d`). The proof is
the standard sum colouring modulo an odd number, with no external input.

For odd `d` the edge `{x, y}` of the complete graph on `ZMod d` gets the colour `(x + y).val`;
two edges at `v` with other ends `y ≠ z` get the colours `v + y ≠ v + z`. For even `d`, put
`N = d - 1` (odd) and let the vertex set be `Option (ZMod N)`: the edge `{some x, some y}` gets
`(x + y).val`, and the edge `{none, some x}` gets `(2 x).val`. At `some x` these colours are
distinct because `x + y = 2 x` forces `y = x`; at `none` they are distinct because `2` is a unit
modulo the odd number `N`. The complete graph on `Fin d` is transported to these vertex sets along
an equivalence by `MECD.CompleteEdgeColoring.properColouring_comap`.
-/

namespace MECD.CompleteEdgeColoring

open Graph

/-- A proper colouring of `Graph.ofSimpleGraph K` pulls back along an injective map `ι` that carries
the simple graph `H` into `K`, on the same palette. -/
theorem properColouring_comap {V W : Type*} (H : SimpleGraph V) (K : SimpleGraph W)
    (ι : V → W) (hι : Function.Injective ι)
    (hadj : ∀ x y, H.Adj x y ↔ K.Adj (ι x) (ι y)) {k : ℕ} (c : Sym2 W → ℕ)
    (hb : ∀ e ∈ E(Graph.ofSimpleGraph K), c e < k)
    (hp : MECD.ProperEdgeColoring (Graph.ofSimpleGraph K) c) :
    ∃ c' : Sym2 V → ℕ, (∀ e ∈ E(Graph.ofSimpleGraph H), c' e < k) ∧
      MECD.ProperEdgeColoring (Graph.ofSimpleGraph H) c' := by
  have hmem : ∀ e ∈ H.edgeSet, Sym2.map ι e ∈ K.edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet] at he
      rw [Sym2.map_mk, SimpleGraph.mem_edgeSet]
      exact (hadj a b).mp he
  refine ⟨fun e => c (Sym2.map ι e), fun e he => hb _ (hmem e he), ?_⟩
  intro v e h hev hhv hne heq
  obtain ⟨he, hve⟩ := (Graph.ofSimpleGraph_inc H).mp hev
  obtain ⟨hh, hvh⟩ := (Graph.ofSimpleGraph_inc H).mp hhv
  exact hp (ι v) (Sym2.map ι e) (Sym2.map ι h)
    ((Graph.ofSimpleGraph_inc K).mpr ⟨hmem e he, Sym2.mem_map.mpr ⟨v, hve, rfl⟩⟩)
    ((Graph.ofSimpleGraph_inc K).mpr ⟨hmem h hh, Sym2.mem_map.mpr ⟨v, hvh, rfl⟩⟩)
    (fun h' => hne (Sym2.map.injective hι h')) heq

/-- A proper edge colouring of the complete graph on `W` can be checked at each vertex: if the
edges `s(v, y)` and `s(v, z)` (with `y ≠ v`, `z ≠ v`, `y ≠ z`) always get distinct colours, the
colouring is proper for `Graph.ofSimpleGraph (⊤ : SimpleGraph W)`. -/
theorem properEdgeColoring_top_of_locally_injective {W : Type*} (c : Sym2 W → ℕ)
    (hloc : ∀ v y z : W, y ≠ v → z ≠ v → y ≠ z → c s(v, y) ≠ c s(v, z)) :
    MECD.ProperEdgeColoring (Graph.ofSimpleGraph (⊤ : SimpleGraph W)) c := by
  intro v e h he hh hne
  obtain ⟨he', hve⟩ := (Graph.ofSimpleGraph_inc (⊤ : SimpleGraph W)).mp he
  obtain ⟨hh', hvh⟩ := (Graph.ofSimpleGraph_inc (⊤ : SimpleGraph W)).mp hh
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hve
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hvh
  have hyv : y ≠ v := by
    rintro rfl
    simp at he'
  have hzv : z ≠ v := by
    rintro rfl
    simp at hh'
  have hyz : y ≠ z := fun hyz => hne (by rw [hyz])
  exact hloc v y z hyv hzv hyz

/-! ### Odd palette: the sum colouring on `ZMod N` -/

/-- The sum colouring of the complete graph on `ZMod N`: the edge `{x, y}` gets `(x + y).val`. -/
def sumColour (N : ℕ) : Sym2 (ZMod N) → ℕ :=
  Sym2.lift ⟨fun x y => (x + y).val, fun x y => congrArg ZMod.val (add_comm x y)⟩

theorem sumColour_mk (N : ℕ) (x y : ZMod N) : sumColour N s(x, y) = (x + y).val := rfl

theorem sumColour_lt (N : ℕ) [NeZero N] (e : Sym2 (ZMod N)) : sumColour N e < N := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [sumColour_mk]
    exact ZMod.val_lt _

theorem sumColour_loc (N : ℕ) [NeZero N] :
    ∀ v y z : ZMod N, y ≠ v → z ≠ v → y ≠ z → sumColour N s(v, y) ≠ sumColour N s(v, z) := by
  intro v y z _ _ hyz heq
  rw [sumColour_mk, sumColour_mk] at heq
  exact hyz (add_left_cancel (ZMod.val_injective N heq))

/-! ### Even palette: the sum colouring on `Option (ZMod N)` with `N` odd -/

/-- Colour of an ordered pair in `Option (ZMod N)`: `{some x, some y}` gets `(x + y).val`,
`{some x, none}` and `{none, some x}` get `(x + x).val`. -/
def evenColourFun (N : ℕ) : Option (ZMod N) → Option (ZMod N) → ℕ
  | some x, some y => (x + y).val
  | some x, none => (x + x).val
  | none, some y => (y + y).val
  | none, none => 0

theorem evenColourFun_comm (N : ℕ) (a b : Option (ZMod N)) :
    evenColourFun N a b = evenColourFun N b a := by
  rcases a with _ | x <;> rcases b with _ | y
  · rfl
  · rfl
  · rfl
  · exact congrArg ZMod.val (add_comm x y)

/-- The colouring of the complete graph on `Option (ZMod N)`, with `N - 1` colours in use for even
`d = N + 1`. -/
def evenColour (N : ℕ) : Sym2 (Option (ZMod N)) → ℕ :=
  Sym2.lift ⟨evenColourFun N, evenColourFun_comm N⟩

theorem evenColour_ss (N : ℕ) (x y : ZMod N) :
    evenColour N s(some x, some y) = (x + y).val := rfl

theorem evenColour_sn (N : ℕ) (x : ZMod N) :
    evenColour N s(some x, none) = (x + x).val := rfl

theorem evenColour_ns (N : ℕ) (y : ZMod N) :
    evenColour N s(none, some y) = (y + y).val := rfl

theorem evenColour_lt (N : ℕ) [NeZero N] (e : Sym2 (Option (ZMod N))) : evenColour N e < N := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases a with _ | x <;> rcases b with _ | y
    · show (0 : ℕ) < N
      exact Nat.pos_of_ne_zero (NeZero.ne N)
    · rw [evenColour_ns]
      exact ZMod.val_lt _
    · rw [evenColour_sn]
      exact ZMod.val_lt _
    · rw [evenColour_ss]
      exact ZMod.val_lt _

theorem evenColour_loc (N : ℕ) [NeZero N] (hN : Odd N) :
    ∀ v y z : Option (ZMod N), y ≠ v → z ≠ v → y ≠ z →
      evenColour N s(v, y) ≠ evenColour N s(v, z) := by
  have h2 : IsUnit (2 : ZMod N) := by
    have h := (ZMod.isUnit_iff_coprime 2 N).mpr (Nat.coprime_two_left.mpr hN)
    simpa using h
  intro v y z hyv hzv hyz heq
  rcases v with _ | x
  · rcases y with _ | a
    · exact hyv rfl
    rcases z with _ | b
    · exact hzv rfl
    rw [evenColour_ns, evenColour_ns] at heq
    have hab : (2 : ZMod N) * a = 2 * b := by
      rw [two_mul, two_mul]
      exact ZMod.val_injective N heq
    exact hyz (congrArg some (h2.mul_left_cancel hab))
  · rcases y with _ | a
    · rcases z with _ | b
      · exact hyz rfl
      rw [evenColour_sn, evenColour_ss] at heq
      have hxb : x + x = x + b := ZMod.val_injective N heq
      exact hzv (congrArg some (add_left_cancel hxb).symm)
    · rcases z with _ | b
      · rw [evenColour_ss, evenColour_sn] at heq
        have hxa : x + a = x + x := ZMod.val_injective N heq
        exact hyv (congrArg some (add_left_cancel hxa))
      · rw [evenColour_ss, evenColour_ss] at heq
        have hxab : x + a = x + b := ZMod.val_injective N heq
        exact hyz (congrArg some (add_left_cancel hxab))

/-- The equivalence `Fin (N + 1) ≃ Option (ZMod N)`, sending the last vertex to `none`. -/
def evenVertexEquiv (N : ℕ) [NeZero N] : Fin (N + 1) ≃ Option (ZMod N) :=
  (finSuccEquiv N).trans (Equiv.optionCongr (ZMod.finEquiv N).toEquiv)

/-- The complete graph `K_d` (`d ≥ 2`) has a proper edge colouring of the shared graph with the
chromatic-index palette `d - 1` for even `d`, `d` for odd `d` (paper P34, the complete-graph input). -/
theorem exists_properEdgeColouring_completeGraph (d : ℕ) (hd : 2 ≤ d) :
    ∃ c : Sym2 (Fin d) → ℕ,
      (∀ e ∈ E(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin d))),
        c e < (if Even d then d - 1 else d)) ∧
      MECD.ProperEdgeColoring (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin d))) c := by
  by_cases heven : Even d
  · obtain ⟨N, rfl⟩ : ∃ N, d = N + 1 := ⟨d - 1, by omega⟩
    have hN : Odd N := by
      obtain ⟨k, hk⟩ := heven
      exact ⟨k - 1, by omega⟩
    have : NeZero N := ⟨by obtain ⟨m, hm⟩ := hN; omega⟩
    obtain ⟨c, hb, hp⟩ := properColouring_comap (⊤ : SimpleGraph (Fin (N + 1)))
      (⊤ : SimpleGraph (Option (ZMod N))) (evenVertexEquiv N) (evenVertexEquiv N).injective
      (fun x y => by
        rw [SimpleGraph.top_adj, SimpleGraph.top_adj]
        exact (evenVertexEquiv N).injective.ne_iff.symm)
      (evenColour N) (fun e _ => evenColour_lt N e)
      (properEdgeColoring_top_of_locally_injective _ (evenColour_loc N hN))
    exact ⟨c, fun e he => by simp only [heven, ↓reduceIte, Nat.add_sub_cancel]; exact hb e he, hp⟩
  · have : NeZero d := ⟨by omega⟩
    obtain ⟨c, hb, hp⟩ := properColouring_comap (⊤ : SimpleGraph (Fin d))
      (⊤ : SimpleGraph (ZMod d)) (ZMod.finEquiv d) (ZMod.finEquiv d).injective
      (fun x y => by
        rw [SimpleGraph.top_adj, SimpleGraph.top_adj]
        exact (ZMod.finEquiv d).injective.ne_iff.symm)
      (sumColour d) (fun e _ => sumColour_lt d e)
      (properEdgeColoring_top_of_locally_injective _ (sumColour_loc d))
    exact ⟨c, fun e he => by simp only [heven, ↓reduceIte]; exact hb e he, hp⟩

end MECD.CompleteEdgeColoring
