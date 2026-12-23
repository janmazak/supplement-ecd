module

public import MECD.ColoringCharacterization
public import MECD.CayleyPairs
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Tactic.Common
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.IntervalCases

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Checked three-class colourings of the exceptional circulants (`lem:invertible-steps`)

The appendix of the paper gives explicit even cycles for `C_15(3,5)`, `C_17(3,5)` and `C_21(3,7)`
(the table with words `A = 10, ..., K = 20`). Each word is one cycle including its closing edge.
Here each colour class is stored as a table of codes `2 * class + bit`: the code of the edge
`{x, x + a}` sits at index `2 * x` and the code of `{x, x + b}` at index `2 * x + 1`. The bit is the
parity of the position of the edge inside its word, so the two cycle edges at a vertex carry
opposite bits. The tables were generated from the printed words, and the words were checked to be even cycles
that partition the edge set of each graph.

The generic part turns a table into a local ecd colouring of `Graph.ofSimpleGraph (C_n(a,b))`
(`MECD.LocalECDColoring`, Lemma `hasKECD_of_check`). The local condition `Check` at a vertex is a
decidable statement about its four incident edges, which is discharged by kernel `decide` for the
three concrete graphs, by kernel evaluation only; no axiom is added.
-/

namespace MECD.CayleyAbelianCheck

open Graph SimpleGraph MECD

variable {n : ℕ}

/-- The table code of slot `c` at the vertex `x`: entry `2 * x.val + c`. -/
def code (L : List ℕ) (x : ZMod n) (c : ℕ) : ℕ := L.getD (2 * x.val + c) 0

/-- The code of the unordered pair `{x, y}`: read at `x` if `y - x` is a step, else at `y`. -/
def pairCode (a b : ZMod n) (L : List ℕ) (x y : ZMod n) : ℕ :=
  if y - x = a then code L x 0
  else if y - x = b then code L x 1
  else if x - y = a then code L y 0
  else if x - y = b then code L y 1
  else 0

/-- Decoding a code `2 * class + bit` into a class and a bit. -/
def decodeCode (c : ℕ) : ℕ × Bool := (c / 2, decide (c % 2 = 1))

/-- The edge colouring read from the table, given that the pair code is symmetric. -/
def edgeColour (a b : ZMod n) (L : List ℕ)
    (hsymm : ∀ x y : ZMod n, pairCode a b L x y = pairCode a b L y x) :
    Sym2 (ZMod n) → ℕ × Bool :=
  Sym2.lift ⟨fun x y => decodeCode (pairCode a b L x y), fun x y => congrArg decodeCode (hsymm x y)⟩

/-- The incident edges at `v`: index `0` is `{v, v+a}`, `1` is `{v, v+b}`, `2` is `{v-a, v}` and
`3` is `{v-b, v}`. -/
def edgeAt (a b v : ZMod n) : ℕ → Sym2 (ZMod n)
  | 0 => s(v, v + a)
  | 1 => s(v, v + b)
  | 2 => s(v - a, v)
  | _ => s(v - b, v)

/-- The table code of the incident edge `edgeAt a b v i`. -/
def codeAt (a b : ZMod n) (L : List ℕ) (v : ZMod n) : ℕ → ℕ
  | 0 => code L v 0
  | 1 => code L v 1
  | 2 => code L (v - a) 0
  | _ => code L (v - b) 1

/-- The local ecd condition at `v` on its four incident edges: the classes are below `3`, distinct
incident edges are distinct, two distinct incident edges of one class carry opposite bits, and every
incident edge has a partner of its class. -/
def Check (a b : ZMod n) (L : List ℕ) (v : ZMod n) : Prop :=
  (∀ i, i < 4 → codeAt a b L v i < 6) ∧
  (∀ i, i < 4 → ∀ j, j < 4 → i ≠ j → edgeAt a b v i ≠ edgeAt a b v j) ∧
  (∀ i, i < 4 → ∀ j, j < 4 → i ≠ j → codeAt a b L v i / 2 = codeAt a b L v j / 2 →
    codeAt a b L v i % 2 ≠ codeAt a b L v j % 2) ∧
  (∀ i, i < 4 → ∃ j, j < 4 ∧ j ≠ i ∧ codeAt a b L v j / 2 = codeAt a b L v i / 2)

instance (a b : ZMod n) (L : List ℕ) (v : ZMod n) : Decidable (Check a b L v) := by
  unfold Check
  infer_instance

section Lemmas

variable {a b : ZMod n} {L : List ℕ}

theorem pairCode_a (x : ZMod n) : pairCode a b L x (x + a) = code L x 0 := by
  simp [pairCode]

theorem pairCode_b (hab : a ≠ b) (x : ZMod n) : pairCode a b L x (x + b) = code L x 1 := by
  have hba : b ≠ a := Ne.symm hab
  simp [pairCode, hba]

theorem pairCode_sub_a (v : ZMod n) : pairCode a b L (v - a) v = code L (v - a) 0 := by
  simp [pairCode]

theorem pairCode_sub_b (hab : a ≠ b) (v : ZMod n) :
    pairCode a b L (v - b) v = code L (v - b) 1 := by
  have hba : b ≠ a := Ne.symm hab
  simp [pairCode, hba]

theorem edgeColour_mk (hsymm : ∀ x y : ZMod n, pairCode a b L x y = pairCode a b L y x)
    (x y : ZMod n) :
    edgeColour a b L hsymm s(x, y) = decodeCode (pairCode a b L x y) := rfl

theorem edgeColour_edgeAt (hab : a ≠ b) (hsymm : ∀ x y : ZMod n, pairCode a b L x y = pairCode a b L y x)
    (v : ZMod n) {i : ℕ} (hi : i < 4) :
    edgeColour a b L hsymm (edgeAt a b v i) = decodeCode (codeAt a b L v i) := by
  interval_cases i
  · show edgeColour a b L hsymm s(v, v + a) = decodeCode (code L v 0)
    rw [edgeColour_mk, pairCode_a]
  · show edgeColour a b L hsymm s(v, v + b) = decodeCode (code L v 1)
    rw [edgeColour_mk, pairCode_b hab]
  · show edgeColour a b L hsymm s(v - a, v) = decodeCode (code L (v - a) 0)
    rw [edgeColour_mk, pairCode_sub_a]
  · show edgeColour a b L hsymm s(v - b, v) = decodeCode (code L (v - b) 1)
    rw [edgeColour_mk, pairCode_sub_b hab]

theorem circ_adj_iff (v w : ZMod n) :
    (SimpleGraph.circulantGraph ({a, b} : Set (ZMod n))).Adj v w ↔
      v ≠ w ∧ ((v - w = a ∨ v - w = b) ∨ (w - v = a ∨ w - v = b)) := by
  simp only [SimpleGraph.circulantGraph, SimpleGraph.fromRel_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff]

theorem edgeAt_mem (ha : a ≠ 0) (hb : b ≠ 0) (v : ZMod n) {i : ℕ} (hi : i < 4) :
    edgeAt a b v i ∈ (SimpleGraph.circulantGraph ({a, b} : Set (ZMod n))).edgeSet := by
  interval_cases i
  · show s(v, v + a) ∈ _
    rw [SimpleGraph.mem_edgeSet, circ_adj_iff]
    exact ⟨fun h => ha (by linear_combination -h), Or.inr (Or.inl (add_sub_cancel_left v a))⟩
  · show s(v, v + b) ∈ _
    rw [SimpleGraph.mem_edgeSet, circ_adj_iff]
    exact ⟨fun h => hb (by linear_combination -h), Or.inr (Or.inr (add_sub_cancel_left v b))⟩
  · show s(v - a, v) ∈ _
    rw [SimpleGraph.mem_edgeSet, circ_adj_iff]
    exact ⟨fun h => ha (by linear_combination -h), Or.inr (Or.inl (sub_sub_cancel v a))⟩
  · show s(v - b, v) ∈ _
    rw [SimpleGraph.mem_edgeSet, circ_adj_iff]
    exact ⟨fun h => hb (by linear_combination -h), Or.inr (Or.inr (sub_sub_cancel v b))⟩

theorem mem_edgeAt (v : ZMod n) (i : ℕ) : v ∈ edgeAt a b v i := by
  cases i with
  | zero => exact Sym2.mem_mk_left _ _
  | succ i =>
    cases i with
    | zero => exact Sym2.mem_mk_left _ _
    | succ i =>
      cases i with
      | zero => exact Sym2.mem_mk_right _ _
      | succ i => exact Sym2.mem_mk_right _ _

theorem edge_cover_of_adj {v w : ZMod n}
    (hadj : (SimpleGraph.circulantGraph ({a, b} : Set (ZMod n))).Adj v w) :
    ∃ i, i < 4 ∧ s(v, w) = edgeAt a b v i := by
  rw [circ_adj_iff] at hadj
  rcases hadj.2 with (h | h) | (h | h)
  · obtain rfl : w = v - a := by linear_combination -h
    exact ⟨2, by norm_num, Sym2.eq_swap⟩
  · obtain rfl : w = v - b := by linear_combination -h
    exact ⟨3, by norm_num, Sym2.eq_swap⟩
  · obtain rfl : w = v + a := by linear_combination h
    exact ⟨0, by norm_num, rfl⟩
  · obtain rfl : w = v + b := by linear_combination h
    exact ⟨1, by norm_num, rfl⟩

theorem edge_cover {e : Sym2 (ZMod n)} (he : e ∈ (SimpleGraph.circulantGraph ({a, b} : Set (ZMod n))).edgeSet)
    {v : ZMod n} (hv : v ∈ e) : ∃ i, i < 4 ∧ e = edgeAt a b v i := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [SimpleGraph.mem_edgeSet] at he
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact edge_cover_of_adj he
    · obtain ⟨i, hi, hs⟩ := edge_cover_of_adj he.symm
      exact ⟨i, hi, by rw [Sym2.eq_swap, hs]⟩

theorem decide_mod_two_eq {x y : ℕ} (h : decide (x % 2 = 1) = decide (y % 2 = 1)) :
    x % 2 = y % 2 := by
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;> simp_all

/-- The table gives a local ecd colouring with three classes when `Check` holds at every vertex. -/
theorem localColouring (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hsymm : ∀ x y : ZMod n, pairCode a b L x y = pairCode a b L y x)
    (hall : ∀ v : ZMod n, Check a b L v) :
    MECD.LocalECDColoring (Graph.ofSimpleGraph (SimpleGraph.circulantGraph ({a, b} : Set (ZMod n))))
      3 (edgeColour a b L hsymm) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v e h he hh hne hcls
    obtain ⟨he', hve⟩ := (Graph.ofSimpleGraph_inc _).mp he
    obtain ⟨hh', hvh⟩ := (Graph.ofSimpleGraph_inc _).mp hh
    obtain ⟨i, hi, rfl⟩ := edge_cover he' hve
    obtain ⟨j, hj, rfl⟩ := edge_cover hh' hvh
    have hij : i ≠ j := fun h' => hne (by rw [h'])
    rw [edgeColour_edgeAt hab hsymm v hi, edgeColour_edgeAt hab hsymm v hj] at hcls ⊢
    have hcls' : codeAt a b L v i / 2 = codeAt a b L v j / 2 := hcls
    have hb := (hall v).2.2.1 i hi j hj hij hcls'
    exact fun hiff => hb (decide_mod_two_eq hiff)
  · intro v e he
    obtain ⟨he', hve⟩ := (Graph.ofSimpleGraph_inc _).mp he
    obtain ⟨i, hi, rfl⟩ := edge_cover he' hve
    obtain ⟨j, hj, hji, hcls⟩ := (hall v).2.2.2 i hi
    refine ⟨edgeAt a b v j, (Graph.ofSimpleGraph_inc _).mpr ⟨edgeAt_mem ha hb v hj, mem_edgeAt v j⟩,
      (hall v).2.1 j hj i hi hji, ?_⟩
    rw [edgeColour_edgeAt hab hsymm v hj, edgeColour_edgeAt hab hsymm v hi]
    exact hcls
  · intro e he
    obtain ⟨x, y, hl⟩ :=
      ((Graph.ofSimpleGraph (SimpleGraph.circulantGraph ({a, b} : Set (ZMod n)))).edge_mem_iff_exists_isLink e).mp he
    obtain ⟨he', hxe⟩ := (Graph.ofSimpleGraph_inc _).mp ⟨y, hl⟩
    obtain ⟨i, hi, rfl⟩ := edge_cover he' hxe
    rw [edgeColour_edgeAt hab hsymm x hi]
    have hlt := (hall x).1 i hi
    show codeAt a b L x i / 2 < 3
    omega

end Lemmas

/-- A table satisfying `Check` at every vertex gives a 3-ecd of `Graph.ofSimpleGraph (C_n(a,b))`. -/
theorem hasKECD_of_check [NeZero n] {a b : ZMod n} (L : List ℕ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) (hsymm : ∀ x y : ZMod n, pairCode a b L x y = pairCode a b L y x)
    (hall : ∀ v : ZMod n, Check a b L v) :
    Graph.HasKECD (Graph.ofSimpleGraph (SimpleGraph.circulantGraph ({a, b} : Set (ZMod n)))) 3 :=
  have := MECD.CayleySteps.cp_loopless (SimpleGraph.circulantGraph ({a, b} : Set (ZMod n)))
  (MECD.hasKECD_iff_exists_localECDColouring (Set.toFinite _)).2
    ⟨_, localColouring ha hb hab hsymm hall⟩

/-! ### The three exceptional graphs -/

/-- Table of codes for `C_15(3,5)`: index `2 * x + c` (`c = 0`: edge `{x, x+3}`, `c = 1`: edge `{x, x+5}`). -/
def table15 : List ℕ := [0, 2, 0, 4, 3, 1, 5, 1, 2, 3, 0, 1, 1, 0, 0, 3, 2, 3, 2, 0, 2, 3, 3, 1,
  1, 0, 5, 4, 2, 1]

/-- Table of codes for `C_17(3,5)`: index `2 * x + c` (`c = 0`: edge `{x, x+3}`, `c = 1`: edge `{x, x+5}`). -/
def table17 : List ℕ := [0, 2, 2, 4, 4, 5, 5, 4, 3, 4, 3, 5, 0, 1, 4, 2, 5, 2, 1, 5, 3, 2, 4, 0,
  0, 3, 4, 5, 1, 0, 3, 1, 1, 5]

/-- Table of codes for `C_21(3,7)`: index `2 * x + c` (`c = 0`: edge `{x, x+3}`, `c = 1`: edge `{x, x+7}`). -/
def table21 : List ℕ := [0, 2, 0, 1, 0, 2, 4, 5, 3, 1, 2, 3, 5, 3, 1, 0, 0, 3, 4, 3, 0, 4, 4, 5,
  5, 2, 2, 1, 5, 1, 4, 2, 0, 1, 0, 1, 3, 2, 3, 1, 3, 2]


/-- The printed cycles of the appendix give a 3-ecd of `C_15(3,5)`. -/
theorem hasKECD_circ15 :
    Graph.HasKECD (Graph.ofSimpleGraph (SimpleGraph.circulantGraph ({3, 5} : Set (ZMod 15)))) 3 :=
  hasKECD_of_check table15 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel)

/-- The printed cycles of the appendix give a 3-ecd of `C_17(3,5)`. -/
theorem hasKECD_circ17 :
    Graph.HasKECD (Graph.ofSimpleGraph (SimpleGraph.circulantGraph ({3, 5} : Set (ZMod 17)))) 3 :=
  hasKECD_of_check table17 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel)

/-- The printed cycles of the appendix give a 3-ecd of `C_21(3,7)`. -/
theorem hasKECD_circ21 :
    Graph.HasKECD (Graph.ofSimpleGraph (SimpleGraph.circulantGraph ({3, 7} : Set (ZMod 21)))) 3 :=
  hasKECD_of_check table21 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel)

end MECD.CayleyAbelianCheck
