module

public import MECD.ColoringCharacterization
public import MECD.RegularOddOrderECD
public import MECD.TwoStepCirculantDegree
public import MECD.SharedLemmas.SharedLemmasE5i
public import MECD.SharedLemmas.SharedLemmasE5fSimpleDegree
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Common
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# P20: the odd-order two-step circulant with parity-matched inverse steps (E5i, shared form)

The construction deletes the four-edge square `0, a, a+b, b`, colours the residual step-paths by path parity (two classes), and gives the
square the third class with bits alternating along its four edges. The local colourings are
intermediate `LocalSub` colourings on the edge subtypes `GEdge` of a simple graph. The local colouring
`localSub_shared` yields the index statement `Graph.IsECDIndex` on `Graph.ofSimpleGraph`.
-/

namespace MECD.CirculantTwoHamiltonian

open SimpleGraph

/-- The edges of a simple graph, as a subtype (the edge representation of the local colourings). -/
abbrev GEdge {V : Type*} (G : SimpleGraph V) := {e : Sym2 V // e ∈ G.edgeSet}

/-- A two-class local ecd colouring of a simple graph on its edge subtypes: distinct edges through a
vertex with equal classes carry opposite bits, and every incident edge has an incident partner of
its class. -/
def LocalSub {V : Type*} (G : SimpleGraph V) (k : Nat) (f : GEdge G → Fin k × Bool) : Prop :=
  (∀ v e e', v ∈ e.val → v ∈ e'.val → e ≠ e' → (f e).1 = (f e').1 → (f e).2 ≠ (f e').2) ∧
  (∀ v e, v ∈ e.val → ∃ e', v ∈ e'.val ∧ e' ≠ e ∧ (f e').1 = (f e).1)

variable {n : Nat} [NeZero n]

/-- The simple two-step circulant used in Theorem P20. -/
abbrev twoStepCirculant (a b : ZMod n) : SimpleGraph (ZMod n) :=
  SimpleGraph.circulantGraph ({a, b} : Set (ZMod n))


open SimpleGraph



omit [NeZero n] in
private theorem twoStep_adj_iff {n : Nat} {a b x y : ZMod n} :
    (twoStepCirculant a b).Adj x y ↔
      x ≠ y ∧ (x - y = a ∨ x - y = b ∨ y - x = a ∨ y - x = b) := by
  simp [twoStepCirculant, SimpleGraph.circulantGraph, SimpleGraph.fromRel_adj,
    Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- The four edges of the square `0, a, a+b, b` of the two-step circulant, as a finite set of
`Sym2` edges. -/
def squareEdges (a b : ZMod n) : Finset (Sym2 (ZMod n)) :=
  {s(0, a), s(a, a + b), s(a + b, b), s(b, 0)}

private def parityFinTwo (r : Nat) : Fin 2 :=
  ⟨r % 2, Nat.mod_lt _ (by decide)⟩

/-- Alternating class on the two step-a paths after deleting the square. -/
private def aPathClass (p i : ZMod n) : Fin 2 :=
  if i.val < p.val then parityFinTwo (i.val + 1)
  else parityFinTwo (i.val + p.val + 1)

/-- Alternating class on the two step-b paths. The initial phase on the first
path aligns its endpoint at `b` with the step-a path. -/
private def bPathClass (p q j : ZMod n) : Fin 2 :=
  if j.val < q.val then parityFinTwo (p.val + j.val + 1)
  else parityFinTwo (j.val + q.val + 1)

private theorem zmod_val_sub_one {r : ZMod n} (hr : 0 < r.val) :
    (r - 1).val = r.val - 1 := by
  have hn : n ≠ 1 := by have := ZMod.val_lt r; omega
  rw [ZMod.val_sub (by rw [ZMod.val_one'' hn]; omega), ZMod.val_one'' hn]

private theorem aPathClass_prev_ne_first {p r : ZMod n}
    (hr : 2 ≤ r.val) (hbelow : r.val < p.val) :
    aPathClass p r ≠ aPathClass p (r - 1) := by
  have hsub := zmod_val_sub_one (r := r) (by omega)
  have hbelow' : (r - 1).val < p.val := by rw [hsub]; omega
  unfold aPathClass
  rw [ite_eq_left hbelow, ite_eq_left hbelow']
  intro heq
  have hval := congrArg Fin.val heq
  simp [parityFinTwo, hsub] at hval
  omega

private theorem aPathClass_prev_ne_second {p r : ZMod n}
    (hsecond : p.val + 2 ≤ r.val) :
    aPathClass p r ≠ aPathClass p (r - 1) := by
  have hsub := zmod_val_sub_one (r := r) (by omega)
  have hge : p.val ≤ r.val := by omega
  have hge' : p.val ≤ (r - 1).val := by rw [hsub]; omega
  unfold aPathClass
  rw [ite_eq_right (not_lt_of_ge hge), ite_eq_right (not_lt_of_ge hge')]
  intro heq
  have hval := congrArg Fin.val heq
  simp [parityFinTwo, hsub] at hval
  omega

private theorem bPathClass_prev_ne_first {p q r : ZMod n}
    (hr : 2 ≤ r.val) (hbelow : r.val < q.val) :
    bPathClass p q r ≠ bPathClass p q (r - 1) := by
  have hsub := zmod_val_sub_one (r := r) (by omega)
  have hbelow' : (r - 1).val < q.val := by rw [hsub]; omega
  unfold bPathClass
  rw [ite_eq_left hbelow, ite_eq_left hbelow']
  intro heq
  have hval := congrArg Fin.val heq
  simp [parityFinTwo, hsub] at hval
  omega

private theorem bPathClass_prev_ne_second {p q r : ZMod n}
    (hsecond : q.val + 2 ≤ r.val) :
    bPathClass p q r ≠ bPathClass p q (r - 1) := by
  have hsub := zmod_val_sub_one (r := r) (by omega)
  have hge : q.val ≤ r.val := by omega
  have hge' : q.val ≤ (r - 1).val := by rw [hsub]; omega
  unfold bPathClass
  rw [ite_eq_right (not_lt_of_ge hge), ite_eq_right (not_lt_of_ge hge')]
  intro heq
  have hval := congrArg Fin.val heq
  simp [parityFinTwo, hsub] at hval
  omega

private theorem aPathClass_toggle_away_from_square
    {p r : ZMod n} (hp : 2 ≤ p.val) (hpN : p.val + 2 ≤ n)
    (hr0 : r ≠ 0) (hr1 : r ≠ 1) (hrp : r ≠ p)
    (hrp1 : r ≠ p + 1) :
    aPathClass p r ≠ aPathClass p (r - 1) := by
  have hn : n ≠ 1 := by omega
  have h1 : (1 : ZMod n).val = 1 := ZMod.val_one'' hn
  have hpadd : (p + 1).val = p.val + 1 := by
    rw [ZMod.val_add_of_lt]
    · rw [h1]
    · omega
  have hr0v : r.val ≠ 0 := by
    intro h
    exact hr0 ((ZMod.val_eq_zero r).mp h)
  have hr1v : r.val ≠ 1 := by
    intro h
    apply hr1
    apply ZMod.val_injective n
    rw [h, h1]
  have hrpv : r.val ≠ p.val := by
    intro h
    apply hrp
    exact ZMod.val_injective n h
  have hrp1v : r.val ≠ p.val + 1 := by
    intro h
    apply hrp1
    apply ZMod.val_injective n
    rw [h, hpadd]
  have hrlt := ZMod.val_lt r
  rcases (by omega : (2 ≤ r.val ∧ r.val < p.val) ∨ p.val + 2 ≤ r.val) with h | h
  · exact aPathClass_prev_ne_first h.1 h.2
  · exact aPathClass_prev_ne_second h

private theorem bPathClass_toggle_away_from_square
    {p q r : ZMod n} (hp : 2 ≤ q.val) (hpN : q.val + 2 ≤ n)
    (hr0 : r ≠ 0) (hr1 : r ≠ 1) (hrq : r ≠ q)
    (hrq1 : r ≠ q + 1) :
    bPathClass p q r ≠ bPathClass p q (r - 1) := by
  have hn : n ≠ 1 := by omega
  have h1 : (1 : ZMod n).val = 1 := ZMod.val_one'' hn
  have hqadd : (q + 1).val = q.val + 1 := by
    rw [ZMod.val_add_of_lt]
    · rw [h1]
    · omega
  have hr0v : r.val ≠ 0 := by
    intro h
    exact hr0 ((ZMod.val_eq_zero r).mp h)
  have hr1v : r.val ≠ 1 := by
    intro h
    apply hr1
    apply ZMod.val_injective n
    rw [h, h1]
  have hrqv : r.val ≠ q.val := by
    intro h
    apply hrq
    exact ZMod.val_injective n h
  have hrq1v : r.val ≠ q.val + 1 := by
    intro h
    apply hrq1
    apply ZMod.val_injective n
    rw [h, hqadd]
  have hrlt := ZMod.val_lt r
  rcases (by omega : (2 ≤ r.val ∧ r.val < q.val) ∨ q.val + 2 ≤ r.val) with h | h
  · exact bPathClass_prev_ne_first h.1 h.2
  · exact bPathClass_prev_ne_second h

private theorem stepPath_terminal_alignment
    (p q : ZMod n) (hp : 2 ≤ p.val) (hq : 2 ≤ q.val)
    (hpN : p.val + 2 ≤ n) (hqN : q.val + 2 ≤ n)
    (hpar : p.val % 2 = q.val % 2) :
    aPathClass p 1 = bPathClass p q (q - 1) ∧
    aPathClass p (p - 1) = bPathClass p q 1 ∧
    aPathClass p (p + 1) = bPathClass p q (q + 1) ∧
    aPathClass p (-1) = bPathClass p q (-1) := by
  have hn : 1 < n := by omega
  have hnNe : n ≠ 1 := by omega
  have hOne : (1 : ZMod n).val = 1 := ZMod.val_one'' hnNe
  have hPsub : (p - 1).val = p.val - 1 := zmod_val_sub_one (by omega)
  have hQsub : (q - 1).val = q.val - 1 := zmod_val_sub_one (by omega)
  have hPadd : (p + 1).val = p.val + 1 := by
    rw [ZMod.val_add_of_lt]
    · rw [hOne]
    · omega
  have hQadd : (q + 1).val = q.val + 1 := by
    rw [ZMod.val_add_of_lt]
    · rw [hOne]
    · omega
  have hOneNeZero : (1 : ZMod n) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    simp [hOne] at hv
  have hNegOne : (-1 : ZMod n).val = n - 1 := by
    rw [ZMod.neg_val]
    simp [hOneNeZero, hOne]
  constructor
  · have hcut : 1 < p.val := by omega
    have hcut' : (q - 1).val < q.val := by rw [hQsub]; omega
    rw [aPathClass, ite_eq_left (by rw [hOne]; exact hcut)]
    rw [bPathClass, ite_eq_left hcut']
    rw [hOne, hQsub]
    apply Fin.ext
    simp [parityFinTwo]
    omega
  constructor
  · have hcut : (p - 1).val < p.val := by rw [hPsub]; omega
    have hcut' : (1 : ZMod n).val < q.val := by rw [hOne]; omega
    rw [aPathClass, ite_eq_left hcut]
    rw [bPathClass, ite_eq_left hcut']
    rw [hPsub, hOne]
    apply Fin.ext
    simp [parityFinTwo]
    omega
  constructor
  · have hcut : p.val ≤ (p + 1).val := by rw [hPadd]; omega
    have hcut' : q.val ≤ (q + 1).val := by rw [hQadd]; omega
    rw [aPathClass, ite_eq_right (not_lt_of_ge hcut)]
    rw [bPathClass, ite_eq_right (not_lt_of_ge hcut')]
    rw [hPadd, hQadd]
    apply Fin.ext
    simp [parityFinTwo]
    omega
  · have hcut : p.val ≤ (-1 : ZMod n).val := by rw [hNegOne]; omega
    have hcut' : q.val ≤ (-1 : ZMod n).val := by rw [hNegOne]; omega
    rw [aPathClass, ite_eq_right (not_lt_of_ge hcut)]
    rw [bPathClass, ite_eq_right (not_lt_of_ge hcut')]
    rw [hNegOne]
    apply Fin.ext
    simp [parityFinTwo]
    omega

private def IsAStepEdge (a : ZMod n) (e : Sym2 (ZMod n)) : Prop :=
  ∃ x, e = s(x, x + a)

private def IsBStepEdge (b : ZMod n) (e : Sym2 (ZMod n)) : Prop :=
  ∃ x, e = s(x, x + b)

omit [NeZero n] in
omit [NeZero n] in
private theorem stepEdge_source_unique {n : Nat} {a : ZMod n} (ha2 : a ≠ -a)
    {x y : ZMod n} (h : s(x, x + a) = s(y, y + a)) : x = y := by
  rcases Sym2.eq_iff.mp h with ⟨hxy, _⟩ | ⟨hxy, hxa⟩
  · exact hxy
  · have hsum : a + a = 0 := by
      rw [hxy] at hxa
      linear_combination hxa
    have hneg : a = -a := by
      calc
        a = (a + a) - a := by abel
        _ = 0 - a := by rw [hsum]
        _ = -a := by simp
    exact (ha2 hneg).elim

omit [NeZero n] in
private theorem stepEdge_orientation_of_mem {n : Nat} {a b : ZMod n}
    {e : Sym2 (ZMod n)}
    (he : e ∈ (twoStepCirculant a b).edgeSet) :
    IsAStepEdge a e ∨ IsBStepEdge b e := by
  induction e using Sym2.inductionOn with
  | hf x y =>
    have hadj : (twoStepCirculant a b).Adj x y :=
      (twoStepCirculant a b).mem_edgeSet.mp he
    rcases twoStep_adj_iff.mp hadj with ⟨_, hxy | hxy | hxy | hxy⟩
    · have hsource : x = y + a := by
        calc
          x = (x - y) + y := by abel
          _ = a + y := by rw [hxy]
          _ = y + a := by ac_rfl
      apply Or.inl
      refine ⟨y, ?_⟩
      exact (Sym2.eq_iff).2 (Or.inr ⟨hsource, rfl⟩)
    · have hsource : x = y + b := by
        calc
          x = (x - y) + y := by abel
          _ = b + y := by rw [hxy]
          _ = y + b := by ac_rfl
      apply Or.inr
      refine ⟨y, ?_⟩
      exact (Sym2.eq_iff).2 (Or.inr ⟨hsource, rfl⟩)
    · have hsource : y = x + a := by
        calc
          y = (y - x) + x := by abel
          _ = a + x := by rw [hxy]
          _ = x + a := by ac_rfl
      apply Or.inl
      exact ⟨x, (Sym2.eq_iff).2 (Or.inl ⟨rfl, hsource⟩)⟩
    · have hsource : y = x + b := by
        calc
          y = (y - x) + x := by abel
          _ = b + x := by rw [hxy]
          _ = x + b := by ac_rfl
      apply Or.inr
      exact ⟨x, (Sym2.eq_iff).2 (Or.inl ⟨rfl, hsource⟩)⟩

omit [NeZero n] in
private theorem a_b_step_edges_disjoint {n : Nat} {a b : ZMod n}
    (hab : a ≠ b) (haneghb : a ≠ -b) {e : Sym2 (ZMod n)}
    (ha : IsAStepEdge a e) (hb : IsBStepEdge b e) : False := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, h⟩ := hb
  rcases Sym2.eq_iff.mp h with ⟨hxy, hstep⟩ | ⟨hxy, hstep⟩
  · apply hab
    have : x + a = x + b := by simpa [hxy] using hstep
    exact add_left_cancel this
  · apply haneghb
    have hsum : a + b = 0 := by
      rw [hxy] at hstep
      linear_combination hstep
    calc
      a = (a + b) - b := by abel
      _ = 0 - b := by rw [hsum]
      _ = -b := by simp

private noncomputable def aStepSource (a : ZMod n) (e : Sym2 (ZMod n)) :
    ZMod n := by
  classical
  exact if h : IsAStepEdge a e then Classical.choose h else 0

omit [NeZero n] in
private theorem aStepSource_spec (a : ZMod n) (e : Sym2 (ZMod n))
    (h : IsAStepEdge a e) : e = s(aStepSource a e, aStepSource a e + a) := by
  unfold aStepSource
  rw [dite_eq_left h]
  exact Classical.choose_spec h

omit [NeZero n] in
private theorem aStepSource_eq_of_repr {n : Nat} {a : ZMod n} (ha2 : a ≠ -a)
    {e : Sym2 (ZMod n)} {x : ZMod n} (hA : IsAStepEdge a e)
    (he : e = s(x, x + a)) : aStepSource a e = x := by
  apply stepEdge_source_unique ha2
  calc
    s(aStepSource a e, aStepSource a e + a) = e :=
      (aStepSource_spec a e hA).symm
    _ = s(x, x + a) := he

private noncomputable def bStepSource (b : ZMod n) (e : Sym2 (ZMod n)) :
    ZMod n := by
  classical
  exact if h : IsBStepEdge b e then Classical.choose h else 0

omit [NeZero n] in
private theorem bStepSource_spec (b : ZMod n) (e : Sym2 (ZMod n))
    (h : IsBStepEdge b e) : e = s(bStepSource b e, bStepSource b e + b) := by
  unfold bStepSource
  rw [dite_eq_left h]
  exact Classical.choose_spec h

omit [NeZero n] in
private theorem bStepSource_eq_of_repr {n : Nat} {b : ZMod n} (hb2 : b ≠ -b)
    {e : Sym2 (ZMod n)} {x : ZMod n} (hB : IsBStepEdge b e)
    (he : e = s(x, x + b)) : bStepSource b e = x := by
  apply stepEdge_source_unique hb2
  calc
    s(bStepSource b e, bStepSource b e + b) = e :=
      (bStepSource_spec b e hB).symm
    _ = s(x, x + b) := he

private abbrev p20ResidualGraph (a b : ZMod n) : SimpleGraph (ZMod n) :=
  (twoStepCirculant a b).deleteEdges (squareEdges a b)

private noncomputable def p20EdgeColor (a b p q : ZMod n)
    (_ha0 : a ≠ 0) (_hb0 : b ≠ 0) (_hab : a ≠ b) (_haneghb : a ≠ -b)
    (e : GEdge (p20ResidualGraph a b)) : Fin 2 × Bool := by
  classical
  by_cases IsAStepEdge a e.val
  · exact (aPathClass p (aStepSource a e.val * a⁻¹), false)
  · exact (bPathClass p q (bStepSource b e.val * b⁻¹), true)

omit [NeZero n] in
private theorem p20EdgeColor_eq_a_repr {n : Nat}
    {a b p q : ZMod n} (ha2 : a ≠ -a)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b) (haneghb : a ≠ -b)
    {e : GEdge (p20ResidualGraph a b)}
    {x : ZMod n} (he : e.val = s(x, x + a)) :
    p20EdgeColor a b p q ha0 hb0 hab haneghb e =
      (aPathClass p (x * a⁻¹), false) := by
  have hA : IsAStepEdge a e.val := ⟨x, he⟩
  unfold p20EdgeColor
  rw [dite_eq_left hA]
  rw [aStepSource_eq_of_repr ha2 hA he]

omit [NeZero n] in
private theorem p20EdgeColor_eq_b_repr {n : Nat}
    {a b p q : ZMod n} (hb2 : b ≠ -b)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b) (haneghb : a ≠ -b)
    {e : GEdge (p20ResidualGraph a b)}
    {x : ZMod n} (he : e.val = s(x, x + b)) :
    p20EdgeColor a b p q ha0 hb0 hab haneghb e =
      (bPathClass p q (x * b⁻¹), true) := by
  have hB : IsBStepEdge b e.val := ⟨x, he⟩
  have hA : ¬ IsAStepEdge a e.val := by
    intro h
    exact a_b_step_edges_disjoint hab haneghb h hB
  unfold p20EdgeColor
  rw [dite_eq_right hA]
  rw [bStepSource_eq_of_repr hb2 hB he]

omit [NeZero n] in
private theorem p20_incident_edge_cases
    (a b : ZMod n) (_ha0 : a ≠ 0) (_hb0 : b ≠ 0)
    (_hab : a ≠ b) (_haneghb : a ≠ -b)
    {v : ZMod n} (e : GEdge (p20ResidualGraph a b))
    (hv : v ∈ e.val) :
    e.val = s(v, v + a) ∨ e.val = s(v - a, v) ∨
      e.val = s(v, v + b) ∨ e.val = s(v - b, v) := by
  have heG : e.val ∈ (twoStepCirculant a b).edgeSet :=
    SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le _) e.property
  rcases stepEdge_orientation_of_mem heG with ⟨x, hx⟩ | ⟨x, hx⟩
  · rw [hx] at hv
    rcases Sym2.mem_iff.mp hv with hvx | hvx
    · left
      simpa [hvx] using hx
    · right
      left
      have hxv : x = v - a := by
        calc
          x = (x + a) - a := by simp
          _ = v - a := by rw [hvx]
      simpa [hxv] using hx
  · rw [hx] at hv
    rcases Sym2.mem_iff.mp hv with hvx | hvx
    · right
      right
      left
      simpa [hvx] using hx
    · right
      right
      right
      have hxv : x = v - b := by
        calc
          x = (x + b) - b := by simp
          _ = v - b := by rw [hvx]
      simpa [hxv] using hx

omit [NeZero n] in
private theorem aStepEdge_mem_square_iff {n : Nat} (a b x : ZMod n)
    (_ha0 : a ≠ 0) (_hb0 : b ≠ 0) (hab : a ≠ b)
    (haneghb : a ≠ -b) (ha2 : a ≠ -a) :
    s(x, x + a) ∈
      (squareEdges a b) ↔ x = 0 ∨ x = b := by
  simp only [squareEdges, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    rcases h with h | h | h | h
    · rcases Sym2.eq_iff.mp h with ⟨h, hs⟩ | ⟨h, hs⟩
      · exact Or.inl h
      · have hbad : a = -a := by rw [h] at hs; linear_combination hs
        exact (ha2 hbad).elim
    · rcases Sym2.eq_iff.mp h with ⟨h, hs⟩ | ⟨h, hs⟩
      · have hbad : a = b := by rw [h] at hs; linear_combination hs
        exact (hab hbad).elim
      · have hbad : a = -b := by rw [h] at hs; linear_combination hs
        exact (haneghb hbad).elim
    · rcases Sym2.eq_iff.mp h with ⟨h, hs⟩ | ⟨h, hs⟩
      · have hbad : a = -a := by rw [h] at hs; linear_combination hs
        exact (ha2 hbad).elim
      · exact Or.inr h
    · rcases Sym2.eq_iff.mp h with ⟨h, hs⟩ | ⟨h, hs⟩
      · have hbad : a = -b := by rw [h] at hs; linear_combination hs
        exact (haneghb hbad).elim
      · have hbad : a = b := by rw [h] at hs; linear_combination hs
        exact (hab hbad).elim
  · rintro (h | h)
    · subst x
      exact Or.inl (by simp)
    · subst x
      exact Or.inr (Or.inr (Or.inl (Sym2.eq_iff.mpr (Or.inr ⟨rfl, add_comm _ _⟩))))

omit [NeZero n] in
/-- The square is symmetric under exchanging the two steps. -/
theorem squareEdges_comm (a b : ZMod n) : squareEdges a b = squareEdges b a := by
  unfold squareEdges
  rw [add_comm b a]
  ext e
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inr (Or.inr (Or.inr (h.trans Sym2.eq_swap)))
    · exact Or.inr (Or.inr (Or.inl (h.trans Sym2.eq_swap)))
    · exact Or.inr (Or.inl (h.trans Sym2.eq_swap))
    · exact Or.inl (h.trans Sym2.eq_swap)
  · rintro (h | h | h | h)
    · exact Or.inr (Or.inr (Or.inr (h.trans Sym2.eq_swap)))
    · exact Or.inr (Or.inr (Or.inl (h.trans Sym2.eq_swap)))
    · exact Or.inr (Or.inl (h.trans Sym2.eq_swap))
    · exact Or.inl (h.trans Sym2.eq_swap)

private theorem bStepEdge_mem_square_iff {n : Nat} (a b x : ZMod n)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b)
    (haneghb : a ≠ -b) (hb2 : b ≠ -b) :
    s(x, x + b) ∈
      (squareEdges a b) ↔ x = 0 ∨ x = a := by
  rw [squareEdges_comm a b]
  exact aStepEdge_mem_square_iff b a x hb0 ha0 (Ne.symm hab)
    (by intro h; apply haneghb; rw [h]; simp) hb2

private def p20_residual_edge_of_adj_not_square
    (a b : ZMod n) (_ha0 : a ≠ 0) (_hb0 : b ≠ 0)
    (_hab : a ≠ b) (_haneghb : a ≠ -b) {x y : ZMod n}
    (hadj : (twoStepCirculant a b).Adj x y)
    (hnot : s(x, y) ∉ (squareEdges a b)) :
    GEdge (p20ResidualGraph a b) := by
  refine ⟨s(x, y), ?_⟩
  have hmem : s(x, y) ∈ (twoStepCirculant a b).edgeSet \ 
      ((squareEdges a b) : Set (Sym2 (ZMod n))) :=
    ⟨(twoStepCirculant a b).mem_edgeSet.mpr hadj, hnot⟩
  simpa [p20ResidualGraph, SimpleGraph.edgeSet_deleteEdges] using hmem

omit [NeZero n] in
private theorem p20_adj_a_step (a b x : ZMod n) (ha0 : a ≠ 0) :
    (twoStepCirculant a b).Adj x (x + a) := by
  apply twoStep_adj_iff.mpr
  refine ⟨?_, Or.inr (Or.inr (Or.inl (by abel)))⟩
  intro h
  apply ha0
  calc
    a = (x + a) - x := by abel
    _ = 0 := by rw [← h]; simp

omit [NeZero n] in
private theorem p20_adj_b_step (a b x : ZMod n) (hb0 : b ≠ 0) :
    (twoStepCirculant a b).Adj x (x + b) := by
  apply twoStep_adj_iff.mpr
  refine ⟨?_, Or.inr (Or.inr (Or.inr (by abel)))⟩
  intro h
  apply hb0
  calc
    b = (x + b) - x := by abel
    _ = 0 := by rw [← h]; simp

omit [NeZero n] in
private theorem p20_residual_edge_not_square
    (a b : ZMod n) (_ha0 : a ≠ 0) (_hb0 : b ≠ 0)
    (_hab : a ≠ b) (_haneghb : a ≠ -b)
    (e : GEdge (p20ResidualGraph a b)) :
    e.val ∉ (squareEdges a b) := by
  intro h
  have hmem : e.val ∈ (twoStepCirculant a b).edgeSet \ 
      ((squareEdges a b) : Set (Sym2 (ZMod n))) := by
    simpa [p20ResidualGraph, SimpleGraph.edgeSet_deleteEdges] using e.property
  exact hmem.2 h

omit [NeZero n] in
private theorem p20_Aout_square_iff
    (a b : ZMod n) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hab : a ≠ b) (haneghb : a ≠ -b) (ha2 : a ≠ -a)
    (v : ZMod n) :
    s(v, v + a) ∈ (squareEdges a b) ↔
      v = 0 ∨ v = b := by
  exact aStepEdge_mem_square_iff a b v ha0 hb0 hab haneghb ha2

omit [NeZero n] in
private theorem p20_Ain_square_iff
    (a b : ZMod n) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hab : a ≠ b) (haneghb : a ≠ -b) (ha2 : a ≠ -a)
    (v : ZMod n) :
    s(v - a, v) ∈ (squareEdges a b) ↔
      v = a ∨ v = a + b := by
  have h := aStepEdge_mem_square_iff a b (v - a) ha0 hb0 hab haneghb ha2
  have hedge : v - a + a = v := by abel
  rw [hedge] at h
  constructor
  · intro hm
    rcases h.mp hm with hx | hx
    · left
      exact sub_eq_zero.mp hx
    · right
      calc
        v = (v - a) + a := by abel
        _ = b + a := by rw [hx]
        _ = a + b := by ac_rfl
  · rintro (rfl | hv)
    · exact h.mpr (by simp)
    · apply h.mpr
      exact Or.inr (calc
        v - a = (a + b) - a := by rw [hv]
        _ = b := by abel)

omit [NeZero n] in
private theorem p20_Bout_square_iff
    (a b : ZMod n) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hab : a ≠ b) (haneghb : a ≠ -b) (hb2 : b ≠ -b)
    (v : ZMod n) :
    s(v, v + b) ∈ (squareEdges a b) ↔
      v = 0 ∨ v = a := by
  exact bStepEdge_mem_square_iff a b v ha0 hb0 hab haneghb hb2

omit [NeZero n] in
private theorem p20_Bin_square_iff
    (a b : ZMod n) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hab : a ≠ b) (haneghb : a ≠ -b) (hb2 : b ≠ -b)
    (v : ZMod n) :
    s(v - b, v) ∈ (squareEdges a b) ↔
      v = b ∨ v = a + b := by
  have h := bStepEdge_mem_square_iff a b (v - b) ha0 hb0 hab haneghb hb2
  have hedge : v - b + b = v := by abel
  rw [hedge] at h
  constructor
  · intro hm
    rcases h.mp hm with hx | hx
    · left
      exact sub_eq_zero.mp hx
    · right
      calc
        v = (v - b) + b := by abel
        _ = a + b := by rw [hx]
  · rintro (rfl | hv)
    · exact h.mpr (by simp)
    · apply h.mpr
      exact Or.inr (calc
        v - b = (a + b) - b := by rw [hv]
        _ = a := by abel)

private theorem finTwo_eq_or_eq {x y z : Fin 2} (hyz : y ≠ z) : x = y ∨ x = z := by
  have hyzv : y.val ≠ z.val := by
    intro h
    apply hyz
    exact Fin.ext h
  have hx : x.val = y.val ∨ x.val = z.val := by omega
  rcases hx with hx | hx
  · exact Or.inl (Fin.ext hx)
  · exact Or.inr (Fin.ext hx)

private theorem localECDColoringAt_of_four_patterns
    {V : Type*} {G : SimpleGraph V}
    (f : GEdge G → Fin 2 × Bool) (v : V)
    (hpattern : ∃ a₀ a₁ b₀ b₁ : GEdge G,
      v ∈ a₀.val ∧ v ∈ a₁.val ∧ v ∈ b₀.val ∧ v ∈ b₁.val ∧
      (f a₀).1 ≠ (f a₁).1 ∧ (f b₀).1 ≠ (f b₁).1 ∧
      (f a₀).2 = false ∧ (f a₁).2 = false ∧
      (f b₀).2 = true ∧ (f b₁).2 = true ∧
      ∀ e, v ∈ e.val → e = a₀ ∨ e = a₁ ∨ e = b₀ ∨ e = b₁) :
    (∀ e e', v ∈ e.val → v ∈ e'.val → e ≠ e' →
      (f e).1 = (f e').1 → (f e).2 ≠ (f e').2) ∧
    (∀ e, v ∈ e.val → ∃ e', v ∈ e'.val ∧ e' ≠ e ∧ (f e').1 = (f e).1) := by
  constructor
  · intro e e' hev hev' hne hclass
    obtain ⟨a₀, a₁, b₀, b₁, _, _, _, _, ha, hb, ha₀, ha₁, hb₀, hb₁, hcover⟩ := hpattern
    rcases hcover e hev with he | he | he | he
    all_goals subst e
    all_goals
      rcases hcover e' hev' with he' | he' | he' | he'
    all_goals subst e'
    all_goals
      clear hcover
      simp_all
  · intro e hev
    obtain ⟨a₀, a₁, b₀, b₁, ha₀inc, ha₁inc, hb₀inc, hb₁inc,
      ha, hb, ha₀, ha₁, hb₀, hb₁, hcover⟩ := hpattern
    rcases hcover e hev with he | he | he | he
    all_goals subst e
    · rcases finTwo_eq_or_eq hb (x := (f a₀).1)
        (y := (f b₀).1) (z := (f b₁).1) with hmatch | hmatch
      · refine ⟨b₀, ?_, ?_, hmatch.symm⟩
        · exact hb₀inc
        · intro h
          have hh := congrArg (fun z : GEdge G => (f z).2) h
          have : true = false := hb₀.symm.trans (hh.trans ha₀)
          exact Bool.noConfusion this
      · refine ⟨b₁, ?_, ?_, hmatch.symm⟩
        · exact hb₁inc
        · intro h
          have hh := congrArg (fun z : GEdge G => (f z).2) h
          have : true = false := hb₁.symm.trans (hh.trans ha₀)
          exact Bool.noConfusion this
    · rcases finTwo_eq_or_eq hb (x := (f a₁).1)
        (y := (f b₀).1) (z := (f b₁).1) with hmatch | hmatch
      · refine ⟨b₀, ?_, ?_, hmatch.symm⟩
        · exact hb₀inc
        · intro h
          have hh := congrArg (fun z : GEdge G => (f z).2) h
          have : true = false := hb₀.symm.trans (hh.trans ha₁)
          exact Bool.noConfusion this
      · refine ⟨b₁, ?_, ?_, hmatch.symm⟩
        · exact hb₁inc
        · intro h
          have hh := congrArg (fun z : GEdge G => (f z).2) h
          have : true = false := hb₁.symm.trans (hh.trans ha₁)
          exact Bool.noConfusion this
    · rcases finTwo_eq_or_eq ha (x := (f b₀).1)
        (y := (f a₀).1) (z := (f a₁).1) with hmatch | hmatch
      · refine ⟨a₀, ?_, ?_, hmatch.symm⟩
        · exact ha₀inc
        · intro h
          have hh := congrArg (fun z : GEdge G => (f z).2) h
          have : false = true := ha₀.symm.trans (hh.trans hb₀)
          exact Bool.noConfusion this
      · refine ⟨a₁, ?_, ?_, hmatch.symm⟩
        · exact ha₁inc
        · intro h
          have hh := congrArg (fun z : GEdge G => (f z).2) h
          have : false = true := ha₁.symm.trans (hh.trans hb₀)
          exact Bool.noConfusion this
    · rcases finTwo_eq_or_eq ha (x := (f b₁).1)
        (y := (f a₀).1) (z := (f a₁).1) with hmatch | hmatch
      · refine ⟨a₀, ?_, ?_, hmatch.symm⟩
        · exact ha₀inc
        · intro h
          have hh := congrArg (fun z : GEdge G => (f z).2) h
          have : false = true := ha₀.symm.trans (hh.trans hb₁)
          exact Bool.noConfusion this
      · refine ⟨a₁, ?_, ?_, hmatch.symm⟩
        · exact ha₁inc
        · intro h
          have hh := congrArg (fun z : GEdge G => (f z).2) h
          have : false = true := ha₁.symm.trans (hh.trans hb₁)
          exact Bool.noConfusion this

private theorem localECDColoringAt_of_two_patterns
    {V : Type*} {G : SimpleGraph V}
    (f : GEdge G → Fin 2 × Bool) (v : V)
    (hpattern : ∃ a b : GEdge G,
      v ∈ a.val ∧ v ∈ b.val ∧ (f a).1 = (f b).1 ∧
      (f a).2 = false ∧ (f b).2 = true ∧
      ∀ e, v ∈ e.val → e = a ∨ e = b) :
    (∀ e e', v ∈ e.val → v ∈ e'.val → e ≠ e' →
      (f e).1 = (f e').1 → (f e).2 ≠ (f e').2) ∧
    (∀ e, v ∈ e.val → ∃ e', v ∈ e'.val ∧ e' ≠ e ∧ (f e').1 = (f e).1) := by
  constructor
  · intro e e' hev hev' hne hclass
    obtain ⟨a, b, ha, hb, hc, hfa, hfb, hcover⟩ := hpattern
    rcases hcover e hev with he | he
    · subst e
      rcases hcover e' hev' with he' | he'
      · subst e'
        exact (hne rfl).elim
      · subst e'
        simp [hfa, hfb]
    · subst e
      rcases hcover e' hev' with he' | he'
      · subst e'
        simp [hfa, hfb]
      · subst e'
        exact (hne rfl).elim
  · intro e hev
    obtain ⟨a, b, ha, hb, hc, hfa, hfb, hcover⟩ := hpattern
    rcases hcover e hev with he | he
    · subst e
      refine ⟨b, hb, ?_, hc.symm⟩
      intro h
      have hh := congrArg (fun z : GEdge G => (f z).2) h
      have hbad : true = false := hfb.symm.trans (hh.trans hfa)
      exact Bool.noConfusion hbad
    · subst e
      refine ⟨a, ha, ?_, hc⟩
      intro h
      have hh := congrArg (fun z : GEdge G => (f z).2) h
      have hbad : false = true := hfa.symm.trans (hh.trans hfb)
      exact Bool.noConfusion hbad

private theorem localECDColoring_of_mixed_patterns
    {V : Type*} {G : SimpleGraph V}
    (f : GEdge G → Fin 2 × Bool)
    (hpattern : ∀ v,
      (∃ a₀ a₁ b₀ b₁ : GEdge G,
        v ∈ a₀.val ∧ v ∈ a₁.val ∧ v ∈ b₀.val ∧ v ∈ b₁.val ∧
        (f a₀).1 ≠ (f a₁).1 ∧ (f b₀).1 ≠ (f b₁).1 ∧
        (f a₀).2 = false ∧ (f a₁).2 = false ∧
        (f b₀).2 = true ∧ (f b₁).2 = true ∧
        ∀ e, v ∈ e.val → e = a₀ ∨ e = a₁ ∨ e = b₀ ∨ e = b₁) ∨
      (∃ a b : GEdge G,
        v ∈ a.val ∧ v ∈ b.val ∧ (f a).1 = (f b).1 ∧
        (f a).2 = false ∧ (f b).2 = true ∧
        ∀ e, v ∈ e.val → e = a ∨ e = b)) :
    LocalSub G 2 f := by
  constructor
  · intro v e e' hev hev' hne hclass
    rcases hpattern v with hfour | htwo
    · exact (localECDColoringAt_of_four_patterns f v hfour).1 e e' hev hev' hne hclass
    · exact (localECDColoringAt_of_two_patterns f v htwo).1 e e' hev hev' hne hclass
  · intro v e hev
    rcases hpattern v with hfour | htwo
    · exact (localECDColoringAt_of_four_patterns f v hfour).2 e hev
    · exact (localECDColoringAt_of_two_patterns f v htwo).2 e hev

private theorem p20_nonterminal_four_pattern
    (a b p q : ZMod n) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hab : a ≠ b) (haneghb : a ≠ -b) (ha2 : a ≠ -a) (hb2 : b ≠ -b)
    (haInv : a * a⁻¹ = 1) (hbInv : b * b⁻¹ = 1)
    (hp : 2 ≤ p.val) (hq : 2 ≤ q.val)
    (hpN : p.val + 2 ≤ n) (hqN : q.val + 2 ≤ n)
    (_hpar : p.val % 2 = q.val % 2)
    (hpdef : p = b * a⁻¹) (hqdef : q = a * b⁻¹)
    {v : ZMod n} (hv0 : v ≠ 0) (hva : v ≠ a) (hvb : v ≠ b)
    (hvab : v ≠ a + b) :
    ∃ a₀ a₁ b₀ b₁ : GEdge
        (p20ResidualGraph a b),
      v ∈ a₀.val ∧ v ∈ a₁.val ∧ v ∈ b₀.val ∧ v ∈ b₁.val ∧
      (p20EdgeColor a b p q ha0 hb0 hab haneghb a₀).1 ≠
        (p20EdgeColor a b p q ha0 hb0 hab haneghb a₁).1 ∧
      (p20EdgeColor a b p q ha0 hb0 hab haneghb b₀).1 ≠
        (p20EdgeColor a b p q ha0 hb0 hab haneghb b₁).1 ∧
      (p20EdgeColor a b p q ha0 hb0 hab haneghb a₀).2 = false ∧
      (p20EdgeColor a b p q ha0 hb0 hab haneghb a₁).2 = false ∧
      (p20EdgeColor a b p q ha0 hb0 hab haneghb b₀).2 = true ∧
      (p20EdgeColor a b p q ha0 hb0 hab haneghb b₁).2 = true ∧
      ∀ e, v ∈ e.val → e = a₀ ∨ e = a₁ ∨ e = b₀ ∨ e = b₁ := by
  classical
  let Q := squareEdges a b
  have haCancel : a⁻¹ * a = 1 := by rw [mul_comm, haInv]
  have hbCancel : b⁻¹ * b = 1 := by rw [mul_comm, hbInv]
  have hra : v * a⁻¹ ≠ 0 := by
    intro h
    apply hv0
    have hh := congrArg (fun z : ZMod n => z * a) h
    calc
      v = v * (a⁻¹ * a) := by rw [haCancel, mul_one]
      _ = (v * a⁻¹) * a := by ring
      _ = 0 := by simpa using hh
  have hra1 : v * a⁻¹ ≠ 1 := by
    intro h
    apply hva
    have hh := congrArg (fun z : ZMod n => z * a) h
    calc
      v = v * (a⁻¹ * a) := by rw [haCancel, mul_one]
      _ = (v * a⁻¹) * a := by ring
      _ = a := by simpa using hh
  have hrap : v * a⁻¹ ≠ p := by
    intro h
    apply hvb
    have hh := congrArg (fun z : ZMod n => z * a) h
    rw [hpdef] at hh
    calc
      v = v * (a⁻¹ * a) := by rw [haCancel, mul_one]
      _ = (v * a⁻¹) * a := by ring
      _ = (b * a⁻¹) * a := hh
      _ = b := by calc
        (b * a⁻¹) * a = b * (a⁻¹ * a) := by ring
        _ = b := by rw [haCancel]; simp
  have hrap1 : v * a⁻¹ ≠ p + 1 := by
    intro h
    apply hvab
    have hh := congrArg (fun z : ZMod n => z * a) h
    rw [hpdef] at hh
    calc
      v = v * (a⁻¹ * a) := by rw [haCancel, mul_one]
      _ = (v * a⁻¹) * a := by ring
      _ = (b * a⁻¹ + 1) * a := hh
      _ = (b * a⁻¹) * a + a := by rw [add_mul]; simp
      _ = a + b := by rw [mul_assoc, haCancel]; simp [add_comm]
  have hrb : v * b⁻¹ ≠ 0 := by
    intro h
    apply hv0
    have hh := congrArg (fun z : ZMod n => z * b) h
    calc
      v = v * (b⁻¹ * b) := by rw [hbCancel, mul_one]
      _ = (v * b⁻¹) * b := by ring
      _ = 0 := by simpa using hh
  have hrb1 : v * b⁻¹ ≠ 1 := by
    intro h
    apply hvb
    have hh := congrArg (fun z : ZMod n => z * b) h
    calc
      v = v * (b⁻¹ * b) := by rw [hbCancel, mul_one]
      _ = (v * b⁻¹) * b := by ring
      _ = b := by simpa using hh
  have hrbq : v * b⁻¹ ≠ q := by
    intro h
    apply hva
    have hh := congrArg (fun z : ZMod n => z * b) h
    rw [hqdef] at hh
    calc
      v = v * (b⁻¹ * b) := by rw [hbCancel, mul_one]
      _ = (v * b⁻¹) * b := by ring
      _ = (a * b⁻¹) * b := hh
      _ = a := by calc
        (a * b⁻¹) * b = a * (b⁻¹ * b) := by ring
        _ = a := by rw [hbCancel]; simp
  have hrbq1 : v * b⁻¹ ≠ q + 1 := by
    intro h
    apply hvab
    have hh := congrArg (fun z : ZMod n => z * b) h
    rw [hqdef] at hh
    calc
      v = v * (b⁻¹ * b) := by rw [hbCancel, mul_one]
      _ = (v * b⁻¹) * b := by ring
      _ = (a * b⁻¹ + 1) * b := hh
      _ = (a * b⁻¹) * b + b := by rw [add_mul]; simp
      _ = a + b := by rw [mul_assoc, hbCancel]; simp
  have hnotAout : s(v, v + a) ∉ Q := by
    intro h
    rcases (p20_Aout_square_iff a b ha0 hb0 hab haneghb ha2 v).mp h with h | h
    · exact hv0 h
    · exact hvb h
  have hnotAin : s(v - a, v) ∉ Q := by
    intro h
    rcases (p20_Ain_square_iff a b ha0 hb0 hab haneghb ha2 v).mp h with h | h
    · exact hva h
    · exact hvab h
  have hnotBout : s(v, v + b) ∉ Q := by
    intro h
    rcases (p20_Bout_square_iff a b ha0 hb0 hab haneghb hb2 v).mp h with h | h
    · exact hv0 h
    · exact hva h
  have hnotBin : s(v - b, v) ∉ Q := by
    intro h
    rcases (p20_Bin_square_iff a b ha0 hb0 hab haneghb hb2 v).mp h with h | h
    · exact hvb h
    · exact hvab h
  have hAdjAout : (twoStepCirculant a b).Adj v (v + a) := by
    apply twoStep_adj_iff.mpr
    refine ⟨?_, Or.inr (Or.inr (Or.inl (by abel)))⟩
    intro h
    apply ha0
    calc
      a = (v + a) - v := by abel
      _ = 0 := by rw [← h]; simp
  have hAdjAin : (twoStepCirculant a b).Adj (v - a) v := by
    apply twoStep_adj_iff.mpr
    refine ⟨?_, Or.inr (Or.inr (Or.inl (by abel)))⟩
    intro h
    apply ha0
    calc
      a = v - (v - a) := by abel
      _ = 0 := by rw [h]; simp
  have hAdjBout : (twoStepCirculant a b).Adj v (v + b) := by
    apply twoStep_adj_iff.mpr
    refine ⟨?_, Or.inr (Or.inr (Or.inr (by abel)))⟩
    intro h
    apply hb0
    calc
      b = (v + b) - v := by abel
      _ = 0 := by rw [← h]; simp
  have hAdjBin : (twoStepCirculant a b).Adj (v - b) v := by
    apply twoStep_adj_iff.mpr
    refine ⟨?_, Or.inr (Or.inr (Or.inr (by abel)))⟩
    intro h
    apply hb0
    calc
      b = v - (v - b) := by abel
      _ = 0 := by rw [h]; simp
  let a₀ := p20_residual_edge_of_adj_not_square a b ha0 hb0 hab haneghb hAdjAout hnotAout
  let a₁ := p20_residual_edge_of_adj_not_square a b ha0 hb0 hab haneghb hAdjAin hnotAin
  let b₀ := p20_residual_edge_of_adj_not_square a b ha0 hb0 hab haneghb hAdjBout hnotBout
  let b₁ := p20_residual_edge_of_adj_not_square a b ha0 hb0 hab haneghb hAdjBin hnotBin
  have hpairA₀ : p20EdgeColor a b p q ha0 hb0 hab haneghb a₀ =
      (aPathClass p (v * a⁻¹), false) :=
    p20EdgeColor_eq_a_repr ha2 ha0 hb0 hab haneghb rfl
  have hpairA₁ : p20EdgeColor a b p q ha0 hb0 hab haneghb a₁ =
      (aPathClass p ((v - a) * a⁻¹), false) :=
    p20EdgeColor_eq_a_repr ha2 ha0 hb0 hab haneghb (by
      change s(v - a, v) = s(v - a, (v - a) + a)
      congr 1
      abel)
  have hca₀ : (p20EdgeColor a b p q ha0 hb0 hab haneghb a₀).1 =
      aPathClass p (v * a⁻¹) := congrArg Prod.fst hpairA₀
  have hca₁ : (p20EdgeColor a b p q ha0 hb0 hab haneghb a₁).1 =
      aPathClass p (v * a⁻¹ - 1) := by
    have heq : (v - a) * a⁻¹ = v * a⁻¹ - 1 := by
      calc
        (v - a) * a⁻¹ = v * a⁻¹ - a * a⁻¹ := by ring
        _ = v * a⁻¹ - 1 := by rw [haInv]
    rw [← heq]
    exact congrArg Prod.fst hpairA₁
  have hpairB₀ : p20EdgeColor a b p q ha0 hb0 hab haneghb b₀ =
      (bPathClass p q (v * b⁻¹), true) :=
    p20EdgeColor_eq_b_repr hb2 ha0 hb0 hab haneghb rfl
  have hpairB₁ : p20EdgeColor a b p q ha0 hb0 hab haneghb b₁ =
      (bPathClass p q ((v - b) * b⁻¹), true) :=
    p20EdgeColor_eq_b_repr hb2 ha0 hb0 hab haneghb (by
      change s(v - b, v) = s(v - b, (v - b) + b)
      congr 1
      abel)
  have hcb₀ : (p20EdgeColor a b p q ha0 hb0 hab haneghb b₀).1 =
      bPathClass p q (v * b⁻¹) := congrArg Prod.fst hpairB₀
  have hcb₁ : (p20EdgeColor a b p q ha0 hb0 hab haneghb b₁).1 =
      bPathClass p q (v * b⁻¹ - 1) := by
    have heq : (v - b) * b⁻¹ = v * b⁻¹ - 1 := by
      calc
        (v - b) * b⁻¹ = v * b⁻¹ - b * b⁻¹ := by ring
        _ = v * b⁻¹ - 1 := by rw [hbInv]
    rw [← heq]
    exact congrArg Prod.fst hpairB₁
  have hca : (p20EdgeColor a b p q ha0 hb0 hab haneghb a₀).1 ≠
      (p20EdgeColor a b p q ha0 hb0 hab haneghb a₁).1 := by
    rw [hca₀, hca₁]
    exact aPathClass_toggle_away_from_square hp hpN hra hra1 hrap hrap1
  have hcb : (p20EdgeColor a b p q ha0 hb0 hab haneghb b₀).1 ≠
      (p20EdgeColor a b p q ha0 hb0 hab haneghb b₁).1 := by
    rw [hcb₀, hcb₁]
    exact bPathClass_toggle_away_from_square hq hqN hrb hrb1 hrbq hrbq1
  refine ⟨a₀, a₁, b₀, b₁, ?_, ?_, ?_, ?_, hca, hcb, ?_, ?_, ?_, ?_, ?_⟩
  · change v ∈ s(v, v + a)
    simp [Sym2.mem_iff]
  · change v ∈ s(v - a, v)
    simp [Sym2.mem_iff]
  · change v ∈ s(v, v + b)
    simp [Sym2.mem_iff]
  · change v ∈ s(v - b, v)
    simp [Sym2.mem_iff]
  · exact congrArg Prod.snd hpairA₀
  · exact congrArg Prod.snd hpairA₁
  · exact congrArg Prod.snd hpairB₀
  · exact congrArg Prod.snd hpairB₁
  · intro e hev
    rcases p20_incident_edge_cases a b ha0 hb0 hab haneghb e hev with h | h | h | h
    · left
      apply Subtype.ext
      simpa [a₀, p20_residual_edge_of_adj_not_square] using h
    · right; left
      apply Subtype.ext
      simpa [a₁, p20_residual_edge_of_adj_not_square] using h
    · right; right; left
      apply Subtype.ext
      simpa [b₀, p20_residual_edge_of_adj_not_square] using h
    · right; right; right
      apply Subtype.ext
      simpa [b₁, p20_residual_edge_of_adj_not_square] using h

private theorem p20_zero_two_pattern
    (a b p q : ZMod n) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hab : a ≠ b) (haneghb : a ≠ -b) (ha2 : a ≠ -a) (hb2 : b ≠ -b)
    (haInv : a * a⁻¹ = 1) (hbInv : b * b⁻¹ = 1)
    (hp : 2 ≤ p.val) (hq : 2 ≤ q.val)
    (hpN : p.val + 2 ≤ n) (hqN : q.val + 2 ≤ n)
    (hpar : p.val % 2 = q.val % 2)
    (_hpdef : p = b * a⁻¹) (_hqdef : q = a * b⁻¹) :
    ∃ eA eB : GEdge (p20ResidualGraph a b),
      0 ∈ eA.val ∧ 0 ∈ eB.val ∧
      (p20EdgeColor a b p q ha0 hb0 hab haneghb eA).1 =
        (p20EdgeColor a b p q ha0 hb0 hab haneghb eB).1 ∧
      (p20EdgeColor a b p q ha0 hb0 hab haneghb eA).2 = false ∧
      (p20EdgeColor a b p q ha0 hb0 hab haneghb eB).2 = true ∧
      ∀ e, 0 ∈ e.val → e = eA ∨ e = eB := by
  classical
  have hsum : a + b ≠ 0 := by
    intro h
    apply haneghb
    calc
      a = (a + b) - b := by abel
      _ = 0 - b := by rw [h]
      _ = -b := by simp
  have hnotA : s(-a, 0) ∉ (squareEdges a b) := by
    intro h
    rcases (p20_Ain_square_iff a b ha0 hb0 hab haneghb ha2 0).mp (by simpa using h) with h | h
    · exact ha0 h.symm
    · exact hsum h.symm
  have hnotB : s(-b, 0) ∉ (squareEdges a b) := by
    intro h
    rcases (p20_Bin_square_iff a b ha0 hb0 hab haneghb hb2 0).mp (by simpa using h) with h | h
    · exact hb0 h.symm
    · exact hsum h.symm
  have hAdjA : (twoStepCirculant a b).Adj (-a) 0 := by
    convert p20_adj_a_step a b (-a) ha0 using 1
    simp
  have hAdjB : (twoStepCirculant a b).Adj (-b) 0 := by
    convert p20_adj_b_step a b (-b) hb0 using 1
    simp
  let eA := p20_residual_edge_of_adj_not_square a b ha0 hb0 hab haneghb hAdjA hnotA
  let eB := p20_residual_edge_of_adj_not_square a b ha0 hb0 hab haneghb hAdjB hnotB
  have hcoordA : (-a) * a⁻¹ = -1 := by
    calc
      (-a) * a⁻¹ = -(a * a⁻¹) := by ring
      _ = -1 := by rw [haInv]
  have hcoordB : (-b) * b⁻¹ = -1 := by
    calc
      (-b) * b⁻¹ = -(b * b⁻¹) := by ring
      _ = -1 := by rw [hbInv]
  have hcolorA : p20EdgeColor a b p q ha0 hb0 hab haneghb eA =
      (aPathClass p (-1), false) := by
    have he : eA.val = s(-a, (-a) + a) := by
      dsimp [eA, p20_residual_edge_of_adj_not_square]
      congr 1
      simp
    simpa [hcoordA] using p20EdgeColor_eq_a_repr (e := eA) (x := -a)
      ha2 ha0 hb0 hab haneghb he
  have hcolorB : p20EdgeColor a b p q ha0 hb0 hab haneghb eB =
      (bPathClass p q (-1), true) := by
    have he : eB.val = s(-b, (-b) + b) := by
      dsimp [eB, p20_residual_edge_of_adj_not_square]
      congr 1
      simp
    simpa [hcoordB] using p20EdgeColor_eq_b_repr (e := eB) (x := -b)
      hb2 ha0 hb0 hab haneghb he
  obtain ⟨_, _, _, hAlign3⟩ :=
    stepPath_terminal_alignment p q hp hq hpN hqN hpar
  refine ⟨eA, eB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 0 ∈ s(-a, 0)
    simp [Sym2.mem_iff]
  · change 0 ∈ s(-b, 0)
    simp [Sym2.mem_iff]
  · rw [hcolorA, hcolorB, hAlign3]
  · exact congrArg Prod.snd hcolorA
  · exact congrArg Prod.snd hcolorB
  · intro e hev
    rcases p20_incident_edge_cases a b ha0 hb0 hab haneghb e hev with hAout | hAin | hBout | hBin
    · have hdel : e.val ∈ (squareEdges a b) := by
        simpa [hAout] using
          (p20_Aout_square_iff a b ha0 hb0 hab haneghb ha2 0).mpr (Or.inl rfl)
      exact False.elim ((p20_residual_edge_not_square a b ha0 hb0 hab haneghb e) hdel)
    · left
      apply Subtype.ext
      simpa [eA, p20_residual_edge_of_adj_not_square] using hAin
    · have hdel : e.val ∈ (squareEdges a b) := by
        simpa [hBout] using
          (p20_Bout_square_iff a b ha0 hb0 hab haneghb hb2 0).mpr (Or.inl rfl)
      exact False.elim ((p20_residual_edge_not_square a b ha0 hb0 hab haneghb e) hdel)
    · right
      apply Subtype.ext
      simpa [eB, p20_residual_edge_of_adj_not_square] using hBin

private theorem p20_a_two_pattern
    (a b p q : ZMod n) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hab : a ≠ b) (haneghb : a ≠ -b) (ha2 : a ≠ -a) (hb2 : b ≠ -b)
    (haInv : a * a⁻¹ = 1) (hbInv : b * b⁻¹ = 1)
    (hp : 2 ≤ p.val) (hq : 2 ≤ q.val)
    (hpN : p.val + 2 ≤ n) (hqN : q.val + 2 ≤ n)
    (hpar : p.val % 2 = q.val % 2)
    (_hpdef : p = b * a⁻¹) (hqdef : q = a * b⁻¹) :
    ∃ eA eB : GEdge (p20ResidualGraph a b),
      a ∈ eA.val ∧ a ∈ eB.val ∧
      (p20EdgeColor a b p q ha0 hb0 hab haneghb eA).1 =
        (p20EdgeColor a b p q ha0 hb0 hab haneghb eB).1 ∧
      (p20EdgeColor a b p q ha0 hb0 hab haneghb eA).2 = false ∧
      (p20EdgeColor a b p q ha0 hb0 hab haneghb eB).2 = true ∧
      ∀ e, a ∈ e.val → e = eA ∨ e = eB := by
  classical
  have hnotA : s(a, a + a) ∉ (squareEdges a b) := by
    intro h
    rcases (p20_Aout_square_iff a b ha0 hb0 hab haneghb ha2 a).mp h with h | h
    · exact ha0 h
    · exact hab h
  have hnotB : s(a - b, a) ∉ (squareEdges a b) := by
    intro h
    rcases (p20_Bin_square_iff a b ha0 hb0 hab haneghb hb2 a).mp h with h | h
    · exact hab h
    · apply hb0
      calc
        b = (a + b) - a := by abel
        _ = 0 := by rw [← h]; simp
  have hAdjA : (twoStepCirculant a b).Adj a (a + a) := p20_adj_a_step a b a ha0
  have hAdjB : (twoStepCirculant a b).Adj (a - b) a := by
    convert p20_adj_b_step a b (a - b) hb0 using 1
    simp
  let eA := p20_residual_edge_of_adj_not_square a b ha0 hb0 hab haneghb hAdjA hnotA
  let eB := p20_residual_edge_of_adj_not_square a b ha0 hb0 hab haneghb hAdjB hnotB
  have hcoordA : a * a⁻¹ = 1 := haInv
  have hcoordB : (a - b) * b⁻¹ = q - 1 := by
    calc
      (a - b) * b⁻¹ = a * b⁻¹ - b * b⁻¹ := by ring
      _ = q - 1 := by rw [hqdef, hbInv]
  have hcolorA : p20EdgeColor a b p q ha0 hb0 hab haneghb eA =
      (aPathClass p 1, false) := by
    simpa [hcoordA] using p20EdgeColor_eq_a_repr (e := eA) (x := a)
      ha2 ha0 hb0 hab haneghb rfl
  have hreprB : eB.val = s(a - b, (a - b) + b) := by
    dsimp [eB, p20_residual_edge_of_adj_not_square]
    congr 1
    simp
  have hcolorB : p20EdgeColor a b p q ha0 hb0 hab haneghb eB =
      (bPathClass p q (q - 1), true) := by
    simpa [hcoordB] using p20EdgeColor_eq_b_repr (e := eB) (x := a - b)
      hb2 ha0 hb0 hab haneghb hreprB
  obtain ⟨halign, _, _, _⟩ := stepPath_terminal_alignment p q hp hq hpN hqN hpar
  refine ⟨eA, eB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change a ∈ s(a, a + a)
    simp [Sym2.mem_iff]
  · change a ∈ s(a - b, a)
    simp [Sym2.mem_iff]
  · rw [hcolorA, hcolorB, halign]
  · exact congrArg Prod.snd hcolorA
  · exact congrArg Prod.snd hcolorB
  · intro e hev
    rcases p20_incident_edge_cases a b ha0 hb0 hab haneghb e hev with hAout | hAin | hBout | hBin
    · left
      apply Subtype.ext
      simpa [eA, p20_residual_edge_of_adj_not_square] using hAout
    · have hdel : e.val ∈ (squareEdges a b) := by
        simpa [hAin] using
          (p20_Ain_square_iff a b ha0 hb0 hab haneghb ha2 a).mpr (Or.inl rfl)
      exact False.elim ((p20_residual_edge_not_square a b ha0 hb0 hab haneghb e) hdel)
    · have hdel : e.val ∈ (squareEdges a b) := by
        simpa [hBout] using
          (p20_Bout_square_iff a b ha0 hb0 hab haneghb hb2 a).mpr (Or.inr rfl)
      exact False.elim ((p20_residual_edge_not_square a b ha0 hb0 hab haneghb e) hdel)
    · right
      apply Subtype.ext
      simpa [eB, p20_residual_edge_of_adj_not_square] using hBin

private theorem p20_b_two_pattern
    (a b p q : ZMod n) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hab : a ≠ b) (haneghb : a ≠ -b) (ha2 : a ≠ -a) (hb2 : b ≠ -b)
    (haInv : a * a⁻¹ = 1) (hbInv : b * b⁻¹ = 1)
    (hp : 2 ≤ p.val) (hq : 2 ≤ q.val)
    (hpN : p.val + 2 ≤ n) (hqN : q.val + 2 ≤ n)
    (hpar : p.val % 2 = q.val % 2)
    (hpdef : p = b * a⁻¹) (_hqdef : q = a * b⁻¹) :
    ∃ eA eB : GEdge (p20ResidualGraph a b),
      b ∈ eA.val ∧ b ∈ eB.val ∧
      (p20EdgeColor a b p q ha0 hb0 hab haneghb eA).1 =
        (p20EdgeColor a b p q ha0 hb0 hab haneghb eB).1 ∧
      (p20EdgeColor a b p q ha0 hb0 hab haneghb eA).2 = false ∧
      (p20EdgeColor a b p q ha0 hb0 hab haneghb eB).2 = true ∧
      ∀ e, b ∈ e.val → e = eA ∨ e = eB := by
  classical
  have hnotA : s(b - a, b) ∉ (squareEdges a b) := by
    intro h
    rcases (p20_Ain_square_iff a b ha0 hb0 hab haneghb ha2 b).mp (by simpa using h) with h | h
    · exact hab h.symm
    · apply ha0
      calc
        a = (a + b) - b := by abel
        _ = 0 := by rw [← h]; simp
  have hnotB : s(b, b + b) ∉ (squareEdges a b) := by
    intro h
    rcases (p20_Bout_square_iff a b ha0 hb0 hab haneghb hb2 b).mp h with h | h
    · exact hb0 h
    · exact hab h.symm
  have hAdjA : (twoStepCirculant a b).Adj (b - a) b := by
    convert p20_adj_a_step a b (b - a) ha0 using 1
    simp
  have hAdjB : (twoStepCirculant a b).Adj b (b + b) := p20_adj_b_step a b b hb0
  let eA := p20_residual_edge_of_adj_not_square a b ha0 hb0 hab haneghb hAdjA hnotA
  let eB := p20_residual_edge_of_adj_not_square a b ha0 hb0 hab haneghb hAdjB hnotB
  have hcoordA : (b - a) * a⁻¹ = p - 1 := by
    calc
      (b - a) * a⁻¹ = b * a⁻¹ - a * a⁻¹ := by ring
      _ = p - 1 := by rw [hpdef, haInv]
  have hcoordB : b * b⁻¹ = 1 := hbInv
  have hreprA : eA.val = s(b - a, (b - a) + a) := by
    dsimp [eA, p20_residual_edge_of_adj_not_square]
    congr 1
    simp
  have hcolorA : p20EdgeColor a b p q ha0 hb0 hab haneghb eA =
      (aPathClass p (p - 1), false) := by
    simpa [hcoordA] using p20EdgeColor_eq_a_repr (e := eA) (x := b - a)
      ha2 ha0 hb0 hab haneghb hreprA
  have hcolorB : p20EdgeColor a b p q ha0 hb0 hab haneghb eB =
      (bPathClass p q 1, true) := by
    simpa [hcoordB] using p20EdgeColor_eq_b_repr (e := eB) (x := b)
      hb2 ha0 hb0 hab haneghb rfl
  obtain ⟨_, halign, _, _⟩ := stepPath_terminal_alignment p q hp hq hpN hqN hpar
  refine ⟨eA, eB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change b ∈ s(b - a, b)
    simp [Sym2.mem_iff]
  · change b ∈ s(b, b + b)
    simp [Sym2.mem_iff]
  · rw [hcolorA, hcolorB, halign]
  · exact congrArg Prod.snd hcolorA
  · exact congrArg Prod.snd hcolorB
  · intro e hev
    rcases p20_incident_edge_cases a b ha0 hb0 hab haneghb e hev with hAout | hAin | hBout | hBin
    · have hdel : e.val ∈ (squareEdges a b) := by
        simpa [hAout] using
          (p20_Aout_square_iff a b ha0 hb0 hab haneghb ha2 b).mpr (Or.inr rfl)
      exact False.elim ((p20_residual_edge_not_square a b ha0 hb0 hab haneghb e) hdel)
    · left
      apply Subtype.ext
      simpa [eA, p20_residual_edge_of_adj_not_square] using hAin
    · right
      apply Subtype.ext
      simpa [eB, p20_residual_edge_of_adj_not_square] using hBout
    · have hdel : e.val ∈ (squareEdges a b) := by
        simpa [hBin] using
          (p20_Bin_square_iff a b ha0 hb0 hab haneghb hb2 b).mpr (Or.inl rfl)
      exact False.elim ((p20_residual_edge_not_square a b ha0 hb0 hab haneghb e) hdel)

private theorem p20_sum_two_pattern
    (a b p q : ZMod n) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hab : a ≠ b) (haneghb : a ≠ -b) (ha2 : a ≠ -a) (hb2 : b ≠ -b)
    (haInv : a * a⁻¹ = 1) (hbInv : b * b⁻¹ = 1)
    (hp : 2 ≤ p.val) (hq : 2 ≤ q.val)
    (hpN : p.val + 2 ≤ n) (hqN : q.val + 2 ≤ n)
    (hpar : p.val % 2 = q.val % 2)
    (hpdef : p = b * a⁻¹) (hqdef : q = a * b⁻¹) :
    ∃ eA eB : GEdge (p20ResidualGraph a b),
      a + b ∈ eA.val ∧ a + b ∈ eB.val ∧
      (p20EdgeColor a b p q ha0 hb0 hab haneghb eA).1 =
        (p20EdgeColor a b p q ha0 hb0 hab haneghb eB).1 ∧
      (p20EdgeColor a b p q ha0 hb0 hab haneghb eA).2 = false ∧
      (p20EdgeColor a b p q ha0 hb0 hab haneghb eB).2 = true ∧
      ∀ e, a + b ∈ e.val → e = eA ∨ e = eB := by
  classical
  have hsum : a + b ≠ 0 := by
    intro h
    apply haneghb
    calc
      a = (a + b) - b := by abel
      _ = -b := by rw [h]; simp
  have hnotA : s(a + b, (a + b) + a) ∉
      (squareEdges a b) := by
    intro h
    rcases (p20_Aout_square_iff a b ha0 hb0 hab haneghb ha2 (a + b)).mp h with h | h
    · exact hsum h
    · apply ha0
      calc
        a = (a + b) - b := by abel
        _ = 0 := by rw [h]; simp
  have hnotB : s(a + b, (a + b) + b) ∉
      (squareEdges a b) := by
    intro h
    rcases (p20_Bout_square_iff a b ha0 hb0 hab haneghb hb2 (a + b)).mp h with h | h
    · exact hsum h
    · apply hb0
      calc
        b = (a + b) - a := by abel
        _ = 0 := by rw [h]; simp
  have hAdjA : (twoStepCirculant a b).Adj (a + b) ((a + b) + a) :=
    p20_adj_a_step a b (a + b) ha0
  have hAdjB : (twoStepCirculant a b).Adj (a + b) ((a + b) + b) :=
    p20_adj_b_step a b (a + b) hb0
  let eA := p20_residual_edge_of_adj_not_square a b ha0 hb0 hab haneghb hAdjA hnotA
  let eB := p20_residual_edge_of_adj_not_square a b ha0 hb0 hab haneghb hAdjB hnotB
  have hcoordA : (a + b) * a⁻¹ = p + 1 := by
    calc
      (a + b) * a⁻¹ = a * a⁻¹ + b * a⁻¹ := by ring
      _ = p + 1 := by rw [haInv, hpdef]; ac_rfl
  have hcoordB : (a + b) * b⁻¹ = q + 1 := by
    calc
      (a + b) * b⁻¹ = a * b⁻¹ + b * b⁻¹ := by ring
      _ = q + 1 := by rw [hqdef, hbInv]
  have hcolorA : p20EdgeColor a b p q ha0 hb0 hab haneghb eA =
      (aPathClass p (p + 1), false) := by
    simpa [hcoordA] using p20EdgeColor_eq_a_repr (e := eA) (x := a + b)
      ha2 ha0 hb0 hab haneghb rfl
  have hcolorB : p20EdgeColor a b p q ha0 hb0 hab haneghb eB =
      (bPathClass p q (q + 1), true) := by
    simpa [hcoordB] using p20EdgeColor_eq_b_repr (e := eB) (x := a + b)
      hb2 ha0 hb0 hab haneghb rfl
  obtain ⟨_, _, halign, _⟩ := stepPath_terminal_alignment p q hp hq hpN hqN hpar
  refine ⟨eA, eB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change a + b ∈ s(a + b, (a + b) + a)
    simp [Sym2.mem_iff]
  · change a + b ∈ s(a + b, (a + b) + b)
    simp [Sym2.mem_iff]
  · rw [hcolorA, hcolorB, halign]
  · exact congrArg Prod.snd hcolorA
  · exact congrArg Prod.snd hcolorB
  · intro e hev
    rcases p20_incident_edge_cases a b ha0 hb0 hab haneghb e hev with hAout | hAin | hBout | hBin
    · left
      apply Subtype.ext
      simpa [eA, p20_residual_edge_of_adj_not_square] using hAout
    · have hdel : e.val ∈ (squareEdges a b) := by
        simpa [hAin] using
          (p20_Ain_square_iff a b ha0 hb0 hab haneghb ha2 (a + b)).mpr (Or.inr rfl)
      exact False.elim ((p20_residual_edge_not_square a b ha0 hb0 hab haneghb e) hdel)
    · right
      apply Subtype.ext
      simpa [eB, p20_residual_edge_of_adj_not_square] using hBout
    · have hdel : e.val ∈ (squareEdges a b) := by
        simpa [hBin] using
          (p20_Bin_square_iff a b ha0 hb0 hab haneghb hb2 (a + b)).mpr (Or.inr rfl)
      exact False.elim ((p20_residual_edge_not_square a b ha0 hb0 hab haneghb e) hdel)

private theorem p20_native_local_patterns
    (a b p q : ZMod n) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hab : a ≠ b) (haneghb : a ≠ -b) (ha2 : a ≠ -a) (hb2 : b ≠ -b)
    (haInv : a * a⁻¹ = 1) (hbInv : b * b⁻¹ = 1)
    (hp : 2 ≤ p.val) (hq : 2 ≤ q.val)
    (hpN : p.val + 2 ≤ n) (hqN : q.val + 2 ≤ n)
    (hpar : p.val % 2 = q.val % 2)
    (hpdef : p = b * a⁻¹) (hqdef : q = a * b⁻¹) :
    ∀ v, (∃ a₀ a₁ b₀ b₁ : GEdge (p20ResidualGraph a b),
      v ∈ a₀.val ∧ v ∈ a₁.val ∧ v ∈ b₀.val ∧ v ∈ b₁.val ∧
      (p20EdgeColor a b p q ha0 hb0 hab haneghb a₀).1 ≠
        (p20EdgeColor a b p q ha0 hb0 hab haneghb a₁).1 ∧
      (p20EdgeColor a b p q ha0 hb0 hab haneghb b₀).1 ≠
        (p20EdgeColor a b p q ha0 hb0 hab haneghb b₁).1 ∧
      (p20EdgeColor a b p q ha0 hb0 hab haneghb a₀).2 = false ∧
      (p20EdgeColor a b p q ha0 hb0 hab haneghb a₁).2 = false ∧
      (p20EdgeColor a b p q ha0 hb0 hab haneghb b₀).2 = true ∧
      (p20EdgeColor a b p q ha0 hb0 hab haneghb b₁).2 = true ∧
      ∀ e, v ∈ e.val → e = a₀ ∨ e = a₁ ∨ e = b₀ ∨ e = b₁) ∨
    (∃ eA eB : GEdge (p20ResidualGraph a b),
      v ∈ eA.val ∧ v ∈ eB.val ∧
      (p20EdgeColor a b p q ha0 hb0 hab haneghb eA).1 =
        (p20EdgeColor a b p q ha0 hb0 hab haneghb eB).1 ∧
      (p20EdgeColor a b p q ha0 hb0 hab haneghb eA).2 = false ∧
      (p20EdgeColor a b p q ha0 hb0 hab haneghb eB).2 = true ∧
      ∀ e, v ∈ e.val → e = eA ∨ e = eB) := by
  intro v
  by_cases hv0 : v = 0
  · subst v
    exact Or.inr (p20_zero_two_pattern a b p q ha0 hb0 hab haneghb ha2 hb2
      haInv hbInv hp hq hpN hqN hpar hpdef hqdef)
  · by_cases hva : v = a
    · subst v
      exact Or.inr (p20_a_two_pattern a b p q ha0 hb0 hab haneghb ha2 hb2
        haInv hbInv hp hq hpN hqN hpar hpdef hqdef)
    · by_cases hvb : v = b
      · subst v
        exact Or.inr (p20_b_two_pattern a b p q ha0 hb0 hab haneghb ha2 hb2
          haInv hbInv hp hq hpN hqN hpar hpdef hqdef)
      · by_cases hvab : v = a + b
        · subst v
          exact Or.inr (p20_sum_two_pattern a b p q ha0 hb0 hab haneghb ha2 hb2
            haInv hbInv hp hq hpN hqN hpar hpdef hqdef)
        · exact Or.inl (p20_nonterminal_four_pattern a b p q ha0 hb0 hab haneghb
            ha2 hb2 haInv hbInv hp hq hpN hqN hpar hpdef hqdef
            hv0 hva hvb hvab)

private theorem p20_native_localECDColoring
    (a b p q : ZMod n) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hab : a ≠ b) (haneghb : a ≠ -b) (ha2 : a ≠ -a) (hb2 : b ≠ -b)
    (haInv : a * a⁻¹ = 1) (hbInv : b * b⁻¹ = 1)
    (hp : 2 ≤ p.val) (hq : 2 ≤ q.val)
    (hpN : p.val + 2 ≤ n) (hqN : q.val + 2 ≤ n)
    (hpar : p.val % 2 = q.val % 2)
    (hpdef : p = b * a⁻¹) (hqdef : q = a * b⁻¹) :
    LocalSub (p20ResidualGraph a b) 2
      (p20EdgeColor a b p q ha0 hb0 hab haneghb) := by
  exact localECDColoring_of_mixed_patterns
    (p20EdgeColor a b p q ha0 hb0 hab haneghb)
    (p20_native_local_patterns a b p q ha0 hb0 hab haneghb ha2 hb2
      haInv hbInv hp hq hpN hqN hpar hpdef hqdef)

private theorem p20_inverse_residue_bounds
    (a b : ZMod n) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hab : a ≠ b) (haneghb : a ≠ -b)
    (haInv : a * a⁻¹ = 1) (hbInv : b * b⁻¹ = 1) :
    2 ≤ (b * a⁻¹).val ∧ (b * a⁻¹).val + 2 ≤ n ∧
    2 ≤ (a * b⁻¹).val ∧ (a * b⁻¹).val + 2 ≤ n := by
  have hn1 : 1 < n := by
    have hpos := ZMod.val_pos.mpr ha0
    have hlt := ZMod.val_lt a
    omega
  have hp0 : b * a⁻¹ ≠ 0 := by
    intro hp
    apply hb0
    have h := congrArg (fun z : ZMod n => z * a) hp
    simpa [mul_assoc, mul_comm a⁻¹ a, haInv] using h
  have hq0 : a * b⁻¹ ≠ 0 := by
    intro hq
    apply ha0
    have h := congrArg (fun z : ZMod n => z * b) hq
    simpa [mul_assoc, mul_comm b⁻¹ b, hbInv] using h
  have hpne1 : b * a⁻¹ ≠ 1 := by
    intro hp
    apply hab
    exact (show b = a by calc
      b = b * (a⁻¹ * a) := by rw [mul_comm a⁻¹ a, haInv, mul_one]
      _ = (b * a⁻¹) * a := by ring
      _ = 1 * a := by rw [hp]
      _ = a := by simp).symm
  have hqne1 : a * b⁻¹ ≠ 1 := by
    intro hq
    apply hab
    exact (show a = b by calc
      a = a * (b⁻¹ * b) := by rw [mul_comm b⁻¹ b, hbInv, mul_one]
      _ = (a * b⁻¹) * b := by ring
      _ = 1 * b := by rw [hq]
      _ = b := by simp)
  have hpneN : b * a⁻¹ ≠ -1 := by
    intro hp
    have hba : b = -a := by
      calc
        b = b * (a⁻¹ * a) := by rw [mul_comm a⁻¹ a, haInv, mul_one]
        _ = (b * a⁻¹) * a := by ring
        _ = -1 * a := by rw [hp]
        _ = -a := by simp
    apply haneghb
    rw [hba]
    simp
  have hqneN : a * b⁻¹ ≠ -1 := by
    intro hq
    apply haneghb
    exact (show a = -b by calc
      a = a * (b⁻¹ * b) := by rw [mul_comm b⁻¹ b, hbInv, mul_one]
      _ = (a * b⁻¹) * b := by ring
      _ = -1 * b := by rw [hq]
      _ = -b := by simp)
  have hpval1 : (b * a⁻¹).val ≠ 1 := by
    intro h
    exact hpne1 ((ZMod.val_eq_one hn1 _).mp h)
  have hqval1 : (a * b⁻¹).val ≠ 1 := by
    intro h
    exact hqne1 ((ZMod.val_eq_one hn1 _).mp h)
  have hpvalN : (b * a⁻¹).val ≠ n - 1 := by
    intro h
    have hns : n = (n - 1).succ := by omega
    have hvalneg : (-1 : ZMod n).val = n - 1 := by
      rw [hns, ZMod.val_neg_one]
      omega
    apply hpneN
    apply ZMod.val_injective
    rw [hvalneg]
    exact h
  have hqvalN : (a * b⁻¹).val ≠ n - 1 := by
    intro h
    have hns : n = (n - 1).succ := by omega
    have hvalneg : (-1 : ZMod n).val = n - 1 := by
      rw [hns, ZMod.val_neg_one]
      omega
    apply hqneN
    apply ZMod.val_injective
    rw [hvalneg]
    exact h
  constructor
  · have hpos := (ZMod.val_pos.mpr hp0)
    have hlt := ZMod.val_lt (b * a⁻¹)
    omega
  constructor
  · have hlt := ZMod.val_lt (b * a⁻¹)
    omega
  constructor
  · have hpos := (ZMod.val_pos.mpr hq0)
    have hlt := ZMod.val_lt (a * b⁻¹)
    omega
  · have hlt := ZMod.val_lt (a * b⁻¹)
    omega

omit [NeZero n] in
private theorem zmod_ne_neg_self_of_odd
    (hn : Odd n) {x : ZMod n} (hx : x ≠ 0) : x ≠ -x := by
  intro h
  have htwo : IsUnit (2 : ZMod n) :=
    (ZMod.isUnit_iff_coprime 2 n).2 hn.coprime_two_left
  have hmul : (2 : ZMod n) * x = 0 := by
    calc
      (2 : ZMod n) * x = x + x := by ring
      _ = x + -x := congrArg (fun y : ZMod n => x + y) h
      _ = 0 := by simp
  have hx0 : x = 0 := by
    apply (IsUnit.mul_left_inj htwo).mp
    simpa [mul_comm] using hmul
  exact hx hx0

private theorem distinct_steps_of_four_regular
    (a b : ZMod n) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hregular : ∀ v, (twoStepCirculant a b).degree v = 4) :
    a ≠ b ∧ a ≠ -b := by
  classical
  let G := twoStepCirculant a b
  have hcard : Fintype.card (G.neighborSet (0 : ZMod n)) = 4 := by
    rw [G.card_neighborSet_eq_degree 0]
    exact hregular 0
  constructor
  · intro hab
    have hxform : ∀ x : G.neighborSet (0 : ZMod n),
        x.val = a ∨ x.val = -a := by
      intro x
      have hx : x.val ∈ ({(0 : ZMod n) + a, 0 - a, 0 + b, 0 - b} : Set (ZMod n)) := by
        rw [← twoStepCirculant_neighborSet n a b ha0 hb0 0]
        exact x.property
      simpa [hab] using hx
    let f : G.neighborSet (0 : ZMod n) → Fin 2 :=
      fun x => if x.val = a then 0 else 1
    have hf : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      have hx := hxform x
      have hy := hxform y
      by_cases hxa : x.val = a <;> by_cases hya : y.val = a
      · exact hxa.trans hya.symm
      · have : False := by simp [f, hxa, hya] at hxy
        exact this.elim
      · have : False := by simp [f, hxa, hya] at hxy
        exact this.elim
      · rw [hx.resolve_left hxa, hy.resolve_left hya]
    have hle := Fintype.card_le_of_injective f hf
    have hle' : Fintype.card (G.neighborSet (0 : ZMod n)) ≤ 2 := by
      calc
        _ ≤ Fintype.card (Fin 2) := hle
        _ = 2 := by simp
    omega
  · intro haneghb
    have hxform : ∀ x : G.neighborSet (0 : ZMod n),
        x.val = a ∨ x.val = -a := by
      intro x
      have hx : x.val ∈ ({(0 : ZMod n) + a, 0 - a, 0 + b, 0 - b} : Set (ZMod n)) := by
        rw [← twoStepCirculant_neighborSet n a b ha0 hb0 0]
        exact x.property
      have hb : b = -a := by
        calc
          b = -(-b) := by simp
          _ = -a := by rw [haneghb]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with h | h | h | h
      · exact Or.inl (by simpa using h)
      · exact Or.inr (by simpa using h)
      · exact Or.inr (by simpa [hb] using h)
      · exact Or.inl (by simpa [hb] using h)
    let f : G.neighborSet (0 : ZMod n) → Fin 2 :=
      fun x => if x.val = a then 0 else 1
    have hf : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      have hx := hxform x
      have hy := hxform y
      by_cases hxa : x.val = a <;> by_cases hya : y.val = a
      · exact hxa.trans hya.symm
      · have : False := by simp [f, hxa, hya] at hxy
        exact this.elim
      · have : False := by simp [f, hxa, hya] at hxy
        exact this.elim
      · rw [hx.resolve_left hxa, hy.resolve_left hya]
    have hle := Fintype.card_le_of_injective f hf
    have hle' : Fintype.card (G.neighborSet (0 : ZMod n)) ≤ 2 := by
      calc
        _ ≤ Fintype.card (Fin 2) := hle
        _ = 2 := by simp
    omega


/-! ### The shared three-class colouring and the endpoint -/

open Graph

/-- The shared value of a `LocalSub` colouring on `Graph.ofSimpleGraph G`; edges outside `E(G)` get
the default value (they are never incident with a constrained edge). -/
noncomputable def sharedVal {V : Type*} (G : SimpleGraph V) {k : Nat} (f : GEdge G → Fin k × Bool)
    (e : Sym2 V) : ℕ × Bool := by
  classical
  exact if h : e ∈ G.edgeSet then (((f ⟨e, h⟩).1 : ℕ), (f ⟨e, h⟩).2) else (0, false)

/-- A `LocalSub` colouring of a simple graph gives a shared local ecd colouring of its shared graph. -/
theorem localSub_shared {V : Type*} (G : SimpleGraph V) {k : ℕ} {f : GEdge G → Fin k × Bool}
    (hf : LocalSub G k f) : MECD.LocalECDColoring (Graph.ofSimpleGraph G) k (sharedVal G f) := by
  classical
  obtain ⟨h1, h2⟩ := hf
  refine ⟨?_, ?_, ?_⟩
  · intro v e h hev hhv hne hcl hb
    obtain ⟨he, hve⟩ := (Graph.ofSimpleGraph_inc G).mp hev
    obtain ⟨hh, hvh⟩ := (Graph.ofSimpleGraph_inc G).mp hhv
    have hcl' : (f ⟨e, he⟩).1 = (f ⟨h, hh⟩).1 := by
      simp only [sharedVal, dite_eq_left he, dite_eq_left hh] at hcl
      exact Fin.ext hcl
    have hb' : (f ⟨e, he⟩).2 = (f ⟨h, hh⟩).2 := by
      simp only [sharedVal, dite_eq_left he, dite_eq_left hh] at hb
      exact hb
    exact h1 v ⟨e, he⟩ ⟨h, hh⟩ hve hvh (fun heq => hne (congrArg Subtype.val heq)) hcl' hb'
  · intro v e hev
    obtain ⟨he, hve⟩ := (Graph.ofSimpleGraph_inc G).mp hev
    obtain ⟨e', hve', hne, hcl⟩ := h2 v ⟨e, he⟩ hve
    refine ⟨e'.1, (Graph.ofSimpleGraph_inc G).mpr ⟨e'.2, hve'⟩,
      fun heq => hne (Subtype.ext heq), ?_⟩
    simp only [sharedVal, dite_eq_left e'.2, dite_eq_left he]
    exact congrArg Fin.val hcl
  · intro e he
    have he' : e ∈ G.edgeSet := he
    simp only [sharedVal, dite_eq_left he']
    exact (f ⟨e, he'⟩).1.isLt

/-- The bit of a square edge: `true` on the two `b`-steps `s(a, a+b)` and `s(b, 0)`, `false` on the
two `a`-steps `s(0, a)` and `s(a+b, b)`. Adjacent square edges have different bits. -/
def squareBit (a b : ZMod n) (e : Sym2 (ZMod n)) : Bool :=
  decide (e = s(a, a + b) ∨ e = s(b, 0))

omit [NeZero n] in
/-- Distinctness of the vertices `0, a, a+b, b` of the square. -/
private theorem square_vertices_ne {a b : ZMod n} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hab : a ≠ b) (haneghb : a ≠ -b) :
    (0 : ZMod n) ≠ a ∧ (0 : ZMod n) ≠ b ∧ (0 : ZMod n) ≠ a + b ∧ a ≠ a + b ∧ b ≠ a + b ∧
      a ≠ b ∧ a ≠ 0 ∧ b ≠ 0 := by
  refine ⟨fun h => ha0 h.symm, fun h => hb0 h.symm, fun h => haneghb ?_, fun h => hb0 ?_,
    fun h => ha0 ?_, hab, ha0, hb0⟩
  · exact eq_neg_of_add_eq_zero_left h.symm
  · linear_combination -h
  · linear_combination -h

omit [NeZero n] in
/-- The square edges are edges of the two-step circulant. -/
theorem square_mem_edgeSet {a b : ZMod n} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hab : a ≠ b) (haneghb : a ≠ -b) {e : Sym2 (ZMod n)} (he : e ∈ squareEdges a b) :
    e ∈ (twoStepCirculant a b).edgeSet := by
  obtain ⟨h0a, h0b, h0ab, hab1, hb1, hab2, ha0', hb0'⟩ := square_vertices_ne ha0 hb0 hab haneghb
  simp only [squareEdges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;> rw [SimpleGraph.mem_edgeSet]
  · exact twoStep_adj_iff.mpr ⟨h0a, Or.inr (Or.inr (Or.inl (by simp)))⟩
  · exact twoStep_adj_iff.mpr ⟨hab1, Or.inr (Or.inr (Or.inr (by ring)))⟩
  · exact twoStep_adj_iff.mpr ⟨fun h => ha0' (by linear_combination h), Or.inl (by ring)⟩
  · exact twoStep_adj_iff.mpr ⟨hb0', Or.inr (Or.inl (by simp))⟩

omit [NeZero n] in
/-- The bit of the edge `s(0, a)` is `false`. -/
theorem squareBit_zero_a {a b : ZMod n} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b)
    (haneghb : a ≠ -b) : squareBit a b s(0, a) = false := by
  unfold squareBit
  rw [decide_eq_false_iff_not]
  rintro (h | h)
  · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ha0 h1.symm
    · exact haneghb (eq_neg_of_add_eq_zero_left h1.symm)
  · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hb0 h1.symm
    · exact hab h2

omit [NeZero n] in
/-- The bit of the edge `s(a, a+b)` is `true`. -/
theorem squareBit_a_ab (a b : ZMod n) : squareBit a b s(a, a + b) = true := by
  unfold squareBit
  exact decide_eq_true (Or.inl rfl)

omit [NeZero n] in
/-- The bit of the edge `s(a+b, b)` is `false`. -/
theorem squareBit_ab_b {a b : ZMod n} (_ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b)
    (haneghb : a ≠ -b) : squareBit a b s(a + b, b) = false := by
  unfold squareBit
  rw [decide_eq_false_iff_not]
  rintro (h | h)
  · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hb0 (by linear_combination h1)
    · exact hab h2.symm
  · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hb0 h2
    · exact haneghb (eq_neg_of_add_eq_zero_left h1)

omit [NeZero n] in
/-- The bit of the edge `s(b, 0)` is `true`. -/
theorem squareBit_b_zero (a b : ZMod n) : squareBit a b s(b, 0) = true := by
  unfold squareBit
  exact decide_eq_true (Or.inr rfl)

omit [NeZero n] in
/-- Two distinct square edges through a common vertex carry different bits. -/
theorem square_bits_differ {a b : ZMod n} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b)
    (haneghb : a ≠ -b) {v : ZMod n} {e h : Sym2 (ZMod n)} (he : e ∈ squareEdges a b)
    (hh : h ∈ squareEdges a b) (hve : v ∈ e) (hvh : v ∈ h) (hne : e ≠ h) :
    squareBit a b e ≠ squareBit a b h := by
  obtain ⟨h0a, h0b, h0ab, hab1, hb1, _hab2, _ha0', _hb0'⟩ :=
    square_vertices_ne ha0 hb0 hab haneghb
  simp only [squareEdges, Finset.mem_insert, Finset.mem_singleton] at he hh
  rcases he with rfl | rfl | rfl | rfl <;> rcases hh with rfl | rfl | rfl | rfl <;>
    rw [Sym2.mem_iff] at hve hvh
  all_goals first
    | exact absurd rfl hne
    | (rw [squareBit_zero_a ha0 hb0 hab haneghb, squareBit_a_ab]; exact by decide)
    | (rw [squareBit_zero_a ha0 hb0 hab haneghb, squareBit_b_zero]; exact by decide)
    | (rw [squareBit_a_ab, squareBit_ab_b ha0 hb0 hab haneghb]; exact by decide)
    | (rw [squareBit_ab_b ha0 hb0 hab haneghb, squareBit_b_zero]; exact by decide)
    | (exfalso
       rcases hve with hv1 | hv1 <;> rcases hvh with hw1 | hw1 <;>
         first
           | exact hab (hv1.symm.trans hw1)
           | exact hab (hv1.symm.trans hw1).symm
           | exact h0ab (hv1.symm.trans hw1)
           | exact h0ab (hv1.symm.trans hw1).symm
           | exact h0b (hv1.symm.trans hw1)
           | exact h0a (hv1.symm.trans hw1)
           | exact hab1 (hv1.symm.trans hw1)
           | exact hb1 (hv1.symm.trans hw1)
           | exact ha0 (by linear_combination hv1.symm.trans hw1)
           | exact hb0 (by linear_combination hv1.symm.trans hw1)
           )

omit [NeZero n] in
/-- Every square edge through a vertex has a partner square edge through the same vertex, with the
other bit. -/
theorem square_partner {a b : ZMod n} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b)
    (haneghb : a ≠ -b) {v : ZMod n} {e : Sym2 (ZMod n)} (he : e ∈ squareEdges a b)
    (hve : v ∈ e) :
    ∃ h, h ∈ squareEdges a b ∧ v ∈ h ∧ squareBit a b h ≠ squareBit a b e := by
  simp only [squareEdges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;> rw [Sym2.mem_iff] at hve <;>
    rcases hve with hv | hv <;> rw [hv]
  · exact ⟨s(b, 0), by simp only [squareEdges, Finset.mem_insert, Finset.mem_singleton]; tauto,
      Sym2.mem_mk_right _ _, by rw [squareBit_b_zero, squareBit_zero_a ha0 hb0 hab haneghb]; decide⟩
  · exact ⟨s(a, a + b), by simp only [squareEdges, Finset.mem_insert, Finset.mem_singleton]; tauto,
      Sym2.mem_mk_left _ _, by rw [squareBit_a_ab, squareBit_zero_a ha0 hb0 hab haneghb]; decide⟩
  · exact ⟨s(0, a), by simp only [squareEdges, Finset.mem_insert, Finset.mem_singleton]; tauto,
      Sym2.mem_mk_right _ _, by rw [squareBit_zero_a ha0 hb0 hab haneghb, squareBit_a_ab]; decide⟩
  · exact ⟨s(a + b, b), by simp only [squareEdges, Finset.mem_insert, Finset.mem_singleton]; tauto,
      Sym2.mem_mk_left _ _, by rw [squareBit_ab_b ha0 hb0 hab haneghb, squareBit_a_ab]; decide⟩
  · exact ⟨s(a, a + b), by simp only [squareEdges, Finset.mem_insert, Finset.mem_singleton]; tauto,
      Sym2.mem_mk_right _ _, by rw [squareBit_a_ab, squareBit_ab_b ha0 hb0 hab haneghb]; decide⟩
  · exact ⟨s(b, 0), by simp only [squareEdges, Finset.mem_insert, Finset.mem_singleton]; tauto,
      Sym2.mem_mk_left _ _, by rw [squareBit_b_zero, squareBit_ab_b ha0 hb0 hab haneghb]; decide⟩
  · exact ⟨s(a + b, b), by simp only [squareEdges, Finset.mem_insert, Finset.mem_singleton]; tauto,
      Sym2.mem_mk_right _ _, by rw [squareBit_ab_b ha0 hb0 hab haneghb, squareBit_b_zero]; decide⟩
  · exact ⟨s(0, a), by simp only [squareEdges, Finset.mem_insert, Finset.mem_singleton]; tauto,
      Sym2.mem_mk_left _ _, by rw [squareBit_zero_a ha0 hb0 hab haneghb, squareBit_b_zero]; decide⟩

omit [NeZero n] in
/-- The three-class colouring of the two-step circulant: the residual two-class colouring off the
square, and the square as the third class with the bits `squareBit`. -/
private theorem three_colouring_of_residual {a b : ZMod n} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b)
    (haneghb : a ≠ -b) (g : Sym2 (ZMod n) → ℕ × Bool)
    (hg : MECD.LocalECDColoring (Graph.ofSimpleGraph (p20ResidualGraph a b)) 2 g) :
    MECD.LocalECDColoring (Graph.ofSimpleGraph (twoStepCirculant a b)) 3
      (fun e => if e ∈ squareEdges a b then (2, squareBit a b e) else g e) := by
  classical
  obtain ⟨g1, g2, g3⟩ := hg
  have hres : ∀ e, e ∈ (p20ResidualGraph a b).edgeSet →
      e ∈ (twoStepCirculant a b).edgeSet ∧ e ∉ squareEdges a b := by
    intro e he
    rw [p20ResidualGraph, SimpleGraph.edgeSet_deleteEdges] at he
    exact ⟨he.1, fun h => he.2 (Finset.mem_coe.mpr h)⟩
  have hres' : ∀ e, e ∈ (twoStepCirculant a b).edgeSet → e ∉ squareEdges a b →
      e ∈ (p20ResidualGraph a b).edgeSet := by
    intro e he hq
    rw [p20ResidualGraph, SimpleGraph.edgeSet_deleteEdges]
    exact ⟨he, fun h => hq (Finset.mem_coe.mp h)⟩
  refine ⟨?_, ?_, ?_⟩
  · intro v e h hev hhv hne hcl
    obtain ⟨he, hve⟩ := (Graph.ofSimpleGraph_inc _).mp hev
    obtain ⟨hh, hvh⟩ := (Graph.ofSimpleGraph_inc _).mp hhv
    intro hb
    by_cases hqe : e ∈ squareEdges a b <;> by_cases hqh : h ∈ squareEdges a b
    · have hb' : squareBit a b e = squareBit a b h := by simpa [hqe, hqh] using hb
      exact square_bits_differ ha0 hb0 hab haneghb hqe hqh hve hvh hne hb'
    · exfalso
      have hcl' : (2 : ℕ) = (g h).1 := by simpa [hqe, hqh] using hcl
      have := g3 h (hres' h hh hqh)
      omega
    · exfalso
      have hcl' : (g e).1 = (2 : ℕ) := by simpa [hqe, hqh] using hcl
      have := g3 e (hres' e he hqe)
      omega
    · have hcl' : (g e).1 = (g h).1 := by simpa [hqe, hqh] using hcl
      have hb' : (g e).2 = (g h).2 := by simpa [hqe, hqh] using hb
      exact g1 v e h ((Graph.ofSimpleGraph_inc _).mpr ⟨hres' e he hqe, hve⟩)
        ((Graph.ofSimpleGraph_inc _).mpr ⟨hres' h hh hqh, hvh⟩) hne hcl' hb'
  · intro v e hev
    obtain ⟨he, hve⟩ := (Graph.ofSimpleGraph_inc _).mp hev
    by_cases hqe : e ∈ squareEdges a b
    · obtain ⟨h, hhQ, hvh, hbits⟩ := square_partner ha0 hb0 hab haneghb hqe hve
      have hne : h ≠ e := fun heq => hbits (by rw [heq])
      refine ⟨h, (Graph.ofSimpleGraph_inc _).mpr
        ⟨square_mem_edgeSet ha0 hb0 hab haneghb hhQ, hvh⟩, hne, ?_⟩
      simp [hqe, hhQ]
    · obtain ⟨h, hinc, hne, hcl⟩ :=
        g2 v e ((Graph.ofSimpleGraph_inc _).mpr ⟨hres' e he hqe, hve⟩)
      obtain ⟨hhres, hvh⟩ := (Graph.ofSimpleGraph_inc _).mp hinc
      obtain ⟨hhE, hhQ⟩ := hres h hhres
      refine ⟨h, (Graph.ofSimpleGraph_inc _).mpr ⟨hhE, hvh⟩, hne, ?_⟩
      simpa [hqe, hhQ] using hcl
  · intro e he
    by_cases hqe : e ∈ squareEdges a b
    · simp [hqe]
    · simp only [ite_eq_right hqe]
      have := g3 e (hres' e he hqe)
      omega

/-- P20 on the shared graph (`thm:circulant-two-hamiltonian-cycles`): the two-step circulant
`C_n(a, b)` of odd order, 4-regular, with `a`, `b` units and `p ≡ b a⁻¹`, `q ≡ a b⁻¹` of equal parity,
has ecd index `3`. -/
theorem two_hamiltonian_isECDIndex (a b : ZMod n) (haUnit : IsUnit a) (hbUnit : IsUnit b)
    (hn : Odd n) (hregular : ∀ v, (twoStepCirculant a b).degree v = 4)
    (hpar : (b * a⁻¹).val % 2 = (a * b⁻¹).val % 2) :
    Graph.IsECDIndex (Graph.ofSimpleGraph (twoStepCirculant a b)) 3 := by
  classical
  have hlt := (twoStepCirculant a b).degree_lt_card_verts (0 : ZMod n)
  rw [hregular 0] at hlt
  have hn5 : 4 < n := by simpa only [ZMod.card] using hlt
  have hnontrivial : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega : n ≠ 1)
  have ha0 : a ≠ 0 := @IsUnit.ne_zero (ZMod n) inferInstance hnontrivial a haUnit
  have hb0 : b ≠ 0 := @IsUnit.ne_zero (ZMod n) inferInstance hnontrivial b hbUnit
  obtain ⟨hab, haneghb⟩ := distinct_steps_of_four_regular a b ha0 hb0 hregular
  have ha2 : a ≠ -a := zmod_ne_neg_self_of_odd hn ha0
  have hb2 : b ≠ -b := zmod_ne_neg_self_of_odd hn hb0
  have haInv := ZMod.mul_inv_of_unit a haUnit
  have hbInv := ZMod.mul_inv_of_unit b hbUnit
  obtain ⟨hp, hpN, hq, hqN⟩ := p20_inverse_residue_bounds a b ha0 hb0 hab haneghb haInv hbInv
  have hlocal := p20_native_localECDColoring a b (b * a⁻¹) (a * b⁻¹) ha0 hb0 hab haneghb ha2 hb2
    haInv hbInv hp hq hpN hqN hpar rfl rfl
  have hthree := three_colouring_of_residual ha0 hb0 hab haneghb _ (localSub_shared _ hlocal)
  have hK : Graph.HasKECD (Graph.ofSimpleGraph (twoStepCirculant a b)) 3 :=
    MECD.localECDColouringOn_implies_hasKECD (Set.toFinite _) hthree
  have hregular' : ∀ v, (Graph.ofSimpleGraph (twoStepCirculant a b)).degree v = 4 * 1 :=
    fun v => by rw [Graph.degree_ofSimpleGraph, hregular v]
  have hlower := MECD.ecdIndex_ge_halfDegree_add_one_of_odd_order_of_fourRegular
    (G := Graph.ofSimpleGraph (twoStepCirculant a b)) (r := 1) (by decide) (Set.toFinite _)
    (fun v _ => hregular' v) (by simpa using hn)
  refine ⟨hK, fun l hl => ?_⟩
  have hupper := Graph.ecdIndex_le_of_hasKECD hl
  rcases hlower with htop | hbound
  · rw [htop] at hupper
    have htople : (⊤ : ℕ∞) ≤ (l : ℕ∞) := hupper
    exact False.elim (ENat.natCast_ne_top l (le_antisymm htople le_top).symm)
  · have hbound' : ((3 : ℕ) : ℕ∞) ≤ (l : ℕ∞) := le_trans hbound hupper
    exact_mod_cast hbound'

/-- P20, moreover clause (`thm:circulant-two-hamiltonian-cycles`): under the hypotheses of
`two_hamiltonian_isECDIndex`, the shared graph of `C_n(a, b)` has a local ecd colouring with three
classes one of which consists exactly of the four edges of the 4-cycle `0, a, a+b, b`. -/
theorem two_hamiltonian_square_class (a b : ZMod n) (haUnit : IsUnit a) (hbUnit : IsUnit b)
    (hn : Odd n) (hregular : ∀ v, (twoStepCirculant a b).degree v = 4)
    (hpar : (b * a⁻¹).val % 2 = (a * b⁻¹).val % 2) :
    ∃ f : Sym2 (ZMod n) → ℕ × Bool,
      MECD.LocalECDColoring (Graph.ofSimpleGraph (twoStepCirculant a b)) 3 f ∧
      ∀ e ∈ (twoStepCirculant a b).edgeSet,
        ((f e).1 = 2 ↔ e ∈ ({s(0, a), s(a, a + b), s(a + b, b), s(b, 0)} : Finset (Sym2 (ZMod n)))) := by
  classical
  have hlt := (twoStepCirculant a b).degree_lt_card_verts (0 : ZMod n)
  rw [hregular 0] at hlt
  have hn5 : 4 < n := by simpa only [ZMod.card] using hlt
  have hnontrivial : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega : n ≠ 1)
  have ha0 : a ≠ 0 := @IsUnit.ne_zero (ZMod n) inferInstance hnontrivial a haUnit
  have hb0 : b ≠ 0 := @IsUnit.ne_zero (ZMod n) inferInstance hnontrivial b hbUnit
  obtain ⟨hab, haneghb⟩ := distinct_steps_of_four_regular a b ha0 hb0 hregular
  have ha2 : a ≠ -a := zmod_ne_neg_self_of_odd hn ha0
  have hb2 : b ≠ -b := zmod_ne_neg_self_of_odd hn hb0
  have haInv := ZMod.mul_inv_of_unit a haUnit
  have hbInv := ZMod.mul_inv_of_unit b hbUnit
  obtain ⟨hp, hpN, hq, hqN⟩ := p20_inverse_residue_bounds a b ha0 hb0 hab haneghb haInv hbInv
  have hlocal := p20_native_localECDColoring a b (b * a⁻¹) (a * b⁻¹) ha0 hb0 hab haneghb ha2 hb2
    haInv hbInv hp hq hpN hqN hpar rfl rfl
  have hg := localSub_shared _ hlocal
  refine ⟨_, three_colouring_of_residual ha0 hb0 hab haneghb _ hg, fun e he => ?_⟩
  by_cases hsq : e ∈ squareEdges a b
  · rw [ite_eq_left hsq]
    exact ⟨fun _ => hsq, fun _ => rfl⟩
  · rw [ite_eq_right hsq]
    have hres : e ∈ (p20ResidualGraph a b).edgeSet := by
      rw [p20ResidualGraph, SimpleGraph.edgeSet_deleteEdges]
      exact ⟨he, fun h => hsq (Finset.mem_coe.mp h)⟩
    have hbd := hg.2.2 e hres
    constructor
    · intro h2
      omega
    · intro h
      exact absurd h hsq

end MECD.CirculantTwoHamiltonian
