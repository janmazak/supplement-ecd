module

public import MECD.ColoringCharacterization
public import MECD.RegularOddOrderECD
public import MECD.TwoStepCirculantDegree
public import MECD.SharedLemmas.SharedLemmasE5i
public import MECD.LocalECDFin
public import MECD.SharedLemmas.SharedLemmasE5fSimpleDegree
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Common
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Abel

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-! Direct periodic-strip colorings for the odd circulants C_n(1,2) and
C_n(1,3). The tables below are the literal step-edge labels in the paper's
base and extension strips; entries at the end of each block are its right
incidence vertices. -/

namespace MECD.CirculantStrips

open Graph

open SimpleGraph

private abbrev StripLabel := Fin 6

private def labelCode (l : Nat) : StripLabel :=
  ⟨(l + 5) % 6, Nat.mod_lt _ (by decide)⟩

private def labelPair (c : StripLabel) : Fin 3 × Bool :=
  (⟨c.val / 2, by have := c.isLt; omega⟩, decide (c.val % 2 = 1))

private def base12 (n : Nat) : Nat := if n % 4 = 3 then 7 else 9

private def base12Step1 (b i : Nat) : Nat :=
  if b = 7 then ([5, 4, 1, 4, 1, 5, 4] : List Nat).getD i 4
  else ([3, 4, 6, 4, 1, 4, 1, 5, 4] : List Nat).getD i 4

private def base12Step2 (b i : Nat) : Nat :=
  if b = 7 then ([3, 3, 2, 2, 3, 6, 6] : List Nat).getD i 6
  else ([5, 5, 3, 3, 2, 2, 3, 6, 6] : List Nat).getD i 6

private def ext12Step1 (i : Nat) : Nat := ([3, 4, 3, 4] : List Nat).getD i 4
private def ext12Step2 (i : Nat) : Nat := ([5, 5, 6, 6] : List Nat).getD i 6

private def step12Label1 (n i : Nat) : Nat :=
  let b := base12 n
  if i < b then base12Step1 b i else ext12Step1 ((i - b) % 4)

private def step12Label2 (n i : Nat) : Nat :=
  let b := base12 n
  if i < b then base12Step2 b i else ext12Step2 ((i - b) % 4)

private def base13 (n : Nat) : Nat :=
  if n % 6 = 1 then 7 else if n % 6 = 3 then 9 else 11

private def base13Step1 (b i : Nat) : Nat :=
  if b = 7 then ([1, 5, 3, 1, 3, 5, 3] : List Nat).getD i 3
  else if b = 9 then ([5, 1, 5, 1, 3, 1, 3, 5, 3] : List Nat).getD i 3
  else ([5, 1, 5, 1, 5, 1, 3, 5, 3, 5, 3] : List Nat).getD i 3

private def base13Step3 (b i : Nat) : Nat :=
  if b = 7 then ([2, 2, 4, 4, 4, 6, 6] : List Nat).getD i 6
  else if b = 9 then ([6, 2, 2, 2, 4, 4, 4, 6, 6] : List Nat).getD i 6
  else ([6, 2, 2, 2, 6, 6, 4, 4, 4, 6, 6] : List Nat).getD i 6

private def ext13Step1 (i : Nat) : Nat := ([5, 3, 5, 3, 5, 3] : List Nat).getD i 3
private def ext13Step3 (i : Nat) : Nat := ([6, 4, 4, 4, 6, 6] : List Nat).getD i 6

private def step13Label1 (n i : Nat) : Nat :=
  let b := base13 n
  if i < b then base13Step1 b i else ext13Step1 ((i - b) % 6)

private def step13Label3 (n i : Nat) : Nat :=
  let b := base13 n
  if i < b then base13Step3 b i else ext13Step3 ((i - b) % 6)

private def cyclicPrev (n d i : Nat) : Nat := (i + n - d) % n

private theorem cyclicPrev_eq {n d i : Nat} (hd : d ≤ n) (hi : i < n) :
    cyclicPrev n d i = if i < d then n + i - d else i - d := by
  unfold cyclicPrev
  by_cases hid : i < d
  · have hlt : i + n - d < n := by omega
    rw [ite_eq_left hid, Nat.mod_eq_of_lt hlt]
    omega
  · have hdecomp : i + n - d = (i - d) + n := by omega
    rw [ite_eq_right hid, hdecomp, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private def cyclicTuple (n d i : Nat) (one long : Nat → Nat) : Fin 4 → StripLabel :=
  fun j => labelCode (match j.val with
    | 0 => one i
    | 1 => one (cyclicPrev n 1 i)
    | 2 => long i
    | _ => long (cyclicPrev n d i))

private def cycleTuple12 (n i : Nat) : Fin 4 → StripLabel :=
  cyclicTuple n 2 i (step12Label1 n) (step12Label2 n)

private def cycleTuple13 (n i : Nat) : Fin 4 → StripLabel :=
  cyclicTuple n 3 i (step13Label1 n) (step13Label3 n)

abbrev circ12Graph (n : Nat) : SimpleGraph (ZMod n) :=
  SimpleGraph.circulantGraph ({(1 : ZMod n), 2} : Set (ZMod n))

private theorem circ12_adj_iff {n : Nat} {x y : ZMod n} :
    (circ12Graph n).Adj x y ↔
      x ≠ y ∧ (x - y = 1 ∨ x - y = 2 ∨ y - x = 1 ∨ y - x = 2) := by
  simp [circ12Graph, SimpleGraph.circulantGraph, SimpleGraph.fromRel_adj,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private def IsCirc12StepEdge {n : Nat} (d : ZMod n) (e : Sym2 (ZMod n)) : Prop :=
  ∃ x, e = s(x, x + d)

private theorem circ12_step_source_unique {n : Nat} {d : ZMod n}
    (hd : d ≠ -d) {x y : ZMod n}
    (h : s(x, x + d) = s(y, y + d)) : x = y := by
  rcases Sym2.eq_iff.mp h with ⟨hxy, _⟩ | ⟨hxy, hxa⟩
  · exact hxy
  · have hsum : d + d = 0 := by
      rw [hxy] at hxa
      linear_combination hxa
    have hneg : d = -d := by
      calc
        d = (d + d) - d := by abel
        _ = 0 - d := by rw [hsum]
        _ = -d := by simp
    exact (hd hneg).elim

private theorem circ12_edge_orientation {n : Nat} {e : Sym2 (ZMod n)}
    (he : e ∈ (circ12Graph n).edgeSet) :
    IsCirc12StepEdge 1 e ∨ IsCirc12StepEdge 2 e := by
  induction e using Sym2.inductionOn with
  | hf x y =>
    have hadj : (circ12Graph n).Adj x y := (circ12Graph n).mem_edgeSet.mp he
    rcases circ12_adj_iff.mp hadj with ⟨_, hxy | hxy | hxy | hxy⟩
    · have hsource : x = y + 1 := by
        calc x = (x - y) + y := by abel
          _ = 1 + y := by rw [hxy]
          _ = y + 1 := by ac_rfl
      exact Or.inl ⟨y, (Sym2.eq_iff).2 (Or.inr ⟨hsource, rfl⟩)⟩
    · have hsource : x = y + 2 := by
        calc x = (x - y) + y := by abel
          _ = 2 + y := by rw [hxy]
          _ = y + 2 := by ac_rfl
      exact Or.inr ⟨y, (Sym2.eq_iff).2 (Or.inr ⟨hsource, rfl⟩)⟩
    · have hsource : y = x + 1 := by
        calc y = (y - x) + x := by abel
          _ = 1 + x := by rw [hxy]
          _ = x + 1 := by ac_rfl
      exact Or.inl ⟨x, (Sym2.eq_iff).2 (Or.inl ⟨rfl, hsource⟩)⟩
    · have hsource : y = x + 2 := by
        calc y = (y - x) + x := by abel
          _ = 2 + x := by rw [hxy]
          _ = x + 2 := by ac_rfl
      exact Or.inr ⟨x, (Sym2.eq_iff).2 (Or.inl ⟨rfl, hsource⟩)⟩

private theorem zmod_small_ne_zero {n k : Nat} (hn : 7 ≤ n) (hk : 0 < k)
    (hk7 : k < 7) : (k : ZMod n) ≠ 0 := by
  intro h
  have hdvd : n ∣ k := (ZMod.natCast_eq_zero_iff k n).mp h
  have hle : n ≤ k := Nat.le_of_dvd (by omega) hdvd
  omega

private theorem circ12_step_nonself {n : Nat} (hn : 7 ≤ n) :
    (1 : ZMod n) ≠ -(1 : ZMod n) ∧ (2 : ZMod n) ≠ -(2 : ZMod n) := by
  constructor
  · intro h
    have hz : (2 : ZMod n) = 0 := by
      calc
        (2 : ZMod n) = 1 + 1 := by norm_num
        _ = 1 + -(1 : ZMod n) := congrArg (fun z : ZMod n => 1 + z) h
        _ = 0 := by abel
    exact (zmod_small_ne_zero (n := n) (k := 2) hn (by decide) (by decide)) hz
  · intro h
    have hz : (4 : ZMod n) = 0 := by
      calc
        (4 : ZMod n) = 2 + 2 := by norm_num
        _ = 2 + -(2 : ZMod n) := congrArg (fun z : ZMod n => 2 + z) h
        _ = 0 := by abel
    exact (zmod_small_ne_zero (n := n) (k := 4) hn (by decide) (by decide)) hz

private theorem circ12_step_disjoint {n : Nat} (hn : 7 ≤ n) {e : Sym2 (ZMod n)}
    (h1 : IsCirc12StepEdge 1 e) (h2 : IsCirc12StepEdge 2 e) : False := by
  obtain ⟨x, rfl⟩ := h1
  obtain ⟨y, h⟩ := h2
  rcases Sym2.eq_iff.mp h with ⟨hxy, hstep⟩ | ⟨hxy, hstep⟩
  · have heq : (1 : ZMod n) = 2 := by simpa [hxy] using hstep
    have hz : (1 : ZMod n) = 0 := by
      calc
        (1 : ZMod n) = 2 - 1 := by norm_num
        _ = 0 := by rw [heq]; norm_num
    exact (zmod_small_ne_zero (n := n) (k := 1) hn (by decide) (by decide)) (by simpa using hz)
  · have heq : (1 : ZMod n) = -(2 : ZMod n) := by
      have hsum : (1 : ZMod n) + 2 = 0 := by
        rw [hxy] at hstep
        linear_combination hstep
      calc
        (1 : ZMod n) = ((1 : ZMod n) + 2) - 2 := by abel
        _ = 0 - 2 := by rw [hsum]
        _ = -(2 : ZMod n) := by simp
    have hz : (3 : ZMod n) = 0 := by
      calc
        (3 : ZMod n) = 1 + 2 := by norm_num
        _ = -(2 : ZMod n) + 2 := by rw [heq]
        _ = 0 := by abel
    exact (zmod_small_ne_zero (n := n) (k := 3) hn (by decide) (by decide)) hz

private noncomputable def circ12Source {n : Nat} (d : ZMod n)
    (e : Sym2 (ZMod n)) : ZMod n := by
  classical
  exact if h : IsCirc12StepEdge d e then Classical.choose h else 0

private theorem circ12Source_spec {n : Nat} (d : ZMod n)
    (e : Sym2 (ZMod n)) (h : IsCirc12StepEdge d e) :
    e = s(circ12Source d e, circ12Source d e + d) := by
  unfold circ12Source
  rw [dite_eq_left h]
  exact Classical.choose_spec h

private theorem circ12Source_eq_of_repr {n : Nat} (d : ZMod n)
    (hd : d ≠ -d) (e : Sym2 (ZMod n)) {x : ZMod n}
    (h : IsCirc12StepEdge d e) (he : e = s(x, x + d)) :
    circ12Source d e = x := by
  apply circ12_step_source_unique hd
  calc
    s(circ12Source d e, circ12Source d e + d) = e :=
      (circ12Source_spec d e h).symm
    _ = s(x, x + d) := he

private noncomputable def circ12EdgeColor {n : Nat}
    (e : Sym2 (ZMod n)) : Fin 3 × Bool := by
  classical
  by_cases h : IsCirc12StepEdge 1 e
  · exact labelPair (labelCode (step12Label1 n (circ12Source 1 e).val))
  · exact labelPair (labelCode (step12Label2 n (circ12Source 2 e).val))

private theorem circ12EdgeColor_step1 {n : Nat} (hn : 7 ≤ n)
    (e : Sym2 (ZMod n)) {x : ZMod n}
    (he : e = s(x, x + 1)) :
    circ12EdgeColor e = labelPair (labelCode (step12Label1 n x.val)) := by
  have h : IsCirc12StepEdge 1 e := ⟨x, he⟩
  unfold circ12EdgeColor
  rw [dite_eq_left h]
  congr 2
  exact congrArg (step12Label1 n) (congrArg ZMod.val
    (circ12Source_eq_of_repr 1 (circ12_step_nonself hn).1 e h he))

private theorem circ12EdgeColor_step2 {n : Nat} (hn : 7 ≤ n)
    (e : Sym2 (ZMod n)) {x : ZMod n}
    (he : e = s(x, x + 2)) :
    circ12EdgeColor e = labelPair (labelCode (step12Label2 n x.val)) := by
  have h2 : IsCirc12StepEdge 2 e := ⟨x, he⟩
  have h1 : ¬ IsCirc12StepEdge 1 e := by
    intro h
    exact circ12_step_disjoint hn h h2
  unfold circ12EdgeColor
  rw [dite_eq_right h1]
  congr 2
  exact congrArg (step12Label2 n) (congrArg ZMod.val
    (circ12Source_eq_of_repr 2 (circ12_step_nonself hn).2 e h2 he))

private theorem circ12_incident_edge_cases {n : Nat} {v : ZMod n}
    {e : Sym2 (ZMod n)} (he : e ∈ (circ12Graph n).edgeSet) (hv : v ∈ e) :
    e = s(v, v + 1) ∨ e = s(v - 1, v) ∨
      e = s(v, v + 2) ∨ e = s(v - 2, v) := by
  rcases circ12_edge_orientation he with ⟨x, hx⟩ | ⟨x, hx⟩
  · rw [hx] at hv
    rcases Sym2.mem_iff.mp hv with hvx | hvx
    · left
      simpa [hvx] using hx
    · right
      left
      have hxv : x = v - 1 := by
        calc x = (x + 1) - 1 := by simp
          _ = v - 1 := by rw [hvx]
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
      have hxv : x = v - 2 := by
        calc x = (x + 2) - 2 := by simp
          _ = v - 2 := by rw [hvx]
      simpa [hxv] using hx

private theorem zmod_sub_val_cyclicPrev {n d i : Nat} [NeZero n]
    (hdpos : 0 < d) (hd : d < n) (hi : i < n) :
    (((i : ZMod n) - d).val) = cyclicPrev n d i := by
  have hd0 : (d : ZMod n) ≠ 0 := by
    intro h
    have hdiv : n ∣ d := (ZMod.natCast_eq_zero_iff d n).mp h
    have hle : n ≤ d := Nat.le_of_dvd hdpos hdiv
    omega
  set_option linter.style.haveILetI false in
    haveI : NeZero (d : ZMod n) := ⟨hd0⟩
  rw [sub_eq_add_neg, ZMod.val_add, ZMod.val_neg_of_ne_zero,
    ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hd]
  unfold cyclicPrev
  congr 1
  omega

private def circ12IncidentEdge {n : Nat} (v : ZMod n) (j : Fin 4) :
    Sym2 (ZMod n) :=
  if j.val = 0 then s(v, v + 1) else
  if j.val = 1 then s(v - 1, v) else
  if j.val = 2 then s(v, v + 2) else s(v - 2, v)

private theorem circ12IncidentEdge_mem {n : Nat} (hn : 7 ≤ n)
    (v : ZMod n) (j : Fin 4) : circ12IncidentEdge v j ∈ (circ12Graph n).edgeSet := by
  have h1 : (1 : ZMod n) ≠ 0 := by
    simpa using zmod_small_ne_zero (n := n) (k := 1) hn (by decide) (by decide)
  have h2 : (2 : ZMod n) ≠ 0 := by
    simpa using zmod_small_ne_zero (n := n) (k := 2) hn (by decide) (by decide)
  fin_cases j <;> apply (circ12Graph n).mem_edgeSet.mpr <;>
    apply circ12_adj_iff.mpr <;> simp_all

private theorem step12_ext_label1 {n b i r : Nat}
    (hbase : base12 n = b) (hib : b ≤ i) (hrem : (i - b) % 4 = r) :
    step12Label1 n i = ext12Step1 r := by
  unfold step12Label1
  rw [hbase]
  simp [not_lt.mpr hib, hrem]

private theorem step12_ext_label2 {n b i r : Nat}
    (hbase : base12 n = b) (hib : b ≤ i) (hrem : (i - b) % 4 = r) :
    step12Label2 n i = ext12Step2 r := by
  unfold step12Label2
  rw [hbase]
  simp [not_lt.mpr hib, hrem]

private theorem step12_base_label1 {n b i : Nat}
    (hbase : base12 n = b) (hib : i < b) :
    step12Label1 n i = base12Step1 b i := by
  simp [step12Label1, hbase, hib]

private theorem step12_base_label2 {n b i : Nat}
    (hbase : base12 n = b) (hib : i < b) :
    step12Label2 n i = base12Step2 b i := by
  simp [step12Label2, hbase, hib]

private theorem panel12_right_steps (b : Nat) (hb : b = 7 ∨ b = 9) :
    base12Step1 b (b - 1) = 4 ∧
    base12Step2 b (b - 2) = 6 ∧ base12Step2 b (b - 1) = 6 ∧
    ext12Step1 3 = 4 ∧ ext12Step2 2 = 6 ∧ ext12Step2 3 = 6 := by
  rcases hb with rfl | rfl <;> decide

private theorem panel13_right_steps (b : Nat) (hb : b = 7 ∨ b = 9 ∨ b = 11) :
    base13Step1 b (b - 1) = 3 ∧
    base13Step3 b (b - 3) = 4 ∧ base13Step3 b (b - 2) = 6 ∧
    base13Step3 b (b - 1) = 6 ∧
    ext13Step1 5 = 3 ∧ ext13Step3 3 = 4 ∧
    ext13Step3 4 = 6 ∧ ext13Step3 5 = 6 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem base12_decomposition {n : Nat} (hn : 7 ≤ n) (hodd : Odd n) :
    ∃ m, n = base12 n + 4 * m := by
  obtain ⟨q, hq⟩ := hodd
  have hres : n % 4 = 1 ∨ n % 4 = 3 := by omega
  rcases hres with hres | hres
  · have hb : base12 n = 9 := by simp [base12, hres]
    have hm : 4 ∣ n - 9 := by
      apply Nat.dvd_of_mod_eq_zero
      omega
    obtain ⟨m, hm⟩ := hm
    refine ⟨m, ?_⟩
    rw [hb]
    omega
  · have hb : base12 n = 7 := by simp [base12, hres]
    have hm : 4 ∣ n - 7 := by
      apply Nat.dvd_of_mod_eq_zero
      omega
    obtain ⟨m, hm⟩ := hm
    refine ⟨m, ?_⟩
    rw [hb]
    omega

private theorem base13_decomposition {n : Nat} (hn : 7 ≤ n) (hodd : Odd n) :
    ∃ m, n = base13 n + 6 * m := by
  obtain ⟨q, hq⟩ := hodd
  have hres : n % 6 = 1 ∨ n % 6 = 3 ∨ n % 6 = 5 := by omega
  rcases hres with hres | hres | hres
  · have hb : base13 n = 7 := by simp [base13, hres]
    have hm : 6 ∣ n - 7 := by
      apply Nat.dvd_of_mod_eq_zero
      omega
    obtain ⟨m, hm⟩ := hm
    refine ⟨m, ?_⟩
    rw [hb]
    omega
  · have hb : base13 n = 9 := by simp [base13, hres]
    have hm : 6 ∣ n - 9 := by
      apply Nat.dvd_of_mod_eq_zero
      omega
    obtain ⟨m, hm⟩ := hm
    refine ⟨m, ?_⟩
    rw [hb]
    omega
  · have hb : base13 n = 11 := by simp [base13, hres]
    have hm : 6 ∣ n - 11 := by
      apply Nat.dvd_of_mod_eq_zero
      omega
    obtain ⟨m, hm⟩ := hm
    refine ⟨m, ?_⟩
    rw [hb]
    omega

private def stripGood (xs : Fin 4 → StripLabel) : Prop :=
  (∀ i j, i ≠ j → (labelPair (xs i)).1 = (labelPair (xs j)).1 →
    (labelPair (xs i)).2 ≠ (labelPair (xs j)).2) ∧
  (∀ i, ∃ j, i ≠ j ∧ (labelPair (xs i)).1 = (labelPair (xs j)).1)

private def stripVertexTuple (d v : Nat) (one long : Nat → Nat)
    (leftOne leftLong : Nat → Nat) : Fin 4 → StripLabel := fun i =>
  labelCode (match i.val with
    | 0 => one v
    | 1 => if v = 0 then leftOne 0 else one (v - 1)
    | 2 => long v
    | _ => if v < d then leftLong v else long (v - d))

private def leftLong12 (_ : Nat) : Nat := 6
private def leftLong13 (v : Nat) : Nat := if v = 0 then 4 else 6

private theorem cycleTuple12_extension_eq {n b m q r : Nat}
    (hbase : base12 n = b) (hb : b = 7 ∨ b = 9)
    (hn : n = b + 4 * m) (hq : q < m) (hr : r < 4) :
    cycleTuple12 n (b + 4 * q + r) =
      stripVertexTuple 2 r ext12Step1 ext12Step2 (fun _ => 4) leftLong12 := by
  have hstep1 : base12Step1 b (b - 1) = 4 := by
    rcases hb with rfl | rfl <;> decide
  have hstep20 : base12Step2 b (b - 2) = 6 := by
    rcases hb with rfl | rfl <;> decide
  have hstep21 : base12Step2 b (b - 1) = 6 := by
    rcases hb with rfl | rfl <;> decide
  have hi : b + 4 * q + r < n := by omega
  have hp1 : cyclicPrev n 1 (b + 4 * q + r) = b + 4 * q + r - 1 := by
    rw [cyclicPrev_eq (by omega) hi]
    simp [show ¬ b + 4 * q + r < 1 by omega]
  have hp2 : cyclicPrev n 2 (b + 4 * q + r) = b + 4 * q + r - 2 := by
    rw [cyclicPrev_eq (by omega) hi]
    simp [show ¬ b + 4 * q + r < 2 by omega]
  have hout1 : step12Label1 n (b + 4 * q + r) = ext12Step1 r :=
    step12_ext_label1 hbase (by omega) (by omega)
  have hout2 : step12Label2 n (b + 4 * q + r) = ext12Step2 r :=
    step12_ext_label2 hbase (by omega) (by omega)
  have hin1 : step12Label1 n (b + 4 * q + r - 1) =
      if r = 0 then 4 else ext12Step1 (r - 1) := by
    by_cases hr0 : r = 0
    · subst r
      by_cases hq0 : q = 0
      · subst q
        have hidx : b + 4 * 0 + 0 - 1 = b - 1 := by omega
        rw [hidx, step12_base_label1 hbase (by omega)]
        exact hstep1
      · have hrem : (b + 4 * q + 0 - 1 - b) % 4 = 3 := by omega
        simpa [ext12Step1] using step12_ext_label1 hbase (by omega) hrem
    · have hrem : (b + 4 * q + r - 1 - b) % 4 = r - 1 := by omega
      have hlt : b ≤ b + 4 * q + r - 1 := by omega
      simpa [hr0] using step12_ext_label1 hbase hlt hrem
  have hin2 : step12Label2 n (b + 4 * q + r - 2) =
      if r < 2 then 6 else ext12Step2 (r - 2) := by
    by_cases hr0 : r = 0
    · subst r
      by_cases hq0 : q = 0
      · subst q
        have hidx : b + 4 * 0 + 0 - 2 = b - 2 := by omega
        rw [hidx, step12_base_label2 hbase (by omega)]
        exact hstep20
      · have hrem : (b + 4 * q + 0 - 2 - b) % 4 = 2 := by omega
        simpa [ext12Step2] using step12_ext_label2 hbase (by omega) hrem
    · by_cases hr1 : r = 1
      · subst r
        by_cases hq0 : q = 0
        · subst q
          have hidx : b + 4 * 0 + 1 - 2 = b - 1 := by omega
          rw [hidx, step12_base_label2 hbase (by omega)]
          exact hstep21
        · have hrem : (b + 4 * q + 1 - 2 - b) % 4 = 3 := by omega
          simpa [ext12Step2] using step12_ext_label2 hbase (by omega) hrem
      · have hrem : (b + 4 * q + r - 2 - b) % 4 = r - 2 := by omega
        have hlt : b ≤ b + 4 * q + r - 2 := by omega
        have hrge : 2 ≤ r := by omega
        simpa [ext12Step2, hr0, hr1, show ¬ r < 2 by omega] using
          step12_ext_label2 hbase hlt hrem
  apply funext
  intro j
  fin_cases j <;> simp [cycleTuple12, cyclicTuple, hp1, hp2,
    hout1, hout2, hin1, hin2, stripVertexTuple, labelCode, leftLong12]

private theorem step12Label1_last {n b m : Nat}
    (hbase : base12 n = b) (hb : b = 7 ∨ b = 9)
    (hn : n = b + 4 * m) (hm : 0 < m) : step12Label1 n (n - 1) = 4 := by
  have hstep : base12Step1 b (b - 1) = 4 := by
    rcases hb with rfl | rfl <;> decide
  have hrem : (n - 1 - b) % 4 = 3 := by omega
  simpa [ext12Step1] using step12_ext_label1 hbase (by omega) hrem

private theorem step12Label2_last {n b m : Nat}
    (hbase : base12 n = b)
    (hn : n = b + 4 * m) (hm : 0 < m) : step12Label2 n (n - 1) = 6 := by
  have hrem : (n - 1 - b) % 4 = 3 := by omega
  simpa [ext12Step2] using step12_ext_label2 hbase (by omega) hrem

private theorem step12Label2_penultimate {n b m : Nat}
    (hbase : base12 n = b) (hb : b = 7 ∨ b = 9)
    (hn : n = b + 4 * m) : step12Label2 n (n - 2) = 6 := by
  by_cases hm : m = 0
  · subst m
    have hidx : n - 2 = b - 2 := by omega
    rw [hidx, step12_base_label2 hbase (by omega)]
    rcases hb with rfl | rfl <;> decide
  · have hrem : (n - 2 - b) % 4 = 2 := by omega
    simpa [ext12Step2] using step12_ext_label2 hbase (by omega) hrem

private theorem cycleTuple12_base_eq {n b m : Nat}
    (hbase : base12 n = b) (hb : b = 7 ∨ b = 9)
    (hn : n = b + 4 * m) (i : Fin b) :
    cycleTuple12 n i.val = stripVertexTuple 2 i.val
      (base12Step1 b) (base12Step2 b) (fun _ => 4) leftLong12 := by
  have hp1 : cyclicPrev n 1 i.val = if i.val = 0 then n - 1 else i.val - 1 := by
    rw [cyclicPrev_eq (by omega) (by omega)]
    by_cases hi : i.val = 0
    · simp [hi]
    · have hnz : ¬ i.val < 1 := by omega
      simp [hi, hnz]
  have hp2 : cyclicPrev n 2 i.val =
      if i.val < 2 then n + i.val - 2 else i.val - 2 := by
    exact cyclicPrev_eq (by omega) (by omega)
  have hout1 : step12Label1 n i.val = base12Step1 b i.val :=
    step12_base_label1 hbase i.isLt
  have hout2 : step12Label2 n i.val = base12Step2 b i.val :=
    step12_base_label2 hbase i.isLt
  have hin1 : step12Label1 n (cyclicPrev n 1 i.val) =
      if i.val = 0 then 4 else base12Step1 b (i.val - 1) := by
    rw [hp1]
    by_cases hi : i.val = 0
    · simp only [ite_eq_left hi]
      by_cases hm : m = 0
      · subst m
        have hidx : n - 1 = b - 1 := by omega
        rw [hidx, step12_base_label1 hbase (by omega)]
        rcases hb with rfl | rfl <;> decide
      · rw [step12Label1_last hbase hb hn (by omega)]
    · simp only [ite_eq_right hi]
      rw [step12_base_label1 hbase (by omega)]
  have hin2 : step12Label2 n (cyclicPrev n 2 i.val) =
      if i.val < 2 then 6 else base12Step2 b (i.val - 2) := by
    rw [hp2]
    by_cases hi0 : i.val = 0
    · have hsmall : i.val < 2 := by omega
      simp only [ite_eq_left hsmall] at *
      have hidx : n + i.val - 2 = n - 2 := by omega
      rw [hidx, step12Label2_penultimate hbase hb hn]
    · by_cases hi1 : i.val = 1
      · have hsmall : i.val < 2 := by omega
        simp only [ite_eq_left hsmall] at *
        have hidx0 : n + i.val - 2 = n - 1 := by omega
        rw [hidx0]
        by_cases hm : m = 0
        · subst m
          have hidx : n - 1 = b - 1 := by omega
          rw [hidx, step12_base_label2 hbase (by omega)]
          rcases hb with rfl | rfl <;> decide
        · rw [step12Label2_last hbase hn (by omega)]
      · have hlarge : ¬ i.val < 2 := by omega
        simp only [ite_eq_right hlarge] at *
        rw [step12_base_label2 hbase (by omega)]
  apply funext
  intro j
  fin_cases j <;> simp [cycleTuple12, cyclicTuple, hout1, hout2,
    hin1, hin2, stripVertexTuple, labelCode, leftLong12]

private theorem panel12Base7_good :
    ∀ v : Fin 7, stripGood (stripVertexTuple 2 v.val
      (base12Step1 7) (base12Step2 7) (fun _ => 4) leftLong12) := by
  intro v
  fin_cases v <;> unfold stripGood <;> decide

private theorem panel12Base9_good :
    ∀ v : Fin 9, stripGood (stripVertexTuple 2 v.val
      (base12Step1 9) (base12Step2 9) (fun _ => 4) leftLong12) := by
  intro v
  fin_cases v <;> unfold stripGood <;> decide

private theorem panel12Extension_good :
    ∀ v : Fin 4, stripGood (stripVertexTuple 2 v.val
      ext12Step1 ext12Step2 (fun _ => 4) leftLong12) := by
  intro v
  fin_cases v <;> unfold stripGood <;> decide

private theorem panel13Base7_good :
    ∀ v : Fin 7, stripGood (stripVertexTuple 3 v.val
      (base13Step1 7) (base13Step3 7) (fun _ => 3) leftLong13) := by
  intro v
  fin_cases v <;> unfold stripGood <;> decide

private theorem panel13Base9_good :
    ∀ v : Fin 9, stripGood (stripVertexTuple 3 v.val
      (base13Step1 9) (base13Step3 9) (fun _ => 3) leftLong13) := by
  intro v
  fin_cases v <;> unfold stripGood <;> decide

private theorem panel13Base11_good :
    ∀ v : Fin 11, stripGood (stripVertexTuple 3 v.val
      (base13Step1 11) (base13Step3 11) (fun _ => 3) leftLong13) := by
  intro v
  fin_cases v <;> unfold stripGood <;> decide

private theorem panel13Extension_good :
    ∀ v : Fin 6, stripGood (stripVertexTuple 3 v.val
      ext13Step1 ext13Step3 (fun _ => 3) leftLong13) := by
  intro v
  fin_cases v <;> unfold stripGood <;> decide

private theorem cycleTuple12_base_good {b : Nat} (hb : b = 7 ∨ b = 9) :
    ∀ i : Fin b, stripGood (stripVertexTuple 2 i.val
      (base12Step1 b) (base12Step2 b) (fun _ => 4) leftLong12) := by
  rcases hb with rfl | rfl
  · exact panel12Base7_good
  · exact panel12Base9_good

private theorem cycleTuple12_extension_good :
    ∀ i : Fin 4, stripGood (stripVertexTuple 2 i.val
      ext12Step1 ext12Step2 (fun _ => 4) leftLong12) := panel12Extension_good

private theorem cycleTuple12_good {n : Nat} (hn : 7 ≤ n) (hodd : Odd n) :
    ∀ i : Fin n, stripGood (cycleTuple12 n i.val) := by
  obtain ⟨m, hnform⟩ := base12_decomposition hn hodd
  have hb : base12 n = 7 ∨ base12 n = 9 := by
    unfold base12
    have hres : n % 4 = 1 ∨ n % 4 = 3 := by obtain ⟨q, hq⟩ := hodd; omega
    rcases hres with hres | hres <;> simp [hres]
  intro i
  by_cases hbaseI : i.val < base12 n
  · let b := base12 n
    have hbnd : i.val < b := by simpa [b] using hbaseI
    have hbEq : b = 7 ∨ b = 9 := by simpa [b] using hb
    have htuple := cycleTuple12_base_eq (n := n) (b := b) (m := m)
      (by rfl) hbEq hnform ⟨i.val, hbnd⟩
    rw [htuple]
    exact cycleTuple12_base_good hbEq ⟨i.val, hbnd⟩
  · let b := base12 n
    have hbn : n = b + 4 * m := by simpa [b] using hnform
    have hbi : b ≤ i.val := Nat.le_of_not_lt (by simpa [b] using hbaseI)
    let q := (i.val - b) / 4
    let r := (i.val - b) % 4
    have hr : r < 4 := Nat.mod_lt _ (by decide)
    have hdecomp : i.val = b + 4 * q + r := by
      dsimp [q, r]
      have hd := Nat.mod_add_div (i.val - b) 4
      omega
    have hq : q < m := by dsimp [q]; omega
    have hbEq : b = 7 ∨ b = 9 := by simpa [b] using hb
    have htuple := cycleTuple12_extension_eq (n := n) (b := b) (m := m)
      (q := q) (r := r) (by rfl) hbEq hbn hq hr
    rw [hdecomp, htuple]
    exact cycleTuple12_extension_good ⟨r, hr⟩

private def tupleUsesClass0 (xs : Fin 4 → StripLabel) : Bool :=
  decide (∃ j, (labelPair (xs j)).1 = 0)

def circ12MarkedSupport (n : Nat) [NeZero n] : Finset (ZMod n) :=
  by
    classical
    exact
      let base := if n % 4 = 3 then 7 else 9
      let prev := fun d i => (i + n - d) % n
      let step1 := fun i =>
        if i < base then
          if base = 7 then ([5, 4, 1, 4, 1, 5, 4] : List Nat).getD i 4
          else ([3, 4, 6, 4, 1, 4, 1, 5, 4] : List Nat).getD i 4
        else ([3, 4, 3, 4] : List Nat).getD ((i - base) % 4) 4
      let step2 := fun i =>
        if i < base then
          if base = 7 then ([3, 3, 2, 2, 3, 6, 6] : List Nat).getD i 6
          else ([5, 5, 3, 3, 2, 2, 3, 6, 6] : List Nat).getD i 6
        else ([5, 5, 6, 6] : List Nat).getD ((i - base) % 4) 6
      let cycleLabel := fun (i : Nat) (j : Nat) =>
        let raw := match j with
          | 0 => step1 i
          | 1 => step1 (prev 1 i)
          | 2 => step2 i
          | _ => step2 (prev 2 i)
        (raw + 5) % 6
      let hasClass0 := fun (i : Nat) =>
        cycleLabel i 0 / 2 == 0 || cycleLabel i 1 / 2 == 0 ||
          cycleLabel i 2 / 2 == 0 || cycleLabel i 3 / 2 == 0
      Finset.univ.filter (fun v => hasClass0 v.val = true)

private theorem circ12MarkedSupport_eq_tupleFilter (n : Nat) [NeZero n] :
    circ12MarkedSupport n = Finset.univ.filter
      (fun v => tupleUsesClass0 (cycleTuple12 n v.val) = true) := by
  classical
  ext v
  simp only [circ12MarkedSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  simp [tupleUsesClass0, cycleTuple12, cyclicTuple, labelCode, labelPair,
    step12Label1, step12Label2, base12, base12Step1, base12Step2,
    ext12Step1, ext12Step2, cyclicPrev, Fin.exists_fin_succ]
  tauto

private def base12Class0Support (b : Nat) : Finset (Fin b) :=
  Finset.univ.filter (fun i => tupleUsesClass0 (stripVertexTuple 2 i.val
    (base12Step1 b) (base12Step2 b) (fun _ => 4) leftLong12) = true)

private theorem panel12BaseClass0Support_card {b : Nat} (hb : b = 7 ∨ b = 9) :
    (base12Class0Support b).card ≤ 4 := by
  classical
  rcases hb with rfl | rfl <;>
    simp [base12Class0Support, tupleUsesClass0, stripVertexTuple, labelPair,
      labelCode, base12Step1, base12Step2, leftLong12] <;> decide

private theorem panel12Extension_noClass0 (i : Fin 4) :
    tupleUsesClass0 (stripVertexTuple 2 i.val
      ext12Step1 ext12Step2 (fun _ => 4) leftLong12) = false := by
  fin_cases i <;> decide

private theorem circ12_localClass0_support_subset_base {n : Nat} [NeZero n]
    (hn : 7 ≤ n) (hodd : Odd n) {v : ZMod n}
    (hv : v ∈ circ12MarkedSupport n) : v.val < base12 n := by
  classical
  rw [circ12MarkedSupport_eq_tupleFilter] at hv
  obtain ⟨m, hnform⟩ := base12_decomposition hn hodd
  have hb : base12 n = 7 ∨ base12 n = 9 := by
    unfold base12
    have hres : n % 4 = 1 ∨ n % 4 = 3 := by obtain ⟨q, hq⟩ := hodd; omega
    rcases hres with hres | hres <;> simp [hres]
  have huse : tupleUsesClass0 (cycleTuple12 n v.val) = true := Finset.mem_filter.mp hv |>.2
  by_contra hnot
  have hle : base12 n ≤ v.val := Nat.le_of_not_lt hnot
  let b := base12 n
  have hbn : n = b + 4 * m := by simpa [b] using hnform
  have hvlt : v.val < n := ZMod.val_lt v
  let q := (v.val - b) / 4
  let r := (v.val - b) % 4
  have hr : r < 4 := Nat.mod_lt _ (by decide)
  have hdecomp : v.val = b + 4 * q + r := by
    dsimp [q, r]
    have hd := Nat.mod_add_div (v.val - b) 4
    omega
  have hlt : v.val - b < 4 * m := by omega
  have hq : q < m := by
    dsimp [q]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).2 (by simpa [Nat.mul_comm] using hlt)
  have hbEq : b = 7 ∨ b = 9 := by simpa [b] using hb
  have htuple := cycleTuple12_extension_eq (n := n) (b := b) (m := m)
    (q := q) (r := r) (by rfl) hbEq hbn hq hr
  rw [hdecomp, htuple] at huse
  rw [panel12Extension_noClass0 ⟨r, hr⟩] at huse
  cases huse

private theorem circ12_localClass0Support_card {n : Nat} [NeZero n]
    (hn : 7 ≤ n) (hodd : Odd n) : (circ12MarkedSupport n).card ≤ 4 := by
  classical
  obtain ⟨m, hnform⟩ := base12_decomposition hn hodd
  let b := base12 n
  let B := base12Class0Support b
  let emb : Fin b → ZMod n := fun i => i.val
  have hb : b = 7 ∨ b = 9 := by simpa [b] using
    (show base12 n = 7 ∨ base12 n = 9 from by
      unfold base12
      have hres : n % 4 = 1 ∨ n % 4 = 3 := by obtain ⟨q, hq⟩ := hodd; omega
      rcases hres with hres | hres <;> simp [hres])
  have hbn : n = b + 4 * m := by simpa [b] using hnform
  have hble : b ≤ n := by omega
  have hinj : Function.Injective emb := by
    intro i j hij
    apply Fin.ext
    have hv := congrArg ZMod.val hij
    have hi : i.val < n := by have hi' := i.isLt; omega
    have hj : j.val < n := by have hj' := j.isLt; omega
    simpa [emb, ZMod.val_natCast, Nat.mod_eq_of_lt hi,
      Nat.mod_eq_of_lt hj] using hv
  have hsub : circ12MarkedSupport n ⊆ B.image emb := by
    intro v hv
    rw [circ12MarkedSupport_eq_tupleFilter] at hv
    have hvbase := circ12_localClass0_support_subset_base hn hodd hv
    let i : Fin b := ⟨v.val, by simpa [b] using hvbase⟩
    have htuple := cycleTuple12_base_eq (n := n) (b := b) (m := m)
      (by rfl) hb hbn i
    have hi : i ∈ B := by
      change i ∈ base12Class0Support b
      simp only [base12Class0Support, Finset.mem_filter, Finset.mem_univ, true_and]
      have huse : tupleUsesClass0 (cycleTuple12 n v.val) = true :=
        Finset.mem_filter.mp hv |>.2
      rw [htuple] at huse
      exact huse
    apply Finset.mem_image.mpr
    refine ⟨i, hi, ?_⟩
    change (v.val : ZMod n) = v
    exact ZMod.natCast_zmod_val v
  calc
    (circ12MarkedSupport n).card ≤ (B.image emb).card := Finset.card_le_card hsub
    _ ≤ B.card := Finset.card_image_le
    _ ≤ 4 := panel12BaseClass0Support_card hb

private theorem circ12_color_eq_at_incident {n : Nat} [NeZero n]
    (hn : 7 ≤ n) (v : ZMod n) (e : Sym2 (ZMod n))
    (he : e ∈ (circ12Graph n).edgeSet) (hv : v ∈ e) :
    ∃ j : Fin 4, e = circ12IncidentEdge v j ∧
      circ12EdgeColor e = labelPair (cycleTuple12 n v.val j) := by
  rcases circ12_incident_edge_cases he hv with h | h | h | h
  · refine ⟨0, ?_, ?_⟩
    · simpa [circ12IncidentEdge] using h
    · rw [circ12EdgeColor_step1 hn e h]
      simp [cycleTuple12, cyclicTuple]
  · refine ⟨1, ?_, ?_⟩
    · simpa [circ12IncidentEdge] using h
    · have hrepr : e = s(v - 1, (v - 1) + 1) := by simpa using h
      rw [circ12EdgeColor_step1 hn e hrepr]
      have hvcast : (v.val : ZMod n) = v := ZMod.natCast_zmod_val v
      have hval : (v - 1).val = cyclicPrev n 1 v.val := by
        rw [← hvcast]
        simpa using zmod_sub_val_cyclicPrev (n := n) (d := 1) (i := v.val)
          (by decide) (by omega) (ZMod.val_lt v)
      rw [hval]
      simp [cycleTuple12, cyclicTuple]
  · refine ⟨2, ?_, ?_⟩
    · simpa [circ12IncidentEdge] using h
    · rw [circ12EdgeColor_step2 hn e h]
      simp [cycleTuple12, cyclicTuple]
  · refine ⟨3, ?_, ?_⟩
    · simpa [circ12IncidentEdge] using h
    · have hrepr : e = s(v - 2, (v - 2) + 2) := by simpa using h
      rw [circ12EdgeColor_step2 hn e hrepr]
      have hvcast : (v.val : ZMod n) = v := ZMod.natCast_zmod_val v
      have hval : (v - 2).val = cyclicPrev n 2 v.val := by
        rw [← hvcast]
        simpa using zmod_sub_val_cyclicPrev (n := n) (d := 2) (i := v.val)
          (by decide) (by omega) (ZMod.val_lt v)
      rw [hval]
      simp [cycleTuple12, cyclicTuple]

private theorem circ12_vertex_mem_incident {n : Nat}
    (v : ZMod n) (j : Fin 4) : v ∈ circ12IncidentEdge v j := by
  fin_cases j <;> simp [circ12IncidentEdge]

private theorem circ12EdgeColor_incident {n : Nat} [NeZero n]
    (hn : 7 ≤ n) (v : ZMod n) (j : Fin 4) :
    circ12EdgeColor (circ12IncidentEdge v j) =
      labelPair (cycleTuple12 n v.val j) := by
  fin_cases j
  · change circ12EdgeColor (circ12IncidentEdge v 0) = labelPair (cycleTuple12 n v.val 0)
    have h0 : circ12IncidentEdge v 0 = s(v, v + 1) := by simp [circ12IncidentEdge]
    rw [h0, circ12EdgeColor_step1 hn _ rfl]
    simp [cycleTuple12, cyclicTuple]
  · change circ12EdgeColor (circ12IncidentEdge v 1) = labelPair (cycleTuple12 n v.val 1)
    have hvcast : (v.val : ZMod n) = v := ZMod.natCast_zmod_val v
    have hval : (v - 1).val = cyclicPrev n 1 v.val := by
      rw [← hvcast]
      simpa using zmod_sub_val_cyclicPrev (n := n) (d := 1) (i := v.val)
        (by decide) (by omega) (ZMod.val_lt v)
    have h1 : circ12IncidentEdge v 1 = s(v - 1, (v - 1) + 1) := by
      simp [circ12IncidentEdge]
    rw [h1, circ12EdgeColor_step1 (n := n) hn _ (x := v - 1) rfl]
    rw [hval]
    simp [cycleTuple12, cyclicTuple]
  · change circ12EdgeColor (circ12IncidentEdge v 2) = labelPair (cycleTuple12 n v.val 2)
    have h2 : circ12IncidentEdge v 2 = s(v, v + 2) := by simp [circ12IncidentEdge]
    rw [h2, circ12EdgeColor_step2 hn _ rfl]
    simp [cycleTuple12, cyclicTuple]
  · change circ12EdgeColor (circ12IncidentEdge v 3) = labelPair (cycleTuple12 n v.val 3)
    have hvcast : (v.val : ZMod n) = v := ZMod.natCast_zmod_val v
    have hval : (v - 2).val = cyclicPrev n 2 v.val := by
      rw [← hvcast]
      simpa using zmod_sub_val_cyclicPrev (n := n) (d := 2) (i := v.val)
        (by decide) (by omega) (ZMod.val_lt v)
    have h3 : circ12IncidentEdge v 3 = s(v - 2, (v - 2) + 2) := by
      simp [circ12IncidentEdge]
    rw [h3, circ12EdgeColor_step2 (n := n) hn _ (x := v - 2) rfl]
    rw [hval]
    simp [cycleTuple12, cyclicTuple]

private theorem circ12_localECDColoring {n : Nat} [NeZero n]
    (hn : 7 ≤ n) (hodd : Odd n) :
    MECD.LocalECDColoring (Graph.ofSimpleGraph (circ12Graph n)) 3
      (fun e => (((circ12EdgeColor e).1 : ℕ), (circ12EdgeColor e).2)) := by
  have hgood : ∀ v : ZMod n, stripGood (cycleTuple12 n v.val) := by
    intro v
    exact cycleTuple12_good hn hodd ⟨v.val, ZMod.val_lt v⟩
  refine MECD.localECDColoring_of_fin circ12EdgeColor ?_ ?_
  · intro v e e' hve hve' hee' hgroup
    have he : e ∈ (circ12Graph n).edgeSet := ((Graph.ofSimpleGraph_inc _).mp hve).1
    have he' : e' ∈ (circ12Graph n).edgeSet := ((Graph.ofSimpleGraph_inc _).mp hve').1
    obtain ⟨i, heq, hci⟩ := circ12_color_eq_at_incident hn v e he
      ((Graph.ofSimpleGraph_inc _).mp hve).2
    obtain ⟨j, heq', hcj⟩ := circ12_color_eq_at_incident hn v e' he'
      ((Graph.ofSimpleGraph_inc _).mp hve').2
    have hij : i ≠ j := by
      intro hij
      apply hee'
      calc
        e = circ12IncidentEdge v i := heq
        _ = circ12IncidentEdge v j := by rw [hij]
        _ = e' := heq'.symm
    have hgroup' : (labelPair (cycleTuple12 n v.val i)).1 =
        (labelPair (cycleTuple12 n v.val j)).1 := by
      rw [← hci, ← hcj]
      exact hgroup
    have hparity := hgood v |>.1 i j hij hgroup'
    simpa [hci, hcj] using hparity
  · intro v e hve
    have he : e ∈ (circ12Graph n).edgeSet := ((Graph.ofSimpleGraph_inc _).mp hve).1
    obtain ⟨i, heq, hci⟩ := circ12_color_eq_at_incident hn v e he
      ((Graph.ofSimpleGraph_inc _).mp hve).2
    obtain ⟨j, hij, hmate⟩ := (hgood v).2 i
    have hve' : v ∈ circ12IncidentEdge v j := circ12_vertex_mem_incident v j
    have hinc' : (Graph.ofSimpleGraph (circ12Graph n)).Inc (circ12IncidentEdge v j) v :=
      (Graph.ofSimpleGraph_inc _).mpr ⟨circ12IncidentEdge_mem hn v j, hve'⟩
    have hcmate : circ12EdgeColor (circ12IncidentEdge v j) =
        labelPair (cycleTuple12 n v.val j) :=
      circ12EdgeColor_incident hn v j
    refine ⟨circ12IncidentEdge v j, hinc', ?_, ?_⟩
    · intro hee
      have hcolor : circ12EdgeColor (circ12IncidentEdge v j) = circ12EdgeColor e :=
        congrArg circ12EdgeColor hee
      have hpair : labelPair (cycleTuple12 n v.val i) =
          labelPair (cycleTuple12 n v.val j) := by
        calc
          labelPair (cycleTuple12 n v.val i) = circ12EdgeColor e := hci.symm
          _ = circ12EdgeColor (circ12IncidentEdge v j) := hcolor.symm
          _ = labelPair (cycleTuple12 n v.val j) := hcmate
      exact ((hgood v).1 i j hij hmate) (congrArg Prod.snd hpair)
    · rw [hcmate, hci]
      exact hmate.symm

/-- The odd circulant C_n(1,2) has an even-cycle decomposition with three
vertex-disjoint cycle classes for every odd n >= 7. -/
theorem hasKECD_circ12 {n : Nat} [NeZero n] (hn : 7 ≤ n) (hodd : Odd n) :
    Graph.HasKECD (Graph.ofSimpleGraph (circ12Graph n)) 3 :=
  (MECD.hasKECD_iff_exists_localECDColouring (Set.toFinite _)).2
    ⟨_, circ12_localECDColoring hn hodd⟩

/-- The C_n(1,2) local colouring has a class-zero support of at most four vertices: every vertex
incident with an edge of class `0` lies in `circ12MarkedSupport`. -/
theorem exists_marked_localECDColoring_circ12 {n : Nat} [NeZero n]
    (hn : 7 ≤ n) (hodd : Odd n) :
    ∃ f : Sym2 (ZMod n) → ℕ × Bool,
      MECD.LocalECDColoring (Graph.ofSimpleGraph (circ12Graph n)) 3 f ∧
      (∀ e ∈ (circ12Graph n).edgeSet, ∀ v, v ∈ e → (f e).1 = 0 → v ∈ circ12MarkedSupport n) ∧
      (circ12MarkedSupport n).card ≤ 4 :=
  ⟨_, circ12_localECDColoring hn hodd, fun e he v hv hc0 => by
    obtain ⟨j, _, hinc⟩ := circ12_color_eq_at_incident hn v e he hv
    have hc0' : (circ12EdgeColor e).1 = 0 := Fin.ext hc0
    have htupleClass : (labelPair (cycleTuple12 n v.val j)).1 = 0 := by
      rw [← hinc]
      exact hc0'
    have huses : tupleUsesClass0 (cycleTuple12 n v.val) = true := by
      change decide (∃ j, (labelPair (cycleTuple12 n v.val j)).1 = 0) = true
      exact decide_eq_true ⟨j, htupleClass⟩
    rw [circ12MarkedSupport_eq_tupleFilter]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huses⟩,
    circ12_localClass0Support_card hn hodd⟩

/-- The odd-order lower bound and the strip coloring give the exact index of
the shared graph of the simple circulant C_n(1,2). -/
theorem isECDIndex_circ12 {n : Nat} [NeZero n] (hn : 7 ≤ n) (hodd : Odd n) :
    Graph.IsECDIndex (Graph.ofSimpleGraph (circ12Graph n)) 3 := by
  classical
  have ha0 : (1 : ZMod n) ≠ (0 : ZMod n) := by
    simpa using zmod_small_ne_zero (n := n) (k := 1) hn (by decide) (by decide)
  have hb0 : (2 : ZMod n) ≠ (0 : ZMod n) := by
    simpa using zmod_small_ne_zero (n := n) (k := 2) hn (by decide) (by decide)
  have hab : (1 : ZMod n) ≠ 2 := by
    intro h
    apply ha0
    calc
      (1 : ZMod n) = 2 - 1 := by norm_num
      _ = 1 - 1 := congrArg (fun z : ZMod n => z - 1) h.symm
      _ = 0 := by simp
  have haneghb : (1 : ZMod n) ≠ -2 := by
    have h3ne : (3 : ZMod n) ≠ (0 : ZMod n) := by
      simpa using zmod_small_ne_zero (n := n) (k := 3) hn (by decide) (by decide)
    intro h
    have h3 : (3 : ZMod n) = 0 := by
      calc
        (3 : ZMod n) = 1 + 2 := by norm_num
        _ = -2 + 2 := congrArg (fun z : ZMod n => z + 2) h
        _ = 0 := by abel
    exact h3ne h3
  obtain ⟨ha2, hb2⟩ := circ12_step_nonself hn
  have hregular : ∀ v : ZMod n, (Graph.ofSimpleGraph (circ12Graph n)).degree v = 4 * 1 := by
    intro v
    rw [Graph.degree_ofSimpleGraph]
    simpa [circ12Graph] using
      (twoStepCirculant_degree n (1 : ZMod n) 2 ha0 hb0 hab haneghb ha2 hb2 v)
  refine ⟨hasKECD_circ12 hn hodd, ?_⟩
  intro k hk
  have hlower := MECD.ecdIndex_ge_halfDegree_add_one_of_odd_order_of_fourRegular
    (G := Graph.ofSimpleGraph (circ12Graph n)) (r := 1) (by decide) (Set.toFinite _)
    (fun v _ => hregular v) (by simpa using hodd)
  have hupper := Graph.ecdIndex_le_of_hasKECD hk
  rcases hlower with htop | hbound
  · rw [htop] at hupper
    have htople : (⊤ : ℕ∞) ≤ (k : ℕ∞) := hupper
    have heq : (⊤ : ℕ∞) = (k : ℕ∞) := le_antisymm htople le_top
    exact False.elim (ENat.natCast_ne_top k heq.symm)
  · have hbound' : ((3 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := le_trans hbound hupper
    exact_mod_cast hbound'

end MECD.CirculantStrips
