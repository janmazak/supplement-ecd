module

public import MECD.RegularOddOrderECD
public import MECD.CirculantGenerators
public import MECD.TwoStepCirculantDegree
public import MECD.LocalECDFin
public import MECD.SharedLemmas.SharedLemmasE5i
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

/-! The C_n(1,3) periodic-strip coloring. The schedules and finite panel
checks are transcribed from the C_n(1,3) part of CirculantStrips; this leaf
proves their all-odd-order cyclic use independently. -/

namespace MECD.CirculantStrips13

open Graph

open SimpleGraph

private abbrev C13Label := Fin 6

private def c13LabelCode (l : Nat) : C13Label :=
  ⟨(l + 5) % 6, Nat.mod_lt _ (by decide)⟩

private def c13LabelPair (c : C13Label) : Fin 3 × Bool :=
  (⟨c.val / 2, by have := c.isLt; omega⟩, decide (c.val % 2 = 1))

private def c13Base (n : Nat) : Nat :=
  if n % 6 = 1 then 7 else if n % 6 = 3 then 9 else 11

private def c13BaseStep1 (b i : Nat) : Nat :=
  if b = 7 then ([1, 5, 3, 1, 3, 5, 3] : List Nat).getD i 3
  else if b = 9 then ([5, 1, 5, 1, 3, 1, 3, 5, 3] : List Nat).getD i 3
  else ([5, 1, 5, 1, 5, 1, 3, 5, 3, 5, 3] : List Nat).getD i 3

private def c13BaseStep3 (b i : Nat) : Nat :=
  if b = 7 then ([2, 2, 4, 4, 4, 6, 6] : List Nat).getD i 6
  else if b = 9 then ([6, 2, 2, 2, 4, 4, 4, 6, 6] : List Nat).getD i 6
  else ([6, 2, 2, 2, 6, 6, 4, 4, 4, 6, 6] : List Nat).getD i 6

private def c13ExtStep1 (i : Nat) : Nat := ([5, 3, 5, 3, 5, 3] : List Nat).getD i 3
private def c13ExtStep3 (i : Nat) : Nat := ([6, 4, 4, 4, 6, 6] : List Nat).getD i 6

private def c13Step1 (n i : Nat) : Nat :=
  let b := c13Base n
  if i < b then c13BaseStep1 b i else c13ExtStep1 ((i - b) % 6)

private def c13Step3 (n i : Nat) : Nat :=
  let b := c13Base n
  if i < b then c13BaseStep3 b i else c13ExtStep3 ((i - b) % 6)

private def c13Prev (n d i : Nat) : Nat := (i + n - d) % n

private theorem c13Prev_eq {n d i : Nat} (hd : d ≤ n) (hi : i < n) :
    c13Prev n d i = if i < d then n + i - d else i - d := by
  unfold c13Prev
  by_cases hid : i < d
  · have hlt : i + n - d < n := by omega
    rw [ite_eq_left hid, Nat.mod_eq_of_lt hlt]
    omega
  · have hdecomp : i + n - d = (i - d) + n := by omega
    rw [ite_eq_right hid, hdecomp, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private def c13CycleTuple (n i : Nat) : Fin 4 → C13Label := fun j =>
  c13LabelCode (match j.val with
    | 0 => c13Step1 n i
    | 1 => c13Step1 n (c13Prev n 1 i)
    | 2 => c13Step3 n i
    | _ => c13Step3 n (c13Prev n 3 i))

private def c13StripVertexTuple (v : Nat) (one long : Nat → Nat)
    (leftOne leftLong : Nat → Nat) : Fin 4 → C13Label := fun j =>
  c13LabelCode (match j.val with
    | 0 => one v
    | 1 => if v = 0 then leftOne 0 else one (v - 1)
    | 2 => long v
    | _ => if v < 3 then leftLong v else long (v - 3))

private def c13StripGood (xs : Fin 4 → C13Label) : Prop :=
  (∀ i j, i ≠ j → (c13LabelPair (xs i)).1 = (c13LabelPair (xs j)).1 →
    (c13LabelPair (xs i)).2 ≠ (c13LabelPair (xs j)).2) ∧
  (∀ i, ∃ j, i ≠ j ∧ (c13LabelPair (xs i)).1 = (c13LabelPair (xs j)).1)

private abbrev c13Graph (n : Nat) : SimpleGraph (ZMod n) :=
  SimpleGraph.circulantGraph ({(1 : ZMod n), 3} : Set (ZMod n))

private def IsC13StepEdge {n : Nat} (d : ZMod n) (e : Sym2 (ZMod n)) : Prop :=
  ∃ x, e = s(x, x + d)

private theorem c13_adj_iff {n : Nat} {x y : ZMod n} :
    (c13Graph n).Adj x y ↔
      x ≠ y ∧ (x - y = 1 ∨ x - y = 3 ∨ y - x = 1 ∨ y - x = 3) := by
  simp [c13Graph, SimpleGraph.circulantGraph, SimpleGraph.fromRel_adj,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private theorem c13_step_source_unique {n : Nat} {d : ZMod n}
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

private theorem c13_edge_orientation {n : Nat} {e : Sym2 (ZMod n)}
    (he : e ∈ (c13Graph n).edgeSet) :
    IsC13StepEdge 1 e ∨ IsC13StepEdge 3 e := by
  induction e using Sym2.inductionOn with
  | hf x y =>
    have hadj : (c13Graph n).Adj x y := (c13Graph n).mem_edgeSet.mp he
    rcases c13_adj_iff.mp hadj with ⟨_, hxy | hxy | hxy | hxy⟩
    · have hsource : x = y + 1 := by
        calc x = (x - y) + y := by abel
          _ = 1 + y := by rw [hxy]
          _ = y + 1 := by ac_rfl
      exact Or.inl ⟨y, (Sym2.eq_iff).2 (Or.inr ⟨hsource, rfl⟩)⟩
    · have hsource : x = y + 3 := by
        calc x = (x - y) + y := by abel
          _ = 3 + y := by rw [hxy]
          _ = y + 3 := by ac_rfl
      exact Or.inr ⟨y, (Sym2.eq_iff).2 (Or.inr ⟨hsource, rfl⟩)⟩
    · have hsource : y = x + 1 := by
        calc y = (y - x) + x := by abel
          _ = 1 + x := by rw [hxy]
          _ = x + 1 := by ac_rfl
      exact Or.inl ⟨x, (Sym2.eq_iff).2 (Or.inl ⟨rfl, hsource⟩)⟩
    · have hsource : y = x + 3 := by
        calc y = (y - x) + x := by abel
          _ = 3 + x := by rw [hxy]
          _ = x + 3 := by ac_rfl
      exact Or.inr ⟨x, (Sym2.eq_iff).2 (Or.inl ⟨rfl, hsource⟩)⟩

private theorem c13_step_nonself {n : Nat} (hn : 7 ≤ n) :
    (1 : ZMod n) ≠ -(1 : ZMod n) ∧ (3 : ZMod n) ≠ -(3 : ZMod n) := by
  have hcast : ∀ k : Nat, 0 < k → k < 7 → (k : ZMod n) ≠ 0 := by
    intro k hk hk7 hz
    have hdvd : n ∣ k := (ZMod.natCast_eq_zero_iff k n).mp hz
    have hle : n ≤ k := Nat.le_of_dvd (by omega) hdvd
    omega
  constructor
  · intro h
    have hz : (2 : ZMod n) = 0 := by
      calc
        (2 : ZMod n) = 1 + 1 := by norm_num
        _ = 1 + -(1 : ZMod n) := congrArg (fun z : ZMod n => 1 + z) h
        _ = 0 := by abel
    exact hcast 2 (by decide) (by decide) hz
  · intro h
    have hz : (6 : ZMod n) = 0 := by
      calc
        (6 : ZMod n) = 3 + 3 := by norm_num
        _ = 3 + -(3 : ZMod n) := congrArg (fun z : ZMod n => 3 + z) h
        _ = 0 := by abel
    exact hcast 6 (by decide) (by decide) hz

private theorem c13_step_disjoint {n : Nat} (hn : 7 ≤ n) {e : Sym2 (ZMod n)}
    (h1 : IsC13StepEdge 1 e) (h3 : IsC13StepEdge 3 e) : False := by
  obtain ⟨x, rfl⟩ := h1
  obtain ⟨y, h⟩ := h3
  rcases Sym2.eq_iff.mp h with ⟨hxy, hstep⟩ | ⟨hxy, hstep⟩
  · have heq : (1 : ZMod n) = 3 := by simpa [hxy] using hstep
    have hz : (2 : ZMod n) = 0 := by
      calc
        (2 : ZMod n) = 3 - 1 := by norm_num
        _ = 0 := by rw [heq]; norm_num
    have hne : (2 : ZMod n) ≠ 0 := by
      intro h
      have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp h
      exact (by omega : ¬ n ≤ 2) (Nat.le_of_dvd (by omega) hdvd)
    exact hne hz
  · have hsum : (4 : ZMod n) = 0 := by
      rw [hxy] at hstep
      have hh : (1 : ZMod n) + 3 = 0 := by linear_combination hstep
      calc
        (4 : ZMod n) = 1 + 3 := by norm_num
        _ = 0 := hh
    have hne : (4 : ZMod n) ≠ 0 := by
      intro h
      have hdvd : n ∣ 4 := (ZMod.natCast_eq_zero_iff 4 n).mp h
      exact (by omega : ¬ n ≤ 4) (Nat.le_of_dvd (by omega) hdvd)
    exact hne hsum

private noncomputable def c13Source {n : Nat} (d : ZMod n)
    (e : Sym2 (ZMod n)) : ZMod n := by
  classical
  exact if h : IsC13StepEdge d e then Classical.choose h else 0

private theorem c13Source_spec {n : Nat} (d : ZMod n)
    (e : Sym2 (ZMod n)) (h : IsC13StepEdge d e) :
    e = s(c13Source d e, c13Source d e + d) := by
  unfold c13Source
  rw [dite_eq_left h]
  exact Classical.choose_spec h

private theorem c13Source_eq_of_repr {n : Nat} (d : ZMod n)
    (hd : d ≠ -d) (e : Sym2 (ZMod n)) {x : ZMod n}
    (h : IsC13StepEdge d e) (he : e = s(x, x + d)) :
    c13Source d e = x := by
  apply c13_step_source_unique hd
  calc
    s(c13Source d e, c13Source d e + d) = e := (c13Source_spec d e h).symm
    _ = s(x, x + d) := he

private noncomputable def c13EdgeColor {n : Nat}
    (e : Sym2 (ZMod n)) : Fin 3 × Bool := by
  classical
  by_cases h : IsC13StepEdge 1 e
  · exact c13LabelPair (c13LabelCode (c13Step1 n (c13Source 1 e).val))
  · exact c13LabelPair (c13LabelCode (c13Step3 n (c13Source 3 e).val))

private theorem c13EdgeColor_step1 {n : Nat} (hn : 7 ≤ n)
    (e : Sym2 (ZMod n)) {x : ZMod n}
    (he : e = s(x, x + 1)) :
    c13EdgeColor e = c13LabelPair (c13LabelCode (c13Step1 n x.val)) := by
  have h : IsC13StepEdge 1 e := ⟨x, he⟩
  unfold c13EdgeColor
  rw [dite_eq_left h]
  congr 2
  exact congrArg (c13Step1 n) (congrArg ZMod.val
    (c13Source_eq_of_repr 1 (c13_step_nonself hn).1 e h he))

private theorem c13EdgeColor_step3 {n : Nat} (hn : 7 ≤ n)
    (e : Sym2 (ZMod n)) {x : ZMod n}
    (he : e = s(x, x + 3)) :
    c13EdgeColor e = c13LabelPair (c13LabelCode (c13Step3 n x.val)) := by
  have h3 : IsC13StepEdge 3 e := ⟨x, he⟩
  have h1 : ¬ IsC13StepEdge 1 e := by
    intro h
    exact c13_step_disjoint hn h h3
  unfold c13EdgeColor
  rw [dite_eq_right h1]
  congr 2
  exact congrArg (c13Step3 n) (congrArg ZMod.val
    (c13Source_eq_of_repr 3 (c13_step_nonself hn).2 e h3 he))

private theorem c13_incident_edge_cases {n : Nat} {v : ZMod n}
    {e : Sym2 (ZMod n)} (he : e ∈ (c13Graph n).edgeSet) (hv : v ∈ e) :
    e = s(v, v + 1) ∨ e = s(v - 1, v) ∨
      e = s(v, v + 3) ∨ e = s(v - 3, v) := by
  rcases c13_edge_orientation he with ⟨x, hx⟩ | ⟨x, hx⟩
  · rw [hx] at hv
    rcases Sym2.mem_iff.mp hv with hvx | hvx
    · left
      simpa [hvx] using hx
    · right; left
      have hxv : x = v - 1 := by calc
        x = (x + 1) - 1 := by simp
        _ = v - 1 := by rw [hvx]
      simpa [hxv] using hx
  · rw [hx] at hv
    rcases Sym2.mem_iff.mp hv with hvx | hvx
    · right; right; left
      simpa [hvx] using hx
    · right; right; right
      have hxv : x = v - 3 := by calc
        x = (x + 3) - 3 := by simp
        _ = v - 3 := by rw [hvx]
      simpa [hxv] using hx

private theorem c13_zmod_sub_val_prev {n d i : Nat} [NeZero n]
    (hdpos : 0 < d) (hd : d < n) (hi : i < n) :
    (((i : ZMod n) - d).val) = c13Prev n d i := by
  have hd0 : (d : ZMod n) ≠ 0 := by
    intro h
    have hdiv : n ∣ d := (ZMod.natCast_eq_zero_iff d n).mp h
    have hle : n ≤ d := Nat.le_of_dvd hdpos hdiv
    omega
  set_option linter.style.haveILetI false in
    haveI : NeZero (d : ZMod n) := ⟨hd0⟩
  rw [sub_eq_add_neg, ZMod.val_add, ZMod.val_neg_of_ne_zero,
    ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hd]
  unfold c13Prev
  congr 1
  omega

private def c13IncidentEdge {n : Nat} (v : ZMod n) (j : Fin 4) : Sym2 (ZMod n) :=
  if j.val = 0 then s(v, v + 1) else
  if j.val = 1 then s(v - 1, v) else
  if j.val = 2 then s(v, v + 3) else s(v - 3, v)

private theorem c13IncidentEdge_mem {n : Nat} (hn : 7 ≤ n)
    (v : ZMod n) (j : Fin 4) : c13IncidentEdge v j ∈ (c13Graph n).edgeSet := by
  have h1 : (1 : ZMod n) ≠ 0 := by
    intro h
    have hdvd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using h)
    exact (by omega : ¬ n ≤ 1) (Nat.le_of_dvd (by omega) hdvd)
  have h3 : (3 : ZMod n) ≠ 0 := by
    intro h
    have hdvd : n ∣ 3 := (ZMod.natCast_eq_zero_iff 3 n).mp (by simpa using h)
    exact (by omega : ¬ n ≤ 3) (Nat.le_of_dvd (by omega) hdvd)
  fin_cases j <;> apply (c13Graph n).mem_edgeSet.mpr <;>
    apply c13_adj_iff.mpr <;> simp_all

private theorem c13_color_eq_at_incident {n : Nat} [NeZero n]
    (hn : 7 ≤ n) (v : ZMod n) (e : Sym2 (ZMod n))
    (he : e ∈ (c13Graph n).edgeSet) (hv : v ∈ e) :
    ∃ j : Fin 4, e = c13IncidentEdge v j ∧
      c13EdgeColor e = c13LabelPair (c13CycleTuple n v.val j) := by
  rcases c13_incident_edge_cases he hv with h0 | h1 | h2 | h3
  · refine ⟨0, ?_, ?_⟩
    · simpa [c13IncidentEdge] using h0
    · rw [c13EdgeColor_step1 hn _ h0]
      simp [c13CycleTuple]
  · refine ⟨1, ?_, ?_⟩
    · simpa [c13IncidentEdge] using h1
    · have he : e = s(v - 1, (v - 1) + 1) := by simpa using h1
      rw [c13EdgeColor_step1 hn _ he]
      have hvcast : (v.val : ZMod n) = v := ZMod.natCast_zmod_val v
      have hval : (v - 1).val = c13Prev n 1 v.val := by
        rw [← hvcast]
        simpa using (c13_zmod_sub_val_prev (n := n) (d := 1) (i := v.val)
          (by decide) (by omega) (ZMod.val_lt v))
      rw [hval]
      rfl
  · refine ⟨2, ?_, ?_⟩
    · simpa [c13IncidentEdge] using h2
    · rw [c13EdgeColor_step3 hn _ h2]
      simp [c13CycleTuple]
  · refine ⟨3, ?_, ?_⟩
    · simpa [c13IncidentEdge] using h3
    · have he : e = s(v - 3, (v - 3) + 3) := by simpa using h3
      rw [c13EdgeColor_step3 hn _ he]
      have hvcast : (v.val : ZMod n) = v := ZMod.natCast_zmod_val v
      have hval : (v - 3).val = c13Prev n 3 v.val := by
        rw [← hvcast]
        simpa using (c13_zmod_sub_val_prev (n := n) (d := 3) (i := v.val)
          (by decide) (by omega) (ZMod.val_lt v))
      rw [hval]
      rfl

private theorem c13PanelBase7_good :
    ∀ v : Fin 7, c13StripGood (c13StripVertexTuple v.val
      (c13BaseStep1 7) (c13BaseStep3 7) (fun _ => 3)
      (fun v => if v = 0 then 4 else 6)) := by
  intro v
  fin_cases v <;> unfold c13StripGood c13StripVertexTuple c13LabelPair c13LabelCode
    c13BaseStep1 c13BaseStep3 <;> decide

private theorem c13PanelBase9_good :
    ∀ v : Fin 9, c13StripGood (c13StripVertexTuple v.val
      (c13BaseStep1 9) (c13BaseStep3 9) (fun _ => 3)
      (fun v => if v = 0 then 4 else 6)) := by
  intro v
  fin_cases v <;> unfold c13StripGood c13StripVertexTuple c13LabelPair c13LabelCode
    c13BaseStep1 c13BaseStep3 <;> decide

private theorem c13PanelBase11_good :
    ∀ v : Fin 11, c13StripGood (c13StripVertexTuple v.val
      (c13BaseStep1 11) (c13BaseStep3 11) (fun _ => 3)
      (fun v => if v = 0 then 4 else 6)) := by
  intro v
  fin_cases v <;> unfold c13StripGood c13StripVertexTuple c13LabelPair c13LabelCode
    c13BaseStep1 c13BaseStep3 <;> decide

private theorem c13PanelExtension_good :
    ∀ v : Fin 6, c13StripGood (c13StripVertexTuple v.val
      c13ExtStep1 c13ExtStep3 (fun _ => 3)
      (fun v => if v = 0 then 4 else 6)) := by
  intro v
  fin_cases v <;> unfold c13StripGood c13StripVertexTuple c13LabelPair c13LabelCode
    c13ExtStep1 c13ExtStep3 <;> decide

private theorem c13Base_decomposition {n : Nat} (hn : 7 ≤ n) (hodd : Odd n) :
    ∃ m, n = c13Base n + 6 * m := by
  obtain ⟨q, hq⟩ := hodd
  have hres : n % 6 = 1 ∨ n % 6 = 3 ∨ n % 6 = 5 := by omega
  rcases hres with hres | hres | hres
  · have hb : c13Base n = 7 := by simp [c13Base, hres]
    have hm : 6 ∣ n - 7 := by apply Nat.dvd_of_mod_eq_zero; omega
    obtain ⟨m, hm⟩ := hm
    refine ⟨m, ?_⟩
    rw [hb]
    omega
  · have hb : c13Base n = 9 := by simp [c13Base, hres]
    have hm : 6 ∣ n - 9 := by apply Nat.dvd_of_mod_eq_zero; omega
    obtain ⟨m, hm⟩ := hm
    refine ⟨m, ?_⟩
    rw [hb]
    omega
  · have hb : c13Base n = 11 := by simp [c13Base, hres]
    have hm : 6 ∣ n - 11 := by apply Nat.dvd_of_mod_eq_zero; omega
    obtain ⟨m, hm⟩ := hm
    refine ⟨m, ?_⟩
    rw [hb]
    omega

private theorem c13Base_right_steps (b : Nat)
    (hb : b = 7 ∨ b = 9 ∨ b = 11) :
    c13BaseStep1 b (b - 1) = 3 ∧
    c13BaseStep3 b (b - 3) = 4 ∧ c13BaseStep3 b (b - 2) = 6 ∧
    c13BaseStep3 b (b - 1) = 6 ∧ c13ExtStep1 5 = 3 ∧
    c13ExtStep3 3 = 4 ∧ c13ExtStep3 4 = 6 ∧ c13ExtStep3 5 = 6 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem c13Base_good {b : Nat} (hb : b = 7 ∨ b = 9 ∨ b = 11) :
    ∀ v : Fin b, c13StripGood (c13StripVertexTuple v.val
      (c13BaseStep1 b) (c13BaseStep3 b) (fun _ => 3)
      (fun v => if v = 0 then 4 else 6)) := by
  rcases hb with rfl | rfl | rfl
  · exact c13PanelBase7_good
  · exact c13PanelBase9_good
  · exact c13PanelBase11_good

private theorem c13Extension_good :
    ∀ v : Fin 6, c13StripGood (c13StripVertexTuple v.val
      c13ExtStep1 c13ExtStep3 (fun _ => 3)
      (fun v => if v = 0 then 4 else 6)) := c13PanelExtension_good

private theorem c13Extension_noClass0 (i : Fin 6) :
    ¬ ∃ j, (c13LabelPair (c13StripVertexTuple i.val c13ExtStep1 c13ExtStep3
      (fun _ => 3) (fun v => if v = 0 then 4 else 6) j)).1 = 0 := by
  fin_cases i <;> decide

private theorem c13Step1_ext {n b i r : Nat}
    (hbase : c13Base n = b) (hib : b ≤ i) (hrem : (i - b) % 6 = r) :
    c13Step1 n i = c13ExtStep1 r := by
  unfold c13Step1
  rw [hbase]
  simp [not_lt.mpr hib, hrem]

private theorem c13Step3_ext {n b i r : Nat}
    (hbase : c13Base n = b) (hib : b ≤ i) (hrem : (i - b) % 6 = r) :
    c13Step3 n i = c13ExtStep3 r := by
  unfold c13Step3
  rw [hbase]
  simp [not_lt.mpr hib, hrem]

private theorem c13Step1_base {n b i : Nat}
    (hbase : c13Base n = b) (hib : i < b) :
    c13Step1 n i = c13BaseStep1 b i := by
  simp [c13Step1, hbase, hib]

private theorem c13Step3_base {n b i : Nat}
    (hbase : c13Base n = b) (hib : i < b) :
    c13Step3 n i = c13BaseStep3 b i := by
  simp [c13Step3, hbase, hib]

private theorem c13CycleTuple_extension_eq {n b m q r : Nat}
    (hbase : c13Base n = b) (hb : b = 7 ∨ b = 9 ∨ b = 11)
    (hn : n = b + 6 * m) (hq : q < m) (hr : r < 6) :
    c13CycleTuple n (b + 6 * q + r) = c13StripVertexTuple r
      c13ExtStep1 c13ExtStep3 (fun _ => 3)
      (fun v => if v = 0 then 4 else 6) := by
  have hsteps := c13Base_right_steps b hb
  have hi : b + 6 * q + r < n := by omega
  have hp1 : c13Prev n 1 (b + 6 * q + r) = b + 6 * q + r - 1 := by
    rw [c13Prev_eq (by omega) hi]
    simp [show ¬ b + 6 * q + r < 1 by omega]
  have hp3 : c13Prev n 3 (b + 6 * q + r) = b + 6 * q + r - 3 := by
    rw [c13Prev_eq (by omega) hi]
    simp [show ¬ b + 6 * q + r < 3 by omega]
  have hout1 : c13Step1 n (b + 6 * q + r) = c13ExtStep1 r :=
    c13Step1_ext hbase (by omega) (by omega)
  have hout3 : c13Step3 n (b + 6 * q + r) = c13ExtStep3 r :=
    c13Step3_ext hbase (by omega) (by omega)
  have hin1 : c13Step1 n (b + 6 * q + r - 1) =
      if r = 0 then 3 else c13ExtStep1 (r - 1) := by
    by_cases hr0 : r = 0
    · subst r
      by_cases hq0 : q = 0
      · subst q
        have hidx : b + 6 * 0 + 0 - 1 = b - 1 := by omega
        rw [hidx, c13Step1_base hbase (by omega)]
        exact hsteps.1
      · have hrem : (b + 6 * q + 0 - 1 - b) % 6 = 5 := by omega
        simpa [c13ExtStep1] using c13Step1_ext hbase (by omega) hrem
    · have hrem : (b + 6 * q + r - 1 - b) % 6 = r - 1 := by omega
      have hlt : b ≤ b + 6 * q + r - 1 := by omega
      simpa [hr0] using c13Step1_ext hbase hlt hrem
  have hin3 : c13Step3 n (b + 6 * q + r - 3) =
      (if r < 3 then (if r = 0 then 4 else 6) else c13ExtStep3 (r - 3)) := by
    by_cases hr0 : r = 0
    · subst r
      by_cases hq0 : q = 0
      · subst q
        have hidx : b + 6 * 0 + 0 - 3 = b - 3 := by omega
        rw [hidx, c13Step3_base hbase (by omega)]
        exact hsteps.2.1
      · have hrem : (b + 6 * q + 0 - 3 - b) % 6 = 3 := by omega
        simpa [c13ExtStep3] using c13Step3_ext hbase (by omega) hrem
    · by_cases hr1 : r = 1
      · subst r
        by_cases hq0 : q = 0
        · subst q
          have hidx : b + 6 * 0 + 1 - 3 = b - 2 := by omega
          rw [hidx, c13Step3_base hbase (by omega)]
          exact hsteps.2.2.1
        · have hrem : (b + 6 * q + 1 - 3 - b) % 6 = 4 := by omega
          simpa [c13ExtStep3] using c13Step3_ext hbase (by omega) hrem
      · by_cases hr2 : r = 2
        · subst r
          by_cases hq0 : q = 0
          · subst q
            have hidx : b + 6 * 0 + 2 - 3 = b - 1 := by omega
            rw [hidx, c13Step3_base hbase (by omega)]
            exact hsteps.2.2.2.1
          · have hrem : (b + 6 * q + 2 - 3 - b) % 6 = 5 := by omega
            simpa [c13ExtStep3] using c13Step3_ext hbase (by omega) hrem
        · have hrem : (b + 6 * q + r - 3 - b) % 6 = r - 3 := by omega
          have hlt : b ≤ b + 6 * q + r - 3 := by omega
          have hrge : 3 ≤ r := by omega
          simpa [hr0, hr1, hr2, show ¬ r < 3 by omega] using
            c13Step3_ext hbase hlt hrem
  funext j
  fin_cases j <;> simp [c13CycleTuple, c13StripVertexTuple,
    hp1, hp3, hout1, hout3, hin1, hin3, c13LabelCode]

private theorem c13Step1_last {n b m : Nat}
    (hbase : c13Base n = b) (hb : b = 7 ∨ b = 9 ∨ b = 11)
    (hn : n = b + 6 * m) : c13Step1 n (n - 1) = 3 := by
  have hstep := c13Base_right_steps b hb
  by_cases hm : m = 0
  · subst m
    have hidx : n - 1 = b - 1 := by omega
    rw [hidx, c13Step1_base hbase (by omega)]
    exact hstep.1
  · have hrem : (n - 1 - b) % 6 = 5 := by omega
    simpa [c13ExtStep1] using c13Step1_ext hbase (by omega) hrem

private theorem c13Step3_last {n b m : Nat}
    (hbase : c13Base n = b) (hb : b = 7 ∨ b = 9 ∨ b = 11)
    (hn : n = b + 6 * m) : c13Step3 n (n - 1) = 6 := by
  have hstep := c13Base_right_steps b hb
  by_cases hm : m = 0
  · subst m
    have hidx : n - 1 = b - 1 := by omega
    rw [hidx, c13Step3_base hbase (by omega)]
    exact hstep.2.2.2.1
  · have hrem : (n - 1 - b) % 6 = 5 := by omega
    simpa [c13ExtStep3] using c13Step3_ext hbase (by omega) hrem

private theorem c13Step3_penultimate {n b m : Nat}
    (hbase : c13Base n = b) (hb : b = 7 ∨ b = 9 ∨ b = 11)
    (hn : n = b + 6 * m) : c13Step3 n (n - 2) = 6 := by
  have hstep := c13Base_right_steps b hb
  by_cases hm : m = 0
  · subst m
    have hidx : n - 2 = b - 2 := by omega
    rw [hidx, c13Step3_base hbase (by omega)]
    exact hstep.2.2.1
  · have hrem : (n - 2 - b) % 6 = 4 := by omega
    simpa [c13ExtStep3] using c13Step3_ext hbase (by omega) hrem

private theorem c13Step3_prepenultimate {n b m : Nat}
    (hbase : c13Base n = b) (hb : b = 7 ∨ b = 9 ∨ b = 11)
    (hn : n = b + 6 * m) : c13Step3 n (n - 3) = 4 := by
  have hstep := c13Base_right_steps b hb
  by_cases hm : m = 0
  · subst m
    have hidx : n - 3 = b - 3 := by omega
    rw [hidx, c13Step3_base hbase (by omega)]
    exact hstep.2.1
  · have hrem : (n - 3 - b) % 6 = 3 := by omega
    simpa [c13ExtStep3] using c13Step3_ext hbase (by omega) hrem

private theorem c13CycleTuple_base_eq {n b m : Nat}
    (hbase : c13Base n = b) (hb : b = 7 ∨ b = 9 ∨ b = 11)
    (hn : n = b + 6 * m) (i : Fin b) :
    c13CycleTuple n i.val = c13StripVertexTuple i.val
      (c13BaseStep1 b) (c13BaseStep3 b) (fun _ => 3)
      (fun v => if v = 0 then 4 else 6) := by
  have hp1 : c13Prev n 1 i.val = if i.val = 0 then n - 1 else i.val - 1 := by
    rw [c13Prev_eq (by omega) (by omega)]
    by_cases hi : i.val = 0
    · simp [hi]
    · have hnz : ¬ i.val < 1 := by omega
      simp [hi, hnz]
  have hp3 : c13Prev n 3 i.val =
      if i.val < 3 then n + i.val - 3 else i.val - 3 :=
    c13Prev_eq (by omega) (by omega)
  have hout1 : c13Step1 n i.val = c13BaseStep1 b i.val :=
    c13Step1_base hbase i.isLt
  have hout3 : c13Step3 n i.val = c13BaseStep3 b i.val :=
    c13Step3_base hbase i.isLt
  have hin1 : c13Step1 n (c13Prev n 1 i.val) =
      if i.val = 0 then 3 else c13BaseStep1 b (i.val - 1) := by
    rw [hp1]
    by_cases hi : i.val = 0
    · simp only [ite_eq_left hi]
      rw [c13Step1_last hbase hb hn]
    · simp only [ite_eq_right hi]
      rw [c13Step1_base hbase (by omega)]
  have hin3 : c13Step3 n (c13Prev n 3 i.val) =
      if i.val < 3 then (if i.val = 0 then 4 else 6)
      else c13BaseStep3 b (i.val - 3) := by
    rw [hp3]
    by_cases h0 : i.val = 0
    · simp only [ite_eq_left (by omega : i.val < 3)]
      simp only [ite_eq_left h0]
      have hidx : n + i.val - 3 = n - 3 := by omega
      rw [hidx, c13Step3_prepenultimate hbase hb hn]
    · by_cases h1 : i.val = 1
      · simp only [ite_eq_left (by omega : i.val < 3)]
        simp only [ite_eq_right h0]
        have hidx : n + i.val - 3 = n - 2 := by omega
        rw [hidx, c13Step3_penultimate hbase hb hn]
      · by_cases h2 : i.val = 2
        · simp only [ite_eq_left (by omega : i.val < 3)]
          simp only [ite_eq_right h0]
          have hidx : n + i.val - 3 = n - 1 := by omega
          rw [hidx, c13Step3_last hbase hb hn]
        · have hlarge : ¬ i.val < 3 := by omega
          simp only [ite_eq_right hlarge]
          rw [c13Step3_base hbase (by omega)]
  funext j
  fin_cases j <;> simp [c13CycleTuple, c13StripVertexTuple,
    hout1, hout3, hin1, hin3, c13LabelCode]

private theorem c13CycleTuple_good {n : Nat} (hn : 7 ≤ n) (hodd : Odd n) :
    ∀ i : Fin n, c13StripGood (c13CycleTuple n i.val) := by
  obtain ⟨m, hnform⟩ := c13Base_decomposition hn hodd
  have hb : c13Base n = 7 ∨ c13Base n = 9 ∨ c13Base n = 11 := by
    unfold c13Base
    have hres : n % 6 = 1 ∨ n % 6 = 3 ∨ n % 6 = 5 := by
      obtain ⟨q, hq⟩ := hodd
      omega
    rcases hres with hres | hres | hres <;> simp [hres]
  intro i
  by_cases hbaseI : i.val < c13Base n
  · let b := c13Base n
    have hbnd : i.val < b := by simpa [b] using hbaseI
    have hbEq : b = 7 ∨ b = 9 ∨ b = 11 := by simpa [b] using hb
    have htuple := c13CycleTuple_base_eq (n := n) (b := b) (m := m)
      (by rfl) hbEq (by simpa [b] using hnform) ⟨i.val, hbnd⟩
    rw [htuple]
    exact c13Base_good hbEq ⟨i.val, hbnd⟩
  · let b := c13Base n
    have hbn : n = b + 6 * m := by simpa [b] using hnform
    have hbi : b ≤ i.val := Nat.le_of_not_lt (by simpa [b] using hbaseI)
    let q := (i.val - b) / 6
    let r := (i.val - b) % 6
    have hr : r < 6 := Nat.mod_lt _ (by decide)
    have hdecomp : i.val = b + 6 * q + r := by
      dsimp [q, r]
      have hd := Nat.mod_add_div (i.val - b) 6
      omega
    have hq : q < m := by dsimp [q]; omega
    have hbEq : b = 7 ∨ b = 9 ∨ b = 11 := by simpa [b] using hb
    have htuple := c13CycleTuple_extension_eq (n := n) (b := b) (m := m)
      (q := q) (r := r) (by rfl) hbEq hbn hq hr
    rw [hdecomp, htuple]
    exact c13Extension_good ⟨r, hr⟩

private theorem c13IncidentVertexMem {n : Nat} (v : ZMod n) (j : Fin 4) :
    v ∈ c13IncidentEdge v j := by
  fin_cases j <;> simp [c13IncidentEdge]

private theorem c13EdgeColor_incident {n : Nat} [NeZero n]
    (hn : 7 ≤ n) (v : ZMod n) (j : Fin 4) :
    c13EdgeColor (c13IncidentEdge v j) =
      c13LabelPair (c13CycleTuple n v.val j) := by
  fin_cases j
  · change c13EdgeColor (c13IncidentEdge v 0) = c13LabelPair (c13CycleTuple n v.val 0)
    have h : c13IncidentEdge v 0 = s(v, v + 1) := by simp [c13IncidentEdge]
    rw [c13EdgeColor_step1 hn _ h]
    simp [c13CycleTuple]
  · change c13EdgeColor (c13IncidentEdge v 1) = c13LabelPair (c13CycleTuple n v.val 1)
    have hvcast : (v.val : ZMod n) = v := ZMod.natCast_zmod_val v
    have hval : (v - 1).val = c13Prev n 1 v.val := by
      rw [← hvcast]
      simpa using (c13_zmod_sub_val_prev (n := n) (d := 1) (i := v.val)
        (by decide) (by omega) (ZMod.val_lt v))
    have h : c13IncidentEdge v 1 = s(v - 1, (v - 1) + 1) := by simp [c13IncidentEdge]
    rw [c13EdgeColor_step1 hn _ h]
    rw [hval]
    rfl
  · change c13EdgeColor (c13IncidentEdge v 2) = c13LabelPair (c13CycleTuple n v.val 2)
    have h : c13IncidentEdge v 2 = s(v, v + 3) := by simp [c13IncidentEdge]
    rw [c13EdgeColor_step3 hn _ h]
    simp [c13CycleTuple]
  · change c13EdgeColor (c13IncidentEdge v 3) = c13LabelPair (c13CycleTuple n v.val 3)
    have hvcast : (v.val : ZMod n) = v := ZMod.natCast_zmod_val v
    have hval : (v - 3).val = c13Prev n 3 v.val := by
      rw [← hvcast]
      simpa using (c13_zmod_sub_val_prev (n := n) (d := 3) (i := v.val)
        (by decide) (by omega) (ZMod.val_lt v))
    have h : c13IncidentEdge v 3 = s(v - 3, (v - 3) + 3) := by simp [c13IncidentEdge]
    rw [c13EdgeColor_step3 hn _ h]
    rw [hval]
    rfl

private def c13TupleUsesClass0 (xs : Fin 4 → C13Label) : Bool :=
  decide (∃ j, (c13LabelPair (xs j)).1 = 0)

/-- The vertices whose local C_n(1,3) strip touches the distinguished class. -/
def circ13MarkedSupport (n : Nat) [NeZero n] : Finset (ZMod n) :=
  by
    classical
    exact
      let base := if n % 6 = 1 then 7 else if n % 6 = 3 then 9 else 11
      let prev := fun d i => (i + n - d) % n
      let step1 := fun i =>
        if i < base then
          if base = 7 then ([1, 5, 3, 1, 3, 5, 3] : List Nat).getD i 3
          else if base = 9 then ([5, 1, 5, 1, 3, 1, 3, 5, 3] : List Nat).getD i 3
          else ([5, 1, 5, 1, 5, 1, 3, 5, 3, 5, 3] : List Nat).getD i 3
        else ([5, 3, 5, 3, 5, 3] : List Nat).getD ((i - base) % 6) 3
      let step3 := fun i =>
        if i < base then
          if base = 7 then ([2, 2, 4, 4, 4, 6, 6] : List Nat).getD i 6
          else if base = 9 then ([6, 2, 2, 2, 4, 4, 4, 6, 6] : List Nat).getD i 6
          else ([6, 2, 2, 2, 6, 6, 4, 4, 4, 6, 6] : List Nat).getD i 6
        else ([6, 4, 4, 4, 6, 6] : List Nat).getD ((i - base) % 6) 6
      let cycleLabel := fun (i : Nat) (j : Nat) =>
        let raw := match j with
          | 0 => step1 i
          | 1 => step1 (prev 1 i)
          | 2 => step3 i
          | _ => step3 (prev 3 i)
        (raw + 5) % 6
      let hasClass0 := fun (i : Nat) =>
        cycleLabel i 0 / 2 == 0 || cycleLabel i 1 / 2 == 0 ||
          cycleLabel i 2 / 2 == 0 || cycleLabel i 3 / 2 == 0
      Finset.univ.filter (fun v => hasClass0 v.val = true)

private theorem circ13MarkedSupport_eq_tupleFilter (n : Nat) [NeZero n] :
    circ13MarkedSupport n = Finset.univ.filter
      (fun v => c13TupleUsesClass0 (c13CycleTuple n v.val) = true) := by
  classical
  ext v
  simp only [circ13MarkedSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  simp [c13TupleUsesClass0, c13CycleTuple, c13LabelCode, c13LabelPair,
    c13Step1, c13Step3, c13Base, c13BaseStep1, c13BaseStep3,
    c13ExtStep1, c13ExtStep3, c13Prev, Fin.exists_fin_succ]
  tauto

private def c13BaseClass0Support (b : Nat) : Finset (Fin b) :=
  Finset.univ.filter (fun i => c13TupleUsesClass0 (c13StripVertexTuple i.val
    (c13BaseStep1 b) (c13BaseStep3 b) (fun _ => 3)
    (fun v => if v = 0 then 4 else 6)) = true)

private theorem c13BaseClass0Support_card {b : Nat}
    (hb : b = 7 ∨ b = 9 ∨ b = 11) : (c13BaseClass0Support b).card ≤ 6 := by
  classical
  rcases hb with rfl | rfl | rfl <;>
    simp [c13BaseClass0Support, c13TupleUsesClass0, c13StripVertexTuple,
      c13LabelPair, c13LabelCode, c13BaseStep1, c13BaseStep3] <;> decide

private theorem c13_localClass0_support_subset_base {n : Nat} [NeZero n]
    (hn : 7 ≤ n) (hodd : Odd n) {v : ZMod n}
    (hv : v ∈ circ13MarkedSupport n) : v.val < c13Base n := by
  classical
  rw [circ13MarkedSupport_eq_tupleFilter] at hv
  obtain ⟨m, hnform⟩ := c13Base_decomposition hn hodd
  have hb : c13Base n = 7 ∨ c13Base n = 9 ∨ c13Base n = 11 := by
    unfold c13Base
    have hres : n % 6 = 1 ∨ n % 6 = 3 ∨ n % 6 = 5 := by
      obtain ⟨q, hq⟩ := hodd
      omega
    rcases hres with hres | hres | hres <;> simp [hres]
  have huse : c13TupleUsesClass0 (c13CycleTuple n v.val) = true :=
    Finset.mem_filter.mp hv |>.2
  by_contra hnot
  have hle : c13Base n ≤ v.val := Nat.le_of_not_lt hnot
  let b := c13Base n
  have hbn : n = b + 6 * m := by simpa [b] using hnform
  have hvlt : v.val < n := ZMod.val_lt v
  let q := (v.val - b) / 6
  let r := (v.val - b) % 6
  have hr : r < 6 := Nat.mod_lt _ (by decide)
  have hdecomp : v.val = b + 6 * q + r := by
    dsimp [q, r]
    have hd := Nat.mod_add_div (v.val - b) 6
    omega
  have hlt : v.val - b < 6 * m := by omega
  have hq : q < m := by
    dsimp [q]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 6)).2 (by simpa [Nat.mul_comm] using hlt)
  have hbEq : b = 7 ∨ b = 9 ∨ b = 11 := by simpa [b] using hb
  have htuple := c13CycleTuple_extension_eq (n := n) (b := b) (m := m)
    (q := q) (r := r) (by rfl) hbEq hbn hq hr
  rw [hdecomp, htuple] at huse
  have hnotuse := c13Extension_noClass0 ⟨r, hr⟩
  exact hnotuse (of_decide_eq_true huse)

private theorem c13_localClass0Support_card {n : Nat} [NeZero n]
    (hn : 7 ≤ n) (hodd : Odd n) : (circ13MarkedSupport n).card ≤ 6 := by
  classical
  obtain ⟨m, hnform⟩ := c13Base_decomposition hn hodd
  let b := c13Base n
  let B := c13BaseClass0Support b
  let emb : Fin b → ZMod n := fun i => i.val
  have hb : b = 7 ∨ b = 9 ∨ b = 11 := by simpa [b] using
    (show c13Base n = 7 ∨ c13Base n = 9 ∨ c13Base n = 11 from by
      unfold c13Base
      have hres : n % 6 = 1 ∨ n % 6 = 3 ∨ n % 6 = 5 := by
        obtain ⟨q, hq⟩ := hodd
        omega
      rcases hres with hres | hres | hres <;> simp [hres])
  have hbn : n = b + 6 * m := by simpa [b] using hnform
  have hinj : Function.Injective emb := by
    intro i j hij
    apply Fin.ext
    have hv := congrArg ZMod.val hij
    have hi : i.val < n := by have hi' := i.isLt; omega
    have hj : j.val < n := by have hj' := j.isLt; omega
    simpa [emb, ZMod.val_natCast, Nat.mod_eq_of_lt hi,
      Nat.mod_eq_of_lt hj] using hv
  have hsub : circ13MarkedSupport n ⊆ B.image emb := by
    intro v hv
    rw [circ13MarkedSupport_eq_tupleFilter] at hv
    have hvbase := c13_localClass0_support_subset_base hn hodd hv
    let i : Fin b := ⟨v.val, by simpa [b] using hvbase⟩
    have htuple := c13CycleTuple_base_eq (n := n) (b := b) (m := m)
      (by rfl) hb hbn i
    have hi : i ∈ B := by
      change i ∈ c13BaseClass0Support b
      simp only [c13BaseClass0Support, Finset.mem_filter, Finset.mem_univ, true_and]
      have huse : c13TupleUsesClass0 (c13CycleTuple n v.val) = true :=
        Finset.mem_filter.mp hv |>.2
      rw [htuple] at huse
      exact huse
    apply Finset.mem_image.mpr
    refine ⟨i, hi, ?_⟩
    change (v.val : ZMod n) = v
    exact ZMod.natCast_zmod_val v
  calc
    (circ13MarkedSupport n).card ≤ (B.image emb).card := Finset.card_le_card hsub
    _ ≤ B.card := Finset.card_image_le
    _ ≤ 6 := c13BaseClass0Support_card hb

/-- The odd circulant C_n(1,3) has a three-class even-cycle decomposition. -/
private theorem c13_localECDColoring {n : Nat} [NeZero n]
    (hn : 7 ≤ n) (hodd : Odd n) :
    MECD.LocalECDColoring (Graph.ofSimpleGraph (c13Graph n)) 3
      (fun e => (((c13EdgeColor e).1 : ℕ), (c13EdgeColor e).2)) := by
  have hgood : ∀ v : ZMod n, c13StripGood (c13CycleTuple n v.val) := by
    intro v
    exact c13CycleTuple_good hn hodd ⟨v.val, ZMod.val_lt v⟩
  refine MECD.localECDColoring_of_fin c13EdgeColor ?_ ?_
  · intro v e e' hve hve' hee' hgroup
    have he : e ∈ (c13Graph n).edgeSet := ((Graph.ofSimpleGraph_inc _).mp hve).1
    have he' : e' ∈ (c13Graph n).edgeSet := ((Graph.ofSimpleGraph_inc _).mp hve').1
    obtain ⟨i, heq, hci⟩ := c13_color_eq_at_incident hn v e he
      ((Graph.ofSimpleGraph_inc _).mp hve).2
    obtain ⟨j, heq', hcj⟩ := c13_color_eq_at_incident hn v e' he'
      ((Graph.ofSimpleGraph_inc _).mp hve').2
    have hij : i ≠ j := by
      intro hij
      apply hee'
      calc
        e = c13IncidentEdge v i := heq
        _ = c13IncidentEdge v j := by rw [hij]
        _ = e' := heq'.symm
    have hgroup' : (c13LabelPair (c13CycleTuple n v.val i)).1 =
        (c13LabelPair (c13CycleTuple n v.val j)).1 := by
      rw [← hci, ← hcj]
      exact hgroup
    have hparity := (hgood v).1 i j hij hgroup'
    simpa [hci, hcj] using hparity
  · intro v e hve
    have he : e ∈ (c13Graph n).edgeSet := ((Graph.ofSimpleGraph_inc _).mp hve).1
    obtain ⟨i, heq, hci⟩ := c13_color_eq_at_incident hn v e he
      ((Graph.ofSimpleGraph_inc _).mp hve).2
    obtain ⟨j, hij, hmate⟩ := (hgood v).2 i
    have hve' : v ∈ c13IncidentEdge v j := c13IncidentVertexMem v j
    have hinc' : (Graph.ofSimpleGraph (c13Graph n)).Inc (c13IncidentEdge v j) v :=
      (Graph.ofSimpleGraph_inc _).mpr ⟨c13IncidentEdge_mem hn v j, hve'⟩
    have hcmate : c13EdgeColor (c13IncidentEdge v j) = c13LabelPair (c13CycleTuple n v.val j) :=
      c13EdgeColor_incident hn v j
    refine ⟨c13IncidentEdge v j, hinc', ?_, ?_⟩
    · intro hee
      have hcolor : c13EdgeColor (c13IncidentEdge v j) = c13EdgeColor e :=
        congrArg c13EdgeColor hee
      have hpair : c13LabelPair (c13CycleTuple n v.val i) =
          c13LabelPair (c13CycleTuple n v.val j) := by
        calc
          _ = c13EdgeColor e := hci.symm
          _ = c13EdgeColor (c13IncidentEdge v j) := hcolor.symm
          _ = _ := hcmate
      exact ((hgood v).1 i j hij hmate) (congrArg Prod.snd hpair)
    · rw [hcmate, hci]
      exact hmate.symm

/-- The odd circulant C_n(1,3) has an even-cycle decomposition with three classes, for every odd
n ≥ 7 (shared form). -/
theorem hasKECD_circ13 {n : Nat} [NeZero n] (hn : 7 ≤ n) (hodd : Odd n) :
    Graph.HasKECD (Graph.ofSimpleGraph
      (SimpleGraph.circulantGraph ({(1 : ZMod n), 3} : Set (ZMod n)))) 3 :=
  (MECD.hasKECD_iff_exists_localECDColouring (Set.toFinite _)).2
    ⟨_, c13_localECDColoring hn hodd⟩

/-- The C_n(1,3) local colouring has a class-zero support of at most six vertices: every vertex
incident with an edge of class `0` lies in `circ13MarkedSupport`. -/
theorem exists_marked_localECDColoring_circ13 {n : Nat} [NeZero n]
    (hn : 7 ≤ n) (hodd : Odd n) :
    ∃ f : Sym2 (ZMod n) → ℕ × Bool,
      MECD.LocalECDColoring (Graph.ofSimpleGraph
        (SimpleGraph.circulantGraph ({(1 : ZMod n), 3} : Set (ZMod n)))) 3 f ∧
      (∀ e ∈ (SimpleGraph.circulantGraph ({(1 : ZMod n), 3} : Set (ZMod n))).edgeSet,
        ∀ v, v ∈ e → (f e).1 = 0 → v ∈ circ13MarkedSupport n) ∧
      (circ13MarkedSupport n).card ≤ 6 :=
  ⟨_, c13_localECDColoring hn hodd, fun e he v hv hc0 => by
    obtain ⟨j, _, hinc⟩ := c13_color_eq_at_incident hn v e he hv
    have hc0' : (c13EdgeColor e).1 = 0 := Fin.ext hc0
    have htupleClass : (c13LabelPair (c13CycleTuple n v.val j)).1 = 0 := by
      rw [← hinc]
      exact hc0'
    have huses : c13TupleUsesClass0 (c13CycleTuple n v.val) = true := by
      change decide (∃ j, (c13LabelPair (c13CycleTuple n v.val j)).1 = 0) = true
      exact decide_eq_true ⟨j, htupleClass⟩
    rw [circ13MarkedSupport_eq_tupleFilter]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huses⟩,
    c13_localClass0Support_card hn hodd⟩

/-- The C_n(1,3) strip colouring with the odd-order lower bound: the exact index is three. -/
theorem isECDIndex_circ13 {n : Nat} [NeZero n]
    (hn : 7 ≤ n) (hodd : Odd n) :
    Graph.IsECDIndex (Graph.ofSimpleGraph
      (SimpleGraph.circulantGraph ({(1 : ZMod n), 3} : Set (ZMod n)))) 3 := by
  classical
  let g : Fin 2 → Nat := fun i => 2 * i.val + 1
  have hsteps : Set.range (fun i : Fin 2 => (g i : ZMod n)) =
      ({(1 : ZMod n), 3} : Set (ZMod n)) := by
    ext z
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [g]
    · intro hz
      rcases hz with hz | hz
      · refine ⟨0, ?_⟩
        simpa [g] using hz.symm
      · refine ⟨1, ?_⟩
        simpa [g] using hz.symm
  have hginj : Function.Injective g := by
    intro i j hij
    apply Fin.ext
    dsimp [g] at hij
    omega
  have hgpos : ∀ i, 0 < g i := by
    intro i
    dsimp [g]
    omega
  have hghalf : ∀ i, 2 * g i < n := by
    intro i
    have hi : i.val < 2 := i.isLt
    dsimp [g]
    omega
  have hdegree : ∀ v : ZMod n, (Graph.ofSimpleGraph (c13Graph n)).degree v = 4 * 1 := by
    intro v
    rw [Graph.degree_ofSimpleGraph]
    let R : SimpleGraph (ZMod n) := SimpleGraph.circulantGraph
      (Set.range fun i : Fin 2 => (g i : ZMod n))
    have hgen := MECD.circulant_natCast_generator_degree g hginj hgpos hghalf v
    have hgenNat : Nat.card (R.neighborSet v) = 4 := by
      rw [Nat.card_eq_fintype_card, R.card_neighborSet_eq_degree]
      simpa [R] using hgen
    have hneighbors : (c13Graph n).neighborSet v = R.neighborSet v := by
      ext w
      simp [R, c13Graph, SimpleGraph.circulantGraph, hsteps]
    rw [← (c13Graph n).card_neighborSet_eq_degree]
    rw [← Nat.card_eq_fintype_card, hneighbors]
    exact hgenNat
  have hoddCard : Odd (Fintype.card (ZMod n)) := by
    simpa using hodd
  refine ⟨hasKECD_circ13 hn hodd, ?_⟩
  intro k hk
  have hlower := MECD.ecdIndex_ge_halfDegree_add_one_of_odd_order_of_fourRegular
    (G := Graph.ofSimpleGraph (c13Graph n)) (r := 1) (by decide) (Set.toFinite _)
    (fun v _ => hdegree v) (by simpa using hoddCard)
  have hupper := Graph.ecdIndex_le_of_hasKECD hk
  rcases hlower with htop | hbound
  · rw [htop] at hupper
    have htople : (⊤ : ℕ∞) ≤ (k : ℕ∞) := hupper
    have heq : (⊤ : ℕ∞) = (k : ℕ∞) := le_antisymm htople le_top
    exact False.elim (ENat.natCast_ne_top k heq.symm)
  · have hbound' : ((3 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := le_trans hbound hupper
    exact_mod_cast hbound'

end MECD.CirculantStrips13
