module

public import MECD.CirculantExamples
public import MECD.OddOrderIndex

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Pairing steps in a quotient (`lem:quotient-steps`)

The Cayley graph of an abelian group `A` with connection set `± range s` is
`SimpleGraph.circulantGraph (Set.range s)`. The hypothesis `hsimple` says that the `4r` elements
`± s p` are distinct, so the graph is simple and `4r`-regular.

The quotient `B` of `A` carries the Cayley graph `circulantGraph (Set.range t)`, of maximum degree
`2r`. Vizing's theorem (`MECD.External.vizing_properColouring`, a cited axiom) gives a proper
`(2r+1)`-edge-colouring of the quotient. It is lifted to a local ecd colouring of the ambient graph:
an edge `{v, a}` with `a - v = ±s(i,b)` gets the class of the quotient edge `{phi v, phi a}` and the
parity bit `b`. The bit is read off from the difference, and it is well defined because the signed
steps are distinct (`hsimple`).
-/

namespace MECD.CayleySteps

open Graph

/-! ### Signs and signed steps -/

/-- `cqSv e x` is `x` for `e = false` and `-x` for `e = true`. -/
def cqSv {G : Type*} [AddCommGroup G] (e : Bool) (x : G) : G :=
  if e then -x else x

theorem cqSv_false {G : Type*} [AddCommGroup G] (x : G) : cqSv false x = x := rfl

theorem cqSv_true {G : Type*} [AddCommGroup G] (x : G) : cqSv true x = -x := rfl

theorem cqSv_sv {G : Type*} [AddCommGroup G] (e f : Bool) (x : G) :
    cqSv e (cqSv f x) = cqSv (Bool.xor e f) x := by
  cases e <;> cases f <;> simp [cqSv]

theorem cqSv_map {G H : Type*} [AddCommGroup G] [AddCommGroup H] (ψ : G →+ H) (e : Bool)
    (x : G) : ψ (cqSv e x) = cqSv e (ψ x) := by
  cases e <;> simp [cqSv]

theorem cqSv_ne_zero {G : Type*} [AddCommGroup G] {e : Bool} {x : G} (hx : x ≠ 0) :
    cqSv e x ≠ 0 := by
  cases e <;> simp [cqSv, hx]

theorem cq_not_ne (b : Bool) : (!b) ≠ b := by
  cases b <;> decide

/-- The signed step `cqStep s (p, e) = cqSv e (s p)`: this is `s p` for `e = false` and `-s p` for
`e = true`. Its injectivity is the hypothesis `hsimple`. -/
def cqStep {A : Type*} [AddCommGroup A] {r : ℕ} (s : Fin r × Bool → A)
    (x : (Fin r × Bool) × Bool) : A :=
  if x.2 then -s x.1 else s x.1

theorem cqStep_eq {A : Type*} [AddCommGroup A] {r : ℕ} (s : Fin r × Bool → A)
    (x : (Fin r × Bool) × Bool) : cqStep s x = cqSv x.2 (s x.1) := rfl

theorem cqStep_neg {A : Type*} [AddCommGroup A] {r : ℕ} (s : Fin r × Bool → A)
    (x : (Fin r × Bool) × Bool) : -cqStep s x = cqStep s (x.1, !x.2) := by
  obtain ⟨p, e⟩ := x
  cases e <;> simp [cqStep]

theorem cq_s_ne_zero {A : Type*} [AddCommGroup A] {r : ℕ} {s : Fin r × Bool → A}
    (hinj : Function.Injective (cqStep s)) (p : Fin r × Bool) : s p ≠ 0 := by
  intro h
  have h2 : cqStep s (p, false) = cqStep s (p, true) := by
    simp [cqStep, h]
  exact Bool.false_ne_true (congrArg (fun x : (Fin r × Bool) × Bool => x.2) (hinj h2))

theorem cqStep_ne_zero {A : Type*} [AddCommGroup A] {r : ℕ} {s : Fin r × Bool → A}
    (hs : ∀ p, s p ≠ 0) (x : (Fin r × Bool) × Bool) : cqStep s x ≠ 0 := by
  rw [cqStep_eq]
  exact cqSv_ne_zero (hs x.1)

/-! ### Adjacency in a circulant graph -/

theorem cq_adj_exists {G ι : Type*} [AddCommGroup G] (e : ι → G) {u w : G}
    (h : (SimpleGraph.circulantGraph (Set.range e)).Adj u w) :
    ∃ (i : ι) (b : Bool), w - u = cqSv b (e i) := by
  simp only [SimpleGraph.circulantGraph, SimpleGraph.fromRel_adj] at h
  obtain ⟨-, h1 | h1⟩ := h
  · obtain ⟨i, hi⟩ := h1
    exact ⟨i, true, by rw [cqSv_true, hi, neg_sub]⟩
  · obtain ⟨i, hi⟩ := h1
    exact ⟨i, false, by rw [cqSv_false, hi]⟩

theorem cq_adj_of_sub {G ι : Type*} [AddCommGroup G] (e : ι → G) {u w : G} (i : ι) (b : Bool)
    (hw : w - u = cqSv b (e i)) (he : e i ≠ 0) :
    (SimpleGraph.circulantGraph (Set.range e)).Adj u w := by
  have hne : u ≠ w := by
    intro h
    exact cqSv_ne_zero (e := b) he (by rw [← hw, h, sub_self])
  simp only [SimpleGraph.circulantGraph, SimpleGraph.fromRel_adj]
  refine ⟨hne, ?_⟩
  cases b
  · right
    exact ⟨i, by rw [hw, cqSv_false]⟩
  · left
    exact ⟨i, by rw [← neg_sub w u, hw, cqSv_true, neg_neg]⟩

theorem cq_adj_step {A : Type*} [AddCommGroup A] {r : ℕ} (s : Fin r × Bool → A) {u w : A}
    (h : (SimpleGraph.circulantGraph (Set.range s)).Adj u w) :
    ∃ x : (Fin r × Bool) × Bool, w - u = cqStep s x := by
  obtain ⟨p, b, hw⟩ := cq_adj_exists s h
  exact ⟨(p, b), hw⟩

/-! ### Degrees -/

theorem cq_degree_le {V ι : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (f : ι → V) [Fintype ι]
    (hset : G.neighborSet v ⊆ Set.range f) : G.degree v ≤ Fintype.card ι := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  calc (G.neighborFinset v).card ≤ (Finset.univ.image f).card := by
        apply Finset.card_le_card
        intro w hw
        have hadj : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hw
        have hmem : w ∈ G.neighborSet v := hadj
        obtain ⟨i, rfl⟩ := hset hmem
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    _ ≤ Fintype.card ι := by
        calc (Finset.univ.image f).card ≤ (Finset.univ : Finset ι).card := Finset.card_image_le
          _ = Fintype.card ι := Finset.card_univ

theorem cq_degree_eq {V ι : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (f : ι → V) [Fintype ι] (hf : Function.Injective f)
    (hset : G.neighborSet v = Set.range f) : G.degree v = Fintype.card ι := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hfin : G.neighborFinset v = Finset.univ.image f := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
    constructor
    · intro hadj
      have hmem : w ∈ G.neighborSet v := hadj
      rw [hset] at hmem
      obtain ⟨i, hi⟩ := hmem
      exact ⟨i, Finset.mem_univ _, hi⟩
    · rintro ⟨i, -, rfl⟩
      have hmem : f i ∈ G.neighborSet v := by
        rw [hset]
        exact ⟨i, rfl⟩
      exact hmem
  rw [hfin, Finset.card_image_of_injective _ hf, Finset.card_univ]

/-! ### Two-torsion and the sign of a quotient step -/

theorem cq_two_nsmul_eq_zero {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Finite A]
    (hodd : Odd (Nat.card A)) (φ : A →+ B) (hφ : Function.Surjective φ) (y : B)
    (hy : (2 : ℕ) • y = 0) : y = 0 := by
  obtain ⟨x, rfl⟩ := hφ y
  have h1 : addOrderOf (φ x) ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero hy
  have h2 : addOrderOf (φ x) ∣ Nat.card A :=
    (addOrderOf_map_dvd φ x).trans (addOrderOf_dvd_natCard x)
  have h3 : addOrderOf (φ x) = 1 :=
    Nat.eq_one_of_dvd_coprimes (Nat.coprime_two_left.mpr hodd) h1 h2
  exact AddMonoid.addOrderOf_eq_one_iff.mp h3

theorem cq_sv_eq_sv {B : Type*} [AddCommGroup B] {r : ℕ} (t : Fin r → B) (ht0 : ∀ i, t i ≠ 0)
    (htne : ∀ i j, i ≠ j → t i ≠ t j ∧ t i ≠ -t j)
    (htwo : ∀ y : B, (2 : ℕ) • y = 0 → y = 0) (i j : Fin r) (δ δ' : Bool)
    (h : cqSv δ (t i) = cqSv δ' (t j)) : i = j ∧ δ = δ' := by
  by_cases hij : i = j
  · subst hij
    refine ⟨rfl, ?_⟩
    cases δ <;> cases δ' <;> simp only [cqSv_false, cqSv_true] at h
    · rfl
    · exfalso
      apply ht0 i
      apply htwo
      rw [two_nsmul]
      exact eq_neg_iff_add_eq_zero.mp h
    · exfalso
      apply ht0 i
      apply htwo
      rw [two_nsmul]
      exact neg_eq_iff_add_eq_zero.mp h
    · rfl
  · exfalso
    obtain ⟨h1, h2⟩ := htne i j hij
    obtain ⟨-, h4⟩ := htne j i (Ne.symm hij)
    cases δ <;> cases δ' <;> simp only [cqSv_false, cqSv_true] at h
    · exact h1 h
    · exact h2 h
    · exact h4 h.symm
    · exact h1 (neg_inj.mp h)

open scoped Classical in
/-- `cqKap φ t s p` records whether `φ (s p)` is `-t p.1` (rather than `t p.1`). -/
noncomputable def cqKap {A B : Type*} [AddCommGroup A] [AddCommGroup B] {r : ℕ} (φ : A →+ B)
    (t : Fin r → B) (s : Fin r × Bool → A) (p : Fin r × Bool) : Bool :=
  decide (φ (s p) = -t p.1)

open scoped Classical in
theorem cq_phi_s {A B : Type*} [AddCommGroup A] [AddCommGroup B] {r : ℕ} (φ : A →+ B)
    (t : Fin r → B) (s : Fin r × Bool → A) (himg : ∀ p, φ (s p) = t p.1 ∨ φ (s p) = -t p.1)
    (p : Fin r × Bool) : φ (s p) = cqSv (cqKap φ t s p) (t p.1) := by
  unfold cqKap
  rcases himg p with h | h
  · by_cases h2 : φ (s p) = -t p.1
    · rw [decide_eq_true h2, cqSv_true, h2]
    · rw [decide_eq_false h2, cqSv_false, h]
  · rw [decide_eq_true h, cqSv_true, h]

open scoped Classical in
/-- The parity of the quotient image of the signed step `x`: `cqDlt x` is the sign with which
`phi (cqStep s x)` equals `t x.1.1`. -/
noncomputable def cqDlt {A B : Type*} [AddCommGroup A] [AddCommGroup B] {r : ℕ} (φ : A →+ B)
    (t : Fin r → B) (s : Fin r × Bool → A) (x : (Fin r × Bool) × Bool) : Bool :=
  Bool.xor x.2 (cqKap φ t s x.1)

theorem cq_phi_step {A B : Type*} [AddCommGroup A] [AddCommGroup B] {r : ℕ} (φ : A →+ B)
    (t : Fin r → B) (s : Fin r × Bool → A) (himg : ∀ p, φ (s p) = t p.1 ∨ φ (s p) = -t p.1)
    (x : (Fin r × Bool) × Bool) : φ (cqStep s x) = cqSv (cqDlt φ t s x) (t x.1.1) := by
  unfold cqDlt
  rw [cqStep_eq, cqSv_map, cq_phi_s φ t s himg x.1, cqSv_sv]

open scoped Classical in
/-- The mate of a signed step: the step with the other parity bit and the same quotient image. -/
noncomputable def cqMate {A B : Type*} [AddCommGroup A] [AddCommGroup B] {r : ℕ} (φ : A →+ B)
    (t : Fin r → B) (s : Fin r × Bool → A) (x : (Fin r × Bool) × Bool) :
    (Fin r × Bool) × Bool :=
  ((x.1.1, !x.1.2), Bool.xor x.2 (Bool.xor (cqKap φ t s x.1) (cqKap φ t s (x.1.1, !x.1.2))))

open scoped Classical in
theorem cqMate_dlt {A B : Type*} [AddCommGroup A] [AddCommGroup B] {r : ℕ} (φ : A →+ B)
    (t : Fin r → B) (s : Fin r × Bool → A) (x : (Fin r × Bool) × Bool) :
    cqDlt φ t s (cqMate φ t s x) = cqDlt φ t s x := by
  unfold cqDlt cqMate
  dsimp only
  generalize cqKap φ t s x.1 = k1
  generalize cqKap φ t s (x.1.1, !x.1.2) = k2
  generalize x.2 = e
  cases e <;> cases k1 <;> cases k2 <;> rfl

theorem cqMate_fst {A B : Type*} [AddCommGroup A] [AddCommGroup B] {r : ℕ} (φ : A →+ B)
    (t : Fin r → B) (s : Fin r × Bool → A) (x : (Fin r × Bool) × Bool) :
    (cqMate φ t s x).1.1 = x.1.1 := rfl

/-! ### The parity bit of a difference -/

open scoped Classical in
/-- The parity bit of a difference `d`: the step bit of the unique `x` with `cqStep s x = d`
(and `false` if there is none). -/
noncomputable def cqBit {A : Type*} [AddCommGroup A] {r : ℕ} (s : Fin r × Bool → A) (d : A) :
    Bool :=
  if h : ∃ x : (Fin r × Bool) × Bool, cqStep s x = d then (Classical.choose h).1.2 else false

open scoped Classical in
theorem cqBit_step {A : Type*} [AddCommGroup A] {r : ℕ} {s : Fin r × Bool → A}
    (hinj : Function.Injective (cqStep s)) (x : (Fin r × Bool) × Bool) :
    cqBit s (cqStep s x) = x.1.2 := by
  have h : ∃ y : (Fin r × Bool) × Bool, cqStep s y = cqStep s x := ⟨x, rfl⟩
  have hx : Classical.choose h = x := hinj (Classical.choose_spec h)
  unfold cqBit
  split
  next h' =>
    have hx' : Classical.choose h' = x := hinj (Classical.choose_spec h')
    rw [hx']
  next h' => exact absurd h h'

open scoped Classical in
theorem cqBit_neg {A : Type*} [AddCommGroup A] {r : ℕ} {s : Fin r × Bool → A}
    (hinj : Function.Injective (cqStep s)) (x : (Fin r × Bool) × Bool) :
    cqBit s (-cqStep s x) = x.1.2 := by
  rw [cqStep_neg]
  exact cqBit_step hinj (x.1, !x.2)

/-- The colour pair of an ordered pair of ambient vertices (before symmetrization). -/
noncomputable def cqPair {A B : Type*} [AddCommGroup A] [AddCommGroup B] {r : ℕ} (φ : A →+ B)
    (c : Sym2 B → Fin (2 * r + 1)) (s : Fin r × Bool → A) (u w : A) : ℕ × Bool :=
  ((c s(φ u, φ w)).val, cqBit s (w - u) || cqBit s (u - w))

theorem cqPair_symm {A B : Type*} [AddCommGroup A] [AddCommGroup B] {r : ℕ} (φ : A →+ B)
    (c : Sym2 B → Fin (2 * r + 1)) (s : Fin r × Bool → A) (u w : A) :
    cqPair φ c s u w = cqPair φ c s w u := by
  unfold cqPair
  rw [Sym2.eq_swap, Bool.or_comm]

/-- The colouring of the ambient edges: class and parity bit. -/
noncomputable def cqColour {A B : Type*} [AddCommGroup A] [AddCommGroup B] {r : ℕ} (φ : A →+ B)
    (c : Sym2 B → Fin (2 * r + 1)) (s : Fin r × Bool → A) : Sym2 A → ℕ × Bool :=
  Sym2.lift ⟨cqPair φ c s, cqPair_symm φ c s⟩

/-! ### The local ecd colouring of the ambient graph -/

open scoped Classical in
/-- The lifted colouring is a local ecd colouring of the ambient Cayley graph, provided the
quotient colouring `c` is proper. -/
theorem cq_local {A B : Type*} [AddCommGroup A] [AddCommGroup B] {r : ℕ} (φ : A →+ B)
    (t : Fin r → B) (s : Fin r × Bool → A) (hinj : Function.Injective (cqStep s))
    (ht0 : ∀ i, t i ≠ 0)
    (htne : ∀ i j, i ≠ j → t i ≠ t j ∧ t i ≠ -t j)
    (htwo : ∀ y : B, (2 : ℕ) • y = 0 → y = 0)
    (himg : ∀ i b, φ (s (i, b)) = t i ∨ φ (s (i, b)) = -t i)
    (c : Sym2 B → Fin (2 * r + 1))
    (hc : ProperEdgeColoring (Graph.ofSimpleGraph (SimpleGraph.circulantGraph (Set.range t))) c) :
    LocalECDColoring (Graph.ofSimpleGraph (SimpleGraph.circulantGraph (Set.range s)))
      (2 * r + 1) (cqColour φ c s) := by
  have hs0 : ∀ p, s p ≠ 0 := fun p => cq_s_ne_zero hinj p
  have hφg : ∀ x, φ (cqStep s x) = cqSv (cqDlt φ t s x) (t x.1.1) :=
    fun x => cq_phi_step φ t s (fun p => himg p.1 p.2) x
  refine ⟨?_, ?_, ?_⟩
  · intro v e h he hh hne hcl hb
    obtain ⟨a, rfl, hadjA⟩ := MECD.CirculantExamples.exInc_form he
    obtain ⟨b, rfl, hadjB⟩ := MECD.CirculantExamples.exInc_form hh
    obtain ⟨x, hx⟩ := cq_adj_step s hadjA
    obtain ⟨y, hy⟩ := cq_adj_step s hadjB
    have hQa : (SimpleGraph.circulantGraph (Set.range t)).Adj (φ v) (φ a) :=
      cq_adj_of_sub t x.1.1 (cqDlt φ t s x) (by rw [← map_sub, hx, hφg]) (ht0 _)
    have hQb : (SimpleGraph.circulantGraph (Set.range t)).Adj (φ v) (φ b) :=
      cq_adj_of_sub t y.1.1 (cqDlt φ t s y) (by rw [← map_sub, hy, hφg]) (ht0 _)
    have hcl' : c s(φ v, φ a) = c s(φ v, φ b) := Fin.ext hcl
    have hedge : s(φ v, φ a) = s(φ v, φ b) := by
      by_contra hne'
      exact hc (φ v) _ _ (MECD.CirculantExamples.exInc_of_adj hQa)
        (MECD.CirculantExamples.exInc_of_adj hQb) hne' hcl'
    have hρ : φ a = φ b := by
      rcases Sym2.eq_iff.mp hedge with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact h2
      · exact absurd h2.symm hQa.ne
    have hφeq : φ (cqStep s x) = φ (cqStep s y) := by
      rw [← hx, ← hy, map_sub, map_sub, hρ]
    rw [hφg, hφg] at hφeq
    obtain ⟨hi, hd⟩ := cq_sv_eq_sv t ht0 htne htwo x.1.1 y.1.1 _ _ hφeq
    have hbitA : (cqColour φ c s s(v, a)).2 = x.1.2 := by
      show (cqBit s (a - v) || cqBit s (v - a)) = x.1.2
      rw [← neg_sub a v, hx, cqBit_step hinj x, cqBit_neg hinj x, Bool.or_self]
    have hbitB : (cqColour φ c s s(v, b)).2 = y.1.2 := by
      show (cqBit s (b - v) || cqBit s (v - b)) = y.1.2
      rw [← neg_sub b v, hy, cqBit_step hinj y, cqBit_neg hinj y, Bool.or_self]
    rw [hbitA, hbitB] at hb
    have h1 : x.1 = y.1 := Prod.ext hi hb
    have h2 : x.2 = y.2 := by
      unfold cqDlt at hd
      rw [h1] at hd
      revert hd
      generalize x.2 = p
      generalize y.2 = q
      generalize cqKap φ t s y.1 = k
      cases p <;> cases q <;> cases k <;> decide
    have hxy : x = y := Prod.ext h1 h2
    have hab : a - v = b - v := hx.trans ((congrArg (cqStep s) hxy).trans hy.symm)
    exact hne (by rw [sub_left_inj.mp hab])
  · intro v e he
    obtain ⟨a, rfl, hadj⟩ := MECD.CirculantExamples.exInc_form he
    obtain ⟨x, hx⟩ := cq_adj_step s hadj
    have ha' : a = v + cqStep s x := by
      rw [← hx]
      abel
    have hadjW : (SimpleGraph.circulantGraph (Set.range s)).Adj v
        (v + cqStep s (cqMate φ t s x)) :=
      cq_adj_of_sub s (cqMate φ t s x).1 (cqMate φ t s x).2
        (by rw [add_sub_cancel_left, cqStep_eq]) (hs0 _)
    refine ⟨s(v, v + cqStep s (cqMate φ t s x)), MECD.CirculantExamples.exInc_of_adj hadjW,
      ?_, ?_⟩
    · intro heq
      rcases Sym2.eq_iff.mp heq with ⟨-, h2⟩ | ⟨h1, -⟩
      · have h3 : cqStep s (cqMate φ t s x) = cqStep s x :=
          add_left_cancel (h2.trans ha')
        exact cq_not_ne x.1.2 (congrArg (fun y => y.1.2) (hinj h3))
      · exact cqStep_ne_zero hs0 x (by rw [← hx, ← h1, sub_self])
    · have hφa : φ a = φ v + cqSv (cqDlt φ t s x) (t x.1.1) := by
        rw [ha', map_add, hφg]
      have hφw : φ (v + cqStep s (cqMate φ t s x)) =
          φ v + cqSv (cqDlt φ t s x) (t x.1.1) := by
        rw [map_add, hφg, cqMate_dlt, cqMate_fst]
      show (c s(φ v, φ (v + cqStep s (cqMate φ t s x)))).val = (c s(φ v, φ a)).val
      rw [hφw, hφa]
  · intro e _
    induction e using Sym2.ind with
    | _ u w => exact (c _).isLt

/-! ### The quotient-pairs theorem -/

/-- If the `2r` steps of a `4r`-regular abelian Cayley graph of odd order have, in some quotient,
`r` distinct nonzero images up to sign, each occurring twice, then the ecd index is `2r + 1`. -/
theorem ecdIndex_cayley_of_quotient_pairs {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Finite A] {r : ℕ} (hr : 1 ≤ r) (hodd : Odd (Nat.card A)) (s : Fin r × Bool → A)
    (hsimple : Function.Injective fun p : (Fin r × Bool) × Bool => if p.2 then -s p.1 else s p.1)
    (φ : A →+ B) (hφ : Function.Surjective φ) (t : Fin r → B) (ht0 : ∀ i, t i ≠ 0)
    (htne : ∀ i j, i ≠ j → t i ≠ t j ∧ t i ≠ -t j)
    (himg : ∀ i b, φ (s (i, b)) = t i ∨ φ (s (i, b)) = -t i) :
    (ofSimpleGraph (SimpleGraph.circulantGraph (Set.range s))).ecdIndex = 2 * (r : ℕ∞) + 1 := by
  classical
  have : Finite B := Finite.of_surjective φ hφ
  have : Fintype A := Fintype.ofFinite A
  have : Fintype B := Fintype.ofFinite B
  have hinj : Function.Injective (cqStep s) := hsimple
  have hs0 : ∀ p, s p ≠ 0 := fun p => cq_s_ne_zero hinj p
  have htwo : ∀ y : B, (2 : ℕ) • y = 0 → y = 0 :=
    fun y hy => cq_two_nsmul_eq_zero hodd φ hφ y hy
  -- The quotient Cayley graph has maximum degree 2r; Vizing colours it with 2r + 1 colours.
  have hdegB : ∀ v : B, (SimpleGraph.circulantGraph (Set.range t)).degree v ≤ 2 * r := by
    intro v
    have h := cq_degree_le (SimpleGraph.circulantGraph (Set.range t)) v
      (fun x : Fin r × Bool => v + cqSv x.2 (t x.1)) (by
        intro w hw
        have hadj : (SimpleGraph.circulantGraph (Set.range t)).Adj v w := hw
        obtain ⟨p, b, hwv⟩ := cq_adj_exists t hadj
        exact ⟨(p, b), by
          show v + cqSv b (t p) = w
          rw [← hwv]
          abel⟩)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
    omega
  obtain ⟨c, hc⟩ := MECD.External.vizing_properColouring (D := 2 * r)
    (SimpleGraph.circulantGraph (Set.range t)) hdegB
  -- Upper bound: the lifted colouring is a local ecd colouring with 2r + 1 classes.
  have hK : Graph.HasKECD (ofSimpleGraph (SimpleGraph.circulantGraph (Set.range s)))
      (2 * r + 1) :=
    (hasKECD_iff_exists_localECDColouring (Set.toFinite _)).mpr
      ⟨_, cq_local φ t s hinj ht0 htne htwo himg c hc⟩
  have hupper := Graph.ecdIndex_le_of_hasKECD hK
  -- Lower bound: 4r-regular of odd order.
  have hset : ∀ v : A, (SimpleGraph.circulantGraph (Set.range s)).neighborSet v =
      Set.range (fun x : (Fin r × Bool) × Bool => v + cqStep s x) := by
    intro v
    ext w
    constructor
    · intro hw
      have hadj : (SimpleGraph.circulantGraph (Set.range s)).Adj v w := hw
      obtain ⟨x, hx⟩ := cq_adj_step s hadj
      refine ⟨x, ?_⟩
      show v + cqStep s x = w
      rw [← hx]
      abel
    · rintro ⟨x, rfl⟩
      exact cq_adj_of_sub s x.1 x.2 (by rw [add_sub_cancel_left, cqStep_eq]) (hs0 x.1)
  have hinjA : ∀ v : A, Function.Injective (fun x : (Fin r × Bool) × Bool => v + cqStep s x) := by
    intro v x y hxy
    exact hinj (add_left_cancel hxy)
  have hreg : ∀ v ∈ V(ofSimpleGraph (SimpleGraph.circulantGraph (Set.range s))),
      (ofSimpleGraph (SimpleGraph.circulantGraph (Set.range s))).degree v = 4 * r := by
    intro v _
    rw [Graph.degree_ofSimpleGraph, cq_degree_eq (SimpleGraph.circulantGraph (Set.range s)) v
      (fun x : (Fin r × Bool) × Bool => v + cqStep s x) (hinjA v) (hset v)]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  have hodd' : Odd (Nat.card V(ofSimpleGraph (SimpleGraph.circulantGraph (Set.range s)))) := by
    simpa using hodd
  have hlower := MECD.ecdIndex_ge_halfDegree_add_one_of_odd_order_of_fourRegular (r := r)
    (by omega) (Set.toFinite _) hreg hodd'
  rcases hlower with htop | hlow
  · exfalso
    rw [htop] at hupper
    exact ENat.natCast_ne_top _ (top_le_iff.mp hupper)
  · have heq : ((2 * r + 1 : ℕ) : ℕ∞) = 2 * (r : ℕ∞) + 1 := by
      push_cast
      ring
    rw [← heq]
    exact le_antisymm hupper hlow

end MECD.CayleySteps
