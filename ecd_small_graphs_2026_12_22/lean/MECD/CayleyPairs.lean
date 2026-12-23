module

public import MECD.CirculantExamples
public import MECD.OddOrderIndex
public import Mathlib.Data.ZMod.QuotientGroup

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Reduction of the upper bound to degree four (`lem:pair-steps`)

The Cayley graph of an abelian group `A` with connection set `+- range s` is
`SimpleGraph.circulantGraph (Set.range s)`. Injectivity of the signed steps says that the graph is
simple and `4r`-regular, `AddSubgroup.closure (Set.range s) = top` that it is connected, and a
connected `4`-regular such graph is `K_5` exactly when `Nat.card A = 5`.

Proof outline. For `r = 1` the hypothesis `hfour` applies to `A` itself. For `r >= 2` the steps are
paired as `{s(i,false), s(i,true)}`. A pair is bad when it generates a subgroup of order `5`; a step
forms a bad pair with at most one other step, so a bad pair can be repaired by exchanging one of its
steps with a step of another pair (`cpSwap_not_bad`, `cp_card_lt`, `cp_reduce`). For a pair `i` with `H_i` the
subgroup it generates, the spanning graph of the pair is a disjoint union of translates of the
Cayley graph of `H_i`; `hfour` applied to `H_i` gives a local ecd colouring there, which is
transported to every coset by a transversal (`cp_circulant_transport`). The `r` pair graphs are
edge-disjoint and cover the graph, and they get disjoint sets of three colours (`cpMerged_localECD`).
-/

namespace MECD.CayleySteps

open Graph

universe u

/-! ### Basic facts about Cayley graphs as graphs with `Sym2` edges -/

section Basic

/-- A graph with `Sym2` edges coming from a simple graph has no loops. -/
theorem cp_loopless {X : Type*} (P : SimpleGraph X) : (ofSimpleGraph P).Loopless :=
  ⟨fun e x h => by
    obtain ⟨rfl, hmem⟩ := (ofSimpleGraph_isLink P e x x).mp h
    exact P.irrefl ((SimpleGraph.mem_edgeSet P).mp hmem)⟩

/-- An edge at `v` of a simple graph has the form `s(v, w)` with `w` adjacent to `v`. -/
theorem cp_inc_iff {X : Type*} (P : SimpleGraph X) {e : Sym2 X} {v : X} :
    (ofSimpleGraph P).Inc e v ↔ ∃ w, P.Adj v w ∧ e = s(v, w) := by
  rw [ofSimpleGraph_inc, Sym2.mem_iff_exists]
  constructor
  · rintro ⟨he, w, rfl⟩
    exact ⟨w, (SimpleGraph.mem_edgeSet P).mp he, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨(SimpleGraph.mem_edgeSet P).mpr hw, w, rfl⟩

/-- Membership of `s(a, b)` among the edges of a circulant graph. -/
theorem cp_edge_iff {X : Type*} [AddGroup X] (S : Set X) {a b : X} :
    s(a, b) ∈ (ofSimpleGraph (SimpleGraph.circulantGraph S)).edgeSet ↔
      a ≠ b ∧ (a - b ∈ S ∨ b - a ∈ S) := by
  show s(a, b) ∈ (SimpleGraph.circulantGraph S).edgeSet ↔ _
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.circulantGraph_adj]

end Basic

/-! ### Signed steps -/

section Signed

/-- Two distinct indices give distinct signed values which are not opposite. -/
theorem cp_signed_ne {A : Type*} [AddCommGroup A] {I : Type*} (t : I → A)
    (hs : Function.Injective fun p : I × Bool => if p.2 then -t p.1 else t p.1)
    {p q : I} (hpq : p ≠ q) : t p ≠ t q ∧ t p ≠ -t q := by
  constructor
  · intro h
    have h' := @hs (p, false) (q, false) (by simp [h])
    exact hpq (congrArg Prod.fst h')
  · intro h
    have h' := @hs (p, false) (q, true) (by simp [h])
    simp at h'

/-- No step is zero: `s p = -s p` would identify two signed values. -/
theorem cp_signed_ne_zero {A : Type*} [AddCommGroup A] {I : Type*} (t : I → A)
    (hs : Function.Injective fun p : I × Bool => if p.2 then -t p.1 else t p.1) (p : I) :
    t p ≠ 0 := by
  intro h
  have h' := @hs (p, false) (p, true) (by simp [h])
  simp at h'

end Signed

/-! ### Subgroups of order five -/

section FiveOrder

/-- If `x != 0`, `y != 0`, `y != +-x` and `<x, y>` has order `5`, then `y = +- 2x`. -/
theorem cp_two_mul_of_card_five {A : Type*} [AddCommGroup A] [Finite A] {x y : A} (hx : x ≠ 0)
    (hy : y ≠ 0) (hyx : y ≠ x) (hyx' : y ≠ -x)
    (h5 : Nat.card (AddSubgroup.closure ({x, y} : Set A)) = 5) :
    y = 2 • x ∨ y = -(2 • x) := by
  classical
  have hxK : x ∈ AddSubgroup.closure ({x, y} : Set A) := AddSubgroup.subset_closure (by simp)
  have hyK : y ∈ AddSubgroup.closure ({x, y} : Set A) := AddSubgroup.subset_closure (by simp)
  have hdvd : addOrderOf x ∣ 5 := by
    have h := AddSubgroup.addOrderOf_dvd_natCard _ hxK
    rwa [h5] at h
  have hord : addOrderOf x = 5 := by
    rcases (Nat.dvd_prime Nat.prime_five).mp hdvd with h1 | h1
    · exfalso
      apply hx
      have h2 := addOrderOf_nsmul_eq_zero x
      rw [h1, one_nsmul] at h2
      exact h2
    · exact h1
  have h5x : 5 • x = 0 := by
    rw [← hord]
    exact addOrderOf_nsmul_eq_zero x
  have hzm : AddSubgroup.zmultiples x = AddSubgroup.closure ({x, y} : Set A) := by
    apply AddSubgroup.eq_of_le_of_card_ge
    · exact AddSubgroup.zmultiples_le.mpr hxK
    · exact le_of_eq (by rw [Nat.card_zmultiples, hord, h5])
  have hyz : y ∈ AddSubgroup.zmultiples x := by
    rw [hzm]
    exact hyK
  obtain ⟨m, hm, hmy⟩ := Finset.mem_image.mp (mem_zmultiples_iff_mem_range_addOrderOf.mp hyz)
  rw [hord, Finset.mem_range] at hm
  have hcases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exfalso
    apply hy
    rw [← hmy, zero_smul]
  · exfalso
    apply hyx
    rw [← hmy, one_smul]
  · left
    rw [← hmy]
  · right
    rw [← hmy]
    apply eq_neg_of_add_eq_zero_left
    rw [← add_nsmul]
    exact h5x
  · exfalso
    apply hyx'
    rw [← hmy]
    apply eq_neg_of_add_eq_zero_left
    rw [← succ_nsmul]
    exact h5x

/-- The two-step algebra of an exchange: after exchanging `y` with `u`, the pair `{x, u}` and the
pair `{y, v}` both fail to generate a subgroup of order `5`. -/
theorem cp_swap_alg {A : Type*} [AddCommGroup A] [Finite A] {x y u v : A} (hx : x ≠ 0)
    (hy : y ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (hyx : y ≠ x) (hyx' : y ≠ -x) (hux : u ≠ x)
    (hux' : u ≠ -x) (huy : u ≠ y) (huy' : u ≠ -y) (hvx : v ≠ x) (hvx' : v ≠ -x) (hvy : v ≠ y)
    (hvy' : v ≠ -y) (hbad : Nat.card (AddSubgroup.closure ({x, y} : Set A)) = 5) :
    Nat.card (AddSubgroup.closure ({x, u} : Set A)) ≠ 5 ∧
      Nat.card (AddSubgroup.closure ({y, v} : Set A)) ≠ 5 := by
  constructor
  · intro hxu
    have h1 := cp_two_mul_of_card_five hx hu hux hux' hxu
    have h2 := cp_two_mul_of_card_five hx hy hyx hyx' hbad
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact huy (by rw [h1, h2])
    · exact huy' (by rw [h1, h2, neg_neg])
    · exact huy' (by rw [h1, h2])
    · exact huy (by rw [h1, h2])
  · intro hyv
    rw [Set.pair_comm] at hbad
    have h1 := cp_two_mul_of_card_five hy hv hvy hvy' hyv
    have hxy : x ≠ y := Ne.symm hyx
    have hxy' : x ≠ -y := by
      intro h
      apply hyx'
      rw [h, neg_neg]
    have h2 := cp_two_mul_of_card_five hy hx hxy hxy' hbad
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact hvx (by rw [h1, h2])
    · exact hvx' (by rw [h1, h2, neg_neg])
    · exact hvx' (by rw [h1, h2])
    · exact hvx (by rw [h1, h2])

end FiveOrder

/-! ### Bad pairs, the exchange, and the reduction -/

section Reduction

open scoped Classical

variable {A : Type*} [AddCommGroup A] {r : ℕ}

/-- The pair of steps with index `i` generates a subgroup of order `5`. -/
def cpBad (t : Fin r × Bool → A) (i : Fin r) : Prop :=
  Nat.card (AddSubgroup.closure ({t (i, false), t (i, true)} : Set A)) = 5

/-- The exchange of `(i, true)` with `(j, false)`. -/
def cpSwap (t : Fin r × Bool → A) (i j : Fin r) : Fin r × Bool → A :=
  fun p => t (Equiv.swap (i, true) (j, false) p)

theorem cpSwap_injective (t : Fin r × Bool → A) (i j : Fin r)
    (hs : Function.Injective fun p : (Fin r × Bool) × Bool => if p.2 then -t p.1 else t p.1) :
    Function.Injective fun p : (Fin r × Bool) × Bool =>
      if p.2 then -cpSwap t i j p.1 else cpSwap t i j p.1 := by
  intro p q hpq
  have h1 : (if p.2 then -t (Equiv.swap (i, true) (j, false) p.1)
      else t (Equiv.swap (i, true) (j, false) p.1)) =
      (if q.2 then -t (Equiv.swap (i, true) (j, false) q.1)
      else t (Equiv.swap (i, true) (j, false) q.1)) := hpq
  have h2 : ((Equiv.swap (i, true) (j, false) p.1), p.2) =
      ((Equiv.swap (i, true) (j, false) q.1), q.2) := hs h1
  exact Prod.ext ((Equiv.swap (i, true) (j, false)).injective (Prod.mk.inj h2).1)
    (Prod.mk.inj h2).2

omit [AddCommGroup A] in
theorem cpSwap_range (t : Fin r × Bool → A) (i j : Fin r) :
    Set.range (cpSwap t i j) = Set.range t := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨Equiv.swap (i, true) (j, false) p, rfl⟩
  · rintro ⟨p, rfl⟩
    refine ⟨Equiv.swap (i, true) (j, false) p, ?_⟩
    show t (Equiv.swap (i, true) (j, false) (Equiv.swap (i, true) (j, false) p)) = t p
    rw [Equiv.swap_apply_self]

omit [AddCommGroup A] in
theorem cpSwap_apply_of_ne {t : Fin r × Bool → A} {i j k : Fin r} (b : Bool) (hki : k ≠ i)
    (hkj : k ≠ j) : cpSwap t i j (k, b) = t (k, b) := by
  show t (Equiv.swap (i, true) (j, false) (k, b)) = t (k, b)
  congr 1
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h
    exact hki (congrArg Prod.fst h)
  · intro h
    rw [Prod.mk.injEq] at h
    cases b <;> simp_all

theorem cpBad_swap_of_ne {t : Fin r × Bool → A} {i j k : Fin r} (hki : k ≠ i) (hkj : k ≠ j) :
    cpBad (cpSwap t i j) k ↔ cpBad t k := by
  unfold cpBad
  rw [cpSwap_apply_of_ne false hki hkj, cpSwap_apply_of_ne true hki hkj]

/-- The exchange removes the bad pair `i` and creates no bad pair at `i` or `j`. -/
theorem cpSwap_not_bad [Finite A] {t : Fin r × Bool → A} {i j : Fin r}
    (hs : Function.Injective fun p : (Fin r × Bool) × Bool => if p.2 then -t p.1 else t p.1)
    (hij : i ≠ j) (hbad : cpBad t i) :
    ¬ cpBad (cpSwap t i j) i ∧ ¬ cpBad (cpSwap t i j) j := by
  have hji : j ≠ i := Ne.symm hij
  have e1 : cpSwap t i j (i, false) = t (i, false) := by
    show t (Equiv.swap (i, true) (j, false) (i, false)) = t (i, false)
    rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hij])]
  have e2 : cpSwap t i j (i, true) = t (j, false) := by
    show t (Equiv.swap (i, true) (j, false) (i, true)) = t (j, false)
    rw [Equiv.swap_apply_left]
  have e3 : cpSwap t i j (j, false) = t (i, true) := by
    show t (Equiv.swap (i, true) (j, false) (j, false)) = t (i, true)
    rw [Equiv.swap_apply_right]
  have e4 : cpSwap t i j (j, true) = t (j, true) := by
    show t (Equiv.swap (i, true) (j, false) (j, true)) = t (j, true)
    rw [Equiv.swap_apply_of_ne_of_ne (by simp [hji]) (by simp)]
  have hx := cp_signed_ne_zero t hs (i, false)
  have hy := cp_signed_ne_zero t hs (i, true)
  have hu := cp_signed_ne_zero t hs (j, false)
  have hv := cp_signed_ne_zero t hs (j, true)
  have hyx := cp_signed_ne t hs (p := (i, true)) (q := (i, false)) (by simp)
  have hux := cp_signed_ne t hs (p := (j, false)) (q := (i, false)) (by simp [hji])
  have huy := cp_signed_ne t hs (p := (j, false)) (q := (i, true)) (by simp)
  have hvx := cp_signed_ne t hs (p := (j, true)) (q := (i, false)) (by simp)
  have hvy := cp_signed_ne t hs (p := (j, true)) (q := (i, true)) (by simp [hji])
  have key := cp_swap_alg hx hy hu hv hyx.1 hyx.2 hux.1 hux.2 huy.1 huy.2 hvx.1 hvx.2 hvy.1
    hvy.2 hbad
  constructor
  · unfold cpBad
    rw [e1, e2]
    exact key.1
  · unfold cpBad
    rw [e3, e4]
    exact key.2

/-- The exchange strictly decreases the number of bad pairs. -/
theorem cp_card_lt [Finite A] {t : Fin r × Bool → A} {i j : Fin r}
    (hs : Function.Injective fun p : (Fin r × Bool) × Bool => if p.2 then -t p.1 else t p.1)
    (hij : i ≠ j) (hbad : cpBad t i) :
    (Finset.univ.filter (fun k => cpBad (cpSwap t i j) k)).card <
      (Finset.univ.filter (fun k => cpBad t k)).card := by
  classical
  have hi : i ∈ Finset.univ.filter (fun k => cpBad t k) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hbad⟩
  have hsub : Finset.univ.filter (fun k => cpBad (cpSwap t i j) k) ⊆
      (Finset.univ.filter (fun k => cpBad t k)).erase i := by
    intro k hk
    rw [Finset.mem_filter] at hk
    obtain ⟨-, hk⟩ := hk
    have hki : k ≠ i := by
      rintro rfl
      exact (cpSwap_not_bad hs hij hbad).1 hk
    have hkj : k ≠ j := by
      rintro rfl
      exact (cpSwap_not_bad hs hij hbad).2 hk
    rw [Finset.mem_erase, Finset.mem_filter]
    exact ⟨hki, Finset.mem_univ _, (cpBad_swap_of_ne hki hkj).mp hk⟩
  calc (Finset.univ.filter (fun k => cpBad (cpSwap t i j) k)).card
      ≤ ((Finset.univ.filter (fun k => cpBad t k)).erase i).card := Finset.card_le_card hsub
    _ < (Finset.univ.filter (fun k => cpBad t k)).card := Finset.card_erase_lt_of_mem hi

/-- Repairing all bad pairs: there is a rearrangement of the steps with the same range and no bad
pair. -/
theorem cp_reduce [Finite A] {r : ℕ} (hr : 2 ≤ r) :
    ∀ (n : ℕ) (t : Fin r × Bool → A),
      Function.Injective (fun p : (Fin r × Bool) × Bool => if p.2 then -t p.1 else t p.1) →
      (Finset.univ.filter (fun i => cpBad t i)).card = n →
      ∃ t' : Fin r × Bool → A,
        Function.Injective (fun p : (Fin r × Bool) × Bool => if p.2 then -t' p.1 else t' p.1) ∧
          Set.range t' = Set.range t ∧ ∀ i, ¬ cpBad t' i := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t hs hcard
    by_cases hex : ∃ i, cpBad t i
    · obtain ⟨i, hi⟩ := hex
      have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
      obtain ⟨j, hj⟩ := exists_ne i
      have hij : i ≠ j := Ne.symm hj
      have hlt := cp_card_lt hs hij hi
      obtain ⟨t', h1, h2, h3⟩ :=
        ih _ (by omega) (cpSwap t i j) (cpSwap_injective t i j hs) rfl
      exact ⟨t', h1, h2.trans (cpSwap_range t i j), h3⟩
    · simp only [not_exists] at hex
      exact ⟨t, hs, rfl, hex⟩

end Reduction

/-! ### Local colourings and transport along a transversal -/

section Transport

/-- A transversal of a subgroup: a function to a representative of each coset. -/
theorem cp_exists_transversal {A : Type*} [AddCommGroup A] (H : AddSubgroup A) :
    ∃ τ : A → A, (∀ v, v - τ v ∈ H) ∧ ∀ v w, v - w ∈ H → τ v = τ w := by
  refine ⟨fun v => ((QuotientAddGroup.mk v : A ⧸ H).out : A), ?_, ?_⟩
  · intro v
    have h := QuotientAddGroup.eq.mp (QuotientAddGroup.out_eq' (QuotientAddGroup.mk v : A ⧸ H))
    rw [neg_add_eq_sub] at h
    exact h
  · intro v w hvw
    have hmk : (QuotientAddGroup.mk v : A ⧸ H) = QuotientAddGroup.mk w := by
      apply QuotientAddGroup.eq.mpr
      rw [neg_add_eq_sub]
      have h := H.neg_mem hvw
      rwa [neg_sub] at h
    show ((QuotientAddGroup.mk v : A ⧸ H).out : A) = ((QuotientAddGroup.mk w : A ⧸ H).out : A)
    rw [hmk]

/-- The retraction `v |-> v - tau v` of `A` onto the subgroup `H`, as a map into `H`. -/
def cpPhi {A : Type*} [AddCommGroup A] (H : AddSubgroup A) (τ : A → A)
    (hτ1 : ∀ v, v - τ v ∈ H) (v : A) : H :=
  ⟨v - τ v, hτ1 v⟩

/-- Pull-back of a local ecd colouring `g` of `Q` along a map `phi` from `P`: if `phi` maps the
`P`-neighbours of each vertex `v` bijectively onto the `Q`-neighbours of `phi v` (`hfwd`, `hinj`,
`hsurj`), then `e |-> g (Sym2.map phi e)` is a local ecd colouring of `P`. -/
theorem cp_local_of_simple_hom {X Y : Type*} (P : SimpleGraph X) (Q : SimpleGraph Y) (φ : X → Y)
    {k : ℕ} {g : Sym2 Y → ℕ × Bool} (hg : LocalECDColoring (ofSimpleGraph Q) k g)
    (hfwd : ∀ v w, P.Adj v w → Q.Adj (φ v) (φ w))
    (hinj : ∀ v w w', P.Adj v w → P.Adj v w' → φ w = φ w' → w = w')
    (hsurj : ∀ v w', Q.Adj (φ v) w' → ∃ w, P.Adj v w ∧ φ w = w') :
    LocalECDColoring (ofSimpleGraph P) k (fun e => g (Sym2.map φ e)) := by
  obtain ⟨h1, h2, h3⟩ := hg
  refine ⟨?_, ?_, ?_⟩
  · intro v e h he hh hne hcl hb
    obtain ⟨w, hw, rfl⟩ := (cp_inc_iff P).mp he
    obtain ⟨w', hw', rfl⟩ := (cp_inc_iff P).mp hh
    have hne' : s(φ v, φ w) ≠ s(φ v, φ w') := by
      intro heq
      apply hne
      rw [hinj v w w' hw hw' (Sym2.congr_right.mp heq)]
    have hcl' : (g s(φ v, φ w)).1 = (g s(φ v, φ w')).1 := hcl
    have hb' : (g s(φ v, φ w)).2 = (g s(φ v, φ w')).2 := hb
    exact h1 (φ v) _ _ ((cp_inc_iff Q).mpr ⟨φ w, hfwd v w hw, rfl⟩)
      ((cp_inc_iff Q).mpr ⟨φ w', hfwd v w' hw', rfl⟩) hne' hcl' hb'
  · intro v e he
    obtain ⟨w, hw, rfl⟩ := (cp_inc_iff P).mp he
    obtain ⟨h', hh', hne', hcl'⟩ := h2 (φ v) _ ((cp_inc_iff Q).mpr ⟨φ w, hfwd v w hw, rfl⟩)
    obtain ⟨w', hw'Q, rfl⟩ := (cp_inc_iff Q).mp hh'
    obtain ⟨w'', hw'', hφ⟩ := hsurj v w' hw'Q
    refine ⟨s(v, w''), (cp_inc_iff P).mpr ⟨w'', hw'', rfl⟩, ?_, ?_⟩
    · intro heq
      apply hne'
      rw [← hφ, Sym2.congr_right.mp heq]
    · show (g s(φ v, φ w'')).1 = (g s(φ v, φ w)).1
      rw [hφ]
      exact hcl'
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : P.Adj a b := (SimpleGraph.mem_edgeSet P).mp he
      exact h3 _ ((SimpleGraph.mem_edgeSet Q).mpr (hfwd a b hab))

/-- Transport of a local ecd colouring of the Cayley graph of `H` (with jump set `S subset H`) to the
Cayley graph of `A` with the same jump set, using a transversal of `H`. -/
theorem cp_circulant_transport {A : Type*} [AddCommGroup A] {H : AddSubgroup A} {S : Set A}
    (hS : ∀ x ∈ S, x ∈ H) (τ : A → A) (hτ1 : ∀ v, v - τ v ∈ H)
    (hτ2 : ∀ v w, v - w ∈ H → τ v = τ w) {k : ℕ} {g : Sym2 H → ℕ × Bool}
    (hg : LocalECDColoring (ofSimpleGraph (SimpleGraph.circulantGraph
      (Subtype.val ⁻¹' S : Set H))) k g) :
    LocalECDColoring (ofSimpleGraph (SimpleGraph.circulantGraph S)) k
      (fun e => g (Sym2.map (cpPhi H τ hτ1) e)) := by
  have hadjH : ∀ v w, (SimpleGraph.circulantGraph S).Adj v w → v - w ∈ H := by
    intro v w hvw
    rw [SimpleGraph.circulantGraph_adj] at hvw
    rcases hvw.2 with h | h
    · exact hS _ h
    · have h' := H.neg_mem (hS _ h)
      rwa [neg_sub] at h'
  have hsub : ∀ x y : A, τ x = τ y →
      ((cpPhi H τ hτ1 x - cpPhi H τ hτ1 y : H) : A) = x - y := by
    intro x y hxy
    rw [AddSubgroup.coe_sub]
    show (x - τ x) - (y - τ y) = x - y
    rw [hxy]
    abel
  apply cp_local_of_simple_hom _ _ (cpPhi H τ hτ1) hg
  · intro v w hvw
    have hvwH := hadjH v w hvw
    have hτvw : τ v = τ w := hτ2 v w hvwH
    have hne : v ≠ w := hvw.ne
    rw [SimpleGraph.circulantGraph_adj] at hvw ⊢
    refine ⟨?_, ?_⟩
    · intro heq
      have h0 : ((cpPhi H τ hτ1 v - cpPhi H τ hτ1 w : H) : A) = 0 := by
        rw [sub_eq_zero.mpr heq, AddSubgroup.coe_zero]
      rw [hsub v w hτvw] at h0
      exact hne (sub_eq_zero.mp h0)
    · rcases hvw.2 with h | h
      · left
        rw [Set.mem_preimage, hsub v w hτvw]
        exact h
      · right
        rw [Set.mem_preimage, hsub w v hτvw.symm]
        exact h
  · intro v w w' hvw hvw' heq
    have h1 : τ v = τ w := hτ2 v w (hadjH v w hvw)
    have h2 : τ v = τ w' := hτ2 v w' (hadjH v w' hvw')
    have h3 : w - τ w = w' - τ w' := congrArg Subtype.val heq
    rw [← h1, ← h2] at h3
    exact sub_left_inj.mp h3
  · intro v w' hadj
    rw [SimpleGraph.circulantGraph_adj] at hadj
    obtain ⟨hne, hmem⟩ := hadj
    have hdH : (w' : A) - (v - τ v) ∈ H := H.sub_mem w'.2 (hτ1 v)
    refine ⟨v + ((w' : A) - (v - τ v)), ?_, ?_⟩
    · rw [SimpleGraph.circulantGraph_adj]
      refine ⟨?_, ?_⟩
      · intro h
        apply hne
        have hd0 := add_eq_left.mp h.symm
        apply Subtype.ext
        show v - τ v = (w' : A)
        exact (sub_eq_zero.mp hd0).symm
      · rcases hmem with h | h
        · left
          have key : v - (v + ((w' : A) - (v - τ v))) =
              ((cpPhi H τ hτ1 v - w' : H) : A) := by
            rw [AddSubgroup.coe_sub]
            show _ = (v - τ v) - (w' : A)
            abel
          rw [key]
          exact h
        · right
          have key : v + ((w' : A) - (v - τ v)) - v = (w' : A) - (v - τ v) := by abel
          rw [key]
          exact h
    · apply Subtype.ext
      show (v + ((w' : A) - (v - τ v))) - τ (v + ((w' : A) - (v - τ v))) = (w' : A)
      have hτ' : τ (v + ((w' : A) - (v - τ v))) = τ v := by
        apply hτ2
        have key : v + ((w' : A) - (v - τ v)) - v = (w' : A) - (v - τ v) := by abel
        rw [key]
        exact hdH
      rw [hτ']
      abel

end Transport

/-! ### Disjoint-palette merge of pair colourings -/

section Merge

open scoped Classical

variable {α β : Type*}

/-- The merged colouring: an edge of factor `i` gets class `3 i + c` where `c` is its class in the
factor colouring `g i`, and keeps its parity bit. -/
noncomputable def cpMerged {m : ℕ} (F : Fin m → Graph α β) (g : Fin m → β → ℕ × Bool) (e : β) :
    ℕ × Bool :=
  if h : ∃ i, e ∈ E(F i) then
    (3 * ((Classical.choose h : Fin m) : ℕ) + (g (Classical.choose h) e).1,
      (g (Classical.choose h) e).2)
  else (0, false)

theorem cpMerged_of_mem {m : ℕ} (F : Fin m → Graph α β) (g : Fin m → β → ℕ × Bool) {i : Fin m}
    {e : β} (he : e ∈ E(F i)) (hu : ∀ j, e ∈ E(F j) → j = i) :
    cpMerged F g e = (3 * (i : ℕ) + (g i e).1, (g i e).2) := by
  have h : ∃ j, e ∈ E(F j) := ⟨i, he⟩
  have hch : Classical.choose h = i := hu _ (Classical.choose_spec h)
  unfold cpMerged
  rw [dite_eq_left h, hch]

/-- Gluing of edge-disjoint factor colourings with three classes each, shifted to disjoint palettes.
-/
theorem cpMerged_localECD {m : ℕ} (G : Graph α β) (F : Fin m → Graph α β)
    (g : Fin m → β → ℕ × Bool) (hlocal : ∀ i, LocalECDColoring (F i) 3 (g i))
    (hcover : ∀ e ∈ E(G), ∃ i, e ∈ E(F i))
    (hdisj : ∀ i j (e : β), e ∈ E(F i) → e ∈ E(F j) → i = j)
    (hinc : ∀ i, ∀ e ∈ E(F i), ∀ v, (F i).Inc e v ↔ G.Inc e v) :
    LocalECDColoring G (3 * m) (cpMerged F g) := by
  have hval : ∀ i, ∀ e ∈ E(F i), cpMerged F g e = (3 * (i : ℕ) + (g i e).1, (g i e).2) :=
    fun i e he => cpMerged_of_mem F g he (fun j hj => hdisj j i e hj he)
  have hbound : ∀ i, ∀ e ∈ E(F i), (g i e).1 < 3 := fun i e he => (hlocal i).2.2 e he
  refine ⟨?_, ?_, ?_⟩
  · intro v e h he hh hne hcl hb
    obtain ⟨i, hi⟩ := hcover e he.edge_mem
    obtain ⟨j, hj⟩ := hcover h hh.edge_mem
    have hei : (F i).Inc e v := (hinc i e hi v).mpr he
    have hhj : (F j).Inc h v := (hinc j h hj v).mpr hh
    rw [hval i e hi, hval j h hj] at hcl hb
    have hcl' : 3 * (i : ℕ) + (g i e).1 = 3 * (j : ℕ) + (g j h).1 := hcl
    have hij : i = j := by
      have h1 := hbound i e hi
      have h2 := hbound j h hj
      apply Fin.ext
      omega
    subst hij
    have hc : (g i e).1 = (g i h).1 := by omega
    exact (hlocal i).1 v e h hei hhj hne hc hb
  · intro v e he
    obtain ⟨i, hi⟩ := hcover e he.edge_mem
    have hei : (F i).Inc e v := (hinc i e hi v).mpr he
    obtain ⟨h, hhv, hne, hc⟩ := (hlocal i).2.1 v e hei
    have hh : h ∈ E(F i) := hhv.edge_mem
    refine ⟨h, (hinc i h hh v).mp hhv, hne, ?_⟩
    rw [hval i h hh, hval i e hi]
    show 3 * (i : ℕ) + (g i h).1 = 3 * (i : ℕ) + (g i e).1
    rw [hc]
  · intro e he
    obtain ⟨i, hi⟩ := hcover e he
    rw [hval i e hi]
    show 3 * (i : ℕ) + (g i e).1 < 3 * m
    have h1 := hbound i e hi
    have h2 := i.isLt
    omega

end Merge

/-! ### One pair: the colouring of the spanning graph of a pair of steps -/

section Pair

/-- For a pair `i` whose subgroup `H_i` has order different from `5`, the Cayley graph of `H_i` with
jumps `+-t(i,*)` has a local ecd colouring with three classes (by `hfour` applied to `H_i`), and so
has its transport to every coset. -/
theorem cp_pair_local {A : Type u} [AddCommGroup A] [Finite A]
    (hfour : ∀ (H : Type u) [AddCommGroup H] [Finite H], Odd (Nat.card H) → Nat.card H ≠ 5 →
      ∀ t : Fin 1 × Bool → H,
        Function.Injective (fun p : (Fin 1 × Bool) × Bool => if p.2 then -t p.1 else t p.1) →
        AddSubgroup.closure (Set.range t) = ⊤ →
        HasKECD (ofSimpleGraph (SimpleGraph.circulantGraph (Set.range t))) 3)
    (hodd : Odd (Nat.card A)) {r : ℕ} (t : Fin r × Bool → A)
    (hsimple : Function.Injective fun p : (Fin r × Bool) × Bool => if p.2 then -t p.1 else t p.1)
    (i : Fin r) (hgood : ¬ cpBad t i) :
    ∃ g : Sym2 (AddSubgroup.closure ({t (i, false), t (i, true)} : Set A)) → ℕ × Bool,
      LocalECDColoring (ofSimpleGraph (SimpleGraph.circulantGraph
        (Subtype.val ⁻¹' (Set.range (fun b : Bool => t (i, b)) : Set A) :
          Set (AddSubgroup.closure ({t (i, false), t (i, true)} : Set A))))) 3 g := by
  classical
  have hmem : ∀ c : Bool, t (i, c) ∈ ({t (i, false), t (i, true)} : Set A) := by
    intro c
    cases c <;> simp
  obtain ⟨t', ht'⟩ : ∃ t' : Fin 1 × Bool → AddSubgroup.closure ({t (i, false), t (i, true)} : Set A),
      ∀ p, ((t' p : A)) = t (i, p.2) :=
    ⟨fun p => ⟨t (i, p.2), AddSubgroup.subset_closure (hmem p.2)⟩, fun p => rfl⟩
  have hcoe : ∀ p : (Fin 1 × Bool) × Bool,
      (((if p.2 then -t' p.1 else t' p.1 :
        AddSubgroup.closure ({t (i, false), t (i, true)} : Set A))) : A) =
        (if p.2 then -t (i, p.1.2) else t (i, p.1.2)) := by
    intro p
    obtain ⟨a, c⟩ := p
    cases c <;> simp [ht']
  have hinj' : Function.Injective
      (fun p : (Fin 1 × Bool) × Bool => if p.2 then -t' p.1 else t' p.1) := by
    intro p q hpq
    have h1 : ((if p.2 then -t' p.1 else t' p.1 :
        AddSubgroup.closure ({t (i, false), t (i, true)} : Set A)) : A) =
        ((if q.2 then -t' q.1 else t' q.1 :
        AddSubgroup.closure ({t (i, false), t (i, true)} : Set A)) : A) :=
      congrArg Subtype.val hpq
    rw [hcoe p, hcoe q] at h1
    have h2 : ((i, p.1.2), p.2) = ((i, q.1.2), q.2) := hsimple h1
    simp only [Prod.mk.injEq, true_and] at h2
    exact Prod.ext (Prod.ext (Subsingleton.elim _ _) h2.1) h2.2
  have hgen' : AddSubgroup.closure (Set.range t') = ⊤ := by
    rw [AddSubgroup.eq_top_iff']
    intro z
    have hM : AddSubgroup.closure ({t (i, false), t (i, true)} : Set A) ≤
        (AddSubgroup.closure (Set.range t')).map
          (AddSubgroup.closure ({t (i, false), t (i, true)} : Set A)).subtype := by
      rw [AddSubgroup.closure_le]
      intro a ha
      rcases ha with rfl | rfl
      · exact AddSubgroup.mem_map.mpr
          ⟨t' (0, false), AddSubgroup.subset_closure ⟨(0, false), rfl⟩, ht' (0, false)⟩
      · exact AddSubgroup.mem_map.mpr
          ⟨t' (0, true), AddSubgroup.subset_closure ⟨(0, true), rfl⟩, ht' (0, true)⟩
    obtain ⟨w, hw, hwz⟩ := AddSubgroup.mem_map.mp (hM z.2)
    have hwz' : w = z := Subtype.ext hwz
    rw [← hwz']
    exact hw
  have hrange : Set.range t' = Subtype.val ⁻¹'
      (Set.range (fun b : Bool => t (i, b)) : Set A) := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      rw [Set.mem_preimage, Set.mem_range]
      exact ⟨p.2, (ht' p).symm⟩
    · intro hz
      rw [Set.mem_preimage, Set.mem_range] at hz
      obtain ⟨c, hc⟩ := hz
      refine ⟨(0, c), Subtype.ext ?_⟩
      rw [ht' (0, c)]
      exact hc
  have hodd' : Odd (Nat.card (AddSubgroup.closure ({t (i, false), t (i, true)} : Set A))) :=
    Odd.of_dvd_nat hodd (AddSubgroup.card_addSubgroup_dvd_card _)
  have hK := hfour (AddSubgroup.closure ({t (i, false), t (i, true)} : Set A)) hodd' hgood t'
    hinj' hgen'
  rw [hrange] at hK
  have := cp_loopless (SimpleGraph.circulantGraph
    (Subtype.val ⁻¹' (Set.range (fun b : Bool => t (i, b)) : Set A) :
      Set (AddSubgroup.closure ({t (i, false), t (i, true)} : Set A))))
  exact hasKECD_implies_localECDColouring hK

end Pair

/-! ### Assembly for steps with no bad pair -/

section Assembly

/-- If no pair of steps generates a subgroup of order `5`, the Cayley graph has a `3r`-ecd. -/
theorem cp_good_hasKECD {A : Type u} [AddCommGroup A] [Finite A] {r : ℕ}
    (hfour : ∀ (H : Type u) [AddCommGroup H] [Finite H], Odd (Nat.card H) → Nat.card H ≠ 5 →
      ∀ t : Fin 1 × Bool → H,
        Function.Injective (fun p : (Fin 1 × Bool) × Bool => if p.2 then -t p.1 else t p.1) →
        AddSubgroup.closure (Set.range t) = ⊤ →
        HasKECD (ofSimpleGraph (SimpleGraph.circulantGraph (Set.range t))) 3)
    (hodd : Odd (Nat.card A)) (t : Fin r × Bool → A)
    (hsimple : Function.Injective fun p : (Fin r × Bool) × Bool => if p.2 then -t p.1 else t p.1)
    (hgood : ∀ i, ¬ cpBad t i) :
    HasKECD (ofSimpleGraph (SimpleGraph.circulantGraph (Set.range t))) (3 * r) := by
  classical
  choose g hg using fun i => cp_pair_local hfour hodd t hsimple i (hgood i)
  have hmem : ∀ (i : Fin r) (b : Bool),
      t (i, b) ∈ AddSubgroup.closure ({t (i, false), t (i, true)} : Set A) := by
    intro i b
    apply AddSubgroup.subset_closure
    cases b <;> simp
  have htr : ∀ i : Fin r, ∃ f : Sym2 A → ℕ × Bool,
      LocalECDColoring (ofSimpleGraph (SimpleGraph.circulantGraph
        (Set.range (fun b : Bool => t (i, b))))) 3 f := by
    intro i
    obtain ⟨τ, hτ1, hτ2⟩ := cp_exists_transversal
      (AddSubgroup.closure ({t (i, false), t (i, true)} : Set A))
    refine ⟨fun e => g i (Sym2.map (cpPhi _ τ hτ1) e), ?_⟩
    apply cp_circulant_transport _ τ hτ1 hτ2 (hg i)
    rintro x ⟨b, rfl⟩
    exact hmem i b
  choose f hf using htr
  let G : Graph A (Sym2 A) := ofSimpleGraph (SimpleGraph.circulantGraph (Set.range t))
  let F : Fin r → Graph A (Sym2 A) :=
    fun i => ofSimpleGraph (SimpleGraph.circulantGraph (Set.range (fun b : Bool => t (i, b))))
  have hmono : ∀ i (e : Sym2 A), e ∈ E(F i) → e ∈ E(G) := by
    intro i e he
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨hne, hm⟩ := (cp_edge_iff _).mp he
      refine (cp_edge_iff _).mpr ⟨hne, ?_⟩
      rcases hm with ⟨c, hc⟩ | ⟨c, hc⟩
      · exact Or.inl ⟨(i, c), hc⟩
      · exact Or.inr ⟨(i, c), hc⟩
  have hcover : ∀ e ∈ E(G), ∃ i, e ∈ E(F i) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨hne, hm⟩ := (cp_edge_iff _).mp he
      rcases hm with ⟨⟨i, c⟩, hc⟩ | ⟨⟨i, c⟩, hc⟩
      · exact ⟨i, (cp_edge_iff _).mpr ⟨hne, Or.inl ⟨c, hc⟩⟩⟩
      · exact ⟨i, (cp_edge_iff _).mpr ⟨hne, Or.inr ⟨c, hc⟩⟩⟩
  have hdisj : ∀ i j (e : Sym2 A), e ∈ E(F i) → e ∈ E(F j) → i = j := by
    intro i j e hi hj
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨-, hi'⟩ := (cp_edge_iff _).mp hi
      obtain ⟨-, hj'⟩ := (cp_edge_iff _).mp hj
      by_contra hij
      have hd : ∀ c c' : Bool, t (i, c) ≠ t (j, c') ∧ t (i, c) ≠ -t (j, c') := fun c c' =>
        cp_signed_ne t hsimple (p := (i, c)) (q := (j, c')) (by simp [hij])
      rcases hi' with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rcases hj' with ⟨c', hc'⟩ | ⟨c', hc'⟩
      · have hc2 : t (i, c) = a - b := hc
        have hc2' : t (j, c') = a - b := hc'
        exact (hd c c').1 (hc2.trans hc2'.symm)
      · have hc2 : t (i, c) = a - b := hc
        have hc2' : t (j, c') = b - a := hc'
        exact (hd c c').2 (by rw [hc2, hc2']; abel)
      · have hc2 : t (i, c) = b - a := hc
        have hc2' : t (j, c') = a - b := hc'
        exact (hd c c').2 (by rw [hc2, hc2']; abel)
      · have hc2 : t (i, c) = b - a := hc
        have hc2' : t (j, c') = b - a := hc'
        exact (hd c c').1 (by rw [hc2, hc2'])
  have hinc : ∀ i, ∀ e ∈ E(F i), ∀ v, (F i).Inc e v ↔ G.Inc e v := by
    intro i e he v
    show (ofSimpleGraph (SimpleGraph.circulantGraph (Set.range (fun b : Bool => t (i, b))))).Inc
        e v ↔ (ofSimpleGraph (SimpleGraph.circulantGraph (Set.range t))).Inc e v
    rw [ofSimpleGraph_inc, ofSimpleGraph_inc]
    exact ⟨fun h => ⟨hmono i e he, h.2⟩, fun h => ⟨he, h.2⟩⟩
  have := cp_loopless (SimpleGraph.circulantGraph (Set.range t))
  have hfin : E(G).Finite := Set.toFinite _
  exact localECDColouringOn_implies_hasKECD hfin
    (cpMerged_localECD G F f hf hcover hdisj hinc)

end Assembly

/-- If every connected simple 4-regular abelian Cayley graph of odd order other than `K_5` has a
3-ecd, then every connected simple `4r`-regular one other than `K_5` has a `3r`-ecd. -/
theorem hasKECD_three_mul_of_fourRegular
    (hfour : ∀ (H : Type u) [AddCommGroup H] [Finite H], Odd (Nat.card H) → Nat.card H ≠ 5 →
      ∀ t : Fin 1 × Bool → H,
        Function.Injective (fun p : (Fin 1 × Bool) × Bool => if p.2 then -t p.1 else t p.1) →
        AddSubgroup.closure (Set.range t) = ⊤ →
        HasKECD (ofSimpleGraph (SimpleGraph.circulantGraph (Set.range t))) 3)
    {A : Type u} [AddCommGroup A] [Finite A] {r : ℕ} (hr : 1 ≤ r) (hodd : Odd (Nat.card A))
    (h5 : Nat.card A ≠ 5) (s : Fin r × Bool → A)
    (hsimple : Function.Injective fun p : (Fin r × Bool) × Bool => if p.2 then -s p.1 else s p.1)
    (hgen : AddSubgroup.closure (Set.range s) = ⊤) :
    HasKECD (ofSimpleGraph (SimpleGraph.circulantGraph (Set.range s))) (3 * r) := by
  rcases Nat.lt_or_ge r 2 with hlt | hge
  · obtain rfl : r = 1 := by omega
    exact hfour A hodd h5 s hsimple hgen
  · obtain ⟨t', hs', hrange, hgood⟩ := cp_reduce hge _ s hsimple rfl
    rw [← hrange]
    exact cp_good_hasKECD hfour hodd t' hs' hgood

end MECD.CayleySteps
