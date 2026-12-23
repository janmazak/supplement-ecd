module

public import MECD.CayleyPairs
public import MECD.CayleyQuotient
public import MECD.CirculantFindRelation
public import MECD.CirculantOddRelation
public import MECD.CirculantECD
public import MECD.CayleyAbelianCheck

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# The abelian theorem (`lem:invertible-steps`, `thm:abelian`)
-/

namespace MECD.CayleyAbelian

open Graph

/-- A simple graph isomorphism transports a `k`-ecd from `ofSimpleGraph P` to `ofSimpleGraph K`.
A local ecd colouring of `P` is pulled back along the vertex map of the isomorphism. -/
theorem hasKECD_of_iso {V W : Type*} [Finite V] [Finite W] {P : SimpleGraph V} {K : SimpleGraph W}
    (φ : P ≃g K) {k : ℕ} (h : Graph.HasKECD (Graph.ofSimpleGraph P) k) :
    Graph.HasKECD (Graph.ofSimpleGraph K) k := by
  have := MECD.CayleySteps.cp_loopless P
  have := MECD.CayleySteps.cp_loopless K
  obtain ⟨f, hf⟩ := (MECD.hasKECD_iff_exists_localECDColouring (Set.toFinite _)).mp h
  refine (MECD.hasKECD_iff_exists_localECDColouring (Set.toFinite _)).mpr
    ⟨fun e => f (Sym2.map φ.symm e), ?_⟩
  have hcomp : ∀ x : Sym2 V, Sym2.map φ.symm (Sym2.map φ x) = x := fun x => by
    simp [Sym2.map_map]
  have hinc : ∀ (e : Sym2 W) (w : W),
      (Graph.ofSimpleGraph P).Inc (Sym2.map φ.symm e) (φ.symm w) ↔
        (Graph.ofSimpleGraph K).Inc e w := by
    intro e w
    induction e using Sym2.ind with
    | _ x y => simp [Sym2.map_mk, Graph.ofSimpleGraph_inc, Sym2.mem_iff, φ.symm.map_rel_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro w e h he hh hne hcls
    have hne' : Sym2.map φ.symm e ≠ Sym2.map φ.symm h := fun h' =>
      hne (Sym2.map.injective φ.symm.injective h')
    exact hf.1 (φ.symm w) _ _ ((hinc e w).mpr he) ((hinc h w).mpr hh) hne' hcls
  · intro w e he
    obtain ⟨h', hh', hne, hcls⟩ := hf.2.1 (φ.symm w) _ ((hinc e w).mpr he)
    refine ⟨Sym2.map φ h', (hinc _ w).mp ?_, ?_, ?_⟩
    · rw [hcomp]
      exact hh'
    · intro heq
      apply hne
      rw [← hcomp h', heq]
    · show (f (Sym2.map φ.symm (Sym2.map φ h'))).1 = (f (Sym2.map φ.symm e)).1
      rw [hcomp]
      exact hcls
  · intro e he
    obtain ⟨x, y, hl⟩ := ((Graph.ofSimpleGraph K).edge_mem_iff_exists_isLink e).mp he
    exact hf.2.2 _ (Graph.Inc.edge_mem ((hinc e x).mpr ⟨y, hl⟩))

end MECD.CayleyAbelian

namespace MECD.CirculantOdd

open Graph

/-- A simple 4-regular circulant of odd order `n >= 7` with `a + b` and `a - b` invertible has a
3-ecd. The steps being nonzero is what simplicity adds to the other hypotheses. -/
theorem hasKECD_circulant_of_invertible {n : ℕ} (hn : Odd n) (h7 : 7 ≤ n)
    (a b : ZMod n) (ha : a ≠ 0) (hb : b ≠ 0) (hadd : IsUnit (a + b)) (hsub : IsUnit (a - b)) :
    HasKECD (ofSimpleGraph (SimpleGraph.circulantGraph ({a, b} : Set (ZMod n)))) 3 := by
  have : NeZero n := ⟨(Odd.pos hn).ne'⟩
  rcases exists_short_odd_relation_or_exceptional hn h7 a b ha hb hadd hsub with
    h | h | h | h
  · obtain ⟨i, j, hi, hj, hrel, hshort⟩ := h
    exact hasKECD_circulant_of_short_odd_relation hn a b hadd hsub i j hi hj hrel hshort
  · obtain ⟨e⟩ := h
    exact MECD.CayleyAbelian.hasKECD_of_iso e.symm
      (MECD.CirculantECD.circulant_12_isECDIndex n h7 hn).1
  · obtain ⟨hn', ⟨e⟩⟩ := h
    rcases hn' with rfl | rfl
    · exact MECD.CayleyAbelian.hasKECD_of_iso e.symm MECD.CayleyAbelianCheck.hasKECD_circ15
    · exact MECD.CayleyAbelian.hasKECD_of_iso e.symm MECD.CayleyAbelianCheck.hasKECD_circ17
  · obtain ⟨hn', ⟨e⟩⟩ := h
    obtain rfl : n = 21 := hn'
    exact MECD.CayleyAbelian.hasKECD_of_iso e.symm MECD.CayleyAbelianCheck.hasKECD_circ21

end MECD.CirculantOdd

namespace MECD.CayleySteps

open Graph

universe u

/-! ### Auxiliary lemmas for the abelian theorem -/

/-- A graph whose ecd index is the natural number `k` has a `k`-ecd: the infimum defining the
index is attained, since it ranges over naturals. -/
theorem hasKECD_of_ecdIndex_eq {α β : Type*} {G : Graph α β} {k : ℕ} (h : G.ecdIndex = k) :
    G.HasKECD k := by
  classical
  have hS : ∃ l : ℕ, G.HasKECD l := by
    by_contra hno
    push Not at hno
    have htop : G.ecdIndex = ⊤ := by
      unfold Graph.ecdIndex
      simp [hno]
    rw [htop] at h
    exact ENat.natCast_ne_top k h.symm
  have hm := Nat.find_spec hS
  have hle : G.ecdIndex ≤ (Nat.find hS : ℕ∞) := Graph.ecdIndex_le_of_hasKECD hm
  have hge : (Nat.find hS : ℕ∞) ≤ G.ecdIndex :=
    Graph.le_ecdIndex fun l hl => Nat.find_min' hS hl
  rw [h] at hle hge
  have hkm : Nat.find hS = k := le_antisymm (by exact_mod_cast hge) (by exact_mod_cast hle)
  rw [← hkm]
  exact hm

/-- An abelian group of odd order with a generator `g` is isomorphic to `ZMod (Nat.card H)`, by an
isomorphism sending `1` to `g`. -/
theorem zmod_addEquiv_of_generator {H : Type*} [AddCommGroup H] [Finite H]
    (hodd : Odd (Nat.card H)) (g : H) (hg : AddSubgroup.zmultiples g = ⊤) :
    ∃ e : ZMod (Nat.card H) ≃+ H, e 1 = g := by
  have : NeZero (Nat.card H) := ⟨(Odd.pos hodd).ne'⟩
  have hdvd : (Nat.card H : ℤ) • g = 0 := by
    rw [natCast_zsmul]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard g)
  let f : ZMod (Nat.card H) →+ H :=
    ZMod.lift (Nat.card H) ⟨zmultiplesHom H g, by simp⟩
  have hf : ∀ k : ℤ, f (k : ZMod (Nat.card H)) = k • g := fun k => by
    simp [f, ZMod.lift_coe]
  have hsurj : Function.Surjective f := by
    intro x
    have hx : x ∈ AddSubgroup.zmultiples g := by
      rw [hg]
      exact AddSubgroup.mem_top x
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    exact ⟨(k : ZMod (Nat.card H)), by rw [hf, hk]⟩
  have hbij : Function.Bijective f := by
    rw [Nat.bijective_iff_surjective_and_card]
    exact ⟨hsurj, by rw [Nat.card_zmod]⟩
  refine ⟨AddEquiv.ofBijective f hbij, ?_⟩
  have h1 := hf 1
  rw [Int.cast_one, one_zsmul] at h1
  exact h1

/-- Five distinct elements `0, +-a, +-b` of a group force its order to be at least five. -/
theorem five_le_card_of_distinct {H : Type*} [AddCommGroup H] [Finite H] {a b : H} (ha0 : a ≠ 0)
    (hb0 : b ≠ 0) (hna : a ≠ -a) (hnb : b ≠ -b) (hab : a ≠ b) (hanb : a ≠ -b) :
    5 ≤ Nat.card H := by
  classical
  have := Fintype.ofFinite H
  have h1 : -a ≠ 0 := neg_ne_zero.mpr ha0
  have h2 : -b ≠ 0 := neg_ne_zero.mpr hb0
  have h3 : -a ≠ b := fun h => hanb (by rw [← h, neg_neg])
  have h4 : -a ≠ -b := fun h => hab (neg_injective h)
  have h5 : -b ≠ a := fun h => hanb h.symm
  have hS : ({0, a, -a, b, -b} : Finset H).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    all_goals tauto
  have hle := Finset.card_le_univ ({0, a, -a, b, -b} : Finset H)
  rw [Nat.card_eq_fintype_card]
  omega

/-- The cyclic case: two steps `a, b` generating `H` through `a - b` and through `a + b`. -/
theorem cyclic_core {H : Type u} [AddCommGroup H] [Finite H] {a b : H}
    (hodd : Odd (Nat.card H)) (h5 : Nat.card H ≠ 5) (hcard : 5 ≤ Nat.card H) (ha0 : a ≠ 0)
    (hb0 : b ≠ 0) (h1 : AddSubgroup.zmultiples (a - b) = ⊤)
    (h2 : AddSubgroup.zmultiples (a + b) = ⊤) :
    Graph.HasKECD (Graph.ofSimpleGraph (SimpleGraph.circulantGraph ({a, b} : Set H))) 3 := by
  have : NeZero (Nat.card H) := ⟨(Odd.pos hodd).ne'⟩
  obtain ⟨e, he1⟩ := zmod_addEquiv_of_generator hodd (a - b) h1
  have h7 : 7 ≤ Nat.card H := by
    obtain ⟨m, hm⟩ := hodd
    omega
  have ha' : e.symm a ≠ 0 := fun h => ha0 (by simpa using congrArg e h)
  have hb' : e.symm b ≠ 0 := fun h => hb0 (by simpa using congrArg e h)
  have hsub' : e.symm a - e.symm b = 1 := by
    rw [← map_sub, ← he1, AddEquiv.symm_apply_apply]
  have hsub : IsUnit (e.symm a - e.symm b) := by
    rw [hsub']
    exact isUnit_one
  have hadd : IsUnit (e.symm a + e.symm b) := by
    have hmem : a - b ∈ AddSubgroup.zmultiples (a + b) := by
      rw [h2]
      exact AddSubgroup.mem_top _
    obtain ⟨c, hc⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
    have hone : c • (e.symm a + e.symm b) = 1 := by
      calc c • (e.symm a + e.symm b) = e.symm (c • (a + b)) := by
            rw [map_zsmul, map_add]
        _ = e.symm (a - b) := by rw [hc]
        _ = 1 := by
            rw [map_sub]
            exact hsub'
    rw [zsmul_eq_mul] at hone
    exact isUnit_iff_exists_inv.mpr ⟨(c : ZMod (Nat.card H)), by rw [mul_comm]; exact hone⟩
  have hK := MECD.CirculantOdd.hasKECD_circulant_of_invertible hodd h7 (e.symm a) (e.symm b) ha' hb'
    hadd hsub
  have fa : ∀ u v : ZMod (Nat.card H), e u - e v = a ↔ u - v = e.symm a := by
    intro u v
    rw [AddEquiv.eq_symm_apply, map_sub]
  have fb : ∀ u v : ZMod (Nat.card H), e u - e v = b ↔ u - v = e.symm b := by
    intro u v
    rw [AddEquiv.eq_symm_apply, map_sub]
  let iso : SimpleGraph.circulantGraph ({e.symm a, e.symm b} : Set (ZMod (Nat.card H))) ≃g
      SimpleGraph.circulantGraph ({a, b} : Set H) :=
    { toEquiv := e.toEquiv
      map_rel_iff' := by
        intro u v
        show (SimpleGraph.circulantGraph ({a, b} : Set H)).Adj (e u) (e v) ↔
          (SimpleGraph.circulantGraph ({e.symm a, e.symm b} : Set (ZMod (Nat.card H)))).Adj u v
        simp only [SimpleGraph.circulantGraph, SimpleGraph.fromRel_adj, Set.mem_insert_iff,
          Set.mem_singleton_iff, ← fa, ← fb, e.injective.ne_iff] }
  exact MECD.CayleyAbelian.hasKECD_of_iso iso hK

/-- The quotient case: if the subgroup `N` is proper and contains `a - b` or `a + b`, then the two
steps have one nonzero image in `H / N` up to sign, and `Vizing` gives the ecd index `3`. -/
theorem quotient_three {H : Type u} [AddCommGroup H] [Finite H] (hodd : Odd (Nat.card H))
    (t : Fin 1 × Bool → H)
    (hsimple : Function.Injective fun p : (Fin 1 × Bool) × Bool => if p.2 then -t p.1 else t p.1)
    (hgen : AddSubgroup.closure (Set.range t) = ⊤) (N : AddSubgroup H) (hN : N ≠ ⊤)
    (hrel : t (0, false) - t (0, true) ∈ N ∨ t (0, false) + t (0, true) ∈ N) :
    Graph.HasKECD (Graph.ofSimpleGraph (SimpleGraph.circulantGraph (Set.range t))) 3 := by
  classical
  let φ : H →+ H ⧸ N := QuotientAddGroup.mk' N
  have hφb : φ (t (0, true)) = φ (t (0, false)) ∨ φ (t (0, true)) = -φ (t (0, false)) := by
    rcases hrel with h | h
    · left
      have h0 : φ (t (0, false)) - φ (t (0, true)) = 0 := by
        rw [← map_sub]
        exact (QuotientAddGroup.eq_zero_iff _).mpr h
      exact (sub_eq_zero.mp h0).symm
    · right
      have h0 : φ (t (0, false)) + φ (t (0, true)) = 0 := by
        rw [← map_add]
        exact (QuotientAddGroup.eq_zero_iff _).mpr h
      exact eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact h0)
  have hφa : φ (t (0, false)) ≠ 0 := by
    intro h0
    have hA : t (0, false) ∈ N := (QuotientAddGroup.eq_zero_iff _).mp h0
    have hB : t (0, true) ∈ N := by
      rcases hrel with h | h
      · have h' := N.sub_mem hA h
        rwa [sub_sub_cancel] at h'
      · have h' := N.sub_mem h hA
        rwa [add_sub_cancel_left] at h'
    have hsub : Set.range t ⊆ (N : Set H) := by
      rintro _ ⟨⟨i, c⟩, rfl⟩
      obtain rfl : i = 0 := Subsingleton.elim _ _
      cases c
      · exact hA
      · exact hB
    have hcl := (AddSubgroup.closure_le N).mpr hsub
    rw [hgen] at hcl
    exact hN (top_le_iff.mp hcl)
  have hcase : ∀ (i : Fin 1) (c : Bool), φ (t (i, c)) = (fun _ : Fin 1 => φ (t (0, false))) i ∨
      φ (t (i, c)) = -(fun _ : Fin 1 => φ (t (0, false))) i := by
    intro i c
    obtain rfl : i = 0 := Subsingleton.elim _ _
    cases c
    · exact Or.inl rfl
    · exact hφb
  have hquot := ecdIndex_cayley_of_quotient_pairs (r := 1) le_rfl hodd t hsimple φ
    (QuotientAddGroup.mk'_surjective N) (fun _ => φ (t (0, false))) (fun _ => hφa)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) hcase
  exact hasKECD_of_ecdIndex_eq (k := 3) (by rw [hquot]; norm_num)

/-- For a group `H` of odd order other than order five, with steps `t (0, false)`, `t (0, true)`
(up to sign) generating `H` and their signed values distinct, the Cayley graph has a 3-ecd. -/
theorem fourRegular_three {H : Type u} [AddCommGroup H] [Finite H] (hodd : Odd (Nat.card H))
    (h5 : Nat.card H ≠ 5) (t : Fin 1 × Bool → H)
    (hsimple : Function.Injective fun p : (Fin 1 × Bool) × Bool => if p.2 then -t p.1 else t p.1)
    (hgen : AddSubgroup.closure (Set.range t) = ⊤) :
    Graph.HasKECD (Graph.ofSimpleGraph (SimpleGraph.circulantGraph (Set.range t))) 3 := by
  have hval : ∀ p q : (Fin 1 × Bool) × Bool, p ≠ q →
      (if p.2 then -t p.1 else t p.1) ≠ (if q.2 then -t q.1 else t q.1) :=
    fun p q hpq h => hpq (hsimple h)
  have hna : t (0, false) ≠ -t (0, false) := by
    simpa using hval ((0, false), false) ((0, false), true) (by decide)
  have hnb : t (0, true) ≠ -t (0, true) := by
    simpa using hval ((0, true), false) ((0, true), true) (by decide)
  have hab : t (0, false) ≠ t (0, true) := by
    simpa using hval ((0, false), false) ((0, true), false) (by decide)
  have hanb : t (0, false) ≠ -t (0, true) := by
    simpa using hval ((0, false), false) ((0, true), true) (by decide)
  have ha0 : t (0, false) ≠ 0 := fun h => hna (by rw [h, neg_zero])
  have hb0 : t (0, true) ≠ 0 := fun h => hnb (by rw [h, neg_zero])
  have hrange : Set.range t = {t (0, false), t (0, true)} := by
    ext x
    constructor
    · rintro ⟨⟨i, c⟩, rfl⟩
      obtain rfl : i = 0 := Subsingleton.elim _ _
      cases c
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨(0, false), rfl⟩
      · exact ⟨(0, true), rfl⟩
  by_cases h1 : AddSubgroup.zmultiples (t (0, false) - t (0, true)) = ⊤
  · by_cases h2 : AddSubgroup.zmultiples (t (0, false) + t (0, true)) = ⊤
    · have hcard := five_le_card_of_distinct ha0 hb0 hna hnb hab hanb
      rw [hrange]
      exact cyclic_core hodd h5 hcard ha0 hb0 h1 h2
    · exact quotient_three hodd t hsimple hgen
        (AddSubgroup.zmultiples (t (0, false) + t (0, true))) h2
        (Or.inr (AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by simp⟩))
  · exact quotient_three hodd t hsimple hgen (AddSubgroup.zmultiples (t (0, false) - t (0, true)))
      h1 (Or.inl (AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by simp⟩))

/-- The steps `s` of a simple `4r`-regular abelian Cayley graph of odd order other than `K_5` give
ecd index between `2r + 1` and `3r`. -/
theorem ecdIndex_cayley_bounds {A : Type u} [AddCommGroup A] [Finite A] {r : ℕ} (hr : 1 ≤ r)
    (hodd : Odd (Nat.card A)) (h5 : Nat.card A ≠ 5) (s : Fin r × Bool → A)
    (hsimple : Function.Injective fun p : (Fin r × Bool) × Bool =>
      if p.2 then -s p.1 else s p.1)
    (hgen : AddSubgroup.closure (Set.range s) = ⊤) :
    2 * (r : ℕ∞) + 1 ≤
        (ofSimpleGraph (SimpleGraph.circulantGraph (Set.range s))).ecdIndex ∧
      (ofSimpleGraph (SimpleGraph.circulantGraph (Set.range s))).ecdIndex ≤ 3 * (r : ℕ∞) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have hinj : Function.Injective (cqStep s) := hsimple
  have hs0 : ∀ p, s p ≠ 0 := fun p => cq_s_ne_zero hinj p
  have hK := hasKECD_three_mul_of_fourRegular
    (fun (H : Type u) [AddCommGroup H] [Finite H] (hodd : Odd (Nat.card H))
      (h5 : Nat.card H ≠ 5) (t : Fin 1 × Bool → H)
      (hs : Function.Injective fun p : (Fin 1 × Bool) × Bool => if p.2 then -t p.1 else t p.1)
      (hg : AddSubgroup.closure (Set.range t) = ⊤) => fourRegular_three hodd h5 t hs hg)
    hr hodd h5 s hsimple hgen
  have hup : (ofSimpleGraph (SimpleGraph.circulantGraph (Set.range s))).ecdIndex ≤
      ((3 * r : ℕ) : ℕ∞) := Graph.ecdIndex_le_of_hasKECD hK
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
  have heq : ((2 * r + 1 : ℕ) : ℕ∞) = 2 * (r : ℕ∞) + 1 := by
    push_cast
    ring
  have heq3 : ((3 * r : ℕ) : ℕ∞) = 3 * (r : ℕ∞) := by
    push_cast
    ring
  have hlow : 2 * (r : ℕ∞) + 1 ≤ (ofSimpleGraph (SimpleGraph.circulantGraph (Set.range s))).ecdIndex := by
    rcases hlower with htop | hlow'
    · exfalso
      rw [htop] at hup
      exact ENat.natCast_ne_top _ (top_le_iff.mp hup)
    · rw [← heq]
      exact hlow'
  refine ⟨hlow, ?_⟩
  rw [← heq3]
  exact hup

end MECD.CayleySteps
