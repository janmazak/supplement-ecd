module

public import MECD.RLinePairing
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Choosing the tours of the three types (paper `lem:transition-tours`). -/

namespace MECD.RLine

variable {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] (A : DG V D)

/-! ### Parity helpers -/

/-- A finset on which `f` is a fixed-point-free involution, closed under `f`, has even size. -/
private theorem even_card_of_closed {H : Type*} [DecidableEq H] (f : H → H) (X : Finset H)
    (hff : ∀ x ∈ X, f (f x) = x) (hne : ∀ x ∈ X, f x ≠ x) (hcl : ∀ x ∈ X, f x ∈ X) :
    Even X.card := by
  induction X using Finset.strongInduction with
  | H T ih =>
    rcases Finset.eq_empty_or_nonempty T with rfl | ⟨x, hx⟩
    · simp
    · have hfx : f x ∈ T.erase x := Finset.mem_erase.2 ⟨hne x hx, hcl x hx⟩
      have hsub : (T.erase x).erase (f x) ⊂ T :=
        (Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset hx)
      have hmemT : ∀ y ∈ (T.erase x).erase (f x), y ∈ T := fun y hy =>
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)
      have hff' : ∀ y ∈ (T.erase x).erase (f x), f (f y) = y := fun y hy =>
        hff y (hmemT y hy)
      have hne' : ∀ y ∈ (T.erase x).erase (f x), f y ≠ y := fun y hy =>
        hne y (hmemT y hy)
      have hcl' : ∀ y ∈ (T.erase x).erase (f x), f y ∈ (T.erase x).erase (f x) := by
        intro y hy
        obtain ⟨hyfx, hy'⟩ := Finset.mem_erase.1 hy
        obtain ⟨hyx, hyT⟩ := Finset.mem_erase.1 hy'
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, hcl y hyT⟩⟩
        · intro e
          apply hyx
          rw [← hff y hyT, e, hff x hx]
        · intro e
          apply hyfx
          rw [← hff y hyT, e]
      have hc1 := Finset.card_erase_of_mem hx
      have hc2 := Finset.card_erase_of_mem hfx
      have hp1 := Finset.card_pos.2 ⟨x, hx⟩
      have hp2 := Finset.card_pos.2 ⟨f x, hfx⟩
      have ih' := Nat.even_iff.1 (ih _ hsub hff' hne' hcl')
      rw [Nat.even_iff]
      omega

/-- If `F` is a fixed-point-free involution on the even set `Z`, closed on `Z` away from `a` and
`F a`, and `F` is an involution at `a`, then `a` lies in `Z` exactly when `F a` does. -/
private theorem mem_iff_of_even_closed {H : Type*} [DecidableEq H] (F : H → H) (Z : Finset H)
    (a : H) (hFa : F a ≠ a) (hFFa : F (F a) = a) (hff : ∀ x ∈ Z, F (F x) = x)
    (hne : ∀ x ∈ Z, F x ≠ x) (hZ : Even Z.card)
    (hcl : ∀ y ∈ Z, y ≠ a → y ≠ F a → F y ∈ Z) : a ∈ Z ↔ F a ∈ Z := by
  have hW : Even (Z.filter fun y => y ≠ a ∧ y ≠ F a).card := by
    refine even_card_of_closed F _ ?_ ?_ ?_
    · intro x hx
      exact hff x (Finset.mem_filter.1 hx).1
    · intro x hx
      exact hne x (Finset.mem_filter.1 hx).1
    · intro y hy
      obtain ⟨hyZ, hya, hyFa⟩ := Finset.mem_filter.1 hy
      refine Finset.mem_filter.2 ⟨hcl y hyZ hya hyFa, ?_, ?_⟩
      · intro e
        apply hyFa
        rw [← hff y hyZ, e]
      · intro e
        apply hya
        rw [← hff y hyZ, e, hFFa]
  have h1 := Finset.card_filter_add_card_filter_not (s := Z) (fun y => y ≠ a ∧ y ≠ F a)
  have h2 : Z.filter (fun y => ¬ (y ≠ a ∧ y ≠ F a)) = ({a, F a} : Finset H).filter (· ∈ Z) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, not_and_or, not_not]
    tauto
  rw [h2, Finset.card_filter (fun x => x ∈ Z) ({a, F a} : Finset H),
    Finset.sum_pair hFa.symm] at h1
  rw [Nat.even_iff] at hW hZ
  by_cases ha : a ∈ Z
  · by_cases hb : F a ∈ Z
    · exact ⟨fun _ => hb, fun _ => ha⟩
    · exfalso
      simp only [ha, hb, ↓reduceIte] at h1
      omega
  · by_cases hb : F a ∈ Z
    · exfalso
      simp only [ha, hb, ↓reduceIte] at h1
      omega
    · exact ⟨fun h => absurd h ha, fun h => absurd h hb⟩

/-- Every dart avoids exactly two of the three types, so the three counts of darts avoiding a type
add up to twice the size. -/
private theorem card_avoid_sum {H : Type*} (Y : Finset H) (g : H → Fin 3) :
    (Y.filter fun y => g y ≠ 0).card + (Y.filter fun y => g y ≠ 1).card +
      (Y.filter fun y => g y ≠ 2).card = 2 * Y.card := by
  have key : ∀ x : Fin 3, ((if x ≠ 0 then 1 else 0) + (if x ≠ 1 then 1 else 0) +
      (if x ≠ 2 then 1 else 0) : ℕ) = 2 := by decide
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  simp only [key, Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### Switching on a subtype -/

/-- Pointwise form of `switch_tau_right`. -/
private theorem switch_tau_right_pt {H : Type*} [DecidableEq H] (τ : H → H) (a c : H)
    (hτc : τ (τ c) = c) (hτa : τ (τ a) = a) (hτc' : τ c ≠ c) (hca : c ≠ a) (hca' : c ≠ τ a) :
    switch τ a c (τ c) = τ a := by
  have h1 : τ c ≠ a := fun e => hca' (by have := congrArg τ e; rwa [hτc] at this)
  have h2 : τ c ≠ c := hτc'
  have h3 : τ c ≠ τ a := fun e => hca (by have := congrArg τ e; rwa [hτc, hτa] at this)
  simp [switch, h1, h2, h3]

/-- The switch on a subtype, seen on the ambient type. -/
private theorem val_switch_subtype {D : Type*} [DecidableEq D] (P : D → Prop)
    (f : D → D) (hf : ∀ d, P d → P (f d)) (a c h : {d // P d}) :
    (switch (fun x : {d // P d} => (⟨f x.1, hf x.1 x.2⟩ : {d // P d})) a c h).1 =
      switch f a.1 c.1 h.1 := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨c, hc⟩ := c
  obtain ⟨x, hx⟩ := h
  simp only [switch, Subtype.mk.injEq]
  split_ifs <;> rfl

/-! ### Euler tours by transition systems -/

/-- Arbitrary Euler tours of each type, before the switches of Lemma 14.
The first four conditions pair the eligible darts at each vertex. The last
says that no union of tours separates two eligible darts there. -/
abbrev TourPre (val : D → Fin 3) (τ : Fin 3 → D → D) : Prop :=
  (∀ i d, val d ≠ i → A.at' (τ i d) = A.at' d) ∧ (∀ i d, val d ≠ i → val (τ i d) ≠ i) ∧
    (∀ i d, val d ≠ i → τ i d ≠ d) ∧ (∀ i d, val d ≠ i → τ i (τ i d) = d) ∧
    (∀ i S, A.TourClosed val τ i S → ∀ d d', A.at' d = A.at' d' → val d ≠ i → val d' ≠ i →
      (d ∈ S ↔ d' ∈ S))

omit [Fintype V] [DecidableEq D] in
/-- The darts avoiding the value `i` at a vertex form an even set, since the flow is odd at
every vertex and every value. -/
private theorem even_fibre_avoid {val : D → Fin 3} (hF : A.Flow val) (i : Fin 3) (p : V) :
    Even (Finset.univ.filter fun x : {d // val d ≠ i} => A.at' x.1 = p).card := by
  have hmap : (Finset.univ.filter fun x : {d // val d ≠ i} => A.at' x.1 = p).map
      (Function.Embedding.subtype _) = Finset.univ.filter (fun d => val d ≠ i ∧ A.at' d = p) := by
    ext d
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, hx⟩
    · rintro ⟨hd, hp⟩
      exact ⟨⟨d, hd⟩, hp, rfl⟩
  rw [← Finset.card_map (Function.Embedding.subtype _), hmap]
  have hsum : (Finset.univ.filter fun d => A.at' d = p).card =
      (Finset.univ.filter fun d => A.at' d = p ∧ val d = 0).card +
        (Finset.univ.filter fun d => A.at' d = p ∧ val d = 1).card +
        (Finset.univ.filter fun d => A.at' d = p ∧ val d = 2).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := val) (t := Finset.univ)
      (s := Finset.univ.filter fun d => A.at' d = p) (fun _ _ => Finset.mem_univ _),
      Fin.sum_univ_three]
    simp only [Finset.filter_filter]
  have hcomp := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun d => A.at' d = p) (fun d => val d = i)
  simp only [Finset.filter_filter] at hcomp
  have hM : (Finset.univ.filter fun d => val d ≠ i ∧ A.at' d = p) =
      Finset.univ.filter fun d => A.at' d = p ∧ ¬ val d = i :=
    Finset.filter_congr fun d _ => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  rw [hM, Nat.even_iff]
  have h0 := Nat.odd_iff.1 (hF.odd p 0)
  have h1 := Nat.odd_iff.1 (hF.odd p 1)
  have h2 := Nat.odd_iff.1 (hF.odd p 2)
  have hi := Nat.odd_iff.1 (hF.odd p i)
  omega

/-- Two of three numbers, indexed by `Fin 3`, and an even total force the third to be even. -/
private theorem even_of_sum_three (f : Fin 3 → ℕ) (hsum : Even (f 0 + f 1 + f 2)) (i : Fin 3)
    (h : ∀ j, j ≠ i → Even (f j)) : Even (f i) := by
  rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl
  · have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    rw [Nat.even_iff] at h1 h2 hsum ⊢
    omega
  · have h0 := h 0 (by decide)
    have h2 := h 2 (by decide)
    rw [Nat.even_iff] at h0 h2 hsum ⊢
    omega
  · have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    rw [Nat.even_iff] at h0 h1 hsum ⊢
    omega

omit [Fintype V] in
/-- Euler tours of a graph with even degrees. -/
theorem exists_euler (h : ∀ v, Even (A.deg v)) : ∃ τ, A.Euler τ := by
  obtain ⟨τ, h1, h2, h3, h4⟩ := exists_euler_pairing A.inv A.inv_inv
    (fun d e => A.at_inv_ne d (by rw [e])) A.at' h
  exact ⟨τ, ⟨h1, h2, h3, h4⟩⟩

omit [Fintype V] in
/-- Initial transition systems: an Euler pairing of the darts avoiding each type. -/
private theorem exists_tourPre_init {val : D → Fin 3} (hF : A.Flow val) :
    ∃ τ : Fin 3 → D → D, TourPre A val τ := by
  choose τS hπ hne hinv heul using fun i : Fin 3 => exists_euler_pairing
    (H := {d // val d ≠ i}) (P := V)
    (fun x => ⟨A.inv x.1, by show val (A.inv x.1) ≠ i; rw [hF.inv_eq]; exact x.2⟩)
    (fun x => Subtype.ext (A.inv_inv x.1))
    (fun x e => A.at_inv_ne x.1 (by rw [show A.inv x.1 = x.1 from congrArg Subtype.val e]))
    (fun x => A.at' x.1) (fun p => even_fibre_avoid A hF _ p)
  refine ⟨fun i d => if hd : val d ≠ i then (τS i ⟨d, hd⟩).1 else d, ?_, ?_, ?_, ?_, ?_⟩
  · intro i d hd
    dsimp only
    rw [dite_eq_left hd]
    exact hπ i ⟨d, hd⟩
  · intro i d hd
    dsimp only
    rw [dite_eq_left hd]
    exact (τS i ⟨d, hd⟩).2
  · intro i d hd
    dsimp only
    rw [dite_eq_left hd]
    intro e
    exact hne i ⟨d, hd⟩ (Subtype.ext e)
  · intro i d hd
    dsimp only
    rw [dite_eq_left hd, dite_eq_left (τS i ⟨d, hd⟩).2]
    exact congrArg Subtype.val (hinv i ⟨d, hd⟩)
  · intro i S hS d d' hdd hd hd'
    obtain ⟨hS1, hS2, hS3⟩ := hS
    obtain ⟨X, hX⟩ : ∃ X : Finset {d // val d ≠ i}, X = Finset.univ.filter fun x => x.1 ∈ S :=
      ⟨_, rfl⟩
    have hmem : ∀ x, x ∈ X ↔ x.1 ∈ S := fun x => by rw [hX]; simp
    have key := heul i X (fun x => by rw [hmem, hmem]; exact hS2 x.1)
      (fun x => by
        rw [hmem, hmem]
        have h3 := hS3 x.1 x.2
        dsimp only at h3
        rw [dite_eq_left x.2] at h3
        exact h3) ⟨d, hd⟩ ⟨d', hd'⟩ hdd
    rw [hmem, hmem] at key
    exact key

omit [Fintype V] in
/-- Let `τ` satisfy the first five fields. If the set `X` is closed under all types except that the
type `i` is switched by `switch (τ i) a c`, then `X` is closed under `τ`. The set `S` is a
`τ`-closed set containing `a` but not `c` nor `τ i c`. -/
private theorem closed_of_switch {val : D → Fin 3} {τ : Fin 3 → D → D} (hτ : TourPre A val τ)
    {i : Fin 3} {a c : D} {S X : Finset D} (ha : val a ≠ i) (hc : val c ≠ i)
    (hca : c ≠ a) (hcτ : c ≠ τ i a) (haS : a ∈ S) (hcS : c ∉ S)
    (hτcS : τ i c ∉ S) (hS : ∀ j e, val e ≠ j → (e ∈ S ↔ τ j e ∈ S))
    (hXj : ∀ j, j ≠ i → ∀ e, val e ≠ j → (e ∈ X ↔ τ j e ∈ X))
    (hXi : ∀ e, val e ≠ i → (e ∈ X ↔ switch (τ i) a c e ∈ X)) :
    ∀ j e, val e ≠ j → (e ∈ X ↔ τ j e ∈ X) := by
  obtain ⟨hat_τ, hval_τ, hne_τ, hinv_τ, -⟩ := hτ
  obtain ⟨Y, hY⟩ : ∃ Y : Finset D,
      Y = Finset.univ.filter fun y => A.at' y = A.at' a ∧ y ∈ X ∧ y ∈ S := ⟨_, rfl⟩
  have hmemY : ∀ y, y ∈ Y ↔ (A.at' y = A.at' a ∧ y ∈ X ∧ y ∈ S) := fun y => by
    rw [hY]
    simp
  -- the darts of `Y` avoiding `j` are even in number when `j ≠ i`
  have hTj : ∀ j, j ≠ i → Even (Y.filter fun y => val y ≠ j).card := by
    intro j hj
    refine even_card_of_closed (τ j) _ ?_ ?_ ?_
    · intro x hx
      exact hinv_τ j x (Finset.mem_filter.1 hx).2
    · intro x hx
      exact hne_τ j x (Finset.mem_filter.1 hx).2
    · intro x hx
      obtain ⟨hxY, hxj⟩ := Finset.mem_filter.1 hx
      obtain ⟨hat_x, hxX, hxS⟩ := (hmemY x).1 hxY
      refine Finset.mem_filter.2 ⟨(hmemY _).2 ⟨?_, ?_, ?_⟩, hval_τ j x hxj⟩
      · rw [hat_τ j x hxj, hat_x]
      · exact (hXj j hj x hxj).1 hxX
      · exact (hS j x hxj).1 hxS
  have hsum' : Even ((Y.filter fun y => val y ≠ 0).card + (Y.filter fun y => val y ≠ 1).card +
      (Y.filter fun y => val y ≠ 2).card) :=
    ⟨Y.card, by rw [card_avoid_sum Y val]; omega⟩
  have hTi : Even (Y.filter fun y => val y ≠ i).card :=
    even_of_sum_three (fun j => (Y.filter fun y => val y ≠ j).card) hsum' i
      (fun j hj => hTj j hj)
  -- the darts of `Y` avoiding `i` pair up except for `a` and `τ i a`
  have hcl : ∀ y ∈ Y.filter (fun y => val y ≠ i), y ≠ a → y ≠ τ i a →
      τ i y ∈ Y.filter (fun y => val y ≠ i) := by
    intro y hy hya hyτa
    obtain ⟨hyY, hyi⟩ := Finset.mem_filter.1 hy
    obtain ⟨hay, hyX, hyS⟩ := (hmemY y).1 hyY
    refine Finset.mem_filter.2 ⟨(hmemY _).2 ⟨?_, ?_, ?_⟩, hval_τ i y hyi⟩
    · rw [hat_τ i y hyi, hay]
    · have hyc : y ≠ c := fun e => hcS (by rw [← e]; exact hyS)
      have hyτc : y ≠ τ i c := fun e => hτcS (by rw [← e]; exact hyS)
      have hsw := switch_eq_of_ne (τ i) a c y hya hyc hyτa hyτc
      have := (hXi y hyi).1 hyX
      rw [hsw] at this
      exact this
    · exact (hS i y hyi).1 hyS
  have haZ : a ∈ Y.filter (fun y => val y ≠ i) ↔ a ∈ X := by
    constructor
    · intro h
      exact ((hmemY a).1 (Finset.mem_filter.1 h).1).2.1
    · intro h
      exact Finset.mem_filter.2 ⟨(hmemY a).2 ⟨rfl, h, haS⟩, ha⟩
  have hτaZ : τ i a ∈ Y.filter (fun y => val y ≠ i) ↔ τ i a ∈ X := by
    constructor
    · intro h
      exact ((hmemY _).1 (Finset.mem_filter.1 h).1).2.1
    · intro h
      exact Finset.mem_filter.2 ⟨(hmemY _).2 ⟨hat_τ i a ha, h, (hS i a ha).1 haS⟩,
        hval_τ i a ha⟩
  have hA : a ∈ X ↔ τ i a ∈ X := haZ.symm.trans ((mem_iff_of_even_closed (τ i)
    (Y.filter fun y => val y ≠ i) a (hne_τ i a ha) (hinv_τ i a ha)
    (fun x hx => hinv_τ i x (Finset.mem_filter.1 hx).2)
    (fun x hx => hne_τ i x (Finset.mem_filter.1 hx).2) hTi hcl).trans hτaZ)
  have hc1 : c ∈ X ↔ a ∈ X := by
    have := hXi c hc
    rwa [switch_right (τ i) a c hca] at this
  have hc2 : τ i c ∈ X ↔ τ i a ∈ X := by
    have := hXi (τ i c) (hval_τ i c hc)
    rwa [switch_tau_right_pt (τ i) a c (hinv_τ i c hc) (hinv_τ i a ha) (hne_τ i c hc) hca hcτ]
      at this
  have hc_iff : c ∈ X ↔ τ i c ∈ X := hc1.trans (hA.trans hc2.symm)
  have hmain : ∀ e, val e ≠ i → (e ∈ X ↔ τ i e ∈ X) := by
    intro e he
    by_cases h1 : e = a
    · rw [h1]
      exact hA
    by_cases h2 : e = τ i a
    · rw [h2, hinv_τ i a ha]
      exact hA.symm
    by_cases h3 : e = c
    · rw [h3]
      exact hc_iff
    by_cases h4 : e = τ i c
    · rw [h4, hinv_τ i c hc]
      exact hc_iff.symm
    have := hXi e he
    rw [switch_eq_of_ne (τ i) a c e h1 h3 h2 h4] at this
    exact this
  intro j e he
  by_cases hj : j = i
  · rw [hj] at he ⊢
    exact hmain e he
  · exact hXj j hj e he

omit [Fintype V] [DecidableEq V] in
/-- Replacing the transitions of type `i` by the switch of `τ i` at `a` and `c` keeps the first five
fields. The switch is taken on the darts avoiding `i`, where `switch_or_switch` applies. -/
private theorem exists_switch_pre {val : D → Fin 3} (hinv : ∀ d, val (A.inv d) = val d)
    {τ : Fin 3 → D → D} (hτ : TourPre A val τ) {i : Fin 3} {a c : D} (ha : val a ≠ i)
    (hc : val c ≠ i) (hat : A.at' c = A.at' a) (hca : c ≠ a) (hcτ : c ≠ τ i a) :
    ∃ c1 : D, (c1 = c ∨ c1 = τ i c) ∧
      TourPre A val (Function.update τ i (switch (τ i) a c1)) := by
  obtain ⟨hat_τ, hval_τ, hne_τ, hinv_τ, heul⟩ := hτ
  let sS : {d // val d ≠ i} → {d // val d ≠ i} :=
    fun x => ⟨A.inv x.1, by show val (A.inv x.1) ≠ i; rw [hinv]; exact x.2⟩
  let τS : {d // val d ≠ i} → {d // val d ≠ i} := fun x => ⟨τ i x.1, hval_τ i x.1 x.2⟩
  have hsS : ∀ x, sS (sS x) = x := fun x => Subtype.ext (A.inv_inv x.1)
  have hsS' : ∀ x, sS x ≠ x := fun x e =>
    A.at_inv_ne x.1 (by rw [show A.inv x.1 = x.1 from congrArg Subtype.val e])
  have hτS : ∀ x, τS (τS x) = x := fun x => Subtype.ext (hinv_τ i x.1 x.2)
  have hτS' : ∀ x, τS x ≠ x := fun x e => hne_τ i x.1 x.2 (congrArg Subtype.val e)
  let a' : {d // val d ≠ i} := ⟨a, ha⟩
  let c' : {d // val d ≠ i} := ⟨c, hc⟩
  have hac : c' ≠ a' := fun e => hca (congrArg Subtype.val e)
  have hac' : c' ≠ τS a' := fun e => hcτ (congrArg Subtype.val e)
  obtain ⟨e, he, hsw⟩ : ∃ e : {d // val d ≠ i}, (e.1 = c ∨ e.1 = τ i c) ∧
      ∀ S : Finset {d // val d ≠ i}, (∀ x, x ∈ S ↔ sS x ∈ S) →
        (∀ x, x ∈ S ↔ switch τS a' e x ∈ S) → ∀ x, x ∈ S ↔ τS x ∈ S := by
    rcases switch_or_switch sS τS hsS hsS' hτS hτS' hac hac' with h | h
    · exact ⟨c', Or.inl rfl, h⟩
    · exact ⟨τS c', Or.inr rfl, h⟩
  have hat_e : A.at' e.1 = A.at' a := by
    rcases he with h | h
    · rw [h]
      exact hat
    · rw [h, hat_τ i c hc]
      exact hat
  have hc1a : e.1 ≠ a := by
    rcases he with h | h
    · rw [h]
      exact hca
    · intro h'
      rw [h] at h'
      exact hcτ (by rw [← hinv_τ i c hc, h'])
  have hc1τ : e.1 ≠ τ i a := by
    rcases he with h | h
    · rw [h]
      exact hcτ
    · intro h'
      rw [h] at h'
      exact hca (by rw [← hinv_τ i c hc, h', hinv_τ i a ha])
  have hea : e ≠ a' := fun h => hc1a (congrArg Subtype.val h)
  have hea' : e ≠ τS a' := fun h => hc1τ (congrArg Subtype.val h)
  have hB2 : ∀ d (hd : val d ≠ i), switch (τ i) a e.1 d = (switch τS a' e ⟨d, hd⟩).1 :=
    fun d hd => (val_switch_subtype (fun d => val d ≠ i) (τ i) (hval_τ i) a' e ⟨d, hd⟩).symm
  have hτ'i : ∀ d, Function.update τ i (switch (τ i) a e.1) i d = switch (τ i) a e.1 d :=
    fun d => by rw [Function.update_self]
  have hτ'j : ∀ j, j ≠ i → ∀ d, Function.update τ i (switch (τ i) a e.1) j d = τ j d :=
    fun j hj d => by rw [Function.update_of_ne hj]
  refine ⟨e.1, he, ?_, ?_, ?_, ?_, ?_⟩
  · intro j d hd
    by_cases hj : j = i
    · rw [hj] at hd ⊢
      rw [hτ'i, hB2 d hd]
      exact switch_comp_pres (fun x : {d // val d ≠ i} => A.at' x.1) τS a' e
        (fun x => hat_τ i x.1 x.2) hat_e.symm ⟨d, hd⟩
    · rw [hτ'j j hj]
      exact hat_τ j d hd
  · intro j d hd
    by_cases hj : j = i
    · rw [hj] at hd ⊢
      rw [hτ'i, hB2 d hd]
      exact (switch τS a' e ⟨d, hd⟩).2
    · rw [hτ'j j hj]
      exact hval_τ j d hd
  · intro j d hd
    by_cases hj : j = i
    · rw [hj] at hd ⊢
      rw [hτ'i, hB2 d hd]
      intro h
      exact switch_ne_self τS a' e hτS hτS' hea hea' ⟨d, hd⟩ (Subtype.ext h)
    · rw [hτ'j j hj]
      exact hne_τ j d hd
  · intro j d hd
    by_cases hj : j = i
    · rw [hj] at hd ⊢
      simp only [hτ'i]
      rw [hB2 d hd, hB2 (switch τS a' e ⟨d, hd⟩).1 (switch τS a' e ⟨d, hd⟩).2]
      exact congrArg Subtype.val (switch_invol τS a' e hτS hτS' hea hea' ⟨d, hd⟩)
    · simp only [hτ'j j hj]
      exact hinv_τ j d hd
  · intro j S hS d d' hdd hd hd'
    obtain ⟨hS1, hS2, hS3⟩ := hS
    by_cases hj : j = i
    · subst j
      obtain ⟨X, hX⟩ : ∃ X : Finset {d // val d ≠ i},
          X = Finset.univ.filter fun x => x.1 ∈ S := ⟨_, rfl⟩
      have hmem : ∀ x, x ∈ X ↔ x.1 ∈ S := fun x => by rw [hX]; simp
      have hcl1 : ∀ x, x ∈ X ↔ sS x ∈ X := fun x => by
        rw [hmem, hmem]
        exact hS2 x.1
      have hcl2 : ∀ x, x ∈ X ↔ switch τS a' e x ∈ X := fun x => by
        rw [hmem, hmem]
        have h3 := hS3 x.1 x.2
        rw [hτ'i, hB2 x.1 x.2] at h3
        exact h3
      have hfin := hsw X hcl1 hcl2
      have hSτ : ∀ y, val y ≠ i → (y ∈ S ↔ τ i y ∈ S) := fun y hy => by
        have := hfin ⟨y, hy⟩
        rw [hmem, hmem] at this
        exact this
      have hTC : A.TourClosed val τ i S := by
        unfold DG.TourClosed
        exact ⟨hS1, hS2, hSτ⟩
      exact heul i S hTC d d' hdd hd hd'
    · have hTC : A.TourClosed val τ j S := by
        unfold DG.TourClosed
        refine ⟨hS1, hS2, fun y hy => ?_⟩
        have := hS3 y hy
        rwa [hτ'j j hj] at this
      exact heul j S hTC d d' hdd hd hd'

omit [Fintype V] in
/-- Paper `lem:transition-tours`: the tours of the three types can be chosen so that the transitions
at every vertex form a Hamilton cycle of its clique. -/
theorem exists_tours {val : D → Fin 3} (h : A.Flow val) : ∃ τ, A.Tours val τ := by
  classical
  obtain ⟨τ0, hτ0⟩ := exists_tourPre_init A h
  obtain ⟨τ, hτP, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun τ => TourPre A val τ)
    (fun τ => (Finset.univ.filter fun X : Finset D =>
      ∀ j e, val e ≠ j → (e ∈ X ↔ τ j e ∈ X)).card)
    ⟨τ0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hτ0⟩⟩
  have hpre : TourPre A val τ := (Finset.mem_filter.1 hτP).2
  refine ⟨τ, hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.1, hpre.2.2.2.2, ?_⟩
  -- a closed set cannot separate two darts at a vertex
  have key : ∀ S : Finset D, (∀ j e, val e ≠ j → (e ∈ S ↔ τ j e ∈ S)) →
      ∀ d d', A.at' d = A.at' d' → d ∈ S → d' ∈ S := by
    intro S hS d d' hdd hdS
    by_contra hd'S
    obtain ⟨i, hi1, hi2⟩ : ∃ i : Fin 3, val d ≠ i ∧ val d' ≠ i := by
      have : ∀ x y : Fin 3, ∃ i : Fin 3, x ≠ i ∧ y ≠ i := by decide
      exact this (val d) (val d')
    have hca : d' ≠ d := fun e => hd'S (by rw [e]; exact hdS)
    have hcτ : d' ≠ τ i d := fun e => hd'S (by rw [e]; exact (hS i d hi1).1 hdS)
    obtain ⟨c1, hc1, hpre'⟩ := exists_switch_pre A h.inv_eq hpre hi1 hi2 hdd.symm hca hcτ
    have hc1v : val c1 ≠ i := by
      rcases hc1 with h1 | h1
      · rw [h1]
        exact hi2
      · rw [h1]
        exact hpre.2.1 i d' hi2
    have hc1S : c1 ∉ S := by
      rcases hc1 with h1 | h1
      · rw [h1]
        exact hd'S
      · rw [h1]
        exact fun h => hd'S ((hS i d' hi2).2 h)
    have hτc1S : τ i c1 ∉ S := fun h => hc1S ((hS i c1 hc1v).2 h)
    have hc1a : c1 ≠ d := by
      rcases hc1 with h1 | h1
      · rw [h1]
        exact hca
      · rw [h1]
        exact fun e => hcτ (by rw [← hpre.2.2.2.1 i d' hi2, e])
    have hc1τ : c1 ≠ τ i d := by
      rcases hc1 with h1 | h1
      · rw [h1]
        exact hcτ
      · rw [h1]
        exact fun e => hca (by rw [← hpre.2.2.2.1 i d' hi2, e, hpre.2.2.2.1 i d hi1])
    have hat1 : A.at' c1 = A.at' d := by
      rcases hc1 with h1 | h1
      · rw [h1]
        exact hdd.symm
      · rw [h1, hpre.1 i d' hi2]
        exact hdd.symm
    -- the subset of closed sets of the new system
    have hsub : (Finset.univ.filter fun X : Finset D => ∀ j e, val e ≠ j →
        (e ∈ X ↔ Function.update τ i (switch (τ i) d c1) j e ∈ X)) ⊆
        (Finset.univ.filter fun X : Finset D => ∀ j e, val e ≠ j → (e ∈ X ↔ τ j e ∈ X)) := by
      intro X hX
      obtain ⟨-, hXall⟩ := Finset.mem_filter.1 hX
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, closed_of_switch A hpre hi1 hc1v hc1a
        hc1τ hdS hc1S hτc1S hS ?_ ?_⟩
      · intro j hj e he
        have := hXall j e he
        rwa [Function.update_of_ne hj] at this
      · intro e he
        have := hXall i e he
        rwa [Function.update_self] at this
    have hSmem : S ∈ Finset.univ.filter fun X : Finset D =>
        ∀ j e, val e ≠ j → (e ∈ X ↔ τ j e ∈ X) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hS⟩
    have hSnot : S ∉ Finset.univ.filter fun X : Finset D => ∀ j e, val e ≠ j →
        (e ∈ X ↔ Function.update τ i (switch (τ i) d c1) j e ∈ X) := by
      intro hm
      have h1 := (Finset.mem_filter.1 hm).2 i d hi1
      rw [Function.update_self, switch_left] at h1
      exact hc1S (h1.1 hdS)
    have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ⟨S, hSmem, hSnot⟩)
    have hle : (Finset.univ.filter fun X : Finset D =>
        ∀ j e, val e ≠ j → (e ∈ X ↔ τ j e ∈ X)).card ≤
        (Finset.univ.filter fun X : Finset D =>
          ∀ j e, val e ≠ j → (e ∈ X ↔ Function.update τ i (switch (τ i) d c1) j e ∈ X)).card :=
      hmin _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hpre'⟩)
    omega
  intro S hS d d' hdd
  exact ⟨key S hS d d' hdd, key S hS d' d hdd.symm⟩

end MECD.RLine
