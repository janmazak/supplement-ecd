module

public import MECD.RLineDefs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! Correcting the parities of the tours, and two colours for the tours of each type. -/

namespace MECD.RLine

variable {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] (A : DG V D)

/-- `v` can be placed after the vertices of `P`: it has a neighbour in `P`, or the vertices outside
`P` are closed under the edges. -/
private def GoodPos (P : Finset V) (v : V) : Prop :=
  (∃ d, A.at' d = v ∧ A.at' (A.inv d) ∈ P) ∨ ∀ d, (A.at' d ∉ P ↔ A.at' (A.inv d) ∉ P)

omit [DecidableEq D] in
/-- A list of distinct vertices in which every entry is placed after its prefix as in `GoodPos`
extends to a list of all vertices. -/
private theorem exists_good_list : ∀ n : ℕ, ∀ l : List V, l.Nodup →
    Fintype.card V - l.length ≤ n → (∀ k (hk : k < l.length), GoodPos A (l.take k).toFinset l[k]) →
    ∃ l' : List V, l'.Nodup ∧ (∀ v, v ∈ l') ∧
      ∀ k (hk : k < l'.length), GoodPos A (l'.take k).toFinset l'[k] := by
  intro n
  induction n with
  | zero =>
    intro l hnd hc hG
    refine ⟨l, hnd, ?_, hG⟩
    have hcard : l.toFinset.card = Fintype.card V := by
      have h1 := Finset.card_le_univ l.toFinset
      rw [List.toFinset_card_of_nodup hnd] at h1 ⊢
      omega
    have huniv : l.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
    intro v
    exact List.mem_toFinset.mp (by rw [huniv]; exact Finset.mem_univ v)
  | succ n ih =>
    intro l hnd hc hG
    by_cases hall : ∀ v, v ∈ l
    · exact ⟨l, hnd, hall, hG⟩
    push Not at hall
    obtain ⟨v0, hv0⟩ := hall
    have hnext : ∃ v, v ∉ l ∧ GoodPos A l.toFinset v := by
      by_cases hcase : ∃ d, A.at' d ∉ l ∧ A.at' (A.inv d) ∈ l
      · obtain ⟨d, hd1, hd2⟩ := hcase
        exact ⟨A.at' d, hd1, Or.inl ⟨d, rfl, List.mem_toFinset.mpr hd2⟩⟩
      · push Not at hcase
        refine ⟨v0, hv0, Or.inr fun d => ?_⟩
        simp only [List.mem_toFinset]
        constructor
        · exact hcase d
        · intro hd
          have h2 := hcase (A.inv d)
          rw [A.inv_inv] at h2
          exact h2 hd
    obtain ⟨v, hv, hgood⟩ := hnext
    have hnd' : (l ++ [v]).Nodup := by
      refine List.nodup_append.2 ⟨hnd, List.nodup_singleton v, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton.1 hb]
      exact fun h => hv (h ▸ ha)
    have hcard' : Fintype.card V - (l ++ [v]).length ≤ n := by
      simp only [List.length_append, List.length_singleton]
      omega
    have hG' : ∀ k (hk : k < (l ++ [v]).length),
        GoodPos A ((l ++ [v]).take k).toFinset (l ++ [v])[k] := by
      intro k hk
      simp only [List.length_append, List.length_singleton] at hk
      by_cases hkl : k < l.length
      · rw [List.getElem_append_left hkl, List.take_append_of_le_length hkl.le]
        exact hG k hkl
      · obtain rfl : k = l.length := by omega
        have hv' : (l ++ [v])[l.length]'(by simp) = v := by simp
        rw [List.take_left' rfl, hv']
        exact hgood
    exact ih (l ++ [v]) hnd' hcard' hG'

omit [DecidableEq D] in
/-- The vertices of `A` carry an order as required in `IsOrder`. -/
theorem exists_isOrder : ∃ ord, A.IsOrder ord := by
  obtain ⟨l, hnd, hall, hG⟩ := exists_good_list A (Fintype.card V) [] List.nodup_nil
    (by simp) (fun k hk => absurd hk (Nat.not_lt_zero k))
  have hpos : ∀ v, l.idxOf v < l.length := fun v => List.idxOf_lt_length_of_mem (hall v)
  have hget : ∀ v, l[l.idxOf v]'(hpos v) = v := fun v => List.getElem_idxOf (hpos v)
  have hlt : ∀ u k, u ∈ l.take k → l.idxOf u < k := by
    intro u k hu
    obtain ⟨j, hj, hju⟩ := List.mem_take_iff_getElem.1 hu
    have h1 := hnd.idxOf_getElem j (by omega)
    rw [hju] at h1
    omega
  have hmem : ∀ u k, l.idxOf u < k → u ∈ l.take k := by
    intro u k hk
    exact List.mem_take_iff_getElem.2 ⟨l.idxOf u, by have := hpos u; omega, hget u⟩
  refine ⟨fun v => l.idxOf v, ⟨?_, ?_⟩⟩
  · intro x y hxy
    have hxy' : l.idxOf x = l.idxOf y := hxy
    calc x = l[l.idxOf x]'(hpos x) := (hget x).symm
      _ = l[l.idxOf y]'(hpos y) := by simp only [hxy']
      _ = y := hget y
  · intro v
    have hgv := hG (l.idxOf v) (hpos v)
    rw [hget v] at hgv
    rcases hgv with ⟨d, hd, hdin⟩ | hcl
    · left
      exact ⟨d, hd, hlt _ _ (List.mem_toFinset.mp hdin)⟩
    · right
      simp only [List.mem_toFinset] at hcl
      refine ⟨Finset.univ.filter fun u => u ∉ l.take (l.idxOf v), ?_, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro hv'
        exact absurd (hlt _ _ hv') (lt_irrefl _)
      · intro d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hcl d
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        show l.idxOf v ≤ l.idxOf u
        by_contra hc'
        exact hu (hmem u _ (by omega))

/-! ### Parity of the unions of tours -/

/-- The parity count of `Correction.parity` for the set `S` of darts and the detours `det`. -/
def DG.parF (det : V → Finset (Fin 3)) (i : Fin 3) (S : Finset D) : ℕ :=
  S.card / 2 + (Finset.univ.filter fun v => i ∈ det v ∧ ∃ d ∈ S, A.at' d = v).card

omit [Fintype V] [DecidableEq V] [Fintype D] in
/-- A finite set of darts closed under `inv` has even size: `inv` is fixed-point-free. -/
private theorem DG.card_even_inv : ∀ T : Finset D, (∀ x ∈ T, A.inv x ∈ T) → T.card % 2 = 0 := by
  have hne : ∀ x, A.inv x ≠ x := fun x hx => A.at_inv_ne x (by rw [hx])
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    intro hT
    rcases Finset.eq_empty_or_nonempty T with rfl | ⟨x, hx⟩
    · simp
    · have hfx : A.inv x ∈ T.erase x := Finset.mem_erase.2 ⟨hne x, hT x hx⟩
      have hsub : (T.erase x).erase (A.inv x) ⊂ T :=
        (Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset hx)
      have hclosed : ∀ y ∈ (T.erase x).erase (A.inv x),
          A.inv y ∈ (T.erase x).erase (A.inv x) := by
        intro y hy
        simp only [Finset.mem_erase] at hy ⊢
        obtain ⟨hyfx, hyx, hyT⟩ := hy
        refine ⟨fun h => hyx ?_, fun h => hyfx ?_, hT y hyT⟩
        · have := congrArg A.inv h
          rwa [A.inv_inv, A.inv_inv] at this
        · have := congrArg A.inv h
          rwa [A.inv_inv] at this
      have hc1 := Finset.card_erase_of_mem hx
      have hc2 := Finset.card_erase_of_mem hfx
      have hp1 := Finset.card_pos.2 ⟨x, hx⟩
      have hp2 := Finset.card_pos.2 ⟨A.inv x, hfx⟩
      have hih := ih _ hsub hclosed
      omega

omit [Fintype V] [DecidableEq V] [Fintype D] in
/-- The sets of darts of the tours of type `i` in a union of tours have even size. -/
theorem DG.tc_card_even (val : D → Fin 3) (τ : Fin 3 → D → D) {i : Fin 3} {S : Finset D}
    (hS : A.TourClosed val τ i S) : Even S.card :=
  Nat.even_iff.2 (DG.card_even_inv A S (fun x hx => (hS.2.1 x).1 hx))

section Tours

variable (val : D → Fin 3) (τ : Fin 3 → D → D)

open Classical in
/-- The smallest union of tours of type `i` containing the dart `d`: the intersection of all such
sets that contain `d`. -/
noncomputable def DG.clo (i : Fin 3) (d : D) : Finset D :=
  Finset.univ.filter fun x => ∀ S : Finset D, A.TourClosed val τ i S → d ∈ S → x ∈ S

omit [Fintype V] [DecidableEq V] in
theorem DG.mem_clo_self (i : Fin 3) (d : D) : d ∈ A.clo val τ i d := by
  simp only [DG.clo, Finset.mem_filter, Finset.mem_univ, true_and]
  exact fun _ _ hd => hd

omit [Fintype V] [DecidableEq V] in
theorem DG.clo_min {i : Fin 3} {d : D} {S : Finset D} (hS : A.TourClosed val τ i S) (hd : d ∈ S) :
    A.clo val τ i d ⊆ S := by
  intro x hx
  simp only [DG.clo, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact hx S hS hd

omit [Fintype V] [DecidableEq V] in
theorem DG.clo_inv {i : Fin 3} {d x : D} (hx : x ∈ A.clo val τ i d) :
    A.inv x ∈ A.clo val τ i d := by
  simp only [DG.clo, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  intro S hS hd
  exact (hS.2.1 x).1 (hx S hS hd)

omit [Fintype V] [DecidableEq D] in
theorem DG.tc_univ (hF : A.Flow val) (h : A.Tours val τ) (i : Fin 3) :
    A.TourClosed val τ i (Finset.univ.filter fun x => val x ≠ i) := by
  refine ⟨fun x hx => (Finset.mem_filter.1 hx).2, fun x => ?_, fun x hx => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hF.inv_eq x]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ => h.val_ne i x hx, fun _ => hx⟩

omit [Fintype V] in
theorem DG.clo_tc (hF : A.Flow val) (h : A.Tours val τ) {i : Fin 3} {d : D} (hd : val d ≠ i) :
    A.TourClosed val τ i (A.clo val τ i d) := by
  have hS0 := A.tc_univ val τ hF h i
  have hdS0 : d ∈ Finset.univ.filter fun x => val x ≠ i :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩
  have hsub := A.clo_min val τ hS0 hdS0
  refine ⟨fun x hx => (Finset.mem_filter.1 (hsub hx)).2,
    fun x => ⟨fun hx => A.clo_inv val τ hx, fun hx => ?_⟩, fun x hx => ?_⟩
  · have := A.clo_inv val τ hx
    rwa [A.inv_inv] at this
  · simp only [DG.clo, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx' S hS hd' => (hS.2.2 x hx).1 (hx' S hS hd'),
      fun hx' S hS hd' => (hS.2.2 x hx).2 (hx' S hS hd')⟩

omit [Fintype V] in
theorem DG.clo_eq_of_mem (hF : A.Flow val) (h : A.Tours val τ) {i : Fin 3} {d x : D}
    (hd : val d ≠ i) (hx : x ∈ A.clo val τ i d) : A.clo val τ i x = A.clo val τ i d := by
  have hx' : val x ≠ i := (A.clo_tc val τ hF h hd).1 x hx
  have hdx : d ∈ A.clo val τ i x := by
    by_contra hn
    have hcd := A.clo_tc val τ hF h hd
    have hcx := A.clo_tc val τ hF h hx'
    have hT : A.TourClosed val τ i (A.clo val τ i d \ A.clo val τ i x) := by
      refine ⟨fun y hy => hcd.1 y (Finset.mem_sdiff.1 hy).1, fun y => ?_, fun y hy => ?_⟩
      · simp only [Finset.mem_sdiff]
        exact and_congr (hcd.2.1 y) (not_congr (hcx.2.1 y))
      · simp only [Finset.mem_sdiff]
        exact and_congr (hcd.2.2 y hy) (not_congr (hcx.2.2 y hy))
    have hdT : d ∈ A.clo val τ i d \ A.clo val τ i x :=
      Finset.mem_sdiff.2 ⟨A.mem_clo_self val τ i d, hn⟩
    have hxT := A.clo_min val τ hT hdT hx
    exact (Finset.mem_sdiff.1 hxT).2 (A.mem_clo_self val τ i x)
  exact Finset.Subset.antisymm (A.clo_min val τ (A.clo_tc val τ hF h hd) hx)
    (A.clo_min val τ (A.clo_tc val τ hF h hx') hdx)

omit [Fintype V] in
theorem DG.clo_eq_of_at (hF : A.Flow val) (h : A.Tours val τ) {i : Fin 3} {d d' : D}
    (hd : val d ≠ i) (hd' : val d' ≠ i) (hat : A.at' d = A.at' d') :
    A.clo val τ i d' = A.clo val τ i d := by
  have hT := A.clo_tc val τ hF h hd
  have hmem : d' ∈ A.clo val τ i d :=
    (h.euler i _ hT d d' hat hd hd').1 (A.mem_clo_self val τ i d)
  exact A.clo_eq_of_mem val τ hF h hd hmem

omit [Fintype V] [DecidableEq D] in
theorem DG.exists_dart (hF : A.Flow val) (v : V) (i : Fin 3) :
    ∃ d, A.at' d = v ∧ val d ≠ i := by
  have hj : ∀ j : Fin 3, j + 1 ≠ j := by decide
  obtain ⟨k, hk⟩ := hF.odd v (i + 1)
  have hpos : 0 < (Finset.univ.filter fun d => A.at' d = v ∧ val d = i + 1).card := by omega
  obtain ⟨d, hd⟩ := Finset.card_pos.1 hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
  exact ⟨d, hd.1, by rw [hd.2]; exact hj i⟩

omit [Fintype V] [DecidableEq V] [Fintype D] in
theorem DG.tc_sdiff {i : Fin 3} {S C : Finset D} (hS : A.TourClosed val τ i S)
    (hC : A.TourClosed val τ i C) : A.TourClosed val τ i (S \ C) := by
  refine ⟨fun x hx => hS.1 x (Finset.mem_sdiff.1 hx).1, fun x => ?_, fun x hx => ?_⟩
  · simp only [Finset.mem_sdiff]
    exact and_congr (hS.2.1 x) (not_congr (hC.2.1 x))
  · simp only [Finset.mem_sdiff]
    exact and_congr (hS.2.2 x hx) (not_congr (hC.2.2 x hx))

omit [Fintype D] [DecidableEq D] in
theorem DG.parF_congr {det det' : V → Finset (Fin 3)} {i : Fin 3} {S : Finset D}
    (h : ∀ v, (∃ d ∈ S, A.at' d = v) → det v = det' v) :
    A.parF det i S = A.parF det' i S := by
  have hf : Finset.univ.filter (fun v => i ∈ det v ∧ ∃ d ∈ S, A.at' d = v) =
      Finset.univ.filter (fun v => i ∈ det' v ∧ ∃ d ∈ S, A.at' d = v) := by
    apply Finset.filter_congr
    intro v _
    by_cases hv : ∃ d ∈ S, A.at' d = v
    · rw [h v hv]
    · simp [hv]
  unfold DG.parF
  rw [hf]

omit [Fintype D] [DecidableEq D] in
theorem DG.parF_update {det : V → Finset (Fin 3)} {w : V} {X : Finset (Fin 3)} {i : Fin 3}
    {S : Finset D} (hw0 : i ∉ det w) (hwS : ∃ d ∈ S, A.at' d = w) :
    A.parF (Function.update det w X) i S = A.parF det i S + if i ∈ X then 1 else 0 := by
  unfold DG.parF
  by_cases hX : i ∈ X
  · have hf : Finset.univ.filter (fun v => i ∈ Function.update det w X v ∧
        ∃ d ∈ S, A.at' d = v) =
        insert w (Finset.univ.filter (fun v => i ∈ det v ∧ ∃ d ∈ S, A.at' d = v)) := by
      ext v
      by_cases hvw : v = w
      · subst hvw
        simp [hX, hwS]
      · simp [hvw]
    have hnot : w ∉ Finset.univ.filter (fun v => i ∈ det v ∧ ∃ d ∈ S, A.at' d = v) := by
      simp [hw0]
    rw [hf, Finset.card_insert_of_notMem hnot]
    simp only [hX, ite_true]
    omega
  · have hf : Finset.univ.filter (fun v => i ∈ Function.update det w X v ∧
        ∃ d ∈ S, A.at' d = v) =
        Finset.univ.filter (fun v => i ∈ det v ∧ ∃ d ∈ S, A.at' d = v) := by
      apply Finset.filter_congr
      intro v _
      by_cases hvw : v = w
      · subst hvw
        simp [hX, hw0]
      · simp [hvw]
    rw [hf]
    simp [hX]

omit [Fintype D] in
theorem DG.parF_split (h : A.Tours val τ) {i : Fin 3} {S C : Finset D}
    (hS : A.TourClosed val τ i S) (hC : A.TourClosed val τ i C) (hCS : C ⊆ S)
    (det : V → Finset (Fin 3)) :
    A.parF det i S = A.parF det i C + A.parF det i (S \ C) := by
  have hR : A.TourClosed val τ i (S \ C) := A.tc_sdiff val τ hS hC
  have hsum := Finset.card_sdiff_add_card_eq_card hCS
  have hevC := Nat.even_iff.1 (A.tc_card_even val τ hC)
  have hevR := Nat.even_iff.1 (A.tc_card_even val τ hR)
  have hdisj : ∀ v, ¬ ((∃ d ∈ C, A.at' d = v) ∧ (∃ d ∈ S \ C, A.at' d = v)) := by
    rintro v ⟨⟨d, hdC, hdv⟩, ⟨d', hd'R, hd'v⟩⟩
    have hdi : val d ≠ i := hC.1 d hdC
    have hd'i : val d' ≠ i := hR.1 d' hd'R
    have hdR : d ∈ S \ C :=
      (h.euler i (S \ C) hR d' d (hd'v.trans hdv.symm) hd'i hdi).1 hd'R
    exact (Finset.mem_sdiff.1 hdR).2 hdC
  have hdisj' : Disjoint (Finset.univ.filter fun v => i ∈ det v ∧ ∃ d ∈ C, A.at' d = v)
      (Finset.univ.filter fun v => i ∈ det v ∧ ∃ d ∈ S \ C, A.at' d = v) := by
    rw [Finset.disjoint_left]
    intro v hvC hvR
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvC hvR
    exact hdisj v ⟨hvC.2, hvR.2⟩
  have hunion : Finset.univ.filter (fun v => i ∈ det v ∧ ∃ d ∈ S, A.at' d = v) =
      (Finset.univ.filter fun v => i ∈ det v ∧ ∃ d ∈ C, A.at' d = v) ∪
        (Finset.univ.filter fun v => i ∈ det v ∧ ∃ d ∈ S \ C, A.at' d = v) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨hi, d, hdS, hdv⟩
      by_cases hdC : d ∈ C
      · exact Or.inl ⟨hi, d, hdC, hdv⟩
      · exact Or.inr ⟨hi, d, Finset.mem_sdiff.2 ⟨hdS, hdC⟩, hdv⟩
    · rintro (⟨hi, d, hdC, hdv⟩ | ⟨hi, d, hdR, hdv⟩)
      · exact ⟨hi, d, hCS hdC, hdv⟩
      · exact ⟨hi, d, (Finset.mem_sdiff.1 hdR).1, hdv⟩
  unfold DG.parF
  rw [hunion, Finset.card_union_eq_card_add_card.2 hdisj']
  omega

/-- Every union of tours of one type is even after the detours, provided the tours that are first
at processed vertices are even (`hG`). -/
theorem DG.parity_in (hF : A.Flow val) (h : A.Tours val τ) (ord : V → ℕ) (Q : Finset V)
    (det : V → Finset (Fin 3))
    (hG : ∀ i d, val d ≠ i → A.at' d ∈ Q → (∀ x ∈ A.clo val τ i d, ord (A.at' d) ≤ ord (A.at' x)) →
      Even (A.parF det i (A.clo val τ i d)))
    (i : Fin 3) (n : ℕ) : ∀ S : Finset D, S.card = n → A.TourClosed val τ i S →
      (∀ d ∈ S, A.at' d ∈ Q) → Even (A.parF det i S) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hSn hS hQ
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [DG.parF]
  · obtain ⟨d, hdS, hmin⟩ := Finset.exists_min_image S (fun d => ord (A.at' d)) hne
    have hvd : val d ≠ i := hS.1 d hdS
    have hCS : A.clo val τ i d ⊆ S := A.clo_min val τ hS hdS
    have hCT := A.clo_tc val τ hF h hvd
    have hC : Even (A.parF det i (A.clo val τ i d)) :=
      hG i d hvd (hQ d hdS) (fun x hx => hmin x (hCS hx))
    have hpos : 0 < (A.clo val τ i d).card := Finset.card_pos.2 ⟨d, A.mem_clo_self val τ i d⟩
    have hsum := Finset.card_sdiff_add_card_eq_card hCS
    have hR := ih ((S \ A.clo val τ i d).card) (by omega) (S \ A.clo val τ i d) rfl
      (A.tc_sdiff val τ hS hCT) (fun x hx => hQ x (Finset.mem_sdiff.1 hx).1)
    rw [A.parF_split val τ h hS hCT hCS det]
    exact hC.add hR

omit [Fintype V] [DecidableEq D] in
theorem DG.tc_part (hF : A.Flow val) (h : A.Tours val τ) (S0 : Finset V) (i : Fin 3)
    (hcl : ∀ d, A.at' d ∈ S0 ↔ A.at' (A.inv d) ∈ S0) :
    A.TourClosed val τ i (Finset.univ.filter fun y => A.at' y ∈ S0 ∧ val y ≠ i) := by
  refine ⟨fun y hy => (Finset.mem_filter.1 hy).2.2, fun y => ?_, fun y hy => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hF.inv_eq y]
    exact and_congr (hcl y) Iff.rfl
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h.at_eq i y hy]
    exact ⟨fun hy' => ⟨hy'.1, h.val_ne i y hy⟩, fun hy' => ⟨hy'.1, hy⟩⟩

/-- The partial corrections: detours at the processed vertices `Q` only, with the first-vertex
condition, and the parity of every tour of one type that is first at a processed vertex. -/
structure DG.GoodQ (ord : V → ℕ) (Q : Finset V) (det : V → Finset (Fin 3)) : Prop where
  supp : ∀ v, v ∉ Q → det v = ∅
  card : ∀ v, det v = ∅ ∨ (det v).card = 2
  first : ∀ d, val d ∈ det (A.at' d) → ord (A.at' (A.inv d)) < ord (A.at' d) →
    ∃ S : Finset D, A.TourClosed val τ (val d) S ∧ (∃ d' ∈ S, A.at' d' = A.at' d) ∧
      ∀ d' ∈ S, ord (A.at' d) ≤ ord (A.at' d')
  par : ∀ i d, val d ≠ i → A.at' d ∈ Q →
    (∀ x ∈ A.clo val τ i d, ord (A.at' d) ≤ ord (A.at' x)) →
    Even (A.parF det i (A.clo val τ i d))

/-- Tours of type `i` through `w` never reach an earlier vertex: `w` is first for `i`. -/
def DG.FirstAt (ord : V → ℕ) (i : Fin 3) (w : V) : Prop :=
  ∀ d, A.at' d = w → val d ≠ i → ∀ x ∈ A.clo val τ i d, ord w ≤ ord (A.at' x)

/-- The parity of the tours of type `i` through `w` is odd under the detours `det`. -/
def DG.OddAt (det : V → Finset (Fin 3)) (i : Fin 3) (w : V) : Prop :=
  ∀ d, A.at' d = w → val d ≠ i → ¬ Even (A.parF det i (A.clo val τ i d))

omit [Fintype V] in
theorem DG.firstAt_of_S0 (hF : A.Flow val) (h : A.Tours val τ) {ord : V → ℕ} {S0 : Finset V}
    {w : V} (i : Fin 3) (hcl : ∀ d, A.at' d ∈ S0 ↔ A.at' (A.inv d) ∈ S0) (hw : w ∈ S0)
    (hmin : ∀ u ∈ S0, ord w ≤ ord u) : A.FirstAt val τ ord i w := by
  intro d hdw hvd x hx
  have hT := A.tc_part val τ hF h S0 i hcl
  have hdT : d ∈ Finset.univ.filter fun y => A.at' y ∈ S0 ∧ val y ≠ i :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hdw]; exact hw, hvd⟩
  exact hmin _ (Finset.mem_filter.1 (A.clo_min val τ hT hdT hx)).2.1

omit [Fintype V] in
theorem DG.firstAt_of_fst (hF : A.Flow val) (h : A.Tours val τ) {ord : V → ℕ} {i : Fin 3}
    {d : D} {w : V} (hdw : A.at' d = w) (hvd : val d ≠ i)
    (hfst : ∀ x ∈ A.clo val τ i d, ord (A.at' d) ≤ ord (A.at' x)) : A.FirstAt val τ ord i w := by
  intro d'' hd''w hd''i x hx
  have heq := A.clo_eq_of_at val τ hF h hvd hd''i (hdw.trans hd''w.symm)
  rw [heq] at hx
  have := hfst x hx
  rwa [hdw] at this

open Classical in
/-- The root `w` of an order: all its tours are first at `w`, and the parities of the tours through
`w` are determined by the parities of the other tours. -/
theorem DG.root_odd_card (hF : A.Flow val) (h : A.Tours val τ) {ord : V → ℕ}
    (hord : A.IsOrder ord) {Q' : Finset V} {w : V} {det0 : V → Finset (Fin 3)}
    (hG : A.GoodQ val τ ord Q' det0) (hup : ∀ x, ord w < ord x → x ∈ Q')
    (hroot : ∀ d, A.at' d = w → ¬ ord (A.at' (A.inv d)) < ord w) :
    (Finset.univ.filter fun i => A.OddAt val τ det0 i w).card % 2 = 0 := by
  obtain ⟨S0, hw0, hcl, hmin⟩ : ∃ S0 : Finset V, w ∈ S0 ∧
      (∀ d, A.at' d ∈ S0 ↔ A.at' (A.inv d) ∈ S0) ∧ ∀ u ∈ S0, ord w ≤ ord u := by
    rcases hord.step w with ⟨d, hd, hlt⟩ | ⟨S0, hw0, hcl, hmin⟩
    · exact absurd hlt (hroot d hd)
    · exact ⟨S0, hw0, hcl, hmin⟩
  choose e he using fun i => A.exists_dart val hF w i
  obtain ⟨T, hTdef⟩ : ∃ T : Fin 3 → Finset D,
      ∀ i, T i = Finset.univ.filter fun y => A.at' y ∈ S0 ∧ val y ≠ i := ⟨_, fun i => rfl⟩
  have hTtc : ∀ i, A.TourClosed val τ i (T i) := fun i => by
    rw [hTdef i]
    exact A.tc_part val τ hF h S0 i hcl
  have hTe : ∀ i, e i ∈ T i := fun i => by
    rw [hTdef i]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [(he i).1]; exact hw0, (he i).2⟩
  obtain ⟨p, hp⟩ : ∃ p : Fin 3 → ℕ, ∀ i, p i = A.parF det0 i (A.clo val τ i (e i)) :=
    ⟨_, fun i => rfl⟩
  -- the tours through `S0` have the parity of the tour through `w`, modulo two
  have claim1 : ∀ i, A.parF det0 i (T i) % 2 = p i % 2 := by
    intro i
    have hC := A.clo_tc val τ hF h (he i).2
    have hCS := A.clo_min val τ (hTtc i) (hTe i)
    have hTC := A.tc_sdiff val τ (hTtc i) hC
    have hQ : ∀ d ∈ T i \ A.clo val τ i (e i), A.at' d ∈ Q' := by
      intro d hd
      obtain ⟨hdT, hdC⟩ := Finset.mem_sdiff.1 hd
      rw [hTdef i] at hdT
      obtain ⟨_, hdS, hdi⟩ := Finset.mem_filter.1 hdT
      by_cases hdw : A.at' d = w
      · exact absurd ((h.euler i _ hC (e i) d ((he i).1.trans hdw.symm) (he i).2 hdi).1
          (A.mem_clo_self val τ i (e i))) hdC
      · exact hup _ (lt_of_le_of_ne (hmin _ hdS) (fun e => hdw (hord.inj e).symm))
    have hev := A.parity_in val τ hF h ord Q' det0 hG.par i _ _ rfl hTC hQ
    rw [A.parF_split val τ h (hTtc i) hC hCS det0, hp i]
    have := Nat.even_iff.1 hev
    omega
  have hTeven : ∀ i, (T i).card % 2 = 0 := fun i => Nat.even_iff.1 (A.tc_card_even val τ (hTtc i))
  have hO_even : (Finset.univ.filter fun y => A.at' y ∈ S0).card % 2 = 0 :=
    DG.card_even_inv A _ (fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact (hcl x).1 hx)
  -- double counting over the three types
  have claim2 : (T 0).card + (T 1).card + (T 2).card =
      2 * (Finset.univ.filter fun y => A.at' y ∈ S0).card := by
    rw [hTdef 0, hTdef 1, hTdef 2]
    simp only [Finset.card_filter]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : A.at' y ∈ S0
    · simp only [hy, true_and, ite_true]
      generalize val y = x
      revert x
      decide
    · simp [hy]
  have hpar : ∀ i, A.parF det0 i (T i) =
      (T i).card / 2 + (Finset.univ.filter fun v => i ∈ det0 v ∧ v ∈ S0).card := by
    intro i
    have hf : Finset.univ.filter (fun v => i ∈ det0 v ∧ ∃ d ∈ T i, A.at' d = v) =
        Finset.univ.filter (fun v => i ∈ det0 v ∧ v ∈ S0) := by
      apply Finset.filter_congr
      intro v _
      have hiff : (∃ d ∈ T i, A.at' d = v) ↔ v ∈ S0 := by
        constructor
        · rintro ⟨d, hd, rfl⟩
          rw [hTdef i] at hd
          exact (Finset.mem_filter.1 hd).2.1
        · intro hv
          obtain ⟨d, hdv, hdi⟩ := A.exists_dart val hF v i
          refine ⟨d, ?_, hdv⟩
          rw [hTdef i]
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hdv]; exact hv, hdi⟩
      rw [hiff]
    unfold DG.parF
    rw [hf]
  have claim3 : ((Finset.univ.filter fun v => (0 : Fin 3) ∈ det0 v ∧ v ∈ S0).card +
      (Finset.univ.filter fun v => (1 : Fin 3) ∈ det0 v ∧ v ∈ S0).card +
      (Finset.univ.filter fun v => (2 : Fin 3) ∈ det0 v ∧ v ∈ S0).card) % 2 = 0 := by
    have key : ∀ X : Finset (Fin 3), (X.card = 0 ∨ X.card = 2) →
        ((if (0 : Fin 3) ∈ X then 1 else 0) + (if (1 : Fin 3) ∈ X then 1 else 0) +
          (if (2 : Fin 3) ∈ X then 1 else 0) : ℕ) % 2 = 0 := by
      decide
    simp only [Finset.card_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_nat_mod,
      Finset.sum_eq_zero, Nat.zero_mod]
    intro v _
    by_cases hv : v ∈ S0
    · simp only [hv, and_true]
      apply key
      rcases hG.card v with h0 | h2
      · left
        rw [h0]
        simp
      · right
        exact h2
    · simp [hv]
  have hodd : ∀ i, (if A.OddAt val τ det0 i w then 1 else 0) = p i % 2 := by
    intro i
    by_cases hO : A.OddAt val τ det0 i w
    · simp only [hO, ↓reduceIte, hp i]
      have h1 := hO (e i) (he i).1 (he i).2
      rw [Nat.not_even_iff] at h1
      omega
    · simp only [hO, ↓reduceIte, hp i]
      unfold DG.OddAt at hO
      push Not at hO
      obtain ⟨d, hdw, hdi, hde⟩ := hO
      have heq := A.clo_eq_of_at val τ hF h (he i).2 hdi ((he i).1.trans hdw.symm)
      rw [heq] at hde
      have h1 := Nat.even_iff.1 hde
      omega
  rw [Finset.card_filter, Fin.sum_univ_three, hodd 0, hodd 1, hodd 2]
  have h0 := hpar 0
  have h1 := hpar 1
  have h2 := hpar 2
  have c0 := claim1 0
  have c1 := claim1 1
  have c2 := claim1 2
  have t0 := hTeven 0
  have t1 := hTeven 1
  have t2 := hTeven 2
  have ho := hO_even
  omega

open Classical in
/-- The detours at the root `w` of the order: a set `X` of types of detours at `w` with the right
parities; a type of an earlier edge at `w` can be chosen only if `w` is first for that type. -/
theorem DG.exists_X (hF : A.Flow val) (h : A.Tours val τ) {ord : V → ℕ} (hord : A.IsOrder ord)
    {Q' : Finset V} {w : V} {det0 : V → Finset (Fin 3)} (hG : A.GoodQ val τ ord Q' det0)
    (hup : ∀ x, ord w < ord x → x ∈ Q') :
    ∃ X : Finset (Fin 3), (X = ∅ ∨ X.card = 2) ∧
      (∀ i, A.FirstAt val τ ord i w → (i ∈ X ↔ A.OddAt val τ det0 i w)) ∧
      (∀ j ∈ X, ∀ d, A.at' d = w → val d = j → ord (A.at' (A.inv d)) < ord w →
        A.FirstAt val τ ord j w) := by
  by_cases hroot : ∀ d, A.at' d = w → ¬ ord (A.at' (A.inv d)) < ord w
  · refine ⟨Finset.univ.filter fun i => A.OddAt val τ det0 i w, ?_, ?_, ?_⟩
    · by_cases h0 : (Finset.univ.filter fun i => A.OddAt val τ det0 i w).card = 0
      · exact Or.inl (Finset.card_eq_zero.1 h0)
      · right
        have hcard := A.root_odd_card val τ hF h hord hG hup hroot
        have hle := Finset.card_le_univ (Finset.univ.filter fun i => A.OddAt val τ det0 i w)
        rw [Fintype.card_fin] at hle
        omega
    · intro i _
      simp
    · intro j _ d hdw _ hlt
      exact absurd hlt (hroot d hdw)
  · push Not at hroot
    obtain ⟨d0, hd0w, hd0lt⟩ := hroot
    have N1 : ∀ d, A.at' d = w → ord (A.at' (A.inv d)) < ord w → ∀ i,
        A.FirstAt val τ ord i w → i = val d := by
      intro d hdw hdlt i hi
      by_contra hne
      have hdi : val d ≠ i := fun e => hne e.symm
      have hmem : A.inv d ∈ A.clo val τ i d := A.clo_inv val τ (A.mem_clo_self val τ i d)
      exact absurd (hi d hdw hdi _ hmem) (not_le.2 hdlt)
    obtain ⟨Sw, hSw⟩ : ∃ Sw : Finset (Fin 3), Sw = Finset.univ.filter fun i =>
        A.FirstAt val τ ord i w ∧ A.OddAt val τ det0 i w := ⟨_, rfl⟩
    have hmemSw : ∀ i, i ∈ Sw ↔ A.FirstAt val τ ord i w ∧ A.OddAt val τ det0 i w := by
      intro i
      rw [hSw]
      simp
    have hSsub : ∀ i ∈ Sw, i = val d0 := fun i hi =>
      N1 d0 hd0w hd0lt i ((hmemSw i).1 hi).1
    by_cases hSe : Sw = ∅
    · refine ⟨∅, Or.inl rfl, ?_, by simp⟩
      intro i hi
      constructor
      · intro h0
        simp at h0
      · intro hO
        have hm : i ∈ Sw := (hmemSw i).2 ⟨hi, hO⟩
        rw [hSe] at hm
        simp at hm
    · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 hSe
      have hc1 : Sw.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb =>
        (hSsub a ha).trans (hSsub b hb).symm
      have hcpos : 0 < Sw.card := Finset.card_pos.2 ⟨j, hj⟩
      have hcard1 : Sw.card = 1 := by omega
      have hex : ∃ j', j' ∉ Sw := by
        by_contra hall
        push Not at hall
        have huniv : Sw = Finset.univ := Finset.eq_univ_of_forall hall
        rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard1
        omega
      obtain ⟨j', hj'⟩ := hex
      have hjfirst : A.FirstAt val τ ord j w := ((hmemSw j).1 hj).1
      refine ⟨insert j' Sw, Or.inr ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hj', hcard1]
      · intro i hi
        have hij : i ≠ j' := by
          intro hij
          have e1 := N1 d0 hd0w hd0lt j' (by rw [← hij]; exact hi)
          have e2 := N1 d0 hd0w hd0lt j hjfirst
          exact hj' (by rw [e1.trans e2.symm]; exact hj)
        rw [Finset.mem_insert]
        constructor
        · rintro (h1 | h1)
          · exact absurd h1 hij
          · exact ((hmemSw i).1 h1).2
        · intro hO
          exact Or.inr ((hmemSw i).2 ⟨hi, hO⟩)
      · intro j'' hj'' d hdw hdval hdlt
        rw [Finset.mem_insert] at hj''
        rcases hj'' with h1 | h1
        · exfalso
          have e := N1 d hdw hdlt j hjfirst
          apply hj'
          rw [← h1, ← hdval, ← e]
          exact hj
        · exact ((hmemSw j'').1 h1).1

/-- Adding the vertex `w`, which precedes all processed vertices, to the processed set. -/
theorem DG.good_step (hF : A.Flow val) (h : A.Tours val τ) {ord : V → ℕ} (hord : A.IsOrder ord)
    {Q' : Finset V} {w : V} {det0 : V → Finset (Fin 3)} (hG : A.GoodQ val τ ord Q' det0)
    (hwQ : w ∉ Q') (hlo : ∀ x ∈ Q', ord w < ord x) (hup : ∀ x, ord w < ord x → x ∈ Q') :
    ∃ det : V → Finset (Fin 3), A.GoodQ val τ ord (insert w Q') det := by
  obtain ⟨X, hX1, hX2, hX3⟩ := A.exists_X val τ hF h hord hG hup
  have hw0 : det0 w = ∅ := hG.supp w hwQ
  have hw0' : ∀ i, i ∉ det0 w := fun i => by
    rw [hw0]
    simp
  have hupd : ∀ v, v ≠ w → Function.update det0 w X v = det0 v := fun v hv =>
    Function.update_of_ne hv _ _
  refine ⟨Function.update det0 w X, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro v hv
    simp only [Finset.mem_insert, not_or] at hv
    rw [hupd v hv.1]
    exact hG.supp v hv.2
  · intro v
    by_cases hvw : v = w
    · subst hvw
      rw [Function.update_self]
      exact hX1
    · rw [hupd v hvw]
      exact hG.card v
  · intro d hd hlt
    by_cases hdw : A.at' d = w
    · rw [hdw, Function.update_self] at hd
      rw [hdw] at hlt
      obtain ⟨d', hd'w, hd'v⟩ := A.exists_dart val hF w (val d)
      have hfirst := hX3 (val d) hd d hdw rfl hlt
      refine ⟨A.clo val τ (val d) d', A.clo_tc val τ hF h hd'v,
        ⟨d', A.mem_clo_self val τ _ d', ?_⟩, ?_⟩
      · rw [hdw]
        exact hd'w
      · intro x hx
        rw [hdw]
        exact hfirst d' hd'w hd'v x hx
    · simp only [Function.update_apply, hdw, ↓reduceIte] at hd
      exact hG.first d hd hlt
  · intro i d hvd hdQ hfst
    by_cases hdw : A.at' d = w
    · have hwS : ∃ d' ∈ A.clo val τ i d, A.at' d' = w := ⟨d, A.mem_clo_self val τ i d, hdw⟩
      rw [A.parF_update (hw0' i) hwS]
      have hFA : A.FirstAt val τ ord i w := A.firstAt_of_fst val τ hF h hdw hvd hfst
      by_cases hiX : i ∈ X
      · have hO : A.OddAt val τ det0 i w := (hX2 i hFA).1 hiX
        simp only [hiX, ↓reduceIte]
        exact Nat.even_add_one.2 (hO d hdw hvd)
      · have hnO : ¬ A.OddAt val τ det0 i w := fun hO => hiX ((hX2 i hFA).2 hO)
        simp only [hiX, ↓reduceIte, add_zero]
        unfold DG.OddAt at hnO
        push Not at hnO
        obtain ⟨d', hd'w, hd'i, hd'e⟩ := hnO
        have heq := A.clo_eq_of_at val τ hF h hvd hd'i (hdw.trans hd'w.symm)
        rw [heq] at hd'e
        exact hd'e
    · have hdQ' : A.at' d ∈ Q' := by
        rcases Finset.mem_insert.1 hdQ with h1 | h1
        · exact absurd h1 hdw
        · exact h1
      have hcongr : ∀ v, (∃ x ∈ A.clo val τ i d, A.at' x = v) →
          Function.update det0 w X v = det0 v := by
        rintro v ⟨x, hx, rfl⟩
        apply Function.update_of_ne
        intro hxw
        have h1 := hfst x hx
        rw [hxw] at h1
        have h2 := hlo _ hdQ'
        omega
      rw [A.parF_congr hcongr]
      exact hG.par i d hvd hdQ' hfst

/-- The partial corrections exist for every upper set of processed vertices. -/
theorem DG.exists_good_all (hF : A.Flow val) (h : A.Tours val τ) {ord : V → ℕ}
    (hord : A.IsOrder ord) :
    ∀ (n : ℕ) (Q : Finset V), Q.card = n → (∀ x ∈ Q, ∀ u, ord x ≤ ord u → u ∈ Q) →
      ∃ det : V → Finset (Fin 3), A.GoodQ val τ ord Q det := by
  intro n
  induction n with
  | zero =>
    intro Q hQ _
    rw [Finset.card_eq_zero] at hQ
    subst hQ
    exact ⟨fun _ => ∅, ⟨fun _ _ => rfl, fun _ => Or.inl rfl,
      fun d hd _ => by simp at hd, fun i d _ hd _ => by simp at hd⟩⟩
  | succ n ih =>
    intro Q hQ hup
    have hne : Q.Nonempty := by
      rw [← Finset.card_pos]
      omega
    obtain ⟨w, hwQ, hmin⟩ := Finset.exists_min_image Q (fun x => ord x) hne
    have hlo : ∀ x ∈ Q.erase w, ord w < ord x := fun x hx =>
      lt_of_le_of_ne (hmin x (Finset.mem_erase.1 hx).2)
        (fun e => (Finset.mem_erase.1 hx).1 (hord.inj e).symm)
    have hQ' : (Q.erase w).card = n := by
      rw [Finset.card_erase_of_mem hwQ]
      omega
    have hup' : ∀ x ∈ Q.erase w, ∀ u, ord x ≤ ord u → u ∈ Q.erase w := by
      intro x hx u hxu
      have hwu : ord w < ord u := lt_of_lt_of_le (hlo x hx) hxu
      exact Finset.mem_erase.2 ⟨fun e => by rw [e] at hwu; exact lt_irrefl _ hwu,
        hup x (Finset.mem_erase.1 hx).2 u hxu⟩
    obtain ⟨det0, hdet0⟩ := ih (Q.erase w) hQ' hup'
    have hup2 : ∀ x, ord w < ord x → x ∈ Q.erase w := fun x hx =>
      Finset.mem_erase.2 ⟨fun e => by rw [e] at hx; exact lt_irrefl _ hx, hup w hwQ x hx.le⟩
    obtain ⟨det, hdet⟩ := A.good_step val τ hF h hord hdet0 (Finset.notMem_erase w Q) hlo hup2
    rw [Finset.insert_erase hwQ] at hdet
    exact ⟨det, hdet⟩

end Tours

/-- The paper's "Correcting parity". -/
theorem exists_correction {val : D → Fin 3} {τ : Fin 3 → D → D} (hF : A.Flow val)
    (h : A.Tours val τ) {ord : V → ℕ} (ho : A.IsOrder ord) :
    ∃ det, A.Correction val τ ord det := by
  obtain ⟨det, hdet⟩ := A.exists_good_all val τ hF h ho _ Finset.univ rfl
    (fun _ _ _ _ => Finset.mem_univ _)
  exact ⟨det, hdet.card, fun i S hS => A.parity_in val τ hF h ord Finset.univ det hdet.par i _ S rfl
    hS (fun _ _ => Finset.mem_univ _), hdet.first⟩

/-! ### Two colours for the tours of each type -/

section Classes

variable (val : D → Fin 3) (τ : Fin 3 → D → D)

/-- `u` is the least vertex of the tours of type `i` through the dart `e`. -/
def DG.MinOf (ord : V → ℕ) (i : Fin 3) (e : D) (u : V) : Prop :=
  (∃ x ∈ A.clo val τ i e, A.at' x = u) ∧ ∀ x ∈ A.clo val τ i e, ord u ≤ ord (A.at' x)

/-- `u` is the first vertex of the tours of type `i` through the vertex `v`. -/
def DG.FirstOf (ord : V → ℕ) (i : Fin 3) (v u : V) : Prop :=
  ∃ e, A.at' e = v ∧ val e ≠ i ∧ A.MinOf val τ ord i e u

omit [Fintype V] [DecidableEq V] in
theorem DG.minOf_of_clo_eq {ord : V → ℕ} {i : Fin 3} {e e' : D} {u : V}
    (hA : A.clo val τ i e = A.clo val τ i e') (hm : A.MinOf val τ ord i e u) :
    A.MinOf val τ ord i e' u := by
  obtain ⟨⟨x, hx, hxu⟩, hmin⟩ := hm
  exact ⟨⟨x, by rw [← hA]; exact hx, hxu⟩, fun y hy => hmin y (by rw [hA]; exact hy)⟩

omit [Fintype V] [DecidableEq V] in
theorem DG.minOf_unique {ord : V → ℕ} (hord : Function.Injective ord) {i : Fin 3} {e e' : D}
    {u u' : V} (hA : A.clo val τ i e = A.clo val τ i e') (hm : A.MinOf val τ ord i e u)
    (hm' : A.MinOf val τ ord i e' u') : u = u' := by
  obtain ⟨⟨x, hx, hxu⟩, hmin⟩ := hm
  obtain ⟨⟨x', hx', hxu'⟩, hmin'⟩ := hm'
  apply hord
  apply le_antisymm
  · rw [← hxu']
    exact hmin x' (by rw [hA]; exact hx')
  · rw [← hxu]
    exact hmin' x (by rw [← hA]; exact hx)

omit [Fintype V] in
theorem DG.firstOf_exists (hF : A.Flow val) (ord : V → ℕ) (i : Fin 3) (v : V) :
    ∃ u, A.FirstOf val τ ord i v u := by
  obtain ⟨e0, he0v, he0i⟩ := A.exists_dart val hF v i
  obtain ⟨x0, hx0, hmin⟩ := Finset.exists_min_image (A.clo val τ i e0)
    (fun x => ord (A.at' x)) ⟨e0, A.mem_clo_self val τ i e0⟩
  exact ⟨A.at' x0, e0, he0v, he0i, ⟨⟨x0, hx0, rfl⟩, fun x hx => hmin x hx⟩⟩

omit [Fintype V] in
theorem DG.firstOf_unique (hF : A.Flow val) (h : A.Tours val τ) {ord : V → ℕ}
    (hord : Function.Injective ord) {i : Fin 3} {v u u' : V}
    (hu : A.FirstOf val τ ord i v u) (hu' : A.FirstOf val τ ord i v u') : u = u' := by
  obtain ⟨e, hev, hei, hm⟩ := hu
  obtain ⟨e', hev', hei', hm'⟩ := hu'
  have hA : A.clo val τ i e = A.clo val τ i e' :=
    (A.clo_eq_of_at val τ hF h hei hei' (hev.trans hev'.symm)).symm
  exact A.minOf_unique val τ hord hA hm hm'

omit [Fintype V] [DecidableEq V] in
theorem DG.firstAt_of_tour (h : A.Tours val τ) {ord : V → ℕ} {i : Fin 3} {S : Finset D}
    {d' : D} {w : V} (hS : A.TourClosed val τ i S) (hd'S : d' ∈ S) (hd'w : A.at' d' = w)
    (hmin : ∀ x ∈ S, ord w ≤ ord (A.at' x)) : A.FirstAt val τ ord i w := by
  intro e hew hei x hx
  have hes : e ∈ S :=
    (h.euler i S hS e d' (hew.trans hd'w.symm) hei (hS.1 d' hd'S)).2 hd'S
  exact hmin x (A.clo_min val τ hS hes hx)

omit [Fintype V] in
theorem DG.firstOf_self (hF : A.Flow val) {ord : V → ℕ} {i : Fin 3} {w : V}
    (hfa : A.FirstAt val τ ord i w) : A.FirstOf val τ ord i w w := by
  obtain ⟨e, hew, hei⟩ := A.exists_dart val hF w i
  exact ⟨e, hew, hei, ⟨⟨e, A.mem_clo_self val τ i e, hew⟩, fun x hx => hfa e hew hei x hx⟩⟩

omit [Fintype V] in
/-- The first vertex of the tours of type `i` does not change along a tour: the darts `d` and
`inv d` lie in one tour of type `i` when `val d ≠ i`. -/
theorem DG.first_const (hF : A.Flow val) (h : A.Tours val τ) {ord : V → ℕ}
    (hinj : Function.Injective ord) {first : Fin 3 → V → V}
    (hfirst : ∀ i v, A.FirstOf val τ ord i v (first i v)) {i : Fin 3} {d : D}
    (hd : val d ≠ i) : first i (A.at' (A.inv d)) = first i (A.at' d) := by
  obtain ⟨e, he1, he2, he3⟩ := hfirst i (A.at' (A.inv d))
  have hinv : val (A.inv d) ≠ i := by
    rw [hF.inv_eq d]
    exact hd
  have h1 : A.clo val τ i (A.inv d) = A.clo val τ i e :=
    A.clo_eq_of_at val τ hF h he2 hinv he1
  have h2 : A.clo val τ i (A.inv d) = A.clo val τ i d :=
    A.clo_eq_of_mem val τ hF h hd (A.clo_inv val τ (A.mem_clo_self val τ i d))
  have hA : A.clo val τ i e = A.clo val τ i d := h1.symm.trans h2
  exact A.firstOf_unique val τ hF h hinj ⟨d, rfl, hd, A.minOf_of_clo_eq val τ hA he3⟩
    (hfirst i (A.at' d))

omit [Fintype V] [DecidableEq V] [Fintype D] in
/-- A colouring of the tours of type `i`, defined by recursion along `ord` on the first vertices. -/
theorem DG.exists_c (ord : V → ℕ) (first : V → V) (hle : ∀ v, ord (first v) ≤ ord v)
    (i : Fin 3) (det : V → Finset (Fin 3)) (z : V → Fin 3 → D) :
    ∃ c : V → ZMod 2, ∀ w, c w = if _hc : (i ∈ det w ∧ ord (A.at' (A.inv (z w i))) < ord w ∧
        i ∈ det (A.at' (A.inv (z w i))) ∧ z (A.at' (A.inv (z w i))) i = A.inv (z w i)) then
        c (first (A.at' (A.inv (z w i)))) + 1 else 0 := by
  let F : (w : V) → ((y : V) → InvImage (· < ·) ord y w → ZMod 2) → ZMod 2 := fun w rec =>
    if hc : (i ∈ det w ∧ ord (A.at' (A.inv (z w i))) < ord w ∧
        i ∈ det (A.at' (A.inv (z w i))) ∧ z (A.at' (A.inv (z w i))) i = A.inv (z w i)) then
      rec (first (A.at' (A.inv (z w i)))) (lt_of_le_of_lt (hle _) hc.2.1) + 1
    else 0
  refine ⟨WellFounded.fix (C := fun _ => ZMod 2) (InvImage.wf ord wellFounded_lt) F, fun w => ?_⟩
  exact WellFounded.fix_eq _ F w

end Classes

/-- The paper's "Simplicity and colouring of the tours". -/
theorem exists_tourClasses {val : D → Fin 3} {τ : Fin 3 → D → D} (hF : A.Flow val)
    (h : A.Tours val τ) {ord : V → ℕ} (ho : A.IsOrder ord) {det : V → Finset (Fin 3)}
    (hc : A.Correction val τ ord det) {z : V → Fin 3 → D}
    (hz : ∀ v, ∀ i ∈ det v, A.at' (z v i) = v ∧ val (z v i) = i) :
    ∃ κ, A.TourClasses val det z κ := by
  have hinj : Function.Injective ord := ho.inj
  have hex : ∀ i v, ∃ u, A.FirstOf val τ ord i v u := fun i v =>
    A.firstOf_exists val τ hF ord i v
  choose first hfirst using hex
  have hle : ∀ i v, ord (first i v) ≤ ord v := by
    intro i v
    obtain ⟨e, hev, _, hm⟩ := hfirst i v
    have := hm.2 e (A.mem_clo_self val τ i e)
    rwa [hev] at this
  have hcs : ∀ i, ∃ c : V → ZMod 2, ∀ w, c w = if hc' : (i ∈ det w ∧
      ord (A.at' (A.inv (z w i))) < ord w ∧ i ∈ det (A.at' (A.inv (z w i))) ∧
      z (A.at' (A.inv (z w i))) i = A.inv (z w i)) then
      c (first i (A.at' (A.inv (z w i)))) + 1 else 0 :=
    fun i => A.exists_c ord (first i) (hle i) i det z
  choose c hcEq using hcs
  refine ⟨fun i v => c i (first i v), fun i d hd => ?_, fun i v w hv hw hzz => ?_⟩
  · show c i (first i (A.at' (A.inv d))) = c i (first i (A.at' d))
    rw [A.first_const val τ hF h hinj hfirst hd]
  · show c i (first i v) ≠ c i (first i w)
    have key : ∀ v w, ord v < ord w → i ∈ det v → i ∈ det w → z w i = A.inv (z v i) →
        c i (first i v) ≠ c i (first i w) := by
      intro v w hlt hv hw hzz
      obtain ⟨hzwat, hzwval⟩ := hz w i hw
      have hzv : z v i = A.inv (z w i) := by
        rw [hzz, A.inv_inv]
      have hu : A.at' (A.inv (z w i)) = v := by
        rw [← hzv]
        exact (hz v i hv).1
      have hcorr := hc.first (z w i) (by rw [hzwat, hzwval]; exact hw)
        (by rw [hu, hzwat]; exact hlt)
      obtain ⟨S, hS, ⟨d', hd'S, hd'w⟩, hmin⟩ := hcorr
      have hS' : A.TourClosed val τ i S := by
        rw [← hzwval]
        exact hS
      have hmin' : ∀ x ∈ S, ord w ≤ ord (A.at' x) := fun x hx => by
        have := hmin x hx
        rwa [hzwat] at this
      have hFA : A.FirstAt val τ ord i w :=
        A.firstAt_of_tour val τ h hS' hd'S (hd'w.trans hzwat) hmin'
      have hfw : first i w = w :=
        A.firstOf_unique val τ hF h hinj (hfirst i w) (A.firstOf_self val τ hF hFA)
      have hCond : (i ∈ det w ∧ ord (A.at' (A.inv (z w i))) < ord w ∧
          i ∈ det (A.at' (A.inv (z w i))) ∧ z (A.at' (A.inv (z w i))) i = A.inv (z w i)) :=
        ⟨hw, by rw [hu]; exact hlt, by rw [hu]; exact hv, by rw [hu]; exact hzv⟩
      have hcw := hcEq i w
      rw [dite_eq_left_of_eq_true (eq_true hCond), hu] at hcw
      rw [hfw, hcw]
      generalize c i (first i v) = x
      revert x
      decide
    rcases lt_trichotomy (ord v) (ord w) with hlt | heq | hgt
    · exact key v w hlt hv hw hzz
    · have hvw : v = w := hinj heq
      rw [hvw] at hzz
      exact absurd (congrArg A.at' hzz.symm) (A.at_inv_ne (z w i))
    · exact fun e => key w v hgt hw hv (by rw [hzz, A.inv_inv]) e.symm


end MECD.RLine
