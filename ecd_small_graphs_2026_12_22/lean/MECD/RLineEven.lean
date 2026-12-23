module

public import MECD.RLineTours
public import MECD.RLineCycles
public import MECD.CubicLineDuality

@[expose] public section

/-! Graphs with even degrees (paper `lem:euler-line` and the case `r ≡ 0, 1, 2 (mod 4)`). -/

namespace MECD.RLine

variable {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] (A : DG V D)

/-- The index of a dart in a fixed enumeration of the darts. -/
private noncomputable def dartIdx (d : D) : ℕ := (Fintype.equivFin D d : ℕ)

omit [DecidableEq D] in
private theorem dartIdx_inj {d e : D} (h : dartIdx d = dartIdx e) : d = e :=
  (Fintype.equivFin D).injective (Fin.ext h)

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- The inverse of a dart is determined by the dart. -/
private theorem inv_eq_iff' (x d : D) : A.inv x = d ↔ x = A.inv d :=
  ⟨fun h => by rw [← h, A.inv_inv], fun h => by rw [h, A.inv_inv]⟩

omit [Fintype V] in
/-- If every component has an even number of edges, the transitions form cycles of one colour. -/
theorem Euler.exists_isPartial {τ : D → D} (h : A.Euler τ)
    (heven : ∀ S : Finset V, (∀ d, A.at' d ∈ S ↔ A.at' (A.inv d) ∈ S) →
      4 ∣ (Finset.univ.filter fun d => A.at' d ∈ S).card) :
    ∃ f, A.IsPartial (fun q => ∃ d, q = s(d, τ d)) 1 f := by
  classical
  have hne' : ∀ d, dartIdx d ≠ dartIdx (A.inv d) := fun d e =>
    A.at_inv_ne d (congrArg A.at' (dartIdx_inj e).symm)
  -- the representatives of the lines `{d, inv d}`
  let I := {d : D // dartIdx d < dartIdx (A.inv d)}
  let u : I → Sym2 D := fun i => s(i.1, τ i.1)
  let w : I → Sym2 D := fun i => s(A.inv i.1, τ (A.inv i.1))
  have hinvI : ∀ i j : I, i.1 ≠ A.inv j.1 := by
    intro i j hij
    have h1 := i.2
    rw [hij, A.inv_inv] at h1
    have h2 := j.2
    omega
  have hsolv : ∀ S : Finset I, (∀ x, Even ((S.filter fun i => u i = x).card +
      (S.filter fun i => w i = x).card)) → ∑ i ∈ S, (1 : ZMod 2) = 0 := by
    intro S hS
    -- the darts of the lines in `S`
    let T : Finset D := S.image (fun i => i.1) ∪ S.image (fun i => A.inv i.1)
    have hmemT : ∀ d, d ∈ T ↔ (∃ i ∈ S, i.1 = d) ∨ (∃ i ∈ S, A.inv i.1 = d) := by
      intro d
      simp only [T, Finset.mem_union, Finset.mem_image]
    have hTinv : ∀ d, d ∈ T ↔ A.inv d ∈ T := by
      intro d
      rw [hmemT, hmemT]
      simp only [inv_eq_iff' A, A.inv_inv]
      exact or_comm
    -- a line of `T` whose partner dart `τ e` is not in `T` gives a single line of `S` through
    -- the pair `{e, τ e}`, an odd count
    have hTτ : ∀ e, e ∈ T → τ e ∉ T → False := by
      intro e he hne
      have hat : ∀ z, z ∈ s(e, τ e) → A.at' z = A.at' e := by
        intro z hz
        rcases Sym2.mem_iff.1 hz with rfl | rfl
        · rfl
        · exact h.at_eq e
      have hA : ∀ i ∈ S, (u i = s(e, τ e) ∨ w i = s(e, τ e)) → i.1 = e ∨ i.1 = A.inv e := by
        intro i hi hx
        rcases hx with hx | hx
        · have hm : i.1 ∈ s(e, τ e) := by rw [← hx]; exact Sym2.mem_mk_left _ _
          rcases Sym2.mem_iff.1 hm with h1 | h1
          · exact Or.inl h1
          · exact absurd ((hmemT (τ e)).2 (Or.inl ⟨i, hi, h1⟩)) hne
        · have hm : A.inv i.1 ∈ s(e, τ e) := by rw [← hx]; exact Sym2.mem_mk_left _ _
          rcases Sym2.mem_iff.1 hm with h1 | h1
          · exact Or.inr ((inv_eq_iff' A _ _).1 h1)
          · exact absurd ((hmemT (τ e)).2 (Or.inr ⟨i, hi, h1⟩)) hne
      obtain ⟨i0, hi0S, hi0⟩ : ∃ i0 ∈ S, i0.1 = e ∨ i0.1 = A.inv e := by
        rcases (hmemT e).1 he with ⟨i, hi, h1⟩ | ⟨i, hi, h1⟩
        · exact ⟨i, hi, Or.inl h1⟩
        · exact ⟨i, hi, Or.inr ((inv_eq_iff' A _ _).1 h1)⟩
      have hF : S.filter (fun i => u i = s(e, τ e) ∨ w i = s(e, τ e)) = {i0} := by
        rw [Finset.eq_singleton_iff_unique_mem]
        constructor
        · rw [Finset.mem_filter]
          refine ⟨hi0S, ?_⟩
          rcases hi0 with h1 | h1
          · left
            show s(i0.1, τ i0.1) = s(e, τ e)
            rw [h1]
          · right
            show s(A.inv i0.1, τ (A.inv i0.1)) = s(e, τ e)
            rw [h1, A.inv_inv]
        · intro i hi
          rw [Finset.mem_filter] at hi
          rcases hA i hi.1 hi.2 with h1 | h1 <;> rcases hi0 with h2 | h2
          · exact Subtype.ext (h1.trans h2.symm)
          · exact absurd (h2.trans (congrArg A.inv h1.symm)) (hinvI i0 i)
          · exact absurd (h1.trans (congrArg A.inv h2.symm)) (hinvI i i0)
          · exact Subtype.ext (h1.trans h2.symm)
      have hdisj : Disjoint (S.filter fun i => u i = s(e, τ e))
          (S.filter fun i => w i = s(e, τ e)) := by
        rw [Finset.disjoint_filter]
        intro i _ hu hw
        have h1 : A.inv i.1 ∈ s(e, τ e) := by rw [← hw]; exact Sym2.mem_mk_left _ _
        have h2 : i.1 ∈ s(e, τ e) := by rw [← hu]; exact Sym2.mem_mk_left _ _
        exact A.at_inv_ne i.1 ((hat _ h1).trans (hat _ h2).symm)
      have hcard : (S.filter fun i => u i = s(e, τ e)).card +
          (S.filter fun i => w i = s(e, τ e)).card = 1 := by
        rw [← Finset.card_union_of_disjoint hdisj, ← Finset.filter_or, hF, Finset.card_singleton]
      have hodd := hS s(e, τ e)
      rw [hcard] at hodd
      exact Nat.not_even_one hodd
    have hTτ' : ∀ d, d ∈ T ↔ τ d ∈ T := by
      intro d
      constructor
      · intro hd
        by_contra hn
        exact hTτ d hd hn
      · intro hd
        by_contra hn
        exact hTτ (τ d) hd (by rw [h.invol]; exact hn)
    -- Euler: the darts of `T` are the darts at a set of vertices, and `heven` applies
    have hmemimg : ∀ d, A.at' d ∈ T.image A.at' ↔ d ∈ T := by
      intro d
      constructor
      · intro hm
        obtain ⟨e', he', hee⟩ := Finset.mem_image.1 hm
        exact (h.euler T hTinv hTτ' e' d hee).1 he'
      · intro hd
        exact Finset.mem_image_of_mem _ hd
    have hS4 : ∀ d, A.at' d ∈ T.image A.at' ↔ A.at' (A.inv d) ∈ T.image A.at' := by
      intro d
      rw [hmemimg, hmemimg]
      exact hTinv d
    have h4 := heven (T.image A.at') hS4
    have hfilt : (Finset.univ.filter fun d => A.at' d ∈ T.image A.at') = T := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hmemimg d
    rw [hfilt] at h4
    have hTcard : T.card = S.card + S.card := by
      have hinj2 : Function.Injective (fun i : I => A.inv i.1) := fun i j hij => by
        apply Subtype.ext
        have := congrArg A.inv hij
        simpa only [A.inv_inv] using this
      rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_image_of_injective _ hinj2]
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hd1
      obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hd2
      exact hinvI i j (hi.trans hj.symm)
    have h2 : 2 ∣ S.card := by omega
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact ZMod.natCast_eq_zero_iff_even.2 (even_iff_two_dvd.2 h2)
  obtain ⟨c, hc⟩ := MECD.CubicLine.exists_solution u w (fun _ => 1) hsolv
  have hc' : ∀ i : I, c s(i.1, τ i.1) + c s(A.inv i.1, τ (A.inv i.1)) = 1 := fun i => hc i
  have hline : ∀ d, c s(d, τ d) + c s(A.inv d, τ (A.inv d)) = 1 := by
    intro d
    rcases Nat.lt_or_ge (dartIdx d) (dartIdx (A.inv d)) with hlt | hge
    · exact hc' ⟨d, hlt⟩
    · have hlt' : dartIdx (A.inv d) < dartIdx (A.inv (A.inv d)) := by
        rw [A.inv_inv]
        have := hne' d
        omega
      have := hc' ⟨A.inv d, hlt'⟩
      simp only [A.inv_inv] at this
      rw [add_comm]
      exact this
  have hbit : ∀ x y : ZMod 2, x + y = 1 → decide (x = 1) ≠ decide (y = 1) := by decide
  -- the edges `s(e, τ e)` through a dart `d` are the two lines of `d`
  have hstar : ∀ d q, A.Star d q → (∃ e, q = s(e, τ e)) →
      q = s(d, τ d) ∨ q = s(A.inv d, τ (A.inv d)) := by
    rintro d q hs ⟨e, rfl⟩
    rcases hs.2 with hd | hd
    · rcases Sym2.mem_iff.1 hd with hde | hde
      · left
        rw [hde]
      · left
        have he : e = τ d := by rw [hde, h.invol]
        rw [he, h.invol, Sym2.eq_swap]
    · rcases Sym2.mem_iff.1 hd with hde | hde
      · right
        rw [hde]
      · right
        have he : e = τ (A.inv d) := by rw [hde, h.invol]
        rw [he, h.invol, Sym2.eq_swap]
  have hvalid : ∀ x, A.Valid s(x, τ x) := by
    intro x
    refine ⟨fun e => h.ne x (Sym2.mk_isDiag_iff.1 e).symm, ?_⟩
    intro a ha b hb
    rcases Sym2.mem_iff.1 ha with rfl | rfl <;> rcases Sym2.mem_iff.1 hb with rfl | rfl <;>
      simp [h.at_eq]
  refine ⟨fun q => (0, decide (c q = 1)), ⟨?_, ?_, ?_⟩⟩
  · intro q _ _
    show 0 < 1
    exact Nat.one_pos
  · intro d q q' hq hq' hP hP' hne _
    show decide (c q = 1) ≠ decide (c q' = 1)
    rcases hstar d q hq hP with rfl | rfl <;> rcases hstar d q' hq' hP' with rfl | rfl
    · exact absurd rfl hne
    · exact hbit _ _ (hline d)
    · exact hbit _ _ (by rw [add_comm]; exact hline d)
    · exact absurd rfl hne
  · intro d q hs hP
    have hne2 : s(A.inv d, τ (A.inv d)) ≠ s(d, τ d) := fun e => by
      rcases Sym2.eq_iff.1 e with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact A.at_inv_ne d (by rw [h1])
      · exact A.at_inv_ne d (by rw [h1, h.at_eq])
    rcases hstar d q hs hP with rfl | rfl
    · exact ⟨s(A.inv d, τ (A.inv d)), ⟨hvalid _, Or.inr (Sym2.mem_mk_left _ _)⟩, ⟨A.inv d, rfl⟩,
        hne2, rfl⟩
    · exact ⟨s(d, τ d), ⟨hvalid _, Or.inl (Sym2.mem_mk_left _ _)⟩, ⟨d, rfl⟩,
        fun e => hne2 e.symm, rfl⟩

/-! ### Squares on the representatives of the transition pairs -/

/-- The representative of the pair `{d, τ d}`: the dart of smaller index. -/
private noncomputable def pairRep (τ : D → D) (d : D) : D :=
  if dartIdx d < dartIdx (τ d) then d else τ d

omit [Fintype V] [DecidableEq V] [DecidableEq D] in
/-- Distinct darts have distinct indices. -/
private theorem dartIdx_ne_of_ne {x y : D} (h : x ≠ y) : dartIdx x ≠ dartIdx y :=
  fun e => h (dartIdx_inj e)

omit [Fintype V] [DecidableEq V] [DecidableEq D] in
private theorem pairRep_mem (τ : D → D) (d : D) : pairRep τ d = d ∨ pairRep τ d = τ d := by
  unfold pairRep
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

omit [Fintype V] [DecidableEq V] [DecidableEq D] in
private theorem pairRep_of_lt {τ : D → D} {d : D} (hd : dartIdx d < dartIdx (τ d)) :
    pairRep τ d = d := by
  unfold pairRep
  simp [hd]

omit [Fintype V] [DecidableEq V] [DecidableEq D] in
private theorem pairRep_cases {τ : D → D} (h : A.Euler τ) (x : D) :
    x = pairRep τ x ∨ x = τ (pairRep τ x) := by
  rcases pairRep_mem τ x with e | e
  · exact Or.inl e.symm
  · exact Or.inr (by rw [e, h.invol])

omit [Fintype V] [DecidableEq V] [DecidableEq D] in
private theorem pairRep_at {τ : D → D} (h : A.Euler τ) (d : D) :
    A.at' (pairRep τ d) = A.at' d := by
  rcases pairRep_mem τ d with e | e
  · rw [e]
  · rw [e, h.at_eq]

omit [Fintype V] [DecidableEq V] [DecidableEq D] in
private theorem pairRep_lt {τ : D → D} (h : A.Euler τ) (d : D) :
    dartIdx (pairRep τ d) < dartIdx (τ (pairRep τ d)) := by
  by_cases hd : dartIdx d < dartIdx (τ d)
  · rw [pairRep_of_lt hd]
    exact hd
  · have e : pairRep τ d = τ d := by
      unfold pairRep
      simp [hd]
    have hne : dartIdx d ≠ dartIdx (τ d) := dartIdx_ne_of_ne (h.ne d).symm
    rw [e, h.invol]
    omega

omit [Fintype V] [DecidableEq V] [DecidableEq D] in
private theorem pairRep_tau {τ : D → D} (h : A.Euler τ) (d : D) :
    pairRep τ (τ d) = pairRep τ d := by
  have hne : dartIdx d ≠ dartIdx (τ d) := dartIdx_ne_of_ne (h.ne d).symm
  by_cases hd : dartIdx d < dartIdx (τ d)
  · rw [pairRep_of_lt hd]
    have hn : ¬ dartIdx (τ d) < dartIdx (τ (τ d)) := by
      rw [h.invol]
      omega
    unfold pairRep
    simp [hn]
    exact h.invol d
  · have e : pairRep τ d = τ d := by
      unfold pairRep
      simp [hd]
    rw [e]
    have hp : dartIdx (τ d) < dartIdx (τ (τ d)) := by
      rw [h.invol]
      omega
    unfold pairRep
    simp [hp]

omit [Fintype V] [DecidableEq V] [DecidableEq D] in
private theorem eq_or_of_pairRep_eq {τ : D → D} (h : A.Euler τ) {d e : D}
    (hde : pairRep τ d = pairRep τ e) : e = d ∨ e = τ d := by
  rcases pairRep_mem τ d with h1 | h1 <;> rcases pairRep_mem τ e with h2 | h2
  · exact Or.inl (h1.symm.trans (hde.trans h2)).symm
  · right
    have hd : d = τ e := h1.symm.trans (hde.trans h2)
    rw [hd, h.invol]
  · exact Or.inr (h1.symm.trans (hde.trans h2)).symm
  · left
    have hd : τ d = τ e := h1.symm.trans (hde.trans h2)
    have hd' := congrArg τ hd
    rw [h.invol, h.invol] at hd'
    exact hd'.symm

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
private theorem exists_pair_iff {τ : D → D} (h : A.Euler τ) (x y : D) :
    (∃ d, s(x, y) = s(d, τ d)) ↔ y = τ x := by
  constructor
  · rintro ⟨d, hd⟩
    rcases Sym2.eq_iff.1 hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2, h1]
    · rw [h2, h1, h.invol]
  · intro hy
    exact ⟨x, by rw [hy]⟩

/-- The square `[a, b, τ a, τ b]` of a pair of darts. -/
private def sqList (τ : D → D) (p : D × D) : List D := [p.1, p.2, τ p.1, τ p.2]

/-- The representatives of the transition pairs at `v`. -/
private noncomputable def repsAt (v : V) (τ : D → D) : Finset D :=
  Finset.univ.filter fun d => A.at' d = v ∧ dartIdx d < dartIdx (τ d)

/-- Ordered pairs of representatives at `v`, in index order. -/
private noncomputable def pairsAt (τ : D → D) (v : V) : Finset (D × D) :=
  ((repsAt A v τ) ×ˢ (repsAt A v τ)).filter fun p => dartIdx p.1 < dartIdx p.2

/-- The squares at `v`: one for every pair of transition pairs at `v`. -/
private noncomputable def sqAt (τ : D → D) (v : V) : List (List D) :=
  (pairsAt A τ v).toList.map (sqList τ)

omit [Fintype V] [DecidableEq D] in
private theorem mem_pairsAt {τ : D → D} {v : V} {p : D × D} :
    p ∈ pairsAt A τ v ↔ (A.at' p.1 = v ∧ dartIdx p.1 < dartIdx (τ p.1)) ∧
      (A.at' p.2 = v ∧ dartIdx p.2 < dartIdx (τ p.2)) ∧ dartIdx p.1 < dartIdx p.2 := by
  simp [pairsAt, repsAt, and_assoc]

omit [Fintype V] [DecidableEq D] in
private theorem mem_sqAt {τ : D → D} {v : V} {l : List D} :
    l ∈ sqAt A τ v ↔ ∃ p ∈ pairsAt A τ v, sqList τ p = l := by
  simp [sqAt]

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
private theorem mem_cycEdges_sqList (τ : D → D) (p : D × D) (q : Sym2 D) :
    q ∈ cycEdges (sqList τ p) ↔ q = s(p.1, p.2) ∨ q = s(p.2, τ p.1) ∨ q = s(τ p.1, τ p.2) ∨
      q = s(τ p.2, p.1) := by
  simp [cycEdges, sqList]

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- The four edges of a square between the transition pairs of `a` and `b`. -/
private theorem cross_mem (τ : D → D) {a b x y : D} (hx : x = a ∨ x = τ a)
    (hy : y = b ∨ y = τ b) : s(x, y) ∈ cycEdges (sqList τ (a, b)) := by
  rw [mem_cycEdges_sqList]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · left
    rfl
  · right; right; right
    exact Sym2.eq_swap
  · right; left
    exact Sym2.eq_swap
  · right; right; left
    rfl

omit [Fintype V] [DecidableEq V] [DecidableEq D] in
/-- The edges of a square map to the pair of its representatives. -/
private theorem map_of_mem_cycEdges {τ : D → D} (h : A.Euler τ) {p : D × D}
    (hp : dartIdx p.1 < dartIdx (τ p.1)) (hp' : dartIdx p.2 < dartIdx (τ p.2))
    {q : Sym2 D} (hq : q ∈ cycEdges (sqList τ p)) :
    Sym2.map (pairRep τ) q = s(p.1, p.2) := by
  rcases (mem_cycEdges_sqList τ p q).1 hq with rfl | rfl | rfl | rfl
  · rw [Sym2.map_mk, pairRep_of_lt hp, pairRep_of_lt hp']
  · rw [Sym2.map_mk, pairRep_of_lt hp', pairRep_tau A h p.1, pairRep_of_lt hp, Sym2.eq_swap]
  · rw [Sym2.map_mk, pairRep_tau A h p.1, pairRep_tau A h p.2, pairRep_of_lt hp, pairRep_of_lt hp']
  · rw [Sym2.map_mk, pairRep_tau A h p.2, pairRep_of_lt hp, pairRep_of_lt hp', Sym2.eq_swap]

omit [Fintype V] [DecidableEq V] [DecidableEq D] in
/-- The representatives of an edge of a square determine the square. -/
private theorem pair_eq_of_map {τ : D → D} {p p' : D × D}
    (hp : dartIdx p.1 < dartIdx p.2) (hp' : dartIdx p'.1 < dartIdx p'.2) {q : Sym2 D}
    (hq : Sym2.map (pairRep τ) q = s(p.1, p.2)) (hq' : Sym2.map (pairRep τ) q = s(p'.1, p'.2)) :
    p = p' := by
  have he := hq.symm.trans hq'
  rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · rw [h1, h2] at hp
    omega

omit [Fintype V] [DecidableEq V] [Fintype D] in
/-- A sum of multisets along a list is nodup when the summands are nodup and pairwise disjoint. -/
private theorem nodup_list_sum {ι X : Type*} : ∀ (L : List ι) (f : ι → Multiset (Sym2 X)),
    L.Nodup → (∀ i ∈ L, (f i).Nodup) → (∀ i ∈ L, ∀ j ∈ L, i ≠ j → Disjoint (f i) (f j)) →
    ((L.map f).sum).Nodup
  | [], _, _, _, _ => by simp
  | a :: L, f, hL, hnd, hd => by
    rw [List.map_cons, List.sum_cons, Multiset.nodup_add]
    have haL : a ∉ L := (List.nodup_cons.1 hL).1
    refine ⟨hnd a (by simp), nodup_list_sum L f (List.nodup_cons.1 hL).2
      (fun i hi => hnd i (by simp [hi])) (fun i hi j hj hij => hd i (by simp [hi]) j (by simp [hj])
        hij), ?_⟩
    rw [Multiset.disjoint_list_sum_right]
    intro b hb
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb
    exact hd a (by simp) j (by simp [hj]) (fun e => haL (by rw [e]; exact hj))

omit [Fintype V] in
private theorem mem_allCycEdges_sqAt (τ : D → D) (v : V) (q : Sym2 D) :
    q ∈ allCycEdges (sqAt A τ v) ↔ ∃ p ∈ pairsAt A τ v, q ∈ cycEdges (sqList τ p) := by
  rw [mem_allCycEdges_iff]
  simp [sqAt]

omit [Fintype V] [DecidableEq D] in
private theorem allCycEdges_sqAt_eq (τ : D → D) (v : V) :
    allCycEdges (sqAt A τ v) =
      (((pairsAt A τ v).toList).map fun p => cycEdges (sqList τ p)).sum := by
  simp [allCycEdges, sqAt, List.map_map, Function.comp_def]

omit [Fintype V] [DecidableEq D] in
/-- The four darts of a square are distinct. -/
private theorem distinct_of_mem_pairsAt {τ : D → D} (h : A.Euler τ) {v : V} {p : D × D}
    (hp : p ∈ pairsAt A τ v) :
    p.1 ≠ p.2 ∧ p.2 ≠ τ p.1 ∧ p.1 ≠ τ p.1 ∧ p.1 ≠ τ p.2 ∧ p.2 ≠ τ p.2 ∧ τ p.1 ≠ τ p.2 := by
  rw [mem_pairsAt] at hp
  obtain ⟨-, ⟨-, hp2'⟩, hlt⟩ := hp
  have n1 : p.1 ≠ p.2 := fun e => by
    rw [e] at hlt
    omega
  have n2 : p.2 ≠ τ p.1 := fun e => by
    have h' : τ p.2 = p.1 := by rw [e, h.invol]
    rw [h'] at hp2'
    omega
  have n3 : p.1 ≠ τ p.1 := (h.ne p.1).symm
  have n4 : p.1 ≠ τ p.2 := fun e => n2 (by rw [e, h.invol])
  have n5 : p.2 ≠ τ p.2 := (h.ne p.2).symm
  have n6 : τ p.1 ≠ τ p.2 := fun e => n1 (by
    have h' := congrArg τ e
    rwa [h.invol, h.invol] at h')
  exact ⟨n1, n2, n3, n4, n5, n6⟩

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- Four pairwise distinct darts are distinct as list entries. -/
private theorem four_darts_nodup {a b c d : D} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : [a, b, c, d].Nodup := by
  simp [hab, hac, had, hbc, hbd, hcd]

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- Four pairwise distinct darts give four distinct edges `ab, bc, cd, da`. -/
private theorem four_edges_nodup {a b c d : D} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    [s(a, b), s(b, c), s(c, d), s(d, a)].Nodup := by
  simp [hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm]

omit [Fintype V] [DecidableEq D] in
/-- The six distinct darts give four distinct edges. -/
private theorem cycEdges_sq_nodup {τ : D → D} (h : A.Euler τ) {v : V} {p : D × D}
    (hp : p ∈ pairsAt A τ v) : (cycEdges (sqList τ p)).Nodup := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := distinct_of_mem_pairsAt A h hp
  have e : cycEdges (sqList τ p) =
      ((([s(p.1, p.2), s(p.2, τ p.1), s(τ p.1, τ p.2), s(τ p.2, p.1)] : List (Sym2 D)) :
        Multiset (Sym2 D))) := by
    simp [cycEdges, sqList]
  rw [e, Multiset.coe_nodup]
  exact four_edges_nodup n1 n3 n4 n2 n5 n6

omit [Fintype V] [DecidableEq D] in
/-- The darts of a square at `v` lie at `v`. -/
private theorem sqList_at {τ : D → D} (h : A.Euler τ) {v : V} {p : D × D}
    (hp : p ∈ pairsAt A τ v) {x : D} (hx : x ∈ sqList τ p) : A.at' x = v := by
  obtain ⟨⟨h1, -⟩, ⟨h2, -⟩, -⟩ := (mem_pairsAt A).1 hp
  simp only [sqList, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · rw [h.at_eq, h1]
  · rw [h.at_eq, h2]

omit [Fintype V] [DecidableEq D] in
private theorem sqAt_at_eq {τ : D → D} (h : A.Euler τ) (v : V) (l : List D)
    (hl : l ∈ sqAt A τ v) (d : D) (hd : d ∈ l) : A.at' d = v := by
  obtain ⟨p, hp, rfl⟩ := (mem_sqAt A).1 hl
  exact sqList_at A h hp hd

omit [Fintype V] [DecidableEq D] in
private theorem sqAt_nodup {τ : D → D} (h : A.Euler τ) (v : V) (l : List D)
    (hl : l ∈ sqAt A τ v) : l.Nodup ∧ (l.length = 4 ∨ l.length = 6) := by
  obtain ⟨p, hp, rfl⟩ := (mem_sqAt A).1 hl
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := distinct_of_mem_pairsAt A h hp
  refine ⟨?_, Or.inl (by simp [sqList])⟩
  exact four_darts_nodup n1 n3 n4 n2 n5 n6

omit [Fintype V] [DecidableEq D] in
/-- The edges of a square at `v` are valid, lie at `v`, and are not transition edges. -/
private theorem sq_props {τ : D → D} (h : A.Euler τ) {v : V} {p : D × D}
    (hp : p ∈ pairsAt A τ v) {q : Sym2 D} (hq : q ∈ cycEdges (sqList τ p)) :
    A.Valid q ∧ (∀ a ∈ q, A.at' a = v) ∧ ¬ ∃ d, q = s(d, τ d) := by
  have hP := (mem_pairsAt A).1 hp
  obtain ⟨⟨h1, -⟩, ⟨h2, -⟩, -⟩ := hP
  have hnd := distinct_of_mem_pairsAt A h hp
  have hat' : ∀ x, x = p.1 ∨ x = p.2 ∨ x = τ p.1 ∨ x = τ p.2 → A.at' x = v := by
    rintro x (rfl | rfl | rfl | rfl)
    · exact h1
    · exact h2
    · rw [h.at_eq, h1]
    · rw [h.at_eq, h2]
  have hsub : ∀ a ∈ q, a = p.1 ∨ a = p.2 ∨ a = τ p.1 ∨ a = τ p.2 := by
    intro a ha
    rcases (mem_cycEdges_sqList τ p q).1 hq with rfl | rfl | rfl | rfl <;>
      rcases Sym2.mem_iff.1 ha with e | e <;> simp [e]
  have hat : ∀ a ∈ q, A.at' a = v := fun a ha => hat' a (hsub a ha)
  have hcases := (mem_cycEdges_sqList τ p q).1 hq
  refine ⟨⟨?_, fun a ha b hb => (hat a ha).trans (hat b hb).symm⟩, hat, ?_⟩
  · rcases hcases with rfl | rfl | rfl | rfl
    · exact fun e => hnd.1 (Sym2.mk_isDiag_iff.1 e)
    · exact fun e => hnd.2.1 (Sym2.mk_isDiag_iff.1 e)
    · exact fun e => hnd.2.2.2.2.2 (Sym2.mk_isDiag_iff.1 e)
    · exact fun e => hnd.2.1 ((h.invol p.2).symm.trans (congrArg τ (Sym2.mk_isDiag_iff.1 e)))
  · rcases hcases with rfl | rfl | rfl | rfl
    · exact fun ⟨d, hd⟩ => hnd.2.1 ((exists_pair_iff A h _ _).1 ⟨d, hd⟩)
    · exact fun ⟨d, hd⟩ => hnd.2.2.2.2.2 ((exists_pair_iff A h _ _).1 ⟨d, hd⟩)
    · exact fun ⟨d, hd⟩ =>
        hnd.2.2.2.1 (((exists_pair_iff A h _ _).1 ⟨d, hd⟩).trans (h.invol p.1)).symm
    · exact fun ⟨d, hd⟩ => hnd.1 (((exists_pair_iff A h _ _).1 ⟨d, hd⟩).trans (h.invol p.2))

omit [Fintype V] in
/-- The edges of the squares at `v` are exactly the valid edges at `v` outside the pairs. -/
private theorem sqAt_mem_iff {τ : D → D} (h : A.Euler τ) (v : V) (q : Sym2 D) :
    q ∈ allCycEdges (sqAt A τ v) ↔ A.Valid q ∧ (∀ a ∈ q, A.at' a = v) ∧
      ¬ ∃ d, q = s(d, τ d) := by
  rw [mem_allCycEdges_sqAt]
  constructor
  · rintro ⟨p, hp, hq⟩
    exact sq_props A h hp hq
  · rintro ⟨hV, hat, hnP⟩
    induction q using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := fun e => hV.1 (Sym2.mk_isDiag_iff.2 e)
      have hyx : y ≠ τ x := fun e => hnP ⟨x, by rw [e]⟩
      have hx : A.at' x = v := hat x (Sym2.mem_mk_left _ _)
      have hy : A.at' y = v := hat y (Sym2.mem_mk_right _ _)
      have hne' : pairRep τ x ≠ pairRep τ y := fun e => by
        rcases eq_or_of_pairRep_eq A h e with e' | e'
        · exact hxy e'.symm
        · exact hyx e'
      rcases Nat.lt_or_gt_of_ne (dartIdx_ne_of_ne hne') with hlt | hlt
      · have hp : (pairRep τ x, pairRep τ y) ∈ pairsAt A τ v := by
          rw [mem_pairsAt]
          exact ⟨⟨by rw [pairRep_at A h]; exact hx, pairRep_lt A h x⟩,
            ⟨by rw [pairRep_at A h]; exact hy, pairRep_lt A h y⟩, hlt⟩
        exact ⟨_, hp, cross_mem τ (pairRep_cases A h x) (pairRep_cases A h y)⟩
      · have hp : (pairRep τ y, pairRep τ x) ∈ pairsAt A τ v := by
          rw [mem_pairsAt]
          exact ⟨⟨by rw [pairRep_at A h]; exact hy, pairRep_lt A h y⟩,
            ⟨by rw [pairRep_at A h]; exact hx, pairRep_lt A h x⟩, hlt⟩
        refine ⟨_, hp, ?_⟩
        rw [Sym2.eq_swap]
        exact cross_mem τ (pairRep_cases A h y) (pairRep_cases A h x)

omit [Fintype V] in
/-- The squares at all vertices form local cycles for the edges outside the transition pairs. -/
private theorem sqAt_localCycles {τ : D → D} (h : A.Euler τ) :
    A.LocalCycles (fun q => ∃ d, q = s(d, τ d)) (sqAt A τ) := by
  refine ⟨fun v l hl d hd => sqAt_at_eq A h v l hl d hd, fun v l hl => sqAt_nodup A h v l hl,
    fun v => ?_, fun v q => sqAt_mem_iff A h v q⟩
  rw [allCycEdges_sqAt_eq]
  refine nodup_list_sum _ _ (Finset.nodup_toList _)
    (fun p hp => cycEdges_sq_nodup A h (Finset.mem_toList.1 hp)) ?_
  intro p hp p' hp' hne
  rw [Multiset.disjoint_left]
  intro q hq hq'
  have hP := (mem_pairsAt A).1 (Finset.mem_toList.1 hp)
  have hP' := (mem_pairsAt A).1 (Finset.mem_toList.1 hp')
  exact hne (pair_eq_of_map hP.2.2 hP'.2.2 (map_of_mem_cycEdges A h hP.1.2 hP.2.1.2 hq)
    (map_of_mem_cycEdges A h hP'.1.2 hP'.2.1.2 hq'))

omit [Fintype V] in
/-- The other edges form squares, one for every two pairs of the matching `τ` at a vertex. -/
theorem Euler.exists_squares {τ : D → D} (h : A.Euler τ) :
    ∃ cyc, A.LocalCycles (fun q => ∃ d, q = s(d, τ d)) cyc ∧
      ∀ v, ∀ l ∈ cyc v, ∃ a b, l = [a, b, τ a, τ b] := by
  refine ⟨sqAt A τ, sqAt_localCycles A h, fun v l hl => ?_⟩
  obtain ⟨p, _, rfl⟩ := (mem_sqAt A).1 hl
  exact ⟨p.1, p.2, rfl⟩

/-! ### Counting the squares that meet a given square -/

omit [Fintype D] [DecidableEq D] in
private theorem mem_sqList_iff {τ : D → D} (p : D × D) (x : D) :
    x ∈ sqList τ p ↔ x = p.1 ∨ x = p.2 ∨ x = τ p.1 ∨ x = τ p.2 := by
  simp [sqList]

omit [Fintype V] [DecidableEq D] in
/-- Every dart of a square lies in the pair of its representative. -/
private theorem pairRep_mem_sq {τ : D → D} (h : A.Euler τ) {v : V} {p : D × D}
    (hp : p ∈ pairsAt A τ v) {x : D} (hx : x ∈ sqList τ p) :
    pairRep τ x = p.1 ∨ pairRep τ x = p.2 := by
  obtain ⟨⟨-, h1⟩, ⟨-, h2⟩, -⟩ := (mem_pairsAt A).1 hp
  rw [mem_sqList_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact Or.inl (pairRep_of_lt h1)
  · exact Or.inr (pairRep_of_lt h2)
  · rw [pairRep_tau A h]
    exact Or.inl (pairRep_of_lt h1)
  · rw [pairRep_tau A h]
    exact Or.inr (pairRep_of_lt h2)

omit [Fintype V] [DecidableEq D] in
private theorem mem_repsAt {τ : D → D} {v : V} {y : D} :
    y ∈ repsAt A v τ ↔ A.at' y = v ∧ dartIdx y < dartIdx (τ y) := by
  simp [repsAt]

omit [Fintype V] in
/-- The other dart of a pair is a representative at `v`, and differs from `x` when `x` is the
first dart. -/
private theorem other_facts {τ : D → D} {v : V} {p : D × D} {x : D} (hp : p ∈ pairsAt A τ v) :
    (if p.1 = x then p.2 else p.1) ∈ repsAt A v τ ∧ (if p.1 = x then p.2 else p.1) ≠ x := by
  obtain ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩, hlt⟩ := (mem_pairsAt A).1 hp
  by_cases hx : p.1 = x
  · have e1 : (if p.1 = x then p.2 else p.1) = p.2 := by simp [hx]
    rw [e1]
    refine ⟨(mem_repsAt A).2 ⟨h2, h2'⟩, fun e => ?_⟩
    have h3 := congrArg dartIdx (e.trans hx.symm)
    omega
  · have e1 : (if p.1 = x then p.2 else p.1) = p.1 := by simp [hx]
    rw [e1]
    exact ⟨(mem_repsAt A).2 ⟨h1, h1'⟩, fun e => hx e⟩

/-- Pairs through `x` are determined by their other entry. -/
private theorem card_le_of_other {P : Finset (D × D)} {x : D} {K : Finset D}
    (hP : ∀ p ∈ P, dartIdx p.1 < dartIdx p.2) (hc : ∀ p ∈ P, x = p.1 ∨ x = p.2)
    (hK : ∀ p ∈ P, (if p.1 = x then p.2 else p.1) ∈ K) : P.card ≤ K.card := by
  refine Finset.card_le_card_of_injOn (fun p => if p.1 = x then p.2 else p.1) ?_ ?_
  · intro p hp
    exact Finset.mem_coe.2 (hK p (Finset.mem_coe.1 hp))
  · intro p hp q hq hpq
    have hpq' : (if p.1 = x then p.2 else p.1) = (if q.1 = x then q.2 else q.1) := hpq
    have hPp := hP p (Finset.mem_coe.1 hp)
    have hPq := hP q (Finset.mem_coe.1 hq)
    have hcp := hc p (Finset.mem_coe.1 hp)
    have hcq := hc q (Finset.mem_coe.1 hq)
    by_cases h1 : p.1 = x <;> by_cases h2 : q.1 = x
    · have h3 : p.2 = q.2 := by simpa [h1, h2] using hpq'
      exact Prod.ext (h1.trans h2.symm) h3
    · have h3 : x = q.2 := hcq.resolve_left (fun e => h2 e.symm)
      have h4 : p.2 = q.1 := by simpa [h1, h2] using hpq'
      have e1 := congrArg dartIdx h1
      have e2 := congrArg dartIdx h3
      have e3 := congrArg dartIdx h4
      omega
    · have h3 : x = p.2 := hcp.resolve_left (fun e => h1 e.symm)
      have h4 : p.1 = q.2 := by simpa [h1, h2] using hpq'
      have e1 := congrArg dartIdx h2
      have e2 := congrArg dartIdx h3
      have e3 := congrArg dartIdx h4
      omega
    · have h3 : x = p.2 := hcp.resolve_left (fun e => h1 e.symm)
      have h4 : p.1 = q.1 := by simpa [h1, h2] using hpq'
      have h5 : x = q.2 := hcq.resolve_left (fun e => h2 e.symm)
      exact Prod.ext h4 (h3.symm.trans h5)

omit [Fintype V] in
/-- At most `|R| - 1` pairs at `v` contain a representative `x`. -/
private theorem card_contains_le {τ : D → D} {v : V} {x : D}
    (hx : x ∈ repsAt A v τ) :
    ((pairsAt A τ v).filter fun q => x = q.1 ∨ x = q.2).card + 1 ≤ (repsAt A v τ).card := by
  have hcard := card_le_of_other (P := (pairsAt A τ v).filter fun q => x = q.1 ∨ x = q.2)
    (x := x) (K := (repsAt A v τ).erase x)
    (fun p hp => ((mem_pairsAt A).1 (Finset.mem_filter.1 hp).1).2.2)
    (fun p hp => (Finset.mem_filter.1 hp).2)
    (fun p hp => Finset.mem_erase.2 ⟨(other_facts A (x := x) (Finset.mem_filter.1 hp).1).2,
      (other_facts A (x := x) (Finset.mem_filter.1 hp).1).1⟩)
  rw [Finset.card_erase_of_mem hx] at hcard
  have := Finset.card_pos.2 ⟨x, hx⟩
  omega

omit [Fintype V] in
/-- The squares through the dart `e`: one for every pair at the vertex of `e` through the
representative of `e`. -/
private noncomputable def Sx (τ : D → D) (e : D) : Finset (List D) :=
  ((pairsAt A τ (A.at' e)).filter fun p => pairRep τ e = p.1 ∨ pairRep τ e = p.2).image
    (sqList τ)

omit [Fintype V] in
private theorem card_Sx_le {τ : D → D} (h : A.Euler τ) (e : D) :
    (Sx A τ e).card + 1 ≤ (repsAt A (A.at' e) τ).card := by
  have hx : pairRep τ e ∈ repsAt A (A.at' e) τ :=
    (mem_repsAt A).2 ⟨pairRep_at A h e, pairRep_lt A h e⟩
  have hc := card_contains_le A hx
  have hS : (Sx A τ e).card ≤ ((pairsAt A τ (A.at' e)).filter fun q =>
      pairRep τ e = q.1 ∨ pairRep τ e = q.2).card := Finset.card_image_le
  omega

omit [Fintype V] in
/-- The square through the pair `p` at `v` with a dart `e`: its vertex sees `e` as a
representative. -/
private theorem mem_Sx {τ : D → D} (h : A.Euler τ) {w : V} {p : D × D} (hp : p ∈ pairsAt A τ w)
    {e : D} (he : e ∈ sqList τ p) : sqList τ p ∈ Sx A τ e := by
  have hw : A.at' e = w := sqList_at A h hp he
  refine Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨?_, pairRep_mem_sq A h hp he⟩, rfl⟩
  rw [hw]
  exact hp

omit [Fintype V] [DecidableEq D] in
/-- The transition pairs at `v` cover the darts at `v` twice. -/
private theorem two_mul_card_repsAt {τ : D → D} (h : A.Euler τ) (v : V) :
    2 * (repsAt A v τ).card = A.deg v := by
  have hF := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun d => A.at' d = v)
    (fun d => dartIdx d < dartIdx (τ d))
  have hR : (Finset.univ.filter fun d => A.at' d = v).filter
      (fun d => dartIdx d < dartIdx (τ d)) = repsAt A v τ := by
    ext d
    simp [repsAt, and_comm]
  have hN : ((Finset.univ.filter fun d => A.at' d = v).filter
      fun d => ¬ (dartIdx d < dartIdx (τ d))).card = (repsAt A v τ).card := by
    apply Finset.card_nbij' τ τ
    · intro d hd
      have hd' := Finset.mem_filter.1 (Finset.mem_coe.1 hd)
      have hat : A.at' d = v := (Finset.mem_filter.1 hd'.1).2
      have hne := dartIdx_ne_of_ne (h.ne d).symm
      rw [Finset.mem_coe, mem_repsAt, h.invol]
      exact ⟨(h.at_eq d).trans hat, by omega⟩
    · intro d hd
      have hd' := (mem_repsAt A).1 (Finset.mem_coe.1 hd)
      rw [Finset.mem_coe]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by rw [h.at_eq]; exact hd'.1, ?_⟩
      rw [h.invol]
      omega
    · intro d _
      exact h.invol d
    · intro d _
      exact h.invol d
  have hdeg' : A.deg v = (Finset.univ.filter fun d => A.at' d = v).card := rfl
  rw [hR, hN] at hF
  rw [hdeg']
  omega

/-- All squares, over all vertices. -/
private noncomputable def allSq (τ : D → D) : Finset (List D) :=
  Finset.univ.biUnion fun v => (sqAt A τ v).toFinset

private theorem mem_allSq {τ : D → D} {l : List D} : l ∈ allSq A τ ↔ ∃ v, l ∈ sqAt A τ v := by
  simp [allSq]

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- Meeting of two local cycles is symmetric. -/
private theorem meets_symm {l l' : List D} (hm : A.Meets l l') : A.Meets l' l := by
  obtain ⟨d, hd, hd'⟩ := hm
  rcases hd' with hd' | hd'
  · exact ⟨d, hd', Or.inl hd⟩
  · exact ⟨A.inv d, hd', Or.inr (by rw [A.inv_inv]; exact hd)⟩

/-- The squares at `v` through the pair `p` and the dart `x`, other than `p`. -/
private noncomputable def nbrSq (τ : D → D) (v : V) (p : D × D) (x : D) : Finset (List D) :=
  (((pairsAt A τ v).filter fun q => x = q.1 ∨ x = q.2).erase p).image (sqList τ)

open scoped Classical in
/-- A square meets at most `3 r - 8` other squares. -/
private theorem neighbour_card {τ : D → D} {r : ℕ} (h : A.Euler τ) (hdeg : ∀ v, A.deg v = r)
    {v : V} {p : D × D} (hp : p ∈ pairsAt A τ v) :
    ((allSq A τ).filter fun l' => l' ≠ sqList τ p ∧ A.Meets (sqList τ p) l').card ≤ 3 * r - 8 := by
  obtain ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩, hlt⟩ := (mem_pairsAt A).1 hp
  have hR1 : p.1 ∈ repsAt A v τ := (mem_repsAt A).2 ⟨h1, h1'⟩
  have hR2 : p.2 ∈ repsAt A v τ := (mem_repsAt A).2 ⟨h2, h2'⟩
  have hA1 := card_contains_le A hR1
  have hA2 := card_contains_le A hR2
  have hm1 : p ∈ (pairsAt A τ v).filter fun q => p.1 = q.1 ∨ p.1 = q.2 :=
    Finset.mem_filter.2 ⟨hp, Or.inl rfl⟩
  have hm2 : p ∈ (pairsAt A τ v).filter fun q => p.2 = q.1 ∨ p.2 = q.2 :=
    Finset.mem_filter.2 ⟨hp, Or.inr rfl⟩
  have hpos1 := Finset.card_pos.2 ⟨p, hm1⟩
  have hpos2 := Finset.card_pos.2 ⟨p, hm2⟩
  have t1 : (nbrSq A τ v p p.1).card ≤
      ((pairsAt A τ v).filter fun q => p.1 = q.1 ∨ p.1 = q.2).card - 1 := by
    unfold nbrSq
    rw [← Finset.card_erase_of_mem hm1]
    exact Finset.card_image_le
  have t2 : (nbrSq A τ v p p.2).card ≤
      ((pairsAt A τ v).filter fun q => p.2 = q.1 ∨ p.2 = q.2).card - 1 := by
    unfold nbrSq
    rw [← Finset.card_erase_of_mem hm2]
    exact Finset.card_image_le
  have hv := two_mul_card_repsAt A h v
  rw [hdeg v] at hv
  have sa := card_Sx_le A h (A.inv p.1)
  have sb := card_Sx_le A h (A.inv p.2)
  have sc := card_Sx_le A h (A.inv (τ p.1))
  have sd := card_Sx_le A h (A.inv (τ p.2))
  have va := two_mul_card_repsAt A h (A.at' (A.inv p.1))
  have vb := two_mul_card_repsAt A h (A.at' (A.inv p.2))
  have vc := two_mul_card_repsAt A h (A.at' (A.inv (τ p.1)))
  have vd := two_mul_card_repsAt A h (A.at' (A.inv (τ p.2)))
  simp only [hdeg] at va vb vc vd
  have hsub : ((allSq A τ).filter fun l' => l' ≠ sqList τ p ∧ A.Meets (sqList τ p) l') ⊆
      nbrSq A τ v p p.1 ∪ nbrSq A τ v p p.2 ∪ Sx A τ (A.inv p.1) ∪ Sx A τ (A.inv p.2) ∪
        Sx A τ (A.inv (τ p.1)) ∪ Sx A τ (A.inv (τ p.2)) := by
    intro l' hl'
    obtain ⟨hI', hne, hm⟩ := Finset.mem_filter.1 hl'
    obtain ⟨w, hw⟩ := (mem_allSq A).1 hI'
    obtain ⟨p', hp', rfl⟩ := (mem_sqAt A).1 hw
    have hp'ne : p' ≠ p := fun e => hne (by rw [e])
    obtain ⟨d, hd, hdm⟩ := hm
    have hd4 := (mem_sqList_iff p d).1 hd
    simp only [Finset.mem_union]
    rcases hdm with hdm | hdm
    · have hwd : A.at' d = w := sqList_at A h hp' hdm
      have hvd : A.at' d = v := sqList_at A h hp hd
      have hwv : w = v := hwd.symm.trans hvd
      rw [hwv] at hp'
      have hdp := pairRep_mem_sq A h hp hd
      have hdp' := pairRep_mem_sq A h hp' hdm
      have key : (p.1 = p'.1 ∨ p.1 = p'.2) ∨ (p.2 = p'.1 ∨ p.2 = p'.2) := by
        rcases hdp with h1 | h1 <;> rcases hdp' with h2 | h2
        · exact Or.inl (Or.inl (h1.symm.trans h2))
        · exact Or.inl (Or.inr (h1.symm.trans h2))
        · exact Or.inr (Or.inl (h1.symm.trans h2))
        · exact Or.inr (Or.inr (h1.symm.trans h2))
      rcases key with k | k
      · have hmem : sqList τ p' ∈ nbrSq A τ v p p.1 :=
          Finset.mem_image.2 ⟨p', Finset.mem_erase.2 ⟨hp'ne, Finset.mem_filter.2 ⟨hp', k⟩⟩, rfl⟩
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hmem))))
      · have hmem : sqList τ p' ∈ nbrSq A τ v p p.2 :=
          Finset.mem_image.2 ⟨p', Finset.mem_erase.2 ⟨hp'ne, Finset.mem_filter.2 ⟨hp', k⟩⟩, rfl⟩
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hmem))))
    · rcases hd4 with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_Sx A h hp' hdm))))
      · exact Or.inl (Or.inl (Or.inr (mem_Sx A h hp' hdm)))
      · exact Or.inl (Or.inr (mem_Sx A h hp' hdm))
      · exact Or.inr (mem_Sx A h hp' hdm)
  have hU := Finset.card_le_card hsub
  have u1 := Finset.card_union_le (nbrSq A τ v p p.1 ∪ nbrSq A τ v p p.2 ∪ Sx A τ (A.inv p.1) ∪
    Sx A τ (A.inv p.2) ∪ Sx A τ (A.inv (τ p.1))) (Sx A τ (A.inv (τ p.2)))
  have u2 := Finset.card_union_le (nbrSq A τ v p p.1 ∪ nbrSq A τ v p p.2 ∪ Sx A τ (A.inv p.1) ∪
    Sx A τ (A.inv p.2)) (Sx A τ (A.inv (τ p.1)))
  have u3 := Finset.card_union_le (nbrSq A τ v p p.1 ∪ nbrSq A τ v p p.2 ∪ Sx A τ (A.inv p.1))
    (Sx A τ (A.inv p.2))
  have u4 := Finset.card_union_le (nbrSq A τ v p p.1 ∪ nbrSq A τ v p p.2) (Sx A τ (A.inv p.1))
  have u5 := Finset.card_union_le (nbrSq A τ v p p.1) (nbrSq A τ v p p.2)
  omega

/-- In a regular graph of even degree `r` the squares can be coloured with `3 r - 7` colours. -/
theorem Euler.exists_isPartial_squares {τ : D → D} (h : A.Euler τ) {r : ℕ} (hr : 4 ≤ r)
    (hdeg : ∀ v, A.deg v = r) :
    ∃ f, A.IsPartial (fun q => ¬ ∃ d, q = s(d, τ d)) (3 * r - 7) f := by
  classical
  -- `hr2` is not needed: `2 * #(repsAt v) = deg v = r` already forces `r` even at any vertex.
  obtain ⟨col, hk, hcol⟩ := exists_greedy (allSq A τ) (fun l l' => A.Meets l l')
    (fun _ _ hab => meets_symm A hab) (fun _ => 0) (3 * r - 7) (by
      intro a ha
      obtain ⟨v, hv⟩ := (mem_allSq A).1 ha
      obtain ⟨p, hp, rfl⟩ := (mem_sqAt A).1 hv
      exact lt_of_le_of_lt (Finset.card_le_card fun b hb => by
          simp only [Finset.mem_filter] at hb ⊢
          exact ⟨hb.1, hb.2.1, hb.2.2.1⟩) (lt_of_le_of_lt (neighbour_card A h hdeg hp) (by omega)))
  obtain ⟨f, hf⟩ := LocalCycles.exists_isPartial A (sqAt_localCycles A h) col (k := 3 * r - 7)
    (fun v l hl => hk l ((mem_allSq A).2 ⟨v, hl⟩))
    (fun v w l hl l' hl' hne hm =>
      hcol l ((mem_allSq A).2 ⟨v, hl⟩) l' ((mem_allSq A).2 ⟨w, hl'⟩) hne hm)
  exact ⟨f, hf⟩

/-- A graph with even degrees and an even number of edges in every component: some number of colours
suffices. -/
theorem exists_isPartial_of_even (hdeg : ∀ v, Even (A.deg v))
    (heven : ∀ S : Finset V, (∀ d, A.at' d ∈ S ↔ A.at' (A.inv d) ∈ S) →
      4 ∣ (Finset.univ.filter fun d => A.at' d ∈ S).card) :
    ∃ k f, A.IsPartial (fun _ => True) k f := by
  classical
  obtain ⟨τ, hτ⟩ := exists_euler A hdeg
  obtain ⟨f, hf⟩ := Euler.exists_isPartial A hτ heven
  obtain ⟨cyc, hcyc, -⟩ := Euler.exists_squares A hτ
  obtain ⟨F, hF⟩ : ∃ F : Finset (List D), ∀ l, l ∈ F ↔ ∃ v, l ∈ cyc v :=
    ⟨Finset.univ.biUnion fun v => (cyc v).toFinset, fun l => by simp⟩
  obtain ⟨col, hcolF⟩ : ∃ col : List D → ℕ, ∀ l (hl : l ∈ F),
      col l = (Fintype.equivFin F ⟨l, hl⟩ : ℕ) :=
    ⟨fun l => if hl : l ∈ F then (Fintype.equivFin F ⟨l, hl⟩ : ℕ) else 0,
      fun l hl => by simp [hl]⟩
  have hmem : ∀ v, ∀ l ∈ cyc v, l ∈ F := fun v l hl => (hF l).2 ⟨v, hl⟩
  obtain ⟨g, hg⟩ := LocalCycles.exists_isPartial A hcyc col (k := Fintype.card F)
    (fun v l hl => by
      rw [hcolF l (hmem v l hl)]
      exact (Fintype.equivFin F _).isLt)
    (fun v w l hl l' hl' hne _ heq => by
      rw [hcolF l (hmem v l hl), hcolF l' (hmem w l' hl')] at heq
      exact hne (congrArg Subtype.val ((Fintype.equivFin F).injective (Fin.ext heq))))
  obtain ⟨h, hh⟩ := IsPartial.combine A hf hg fun q hq hq' => hq' hq
  refine ⟨1 + Fintype.card F, h, ⟨fun q hq _ => ?_, fun d q q' h1 h2 _ _ => ?_, fun d q h1 _ => ?_⟩⟩
  · have := hh.lt q hq (em _)
    omega
  · exact hh.sep d q q' h1 h2 (em _) (em _)
  · obtain ⟨q', a, _, b⟩ := hh.part d q h1 (em _)
    exact ⟨q', a, trivial, b⟩

/-- An `r`-regular graph with `r` even and an even number of edges in every component. -/
theorem exists_isPartial_even {r : ℕ} (hr : 4 ≤ r) (hr2 : Even r) (hdeg : ∀ v, A.deg v = r)
    (heven : ∀ S : Finset V, (∀ d, A.at' d ∈ S ↔ A.at' (A.inv d) ∈ S) →
      4 ∣ (Finset.univ.filter fun d => A.at' d ∈ S).card) :
    ∃ f, A.IsPartial (fun _ => True) (3 * r - 6) f := by
  classical
  obtain ⟨τ, hτ⟩ := exists_euler A fun v => (hdeg v).symm ▸ hr2
  obtain ⟨f, hf⟩ := Euler.exists_isPartial A hτ heven
  obtain ⟨g, hg⟩ := Euler.exists_isPartial_squares A hτ hr hdeg
  obtain ⟨h, hh⟩ := IsPartial.combine A hf hg fun q hq hq' => hq' hq
  refine ⟨h, ⟨fun q hq _ => ?_, fun d q q' h1 h2 _ _ => ?_, fun d q h1 _ => ?_⟩⟩
  · have := hh.lt q hq (em _); omega
  · exact hh.sep d q q' h1 h2 (em _) (em _)
  · obtain ⟨q', a, _, b⟩ := hh.part d q h1 (em _)
    exact ⟨q', a, trivial, b⟩

end MECD.RLine
