module

public import MECD.RLineEven
public import MECD.BipartiteECD
public import MECD.ColoringCharacterization

@[expose] public section

/-! Adding a perfect matching to a graph of even degree (paper, the case `r ≡ 1 (mod 4)`). -/

namespace MECD.RLine

variable {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] (A : DG V D)

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- Two line graph vertices `s(d, inv d)` and `s(e, inv e)` coincide iff `d` or `inv d` is `e`. -/
theorem sym2_edge_eq_iff (d e : D) : s(d, A.inv d) = s(e, A.inv e) ↔ d = e ∨ A.inv d = e := by
  rw [Sym2.eq_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl ⟨h, by rw [h]⟩
    · exact Or.inr ⟨by rw [← h, A.inv_inv], h⟩

/-- The bipartite graph of `exists_isPartial_matching`: its vertices are the line graph vertices
`s(d, inv d)`, its edges are the darts outside `M`, and a dart `e` outside `M` joins `s(e, inv e)`
to `s(mm (at e), inv (mm (at e)))`, where `mm v` is the dart of `M` at `v`. -/
def matchGraph (M : Finset D) (mm : V → D) : Graph (Sym2 D) D where
  vertexSet := {x | ∃ d, x = s(d, A.inv d)}
  IsLink e x y := e ∉ M ∧
    ((x = s(e, A.inv e) ∧ y = s(mm (A.at' e), A.inv (mm (A.at' e)))) ∨
      (x = s(mm (A.at' e), A.inv (mm (A.at' e))) ∧ y = s(e, A.inv e)))
  isLink_symm := by
    intro e _
    exact ⟨fun x y h => ⟨h.1, h.2.symm.imp And.symm And.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro e x y v w h1 h2
    obtain ⟨-, h1⟩ := h1
    obtain ⟨-, h2⟩ := h2
    rcases h1 with ⟨hx, -⟩ | ⟨hx, -⟩ <;> rcases h2 with ⟨hv, hw⟩ | ⟨hv, hw⟩ <;>
      (first | exact Or.inl (hx.trans hv.symm) | exact Or.inr (hx.trans hw.symm))
  left_mem_of_isLink := by
    intro e x y h
    obtain ⟨-, h | h⟩ := h
    · exact ⟨e, h.1⟩
    · exact ⟨mm (A.at' e), h.1⟩

section Matching

variable {M : Finset D} {mm : V → D}

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- The links of `matchGraph`, unfolded. -/
theorem matchGraph_isLink_iff {e : D} {x y : Sym2 D} :
    (matchGraph A M mm).IsLink e x y ↔ e ∉ M ∧
      ((x = s(e, A.inv e) ∧ y = s(mm (A.at' e), A.inv (mm (A.at' e))) ∨
        (x = s(mm (A.at' e), A.inv (mm (A.at' e))) ∧ y = s(e, A.inv e)))) :=
  Iff.rfl

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- The incidences of `matchGraph`: a dart `e` outside `M` meets the two line graph vertices. -/
theorem matchGraph_inc_iff {e : D} {x : Sym2 D} :
    (matchGraph A M mm).Inc e x ↔ e ∉ M ∧
      (x = s(e, A.inv e) ∨ x = s(mm (A.at' e), A.inv (mm (A.at' e)))) := by
  constructor
  · rintro ⟨y, h⟩
    obtain ⟨hM', h | h⟩ := (matchGraph_isLink_iff A).1 h
    · exact ⟨hM', Or.inl h.1⟩
    · exact ⟨hM', Or.inr h.1⟩
  · rintro ⟨hM', h | h⟩
    · exact ((matchGraph_isLink_iff A).2 ⟨hM', Or.inl ⟨h, rfl⟩⟩).inc_left
    · exact ((matchGraph_isLink_iff A).2 ⟨hM', Or.inr ⟨h, rfl⟩⟩).inc_left

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- The edges of `matchGraph` are the darts outside `M`. -/
theorem matchGraph_mem_edgeSet {e : D} : e ∈ (matchGraph A M mm).edgeSet ↔ e ∉ M := by
  rw [Graph.edge_mem_iff_exists_isLink]
  constructor
  · rintro ⟨x, y, hM', -⟩
    exact hM'
  · intro h
    exact ⟨_, _, (matchGraph_isLink_iff A).2 ⟨h, Or.inl ⟨rfl, rfl⟩⟩⟩

omit [Fintype V] [DecidableEq V] [DecidableEq D] in
theorem matchGraph_edgeSet_finite : (matchGraph A M mm).edgeSet.Finite := Set.toFinite _

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- `matchGraph` is loopless when the darts of `M` are closed under `inv`. -/
theorem matchGraph_loopless (hinv : ∀ d, d ∈ M ↔ A.inv d ∈ M) (hmem : ∀ v, mm v ∈ M) :
    (matchGraph A M mm).Loopless := by
  refine ⟨fun e x h => ?_⟩
  obtain ⟨hM', h⟩ := (matchGraph_isLink_iff A).1 h
  have hab : s(e, A.inv e) = s(mm (A.at' e), A.inv (mm (A.at' e))) := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1.symm.trans h2
    · exact h2.symm.trans h1
  rcases (sym2_edge_eq_iff A _ _).1 hab with h' | h'
  · exact hM' (by rw [h']; exact hmem _)
  · exact hM' ((hinv e).2 (by rw [h']; exact hmem _))

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- In `matchGraph`, the incidences of a line graph vertex with a dart `d` outside `M`. -/
theorem matchGraph_inc_of_not_mem_iff (hinv : ∀ d, d ∈ M ↔ A.inv d ∈ M)
    (hmem : ∀ v, mm v ∈ M) {d e : D} (hd : d ∉ M) :
    (matchGraph A M mm).Inc e s(d, A.inv d) ↔ e = d ∨ e = A.inv d := by
  have hdi : A.inv d ∉ M := fun h => hd ((hinv d).2 h)
  rw [matchGraph_inc_iff A]
  constructor
  · rintro ⟨-, h | h⟩
    · rw [sym2_edge_eq_iff A] at h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    · rw [sym2_edge_eq_iff A] at h
      exfalso
      rcases h with h | h
      · exact hd (by rw [h]; exact hmem _)
      · exact hdi (by rw [h]; exact hmem _)
  · rintro (h | h)
    · exact ⟨by rw [h]; exact hd, Or.inl ((sym2_edge_eq_iff A d e).2 (Or.inl h.symm))⟩
    · exact ⟨by rw [h]; exact hdi, Or.inl ((sym2_edge_eq_iff A d e).2 (Or.inr h.symm))⟩

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- In `matchGraph`, the incidences of a line graph vertex with a dart `d` in `M`. -/
theorem matchGraph_inc_of_mem_iff (hinv : ∀ d, d ∈ M ↔ A.inv d ∈ M) (hat : ∀ v, A.at' (mm v) = v)
    (huniq : ∀ v d, d ∈ M → A.at' d = v → d = mm v) {d e : D} (hd : d ∈ M) :
    (matchGraph A M mm).Inc e s(d, A.inv d) ↔
      e ∉ M ∧ (A.at' e = A.at' d ∨ A.at' e = A.at' (A.inv d)) := by
  have hdi : A.inv d ∈ M := (hinv d).1 hd
  rw [matchGraph_inc_iff A]
  constructor
  · rintro ⟨he, h | h⟩
    · exfalso
      rw [sym2_edge_eq_iff A] at h
      rcases h with h | h
      · exact he (by rw [← h]; exact hd)
      · exact he (by rw [← h]; exact hdi)
    · rw [sym2_edge_eq_iff A] at h
      rcases h with h | h
      · exact ⟨he, Or.inl (by rw [h, hat])⟩
      · exact ⟨he, Or.inr (by rw [h, hat])⟩
  · rintro ⟨he, h | h⟩
    · exact ⟨he, Or.inr ((sym2_edge_eq_iff A d (mm (A.at' e))).2
        (Or.inl (huniq _ d hd h.symm)))⟩
    · exact ⟨he, Or.inr ((sym2_edge_eq_iff A d (mm (A.at' e))).2
        (Or.inr (huniq _ (A.inv d) hdi h.symm)))⟩

omit [Fintype V] in
/-- Each vertex has `r - 1` darts outside `M`, since `M` has one dart at each vertex. -/
theorem card_offMatch (hmem : ∀ v, mm v ∈ M) (hat : ∀ v, A.at' (mm v) = v)
    (huniq : ∀ v d, d ∈ M → A.at' d = v → d = mm v) {r : ℕ} (hdeg : ∀ v, A.deg v = r) (v : V) :
    (Finset.univ.filter fun e => e ∉ M ∧ A.at' e = v).card = r - 1 := by
  have hT : (Finset.univ.filter fun e => e ∉ M ∧ A.at' e = v) =
      (Finset.univ.filter fun e => A.at' e = v).erase (mm v) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨he, hv⟩
      exact ⟨fun h => he (by rw [h]; exact hmem v), hv⟩
    · rintro ⟨hne, hv⟩
      exact ⟨fun h => hne (huniq v e h hv), hv⟩
  have hr := hdeg v
  unfold DG.deg at hr
  have hmv : mm v ∈ Finset.univ.filter fun e => A.at' e = v :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hat v⟩
  rw [hT, Finset.card_erase_of_mem hmv, hr]

omit [Fintype V] [DecidableEq V] in
/-- A line graph vertex `s(d, inv d)` with `d` outside `M` has degree `2` in `matchGraph`. -/
theorem matchGraph_degree_of_not_mem (hinv : ∀ d, d ∈ M ↔ A.inv d ∈ M)
    (hmem : ∀ v, mm v ∈ M) {d : D} (hd : d ∉ M) :
    (matchGraph A M mm).degree s(d, A.inv d) = 2 := by
  classical
  have := matchGraph_loopless A hinv hmem
  have hdne : d ≠ A.inv d := fun h => A.at_inv_ne d (congrArg A.at' h.symm)
  rw [← MECD.card_incFinset (matchGraph_edgeSet_finite A (M := M) (mm := mm)) s(d, A.inv d)]
  have hset : MECD.incFinset (matchGraph_edgeSet_finite A (M := M) (mm := mm))
      s(d, A.inv d) = {d, A.inv d} := by
    ext e
    rw [MECD.mem_incFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h⟩
      exact (matchGraph_inc_of_not_mem_iff A hinv hmem hd).1 h
    · intro h
      have hi := (matchGraph_inc_of_not_mem_iff A hinv hmem hd).2 h
      exact ⟨hi.edge_mem, hi⟩
  rw [hset, Finset.card_pair hdne]

omit [Fintype V] in
/-- A line graph vertex `s(d, inv d)` with `d` in `M` has degree `2 (r - 1)` in `matchGraph`. -/
theorem matchGraph_degree_of_mem (hinv : ∀ d, d ∈ M ↔ A.inv d ∈ M)
    (hmem : ∀ v, mm v ∈ M) (hat : ∀ v, A.at' (mm v) = v)
    (huniq : ∀ v d, d ∈ M → A.at' d = v → d = mm v) {r : ℕ} (hdeg : ∀ v, A.deg v = r)
    {d : D} (hd : d ∈ M) :
    (matchGraph A M mm).degree s(d, A.inv d) = 2 * (r - 1) := by
  classical
  have := matchGraph_loopless A hinv hmem
  have hdisj : Disjoint (Finset.univ.filter fun e => e ∉ M ∧ A.at' e = A.at' d)
      (Finset.univ.filter fun e => e ∉ M ∧ A.at' e = A.at' (A.inv d)) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have h1' := (Finset.mem_filter.1 h1).2.2
    have h2' := (Finset.mem_filter.1 h2).2.2
    exact A.at_inv_ne d (h2'.symm.trans h1')
  rw [← MECD.card_incFinset (matchGraph_edgeSet_finite A (M := M) (mm := mm)) s(d, A.inv d)]
  have hset : MECD.incFinset (matchGraph_edgeSet_finite A (M := M) (mm := mm)) s(d, A.inv d) =
      (Finset.univ.filter fun e => e ∉ M ∧ A.at' e = A.at' d) ∪
        (Finset.univ.filter fun e => e ∉ M ∧ A.at' e = A.at' (A.inv d)) := by
    ext e
    rw [MECD.mem_incFinset, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨-, h⟩
      obtain ⟨he, h⟩ := (matchGraph_inc_of_mem_iff A hinv hat huniq hd).1 h
      rcases h with h | h
      · exact Or.inl ⟨Finset.mem_univ _, he, h⟩
      · exact Or.inr ⟨Finset.mem_univ _, he, h⟩
    · intro h
      rcases h with ⟨-, he, h⟩ | ⟨-, he, h⟩
      · have hi := (matchGraph_inc_of_mem_iff A hinv hat huniq hd).2 ⟨he, Or.inl h⟩
        exact ⟨hi.edge_mem, hi⟩
      · have hi := (matchGraph_inc_of_mem_iff A hinv hat huniq hd).2 ⟨he, Or.inr h⟩
        exact ⟨hi.edge_mem, hi⟩
  rw [hset, Finset.card_union_of_disjoint hdisj, card_offMatch A hmem hat huniq hdeg,
    card_offMatch A hmem hat huniq hdeg, two_mul]

end Matching

omit [Fintype V] in
/-- The edges of the line graph with one end in a perfect matching `M` (a set of darts closed under
`inv` with one dart at every vertex) form a bipartite graph with an ecd of `r - 1` colours. -/
theorem exists_isPartial_matching {M : Finset D} (hinv : ∀ d, d ∈ M ↔ A.inv d ∈ M)
    (hM : ∀ v, ∃! d, d ∈ M ∧ A.at' d = v) {r : ℕ} (hr : 2 ≤ r) (hdeg : ∀ v, A.deg v = r) :
    ∃ f, A.IsPartial (fun q => ∃ d ∈ M, d ∈ q) (r - 1) f := by
  classical
  choose mm hmm using fun v => (hM v).exists
  have hmem : ∀ v, mm v ∈ M := fun v => (hmm v).1
  have hat : ∀ v, A.at' (mm v) = v := fun v => (hmm v).2
  have huniq : ∀ v d, d ∈ M → A.at' d = v → d = mm v :=
    fun v d hd hdv => (hM v).unique ⟨hd, hdv⟩ (hmm v)
  have := matchGraph_loopless A hinv hmem
  have hE := matchGraph_edgeSet_finite A (M := M) (mm := mm)
  have hdegB : ∀ x ∈ (matchGraph A M mm).vertexSet,
      Even ((matchGraph A M mm).degree x) ∧ (matchGraph A M mm).degree x ≤ 2 * (r - 1) := by
    rintro x ⟨d, rfl⟩
    by_cases hd : d ∈ M
    · rw [matchGraph_degree_of_mem A hinv hmem hat huniq hdeg hd]
      exact ⟨even_two_mul _, le_refl _⟩
    · rw [matchGraph_degree_of_not_mem A hinv hmem hd]
      exact ⟨⟨1, rfl⟩, by omega⟩
  have hbip : ∃ col : Sym2 D → Bool, ∀ e x y, (matchGraph A M mm).IsLink e x y → col x ≠ col y := by
    refine ⟨fun x => decide (∃ d ∈ M, d ∈ x), fun e x y h => ?_⟩
    obtain ⟨he, h⟩ := (matchGraph_isLink_iff A).1 h
    dsimp only
    have hA : ¬ ∃ d ∈ M, d ∈ s(e, A.inv e) := by
      rintro ⟨d, hdM, hd⟩
      rcases Sym2.mem_iff.1 hd with rfl | rfl
      · exact he hdM
      · exact he ((hinv _).2 hdM)
    have hB : ∃ d ∈ M, d ∈ s(mm (A.at' e), A.inv (mm (A.at' e))) :=
      ⟨mm (A.at' e), hmem _, Sym2.mem_mk_left _ _⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, decide_eq_false hA, decide_eq_true hB]
      decide
    · rw [h1, h2, decide_eq_true hB, decide_eq_false hA]
      decide
  obtain ⟨g, hg⟩ := (MECD.hasKECD_iff_exists_localECDColouring hE).1
    (MECD.Bipartite.hasKECD_of_eulerian_bipartite hE (fun x hx => (hdegB x hx).1) hbip (r - 1)
      (fun x hx => (hdegB x hx).2))
  obtain ⟨hgsep, hgpart, hgbound⟩ := hg
  have hvalid : ∀ e, e ∉ M → A.Valid s(e, mm (A.at' e)) := by
    intro e he
    unfold DG.Valid
    refine ⟨fun hdiag => he ?_, ?_⟩
    · rw [Sym2.mk_isDiag_iff] at hdiag
      rw [hdiag]
      exact hmem _
    · rintro a ha b hb
      rcases Sym2.mem_iff.1 ha with rfl | rfl <;> rcases Sym2.mem_iff.1 hb with rfl | rfl <;>
        simp [hat]
  have hstar : ∀ d e, e ∉ M →
      (A.Star d s(e, mm (A.at' e)) ↔ (matchGraph A M mm).Inc e s(d, A.inv d)) := by
    intro d e he
    rw [matchGraph_inc_iff A, DG.Star, and_iff_right (hvalid e he)]
    simp only [he, Sym2.mem_iff, sym2_edge_eq_iff A]
    tauto
  have repr : ∀ q, A.Valid q → (∃ d ∈ M, d ∈ q) → ∃ e, e ∉ M ∧ q = s(e, mm (A.at' e)) := by
    rintro q ⟨hdiag, hsame⟩ ⟨m, hmM, hmq⟩
    obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 hmq
    have hmb : m ≠ b := fun h => hdiag (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
    have hmbv : A.at' m = A.at' b := hsame m (Sym2.mem_mk_left _ _) b (Sym2.mem_mk_right _ _)
    have h1 : m = mm (A.at' m) := huniq _ m hmM rfl
    have hbM : b ∉ M := fun hb => hmb (h1.trans (huniq _ b hb hmbv.symm).symm)
    refine ⟨b, hbM, ?_⟩
    have h3 : mm (A.at' b) = m := by
      rw [← hmbv]
      exact h1.symm
    rw [h3]
    exact Sym2.eq_swap
  have hinj : ∀ e e', e ∉ M → s(e, mm (A.at' e)) = s(e', mm (A.at' e')) → e = e' := by
    intro e e' he heq
    have hm : e ∈ s(e', mm (A.at' e')) := by
      rw [← heq]
      exact Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.1 hm with h | h
    · exact h
    · exact (he (by rw [h]; exact hmem _)).elim
  obtain ⟨F, hF⟩ : ∃ F : Sym2 D → ℕ × Bool, ∀ e, e ∉ M → F s(e, mm (A.at' e)) = g e := by
    refine ⟨fun q => if h : ∃ e, e ∉ M ∧ e ∈ q then g h.choose else (0, false), fun e he => ?_⟩
    have h : ∃ e', e' ∉ M ∧ e' ∈ s(e, mm (A.at' e)) := ⟨e, he, Sym2.mem_mk_left _ _⟩
    have hc : h.choose = e := by
      rcases Sym2.mem_iff.1 h.choose_spec.2 with h3 | h3
      · exact h3
      · exact (h.choose_spec.1 (by rw [h3]; exact hmem _)).elim
    dsimp only
    rw [dite_eq_left h, hc]
  refine ⟨F, ⟨fun q hq hP => ?_, fun d q q' h1 h2 hP hP' hne hc => ?_, fun d q h1 hP => ?_⟩⟩
  · obtain ⟨e, he, rfl⟩ := repr q hq hP
    rw [hF e he]
    exact hgbound e ((matchGraph_mem_edgeSet A).2 he)
  · obtain ⟨e, he, rfl⟩ := repr q h1.1 hP
    obtain ⟨e', he', rfl⟩ := repr q' h2.1 hP'
    have hee : e ≠ e' := fun h => hne (by rw [h])
    rw [hF e he, hF e' he'] at hc ⊢
    exact hgsep _ e e' ((hstar d e he).1 h1) ((hstar d e' he').1 h2) hee hc
  · obtain ⟨e, he, rfl⟩ := repr q h1.1 hP
    obtain ⟨h, hinc, hne, hc⟩ := hgpart _ e ((hstar d e he).1 h1)
    have hh : h ∉ M := ((matchGraph_inc_iff A).1 hinc).1
    refine ⟨s(h, mm (A.at' h)), (hstar d h hh).2 hinc,
      ⟨mm (A.at' h), hmem _, Sym2.mem_mk_right _ _⟩, fun heq => hne (hinj h e hh heq), ?_⟩
    rw [hF h hh, hF e he]
    exact hc

/-- Every element of `Sym2 α` is an unordered pair `s(a, b)`. -/
private theorem sym2_exists_mk {α : Type*} (q : Sym2 α) : ∃ a b, q = s(a, b) :=
  Sym2.ind (f := fun q => ∃ a b, q = s(a, b)) (fun a b => ⟨a, b, rfl⟩) q

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- The line graph edge `s(a, b)` is valid iff `a ≠ b` and `a`, `b` lie at a common vertex. -/
theorem valid_mk_iff (a b : D) : A.Valid s(a, b) ↔ a ≠ b ∧ A.at' a = A.at' b := by
  unfold DG.Valid
  constructor
  · rintro ⟨hd, h⟩
    exact ⟨fun e => hd (Sym2.mk_isDiag_iff.2 e),
      h a (Sym2.mem_mk_left _ _) b (Sym2.mem_mk_right _ _)⟩
  · rintro ⟨hne, h⟩
    refine ⟨fun hd => hne (Sym2.mk_isDiag_iff.1 hd), ?_⟩
    rintro x hx y hy
    rcases Sym2.mem_iff.1 hx with rfl | rfl <;> rcases Sym2.mem_iff.1 hy with rfl | rfl <;>
      first | rfl | exact h | exact h.symm

/-- The graph `A` with the darts of `M` deleted. The involution preserves the darts outside `M`. -/
def restrictDG (M : Finset D) (hinv : ∀ d, d ∈ M ↔ A.inv d ∈ M) :
    DG V {d : D // d ∉ M} where
  at' d := A.at' d.1
  inv d := ⟨A.inv d.1, fun h => d.2 ((hinv d.1).2 h)⟩
  inv_inv d := Subtype.ext (A.inv_inv d.1)
  at_inv_ne d := A.at_inv_ne d.1

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
theorem valid_restrict_iff (M : Finset D) (hinv : ∀ d, d ∈ M ↔ A.inv d ∈ M)
    (q : Sym2 {d : D // d ∉ M}) :
    (restrictDG A M hinv).Valid q ↔ A.Valid (Sym2.map Subtype.val q) := by
  obtain ⟨a, b, rfl⟩ := sym2_exists_mk q
  rw [Sym2.map_mk, valid_mk_iff, valid_mk_iff]
  exact and_congr (not_congr Subtype.ext_iff) Iff.rfl

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
theorem mem_map_val_iff (M : Finset D) (q : Sym2 {d : D // d ∉ M}) (d : {d : D // d ∉ M}) :
    d.1 ∈ Sym2.map Subtype.val q ↔ d ∈ q := by
  rw [Sym2.mem_map]
  constructor
  · rintro ⟨a, ha, h⟩
    rwa [show a = d from Subtype.ext h] at ha
  · intro h
    exact ⟨d, h, rfl⟩

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- A line graph edge with no dart in `M` is the image of an edge of the restricted graph. -/
theorem exists_restrict (M : Finset D) (q : Sym2 D) (hq : ∀ x ∈ q, x ∉ M) :
    ∃ q' : Sym2 {d : D // d ∉ M}, Sym2.map Subtype.val q' = q := by
  obtain ⟨a, b, rfl⟩ := sym2_exists_mk q
  exact ⟨s(⟨a, hq a (Sym2.mem_mk_left _ _)⟩, ⟨b, hq b (Sym2.mem_mk_right _ _)⟩), rfl⟩

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
theorem star_restrict_iff (M : Finset D) (hinv : ∀ d, d ∈ M ↔ A.inv d ∈ M)
    (d : {d : D // d ∉ M}) (q : Sym2 {d : D // d ∉ M}) :
    (restrictDG A M hinv).Star d q ↔ A.Star d.1 (Sym2.map Subtype.val q) := by
  have h1 : d.1 ∈ Sym2.map Subtype.val q ↔ d ∈ q := mem_map_val_iff M q d
  have h2 : A.inv d.1 ∈ Sym2.map Subtype.val q ↔ (restrictDG A M hinv).inv d ∈ q :=
    mem_map_val_iff M q ((restrictDG A M hinv).inv d)
  unfold DG.Star
  rw [valid_restrict_iff, h1, h2]

omit [Fintype V] in
/-- Deleting the darts of `M` from a vertex's darts leaves the darts outside `M` at that vertex. -/
theorem card_subtype_filter_not (M : Finset D) (v : V) :
    (Finset.univ.filter fun d : {d : D // d ∉ M} => A.at' d.1 = v).card =
      (Finset.univ.filter fun e => e ∉ M ∧ A.at' e = v).card := by
  rw [← Finset.card_map (Function.Embedding.subtype (fun d : D => d ∉ M))]
  congr 1
  ext e
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d.2, hd⟩
  · rintro ⟨he, hv⟩
    exact ⟨⟨e, he⟩, hv, rfl⟩

/-- The colouring of the line graph after deleting a perfect matching. -/
theorem exists_isPartial_delete {M : Finset D} (hinv : ∀ d, d ∈ M ↔ A.inv d ∈ M)
    (hM : ∀ v, ∃! d, d ∈ M ∧ A.at' d = v) {r : ℕ} (hr : 5 ≤ r) (h4 : r % 4 = 1)
    (hdeg : ∀ v, A.deg v = r) :
    ∃ f, A.IsPartial (fun q => ¬ ∃ d ∈ M, d ∈ q) (3 * (r - 1) - 6) f := by
  classical
  choose mm hmm using fun v => (hM v).exists
  have hmem : ∀ v, mm v ∈ M := fun v => (hmm v).1
  have hat : ∀ v, A.at' (mm v) = v := fun v => (hmm v).2
  have huniq : ∀ v d, d ∈ M → A.at' d = v → d = mm v :=
    fun v d hd hdv => (hM v).unique ⟨hd, hdv⟩ (hmm v)
  have hdeg' : ∀ v, (Finset.univ.filter fun d : {d : D // d ∉ M} => A.at' d.1 = v).card =
      r - 1 := by
    intro v
    rw [card_subtype_filter_not A M v, card_offMatch A hmem hat huniq hdeg v]
  have heven' : ∀ S : Finset V,
      (∀ d : {d : D // d ∉ M}, (restrictDG A M hinv).at' d ∈ S ↔
        (restrictDG A M hinv).at' ((restrictDG A M hinv).inv d) ∈ S) →
      4 ∣ (Finset.univ.filter fun d : {d : D // d ∉ M} =>
        (restrictDG A M hinv).at' d ∈ S).card := by
    intro S _
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun d : {d : D // d ∉ M} => (restrictDG A M hinv).at' d)
      (s := Finset.univ.filter fun d : {d : D // d ∉ M} => (restrictDG A M hinv).at' d ∈ S) (t := S)
      (fun x hx => (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2)]
    have hsum : ∀ v ∈ S,
        (Finset.filter (fun a : {d : D // d ∉ M} => (restrictDG A M hinv).at' a = v)
          (Finset.univ.filter fun d : {d : D // d ∉ M} => (restrictDG A M hinv).at' d ∈ S)).card
          = r - 1 := by
      intro v hv
      rw [← hdeg' v]
      congr 1
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨by show A.at' d.1 ∈ S; rw [h]; exact hv, h⟩
    rw [Finset.sum_congr rfl hsum, Finset.sum_const, smul_eq_mul]
    exact Dvd.dvd.mul_left (show 4 ∣ r - 1 by omega) _
  have hr1 : 4 ≤ r - 1 := by omega
  have hev : Even (r - 1) := ⟨(r - 1) / 2, by omega⟩
  obtain ⟨f', hf'⟩ := exists_isPartial_even (restrictDG A M hinv) hr1 hev hdeg' heven'
  have hout : ∀ q : Sym2 D, (¬ ∃ d ∈ M, d ∈ q) → ∀ x ∈ q, x ∉ M :=
    fun q hq x hx hxM => hq ⟨x, hxM, hx⟩
  have hd_out : ∀ d q, A.Star d q → (∀ x ∈ q, x ∉ M) → d ∉ M := by
    intro d q h hq hdM
    rcases h.2 with h' | h'
    · exact hq d h' hdM
    · exact hq (A.inv d) h' ((hinv d).1 hdM)
  have hinj : Function.Injective (Sym2.map (Subtype.val : {d : D // d ∉ M} → D)) :=
    Sym2.map.injective Subtype.val_injective
  have hext : ∀ q' : Sym2 {d : D // d ∉ M},
      Function.extend (Sym2.map (Subtype.val : {d : D // d ∉ M} → D)) f' (fun _ => (0, false))
        (Sym2.map Subtype.val q') = f' q' :=
    fun q' => hinj.extend_apply _ _ _
  refine ⟨Function.extend (Sym2.map (Subtype.val : {d : D // d ∉ M} → D)) f' (fun _ => (0, false)),
    ⟨fun q hq hP => ?_, fun d q q' h1 h2 hP hP' hne hc => ?_, fun d q h1 hP => ?_⟩⟩
  · obtain ⟨q', rfl⟩ := exists_restrict M q (hout q hP)
    rw [hext]
    exact hf'.lt q' ((valid_restrict_iff A M hinv q').2 hq) trivial
  · have hdout := hd_out d q h1 (hout q hP)
    obtain ⟨q1, rfl⟩ := exists_restrict M q (hout q hP)
    obtain ⟨q2, rfl⟩ := exists_restrict M q' (hout q' hP')
    simp only [hext] at hc ⊢
    exact hf'.sep ⟨d, hdout⟩ q1 q2 ((star_restrict_iff A M hinv _ q1).2 h1)
      ((star_restrict_iff A M hinv _ q2).2 h2) trivial trivial (fun h => hne (by rw [h])) hc
  · have hdout := hd_out d q h1 (hout q hP)
    obtain ⟨q1, rfl⟩ := exists_restrict M q (hout q hP)
    obtain ⟨q2, hs2, -, hne2, hc2⟩ :=
      hf'.part ⟨d, hdout⟩ q1 ((star_restrict_iff A M hinv _ q1).2 h1) trivial
    refine ⟨Sym2.map Subtype.val q2, (star_restrict_iff A M hinv _ q2).1 hs2, ?_, ?_, ?_⟩
    · rintro ⟨x, hxM, hx⟩
      obtain ⟨a, -, rfl⟩ := Sym2.mem_map.1 hx
      exact a.2 hxM
    · exact fun h => hne2 (hinj h)
    · rw [hext, hext]
      exact hc2

/-- An `r`-regular graph with a perfect matching, `r ≡ 1 (mod 4)`. -/
theorem exists_isPartial_one_mod_four {M : Finset D} (hinv : ∀ d, d ∈ M ↔ A.inv d ∈ M)
    (hM : ∀ v, ∃! d, d ∈ M ∧ A.at' d = v) {r : ℕ} (hr : 5 ≤ r) (h4 : r % 4 = 1)
    (hdeg : ∀ v, A.deg v = r) :
    ∃ f, A.IsPartial (fun _ => True) (4 * r - 10) f := by
  classical
  obtain ⟨f, hf⟩ := exists_isPartial_matching A hinv hM (by omega) hdeg
  obtain ⟨g, hg⟩ := exists_isPartial_delete A hinv hM hr h4 hdeg
  obtain ⟨h, hh⟩ := IsPartial.combine A hf hg fun q hq hq' => hq' hq
  refine ⟨h, ⟨fun q hq _ => ?_, fun d q q' h1 h2 _ _ => ?_, fun d q h1 _ => ?_⟩⟩
  · have := hh.lt q hq (em _); omega
  · exact hh.sep d q q' h1 h2 (em _) (em _)
  · obtain ⟨q', a, _, b⟩ := hh.part d q h1 (em _)
    exact ⟨q', a, trivial, b⟩

end MECD.RLine
