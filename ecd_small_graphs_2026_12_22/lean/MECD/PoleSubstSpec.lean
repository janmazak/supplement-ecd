module

public import MECD.PolePartition
public import MECD.PoleSubst
public import MECD.PoleLemmaAbstract

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# The pieces of a substitution satisfy the pole hypotheses (E4h, obligation 7)

Let `B` be a loopless multigraph, `S` the set of replaced vertices, `Q a` the piece for `a ∈ S` with
terminals `att a e` for the incident edges `e` of `a`, and `X = pieceSubst B S Q att hatt`. For
`a ∈ S` the pole of `a` is `pole a = {inr (a, w)}`. This file proves for `X`:

* `inl_link_not_inside`: a cross edge is never inside a pole (looplessness);
* `inside_edge_is_piece`: an inside edge of `pole a` is a piece edge `inr (a, f)`;
* `cross_at_pole`, `isTerminal_iff`: the terminals of `pole a` are the `att a e`;
* `termInj_pole`, `crossOut_pole`: the hypotheses of `pole_cover`;
* `four_terminals`: a vertex of degree four has four incidences, hence four terminals when `att` is
  injective on incidences;
* `piece_blocks_odd`: for `a ∈ S`, every block of a base-outside rotation of a cycle of an ecd of `X`
  through `pole a` has odd length (`pole_cover` + `odd_runs` + `HasOddPassage (Q a)`).
-/

namespace Graph

universe u v w z

namespace PoleSubstSpec

variable {α : Type u} {β : Type v} {W : Type w} {F : Type z}

/-- The pole of a replaced vertex: its piece vertices. -/
def pole (a : α) : Set (α ⊕ (α × W)) :=
  Set.range (fun w : W => (Sum.inr (a, w) : α ⊕ (α × W)))

theorem mem_pole {a : α} {x : α ⊕ (α × W)} : x ∈ pole a ↔ ∃ w, x = Sum.inr (a, w) := by
  constructor
  · rintro ⟨w, rfl⟩; exact ⟨w, rfl⟩
  · rintro ⟨w, rfl⟩; exact ⟨w, rfl⟩

variable {B : Graph α β} {S : Set α} {Q : α → Graph W F} {att : α → β → W}
  {hatt : ∀ a ∈ S, ∀ e, B.Inc e a → att a e ∈ V(Q a)}

/-- The endpoint of `e` at `p` is a piece vertex `inr (a, w)` only if `p = a`. -/
theorem pe_inr {p a : α} {e : β} {w : W} (h : pieceEndpoint S att p e = Sum.inr (a, w)) :
    p = a ∧ p ∈ S ∧ att p e = w := by
  unfold pieceEndpoint at h
  by_cases hp : p ∈ S
  · simp only [hp, ite_true, Sum.inr.injEq, Prod.mk.injEq] at h
    exact ⟨h.1, hp, h.2⟩
  · simp only [hp, ite_false, reduceCtorEq] at h

theorem inc_inl_iff {a : α} (ha : a ∈ S) {e : β} {w : W} :
    (pieceSubst B S Q att hatt).Inc (Sum.inl e) (Sum.inr (a, w)) ↔ B.Inc e a ∧ att a e = w := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨p, r, hpr, hp, -⟩ := (PieceSubst.isLink_inl_iff e _ y).mp hy
    obtain ⟨rfl, -, hw⟩ := pe_inr hp.symm
    exact ⟨⟨r, hpr⟩, hw⟩
  · rintro ⟨⟨r, hr⟩, hw⟩
    refine ⟨pieceEndpoint S att r e, (PieceSubst.isLink_inl_iff e _ _).mpr ⟨a, r, hr, ?_, rfl⟩⟩
    unfold pieceEndpoint
    simp [ha, hw]

/-- A cross edge is not inside a pole (its two ends cannot both be piece vertices of one vertex). -/
theorem inl_link_not_inside [B.Loopless] {a : α} {e : β} {x y : α ⊕ (α × W)}
    (h : (pieceSubst B S Q att hatt).IsLink (Sum.inl e) x y) :
    ¬ InsideEdge (pieceSubst B S Q att hatt) (pole a) (Sum.inl e) := by
  intro hin
  obtain ⟨hx, hy⟩ := hin x y h
  obtain ⟨p, r, hpr, hp, hr⟩ := (PieceSubst.isLink_inl_iff e x y).mp h
  obtain ⟨w1, hw1⟩ := mem_pole.mp hx
  obtain ⟨w2, hw2⟩ := mem_pole.mp hy
  obtain ⟨rfl, -, -⟩ := pe_inr (hp.symm.trans hw1)
  obtain ⟨rfl, -, -⟩ := pe_inr (hr.symm.trans hw2)
  exact Graph.not_isLoopAt B e _ hpr

/-- Piece edges are inside their own pole. -/
theorem inr_link_inside {a : α} (f : F) :
    InsideEdge (pieceSubst B S Q att hatt) (pole a) (Sum.inr (a, f)) := by
  intro u w h
  obtain ⟨-, x', y', -, rfl, rfl⟩ := (PieceSubst.isLink_inr_iff a f u w).mp h
  exact ⟨⟨x', rfl⟩, ⟨y', rfl⟩⟩

/-- An inside edge of a pole, with an incidence, is a piece edge of that pole. -/
theorem inside_edge_is_piece [B.Loopless] {a : α} {g : β ⊕ (α × F)}
    (hg : g ∈ E(pieceSubst B S Q att hatt))
    (hin : InsideEdge (pieceSubst B S Q att hatt) (pole a) g) :
    ∃ f : F, g = Sum.inr (a, f) := by
  obtain ⟨x, y, h⟩ := ((pieceSubst B S Q att hatt).edge_mem_iff_exists_isLink g).mp hg
  rcases g with e | ⟨b, f⟩
  · exact (inl_link_not_inside (a := a) h hin).elim
  · obtain ⟨hx, -⟩ := hin x y h
    obtain ⟨w1, hw1⟩ := mem_pole.mp hx
    obtain ⟨-, x', y', -, hxb, -⟩ := (PieceSubst.isLink_inr_iff b f x y).mp h
    rw [hxb] at hw1
    simp only [Sum.inr.injEq, Prod.mk.injEq] at hw1
    obtain ⟨rfl, -⟩ := hw1
    exact ⟨f, rfl⟩

/-- Every cross incidence of a pole vertex is a cross edge at the terminal `att a e`. -/
theorem cross_at_pole {a : α} (ha : a ∈ S) {c : β ⊕ (α × F)} {w : W}
    (hc : (pieceSubst B S Q att hatt).Inc c (Sum.inr (a, w)))
    (hcn : ¬ InsideEdge (pieceSubst B S Q att hatt) (pole a) c) :
    ∃ e : β, c = Sum.inl e ∧ B.Inc e a ∧ att a e = w := by
  rcases c with e | ⟨b, f⟩
  · exact ⟨e, rfl, (inc_inl_iff ha).mp hc⟩
  · exfalso
    obtain ⟨y, hy⟩ := hc
    obtain ⟨-, x', y', -, hxb, -⟩ := (PieceSubst.isLink_inr_iff b f _ y).mp hy
    simp only [Sum.inr.injEq, Prod.mk.injEq] at hxb
    obtain ⟨rfl, -⟩ := hxb
    exact hcn (inr_link_inside f)

/-- The terminals of a pole are the terminal vertices `att a e`. -/
theorem isTerminal_iff [B.Loopless] {a : α} (ha : a ∈ S) {w : W} :
    IsTerminal (pieceSubst B S Q att hatt) (pole a) (Sum.inr (a, w)) ↔
      ∃ e, B.Inc e a ∧ att a e = w := by
  constructor
  · rintro ⟨-, c, hc, hcn⟩
    obtain ⟨e, -, he, hw⟩ := cross_at_pole ha hc hcn
    exact ⟨e, he, hw⟩
  · rintro ⟨e, he, hw⟩
    have hinc : (pieceSubst B S Q att hatt).Inc (Sum.inl e) (Sum.inr (a, w)) :=
      (inc_inl_iff (Q := Q) (hatt := hatt) ha).mpr ⟨he, hw⟩
    obtain ⟨y, hy⟩ := hinc
    exact ⟨⟨w, rfl⟩, Sum.inl e, ⟨y, hy⟩, inl_link_not_inside (a := a) hy⟩

/-- A pole vertex has at most one non-inside incident edge, given injectivity of `att` on the
incidences of `a`. -/
theorem termInj_pole {a : α} (ha : a ∈ S)
    (hinj : ∀ e e', B.Inc e a → B.Inc e' a → att a e = att a e' → e = e') :
    TermInj (pieceSubst B S Q att hatt) (pole a) := by
  intro t ht c c' hc hc' hcn hcn'
  obtain ⟨w, rfl⟩ := mem_pole.mp ht
  obtain ⟨e, rfl, he, hw⟩ := cross_at_pole ha hc hcn
  obtain ⟨e', rfl, he', hw'⟩ := cross_at_pole ha hc' hcn'
  rw [hinj e e' he he' (hw.trans hw'.symm)]

/-- Cross edges leave a pole to the outside. -/
theorem crossOut_pole [B.Loopless] {a : α} :
    CrossOut (pieceSubst B S Q att hatt) (pole a) := by
  intro e u w h hu hn hw
  rcases e with e0 | ⟨b, f⟩
  · obtain ⟨p, r, hpr, hp, hr⟩ := (PieceSubst.isLink_inl_iff e0 u w).mp h
    obtain ⟨w1, hw1⟩ := mem_pole.mp hu
    obtain ⟨rfl, -, -⟩ := pe_inr (hp.symm.trans hw1)
    obtain ⟨w2, hw2⟩ := mem_pole.mp hw
    obtain ⟨rfl, -, -⟩ := pe_inr (hr.symm.trans hw2)
    exact Graph.not_isLoopAt B e0 _ hpr
  · exfalso
    obtain ⟨-, x', y', -, hub, -⟩ := (PieceSubst.isLink_inr_iff b f u w).mp h
    obtain ⟨w1, hw1⟩ := mem_pole.mp hu
    rw [hub] at hw1
    simp only [Sum.inr.injEq, Prod.mk.injEq] at hw1
    obtain ⟨rfl, -⟩ := hw1
    exact hn (inr_link_inside f)

/-- Every vertex of the substitution is the kept vertex `u`, or a piece vertex. -/
theorem vertex_cover {u : α} (hkept : ∀ p, p ∈ V(B) → p ∉ S → p = u)
    {v : α ⊕ (α × W)} (hv : v ∈ V(pieceSubst B S Q att hatt)) :
    v = Sum.inl u ∨ ∃ a ∈ S, v ∈ pole a := by
  rcases v with p | ⟨a, w⟩
  · obtain ⟨h1, h2⟩ := hv
    exact Or.inl (congrArg Sum.inl (hkept p h1 h2))
  · exact Or.inr ⟨a, hv.1, mem_pole.mpr ⟨w, rfl⟩⟩

/-- A vertex of degree four, in a loopless graph, has four incident edges. -/
theorem four_incidences [B.Loopless] {a : α} (hdeg : B.degree a = 4) :
    ∃ e0 e1 e2 e3 : β, e0 ≠ e1 ∧ e0 ≠ e2 ∧ e0 ≠ e3 ∧ e1 ≠ e2 ∧ e1 ≠ e3 ∧ e2 ≠ e3 ∧
      ∀ e, B.Inc e a ↔ (e = e0 ∨ e = e1 ∨ e = e2 ∨ e = e3) := by
  have hloop : Nat.card {e : β // B.IsLoopAt e a} = 0 := by
    have : IsEmpty {e : β // B.IsLoopAt e a} := ⟨fun ⟨e, h⟩ => Graph.not_isLoopAt B e a h⟩
    exact Nat.card_of_isEmpty
  have hinc : Nat.card {e : β // B.Inc e a} = 4 := by
    have h := hdeg
    unfold Graph.degree at h
    rw [hloop] at h
    simpa using h
  have : Finite {e : β // B.Inc e a} := Nat.finite_of_card_ne_zero (by rw [hinc]; decide)
  let σ : {e : β // B.Inc e a} ≃ Fin 4 := (Finite.equivFin _).trans (finCongr hinc)
  have key : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  refine ⟨(σ.symm 0).1, (σ.symm 1).1, (σ.symm 2).1, (σ.symm 3).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact absurd (σ.symm.injective (Subtype.ext h)) (by decide)
  · intro h; exact absurd (σ.symm.injective (Subtype.ext h)) (by decide)
  · intro h; exact absurd (σ.symm.injective (Subtype.ext h)) (by decide)
  · intro h; exact absurd (σ.symm.injective (Subtype.ext h)) (by decide)
  · intro h; exact absurd (σ.symm.injective (Subtype.ext h)) (by decide)
  · intro h; exact absurd (σ.symm.injective (Subtype.ext h)) (by decide)
  · intro e
    constructor
    · intro he
      have hs := congrArg Subtype.val (σ.symm_apply_apply ⟨e, he⟩)
      rcases key (σ ⟨e, he⟩) with h | h | h | h
      · left; rw [h] at hs; exact hs.symm
      · right; left; rw [h] at hs; exact hs.symm
      · right; right; left; rw [h] at hs; exact hs.symm
      · right; right; right; rw [h] at hs; exact hs.symm
    · rintro (h | h | h | h) <;> rw [h]
      · exact (σ.symm 0).2
      · exact (σ.symm 1).2
      · exact (σ.symm 2).2
      · exact (σ.symm 3).2

/-- Every block of a base-outside rotation of a cycle of an ecd of the substitution, through the pole
of a replaced vertex of degree four, has odd length. -/
theorem piece_blocks_odd [B.Loopless] {a : α} (ha : a ∈ S) (hdeg : B.degree a = 4)
    (hinj : ∀ e e', B.Inc e a → B.Inc e' a → att a e = att a e' → e = e')
    (hodd : MECD.HasOddPassage (Q a) {w | ∃ e, B.Inc e a ∧ att a e = w})
    (D : Graph.EvenCycleDecomposition (pieceSubst B S Q att hatt))
    (k : Fin D.count) {t u' : α ⊕ (α × W)}
    (R' : (pieceSubst B S Q att hatt).Walk t u') (c₁ c₂ : β ⊕ (α × F))
    (hB : IsBlock (pieceSubst B S Q att hatt) (pole a) (outWalk (pole a) D k).walk R' c₁ c₂) :
    Odd R'.length := by
  obtain ⟨e0, e1, e2, e3, h01, h02, h03, h12, h13, h23, h4⟩ := four_incidences hdeg
  have hT : ∀ z, IsTerminal (pieceSubst B S Q att hatt) (pole a) z ↔
      z = Sum.inr (a, att a e0) ∨ z = Sum.inr (a, att a e1) ∨
        z = Sum.inr (a, att a e2) ∨ z = Sum.inr (a, att a e3) := by
    intro z
    constructor
    · intro hz
      have hzP := hz.1
      obtain ⟨w, rfl⟩ := mem_pole.mp hzP
      obtain ⟨e, he, hw⟩ := (isTerminal_iff ha).mp hz
      rw [← hw]
      rcases (h4 e).mp he with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact (isTerminal_iff ha).mpr ⟨e0, (h4 e0).mpr (by simp), rfl⟩
      · exact (isTerminal_iff ha).mpr ⟨e1, (h4 e1).mpr (by simp), rfl⟩
      · exact (isTerminal_iff ha).mpr ⟨e2, (h4 e2).mpr (by simp), rfl⟩
      · exact (isTerminal_iff ha).mpr ⟨e3, (h4 e3).mpr (by simp), rfl⟩
  have hdistinct : ∀ e e', B.Inc e a → B.Inc e' a → e ≠ e' →
      Sum.inr (a, att a e) ≠ (Sum.inr (a, att a e') : α ⊕ (α × W)) := by
    intro e e' he he' hne' h
    exact hne' (hinj e e' he he' (by simpa using h))
  have hmem0 : B.Inc e0 a := (h4 e0).mpr (by simp)
  have hmem1 : B.Inc e1 a := (h4 e1).mpr (by simp)
  have hmem2 : B.Inc e2 a := (h4 e2).mpr (by simp)
  have hmem3 : B.Inc e3 a := (h4 e3).mpr (by simp)
  obtain ⟨x, y, z, w, Rr, R₁, hxy, hxz, hxw, hyz, hyw, hzw, hterm_iff, hRnd, hRP, hRI,
    hR₁nd, hR₁P, hR₁I, hdisj, hpure, hcov, hblocks⟩ :=
    pole_cover (X := pieceSubst B S Q att hatt) (P := pole a) (D := D)
      (crossOut_pole) (termInj_pole ha hinj)
      (hab := hdistinct e0 e1 hmem0 hmem1 h01) (hac := hdistinct e0 e2 hmem0 hmem2 h02)
      (had := hdistinct e0 e3 hmem0 hmem3 h03) (hbc := hdistinct e1 e2 hmem1 hmem2 h12)
      (hbd := hdistinct e1 e3 hmem1 hmem3 h13) (hcd := hdistinct e2 e3 hmem2 hmem3 h23) hT
  have hset : {q | IsTerminal (pieceSubst B S Q att hatt) (pole a)
      ((PieceSubst.pieceEmbedding (G := B) (Q := Q) (att := att) (hatt := hatt) ha).vertexMap q)} =
      {w | ∃ e, B.Inc e a ∧ att a e = w} := by
    ext q
    exact isTerminal_iff (B := B) (Q := Q) (att := att) (hatt := hatt) ha
  have hHOP : MECD.HasOddPassage (Q a)
      {q | IsTerminal (pieceSubst B S Q att hatt) (pole a)
        ((PieceSubst.pieceEmbedding (G := B) (Q := Q) (att := att) (hatt := hatt) ha).vertexMap q)} := by
    rw [hset]; exact hodd
  obtain ⟨hRodd, hR₁odd⟩ := PolePartition.odd_runs (PieceSubst.pieceEmbedding (G := B) (Q := Q) (att := att)
      (hatt := hatt) ha) rfl
    (fun g hg hin => by
      obtain ⟨f', rfl⟩ := inside_edge_is_piece hg hin
      exact ⟨f', rfl⟩)
    Rr R₁ hxy hxz hxw hyz hyw hzw hterm_iff hRnd hRP hRI hR₁nd hR₁P hR₁I hdisj hpure hcov hHOP
  rcases hblocks k _ _ R' c₁ c₂ hB with h | h
  · rw [Graph.Walk.length_eq_edges_length, h, ← Graph.Walk.length_eq_edges_length]
    exact hRodd
  · rw [Graph.Walk.length_eq_edges_length, h, ← Graph.Walk.length_eq_edges_length]
    exact hR₁odd

end PoleSubstSpec

end Graph
