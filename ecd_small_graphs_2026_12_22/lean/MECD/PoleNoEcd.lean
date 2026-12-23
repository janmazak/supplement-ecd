module

public import MECD.PoleSubstSpec
public import MECD.PoleTransfer
public import MECD.PrereqE4e

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# The substitution has no ecd (E4h, obligation 8; P16 endpoint)

Let `B` be a loopless multigraph in which every vertex has degree four, let `u` be a vertex, and let
`S = V(B) \ {u}`. Replace every `a ∈ S` by a piece `Q a` whose terminals are `att a e` for the edges `e`
at `a` (`att` injective on incidences), where every `Q a` has the odd-passage property. Then the
resulting graph `X = pieceSubst B S Q att hatt` has no even cycle decomposition.

The connectivity of `B` is not used, so this statement also holds without that hypothesis.

Proof: take an edge `e0` at `u` and
a decomposition `D`. Rotate the cycle through `inl e0` to base `inl u` and reroute it as an elementary
cycle `C2 = e0 · R2`. Replace the cycle in `D`. Every maximal run of `R2` between two cross edges is an
odd block of `C2` (`piece_blocks_odd`), and two cross edges never meet at a vertex of a piece (terminal
injectivity), so `R2` has even length and `C2` has odd length, a contradiction.
-/

namespace Graph

universe u v w z

namespace PoleNoEcd

variable {α : Type u} {β : Type v} {W : Type w} {F : Type z}

open PoleSubstSpec PoleTransfer PoleRuns PoleMate

/-- Replacing one cycle of a decomposition by a cycle with the same edges. -/
theorem update_mem {X : Graph α β} (D : Graph.EvenCycleDecomposition X) (i : Fin D.count)
    (C2 : Graph.Walk.Cycle (G := X)) (hset : ∀ f, f ∈ C2.walk.edges ↔ f ∈ (D.cycles i).walk.edges)
    (j : Fin D.count) (f : β) :
    f ∈ (Function.update D.cycles i C2 j).walk.edges ↔ f ∈ (D.cycles j).walk.edges := by
  by_cases h : j = i
  · subst h
    rw [Function.update_self]
    exact hset f
  · rw [Function.update_of_ne h]

/-- The decomposition obtained by replacing the `i`-th cycle by an even cycle with the same edges. -/
def replaceCycle {X : Graph α β} (D : Graph.EvenCycleDecomposition X) (i : Fin D.count)
    (C2 : Graph.Walk.Cycle (G := X)) (hlen : Even C2.walk.length)
    (hset : ∀ f, f ∈ C2.walk.edges ↔ f ∈ (D.cycles i).walk.edges) :
    Graph.EvenCycleDecomposition X where
  count := D.count
  cycles := Function.update D.cycles i C2
  even := by
    intro j
    by_cases h : j = i
    · subst h
      rw [Function.update_self]
      exact hlen
    · rw [Function.update_of_ne h]
      exact D.even j
  covers := fun f => (D.covers f).trans (exists_congr fun j => (update_mem D i C2 hset j f).symm)
  unique := fun {e i' j'} hi hj =>
    D.unique ((update_mem D i C2 hset i' e).mp hi) ((update_mem D i C2 hset j' e).mp hj)

/-- A cycle through an edge `e` from `x` to `y` gives an elementary cycle through `e` based at `x`:
`e` followed by a path from the other end back to `x`. -/
theorem exists_closed_at {X : Graph α β} {x y : α} {e : β} (C : Graph.Walk.Cycle (G := X))
    (hl : X.IsLink e x y) (he : e ∈ C.walk.edges) :
    ∃ (z : α) (_hz : X.IsLink e x z) (R : X.Walk z x), R.IsPath ∧
      (∀ f, f ∈ C.walk.edges ↔ f = e ∨ f ∈ R.edges) ∧ e ∉ R.edges ∧
      C.walk.length = R.length + 1 := by
  obtain ⟨x1, y1, h1, R, hRp, hset, hnot, hlen, -⟩ := Graph.Walk.Cycle.exists_path_of_mem_edges C he
  rcases hl.left_eq_or_eq h1 with rfl | rfl
  · exact ⟨y1, h1, R, hRp, hset, hnot, hlen⟩
  · refine ⟨x1, h1.symm, R.reverse, Graph.Walk.vertices_nodup_reverse hRp, ?_, ?_, ?_⟩
    · intro f
      rw [hset f, Graph.Walk.edges_reverse, List.mem_reverse]
    · rw [Graph.Walk.edges_reverse, List.mem_reverse]
      exact hnot
    · rw [Graph.Walk.length_reverse]
      exact hlen

/-- The elementary cycle `e · R` based at `x`, for a path `R` from the far end `z` of `e` back to `x`. -/
def closedCycle {X : Graph α β} {x z : α} {e : β} (hz : X.IsLink e x z) (R : X.Walk z x)
    (hR : R.IsPath) (he : e ∉ R.edges) : Graph.Walk.Cycle (G := X) where
  base := x
  walk := Graph.Walk.cons e hz R
  nonempty := by simp
  trail := by
    show (e :: R.edges).Nodup
    exact List.nodup_cons.mpr ⟨he, hR.edges_nodup⟩
  simple := by
    show (x :: R.tails).Nodup
    have hV : (R.tails ++ [x]).Nodup := by
      rw [← Graph.vertices_eq_tails_append]
      exact hR
    have hsplit := List.nodup_append.mp hV
    exact List.nodup_cons.mpr ⟨fun hx => hsplit.2.2 x hx x (List.mem_singleton_self x) rfl,
      hsplit.1⟩

/-- A walk whose last vertex is incident only with `χ`-edges ends with a `χ`-edge or is empty. -/
theorem ends_cross_of {E : Type _} {X : Graph α E} {χ : E → Prop} :
    ∀ {x y : α} (p : X.Walk x y), (∀ (g : E) (x' : α), X.IsLink g x' y → χ g) →
      (p.edges = [] ∨ EndsCross χ p.edges) := by
  intro x y p
  induction p with
  | nil _ => intro _; exact Or.inl rfl
  | @cons x0 y0 z0 g h q ih =>
      intro hy
      rcases ih hy with hq | hq
      · right
        have hy0 : y0 = z0 := Graph.Walk.eq_of_edges_nil q hq
        exact ⟨g, by simp [List.getLast?_cons, hq], hy g x0 (hy0 ▸ h)⟩
      · right
        obtain ⟨a, ha, hχa⟩ := hq
        exact ⟨a, by simp [List.getLast?_cons, ha], hχa⟩

/-- A nonempty-or-cross list: `EndsCross` splits off its last element. -/
theorem endsCross_split {E : Type _} {χ : E → Prop} {A : List E}
    (h : EndsCross χ A) : ∃ (A₀ : List E) (cA : E), A = A₀ ++ [cA] ∧ χ cA := by
  obtain ⟨a, ha, hχ⟩ := h
  obtain ⟨A₀, hA⟩ := List.getLast?_eq_some_iff.mp ha
  exact ⟨A₀, a, hA, hχ⟩

/-- Pole vertices of the substitution belong to kept or piece vertices: a vertex of the substitution in
the pole of `a` forces `a ∈ S`. -/
theorem pole_mem_S {B : Graph α β} {S : Set α} {Q : α → Graph W F} {att : α → β → W}
    {hatt : ∀ a ∈ S, ∀ e, B.Inc e a → att a e ∈ V(Q a)} {x : α ⊕ (α × W)} {a : α}
    (hx : x ∈ V(pieceSubst B S Q att hatt)) (hxa : x ∈ pole a) : a ∈ S := by
  obtain ⟨w, rfl⟩ := mem_pole.mp hxa
  exact hx.1

/-- `inl` endpoints: a piece-edge is never incident with a kept vertex. -/
theorem pieceEndpoint_inl {S : Set α} {att : α → β → W} {p x : α} {e : β}
    (h : pieceEndpoint S att p e = Sum.inl x) : p = x ∧ p ∉ S := by
  unfold pieceEndpoint at h
  by_cases hp : p ∈ S
  · simp only [hp, ite_true, reduceCtorEq] at h
  · simp only [hp, ite_false, Sum.inl.injEq] at h
    exact ⟨h, hp⟩

/-- P16, the endpoint: the substitution of odd-passage pieces for the vertices of a loopless
4-regular multigraph other than `u` has no even cycle decomposition. -/
theorem no_ecd (B : Graph α β) [B.Loopless] {u : α} (hu : u ∈ V(B)) (hdeg : ∀ v ∈ V(B), B.degree v = 4)
    {S : Set α} (hS : S = {a | a ∈ V(B) ∧ a ≠ u}) {Q : α → Graph W F} {att : α → β → W}
    {hatt : ∀ a ∈ S, ∀ e, B.Inc e a → att a e ∈ V(Q a)}
    (hinj : ∀ a ∈ S, ∀ e e', B.Inc e a → B.Inc e' a → att a e = att a e' → e = e')
    (hodd : ∀ a ∈ S, MECD.HasOddPassage (Q a) {w | ∃ e, B.Inc e a ∧ att a e = w}) :
    IsEmpty (Graph.EvenCycleDecomposition (pieceSubst B S Q att hatt)) := by
  constructor
  intro D
  have huS : u ∉ S := by
    rw [hS]; rintro ⟨-, h⟩; exact h rfl
  have hkept : ∀ p, p ∈ V(B) → p ∉ S → p = u := by
    intro p hp hpS
    by_contra hne
    apply hpS
    rw [hS]; exact ⟨hp, hne⟩
  obtain ⟨e0, e1, e2, e3, -, -, -, -, -, -, h4⟩ := four_incidences (hdeg u hu)
  obtain ⟨a0, hl0⟩ := (h4 e0).mpr (Or.inl rfl)
  have ha0u : a0 ≠ u := fun h => Graph.not_isLoopAt B e0 u (h ▸ hl0)
  have ha0S : a0 ∈ S := by
    rw [hS]; exact ⟨hl0.right_mem, ha0u⟩
  have hX0 : (pieceSubst B S Q att hatt).IsLink (Sum.inl e0) (Sum.inl u)
      (Sum.inr (a0, att a0 e0)) := by
    refine (PieceSubst.isLink_inl_iff e0 _ _).mpr ⟨u, a0, hl0, ?_, ?_⟩
    · unfold pieceEndpoint; simp [huS]
    · unfold pieceEndpoint; simp [ha0S]
  have hedge0 : Sum.inl e0 ∈ E(pieceSubst B S Q att hatt) := Graph.Inc.edge_mem ⟨_, hX0⟩
  obtain ⟨i, hi⟩ := (D.covers (Sum.inl e0)).mp hedge0
  -- the cycle through `inl e0`, rotated to base `inl u`
  obtain ⟨C1, -, hC1e, -⟩ :=
    Graph.Walk.Cycle.exists_rotate (D.cycles i) (tails_of_link hi hX0).1
  have he1 : Sum.inl e0 ∈ C1.walk.edges := hC1e.mem_iff.mpr hi
  obtain ⟨z, hz, R2, hR2p, hR2set, hR2not, hR2len⟩ := exists_closed_at C1 hX0 he1
  have hz_pole : z ∈ pole a0 := by
    obtain ⟨p, q, hpq, hp, hq⟩ := (PieceSubst.isLink_inl_iff e0 _ _).mp hz
    have hpu : p = u := (pieceEndpoint_inl hp.symm).1
    rw [hpu] at hpq
    have hqa : a0 = q := hl0.right_unique hpq
    rw [mem_pole]
    refine ⟨att a0 e0, ?_⟩
    rw [hq, ← hqa]
    unfold pieceEndpoint; simp [ha0S]
  -- the new cycle `C2 = e0 · R2` based at `inl u`
  let C2 : Graph.Walk.Cycle (G := pieceSubst B S Q att hatt) := closedCycle hz R2 hR2p hR2not
  have hset2 : ∀ f, f ∈ C2.walk.edges ↔ f ∈ (D.cycles i).walk.edges := by
    intro f
    rw [← hC1e.mem_iff, hR2set f]
    simp [C2, closedCycle]
  have hlen2 : Even C2.walk.length := by
    have h1 : C2.walk.length = R2.length + 1 := by simp [C2, closedCycle]
    have h2 : C1.walk.length = (D.cycles i).walk.length := by
      rw [Graph.Walk.length_eq_edges_length, Graph.Walk.length_eq_edges_length]
      exact hC1e.length_eq
    rw [h1, ← hR2len, h2]
    exact D.even i
  let D' := replaceCycle D i C2 hlen2 hset2
  have hD'i : D'.cycles i = C2 := by
    simp [D', replaceCycle]
  -- the runs of `R2`
  let χ : β ⊕ (α × F) → Prop := fun g => ∃ e, g = Sum.inl e
  have hends : R2.edges = [] ∨ EndsCross χ R2.edges := by
    refine ends_cross_of R2 ?_
    intro g x' hl
    rcases g with e | ⟨b, f⟩
    · exact ⟨e, rfl⟩
    · exfalso
      obtain ⟨-, x'', y'', -, -, hyb⟩ := (PieceSubst.isLink_inr_iff b f x' _).mp hl
      simp at hyb
  have hR2nd : R2.edges.Nodup := hR2p.edges_nodup
  have hdisj : ∀ (x : α ⊕ (α × W)) (a b : α), x ∈ pole a → x ∈ pole b → a = b := by
    intro x a b ha hb
    obtain ⟨w, rfl⟩ := mem_pole.mp ha
    obtain ⟨w', hw'⟩ := mem_pole.mp hb
    simp only [Sum.inr.injEq, Prod.mk.injEq] at hw'
    exact hw'.1
  have hcross_out : ∀ (g : β ⊕ (α × F)) (x y : α ⊕ (α × W)), χ g →
      (pieceSubst B S Q att hatt).IsLink g x y → ∀ a, ¬ InsideEdge (pieceSubst B S Q att hatt) (pole a) g := by
    intro g x y hg hl a
    obtain ⟨e, rfl⟩ := hg
    exact inl_link_not_inside (a := a) hl
  have hpiece : ∀ g, g ∈ E(pieceSubst B S Q att hatt) → ¬ χ g →
      ∃ b, InsideEdge (pieceSubst B S Q att hatt) (pole b) g := by
    intro g _ hng
    rcases g with e | ⟨b, f⟩
    · exact absurd ⟨e, rfl⟩ hng
    · exact ⟨b, inr_link_inside f⟩
  have hruns : RunsOdd χ R2.edges := by
    intro A r c L' hL hA hr hc
    by_cases hrne : r = []
    · -- two cross edges meet at a vertex of a piece, or at the far end of `e0`: impossible
      exfalso
      subst hrne
      simp only [List.nil_append] at hL
      rcases hA with hA0 | hAc
      · subst hA0
        simp only [List.nil_append] at hL
        obtain ⟨e', rfl⟩ := hc
        obtain ⟨zc, hc', -, -, -⟩ := Graph.Walk.exists_cons_of_edges_cons R2 hL
        have hcn : ¬ InsideEdge (pieceSubst B S Q att hatt) (pole a0) (Sum.inl e') :=
          inl_link_not_inside (a := a0) hc'
        have hzn : ¬ InsideEdge (pieceSubst B S Q att hatt) (pole a0) (Sum.inl e0) :=
          inl_link_not_inside (a := a0) hz
        have hEq : Sum.inl e' = Sum.inl e0 :=
          termInj_pole ha0S (hinj a0 ha0S) z hz_pole (Sum.inl e') (Sum.inl e0) ⟨zc, hc'⟩
            ⟨Sum.inl u, hz.symm⟩ hcn hzn
        apply hR2not
        rw [hL]
        exact List.mem_cons.mpr (Or.inl hEq.symm)
      · obtain ⟨A₀, cA, hAs, hcA⟩ := endsCross_split hAc
        obtain ⟨ea, rfl⟩ := hcA
        obtain ⟨ec, rfl⟩ := hc
        subst hAs
        have hL' : R2.edges = A₀ ++ Sum.inl ea :: (Sum.inl ec :: L') := by
          rw [hL]; simp
        obtain ⟨zA, zc, P₁, hA', P₂, hP, -, hP₂⟩ :=
          Graph.Walk.split_at_edge R2 A₀ (Sum.inl ec :: L') (Sum.inl ea) hL'
        obtain ⟨zd, hc', Q', hPeq, -⟩ := Graph.Walk.exists_cons_of_edges_cons P₂ hP₂
        have hzc_tails : zc ∈ R2.tails := by
          rw [hP, hPeq]
          simp [Graph.Walk.tails_append_split, Graph.Walk.tails]
        have hnd : (Sum.inl u :: R2.tails).Nodup := C2.simple
        have hzc_ne : zc ≠ Sum.inl u := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hzc_tails)
        have hV : zc ∈ V(pieceSubst B S Q att hatt) := hc'.left_mem
        obtain ⟨a, haS, hzcP⟩ : ∃ a ∈ S, zc ∈ pole a :=
          (vertex_cover hkept hV).resolve_left hzc_ne
        have hEq : Sum.inl ea = Sum.inl ec :=
          termInj_pole haS (hinj a haS) zc hzcP (Sum.inl ea) (Sum.inl ec) ⟨zA, hA'.symm⟩
            ⟨zd, hc'⟩ (inl_link_not_inside (a := a) hA') (inl_link_not_inside (a := a) hc')
        have hnd2 : (A₀ ++ Sum.inl ea :: (Sum.inl ec :: L')).Nodup := by
          rw [← hL']; exact hR2nd
        exact (List.nodup_cons.mp (List.nodup_middle.mp hnd2)).1 (by rw [hEq]; simp)
    · refine ⟨hrne, ?_⟩
      have hA' : EndsCross χ (Sum.inl e0 :: A) := by
        rcases hA with hA0 | hAc
        · subst hA0
          exact ⟨Sum.inl e0, rfl, ⟨e0, rfl⟩⟩
        · obtain ⟨a', ha', hχ'⟩ := hAc
          exact ⟨a', by simp [List.getLast?_cons, ha'], hχ'⟩
      obtain ⟨A₀, cA, hAs, hcA⟩ := endsCross_split hA'
      have hWe : C2.walk.edges = A₀ ++ cA :: (r ++ c :: L') := by
        have h1 : C2.walk.edges = (Sum.inl e0 :: A) ++ (r ++ c :: L') := by
          show Sum.inl e0 :: R2.edges = _
          rw [hL]
          rfl
        rw [h1, hAs]
        simp
      obtain ⟨a, t, u', R, c₁, c₂, hB, hRe⟩ :=
        block_of_run (X := pieceSubst B S Q att hatt) (cross := χ) (Pl := fun a => pole a)
          hdisj (fun _ => crossOut_pole) hcross_out hpiece C2.walk A₀ cA c L' r hWe hcA hc hr hrne
      have htV : t ∈ V(pieceSubst B S Q att hatt) := by
        obtain ⟨a', w', h₁, -⟩ := hB
        exact h₁.right_mem
      have htP : t ∈ pole a := hB.vert t (Graph.Walk.start_mem_vertices R)
      have haS : a ∈ S := pole_mem_S htV htP
      have hbase : (D'.cycles i).base ∉ pole a := by
        rw [hD'i]
        intro h
        obtain ⟨w, hw⟩ := mem_pole.mp h
        cases hw
      have hOut : outWalk (pole a) D' i = C2 := by
        rw [outWalk_eq_of_base_out hbase]
        exact hD'i
      have hB' : IsBlock (pieceSubst B S Q att hatt) (pole a) (outWalk (pole a) D' i).walk R c₁ c₂ := by
        rw [hOut]; exact hB
      have hodd_R := piece_blocks_odd haS (hdeg a (by rw [hS] at haS; exact haS.1)) (hinj a haS)
        (hodd a haS) D' i R c₁ c₂ hB'
      rw [Graph.Walk.length_eq_edges_length, hRe] at hodd_R
      exact hodd_R
  have hAlt := altOdd_of_runsOdd R2.edges.length R2.edges le_rfl hends hruns
  have heven : Even R2.edges.length := hAlt.even_length
  have hC2 : Even C2.walk.length := by
    have := D'.even i
    rw [hD'i] at this
    exact this
  have hC2len : C2.walk.length = R2.edges.length + 1 := by
    rw [← Graph.Walk.length_eq_edges_length R2]
    simp [C2, closedCycle]
  rw [hC2len] at hC2
  exact (Nat.even_add_one.mp hC2) heven

end PoleNoEcd

end Graph
