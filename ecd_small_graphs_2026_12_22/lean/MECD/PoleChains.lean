module

public import MECD.ConnectivityPaper
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Cubic.Multigraph.OfSimpleGraphView

@[expose] public section

/-!
# Published constructions obtained by vertex substitution

The graphs of Macajova and Mazak (doubled cycle, all vertices but one replaced by `K_5` minus a
vertex), the chain poles `F_n` of Liu, Cui and Wang, and their substitution into `K_{4,4}`.
-/

namespace MECD.PoleChains

open Graph

/-- The cycle on `n + 1` vertices with every edge doubled. -/
def doubledCycle (n : ℕ) : Graph (Fin (n + 1)) (Fin (n + 1) × Bool) where
  vertexSet := Set.univ
  IsLink e x y := (x = e.1 ∧ y = e.1 + 1) ∨ (x = e.1 + 1 ∧ y = e.1)
  isLink_symm := by
    intro e _
    exact ⟨fun _ _ h => h.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro e x y u v h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  left_mem_of_isLink := fun _ _ _ _ => Set.mem_univ _

/-- Every simple graph, viewed as a multigraph, is simple. -/
instance instSimpleOfSimpleGraph {V : Type*} (G : SimpleGraph V) : (ofSimpleGraph G).Simple where
  not_isLoopAt e x hl := ofSimpleGraph_not_isLoopAt G e x hl
  eq_of_isLink := by
    intro e f x y h1 h2
    exact h1.1.trans h2.1.symm

/-- The degree of a vertex of `ofSimpleGraph G` is the number of its neighbours. -/
theorem degree_ofSimpleGraph_eq_ncard {V : Type*} (G : SimpleGraph V) (x : V) :
    (ofSimpleGraph G).degree x = {y | G.Adj x y}.ncard := by
  rw [← MECD.ncard_inc_eq_degree]
  have hset : {e : Sym2 V | (ofSimpleGraph G).Inc e x} = (fun y => s(x, y)) '' {y | G.Adj x y} := by
    ext e
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨rfl, he⟩ := hy
      exact ⟨y, (SimpleGraph.mem_edgeSet G).mp he, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, rfl, (SimpleGraph.mem_edgeSet G).mpr hy⟩
  rw [hset, Set.ncard_image_of_injective _ (fun y y' h => Sym2.congr_right.mp h)]

/-- A vertex with exactly four incidences whose terminal map is injective on the incidences
takes every value of `Fin 4`. -/
theorem terminals_eq_univ_of_degree_four {β : Type*} {G : Graph α β} [G.Loopless] {a : α}
    (hdeg : G.degree a = 4) (f : β → Fin 4)
    (hinj : Set.InjOn f {e | G.Inc e a}) :
    {w | ∃ e, G.Inc e a ∧ f e = w} = Set.univ := by
  have hcard : {e | G.Inc e a}.ncard = 4 := (MECD.ncard_inc_eq_degree a).trans hdeg
  have himg : f '' {e | G.Inc e a} = Set.univ := by
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    rw [hinj.ncard_image, hcard, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  ext w
  constructor
  · rintro ⟨e, he, rfl⟩
    trivial
  · intro _
    have hw : w ∈ f '' {e | G.Inc e a} := by rw [himg]; trivial
    obtain ⟨e, he, hfe⟩ := hw
    exact ⟨e, he, hfe⟩

/-- The incidences of a loopless vertex of degree four, in `Fin 4`-indexed form, are unique over each
value of an injective-on-incidences terminal map. -/
theorem fiber_ncard_eq_one {β : Type*} {G : Graph α β} [G.Loopless] {a : α}
    (hdeg : G.degree a = 4) (f : β → Fin 4)
    (hinj : Set.InjOn f {e | G.Inc e a}) (w : Fin 4) :
    {e | G.Inc e a ∧ f e = w}.ncard = 1 := by
  have hcard : {e | G.Inc e a}.ncard = 4 := (MECD.ncard_inc_eq_degree a).trans hdeg
  have hsurj : w ∈ f '' {e | G.Inc e a} := by
    have himg : f '' {e | G.Inc e a} = Set.univ := by
      apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
      rw [hinj.ncard_image, hcard, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [himg]; trivial
  obtain ⟨e0, he0, hfe0⟩ := hsurj
  rw [Set.ncard_eq_one]
  refine ⟨e0, ?_⟩
  ext e
  constructor
  · rintro ⟨he, hfe⟩
    rw [Set.mem_singleton_iff]
    exact hinj he he0 (hfe.trans hfe0.symm)
  · intro h
    rw [Set.mem_singleton_iff] at h
    subst h
    exact ⟨he0, hfe0⟩

theorem doubledCycle_isLink {n : ℕ} (e : Fin (n + 1) × Bool) (x y : Fin (n + 1)) :
    (doubledCycle n).IsLink e x y ↔ (x = e.1 ∧ y = e.1 + 1) ∨ (x = e.1 + 1 ∧ y = e.1) :=
  Iff.rfl

theorem fin_add_one_ne_self {n : ℕ} (hn : 1 ≤ n) (a : Fin (n + 1)) : a + 1 ≠ a := by
  intro h
  have h1 : (1 : Fin (n + 1)) = 0 := by simpa using h
  have h2 := congrArg Fin.val h1
  simp at h2
  omega

theorem doubledCycle_loopless {n : ℕ} (hn : 1 ≤ n) : (doubledCycle n).Loopless := by
  refine ⟨fun e x h => ?_⟩
  rcases (doubledCycle_isLink e x x).mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact fin_add_one_ne_self hn e.1 (h2.symm.trans h1)
  · exact fin_add_one_ne_self hn e.1 (h1.symm.trans h2)

theorem doubledCycle_inc_iff {n : ℕ} (e : Fin (n + 1) × Bool) (a : Fin (n + 1)) :
    (doubledCycle n).Inc e a ↔ e.1 = a ∨ e.1 + 1 = a := by
  constructor
  · rintro ⟨y, hy⟩
    rcases (doubledCycle_isLink e a y).mp hy with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1.symm
    · exact Or.inr h1.symm
  · rintro (h | h)
    · exact ⟨e.1 + 1, (doubledCycle_isLink e a _).mpr (Or.inl ⟨h.symm, rfl⟩)⟩
    · exact ⟨e.1, (doubledCycle_isLink e a _).mpr (Or.inr ⟨h.symm, rfl⟩)⟩

/-- The doubled cycle on `n + 1 ≥ 2` vertices is four-regular. -/
theorem doubledCycle_degree {n : ℕ} (hn : 1 ≤ n) (a : Fin (n + 1)) :
    (doubledCycle n).degree a = 4 := by
  let _ := doubledCycle_loopless hn
  rw [← MECD.ncard_inc_eq_degree]
  have hne : a ≠ a - 1 := by
    intro h
    apply fin_add_one_ne_self hn (a - 1)
    rw [sub_add_cancel]
    exact h
  have hset : {e : Fin (n + 1) × Bool | (doubledCycle n).Inc e a} =
      {(a, false), (a, true), (a - 1, false), (a - 1, true)} := by
    ext ⟨x, b⟩
    cases b <;> simp [doubledCycle_inc_iff, eq_sub_iff_add_eq]
  rw [hset, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair]
  · simp
  · simp [hne]
  · simp [hne]

/-- Macajova and Mazak: replacing every vertex of a doubled cycle except one by `K_5` minus a vertex
gives a graph without an ecd, for every bijective attachment of the four edges. -/
theorem doubledCycle_substitution_noECD {n : ℕ} (hn : 1 ≤ n) (u : Fin (n + 1))
    (att : Fin (n + 1) → Fin (n + 1) × Bool → Fin 4)
    (hatt : ∀ a ≠ u, ∀ e f, (doubledCycle n).Inc e a → (doubledCycle n).Inc f a →
      att a e = att a f → e = f) :
    ¬ Nonempty (EvenCycleDecomposition (pieceSubst (doubledCycle n) {a | a ≠ u}
      (fun _ => ofSimpleGraph (⊤ : SimpleGraph (Fin 4))) att (fun _ _ _ _ => Set.mem_univ _))) := by
  let _ := doubledCycle_loopless hn
  have hS : ({a | a ≠ u} : Set (Fin (n + 1))) = {a | a ∈ V(doubledCycle n) ∧ a ≠ u} := by
    ext a
    exact ⟨fun h => ⟨Set.mem_univ a, h⟩, fun h => h.2⟩
  have hK4 : ∀ x y : Fin 4, x ≠ y → ∃ e, (ofSimpleGraph (⊤ : SimpleGraph (Fin 4))).IsLink e x y :=
    fun x y hxy => ⟨s(x, y), rfl, (SimpleGraph.mem_edgeSet _).mpr ((SimpleGraph.top_adj x y).mpr hxy)⟩
  have hno := Graph.PoleNoEcd.no_ecd (doubledCycle n) (Set.mem_univ u)
    (fun v _ => doubledCycle_degree hn v) hS
    (Q := fun _ => ofSimpleGraph (⊤ : SimpleGraph (Fin 4))) (att := att)
    (hatt := fun _ _ _ _ => Set.mem_univ _)
    (fun a ha e e' he he' h => hatt a ha e e' he he' h)
    (fun a ha => by
      have ha' : a ≠ u := ha
      have hinjOn : Set.InjOn (att a) {e | (doubledCycle n).Inc e a} := by
        intro e he f hf h
        exact hatt a ha' e f he hf h
      rw [terminals_eq_univ_of_degree_four (doubledCycle_degree hn a) (att a) hinjOn]
      exact MECD.hasOddPassage_of_k4 hK4)
  rintro ⟨D⟩
  exact hno.false D

/-- The chain of `n` copies of `K_5` minus a vertex: copy `i` is a `K_4` on `(i, 0), ..., (i, 3)`,
and the vertices 2, 3 of a copy are joined to the vertices 0, 1 of the next one. -/
def chain (n : ℕ) : SimpleGraph (Fin n × Fin 4) where
  Adj x y := (x.1 = y.1 ∧ x.2 ≠ y.2) ∨
    (y.1.val = x.1.val + 1 ∧ x.2.val = y.2.val + 2) ∨
    (x.1.val = y.1.val + 1 ∧ y.2.val = x.2.val + 2)
  symm := ⟨by
    rintro x y (h | h | h)
    · exact Or.inl ⟨h.1.symm, h.2.symm⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨by
    rintro x (h | h | h)
    · exact h.2 rfl
    · omega
    · omega⟩

/-- The four vertices of the chain with a dangling edge. -/
def chainTerminals (n : ℕ) : Set (Fin n × Fin 4) :=
  {x | (x.1.val = 0 ∧ x.2.val < 2) ∨ (x.1.val + 1 = n ∧ 2 ≤ x.2.val)}

/-- Odd passage of the pole `K_4` at the terminals of a vertex of degree four with injective
terminal map. -/
theorem hasOddPassage_top_fin4 :
    MECD.HasOddPassage (ofSimpleGraph (⊤ : SimpleGraph (Fin 4))) Set.univ :=
  MECD.hasOddPassage_of_k4 (fun x y hxy =>
    ⟨s(x, y), rfl, (SimpleGraph.mem_edgeSet _).mpr ((SimpleGraph.top_adj x y).mpr hxy)⟩)

theorem hasOddPassage_top_fin4_terminals {α β : Type*} {G : Graph α β} [G.Loopless] {a : α}
    (hdeg : G.degree a = 4) (f : β → Fin 4) (hinj : Set.InjOn f {e | G.Inc e a}) :
    MECD.HasOddPassage (ofSimpleGraph (⊤ : SimpleGraph (Fin 4))) {w | ∃ e, G.Inc e a ∧ f e = w} := by
  rw [terminals_eq_univ_of_degree_four hdeg f hinj]
  exact hasOddPassage_top_fin4

/-- The complement of a point in a finite type has `m - 1` elements. -/
theorem ncard_fin_neighbours {m : ℕ} (x : Fin m) : {y : Fin m | x ≠ y}.ncard = m - 1 := by
  have h : {y : Fin m | x ≠ y} = Set.univ \ {x} := by
    ext y
    simp [eq_comm]
  rw [h, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ x), Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- Every vertex of `ofSimpleGraph (⊤ : SimpleGraph (Fin m))` has degree `m - 1`. -/
theorem degree_top_fin {m : ℕ} (x : Fin m) :
    (ofSimpleGraph (⊤ : SimpleGraph (Fin m))).degree x = m - 1 := by
  rw [degree_ofSimpleGraph_eq_ncard]
  simp only [SimpleGraph.top_adj]
  exact ncard_fin_neighbours x

/-! ### The closure of the chain: the doubled cycle with every vertex but `0` replaced by `K_4` -/

theorem pieceEndpoint_mem {α β W : Type*} {S : Set α} {att : α → β → W} {a : α} (e : β)
    (ha : a ∈ S) : pieceEndpoint S att a e = Sum.inr (a, att a e) := by
  unfold pieceEndpoint
  simp [ha]

theorem pieceEndpoint_not_mem {α β W : Type*} {S : Set α} {att : α → β → W} {a : α} (e : β)
    (ha : a ∉ S) : pieceEndpoint S att a e = Sum.inl a := by
  unfold pieceEndpoint
  simp [ha]

theorem pieceEndpoint_eq_imp {α β W : Type*} {S : Set α} {att : α → β → W} {a b : α} {e : β}
    (h : pieceEndpoint S att a e = pieceEndpoint S att b e) : a = b := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · rw [pieceEndpoint_mem e ha, pieceEndpoint_mem e hb] at h
    exact congrArg Prod.fst (Sum.inr_injective h)
  · rw [pieceEndpoint_mem e ha, pieceEndpoint_not_mem e hb] at h
    exact absurd h (by simp)
  · rw [pieceEndpoint_not_mem e ha, pieceEndpoint_mem e hb] at h
    exact absurd h (by simp)
  · rw [pieceEndpoint_not_mem e ha, pieceEndpoint_not_mem e hb] at h
    exact Sum.inl_injective h

/-- The attachment of the doubled cycle used by the closure: the edge `(a, b)` meets `a` at the
terminal `2 + b` and `a + 1` at the terminal `b`. -/
def closureAtt (n : ℕ) (a : Fin (n + 1)) (e : Fin (n + 1) × Bool) : Fin 4 :=
  if e.1 = a then (if e.2 then 3 else 2) else (if e.2 then 1 else 0)

/-- The closure of the chain: the doubled cycle with every vertex but `0` replaced by `K_4`. -/
noncomputable abbrev closureGraph (n : ℕ) : Graph (Fin (n + 1) ⊕ (Fin (n + 1) × Fin 4))
    ((Fin (n + 1) × Bool) ⊕ (Fin (n + 1) × Sym2 (Fin 4))) :=
  pieceSubst (doubledCycle n) {a : Fin (n + 1) | a ≠ 0}
    (fun _ => ofSimpleGraph (⊤ : SimpleGraph (Fin 4))) (closureAtt n) (fun _ _ _ _ => Set.mem_univ _)

theorem closureAtt_injOn {n : ℕ} (a : Fin (n + 1)) (e f : Fin (n + 1) × Bool)
    (he : (doubledCycle n).Inc e a) (hf : (doubledCycle n).Inc f a)
    (h : closureAtt n a e = closureAtt n a f) : e = f := by
  obtain ⟨e1, e2⟩ := e
  obtain ⟨f1, f2⟩ := f
  simp only [doubledCycle_inc_iff] at he hf
  simp only [closureAtt] at h
  by_cases h1 : e1 = a <;> by_cases h2 : f1 = a
  · simp only [h1, h2, ↓reduceIte] at h
    have hb : e2 = f2 := by
      cases e2 <;> cases f2 <;> simp_all
    exact Prod.ext (h1.trans h2.symm) hb
  · simp only [h1, h2, ↓reduceIte] at h
    cases e2 <;> cases f2 <;> simp at h
  · simp only [h1, h2, ↓reduceIte] at h
    cases e2 <;> cases f2 <;> simp at h
  · simp only [h1, h2, ↓reduceIte] at h
    have he' : e1 + 1 = a := he.resolve_left h1
    have hf' : f1 + 1 = a := hf.resolve_left h2
    have hef : e1 = f1 := add_right_cancel (he'.trans hf'.symm)
    have hb : e2 = f2 := by
      cases e2 <;> cases f2 <;> simp_all
    exact Prod.ext hef hb

theorem closureGraph_not_isLoopAt {n : ℕ} (hn : 1 ≤ n)
    (e : (Fin (n + 1) × Bool) ⊕ (Fin (n + 1) × Sym2 (Fin 4)))
    (x : Fin (n + 1) ⊕ (Fin (n + 1) × Fin 4)) : ¬ (closureGraph n).IsLoopAt e x := by
  let _ := doubledCycle_loopless hn
  intro h
  rcases e with e0 | ⟨a, f⟩
  · obtain ⟨p, q, hpq, hp, hq⟩ := (PieceSubst.isLink_inl_iff e0 x x).mp h
    have hpq' : p = q := pieceEndpoint_eq_imp (hp.symm.trans hq)
    subst hpq'
    exact Graph.not_isLoopAt (doubledCycle n) e0 p hpq
  · obtain ⟨-, x', y', hl, hx, hy⟩ := (PieceSubst.isLink_inr_iff a f x x).mp h
    have hxy : x' = y' := (Prod.mk.inj (Sum.inr_injective (hx.symm.trans hy))).2
    subst hxy
    exact Graph.not_isLoopAt (ofSimpleGraph (⊤ : SimpleGraph (Fin 4))) f x' hl

theorem closureGraph_loopless {n : ℕ} (hn : 1 ≤ n) : (closureGraph n).Loopless :=
  ⟨closureGraph_not_isLoopAt hn⟩

theorem closure_inc_inl_zero {n : ℕ} (e : Fin (n + 1) × Bool) :
    (closureGraph n).Inc (Sum.inl e) (Sum.inl 0) ↔ (doubledCycle n).Inc e 0 := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨p, q, hpq, hp, -⟩ := (PieceSubst.isLink_inl_iff e _ y).mp hy
    have hp0 : p = 0 := (Graph.PoleNoEcd.pieceEndpoint_inl hp.symm).1
    subst hp0
    exact ⟨q, hpq⟩
  · rintro ⟨b, hb⟩
    refine ⟨pieceEndpoint _ (closureAtt n) b e,
      (PieceSubst.isLink_inl_iff e _ _).mpr ⟨0, b, hb, ?_, rfl⟩⟩
    rw [pieceEndpoint_not_mem e (by simp)]

theorem closure_inc_inl_zero_set (n : ℕ) :
    {x : (Fin (n + 1) × Bool) ⊕ (Fin (n + 1) × Sym2 (Fin 4)) |
      (closureGraph n).Inc x (Sum.inl 0)} =
      Sum.inl '' {e : Fin (n + 1) × Bool | (doubledCycle n).Inc e 0} := by
  ext x
  rcases x with e | ⟨a, f⟩
  · constructor
    · intro h
      exact ⟨e, (closure_inc_inl_zero e).mp h, rfl⟩
    · rintro ⟨e', he', h⟩
      obtain rfl := Sum.inl.inj h
      exact (closure_inc_inl_zero e').mpr he'
  · constructor
    · rintro ⟨y, hy⟩
      obtain ⟨-, x', y', -, hx, -⟩ := (PieceSubst.isLink_inr_iff a f _ y).mp hy
      exact absurd hx (by simp)
    · rintro ⟨e', -, h⟩
      exact absurd h (by simp)

theorem closure_degree_inl {n : ℕ} (hn : 1 ≤ n) : (closureGraph n).degree (Sum.inl 0) = 4 := by
  let _ := closureGraph_loopless hn
  let _ := doubledCycle_loopless hn
  rw [← MECD.ncard_inc_eq_degree, closure_inc_inl_zero_set,
    Set.ncard_image_of_injective _ Sum.inl_injective, MECD.ncard_inc_eq_degree,
    doubledCycle_degree hn]

theorem inc_inr_inr {n : ℕ} {a b : Fin (n + 1)} (ha : a ≠ 0) (f : Sym2 (Fin 4)) (w : Fin 4) :
    (closureGraph n).Inc (Sum.inr (b, f)) (Sum.inr (a, w)) ↔
      b = a ∧ (ofSimpleGraph (⊤ : SimpleGraph (Fin 4))).Inc f w := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨-, x', y', hl, hx, -⟩ := (PieceSubst.isLink_inr_iff b f _ y).mp hy
    simp only [Sum.inr.injEq, Prod.mk.injEq] at hx
    obtain ⟨hab, hwx⟩ := hx
    subst hab
    subst hwx
    exact ⟨rfl, y', hl⟩
  · rintro ⟨rfl, y, hy⟩
    exact ⟨Sum.inr (b, y), (PieceSubst.isLink_inr_iff b f _ _).mpr ⟨ha, w, y, hy, rfl, rfl⟩⟩

theorem closure_inc_inr_set {n : ℕ} {a : Fin (n + 1)} (ha : a ≠ 0) (w : Fin 4) :
    {x : (Fin (n + 1) × Bool) ⊕ (Fin (n + 1) × Sym2 (Fin 4)) |
        (closureGraph n).Inc x (Sum.inr (a, w))} =
      Sum.inl '' {e : Fin (n + 1) × Bool | (doubledCycle n).Inc e a ∧ closureAtt n a e = w} ∪
        (fun f => (Sum.inr (a, f) : (Fin (n + 1) × Bool) ⊕ (Fin (n + 1) × Sym2 (Fin 4))))
          '' {f : Sym2 (Fin 4) | (ofSimpleGraph (⊤ : SimpleGraph (Fin 4))).Inc f w} := by
  have ha' : a ∈ ({a : Fin (n + 1) | a ≠ 0} : Set (Fin (n + 1))) := ha
  ext x
  rcases x with e | ⟨b, f⟩
  · constructor
    · intro h
      exact Or.inl ⟨e, (PoleSubstSpec.inc_inl_iff (a := a) ha').mp h, rfl⟩
    · rintro (⟨e', he', h⟩ | ⟨f', -, h⟩)
      · obtain rfl := Sum.inl.inj h
        exact (PoleSubstSpec.inc_inl_iff (a := a) ha').mpr he'
      · exact absurd h (by simp)
  · constructor
    · intro h
      obtain ⟨hb, hK⟩ := (inc_inr_inr ha f w).mp h
      subst hb
      exact Or.inr ⟨f, hK, rfl⟩
    · rintro (⟨e', -, h⟩ | ⟨f', hf', h⟩)
      · exact absurd h (by simp)
      · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact (inc_inr_inr ha f' w).mpr ⟨rfl, hf'⟩

theorem closure_degree_inr {n : ℕ} (hn : 1 ≤ n) {a : Fin (n + 1)} (ha : a ≠ 0) (w : Fin 4) :
    (closureGraph n).degree (Sum.inr (a, w)) = 4 := by
  let _ := closureGraph_loopless hn
  let _ := doubledCycle_loopless hn
  rw [← MECD.ncard_inc_eq_degree, closure_inc_inr_set ha w]
  have hdisj : Disjoint
      (Sum.inl '' {e : Fin (n + 1) × Bool | (doubledCycle n).Inc e a ∧ closureAtt n a e = w})
      ((fun f => (Sum.inr (a, f) : (Fin (n + 1) × Bool) ⊕ (Fin (n + 1) × Sym2 (Fin 4)))) ''
        {f : Sym2 (Fin 4) | (ofSimpleGraph (⊤ : SimpleGraph (Fin 4))).Inc f w}) := by
    rw [Set.disjoint_left]
    rintro x ⟨e, -, rfl⟩ ⟨f, -, h⟩
    exact absurd h (by simp)
  rw [Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ (fun f f' h => by simpa using h)]
  have hfib : {e : Fin (n + 1) × Bool | (doubledCycle n).Inc e a ∧ closureAtt n a e = w}.ncard = 1 :=
    fiber_ncard_eq_one (doubledCycle_degree hn a) (closureAtt n a)
      (fun e he f hf h => closureAtt_injOn a e f he hf h) w
  rw [hfib, MECD.ncard_inc_eq_degree, degree_top_fin w]

theorem closure_vertex_inl {n : ℕ} (a : Fin (n + 1)) :
    (Sum.inl a : Fin (n + 1) ⊕ (Fin (n + 1) × Fin 4)) ∈ V(closureGraph n) ↔ a = 0 := by
  show (a ∈ Set.univ ∧ a ∉ {a : Fin (n + 1) | a ≠ 0}) ↔ a = 0
  simp

theorem closure_vertex_inr {n : ℕ} {a : Fin (n + 1)} (ha : a ≠ 0) (w : Fin 4) :
    (Sum.inr (a, w) : Fin (n + 1) ⊕ (Fin (n + 1) × Fin 4)) ∈ V(closureGraph n) :=
  ⟨(ha : a ∈ ({a : Fin (n + 1) | a ≠ 0} : Set (Fin (n + 1)))), Set.mem_univ w⟩

theorem closure_neighbours_zero {n : ℕ} (hn : 1 ≤ n) :
    {v | (closureGraph n).Adj (Sum.inl 0) v} =
      {Sum.inr (1, 0), Sum.inr (1, 1), Sum.inr (Fin.last n, 2), Sum.inr (Fin.last n, 3)} := by
  have h01 : (0 : Fin (n + 1)) ≠ 1 := by
    intro h
    have h2 := congrArg Fin.val h
    simp at h2
    omega
  have hlast : Fin.last n ≠ 0 := by
    intro h
    have h2 := congrArg Fin.val h
    simp at h2
    omega
  have hz : (0 : Fin (n + 1)) ∉ ({a : Fin (n + 1) | a ≠ 0} : Set (Fin (n + 1))) := fun h => h rfl
  have hl : (0 : Fin (n + 1)) = Fin.last n + 1 := (Fin.last_add_one n).symm
  have hone : (1 : Fin (n + 1)) ∈ ({a : Fin (n + 1) | a ≠ 0} : Set (Fin (n + 1))) := h01.symm
  have hlastS : Fin.last n ∈ ({a : Fin (n + 1) | a ≠ 0} : Set (Fin (n + 1))) := hlast
  ext v
  constructor
  · rintro ⟨e, he⟩
    rcases e with e | ⟨a, f⟩
    · obtain ⟨p, q, hpq, hp, hq⟩ := (PieceSubst.isLink_inl_iff e _ _).mp he
      have hp0 : p = 0 := (Graph.PoleNoEcd.pieceEndpoint_inl hp.symm).1
      subst hp0
      obtain ⟨x, f⟩ := e
      have hpq' : (0 = x ∧ q = x + 1) ∨ (0 = x + 1 ∧ q = x) :=
        (doubledCycle_isLink (x, f) 0 q).mp hpq
      rcases hpq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1
        subst h2
        rw [hq, zero_add, pieceEndpoint_mem _ hone]
        cases f <;> simp [closureAtt, h01]
      · have hx : x = Fin.last n := add_right_cancel (h1.symm.trans hl)
        subst hx
        subst h2
        rw [hq, pieceEndpoint_mem _ hlastS]
        cases f <;> simp [closureAtt]
    · obtain ⟨-, x', y', -, hx, -⟩ := (PieceSubst.isLink_inr_iff a f _ v).mp he
      exact absurd hx (by simp)
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨Sum.inl ((0 : Fin (n + 1)), false), (PieceSubst.isLink_inl_iff _ _ _).mpr ⟨0, 1,
        (doubledCycle_isLink ((0 : Fin (n + 1)), false) 0 1).mpr (Or.inl ⟨rfl, (zero_add 1).symm⟩),
        (pieceEndpoint_not_mem _ hz).symm, by rw [pieceEndpoint_mem _ hone]; simp [closureAtt, h01]⟩⟩
    · exact ⟨Sum.inl ((0 : Fin (n + 1)), true), (PieceSubst.isLink_inl_iff _ _ _).mpr ⟨0, 1,
        (doubledCycle_isLink ((0 : Fin (n + 1)), true) 0 1).mpr (Or.inl ⟨rfl, (zero_add 1).symm⟩),
        (pieceEndpoint_not_mem _ hz).symm, by rw [pieceEndpoint_mem _ hone]; simp [closureAtt, h01]⟩⟩
    · exact ⟨Sum.inl (Fin.last n, false), (PieceSubst.isLink_inl_iff _ _ _).mpr ⟨0, Fin.last n,
        (doubledCycle_isLink (Fin.last n, false) 0 (Fin.last n)).mpr (Or.inr ⟨hl, rfl⟩),
        (pieceEndpoint_not_mem _ hz).symm, by rw [pieceEndpoint_mem _ hlastS]; simp [closureAtt]⟩⟩
    · exact ⟨Sum.inl (Fin.last n, true), (PieceSubst.isLink_inl_iff _ _ _).mpr ⟨0, Fin.last n,
        (doubledCycle_isLink (Fin.last n, true) 0 (Fin.last n)).mpr (Or.inr ⟨hl, rfl⟩),
        (pieceEndpoint_not_mem _ hz).symm, by rw [pieceEndpoint_mem _ hlastS]; simp [closureAtt]⟩⟩

theorem closure_neighbours_zero_card {n : ℕ} (hn : 1 ≤ n) :
    {v | (closureGraph n).Adj (Sum.inl 0) v}.ncard = 4 := by
  rw [closure_neighbours_zero hn]
  rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
    Set.ncard_pair (by simp)]

/-! ### Transport of two-path even-cycle partitions along edge-correspondences -/

/-- Edges of a walk are edges of the graph. -/
theorem walk_edge_mem {α β : Type*} {G : Graph α β} {x y : α} (p : G.Walk x y) {e : β}
    (he : e ∈ p.edges) : e ∈ E(G) := by
  induction p with
  | nil => simp [Graph.Walk.edges] at he
  | cons f h p ih =>
    simp only [Graph.Walk.edges, List.mem_cons] at he
    rcases he with rfl | he
    · exact h.edge_mem
    · exact ih he

/-- A link-preserving edge map sends edges to edges. -/
theorem edge_image_mem {α β α' β' : Type*} {G : Graph α β} {G' : Graph α' β'}
    {vf : α → α'} {ef : β → β'}
    (hmap : ∀ e x y, G.IsLink e x y → G'.IsLink (ef e) (vf x) (vf y)) {e : β} (he : e ∈ E(G)) :
    ef e ∈ E(G') := by
  obtain ⟨x, y, h⟩ := exists_isLink_of_mem_edgeSet he
  exact (hmap e x y h).edge_mem

/-- Push an elementary cycle along a link-preserving pair of maps, injective on vertices and on
the edges of the source. -/
def cycleMapOn {α β α' β' : Type*} {G : Graph α β} {G' : Graph α' β'} (vf : α → α')
    (ef : β → β') (hmap : ∀ e x y, G.IsLink e x y → G'.IsLink (ef e) (vf x) (vf y))
    (hvf : Function.Injective vf) (hef : Set.InjOn ef E(G))
    (C : Graph.Walk.Cycle (G := G)) : Graph.Walk.Cycle (G := G') where
  base := vf C.base
  walk := Graph.Walk.mapHom vf ef hmap C.walk
  nonempty := by
    rw [Graph.Walk.length_mapHom]
    exact C.nonempty
  trail := by
    unfold Graph.Walk.IsTrail
    rw [Graph.Walk.edges_mapHom]
    exact List.Nodup.map_on (fun _ hx _ hy h => hef (walk_edge_mem C.walk hx)
      (walk_edge_mem C.walk hy) h) C.trail
  simple := by
    rw [Graph.Walk.tails_mapHom]
    exact List.Nodup.map hvf C.simple

theorem cycleMapOn_edges {α β α' β' : Type*} {G : Graph α β} {G' : Graph α' β'} (vf : α → α')
    (ef : β → β') (hmap : ∀ e x y, G.IsLink e x y → G'.IsLink (ef e) (vf x) (vf y))
    (hvf : Function.Injective vf) (hef : Set.InjOn ef E(G))
    (C : Graph.Walk.Cycle (G := G)) :
    (cycleMapOn vf ef hmap hvf hef C).walk.edges = C.walk.edges.map ef :=
  Graph.Walk.edges_mapHom vf ef hmap C.walk

/-- Transport of a two-path even-cycle partition along a vertex map injective on vertices and an
edge map which sends links to links, is injective on the edges of `G` and hits every edge of
`G'`. -/
def twoPathMapOn {α β α' β' : Type*} {G : Graph α β} {G' : Graph α' β'} {a b c d : α}
    (vf : α → α') (ef : β → β')
    (hmap : ∀ e x y, G.IsLink e x y → G'.IsLink (ef e) (vf x) (vf y))
    (hvf : Function.Injective vf) (hef : Set.InjOn ef E(G))
    (hsurj : ∀ f ∈ E(G'), ∃ e ∈ E(G), ef e = f)
    (P : TwoPathEvenCyclePartition G a b c d) :
    TwoPathEvenCyclePartition G' (vf a) (vf b) (vf c) (vf d) where
  path₁ := Graph.Walk.mapHom vf ef hmap P.path₁
  path₁_isPath := by
    have h := P.path₁_isPath
    unfold Graph.Walk.IsPath at h ⊢
    rw [Graph.Walk.vertices_mapHom]
    exact List.Nodup.map hvf h
  path₂ := Graph.Walk.mapHom vf ef hmap P.path₂
  path₂_isPath := by
    have h := P.path₂_isPath
    unfold Graph.Walk.IsPath at h ⊢
    rw [Graph.Walk.vertices_mapHom]
    exact List.Nodup.map hvf h
  terminals_distinct := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := P.terminals_distinct
    exact ⟨fun h => h1 (hvf h), fun h => h2 (hvf h), fun h => h3 (hvf h),
      fun h => h4 (hvf h), fun h => h5 (hvf h), fun h => h6 (hvf h)⟩
  cycleCount := P.cycleCount
  cycle i := cycleMapOn vf ef hmap hvf hef (P.cycle i)
  cycles_even i := by
    show Even (Graph.Walk.mapHom vf ef hmap (P.cycle i).walk).length
    rw [Graph.Walk.length_mapHom]
    exact P.cycles_even i
  paths_edge_disjoint := by
    intro f hf1 hf2
    rw [Graph.Walk.edges_mapHom] at hf1 hf2
    obtain ⟨e1, he1, rfl⟩ := List.mem_map.mp hf1
    obtain ⟨e2, he2, h⟩ := List.mem_map.mp hf2
    have h21 : e2 = e1 := hef (walk_edge_mem P.path₂ he2) (walk_edge_mem P.path₁ he1) h
    subst h21
    exact P.paths_edge_disjoint _ he1 he2
  path₁_cycle_edge_disjoint i f hf1 hf2 := by
    rw [Graph.Walk.edges_mapHom] at hf1
    rw [cycleMapOn_edges] at hf2
    obtain ⟨e1, he1, rfl⟩ := List.mem_map.mp hf1
    obtain ⟨e2, he2, h⟩ := List.mem_map.mp hf2
    have h21 : e2 = e1 := hef (walk_edge_mem (P.cycle i).walk he2) (walk_edge_mem P.path₁ he1) h
    subst h21
    exact P.path₁_cycle_edge_disjoint i _ he1 he2
  path₂_cycle_edge_disjoint i f hf1 hf2 := by
    rw [Graph.Walk.edges_mapHom] at hf1
    rw [cycleMapOn_edges] at hf2
    obtain ⟨e1, he1, rfl⟩ := List.mem_map.mp hf1
    obtain ⟨e2, he2, h⟩ := List.mem_map.mp hf2
    have h21 : e2 = e1 := hef (walk_edge_mem (P.cycle i).walk he2) (walk_edge_mem P.path₂ he1) h
    subst h21
    exact P.path₂_cycle_edge_disjoint i _ he1 he2
  cycles_edge_disjoint i j f hij hf1 hf2 := by
    rw [cycleMapOn_edges] at hf1 hf2
    obtain ⟨e1, he1, rfl⟩ := List.mem_map.mp hf1
    obtain ⟨e2, he2, h⟩ := List.mem_map.mp hf2
    have h21 : e2 = e1 := hef (walk_edge_mem (P.cycle j).walk he2)
      (walk_edge_mem (P.cycle i).walk he1) h
    subst h21
    exact P.cycles_edge_disjoint i j _ hij he1 he2
  edge_partition f := by
    constructor
    · intro hf
      obtain ⟨e, he, rfl⟩ := hsurj f hf
      rcases (P.edge_partition e).mp he with h | h | ⟨i, h⟩
      · exact Or.inl (by rw [Graph.Walk.edges_mapHom]; exact List.mem_map_of_mem h)
      · exact Or.inr (Or.inl (by rw [Graph.Walk.edges_mapHom]; exact List.mem_map_of_mem h))
      · exact Or.inr (Or.inr ⟨i, by rw [cycleMapOn_edges]; exact List.mem_map_of_mem h⟩)
    · rintro (h | h | ⟨i, h⟩)
      · rw [Graph.Walk.edges_mapHom, List.mem_map] at h
        obtain ⟨e, he, rfl⟩ := h
        exact edge_image_mem hmap (walk_edge_mem P.path₁ he)
      · rw [Graph.Walk.edges_mapHom, List.mem_map] at h
        obtain ⟨e, he, rfl⟩ := h
        exact edge_image_mem hmap (walk_edge_mem P.path₂ he)
      · rw [cycleMapOn_edges, List.mem_map] at h
        obtain ⟨e, he, rfl⟩ := h
        exact edge_image_mem hmap (walk_edge_mem (P.cycle i).walk he)

/-! ### Edges of the closure without the kept vertex -/

/-- Terminal of the left copy of a closure edge `(a, β)`. -/
def leftEnd (β : Bool) : Fin 4 := if β then 3 else 2

/-- Terminal of the right copy of a closure edge `(a, β)`. -/
def rightEnd (β : Bool) : Fin 4 := if β then 1 else 0

theorem leftEnd_ne_rightEnd (β β' : Bool) : leftEnd β ≠ rightEnd β' := by
  cases β <;> cases β' <;> decide

theorem leftEnd_inj {β β' : Bool} (h : leftEnd β = leftEnd β') : β = β' := by
  cases β <;> cases β' <;> simp_all [leftEnd]

theorem rightEnd_inj {β β' : Bool} (h : rightEnd β = rightEnd β') : β = β' := by
  cases β <;> cases β' <;> simp_all [rightEnd]

theorem one_ne_zero_fin {n : ℕ} (hn : 1 ≤ n) : (1 : Fin (n + 1)) ≠ 0 := by
  intro h
  have h2 := congrArg Fin.val h
  simp at h2
  omega

theorem self_ne_succ_fin {n : ℕ} (hn : 1 ≤ n) (a : Fin (n + 1)) : a ≠ a + 1 :=
  fun h => one_ne_zero_fin hn (by simpa using h.symm)

theorem closureAtt_left (n : ℕ) (a : Fin (n + 1)) (β : Bool) :
    closureAtt n a (a, β) = leftEnd β := by
  simp [closureAtt, leftEnd]

theorem closureAtt_right {n : ℕ} {a : Fin (n + 1)} (β : Bool) (h : a ≠ a + 1) :
    closureAtt n (a + 1) (a, β) = rightEnd β := by
  simp [closureAtt, rightEnd, h]

/-- The induced closure, without the kept vertex `inl 0`. -/
noncomputable abbrev closureInduced (n : ℕ) : Graph (Fin (n + 1) ⊕ (Fin (n + 1) × Fin 4))
    ((Fin (n + 1) × Bool) ⊕ (Fin (n + 1) × Sym2 (Fin 4))) :=
  (closureGraph n).induce (V(closureGraph n) \ {Sum.inl 0})

theorem closure_pieceEndpoint_ne_zero {n : ℕ} (c : Fin (n + 1)) (e : Fin (n + 1) × Bool)
    (h : pieceEndpoint {x : Fin (n + 1) | x ≠ 0} (closureAtt n) c e ≠ Sum.inl 0) : c ≠ 0 := by
  intro hc
  apply h
  rw [hc]
  exact pieceEndpoint_not_mem e (by simp)

/-- A link of the closure with inner edge `inr (a, h)` has two terminals of the copy `a`. -/
theorem closure_inr_link {n : ℕ} {a : Fin (n + 1)} {h : Sym2 (Fin 4)}
    {u v : Fin (n + 1) ⊕ (Fin (n + 1) × Fin 4)}
    (hl : (closureInduced n).IsLink (Sum.inr (a, h)) u v) :
    a ≠ 0 ∧ ∃ p q : Fin 4, u = Sum.inr (a, p) ∧ v = Sum.inr (a, q) ∧ h = s(p, q) ∧ p ≠ q := by
  rw [Graph.induce_isLink] at hl
  obtain ⟨hl, -, -⟩ := hl
  obtain ⟨ha, x', y', hf, hu, hv⟩ := (PieceSubst.isLink_inr_iff a h u v).mp hl
  rw [ofSimpleGraph_isLink] at hf
  obtain ⟨hs, hmem⟩ := hf
  subst hs
  have hne : x' ≠ y' := (SimpleGraph.top_adj x' y').mp ((SimpleGraph.mem_edgeSet _).mp hmem)
  exact ⟨ha, x', y', hu, hv, rfl, hne⟩

theorem closure_inr_link_of {n : ℕ} {a : Fin (n + 1)} (ha : a ≠ 0) {p q : Fin 4} (hpq : p ≠ q) :
    (closureInduced n).IsLink (Sum.inr (a, s(p, q))) (Sum.inr (a, p)) (Sum.inr (a, q)) := by
  rw [Graph.induce_isLink]
  refine ⟨(PieceSubst.isLink_inr_iff a _ _ _).mpr ⟨ha, p, q, ?_, rfl, rfl⟩,
    ⟨closure_vertex_inr ha p, fun h => by simp at h⟩,
    ⟨closure_vertex_inr ha q, fun h => by simp at h⟩⟩
  rw [ofSimpleGraph_isLink]
  exact ⟨rfl, (SimpleGraph.mem_edgeSet _).mpr ((SimpleGraph.top_adj p q).mpr hpq)⟩

/-- A link of the closure with inner edge `inl (a, β)` joins the two terminals of `a` and `a + 1`,
which both differ from `0`. -/
theorem closure_inl_link {n : ℕ} (hn : 1 ≤ n) {a : Fin (n + 1)} {β : Bool}
    {u v : Fin (n + 1) ⊕ (Fin (n + 1) × Fin 4)}
    (hl : (closureInduced n).IsLink (Sum.inl (a, β)) u v) :
    a ≠ 0 ∧ a + 1 ≠ 0 ∧
      ((u = Sum.inr (a, leftEnd β) ∧ v = Sum.inr (a + 1, rightEnd β)) ∨
        (u = Sum.inr (a + 1, rightEnd β) ∧ v = Sum.inr (a, leftEnd β))) := by
  rw [Graph.induce_isLink] at hl
  obtain ⟨hl, hu, hv⟩ := hl
  have hu0 : u ≠ Sum.inl 0 := fun h => hu.2 (Set.mem_singleton_iff.mpr h)
  have hv0 : v ≠ Sum.inl 0 := fun h => hv.2 (Set.mem_singleton_iff.mpr h)
  obtain ⟨x, y, hxy, hu', hv'⟩ := (PieceSubst.isLink_inl_iff (a, β) u v).mp hl
  have hxy' : (x = a ∧ y = a + 1) ∨ (x = a + 1 ∧ y = a) :=
    (doubledCycle_isLink (a, β) x y).mp hxy
  rcases hxy' with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [hx] at hu'
    rw [hy] at hv'
    have ha : a ≠ 0 := closure_pieceEndpoint_ne_zero a (a, β) (by rw [← hu']; exact hu0)
    have ha1 : a + 1 ≠ 0 := closure_pieceEndpoint_ne_zero (a + 1) (a, β) (by rw [← hv']; exact hv0)
    refine ⟨ha, ha1, Or.inl ⟨?_, ?_⟩⟩
    · rw [hu', pieceEndpoint_mem _ ha, closureAtt_left]
    · rw [hv', pieceEndpoint_mem _ ha1, closureAtt_right _ (self_ne_succ_fin hn a)]
  · rw [hx] at hu'
    rw [hy] at hv'
    have ha1 : a + 1 ≠ 0 := closure_pieceEndpoint_ne_zero (a + 1) (a, β) (by rw [← hu']; exact hu0)
    have ha : a ≠ 0 := closure_pieceEndpoint_ne_zero a (a, β) (by rw [← hv']; exact hv0)
    refine ⟨ha, ha1, Or.inr ⟨?_, ?_⟩⟩
    · rw [hu', pieceEndpoint_mem _ ha1, closureAtt_right _ (self_ne_succ_fin hn a)]
    · rw [hv', pieceEndpoint_mem _ ha, closureAtt_left]

theorem closure_inl_link_of {n : ℕ} (hn : 1 ≤ n) {a : Fin (n + 1)} {β : Bool} (ha : a ≠ 0)
    (ha1 : a + 1 ≠ 0) :
    (closureInduced n).IsLink (Sum.inl (a, β)) (Sum.inr (a, leftEnd β))
      (Sum.inr (a + 1, rightEnd β)) := by
  rw [Graph.induce_isLink]
  refine ⟨(PieceSubst.isLink_inl_iff (a, β) _ _).mpr ⟨a, a + 1, Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩,
    ⟨closure_vertex_inr ha _, fun h => by simp at h⟩,
    ⟨closure_vertex_inr ha1 _, fun h => by simp at h⟩⟩
  · rw [pieceEndpoint_mem _ ha, closureAtt_left]
  · rw [pieceEndpoint_mem _ ha1, closureAtt_right _ (self_ne_succ_fin hn a)]

/-! ### The chain as the closure without the kept vertex -/

/-- The chain vertex `(i, p)` is the terminal `p` of the copy `i + 1` of the closure. -/
abbrev chainVertex {n : ℕ} (x : Fin n × Fin 4) : Fin (n + 1) ⊕ (Fin (n + 1) × Fin 4) :=
  Sum.inr (x.1.succ, x.2)

theorem chainVertex_injective (n : ℕ) : Function.Injective (chainVertex (n := n)) := by
  rintro ⟨i, p⟩ ⟨j, q⟩ h
  have h' : (i.succ, p) = (j.succ, q) := Sum.inr_injective h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h'
  rw [Fin.succ_inj] at h1
  rw [h1, h2]

theorem lt_of_succ_add_one_ne_zero {n : ℕ} {i : Fin n} (h : i.succ + 1 ≠ 0) : i.val + 1 < n := by
  by_contra hc
  apply h
  have hi : i.succ = Fin.last n := Fin.ext (by rw [Fin.val_succ, Fin.val_last]; omega)
  rw [hi, Fin.last_add_one]

theorem succ_add_one_ne_zero_of_lt {n : ℕ} {i : Fin n} (h : i.val + 1 < n) : i.succ + 1 ≠ 0 := by
  intro h0
  have hlt : i.succ < Fin.last n :=
    Fin.lt_def.mpr (by rw [Fin.val_succ, Fin.val_last]; omega)
  have h2 := congrArg Fin.val h0
  rw [Fin.val_add_one_of_lt hlt, Fin.val_succ] at h2
  simp at h2

theorem succ_add_one_val_of_lt {n : ℕ} {i : Fin n} (h : i.val + 1 < n) :
    ((i.succ + 1 : Fin (n + 1)) : ℕ) = i.val + 2 := by
  have hlt : i.succ < Fin.last n :=
    Fin.lt_def.mpr (by rw [Fin.val_succ, Fin.val_last]; omega)
  rw [Fin.val_add_one_of_lt hlt, Fin.val_succ]

theorem leftEnd_val (β : Bool) : (leftEnd β).val = (rightEnd β).val + 2 := by
  cases β <;> decide

theorem cross_ends (p q : Fin 4) (h : p.val = q.val + 2) :
    ∃ β : Bool, leftEnd β = p ∧ rightEnd β = q := by
  have key : ∀ p q : Fin 4, p.val = q.val + 2 →
      leftEnd (decide (p = 3)) = p ∧ rightEnd (decide (p = 3)) = q := by decide
  exact ⟨decide (p = 3), (key p q h).1, (key p q h).2⟩

/-- Chain edges between consecutive copies come from the two cross edges of the closure. -/
theorem exists_link_cross {n : ℕ} (hn : 1 ≤ n) {i j : Fin n} {p q : Fin 4}
    (hj : j.val = i.val + 1) (hpq : p.val = q.val + 2) :
    ∃ f, (closureInduced n).IsLink f (chainVertex (i, p)) (chainVertex (j, q)) := by
  obtain ⟨β, hβp, hβq⟩ := cross_ends p q hpq
  subst hβp hβq
  have hi : i.val + 1 < n := by have := j.isLt; omega
  have hyv : j.succ = i.succ + 1 :=
    Fin.ext (by rw [Fin.val_succ, succ_add_one_val_of_lt hi]; omega)
  refine ⟨Sum.inl (i.succ, β), ?_⟩
  show (closureInduced n).IsLink (Sum.inl (i.succ, β)) (Sum.inr (i.succ, leftEnd β))
    (Sum.inr (j.succ, rightEnd β))
  rw [hyv]
  exact closure_inl_link_of hn (Fin.succ_ne_zero _) (succ_add_one_ne_zero_of_lt hi)

/-- Every edge of the chain gives a link of the closure without the kept vertex. -/
theorem exists_link_of_adj {n : ℕ} (hn : 1 ≤ n) {x y : Fin n × Fin 4} (hadj : (chain n).Adj x y) :
    ∃ f, (closureInduced n).IsLink f (chainVertex x) (chainVertex y) := by
  obtain ⟨i, p⟩ := x
  obtain ⟨j, q⟩ := y
  have hadj' : (i = j ∧ p ≠ q) ∨ (j.val = i.val + 1 ∧ p.val = q.val + 2) ∨
      (i.val = j.val + 1 ∧ q.val = p.val + 2) := hadj
  rcases hadj' with ⟨rfl, hpq⟩ | ⟨hj, hpq⟩ | ⟨hi, hqp⟩
  · exact ⟨_, closure_inr_link_of (Fin.succ_ne_zero _) hpq⟩
  · exact exists_link_cross hn hj hpq
  · obtain ⟨f, hf⟩ := exists_link_cross hn hi hqp
    exact ⟨f, hf.symm⟩

/-- A link of the closure without the kept vertex joins chain-adjacent vertices. -/
theorem chain_adj_of_link {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin (n + 1) × Bool) ⊕ (Fin (n + 1) × Sym2 (Fin 4))} {x y : Fin n × Fin 4}
    (hl : (closureInduced n).IsLink f (chainVertex x) (chainVertex y)) :
    (chain n).Adj x y := by
  obtain ⟨i, p⟩ := x
  obtain ⟨j, q⟩ := y
  show (i = j ∧ p ≠ q) ∨ (j.val = i.val + 1 ∧ p.val = q.val + 2) ∨
    (i.val = j.val + 1 ∧ q.val = p.val + 2)
  cases f with
  | inr e =>
    obtain ⟨a, h⟩ := e
    obtain ⟨-, p', q', hu, hv, -, hpq⟩ := closure_inr_link hl
    have hu' : (i.succ, p) = (a, p') := Sum.inr_injective hu
    have hv' : (j.succ, q) = (a, q') := Sum.inr_injective hv
    obtain ⟨h1, h2⟩ := Prod.mk.inj hu'
    obtain ⟨h3, h4⟩ := Prod.mk.inj hv'
    have hij : i = j := Fin.succ_injective _ (h1.trans h3.symm)
    subst hij
    have hne : p ≠ q := by rw [h2, h4]; exact hpq
    exact Or.inl ⟨rfl, hne⟩
  | inl e =>
    obtain ⟨a, β⟩ := e
    obtain ⟨-, ha1, hend⟩ := closure_inl_link hn hl
    rcases hend with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hu' : (i.succ, p) = (a, leftEnd β) := Sum.inr_injective hu
      have hv' : (j.succ, q) = (a + 1, rightEnd β) := Sum.inr_injective hv
      obtain ⟨h1, h2⟩ := Prod.mk.inj hu'
      obtain ⟨h3, h4⟩ := Prod.mk.inj hv'
      subst h1
      have hv2 := congrArg Fin.val h3
      rw [succ_add_one_val_of_lt (lt_of_succ_add_one_ne_zero ha1), Fin.val_succ] at hv2
      exact Or.inr (Or.inl ⟨by omega, by rw [h2, h4]; exact leftEnd_val β⟩)
    · have hu' : (i.succ, p) = (a + 1, rightEnd β) := Sum.inr_injective hu
      have hv' : (j.succ, q) = (a, leftEnd β) := Sum.inr_injective hv
      obtain ⟨h1, h2⟩ := Prod.mk.inj hu'
      obtain ⟨h3, h4⟩ := Prod.mk.inj hv'
      subst h3
      have hi2 := congrArg Fin.val h1
      rw [succ_add_one_val_of_lt (lt_of_succ_add_one_ne_zero ha1), Fin.val_succ] at hi2
      exact Or.inr (Or.inr ⟨by omega, by rw [h2, h4]; exact leftEnd_val β⟩)

/-- Two closure links with the same ends are equal: the kept-vertex-free closure is simple. -/
theorem mixed_link_absurd {n : ℕ} (hn : 1 ≤ n) {a b : Fin (n + 1)} {β : Bool} {h : Sym2 (Fin 4)}
    {u v : Fin (n + 1) ⊕ (Fin (n + 1) × Fin 4)}
    (h1 : (closureInduced n).IsLink (Sum.inl (a, β)) u v)
    (h2 : (closureInduced n).IsLink (Sum.inr (b, h)) u v) : False := by
  obtain ⟨-, -, hA⟩ := closure_inl_link hn h1
  obtain ⟨-, p, q, hu2, hv2, -, -⟩ := closure_inr_link h2
  rcases hA with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
  · obtain ⟨e1, -⟩ := Prod.mk.inj (Sum.inr_injective (hu1.symm.trans hu2))
    obtain ⟨e2, -⟩ := Prod.mk.inj (Sum.inr_injective (hv1.symm.trans hv2))
    exact (self_ne_succ_fin hn a) (e1.trans e2.symm)
  · obtain ⟨e1, -⟩ := Prod.mk.inj (Sum.inr_injective (hu1.symm.trans hu2))
    obtain ⟨e2, -⟩ := Prod.mk.inj (Sum.inr_injective (hv1.symm.trans hv2))
    exact (self_ne_succ_fin hn a) (e2.trans e1.symm)

theorem closureInduced_link_unique {n : ℕ} (hn : 1 ≤ n)
    {f f' : (Fin (n + 1) × Bool) ⊕ (Fin (n + 1) × Sym2 (Fin 4))}
    {u v : Fin (n + 1) ⊕ (Fin (n + 1) × Fin 4)}
    (h1 : (closureInduced n).IsLink f u v) (h2 : (closureInduced n).IsLink f' u v) : f = f' := by
  cases f with
  | inl e =>
    obtain ⟨a, β⟩ := e
    cases f' with
    | inl e' =>
      obtain ⟨a', β'⟩ := e'
      obtain ⟨-, -, hA⟩ := closure_inl_link hn h1
      obtain ⟨-, -, hB⟩ := closure_inl_link hn h2
      rcases hA with ⟨hu1, -⟩ | ⟨hu1, -⟩ <;> rcases hB with ⟨hu2, -⟩ | ⟨hu2, -⟩
      · obtain ⟨rfl, hb⟩ := Prod.mk.inj (Sum.inr_injective (hu1.symm.trans hu2))
        have hb' := leftEnd_inj hb
        subst hb'
        rfl
      · exact absurd (Prod.mk.inj (Sum.inr_injective (hu1.symm.trans hu2))).2
          (leftEnd_ne_rightEnd β β')
      · exact absurd (Prod.mk.inj (Sum.inr_injective (hu1.symm.trans hu2))).2
          (leftEnd_ne_rightEnd β' β).symm
      · obtain ⟨h1', h2'⟩ := Prod.mk.inj (Sum.inr_injective (hu1.symm.trans hu2))
        have hb := rightEnd_inj h2'
        have ha := add_right_cancel h1'
        subst ha hb
        rfl
    | inr e' =>
      obtain ⟨b, h⟩ := e'
      exact (mixed_link_absurd hn h1 h2).elim
  | inr e =>
    obtain ⟨a, h⟩ := e
    cases f' with
    | inl e' =>
      obtain ⟨a', β'⟩ := e'
      exact (mixed_link_absurd hn h2 h1).elim
    | inr e' =>
      obtain ⟨a', h'⟩ := e'
      obtain ⟨-, p, q, hu1, hv1, rfl, -⟩ := closure_inr_link h1
      obtain ⟨-, p', q', hu2, hv2, rfl, -⟩ := closure_inr_link h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr_injective (hu1.symm.trans hu2))
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Sum.inr_injective (hv1.symm.trans hv2))
      rfl

theorem chain_edge_witness {n : ℕ} {e : Sym2 (Fin n × Fin 4)}
    (he : e ∈ E(ofSimpleGraph (chain n))) : ∃ x y, (chain n).Adj x y ∧ e = s(x, y) := by
  obtain ⟨x, y, hl⟩ := exists_isLink_of_mem_edgeSet he
  obtain ⟨rfl, hmem⟩ := (ofSimpleGraph_isLink _ e x y).mp hl
  exact ⟨x, y, (SimpleGraph.mem_edgeSet _).mp hmem, rfl⟩

/-- Two links of the same edge with distinct ends in the first pair determine the pairs. -/
theorem pair_eq_of_link {α β : Type*} {G : Graph α β} {f : β} {a b c d : α}
    (h1 : G.IsLink f a b) (h2 : G.IsLink f c d) (hab : a ≠ b) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases G.eq_or_eq_of_isLink_of_isLink h1 h2 with hac | had
  · rcases G.eq_or_eq_of_isLink_of_isLink h1.symm h2.symm with hbd | hbc
    · exact Or.inl ⟨hac, hbd⟩
    · exact absurd (hac.trans hbc.symm) hab
  · rcases G.eq_or_eq_of_isLink_of_isLink h1.symm h2.symm with hbd | hbc
    · exact absurd (had.trans hbd.symm) hab
    · exact Or.inr ⟨had, hbc⟩

/-- Every vertex of the closure without the kept vertex is the image of a chain vertex. -/
theorem chainVertex_surj {n : ℕ} {u : Fin (n + 1) ⊕ (Fin (n + 1) × Fin 4)}
    (hu : u ∈ V(closureInduced n)) : ∃ x, chainVertex x = u := by
  have hu' : u ∈ V(closureGraph n) \ {Sum.inl 0} := hu
  rcases u with a | ⟨a, p⟩
  · have ha : a = 0 := (closure_vertex_inl a).mp hu'.1
    exact absurd (Set.mem_singleton_iff.mpr (by rw [ha])) hu'.2
  · have ha : a ≠ 0 := hu'.1.1
    refine ⟨(a.pred ha, p), ?_⟩
    show Sum.inr ((a.pred ha).succ, p) = Sum.inr (a, p)
    rw [Fin.succ_pred]

open Classical in
/-- The closure edge over a chain edge, chosen among the closure edges joining the images of
its ends. -/
noncomputable def chainEdgeMap (n : ℕ) (e : Sym2 (Fin n × Fin 4)) :
    (Fin (n + 1) × Bool) ⊕ (Fin (n + 1) × Sym2 (Fin 4)) :=
  if h : ∃ f, ∃ x y, (chain n).Adj x y ∧ e = s(x, y) ∧
      (closureInduced n).IsLink f (chainVertex x) (chainVertex y) then h.choose
  else Sum.inl (0, false)

theorem chainEdgeMap_spec {n : ℕ} (hn : 1 ≤ n) {x y : Fin n × Fin 4} (hadj : (chain n).Adj x y) :
    ∃ x' y', (chain n).Adj x' y' ∧ s(x, y) = s(x', y') ∧
      (closureInduced n).IsLink (chainEdgeMap n s(x, y)) (chainVertex x') (chainVertex y') := by
  obtain ⟨f, hf⟩ := exists_link_of_adj hn hadj
  have hex : ∃ f, ∃ x' y', (chain n).Adj x' y' ∧ s(x, y) = s(x', y') ∧
      (closureInduced n).IsLink f (chainVertex x') (chainVertex y') :=
    ⟨f, x, y, hadj, rfl, hf⟩
  unfold chainEdgeMap
  rw [dite_eq_left hex]
  exact hex.choose_spec

theorem chainEdgeMap_link {n : ℕ} (hn : 1 ≤ n) {e : Sym2 (Fin n × Fin 4)} {x y : Fin n × Fin 4}
    (hl : (ofSimpleGraph (chain n)).IsLink e x y) :
    (closureInduced n).IsLink (chainEdgeMap n e) (chainVertex x) (chainVertex y) := by
  rw [ofSimpleGraph_isLink] at hl
  obtain ⟨rfl, hmem⟩ := hl
  obtain ⟨x', y', -, hs, hl'⟩ := chainEdgeMap_spec hn ((SimpleGraph.mem_edgeSet _).mp hmem)
  rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2] at hl'
    exact hl'
  · rw [← h1, ← h2] at hl'
    exact hl'.symm

theorem chainEdgeMap_injOn {n : ℕ} (hn : 1 ≤ n) :
    Set.InjOn (chainEdgeMap n) E(ofSimpleGraph (chain n)) := by
  intro e1 he1 e2 he2 hf
  obtain ⟨x1, y1, hadj1, rfl⟩ := chain_edge_witness he1
  obtain ⟨x2, y2, hadj2, rfl⟩ := chain_edge_witness he2
  obtain ⟨x1', y1', hadj1', hs1, hl1⟩ := chainEdgeMap_spec hn hadj1
  obtain ⟨x2', y2', -, hs2, hl2⟩ := chainEdgeMap_spec hn hadj2
  rw [hf] at hl1
  have hne : chainVertex x1' ≠ chainVertex y1' :=
    fun h => (chain n).ne_of_adj hadj1' (chainVertex_injective n h)
  rcases pair_eq_of_link hl1 hl2 hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hs1, hs2, chainVertex_injective n h1, chainVertex_injective n h2]
  · rw [hs1, hs2, chainVertex_injective n h1, chainVertex_injective n h2, Sym2.eq_swap]

theorem chainEdgeMap_surj {n : ℕ} (hn : 1 ≤ n) :
    ∀ f ∈ E(closureInduced n), ∃ e ∈ E(ofSimpleGraph (chain n)), chainEdgeMap n e = f := by
  intro f hf
  obtain ⟨u, v, hl⟩ := exists_isLink_of_mem_edgeSet hf
  obtain ⟨x, rfl⟩ := chainVertex_surj ((closureInduced n).left_mem_of_isLink hl)
  obtain ⟨y, rfl⟩ := chainVertex_surj ((closureInduced n).left_mem_of_isLink hl.symm)
  have hadj : (chain n).Adj x y := chain_adj_of_link hn hl
  have hmem : s(x, y) ∈ E(ofSimpleGraph (chain n)) :=
    ((ofSimpleGraph_isLink (chain n) s(x, y) x y).mpr
      ⟨rfl, (SimpleGraph.mem_edgeSet _).mpr hadj⟩).edge_mem
  refine ⟨s(x, y), hmem, ?_⟩
  obtain ⟨x', y', -, hs, hl'⟩ := chainEdgeMap_spec hn hadj
  rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2] at hl'
    exact closureInduced_link_unique hn hl' hl
  · rw [← h1, ← h2] at hl'
    exact closureInduced_link_unique hn hl'.symm hl

theorem val_one_fin {n : ℕ} (hn : 1 ≤ n) : ((1 : Fin (n + 1)) : ℕ) = 1 := by
  show 1 % (n + 1) = 1
  exact Nat.mod_eq_of_lt (by omega)

/-- The terminals of the chain are sent to the four neighbours of the kept vertex. -/
theorem chainVertex_terminal {n : ℕ} (hn : 1 ≤ n) {x : Fin n × Fin 4} (hx : x ∈ chainTerminals n) :
    chainVertex x ∈ {v | (closureGraph n).Adj (Sum.inl 0) v} := by
  rw [closure_neighbours_zero hn]
  obtain ⟨i, p⟩ := x
  have hx' : (i.val = 0 ∧ p.val < 2) ∨ (i.val + 1 = n ∧ 2 ≤ p.val) := hx
  have key1 : ∀ p : Fin 4, p.val < 2 → p = 0 ∨ p = 1 := by decide
  have key2 : ∀ p : Fin 4, 2 ≤ p.val → p = 2 ∨ p = 3 := by decide
  rcases hx' with ⟨hi, hp⟩ | ⟨hi, hp⟩
  · have hsucc : i.succ = 1 := Fin.ext (by rw [Fin.val_succ, hi, val_one_fin hn])
    show Sum.inr (i.succ, p) ∈ _
    rw [hsucc]
    rcases key1 p hp with rfl | rfl <;> simp
  · have hsucc : i.succ = Fin.last n := Fin.ext (by rw [Fin.val_succ, Fin.val_last]; omega)
    show Sum.inr (i.succ, p) ∈ _
    rw [hsucc]
    rcases key2 p hp with rfl | rfl <;> simp

/-- The pole `F_n` has the odd-passage property. -/
theorem chain_hasOddPassage {n : ℕ} (hn : 1 ≤ n) :
    HasOddPassage (ofSimpleGraph (chain n)) (chainTerminals n) := by
  let _ := closureGraph_loopless hn
  have hno : ¬ Nonempty (Graph.EvenCycleDecomposition (closureGraph n)) :=
    doubledCycle_substitution_noECD hn 0 (closureAtt n)
      (fun a _ e f he hf h => closureAtt_injOn a e f he hf h)
  have hreg : ∀ x ∈ V(closureGraph n), (closureGraph n).degree x = 4 := by
    intro x hx
    rcases x with a | ⟨a, p⟩
    · have ha : a = 0 := (closure_vertex_inl a).mp hx
      subst ha
      exact closure_degree_inl hn
    · exact closure_degree_inr hn hx.1 p
  have hodd := (MECD.hasOddPassage_iff_noECD (H := closureGraph n) (w := Sum.inl 0)
    (Set.toFinite _) (Set.toFinite _) hreg ((closure_vertex_inl 0).mpr rfl)
    (closure_neighbours_zero_card hn)).mpr hno
  intro a b c d ha hb hc hd hab hac had hbc hbd hcd P
  let P' := twoPathMapOn (chainVertex (n := n)) (chainEdgeMap n)
    (fun e x y hl => chainEdgeMap_link hn hl) (chainVertex_injective n)
    (chainEdgeMap_injOn hn) (chainEdgeMap_surj hn) P
  have hdist : ∀ x y : Fin n × Fin 4, x ≠ y → chainVertex x ≠ chainVertex y :=
    fun x y h h' => h (chainVertex_injective n h')
  obtain ⟨o1, o2⟩ := hodd (chainVertex a) (chainVertex b) (chainVertex c) (chainVertex d)
    (chainVertex_terminal hn ha) (chainVertex_terminal hn hb)
    (chainVertex_terminal hn hc) (chainVertex_terminal hn hd)
    (hdist a b hab) (hdist a c hac) (hdist a d had) (hdist b c hbc) (hdist b d hbd)
    (hdist c d hcd) P'
  have l1 : P'.path₁.length = P.path₁.length :=
    Graph.Walk.length_mapHom (chainVertex (n := n)) (chainEdgeMap n)
      (fun e x y hl => chainEdgeMap_link hn hl) P.path₁
  have l2 : P'.path₂.length = P.path₂.length :=
    Graph.Walk.length_mapHom (chainVertex (n := n)) (chainEdgeMap n)
      (fun e x y hl => chainEdgeMap_link hn hl) P.path₂
  rw [l1] at o1
  rw [l2] at o2
  exact ⟨o1, o2⟩

theorem ofSimpleGraph_loopless {V : Type*} (G : SimpleGraph V) : (ofSimpleGraph G).Loopless :=
  ⟨fun e x h => by
    obtain ⟨rfl, hmem⟩ := (ofSimpleGraph_isLink G e x x).mp h
    exact G.irrefl ((SimpleGraph.mem_edgeSet _).mp hmem)⟩

theorem completeBipartite_fin4_degree (v : Fin 4 ⊕ Fin 4) :
    (ofSimpleGraph (completeBipartiteGraph (Fin 4) (Fin 4))).degree v = 4 := by
  rw [degree_ofSimpleGraph_eq_ncard]
  rcases v with i | j
  · have h : {y | (completeBipartiteGraph (Fin 4) (Fin 4)).Adj (Sum.inl i) y} = Sum.inr '' Set.univ := by
      ext y
      rcases y with k | k <;> simp [completeBipartiteGraph_adj]
    rw [h, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  · have h : {y | (completeBipartiteGraph (Fin 4) (Fin 4)).Adj (Sum.inr j) y} = Sum.inl '' Set.univ := by
      ext y
      rcases y with k | k <;> simp [completeBipartiteGraph_adj]
    rw [h, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]

/-- Liu, Cui and Wang: replacing every vertex of `K_{4,4}` except one by the pole `F_n` gives a graph
without an ecd, for every bijective attachment. -/
theorem completeBipartite_chain_substitution_noECD {n : ℕ} (hn : 1 ≤ n) (u : Fin 4 ⊕ Fin 4)
    (att : Fin 4 ⊕ Fin 4 → Sym2 (Fin 4 ⊕ Fin 4) → Fin n × Fin 4)
    (hatt : ∀ a ≠ u, Set.BijOn (att a)
      {e | (ofSimpleGraph (completeBipartiteGraph (Fin 4) (Fin 4))).Inc e a} (chainTerminals n)) :
    ¬ Nonempty (EvenCycleDecomposition (pieceSubst
      (ofSimpleGraph (completeBipartiteGraph (Fin 4) (Fin 4))) {a | a ≠ u}
      (fun _ => ofSimpleGraph (chain n)) att (fun _ _ _ _ => Set.mem_univ _))) := by
  let _ := ofSimpleGraph_loopless (completeBipartiteGraph (Fin 4) (Fin 4))
  have hS : {a : Fin 4 ⊕ Fin 4 | a ≠ u} =
      {a | a ∈ V(ofSimpleGraph (completeBipartiteGraph (Fin 4) (Fin 4))) ∧ a ≠ u} := by
    ext a
    exact ⟨fun h => ⟨Set.mem_univ a, h⟩, fun h => h.2⟩
  have hno := Graph.PoleNoEcd.no_ecd (ofSimpleGraph (completeBipartiteGraph (Fin 4) (Fin 4)))
    (Set.mem_univ u) (fun v _ => completeBipartite_fin4_degree v) hS
    (Q := fun _ => ofSimpleGraph (chain n)) (att := att)
    (hatt := fun _ _ _ _ => Set.mem_univ _)
    (fun a ha e e' he he' h => (hatt a ha).injOn he he' h)
    (fun a ha => by
      have himg : {w | ∃ e, (ofSimpleGraph (completeBipartiteGraph (Fin 4) (Fin 4))).Inc e a ∧
          att a e = w} = chainTerminals n :=
        (hatt a ha).image_eq
      rw [himg]
      exact chain_hasOddPassage hn)
  rintro ⟨D⟩
  exact hno.false D

/-- The piece vertices over a finite family of replaced vertices. -/
theorem piece_vertices_finite_and_ncard {α W F : Type*} (Q : α → Graph W F) (T : Finset α)
    (hfin : ∀ a ∈ T, V(Q a).Finite) :
    ({x : α ⊕ (α × W) | ∃ a ∈ T, ∃ w ∈ V(Q a), x = Sum.inr (a, w)}).Finite ∧
      ({x : α ⊕ (α × W) | ∃ a ∈ T, ∃ w ∈ V(Q a), x = Sum.inr (a, w)}).ncard =
        ∑ a ∈ T, V(Q a).ncard := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    have hT := ih (fun b hb => hfin b (Finset.mem_insert_of_mem hb))
    have hX : {x : α ⊕ (α × W) | ∃ b ∈ insert a T, ∃ w ∈ V(Q b), x = Sum.inr (b, w)} =
        {x : α ⊕ (α × W) | ∃ b ∈ T, ∃ w ∈ V(Q b), x = Sum.inr (b, w)} ∪
          (fun w => (Sum.inr (a, w) : α ⊕ (α × W))) '' V(Q a) := by
      ext x
      simp only [Finset.mem_insert, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image]
      constructor
      · rintro ⟨b, rfl | hb, w, hw, rfl⟩
        · exact Or.inr ⟨w, hw, rfl⟩
        · exact Or.inl ⟨b, hb, w, hw, rfl⟩
      · rintro (⟨b, hb, w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
        · exact ⟨b, Or.inr hb, w, hw, rfl⟩
        · exact ⟨a, Or.inl rfl, w, hw, rfl⟩
    have hdisj : Disjoint {x : α ⊕ (α × W) | ∃ b ∈ T, ∃ w ∈ V(Q b), x = Sum.inr (b, w)}
        ((fun w => (Sum.inr (a, w) : α ⊕ (α × W))) '' V(Q a)) := by
      rw [Set.disjoint_left]
      rintro x ⟨b, hb, w, hw, rfl⟩ ⟨w', hw', h⟩
      simp only [Sum.inr.injEq, Prod.mk.injEq] at h
      exact ha (h.1 ▸ hb)
    have hfinImg : ((fun w => (Sum.inr (a, w) : α ⊕ (α × W))) '' V(Q a)).Finite :=
      (hfin a (Finset.mem_insert_self a T)).image _
    rw [hX, Finset.sum_insert ha]
    refine ⟨hT.1.union hfinImg, ?_⟩
    rw [Set.ncard_union_eq hdisj hT.1 hfinImg, hT.2,
      Set.ncard_image_of_injective _ (fun w w' h => by simpa using h), add_comm]

/-- Vertex count of a substitution in which the kept vertex is `u` and the replaced set is
`V(B) \ {u}`, indexed by a finite set `T` of replaced vertices. -/
theorem ncard_pieceSubst_formula {α β W F : Type*} (B : Graph α β) {u : α}
    (hu : u ∈ V(B)) (S : Set α) (hS : S = V(B) \ {u}) (Q : α → Graph W F) (hQ : ∀ a ∈ S, V(Q a).Finite)
    (att : α → β → W) (hatt : ∀ a ∈ S, ∀ e, B.Inc e a → att a e ∈ V(Q a))
    (T : Finset α) (hT : ∀ a, a ∈ T ↔ a ∈ S) :
    V(pieceSubst B S Q att hatt).ncard = 1 + ∑ a ∈ T, V(Q a).ncard := by
  classical
  subst hS
  have hfin : ∀ a ∈ T, V(Q a).Finite := fun a ha => hQ a ((hT a).mp ha)
  obtain ⟨hXfin, hXcard⟩ := piece_vertices_finite_and_ncard Q T hfin
  have hV' : V(pieceSubst B (V(B) \ {u}) Q att hatt) =
      insert (Sum.inl u) {x : α ⊕ (α × W) | ∃ a ∈ T, ∃ w ∈ V(Q a), x = Sum.inr (a, w)} := by
    ext x
    rcases x with a | ⟨a, w⟩
    · change (a ∈ V(B) ∧ a ∉ V(B) \ {u}) ↔
        (Sum.inl a : α ⊕ (α × W)) ∈ insert (Sum.inl u)
          {x : α ⊕ (α × W) | ∃ a ∈ T, ∃ w ∈ V(Q a), x = Sum.inr (a, w)}
      rw [Set.mem_insert_iff]
      constructor
      · rintro ⟨ha, hna⟩
        left
        congr 1
        by_contra hne
        exact hna ⟨ha, by simpa using hne⟩
      · rintro (h | ⟨b, _, w, _, h⟩)
        · simp only [Sum.inl.injEq] at h
          subst h
          exact ⟨hu, by simp⟩
        · exact absurd h (by simp)
    · change (a ∈ V(B) \ {u} ∧ w ∈ V(Q a)) ↔
        (Sum.inr (a, w) : α ⊕ (α × W)) ∈ insert (Sum.inl u)
          {x : α ⊕ (α × W) | ∃ a ∈ T, ∃ w ∈ V(Q a), x = Sum.inr (a, w)}
      rw [Set.mem_insert_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact Or.inr ⟨a, (hT a).mpr h1, w, h2, rfl⟩
      · rintro (h | ⟨b, hb, w', hw', h⟩)
        · exact absurd h (by simp)
        · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨(hT _).mp hb, hw'⟩
  have hnot : (Sum.inl u : α ⊕ (α × W)) ∉
      {x : α ⊕ (α × W) | ∃ a ∈ T, ∃ w ∈ V(Q a), x = Sum.inr (a, w)} := by
    rintro ⟨a, -, w, -, h⟩
    exact absurd h (by simp)
  rw [hV', Set.ncard_insert_of_notMem hnot hXfin, hXcard, add_comm]

/-- If one vertex is kept and the others are replaced by poles of order divisible by four, the
resulting order is congruent to 1 modulo 4. -/
theorem ncard_pieceSubst_mod_four {α β W F : Type*} (B : Graph α β) (hV : V(B).Finite) {u : α}
    (hu : u ∈ V(B)) (Q : α → Graph W F) (hQ : ∀ a ∈ V(B) \ {u}, V(Q a).Finite ∧ 4 ∣ V(Q a).ncard)
    (att : α → β → W) (hatt : ∀ a ∈ V(B) \ {u}, ∀ e, B.Inc e a → att a e ∈ V(Q a)) :
    V(pieceSubst B (V(B) \ {u}) Q att hatt).ncard % 4 = 1 := by
  classical
  have hSfin : (V(B) \ {u}).Finite := hV.subset Set.sdiff_subset
  obtain ⟨T, hT⟩ : ∃ T : Finset α, ∀ a, a ∈ T ↔ a ∈ V(B) \ {u} :=
    ⟨hSfin.toFinset, fun a => hSfin.mem_toFinset⟩
  rw [ncard_pieceSubst_formula B hu (V(B) \ {u}) rfl Q (fun a ha => (hQ a ha).1) att hatt T hT]
  have hdvd : 4 ∣ ∑ a ∈ T, V(Q a).ncard :=
    Finset.dvd_sum fun a ha => (hQ a ((hT a).mp ha)).2
  omega

/-- Replacing four vertices of `K_5` by `K_5` minus a vertex gives a graph of order 17 without an
ecd. -/
theorem complete_five_substitution (u : Fin 5) (att : Fin 5 → Sym2 (Fin 5) → Fin 4)
    (hatt : ∀ a ≠ u, ∀ e f, (ofSimpleGraph (⊤ : SimpleGraph (Fin 5))).Inc e a →
      (ofSimpleGraph (⊤ : SimpleGraph (Fin 5))).Inc f a → att a e = att a f → e = f) :
    let G := pieceSubst (ofSimpleGraph (⊤ : SimpleGraph (Fin 5))) {a | a ≠ u}
      (fun _ => ofSimpleGraph (⊤ : SimpleGraph (Fin 4))) att (fun _ _ _ _ => Set.mem_univ _)
    V(G).ncard = 17 ∧ ¬ Nonempty (EvenCycleDecomposition G) := by
  dsimp only
  have hS : ({a | a ≠ u} : Set (Fin 5)) =
      {a | a ∈ V(ofSimpleGraph (⊤ : SimpleGraph (Fin 5))) ∧ a ≠ u} := by
    ext a
    exact ⟨fun h => ⟨Set.mem_univ a, h⟩, fun h => h.2⟩
  constructor
  · refine (ncard_pieceSubst_formula (ofSimpleGraph (⊤ : SimpleGraph (Fin 5))) (Set.mem_univ u)
      {a | a ≠ u} (by ext a; simp) (fun _ => ofSimpleGraph (⊤ : SimpleGraph (Fin 4)))
      (fun _ _ => Set.toFinite _) att (fun _ _ _ _ => Set.mem_univ _) (Finset.univ.erase u)
      (fun a => by simp)).trans ?_
    simp [Finset.card_erase_of_mem]
  · have hno := Graph.PoleNoEcd.no_ecd (ofSimpleGraph (⊤ : SimpleGraph (Fin 5))) (Set.mem_univ u)
      (fun v _ => by rw [degree_top_fin]) hS
      (Q := fun _ => ofSimpleGraph (⊤ : SimpleGraph (Fin 4))) (att := att)
      (hatt := fun _ _ _ _ => Set.mem_univ _)
      (fun a ha e e' he he' h => hatt a ha e e' he he' h)
      (fun a ha => by
        have ha' : a ≠ u := ha
        have hinjOn : Set.InjOn (att a) {e | (ofSimpleGraph (⊤ : SimpleGraph (Fin 5))).Inc e a} := by
          intro e he f hf h
          exact hatt a ha' e f he hf h
        exact hasOddPassage_top_fin4_terminals (by rw [degree_top_fin]) (att a) hinjOn)
    rintro ⟨D⟩
    exact hno.false D

end MECD.PoleChains
