module

public import MECD.PairedReductionLocal
public import Mathlib.Tactic.FinCases

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Paired reductions, forward direction (P17, `prop:paired-reduction`)

Paper: `prop:paired-reduction`, "conversely" and "lift" paragraphs.

Setting: `D : FourPoleData G` (internal `K4` on `X`, dangling edges `d i` from `X i` to `v i`),
`p = (p₁, p₂)`, `q = (q₁, q₂)` a pairing of `Fin 4` (`IsPairing`), and the reduction `D.reduced p q`
with virtual edges `Sum.inr false` (pair `p`) and `Sum.inr true` (pair `q`).

* `ClausesAt G f v`: clauses 1 and 2 of `LocalECDColoring` at one vertex.
* `clauses_transfer`: if an edge map `φ : G-edges → H-edges` identifies the incidences at a vertex
  `v` bijectively and preserves colours, then the clauses of `f` at `v` and of `g` at `v` agree.
* `liftColour`: the explicit lift of a local colouring of `D.reduced p q` to `G`. The two dangling
  edges of a pair get the virtual colour, the `K4` edge of the pair gets the same class with the
  opposite bit, and the four unused `K4` edges form a 4-cycle with a fresh class.
-/

namespace MECD

open Graph
open scoped Classical

universe u v w

/-- A pairing of `Fin 4` into two pairs: four distinct indices. -/
def IsPairing (p q : Fin 4 × Fin 4) : Prop :=
  p.1 ≠ p.2 ∧ q.1 ≠ q.2 ∧ p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

/-- Clauses 1 and 2 of `LocalECDColoring` at the single vertex `v`. -/
def ClausesAt {α : Type u} {β : Type v} (G : Graph α β) (f : β → ℕ × Bool) (v : α) : Prop :=
  (∀ e h, G.Inc e v → G.Inc h v → e ≠ h → (f e).1 = (f h).1 → (f e).2 ≠ (f h).2) ∧
    (∀ e, G.Inc e v → ∃ h, G.Inc h v ∧ h ≠ e ∧ (f h).1 = (f e).1)

section Transfer

variable {α : Type u} {β : Type v} {γ : Type w}

/-- Transfer of the local clauses along a colour-compatible incidence bijection `φ : β → γ` at
the vertex `v`: each `G`-incidence at `v` maps to an `H`-incidence with the same colour, every
`H`-incidence is hit, and distinct `G`-incidences have distinct images. -/
theorem clauses_transfer {G : Graph α β} {H : Graph α γ} {φ : β → γ} {f : β → ℕ × Bool}
    {g : γ → ℕ × Bool} {v : α}
    (h1 : ∀ e, G.Inc e v → H.Inc (φ e) v ∧ f e = g (φ e))
    (h2 : ∀ h, H.Inc h v → ∃ e, G.Inc e v ∧ φ e = h)
    (h3 : ∀ e h', G.Inc e v → G.Inc h' v → φ e = φ h' → e = h') :
    ClausesAt G f v ↔ ClausesAt H g v := by
  constructor
  · rintro ⟨c1, c2⟩
    refine ⟨?_, ?_⟩
    · intro a b ha hb hab hcl
      obtain ⟨e1, he1, rfl⟩ := h2 a ha
      obtain ⟨e2, he2, rfl⟩ := h2 b hb
      have hne : e1 ≠ e2 := fun h => hab (congrArg φ h)
      have hcl' : (f e1).1 = (f e2).1 := by
        rw [(h1 e1 he1).2, (h1 e2 he2).2]
        exact hcl
      have hbit := c1 e1 e2 he1 he2 hne hcl'
      rw [(h1 e1 he1).2, (h1 e2 he2).2] at hbit
      exact hbit
    · intro a ha
      obtain ⟨e, he, rfl⟩ := h2 a ha
      obtain ⟨e', he', hne, hcl⟩ := c2 e he
      refine ⟨φ e', (h1 e' he').1, fun hφ => hne (h3 e' e he' he hφ), ?_⟩
      rw [← (h1 e' he').2, ← (h1 e he).2]
      exact hcl
  · rintro ⟨c1, c2⟩
    refine ⟨?_, ?_⟩
    · intro a b ha hb hab hcl
      have hne : φ a ≠ φ b := fun h => hab (h3 a b ha hb h)
      have hcl' : (g (φ a)).1 = (g (φ b)).1 := by
        rw [← (h1 a ha).2, ← (h1 b hb).2]
        exact hcl
      have hbit := c1 (φ a) (φ b) (h1 a ha).1 (h1 b hb).1 hne hcl'
      rw [← (h1 a ha).2, ← (h1 b hb).2] at hbit
      exact hbit
    · intro a ha
      obtain ⟨h', hh', hne, hcl⟩ := c2 (φ a) (h1 a ha).1
      obtain ⟨e', he', rfl⟩ := h2 h' hh'
      refine ⟨e', he', fun hee => hne (congrArg φ hee), ?_⟩
      rw [← (h1 e' he').2, ← (h1 a ha).2] at hcl
      exact hcl

end Transfer

/-! ### Fin-4 combinatorics and distinctness of the 4-pole edges -/

theorem fin4_others : ∀ a b c d j : Fin 4, a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    (j = a ∨ j = b ∨ j = c ∨ j = d) := by decide

theorem fin4_pair : ∀ a b c d i j : Fin 4, a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    i ≠ j → (i = a ∧ j = b) ∨ (i = b ∧ j = a) ∨ (i = c ∧ j = d) ∨ (i = d ∧ j = c) ∨
      (i = a ∧ j = c) ∨ (i = c ∧ j = a) ∨ (i = a ∧ j = d) ∨ (i = d ∧ j = a) ∨
      (i = b ∧ j = c) ∨ (i = c ∧ j = b) ∨ (i = b ∧ j = d) ∨ (i = d ∧ j = b) := by decide

namespace FourPoleData

variable {α : Type u} {β : Type v} {G : Graph α β}
variable (D : FourPoleData G)

theorem d_ne_k (D : FourPoleData G) (i j l : Fin 4) (hjl : j ≠ l) : D.d i ≠ D.k j l := by
  intro h
  have h1 := D.d_link i
  have h2 := D.k_link j l hjl
  rw [h] at h1
  rcases G.eq_or_eq_of_isLink_of_isLink h1 h2 with h3 | h3
  · exact D.v_ne_X i j h3
  · exact D.v_ne_X i l h3

theorem d_ne_d (D : FourPoleData G) {i j : Fin 4} (hij : i ≠ j) : D.d i ≠ D.d j :=
  fun h => hij (D.d_inj h)

theorem k_ne_k (D : FourPoleData G) {i j l m : Fin 4} (hij : i ≠ j) (hlm : l ≠ m)
    (h : ¬ ((i = l ∧ j = m) ∨ (i = m ∧ j = l))) : D.k i j ≠ D.k l m :=
  fun e => h (D.k_inj i j l m hij hlm e)

theorem inc_d_v (D : FourPoleData G) (i : Fin 4) : G.Inc (D.d i) (D.v i) :=
  (D.d_link i).inc_left

theorem inc_d_X (D : FourPoleData G) (i : Fin 4) : G.Inc (D.d i) (D.X i) :=
  (D.d_link i).inc_right

theorem inc_k_X (D : FourPoleData G) {i j : Fin 4} (hij : i ≠ j) : G.Inc (D.k i j) (D.X i) :=
  (D.k_link i j hij).inc_left

theorem inc_X_closure (D : FourPoleData G) {i : Fin 4} {e : β} (h : G.Inc e (D.X i)) :
    e = D.d i ∨ ∃ j, j ≠ i ∧ e = D.k i j := by
  obtain ⟨y, hy⟩ := h
  exact D.closure i e y hy

theorem d_inc_eq (D : FourPoleData G) {i : Fin 4} {x : α} (h : G.Inc (D.d i) x)
    (hx : x ∉ Set.range D.X) : x = D.v i := by
  obtain ⟨y, hy⟩ := h
  rcases G.eq_or_eq_of_isLink_of_isLink hy (D.d_link i) with h1 | h1
  · exact h1
  · exact absurd ⟨i, h1.symm⟩ hx

theorem k_inc_X (D : FourPoleData G) {i j : Fin 4} (hij : i ≠ j) {x : α}
    (h : G.Inc (D.k i j) x) : x = D.X i ∨ x = D.X j := by
  obtain ⟨y, hy⟩ := h
  exact (G.eq_or_eq_of_isLink_of_isLink hy (D.k_link i j hij)).imp id id

theorem isHedge_iff (D : FourPoleData G) {e : β} :
    D.IsHedge e ↔ (∃ i, e = D.d i) ∨ ∃ i j, i ≠ j ∧ e = D.k i j := Iff.rfl

theorem reduced_isLink_inl (D : FourPoleData G) {p q : Fin 4 × Fin 4} {e : β} {x y : α} :
    (D.reduced p q).IsLink (Sum.inl e) x y ↔ G.IsLink e x y ∧ ¬ D.IsHedge e := Iff.rfl

theorem reduced_isLink_inr_false (D : FourPoleData G) {p q : Fin 4 × Fin 4} {x y : α} :
    (D.reduced p q).IsLink (Sum.inr false) x y ↔
      (x = D.v p.1 ∧ y = D.v p.2) ∨ (x = D.v p.2 ∧ y = D.v p.1) := by
  simp [reduced, reducedLink]

theorem reduced_isLink_inr_true (D : FourPoleData G) {p q : Fin 4 × Fin 4} {x y : α} :
    (D.reduced p q).IsLink (Sum.inr true) x y ↔
      (x = D.v q.1 ∧ y = D.v q.2) ∨ (x = D.v q.2 ∧ y = D.v q.1) := by
  simp [reduced, reducedLink]

/-! ### The lift of a local colouring of a paired reduction -/

/-- The fresh class of the unused `K4` 4-cycle: one of `0, 1, 2` distinct from both pair classes. -/
def liftNewClass (c₁ c₂ : ℕ) : ℕ :=
  if c₁ ≠ 0 ∧ c₂ ≠ 0 then 0 else if c₁ ≠ 1 ∧ c₂ ≠ 1 then 1 else 2

theorem liftNewClass_lt (c₁ c₂ : ℕ) : liftNewClass c₁ c₂ < 3 := by
  unfold liftNewClass; split_ifs <;> omega

theorem liftNewClass_ne_left (c₁ c₂ : ℕ) : liftNewClass c₁ c₂ ≠ c₁ := by
  unfold liftNewClass; split_ifs with h1 h2 <;> omega

theorem liftNewClass_ne_right (c₁ c₂ : ℕ) : liftNewClass c₁ c₂ ≠ c₂ := by
  unfold liftNewClass; split_ifs with h1 h2 <;> omega

/-- The explicit lift of a colouring `g` of the reduction `D.reduced p q` to the edges of `G`. -/
noncomputable def liftColour {α : Type u} {β : Type v} {G : Graph α β} (D : FourPoleData G)
    (p q : Fin 4 × Fin 4) (g : β ⊕ Bool → ℕ × Bool) (e : β) : ℕ × Bool :=
  if e = D.d p.1 ∨ e = D.d p.2 then g (Sum.inr false)
  else if e = D.d q.1 ∨ e = D.d q.2 then g (Sum.inr true)
  else if e = D.k p.1 p.2 then ((g (Sum.inr false)).1, !(g (Sum.inr false)).2)
  else if e = D.k q.1 q.2 then ((g (Sum.inr true)).1, !(g (Sum.inr true)).2)
  else if e = D.k p.1 q.1 ∨ e = D.k p.2 q.2 then
    (liftNewClass (g (Sum.inr false)).1 (g (Sum.inr true)).1, false)
  else if e = D.k p.1 q.2 ∨ e = D.k p.2 q.1 then
    (liftNewClass (g (Sum.inr false)).1 (g (Sum.inr true)).1, true)
  else g (Sum.inl e)

/-- The map from the edges of `G` to the edges of the reduction, away from the internal vertices. -/
noncomputable def liftPhi {α : Type u} {β : Type v} {G : Graph α β} (D : FourPoleData G)
    (p q : Fin 4 × Fin 4) (e : β) : β ⊕ Bool :=
  if e = D.d p.1 ∨ e = D.d p.2 then Sum.inr false
  else if e = D.d q.1 ∨ e = D.d q.2 then Sum.inr true
  else Sum.inl e

/-- The pattern of the four edges at an internal vertex: classes `c` (paired by bits `b`, `!b`)
and `c'` (paired by bits `x`, `!x`). -/
def fourPattern (c c' : ℕ) (b x : Bool) : Fin 4 → ℕ × Bool :=
  fun a => if a = 0 then (c, b) else if a = 1 then (c, !b) else if a = 2 then (c', x) else (c', !x)

theorem fourPattern_clauses {c c' : ℕ} (hc : c' ≠ c) (b x : Bool) :
    (∀ a b' : Fin 4, a ≠ b' → (fourPattern c c' b x a).1 = (fourPattern c c' b x b').1 →
        (fourPattern c c' b x a).2 ≠ (fourPattern c c' b x b').2) ∧
      (∀ a : Fin 4, ∃ b' : Fin 4, b' ≠ a ∧ (fourPattern c c' b x b').1 = (fourPattern c c' b x a).1) := by
  constructor
  · intro a b' hab h
    fin_cases a <;> fin_cases b' <;> simp_all [fourPattern]
  · intro a
    fin_cases a
    · exact ⟨1, by decide, by simp [fourPattern]⟩
    · exact ⟨0, by decide, by simp [fourPattern]⟩
    · exact ⟨3, by decide, by simp [fourPattern]⟩
    · exact ⟨2, by decide, by simp [fourPattern]⟩

/-- Clauses 1 and 2 at a vertex whose incident edges are exactly `e 0, …, e 3` (pairwise distinct),
when the colours of these four edges form a pattern that satisfies the clauses. -/
theorem clausesAt_of_four {α : Type u} {β : Type v} {G : Graph α β} {f : β → ℕ × Bool} {v : α}
    (e : Fin 4 → β) (hinj : Function.Injective e)
    (hinc : ∀ x, G.Inc x v ↔ ∃ a, x = e a)
    {P : Fin 4 → ℕ × Bool} (hf : ∀ a, f (e a) = P a)
    (hP1 : ∀ a b' : Fin 4, a ≠ b' → (P a).1 = (P b').1 → (P a).2 ≠ (P b').2)
    (hP2 : ∀ a : Fin 4, ∃ b' : Fin 4, b' ≠ a ∧ (P b').1 = (P a).1) :
    ClausesAt G f v := by
  refine ⟨?_, ?_⟩
  · intro x y hx hy hxy hcl
    obtain ⟨a, rfl⟩ := (hinc x).mp hx
    obtain ⟨b, rfl⟩ := (hinc y).mp hy
    have hab : a ≠ b := fun h => hxy (h ▸ rfl)
    rw [hf a, hf b] at hcl ⊢
    exact hP1 a b hab hcl
  · intro x hx
    obtain ⟨a, rfl⟩ := (hinc x).mp hx
    obtain ⟨b, hba, hcl⟩ := hP2 a
    refine ⟨e b, (hinc _).mpr ⟨b, rfl⟩, fun h => hba (hinj h), ?_⟩
    rw [hf a, hf b]
    exact hcl

/-! ### Evaluation of the lift on the 4-pole edges -/

theorem k_ne_pair {i j l m : Fin 4} (hij : i ≠ j) (hlm : l ≠ m)
    (h1 : ¬ (i = l ∧ j = m)) (h2 : ¬ (i = m ∧ j = l)) : D.k i j ≠ D.k l m :=
  fun e => (D.k_inj i j l m hij hlm e).elim h1 h2

theorem hedge_cases {p q : Fin 4 × Fin 4} (hp : IsPairing p q) {e : β}
    (he : D.IsHedge e) :
    e = D.d p.1 ∨ e = D.d p.2 ∨ e = D.d q.1 ∨ e = D.d q.2 ∨
      e = D.k p.1 p.2 ∨ e = D.k q.1 q.2 ∨ e = D.k p.1 q.1 ∨ e = D.k p.2 q.2 ∨
      e = D.k p.1 q.2 ∨ e = D.k p.2 q.1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  rcases he with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · rcases fin4_others p.1 p.2 q.1 q.2 i h1 h2 h3 h4 h5 h6 with rfl | rfl | rfl | rfl <;> simp
  · rcases fin4_pair p.1 p.2 q.1 q.2 i j h1 h2 h3 h4 h5 h6 hij with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [D.k_comm p.2 p.1, D.k_comm q.1 p.1, D.k_comm q.2 p.1, D.k_comm q.1 p.2,
        D.k_comm q.2 p.2, D.k_comm q.2 q.1]

/-! Evaluation of the lift. The hypotheses are the six inequalities of a pairing. -/



theorem liftColour_dp1 (g : β ⊕ Bool → ℕ × Bool) (p q : Fin 4 × Fin 4) :
    D.liftColour p q g (D.d p.1) = g (Sum.inr false) := by
  simp [liftColour]

theorem liftColour_dp2 (g : β ⊕ Bool → ℕ × Bool) (p q : Fin 4 × Fin 4) :
    D.liftColour p q g (D.d p.2) = g (Sum.inr false) := by
  simp [liftColour]

theorem liftColour_dq1 {p q : Fin 4 × Fin 4} (hp : IsPairing p q) (g : β ⊕ Bool → ℕ × Bool) :
    D.liftColour p q g (D.d q.1) = g (Sum.inr true) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  have e1 : D.d q.1 ≠ D.d p.1 := D.d_ne_d (fun h => h3 h.symm)
  have e2 : D.d q.1 ≠ D.d p.2 := D.d_ne_d (fun h => h5 h.symm)
  simp [liftColour, e1, e2]

theorem liftColour_dq2 {p q : Fin 4 × Fin 4} (hp : IsPairing p q) (g : β ⊕ Bool → ℕ × Bool) :
    D.liftColour p q g (D.d q.2) = g (Sum.inr true) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  have e1 : D.d q.2 ≠ D.d p.1 := D.d_ne_d (fun h => h4 h.symm)
  have e2 : D.d q.2 ≠ D.d p.2 := D.d_ne_d (fun h => h6 h.symm)
  simp [liftColour, e1, e2]

theorem liftColour_kp {p q : Fin 4 × Fin 4} (hp : IsPairing p q) (g : β ⊕ Bool → ℕ × Bool) :
    D.liftColour p q g (D.k p.1 p.2) = ((g (Sum.inr false)).1, !(g (Sum.inr false)).2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  have e1 : D.k p.1 p.2 ≠ D.d p.1 := (D.d_ne_k p.1 p.1 p.2 h1).symm
  have e2 : D.k p.1 p.2 ≠ D.d p.2 := (D.d_ne_k p.2 p.1 p.2 h1).symm
  have e3 : D.k p.1 p.2 ≠ D.d q.1 := (D.d_ne_k q.1 p.1 p.2 h1).symm
  have e4 : D.k p.1 p.2 ≠ D.d q.2 := (D.d_ne_k q.2 p.1 p.2 h1).symm
  simp [liftColour, e1, e2, e3, e4]

theorem liftColour_kq {p q : Fin 4 × Fin 4} (hp : IsPairing p q) (g : β ⊕ Bool → ℕ × Bool) :
    D.liftColour p q g (D.k q.1 q.2) = ((g (Sum.inr true)).1, !(g (Sum.inr true)).2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  have e1 : D.k q.1 q.2 ≠ D.d p.1 := (D.d_ne_k p.1 q.1 q.2 h2).symm
  have e2 : D.k q.1 q.2 ≠ D.d p.2 := (D.d_ne_k p.2 q.1 q.2 h2).symm
  have e3 : D.k q.1 q.2 ≠ D.d q.1 := (D.d_ne_k q.1 q.1 q.2 h2).symm
  have e4 : D.k q.1 q.2 ≠ D.d q.2 := (D.d_ne_k q.2 q.1 q.2 h2).symm
  have e5 : D.k q.1 q.2 ≠ D.k p.1 p.2 :=
    D.k_ne_pair h2 h1 (fun x => h3 x.1.symm) (fun x => h5 x.1.symm)
  simp [liftColour, e1, e2, e3, e4, e5]

theorem liftColour_c1 {p q : Fin 4 × Fin 4} (hp : IsPairing p q) (g : β ⊕ Bool → ℕ × Bool) :
    D.liftColour p q g (D.k p.1 q.1) =
      (liftNewClass (g (Sum.inr false)).1 (g (Sum.inr true)).1, false) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  have e1 : D.k p.1 q.1 ≠ D.d p.1 := (D.d_ne_k p.1 p.1 q.1 h3).symm
  have e2 : D.k p.1 q.1 ≠ D.d p.2 := (D.d_ne_k p.2 p.1 q.1 h3).symm
  have e3 : D.k p.1 q.1 ≠ D.d q.1 := (D.d_ne_k q.1 p.1 q.1 h3).symm
  have e4 : D.k p.1 q.1 ≠ D.d q.2 := (D.d_ne_k q.2 p.1 q.1 h3).symm
  have e5 : D.k p.1 q.1 ≠ D.k p.1 p.2 :=
    D.k_ne_pair h3 h1 (fun x => h5 x.2.symm) (fun x => h1 x.1)
  have e6 : D.k p.1 q.1 ≠ D.k q.1 q.2 :=
    D.k_ne_pair h3 h2 (fun x => h3 x.1) (fun x => h4 x.1)
  simp [liftColour, e1, e2, e3, e4, e5, e6]

theorem liftColour_c2 {p q : Fin 4 × Fin 4} (hp : IsPairing p q) (g : β ⊕ Bool → ℕ × Bool) :
    D.liftColour p q g (D.k p.2 q.2) =
      (liftNewClass (g (Sum.inr false)).1 (g (Sum.inr true)).1, false) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  have e1 : D.k p.2 q.2 ≠ D.d p.1 := (D.d_ne_k p.1 p.2 q.2 h6).symm
  have e2 : D.k p.2 q.2 ≠ D.d p.2 := (D.d_ne_k p.2 p.2 q.2 h6).symm
  have e3 : D.k p.2 q.2 ≠ D.d q.1 := (D.d_ne_k q.1 p.2 q.2 h6).symm
  have e4 : D.k p.2 q.2 ≠ D.d q.2 := (D.d_ne_k q.2 p.2 q.2 h6).symm
  have e5 : D.k p.2 q.2 ≠ D.k p.1 p.2 :=
    D.k_ne_pair h6 h1 (fun x => h1 x.1.symm) (fun x => h4 x.2.symm)
  have e6 : D.k p.2 q.2 ≠ D.k q.1 q.2 :=
    D.k_ne_pair h6 h2 (fun x => h5 x.1) (fun x => h6 x.1)
  simp [liftColour, e1, e2, e3, e4, e5, e6]

theorem liftColour_c3 {p q : Fin 4 × Fin 4} (hp : IsPairing p q) (g : β ⊕ Bool → ℕ × Bool) :
    D.liftColour p q g (D.k p.1 q.2) =
      (liftNewClass (g (Sum.inr false)).1 (g (Sum.inr true)).1, true) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  have e1 : D.k p.1 q.2 ≠ D.d p.1 := (D.d_ne_k p.1 p.1 q.2 h4).symm
  have e2 : D.k p.1 q.2 ≠ D.d p.2 := (D.d_ne_k p.2 p.1 q.2 h4).symm
  have e3 : D.k p.1 q.2 ≠ D.d q.1 := (D.d_ne_k q.1 p.1 q.2 h4).symm
  have e4 : D.k p.1 q.2 ≠ D.d q.2 := (D.d_ne_k q.2 p.1 q.2 h4).symm
  have e5 : D.k p.1 q.2 ≠ D.k p.1 p.2 :=
    D.k_ne_pair h4 h1 (fun x => h6 x.2.symm) (fun x => h1 x.1)
  have e6 : D.k p.1 q.2 ≠ D.k q.1 q.2 :=
    D.k_ne_pair h4 h2 (fun x => h3 x.1) (fun x => h4 x.1)
  have e7 : D.k p.1 q.2 ≠ D.k p.1 q.1 :=
    D.k_ne_pair h4 h3 (fun x => h2 x.2.symm) (fun x => h3 x.1)
  have e8 : D.k p.1 q.2 ≠ D.k p.2 q.2 :=
    D.k_ne_pair h4 h6 (fun x => h1 x.1) (fun x => h4 x.1)
  simp [liftColour, e1, e2, e3, e4, e5, e6, e7, e8]

theorem liftColour_c4 {p q : Fin 4 × Fin 4} (hp : IsPairing p q) (g : β ⊕ Bool → ℕ × Bool) :
    D.liftColour p q g (D.k p.2 q.1) =
      (liftNewClass (g (Sum.inr false)).1 (g (Sum.inr true)).1, true) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  have e1 : D.k p.2 q.1 ≠ D.d p.1 := (D.d_ne_k p.1 p.2 q.1 h5).symm
  have e2 : D.k p.2 q.1 ≠ D.d p.2 := (D.d_ne_k p.2 p.2 q.1 h5).symm
  have e3 : D.k p.2 q.1 ≠ D.d q.1 := (D.d_ne_k q.1 p.2 q.1 h5).symm
  have e4 : D.k p.2 q.1 ≠ D.d q.2 := (D.d_ne_k q.2 p.2 q.1 h5).symm
  have e5 : D.k p.2 q.1 ≠ D.k p.1 p.2 :=
    D.k_ne_pair h5 h1 (fun x => h1 x.1.symm) (fun x => h3 x.2.symm)
  have e6 : D.k p.2 q.1 ≠ D.k q.1 q.2 :=
    D.k_ne_pair h5 h2 (fun x => h5 x.1) (fun x => h6 x.1)
  have e7 : D.k p.2 q.1 ≠ D.k p.1 q.1 :=
    D.k_ne_pair h5 h3 (fun x => h1 x.1.symm) (fun x => h5 x.1)
  have e8 : D.k p.2 q.1 ≠ D.k p.2 q.2 :=
    D.k_ne_pair h5 h6 (fun x => h2 x.2) (fun x => h6 x.1)
  simp [liftColour, e1, e2, e3, e4, e5, e6, e7, e8]

/-- Injectivity of the four-edge family `a ↦ (if a = 0 then e₀ else …)` from six distinctness facts. -/
theorem inj_ite {β : Type v} (e₀ e₁ e₂ e₃ : β)
    (h01 : e₀ ≠ e₁) (h02 : e₀ ≠ e₂) (h03 : e₀ ≠ e₃)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) :
    Function.Injective (fun a : Fin 4 => if a = 0 then e₀ else if a = 1 then e₁
      else if a = 2 then e₂ else e₃) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all

/-- Clauses at the internal vertex `X p₁`: the edges `d p₁, k p₁ p₂, k p₁ q₁, k p₁ q₂`. -/
theorem clauses_X_fst {p q : Fin 4 × Fin 4} (hp : IsPairing p q) (g : β ⊕ Bool → ℕ × Bool) :
    ClausesAt G (D.liftColour p q g) (D.X p.1) := by
  have hp0 := hp
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  have f01 : D.d p.1 ≠ D.k p.1 p.2 := D.d_ne_k p.1 p.1 p.2 h1
  have f02 : D.d p.1 ≠ D.k p.1 q.1 := D.d_ne_k p.1 p.1 q.1 h3
  have f03 : D.d p.1 ≠ D.k p.1 q.2 := D.d_ne_k p.1 p.1 q.2 h4
  have f12 : D.k p.1 p.2 ≠ D.k p.1 q.1 := fun e => by
    rcases D.k_inj _ _ _ _ h1 h3 e with ⟨a, b⟩ | ⟨a, b⟩ <;> simp_all
  have f13 : D.k p.1 p.2 ≠ D.k p.1 q.2 := fun e => by
    rcases D.k_inj _ _ _ _ h1 h4 e with ⟨a, b⟩ | ⟨a, b⟩ <;> simp_all
  have f23 : D.k p.1 q.1 ≠ D.k p.1 q.2 := fun e => by
    rcases D.k_inj _ _ _ _ h3 h4 e with ⟨a, b⟩ | ⟨a, b⟩ <;> simp_all
  refine clausesAt_of_four _ (inj_ite _ _ _ _ f01 f02 f03 f12 f13 f23) ?_ (P := fourPattern
    (g (Sum.inr false)).1 (liftNewClass (g (Sum.inr false)).1 (g (Sum.inr true)).1)
    (g (Sum.inr false)).2 false)
    ?_ ((fourPattern_clauses (liftNewClass_ne_left _ _) _ _).1)
    ((fourPattern_clauses (liftNewClass_ne_left _ _) _ _).2)
  · intro x
    refine ⟨fun hx => ?_, fun ⟨a, ha⟩ => ?_⟩
    · rcases D.inc_X_closure hx with rfl | ⟨j, hj, rfl⟩
      · exact ⟨0, by simp⟩
      · rcases fin4_others p.1 p.2 q.1 q.2 j h1 h2 h3 h4 h5 h6 with rfl | rfl | rfl | rfl
        · exact absurd rfl hj
        · exact ⟨1, by simp⟩
        · exact ⟨2, by simp⟩
        · exact ⟨3, by simp⟩
    · subst ha
      fin_cases a
      · exact D.inc_d_X p.1
      · exact D.inc_k_X h1
      · exact D.inc_k_X h3
      · exact D.inc_k_X h4
  · intro a
    fin_cases a
    · show D.liftColour p q g (D.d p.1) = _
      rw [D.liftColour_dp1]; simp [fourPattern]
    · show D.liftColour p q g (D.k p.1 p.2) = _
      rw [D.liftColour_kp hp0]; simp [fourPattern]
    · show D.liftColour p q g (D.k p.1 q.1) = _
      rw [D.liftColour_c1 hp0]; simp [fourPattern]
    · show D.liftColour p q g (D.k p.1 q.2) = _
      rw [D.liftColour_c3 hp0]; simp [fourPattern]

/-- Clauses at the internal vertex `X p₂`: the edges `d p₂, k p₁ p₂, k p₂ q₁, k p₂ q₂`. -/
theorem clauses_X_snd {p q : Fin 4 × Fin 4} (hp : IsPairing p q) (g : β ⊕ Bool → ℕ × Bool) :
    ClausesAt G (D.liftColour p q g) (D.X p.2) := by
  have hp0 := hp
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  have f01 : D.d p.2 ≠ D.k p.1 p.2 := D.d_ne_k p.2 p.1 p.2 h1
  have f02 : D.d p.2 ≠ D.k p.2 q.1 := D.d_ne_k p.2 p.2 q.1 h5
  have f03 : D.d p.2 ≠ D.k p.2 q.2 := D.d_ne_k p.2 p.2 q.2 h6
  have f12 : D.k p.1 p.2 ≠ D.k p.2 q.1 := fun e => by
    rcases D.k_inj _ _ _ _ h1 h5 e with ⟨a, b⟩ | ⟨a, b⟩ <;> simp_all
  have f13 : D.k p.1 p.2 ≠ D.k p.2 q.2 := fun e => by
    rcases D.k_inj _ _ _ _ h1 h6 e with ⟨a, b⟩ | ⟨a, b⟩ <;> simp_all
  have f23 : D.k p.2 q.1 ≠ D.k p.2 q.2 := fun e => by
    rcases D.k_inj _ _ _ _ h5 h6 e with ⟨a, b⟩ | ⟨a, b⟩ <;> simp_all
  refine clausesAt_of_four _ (inj_ite _ _ _ _ f01 f02 f03 f12 f13 f23) ?_ (P := fourPattern
    (g (Sum.inr false)).1 (liftNewClass (g (Sum.inr false)).1 (g (Sum.inr true)).1)
    (g (Sum.inr false)).2 true)
    ?_ ((fourPattern_clauses (liftNewClass_ne_left _ _) _ _).1)
    ((fourPattern_clauses (liftNewClass_ne_left _ _) _ _).2)
  · intro x
    refine ⟨fun hx => ?_, fun ⟨a, ha⟩ => ?_⟩
    · rcases D.inc_X_closure hx with rfl | ⟨j, hj, rfl⟩
      · exact ⟨0, by simp⟩
      · rcases fin4_others p.2 p.1 q.1 q.2 j h1.symm h2 h5 h6 h3 h4 with rfl | rfl | rfl | rfl
        · exact absurd rfl hj
        · exact ⟨1, by simp [D.k_comm]⟩
        · exact ⟨2, by simp⟩
        · exact ⟨3, by simp⟩
    · subst ha
      fin_cases a
      · exact D.inc_d_X p.2
      · exact (D.k_link p.1 p.2 h1).inc_right
      · exact D.inc_k_X h5
      · exact D.inc_k_X h6
  · intro a
    fin_cases a
    · show D.liftColour p q g (D.d p.2) = _
      rw [D.liftColour_dp2]; simp [fourPattern]
    · show D.liftColour p q g (D.k p.1 p.2) = _
      rw [D.liftColour_kp hp0]; simp [fourPattern]
    · show D.liftColour p q g (D.k p.2 q.1) = _
      rw [D.liftColour_c4 hp0]; simp [fourPattern]
    · show D.liftColour p q g (D.k p.2 q.2) = _
      rw [D.liftColour_c2 hp0]; simp [fourPattern]

/-- Clauses at the internal vertex `X q₁`: the edges `d q₁, k q₁ q₂, k p₁ q₁, k p₂ q₁`. -/
theorem clauses_X_q_fst {p q : Fin 4 × Fin 4} (hp : IsPairing p q) (g : β ⊕ Bool → ℕ × Bool) :
    ClausesAt G (D.liftColour p q g) (D.X q.1) := by
  have hp0 := hp
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  have f01 : D.d q.1 ≠ D.k q.1 q.2 := D.d_ne_k q.1 q.1 q.2 h2
  have f02 : D.d q.1 ≠ D.k p.1 q.1 := D.d_ne_k q.1 p.1 q.1 h3
  have f03 : D.d q.1 ≠ D.k p.2 q.1 := D.d_ne_k q.1 p.2 q.1 h5
  have f12 : D.k q.1 q.2 ≠ D.k p.1 q.1 := fun e => by
    rcases D.k_inj _ _ _ _ h2 h3 e with ⟨a, b⟩ | ⟨a, b⟩ <;> simp_all
  have f13 : D.k q.1 q.2 ≠ D.k p.2 q.1 := fun e => by
    rcases D.k_inj _ _ _ _ h2 h5 e with ⟨a, b⟩ | ⟨a, b⟩ <;> simp_all
  have f23 : D.k p.1 q.1 ≠ D.k p.2 q.1 := fun e => by
    rcases D.k_inj _ _ _ _ h3 h5 e with ⟨a, b⟩ | ⟨a, b⟩ <;> simp_all
  refine clausesAt_of_four _ (inj_ite _ _ _ _ f01 f02 f03 f12 f13 f23) ?_ (P := fourPattern
    (g (Sum.inr true)).1 (liftNewClass (g (Sum.inr false)).1 (g (Sum.inr true)).1)
    (g (Sum.inr true)).2 false)
    ?_ ((fourPattern_clauses (liftNewClass_ne_right _ _) _ _).1)
    ((fourPattern_clauses (liftNewClass_ne_right _ _) _ _).2)
  · intro x
    refine ⟨fun hx => ?_, fun ⟨a, ha⟩ => ?_⟩
    · rcases D.inc_X_closure hx with rfl | ⟨j, hj, rfl⟩
      · exact ⟨0, by simp⟩
      · rcases fin4_others q.1 q.2 p.1 p.2 j h2 h1 h3.symm h5.symm h4.symm h6.symm with
          rfl | rfl | rfl | rfl
        · exact absurd rfl hj
        · exact ⟨1, by simp⟩
        · exact ⟨2, by simp [D.k_comm]⟩
        · exact ⟨3, by simp [D.k_comm]⟩
    · subst ha
      fin_cases a
      · exact D.inc_d_X q.1
      · exact D.inc_k_X h2
      · exact (D.k_link p.1 q.1 h3).inc_right
      · exact (D.k_link p.2 q.1 h5).inc_right
  · intro a
    fin_cases a
    · show D.liftColour p q g (D.d q.1) = _
      rw [D.liftColour_dq1 hp0]; simp [fourPattern]
    · show D.liftColour p q g (D.k q.1 q.2) = _
      rw [D.liftColour_kq hp0]; simp [fourPattern]
    · show D.liftColour p q g (D.k p.1 q.1) = _
      rw [D.liftColour_c1 hp0]; simp [fourPattern]
    · show D.liftColour p q g (D.k p.2 q.1) = _
      rw [D.liftColour_c4 hp0]; simp [fourPattern]

/-- Clauses at the internal vertex `X q₂`: the edges `d q₂, k q₁ q₂, k p₁ q₂, k p₂ q₂`. -/
theorem clauses_X_q_snd {p q : Fin 4 × Fin 4} (hp : IsPairing p q) (g : β ⊕ Bool → ℕ × Bool) :
    ClausesAt G (D.liftColour p q g) (D.X q.2) := by
  have hp0 := hp
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  have f01 : D.d q.2 ≠ D.k q.1 q.2 := D.d_ne_k q.2 q.1 q.2 h2
  have f02 : D.d q.2 ≠ D.k p.1 q.2 := D.d_ne_k q.2 p.1 q.2 h4
  have f03 : D.d q.2 ≠ D.k p.2 q.2 := D.d_ne_k q.2 p.2 q.2 h6
  have f12 : D.k q.1 q.2 ≠ D.k p.1 q.2 := fun e => by
    rcases D.k_inj _ _ _ _ h2 h4 e with ⟨a, b⟩ | ⟨a, b⟩ <;> simp_all
  have f13 : D.k q.1 q.2 ≠ D.k p.2 q.2 := fun e => by
    rcases D.k_inj _ _ _ _ h2 h6 e with ⟨a, b⟩ | ⟨a, b⟩ <;> simp_all
  have f23 : D.k p.1 q.2 ≠ D.k p.2 q.2 := fun e => by
    rcases D.k_inj _ _ _ _ h4 h6 e with ⟨a, b⟩ | ⟨a, b⟩ <;> simp_all
  refine clausesAt_of_four _ (inj_ite _ _ _ _ f01 f02 f03 f12 f13 f23) ?_ (P := fourPattern
    (g (Sum.inr true)).1 (liftNewClass (g (Sum.inr false)).1 (g (Sum.inr true)).1)
    (g (Sum.inr true)).2 true)
    ?_ ((fourPattern_clauses (liftNewClass_ne_right _ _) _ _).1)
    ((fourPattern_clauses (liftNewClass_ne_right _ _) _ _).2)
  · intro x
    refine ⟨fun hx => ?_, fun ⟨a, ha⟩ => ?_⟩
    · rcases D.inc_X_closure hx with rfl | ⟨j, hj, rfl⟩
      · exact ⟨0, by simp⟩
      · rcases fin4_others q.2 q.1 p.1 p.2 j h2.symm h1 h4.symm h6.symm h3.symm h5.symm with
          rfl | rfl | rfl | rfl
        · exact absurd rfl hj
        · exact ⟨1, by simp [D.k_comm]⟩
        · exact ⟨2, by simp [D.k_comm]⟩
        · exact ⟨3, by simp [D.k_comm]⟩
    · subst ha
      fin_cases a
      · exact D.inc_d_X q.2
      · exact (D.k_link q.1 q.2 h2).inc_right
      · exact (D.k_link p.1 q.2 h4).inc_right
      · exact (D.k_link p.2 q.2 h6).inc_right
  · intro a
    fin_cases a
    · show D.liftColour p q g (D.d q.2) = _
      rw [D.liftColour_dq2 hp0]; simp [fourPattern]
    · show D.liftColour p q g (D.k q.1 q.2) = _
      rw [D.liftColour_kq hp0]; simp [fourPattern]
    · show D.liftColour p q g (D.k p.1 q.2) = _
      rw [D.liftColour_c3 hp0]; simp [fourPattern]
    · show D.liftColour p q g (D.k p.2 q.2) = _
      rw [D.liftColour_c2 hp0]; simp [fourPattern]

/-- Off the four-pole, the lift is the reduction colouring. -/
theorem liftColour_nonhedge {p q : Fin 4 × Fin 4} (hp : IsPairing p q) (g : β ⊕ Bool → ℕ × Bool)
    {e : β} (hnh : ¬ D.IsHedge e) : D.liftColour p q g e = g (Sum.inl e) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  have hnd : ∀ i, e ≠ D.d i := fun i h => hnh (Or.inl ⟨i, h⟩)
  have hnk : ∀ i j, i ≠ j → e ≠ D.k i j := fun i j hij h => hnh (Or.inr ⟨i, j, hij, h⟩)
  simp only [liftColour, hnd, hnk _ _ h1, hnk _ _ h2, hnk _ _ h3, hnk _ _ h4, hnk _ _ h5,
    hnk _ _ h6, or_self, ite_false]

/-- Each edge of the four-pole has an explicit lift value. -/
theorem liftPhi_dp1 (p q : Fin 4 × Fin 4) : D.liftPhi p q (D.d p.1) = Sum.inr false := by
  simp [liftPhi]

theorem liftPhi_dp2 (p q : Fin 4 × Fin 4) : D.liftPhi p q (D.d p.2) = Sum.inr false := by
  simp [liftPhi]

theorem liftPhi_dq1 {p q : Fin 4 × Fin 4} (hp : IsPairing p q) :
    D.liftPhi p q (D.d q.1) = Sum.inr true := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  have e1 : D.d q.1 ≠ D.d p.1 := D.d_ne_d (fun h => h3 h.symm)
  have e2 : D.d q.1 ≠ D.d p.2 := D.d_ne_d (fun h => h5 h.symm)
  simp [liftPhi, e1, e2]

theorem liftPhi_dq2 {p q : Fin 4 × Fin 4} (hp : IsPairing p q) :
    D.liftPhi p q (D.d q.2) = Sum.inr true := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  have e1 : D.d q.2 ≠ D.d p.1 := D.d_ne_d (fun h => h4 h.symm)
  have e2 : D.d q.2 ≠ D.d p.2 := D.d_ne_d (fun h => h6 h.symm)
  simp [liftPhi, e1, e2]

theorem liftPhi_nonhedge {p q : Fin 4 × Fin 4} (hp : IsPairing p q) {e : β}
    (hnh : ¬ D.IsHedge e) : D.liftPhi p q e = Sum.inl e := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  have hnd : ∀ i, e ≠ D.d i := fun i h => hnh (Or.inl ⟨i, h⟩)
  simp [liftPhi, hnd]

theorem liftPhi_eq_inr_false {p q : Fin 4 × Fin 4} (hp : IsPairing p q) (e : β) :
    D.liftPhi p q e = Sum.inr false ↔ (e = D.d p.1 ∨ e = D.d p.2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  have a11 : D.d p.1 ≠ D.d q.1 := D.d_ne_d h3
  have a12 : D.d p.1 ≠ D.d q.2 := D.d_ne_d h4
  have a21 : D.d p.2 ≠ D.d q.1 := D.d_ne_d h5
  have a22 : D.d p.2 ≠ D.d q.2 := D.d_ne_d h6
  unfold liftPhi
  by_cases c1 : e = D.d p.1 ∨ e = D.d p.2
  · rcases c1 with rfl | rfl <;> simp
  · by_cases c2 : e = D.d q.1 ∨ e = D.d q.2
    · rcases c2 with rfl | rfl <;> simp [a11.symm, a12.symm, a21.symm, a22.symm]
    · simp [c1, c2]

theorem liftPhi_eq_inr_true {p q : Fin 4 × Fin 4} (hp : IsPairing p q) (e : β) :
    D.liftPhi p q e = Sum.inr true ↔ (e = D.d q.1 ∨ e = D.d q.2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  have a11 : D.d p.1 ≠ D.d q.1 := D.d_ne_d h3
  have a12 : D.d p.1 ≠ D.d q.2 := D.d_ne_d h4
  have a21 : D.d p.2 ≠ D.d q.1 := D.d_ne_d h5
  have a22 : D.d p.2 ≠ D.d q.2 := D.d_ne_d h6
  unfold liftPhi
  by_cases c1 : e = D.d p.1 ∨ e = D.d p.2
  · rcases c1 with rfl | rfl <;> simp [a11, a12, a21, a22]
  · by_cases c2 : e = D.d q.1 ∨ e = D.d q.2
    · rcases c2 with rfl | rfl <;> simp [a11.symm, a12.symm, a21.symm, a22.symm]
    · simp [c1, c2]

/-- A `G`-edge at a vertex outside the internal set has its image at the same vertex of the reduction. -/
theorem liftPhi_inc {p q : Fin 4 × Fin 4} (hp : IsPairing p q) {v : α} (hX : v ∉ Set.range D.X)
    (e : β) (he : G.Inc e v) : (D.reduced p q).Inc (D.liftPhi p q e) v := by
  have hp0 := hp
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  by_cases c1 : e = D.d p.1 ∨ e = D.d p.2
  · rcases c1 with rfl | rfl
    · have hv : v = D.v p.1 := D.d_inc_eq he hX
      rw [D.liftPhi_dp1]
      exact ⟨D.v p.2, D.reduced_isLink_inr_false.mpr (Or.inl ⟨hv, rfl⟩)⟩
    · have hv : v = D.v p.2 := D.d_inc_eq he hX
      rw [D.liftPhi_dp2]
      exact ⟨D.v p.1, D.reduced_isLink_inr_false.mpr (Or.inr ⟨hv, rfl⟩)⟩
  · by_cases c2 : e = D.d q.1 ∨ e = D.d q.2
    · rcases c2 with rfl | rfl
      · have hv : v = D.v q.1 := D.d_inc_eq he hX
        rw [D.liftPhi_dq1 hp0]
        exact ⟨D.v q.2, D.reduced_isLink_inr_true.mpr (Or.inl ⟨hv, rfl⟩)⟩
      · have hv : v = D.v q.2 := D.d_inc_eq he hX
        rw [D.liftPhi_dq2 hp0]
        exact ⟨D.v q.1, D.reduced_isLink_inr_true.mpr (Or.inr ⟨hv, rfl⟩)⟩
    · have hnh : ¬ D.IsHedge e := by
        intro hh
        have kout : ∀ i j, i ≠ j → G.Inc (D.k i j) v → v ∈ Set.range D.X := by
          intro i j hij hx
          rcases D.k_inc_X hij hx with h | h
          · exact ⟨i, h.symm⟩
          · exact ⟨j, h.symm⟩
        rcases hedge_cases D hp0 hh with h | h | h | h | h | h | h | h | h | h
        · exact c1 (Or.inl h)
        · exact c1 (Or.inr h)
        · exact c2 (Or.inl h)
        · exact c2 (Or.inr h)
        · rw [h] at he; exact hX (kout _ _ h1 he)
        · rw [h] at he; exact hX (kout _ _ h2 he)
        · rw [h] at he; exact hX (kout _ _ h3 he)
        · rw [h] at he; exact hX (kout _ _ h6 he)
        · rw [h] at he; exact hX (kout _ _ h4 he)
        · rw [h] at he; exact hX (kout _ _ h5 he)
      rw [D.liftPhi_nonhedge hp0 hnh]
      obtain ⟨y, hy⟩ := he
      exact ⟨y, D.reduced_isLink_inl.mpr ⟨hy, hnh⟩⟩

/-- Every incidence of the reduction at an outside vertex comes from a `G`-incidence. -/
theorem liftPhi_surj {p q : Fin 4 × Fin 4} (hp : IsPairing p q) {v : α}
    (h : β ⊕ Bool) (hh : (D.reduced p q).Inc h v) : ∃ e, G.Inc e v ∧ D.liftPhi p q e = h := by
  have hp0 := hp
  obtain ⟨y, hy⟩ := hh
  cases h with
  | inl e' =>
    obtain ⟨hy1, hy2⟩ := D.reduced_isLink_inl.mp hy
    exact ⟨e', ⟨y, hy1⟩, D.liftPhi_nonhedge hp0 hy2⟩
  | inr b =>
    cases b with
    | false =>
      rcases D.reduced_isLink_inr_false.mp hy with ⟨hv, -⟩ | ⟨hv, -⟩
      · exact ⟨D.d p.1, by rw [hv]; exact D.inc_d_v p.1, D.liftPhi_dp1 p q⟩
      · exact ⟨D.d p.2, by rw [hv]; exact D.inc_d_v p.2, D.liftPhi_dp2 p q⟩
    | true =>
      rcases D.reduced_isLink_inr_true.mp hy with ⟨hv, -⟩ | ⟨hv, -⟩
      · exact ⟨D.d q.1, by rw [hv]; exact D.inc_d_v q.1, D.liftPhi_dq1 hp0⟩
      · exact ⟨D.d q.2, by rw [hv]; exact D.inc_d_v q.2, D.liftPhi_dq2 hp0⟩

/-- Distinct `G`-incidences at an outside vertex have distinct images, given distinct ends of pairs. -/
theorem liftPhi_inj {p q : Fin 4 × Fin 4} (hp : IsPairing p q) {v : α} (hX : v ∉ Set.range D.X)
    (hvp : D.v p.1 ≠ D.v p.2) (hvq : D.v q.1 ≠ D.v q.2) {e h' : β}
    (he : G.Inc e v) (he' : G.Inc h' v) (hφ : D.liftPhi p q e = D.liftPhi p q h') : e = h' := by
  have hp0 := hp
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  by_cases cA : e = D.d p.1 ∨ e = D.d p.2
  · have hφA : D.liftPhi p q h' = Sum.inr false := by
      rw [← hφ]; exact (D.liftPhi_eq_inr_false hp0 e).mpr cA
    rcases cA with rfl | rfl <;> rcases (D.liftPhi_eq_inr_false hp0 h').mp hφA with rfl | rfl
    · rfl
    · exact absurd ((D.d_inc_eq he hX).symm.trans (D.d_inc_eq he' hX)) hvp
    · exact absurd ((D.d_inc_eq he' hX).symm.trans (D.d_inc_eq he hX)) hvp
    · rfl
  · by_cases cB : e = D.d q.1 ∨ e = D.d q.2
    · have hφB : D.liftPhi p q h' = Sum.inr true := by
        rw [← hφ]; exact (D.liftPhi_eq_inr_true hp0 e).mpr cB
      rcases cB with rfl | rfl <;> rcases (D.liftPhi_eq_inr_true hp0 h').mp hφB with rfl | rfl
      · rfl
      · exact absurd ((D.d_inc_eq he hX).symm.trans (D.d_inc_eq he' hX)) hvq
      · exact absurd ((D.d_inc_eq he' hX).symm.trans (D.d_inc_eq he hX)) hvq
      · rfl
    · have hφe : D.liftPhi p q e = Sum.inl e := by
        unfold liftPhi; rw [ite_eq_right cA, ite_eq_right cB]
      have hcA : ¬ (h' = D.d p.1 ∨ h' = D.d p.2) := by
        intro hc
        rw [(D.liftPhi_eq_inr_false hp0 h').mpr hc, hφe] at hφ
        exact Sum.inl_ne_inr hφ
      have hcB : ¬ (h' = D.d q.1 ∨ h' = D.d q.2) := by
        intro hc
        rw [(D.liftPhi_eq_inr_true hp0 h').mpr hc, hφe] at hφ
        exact Sum.inl_ne_inr hφ
      have hφh : D.liftPhi p q h' = Sum.inl h' := by
        unfold liftPhi; rw [ite_eq_right hcA, ite_eq_right hcB]
      rw [hφe, hφh] at hφ
      exact Sum.inl_injective hφ

/-- Colour compatibility at an outside vertex: the lift of `g` at the edge `e` is `g` at its image. -/
theorem liftColour_outside {p q : Fin 4 × Fin 4} (hp : IsPairing p q) (g : β ⊕ Bool → ℕ × Bool)
    {v : α} (hX : v ∉ Set.range D.X) {e : β} (he : G.Inc e v) :
    D.liftColour p q g e = g (D.liftPhi p q e) := by
  have hp0 := hp
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  by_cases c1 : e = D.d p.1 ∨ e = D.d p.2
  · rcases c1 with rfl | rfl
    · rw [D.liftPhi_dp1, D.liftColour_dp1]
    · rw [D.liftPhi_dp2, D.liftColour_dp2]
  · by_cases c2 : e = D.d q.1 ∨ e = D.d q.2
    · rcases c2 with rfl | rfl
      · rw [D.liftPhi_dq1 hp0, D.liftColour_dq1 hp0]
      · rw [D.liftPhi_dq2 hp0, D.liftColour_dq2 hp0]
    · have hnh : ¬ D.IsHedge e := by
        intro hh
        have kout : ∀ i j, i ≠ j → G.Inc (D.k i j) v → v ∈ Set.range D.X := by
          intro i j hij hx
          rcases D.k_inc_X hij hx with h | h
          · exact ⟨i, h.symm⟩
          · exact ⟨j, h.symm⟩
        rcases hedge_cases D hp0 hh with h | h | h | h | h | h | h | h | h | h
        · exact c1 (Or.inl h)
        · exact c1 (Or.inr h)
        · exact c2 (Or.inl h)
        · exact c2 (Or.inr h)
        · rw [h] at he; exact hX (kout _ _ h1 he)
        · rw [h] at he; exact hX (kout _ _ h2 he)
        · rw [h] at he; exact hX (kout _ _ h3 he)
        · rw [h] at he; exact hX (kout _ _ h6 he)
        · rw [h] at he; exact hX (kout _ _ h4 he)
        · rw [h] at he; exact hX (kout _ _ h5 he)
      rw [D.liftPhi_nonhedge hp0 hnh, D.liftColour_nonhedge hp0 g hnh]

/-- Clauses at vertices outside the four-pole are transferred from the reduction. -/
theorem clauses_outside {p q : Fin 4 × Fin 4} (hp : IsPairing p q) (g : β ⊕ Bool → ℕ × Bool)
    {v : α} (hX : v ∉ Set.range D.X) (hvp : D.v p.1 ≠ D.v p.2) (hvq : D.v q.1 ≠ D.v q.2)
    (hg : ClausesAt (D.reduced p q) g v) :
    ClausesAt G (D.liftColour p q g) v :=
  (clauses_transfer (φ := D.liftPhi p q)
    (fun e he => ⟨liftPhi_inc D hp hX e he, liftColour_outside D hp g hX he⟩)
    (fun h hh => liftPhi_surj D hp h hh)
    (fun _ _ he he' hφ => liftPhi_inj D hp hX hvp hvq he he' hφ)).mpr hg

/-- Lift of a local ecd colouring of the paired reduction to `G`, with palette `max 3 k`
(paper, `prop:paired-reduction`, lift). Each dangling pair takes the colour of its virtual edge. -/
theorem localECDColoring_lift {p q : Fin 4 × Fin 4} (hp : IsPairing p q) {k : ℕ}
    {g : β ⊕ Bool → ℕ × Bool} (hvp : D.v p.1 ≠ D.v p.2) (hvq : D.v q.1 ≠ D.v q.2)
    (hg : LocalECDColoring (D.reduced p q) k g) :
    LocalECDColoring G (max 3 k) (D.liftColour p q g) := by
  obtain ⟨g1, g2, g3⟩ := hg
  have hcl : ∀ v, ClausesAt G (D.liftColour p q g) v := by
    intro v
    by_cases hX : v ∈ Set.range D.X
    · obtain ⟨i, rfl⟩ := hX
      rcases fin4_others p.1 p.2 q.1 q.2 i hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
          hp.2.2.2.2.2 with rfl | rfl | rfl | rfl
      · exact D.clauses_X_fst hp g
      · exact D.clauses_X_snd hp g
      · exact D.clauses_X_q_fst hp g
      · exact D.clauses_X_q_snd hp g
    · exact clauses_outside D hp g hX hvp hvq ⟨fun e h => g1 v e h, fun e => g2 v e⟩
  have hcp : (g (Sum.inr false)).1 < k :=
    g3 _ ⟨D.v p.1, D.v p.2, (D.reduced_isLink_inr_false).mpr (Or.inl ⟨rfl, rfl⟩)⟩
  have hcq : (g (Sum.inr true)).1 < k :=
    g3 _ ⟨D.v q.1, D.v q.2, (D.reduced_isLink_inr_true).mpr (Or.inl ⟨rfl, rfl⟩)⟩
  refine ⟨fun v e h he hh hne hc => (hcl v).1 e h he hh hne hc, fun v e he => (hcl v).2 e he, ?_⟩
  intro e he
  obtain ⟨x, y, hxy⟩ := Graph.exists_isLink_of_mem_edgeSet he
  by_cases hnh : D.IsHedge e
  · rcases hedge_cases D hp hnh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [D.liftColour_dp1]; exact lt_of_lt_of_le hcp (le_max_right _ _)
    · rw [D.liftColour_dp2]; exact lt_of_lt_of_le hcp (le_max_right _ _)
    · rw [D.liftColour_dq1 hp]; exact lt_of_lt_of_le hcq (le_max_right _ _)
    · rw [D.liftColour_dq2 hp]; exact lt_of_lt_of_le hcq (le_max_right _ _)
    · rw [D.liftColour_kp hp]; exact lt_of_lt_of_le hcp (le_max_right _ _)
    · rw [D.liftColour_kq hp]; exact lt_of_lt_of_le hcq (le_max_right _ _)
    · rw [D.liftColour_c1 hp]; exact lt_of_lt_of_le (liftNewClass_lt _ _) (le_max_left _ _)
    · rw [D.liftColour_c2 hp]; exact lt_of_lt_of_le (liftNewClass_lt _ _) (le_max_left _ _)
    · rw [D.liftColour_c3 hp]; exact lt_of_lt_of_le (liftNewClass_lt _ _) (le_max_left _ _)
    · rw [D.liftColour_c4 hp]; exact lt_of_lt_of_le (liftNewClass_lt _ _) (le_max_left _ _)
  · rw [D.liftColour_nonhedge hp g hnh]
    exact lt_of_lt_of_le (g3 _ ⟨x, y, (D.reduced_isLink_inl (p := p) (q := q)).mpr ⟨hxy, hnh⟩⟩) (le_max_right _ _)

end FourPoleData

end MECD
