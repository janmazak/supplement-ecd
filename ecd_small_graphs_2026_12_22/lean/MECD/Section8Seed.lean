module

public import MECD.Section8Defs
public import MECD.Section8CycRun
public import MECD.PoleChains

@[expose] public section

/-! The marked quartic seed of the large-girth theorem: the graph of Macajova and Mazak obtained
from a doubled cycle, with one of its two Hamilton cycles marked. -/

namespace MECD.Section8

open Graph MECD.PoleChains Fin.NatCast

/-! ### The closure as a graph on copies of the vertices of the doubled cycle -/

/-- The endpoint of the closure at the end `a` of the doubled-cycle edge `e`. -/
noncomputable abbrev cEnd (n : ℕ) (a : Fin (n + 1)) (e : Fin (n + 1) × Bool) :
    Fin (n + 1) ⊕ (Fin (n + 1) × Fin 4) :=
  pieceEndpoint {x : Fin (n + 1) | x ≠ 0} (closureAtt n) a e

/-- Away from the kept vertex, the endpoint is the terminal of the copy. -/
theorem cEnd_of_ne {n : ℕ} {a : Fin (n + 1)} (e : Fin (n + 1) × Bool) (ha : a ≠ 0) :
    cEnd n a e = Sum.inr (a, closureAtt n a e) :=
  pieceEndpoint_mem e ha

/-- At the kept vertex `0` the endpoint is `inl 0`. -/
theorem cEnd_of_eq_zero {n : ℕ} {a : Fin (n + 1)} (e : Fin (n + 1) × Bool) (ha : a = 0) :
    cEnd n a e = Sum.inl 0 := by
  subst ha
  exact pieceEndpoint_not_mem e (by simp)

/-- An endpoint lying in the copy `a` of a piece sits in the copy `c` of the end `c`. -/
theorem cEnd_eq_inr {n : ℕ} {c a : Fin (n + 1)} {e : Fin (n + 1) × Bool} {w : Fin 4}
    (h : cEnd n c e = Sum.inr (a, w)) : c = a ∧ w = closureAtt n c e := by
  by_cases hc : c = 0
  · rw [cEnd_of_eq_zero e hc] at h
    exact absurd h (by simp)
  · rw [cEnd_of_ne e hc] at h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    exact ⟨h.1, h.2.symm⟩

/-- The kept endpoint `inl z` comes from the end `0`. -/
theorem cEnd_eq_inl {n : ℕ} {c z : Fin (n + 1)} {e : Fin (n + 1) × Bool}
    (h : cEnd n c e = Sum.inl z) : c = 0 ∧ z = 0 := by
  by_cases hc : c = 0
  · rw [cEnd_of_eq_zero e hc] at h
    simp only [Sum.inl.injEq] at h
    exact ⟨hc, h.symm⟩
  · rw [cEnd_of_ne e hc] at h
    exact absurd h (by simp)

/-- The closure edge `inl e` joins the endpoints of `e` in the copies of its two ends. -/
theorem closure_isLink_inl {n : ℕ} (e : Fin (n + 1) × Bool) :
    (closureGraph n).IsLink (Sum.inl e) (cEnd n e.1 e) (cEnd n (e.1 + 1) e) :=
  (PieceSubst.isLink_inl_iff e _ _).mpr
    ⟨e.1, e.1 + 1, (doubledCycle_isLink e _ _).mpr (Or.inl ⟨rfl, rfl⟩), rfl, rfl⟩

/-- The closure edge `inr (a, s(p, q))` joins the terminals `p` and `q` of the copy `a`. -/
theorem closure_isLink_inr {n : ℕ} {a : Fin (n + 1)} (ha : a ≠ 0) {p q : Fin 4} (hpq : p ≠ q) :
    (closureGraph n).IsLink (Sum.inr (a, s(p, q))) (Sum.inr (a, p)) (Sum.inr (a, q)) := by
  refine (PieceSubst.isLink_inr_iff a _ _ _).mpr ⟨ha, p, q, ?_, rfl, rfl⟩
  rw [ofSimpleGraph_isLink]
  exact ⟨rfl, (SimpleGraph.mem_edgeSet _).mpr ((SimpleGraph.top_adj p q).mpr hpq)⟩

/-- Vertices of the closure in a copy `a ≠ 0`. -/
theorem closure_vertex_inr_iff {n : ℕ} {a : Fin (n + 1)} {w : Fin 4} :
    (Sum.inr (a, w) : Fin (n + 1) ⊕ (Fin (n + 1) × Fin 4)) ∈ V(closureGraph n) ↔ a ≠ 0 :=
  ⟨fun h => h.1, fun ha => closure_vertex_inr ha w⟩

/-- The ends of an edge `inr (a, s)` of the closure are two terminals of the copy `a`. -/
theorem closure_ends_inr {n : ℕ} {a : Fin (n + 1)} {s : Sym2 (Fin 4)}
    {x y : Fin (n + 1) ⊕ (Fin (n + 1) × Fin 4)}
    (h : (closureGraph n).IsLink (Sum.inr (a, s)) x y) :
    ∃ p q : Fin 4, x = Sum.inr (a, p) ∧ y = Sum.inr (a, q) ∧ s = s(p, q) := by
  obtain ⟨-, p, q, hK, rfl, rfl⟩ := (PieceSubst.isLink_inr_iff a s x y).mp h
  rw [ofSimpleGraph_isLink] at hK
  exact ⟨p, q, rfl, rfl, hK.1⟩

/-- Two closure edges `inr` with the same ends are equal. -/
theorem closure_inr_inr_eq {n : ℕ} {a b : Fin (n + 1)} {s t : Sym2 (Fin 4)}
    {x y : Fin (n + 1) ⊕ (Fin (n + 1) × Fin 4)}
    (h1 : (closureGraph n).IsLink (Sum.inr (a, s)) x y)
    (h2 : (closureGraph n).IsLink (Sum.inr (b, t)) x y) : a = b ∧ s = t := by
  obtain ⟨p, q, hp, hq, rfl⟩ := closure_ends_inr h1
  obtain ⟨p', q', hp', hq', rfl⟩ := closure_ends_inr h2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr_injective (hp.symm.trans hp'))
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Sum.inr_injective (hq.symm.trans hq'))
  exact ⟨rfl, rfl⟩

/-- A closure edge `inl` and a closure edge `inr` never have the same ends. -/
theorem closure_inl_inr_absurd {n : ℕ} (hn : 1 ≤ n) {e : Fin (n + 1) × Bool} {a : Fin (n + 1)}
    {s : Sym2 (Fin 4)} {x y : Fin (n + 1) ⊕ (Fin (n + 1) × Fin 4)}
    (h1 : (closureGraph n).IsLink (Sum.inl e) x y)
    (h2 : (closureGraph n).IsLink (Sum.inr (a, s)) x y) : False := by
  have := doubledCycle_loopless hn
  obtain ⟨p, q, hp, hq, -⟩ := closure_ends_inr h2
  obtain ⟨c, d, hcd, hc, hd⟩ := (PieceSubst.isLink_inl_iff e _ _).mp h1
  have hca : c = a := (cEnd_eq_inr (hc.symm.trans hp)).1
  have hda : d = a := (cEnd_eq_inr (hd.symm.trans hq)).1
  exact hcd.ne (hca.trans hda.symm)

/-- Two closure edges `inl` with a common end in a copy `a` are equal. -/
theorem closure_inl_eq_of_inr {n : ℕ} {e f : Fin (n + 1) × Bool} {a : Fin (n + 1)} {w : Fin 4}
    {x y : Fin (n + 1) ⊕ (Fin (n + 1) × Fin 4)} (hx : x = Sum.inr (a, w))
    (h1 : (closureGraph n).IsLink (Sum.inl e) x y)
    (h2 : (closureGraph n).IsLink (Sum.inl f) x y) : e = f := by
  obtain ⟨c, d, hcd, hc, -⟩ := (PieceSubst.isLink_inl_iff e _ _).mp h1
  obtain ⟨c', d', hcd', hc', -⟩ := (PieceSubst.isLink_inl_iff f _ _).mp h2
  have hc1 := cEnd_eq_inr (hc.symm.trans hx)
  have hc2 := cEnd_eq_inr (hc'.symm.trans hx)
  have hcc : c = c' := hc1.1.trans hc2.1.symm
  subst hcc
  exact closureAtt_injOn c e f hcd.inc_left hcd'.inc_left (hc1.2.symm.trans hc2.2)

/-- A closure edge `inl` cannot join two kept vertices. -/
theorem closure_inl_inl_absurd {n : ℕ} (hn : 1 ≤ n) {e : Fin (n + 1) × Bool}
    {z z' : Fin (n + 1)}
    (h : (closureGraph n).IsLink (Sum.inl e) (Sum.inl z) (Sum.inl z')) : False := by
  have := doubledCycle_loopless hn
  obtain ⟨c, d, hcd, hc, hd⟩ := (PieceSubst.isLink_inl_iff e _ _).mp h
  have hc0 := (cEnd_eq_inl hc.symm).1
  have hd0 := (cEnd_eq_inl hd.symm).1
  exact hcd.ne (hc0.trans hd0.symm)

/-- Two closure edges `inl` with the same ends are equal. -/
theorem closure_inl_eq {n : ℕ} (hn : 1 ≤ n) {e f : Fin (n + 1) × Bool}
    {x y : Fin (n + 1) ⊕ (Fin (n + 1) × Fin 4)}
    (h1 : (closureGraph n).IsLink (Sum.inl e) x y)
    (h2 : (closureGraph n).IsLink (Sum.inl f) x y) : e = f := by
  rcases x with z | ⟨a, w⟩ <;> rcases y with z' | ⟨b, w'⟩
  · exact (closure_inl_inl_absurd hn h1).elim
  · exact closure_inl_eq_of_inr rfl h1.symm h2.symm
  · exact closure_inl_eq_of_inr rfl h1 h2
  · exact closure_inl_eq_of_inr rfl h1 h2

/-- Two closure edges with the same ends are equal. -/
theorem closure_eq_of_isLink {n : ℕ} (hn : 1 ≤ n) {e f : (Fin (n + 1) × Bool) ⊕
    (Fin (n + 1) × Sym2 (Fin 4))} {x y : Fin (n + 1) ⊕ (Fin (n + 1) × Fin 4)}
    (h1 : (closureGraph n).IsLink e x y) (h2 : (closureGraph n).IsLink f x y) : e = f := by
  rcases e with e | ⟨a, s⟩ <;> rcases f with f | ⟨b, t⟩
  · exact congrArg Sum.inl (closure_inl_eq hn h1 h2)
  · exact (closure_inl_inr_absurd hn h1 h2).elim
  · exact (closure_inl_inr_absurd hn h2 h1).elim
  · obtain ⟨rfl, rfl⟩ := closure_inr_inr_eq h1 h2
    rfl

/-- The closure is simple. -/
theorem closure_simple {n : ℕ} (hn : 1 ≤ n) : (closureGraph n).Simple := by
  have := closureGraph_loopless hn
  have key : ∀ ⦃e f : (Fin (n + 1) × Bool) ⊕ (Fin (n + 1) × Sym2 (Fin 4))⦄
      ⦃x y : Fin (n + 1) ⊕ (Fin (n + 1) × Fin 4)⦄,
      (closureGraph n).IsLink e x y → (closureGraph n).IsLink f x y → e = f :=
    fun {e f x y} h1 h2 => closure_eq_of_isLink hn h1 h2
  exact { eq_of_isLink := key }

/-! ### Hamilton routes of the closure -/

/-- The copy `k / 4 + 1` of the route position `k`. -/
noncomputable def copyOf (n k : ℕ) : Fin (n + 1) := ((k / 4 + 1 : ℕ) : Fin (n + 1))

/-- The vertex at position `k` of a route with terminal sequence `W`: `inl 0` at `k = 4 * n`, and
the terminal `W (k % 4)` of the copy `copyOf n k` otherwise. -/
noncomputable def rtV (n : ℕ) (W : ℕ → Fin 4) (k : ℕ) : Fin (n + 1) ⊕ (Fin (n + 1) × Fin 4) :=
  if k = 4 * n then Sum.inl 0 else Sum.inr (copyOf n k, W (k % 4))

/-- The edge leaving position `k` of the route with cross bit `b`: a cross edge `inl (copy, b)` at
the last terminal of a copy, `inl (0, b)` from `inl 0`, and otherwise the edge `s(W j, W (j + 1))`
inside the copy. -/
noncomputable def rtE (n : ℕ) (b : Bool) (W : ℕ → Fin 4) (k : ℕ) :
    (Fin (n + 1) × Bool) ⊕ (Fin (n + 1) × Sym2 (Fin 4)) :=
  if k = 4 * n then Sum.inl (0, b)
  else if k % 4 = 3 then Sum.inl (copyOf n k, b)
  else Sum.inr (copyOf n k, s(W (k % 4), W (k % 4 + 1)))

/-- The terminal sequence `W` of a route with cross bit `b`: the route enters a copy at `W 0`,
leaves it at `W 3`, and visits all four terminals in the order `W 0, W 1, W 2, W 3`. -/
structure RouteData (b : Bool) (W : ℕ → Fin 4) : Prop where
  w0 : W 0 = rightEnd b
  w3 : W 3 = leftEnd b
  inj : ∀ i < 4, ∀ j < 4, W i = W j → i = j
  surj : ∀ w : Fin 4, ∃ j < 4, W j = w

/-- The blue route visits the terminals `1, 2, 0, 3` of each copy. -/
def blueW : ℕ → Fin 4 := fun j => ![1, 2, 0, 3] (j : Fin 4)

/-- The red route visits the terminals `0, 1, 3, 2` of each copy. -/
def redW : ℕ → Fin 4 := fun j => ![0, 1, 3, 2] (j : Fin 4)

theorem blue_routeData : RouteData true blueW := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem red_routeData : RouteData false redW := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem copyOf_val {n k : ℕ} (hk : k < 4 * n) : (copyOf n k).val = k / 4 + 1 := by
  unfold copyOf
  rw [Fin.val_natCast]
  exact Nat.mod_eq_of_lt (by omega)

theorem copyOf_ne_zero {n k : ℕ} (hk : k < 4 * n) : copyOf n k ≠ 0 := by
  intro h
  have h1 := copyOf_val hk
  rw [h, Fin.val_zero] at h1
  omega

theorem copyOf_add_one_of_mod {n k : ℕ} (hk : k % 4 = 3) : copyOf n (k + 1) = copyOf n k + 1 := by
  unfold copyOf
  rw [← Nat.cast_succ]
  congr 1
  omega

theorem copyOf_add_one_of_mod_ne {n k : ℕ} (hk : k % 4 ≠ 3) : copyOf n (k + 1) = copyOf n k := by
  unfold copyOf
  congr 1
  omega

theorem copyOf_top (n : ℕ) : copyOf n (4 * n) = 0 := by
  unfold copyOf
  rw [show 4 * n / 4 + 1 = n + 1 by omega]
  simp

theorem rtV_top (n : ℕ) (W : ℕ → Fin 4) : rtV n W (4 * n) = Sum.inl 0 := by
  unfold rtV
  simp

theorem rtV_of_ne {n k : ℕ} (W : ℕ → Fin 4) (h : k ≠ 4 * n) :
    rtV n W k = Sum.inr (copyOf n k, W (k % 4)) := by
  unfold rtV
  simp [h]

theorem rtV_zero {n : ℕ} (hn : 1 ≤ n) (W : ℕ → Fin 4) : rtV n W 0 = Sum.inr (1, W 0) := by
  rw [rtV_of_ne W (by omega)]
  simp [copyOf]

theorem rtE_top (n : ℕ) (b : Bool) (W : ℕ → Fin 4) : rtE n b W (4 * n) = Sum.inl (0, b) := by
  unfold rtE
  simp

theorem rtE_of_three {n : ℕ} (b : Bool) (W : ℕ → Fin 4) {k : ℕ} (h : k ≠ 4 * n)
    (h3 : k % 4 = 3) : rtE n b W k = Sum.inl (copyOf n k, b) := by
  unfold rtE
  simp [h, h3]

theorem rtE_of_ne_three {n : ℕ} (b : Bool) (W : ℕ → Fin 4) {k : ℕ} (h : k ≠ 4 * n)
    (h3 : k % 4 ≠ 3) : rtE n b W k = Sum.inr (copyOf n k, s(W (k % 4), W (k % 4 + 1))) := by
  unfold rtE
  simp [h, h3]

/-- The closure edge `inl (0, b)` joins `inl 0` to the first terminal of the copy `1`. -/
theorem closure_isLink_zero {n : ℕ} (hn : 1 ≤ n) (b : Bool) :
    (closureGraph n).IsLink (Sum.inl (0, b)) (Sum.inl 0) (Sum.inr (1, rightEnd b)) := by
  have h : (closureGraph n).IsLink (Sum.inl (0, b)) (cEnd n 0 (0, b)) (cEnd n (0 + 1) (0, b)) :=
    closure_isLink_inl (0, b)
  have h1 : (0 : Fin (n + 1)) + 1 ≠ 0 := by
    rw [zero_add]
    exact one_ne_zero_fin hn
  rw [cEnd_of_eq_zero _ rfl, cEnd_of_ne _ h1, closureAtt_right b (self_ne_succ_fin hn 0),
    zero_add] at h
  exact h

/-- Vertices of the route are vertices of the closure. -/
theorem rtV_mem {n : ℕ} (W : ℕ → Fin 4) {k : ℕ} (hk : k < 4 * n + 1) :
    rtV n W k ∈ V(closureGraph n) := by
  by_cases h : k = 4 * n
  · subst h
    rw [rtV_top]
    exact (closure_vertex_inl 0).mpr rfl
  · rw [rtV_of_ne W h]
    exact closure_vertex_inr_iff.mpr (copyOf_ne_zero (by omega))

/-- The route positions below `4 * n + 1` give distinct vertices. -/
theorem rtV_inj {n : ℕ} {b : Bool} {W : ℕ → Fin 4} (hR : RouteData b W) {k k' : ℕ}
    (hk : k < 4 * n + 1) (hk' : k' < 4 * n + 1) (h : rtV n W k = rtV n W k') : k = k' := by
  by_cases h1 : k = 4 * n <;> by_cases h2 : k' = 4 * n
  · omega
  · rw [h1, rtV_top, rtV_of_ne W h2] at h
    exact absurd h (by simp)
  · rw [h2, rtV_top, rtV_of_ne W h1] at h
    exact absurd h (by simp)
  · rw [rtV_of_ne W h1, rtV_of_ne W h2] at h
    obtain ⟨h3, h4⟩ := Prod.mk.inj (Sum.inr_injective h)
    have h5 := congrArg Fin.val h3
    rw [copyOf_val (by omega), copyOf_val (by omega)] at h5
    have h6 := hR.inj _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) h4
    omega

/-- Every vertex of the closure is a vertex of the route below `4 * n + 1`. -/
theorem rtV_surj {n : ℕ} {b : Bool} {W : ℕ → Fin 4} (hR : RouteData b W) {v : Fin (n + 1) ⊕
    (Fin (n + 1) × Fin 4)} (hv : v ∈ V(closureGraph n)) : ∃ k < 4 * n + 1, rtV n W k = v := by
  rcases v with z | ⟨a, w⟩
  · have hz : z = 0 := (closure_vertex_inl z).mp hv
    exact ⟨4 * n, by omega, by rw [rtV_top, hz]⟩
  · have ha : a ≠ 0 := closure_vertex_inr_iff.mp hv
    have ha1 : 1 ≤ a.val := by
      rcases Nat.eq_zero_or_pos a.val with h | h
      · exact absurd (Fin.ext h) ha
      · exact h
    obtain ⟨j, hj, hWj⟩ := hR.surj w
    have hal := a.isLt
    refine ⟨4 * (a.val - 1) + j, by omega, ?_⟩
    have hk : 4 * (a.val - 1) + j < 4 * n := by omega
    have hcop : copyOf n (4 * (a.val - 1) + j) = a := by
      apply Fin.ext
      rw [copyOf_val hk]
      omega
    have hmod : (4 * (a.val - 1) + j) % 4 = j := by omega
    rw [rtV_of_ne W (by omega), hcop, hmod, hWj]

/-- The edge of the route leaving the last position enters `inl 0` from the copy `n`. -/
theorem rtE_isLink {n : ℕ} (hn : 1 ≤ n) {b : Bool} {W : ℕ → Fin 4} (hR : RouteData b W) {k : ℕ}
    (hk : k < 4 * n + 1) :
    (closureGraph n).IsLink (rtE n b W k) (rtV n W k) (rtV n W ((k + 1) % (4 * n + 1))) := by
  by_cases hkn : k = 4 * n
  · subst hkn
    rw [rtE_top, rtV_top, Nat.mod_self, rtV_zero hn, hR.w0]
    exact closure_isLink_zero hn b
  · by_cases h3 : k % 4 = 3
    · have hkl : k < 4 * n := by omega
      rw [rtE_of_three b W hkn h3, rtV_of_ne W hkn, h3, hR.w3]
      have hl := closure_isLink_inl (n := n) (copyOf n k, b)
      rw [cEnd_of_ne _ (copyOf_ne_zero hkl), closureAtt_left] at hl
      by_cases hk1 : k + 1 = 4 * n
      · have hz : copyOf n k + 1 = 0 := by
          rw [← copyOf_add_one_of_mod h3, hk1, copyOf_top]
        rw [Nat.mod_eq_of_lt (by omega : k + 1 < 4 * n + 1), hk1, rtV_top]
        rw [cEnd_of_eq_zero _ hz] at hl
        exact hl
      · have hk1' : k + 1 < 4 * n := by omega
        have hne : copyOf n k + 1 ≠ 0 := by
          rw [← copyOf_add_one_of_mod h3]
          exact copyOf_ne_zero hk1'
        rw [Nat.mod_eq_of_lt (by omega : k + 1 < 4 * n + 1), rtV_of_ne W (by omega),
          copyOf_add_one_of_mod h3, show (k + 1) % 4 = 0 by omega, hR.w0]
        rw [cEnd_of_ne _ hne, closureAtt_right _ (self_ne_succ_fin hn _)] at hl
        exact hl
    · have hkl : k < 4 * n := by omega
      rw [rtE_of_ne_three b W hkn h3, rtV_of_ne W hkn,
        Nat.mod_eq_of_lt (by omega : k + 1 < 4 * n + 1), rtV_of_ne W (by omega),
        copyOf_add_one_of_mod_ne h3, show (k + 1) % 4 = k % 4 + 1 by omega]
      have hne : W (k % 4) ≠ W (k % 4 + 1) := fun h => by
        have := hR.inj _ (by omega) _ (by omega) h
        omega
      exact closure_isLink_inr (copyOf_ne_zero hkl) hne

/-- The route edges below `4 * n + 1` are distinct. -/
theorem rtE_inj {n : ℕ} {b : Bool} {W : ℕ → Fin 4} (hR : RouteData b W) {k k' : ℕ}
    (hk : k < 4 * n + 1) (hk' : k' < 4 * n + 1) (h : rtE n b W k = rtE n b W k') : k = k' := by
  by_cases h1 : k = 4 * n
  · by_cases h2 : k' = 4 * n
    · omega
    · by_cases h3 : k' % 4 = 3
      · rw [h1, rtE_top, rtE_of_three b W h2 h3] at h
        obtain ⟨h4, -⟩ := Prod.mk.inj (Sum.inl_injective h)
        exact absurd h4.symm (copyOf_ne_zero (by omega))
      · rw [h1, rtE_top, rtE_of_ne_three b W h2 h3] at h
        exact absurd h (by simp)
  · by_cases h2 : k' = 4 * n
    · by_cases h3 : k % 4 = 3
      · rw [h2, rtE_top, rtE_of_three b W h1 h3] at h
        obtain ⟨h4, -⟩ := Prod.mk.inj (Sum.inl_injective h)
        exact absurd h4 (copyOf_ne_zero (by omega))
      · rw [h2, rtE_top, rtE_of_ne_three b W h1 h3] at h
        exact absurd h (by simp)
    · by_cases h3 : k % 4 = 3 <;> by_cases h4 : k' % 4 = 3
      · rw [rtE_of_three b W h1 h3, rtE_of_three b W h2 h4] at h
        obtain ⟨h5, -⟩ := Prod.mk.inj (Sum.inl_injective h)
        have h6 := congrArg Fin.val h5
        rw [copyOf_val (n := n) (k := k) (by omega), copyOf_val (n := n) (k := k') (by omega)] at h6
        omega
      · rw [rtE_of_three b W h1 h3, rtE_of_ne_three b W h2 h4] at h
        exact absurd h (by simp)
      · rw [rtE_of_ne_three b W h1 h3, rtE_of_three b W h2 h4] at h
        exact absurd h (by simp)
      · rw [rtE_of_ne_three b W h1 h3, rtE_of_ne_three b W h2 h4] at h
        obtain ⟨h5, h6⟩ := Prod.mk.inj (Sum.inr_injective h)
        have h7 := congrArg Fin.val h5
        rw [copyOf_val (n := n) (k := k) (by omega), copyOf_val (n := n) (k := k') (by omega)] at h7
        have h8 : k % 4 = k' % 4 := by
          rcases Sym2.eq_iff.mp h6 with ⟨e1, -⟩ | ⟨e1, e2⟩
          · exact hR.inj _ (by omega) _ (by omega) e1
          · have e3 := hR.inj _ (by omega) _ (by omega) e1
            have e4 := hR.inj _ (by omega) _ (by omega) e2
            omega
        omega

/-- The blue edges of the closure: the cross edges with bit `true`, and the edges `s(1,2)`,
`s(2,0)`, `s(0,3)` inside a copy. -/
def IsBlueE {n : ℕ} : (Fin (n + 1) × Bool) ⊕ (Fin (n + 1) × Sym2 (Fin 4)) → Prop
  | Sum.inl e => e.2 = true
  | Sum.inr p => p.2 = s(1, 2) ∨ p.2 = s(2, 0) ∨ p.2 = s(0, 3)

/-- The red edges of the closure: the cross edges with bit `false`, and the edges `s(0,1)`,
`s(1,3)`, `s(3,2)` inside a copy. -/
def IsRedE {n : ℕ} : (Fin (n + 1) × Bool) ⊕ (Fin (n + 1) × Sym2 (Fin 4)) → Prop
  | Sum.inl e => e.2 = false
  | Sum.inr p => p.2 = s(0, 1) ∨ p.2 = s(1, 3) ∨ p.2 = s(3, 2)

/-- The closure edge `inl e` is incident with the vertex `inr (a, w)` exactly when `e` meets the
copy `a` at the terminal `w`. -/
theorem closure_inc_inl_inr {n : ℕ} {a : Fin (n + 1)} (ha : a ≠ 0) {w : Fin 4}
    (e : Fin (n + 1) × Bool) :
    (closureGraph n).Inc (Sum.inl e) (Sum.inr (a, w)) ↔
      (doubledCycle n).Inc e a ∧ closureAtt n a e = w := by
  have h := Set.ext_iff.mp (closure_inc_inr_set ha w) (Sum.inl e)
  constructor
  · intro hi
    rcases h.mp hi with ⟨e', he', hee⟩ | ⟨f, -, hf⟩
    · obtain rfl := Sum.inl.inj hee
      exact he'
    · exact absurd hf (by simp)
  · intro hi
    exact h.mpr (Or.inl ⟨e, hi, rfl⟩)

/-- A blue closure edge incident with the vertex `inr (a, w)` is one of the two blue edges at
the terminal `w`. -/
theorem blue_inc_inr {n : ℕ} (hn : 1 ≤ n) {a : Fin (n + 1)} (ha : a ≠ 0) {w : Fin 4}
    {f : (Fin (n + 1) × Bool) ⊕ (Fin (n + 1) × Sym2 (Fin 4))} (hf : IsBlueE f)
    (hinc : (closureGraph n).Inc f (Sum.inr (a, w))) :
    (f = Sum.inl (a, true) ∧ w = 3) ∨
      (∃ c, c + 1 = a ∧ f = Sum.inl (c, true) ∧ w = 1) ∨
      (∃ z, f = Sum.inr (a, z) ∧ (z = s(1, 2) ∨ z = s(2, 0) ∨ z = s(0, 3)) ∧ w ∈ z) := by
  rcases f with e | ⟨c, z⟩
  · have hb : e.2 = true := hf
    obtain ⟨hdoub, hatt⟩ := (closure_inc_inl_inr ha e).mp hinc
    rw [doubledCycle_inc_iff] at hdoub
    rcases hdoub with h1 | h1
    · left
      refine ⟨congrArg Sum.inl (Prod.ext h1 hb), ?_⟩
      simp [closureAtt, h1, hb] at hatt
      exact hatt.symm
    · right; left
      have hne : e.1 ≠ a := fun h => self_ne_succ_fin hn e.1 (h.trans h1.symm)
      refine ⟨e.1, h1, congrArg Sum.inl (Prod.ext rfl hb), ?_⟩
      simp [closureAtt, hne, hb] at hatt
      exact hatt.symm
  · obtain ⟨hc, hK⟩ := (inc_inr_inr ha z w).mp hinc
    have hw : w ∈ z := ((ofSimpleGraph_inc _).mp hK).2
    have hz : z = s(1, 2) ∨ z = s(2, 0) ∨ z = s(0, 3) := hf
    subst hc
    right; right
    exact ⟨z, rfl, hz, hw⟩

theorem blueW_zero : blueW 0 = 1 := rfl

theorem blueW_one : blueW 1 = 2 := rfl

theorem blueW_two : blueW 2 = 0 := rfl

theorem blueW_three : blueW 3 = 3 := rfl

theorem rtE_blue_mod0 {n k : ℕ} (hkn : k ≠ 4 * n) (h : k % 4 = 0) :
    rtE n true blueW k = Sum.inr (copyOf n k, s(1, 2)) := by
  rw [rtE_of_ne_three true blueW hkn (by omega), h]
  rfl

theorem rtE_blue_mod1 {n k : ℕ} (hkn : k ≠ 4 * n) (h : k % 4 = 1) :
    rtE n true blueW k = Sum.inr (copyOf n k, s(2, 0)) := by
  rw [rtE_of_ne_three true blueW hkn (by omega), h]
  rfl

theorem rtE_blue_mod2 {n k : ℕ} (hkn : k ≠ 4 * n) (h : k % 4 = 2) :
    rtE n true blueW k = Sum.inr (copyOf n k, s(0, 3)) := by
  rw [rtE_of_ne_three true blueW hkn (by omega), h]
  rfl

/-- The blue edges at the vertex `k` of the blue route are the edges leaving `k` and entering it,
which are `rtE k` and `rtE k₂` for the predecessor `k₂`. -/
theorem blue_inc {n : ℕ} (hn : 1 ≤ n) {k k₂ : ℕ} (hk : k < 4 * n + 1)
    (hk₂ : (k = 0 ∧ k₂ = 4 * n) ∨ (k ≠ 0 ∧ k₂ + 1 = k))
    {f : (Fin (n + 1) × Bool) ⊕ (Fin (n + 1) × Sym2 (Fin 4))} (hf : IsBlueE f)
    (hinc : (closureGraph n).Inc f (rtV n blueW k)) :
    f = rtE n true blueW k ∨ f = rtE n true blueW k₂ := by
  by_cases hkn : k = 4 * n
  · subst hkn
    rw [rtV_top] at hinc
    rcases f with e | ⟨c, z⟩
    · have hdoub := (closure_inc_inl_zero e).mp hinc
      rw [doubledCycle_inc_iff] at hdoub
      have hb : e.2 = true := hf
      rcases hdoub with h1 | h1
      · exact Or.inl (by rw [rtE_top]; exact congrArg Sum.inl (Prod.ext h1 hb))
      · right
        have hk2 : k₂ + 1 = 4 * n := by
          rcases hk₂ with ⟨h0, -⟩ | ⟨-, h⟩ <;> omega
        have h3 : k₂ % 4 = 3 := by omega
        have hne : k₂ ≠ 4 * n := by omega
        have hc : copyOf n k₂ + 1 = 0 := by
          rw [← copyOf_add_one_of_mod h3, hk2, copyOf_top]
        have he1 : e.1 = copyOf n k₂ := add_right_cancel (h1.trans hc.symm)
        rw [rtE_of_three true blueW hne h3]
        exact congrArg Sum.inl (Prod.ext he1 hb)
    · obtain ⟨y, hy⟩ := hinc
      obtain ⟨p, -, hp, -, -⟩ := closure_ends_inr hy
      exact absurd hp (by simp)
  · have hkl : k < 4 * n := by omega
    have ha := copyOf_ne_zero hkl
    rw [rtV_of_ne blueW hkn] at hinc
    have key := blue_inc_inr hn ha hf hinc
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod with h0 | h1 | h2 | h3
    · rw [h0, blueW_zero] at key
      rcases key with ⟨-, h⟩ | ⟨c, hc, hf', -⟩ | ⟨z, hz', hzs, hw⟩
      · exact absurd h (by decide)
      · by_cases hk0 : k = 0
        · subst hk0
          right
          have hk2 : k₂ = 4 * n := by
            rcases hk₂ with ⟨-, h⟩ | ⟨h, -⟩
            · exact h
            · exact absurd rfl h
          have h1 : copyOf n 0 = 1 := by simp [copyOf]
          rw [h1] at hc
          have hc0 : c = 0 := by simpa using hc
          rw [hk2, rtE_top, hf', hc0]
        · right
          have hk2 : k₂ + 1 = k := by
            rcases hk₂ with ⟨h, -⟩ | ⟨-, h⟩
            · exact absurd h hk0
            · exact h
          have h3 : k₂ % 4 = 3 := by omega
          have hne : k₂ ≠ 4 * n := by omega
          have hcop : copyOf n k₂ + 1 = copyOf n k := by
            rw [← copyOf_add_one_of_mod h3, hk2]
          have hc0 : c = copyOf n k₂ := add_right_cancel (hc.trans hcop.symm)
          rw [rtE_of_three true blueW hne h3, hf', hc0]
      · rcases hzs with rfl | rfl | rfl
        · left
          rw [rtE_blue_mod0 hkn h0, hz']
        · exact absurd hw (by simp)
        · exact absurd hw (by simp)
    · rw [h1, blueW_one] at key
      rcases key with ⟨-, h⟩ | ⟨c, -, -, h⟩ | ⟨z, hz', hzs, hw⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · rcases hzs with rfl | rfl | rfl
        · right
          have hk2 : k₂ + 1 = k := by
            rcases hk₂ with ⟨h, -⟩ | ⟨-, h⟩
            · omega
            · exact h
          have h3 : k₂ % 4 = 0 := by omega
          have hne : k₂ ≠ 4 * n := by omega
          have hcop := copyOf_add_one_of_mod_ne (n := n) (k := k₂) (by omega)
          rw [hk2] at hcop
          rw [rtE_blue_mod0 hne h3, hz', hcop]
        · left
          rw [rtE_blue_mod1 hkn h1, hz']
        · exact absurd hw (by simp)
    · rw [h2, blueW_two] at key
      rcases key with ⟨-, h⟩ | ⟨c, -, -, h⟩ | ⟨z, hz', hzs, hw⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · rcases hzs with rfl | rfl | rfl
        · exact absurd hw (by simp)
        · right
          have hk2 : k₂ + 1 = k := by
            rcases hk₂ with ⟨h, -⟩ | ⟨-, h⟩
            · omega
            · exact h
          have h3 : k₂ % 4 = 1 := by omega
          have hne : k₂ ≠ 4 * n := by omega
          have hcop := copyOf_add_one_of_mod_ne (n := n) (k := k₂) (by omega)
          rw [hk2] at hcop
          rw [rtE_blue_mod1 hne h3, hz', hcop]
        · left
          rw [rtE_blue_mod2 hkn h2, hz']
    · rw [h3, blueW_three] at key
      rcases key with ⟨hf', -⟩ | ⟨c, -, -, h⟩ | ⟨z, hz', hzs, hw⟩
      · left
        rw [rtE_of_three true blueW hkn h3]
        exact hf'
      · exact absurd h (by decide)
      · rcases hzs with rfl | rfl | rfl
        · exact absurd hw (by simp)
        · exact absurd hw (by simp)
        · right
          have hk2 : k₂ + 1 = k := by
            rcases hk₂ with ⟨h, -⟩ | ⟨-, h⟩
            · omega
            · exact h
          have h2' : k₂ % 4 = 2 := by omega
          have hne : k₂ ≠ 4 * n := by omega
          have hcop := copyOf_add_one_of_mod_ne (n := n) (k := k₂) (by omega)
          rw [hk2] at hcop
          rw [rtE_blue_mod2 hne h2', hz', hcop]

/-- The end `s(p, q)` of a closure edge `inr (a, s)` has distinct terminals `p ≠ q`. -/
theorem closure_inr_sym {n : ℕ} {a : Fin (n + 1)} {s : Sym2 (Fin 4)}
    {x y : Fin (n + 1) ⊕ (Fin (n + 1) × Fin 4)}
    (h : (closureGraph n).IsLink (Sum.inr (a, s)) x y) :
    ∃ p q : Fin 4, p ≠ q ∧ s = s(p, q) := by
  obtain ⟨-, p, q, hK, -, -⟩ := (PieceSubst.isLink_inr_iff a s x y).mp h
  rw [ofSimpleGraph_isLink] at hK
  obtain ⟨hs, hmem⟩ := hK
  rw [hs, SimpleGraph.mem_edgeSet] at hmem
  exact ⟨p, q, (SimpleGraph.top_adj p q).mp hmem, hs⟩

/-- The marking of the seed: the red edge leaving each vertex of the closure. -/
def markOf (n : ℕ) (x : Fin (n + 1) ⊕ (Fin (n + 1) × Fin 4)) :
    (Fin (n + 1) × Bool) ⊕ (Fin (n + 1) × Sym2 (Fin 4)) :=
  match x with
  | Sum.inl _ => Sum.inl (0, false)
  | Sum.inr (a, w) =>
    if w = 0 then Sum.inr (a, s(0, 1)) else if w = 1 then Sum.inr (a, s(1, 3))
      else if w = 3 then Sum.inr (a, s(3, 2)) else Sum.inl (a, false)

/-- The marked edge at a vertex `inr (a, w)` of a copy `a ≠ 0` is incident with it. -/
theorem markOf_inc_inr {n : ℕ} {a : Fin (n + 1)} (ha : a ≠ 0) (w : Fin 4) :
    (closureGraph n).Inc (markOf n (Sum.inr (a, w))) (Sum.inr (a, w)) := by
  fin_cases w
  · exact ⟨Sum.inr (a, 1), closure_isLink_inr ha (by decide)⟩
  · exact ⟨Sum.inr (a, 3), closure_isLink_inr ha (by decide)⟩
  · exact (closure_inc_inl_inr ha (a, false)).mpr
      ⟨(doubledCycle_inc_iff _ _).mpr (Or.inl rfl), by rw [closureAtt_left]; rfl⟩
  · exact ⟨Sum.inr (a, 2), closure_isLink_inr ha (by decide)⟩

/-- Every vertex of the closure is incident with its marked edge. -/
theorem markOf_inc {n : ℕ} {x : Fin (n + 1) ⊕ (Fin (n + 1) × Fin 4)}
    (hx : x ∈ V(closureGraph n)) : (closureGraph n).Inc (markOf n x) x := by
  rcases x with z | ⟨a, w⟩
  · have hz : z = 0 := (closure_vertex_inl z).mp hx
    subst hz
    exact (closure_inc_inl_zero (0, false)).mpr ((doubledCycle_inc_iff _ _).mpr (Or.inl rfl))
  · exact markOf_inc_inr (closure_vertex_inr_iff.mp hx) w

/-- Every red closure edge is the marked edge of one of its ends. -/
theorem red_marked {n : ℕ}
    {e : (Fin (n + 1) × Bool) ⊕ (Fin (n + 1) × Sym2 (Fin 4))}
    {x y : Fin (n + 1) ⊕ (Fin (n + 1) × Fin 4)} (h : (closureGraph n).IsLink e x y)
    (hr : IsRedE e) : ∃ z ∈ V(closureGraph n), markOf n z = e := by
  rcases e with ⟨c, b⟩ | ⟨c, t⟩
  · have hb : b = false := hr
    subst hb
    by_cases hc : c = 0
    · subst hc
      exact ⟨Sum.inl 0, (closure_vertex_inl 0).mpr rfl, rfl⟩
    · exact ⟨Sum.inr (c, 2), closure_vertex_inr_iff.mpr hc, by simp [markOf]⟩
  · obtain ⟨p, q, hxp, -, -⟩ := closure_ends_inr h
    have hc : c ≠ 0 := by
      have hx := h.left_mem
      rw [hxp] at hx
      exact closure_vertex_inr_iff.mp hx
    have ht : t = s(0, 1) ∨ t = s(1, 3) ∨ t = s(3, 2) := hr
    rcases ht with rfl | rfl | rfl
    · exact ⟨Sum.inr (c, 0), closure_vertex_inr_iff.mpr hc, by simp [markOf]⟩
    · exact ⟨Sum.inr (c, 1), closure_vertex_inr_iff.mpr hc, by simp [markOf]⟩
    · exact ⟨Sum.inr (c, 3), closure_vertex_inr_iff.mpr hc, by simp [markOf]⟩

/-- Every closure edge is red or blue. -/
theorem red_or_blue {n : ℕ} {e : (Fin (n + 1) × Bool) ⊕ (Fin (n + 1) × Sym2 (Fin 4))}
    {x y : Fin (n + 1) ⊕ (Fin (n + 1) × Fin 4)} (h : (closureGraph n).IsLink e x y) :
    IsRedE e ∨ IsBlueE e := by
  rcases e with ⟨c, b⟩ | ⟨c, t⟩
  · cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  · obtain ⟨p, q, hpq, ht⟩ := closure_inr_sym h
    have key : ∀ p q : Fin 4, p ≠ q → (s(p, q) = s(0, 1) ∨ s(p, q) = s(1, 3) ∨
        s(p, q) = s(3, 2) ∨ s(p, q) = s(1, 2) ∨ s(p, q) = s(2, 0) ∨ s(p, q) = s(0, 3)) := by
      decide
    rcases key p q hpq with h1 | h1 | h1 | h1 | h1 | h1 <;> subst ht <;>
      simp [IsRedE, IsBlueE, h1]

/-- The blue or red route as a cycle of the closure, given by the cyclic sequences of its vertices
and edges. -/
theorem route_cycRun {n : ℕ} (hn : 1 ≤ n) {b : Bool} {W : ℕ → Fin 4} (hR : RouteData b W) :
    CycRun (closureGraph n) (fun i : ZMod (4 * n + 1) => rtV n W i.val)
      (fun i : ZMod (4 * n + 1) => rtE n b W i.val) := by
  have h1 : (1 : ZMod (4 * n + 1)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    exact ZMod.val_injective _ (rtV_inj hR (ZMod.val_lt i) (ZMod.val_lt j) h)
  · intro i j h
    exact ZMod.val_injective _ (rtE_inj hR (ZMod.val_lt i) (ZMod.val_lt j) h)
  · intro i
    have hval : (i + 1).val = (i.val + 1) % (4 * n + 1) := by
      rw [ZMod.val_add, h1]
    show (closureGraph n).IsLink (rtE n b W i.val) (rtV n W i.val) (rtV n W (i + 1).val)
    rw [hval]
    exact rtE_isLink hn hR (ZMod.val_lt i)

/-- The vertices of a route are the vertices of the closure. -/
theorem route_range {n : ℕ} {b : Bool} {W : ℕ → Fin 4} (hR : RouteData b W) :
    Set.range (fun i : ZMod (4 * n + 1) => rtV n W i.val) = V(closureGraph n) := by
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    exact rtV_mem W (ZMod.val_lt i)
  · intro hv
    obtain ⟨k, hk, hkv⟩ := rtV_surj hR hv
    refine ⟨(k : ZMod (4 * n + 1)), ?_⟩
    show rtV n W ((k : ZMod (4 * n + 1)).val) = v
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]
    exact hkv

/-- An elementary cycle through a vertex `v` of a loopless graph has two distinct edges at `v`. -/
theorem cycle_two_inc {α β : Type*} {G : Graph α β} [G.Loopless]
    (C : Graph.Walk.Cycle (G := G)) {v : α} (hv : v ∈ C.vertexSupport) :
    ∃ f1 f2 : β, f1 ≠ f2 ∧ f1 ∈ C.walk.edges ∧ f2 ∈ C.walk.edges ∧ G.Inc f1 v ∧ G.Inc f2 v := by
  classical
  have hc := Graph.Walk.Cycle.countP_incident (fun {_ _ _} h => h.ne) C v
  simp only [hv, ↓reduceIte, List.countP_eq_length_filter] at hc
  obtain ⟨f1, f2, hfl⟩ := List.length_eq_two.mp hc
  have hnd : C.walk.edges.Nodup := C.trail
  have hnd' := List.Nodup.filter (fun e => decide (G.Inc e v)) hnd
  rw [hfl] at hnd'
  have hne : f1 ≠ f2 := by
    rintro rfl
    simp at hnd'
  have hm1 : f1 ∈ C.walk.edges.filter (fun e => decide (G.Inc e v)) := by
    rw [hfl]
    simp
  have hm2 : f2 ∈ C.walk.edges.filter (fun e => decide (G.Inc e v)) := by
    rw [hfl]
    simp
  obtain ⟨h1, h1'⟩ := List.mem_filter.mp hm1
  obtain ⟨h2, h2'⟩ := List.mem_filter.mp hm2
  exact ⟨f1, f2, hne, h1, h2, of_decide_eq_true h1', of_decide_eq_true h2'⟩

/-- A cycle of the closure that avoids the marked edges passes through every vertex: at each of
its vertices both cycle edges are blue, and the blue route gives exactly two blue edges there, so
the blue route is followed around the whole vertex set. -/
theorem blue_cycle_covers {n : ℕ} (hn : 1 ≤ n) (C : Graph.Walk.Cycle (G := closureGraph n))
    (hC : ∀ e ∈ C.walk.edges, ¬ ∃ x ∈ V(closureGraph n), markOf n x = e) :
    V(closureGraph n) ⊆ C.vertexSupport := by
  have := closureGraph_loopless hn
  have hblue : ∀ e ∈ C.walk.edges, IsBlueE e := by
    intro e he
    obtain ⟨a, b, hab, -, -⟩ := C.exists_isLink_of_mem_edgeSupport he
    rcases red_or_blue hab with hr | hb
    · obtain ⟨z, hz, hzm⟩ := red_marked hab hr
      exact absurd ⟨z, hz, hzm⟩ (hC e he)
    · exact hb
  have hval : ∀ i : ZMod (4 * n + 1), (i + 1).val = (i.val + 1) % (4 * n + 1) := by
    intro i
    have h1 : (1 : ZMod (4 * n + 1)).val = 1 := by
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
    rw [ZMod.val_add, h1]
  have hstep : ∀ i : ZMod (4 * n + 1), rtV n blueW i.val ∈ C.vertexSupport →
      rtV n blueW (i + 1).val ∈ C.vertexSupport := by
    intro i hi
    obtain ⟨f1, f2, hne, h1, h2, hinc1, hinc2⟩ := cycle_two_inc C hi
    obtain ⟨k₂, hk₂⟩ : ∃ k₂ : ℕ, (i.val = 0 ∧ k₂ = 4 * n) ∨ (i.val ≠ 0 ∧ k₂ + 1 = i.val) := by
      by_cases h0 : i.val = 0
      · exact ⟨4 * n, Or.inl ⟨h0, rfl⟩⟩
      · exact ⟨i.val - 1, Or.inr ⟨h0, by omega⟩⟩
    have hk := ZMod.val_lt i
    have hA : rtE n true blueW i.val ∈ C.walk.edges := by
      rcases blue_inc hn hk hk₂ (hblue f1 h1) hinc1 with e1 | e1 <;>
        rcases blue_inc hn hk hk₂ (hblue f2 h2) hinc2 with e2 | e2
      · exact absurd (e1.trans e2.symm) hne
      · rw [← e1]
        exact h1
      · rw [← e2]
        exact h2
      · exact absurd (e1.trans e2.symm) hne
    have hexit : (closureGraph n).Inc (rtE n true blueW i.val)
        (rtV n blueW ((i.val + 1) % (4 * n + 1))) :=
      ⟨rtV n blueW i.val, (rtE_isLink hn blue_routeData hk).symm⟩
    rw [hval]
    exact C.inc_mem_vertexSupport hA hexit
  have hbase : C.base ∈ C.vertexSupport := C.base_mem_vertexSupport
  have hbaseV : C.base ∈ V(closureGraph n) := C.vertexSupport_subset_vertexSet hbase
  have hrange := route_range (n := n) blue_routeData
  have hbase' : C.base ∈ Set.range (fun i : ZMod (4 * n + 1) => rtV n blueW i.val) := by
    rw [hrange]
    exact hbaseV
  obtain ⟨i0, hi0⟩ := hbase'
  have hall : ∀ j : ℕ, rtV n blueW (i0 + (j : ZMod (4 * n + 1))).val ∈ C.vertexSupport := by
    intro j
    induction j with
    | zero =>
      rw [Nat.cast_zero, add_zero]
      have hb0 : rtV n blueW i0.val = C.base := hi0
      rw [hb0]
      exact hbase
    | succ j ih =>
      have e : i0 + ((j + 1 : ℕ) : ZMod (4 * n + 1)) = (i0 + (j : ZMod (4 * n + 1))) + 1 := by
        push_cast
        ring
      rw [e]
      exact hstep _ ih
  intro v hv
  have hvr : v ∈ Set.range (fun i : ZMod (4 * n + 1) => rtV n blueW i.val) := by
    rw [hrange]
    exact hv
  obtain ⟨i, rfl⟩ := hvr
  have h := hall (i - i0).val
  rw [ZMod.natCast_zmod_val] at h
  have e2 : i0 + (i - i0) = i := by ring
  rw [e2] at h
  exact h

/-- A closure edge cannot be both red and blue. -/
theorem isRedE_not_isBlueE {n : ℕ} {e : (Fin (n + 1) × Bool) ⊕ (Fin (n + 1) × Sym2 (Fin 4))}
    (hr : IsRedE e) (hb : IsBlueE e) : False := by
  rcases e with ⟨c, b⟩ | ⟨c, t⟩
  · have h1 : b = false := hr
    have h2 : b = true := hb
    rw [h1] at h2
    exact Bool.false_ne_true h2
  · have h1 : t = s(0, 1) ∨ t = s(1, 3) ∨ t = s(3, 2) := hr
    have h2 : t = s(1, 2) ∨ t = s(2, 0) ∨ t = s(0, 3) := hb
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;> simp at h

/-- The route with red bit: its edges are red. -/
theorem rtE_isRedE {n : ℕ} (k : ℕ) : IsRedE (rtE n false redW k) := by
  unfold rtE
  split_ifs with h1 h2
  · rfl
  · rfl
  · have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 := by omega
    rcases hk with h | h | h
    · rw [h]
      exact Or.inl rfl
    · rw [h]
      exact Or.inr (Or.inl rfl)
    · rw [h]
      exact Or.inr (Or.inr rfl)

/-- The route with blue bit: its edges are blue. -/
theorem rtE_isBlueE {n : ℕ} (k : ℕ) : IsBlueE (rtE n true blueW k) := by
  unfold rtE
  split_ifs with h1 h2
  · rfl
  · rfl
  · have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 := by omega
    rcases hk with h | h | h
    · rw [h]
      exact Or.inl rfl
    · rw [h]
      exact Or.inr (Or.inl rfl)
    · rw [h]
      exact Or.inr (Or.inr rfl)

/-- Every cut of the closure separating two vertices is crossed by two red and two blue edges. -/
theorem closure_edgeConnAtLeast {n : ℕ} (hn : 1 ≤ n) : (closureGraph n).EdgeConnAtLeast 4 := by
  intro S hS hne hcomp
  obtain ⟨u, hu⟩ := hne
  obtain ⟨v, hvV, hvS⟩ := hcomp
  have huV : u ∈ V(closureGraph n) := hS hu
  obtain ⟨i, hi⟩ : ∃ i : ZMod (4 * n + 1), rtV n redW i.val = u := by
    have hmem : u ∈ Set.range (fun i : ZMod (4 * n + 1) => rtV n redW i.val) := by
      rw [route_range red_routeData]
      exact huV
    exact hmem
  obtain ⟨j, hj⟩ : ∃ j : ZMod (4 * n + 1), rtV n redW j.val = v := by
    have hmem : v ∈ Set.range (fun i : ZMod (4 * n + 1) => rtV n redW i.val) := by
      rw [route_range red_routeData]
      exact hvV
    exact hmem
  obtain ⟨i', hi'⟩ : ∃ i : ZMod (4 * n + 1), rtV n blueW i.val = u := by
    have hmem : u ∈ Set.range (fun i : ZMod (4 * n + 1) => rtV n blueW i.val) := by
      rw [route_range blue_routeData]
      exact huV
    exact hmem
  obtain ⟨j', hj'⟩ : ∃ j : ZMod (4 * n + 1), rtV n blueW j.val = v := by
    have hmem : v ∈ Set.range (fun i : ZMod (4 * n + 1) => rtV n blueW i.val) := by
      rw [route_range blue_routeData]
      exact hvV
    exact hmem
  obtain ⟨a, b, hab, ha, hb⟩ := (route_cycRun hn red_routeData).two_cut_edges (A := S)
    (i := i) (j := j) (by show rtV n redW i.val ∈ S; rw [hi]; exact hu)
    (by show rtV n redW j.val ∉ S; rw [hj]; exact hvS)
  obtain ⟨c, d, hcd, hc, hd⟩ := (route_cycRun hn blue_routeData).two_cut_edges (A := S)
    (i := i') (j := j') (by show rtV n blueW i'.val ∈ S; rw [hi']; exact hu)
    (by show rtV n blueW j'.val ∉ S; rw [hj']; exact hvS)
  have ha' : rtE n false redW a.val ∈ (closureGraph n).edgeBoundary S := ha
  have hb' : rtE n false redW b.val ∈ (closureGraph n).edgeBoundary S := hb
  have hc' : rtE n true blueW c.val ∈ (closureGraph n).edgeBoundary S := hc
  have hd' : rtE n true blueW d.val ∈ (closureGraph n).edgeBoundary S := hd
  have hRR : rtE n false redW a.val ≠ rtE n false redW b.val :=
    (route_cycRun hn red_routeData).edge_inj.ne hab
  have hBB : rtE n true blueW c.val ≠ rtE n true blueW d.val :=
    (route_cycRun hn blue_routeData).edge_inj.ne hcd
  have hRB : ∀ x y : ZMod (4 * n + 1), rtE n false redW x.val ≠ rtE n true blueW y.val := by
    intro x y h
    exact isRedE_not_isBlueE (rtE_isRedE x.val) (by rw [h]; exact rtE_isBlueE y.val)
  have hsub : ({rtE n false redW a.val, rtE n false redW b.val, rtE n true blueW c.val,
      rtE n true blueW d.val} : Set _) ⊆ (closureGraph n).edgeBoundary S := by
    intro e he
    rcases he with rfl | rfl | rfl | rfl
    · exact ha'
    · exact hb'
    · exact hc'
    · exact hd'
  have hT : ({rtE n false redW a.val, rtE n false redW b.val, rtE n true blueW c.val,
      rtE n true blueW d.val} : Set _).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair hBB]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hRB _ _, hRB _ _⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hRR, hRB _ _, hRB _ _⟩
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [hT] at hle
  exact hle

/-- The edge boundary of the kept vertex `inl 0` is the set of its incident edges. -/
theorem closure_edgeBoundary_inl_zero {n : ℕ} (hn : 1 ≤ n) :
    (closureGraph n).edgeBoundary {Sum.inl 0} = {e | (closureGraph n).Inc e (Sum.inl 0)} := by
  have := closureGraph_loopless hn
  ext e
  constructor
  · rintro ⟨x, hx, y, -, h⟩
    rw [Set.mem_singleton_iff.mp hx] at h
    exact ⟨y, h⟩
  · rintro ⟨y, hy⟩
    exact ⟨Sum.inl 0, rfl, y, fun h => hy.ne (Set.mem_singleton_iff.mp h).symm, hy⟩

/-- The departure list of a walk has the length of the walk. -/
theorem seed_tails_length {α β : Type*} {G : Graph α β} {x y : α} (p : G.Walk x y) :
    p.tails.length = p.length := by
  induction p with
  | nil u => rfl
  | cons e h p ih => simp [Graph.Walk.tails, Graph.Walk.length, ih]

/-- An elementary cycle has as many vertices as edges. -/
theorem cycle_ncard_vertexSupport {α β : Type*} {G : Graph α β} (C : Graph.Walk.Cycle (G := G)) :
    C.vertexSupport.ncard = C.walk.length := by
  classical
  have hset : C.vertexSupport = ↑(C.walk.tails.toFinset) := by
    ext z
    simp [Graph.Walk.Cycle.vertexSupport_eq_tails]
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup C.simple, seed_tails_length]

/-- Replacing all but one vertex of the doubled `(n + 1)`-cycle gives order `4n + 1`.
The only unmarked cycle spans the seed. -/
theorem exists_marked_seed_of_order (n : ℕ) (hn : 1 ≤ n) :
    ∃ (α β : Type) (H : Graph α β) (mark : α → β), H.Simple ∧ V(H).Finite ∧ E(H).Finite ∧
      V(H).ncard = 4 * n + 1 ∧
      (∀ x ∈ V(H), H.degree x = 4) ∧ (∀ x ∈ V(H), H.Inc (mark x) x) ∧
      MECD.Meredith.IsVertexConnectedAt H 2 ∧ IsEdgeConnectivity H 4 ∧
      ¬ Nonempty (EvenCycleDecomposition H) ∧
      ∀ C : Graph.Walk.Cycle (G := H), (∀ e ∈ C.walk.edges, ¬ ∃ x ∈ V(H), mark x = e) →
        4 * n + 1 ≤ C.walk.length := by
  have hcard : V(closureGraph n).ncard = 4 * n + 1 := by
    rw [← route_range (n := n) blue_routeData, ← Set.image_univ,
      Set.ncard_image_of_injective _ (route_cycRun hn blue_routeData).vertex_inj, Set.ncard_univ,
      Nat.card_zmod]
  refine ⟨Fin (n + 1) ⊕ (Fin (n + 1) × Fin 4), (Fin (n + 1) × Bool) ⊕ (Fin (n + 1) × Sym2 (Fin 4)),
    closureGraph n, markOf n, closure_simple hn, Set.toFinite _, Set.toFinite _, hcard, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro x hx
    rcases x with z | ⟨a, w⟩
    · have hz : z = 0 := (closure_vertex_inl z).mp hx
      subst hz
      exact closure_degree_inl hn
    · exact closure_degree_inr hn (closure_vertex_inr_iff.mp hx) w
  · intro x hx
    exact markOf_inc hx
  · exact (route_cycRun hn blue_routeData).isVertexConnectedAt_two (by omega)
      (route_range blue_routeData)
  · unfold IsEdgeConnectivity
    refine ⟨closure_edgeConnAtLeast hn, {Sum.inl 0}, Set.singleton_nonempty _, ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact (closure_vertex_inl 0).mpr rfl
    · intro hsub
      have h1 : (Sum.inr (1, 0) : Fin (n + 1) ⊕ (Fin (n + 1) × Fin 4)) ∈ V(closureGraph n) :=
        closure_vertex_inr_iff.mpr (one_ne_zero_fin hn)
      have h2 := hsub h1
      simp at h2
    · have := closureGraph_loopless hn
      rw [closure_edgeBoundary_inl_zero hn, MECD.ncard_inc_eq_degree, closure_degree_inl hn]
  · exact doubledCycle_substitution_noECD hn 0 (closureAtt n)
      (fun a _ e f he hf h => closureAtt_injOn a e f he hf h)
  · intro C hC
    have hsub := blue_cycle_covers hn C hC
    have hle : V(closureGraph n).ncard ≤ C.vertexSupport.ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [hcard, cycle_ncard_vertexSupport C] at hle
    exact hle

/-- A marking meeting every cycle shorter than `g`. -/
theorem exists_marked_seed (g : ℕ) :
    ∃ (α β : Type) (H : Graph α β) (mark : α → β), H.Simple ∧ V(H).Finite ∧ E(H).Finite ∧
      (∀ x ∈ V(H), H.degree x = 4) ∧ (∀ x ∈ V(H), H.Inc (mark x) x) ∧
      MECD.Meredith.IsVertexConnectedAt H 2 ∧ IsEdgeConnectivity H 4 ∧
      ¬ Nonempty (EvenCycleDecomposition H) ∧
      ∀ C : Graph.Walk.Cycle (G := H), (∀ e ∈ C.walk.edges, ¬ ∃ x ∈ V(H), mark x = e) →
        g ≤ C.walk.length := by
  obtain ⟨α, β, H, mark, hs, hv, he, -, hd, hm, h2, h4, hno, hblue⟩ :=
    exists_marked_seed_of_order (g + 1) (by omega)
  exact ⟨α, β, H, mark, hs, hv, he, hd, hm, h2, h4, hno, fun C hC =>
    le_trans (by omega) (hblue C hC)⟩

end MECD.Section8
