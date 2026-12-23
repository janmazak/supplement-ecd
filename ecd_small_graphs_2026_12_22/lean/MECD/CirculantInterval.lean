module

public import MECD.CirculantExamples
public import MECD.BipartiteECD

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Two small odd steps (`lem:interval`)
-/

namespace MECD.CirculantOdd

open Graph
open scoped Classical

/-! ### The integer Hamilton cycle on `[p, 2p+q)`

The vertices of `[p, 2p+q)` are read along the cycle of the step `p` modulo `p+q`, starting at the
top vertex `2p+q-1`. Position `k` carries the integer `ivW p q k`. -/

/-- Position `k` of the cycle: the step `p` modulo `p+q`, started at `2p+q-1`. -/
def ivW (p q k : ℕ) : ℕ := p + (k * p + (p + q - 1)) % (p + q)

/-- Indicator that position `k` lies in `[p, q)`. -/
def ivX (p q k : ℕ) : ℕ := if ivW p q k < q then 1 else 0

/-- Number of positions `0, ..., k` lying in `[p, q)`. -/
def ivN (p q k : ℕ) : ℕ := ∑ j ∈ Finset.range (k + 1), ivX p q j

theorem ivW_lt {p q : ℕ} (hp : 0 < p) (k : ℕ) :
    p ≤ ivW p q k ∧ ivW p q k < p + (p + q) := by
  unfold ivW
  have := Nat.mod_lt (k * p + (p + q - 1)) (show 0 < p + q by omega)
  constructor <;> omega

theorem ivW_add_period {p q : ℕ} (k : ℕ) : ivW p q (k + (p + q)) = ivW p q k := by
  unfold ivW
  congr 1
  have h : (k + (p + q)) * p + (p + q - 1) = (k * p + (p + q - 1)) + (p + q) * p := by ring
  rw [h, Nat.add_mul_mod_self_left]

theorem ivW_injOn {p q : ℕ} (hcop : Nat.Coprime p q) {j k : ℕ} (hj : j < p + q)
    (hk : k < p + q) (h : ivW p q j = ivW p q k) : j = k := by
  unfold ivW at h
  have h1 : (j * p + (p + q - 1)) % (p + q) = (k * p + (p + q - 1)) % (p + q) := by omega
  have h2 : j * p + (p + q - 1) ≡ k * p + (p + q - 1) [MOD p + q] := h1
  have h3 : j * p ≡ k * p [MOD p + q] := Nat.ModEq.add_right_cancel' _ h2
  have hg : Nat.gcd (p + q) p = 1 := by
    rw [Nat.gcd_comm]
    exact Nat.Coprime.gcd_eq_one (Nat.coprime_self_add_right.mpr hcop)
  have h4 : j ≡ k [MOD p + q] := Nat.ModEq.cancel_right_of_coprime hg h3
  unfold Nat.ModEq at h4
  rwa [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk] at h4

theorem ivW_image {p q : ℕ} (hcop : Nat.Coprime p q) (hp : 0 < p) :
    (Finset.range (p + q)).image (ivW p q) = Finset.Ico p (p + (p + q)) := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_Ico]
    exact ivW_lt hp k
  · rw [Finset.card_image_of_injOn, Nat.card_Ico, Finset.card_range]
    · omega
    · intro j hj k hk hjk
      exact ivW_injOn hcop (Finset.mem_range.mp hj) (Finset.mem_range.mp hk) hjk

theorem ivW_surj {p q : ℕ} (hcop : Nat.Coprime p q) (hp : 0 < p) {x : ℕ}
    (hx1 : p ≤ x) (hx2 : x < p + (p + q)) : ∃ k < p + q, ivW p q k = x := by
  have hx : x ∈ (Finset.range (p + q)).image (ivW p q) := by
    rw [ivW_image hcop hp, Finset.mem_Ico]
    exact ⟨hx1, hx2⟩
  obtain ⟨k, hk, hkx⟩ := Finset.mem_image.mp hx
  exact ⟨k, Finset.mem_range.mp hk, hkx⟩

/-- Consecutive positions differ by the step `p` or by `-q`. -/
theorem add_mod_small {x a c : ℕ} (hx : x < c) (ha : a < c) :
    (x + a) % c = if x + a < c then x + a else x + a - c := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Consecutive positions differ by the step `p` or by `-q`. -/
theorem ivW_succ {p q : ℕ} (hp : 0 < p) (hpq : p < q) (k : ℕ) :
    ivW p q (k + 1) = ivW p q k + p ∨ ivW p q k = ivW p q (k + 1) + q := by
  have hc : 0 < p + q := by omega
  have hr := Nat.mod_lt (k * p + (p + q - 1)) hc
  have hx : (k + 1) * p + (p + q - 1) = (k * p + (p + q - 1)) + p := by ring
  have hmod : ((k + 1) * p + (p + q - 1)) % (p + q) =
      if (k * p + (p + q - 1)) % (p + q) + p < p + q then
        (k * p + (p + q - 1)) % (p + q) + p
      else (k * p + (p + q - 1)) % (p + q) + p - (p + q) := by
    rw [hx, Nat.add_mod, Nat.mod_eq_of_lt (show p < p + q by omega)]
    exact add_mod_small hr (show p < p + q by omega)
  unfold ivW
  rw [hmod]
  split_ifs with h
  · left
    omega
  · right
    omega

theorem ivN_succ (p q k : ℕ) : ivN p q (k + 1) = ivN p q k + ivX p q (k + 1) := by
  unfold ivN
  rw [Finset.sum_range_succ]

theorem ivX_zero {p q : ℕ} (hp : 0 < p) : ivX p q 0 = 0 := by
  unfold ivX ivW
  have h : (0 * p + (p + q - 1)) % (p + q) = p + q - 1 := by
    rw [zero_mul, zero_add]
    exact Nat.mod_eq_of_lt (by omega)
  rw [h]
  split_ifs with h'
  · omega
  · rfl

theorem sum_ivX_range {p q : ℕ} (hcop : Nat.Coprime p q) (hp : 0 < p) :
    ∑ j ∈ Finset.range (p + q), ivX p q j = q - p := by
  have hsum := Finset.sum_image (f := fun x => if x < q then 1 else 0)
    (s := Finset.range (p + q)) (g := ivW p q)
    (fun j hj k hk h => ivW_injOn hcop (Finset.mem_range.mp hj) (Finset.mem_range.mp hk) h)
  rw [ivW_image hcop hp] at hsum
  unfold ivX
  rw [← hsum, Finset.sum_boole]
  have hfilter : (Finset.Ico p (p + (p + q))).filter (fun x => x < q) = Finset.Ico p q := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  rw [hfilter, Nat.card_Ico]
  simp

theorem ivN_last {p q : ℕ} (hcop : Nat.Coprime p q) (hp : 0 < p) :
    ivN p q (p + q - 1) = q - p := by
  unfold ivN
  rw [show p + q - 1 + 1 = p + q by omega]
  exact sum_ivX_range hcop hp

/-! ### Periodicity and the index of a vertex -/

theorem ivW_mul_period {p q : ℕ} (k m : ℕ) : ivW p q (k + (p + q) * m) = ivW p q k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show k + (p + q) * (m + 1) = (k + (p + q) * m) + (p + q) by ring, ivW_add_period, ih]

theorem ivW_eq_iff_mod {p q : ℕ} (hcop : Nat.Coprime p q) (hp : 0 < p) (a b : ℕ) :
    ivW p q a = ivW p q b ↔ a % (p + q) = b % (p + q) := by
  constructor
  · intro h
    have ha : a = a % (p + q) + (p + q) * (a / (p + q)) := (Nat.mod_add_div a (p + q)).symm
    have hb : b = b % (p + q) + (p + q) * (b / (p + q)) := (Nat.mod_add_div b (p + q)).symm
    rw [ha, hb, ivW_mul_period, ivW_mul_period] at h
    exact ivW_injOn hcop (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h
  · intro h
    have ha : a = a % (p + q) + (p + q) * (a / (p + q)) := (Nat.mod_add_div a (p + q)).symm
    have hb : b = b % (p + q) + (p + q) * (b / (p + q)) := (Nat.mod_add_div b (p + q)).symm
    rw [ha, hb, ivW_mul_period, ivW_mul_period, h]

/-! ### Vertices of `ZMod n` and the circulant -/

/-- The vertex of position `k`. -/
def ivV (n p q k : ℕ) : ZMod n := ((ivW p q k : ℕ) : ZMod n)

/-- The neighbourhood of `x` in the circulant with steps `p, q`. -/
def ivNb (n p q : ℕ) (x : ZMod n) : Finset (ZMod n) :=
  {x + (p : ZMod n), x - (p : ZMod n), x + (q : ZMod n), x - (q : ZMod n)}

theorem val_add_natCast {n : ℕ} [NeZero n] (x : ZMod n) (a : ℕ) :
    (x + (a : ZMod n)).val = (x.val + a) % n := by
  rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem val_sub_natCast {n : ℕ} [NeZero n] (x : ZMod n) {a : ℕ} (ha : a ≤ n) :
    (x - (a : ZMod n)).val = (x.val + (n - a)) % n := by
  have h : x - (a : ZMod n) = x + ((n - a : ℕ) : ZMod n) := by
    rw [Nat.cast_sub ha, ZMod.natCast_self]
    ring
  rw [h, val_add_natCast]

theorem ivNb_mem_of {n p q : ℕ} {x y : ZMod n}
    (h : y = x + (p : ZMod n) ∨ y = x - (p : ZMod n) ∨ y = x + (q : ZMod n) ∨ y = x - (q : ZMod n)) :
    y ∈ ivNb n p q x := by
  unfold ivNb
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact h

/-- The four neighbours of `x` are distinct when `2p, 2q, p+q` are nonzero and `p != q`. -/
theorem ivNb_distinct {n p q : ℕ} (hp : 0 < p) (hpq : p < q) (hn : 2 * (2 * p + q - 1) ≤ n)
    (x : ZMod n) :
    (x + (p : ZMod n)) ∉ ({x - (p : ZMod n), x + (q : ZMod n), x - (q : ZMod n)} : Finset _) ∧
    (x - (p : ZMod n)) ∉ ({x + (q : ZMod n), x - (q : ZMod n)} : Finset _) ∧
    (x + (q : ZMod n)) ∉ ({x - (q : ZMod n)} : Finset _) := by
  have hpn : p < n := by omega
  have hqn : q < n := by omega
  have h2p : (p : ZMod n) + (p : ZMod n) ≠ 0 := by
    rw [← Nat.cast_add]
    exact MECD.CirculantExamples.exNatCast_ne_zero (by omega) (by omega)
  have h2q : (q : ZMod n) + (q : ZMod n) ≠ 0 := by
    rw [← Nat.cast_add]
    exact MECD.CirculantExamples.exNatCast_ne_zero (by omega) (by omega)
  have hpq0 : (p : ZMod n) + (q : ZMod n) ≠ 0 := by
    rw [← Nat.cast_add]
    exact MECD.CirculantExamples.exNatCast_ne_zero (by omega) (by omega)
  have hne : (p : ZMod n) ≠ (q : ZMod n) := by
    intro h
    have h' := (ZMod.natCast_eq_natCast_iff' p q n).mp h
    rw [Nat.mod_eq_of_lt hpn, Nat.mod_eq_of_lt hqn] at h'
    omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => h2p ?_, fun h => hne ?_, fun h => hpq0 ?_⟩
    · calc (p : ZMod n) + p = (x + p) - (x - p) := by ring
        _ = 0 := by rw [h, sub_self]
    · calc (p : ZMod n) = (x + p) - x := by ring
        _ = (x + q) - x := by rw [h]
        _ = q := by ring
    · calc (p : ZMod n) + q = (x + p) - (x - q) := by ring
        _ = 0 := by rw [h, sub_self]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => hpq0 ?_, fun h => hne ?_⟩
    · calc (p : ZMod n) + q = (x + q) - (x - p) := by ring
        _ = 0 := by rw [← h, sub_self]
    · have h0 : (q : ZMod n) - p = 0 := by
        calc (q : ZMod n) - p = (x - p) - (x - q) := by ring
          _ = 0 := by rw [h, sub_self]
      exact (sub_eq_zero.mp h0).symm
  · simp only [Finset.mem_singleton]
    intro h
    apply h2q
    calc (q : ZMod n) + q = (x + q) - (x - q) := by ring
      _ = 0 := by rw [h, sub_self]

theorem ivNb_card {n p q : ℕ} (hp : 0 < p) (hpq : p < q) (hn : 2 * (2 * p + q - 1) ≤ n)
    (x : ZMod n) : (ivNb n p q x).card = 4 := by
  obtain ⟨d1, d2, d3⟩ := ivNb_distinct hp hpq hn x
  unfold ivNb
  rw [Finset.card_insert_of_notMem d1, Finset.card_insert_of_notMem d2,
    Finset.card_insert_of_notMem d3, Finset.card_singleton]

/-- The count of neighbours satisfying a predicate, expanded over the four directions. -/
theorem ivNb_filter_card {n p q : ℕ} (hp : 0 < p) (hpq : p < q) (hn : 2 * (2 * p + q - 1) ≤ n)
    (R : ZMod n → Prop) [DecidablePred R] (x : ZMod n) :
    ((ivNb n p q x).filter R).card =
      (if R (x + (p : ZMod n)) then 1 else 0) + (if R (x - (p : ZMod n)) then 1 else 0) +
      (if R (x + (q : ZMod n)) then 1 else 0) + (if R (x - (q : ZMod n)) then 1 else 0) := by
  obtain ⟨d1, d2, d3⟩ := ivNb_distinct hp hpq hn x
  unfold ivNb
  rw [Finset.card_filter, Finset.sum_insert d1, Finset.sum_insert d2, Finset.sum_insert d3,
    Finset.sum_singleton]
  ring

/-- The circulant `C_n(p,q)` as a simple graph on `ZMod n`. -/
def ivGs (n p q : ℕ) : SimpleGraph (ZMod n) :=
  SimpleGraph.circulantGraph ({(p : ZMod n), (q : ZMod n)} : Set (ZMod n))

/-- Adjacency of the circulant `C_n(p,q)` as membership in the neighbourhood. -/
theorem gs_adj_iff {n p q : ℕ} (hp : 0 < p) (hpn : p < n) (hq : 0 < q) (hqn : q < n)
    (x y : ZMod n) : (ivGs n p q).Adj x y ↔ y ∈ ivNb n p q x := by
  unfold ivGs
  rw [MECD.CirculantExamples.exCirc_adj_iff]
  have hp0 : (p : ZMod n) ≠ 0 := MECD.CirculantExamples.exNatCast_ne_zero hp hpn
  have hq0 : (q : ZMod n) ≠ 0 := MECD.CirculantExamples.exNatCast_ne_zero hq hqn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, (h | h) | (h | h)⟩
    · apply ivNb_mem_of
      right; left
      calc y = x - (x - y) := by ring
        _ = x - (p : ZMod n) := by rw [h]
    · apply ivNb_mem_of
      right; right; right
      calc y = x - (x - y) := by ring
        _ = x - (q : ZMod n) := by rw [h]
    · apply ivNb_mem_of
      left
      calc y = (y - x) + x := by ring
        _ = x + (p : ZMod n) := by rw [h]; ring
    · apply ivNb_mem_of
      right; right; left
      calc y = (y - x) + x := by ring
        _ = x + (q : ZMod n) := by rw [h]; ring
  · intro hy
    unfold ivNb at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with h | h | h | h
    · subst h
      refine ⟨fun h' => hp0 ?_, Or.inr (Or.inl (by ring))⟩
      calc (p : ZMod n) = (x + p) - x := by ring
        _ = 0 := by rw [← h', sub_self]
    · subst h
      refine ⟨fun h' => hp0 ?_, Or.inl (Or.inl (by ring))⟩
      calc (p : ZMod n) = x - (x - p) := by ring
        _ = 0 := by rw [← h', sub_self]
    · subst h
      refine ⟨fun h' => hq0 ?_, Or.inr (Or.inr (by ring))⟩
      calc (q : ZMod n) = (x + q) - x := by ring
        _ = 0 := by rw [← h', sub_self]
    · subst h
      refine ⟨fun h' => hq0 ?_, Or.inl (Or.inr (by ring))⟩
      calc (q : ZMod n) = x - (x - q) := by ring
        _ = 0 := by rw [← h', sub_self]

theorem mem_ivNb_comm {n p q : ℕ} (hp : 0 < p) (hpn : p < n) (hq : 0 < q) (hqn : q < n)
    (x y : ZMod n) : y ∈ ivNb n p q x ↔ x ∈ ivNb n p q y := by
  rw [← gs_adj_iff hp hpn hq hqn, ← gs_adj_iff hp hpn hq hqn]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

theorem ivV_eq_iff {n p q : ℕ} (hcop : Nat.Coprime p q) (hp : 0 < p) (hn : 2 * p + q ≤ n)
    (a b : ℕ) : ivV n p q a = ivV n p q b ↔ a % (p + q) = b % (p + q) := by
  unfold ivV
  rw [ZMod.natCast_eq_natCast_iff', ← ivW_eq_iff_mod hcop hp]
  have hlt : ∀ k, ivW p q k < n := fun k => by
    have := (ivW_lt (q := q) hp k).2
    omega
  rw [Nat.mod_eq_of_lt (hlt a), Nat.mod_eq_of_lt (hlt b)]

theorem ivV_succ_cases {n p q : ℕ} (hp : 0 < p) (hpq : p < q) (k : ℕ) :
    ivV n p q (k + 1) = ivV n p q k + (p : ZMod n) ∨
      ivV n p q k = ivV n p q (k + 1) + (q : ZMod n) := by
  unfold ivV
  rcases ivW_succ hp hpq k with h | h
  · left
    rw [h]
    push_cast
    ring
  · right
    rw [h]
    push_cast
    ring

theorem ivV_succ_mem {n p q : ℕ} (hp : 0 < p) (hpq : p < q) (k : ℕ) :
    ivV n p q (k + 1) ∈ ivNb n p q (ivV n p q k) := by
  apply ivNb_mem_of
  rcases ivV_succ_cases (n := n) hp hpq k with h | h
  · left
    exact h
  · right; right; right
    rw [h]
    ring

/-- The index `k - 1` cyclically: `c - 1` for `k = 0`. -/
def ivPv (p q k : ℕ) : ℕ := if k = 0 then p + q - 1 else k - 1

theorem ivPv_lt {p q k : ℕ} (hp : 0 < p) (hk : k < p + q) : ivPv p q k < p + q := by
  unfold ivPv
  split_ifs <;> omega

theorem ivV_pv_succ {n p q : ℕ} (hcop : Nat.Coprime p q) (hp : 0 < p) (hn : 2 * p + q ≤ n)
    {k : ℕ} (hk : k < p + q) : ivV n p q (ivPv p q k + 1) = ivV n p q k := by
  rw [ivV_eq_iff hcop hp hn, Nat.mod_eq_of_lt hk]
  unfold ivPv
  split_ifs with h0
  · subst h0
    rw [show p + q - 1 + 1 = p + q by omega, Nat.mod_self]
  · rw [show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hk]

/-- The class-`0` relation between the vertex `x` and the vertices of positions. -/
def ivT (n p q : ℕ) (x y : ZMod n) : Prop :=
  ∃ j, j < p + q ∧ ivN p q j % 2 = 1 ∧
    ((x = ivV n p q j ∧ y = ivV n p q (j + 1)) ∨ (x = ivV n p q (j + 1) ∧ y = ivV n p q j))

theorem ivT_symm {n p q : ℕ} (x y : ZMod n) : ivT n p q x y ↔ ivT n p q y x := by
  unfold ivT
  constructor <;> rintro ⟨j, hj, hodd, h | h⟩ <;> exact ⟨j, hj, hodd, by tauto⟩

theorem ivT_nbr {n p q : ℕ} (hcop : Nat.Coprime p q) (hp : 0 < p) (hn : 2 * p + q ≤ n)
    {k : ℕ} (hk : k < p + q) (y : ZMod n) :
    ivT n p q (ivV n p q k) y ↔
      (ivN p q k % 2 = 1 ∧ y = ivV n p q (k + 1)) ∨
        (ivN p q (ivPv p q k) % 2 = 1 ∧ y = ivV n p q (ivPv p q k)) := by
  constructor
  · rintro ⟨j, hj, hodd, h | h⟩
    · obtain ⟨hx, hy⟩ := h
      have hkj : k = j := by
        have := (ivV_eq_iff hcop hp hn k j).mp hx
        rwa [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hj] at this
      subst hkj
      exact Or.inl ⟨hodd, hy⟩
    · obtain ⟨hx, hy⟩ := h
      rw [ivV_eq_iff hcop hp hn] at hx
      by_cases hj1 : j + 1 = p + q
      · rw [hj1, Nat.mod_self, Nat.mod_eq_of_lt hk] at hx
        have hk0 : k = 0 := by omega
        subst hk0
        have hpv : ivPv p q 0 = j := by
          show (if (0 : ℕ) = 0 then p + q - 1 else 0 - 1) = j
          simp only [↓reduceIte]
          omega
        right
        rw [hpv]
        exact ⟨hodd, hy⟩
      · rw [Nat.mod_eq_of_lt (show j + 1 < p + q by omega), Nat.mod_eq_of_lt hk] at hx
        have hk1 : k = j + 1 := hx
        subst hk1
        right
        have hpv : ivPv p q (j + 1) = j := by
          show (if j + 1 = 0 then p + q - 1 else j + 1 - 1) = j
          simp only [Nat.add_one_ne_zero, ↓reduceIte]
          omega
        rw [hpv]
        exact ⟨hodd, hy⟩
  · rintro (⟨hodd, hy⟩ | ⟨hodd, hy⟩)
    · exact ⟨k, hk, hodd, Or.inl ⟨rfl, hy⟩⟩
    · refine ⟨ivPv p q k, ivPv_lt hp hk, hodd, Or.inr ⟨?_, hy⟩⟩
      exact (ivV_pv_succ hcop hp hn hk).symm


theorem ivV_val {n p q : ℕ} [NeZero n] (hp : 0 < p) (hn : 2 * p + q ≤ n) (k : ℕ) :
    (ivV n p q k).val = ivW p q k := by
  unfold ivV
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  have := (ivW_lt (q := q) hp k).2
  omega

theorem ivV_surj {n p q : ℕ} [NeZero n] (hcop : Nat.Coprime p q) (hp : 0 < p)
    (x : ZMod n) (hx1 : p ≤ x.val) (hx2 : x.val < p + (p + q)) :
    ∃ k < p + q, ivV n p q k = x := by
  obtain ⟨k, hk, hkx⟩ := ivW_surj hcop hp hx1 hx2
  refine ⟨k, hk, ?_⟩
  unfold ivV
  rw [hkx, ZMod.natCast_zmod_val]

theorem ivN_zero {p q : ℕ} (hp : 0 < p) : ivN p q 0 = 0 := by
  unfold ivN
  simp [ivX_zero hp]

/-- The indicator of an odd count at position `k`. -/
def ivB (p q k : ℕ) : ℕ := if ivN p q k % 2 = 1 then 1 else 0

theorem ivX_le_one (p q k : ℕ) : ivX p q k = 0 ∨ ivX p q k = 1 := by
  unfold ivX
  split_ifs <;> simp

theorem ivB_pair {p q : ℕ} (hcop : Nat.Coprime p q) (hp : 0 < p) (hpq : p < q)
    (hpodd : p % 2 = 1) (hqodd : q % 2 = 1) {k : ℕ} (hk : k < p + q) :
    (ivX p q k = 1 → ivB p q k + ivB p q (ivPv p q k) = 1) ∧
      (ivX p q k = 0 → ivB p q k + ivB p q (ivPv p q k) = 0 ∨
        ivB p q k + ivB p q (ivPv p q k) = 2) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hpv : ivPv p q 0 = p + q - 1 := by
      show (if (0 : ℕ) = 0 then p + q - 1 else 0 - 1) = p + q - 1
      simp only [↓reduceIte]
    have hB0 : ivB p q 0 = 0 := by
      unfold ivB
      rw [ivN_zero hp]
      simp
    have hBl : ivB p q (p + q - 1) = 0 := by
      unfold ivB
      rw [ivN_last hcop hp]
      split_ifs with h
      · omega
      · rfl
    rw [hpv, hB0, hBl]
    constructor
    · intro h
      rw [ivX_zero hp] at h
      exact absurd h (by norm_num)
    · intro _
      left
      rfl
  · have hpv : ivPv p q k = k - 1 := by
      show (if k = 0 then p + q - 1 else k - 1) = k - 1
      simp only [hk0, ↓reduceIte]
    have hsucc : ivN p q k = ivN p q (k - 1) + ivX p q k := by
      have h := ivN_succ p q (k - 1)
      rwa [show k - 1 + 1 = k by omega] at h
    rw [hpv]
    unfold ivB
    rw [hsucc]
    rcases ivX_le_one p q k with h | h <;> rw [h]
    · constructor
      · intro h1
        omega
      · intro _
        split_ifs <;> omega
    · constructor
      · intro _
        split_ifs <;> omega
      · intro h1
        omega

/-- The two neighbours of a cycle vertex in the class `0` relation are distinct. -/
theorem ivV_succ_ne_pv {n p q : ℕ} [NeZero n] (hcop : Nat.Coprime p q) (hp : 0 < p)
    (hpq : p < q) (hpodd : p % 2 = 1) (hqodd : q % 2 = 1) (hn : 2 * p + q ≤ n) {k : ℕ}
    (hk : k < p + q) : ivV n p q (k + 1) ≠ ivV n p q (ivPv p q k) := by
  intro h
  rw [ivV_eq_iff hcop hp hn] at h
  unfold ivPv at h
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte, zero_add] at h
    rw [Nat.mod_eq_of_lt (show 1 < p + q by omega),
      Nat.mod_eq_of_lt (show p + q - 1 < p + q by omega)] at h
    omega
  · simp only [hk0, ↓reduceIte] at h
    rw [Nat.mod_eq_of_lt (show k - 1 < p + q by omega)] at h
    by_cases hk1 : k + 1 = p + q
    · rw [hk1, Nat.mod_self] at h
      omega
    · rw [Nat.mod_eq_of_lt (show k + 1 < p + q by omega)] at h
      omega

theorem ivT_card {n p q : ℕ} [NeZero n] (hcop : Nat.Coprime p q) (hp : 0 < p) (hpq : p < q)
    (hpodd : p % 2 = 1) (hqodd : q % 2 = 1) (hn : 2 * (2 * p + q - 1) ≤ n) {k : ℕ}
    (hk : k < p + q) :
    ((ivNb n p q (ivV n p q k)).filter (ivT n p q (ivV n p q k))).card =
      ivB p q k + ivB p q (ivPv p q k) := by
  have hn' : 2 * p + q ≤ n := by omega
  have hpn : p < n := by omega
  have hqn : q < n := by omega
  have hA : ivV n p q (k + 1) ∈ ivNb n p q (ivV n p q k) := ivV_succ_mem hp hpq k
  have hB : ivV n p q (ivPv p q k) ∈ ivNb n p q (ivV n p q k) := by
    rw [mem_ivNb_comm hp hpn (by omega) hqn]
    have h1 := ivV_succ_mem (n := n) hp hpq (ivPv p q k)
    rwa [ivV_pv_succ hcop hp hn' hk] at h1
  have hne := ivV_succ_ne_pv (n := n) hcop hp hpq hpodd hqodd hn' hk
  have hfilt : (ivNb n p q (ivV n p q k)).filter (ivT n p q (ivV n p q k)) =
      ({ivV n p q (k + 1), ivV n p q (ivPv p q k)} : Finset (ZMod n)).filter
        (ivT n p q (ivV n p q k)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hT⟩
      refine ⟨?_, hT⟩
      rcases (ivT_nbr hcop hp hn' hk y).mp hT with ⟨-, h⟩ | ⟨-, h⟩
      · exact Or.inl h
      · exact Or.inr h
    · rintro ⟨hy, hT⟩
      refine ⟨?_, hT⟩
      rcases hy with h | h
      · rw [h]; exact hA
      · rw [h]; exact hB
  rw [hfilt, Finset.card_filter, Finset.sum_pair hne]
  have h1 : ivT n p q (ivV n p q k) (ivV n p q (k + 1)) ↔ ivN p q k % 2 = 1 := by
    rw [ivT_nbr hcop hp hn' hk]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact h
      · exact absurd h hne
    · intro h
      exact Or.inl ⟨h, rfl⟩
  have h2 : ivT n p q (ivV n p q k) (ivV n p q (ivPv p q k)) ↔
      ivN p q (ivPv p q k) % 2 = 1 := by
    rw [ivT_nbr hcop hp hn' hk]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact absurd h.symm hne
      · exact h
    · intro h
      exact Or.inr ⟨h, rfl⟩
  simp only [ivB, h1, h2]

/-- An endpoint of a class `0` pair is a cycle vertex of position in `[1, c)`. -/
theorem ivT_endpoint {n p q : ℕ} [NeZero n] (hcop : Nat.Coprime p q) (hp : 0 < p)
    (hpq : p < q) (hpodd : p % 2 = 1) (hqodd : q % 2 = 1) {x y : ZMod n}
    (h : ivT n p q x y) : ∃ k, 1 ≤ k ∧ k < p + q ∧ x = ivV n p q k := by
  obtain ⟨j, hj, hodd, hcase⟩ := h
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [ivN_zero hp] at hodd
    omega
  rcases hcase with ⟨hx, -⟩ | ⟨hx, -⟩
  · exact ⟨j, by omega, hj, hx⟩
  · by_cases hj1 : j + 1 < p + q
    · exact ⟨j + 1, by omega, hj1, hx⟩
    · have hjc : j = p + q - 1 := by omega
      rw [hjc, ivN_last hcop hp] at hodd
      omega

theorem ivV_val_lt {n p q : ℕ} [NeZero n] (hcop : Nat.Coprime p q) (hp : 0 < p) (hpq : p < q)
    (hpodd : p % 2 = 1) (hqodd : q % 2 = 1) (hn : 2 * (2 * p + q - 1) ≤ n) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k < p + q) :
    p ≤ (ivV n p q k).val ∧ (ivV n p q k).val < 2 * p + q - 1 := by
  rw [ivV_val hp (by omega)]
  have hne : ivW p q k ≠ 2 * p + q - 1 := by
    intro h
    have h0 : ivW p q k = ivW p q 0 := by
      rw [h]
      unfold ivW
      rw [zero_mul, zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
    have := (ivW_eq_iff_mod hcop hp k 0).mp h0
    rw [Nat.zero_mod, Nat.mod_eq_of_lt hk] at this
    omega
  have := ivW_lt (q := q) hp k
  omega


/-! ### The class-`0` subgraph `S` and its complement `R` -/

/-- The reflection `v -> n-1-v` on representatives. -/
def ivMu (n : ℕ) (x : ZMod n) : ZMod n := -1 - x

/-- Two vertices have representatives of equal parity. -/
def ivSame (n : ℕ) (x y : ZMod n) : Prop := x.val % 2 = y.val % 2

/-- The predicate of edges of the class-`0` subgraph: wrap edges, the paths `T`, and their
reflections. -/
def ivEdgeP (n p q : ℕ) (x y : ZMod n) : Prop :=
  ivSame n x y ∨ ivT n p q x y ∨ ivT n p q (ivMu n x) (ivMu n y)

theorem ivMu_ivMu {n : ℕ} (x : ZMod n) : ivMu n (ivMu n x) = x := by
  unfold ivMu
  ring

theorem ivMu_val {n : ℕ} [NeZero n] (x : ZMod n) : (ivMu n x).val = n - 1 - x.val := by
  have hx : x.val < n := ZMod.val_lt x
  have h : ivMu n x = ((n - 1 - x.val : ℕ) : ZMod n) := by
    rw [Nat.cast_sub (by omega : x.val ≤ n - 1)]
    rw [Nat.cast_sub (by omega : 1 ≤ n), ZMod.natCast_self, ZMod.natCast_zmod_val]
    unfold ivMu
    simp only [Nat.cast_one]
    ring
  rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

theorem ivMu_parity {n : ℕ} [NeZero n] (hn : n % 2 = 1) (x : ZMod n) :
    (ivMu n x).val % 2 = x.val % 2 := by
  rw [ivMu_val]
  have := ZMod.val_lt x
  omega

theorem ivSame_mu {n : ℕ} [NeZero n] (hn : n % 2 = 1) (x y : ZMod n) :
    ivSame n (ivMu n x) (ivMu n y) ↔ ivSame n x y := by
  unfold ivSame
  rw [ivMu_parity hn, ivMu_parity hn]

theorem ivEdgeP_symm {n p q : ℕ} (x y : ZMod n) :
    ivEdgeP n p q x y ↔ ivEdgeP n p q y x := by
  have h1 : ivSame n x y ↔ ivSame n y x := by
    unfold ivSame
    exact eq_comm
  have h2 : ivT n p q x y ↔ ivT n p q y x := ivT_symm x y
  have h3 : ivT n p q (ivMu n x) (ivMu n y) ↔ ivT n p q (ivMu n y) (ivMu n x) :=
    ivT_symm _ _
  unfold ivEdgeP
  tauto

theorem ivEdgeP_mu {n p q : ℕ} [NeZero n] (hn : n % 2 = 1) (x y : ZMod n) :
    ivEdgeP n p q (ivMu n x) (ivMu n y) ↔ ivEdgeP n p q x y := by
  unfold ivEdgeP
  simp only [ivMu_ivMu, ivSame_mu hn]
  tauto

theorem ivGs_adj_mu {n p q : ℕ} (x y : ZMod n) :
    (ivGs n p q).Adj (ivMu n x) (ivMu n y) ↔ (ivGs n p q).Adj x y := by
  unfold ivGs
  rw [MECD.CirculantExamples.exCirc_adj_iff, MECD.CirculantExamples.exCirc_adj_iff]
  have e1 : ivMu n x - ivMu n y = y - x := by unfold ivMu; ring
  have e2 : ivMu n y - ivMu n x = x - y := by unfold ivMu; ring
  rw [e1, e2]
  have hne : ivMu n x ≠ ivMu n y ↔ x ≠ y := by
    constructor
    · intro h h'
      exact h (by rw [h'])
    · intro h h'
      apply h
      have := congrArg (ivMu n) h'
      rwa [ivMu_ivMu, ivMu_ivMu] at this
  rw [hne]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2.symm⟩

/-- The simple graph of the class-`0` edges. -/
def ivSA (n p q : ℕ) : SimpleGraph (ZMod n) :=
  SimpleGraph.fromRel (fun x y => (ivGs n p q).Adj x y ∧ ivEdgeP n p q x y)

/-- The simple graph of the remaining edges. -/
def ivSR (n p q : ℕ) : SimpleGraph (ZMod n) :=
  SimpleGraph.fromRel (fun x y => (ivGs n p q).Adj x y ∧ ¬ ivEdgeP n p q x y)

theorem ivSA_adj {n p q : ℕ} (x y : ZMod n) :
    (ivSA n p q).Adj x y ↔ (ivGs n p q).Adj x y ∧ ivEdgeP n p q x y := by
  unfold ivSA
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exact ⟨h.1.symm, (ivEdgeP_symm x y).mpr h.2⟩
  · rintro ⟨hA, hP⟩
    exact ⟨(ivGs n p q).ne_of_adj hA, Or.inl ⟨hA, hP⟩⟩

theorem ivSR_adj {n p q : ℕ} (x y : ZMod n) :
    (ivSR n p q).Adj x y ↔ (ivGs n p q).Adj x y ∧ ¬ ivEdgeP n p q x y := by
  unfold ivSR
  rw [SimpleGraph.fromRel_adj]
  have hsymm : ¬ ivEdgeP n p q x y ↔ ¬ ivEdgeP n p q y x := not_congr (ivEdgeP_symm x y)
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exact ⟨h.1.symm, fun hP => h.2 ((ivEdgeP_symm x y).mp hP)⟩
  · rintro ⟨hA, hP⟩
    exact ⟨(ivGs n p q).ne_of_adj hA, Or.inl ⟨hA, hP⟩⟩

theorem ivDegA_mu {n p q : ℕ} [NeZero n] (hn : n % 2 = 1) (hp : 0 < p) (hpn : p < n)
    (hq : 0 < q) (hqn : q < n) (x : ZMod n) :
    ((ivNb n p q (ivMu n x)).filter (fun y => ivEdgeP n p q (ivMu n x) y)).card =
      ((ivNb n p q x).filter (fun y => ivEdgeP n p q x y)).card := by
  apply Finset.card_nbij' (ivMu n) (ivMu n)
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter] at ha ⊢
    obtain ⟨ha1, ha2⟩ := ha
    have hadj : (ivGs n p q).Adj (ivMu n x) a := (gs_adj_iff hp hpn hq hqn _ _).mpr ha1
    have h1 : (ivGs n p q).Adj x (ivMu n a) := by
      have := ivGs_adj_mu (n := n) (p := p) (q := q) x (ivMu n a)
      rw [ivMu_ivMu] at this
      exact this.mp hadj
    have h2 : ivEdgeP n p q x (ivMu n a) := by
      have := ivEdgeP_mu (n := n) (p := p) (q := q) hn x (ivMu n a)
      rw [ivMu_ivMu] at this
      exact this.mp ha2
    exact ⟨(gs_adj_iff hp hpn hq hqn _ _).mp h1, h2⟩
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter] at ha ⊢
    obtain ⟨ha1, ha2⟩ := ha
    exact ⟨(gs_adj_iff hp hpn hq hqn _ _).mp ((ivGs_adj_mu x a).mpr
      ((gs_adj_iff hp hpn hq hqn _ _).mpr ha1)), (ivEdgeP_mu (p := p) (q := q) hn x a).mpr ha2⟩
  · intro a _
    exact ivMu_ivMu a
  · intro a _
    exact ivMu_ivMu a

theorem val_add_small {n : ℕ} [NeZero n] (x : ZMod n) {c : ℕ} (h : x.val + c < n) :
    (x + (c : ZMod n)).val = x.val + c := by
  rw [val_add_natCast, Nat.mod_eq_of_lt h]

theorem val_add_big {n : ℕ} [NeZero n] (x : ZMod n) {c : ℕ} (hc : c < n) (h : n ≤ x.val + c) :
    (x + (c : ZMod n)).val = x.val + c - n := by
  have hx := ZMod.val_lt x
  rw [val_add_natCast, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]

theorem val_sub_small {n : ℕ} [NeZero n] (x : ZMod n) {c : ℕ} (hc : c ≤ n) (h : x.val < c) :
    (x - (c : ZMod n)).val = x.val + (n - c) := by
  rw [val_sub_natCast x hc, Nat.mod_eq_of_lt (by omega)]

theorem val_sub_big {n : ℕ} [NeZero n] (x : ZMod n) {c : ℕ} (hc : c ≤ n) (h : c ≤ x.val) :
    (x - (c : ZMod n)).val = x.val - c := by
  have hx := ZMod.val_lt x
  rw [val_sub_natCast x hc, Nat.mod_eq_sub_mod (by omega : n ≤ x.val + (n - c)),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem ivSA_degree {n p q : ℕ} [NeZero n] (hp : 0 < p) (hpn : p < n) (hq : 0 < q)
    (hqn : q < n) (x : ZMod n) :
    (ivSA n p q).degree x = ((ivNb n p q x).filter (fun y => ivEdgeP n p q x y)).card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext y
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter, ivSA_adj, gs_adj_iff hp hpn hq hqn]

theorem ivSR_degree {n p q : ℕ} [NeZero n] (hp : 0 < p) (hpn : p < n) (hq : 0 < q)
    (hqn : q < n) (x : ZMod n) :
    (ivSR n p q).degree x = ((ivNb n p q x).filter (fun y => ¬ ivEdgeP n p q x y)).card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext y
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter, ivSR_adj, gs_adj_iff hp hpn hq hqn]

theorem ivSA_add_SR_degree {n p q : ℕ} [NeZero n] (hp : 0 < p) (hpq : p < q)
    (hn : 2 * (2 * p + q - 1) ≤ n) (x : ZMod n) :
    (ivSA n p q).degree x + (ivSR n p q).degree x = 4 := by
  have hpn : p < n := by omega
  have hqn : q < n := by omega
  rw [ivSA_degree hp hpn (by omega) hqn, ivSR_degree hp hpn (by omega) hqn,
    Finset.card_filter_add_card_filter_not, ivNb_card hp hpq hn]

/-- A class-`0` pair joins vertices of different parity. -/
theorem ivT_parity {n p q : ℕ} [NeZero n] (hp : 0 < p) (hpq : p < q) (hpodd : p % 2 = 1)
    (hqodd : q % 2 = 1) (hn : 2 * p + q ≤ n) {x y : ZMod n} (h : ivT n p q x y) :
    x.val % 2 ≠ y.val % 2 := by
  obtain ⟨j, -, -, hcase⟩ := h
  rcases hcase with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> subst hx <;> subst hy <;>
    rw [ivV_val hp hn, ivV_val hp hn] <;> rcases ivW_succ hp hpq j with h1 | h1 <;>
    omega

theorem ivT_not_mem {n p q : ℕ} [NeZero n] (hcop : Nat.Coprime p q) (hp : 0 < p)
    (hpq : p < q) (hpodd : p % 2 = 1) (hqodd : q % 2 = 1) (hn : 2 * (2 * p + q - 1) ≤ n)
    {x : ZMod n} (hx : ¬ (p ≤ x.val ∧ x.val < 2 * p + q - 1)) (y : ZMod n) :
    ¬ ivT n p q x y := by
  intro h
  obtain ⟨k, hk1, hkc, hxk⟩ := ivT_endpoint hcop hp hpq hpodd hqodd h
  apply hx
  rw [hxk]
  exact ivV_val_lt hcop hp hpq hpodd hqodd hn hk1 hkc

/-- The T-neighbourhood of a vertex outside `[p, 2p+q-1)` is empty. -/
theorem ivTdeg_zero {n p q : ℕ} [NeZero n] (hcop : Nat.Coprime p q) (hp : 0 < p)
    (hpq : p < q) (hpodd : p % 2 = 1) (hqodd : q % 2 = 1) (hn : 2 * (2 * p + q - 1) ≤ n)
    {x : ZMod n} (hx : ¬ (p ≤ x.val ∧ x.val < 2 * p + q - 1)) :
    ((ivNb n p q x).filter (ivT n p q x)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y _ hT
  exact ivT_not_mem hcop hp hpq hpodd hqodd hn hx y hT

/-- A vertex of `[p, 2p+q-1)` is a cycle vertex `k < c`, and its T-neighbourhood is counted by
`ivB` at `k` and its predecessor. -/
theorem ivTdeg_in {n p q : ℕ} [NeZero n] (hcop : Nat.Coprime p q) (hp : 0 < p)
    (hpq : p < q) (hpodd : p % 2 = 1) (hqodd : q % 2 = 1) (hn : 2 * (2 * p + q - 1) ≤ n)
    {x : ZMod n} (hx1 : p ≤ x.val) (hx2 : x.val < 2 * p + q - 1) :
    ∃ k, k < p + q ∧ x = ivV n p q k ∧
      ((ivNb n p q x).filter (ivT n p q x)).card = ivB p q k + ivB p q (ivPv p q k) := by
  obtain ⟨k, hk, hkx⟩ := ivV_surj hcop hp x hx1 (by omega)
  refine ⟨k, hk, hkx.symm, ?_⟩
  rw [← hkx]
  exact ivT_card hcop hp hpq hpodd hqodd hn hk

/-- The `ivSame` part of the degree of a vertex at most `n/2`, in the three ranges of `x.val`. -/
theorem ivWdeg_A {n p q : ℕ} [NeZero n] (hp : 0 < p) (hpq : p < q) (hpodd : p % 2 = 1)
    (hqodd : q % 2 = 1) (hn : 2 * (2 * p + q - 1) ≤ n) (hnodd : n % 2 = 1) {x : ZMod n}
    (ha : x.val < p) : ((ivNb n p q x).filter (ivSame n x)).card = 2 := by
  have hpn : p < n := by omega
  have hqn : q < n := by omega
  have hx := ZMod.val_lt x
  rw [ivNb_filter_card hp hpq hn]
  have e1 := val_add_small (c := p) x (by omega : x.val + p < n)
  have e2 := val_sub_small (c := p) x (by omega : p ≤ n) ha
  have e3 := val_add_small (c := q) x (by omega : x.val + q < n)
  have e4 := val_sub_small (c := q) x (by omega : q ≤ n) (by omega : x.val < q)
  unfold ivSame
  rw [e1, e2, e3, e4]
  split_ifs <;> omega

theorem ivWdeg_B {n p q : ℕ} [NeZero n] (hp : 0 < p) (hpq : p < q) (hpodd : p % 2 = 1)
    (hqodd : q % 2 = 1) (hn : 2 * (2 * p + q - 1) ≤ n) (hnodd : n % 2 = 1) {x : ZMod n}
    (ha1 : p ≤ x.val) (ha2 : x.val < q) : ((ivNb n p q x).filter (ivSame n x)).card = 1 := by
  have hpn : p < n := by omega
  have hqn : q < n := by omega
  have hx := ZMod.val_lt x
  rw [ivNb_filter_card hp hpq hn]
  have e1 := val_add_small (c := p) x (by omega : x.val + p < n)
  have e2 := val_sub_big (c := p) x (by omega : p ≤ n) ha1
  have e3 := val_add_small (c := q) x (by omega : x.val + q < n)
  have e4 := val_sub_small (c := q) x (by omega : q ≤ n) ha2
  unfold ivSame
  rw [e1, e2, e3, e4]
  split_ifs <;> omega

theorem ivWdeg_C {n p q : ℕ} [NeZero n] (hp : 0 < p) (hpq : p < q) (hpodd : p % 2 = 1)
    (hqodd : q % 2 = 1) (hn : 2 * (2 * p + q - 1) ≤ n) (hnodd : n % 2 = 1) {x : ZMod n}
    (ha1 : q ≤ x.val) (ha2 : x.val ≤ n / 2) : ((ivNb n p q x).filter (ivSame n x)).card = 0 := by
  have hpn : p < n := by omega
  have hqn : q < n := by omega
  rw [ivNb_filter_card hp hpq hn]
  have e1 := val_add_small (c := p) x (by omega : x.val + p < n)
  have e2 := val_sub_big (c := p) x (by omega : p ≤ n) (by omega : p ≤ x.val)
  have e3 := val_add_small (c := q) x (by omega : x.val + q < n)
  have e4 := val_sub_big (c := q) x (by omega : q ≤ n) ha1
  unfold ivSame
  rw [e1, e2, e3, e4]
  split_ifs <;> omega

/-- Splitting the degree of a vertex at most `n/2`: the same-parity neighbours and the
class-`0` neighbours. -/
theorem ivDegA_left {n p q : ℕ} [NeZero n] (hcop : Nat.Coprime p q) (hp : 0 < p)
    (hpq : p < q) (hpodd : p % 2 = 1) (hqodd : q % 2 = 1) (hn : 2 * (2 * p + q - 1) ≤ n)
    (hnodd : n % 2 = 1) {x : ZMod n} (hx : x.val ≤ n / 2) :
    ((ivNb n p q x).filter (fun y => ivEdgeP n p q x y)).card =
      ((ivNb n p q x).filter (ivSame n x)).card + ((ivNb n p q x).filter (ivT n p q x)).card := by
  have hmu : ∀ y, ¬ ivT n p q (ivMu n x) (ivMu n y) := by
    intro y
    apply ivT_not_mem hcop hp hpq hpodd hqodd hn _ _
    rw [ivMu_val]
    omega
  have hcong : (ivNb n p q x).filter (fun y => ivEdgeP n p q x y) =
      (ivNb n p q x).filter (fun y => ivSame n x y ∨ ivT n p q x y) := by
    apply Finset.filter_congr
    intro y _
    unfold ivEdgeP
    constructor
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h (hmu y)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  rw [hcong, Finset.filter_or, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_filter]
  intro y _ h1 h2
  exact (ivT_parity hp hpq hpodd hqodd (by omega) h2) h1


/-- On the left half the class-`0` degree is `0` or `2`. -/
theorem ivDegA_val_le {n p q : ℕ} [NeZero n] (hcop : Nat.Coprime p q) (hp : 0 < p)
    (hpq : p < q) (hpodd : p % 2 = 1) (hqodd : q % 2 = 1) (hn : 2 * (2 * p + q - 1) ≤ n)
    (hnodd : n % 2 = 1) {x : ZMod n} (hx : x.val ≤ n / 2) :
    ((ivNb n p q x).filter (fun y => ivEdgeP n p q x y)).card % 2 = 0 ∧
      ((ivNb n p q x).filter (fun y => ivEdgeP n p q x y)).card ≤ 2 := by
  rw [ivDegA_left hcop hp hpq hpodd hqodd hn hnodd hx]
  have hn' : 2 * p + q ≤ n := by omega
  by_cases h1 : x.val < p
  · rw [ivWdeg_A hp hpq hpodd hqodd hn hnodd h1, ivTdeg_zero hcop hp hpq hpodd hqodd hn
      (by omega)]
    omega
  · by_cases h2 : x.val < q
    · obtain ⟨k, hk, hxk, hcard⟩ := ivTdeg_in hcop hp hpq hpodd hqodd hn (by omega)
        (by omega : x.val < 2 * p + q - 1)
      have hval : x.val = ivW p q k := by
        rw [hxk, ivV_val hp hn']
      have hX : ivX p q k = 1 := by
        unfold ivX
        split_ifs with h
        · rfl
        · omega
      have hsum := (ivB_pair hcop hp hpq hpodd hqodd hk).1 hX
      rw [ivWdeg_B hp hpq hpodd hqodd hn hnodd (by omega) h2, hcard]
      omega
    · by_cases h3 : x.val < 2 * p + q - 1
      · obtain ⟨k, hk, hxk, hcard⟩ := ivTdeg_in hcop hp hpq hpodd hqodd hn (by omega) h3
        have hval : x.val = ivW p q k := by
          rw [hxk, ivV_val hp hn']
        have hX : ivX p q k = 0 := by
          unfold ivX
          split_ifs with h
          · omega
          · rfl
        have hsum := (ivB_pair hcop hp hpq hpodd hqodd hk).2 hX
        rw [ivWdeg_C hp hpq hpodd hqodd hn hnodd (by omega) hx, hcard]
        omega
      · rw [ivWdeg_C hp hpq hpodd hqodd hn hnodd (by omega) hx, ivTdeg_zero hcop hp hpq hpodd
          hqodd hn (by omega)]
        omega

/-- The class-`0` degree is `0` or `2` at every vertex. -/
theorem ivDegA_all {n p q : ℕ} [NeZero n] (hcop : Nat.Coprime p q) (hp : 0 < p)
    (hpn : p < n) (hq : 0 < q) (hqn : q < n) (hpq : p < q) (hpodd : p % 2 = 1)
    (hqodd : q % 2 = 1) (hn : 2 * (2 * p + q - 1) ≤ n) (hnodd : n % 2 = 1) (x : ZMod n) :
    ((ivNb n p q x).filter (fun y => ivEdgeP n p q x y)).card % 2 = 0 ∧
      ((ivNb n p q x).filter (fun y => ivEdgeP n p q x y)).card ≤ 2 := by
  by_cases hx : x.val ≤ n / 2
  · exact ivDegA_val_le hcop hp hpq hpodd hqodd hn hnodd hx
  · have hmu := ivDegA_mu hnodd hp hpn hq hqn x
    rw [← hmu]
    apply ivDegA_val_le hcop hp hpq hpodd hqodd hn hnodd
    rw [ivMu_val]
    omega

theorem ivDegR_all {n p q : ℕ} [NeZero n] (hcop : Nat.Coprime p q) (hp : 0 < p)
    (hpn : p < n) (hq : 0 < q) (hqn : q < n) (hpq : p < q) (hpodd : p % 2 = 1)
    (hqodd : q % 2 = 1) (hn : 2 * (2 * p + q - 1) ≤ n) (hnodd : n % 2 = 1) (x : ZMod n) :
    (ivSR n p q).degree x % 2 = 0 ∧ (ivSR n p q).degree x ≤ 4 := by
  have h := ivSA_add_SR_degree hp hpq hn x
  have h2 := ivDegA_all hcop hp hpn hq hqn hpq hpodd hqodd hn hnodd x
  rw [ivSA_degree hp hpn hq hqn] at h
  omega

/-- Wrap edges (of even integer difference) cross the middle of `[0, n)`. -/
theorem ivWrap_cross {n p q : ℕ} [NeZero n] (hp : 0 < p) (hpq : p < q) (hpodd : p % 2 = 1)
    (hqodd : q % 2 = 1) (hn : 2 * (2 * p + q - 1) ≤ n) (hnodd : n % 2 = 1) {x y : ZMod n}
    (hadj : (ivGs n p q).Adj x y) (hsame : ivSame n x y) :
    (x.val ≤ n / 2 ∧ n / 2 < y.val) ∨ (y.val ≤ n / 2 ∧ n / 2 < x.val) := by
  have hpn : p < n := by omega
  have hqn : q < n := by omega
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  rw [gs_adj_iff hp hpn (by omega) hqn] at hadj
  unfold ivSame at hsame
  simp only [ivNb, Finset.mem_insert, Finset.mem_singleton] at hadj
  rcases hadj with h | h | h | h
  · subst h
    by_cases hc : x.val + p < n
    · rw [val_add_small (c := p) x hc] at hsame
      exfalso
      omega
    · rw [val_add_big (c := p) x hpn (by omega)]
      right
      constructor <;> omega
  · subst h
    by_cases hc : x.val < p
    · rw [val_sub_small (c := p) x (by omega) hc]
      left
      constructor <;> omega
    · rw [val_sub_big (c := p) x (by omega) (by omega)] at hsame
      exfalso
      omega
  · subst h
    by_cases hc : x.val + q < n
    · rw [val_add_small (c := q) x hc] at hsame
      exfalso
      omega
    · rw [val_add_big (c := q) x hqn (by omega)]
      right
      constructor <;> omega
  · subst h
    by_cases hc : x.val < q
    · rw [val_sub_small (c := q) x (by omega) hc]
      left
      constructor <;> omega
    · rw [val_sub_big (c := q) x (by omega) (by omega)] at hsame
      exfalso
      omega

/-- The vertices of a class-`0` pair lie strictly below the top `2p+q-1`. -/
theorem ivT_lt_top {n p q : ℕ} [NeZero n] (hcop : Nat.Coprime p q) (hp : 0 < p)
    (hpq : p < q) (hpodd : p % 2 = 1) (hqodd : q % 2 = 1) (hn : 2 * (2 * p + q - 1) ≤ n)
    {x y : ZMod n} (h : ivT n p q x y) : x.val < 2 * p + q - 1 ∧ y.val < 2 * p + q - 1 := by
  constructor
  · obtain ⟨k, hk1, hkc, hxk⟩ := ivT_endpoint hcop hp hpq hpodd hqodd h
    rw [hxk]
    exact (ivV_val_lt hcop hp hpq hpodd hqodd hn hk1 hkc).2
  · obtain ⟨k, hk1, hkc, hyk⟩ := ivT_endpoint hcop hp hpq hpodd hqodd ((ivT_symm x y).mp h)
    rw [hyk]
    exact (ivV_val_lt hcop hp hpq hpodd hqodd hn hk1 hkc).2

/-- The colouring of the class-`0` graph: parity xor side of the middle. -/
def ivColS (n : ℕ) (x : ZMod n) : Bool := decide (x.val % 2 = 1) != decide (n / 2 < x.val)

/-- The colouring of the complement: parity. -/
def ivColR (n : ℕ) (x : ZMod n) : Bool := decide (x.val % 2 = 1)

theorem ivSA_bip {n p q : ℕ} [NeZero n] (hcop : Nat.Coprime p q) (hp : 0 < p) (hpq : p < q)
    (hpodd : p % 2 = 1) (hqodd : q % 2 = 1) (hn : 2 * (2 * p + q - 1) ≤ n)
    (hnodd : n % 2 = 1) {x y : ZMod n} (h : (ivSA n p q).Adj x y) : ivColS n x ≠ ivColS n y := by
  rw [ivSA_adj] at h
  obtain ⟨hadj, hP⟩ := h
  have hn' : 2 * p + q ≤ n := by omega
  rcases hP with hS | hT | hT'
  · have hw := ivWrap_cross hp hpq hpodd hqodd hn hnodd hadj hS
    unfold ivSame at hS
    unfold ivColS
    have hx := ZMod.val_lt x
    have hy := ZMod.val_lt y
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      by_cases ha : x.val % 2 = 1 <;> by_cases hb : y.val % 2 = 1 <;>
      by_cases hc : n / 2 < x.val <;> by_cases hd : n / 2 < y.val <;>
      simp only [ha, hb, hc, hd, decide_true, decide_false] <;> first | decide | omega
  · have hpar := ivT_parity hp hpq hpodd hqodd hn' hT
    have hl := ivT_lt_top hcop hp hpq hpodd hqodd hn hT
    unfold ivColS
    have hx := ZMod.val_lt x
    have hy := ZMod.val_lt y
    by_cases ha : x.val % 2 = 1 <;> by_cases hb : y.val % 2 = 1 <;>
      by_cases hc : n / 2 < x.val <;> by_cases hd : n / 2 < y.val <;>
      simp only [ha, hb, hc, hd, decide_true, decide_false] <;> first | decide | omega
  · have hpar := ivT_parity hp hpq hpodd hqodd hn' hT'
    have hl := ivT_lt_top hcop hp hpq hpodd hqodd hn hT'
    rw [ivMu_val, ivMu_val] at hl
    have hx := ZMod.val_lt x
    have hy := ZMod.val_lt y
    rw [ivMu_val, ivMu_val] at hpar
    unfold ivColS
    by_cases ha : x.val % 2 = 1 <;> by_cases hb : y.val % 2 = 1 <;>
      by_cases hc : n / 2 < x.val <;> by_cases hd : n / 2 < y.val <;>
      simp only [ha, hb, hc, hd, decide_true, decide_false] <;> first | decide | omega

theorem ivSR_bip {n p q : ℕ} [NeZero n]
    {x y : ZMod n} (h : (ivSR n p q).Adj x y) : ivColR n x ≠ ivColR n y := by
  rw [ivSR_adj] at h
  obtain ⟨-, hP⟩ := h
  have hs : ¬ ivSame n x y := fun hs => hP (Or.inl hs)
  unfold ivSame at hs
  unfold ivColR
  by_cases ha : x.val % 2 = 1 <;> by_cases hb : y.val % 2 = 1 <;>
    simp only [ha, hb, decide_true, decide_false] <;> first | decide | omega

/-- The colouring of the union: class-`0` edges keep their bit from `fS`, the other edges are
shifted to classes `1` and `2` by `fR`. -/
noncomputable def ivCombF {α : Type*} (SA : SimpleGraph α) (fS fR : Sym2 α → ℕ × Bool) (e : Sym2 α) :
    ℕ × Bool :=
  if e ∈ SA.edgeSet then (0, (fS e).2) else ((fR e).1 + 1, (fR e).2)

theorem ivCombF_fst_A {α : Type*} (SA : SimpleGraph α) (fS fR : Sym2 α → ℕ × Bool) {e : Sym2 α}
    (h : e ∈ SA.edgeSet) : (ivCombF SA fS fR e).1 = 0 := by
  simp [ivCombF, h]

theorem ivCombF_snd_A {α : Type*} (SA : SimpleGraph α) (fS fR : Sym2 α → ℕ × Bool) {e : Sym2 α}
    (h : e ∈ SA.edgeSet) : (ivCombF SA fS fR e).2 = (fS e).2 := by
  simp [ivCombF, h]

theorem ivCombF_fst_B {α : Type*} (SA : SimpleGraph α) (fS fR : Sym2 α → ℕ × Bool) {e : Sym2 α}
    (h : e ∉ SA.edgeSet) : (ivCombF SA fS fR e).1 = (fR e).1 + 1 := by
  simp [ivCombF, h]

theorem ivCombF_snd_B {α : Type*} (SA : SimpleGraph α) (fS fR : Sym2 α → ℕ × Bool) {e : Sym2 α}
    (h : e ∉ SA.edgeSet) : (ivCombF SA fS fR e).2 = (fR e).2 := by
  simp [ivCombF, h]

/-- Combining local colourings of two edge-disjoint spanning subgraphs whose union is `Gs`. -/
theorem ivCombine {α : Type*} (Gs SA SR : SimpleGraph α)
    (hsplit : ∀ e ∈ Gs.edgeSet, e ∈ SA.edgeSet ↔ e ∉ SR.edgeSet)
    (hSA : SA ≤ Gs) (hSR : SR ≤ Gs) (fS fR : Sym2 α → ℕ × Bool)
    (hS : MECD.LocalECDColoring (Graph.ofSimpleGraph SA) 1 fS)
    (hR : MECD.LocalECDColoring (Graph.ofSimpleGraph SR) 2 fR) :
    MECD.LocalECDColoring (Graph.ofSimpleGraph Gs) 3 (ivCombF SA fS fR) := by
  obtain ⟨hS1, hS2, hS3⟩ := hS
  obtain ⟨hR1, hR2, hR3⟩ := hR
  have hGsSA : ∀ e, e ∈ SA.edgeSet → e ∈ Gs.edgeSet := fun e he =>
    (SimpleGraph.edgeSet_subset_edgeSet.mpr hSA) he
  have hGsSR : ∀ e, e ∈ SR.edgeSet → e ∈ Gs.edgeSet := fun e he =>
    (SimpleGraph.edgeSet_subset_edgeSet.mpr hSR) he
  have hSRnot : ∀ e, e ∈ Gs.edgeSet → e ∉ SA.edgeSet → e ∈ SR.edgeSet := fun e he hA => by
    by_contra hR'
    exact hA ((hsplit e he).mpr hR')
  have hSAnot : ∀ e, e ∈ SR.edgeSet → e ∉ SA.edgeSet := fun e he hA =>
    ((hsplit e (hGsSR e he)).mp hA) he
  refine ⟨?_, ?_, ?_⟩
  · intro v e h he hh hne hcl
    obtain ⟨he1, hve⟩ := (Graph.ofSimpleGraph_inc Gs).mp he
    obtain ⟨hh1, hvh⟩ := (Graph.ofSimpleGraph_inc Gs).mp hh
    by_cases hA : e ∈ SA.edgeSet
    · by_cases hB : h ∈ SA.edgeSet
      · have c1 := hS3 e hA
        have c2 := hS3 h hB
        rw [ivCombF_snd_A SA fS fR hA, ivCombF_snd_A SA fS fR hB]
        exact hS1 v e h ((Graph.ofSimpleGraph_inc SA).mpr ⟨hA, hve⟩)
          ((Graph.ofSimpleGraph_inc SA).mpr ⟨hB, hvh⟩) hne (by omega)
      · exfalso
        have h1 := ivCombF_fst_A SA fS fR hA
        have h2 := ivCombF_fst_B SA fS fR hB
        omega
    · by_cases hB : h ∈ SA.edgeSet
      · exfalso
        have h1 := ivCombF_fst_B SA fS fR hA
        have h2 := ivCombF_fst_A SA fS fR hB
        omega
      · have heR := hSRnot e he1 hA
        have hhR := hSRnot h hh1 hB
        rw [ivCombF_snd_B SA fS fR hA, ivCombF_snd_B SA fS fR hB]
        have h1 := ivCombF_fst_B SA fS fR hA
        have h2 := ivCombF_fst_B SA fS fR hB
        exact hR1 v e h ((Graph.ofSimpleGraph_inc SR).mpr ⟨heR, hve⟩)
          ((Graph.ofSimpleGraph_inc SR).mpr ⟨hhR, hvh⟩) hne (by omega)
  · intro v e he
    obtain ⟨he1, hve⟩ := (Graph.ofSimpleGraph_inc Gs).mp he
    by_cases hA : e ∈ SA.edgeSet
    · obtain ⟨h, hvh, hne, -⟩ := hS2 v e ((Graph.ofSimpleGraph_inc SA).mpr ⟨hA, hve⟩)
      obtain ⟨hh1, hvh'⟩ := (Graph.ofSimpleGraph_inc SA).mp hvh
      refine ⟨h, (Graph.ofSimpleGraph_inc Gs).mpr ⟨hGsSA h hh1, hvh'⟩, hne, ?_⟩
      have h1 := ivCombF_fst_A SA fS fR hA
      have h2 := ivCombF_fst_A SA fS fR hh1
      omega
    · obtain ⟨h, hvh, hne, hcl⟩ := hR2 v e
        ((Graph.ofSimpleGraph_inc SR).mpr ⟨hSRnot e he1 hA, hve⟩)
      obtain ⟨hh1, hvh'⟩ := (Graph.ofSimpleGraph_inc SR).mp hvh
      have hhA : h ∉ SA.edgeSet := hSAnot h hh1
      refine ⟨h, (Graph.ofSimpleGraph_inc Gs).mpr ⟨hGsSR h hh1, hvh'⟩, hne, ?_⟩
      have h1 := ivCombF_fst_B SA fS fR hA
      have h2 := ivCombF_fst_B SA fS fR hhA
      omega
  · intro e he
    by_cases hA : e ∈ SA.edgeSet
    · have h1 := ivCombF_fst_A SA fS fR hA
      omega
    · have h1 := ivCombF_fst_B SA fS fR hA
      have := hR3 e (hSRnot e he hA)
      omega

/-- The class-`0` edges and the remaining edges of the circulant. -/
theorem ivSA_le {n p q : ℕ} (x y : ZMod n) (h : (ivSA n p q).Adj x y) :
    (ivGs n p q).Adj x y :=
  ((ivSA_adj x y).mp h).1

theorem ivSR_le {n p q : ℕ} (x y : ZMod n) (h : (ivSR n p q).Adj x y) :
    (ivGs n p q).Adj x y :=
  ((ivSR_adj x y).mp h).1

/-- A simple graph viewed as a graph with `Sym2` edges has no loops. -/
theorem ivLoopless {α : Type*} (G : SimpleGraph α) : (ofSimpleGraph G).Loopless :=
  ⟨fun e x h => by
    obtain ⟨rfl, hmem⟩ := (ofSimpleGraph_isLink G e x x).mp h
    exact G.irrefl ((SimpleGraph.mem_edgeSet G).mp hmem)⟩

/-- For coprime odd steps `p < q` and odd `n >= 2 (2p + q - 1)`, the circulant `C_n(p, q)` has a
3-ecd. -/
theorem hasKECD_circulant_interval {n p q : ℕ} (hp : Odd p) (hq : Odd q) (hpq : p < q)
    (hcop : Nat.Coprime p q) (hn : Odd n) (hbound : 2 * (2 * p + q - 1) ≤ n) :
    HasKECD (ofSimpleGraph (SimpleGraph.circulantGraph ({(p : ZMod n), (q : ZMod n)} :
      Set (ZMod n)))) 3 := by
  have hpodd : p % 2 = 1 := Nat.odd_iff.mp hp
  have hqodd : q % 2 = 1 := Nat.odd_iff.mp hq
  have hnodd : n % 2 = 1 := Nat.odd_iff.mp hn
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hpn : p < n := by omega
  have hqn : q < n := by omega
  have : NeZero n := ⟨by omega⟩
  show Graph.HasKECD (ofSimpleGraph (ivGs n p q)) 3
  have := ivLoopless (ivGs n p q)
  have := ivLoopless (ivSA n p q)
  have := ivLoopless (ivSR n p q)
  have hsplit : ∀ e ∈ (ivGs n p q).edgeSet,
      e ∈ (ivSA n p q).edgeSet ↔ e ∉ (ivSR n p q).edgeSet := by
    intro e
    induction e using Sym2.ind with
    | h x y =>
      intro he
      simp only [SimpleGraph.mem_edgeSet, ivSA_adj, ivSR_adj] at he ⊢
      refine ⟨fun h hR => hR.2 h.2, fun h => ⟨he, ?_⟩⟩
      by_contra hP
      exact h ⟨he, hP⟩
  have hSA_le : ivSA n p q ≤ ivGs n p q := fun x y h => ivSA_le x y h
  have hSR_le : ivSR n p q ≤ ivGs n p q := fun x y h => ivSR_le x y h
  have hFinSA : E(ofSimpleGraph (ivSA n p q)).Finite := Set.toFinite _
  have hFinSR : E(ofSimpleGraph (ivSR n p q)).Finite := Set.toFinite _
  have hFinGs : E(ofSimpleGraph (ivGs n p q)).Finite := Set.toFinite _
  have hA : Graph.HasKECD (ofSimpleGraph (ivSA n p q)) 1 := by
    refine MECD.Bipartite.hasKECD_of_eulerian_bipartite hFinSA ?_ ?_ 1 ?_
    · intro x _
      rw [Graph.degree_ofSimpleGraph, ivSA_degree hp0 hpn hq0 hqn x]
      exact Nat.even_iff.mpr
        (ivDegA_all hcop hp0 hpn hq0 hqn hpq hpodd hqodd hbound hnodd x).1
    · refine ⟨ivColS n, fun e x y h => ?_⟩
      obtain ⟨rfl, hmem⟩ := (ofSimpleGraph_isLink (ivSA n p q) e x y).mp h
      exact ivSA_bip hcop hp0 hpq hpodd hqodd hbound hnodd ((SimpleGraph.mem_edgeSet _).mp hmem)
    · intro x _
      rw [Graph.degree_ofSimpleGraph, ivSA_degree hp0 hpn hq0 hqn x]
      have := (ivDegA_all hcop hp0 hpn hq0 hqn hpq hpodd hqodd hbound hnodd x).2
      omega
  have hR : Graph.HasKECD (ofSimpleGraph (ivSR n p q)) 2 := by
    refine MECD.Bipartite.hasKECD_of_eulerian_bipartite hFinSR ?_ ?_ 2 ?_
    · intro x _
      rw [Graph.degree_ofSimpleGraph]
      exact Nat.even_iff.mpr
        (ivDegR_all hcop hp0 hpn hq0 hqn hpq hpodd hqodd hbound hnodd x).1
    · refine ⟨ivColR n, fun e x y h => ?_⟩
      obtain ⟨rfl, hmem⟩ := (ofSimpleGraph_isLink (ivSR n p q) e x y).mp h
      exact ivSR_bip ((SimpleGraph.mem_edgeSet _).mp hmem)
    · intro x _
      rw [Graph.degree_ofSimpleGraph]
      have := (ivDegR_all hcop hp0 hpn hq0 hqn hpq hpodd hqodd hbound hnodd x).2
      omega
  obtain ⟨fS, hS⟩ := (MECD.hasKECD_iff_exists_localECDColouring hFinSA).mp hA
  obtain ⟨fR, hR'⟩ := (MECD.hasKECD_iff_exists_localECDColouring hFinSR).mp hR
  exact MECD.localECDColouringOn_implies_hasKECD hFinGs
    (ivCombine (ivGs n p q) (ivSA n p q) (ivSR n p q) hsplit hSA_le hSR_le fS fR hS hR')

end MECD.CirculantOdd
