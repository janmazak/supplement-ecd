module

public import MECD.MeredithEulerianECD
public import Cubic.Multigraph.Cycles.Euler
public import Cubic.Multigraph.Girth.InternalGirth

@[expose] public section

/-!
# The rerouted Euler tour is one long cycle (paper proof of `thm:eulerian-expand-ecd`)

The paper routes an Euler tour of `G` through the gadgets of `expand(G)`: the `i`-th passage of the
tour through `v` enters and leaves through two incidence vertices joined by the path
`v_j u_i v_l`. The result is a single cycle of length `3|E(G)|`, and what remains is bipartite with
all degrees even and at most `2k`, hence has a `k`-ecd by `lem:bipartite-ecd-index`.
-/

namespace MECD.Meredith

open Graph
open scoped Classical

variable {α β : Type*} {G : Graph α β}

namespace ExpLong

open Graph

/-! ## Time-indexed walks and the Euler tour -/

/-- Departure vertex at time `t` of a walk; times past the length stay at the end vertex. -/
def vAt {G : Graph α β} : {x y : α} → G.Walk x y → ℕ → α
  | x, _, .nil _, _ => x
  | x, _, .cons _ _ _, 0 => x
  | _, _, .cons _ _ p, t + 1 => vAt p t

/-- Edge used at time `t` of a walk; `d` is returned past the length. -/
def eAt {G : Graph α β} (d : β) : {x y : α} → G.Walk x y → ℕ → β
  | _, _, .nil _, _ => d
  | _, _, .cons e _ _, 0 => e
  | _, _, .cons _ _ p, t + 1 => eAt d p t

theorem vAt_zero {G : Graph α β} {x y : α} (p : G.Walk x y) : vAt p 0 = x := by
  cases p <;> rfl

theorem vAt_length {G : Graph α β} {x y : α} (p : G.Walk x y) : vAt p p.length = y := by
  induction p with
  | nil x => rfl
  | cons e h p ih => exact ih

theorem eAt_eq_getD {G : Graph α β} (d : β) {x y : α} (p : G.Walk x y) (t : ℕ) :
    eAt d p t = p.edges.getD t d := by
  induction p generalizing t with
  | nil x => cases t <;> simp [eAt, Walk.edges]
  | cons e h p ih =>
    cases t with
    | zero => simp [eAt, Walk.edges]
    | succ t => simp [eAt, Walk.edges, ih t]

theorem link_eAt_vAt {G : Graph α β} (d : β) {x y : α} (p : G.Walk x y) :
    ∀ t, t < p.length → G.IsLink (eAt d p t) (vAt p t) (vAt p (t + 1)) := by
  induction p with
  | nil x => intro t ht; simp [Walk.length] at ht
  | @cons x y z e h p ih =>
    intro t ht
    cases t with
    | zero =>
      show G.IsLink e x (vAt p 0)
      rw [vAt_zero]
      exact h
    | succ t =>
      have ht' : t < p.length := by
        simp only [Walk.length_cons] at ht
        omega
      exact ih t ht'

theorem vAt_mod_succ {G : Graph α β} {b : α} (W : G.Walk b b) {r : ℕ} (hr : r < W.length) :
    vAt W ((r + 1) % W.length) = vAt W (r + 1) := by
  by_cases h : r + 1 = W.length
  · rw [h, Nat.mod_self, vAt_zero, vAt_length]
  · rw [Nat.mod_eq_of_lt (by omega)]

/-- An Euler tour of a finite loopless multigraph: cyclic departure vertices `v t` and edges `e t`
(`t` in `ℕ`, periodic with period `m`), where `e t` joins `v t` and `v (t+1)`, and `t ↦ e t` is a
bijection from `{0, ..., m-1}` onto `E(G)`. -/
structure EulerTour (G : Graph α β) where
  m : ℕ
  v : ℕ → α
  e : ℕ → β
  two_le : 2 ≤ m
  v_per : ∀ t, v (t + m) = v t
  link : ∀ t, G.IsLink (e t) (v t) (v (t + 1))
  e_inj : ∀ s t, s < m → t < m → e s = e t → s = t
  e_surj : ∀ f, f ∈ E(G) → ∃ t, t < m ∧ e t = f

/-- A closed walk traversing every edge once gives an Euler tour. -/
noncomputable def tour_of_closed [G.Loopless] {b : α} (W : G.Walk b b) (d : β) (hpos : 0 < W.length)
    (hnd : W.edges.Nodup) (hcov : ∀ f, f ∈ E(G) → f ∈ W.edges) : EulerTour G := by
  have hL : ∀ i j, i < W.length → j < W.length → eAt d W i = eAt d W j → i = j := by
    intro i j hi hj h
    rw [eAt_eq_getD, eAt_eq_getD] at h
    have hi' : i < W.edges.length := by rw [← Walk.length_eq_edges_length]; exact hi
    have hj' : j < W.edges.length := by rw [← Walk.length_eq_edges_length]; exact hj
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
      List.getElem?_eq_getElem hj', Option.getD_some, Option.getD_some] at h
    exact (hnd.getElem_inj_iff).1 h
  refine
    { m := W.length
      v := fun t => vAt W (t % W.length)
      e := fun t => eAt d W (t % W.length)
      two_le := ?_
      v_per := ?_
      link := ?_
      e_inj := ?_
      e_surj := ?_ }
  · by_contra hc
    have h1 : W.length = 1 := by omega
    have hl := link_eAt_vAt d W 0 (by omega)
    have h2 : vAt W 1 = vAt W 0 := by
      rw [show (1 : ℕ) = W.length from h1.symm, vAt_length, vAt_zero]
    rw [h2] at hl
    exact Loopless.not_isLoopAt _ _ hl
  · intro t
    simp only [Nat.add_mod_right]
  · intro t
    have hr : t % W.length < W.length := Nat.mod_lt _ hpos
    have hsucc : (t + 1) % W.length = (t % W.length + 1) % W.length := by
      exact (Nat.mod_add_mod t W.length 1).symm
    show G.IsLink (eAt d W (t % W.length)) (vAt W (t % W.length))
      (vAt W ((t + 1) % W.length))
    rw [hsucc, vAt_mod_succ W hr]
    exact link_eAt_vAt d W _ hr
  · intro s t hs ht h
    have hs' : s % W.length < W.length := Nat.mod_lt _ hpos
    have ht' : t % W.length < W.length := Nat.mod_lt _ hpos
    have := hL _ _ hs' ht' h
    rwa [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at this
  · intro f hf
    obtain ⟨i, hi, hfi⟩ := List.mem_iff_getElem.1 (hcov f hf)
    have hi' : i < W.length := by rw [Walk.length_eq_edges_length]; exact hi
    refine ⟨i, hi', ?_⟩
    show eAt d W (i % W.length) = f
    rw [Nat.mod_eq_of_lt hi', eAt_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some, hfi]

/-- Every edge of `G` is traversed by a closed trail covering `E(G)`; this gives an Euler tour. -/
theorem exists_eulerTour [G.Loopless] (hE : E(G).Finite) (hconn : G.Connected)
    (heven : ∀ x ∈ V(G), Even (G.degree x)) (hne : E(G).Nonempty) : Nonempty (EulerTour G) := by
  obtain ⟨C, hnd, hcov⟩ := exists_eulerCircuit hE hconn heven hne
  obtain ⟨d, _⟩ := hne
  exact ⟨tour_of_closed C.walk d C.nonempty hnd hcov⟩


section Counting

/-- Number of earlier passages through `a`: the times `s < t` with `v s = a`. -/
noncomputable def rank (T : EulerTour G) (a : α) (t : ℕ) : ℕ :=
  ((Finset.range t).filter (fun s => T.v s = a)).card

/-- The periodic departure sequence visits each vertex equally often as departure and as arrival. -/
theorem shift_sum (T : EulerTour G) (a : α) :
    ∑ t ∈ Finset.range T.m, (if T.v (t + 1) = a then 1 else 0) =
      ∑ t ∈ Finset.range T.m, (if T.v t = a then 1 else 0) := by
  have h1 := Finset.sum_range_succ' (fun t => if T.v t = a then 1 else 0) T.m
  have h2 := Finset.sum_range_succ (fun t => if T.v t = a then 1 else 0) T.m
  have hm : T.v T.m = T.v 0 := by simpa using T.v_per 0
  rw [hm] at h2
  omega

/-- Each vertex of `G` meets `2 k` incidences of the tour: twice the number of its passages. -/
theorem two_mul_passages [G.Loopless] (T : EulerTour G) (hE : E(G).Finite) (a : α) :
    2 * (∑ t ∈ Finset.range T.m, (if T.v t = a then 1 else 0)) = G.degree a := by
  have hcard : ((Finset.range T.m).filter (fun t => T.v t = a ∨ T.v (t + 1) = a)).card =
      G.degree a := by
    rw [← card_filter_inc_eq_degree hE a]
    apply Finset.card_bij (fun t _ => T.e t)
    · intro t ht
      rw [Finset.mem_filter, Finset.mem_range] at ht
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      refine ⟨(T.link t).edge_mem, ?_⟩
      rcases ht.2 with h | h
      · rw [← h]; exact (T.link t).inc_left
      · rw [← h]; exact (T.link t).inc_right
    · intro s hs t ht h
      rw [Finset.mem_filter, Finset.mem_range] at hs ht
      exact T.e_inj s t hs.1 ht.1 h
    · intro b hb
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hb
      obtain ⟨t, ht, hte⟩ := T.e_surj b hb.1
      refine ⟨t, ?_, hte⟩
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨ht, ?_⟩
      rcases hb.2.eq_or_eq_of_isLink (hte ▸ T.link t) with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
  rw [Finset.card_filter] at hcard
  have hpt : ∀ t, (if T.v t = a ∨ T.v (t + 1) = a then 1 else 0) =
      (if T.v t = a then 1 else 0) + (if T.v (t + 1) = a then 1 else 0) := by
    intro t
    have hne : T.v t ≠ T.v (t + 1) := (T.link t).ne
    by_cases h1 : T.v t = a
    · have h2 : ¬ T.v (t + 1) = a := fun h2 => hne (h1.trans h2.symm)
      simp [h1, h2]
    · by_cases h2 : T.v (t + 1) = a <;> simp [h1, h2]
  rw [Finset.sum_congr rfl (fun t _ => hpt t), Finset.sum_add_distrib, shift_sum] at hcard
  omega

/-- A vertex of `G` has exactly `k` passages when its degree is `2 k`. -/
theorem passages_card [G.Loopless] (T : EulerTour G) (hE : E(G).Finite) (a : α) {k : ℕ} (hreg : G.degree a = 2 * k) :
    ((Finset.range T.m).filter (fun t => T.v t = a)).card = k := by
  have h := two_mul_passages T hE a
  rw [hreg] at h
  rw [Finset.card_filter]
  omega

theorem rank_strict (T : EulerTour G) {a : α} {s t : ℕ} (hst : s < t) (hs : T.v s = a) :
    rank T a s < rank T a t := by
  unfold rank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨s, Finset.mem_filter.2 ⟨Finset.mem_range.2 hst, hs⟩,
      fun h => by simp at h⟩
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨by omega, hx.2⟩

theorem rank_lt_card (T : EulerTour G) {a : α} {t : ℕ} (ht : t < T.m) (hv : T.v t = a) :
    rank T a t < ((Finset.range T.m).filter (fun s => T.v s = a)).card := by
  unfold rank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_range.2 ht, hv⟩,
      fun h => by simp at h⟩
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨by omega, hx.2⟩

theorem rank_inj (T : EulerTour G) {a : α} {s t : ℕ} (hs : T.v s = a) (ht : T.v t = a)
    (h : rank T a s = rank T a t) : s = t := by
  rcases lt_trichotomy s t with hlt | heq | hgt
  · have := rank_strict T hlt hs; omega
  · exact heq
  · have := rank_strict T hgt ht; omega

theorem rank_surj [G.Loopless] (T : EulerTour G) (hE : E(G).Finite) (a : α)
    {k : ℕ} (hreg : G.degree a = 2 * k) {r : ℕ} (hr : r < k) :
    ∃ t, t < T.m ∧ T.v t = a ∧ rank T a t = r := by
  set P := (Finset.range T.m).filter (fun s => T.v s = a) with hP
  have hPk : P.card = k := passages_card T hE a hreg
  have hsub : P.image (rank T a) ⊆ Finset.range k := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    rw [hP, Finset.mem_filter, Finset.mem_range] at ht
    rw [Finset.mem_range]
    rw [← hPk]
    exact rank_lt_card T ht.1 ht.2
  have hinj : Set.InjOn (rank T a) P := by
    intro s hs t ht h
    rw [Finset.mem_coe, hP, Finset.mem_filter] at hs ht
    exact rank_inj T hs.2 ht.2 h
  have hcard : (P.image (rank T a)).card = (Finset.range k).card := by
    rw [Finset.card_image_of_injOn hinj, hPk, Finset.card_range]
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard])
  have hmem : r ∈ P.image (rank T a) := by
    rw [heq]; exact Finset.mem_range.2 hr
  rw [Finset.mem_image] at hmem
  obtain ⟨t, ht, htr⟩ := hmem
  rw [hP, Finset.mem_filter, Finset.mem_range] at ht
  exact ⟨t, ht.1, ht.2, htr⟩

end Counting

section Passages

variable {G : Graph α β}

/-- The periodic departure sequence depends only on the residue of the time. -/
theorem v_add_mul (T : EulerTour G) (r q : ℕ) : T.v (r + T.m * q) = T.v r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show r + T.m * (q + 1) = (r + T.m * q) + T.m by ring, T.v_per, ih]

theorem v_mod (T : EulerTour G) (x : ℕ) : T.v (x % T.m) = T.v x := by
  conv_rhs => rw [← Nat.mod_add_div x T.m]
  exact (v_add_mul T _ _).symm

/-- The time of an edge of the tour: its position in one period. -/
noncomputable def timeOf (T : EulerTour G) (ℓ : β) : ℕ :=
  if h : ∃ t, t < T.m ∧ T.e t = ℓ then h.choose else 0

theorem timeOf_e (T : EulerTour G) {t : ℕ} (ht : t < T.m) : timeOf T (T.e t) = t := by
  have h : ∃ t', t' < T.m ∧ T.e t' = T.e t := ⟨t, ht, rfl⟩
  unfold timeOf
  split_ifs
  exact T.e_inj _ _ (Classical.choose_spec h).1 ht (Classical.choose_spec h).2

theorem timeOf_spec (T : EulerTour G) {ℓ : β} (hℓ : ℓ ∈ E(G)) :
    timeOf T ℓ < T.m ∧ T.e (timeOf T ℓ) = ℓ := by
  obtain ⟨t, ht, rfl⟩ := T.e_surj ℓ hℓ
  rw [timeOf_e T ht]
  exact ⟨ht, rfl⟩

/-- The passage time attached to an edge `ℓ` at a vertex `a` incident to it: the time of `ℓ` when
the tour departs from `a` along `ℓ`, and the following time when it arrives at `a`. -/
noncomputable def qf (T : EulerTour G) (a : α) (ℓ : β) : ℕ :=
  if T.v (timeOf T ℓ) = a then timeOf T ℓ else (timeOf T ℓ + 1) % T.m

theorem qf_eq_left (T : EulerTour G) {a : α} {ℓ : β} (h : T.v (timeOf T ℓ) = a) :
    qf T a ℓ = timeOf T ℓ := by
  simp [qf, h]

theorem qf_eq_right (T : EulerTour G) {a : α} {ℓ : β} (hℓ : ℓ ∈ E(G)) (hinc : G.Inc ℓ a)
    (h : ¬ T.v (timeOf T ℓ) = a) :
    qf T a ℓ = (timeOf T ℓ + 1) % T.m ∧ T.v (timeOf T ℓ + 1) = a := by
  refine ⟨?_, ?_⟩
  · simp [qf, h]
  · have hl : G.IsLink ℓ (T.v (timeOf T ℓ)) (T.v (timeOf T ℓ + 1)) := by
      have := T.link (timeOf T ℓ)
      rw [(timeOf_spec T hℓ).2] at this
      exact this
    rcases hinc.eq_or_eq_of_isLink hl with h' | h'
    · exact absurd h'.symm h
    · exact h'.symm

theorem qf_lt (T : EulerTour G) (a : α) {ℓ : β} (hℓ : ℓ ∈ E(G)) : qf T a ℓ < T.m := by
  unfold qf
  split_ifs
  · exact (timeOf_spec T hℓ).1
  · exact Nat.mod_lt _ (by have := T.two_le; omega)

theorem v_qf (T : EulerTour G) {a : α} {ℓ : β} (hℓ : ℓ ∈ E(G)) (hinc : G.Inc ℓ a) :
    T.v (qf T a ℓ) = a := by
  by_cases h : T.v (timeOf T ℓ) = a
  · rw [qf_eq_left T h]; exact h
  · rw [(qf_eq_right T hℓ hinc h).1, v_mod]
    exact (qf_eq_right T hℓ hinc h).2

/-- The successor of time `s` in one period, as a time in `[0, m)`. -/
def predN (m s : ℕ) : ℕ := if s = 0 then m - 1 else s - 1

theorem predN_lt {m s : ℕ} (hm : 0 < m) (hs : s < m) : predN m s < m := by
  unfold predN
  split_ifs <;> omega

theorem predN_succ_mod {m s : ℕ} (hm : 0 < m) (hs : s < m) : (predN m s + 1) % m = s := by
  unfold predN
  split_ifs with h
  · subst h
    rw [show m - 1 + 1 = m by omega, Nat.mod_self]
  · rw [show s - 1 + 1 = s by omega, Nat.mod_eq_of_lt hs]

theorem pred_iff {m s t : ℕ} (hm : 0 < m) (hs : s < m) (ht : t < m) :
    (t + 1) % m = s ↔ t = predN m s := by
  constructor
  · intro h
    unfold predN
    split_ifs with hs0
    · subst hs0
      by_cases htm : t + 1 = m
      · omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h
        omega
    · by_cases htm : t + 1 = m
      · rw [htm, Nat.mod_self] at h
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h
        omega
  · intro h
    rw [h]
    exact predN_succ_mod hm hs

end Passages

section Fibre

variable {G : Graph α β}

/-- The number of the passage through `a` that uses the edge `ℓ`, as a residue modulo `k`. -/
noncomputable def tauF (T : EulerTour G) {k : ℕ} (hk : 0 < k) (a : α) (ℓ : β) : Fin k :=
  ⟨rank T a (qf T a ℓ) % k, Nat.mod_lt _ hk⟩

/-- The lifted labelling: `τ a i` is the passage number of the edge at the incidence vertex `(a, i)`. -/
noncomputable def tauOf (T : EulerTour G) {k : ℕ} (hk : 0 < k) (π : IncidenceLabelling G (2 * k))
    (a : α) (i : Fin (2 * k)) : Fin k :=
  if h : a ∈ V(G) then tauF T hk a (lab π h i).1 else ⟨0, hk⟩

theorem tauOf_eq {T : EulerTour G} {k : ℕ} {hk : 0 < k} {π : IncidenceLabelling G (2 * k)}
    {a : α} (ha : a ∈ V(G)) (i : Fin (2 * k)) :
    tauOf T hk π a i = tauF T hk a (lab π ha i).1 := by
  unfold tauOf
  split_ifs
  rfl

theorem idx_eq_iff {k : ℕ} {π : IncidenceLabelling G (2 * k)} {a : α} (ha : a ∈ V(G))
    {ℓ : β} (hℓ : G.Inc ℓ a) (i : Fin (2 * k)) :
    (π ⟨a, ha⟩).symm ⟨ℓ, hℓ⟩ = i ↔ (lab π ha i).1 = ℓ := by
  rw [Equiv.symm_apply_eq, Subtype.ext_iff]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

theorem predN_ne {m s : ℕ} (hm : 2 ≤ m) : predN m s ≠ s := by
  unfold predN
  split_ifs <;> omega

theorem timeOf_eq_iff (T : EulerTour G) {ℓ : β} (hℓ : ℓ ∈ E(G)) {x : ℕ} (hx : x < T.m) :
    ℓ = T.e x ↔ timeOf T ℓ = x := by
  constructor
  · intro h
    rw [h, timeOf_e T hx]
  · intro h
    rw [← (timeOf_spec T hℓ).2, h]

/-- The passages through `a` with a given number `r` are exactly two incidences: the departure
along `e s` and the arrival along `e (predN s)`. -/
theorem tauOf_fibre [G.Loopless] (T : EulerTour G) (hE : E(G).Finite) {k : ℕ} (hk : 0 < k)
    (π : IncidenceLabelling G (2 * k)) {a : α} (ha : a ∈ V(G)) (hreg : G.degree a = 2 * k)
    (r : Fin k) :
    (Finset.univ.filter fun i : Fin (2 * k) => tauOf T hk π a i = r).card = 2 := by
  obtain ⟨s, hs, hvs, hrs⟩ := rank_surj T hE a hreg r.isLt
  have hm : 0 < T.m := by have := T.two_le; omega
  have hm2 := T.two_le
  obtain ⟨p, hpdef⟩ : ∃ p, predN T.m s = p := ⟨_, rfl⟩
  have hp : p < T.m := hpdef ▸ predN_lt hm hs
  have hps : (p + 1) % T.m = s := hpdef ▸ predN_succ_mod hm hs
  have hsp : s ≠ p := fun h => predN_ne hm2 (hpdef.trans h.symm)
  have hvp1 : T.v (p + 1) = a := by
    rw [← v_mod T (p + 1), hps, hvs]
  have hincS : G.Inc (T.e s) a := by
    have := (T.link s).inc_left
    rwa [hvs] at this
  have hincP : G.Inc (T.e p) a := by
    have := (T.link p).inc_right
    rwa [hvp1] at this
  obtain ⟨is, his⟩ : ∃ x, (π ⟨a, ha⟩).symm ⟨T.e s, hincS⟩ = x := ⟨_, rfl⟩
  obtain ⟨ip, hip⟩ : ∃ x, (π ⟨a, ha⟩).symm ⟨T.e p, hincP⟩ = x := ⟨_, rfl⟩
  have hne : is ≠ ip := by
    intro h
    rw [← his, ← hip] at h
    have h' := congrArg (fun x => (π ⟨a, ha⟩ x).1) h
    simp only [Equiv.apply_symm_apply] at h'
    exact hsp (T.e_inj s p hs hp h')
  have key : ∀ i : Fin (2 * k), tauOf T hk π a i = r ↔ i = is ∨ i = ip := by
    intro i
    have hℓ : G.Inc (lab π ha i).1 a := (lab π ha i).2
    have hℓE : (lab π ha i).1 ∈ E(G) := hℓ.edge_mem
    rw [tauOf_eq ha i]
    unfold tauF
    rw [Fin.ext_iff]
    have hq_pass : T.v (qf T a (lab π ha i).1) = a := v_qf T hℓE hℓ
    have hq_lt : qf T a (lab π ha i).1 < T.m := qf_lt T a hℓE
    have hrank_lt : rank T a (qf T a (lab π ha i).1) < k := by
      have := rank_lt_card T hq_lt hq_pass
      rwa [passages_card T hE a hreg] at this
    simp only
    rw [Nat.mod_eq_of_lt hrank_lt, ← hrs]
    have hqs : rank T a (qf T a (lab π ha i).1) = rank T a s ↔
        qf T a (lab π ha i).1 = s :=
      ⟨fun h => rank_inj T hq_pass hvs h, fun h => by rw [h]⟩
    rw [hqs]
    have hi_is : i = is ↔ (lab π ha i).1 = T.e s := by
      rw [eq_comm, ← his]
      exact idx_eq_iff ha hincS i
    have hi_ip : i = ip ↔ (lab π ha i).1 = T.e p := by
      rw [eq_comm, ← hip]
      exact idx_eq_iff ha hincP i
    rw [hi_is, hi_ip, timeOf_eq_iff T hℓE hs, timeOf_eq_iff T hℓE hp]
    by_cases ht : T.v (timeOf T (lab π ha i).1) = a
    · rw [qf_eq_left T ht]
      constructor
      · intro h
        exact Or.inl h
      · rintro (h | h)
        · exact h
        · exfalso
          rw [h] at ht
          exact (T.link p).ne (ht.trans hvp1.symm)
    · obtain ⟨hq, hv1⟩ := qf_eq_right T hℓE hℓ ht
      rw [hq, pred_iff hm hs (timeOf_spec T hℓE).1, hpdef]
      constructor
      · intro h
        exact Or.inr h
      · rintro (h | h)
        · exfalso
          rw [h] at ht
          exact ht hvs
        · exact h
  have hfilter : (Finset.univ.filter fun i : Fin (2 * k) => tauOf T hk π a i = r) = {is, ip} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact key i
  rw [hfilter, Finset.card_pair hne]

end Fibre

section Lift

variable {G : Graph α β} {k : ℕ}

theorem vmem (T : EulerTour G) (t : ℕ) : T.v t ∈ V(G) := (T.link t).left_mem

theorem vmem' (T : EulerTour G) (t : ℕ) : T.v (t + 1) ∈ V(G) := (T.link t).right_mem

/-- The incidence index of the edge `e t` at its departure vertex `v t`. -/
noncomputable def incI (T : EulerTour G) (π : IncidenceLabelling G (2 * k)) (t : ℕ) : Fin (2 * k) :=
  (π ⟨T.v t, vmem T t⟩).symm ⟨T.e t, (T.link t).inc_left⟩

/-- The incidence index of the edge `e t` at its arrival vertex `v (t+1)`. -/
noncomputable def incJ (T : EulerTour G) (π : IncidenceLabelling G (2 * k)) (t : ℕ) : Fin (2 * k) :=
  (π ⟨T.v (t + 1), vmem' T t⟩).symm ⟨T.e t, (T.link t).inc_right⟩

theorem lab_incI (T : EulerTour G) (π : IncidenceLabelling G (2 * k)) (t : ℕ) :
    (lab π (vmem T t) (incI T π t)).1 = T.e t := by
  unfold incI lab
  rw [Equiv.apply_symm_apply]

theorem lab_incJ (T : EulerTour G) (π : IncidenceLabelling G (2 * k)) (t : ℕ) :
    (lab π (vmem' T t) (incJ T π t)).1 = T.e t := by
  unfold incJ lab
  rw [Equiv.apply_symm_apply]

/-- The auxiliary index of a passage number `j < k`, as an index of the gadget `K_{2k, 2k-1}`. -/
def auxI (hk : 0 < k) (j : Fin k) : Fin (2 * k - 1) := Fin.castLE (by omega) j

/-- The passage number of time `t`: the rank of the passage at `v t`, reduced modulo `k`. -/
noncomputable def nmF (T : EulerTour G) (hk : 0 < k) (t : ℕ) : Fin k :=
  ⟨rank T (T.v t) (t % T.m) % k, Nat.mod_lt _ hk⟩

/-- The auxiliary vertex of the passage at time `t`. -/
noncomputable def Avtx (T : EulerTour G) (hk : 0 < k) (t : ℕ) : Vertex α (2 * k) :=
  auxiliary (T.v t) (auxI hk (nmF T hk t))

/-- The three steps of the passage at time `t`: the gadget edge from the auxiliary vertex of time
`t` to the incidence vertex of `e t`, the cross edge `e t`, and the gadget edge from the arrival
incidence vertex to the auxiliary vertex of time `t+1`. -/
noncomputable def segW (T : EulerTour G) (hk : 0 < k) (π : IncidenceLabelling G (2 * k)) (t : ℕ) :
    (expansion G π).Walk (Avtx T hk t) (Avtx T hk (t + 1)) :=
  Graph.Walk.cons (Sum.inr (T.v t, incI T π t, auxI hk (nmF T hk t)))
    (((expansion.isLink_incidenceVertex_aux_iff _ _ _ _ _).2 ⟨rfl, rfl, vmem T t⟩).symm :
      (expansion G π).IsLink _ (Avtx T hk t) (incidenceVertex (T.v t) (incI T π t)))
    (Graph.Walk.cons (Sum.inl (T.e t))
      ((expansion.isLink_incidenceVertex_incidenceVertex_iff _ _ _ _ _).2
        ⟨T.e t, rfl, T.link t, vmem T t, vmem' T t, lab_incI T π t, lab_incJ T π t⟩)
      (Graph.Walk.cons (Sum.inr (T.v (t + 1), incJ T π t, auxI hk (nmF T hk (t + 1))))
        ((expansion.isLink_incidenceVertex_aux_iff _ _ _ _ _).2 ⟨rfl, rfl, vmem' T t⟩)
        (Graph.Walk.nil _)))

theorem segW_edges (T : EulerTour G) (hk : 0 < k) (π : IncidenceLabelling G (2 * k)) (t : ℕ) :
    (segW T hk π t).edges = [Sum.inr (T.v t, incI T π t, auxI hk (nmF T hk t)), Sum.inl (T.e t),
      Sum.inr (T.v (t + 1), incJ T π t, auxI hk (nmF T hk (t + 1)))] := rfl

theorem segW_tails (T : EulerTour G) (hk : 0 < k) (π : IncidenceLabelling G (2 * k)) (t : ℕ) :
    (segW T hk π t).tails = [Avtx T hk t, incidenceVertex (T.v t) (incI T π t),
      incidenceVertex (T.v (t + 1)) (incJ T π t)] := rfl

theorem segW_length (T : EulerTour G) (hk : 0 < k) (π : IncidenceLabelling G (2 * k)) (t : ℕ) :
    (segW T hk π t).length = 3 := rfl

/-- The walk along the first `n` passages of the tour, from the auxiliary vertex of time `0`. -/
noncomputable def liftW (T : EulerTour G) (hk : 0 < k) (π : IncidenceLabelling G (2 * k)) :
    (n : ℕ) → (expansion G π).Walk (Avtx T hk 0) (Avtx T hk n)
  | 0 => Graph.Walk.nil _
  | n + 1 => (liftW T hk π n).append (segW T hk π n)

theorem liftW_length (T : EulerTour G) (hk : 0 < k) (π : IncidenceLabelling G (2 * k)) (n : ℕ) :
    (liftW T hk π n).length = 3 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [liftW, Graph.Walk.length_append, ih, segW_length]
    ring

theorem liftW_edges (T : EulerTour G) (hk : 0 < k) (π : IncidenceLabelling G (2 * k)) (n : ℕ) :
    (liftW T hk π n).edges = (List.range n).flatMap (fun t => (segW T hk π t).edges) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [liftW, Graph.Walk.edges_append, ih, List.range_succ, List.flatMap_append]
    simp

theorem liftW_tails (T : EulerTour G) (hk : 0 < k) (π : IncidenceLabelling G (2 * k)) (n : ℕ) :
    (liftW T hk π n).tails = (List.range n).flatMap (fun t => (segW T hk π t).tails) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [liftW, Graph.Walk.tails_append_split, ih, List.range_succ, List.flatMap_append]
    simp

/-- Transport of the end vertex of a walk along an equality. -/
def castEnd {x y z : Vertex α (2 * k)} {H : Graph (Vertex α (2 * k)) (ExpEdge α β (2 * k))}
    (p : H.Walk x y) (h : y = z) : H.Walk x z := by
  subst h
  exact p

theorem castEnd_edges {x y z : Vertex α (2 * k)} {H : Graph (Vertex α (2 * k)) (ExpEdge α β (2 * k))}
    (p : H.Walk x y) (h : y = z) : (castEnd p h).edges = p.edges := by
  subst h
  rfl

theorem castEnd_tails {x y z : Vertex α (2 * k)} {H : Graph (Vertex α (2 * k)) (ExpEdge α β (2 * k))}
    (p : H.Walk x y) (h : y = z) : (castEnd p h).tails = p.tails := by
  subst h
  rfl

theorem castEnd_length {x y z : Vertex α (2 * k)} {H : Graph (Vertex α (2 * k)) (ExpEdge α β (2 * k))}
    (p : H.Walk x y) (h : y = z) : (castEnd p h).length = p.length := by
  subst h
  rfl

/-- The closing identity: the tour returns to the auxiliary vertex of time `0`. -/
theorem Avtx_m (T : EulerTour G) (hk : 0 < k) : Avtx T hk T.m = Avtx T hk 0 := by
  have h1 : T.v T.m = T.v 0 := by simpa using T.v_per 0
  have h2 : nmF T hk T.m = nmF T hk 0 := by
    apply Fin.ext
    unfold nmF
    simp only
    rw [h1, Nat.mod_self, Nat.zero_mod]
  unfold Avtx
  rw [h1, h2]

end Lift

section Nodup

variable {G : Graph α β} {k : ℕ}

theorem rank_lt_k [G.Loopless] (T : EulerTour G) (hE : E(G).Finite)
    (hreg : ∀ v ∈ V(G), G.degree v = 2 * k) {u : ℕ} (hu : u < T.m) :
    rank T (T.v u) u < k := by
  have h := rank_lt_card T hu rfl
  rwa [passages_card T hE (T.v u) (hreg _ (vmem T u))] at h

/-- Two departure auxiliary vertices of times below `m` coincide only at the same time. -/
theorem Avtx_inj [G.Loopless] (T : EulerTour G) (hE : E(G).Finite) (hk : 0 < k)
    (hreg : ∀ v ∈ V(G), G.degree v = 2 * k) {t s : ℕ} (ht : t < T.m) (hs : s < T.m)
    (h : Avtx T hk t = Avtx T hk s) : t = s := by
  unfold Avtx at h
  simp only [auxiliary, Sum.inr.injEq, Prod.mk.injEq] at h
  obtain ⟨hv, hj⟩ := h
  have hval : (nmF T hk t).val = (nmF T hk s).val := by
    have := congrArg Fin.val hj
    simpa [auxI] using this
  unfold nmF at hval
  simp only at hval
  rw [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hs] at hval
  have hlt1 := rank_lt_k T hE hreg ht
  have hlt2 := rank_lt_k T hE hreg hs
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
  have hrank : rank T (T.v t) t = rank T (T.v t) s := by
    rw [hval, hv]
  exact rank_inj T rfl hv.symm hrank

theorem lab_eq_of_eq {d : ℕ} {G : Graph α β} {π : IncidenceLabelling G d} {x y : α}
    {hx : x ∈ V(G)} {hy : y ∈ V(G)} {i j : Fin d} (hxy : x = y) (hij : i = j) :
    (lab π hx i).1 = (lab π hy j).1 := by
  subst hxy
  subst hij
  rfl

theorem time_eq_of_pair (T : EulerTour G) (π : IncidenceLabelling G (2 * k)) {t s : ℕ}
    (ht : t < T.m) (hs : s < T.m) {x y : α} {i j : Fin (2 * k)} (hx : x ∈ V(G)) (hy : y ∈ V(G))
    (hxy : x = y) (hij : i = j) (hlt : (lab π hx i).1 = T.e t) (hls : (lab π hy j).1 = T.e s) :
    t = s :=
  T.e_inj t s ht hs (hlt.symm.trans ((lab_eq_of_eq hxy hij).trans hls))

theorem incI_ne_incJ [G.Loopless] (T : EulerTour G) (π : IncidenceLabelling G (2 * k)) (t : ℕ) :
    incidenceVertex (T.v t) (incI T π t) ≠ incidenceVertex (T.v (t + 1)) (incJ T π t) := by
  intro h
  simp only [incidenceVertex, Sum.inl.injEq, Prod.mk.injEq] at h
  exact (T.link t).ne h.1

/-- The departure vertices of the tour are pairwise distinct. -/
theorem liftTails_nodup [G.Loopless] (T : EulerTour G) (hE : E(G).Finite) (hk : 0 < k)
    (hreg : ∀ v ∈ V(G), G.degree v = 2 * k) (π : IncidenceLabelling G (2 * k)) :
    ((List.range T.m).flatMap (fun t => (segW T hk π t).tails)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun t _ => ?_, ?_⟩
  · rw [segW_tails]
    have hv := (T.link t).ne
    simp [List.nodup_cons, Avtx, incidenceVertex, auxiliary, hv]
  · apply List.Nodup.pairwise_of_forall_ne List.nodup_range
    intro t ht s hs hts
    rw [List.mem_range] at ht hs
    simp only [Function.onFun]
    apply List.disjoint_left.2
    intro x hx hy
    simp only [segW_tails, List.mem_cons, List.mem_nil_iff, or_false] at hx hy
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx] at hy
    · exact hts (Avtx_inj T hE hk hreg ht hs hy)
    · simp [Avtx, incidenceVertex, auxiliary] at hy
    · simp [Avtx, incidenceVertex, auxiliary] at hy
    · simp [Avtx, incidenceVertex, auxiliary] at hy
    · simp only [incidenceVertex, Sum.inl.injEq, Prod.mk.injEq] at hy
      exact hts (time_eq_of_pair T π ht hs (vmem T t) (vmem T s) hy.1 hy.2
        (lab_incI T π t) (lab_incI T π s))
    · simp only [incidenceVertex, Sum.inl.injEq, Prod.mk.injEq] at hy
      exact hts (time_eq_of_pair T π ht hs (vmem T t) (vmem' T s) hy.1 hy.2
        (lab_incI T π t) (lab_incJ T π s))
    · simp [Avtx, incidenceVertex, auxiliary] at hy
    · simp only [incidenceVertex, Sum.inl.injEq, Prod.mk.injEq] at hy
      exact hts (time_eq_of_pair T π ht hs (vmem' T t) (vmem T s) hy.1 hy.2
        (lab_incJ T π t) (lab_incI T π s))
    · simp only [incidenceVertex, Sum.inl.injEq, Prod.mk.injEq] at hy
      exact hts (time_eq_of_pair T π ht hs (vmem' T t) (vmem' T s) hy.1 hy.2
        (lab_incJ T π t) (lab_incJ T π s))

/-- The lifted edges of the tour are pairwise distinct. -/
theorem liftEdges_nodup [G.Loopless] (T : EulerTour G) (hk : 0 < k)
    (π : IncidenceLabelling G (2 * k)) :
    ((List.range T.m).flatMap (fun t => (segW T hk π t).edges)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun t _ => ?_, ?_⟩
  · rw [segW_edges]
    have hv := (T.link t).ne
    simp [List.nodup_cons, hv]
  · apply List.Nodup.pairwise_of_forall_ne List.nodup_range
    intro t ht s hs hts
    rw [List.mem_range] at ht hs
    simp only [Function.onFun]
    apply List.disjoint_left.2
    intro x hx hy
    simp only [segW_edges, List.mem_cons, List.mem_nil_iff, or_false] at hx hy
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx] at hy
    · have h3 := Sum.inr.inj hy
      simp only [Prod.mk.injEq] at h3
      exact hts (time_eq_of_pair T π ht hs (vmem T t) (vmem T s) h3.1 h3.2.1
        (lab_incI T π t) (lab_incI T π s))
    · simp at hy
    · have h3 := Sum.inr.inj hy
      simp only [Prod.mk.injEq] at h3
      exact hts (time_eq_of_pair T π ht hs (vmem T t) (vmem' T s) h3.1 h3.2.1
        (lab_incI T π t) (lab_incJ T π s))
    · simp at hy
    · exact hts (T.e_inj t s ht hs (Sum.inl.inj hy))
    · simp at hy
    · have h3 := Sum.inr.inj hy
      simp only [Prod.mk.injEq] at h3
      exact hts (time_eq_of_pair T π ht hs (vmem' T t) (vmem T s) h3.1 h3.2.1
        (lab_incJ T π t) (lab_incI T π s))
    · simp at hy
    · have h3 := Sum.inr.inj hy
      simp only [Prod.mk.injEq] at h3
      exact hts (time_eq_of_pair T π ht hs (vmem' T t) (vmem' T s) h3.1 h3.2.1
        (lab_incJ T π t) (lab_incJ T π s))

end Nodup

section Edges

variable {G : Graph α β} {k : ℕ}

theorem auxI_val (hk : 0 < k) (j : Fin k) : (auxI hk j).val = j.val := rfl

/-- The passage number of time `t`, read off the tour, is the lifted number of its departure. -/
theorem tauF_e_self (T : EulerTour G) (hk : 0 < k) {t : ℕ} (ht : t < T.m) :
    (tauF T hk (T.v t) (T.e t)).val = (nmF T hk t).val := by
  have hq : qf T (T.v t) (T.e t) = t := by
    rw [qf_eq_left T (by rw [timeOf_e T ht]), timeOf_e T ht]
  unfold tauF nmF
  simp only
  rw [hq, Nat.mod_eq_of_lt ht]

/-- The arrival number of the edge `e t` at `v (t+1)` is the number of time `t+1`. -/
theorem tauF_arrival [G.Loopless] (T : EulerTour G) (hk : 0 < k) {t : ℕ} (ht : t < T.m) :
    (tauF T hk (T.v (t + 1)) (T.e t)).val = (nmF T hk (t + 1)).val := by
  have hlt : timeOf T (T.e t) = t := timeOf_e T ht
  have hne : ¬ T.v (timeOf T (T.e t)) = T.v (t + 1) := by
    rw [hlt]
    exact (T.link t).ne
  obtain ⟨hq, -⟩ := qf_eq_right T (T.link t).edge_mem (T.link t).inc_right hne
  unfold tauF nmF
  simp only
  rw [hq, hlt]

theorem isLift_EA (T : EulerTour G) (hk : 0 < k) (π : IncidenceLabelling G (2 * k)) {t : ℕ}
    (ht : t < T.m) :
    IsLift G (tauOf T hk π) (Sum.inr (T.v t, incI T π t, auxI hk (nmF T hk t))) := by
  rw [isLift_inr]
  refine ⟨vmem T t, ?_⟩
  rw [auxI_val, tauOf_eq (vmem T t) (incI T π t), lab_incI, tauF_e_self T hk ht]

theorem isLift_EC [G.Loopless] (T : EulerTour G) (hk : 0 < k) (π : IncidenceLabelling G (2 * k)) {t : ℕ}
    (ht : t < T.m) :
    IsLift G (tauOf T hk π) (Sum.inr (T.v (t + 1), incJ T π t, auxI hk (nmF T hk (t + 1)))) := by
  rw [isLift_inr]
  refine ⟨vmem' T t, ?_⟩
  rw [auxI_val, tauOf_eq (vmem' T t) (incJ T π t), lab_incJ, tauF_arrival T hk ht]

/-- The lifted walk: the tour with its edges, as the closed walk of the cycle. -/
noncomputable def lamW (T : EulerTour G) (hk : 0 < k) (π : IncidenceLabelling G (2 * k)) :
    (expansion G π).Walk (Avtx T hk 0) (Avtx T hk 0) :=
  castEnd (liftW T hk π T.m) (Avtx_m T hk)

theorem lamW_length (T : EulerTour G) (hk : 0 < k) (π : IncidenceLabelling G (2 * k)) :
    (lamW T hk π).length = 3 * T.m := by
  rw [lamW, castEnd_length, liftW_length]

theorem mem_lamW_edges_iff (T : EulerTour G) (hk : 0 < k) (π : IncidenceLabelling G (2 * k))
    (f : ExpEdge α β (2 * k)) :
    f ∈ (lamW T hk π).edges ↔ ∃ t, t < T.m ∧ f ∈ (segW T hk π t).edges := by
  rw [lamW, castEnd_edges, liftW_edges, List.mem_flatMap]
  simp only [List.mem_range]

theorem lamW_edges_iff [G.Loopless] (T : EulerTour G) (hk : 0 < k) (π : IncidenceLabelling G (2 * k))
    (f : ExpEdge α β (2 * k)) :
    f ∈ (lamW T hk π).edges ↔ f ∈ E(expansion G π) ∧ IsLift G (tauOf T hk π) f := by
  rw [mem_lamW_edges_iff]
  constructor
  · rintro ⟨t, ht, hf⟩
    have hf' := hf
    rw [segW_edges] at hf'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf'
    refine ⟨Graph.Walk.edge_mem_of_mem_edges (segW T hk π t) hf, ?_⟩
    rcases hf' with rfl | rfl | rfl
    · exact isLift_EA T hk π ht
    · exact (isLift_inl _).2 trivial
    · exact isLift_EC T hk π ht
  · rintro ⟨hmem, hlift⟩
    rcases f with e | ⟨a, i, j⟩
    · have he : e ∈ E(G) := by
        obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet hmem
        obtain ⟨p, q, hpq, _⟩ := hxy
        exact hpq.edge_mem
      obtain ⟨t, ht, hte⟩ := T.e_surj e he
      refine ⟨t, ht, ?_⟩
      subst hte
      rw [segW_edges]
      simp
    · rw [isLift_inr] at hlift
      obtain ⟨ha, hj⟩ := hlift
      have hℓ : G.Inc (lab π ha i).1 a := (lab π ha i).2
      have hℓE : (lab π ha i).1 ∈ E(G) := hℓ.edge_mem
      obtain ⟨ht_lt, hte⟩ := timeOf_spec T hℓE
      obtain ⟨t, htdef⟩ : ∃ t, timeOf T (lab π ha i).1 = t := ⟨_, rfl⟩
      rw [htdef] at ht_lt hte
      have hlab : (lab π ha i).1 = T.e t := hte.symm
      refine ⟨t, ht_lt, ?_⟩
      by_cases hta : T.v t = a
      · subst hta
        have hI : incI T π t = i := (idx_eq_iff (vmem T t) (T.link t).inc_left i).2 hlab
        have hjv : j = auxI hk (nmF T hk t) := by
          apply Fin.ext
          rw [auxI_val, hj, tauOf_eq ha i, hlab, tauF_e_self T hk ht_lt]
        subst hI
        subst hjv
        rw [segW_edges]
        simp
      · have hinc_a : G.Inc (T.e t) a := hlab ▸ hℓ
        have ha1 : a = T.v (t + 1) := by
          rcases hinc_a.eq_or_eq_of_isLink (T.link t) with h | h
          · exact absurd h.symm hta
          · exact h
        subst ha1
        have hJ : incJ T π t = i := (idx_eq_iff (vmem' T t) (T.link t).inc_right i).2 hlab
        have hjv : j = auxI hk (nmF T hk (t + 1)) := by
          apply Fin.ext
          rw [auxI_val, hj, tauOf_eq ha i, hlab, tauF_arrival T hk ht_lt]
        subst hJ
        subst hjv
        rw [segW_edges]
        simp

theorem edgeSet_ncard_eq (T : EulerTour G) : E(G).ncard = T.m := by
  have hset : E(G) = ↑((Finset.range T.m).image T.e) := by
    ext f
    rw [Finset.mem_coe, Finset.mem_image]
    constructor
    · intro hf
      obtain ⟨t, ht, hte⟩ := T.e_surj f hf
      exact ⟨t, Finset.mem_range.2 ht, hte⟩
    · rintro ⟨t, _, rfl⟩
      exact (T.link t).edge_mem
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injOn, Finset.card_range]
  intro s hs t ht h
  rw [Finset.coe_range] at hs ht
  exact T.e_inj s t (Set.mem_Iio.1 hs) (Set.mem_Iio.1 ht) h

/-- The lifted cycle: the tour, as a single elementary cycle of the expansion. -/
noncomputable def liftCycle [G.Loopless] (T : EulerTour G) (hE : E(G).Finite) (hk : 0 < k)
    (hreg : ∀ v ∈ V(G), G.degree v = 2 * k) (π : IncidenceLabelling G (2 * k)) :
    Graph.Walk.Cycle (G := expansion G π) where
  base := Avtx T hk 0
  walk := lamW T hk π
  nonempty := by
    rw [lamW_length]
    have := T.two_le
    omega
  trail := by
    show (lamW T hk π).edges.Nodup
    rw [lamW, castEnd_edges, liftW_edges]
    exact liftEdges_nodup T hk π
  simple := by
    show (lamW T hk π).tails.Nodup
    rw [lamW, castEnd_tails, liftW_tails]
    exact liftTails_nodup T hE hk hreg π

end Edges

section Glue

/-- Gluing one even cycle `C` to a `k`-ecd of `H - E(C)`, with the decomposition made explicit: the
cycle `C` is the single member of colour `k`, and the cycles of the `k`-ecd keep colours below `k`.
The library lemma `Graph.hasKECD_glue_cycle` gives only the existence of the `(k+1)`-ecd. -/
theorem glue_explicit {H : Graph α β} (C : Graph.Walk.Cycle (G := H))
    (hC : Even C.walk.length) {k : ℕ} (h : (H.deleteEdges C.edgeSupport).HasKECD k) :
    ∃ (D : Graph.EvenCycleDecomposition H) (c : Fin D.count → Fin (k + 1)),
      (∀ i j, i ≠ j → c i = c j → Disjoint (D.cycles i).vertexSupport (D.cycles j).vertexSupport) ∧
      ∃ i, (D.cycles i).walk.length = C.walk.length ∧ ∀ j, c j = c i → j = i := by
  classical
  obtain ⟨D, c, hc⟩ := h
  have hEH : ∀ e, e ∈ E(H.deleteEdges C.edgeSupport) → e ∈ E(H) ∧ e ∉ C.edgeSupport := by
    intro e he
    have he' : e ∈ E(H) \ C.edgeSupport := by
      rw [← edgeSet_deleteEdges]
      exact he
    exact ⟨he'.1, he'.2⟩
  let T : Fin D.count → Graph.Walk.Cycle (G := H) :=
    fun i => Graph.Walk.Cycle.ofLE deleteEdges_le (D.cycles i)
  let cyc : Fin (D.count + 1) → Graph.Walk.Cycle (G := H) :=
    Fin.lastCases C (fun j => T j)
  let col : Fin (D.count + 1) → Fin (k + 1) :=
    Fin.lastCases (Fin.last k) (fun j => Fin.castSucc (c j))
  have hcyc_last : cyc (Fin.last D.count) = C := by
    simp [cyc]
  have hcyc_cast : ∀ j : Fin D.count, cyc (Fin.castSucc j) = T j := by
    intro j
    simp [cyc]
  have hT_edges : ∀ j e, e ∈ (T j).walk.edges ↔ e ∈ (D.cycles j).walk.edges := by
    intro j e
    show e ∈ (Graph.Walk.ofLE deleteEdges_le (D.cycles j).walk).edges ↔ _
    rw [Graph.Walk.edges_ofLE]
  have hcovD : ∀ e, e ∈ E(H.deleteEdges C.edgeSupport) ↔ ∃ j, e ∈ (D.cycles j).walk.edges :=
    D.covers
  have hvs : ∀ j, (T j).vertexSupport = (D.cycles j).vertexSupport := by
    intro j
    show {z | z ∈ (Graph.Walk.ofLE deleteEdges_le (D.cycles j).walk).vertices} =
      {z | z ∈ (D.cycles j).walk.vertices}
    rw [Graph.Walk.vertices_ofLE]
  have hcover : ∀ e, e ∈ E(H) ↔ ∃ i, e ∈ (cyc i).walk.edges := by
    intro e
    constructor
    · intro he
      by_cases hCe : e ∈ C.walk.edges
      · exact ⟨Fin.last D.count, by rw [hcyc_last]; exact hCe⟩
      · have heH : e ∈ E(H.deleteEdges C.edgeSupport) := by
          rw [edgeSet_deleteEdges]
          exact Set.mem_sdiff_of_mem he hCe
        obtain ⟨j, hj⟩ := (hcovD e).mp heH
        exact ⟨Fin.castSucc j, by rw [hcyc_cast, hT_edges]; exact hj⟩
    · rintro ⟨i, hi⟩
      induction i using Fin.lastCases with
      | last =>
        rw [hcyc_last] at hi
        exact Graph.Walk.edge_mem_of_mem_edges C.walk hi
      | cast j =>
        rw [hcyc_cast, hT_edges] at hi
        exact (hEH e ((hcovD e).mpr ⟨j, hi⟩)).1
  have huniq : ∀ {e : β} {i j : Fin (D.count + 1)},
      e ∈ (cyc i).walk.edges → e ∈ (cyc j).walk.edges → i = j := by
    intro e i j hi hj
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j =>
        rw [hcyc_last] at hi
        rw [hcyc_cast, hT_edges] at hj
        exact absurd (hEH e ((hcovD e).mpr ⟨j, hj⟩)).2 (fun h' => h' hi)
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        rw [hcyc_last] at hj
        rw [hcyc_cast, hT_edges] at hi
        exact absurd (hEH e ((hcovD e).mpr ⟨i, hi⟩)).2 (fun h' => h' hj)
      | cast j =>
        rw [hcyc_cast, hT_edges] at hi hj
        rw [D.unique hi hj]
  have heven : ∀ i, Even (cyc i).walk.length := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      rw [hcyc_last]
      exact hC
    | cast j =>
      rw [hcyc_cast]
      show Even (Graph.Walk.ofLE deleteEdges_le (D.cycles j).walk).length
      rw [Graph.Walk.length_ofLE]
      exact D.even j
  let D' : Graph.EvenCycleDecomposition H :=
    { count := D.count + 1
      cycles := cyc
      even := heven
      covers := hcover
      unique := fun {e i j} hi hj => huniq hi hj }
  refine ⟨D', col, ?_, Fin.last D.count, ?_, ?_⟩
  · intro i j hij hcol
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j =>
        simp only [col, Fin.lastCases_last, Fin.lastCases_castSucc] at hcol
        exact absurd hcol (Fin.castSucc_lt_last (c j)).ne'
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [col, Fin.lastCases_last, Fin.lastCases_castSucc] at hcol
        exact absurd hcol (Fin.castSucc_lt_last (c i)).ne
      | cast j =>
        simp only [col, Fin.lastCases_castSucc] at hcol
        have hij' : i ≠ j := fun h' => hij (congrArg Fin.castSucc h')
        have hcj : c i = c j := Fin.castSucc_injective _ hcol
        have hdis := hc i j hij' hcj
        show Disjoint (cyc (Fin.castSucc i)).vertexSupport (cyc (Fin.castSucc j)).vertexSupport
        rw [hcyc_cast, hcyc_cast, hvs i, hvs j]
        exact hdis
  · show (cyc (Fin.last D.count)).walk.length = C.walk.length
    rw [hcyc_last]
  · intro j hj
    induction j using Fin.lastCases with
    | last => rfl
    | cast j =>
      simp only [col, Fin.lastCases_last, Fin.lastCases_castSucc] at hj
      exact absurd hj (Fin.castSucc_lt_last (c j)).ne

/-- Two deletions of edge sets agreeing on the edges of `H` give the same graph. -/
theorem deleteEdges_congr_support {H : Graph α β} {F₁ F₂ : Set β}
    (h : ∀ e, e ∈ E(H) → (e ∈ F₁ ↔ e ∈ F₂)) : H.deleteEdges F₁ = H.deleteEdges F₂ := by
  refine Graph.ext ?_ ?_
  · simp
  · intro e x y
    show H.IsLink e x y ∧ e ∉ F₁ ↔ H.IsLink e x y ∧ e ∉ F₂
    constructor
    · rintro ⟨hl, hn⟩
      exact ⟨hl, fun hf => hn ((h e hl.edge_mem).2 hf)⟩
    · rintro ⟨hl, hn⟩
      exact ⟨hl, fun hf => hn ((h e hl.edge_mem).1 hf)⟩

end Glue
end ExpLong

open ExpLong

/-- An Euler tour pairs the edges at each vertex into `k` passages. `τ a i` is the number of the
passage through `a` that uses the edge at the incidence vertex `(a, i)`. The lifted edges (all cross
edges and the gadget edges from `(a, i)` to `u_{τ a i}`) are exactly the edges of one cycle. -/
theorem exists_rerouted_euler_cycle [G.Loopless] (hE : E(G).Finite) (hconn : G.Connected) {k : ℕ}
    (hk : 0 < k) (hreg : ∀ v ∈ V(G), G.degree v = 2 * k) (π : IncidenceLabelling G (2 * k)) :
    ∃ (τ : α → Fin (2 * k) → Fin k) (C : Graph.Walk.Cycle (G := expansion G π)),
      (∀ a ∈ V(G), ∀ t, (Finset.univ.filter fun i => τ a i = t).card = 2) ∧
      (∀ f, f ∈ C.walk.edges ↔ f ∈ E(expansion G π) ∧ IsLift G τ f) ∧
      C.walk.length = 3 * E(G).ncard := by
  have hne : E(G).Nonempty := by
    obtain ⟨v0⟩ := ((Graph.connected_iff_toSimpleGraph G).mp hconn).nonempty
    have hd := hreg v0.1 v0.2
    rw [Graph.degree_eq_incidence_card] at hd
    obtain ⟨e, he⟩ : ∃ e, G.Inc e v0.1 := by
      by_contra hno
      push Not at hno
      have : IsEmpty {e // G.Inc e v0.1} := ⟨fun e => hno e.1 e.2⟩
      rw [Nat.card_of_isEmpty] at hd
      omega
    exact ⟨e, he.edge_mem⟩
  obtain ⟨T⟩ := ExpLong.exists_eulerTour hE hconn
    (fun x hx => by rw [hreg x hx]; exact even_two_mul k) hne
  refine ⟨ExpLong.tauOf T hk π, ExpLong.liftCycle T hE hk hreg π,
    fun a ha t => ExpLong.tauOf_fibre T hE hk π ha (hreg a ha) t,
    fun f => ExpLong.lamW_edges_iff T hk π f, ?_⟩
  show (ExpLong.lamW T hk π).length = 3 * E(G).ncard
  rw [ExpLong.lamW_length, ExpLong.edgeSet_ncard_eq T]


/-- **Paper `thm:eulerian-expand-ecd`, with the paper's construction.** For `|E(G)|` even, the
expansion has a `(k+1)`-ecd in which one colour is used by a single cycle, of length `3|E(G)|`. -/
theorem eulerian_expand_ecd_long_cycle [G.Loopless] (hE : E(G).Finite) (hconn : G.Connected) {k : ℕ}
    (hk : 0 < k) (hreg : ∀ v ∈ V(G), G.degree v = 2 * k) (heven : Even E(G).ncard)
    (π : IncidenceLabelling G (2 * k)) :
    ∃ (D : Graph.EvenCycleDecomposition (expansion G π)) (c : Fin D.count → Fin (k + 1)),
      (∀ i j, i ≠ j → c i = c j →
        Disjoint (D.cycles i).vertexSupport (D.cycles j).vertexSupport) ∧
      ∃ i, (D.cycles i).walk.length = 3 * E(G).ncard ∧ ∀ j, c j = c i → j = i := by
  obtain ⟨τ, C, hfib, hedges, hlen⟩ := exists_rerouted_euler_cycle hE hconn hk hreg π
  have hV : V(G).Finite := Graph.vertexSet_finite_of_connected hE hconn
  have hEH : E(expansion G π).Finite := expansion_edge_finite hV hE
  have hEB : E((expansion G π).deleteEdges (liftSet G τ)).Finite :=
    hEH.subset (fun e he => edge_mem_of_deleteEdges he)
  have hBdeg : ∀ x, Even (((expansion G π).deleteEdges (liftSet G τ)).degree x) ∧
      ((expansion G π).deleteEdges (liftSet G τ)).degree x ≤ 2 * k := by
    intro x
    have hsplit := degree_deleteEdges_add (G := expansion G π) hEH (liftSet G τ) x
    have hl := lift_count_even (π := π) hk hfib hEH x
    obtain ⟨he, hle⟩ := expansion_degree_even_le (π := π) hk x
    refine ⟨?_, by omega⟩
    rw [Nat.even_iff] at he hl ⊢
    omega
  have hbip : ∃ col : Vertex α (2 * k) → Bool, ∀ (f : ExpEdge α β (2 * k))
      (x y : Vertex α (2 * k)), ((expansion G π).deleteEdges (liftSet G τ)).IsLink f x y →
        col x ≠ col y := by
    refine ⟨fun x => x.isRight, ?_⟩
    intro f x y hl
    have hl' : (expansion G π).IsLink f x y ∧ f ∉ liftSet G τ := hl
    rcases f with e | ⟨a, i, j⟩
    · exact absurd (mem_liftSet.2 ((isLift_inl e).2 trivial)) hl'.2
    · obtain ⟨_, hxy⟩ := hl'.1
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [incidenceVertex, auxiliary]
  have hkB : Graph.HasKECD ((expansion G π).deleteEdges (liftSet G τ)) k :=
    MECD.Bipartite.hasKECD_of_eulerian_bipartite hEB (fun x _ => (hBdeg x).1) hbip k
      (fun x _ => (hBdeg x).2)
  have hgraph : (expansion G π).deleteEdges C.edgeSupport =
      (expansion G π).deleteEdges (liftSet G τ) :=
    ExpLong.deleteEdges_congr_support (fun e he => by
      show e ∈ C.walk.edges ↔ IsLift G τ e
      rw [hedges e]
      exact ⟨fun h => h.2, fun h => ⟨he, h⟩⟩)
  have hkC : Graph.HasKECD ((expansion G π).deleteEdges C.edgeSupport) k := by
    rw [hgraph]
    exact hkB
  have heC : Even C.walk.length := by
    rw [hlen]
    exact heven.mul_left 3
  obtain ⟨D, c, hcol, i, hi, huniq⟩ := ExpLong.glue_explicit C heC hkC
  exact ⟨D, c, hcol, i, hi.trans hlen, huniq⟩


end MECD.Meredith
