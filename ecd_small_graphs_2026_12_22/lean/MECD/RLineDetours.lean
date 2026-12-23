module

public import MECD.RLineCliqueDetours

@[expose] public section

/-! Detours and local cycles at every vertex. -/

namespace MECD.RLine

variable {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] (A : DG V D)

/-- The third type `t3 a b = -(a + b)` is the element of `Fin 3` different from `a` and `b`. -/
abbrev t3 (a b : Fin 3) : Fin 3 := -(a + b)

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
lemma fin3_third : ∀ a b : Fin 3, a ≠ b →
    t3 a b ≠ a ∧ t3 a b ≠ b ∧ ∀ c : Fin 3, c ≠ a → c ≠ b → c = t3 a b := by
  decide

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
private lemma t3_t3 : ∀ a b : Fin 3, t3 a (t3 a b) = b := by
  decide

/-- States of the walk at `v`: a dart `d` at `v` together with a type `i ≠ val d`. -/
abbrev WSt (A : DG V D) (val : D → Fin 3) (v : V) : Type _ :=
  {s : D × Fin 3 // A.at' s.1 = v ∧ val s.1 ≠ s.2}

/-- The successor of a state: leave `d` by type `i`, arrive at `τ i d`,
leave it by the third type. -/
def wFwd {A : DG V D} {val : D → Fin 3} {τ : Fin 3 → D → D} (h : A.Tours val τ) (v : V)
    (s : WSt A val v) : WSt A val v :=
  ⟨(τ s.1.2 s.1.1, t3 (val (τ s.1.2 s.1.1)) s.1.2),
    (h.at_eq _ _ s.2.2).trans s.2.1, (fin3_third _ _ (h.val_ne _ _ s.2.2)).1.symm⟩

/-- The predecessor of a state. -/
def wBwd {A : DG V D} {val : D → Fin 3} {τ : Fin 3 → D → D} (h : A.Tours val τ) (v : V)
    (s : WSt A val v) : WSt A val v :=
  ⟨(τ (t3 (val s.1.1) s.1.2) s.1.1, t3 (val s.1.1) s.1.2),
    (h.at_eq _ _ (fin3_third _ _ s.2.2).1.symm).trans s.2.1,
    h.val_ne _ _ (fin3_third _ _ s.2.2).1.symm⟩

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
lemma wBwd_wFwd {A : DG V D} {val : D → Fin 3} {τ : Fin 3 → D → D} (h : A.Tours val τ)
    (v : V) (s : WSt A val v) : wBwd h v (wFwd h v s) = s := by
  apply Subtype.ext
  apply Prod.ext <;> simp only [wBwd, wFwd, t3_t3, h.invol _ _ s.2.2]

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
lemma wFwd_wBwd {A : DG V D} {val : D → Fin 3} {τ : Fin 3 → D → D} (h : A.Tours val τ)
    (v : V) (s : WSt A val v) : wFwd h v (wBwd h v s) = s := by
  apply Subtype.ext
  apply Prod.ext <;> simp only [wBwd, wFwd, t3_t3, h.invol _ _ (fin3_third _ _ s.2.2).1.symm]

/-- The walk at `v` as a permutation of its states. -/
def wPerm {A : DG V D} {val : D → Fin 3} {τ : Fin 3 → D → D} (h : A.Tours val τ) (v : V) :
    WSt A val v ≃ WSt A val v where
  toFun := wFwd h v
  invFun := wBwd h v
  left_inv := fun s => wBwd_wFwd h v s
  right_inv := fun s => wFwd_wBwd h v s

/-- Reversal of a state: the other type at the same dart. -/
def wRho {A : DG V D} {val : D → Fin 3} (v : V) (s : WSt A val v) : WSt A val v :=
  ⟨(s.1.1, t3 (val s.1.1) s.1.2), s.2.1, (fin3_third _ _ s.2.2).1.symm⟩

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
private lemma wRho_wRho {A : DG V D} {val : D → Fin 3} (v : V) (s : WSt A val v) :
    wRho v (wRho v s) = s := by
  apply Subtype.ext
  simp only [wRho, t3_t3]

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
private lemma wRho_ne {A : DG V D} {val : D → Fin 3} (v : V) (s : WSt A val v) :
    wRho v s ≠ s := by
  intro hs
  have := congrArg (fun t : WSt A val v => t.1.2) hs
  exact (fin3_third _ _ s.2.2).2.1 this

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
private lemma wRho_wPerm {A : DG V D} {val : D → Fin 3} {τ : Fin 3 → D → D} (h : A.Tours val τ)
    (v : V) (s : WSt A val v) : wRho v ((wPerm h v) s) = (wPerm h v).symm (wRho v s) := by
  show wRho v (wFwd h v s) = wBwd h v (wRho v s)
  apply Subtype.ext
  simp only [wRho, wFwd, wBwd, t3_t3]

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
private lemma wFwd_ne_wRho {A : DG V D} {val : D → Fin 3} {τ : Fin 3 → D → D} (h : A.Tours val τ)
    (v : V) (s : WSt A val v) : wRho v s ≠ (wPerm h v) s := by
  intro hs
  have := congrArg (fun t : WSt A val v => t.1.1) hs
  exact h.ne _ _ s.2.2 this.symm

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- Reversal conjugates the walk to its inverse; if `ρ y = N^d y` then `ρ` maps `N^k y` to
`N^(d-k) y`. -/
private lemma rho_iter {A : DG V D} {val : D → Fin 3} {τ : Fin 3 → D → D} (h : A.Tours val τ)
    (v : V) (y : WSt A val v) (d : ℕ) (hy : wRho v y = (⇑(wPerm h v))^[d] y) :
    ∀ k, k ≤ d → wRho v ((⇑(wPerm h v))^[k] y) = (⇑(wPerm h v))^[d - k] y := by
  intro k
  induction k with
  | zero => intro _; simpa using hy
  | succ k ih =>
    intro hk
    rw [Function.iterate_succ_apply', wRho_wPerm, ih (by omega),
      show d - k = (d - (k + 1)) + 1 by omega, Function.iterate_succ_apply',
      Equiv.symm_apply_apply]

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- A reversal never equals a power of the walk, for positive powers. -/
private lemma no_rho_power {A : DG V D} {val : D → Fin 3} {τ : Fin 3 → D → D} (h : A.Tours val τ)
    (v : V) (y : WSt A val v) (d : ℕ) (hd : 0 < d) : wRho v y ≠ (⇑(wPerm h v))^[d] y := by
  intro hy
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' d
  · have := rho_iter h v y d hy k (by omega)
    rw [show d - k = k by omega] at this
    exact wRho_ne v _ this
  · have := rho_iter h v y d hy k (by omega)
    rw [show d - k = k + 1 by omega, Function.iterate_succ_apply'] at this
    exact wFwd_ne_wRho h v _ this



omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- Two different states with the same dart: the second is the reversal of the first. -/
private lemma state_eq_rho {A : DG V D} {val : D → Fin 3} {v : V} (s t : WSt A val v)
    (hd : s.1.1 = t.1.1) (hne : s ≠ t) : t = wRho v s := by
  have hv : val s.1.1 ≠ t.1.2 := by rw [hd]; exact t.2.2
  have hs2 : t.1.2 ≠ s.1.2 := fun e => hne (Subtype.ext (Prod.ext hd e.symm))
  apply Subtype.ext
  apply Prod.ext
  · exact hd.symm
  · exact (fin3_third _ _ s.2.2).2.2 t.1.2 hv.symm hs2

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- The darts of two states of the orbit agree only if the states agree. -/
private lemma orbit_dart_inj {A : DG V D} {val : D → Fin 3} {τ : Fin 3 → D → D}
    (h : A.Tours val τ) (v : V) (x : WSt A val v) (a b : ℕ)
    (hab : ((⇑(wPerm h v))^[a] x).1.1 = ((⇑(wPerm h v))^[b] x).1.1) :
    (⇑(wPerm h v))^[a] x = (⇑(wPerm h v))^[b] x := by
  by_contra hne
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hr := state_eq_rho _ _ hab hne
    have e2 : (⇑(wPerm h v))^[b] x = (⇑(wPerm h v))^[b - a] ((⇑(wPerm h v))^[a] x) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
    exact no_rho_power h v ((⇑(wPerm h v))^[a] x) (b - a) (by omega)
      (by rw [← hr]; exact e2)
  · exact hne rfl
  · have hr := state_eq_rho _ _ hab.symm (Ne.symm hne)
    have e1 : (⇑(wPerm h v))^[a] x = (⇑(wPerm h v))^[a - b] ((⇑(wPerm h v))^[b] x) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le]
    exact no_rho_power h v ((⇑(wPerm h v))^[b] x) (a - b) (by omega)
      (by rw [← hr]; exact e1)

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- If `i ≠ val d` for the dart `d` of `N^k x`, either the type of `N^k x` is `i`, or the state
`(τ i d, i)` is `N^(k+n-1) x` (its successor is `N^k x`). -/
private lemma orbit_cover {A : DG V D} {val : D → Fin 3} {τ : Fin 3 → D → D}
    (h : A.Tours val τ) (v : V) (x : WSt A val v) (n : ℕ) (hn : 0 < n)
    (hper : (⇑(wPerm h v))^[n] x = x) (k : ℕ) (i : Fin 3)
    (hi : val ((⇑(wPerm h v))^[k] x).1.1 ≠ i) :
    ((⇑(wPerm h v))^[k] x).1.2 = i ∨
      ((⇑(wPerm h v))^[k + n - 1] x).1 = (τ i ((⇑(wPerm h v))^[k] x).1.1, i) := by
  by_cases hj : ((⇑(wPerm h v))^[k] x).1.2 = i
  · exact Or.inl hj
  right
  have ht : A.at' (τ i ((⇑(wPerm h v))^[k] x).1.1) = v :=
    (h.at_eq i _ hi).trans ((⇑(wPerm h v))^[k] x).2.1
  let t : WSt A val v := ⟨(τ i ((⇑(wPerm h v))^[k] x).1.1, i), ht, h.val_ne i _ hi⟩
  have hts : (⇑(wPerm h v)) t = (⇑(wPerm h v))^[k] x := by
    apply Subtype.ext
    apply Prod.ext
    · exact h.invol i _ hi
    · show t3 (val (τ i (τ i ((⇑(wPerm h v))^[k] x).1.1))) i = ((⇑(wPerm h v))^[k] x).1.2
      rw [h.invol i _ hi]
      exact ((fin3_third _ _ hi).2.2 _ ((⇑(wPerm h v))^[k] x).2.2.symm hj).symm
  have hnext : (⇑(wPerm h v))^[k + n - 1] x = t := by
    apply (wPerm h v).injective
    rw [← Function.iterate_succ_apply' (⇑(wPerm h v)) (k + n - 1) x,
      show (k + n - 1).succ = k + n by omega, Function.iterate_add_apply, hper, hts]
  rw [hnext]

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- The closure of the set of darts of the orbit, in the forward direction. -/
private lemma orbit_fwd {A : DG V D} {val : D → Fin 3} {τ : Fin 3 → D → D} (h : A.Tours val τ)
    (v : V) (x : WSt A val v) (n : ℕ) (hn : 0 < n) (hper : (⇑(wPerm h v))^[n] x = x)
    (S : Finset D) (hS : ∀ d, d ∈ S ↔ ∃ k, ((⇑(wPerm h v))^[k] x).1.1 = d)
    (i : Fin 3) (d : D) (hd : val d ≠ i) (hdS : d ∈ S) : τ i d ∈ S := by
  obtain ⟨k, hk⟩ := (hS d).1 hdS
  have hi : val ((⇑(wPerm h v))^[k] x).1.1 ≠ i := by rw [hk]; exact hd
  rcases orbit_cover h v x n hn hper k i hi with h1 | h2
  · refine (hS _).2 ⟨k + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    change τ ((⇑(wPerm h v))^[k] x).1.2 ((⇑(wPerm h v))^[k] x).1.1 = τ i d
    rw [h1, hk]
  · refine (hS _).2 ⟨k + n - 1, ?_⟩
    rw [congrArg Prod.fst h2, hk]

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- The set of darts of the orbit is closed under the transitions. -/
private lemma orbit_closure {A : DG V D} {val : D → Fin 3} {τ : Fin 3 → D → D} (h : A.Tours val τ)
    (v : V) (x : WSt A val v) (n : ℕ) (hn : 0 < n) (hper : (⇑(wPerm h v))^[n] x = x)
    (S : Finset D) (hS : ∀ d, d ∈ S ↔ ∃ k, ((⇑(wPerm h v))^[k] x).1.1 = d)
    (i : Fin 3) (d : D) (hd : val d ≠ i) : d ∈ S ↔ τ i d ∈ S :=
  ⟨orbit_fwd h v x n hn hper S hS i d hd,
    fun hτ => by
      have := orbit_fwd h v x n hn hper S hS i (τ i d) (h.val_ne i d hd) hτ
      rwa [h.invol i d hd] at this⟩


omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- The consecutive pairs of the cyclic list of the values of a function on `range n`. -/
private lemma steps_range_map {α : Type*} (F : ℕ → α) (n : ℕ) :
    steps ((List.range n).map F) = (List.range n).map (fun k => (F k, F ((k + 1) % n))) := by
  unfold steps
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp [List.getElem_rotate]

/-- The `k`-th element of the orbit list: the pair dart and type of `N^k x`. -/
def wOrb {A : DG V D} {val : D → Fin 3} {τ : Fin 3 → D → D} (h : A.Tours val τ) (v : V)
    (x : WSt A val v) (k : ℕ) : D × Fin 3 :=
  ((⇑(wPerm h v))^[k] x).1

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
private lemma wOrb_succ {A : DG V D} {val : D → Fin 3} {τ : Fin 3 → D → D} (h : A.Tours val τ)
    (v : V) (x : WSt A val v) (k : ℕ) :
    wOrb h v x (k + 1) = (wFwd h v ((⇑(wPerm h v))^[k] x)).1 := by
  unfold wOrb
  rw [Function.iterate_succ_apply']
  rfl

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- Each step `(s, N s)` of the walk is a transition of the required kind. -/
private lemma step_props {A : DG V D} {val : D → Fin 3} {τ : Fin 3 → D → D} (h : A.Tours val τ)
    (v : V) (s : WSt A val v) :
    s.1.2 ≠ (wFwd h v s).1.2 ∧ val s.1.1 ≠ s.1.2 ∧ τ s.1.2 s.1.1 = (wFwd h v s).1.1 :=
  ⟨fun e => (fin3_third _ _ (h.val_ne _ _ s.2.2)).2.1 e.symm, s.2.2, rfl⟩

omit [Fintype V] [DecidableEq D] in
/-- The cyclic list of the transitions at `v`, with its properties
(paper `lem:transition-tours`). -/
private lemma cycle_exists {A : DG V D} {val : D → Fin 3} {τ : Fin 3 → D → D} (hF : A.Flow val)
    (h : A.Tours val τ) (v : V) :
    ∃ w : List (D × Fin 3), (w.map Prod.fst).Nodup ∧ (∀ d, d ∈ w.map Prod.fst ↔ A.at' d = v) ∧
      (∀ p ∈ steps w, p.1.2 ≠ p.2.2 ∧ val p.1.1 ≠ p.1.2 ∧ τ p.1.2 p.1.1 = p.2.1) ∧
      (∀ p ∈ steps w, ∃ p' ∈ steps w, p'.1 = p.2) ∧
      (∀ d i, A.at' d = v → val d ≠ i → ∃ p ∈ steps w, p.1.2 = i ∧ s(p.1.1, p.2.1) = s(d, τ i d)) ∧
      (3 ≤ w.length → ∀ p ∈ steps w, ∀ p' ∈ steps w, s(p.1.1, p.2.1) = s(p'.1.1, p'.2.1) →
        p = p') := by
  classical
  obtain ⟨d0, hd0v, hd0⟩ : ∃ d0, A.at' d0 = v ∧ val d0 = 0 := by
    obtain ⟨d, hd⟩ := Finset.card_pos.mp (hF.odd v 0).pos
    exact ⟨d, (Finset.mem_filter.mp hd).2⟩
  obtain ⟨x0, hx0⟩ : ∃ x0 : WSt A val v, x0.1.1 = d0 :=
    ⟨⟨(d0, 1), hd0v, by show val d0 ≠ 1; rw [hd0]; decide⟩, rfl⟩
  have hperiodic : x0 ∈ Function.periodicPts (⇑(wPerm h v)) :=
    (wPerm h v).injective.mem_periodicPts x0
  obtain ⟨n, hn_def⟩ : ∃ n, Function.minimalPeriod (⇑(wPerm h v)) x0 = n := ⟨_, rfl⟩
  have hn : 0 < n := by
    rw [← hn_def]; exact Function.minimalPeriod_pos_of_mem_periodicPts hperiodic
  have hper : (⇑(wPerm h v))^[n] x0 = x0 := by
    rw [← hn_def]; exact Function.iterate_minimalPeriod
  have hmod : ∀ k, (⇑(wPerm h v))^[k % n] x0 = (⇑(wPerm h v))^[k] x0 := by
    intro k; rw [← hn_def]; exact Function.iterate_mod_minimalPeriod_eq
  have hinj : ∀ a b, a < n → b < n → (⇑(wPerm h v))^[a] x0 = (⇑(wPerm h v))^[b] x0 → a = b := by
    intro a b ha hb e
    rw [← hn_def] at ha hb
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod ha hb).1 e
  obtain ⟨S, hS⟩ : ∃ S : Finset D, ∀ d, d ∈ S ↔ ∃ k, ((⇑(wPerm h v))^[k] x0).1.1 = d :=
    ⟨Finset.univ.filter fun d => ∃ k, ((⇑(wPerm h v))^[k] x0).1.1 = d, fun d => by simp⟩
  have hclos : ∀ i d, val d ≠ i → (d ∈ S ↔ τ i d ∈ S) := fun i d hd =>
    orbit_closure h v x0 n hn hper S hS i d hd
  have hd0S : d0 ∈ S := (hS d0).2 ⟨0, hx0⟩
  have hall : ∀ d, A.at' d = v → d ∈ S := fun d hd =>
    (h.hamilton S hclos d d0 (hd.trans hd0v.symm)).2 hd0S
  obtain ⟨w, hw⟩ : ∃ w : List (D × Fin 3), w = (List.range n).map (wOrb h v x0) := ⟨_, rfl⟩
  have hmod' : ∀ k, wOrb h v x0 (k % n) = wOrb h v x0 k := by
    intro k; unfold wOrb; rw [hmod k]
  have hstep_mem : ∀ k, (wOrb h v x0 k, wOrb h v x0 (k + 1)) ∈ steps w := by
    intro k
    rw [hw, steps_range_map]
    refine List.mem_map.2 ⟨k % n, List.mem_range.2 (Nat.mod_lt _ hn), ?_⟩
    simp only [Nat.mod_add_mod, hmod']
  have hstep_form : ∀ p ∈ steps w, ∃ k, p = (wOrb h v x0 k, wOrb h v x0 (k + 1)) := by
    intro p hp
    rw [hw, steps_range_map] at hp
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hp
    exact ⟨k, by simp only [hmod']⟩
  have hlen : w.length = n := by rw [hw]; simp
  have hwfst : w.map Prod.fst = (List.range n).map (fun k => ((⇑(wPerm h v))^[k] x0).1.1) := by
    rw [hw, List.map_map]; rfl
  refine ⟨w, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hwfst]
    exact List.Nodup.map_on (fun a ha b hb e => hinj a b (List.mem_range.1 ha)
      (List.mem_range.1 hb) (orbit_dart_inj h v x0 a b e)) (List.nodup_range)
  · intro d
    constructor
    · intro hd
      rw [hwfst, List.mem_map] at hd
      obtain ⟨k, _, hk⟩ := hd
      rw [← hk]
      exact ((⇑(wPerm h v))^[k] x0).2.1
    · intro hd
      obtain ⟨k, hk⟩ := (hS d).1 (hall d hd)
      rw [hwfst, List.mem_map]
      refine ⟨k % n, List.mem_range.2 (Nat.mod_lt _ hn), ?_⟩
      show ((⇑(wPerm h v))^[k % n] x0).1.1 = d
      rw [hmod k]
      exact hk
  · intro p hp
    obtain ⟨k, rfl⟩ := hstep_form p hp
    rw [wOrb_succ]
    exact step_props h v _
  · intro p hp
    obtain ⟨k, rfl⟩ := hstep_form p hp
    exact ⟨(wOrb h v x0 (k + 1), wOrb h v x0 (k + 1 + 1)), hstep_mem (k + 1), rfl⟩
  · intro d i hd hi
    obtain ⟨k, hk⟩ := (hS d).1 (hall d hd)
    have hi' : val ((⇑(wPerm h v))^[k] x0).1.1 ≠ i := by rw [hk]; exact hi
    rcases orbit_cover h v x0 n hn hper k i hi' with h1 | h2
    · refine ⟨(wOrb h v x0 k, wOrb h v x0 (k + 1)), hstep_mem k, h1, ?_⟩
      have e2 : (wFwd h v ((⇑(wPerm h v))^[k] x0)).1.1 = τ i d := by
        show τ _ _ = τ i d
        rw [h1, hk]
      rw [wOrb_succ]
      show s(((⇑(wPerm h v))^[k] x0).1.1, (wFwd h v ((⇑(wPerm h v))^[k] x0)).1.1) = s(d, τ i d)
      rw [e2, hk]
    · have e3 : wOrb h v x0 (k + n - 1 + 1) = ((⇑(wPerm h v))^[k] x0).1 := by
        unfold wOrb
        rw [show k + n - 1 + 1 = k + n by omega, Function.iterate_add_apply, hper]
      have e4 : wOrb h v x0 (k + n - 1) = (τ i d, i) := by
        unfold wOrb; rw [h2, hk]
      refine ⟨(wOrb h v x0 (k + n - 1), wOrb h v x0 (k + n - 1 + 1)), hstep_mem (k + n - 1),
        ?_, ?_⟩
      · show (wOrb h v x0 (k + n - 1)).2 = i
        rw [e4]
      · show s((wOrb h v x0 (k + n - 1)).1, (wOrb h v x0 (k + n - 1 + 1)).1) = s(d, τ i d)
        rw [e4, e3, hk, Sym2.eq_swap]
  · intro hlen3 p hp p' hp' hpp'
    obtain ⟨k1, rfl⟩ := hstep_form p hp
    obtain ⟨k2, rfl⟩ := hstep_form p' hp'
    rw [hlen] at hlen3
    rcases Sym2.eq_iff.1 hpp' with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have hA : (⇑(wPerm h v))^[k1] x0 = (⇑(wPerm h v))^[k2] x0 :=
        orbit_dart_inj h v x0 k1 k2 e1
      have hw1 : wOrb h v x0 k1 = wOrb h v x0 k2 := by unfold wOrb; rw [hA]
      have hw2 : wOrb h v x0 (k1 + 1) = wOrb h v x0 (k2 + 1) := by
        unfold wOrb; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hA]
      rw [hw1, hw2]
    · exfalso
      have hB1 : (⇑(wPerm h v))^[k1] x0 = (⇑(wPerm h v))^[k2 + 1] x0 :=
        orbit_dart_inj h v x0 k1 (k2 + 1) e1
      have hB2 : (⇑(wPerm h v))^[k1 + 1] x0 = (⇑(wPerm h v))^[k2] x0 :=
        orbit_dart_inj h v x0 (k1 + 1) k2 e2
      have e5 : (⇑(wPerm h v))^[k2 + 1 + 1] x0 = (⇑(wPerm h v))^[k2] x0 := by
        rw [Function.iterate_succ_apply', ← hB1,
          ← Function.iterate_succ_apply' (⇑(wPerm h v)) k1 x0, hB2]
      have e6 : (⇑(wPerm h v))^[2] ((⇑(wPerm h v))^[k2] x0) = (⇑(wPerm h v))^[k2] x0 := by
        rw [← Function.iterate_add_apply, show 2 + k2 = k2 + 1 + 1 by omega]
        exact e5
      have e7 := Function.IsPeriodicPt.minimalPeriod_dvd
        (show Function.IsPeriodicPt (⇑(wPerm h v)) 2 ((⇑(wPerm h v))^[k2] x0) from e6)
      rw [Function.minimalPeriod_apply_iterate hperiodic, hn_def] at e7
      have := Nat.le_of_dvd (by norm_num) e7
      omega

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
private lemma steps_nodup {w : List (D × Fin 3)} (hw : (w.map Prod.fst).Nodup) :
    (steps w).Nodup := by
  have h1 : (steps w).map Prod.fst = w := by
    unfold steps
    rw [List.map_fst_zip]
    simp
  exact List.Nodup.of_map Prod.fst (by rw [h1]; exact List.Nodup.of_map Prod.fst hw)

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- The edges of the cycle are distinct when the steps are determined by their edges. -/
private lemma cycEdges_nodup {w : List (D × Fin 3)} (hw : (w.map Prod.fst).Nodup)
    (hi : ∀ p ∈ steps w, ∀ p' ∈ steps w, s(p.1.1, p.2.1) = s(p'.1.1, p'.2.1) → p = p') :
    (cycEdges (w.map Prod.fst)).Nodup := by
  rw [cycEdges_steps, Multiset.coe_nodup]
  exact List.Nodup.map_on (fun p hp p' hp' e => hi p hp p' hp' e) (steps_nodup hw)

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- Two transitions with the same edge have the same type. -/
private lemma type_of_edge_eq {A : DG V D} {val : D → Fin 3} {τ : Fin 3 → D → D} {v : V}
    {w : List (D × Fin 3)} (hi : ∀ p ∈ steps w, ∀ p' ∈ steps w,
      s(p.1.1, p.2.1) = s(p'.1.1, p'.2.1) → p = p')
    (hc : ∀ d i, A.at' d = v → val d ≠ i → ∃ p ∈ steps w, p.1.2 = i ∧
      s(p.1.1, p.2.1) = s(d, τ i d))
    {d d' : D} {i j : Fin 3} (hd : A.at' d = v) (hd' : A.at' d' = v)
    (hdi : val d ≠ i) (hdj : val d' ≠ j) (he : s(d, τ i d) = s(d', τ j d')) : i = j := by
  obtain ⟨p, hp, hpi, hpe⟩ := hc d i hd hdi
  obtain ⟨p', hp', hpj, hpe'⟩ := hc d' j hd' hdj
  have := hi p hp p' hp' (hpe.trans (he.trans hpe'.symm))
  rw [← hpi, ← hpj, this]

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- A dart of a cycle list lies on an edge of the cycle. -/
private lemma exists_cycEdges_mem {X : Type*} [DecidableEq X] {l : List X} {d : X} (hd : d ∈ l) :
    ∃ e ∈ cycEdges l, d ∈ e := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hd
  refine ⟨s(l[k], (l.rotate 1)[k]'(by simp [hk])), ?_, Sym2.mem_mk_left _ _⟩
  unfold cycEdges
  rw [Multiset.mem_coe, List.mem_iff_getElem]
  refine ⟨k, by simp [hk], ?_⟩
  simp [List.getElem_zipWith]

/-- The properties of a cyclic list of transitions at `v` (see `cycle_exists`). -/
private abbrev CycProps (A : DG V D) (val : D → Fin 3) (τ : Fin 3 → D → D) (v : V)
    (w : List (D × Fin 3)) : Prop :=
  (w.map Prod.fst).Nodup ∧ (∀ d, d ∈ w.map Prod.fst ↔ A.at' d = v) ∧
    (∀ p ∈ steps w, p.1.2 ≠ p.2.2 ∧ val p.1.1 ≠ p.1.2 ∧ τ p.1.2 p.1.1 = p.2.1) ∧
    (∀ p ∈ steps w, ∃ p' ∈ steps w, p'.1 = p.2) ∧
    (∀ d i, A.at' d = v → val d ≠ i → ∃ p ∈ steps w, p.1.2 = i ∧ s(p.1.1, p.2.1) = s(d, τ i d)) ∧
    (3 ≤ w.length → ∀ p ∈ steps w, ∀ p' ∈ steps w, s(p.1.1, p.2.1) = s(p'.1.1, p'.2.1) → p = p')

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- The first component of a step lies in the list. -/
private lemma fst_mem_of_steps {X : Type*} {w : List X} {p : X × X} (hp : p ∈ steps w) :
    p.1 ∈ w :=
  (List.of_mem_zip hp).1

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- The second component of a step lies in the list. -/
private lemma snd_mem_of_steps {X : Type*} {w : List X} {p : X × X} (hp : p ∈ steps w) :
    p.2 ∈ w :=
  List.mem_rotate.1 (List.of_mem_zip hp).2

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- The type of the step leaving the middle dart of a step is the third type. -/
private lemma mid_val {A : DG V D} {val : D → Fin 3} {τ : Fin 3 → D → D} (h : A.Tours val τ)
    {w : List (D × Fin 3)} (hst : ∀ p ∈ steps w, p.1.2 ≠ p.2.2 ∧ val p.1.1 ≠ p.1.2 ∧
      τ p.1.2 p.1.1 = p.2.1) (hsucc : ∀ p ∈ steps w, ∃ p' ∈ steps w, p'.1 = p.2)
    {m : (D × Fin 3) × (D × Fin 3)} (hm : m ∈ steps w) (c : Fin 3) (h1 : m.1.2 ≠ c)
    (h2 : m.2.2 ≠ c) : val m.2.1 = c := by
  obtain ⟨hab, hvm, hτ⟩ := hst m hm
  obtain ⟨p', hp', hp'1⟩ := hsucc m hm
  have hsv : val m.2.1 ≠ m.2.2 := by
    have := (hst p' hp').2.1
    rw [hp'1] at this
    exact this
  have hsa : val m.2.1 ≠ m.1.2 := by
    rw [← hτ]
    exact h.val_ne _ _ hvm
  exact ((fin3_third _ _ hab).2.2 _ hsa hsv).trans ((fin3_third _ _ hab).2.2 c h1.symm h2.symm).symm

omit [Fintype V] in
/-- The data at one vertex: detour darts, released steps, local cycles, and the edge identity. -/
private lemma vertex_data {A : DG V D} {val : D → Fin 3} {τ : Fin 3 → D → D} (h : A.Tours val τ)
    {v : V} (h7 : 7 ≤ A.deg v) (h4 : A.deg v % 4 = 3) {det : Finset (Fin 3)}
    (hdet : det = ∅ ∨ det.card = 2) {w : List (D × Fin 3)} (hw : CycProps A val τ v w)
    (hlen : w.length = A.deg v) :
    ∃ (x z : Fin 3 → D) (cyc : List (List D)),
      (∀ k ∈ det, A.at' (x k) = v ∧ val (x k) ≠ k ∧ A.at' (z k) = v ∧ val (z k) = k) ∧
      (∀ k ∈ det, ∃ p ∈ steps w, p.1.2 = k ∧ p.1.1 = x k ∧ p.2.1 = τ k (x k)) ∧
      (∑ k ∈ det, ({s(x k, τ k (x k))} : Multiset (Sym2 D))) ≤ cycEdges (w.map Prod.fst) ∧
      cycEdges (w.map Prod.fst) +
          (∑ k ∈ det, ({s(z k, x k), s(z k, τ k (x k))} : Multiset (Sym2 D))) +
            allCycEdges cyc =
        allPairs (w.map Prod.fst).toFinset +
          ∑ k ∈ det, ({s(x k, τ k (x k))} : Multiset (Sym2 D)) ∧
      IsLocal cyc ((A.deg v - 3) / 4) := by
  obtain ⟨hnd, hmem, hst, hsucc, _, hinj0⟩ := hw
  have hinj := hinj0 (by omega)
  have hlenT : (w.map Prod.fst).length = A.deg v := by simpa using hlen
  obtain ⟨p0, hp0⟩ : ∃ p0, p0 ∈ w := List.exists_mem_of_length_pos (by omega)
  have hat : ∀ d, d ∈ w.map Prod.fst → A.at' d = v := fun d hd => (hmem d).1 hd
  rcases hdet with rfl | hcard
  · obtain ⟨L, hL, hid⟩ := clique_cycles hnd (by rw [hlenT]; exact h7)
      (by rw [hlenT]; exact h4)
    refine ⟨fun _ => p0.1, fun _ => p0.1, L, by simp, by simp, by simp, ?_, ?_⟩
    · simpa using hid
    · rw [hlenT] at hL
      exact hL
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hcard
    obtain ⟨p, hp, p', hp', m, hm, m', hm', L, hpi, hpj, hm1, hm2, hm1', hm2', hL, hid⟩ :=
      clique_detours hnd (by rw [hlen]; exact h7) (by rw [hlen]; exact h4)
        (fun q hq => (hst q hq).1) hij
    have hji : j ≠ i := hij.symm
    have hpt : τ i p.1.1 = p.2.1 := by
      have := (hst p hp).2.2
      rwa [hpi] at this
    have hpt' : τ j p'.1.1 = p'.2.1 := by
      have := (hst p' hp').2.2
      rwa [hpj] at this
    have hpv : val p.1.1 ≠ i := by
      have := (hst p hp).2.1
      rwa [hpi] at this
    have hpv' : val p'.1.1 ≠ j := by
      have := (hst p' hp').2.1
      rwa [hpj] at this
    have hmi : val m.2.1 = i := mid_val h hst hsucc hm i hm1 hm2
    have hmj : val m'.2.1 = j := mid_val h hst hsucc hm' j hm1' hm2'
    obtain ⟨x, hxi, hxj⟩ : ∃ x : Fin 3 → D, x i = p.1.1 ∧ x j = p'.1.1 :=
      ⟨fun k => if k = i then p.1.1 else p'.1.1, by simp, by simp [hji]⟩
    obtain ⟨z, hzi, hzj⟩ : ∃ z : Fin 3 → D, z i = m.2.1 ∧ z j = m'.2.1 :=
      ⟨fun k => if k = i then m.2.1 else m'.2.1, by simp, by simp [hji]⟩
    have hpm : p.1.1 ∈ w.map Prod.fst := List.mem_map_of_mem (fst_mem_of_steps hp)
    have hpm' : p'.1.1 ∈ w.map Prod.fst := List.mem_map_of_mem (fst_mem_of_steps hp')
    have hmm : m.2.1 ∈ w.map Prod.fst := List.mem_map_of_mem (snd_mem_of_steps hm)
    have hmm' : m'.2.1 ∈ w.map Prod.fst := List.mem_map_of_mem (snd_mem_of_steps hm')
    have hsumR : (∑ k ∈ ({i, j} : Finset (Fin 3)), ({s(x k, τ k (x k))} : Multiset (Sym2 D))) =
        {s(p.1.1, p.2.1)} + {s(p'.1.1, p'.2.1)} := by
      rw [Finset.sum_pair hij, hxi, hxj, hpt, hpt']
    have hsumD : (∑ k ∈ ({i, j} : Finset (Fin 3)),
        ({s(z k, x k), s(z k, τ k (x k))} : Multiset (Sym2 D))) =
        {s(m.2.1, p.1.1), s(m.2.1, p.2.1)} + {s(m'.2.1, p'.1.1), s(m'.2.1, p'.2.1)} := by
      rw [Finset.sum_pair hij, hxi, hxj, hzi, hzj, hpt, hpt']
    refine ⟨x, z, L, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      rw [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · rw [hxi, hzi]
        exact ⟨hat _ hpm, hpv, hat _ hmm, hmi⟩
      · rw [hxj, hzj]
        exact ⟨hat _ hpm', hpv', hat _ hmm', hmj⟩
    · intro k hk
      rw [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact ⟨p, hp, hpi, by rw [hxi], by rw [hxi, hpt]⟩
      · exact ⟨p', hp', hpj, by rw [hxj], by rw [hxj, hpt']⟩
    · rw [hsumR, cycEdges_steps]
      have hne : s(p.1.1, p.2.1) ≠ s(p'.1.1, p'.2.1) := by
        intro he
        have hpp := hinj p hp p' hp' he
        have := congrArg (fun q => q.1.2) hpp
        simp only [hpi, hpj] at this
        exact hij this
      rw [Multiset.le_iff_subset]
      · intro e he
        simp only [Multiset.mem_add, Multiset.mem_singleton] at he
        rw [Multiset.mem_coe]
        rcases he with rfl | rfl
        · exact List.mem_map_of_mem (f := fun q => s(q.1.1, q.2.1)) hp
        · exact List.mem_map_of_mem (f := fun q => s(q.1.1, q.2.1)) hp'
      · simp [hne]
    · have e4 : ({s(m.2.1, p.1.1), s(m.2.1, p.2.1), s(m'.2.1, p'.1.1), s(m'.2.1, p'.2.1)} :
          Multiset (Sym2 D)) = {s(m.2.1, p.1.1), s(m.2.1, p.2.1)} +
            {s(m'.2.1, p'.1.1), s(m'.2.1, p'.2.1)} := by
        simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add, add_assoc]
      have e2 : ({s(p.1.1, p.2.1), s(p'.1.1, p'.2.1)} : Multiset (Sym2 D)) =
          {s(p.1.1, p.2.1)} + {s(p'.1.1, p'.2.1)} := by
        simp [Multiset.insert_eq_cons, Multiset.singleton_add]
      rw [hsumD, hsumR, ← e4, ← e2]
      exact hid
    · rw [hlen] at hL
      exact hL


omit [Fintype V] [DecidableEq D] in
/-- The transitions at a vertex, as a cyclic list of darts with the types of the transitions. -/
theorem Tours.exists_list {val : D → Fin 3} {τ : Fin 3 → D → D} (hF : A.Flow val)
    (h : A.Tours val τ) (v : V) :
    ∃ w : List (D × Fin 3), (w.map Prod.fst).Nodup ∧ (∀ d, d ∈ w.map Prod.fst ↔ A.at' d = v) ∧
      ∀ p ∈ steps w, p.1.2 ≠ p.2.2 ∧ val p.1.1 ≠ p.1.2 ∧ τ p.1.2 p.1.1 = p.2.1 := by
  obtain ⟨w, h1, h2, h3, -, -, -⟩ := cycle_exists hF h v
  exact ⟨w, h1, h2, h3⟩

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- Every symmetric pair is an unordered pair of two darts. -/
private lemma sym2_mk_exists {X : Type*} (q : Sym2 X) : ∃ a b, q = s(a, b) := by
  induction q using Sym2.ind with
  | h a b => exact ⟨a, b, rfl⟩

omit [Fintype V] [DecidableEq V] [Fintype D] in
/-- Membership in `allPairs`: the pairs of distinct darts of the set. -/
private lemma mem_pairs_iff {S : Finset D} {q : Sym2 D} :
    q ∈ allPairs S ↔ ∃ a b, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ q = s(a, b) := by
  unfold allPairs
  rw [Finset.mem_val, Finset.mem_filter, Finset.mem_sym2_iff]
  constructor
  · rintro ⟨hS, hnd⟩
    obtain ⟨a, b, rfl⟩ := sym2_mk_exists q
    exact ⟨a, b, hS a (Sym2.mem_mk_left a b), hS b (Sym2.mem_mk_right a b),
      fun h => hnd (Sym2.mk_isDiag_iff.2 h), rfl⟩
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨fun c hc => ?_, fun hd => hab (Sym2.mk_isDiag_iff.1 hd)⟩
    rcases Sym2.mem_iff.1 hc with rfl | rfl <;> assumption

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- The two darts of an edge of a transition have the same vertex. -/
private lemma at_edge {A : DG V D} {val : D → Fin 3} {τ : Fin 3 → D → D} (h : A.Tours val τ)
    {i : Fin 3} {d : D} (hd : val d ≠ i) : ∀ a ∈ s(d, τ i d), A.at' a = A.at' d := by
  intro a ha
  rcases Sym2.mem_iff.1 ha with h1 | h1
  · rw [h1]
  · rw [h1]; exact h.at_eq i d hd

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- Membership in a two-element multiset. -/
private lemma pair_mem {X : Type*} {a b q : X} :
    q ∈ ({a, b} : Multiset X) ↔ q = a ∨ q = b := by
  rw [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- Every cycle of a list of cycles contributes its edges to all of them. -/
private lemma cycEdges_le_allCycEdges {X : Type*} {L : List (List X)} {l : List X}
    (hl : l ∈ L) : cycEdges l ≤ allCycEdges L := by
  unfold allCycEdges
  exact List.le_sum_of_mem (List.mem_map_of_mem (f := cycEdges) hl)

omit [Fintype V] in
/-- The detours and local cycles at every vertex: the global assembly. -/
theorem exists_detours {val : D → Fin 3} {τ : Fin 3 → D → D} (hF : A.Flow val) (h : A.Tours val τ)
    (h7 : ∀ v, 7 ≤ A.deg v) (h4 : ∀ v, A.deg v % 4 = 3) {det : V → Finset (Fin 3)}
    (hdet : ∀ v, det v = ∅ ∨ (det v).card = 2) :
    ∃ x z cyc, A.Detours val τ det x z ∧
      A.LocalCycles (fun q => ∃ i, A.Used val τ det x z i q) cyc ∧
      ∀ v, ((cyc v).filter fun l => l.length = 6).length ≤ (A.deg v - 3) / 4 := by
  -- the cyclic lists of transitions at the vertices
  have hW : ∀ v, ∃ w : List (D × Fin 3), CycProps A val τ v w ∧ w.length = A.deg v := by
    intro v
    obtain ⟨w, h1, h2, h3, h4', h5, h6⟩ := cycle_exists hF h v
    refine ⟨w, ⟨h1, h2, h3, h4', h5, h6⟩, ?_⟩
    have hfs : (w.map Prod.fst).toFinset = Finset.univ.filter fun d => A.at' d = v := by
      ext d
      simp [h2]
    have hc := List.toFinset_card_of_nodup h1
    rw [hfs, List.length_map] at hc
    unfold DG.deg
    exact hc.symm
  choose W hWp hWl using hW
  have hV := fun v => vertex_data h (h7 v) (h4 v) (hdet v) (hWp v) (hWl v)
  choose x z cyc hV1 hV2 hV3 hV4 hV5 using hV
  have hmem : ∀ v d, d ∈ (W v).map Prod.fst ↔ A.at' d = v := fun v => (hWp v).2.1
  have hnd : ∀ v, ((W v).map Prod.fst).Nodup := fun v => (hWp v).1
  have hcov : ∀ v d i, A.at' d = v → val d ≠ i →
      ∃ p ∈ steps (W v), p.1.2 = i ∧ s(p.1.1, p.2.1) = s(d, τ i d) :=
    fun v => (hWp v).2.2.2.2.1
  have hst : ∀ v, ∀ p ∈ steps (W v), p.1.2 ≠ p.2.2 ∧ val p.1.1 ≠ p.1.2 ∧ τ p.1.2 p.1.1 = p.2.1 :=
    fun v => (hWp v).2.2.1
  have hinj : ∀ v, ∀ p ∈ steps (W v), ∀ p' ∈ steps (W v),
      s(p.1.1, p.2.1) = s(p'.1.1, p'.2.1) → p = p' := by
    intro v p hp p' hp' he
    exact (hWp v).2.2.2.2.2 (by rw [hWl v]; have := h7 v; omega) p hp p' hp' he
  -- the global multisets: E = cycle edges, R = released, Dm = detour edges, L = local, P = pairs
  obtain ⟨E, hE⟩ : ∃ E : V → Multiset (Sym2 D), ∀ v, E v = cycEdges ((W v).map Prod.fst) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : V → Multiset (Sym2 D), ∀ v,
      R v = ∑ k ∈ det v, ({s(x v k, τ k (x v k))} : Multiset (Sym2 D)) := ⟨_, fun _ => rfl⟩
  obtain ⟨Dm, hDm⟩ : ∃ Dm : V → Multiset (Sym2 D), ∀ v,
      Dm v = ∑ k ∈ det v, ({s(z v k, x v k), s(z v k, τ k (x v k))} : Multiset (Sym2 D)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : V → Multiset (Sym2 D), ∀ v, L v = allCycEdges (cyc v) := ⟨_, fun _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : V → Multiset (Sym2 D), ∀ v,
      P v = allPairs ((W v).map Prod.fst).toFinset := ⟨_, fun _ => rfl⟩
  have hRE : ∀ v, R v ≤ E v := fun v => by rw [hR, hE]; exact hV3 v
  have hEq : ∀ v, E v + Dm v + L v = P v + R v := fun v => by
    rw [hE, hDm, hL, hP, hR]; exact hV4 v
  have hKeq : ∀ v, (E v - R v) + Dm v + L v = P v := by
    intro v
    have h3 : E v - R v + R v = E v := tsub_add_cancel_of_le (hRE v)
    have h5 : (E v - R v + Dm v + L v) + R v = P v + R v := by
      calc (E v - R v + Dm v + L v) + R v = (E v - R v + R v) + Dm v + L v := by ac_rfl
        _ = E v + Dm v + L v := by rw [h3]
        _ = P v + R v := hEq v
    exact add_right_cancel h5
  have hLP : ∀ v, L v ≤ P v := fun v => by
    rw [Multiset.le_iff_exists_add]
    exact ⟨E v - R v + Dm v, by rw [← hKeq v]; exact add_comm _ _⟩
  have hPnd : ∀ v, (P v).Nodup := fun v => by
    rw [hP]; unfold allPairs; exact Finset.nodup _
  have hcP : ∀ v q, Multiset.count q (P v) ≤ 1 := fun v q =>
    Multiset.nodup_iff_count_le_one.1 (hPnd v) q
  have hcnt : ∀ v q, Multiset.count q (E v - R v) + Multiset.count q (Dm v) +
      Multiset.count q (L v) = Multiset.count q (P v) := fun v q => by
    rw [← hKeq v]; simp only [Multiset.count_add]
  have hEnd : ∀ v, (E v).Nodup := fun v => by
    rw [hE]; exact cycEdges_nodup (hnd v) (hinj v)
  have hmemE : ∀ v q, q ∈ E v ↔ ∃ p ∈ steps (W v), s(p.1.1, p.2.1) = q := fun v q => by
    rw [hE, cycEdges_steps, Multiset.mem_coe, List.mem_map]
  have hmemR : ∀ v q, q ∈ R v ↔ ∃ k ∈ det v, q = s(x v k, τ k (x v k)) := fun v q => by
    rw [hR, Multiset.mem_sum]
    simp only [Multiset.mem_singleton]
  have hmemD : ∀ v q, q ∈ Dm v ↔
      ∃ k ∈ det v, q = s(z v k, x v k) ∨ q = s(z v k, τ k (x v k)) := fun v q => by
    rw [hDm, Multiset.mem_sum]
    simp only [pair_mem]
  have hdet_at : ∀ v k q, k ∈ det v → (q = s(z v k, x v k) ∨ q = s(z v k, τ k (x v k))) →
      ∀ a ∈ q, A.at' a = v := by
    intro v k q hk hq a ha
    rcases hq with rfl | rfl
    · rcases Sym2.mem_iff.1 ha with rfl | rfl
      · exact (hV1 v k hk).2.2.1
      · exact (hV1 v k hk).1
    · rcases Sym2.mem_iff.1 ha with rfl | rfl
      · exact (hV1 v k hk).2.2.1
      · rw [h.at_eq k _ (hV1 v k hk).2.1]; exact (hV1 v k hk).1
  have hdet_z : ∀ v k q, k ∈ det v → (q = s(z v k, x v k) ∨ q = s(z v k, τ k (x v k))) →
      z v k ∈ q := by
    rintro v k q hk (rfl | rfl) <;> exact Sym2.mem_mk_left _ _
  have hrel : ∀ v i k d, A.at' d = v → val d ≠ i → k ∈ det v →
      s(d, τ i d) = s(x v k, τ k (x v k)) → i = k ∧ (d = x v k ∨ d = τ k (x v k)) := by
    intro v i k d hd hdi hk he
    have hik : i = k := type_of_edge_eq (hinj v) (hcov v) hd (hV1 v k hk).1 hdi
      (hV1 v k hk).2.1 he
    refine ⟨hik, ?_⟩
    rw [← hik] at he ⊢
    rcases Sym2.eq_iff.1 he with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
  -- Kept transitions are edges of K = E - R
  have hKmem : ∀ v i d, A.at' d = v → A.Kept val τ det x i d → s(d, τ i d) ∈ E v - R v := by
    intro v i d hd hk
    have hdi : val d ≠ i := hk.1
    have hnot : ¬ (i ∈ det v ∧ (d = x v i ∨ d = τ i (x v i))) := by
      have := hk.2
      rw [hd] at this
      exact this
    have hq : s(d, τ i d) ∈ E v := by
      obtain ⟨p, hp, -, hpe⟩ := hcov v d i hd hdi
      exact (hmemE v _).2 ⟨p, hp, hpe⟩
    have hr : s(d, τ i d) ∉ R v := by
      intro hr
      obtain ⟨k, hk', hkq⟩ := (hmemR v _).1 hr
      obtain ⟨hik, hdx⟩ := hrel v i k d hd hdi hk' hkq
      exact hnot ⟨by rw [hik]; exact hk', by rw [hik]; exact hdx⟩
    have hc1 := Multiset.count_pos.2 hq
    have hc2 := Multiset.count_eq_zero.2 hr
    rw [← Multiset.count_pos, Multiset.count_sub]
    omega
  -- an edge of K is a kept transition
  have hKrev : ∀ v q, q ∈ E v - R v → ∃ i d, A.at' d = v ∧ val d ≠ i ∧
      A.Kept val τ det x i d ∧ q = s(d, τ i d) := by
    intro v q hq
    have hpos := Multiset.count_pos.2 hq
    rw [Multiset.count_sub] at hpos
    have hEc : Multiset.count q (E v) ≤ 1 := Multiset.nodup_iff_count_le_one.1 (hEnd v) q
    have hRc : Multiset.count q (R v) = 0 := by omega
    have hqE : q ∈ E v := Multiset.count_pos.1 (by omega)
    obtain ⟨p, hp, hpq⟩ := (hmemE v q).1 hqE
    subst hpq
    have hat : A.at' p.1.1 = v := (hmem v _).1 (List.mem_map_of_mem (fst_mem_of_steps hp))
    have hpv := hst v p hp
    have hval := hpv.2.1
    have e := hpv.2.2
    refine ⟨p.1.2, p.1.1, hat, hval, ?_, by rw [e]⟩
    unfold DG.Kept
    refine ⟨hval, ?_⟩
    rw [hat]
    rintro ⟨hin, hdx | hdx⟩
    · have hr : s(p.1.1, p.2.1) ∈ R v :=
        (hmemR v _).2 ⟨p.1.2, hin, by rw [← e, hdx]⟩
      exact Multiset.count_eq_zero.1 hRc hr
    · have hxv := (hV1 v _ hin).2.1
      have hr : s(p.1.1, p.2.1) ∈ R v :=
        (hmemR v _).2 ⟨p.1.2, hin, by rw [← e, hdx, h.invol _ _ hxv]; exact Sym2.eq_swap⟩
      exact Multiset.count_eq_zero.1 hRc hr
  -- the edges of K and Dm are used; every used edge at v lies in K or Dm
  have hKused : ∀ v q, q ∈ E v - R v → ∃ i, A.Used val τ det x z i q := by
    intro v q hq
    obtain ⟨i, d, -, -, hk, hqd⟩ := hKrev v q hq
    exact ⟨i, Or.inl ⟨d, hk, hqd⟩⟩
  have hDused : ∀ v q, q ∈ Dm v → ∃ i, A.Used val τ det x z i q := by
    intro v q hq
    obtain ⟨k, hk, hpair⟩ := (hmemD v q).1 hq
    exact ⟨k, Or.inr ⟨v, hk, hpair⟩⟩
  have hUsedKD : ∀ i q v a, A.Used val τ det x z i q → a ∈ q → A.at' a = v →
      q ∈ E v - R v ∨ q ∈ Dm v := by
    intro i q v a hU ha hav
    rcases hU with ⟨d, hk, hqd⟩ | ⟨u, hu, hq⟩
    · left
      have hdv : A.at' d = v := by
        rw [hqd] at ha
        exact (at_edge h hk.1 a ha).symm.trans hav
      rw [hqd]
      exact hKmem v i d hdv hk
    · right
      have huv : u = v := by
        have := hdet_at u i q hu hq a ha
        exact this.symm.trans hav
      rw [← huv]
      exact (hmemD u q).2 ⟨i, hu, hq⟩
  have hKD : ∀ v q, q ∈ E v - R v → q ∈ Dm v → False := fun v q h1 h2 => by
    have := hcnt v q
    have := hcP v q
    have := Multiset.count_pos.2 h1
    have := Multiset.count_pos.2 h2
    omega
  have hKL : ∀ v q, q ∈ E v - R v → q ∈ L v → False := fun v q h1 h2 => by
    have := hcnt v q
    have := hcP v q
    have := Multiset.count_pos.2 h1
    have := Multiset.count_pos.2 h2
    omega
  have hDL : ∀ v q, q ∈ Dm v → q ∈ L v → False := fun v q h1 h2 => by
    have := hcnt v q
    have := hcP v q
    have := Multiset.count_pos.2 h1
    have := Multiset.count_pos.2 h2
    omega
  -- two detours of different types at one vertex cannot share an edge
  have hcount2 : ∀ v (k1 k2 : Fin 3) q, k1 ≠ k2 → k1 ∈ det v → k2 ∈ det v →
      (q = s(z v k1, x v k1) ∨ q = s(z v k1, τ k1 (x v k1))) →
      (q = s(z v k2, x v k2) ∨ q = s(z v k2, τ k2 (x v k2))) →
      2 ≤ Multiset.count q (Dm v) := by
    intro v k1 k2 q hne hk1 hk2 hq1 hq2
    have hsub : ({k1, k2} : Finset (Fin 3)) ⊆ det v := by
      intro k hk
      rw [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset
      (f := fun k => Multiset.count q ({s(z v k, x v k), s(z v k, τ k (x v k))} :
        Multiset (Sym2 D))) hsub
    rw [Finset.sum_pair hne] at hle
    have h1 := Multiset.count_pos.2 (pair_mem.2 hq1 :
      q ∈ ({s(z v k1, x v k1), s(z v k1, τ k1 (x v k1))} : Multiset (Sym2 D)))
    have h2 := Multiset.count_pos.2 (pair_mem.2 hq2 :
      q ∈ ({s(z v k2, x v k2), s(z v k2, τ k2 (x v k2))} : Multiset (Sym2 D)))
    rw [hDm, Multiset.count_sum']
    omega
  -- the detour edges of different types are disjoint
  have hdisj : ∀ i j q, A.Used val τ det x z i q → A.Used val τ det x z j q → i = j := by
    intro i j q hi hj
    by_contra hne
    rcases hi with ⟨d, hk, hqd⟩ | ⟨u, hu, hq⟩ <;>
      rcases hj with ⟨d', hk', hqd'⟩ | ⟨u', hu', hq'⟩
    · have hm : d' ∈ s(d, τ i d) := by
        rw [← hqd, hqd']; exact Sym2.mem_mk_left _ _
      have hat' : A.at' d' = A.at' d := at_edge h hk.1 d' hm
      exact hne (type_of_edge_eq (hinj (A.at' d)) (hcov (A.at' d)) rfl hat' hk.1 hk'.1
        (hqd.symm.trans hqd'))
    · have hdq : d ∈ q := by rw [hqd]; exact Sym2.mem_mk_left _ _
      have hat_d : A.at' d = u' := hdet_at u' j q hu' hq' d hdq
      exact hKD (A.at' d) q (by rw [hqd]; exact hKmem _ i d rfl hk)
        (by rw [hat_d]; exact (hmemD u' q).2 ⟨j, hu', hq'⟩)
    · have hdq' : d' ∈ q := by rw [hqd']; exact Sym2.mem_mk_left _ _
      have hat_d' : A.at' d' = u := hdet_at u i q hu hq d' hdq'
      exact hKD (A.at' d') q (by rw [hqd']; exact hKmem _ j d' rfl hk')
        (by rw [hat_d']; exact (hmemD u q).2 ⟨i, hu, hq⟩)
    · have hz : z u i ∈ q := hdet_z u i q hu hq
      have huu : u = u' := (hdet_at u i q hu hq _ hz).symm.trans (hdet_at u' j q hu' hq' _ hz)
      rw [← huu] at hu' hq'
      have hc := hcount2 u i j q hne hu hu' hq hq'
      have := hcnt u q
      have := hcP u q
      omega
  -- a dart of a cycle at v: the local cycles
  have hLcyc : ∀ v l, l ∈ cyc v → cycEdges l ≤ L v := fun v l hl => by
    rw [hL]; exact cycEdges_le_allCycEdges hl
  have hPat : ∀ v e, e ∈ P v → ∀ a ∈ e, A.at' a = v := by
    intro v e he
    rw [hP, mem_pairs_iff] at he
    obtain ⟨a, b, ha, hb, -, rfl⟩ := he
    intro c hc
    rcases Sym2.mem_iff.1 hc with rfl | rfl
    · exact (hmem v _).1 (List.mem_toFinset.1 ha)
    · exact (hmem v _).1 (List.mem_toFinset.1 hb)
  have hat_eq : ∀ v, ∀ l ∈ cyc v, ∀ d ∈ l, A.at' d = v := by
    intro v l hl d hd
    obtain ⟨e, he, hde⟩ := exists_cycEdges_mem hd
    exact hPat v e (Multiset.mem_of_le (hLP v) (Multiset.mem_of_le (hLcyc v l hl) he)) d hde
  have hval2 : ∀ a b : D, a ≠ b → A.at' a = A.at' b → A.Valid s(a, b) := by
    intro a b hab hat
    unfold DG.Valid
    refine ⟨fun hd => hab (Sym2.mk_isDiag_iff.1 hd), ?_⟩
    intro c hc c' hc'
    rcases Sym2.mem_iff.1 hc with rfl | rfl <;> rcases Sym2.mem_iff.1 hc' with rfl | rfl <;>
      simp [hat]
  have hmemL : ∀ v q, q ∈ L v ↔
      (A.Valid q ∧ (∀ a ∈ q, A.at' a = v) ∧ ¬ ∃ i, A.Used val τ det x z i q) := by
    intro v q
    constructor
    · intro hq
      have hqP : q ∈ P v := Multiset.mem_of_le (hLP v) hq
      have hat_v := hPat v q hqP
      rw [hP, mem_pairs_iff] at hqP
      obtain ⟨a, b, -, -, hab, rfl⟩ := hqP
      have hvalid : A.Valid s(a, b) :=
        hval2 a b hab (by rw [hat_v a (Sym2.mem_mk_left a b), hat_v b (Sym2.mem_mk_right a b)])
      refine ⟨hvalid, hat_v, ?_⟩
      rintro ⟨i, hU⟩
      rcases hUsedKD i _ v a hU (Sym2.mem_mk_left a b) (hat_v a (Sym2.mem_mk_left a b)) with
        h1 | h1
      · exact hKL v _ h1 hq
      · exact hDL v _ h1 hq
    · rintro ⟨hval, hat_v, hnU⟩
      obtain ⟨a, b, rfl⟩ := sym2_mk_exists q
      have hab : a ≠ b := fun h' => hval.1 (Sym2.mk_isDiag_iff.2 h')
      have hqP : s(a, b) ∈ P v := by
        rw [hP, mem_pairs_iff]
        exact ⟨a, b, List.mem_toFinset.2 ((hmem v a).2 (hat_v a (Sym2.mem_mk_left a b))),
          List.mem_toFinset.2 ((hmem v b).2 (hat_v b (Sym2.mem_mk_right a b))), hab, rfl⟩
      have hc1 := Multiset.count_pos.2 hqP
      have hc2 := hcnt v s(a, b)
      have hc3 := hcP v s(a, b)
      have hLpos : 0 < Multiset.count s(a, b) (L v) := by
        by_contra hL0
        by_cases hK : 0 < Multiset.count s(a, b) (E v - R v)
        · obtain ⟨i, d, -, -, hk, hqd⟩ := hKrev v _ (Multiset.count_pos.1 hK)
          exact hnU ⟨i, Or.inl ⟨d, hk, hqd⟩⟩
        · have hD : 0 < Multiset.count s(a, b) (Dm v) := by omega
          obtain ⟨k, hk, hpair⟩ := (hmemD v _).1 (Multiset.count_pos.1 hD)
          exact hnU ⟨k, Or.inr ⟨v, hk, hpair⟩⟩
      exact Multiset.count_pos.1 hLpos
  refine ⟨x, z, cyc, ⟨fun v i hi => (hV1 v i hi).1, fun v i hi => (hV1 v i hi).2.1,
    fun v i hi => (hV1 v i hi).2.2.1, fun v i hi => (hV1 v i hi).2.2.2, hdisj⟩,
    ⟨hat_eq, fun v => (hV5 v).1,
      fun v => by rw [← hL v]; exact Multiset.nodup_of_le (hLP v) (hPnd v),
      fun v q => by rw [← hL v]; exact hmemL v q⟩, fun v => (hV5 v).2⟩

omit [Fintype V] [DecidableEq V] [Fintype D] in
/-- Every dart lies on two used edges. -/
theorem Detours.two_used {val : D → Fin 3} {τ : Fin 3 → D → D} (h : A.Tours val τ)
    {det : V → Finset (Fin 3)} {x z : V → Fin 3 → D} (hD : A.Detours val τ det x z) (d : D) :
    ∃ q q', q ≠ q' ∧ d ∈ q ∧ d ∈ q' ∧ A.Valid q ∧ A.Valid q' ∧
      (∃ i, A.Used val τ det x z i q) ∧ ∃ i, A.Used val τ det x z i q' := by
  have hval2 : ∀ a b : D, a ≠ b → A.at' a = A.at' b → A.Valid s(a, b) := by
    intro a b hab hat
    unfold DG.Valid
    refine ⟨fun hd => hab (Sym2.mk_isDiag_iff.1 hd), ?_⟩
    intro c hc c' hc'
    rcases Sym2.mem_iff.1 hc with rfl | rfl <;> rcases Sym2.mem_iff.1 hc' with rfl | rfl <;>
      simp [hat]
  have through : ∀ i, val d ≠ i → ∃ q, d ∈ q ∧ A.Valid q ∧ A.Used val τ det x z i q := by
    intro i hdi
    by_cases hk : A.Kept val τ det x i d
    · refine ⟨s(d, τ i d), Sym2.mem_mk_left _ _, ?_, Or.inl ⟨d, hk, rfl⟩⟩
      exact hval2 d (τ i d) (fun he => h.ne i d hdi he.symm) (h.at_eq i d hdi).symm
    · have hm : i ∈ det (A.at' d) ∧ (d = x (A.at' d) i ∨ d = τ i (x (A.at' d) i)) := by
        by_contra hc
        exact hk (show val d ≠ i ∧ _ from ⟨hdi, hc⟩)
      obtain ⟨hu, hdx⟩ := hm
      have hxa : A.at' (x (A.at' d) i) = A.at' d := hD.x_at _ i hu
      have hza : A.at' (z (A.at' d) i) = A.at' d := hD.z_at _ i hu
      have hzi : val (z (A.at' d) i) = i := hD.z_val _ i hu
      have hxv : val (x (A.at' d) i) ≠ i := hD.x_val _ i hu
      have hzne1 : z (A.at' d) i ≠ x (A.at' d) i := fun he => hxv (by rw [← he]; exact hzi)
      have hzne2 : z (A.at' d) i ≠ τ i (x (A.at' d) i) :=
        fun he => h.val_ne i _ hxv (by rw [← he]; exact hzi)
      rcases hdx with hdx | hdx
      · refine ⟨s(z (A.at' d) i, x (A.at' d) i), Sym2.mem_iff.2 (Or.inr hdx),
          hval2 _ _ hzne1 (hza.trans hxa.symm), Or.inr ⟨A.at' d, hu, Or.inl rfl⟩⟩
      · refine ⟨s(z (A.at' d) i, τ i (x (A.at' d) i)), Sym2.mem_iff.2 (Or.inr hdx),
          hval2 _ _ hzne2 (hza.trans ((h.at_eq i _ hxv).trans hxa).symm),
          Or.inr ⟨A.at' d, hu, Or.inr rfl⟩⟩
  have hex : ∀ l : Fin 3, ∃ i j : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l := by decide
  obtain ⟨i, j, hij, hi, hj⟩ := hex (val d)
  obtain ⟨q, hdq, hvq, hUq⟩ := through i hi.symm
  obtain ⟨q', hdq', hvq', hUq'⟩ := through j hj.symm
  refine ⟨q, q', ?_, hdq, hdq', hvq, hvq', ⟨i, hUq⟩, ⟨j, hUq'⟩⟩
  intro hqq
  exact hij (hD.disj i j q hUq (by rw [hqq]; exact hUq'))

end MECD.RLine
