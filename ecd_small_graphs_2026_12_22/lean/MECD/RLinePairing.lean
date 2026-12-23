module

public import MECD.RLineDefs

@[expose] public section

/-! Euler tours by transition systems: existence, and changing two transitions of one tour. -/

namespace MECD.RLine

/-! ### Parity of sets closed under involutions -/

/-- A finset closed under a fixed-point-free involution `f` has even cardinality. -/
private theorem card_even_of_invol {H : Type*} [DecidableEq H] (f : H → H)
    (hff : ∀ x, f (f x) = x) (hne : ∀ x, f x ≠ x) :
    ∀ X : Finset H, (∀ x ∈ X, f x ∈ X) → Even X.card := by
  intro X
  induction X using Finset.strongInduction with
  | H T ih =>
    intro hX
    rcases Finset.eq_empty_or_nonempty T with rfl | ⟨x, hx⟩
    · simp
    · have hfx : f x ∈ T.erase x := Finset.mem_erase.2 ⟨hne x, hX x hx⟩
      have hsub : (T.erase x).erase (f x) ⊂ T :=
        (Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset hx)
      have hclosed : ∀ y ∈ (T.erase x).erase (f x), f y ∈ (T.erase x).erase (f x) := by
        intro y hy
        simp only [Finset.mem_erase] at hy ⊢
        obtain ⟨hyfx, hyx, hyT⟩ := hy
        refine ⟨fun h => hyx ?_, fun h => hyfx ?_, hX y hyT⟩
        · have h' : f (f y) = f (f x) := by rw [h]
          rw [hff, hff] at h'
          exact h'
        · have h' : f (f y) = f x := by rw [h]
          rw [hff] at h'
          exact h'
      have hcard1 := Finset.card_erase_of_mem hx
      have hcard2 := Finset.card_erase_of_mem hfx
      have hpos1 := Finset.card_pos.2 ⟨x, hx⟩
      have hpos2 := Finset.card_pos.2 ⟨f x, hfx⟩
      have := Nat.even_iff.1 (ih _ hsub hclosed)
      rw [Nat.even_iff]
      omega

/-- If `X` is closed under `s`, and under `τ` outside the `τ`-closed set `Y`, then the points of
`Y` in `X` are an even number. -/
private theorem even_card_filter_mem {H : Type*} [DecidableEq H] (s τ : H → H)
    (hs : ∀ h, s (s h) = h) (hs' : ∀ h, s h ≠ h) (hτ : ∀ h, τ (τ h) = h)
    (hτ' : ∀ h, τ h ≠ h) (X Y : Finset H) (hX : ∀ h, h ∈ X ↔ s h ∈ X)
    (hY : ∀ h, h ∈ Y ↔ τ h ∈ Y) (hXτ : ∀ h, h ∉ Y → (h ∈ X ↔ τ h ∈ X)) :
    Even (Y.filter (· ∈ X)).card := by
  have h1 : Even X.card := card_even_of_invol s hs hs' X fun x hx => (hX x).1 hx
  have h2 : Even (X.filter fun g => g ∉ Y).card := by
    refine card_even_of_invol τ hτ hτ' _ fun x hx => ?_
    obtain ⟨hxX, hxY⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨(hXτ x hxY).1 hxX, fun hτY => hxY ((hY x).2 hτY)⟩
  have h3 := Finset.card_filter_add_card_filter_not (s := X) (fun g => g ∈ Y)
  have h4 : Y.filter (· ∈ X) = X.filter (· ∈ Y) := by
    ext g
    simp only [Finset.mem_filter]
    exact and_comm
  rw [h4]
  rw [← h3] at h1
  exact (Nat.even_add.1 h1).2 h2

/-- The points of `{a, τ a, c, τ c}` lying in `X`, counted. -/
private theorem card_filter_four {H : Type*} [DecidableEq H] (X : Finset H) {a b c d : H}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (({a, b, c, d} : Finset H).filter (· ∈ X)).card =
      (if a ∈ X then 1 else 0) + (if b ∈ X then 1 else 0) + (if c ∈ X then 1 else 0) +
        (if d ∈ X then 1 else 0) := by
  rw [Finset.card_filter, Finset.sum_insert (by simp [hab, hac, had] : a ∉ ({b, c, d} : Finset H)),
    Finset.sum_insert (by simp [hbc, hbd] : b ∉ ({c, d} : Finset H)),
    Finset.sum_insert (by simp [hcd] : c ∉ ({d} : Finset H)), Finset.sum_singleton]
  ac_rfl

/-- The set `{a, τ a, c, τ c}` is closed under `τ`. -/
private theorem four_closed {H : Type*} [DecidableEq H] (τ : H → H) (hτ : ∀ h, τ (τ h) = h)
    (a c : H) : ∀ g : H, g ∈ ({a, τ a, c, τ c} : Finset H) ↔
      τ g ∈ ({a, τ a, c, τ c} : Finset H) := by
  have fwd : ∀ g : H, g ∈ ({a, τ a, c, τ c} : Finset H) → τ g ∈ ({a, τ a, c, τ c} : Finset H) := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    rcases hg with rfl | rfl | rfl | rfl <;> simp [hτ]
  intro g
  refine ⟨fwd g, fun hg => ?_⟩
  have := fwd (τ g) hg
  rwa [hτ] at this

/-- Two of the points of `{x, y}`, for an involution's pairs in a set, have an even count. -/
private theorem iff_of_even_two {H : Type*} [DecidableEq H] (X : Finset H) (x y : H)
    (h : Even ((if x ∈ X then 1 else 0) + (if y ∈ X then 1 else 0) : ℕ)) : x ∈ X ↔ y ∈ X := by
  by_cases hx : x ∈ X <;> by_cases hy : y ∈ X <;> simp_all

/-- Two points `a`, `b` separated by both `S1` and `S2` give an odd count in `S1 ∩ S2`. -/
private theorem not_even_four {H : Type*} [DecidableEq H] (a b : H) (S1 S2 : Finset H)
    (h1 : ¬(a ∈ S1 ↔ b ∈ S1)) (h2 : ¬(a ∈ S2 ↔ b ∈ S2)) :
    ¬ Even ((if a ∈ S1 ∧ a ∈ S2 then 1 else 0) + (if b ∈ S1 ∧ b ∈ S2 then 1 else 0)
      + (if a ∈ S1 ∧ b ∈ S2 then 1 else 0) + (if b ∈ S1 ∧ a ∈ S2 then 1 else 0) : ℕ) := by
  by_cases p1 : a ∈ S1 <;> by_cases q1 : b ∈ S1 <;> by_cases p2 : a ∈ S2 <;>
    by_cases q2 : b ∈ S2 <;> simp_all

/-! ### The transposition `switch` -/

/-- The involution `τ` with the pairs `{a, τ a}`, `{c, τ c}` replaced by `{a, c}`, `{τ a, τ c}`. -/
def switch {H : Type*} [DecidableEq H] (τ : H → H) (a c : H) (h : H) : H :=
  if h = a then c else if h = c then a else if h = τ a then τ c else if h = τ c then τ a else τ h

/-- `switch τ a c` exchanges `a` with `c`. -/
theorem switch_left {H : Type*} [DecidableEq H] (τ : H → H) (a c : H) :
    switch τ a c a = c := by
  simp [switch]

/-- `switch τ a c` exchanges `c` with `a`. -/
theorem switch_right {H : Type*} [DecidableEq H] (τ : H → H) (a c : H) (hca : c ≠ a) :
    switch τ a c c = a := by
  simp [switch, hca]

/-- Outside the four points `a`, `τ a`, `c`, `τ c`, the transposition agrees with `τ`. -/
theorem switch_eq_of_ne {H : Type*} [DecidableEq H] (τ : H → H) (a c h : H) (h1 : h ≠ a)
    (h2 : h ≠ c) (h3 : h ≠ τ a) (h4 : h ≠ τ c) : switch τ a c h = τ h := by
  simp [switch, h1, h2, h3, h4]

/-- `switch τ a c` sends `τ a` to `τ c`. -/
theorem switch_tau_left {H : Type*} [DecidableEq H] (τ : H → H) (a c : H) (hτa : τ a ≠ a)
    (hca' : c ≠ τ a) : switch τ a c (τ a) = τ c := by
  simp [switch, hτa, Ne.symm hca']

/-- `switch τ a c` sends `τ c` to `τ a`. -/
theorem switch_tau_right {H : Type*} [DecidableEq H] (τ : H → H) (a c : H)
    (hτ : ∀ h, τ (τ h) = h) (hτ' : ∀ h, τ h ≠ h) (hca : c ≠ a) (hca' : c ≠ τ a) :
    switch τ a c (τ c) = τ a := by
  have h1 : τ c ≠ a := fun e => hca' (by have := congrArg τ e; rwa [hτ] at this)
  have h2 : τ c ≠ c := hτ' c
  have h3 : τ c ≠ τ a := fun e => hca (by have := congrArg τ e; rwa [hτ, hτ] at this)
  simp [switch, h1, h2, h3]

/-- `switch τ a c` is an involution when `τ` is a fixed-point-free involution. -/
theorem switch_invol {H : Type*} [DecidableEq H] (τ : H → H) (a c : H)
    (hτ : ∀ h, τ (τ h) = h) (hτ' : ∀ h, τ h ≠ h) (hca : c ≠ a) (hca' : c ≠ τ a) :
    ∀ h, switch τ a c (switch τ a c h) = h := by
  intro h
  by_cases h1 : h = a
  · rw [h1, switch_left, switch_right τ a c hca]
  by_cases h2 : h = c
  · rw [h2, switch_right τ a c hca, switch_left]
  by_cases h3 : h = τ a
  · rw [h3, switch_tau_left τ a c (hτ' a) hca', switch_tau_right τ a c hτ hτ' hca hca']
  by_cases h4 : h = τ c
  · rw [h4, switch_tau_right τ a c hτ hτ' hca hca', switch_tau_left τ a c (hτ' a) hca']
  rw [switch_eq_of_ne τ a c h h1 h2 h3 h4]
  have e1 : τ h ≠ a := fun e => h3 (by rw [← e, hτ])
  have e2 : τ h ≠ c := fun e => h4 (by rw [← e, hτ])
  have e3 : τ h ≠ τ a := fun e => h1 (by have := congrArg τ e; rwa [hτ, hτ] at this)
  have e4 : τ h ≠ τ c := fun e => h2 (by have := congrArg τ e; rwa [hτ, hτ] at this)
  rw [switch_eq_of_ne τ a c (τ h) e1 e2 e3 e4, hτ]

/-- `switch τ a c` has no fixed point when `τ` is a fixed-point-free involution. -/
theorem switch_ne_self {H : Type*} [DecidableEq H] (τ : H → H) (a c : H)
    (hτ : ∀ h, τ (τ h) = h) (hτ' : ∀ h, τ h ≠ h) (hca : c ≠ a) (hca' : c ≠ τ a) :
    ∀ h, switch τ a c h ≠ h := by
  intro h
  by_cases h1 : h = a
  · rw [h1, switch_left]
    exact hca
  by_cases h2 : h = c
  · rw [h2, switch_right τ a c hca]
    exact fun e => hca e.symm
  by_cases h3 : h = τ a
  · rw [h3, switch_tau_left τ a c (hτ' a) hca']
    exact fun e => hca (by have := congrArg τ e; rwa [hτ, hτ] at this)
  by_cases h4 : h = τ c
  · rw [h4, switch_tau_right τ a c hτ hτ' hca hca']
    exact fun e => hca (by have := congrArg τ e; rw [hτ, hτ] at this; exact this.symm)
  rw [switch_eq_of_ne τ a c h h1 h2 h3 h4]
  exact hτ' h

/-- `switch τ a c` preserves every map `π` with `π (τ h) = π h` and `π a = π c`. -/
theorem switch_comp_pres {H P : Type*} [DecidableEq H] (π : H → P) (τ : H → H) (a c : H)
    (hτπ : ∀ h, π (τ h) = π h) (hac : π a = π c) : ∀ h, π (switch τ a c h) = π h := by
  intro h
  unfold switch
  split_ifs with h1 h2 h3 h4
  · rw [h1]
    exact hac.symm
  · rw [h2]
    exact hac
  · rw [h3, hτπ, hτπ]
    exact hac.symm
  · rw [h4, hτπ, hτπ]
    exact hac
  · exact hτπ h

/-- If a set `S` closed under `s` is closed under `switch τ x y` but not under `τ`, then `x`
and `y` lie alike in `S`, so do `τ x` and `τ y`, and `x` is separated from `τ x`. -/
private theorem switch_pattern {H : Type*} [DecidableEq H] (τ : H → H)
    (hτ : ∀ h, τ (τ h) = h) (hτ' : ∀ h, τ h ≠ h) {x y : H} (hyx : y ≠ x) (hyτ : y ≠ τ x)
    (S : Finset H) (hS : ∀ h, h ∈ S ↔ switch τ x y h ∈ S)
    (hfail : ¬ ∀ h, h ∈ S ↔ τ h ∈ S) :
    (x ∈ S ↔ y ∈ S) ∧ (τ x ∈ S ↔ τ y ∈ S) ∧ ¬ (x ∈ S ↔ τ x ∈ S) := by
  have hxS : x ∈ S ↔ y ∈ S := by
    have := hS x
    rwa [switch_left] at this
  have hτxS : τ x ∈ S ↔ τ y ∈ S := by
    have := hS (τ x)
    rwa [switch_tau_left τ x y (hτ' x) hyτ] at this
  have hnot : ¬ (x ∈ S ↔ τ x ∈ S) := by
    intro hc
    apply hfail
    intro g
    by_cases hg : g = x ∨ g = τ x ∨ g = y ∨ g = τ y
    · rcases hg with rfl | rfl | rfl | rfl
      · exact hc
      · rw [hτ]
        exact hc.symm
      · tauto
      · rw [hτ]
        tauto
    · simp only [not_or] at hg
      obtain ⟨g1, g2, g3, g4⟩ := hg
      have := hS g
      rwa [switch_eq_of_ne τ x y g g1 g3 g2 g4] at this
  exact ⟨hxS, hτxS, hnot⟩

/-- Two pairs `{a, τ a}`, `{c, τ c}` can be replaced in at least one of the two possible ways so
that no new closed sets arise (reversing a part of the tour). -/
theorem switch_or_switch {H : Type*} [Fintype H] [DecidableEq H] (s τ : H → H)
    (hs : ∀ h, s (s h) = h) (hs' : ∀ h, s h ≠ h) (hτ : ∀ h, τ (τ h) = h) (hτ' : ∀ h, τ h ≠ h)
    {a c : H} (hac : c ≠ a) (hac' : c ≠ τ a) :
    (∀ S : Finset H, (∀ h, h ∈ S ↔ s h ∈ S) → (∀ h, h ∈ S ↔ switch τ a c h ∈ S) →
      ∀ h, h ∈ S ↔ τ h ∈ S) ∨
    ∀ S : Finset H, (∀ h, h ∈ S ↔ s h ∈ S) → (∀ h, h ∈ S ↔ switch τ a (τ c) h ∈ S) →
      ∀ h, h ∈ S ↔ τ h ∈ S := by
  by_contra hcon
  have hA : ¬ ∀ S : Finset H, (∀ h, h ∈ S ↔ s h ∈ S) → (∀ h, h ∈ S ↔ switch τ a c h ∈ S) →
      ∀ h, h ∈ S ↔ τ h ∈ S := fun h => hcon (Or.inl h)
  have hB : ¬ ∀ S : Finset H, (∀ h, h ∈ S ↔ s h ∈ S) →
      (∀ h, h ∈ S ↔ switch τ a (τ c) h ∈ S) → ∀ h, h ∈ S ↔ τ h ∈ S :=
    fun h => hcon (Or.inr h)
  obtain ⟨S1, hS1s, hS1σ, hS1f⟩ : ∃ S : Finset H, (∀ h, h ∈ S ↔ s h ∈ S) ∧
      (∀ h, h ∈ S ↔ switch τ a c h ∈ S) ∧ ¬ ∀ h, h ∈ S ↔ τ h ∈ S := by
    by_contra hne
    apply hA
    intro S h1 h2
    by_contra hc
    exact hne ⟨S, h1, h2, hc⟩
  obtain ⟨S2, hS2s, hS2σ, hS2f⟩ : ∃ S : Finset H, (∀ h, h ∈ S ↔ s h ∈ S) ∧
      (∀ h, h ∈ S ↔ switch τ a (τ c) h ∈ S) ∧ ¬ ∀ h, h ∈ S ↔ τ h ∈ S := by
    by_contra hne
    apply hB
    intro S h1 h2
    by_contra hc
    exact hne ⟨S, h1, h2, hc⟩
  have hτc_a : τ c ≠ a := fun e => hac' (by have := congrArg τ e; rwa [hτ] at this)
  have hτc_τa : τ c ≠ τ a := fun e => hac (by have := congrArg τ e; rwa [hτ, hτ] at this)
  obtain ⟨p1, q1, n1⟩ := switch_pattern τ hτ hτ' hac hac' S1 hS1σ hS1f
  obtain ⟨p2, q2, n2⟩ := switch_pattern τ hτ hτ' hτc_a hτc_τa S2 hS2σ hS2f
  rw [hτ] at q2
  have hX : ∀ g, g ∈ S1 ∩ S2 ↔ s g ∈ S1 ∩ S2 := fun g => by
    simp only [Finset.mem_inter]
    exact and_congr (hS1s g) (hS2s g)
  have hXτ : ∀ g, g ∉ ({a, τ a, c, τ c} : Finset H) → (g ∈ S1 ∩ S2 ↔ τ g ∈ S1 ∩ S2) := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hg
    obtain ⟨g1, g2, g3, g4⟩ := hg
    have e1 : switch τ a c g = τ g := switch_eq_of_ne τ a c g g1 g3 g2 g4
    have e2 : switch τ a (τ c) g = τ g :=
      switch_eq_of_ne τ a (τ c) g g1 g4 g2 (by rw [hτ]; exact g3)
    have k1 := hS1σ g
    have k2 := hS2σ g
    rw [e1] at k1
    rw [e2] at k2
    simp only [Finset.mem_inter]
    exact and_congr k1 k2
  have hpar := even_card_filter_mem s τ hs hs' hτ hτ' (S1 ∩ S2) _ hX (four_closed τ hτ a c) hXτ
  rw [card_filter_four (S1 ∩ S2) (hτ' a).symm hac.symm hτc_a.symm hac'.symm hτc_τa.symm
    (hτ' c).symm] at hpar
  simp only [Finset.mem_inter, p1.symm, q1.symm, q2.symm, p2.symm] at hpar
  exact not_even_four a (τ a) S1 S2 n1 n2 hpar

/-! ### Fixed-point-free involutions preserving a map -/

/-- Fixed-point-free involutions of `H` on a finset of even cardinality. -/
private theorem exists_fpf_invol_on {H : Type*} [DecidableEq H] (F : Finset H)
    (hF : Even F.card) :
    ∃ f : H → H, (∀ h ∈ F, f h ∈ F) ∧ (∀ h ∈ F, f h ≠ h) ∧ (∀ h ∈ F, f (f h) = h) := by
  obtain ⟨n, hn⟩ := hF
  induction n generalizing F with
  | zero =>
    have hF0 : F = ∅ := Finset.card_eq_zero.1 (by omega)
    subst hF0
    exact ⟨id, fun h hh => by simp at hh, fun h hh => by simp at hh, fun h hh => by simp at hh⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ : F.Nonempty := Finset.card_pos.1 (by omega)
    have hcard1 : (F.erase x).card = n + 1 + n := by
      rw [Finset.card_erase_of_mem hx]
      omega
    obtain ⟨y, hy⟩ : (F.erase x).Nonempty := Finset.card_pos.1 (by omega)
    have hyx : y ≠ x := (Finset.mem_erase.1 hy).1
    have hyF : y ∈ F := (Finset.mem_erase.1 hy).2
    have hcard2 : ((F.erase x).erase y).card = n + n := by
      rw [Finset.card_erase_of_mem hy, hcard1]
      omega
    obtain ⟨g, hg1, hg2, hg3⟩ := ih ((F.erase x).erase y) hcard2
    have hG : ∀ z, z ∈ (F.erase x).erase y ↔ z ≠ y ∧ z ≠ x ∧ z ∈ F := by
      intro z
      simp only [Finset.mem_erase]
    have hG' : ∀ h ∈ (F.erase x).erase y,
        g h ∈ F ∧ g h ≠ x ∧ g h ≠ y ∧ g h ≠ h ∧ g (g h) = h := by
      intro h hh
      have h1 := (hG (g h)).1 (hg1 h hh)
      exact ⟨h1.2.2, h1.2.1, h1.1, hg2 h hh, hg3 h hh⟩
    obtain ⟨f, hfx, hfy, hfg⟩ : ∃ f : H → H, f x = y ∧ f y = x ∧
        ∀ h, h ≠ x → h ≠ y → f h = g h :=
      ⟨fun h => if h = x then y else if h = y then x else g h, by simp,
        by simp [hyx], fun h h1 h2 => by simp [h1, h2]⟩
    refine ⟨f, ?_, ?_, ?_⟩
    · intro h hh
      by_cases e1 : h = x
      · rw [e1, hfx]
        exact hyF
      by_cases e2 : h = y
      · rw [e2, hfy]
        exact hx
      rw [hfg h e1 e2]
      exact (hG' h ((hG h).2 ⟨e2, e1, hh⟩)).1
    · intro h hh
      by_cases e1 : h = x
      · rw [e1, hfx]
        exact hyx
      by_cases e2 : h = y
      · rw [e2, hfy]
        exact fun e => hyx e.symm
      rw [hfg h e1 e2]
      exact (hG' h ((hG h).2 ⟨e2, e1, hh⟩)).2.2.2.1
    · intro h hh
      by_cases e1 : h = x
      · rw [e1, hfx, hfy]
      by_cases e2 : h = y
      · rw [e2, hfy, hfx]
      have hm := hG' h ((hG h).2 ⟨e2, e1, hh⟩)
      rw [hfg h e1 e2, hfg (g h) hm.2.1 hm.2.2.1, hm.2.2.2.2]

/-- The sets of points closed under `s` and under `τ`. -/
private def ClosedSets {H : Type*} [Fintype H] [DecidableEq H] (s τ : H → H) :
    Finset (Finset H) :=
  Finset.univ.filter fun S => (∀ h, h ∈ S ↔ s h ∈ S) ∧ (∀ h, h ∈ S ↔ τ h ∈ S)

/-- The fixed-point-free involutions of `H` preserving `π`. -/
private def Pairings {H P : Type*} [Fintype H] [DecidableEq H] [DecidableEq P] (π : H → P) :
    Finset (H → H) :=
  Finset.univ.filter fun τ => (∀ h, π (τ h) = π h) ∧ (∀ h, τ h ≠ h) ∧ (∀ h, τ (τ h) = h)

/-- A fixed-point-free involution preserving a map whose fibres have even order. -/
private theorem exists_pairing {H P : Type*} [Fintype H] [DecidableEq H] [DecidableEq P]
    (π : H → P) (heven : ∀ p, Even (Finset.univ.filter fun h => π h = p).card) :
    ∃ τ : H → H, (∀ h, π (τ h) = π h) ∧ (∀ h, τ h ≠ h) ∧ (∀ h, τ (τ h) = h) := by
  choose f hf using fun p => exists_fpf_invol_on (Finset.univ.filter fun h => π h = p) (heven p)
  have hmem : ∀ h, h ∈ Finset.univ.filter (fun g => π g = π h) := fun h => by simp
  refine ⟨fun h => f (π h) h, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact (Finset.mem_filter.1 ((hf (π h)).1 h (hmem h))).2
  · exact (hf (π h)).2.1 h (hmem h)
  · have hp : π (f (π h) h) = π h := (Finset.mem_filter.1 ((hf (π h)).1 h (hmem h))).2
    show f (π (f (π h) h)) (f (π h) h) = h
    rw [hp]
    exact (hf (π h)).2.2 h (hmem h)

/-- Changing the pairing `τ` by `switch τ h h'`, where `h` lies in a closed set `S` and `h'` does
not, keeps every set closed under `s` and the new pairing closed under `τ`. -/
private theorem closed_of_switch {H : Type*} [Fintype H] [DecidableEq H] (s τ : H → H)
    (hs : ∀ h, s (s h) = h) (hs' : ∀ h, s h ≠ h) (hτ : ∀ h, τ (τ h) = h)
    (hτ' : ∀ h, τ h ≠ h) {h h' : H} (hne : h' ≠ h) (hne' : h' ≠ τ h) (S X : Finset H)
    (hSs : ∀ g, g ∈ S ↔ s g ∈ S) (hSτ : ∀ g, g ∈ S ↔ τ g ∈ S) (hhS : h ∈ S) (hh'S : h' ∉ S)
    (hXs : ∀ g, g ∈ X ↔ s g ∈ X) (hXσ : ∀ g, g ∈ X ↔ switch τ h h' g ∈ X) :
    ∀ g, g ∈ X ↔ τ g ∈ X := by
  have hτhS : τ h ∈ S := (hSτ h).1 hhS
  have hτh'S : τ h' ∉ S := fun e => hh'S ((hSτ h').2 e)
  have hY := four_closed τ hτ h h'
  have hXS : ∀ g, g ∈ X ∩ S ↔ s g ∈ X ∩ S := fun g => by
    simp only [Finset.mem_inter]
    exact and_congr (hXs g) (hSs g)
  have hσ : ∀ g, g ∉ ({h, τ h, h', τ h'} : Finset H) → switch τ h h' g = τ g := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hg
    exact switch_eq_of_ne τ h h' g hg.1 hg.2.2.1 hg.2.1 hg.2.2.2
  have hXτ : ∀ g, g ∉ ({h, τ h, h', τ h'} : Finset H) → (g ∈ X ∩ S ↔ τ g ∈ X ∩ S) := by
    intro g hg
    have k1 := hXσ g
    rw [hσ g hg] at k1
    simp only [Finset.mem_inter]
    exact and_congr k1 (hSτ g)
  have hpar := even_card_filter_mem s τ hs hs' hτ hτ' (X ∩ S) _ hXS hY hXτ
  rw [card_filter_four (X ∩ S) (hτ' h).symm hne.symm (fun e => hne' (by rw [e, hτ]))
    hne'.symm (fun e => hne (by have := congrArg τ e; rw [hτ, hτ] at this; exact this.symm))
    (hτ' h').symm] at hpar
  simp only [Finset.mem_inter, hhS, hτhS, hh'S, hτh'S, and_true, and_false, ↓reduceIte,
    add_zero] at hpar
  have hiff : h ∈ X ↔ τ h ∈ X := iff_of_even_two X h (τ h) hpar
  have h1 : h' ∈ X ↔ h ∈ X := by
    have := hXσ h'
    rwa [switch_right τ h h' hne] at this
  have h2 : τ h' ∈ X ↔ τ h ∈ X := by
    have := hXσ (τ h')
    rwa [switch_tau_right τ h h' hτ hτ' hne hne'] at this
  intro g
  by_cases hg : g ∈ ({h, τ h, h', τ h'} : Finset H)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hiff
    · rw [hτ]
      exact hiff.symm
    · exact h1.trans (hiff.trans h2.symm)
    · rw [hτ]
      exact h2.trans (hiff.symm.trans h1.symm)
  · have := hXσ g
    rw [hσ g hg] at this
    exact this

/-- Let `s` be a fixed-point-free involution of `H` and `π` a map with fibres of even order.
There is a fixed-point-free involution `τ` preserving `π` such that a set closed under `s` and `τ`
is a union of fibres of `π`. -/
theorem exists_euler_pairing {H P : Type*} [Fintype H] [DecidableEq H] [DecidableEq P] (s : H → H)
    (hs : ∀ h, s (s h) = h) (hs' : ∀ h, s h ≠ h) (π : H → P)
    (heven : ∀ p, Even (Finset.univ.filter fun h => π h = p).card) :
    ∃ τ : H → H, (∀ h, π (τ h) = π h) ∧ (∀ h, τ h ≠ h) ∧ (∀ h, τ (τ h) = h) ∧
      ∀ S : Finset H, (∀ h, h ∈ S ↔ s h ∈ S) → (∀ h, h ∈ S ↔ τ h ∈ S) →
        ∀ h h', π h = π h' → (h ∈ S ↔ h' ∈ S) := by
  obtain ⟨τ0, h0π, h0ne, h0inv⟩ := exists_pairing π heven
  have hTne : (Pairings π).Nonempty :=
    ⟨τ0, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0π, h0ne, h0inv⟩⟩
  obtain ⟨τ, hτT, hτmin⟩ :=
    Finset.exists_min_image (Pairings π) (fun τ => (ClosedSets s τ).card) hTne
  obtain ⟨hπ, hfpf, hinv⟩ := (Finset.mem_filter.1 hτT).2
  have key : ∀ S : Finset H, (∀ h, h ∈ S ↔ s h ∈ S) → (∀ h, h ∈ S ↔ τ h ∈ S) →
      ∀ h h', π h = π h' → h ∈ S → h' ∈ S := by
    intro S hSs hSτ h h' hπhh' hh
    by_contra hh'S
    have hne1 : h' ≠ h := fun e => hh'S (by rw [e]; exact hh)
    have hne2 : h' ≠ τ h := fun e => hh'S (by rw [e]; exact (hSτ h).1 hh)
    have hσT : switch τ h h' ∈ Pairings π := Finset.mem_filter.2 ⟨Finset.mem_univ _,
      switch_comp_pres π τ h h' hπ hπhh', switch_ne_self τ h h' hinv hfpf hne1 hne2,
      switch_invol τ h h' hinv hfpf hne1 hne2⟩
    have hsub : ClosedSets s (switch τ h h') ⊆ ClosedSets s τ := by
      intro X hX
      obtain ⟨hXs, hXσ⟩ := (Finset.mem_filter.1 hX).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hXs,
        closed_of_switch s τ hs hs' hinv hfpf hne1 hne2 S X hSs hSτ hh hh'S hXs hXσ⟩
    have hSmem : S ∈ ClosedSets s τ := Finset.mem_filter.2 ⟨Finset.mem_univ _, hSs, hSτ⟩
    have hSnot : S ∉ ClosedSets s (switch τ h h') := fun hm => by
      have hiff := (Finset.mem_filter.1 hm).2.2 h
      rw [switch_left] at hiff
      exact hh'S (hiff.1 hh)
    have hlt : (ClosedSets s (switch τ h h')).card < (ClosedSets s τ).card :=
      Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ⟨S, hSmem, hSnot⟩)
    have hle : (ClosedSets s τ).card ≤ (ClosedSets s (switch τ h h')).card := hτmin _ hσT
    omega
  exact ⟨τ, hπ, hfpf, hinv, fun S hSs hSτ h h' hπhh' =>
    ⟨key S hSs hSτ h h' hπhh', key S hSs hSτ h' h hπhh'.symm⟩⟩

end MECD.RLine
