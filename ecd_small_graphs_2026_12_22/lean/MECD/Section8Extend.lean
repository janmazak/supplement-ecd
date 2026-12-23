module

public import MECD.Section8Replace
public import MECD.ColoringCharacterization

@[expose] public section

/-! Extension of an ecd of `H` to the replaced graph (paper `thm:index-transfer`). -/

namespace MECD.Section8

open Graph

variable {α β W F : Type*} {H : Graph α β}

/-- Bit identity: exclusive or with a fixed bit is injective. -/
theorem xor_right_inj_bool (a b c : Bool) : Bool.xor a c = Bool.xor b c ↔ a = b := by
  cases a <;> cases b <;> cases c <;> decide

/-- Bit identity: `a` xor (`a` xor `t`) is `t`. -/
theorem xor_cancel_bool (a t : Bool) : Bool.xor a (Bool.xor a t) = t := by
  cases a <;> cases t <;> decide

/-- Bit identity: if `a ≠ b` then `a` xor (`b` xor `!m`) is `m`. -/
theorem xor_pair_bool (a b m : Bool) (h : a ≠ b) : Bool.xor a (Bool.xor b (!m)) = m := by
  revert h
  cases a <;> cases b <;> cases m <;> decide

/-- A Boolean differs from its negation. -/
theorem bool_ne_not (m : Bool) : m ≠ !m := by
  cases m <;> decide

/-- An injection of `range m` into a finset of size at least `m`. -/
theorem exists_inj_range (A : Finset ℕ) {m : ℕ} (hm : m ≤ A.card) :
    ∃ g : ℕ → ℕ, (∀ i < m, g i ∈ A) ∧ ∀ i < m, ∀ j < m, g i = g j → i = j := by
  obtain ⟨e⟩ : Nonempty (Fin m ↪ A) := Function.Embedding.nonempty_of_card_le (by simpa using hm)
  refine ⟨fun i => if h : i < m then (e ⟨i, h⟩ : ℕ) else 0, fun i hi => ?_, fun i hi j hj hij => ?_⟩
  · simp only [hi, reduceDIte]
    exact (e ⟨i, hi⟩).2
  · simp only [hi, hj, reduceDIte] at hij
    exact congrArg Fin.val (e.injective (Subtype.ext hij))

/-- Colours for the classes of a gadget: the path keeps the colour `c₀` of the marked edge, the
cycles through the root get colours outside the set `U` used at the vertex, and all are distinct. -/
theorem exists_palette_map {k r q : ℕ} (hr : r ≤ k) (hq : k + 1 ≤ q) (U : Finset ℕ)
    (hU : U.card ≤ r) (hUq : ∀ c ∈ U, c < q) {c₀ : ℕ} (hc : c₀ ∈ U) :
    ∃ σ : ℕ → ℕ, σ 0 = c₀ ∧ (∀ i < k + 1, σ i < q) ∧
      (∀ i < k + 1, ∀ j < k + 1, σ i = σ j → i = j) ∧
      ∀ i, 1 ≤ i → i ≤ k - r → σ i ∉ U := by
  have hAcard : k - r ≤ (Finset.range q \ U).card := by
    have := Finset.le_card_sdiff U (Finset.range q)
    rw [Finset.card_range] at this
    omega
  obtain ⟨g1, hg1A, hg1inj⟩ := exists_inj_range (Finset.range q \ U) hAcard
  have hg1U : ∀ i < k - r, g1 i ∉ U := fun i hi => (Finset.mem_sdiff.mp (hg1A i hi)).2
  have hg1q : ∀ i < k - r, g1 i < q := fun i hi =>
    Finset.mem_range.mp (Finset.mem_sdiff.mp (hg1A i hi)).1
  have hg1c : ∀ i < k - r, g1 i ≠ c₀ := fun i hi h => hg1U i hi (by rw [h]; exact hc)
  have hScard : (insert c₀ ((Finset.range (k - r)).image g1)).card ≤ k - r + 1 := by
    refine (Finset.card_insert_le _ _).trans ?_
    have := Finset.card_image_le (s := Finset.range (k - r)) (f := g1)
    rw [Finset.card_range] at this
    omega
  have hBcard : r ≤ (Finset.range q \ insert c₀ ((Finset.range (k - r)).image g1)).card := by
    have := Finset.le_card_sdiff (insert c₀ ((Finset.range (k - r)).image g1)) (Finset.range q)
    rw [Finset.card_range] at this
    omega
  obtain ⟨g2, hg2B, hg2inj⟩ := exists_inj_range _ hBcard
  have hg2q : ∀ i < r, g2 i < q := fun i hi =>
    Finset.mem_range.mp (Finset.mem_sdiff.mp (hg2B i hi)).1
  have hg2S : ∀ i < r, g2 i ≠ c₀ ∧ ∀ j < k - r, g1 j ≠ g2 i := by
    intro i hi
    have hn := (Finset.mem_sdiff.mp (hg2B i hi)).2
    refine ⟨fun h => hn (Finset.mem_insert.mpr (Or.inl h)), fun j hj h => hn ?_⟩
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, h⟩))
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → ℕ, ∀ i, σ i =
      if i = 0 then c₀ else if i ≤ k - r then g1 (i - 1) else g2 (i - (k - r) - 1) :=
    ⟨_, fun i => rfl⟩
  have hσ0 : σ 0 = c₀ := by simp [hσ]
  have hσ1 : ∀ i, 1 ≤ i → i ≤ k - r → σ i = g1 (i - 1) := fun i h1 h2 => by
    rw [hσ]
    simp [h2, show i ≠ 0 by omega]
  have hσ2 : ∀ i, k - r < i → σ i = g2 (i - (k - r) - 1) := fun i h => by
    rw [hσ]
    simp [show i ≠ 0 by omega, show ¬ (i ≤ k - r) by omega]
  refine ⟨σ, hσ0, ?_, ?_, ?_⟩
  · intro i hi
    rcases (show i = 0 ∨ (1 ≤ i ∧ i ≤ k - r) ∨ k - r < i by omega) with h0 | ⟨h1, h2⟩ | h2
    · rw [h0, hσ0]
      exact hUq c₀ hc
    · rw [hσ1 i h1 h2]
      exact hg1q (i - 1) (by omega)
    · rw [hσ2 i h2]
      exact hg2q (i - (k - r) - 1) (by omega)
  · intro i hi j hj hij
    rcases (show i = 0 ∨ (1 ≤ i ∧ i ≤ k - r) ∨ k - r < i by omega) with hi0 | ⟨hi1, hi2⟩ | hi2 <;>
      rcases (show j = 0 ∨ (1 ≤ j ∧ j ≤ k - r) ∨ k - r < j by omega) with
        hj0 | ⟨hj1, hj2⟩ | hj2
    · omega
    · rw [hi0, hσ0, hσ1 j hj1 hj2] at hij
      exact absurd hij.symm (hg1c (j - 1) (by omega))
    · rw [hi0, hσ0, hσ2 j hj2] at hij
      exact absurd hij.symm (hg2S (j - (k - r) - 1) (by omega)).1
    · rw [hj0, hσ0, hσ1 i hi1 hi2] at hij
      exact absurd hij (hg1c (i - 1) (by omega))
    · rw [hσ1 i hi1 hi2, hσ1 j hj1 hj2] at hij
      have := hg1inj (i - 1) (by omega) (j - 1) (by omega) hij
      omega
    · rw [hσ1 i hi1 hi2, hσ2 j hj2] at hij
      exact absurd hij ((hg2S (j - (k - r) - 1) (by omega)).2 (i - 1) (by omega))
    · rw [hj0, hσ0, hσ2 i hi2] at hij
      exact absurd hij (hg2S (i - (k - r) - 1) (by omega)).1
    · rw [hσ2 i hi2, hσ1 j hj1 hj2] at hij
      exact absurd hij.symm ((hg2S (i - (k - r) - 1) (by omega)).2 (j - 1) (by omega))
    · rw [hσ2 i hi2, hσ2 j hj2] at hij
      have := hg2inj (i - (k - r) - 1) (by omega) (j - (k - r) - 1) (by omega) hij
      omega
  · intro i h1 h2
    rw [hσ1 i h1 h2]
    exact hg1U (i - 1) (by omega)

/-- At a vertex of degree `2r`, a local ecd colouring uses at most `r` classes. -/
theorem card_classes_le [H.Loopless] (hE : E(H).Finite) {q : ℕ} {f : β → ℕ × Bool}
    (hf : LocalECDColoring H q f) {x : α} {r : ℕ} (hd : H.degree x = 2 * r) :
    ∃ U : Finset ℕ, U.card ≤ r ∧ ∀ c, c ∈ U ↔ ∃ e, H.Inc e x ∧ (f e).1 = c := by
  have hmem : ∀ e, e ∈ MECD.incFinset hE x ↔ H.Inc e x := fun e => by
    rw [MECD.mem_incFinset]
    exact ⟨fun h => h.2, fun h => ⟨h.edge_mem, h⟩⟩
  have hcard : (MECD.incFinset hE x).card = 2 * r := by
    rw [MECD.card_incFinset hE x, hd]
  refine ⟨(MECD.incFinset hE x).image (fun e => (f e).1), ?_, ?_⟩
  · have h2 : 2 * ((MECD.incFinset hE x).image (fun e => (f e).1)).card
        ≤ (MECD.incFinset hE x).card := by
      refine Finset.mul_card_image_le_card _ 2 ?_
      intro c hc
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨h, hh, hne, heq⟩ := hf.2.1 x e ((hmem e).mp he)
      exact Finset.one_lt_card.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩, h,
        Finset.mem_filter.mpr ⟨(hmem h).mpr hh, heq⟩, hne.symm⟩
    omega
  · intro c
    rw [Finset.mem_image]
    constructor
    · rintro ⟨e, he, hc⟩
      exact ⟨e, (hmem e).mp he, hc⟩
    · rintro ⟨e, he, hc⟩
      exact ⟨e, (hmem e).mpr he, hc⟩

/-- Port of the gadget edge `e` at `x`: the marked edge goes to `s`, every other edge to `root`. -/
theorem Gadgets.port_root (R : Gadgets H W F) {x : α} (e : β) (h : R.mark x ≠ e) :
    R.port x e = R.root x := by
  simp [Gadgets.port, h]

/-- A port different from `root` is the marked edge. -/
theorem Gadgets.port_ne_root (R : Gadgets H W F) {x : α} (e : β) (h : R.port x e ≠ R.root x) :
    R.mark x = e := by
  by_contra hne
  exact h (R.port_root e hne)

/-- The marked edge is attached at `s`. -/
theorem Gadgets.port_self (R : Gadgets H W F) (x : α) : R.port x (R.mark x) = R.s x := by
  simp [Gadgets.port]

/-- A `q`-ecd of `H` with `q ≥ k + 1` extends to the replaced graph. -/
theorem Gadgets.extend (R : Gadgets H W F) [H.Loopless] (hV : V(H).Finite) (hE : E(H).Finite)
    (hK : ∀ x ∈ V(H), (R.K x).Loopless) (hKE : ∀ x ∈ V(H), E(R.K x).Finite) {k : ℕ}
    (r : α → ℕ) (hr : ∀ x ∈ V(H), r x ≤ k) (hd : ∀ x ∈ V(H), H.degree x = 2 * r x)
    (hcol : ∀ x ∈ V(H), ∃ col, GadgetColouring (R.K x) (R.root x) (R.s x) k (r x) col)
    {q : ℕ} (hq : k + 1 ≤ q) (h : H.HasKECD q) : R.graph.HasKECD q := by
  classical
  have : R.graph.Loopless := R.graph_loopless hK
  obtain ⟨f, hf⟩ := (hasKECD_iff_exists_localECDColouring hE).mp h
  have hU : ∀ x ∈ V(H), ∃ U : Finset ℕ, U.card ≤ r x ∧
      ∀ c, c ∈ U ↔ ∃ e, H.Inc e x ∧ (f e).1 = c :=
    fun x hx => card_classes_le hE hf (hd x hx)
  obtain ⟨hfalt, hfpart, hfbd⟩ := hf
  choose! col hcolx using hcol
  choose! U hUcard hUmem using hU
  have hUq : ∀ x ∈ V(H), ∀ c ∈ U x, c < q := by
    intro x hx c hc
    obtain ⟨e, he, rfl⟩ := (hUmem x hx c).mp hc
    exact hfbd e he.edge_mem
  have hc0 : ∀ x ∈ V(H), (f (R.mark x)).1 ∈ U x := fun x hx =>
    (hUmem x hx _).mpr ⟨R.mark x, R.mark_inc x hx, rfl⟩
  have hσ : ∀ x ∈ V(H), ∃ σ : ℕ → ℕ, σ 0 = (f (R.mark x)).1 ∧ (∀ i < k + 1, σ i < q) ∧
      (∀ i < k + 1, ∀ j < k + 1, σ i = σ j → i = j) ∧
      ∀ i, 1 ≤ i → i ≤ k - r x → σ i ∉ U x :=
    fun x hx => exists_palette_map (hr x hx) hq (U x) (hUcard x hx) (hUq x hx) (hc0 x hx)
  choose! σ hσ0 hσq hσinj hσU using hσ
  have hpe : ∀ x ∈ V(H), ∃ p₀ p₁, (R.K x).Inc p₀ (R.root x) ∧ (col x p₀).1 = 0 ∧
      (∀ e, (R.K x).Inc e (R.root x) → (col x e).1 = 0 → e = p₀) ∧
      (R.K x).Inc p₁ (R.s x) ∧ (col x p₁).1 = 0 ∧
      (∀ e, (R.K x).Inc e (R.s x) → (col x e).1 = 0 → e = p₁) ∧ (col x p₀).2 ≠ (col x p₁).2 :=
    fun x hx => (hcolx x hx).path_ends
  choose p0 p1 hp using hpe
  obtain ⟨flip, hflip⟩ : ∃ flip : α → Bool, ∀ x (hx : x ∈ V(H)),
      flip x = Bool.xor (col x (p1 x hx)).2 (!(f (R.mark x)).2) :=
    ⟨fun x => if hx : x ∈ V(H) then Bool.xor (col x (p1 x hx)).2 (!(f (R.mark x)).2) else false,
      fun x hx => by simp only [hx, reduceDIte]⟩
  have hbit1 : ∀ x (hx : x ∈ V(H)), Bool.xor (col x (p1 x hx)).2 (flip x) = !(f (R.mark x)).2 := by
    intro x hx
    rw [hflip x hx]
    exact xor_cancel_bool _ _
  have hbit0 : ∀ x (hx : x ∈ V(H)), Bool.xor (col x (p0 x hx)).2 (flip x) = (f (R.mark x)).2 := by
    intro x hx
    obtain ⟨-, -, -, -, -, -, hne⟩ := hp x hx
    rw [hflip x hx]
    exact xor_pair_bool _ _ _ hne
  have hlt : ∀ x ∈ V(H), ∀ g ∈ E(R.K x), (col x g).1 < k + 1 :=
    fun x hx => (hcolx x hx).lt
  refine (hasKECD_iff_exists_localECDColouring (R.graph_finite_edges hV hE hKE)).mpr
    ⟨Sum.elim f (fun p : α × F => (σ p.1 (col p.1 p.2).1,
      Bool.xor (col p.1 p.2).2 (flip p.1))), ?_, ?_, ?_⟩
  · -- alternation at every vertex
    have mixed : ∀ x (hx : x ∈ V(H)) (w : W) (e : β) (g : F), (R.K x).Inc g w →
        H.Inc e x → w = R.port x e → (f e).1 = σ x (col x g).1 →
        (f e).2 ≠ Bool.xor (col x g).2 (flip x) := by
      intro x hx w e g hg he hw hcl
      by_cases hme : R.mark x = e
      · subst hme
        rw [R.port_self x] at hw
        subst hw
        have hz : (col x g).1 = 0 :=
          hσinj x hx _ (hlt x hx g hg.edge_mem) 0 (by omega) (by rw [hσ0 x hx]; exact hcl.symm)
        have hgp : g = p1 x hx := (hp x hx).2.2.2.2.2.1 g hg hz
        rw [hgp, hbit1 x hx]
        exact bool_ne_not _
      · have hwr : w = R.root x := hw.trans (R.port_root e hme)
        subst hwr
        by_cases hz : (col x g).1 = 0
        · have hgp : g = p0 x hx := (hp x hx).2.2.1 g hg hz
          have hce : (f e).1 = (f (R.mark x)).1 :=
            hcl.trans (by rw [hz, hσ0 x hx])
          have hne' : e ≠ R.mark x := fun h => hme h.symm
          have hbe := hfalt x e (R.mark x) he (R.mark_inc x hx) hne' hce
          rw [hgp, hbit0 x hx]
          exact hbe
        · have h1 : 1 ≤ (col x g).1 := by omega
          have h2 : (col x g).1 ≤ k - r x := (hcolx x hx).root_class g hg
          have hmemU : (f e).1 ∈ U x := (hUmem x hx _).mpr ⟨e, he, rfl⟩
          rw [hcl] at hmemU
          exact absurd hmemU (hσU x hx _ h1 h2)
    rintro ⟨x, w⟩ (e | ⟨y, g⟩) (e' | ⟨y', g'⟩) ha hb hne heq
    · -- two edges of `H`
      rw [R.inc_inl] at ha hb
      simp only [Sum.elim_inl] at heq ⊢
      have hee : e ≠ e' := fun h => hne (by rw [h])
      by_cases hw : w = R.root x
      · exact hfalt x e e' ha.1 hb.1 hee heq
      · exfalso
        have m1 := R.port_ne_root (x := x) e (fun h => hw (ha.2.trans h))
        have m2 := R.port_ne_root (x := x) e' (fun h => hw (hb.2.trans h))
        exact hee (m1.symm.trans m2)
    · -- an `H`-edge and a gadget edge
      rw [R.inc_inl] at ha
      rw [R.inc_inr] at hb
      obtain ⟨hx, hyx, hg⟩ := hb
      subst y'
      simp only [Sum.elim_inl, Sum.elim_inr] at heq ⊢
      exact mixed x hx w e g' hg ha.1 ha.2 heq
    · -- a gadget edge and an `H`-edge
      rw [R.inc_inr] at ha
      rw [R.inc_inl] at hb
      obtain ⟨hx, hyx, hg⟩ := ha
      subst y
      simp only [Sum.elim_inl, Sum.elim_inr] at heq ⊢
      exact Ne.symm (mixed x hx w e' g hg hb.1 hb.2 heq.symm)
    · -- two gadget edges at the same vertex
      rw [R.inc_inr] at ha hb
      obtain ⟨hx, hyx, hg⟩ := ha
      subst y
      obtain ⟨-, hy'x, hg'⟩ := hb
      subst y'
      simp only [Sum.elim_inr] at heq ⊢
      have hgg : g ≠ g' := fun h => hne (by rw [h])
      have hcl : (col x g).1 = (col x g').1 :=
        hσinj x hx _ (hlt x hx g hg.edge_mem) _ (hlt x hx g' hg'.edge_mem) heq
      intro hbit
      exact (hcolx x hx).alt w g g' hg hg' hgg hcl ((xor_right_inj_bool _ _ _).mp hbit)
  · -- every edge has a partner at its vertex
    rintro ⟨x, w⟩ (e | ⟨y, g⟩) ha
    · rw [R.inc_inl] at ha
      obtain ⟨he, hw⟩ := ha
      have hx : x ∈ V(H) := he.vertex_mem
      by_cases hme : R.mark x = e
      · subst hme
        rw [R.port_self x] at hw
        subst hw
        obtain ⟨hp0i, hp0c, hp0u, hp1i, hp1c, hp1u, hp01⟩ := hp x hx
        refine ⟨Sum.inr (x, p1 x hx), ?_, nofun, ?_⟩
        · rw [R.inc_inr]
          exact ⟨hx, rfl, hp1i⟩
        · simp only [Sum.elim_inl, Sum.elim_inr]
          rw [hp1c, hσ0 x hx]
      · have hwr : w = R.root x := hw.trans (R.port_root e hme)
        subst hwr
        obtain ⟨h0, hh0, hne0, heq0⟩ := hfpart x e he
        by_cases hmh : h0 = R.mark x
        · subst hmh
          obtain ⟨hp0i, hp0c, hp0u, hp1i, hp1c, hp1u, hp01⟩ := hp x hx
          refine ⟨Sum.inr (x, p0 x hx), ?_, nofun, ?_⟩
          · rw [R.inc_inr]
            exact ⟨hx, rfl, hp0i⟩
          · simp only [Sum.elim_inl, Sum.elim_inr]
            rw [hp0c, hσ0 x hx]
            exact heq0
        · refine ⟨Sum.inl h0, ?_, fun h => hne0 (Sum.inl_injective h), ?_⟩
          · rw [R.inc_inl]
            exact ⟨hh0, (R.port_root h0 (fun h => hmh h.symm)).symm⟩
          · simp only [Sum.elim_inl]
            exact heq0
    · rw [R.inc_inr] at ha
      obtain ⟨hx, hyx, hg⟩ := ha
      subst y
      by_cases hdis : (col x g).1 ≠ 0 ∨ (w ≠ R.root x ∧ w ≠ R.s x)
      · obtain ⟨h, hh, hne, heq⟩ := (hcolx x hx).partner w g hg hdis
        refine ⟨Sum.inr (x, h), ?_, fun hc => hne (by simpa using hc), ?_⟩
        · rw [R.inc_inr]
          exact ⟨hx, rfl, hh⟩
        · simp only [Sum.elim_inr]
          rw [heq]
      · have hz : (col x g).1 = 0 := by
          by_contra hc
          exact hdis (Or.inl hc)
        have hws : w = R.root x ∨ w = R.s x := by
          by_contra hc
          exact hdis (Or.inr ⟨fun h => hc (Or.inl h), fun h => hc (Or.inr h)⟩)
        obtain ⟨h0, hh0, hne0, heq0⟩ := hfpart x (R.mark x) (R.mark_inc x hx)
        rcases hws with rfl | rfl
        · refine ⟨Sum.inl h0, ?_, nofun, ?_⟩
          · rw [R.inc_inl]
            exact ⟨hh0, (R.port_root h0 (fun h => hne0 h.symm)).symm⟩
          · simp only [Sum.elim_inl, Sum.elim_inr]
            rw [hz, hσ0 x hx]
            exact heq0
        · refine ⟨Sum.inl (R.mark x), ?_, nofun, ?_⟩
          · rw [R.inc_inl]
            exact ⟨R.mark_inc x hx, (R.port_self x).symm⟩
          · simp only [Sum.elim_inl, Sum.elim_inr]
            rw [hz, hσ0 x hx]
  · -- bound on the colours of the edges
    rintro (e | ⟨x, g⟩) he
    · show (f e).1 < q
      exact hfbd e (R.inl_mem_edgeSet.mp he)
    · obtain ⟨a, b, hl⟩ := exists_isLink_of_mem_edgeSet he
      obtain ⟨hx, -, -, hgl⟩ := R.isLink_inr.mp hl
      show σ x (col x g).1 < q
      exact hσq x hx _ (hlt x hx g hgl.edge_mem)

end MECD.Section8
