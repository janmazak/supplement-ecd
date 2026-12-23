module

public import MECD.RLineDefs
public import MECD.CubicLineDuality

@[expose] public section

/-! The modified tours form even cycles of six colours. -/

namespace MECD.RLine

variable {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] (A : DG V D)

section Used

variable (val : D → Fin 3) (τ : Fin 3 → D → D) (det : V → Finset (Fin 3)) (x z : V → Fin 3 → D)

open Classical in
/-- The used edge of type `i` at the dart `d` (for `val d ≠ i`): the edge `s(d, τ i d)` if the
transition at `d` is kept, and otherwise the edge from the middle dart `z v i` of the detour at
`v = A.at' d` to `d`. -/
noncomputable def tcPr (i : Fin 3) (d : D) : Sym2 D :=
  if A.Kept val τ det x i d then s(d, τ i d) else s(z (A.at' d) i, d)

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
theorem tcPr_kept {i : Fin 3} {d : D} (hk : A.Kept val τ det x i d) :
    tcPr A val τ det x z i d = s(d, τ i d) := by
  unfold tcPr; simp [hk]

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
theorem tcPr_not_kept {i : Fin 3} {d : D} (hk : ¬ A.Kept val τ det x i d) :
    tcPr A val τ det x z i d = s(z (A.at' d) i, d) := by
  unfold tcPr; simp [hk]

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
theorem not_kept_iff {i : Fin 3} {d : D} (hd : val d ≠ i) :
    ¬ A.Kept val τ det x i d ↔
      i ∈ det (A.at' d) ∧ (d = x (A.at' d) i ∨ d = τ i (x (A.at' d) i)) := by
  unfold DG.Kept
  constructor
  · intro hk
    by_contra hc
    exact hk ⟨hd, hc⟩
  · rintro hq ⟨-, hc⟩
    exact hc hq

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
theorem mem_tcPr (i : Fin 3) (d : D) : d ∈ tcPr A val τ det x z i d := by
  unfold tcPr
  split_ifs
  · exact Sym2.mem_mk_left _ _
  · exact Sym2.mem_mk_right _ _

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
theorem kept_tau (h : A.Tours val τ) (hD : A.Detours val τ det x z) {i : Fin 3} {d : D}
    (hk : A.Kept val τ det x i d) : A.Kept val τ det x i (τ i d) := by
  unfold DG.Kept at hk ⊢
  have hd : val d ≠ i := hk.1
  refine ⟨h.val_ne i d hd, ?_⟩
  rw [h.at_eq i d hd]
  rintro ⟨hi, h2 | h2⟩
  · exact hk.2 ⟨hi, Or.inr (by rw [← h2, h.invol i d hd])⟩
  · have hx : val (x (A.at' d) i) ≠ i := hD.x_val _ i hi
    exact hk.2 ⟨hi, Or.inl (calc
      d = τ i (τ i d) := (h.invol i d hd).symm
      _ = τ i (τ i (x (A.at' d) i)) := by rw [h2]
      _ = x (A.at' d) i := h.invol i _ hx)⟩

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
theorem tcPr_tau (h : A.Tours val τ) (hD : A.Detours val τ det x z) {i : Fin 3} {d : D}
    (hk : A.Kept val τ det x i d) :
    tcPr A val τ det x z i (τ i d) = tcPr A val τ det x z i d := by
  rw [tcPr_kept A val τ det x z (kept_tau A val τ det x z h hD hk), tcPr_kept A val τ det x z hk,
    h.invol i d hk.1, Sym2.eq_swap]

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
theorem tcPr_at (h : A.Tours val τ) (hD : A.Detours val τ det x z) {i : Fin 3} {d : D}
    (hd : val d ≠ i) : ∀ e ∈ tcPr A val τ det x z i d, A.at' e = A.at' d := by
  intro e he
  by_cases hk : A.Kept val τ det x i d
  · rw [tcPr_kept A val τ det x z hk, Sym2.mem_iff] at he
    rcases he with rfl | rfl
    · rfl
    · exact h.at_eq i d hd
  · rw [tcPr_not_kept A val τ det x z hk, Sym2.mem_iff] at he
    have hi := ((not_kept_iff A val τ det x hd).1 hk).1
    rcases he with rfl | rfl
    · exact hD.z_at _ i hi
    · rfl

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
theorem tcPr_valid (h : A.Tours val τ) (hD : A.Detours val τ det x z) {i : Fin 3} {d : D}
    (hd : val d ≠ i) : A.Valid (tcPr A val τ det x z i d) := by
  unfold DG.Valid
  refine ⟨?_, fun a ha b hb => ?_⟩
  · by_cases hk : A.Kept val τ det x i d
    · rw [tcPr_kept A val τ det x z hk, Sym2.mk_isDiag_iff]
      exact (h.ne i d hd).symm
    · rw [tcPr_not_kept A val τ det x z hk, Sym2.mk_isDiag_iff]
      intro e
      have hz := hD.z_val _ i ((not_kept_iff A val τ det x hd).1 hk).1
      rw [e] at hz
      exact hd hz
  · rw [tcPr_at A val τ det x z h hD hd a ha, tcPr_at A val τ det x z h hD hd b hb]

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
theorem tcPr_eq_imp (h : A.Tours val τ) (hD : A.Detours val τ det x z) {i : Fin 3} {a b : D}
    (ha : val a ≠ i) (hb : val b ≠ i)
    (heq : tcPr A val τ det x z i a = tcPr A val τ det x z i b) :
    a = b ∨ (a = τ i b ∧ A.Kept val τ det x i b) := by
  by_cases hka : A.Kept val τ det x i a <;> by_cases hkb : A.Kept val τ det x i b
  · rw [tcPr_kept A val τ det x z hka, tcPr_kept A val τ det x z hkb] at heq
    rcases Sym2.eq_iff.1 heq with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, hkb⟩
  · exfalso
    rw [tcPr_kept A val τ det x z hka, tcPr_not_kept A val τ det x z hkb] at heq
    have hzb := hD.z_val _ i ((not_kept_iff A val τ det x hb).1 hkb).1
    rcases Sym2.eq_iff.1 heq with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact ha (by rw [h1]; exact hzb)
    · exact h.val_ne i a ha (by rw [h2]; exact hzb)
  · exfalso
    rw [tcPr_not_kept A val τ det x z hka, tcPr_kept A val τ det x z hkb] at heq
    have hza := hD.z_val _ i ((not_kept_iff A val τ det x ha).1 hka).1
    rcases Sym2.eq_iff.1 heq with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hb (by rw [← h1]; exact hza)
    · exact h.val_ne i b hb (by rw [← h1]; exact hza)
  · rw [tcPr_not_kept A val τ det x z hka, tcPr_not_kept A val τ det x z hkb] at heq
    rcases Sym2.eq_iff.1 heq with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact Or.inl h2
    · exfalso
      have hza := hD.z_val _ i ((not_kept_iff A val τ det x ha).1 hka).1
      exact hb (by rw [← h1]; exact hza)

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
theorem tcPr_mem_low (h : A.Tours val τ) (hD : A.Detours val τ det x z) {i : Fin 3} {e a : D}
    (he : val e ≠ i) (ha : val a ≠ i) (hmem : a ∈ tcPr A val τ det x z i e) :
    tcPr A val τ det x z i a = tcPr A val τ det x z i e := by
  by_cases hk : A.Kept val τ det x i e
  · rw [tcPr_kept A val τ det x z hk, Sym2.mem_iff] at hmem
    rcases hmem with rfl | rfl
    · rfl
    · exact tcPr_tau A val τ det x z h hD hk
  · rw [tcPr_not_kept A val τ det x z hk, Sym2.mem_iff] at hmem
    rcases hmem with rfl | rfl
    · exact absurd (hD.z_val _ i ((not_kept_iff A val τ det x he).1 hk).1) ha
    · rfl

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
theorem tcPr_mem_eq (h : A.Tours val τ) {i : Fin 3} {e a : D}
    (he : val e ≠ i) (ha : val a = i) (hmem : a ∈ tcPr A val τ det x z i e) :
    i ∈ det (A.at' e) ∧ a = z (A.at' e) i ∧ (e = x (A.at' e) i ∨ e = τ i (x (A.at' e) i)) := by
  by_cases hk : A.Kept val τ det x i e
  · rw [tcPr_kept A val τ det x z hk, Sym2.mem_iff] at hmem
    rcases hmem with rfl | rfl
    · exact absurd ha he
    · exact absurd ha (h.val_ne i e he)
  · rw [tcPr_not_kept A val τ det x z hk, Sym2.mem_iff] at hmem
    rcases hmem with rfl | rfl
    · obtain ⟨hi, hxe⟩ := (not_kept_iff A val τ det x he).1 hk
      exact ⟨hi, rfl, hxe⟩
    · exact absurd ha he

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
theorem tcPr_detour (h : A.Tours val τ) (hD : A.Detours val τ det x z) {i : Fin 3} {v : V}
    {e : D} (hi : i ∈ det v) (he : e = x v i ∨ e = τ i (x v i)) :
    tcPr A val τ det x z i e = s(z v i, e) := by
  have hval : val e ≠ i := by
    rcases he with rfl | rfl
    · exact hD.x_val v i hi
    · exact h.val_ne i _ (hD.x_val v i hi)
  have hat : A.at' e = v := by
    rcases he with rfl | rfl
    · exact hD.x_at v i hi
    · exact (h.at_eq i _ (hD.x_val v i hi)).trans (hD.x_at v i hi)
  have hk : ¬ A.Kept val τ det x i e := by
    intro hk
    unfold DG.Kept at hk
    exact hk.2 ⟨by rw [hat]; exact hi, by rw [hat]; exact he⟩
  rw [tcPr_not_kept A val τ det x z hk, hat]

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
theorem tcPr_used {i : Fin 3} {d : D} (hd : val d ≠ i) :
    A.Used val τ det x z i (tcPr A val τ det x z i d) := by
  by_cases hk : A.Kept val τ det x i d
  · exact Or.inl ⟨d, hk, tcPr_kept A val τ det x z hk⟩
  · obtain ⟨hi, hxd⟩ := (not_kept_iff A val τ det x hd).1 hk
    refine Or.inr ⟨A.at' d, hi, ?_⟩
    rw [tcPr_not_kept A val τ det x z hk]
    rcases hxd with h2 | h2
    · exact Or.inl (congrArg (fun y => s(z (A.at' d) i, y)) h2)
    · exact Or.inr (congrArg (fun y => s(z (A.at' d) i, y)) h2)

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
theorem used_rep (h : A.Tours val τ) (hD : A.Detours val τ det x z) {i : Fin 3} {q : Sym2 D}
    (hq : A.Used val τ det x z i q) : ∃ e, val e ≠ i ∧ tcPr A val τ det x z i e = q := by
  rcases hq with ⟨e, hk, rfl⟩ | ⟨v, hi, rfl | rfl⟩
  · exact ⟨e, hk.1, tcPr_kept A val τ det x z hk⟩
  · refine ⟨x v i, hD.x_val v i hi, ?_⟩
    exact tcPr_detour A val τ det x z h hD hi (Or.inl rfl)
  · refine ⟨τ i (x v i), h.val_ne i _ (hD.x_val v i hi), ?_⟩
    exact tcPr_detour A val τ det x z h hD hi (Or.inr rfl)

end Used

section Classes

variable (val : D → Fin 3) (τ : Fin 3 → D → D) (det : V → Finset (Fin 3)) (x z : V → Fin 3 → D)

/-- The dart `d` stands for the pair `{d, inv d}`: it comes first in `Fintype.equivFin`. -/
def tcAct (i : Fin 3) (d : D) : Prop :=
  val d ≠ i ∧ Fintype.equivFin D d < Fintype.equivFin D (A.inv d)

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
theorem ne_inv (a : D) : a ≠ A.inv a := fun e => A.at_inv_ne a (congrArg A.at' e.symm)

omit [Fintype V] [DecidableEq V] [DecidableEq D] in
theorem tcAct_not_both (i : Fin 3) (d : D) : ¬ (tcAct A val i d ∧ tcAct A val i (A.inv d)) := by
  rintro ⟨⟨-, h1⟩, ⟨-, h2⟩⟩
  rw [A.inv_inv] at h2
  exact lt_asymm h1 h2

omit [Fintype V] [DecidableEq D] in
theorem tcAct_of_not (hF : A.Flow val) {i : Fin 3} {d : D} (hd : val d ≠ i)
    (hn : ¬ tcAct A val i d) : tcAct A val i (A.inv d) := by
  unfold tcAct at hn ⊢
  refine ⟨by rw [hF.inv_eq d]; exact hd, ?_⟩
  rw [A.inv_inv]
  have hnot : ¬ Fintype.equivFin D d < Fintype.equivFin D (A.inv d) := fun hl => hn ⟨hd, hl⟩
  have hne : Fintype.equivFin D (A.inv d) ≠ Fintype.equivFin D d := fun e =>
    ne_inv A d ((Fintype.equivFin D).injective e).symm
  exact lt_of_le_of_ne (not_lt.1 hnot) hne

omit [Fintype V] [DecidableEq D] in
theorem tcAct_rep (hF : A.Flow val) {i : Fin 3} {d : D} (hd : val d ≠ i) :
    ∃ r, tcAct A val i r ∧ (r = d ∨ r = A.inv d) := by
  by_cases hn : tcAct A val i d
  · exact ⟨d, hn, Or.inl rfl⟩
  · exact ⟨A.inv d, tcAct_of_not A val hF hd hn, Or.inr rfl⟩

open Classical in
/-- The colour class of a used edge `q`: `2 i + κ i v` for its type `i` and its vertex `v`. -/
noncomputable def tcCls (κ : Fin 3 → V → ZMod 2) (q : Sym2 D) : ℕ :=
  if hq : ∃ p : Fin 3 × D, val p.2 ≠ p.1 ∧ tcPr A val τ det x z p.1 p.2 = q then
    2 * (hq.choose.1 : ℕ) + (κ hq.choose.1 (A.at' hq.choose.2)).val
  else 0

omit [Fintype V] [DecidableEq V] in
theorem tcCls_pr (h : A.Tours val τ) (hD : A.Detours val τ det x z) (κ : Fin 3 → V → ZMod 2)
    {i : Fin 3} {d : D} (hd : val d ≠ i) :
    tcCls A val τ det x z κ (tcPr A val τ det x z i d) = 2 * (i : ℕ) + (κ i (A.at' d)).val := by
  have key : ∀ p : Fin 3 × D, val p.2 ≠ p.1 → tcPr A val τ det x z p.1 p.2 =
      tcPr A val τ det x z i d →
      2 * (p.1 : ℕ) + (κ p.1 (A.at' p.2)).val = 2 * (i : ℕ) + (κ i (A.at' d)).val := by
    rintro ⟨j, e⟩ he hq
    dsimp only at he hq ⊢
    have hji : j = i := hD.disj j i _ (tcPr_used A val τ det x z he)
      (by rw [hq]; exact tcPr_used A val τ det x z hd)
    rw [hji] at hq ⊢
    have hat : A.at' e = A.at' d := tcPr_at A val τ det x z h hD hd e
      (by rw [← hq]; exact mem_tcPr A val τ det x z i e)
    rw [hat]
  have hex : ∃ p : Fin 3 × D, val p.2 ≠ p.1 ∧
      tcPr A val τ det x z p.1 p.2 = tcPr A val τ det x z i d := ⟨(i, d), hd, rfl⟩
  unfold tcCls
  split_ifs
  exact key _ hex.choose_spec.1 hex.choose_spec.2

open Classical in
/-- The first edge of the equation `p` of the solvability system: the used edge of the index. -/
noncomputable def tcU : (Fin 3 × D) ⊕ (V × Fin 3) → Sym2 D
  | Sum.inl (i, d) => tcPr A val τ det x z i d
  | Sum.inr (v, i) => tcPr A val τ det x z i (x v i)

open Classical in
/-- The second edge of the equation `p`; it equals `tcU p` if the equation is inactive. -/
noncomputable def tcW : (Fin 3 × D) ⊕ (V × Fin 3) → Sym2 D
  | Sum.inl (i, d) =>
    if tcAct A val i d then tcPr A val τ det x z i (A.inv d) else tcPr A val τ det x z i d
  | Sum.inr (v, i) =>
    if i ∈ det v then tcPr A val τ det x z i (τ i (x v i)) else tcPr A val τ det x z i (x v i)

open Classical in
/-- The right-hand side of the equation `p`: `1` for an active equation, `0` otherwise. -/
noncomputable def tcB : (Fin 3 × D) ⊕ (V × Fin 3) → ZMod 2
  | Sum.inl (i, d) => if tcAct A val i d then 1 else 0
  | Sum.inr (v, i) => if i ∈ det v then 1 else 0

end Classes

section Sep

variable (val : D → Fin 3) (τ : Fin 3 → D → D) (det : V → Finset (Fin 3)) (x z : V → Fin 3 → D)

theorem pair_cases {α : Type*} {q q' a b : α} (h1 : q = a ∨ q = b) (h2 : q' = a ∨ q' = b)
    (hne : q ≠ q') : (q = a ∧ q' = b) ∨ (q = b ∧ q' = a) := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact absurd rfl hne
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl hne

theorem tc_zmod2 : ∀ a b : ZMod 2, a + b = 1 → decide (a = 1) ≠ decide (b = 1) := by decide

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
theorem tc_at_det (h : A.Tours val τ) (hD : A.Detours val τ det x z) {i : Fin 3} {v : V} {e : D}
    (hdet : i ∈ det v) (he : e = x v i ∨ e = τ i (x v i)) : A.at' e = v := by
  rcases he with rfl | rfl
  · exact hD.x_at v i hdet
  · exact (h.at_eq i _ (hD.x_val v i hdet)).trans (hD.x_at v i hdet)

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
theorem not_kept_of_det (h : A.Tours val τ) (hD : A.Detours val τ det x z) {i : Fin 3} {v : V}
    {e : D} (hdet : i ∈ det v) (he : e = x v i ∨ e = τ i (x v i)) :
    ¬ A.Kept val τ det x i e := by
  intro hk
  unfold DG.Kept at hk
  have hat := tc_at_det A val τ det x z h hD hdet he
  exact hk.2 ⟨by rw [hat]; exact hdet, by rw [hat]; exact he⟩

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
theorem tc_ne_inv (h : A.Tours val τ) (hD : A.Detours val τ det x z) {d : D} {i : Fin 3}
    (hd : val d ≠ i) : tcPr A val τ det x z i d ≠ tcPr A val τ det x z i (A.inv d) := by
  intro heq
  have hmem : A.inv d ∈ tcPr A val τ det x z i d := by
    rw [heq]; exact mem_tcPr A val τ det x z i (A.inv d)
  exact A.at_inv_ne d (tcPr_at A val τ det x z h hD hd _ hmem)

omit [Fintype V] [DecidableEq D] in
theorem tc_low_mem (h : A.Tours val τ) (hD : A.Detours val τ det x z) (hF : A.Flow val)
    {d e : D} {i : Fin 3} (hd : val d ≠ i) (he : val e ≠ i)
    (hS : A.Star d (tcPr A val τ det x z i e)) :
    tcPr A val τ det x z i e = tcPr A val τ det x z i d ∨
      tcPr A val τ det x z i e = tcPr A val τ det x z i (A.inv d) := by
  obtain ⟨-, hm⟩ := hS
  rcases hm with hm | hm
  · exact Or.inl (tcPr_mem_low A val τ det x z h hD he hd hm).symm
  · have hd' : val (A.inv d) ≠ i := by rw [hF.inv_eq d]; exact hd
    exact Or.inr (tcPr_mem_low A val τ det x z h hD he hd' hm).symm

omit [Fintype V] [DecidableEq D] in
theorem tc_high_mem (h : A.Tours val τ) (hF : A.Flow val)
    {d e : D} {i : Fin 3} (hdi : val d = i) (he : val e ≠ i)
    (hS : A.Star d (tcPr A val τ det x z i e)) :
    ∃ m, (m = d ∨ m = A.inv d) ∧ z (A.at' e) i = m ∧ i ∈ det (A.at' e) ∧
      (e = x (A.at' e) i ∨ e = τ i (x (A.at' e) i)) := by
  obtain ⟨-, hm⟩ := hS
  rcases hm with hm | hm
  · obtain ⟨hi, hzd, hxe⟩ := tcPr_mem_eq A val τ det x z h he hdi hm
    exact ⟨d, Or.inl rfl, hzd.symm, hi, hxe⟩
  · have hdi' : val (A.inv d) = i := by rw [hF.inv_eq d]; exact hdi
    obtain ⟨hi, hzd, hxe⟩ := tcPr_mem_eq A val τ det x z h he hdi' hm
    exact ⟨A.inv d, Or.inr rfl, hzd.symm, hi, hxe⟩

end Sep

section Pairs

variable (val : D → Fin 3) (τ : Fin 3 → D → D) (det : V → Finset (Fin 3)) (x z : V → Fin 3 → D)

omit [Fintype V] in
theorem tc_sep_aux (h : A.Tours val τ) (hD : A.Detours val τ det x z) (hF : A.Flow val)
    (κ : Fin 3 → V → ZMod 2) (hκ : A.TourClasses val det z κ) {d : D} {i : Fin 3} {e e' : D}
    (he : val e ≠ i) (he' : val e' ≠ i) (hS : A.Star d (tcPr A val τ det x z i e))
    (hS' : A.Star d (tcPr A val τ det x z i e'))
    (hne : tcPr A val τ det x z i e ≠ tcPr A val τ det x z i e')
    (hcls : κ i (A.at' e) = κ i (A.at' e')) :
    ∃ p, tcB A val det p = 1 ∧
      ((tcU A val τ det x z p = tcPr A val τ det x z i e ∧
          tcW A val τ det x z p = tcPr A val τ det x z i e') ∨
        (tcU A val τ det x z p = tcPr A val τ det x z i e' ∧
          tcW A val τ det x z p = tcPr A val τ det x z i e)) := by
  by_cases hdi : val d = i
  · obtain ⟨m, hm, hz, hdet, hxe⟩ := tc_high_mem A val τ det x z h hF hdi he hS
    obtain ⟨m', hm', hz', hdet', hxe'⟩ := tc_high_mem A val τ det x z h hF hdi he' hS'
    by_cases hmm : m = m'
    · have hv : A.at' e = A.at' e' := by
        calc A.at' e = A.at' (z (A.at' e) i) := (hD.z_at _ i hdet).symm
          _ = A.at' m := by rw [hz]
          _ = A.at' m' := by rw [hmm]
          _ = A.at' (z (A.at' e') i) := by rw [hz']
          _ = A.at' e' := hD.z_at _ i hdet'
      obtain ⟨v, hv'⟩ : ∃ v, A.at' e = v := ⟨_, rfl⟩
      rw [hv'] at hxe hdet
      rw [← hv, hv'] at hxe'
      have hneq : e ≠ e' := fun hh => hne (by rw [hh])
      have hB : tcB A val det (Sum.inr (v, i)) = 1 := by simp [tcB, hdet]
      rcases hxe with h1 | h1 <;> rcases hxe' with h2 | h2
      · exact absurd (h1.trans h2.symm) hneq
      · refine ⟨Sum.inr (v, i), hB, Or.inl ⟨?_, ?_⟩⟩
        · show tcPr A val τ det x z i (x v i) = tcPr A val τ det x z i e
          rw [h1]
        · show (if i ∈ det v then tcPr A val τ det x z i (τ i (x v i))
            else tcPr A val τ det x z i (x v i)) = tcPr A val τ det x z i e'
          simp only [hdet, ↓reduceIte, h2]
      · refine ⟨Sum.inr (v, i), hB, Or.inr ⟨?_, ?_⟩⟩
        · show tcPr A val τ det x z i (x v i) = tcPr A val τ det x z i e'
          rw [h2]
        · show (if i ∈ det v then tcPr A val τ det x z i (τ i (x v i))
            else tcPr A val τ det x z i (x v i)) = tcPr A val τ det x z i e
          simp only [hdet, ↓reduceIte, h1]
      · exact absurd (h1.trans h2.symm) hneq
    · exfalso
      have hm'inv : m' = A.inv m := by
        rcases hm with rfl | rfl <;> rcases hm' with rfl | rfl
        · exact absurd rfl hmm
        · rfl
        · exact (A.inv_inv _).symm
        · exact absurd rfl hmm
      exact hκ.ne i _ _ hdet hdet' (by rw [hz', hz, hm'inv]) hcls
  · have hd : val d ≠ i := hdi
    obtain ⟨r, hr, hrd⟩ := tcAct_rep A val hF hd
    have h1 := tc_low_mem A val τ det x z h hD hF hd he hS
    have h2 := tc_low_mem A val τ det x z h hD hF hd he' hS'
    have hpair := pair_cases h1 h2 hne
    refine ⟨Sum.inl (i, r), ?_, ?_⟩
    · simp [tcB, hr]
    · have hU : tcU A val τ det x z (Sum.inl (i, r)) = tcPr A val τ det x z i r := rfl
      have hW : tcW A val τ det x z (Sum.inl (i, r)) = tcPr A val τ det x z i (A.inv r) := by
        simp [tcW, hr]
      rw [hU, hW]
      rcases hrd with rfl | rfl
      · rcases hpair with ⟨a1, a2⟩ | ⟨a1, a2⟩
        · exact Or.inl ⟨a1.symm, a2.symm⟩
        · exact Or.inr ⟨a2.symm, a1.symm⟩
      · rw [A.inv_inv]
        rcases hpair with ⟨a1, a2⟩ | ⟨a1, a2⟩
        · exact Or.inr ⟨a2.symm, a1.symm⟩
        · exact Or.inl ⟨a1.symm, a2.symm⟩

end Pairs

section Pairs2

variable (val : D → Fin 3) (τ : Fin 3 → D → D) (det : V → Finset (Fin 3)) (x z : V → Fin 3 → D)

omit [Fintype V] in
theorem tc_sep (h : A.Tours val τ) (hD : A.Detours val τ det x z) (hF : A.Flow val)
    (κ : Fin 3 → V → ZMod 2) (hκ : A.TourClasses val det z κ) {d : D} {q q' : Sym2 D}
    (hS : A.Star d q) (hS' : A.Star d q') (hP : ∃ i, A.Used val τ det x z i q)
    (hP' : ∃ i, A.Used val τ det x z i q') (hne : q ≠ q')
    (hcls : tcCls A val τ det x z κ q = tcCls A val τ det x z κ q') :
    ∃ p, tcB A val det p = 1 ∧
      ((tcU A val τ det x z p = q ∧ tcW A val τ det x z p = q') ∨
        (tcU A val τ det x z p = q' ∧ tcW A val τ det x z p = q)) := by
  obtain ⟨i, hi⟩ := hP
  obtain ⟨j, hj⟩ := hP'
  obtain ⟨e, he, rfl⟩ := used_rep A val τ det x z h hD hi
  obtain ⟨e', he', he'eq⟩ := used_rep A val τ det x z h hD hj
  have hij : j = i := by
    rw [← he'eq, tcCls_pr A val τ det x z h hD κ he', tcCls_pr A val τ det x z h hD κ he] at hcls
    have h1 := ZMod.val_lt (κ i (A.at' e))
    have h2 := ZMod.val_lt (κ j (A.at' e'))
    exact Fin.ext (by omega)
  have hi' : A.Used val τ det x z i q' := hij ▸ hj
  obtain ⟨e'', he'', he''eq⟩ := used_rep A val τ det x z h hD hi'
  subst he''eq
  have hcls' : κ i (A.at' e) = κ i (A.at' e'') := by
    rw [tcCls_pr A val τ det x z h hD κ he, tcCls_pr A val τ det x z h hD κ he''] at hcls
    exact ZMod.val_injective _ (by omega)
  exact tc_sep_aux A val τ det x z h hD hF κ hκ he he'' hS hS' hne hcls'

end Pairs2

section Part

variable (val : D → Fin 3) (τ : Fin 3 → D → D) (det : V → Finset (Fin 3)) (x z : V → Fin 3 → D)

omit [Fintype V] in
theorem tc_part (h : A.Tours val τ) (hD : A.Detours val τ det x z) (hF : A.Flow val)
    (κ : Fin 3 → V → ZMod 2) (hκ : A.TourClasses val det z κ) {d : D} {q : Sym2 D}
    (hS : A.Star d q) (hP : ∃ i, A.Used val τ det x z i q) :
    ∃ q', A.Star d q' ∧ (∃ i, A.Used val τ det x z i q') ∧ q' ≠ q ∧
      tcCls A val τ det x z κ q' = tcCls A val τ det x z κ q := by
  obtain ⟨i, hi⟩ := hP
  obtain ⟨e, he, rfl⟩ := used_rep A val τ det x z h hD hi
  by_cases hdi : val d = i
  · obtain ⟨m, hm, hz, hdet, hxe⟩ := tc_high_mem A val τ det x z h hF hdi he hS
    have hpart : ∃ e', (e' = x (A.at' e) i ∨ e' = τ i (x (A.at' e) i)) ∧ e' ≠ e := by
      have hval : val (x (A.at' e) i) ≠ i := hD.x_val _ i hdet
      rcases hxe with h1 | h1
      · exact ⟨τ i (x (A.at' e) i), Or.inr rfl, fun h2 => h.ne i _ hval (h2.trans h1)⟩
      · exact ⟨x (A.at' e) i, Or.inl rfl, fun h2 => h.ne i _ hval (h1.symm.trans h2.symm)⟩
    obtain ⟨e', he'd, hne'⟩ := hpart
    have hv' : val e' ≠ i := by
      rcases he'd with h1 | h1
      · rw [h1]; exact hD.x_val _ i hdet
      · rw [h1]; exact h.val_ne i _ (hD.x_val _ i hdet)
    have hat' : A.at' e' = A.at' e := tc_at_det A val τ det x z h hD hdet he'd
    have hkn : ¬ A.Kept val τ det x i e := not_kept_of_det A val τ det x z h hD hdet hxe
    refine ⟨tcPr A val τ det x z i e', ?_, ⟨i, tcPr_used A val τ det x z hv'⟩, ?_, ?_⟩
    · refine ⟨tcPr_valid A val τ det x z h hD hv', ?_⟩
      rw [tcPr_detour A val τ det x z h hD hdet he'd, hz]
      rcases hm with rfl | rfl
      · exact Or.inl (Sym2.mem_mk_left _ _)
      · exact Or.inr (Sym2.mem_mk_left _ _)
    · intro heq
      rcases tcPr_eq_imp A val τ det x z h hD hv' he heq with h1 | ⟨-, h2⟩
      · exact hne' h1
      · exact hkn h2
    · rw [tcCls_pr A val τ det x z h hD κ hv', tcCls_pr A val τ det x z h hD κ he, hat']
  · have hd : val d ≠ i := hdi
    have hinv : val (A.inv d) ≠ i := by rw [hF.inv_eq d]; exact hd
    rcases tc_low_mem A val τ det x z h hD hF hd he hS with h1 | h1
    · refine ⟨tcPr A val τ det x z i (A.inv d), ⟨tcPr_valid A val τ det x z h hD hinv, ?_⟩,
        ⟨i, tcPr_used A val τ det x z hinv⟩, ?_, ?_⟩
      · exact Or.inr (mem_tcPr A val τ det x z i (A.inv d))
      · rw [h1]; exact (tc_ne_inv A val τ det x z h hD hd).symm
      · rw [h1, tcCls_pr A val τ det x z h hD κ hinv, tcCls_pr A val τ det x z h hD κ hd,
          hκ.const i d hd]
    · refine ⟨tcPr A val τ det x z i d, ⟨tcPr_valid A val τ det x z h hD hd, ?_⟩,
        ⟨i, tcPr_used A val τ det x z hd⟩, ?_, ?_⟩
      · exact Or.inl (mem_tcPr A val τ det x z i d)
      · rw [h1]; exact tc_ne_inv A val τ det x z h hD hd
      · rw [h1, tcCls_pr A val τ det x z h hD κ hinv, tcCls_pr A val τ det x z h hD κ hd,
          hκ.const i d hd]

end Part

section Parity

variable (val : D → Fin 3) (τ : Fin 3 → D → D) (det : V → Finset (Fin 3)) (x z : V → Fin 3 → D)

/-- A sum against the indicator of `P`, which on the points `R` holds exactly at `a`. -/
theorem tc_sum_one {α : Type*} [Fintype α] [DecidableEq α] (R : α → Prop) (f : α → ZMod 2)
    (P : α → Prop) [DecidablePred P] (a : α) (hf : ∀ e, ¬ R e → f e = 0)
    (hP : ∀ e, R e → (P e ↔ e = a)) : ∑ e, f e * (if P e then 1 else 0) = f a := by
  have key : ∀ e, f e * (if P e then 1 else 0) = if e = a then f e else 0 := by
    intro e
    by_cases hR : R e
    · by_cases hea : e = a
      · subst hea
        have hPe : P e := (hP e hR).2 rfl
        simp [hPe]
      · have hPe : ¬ P e := fun hp => hea ((hP e hR).1 hp)
        simp [hPe, hea]
    · simp [hf e hR]
  simp [key]

/-- A sum against the indicator of `P`, which on the points `R` holds exactly at `a` or `b`. -/
theorem tc_sum_two {α : Type*} [Fintype α] [DecidableEq α] (R : α → Prop) (f : α → ZMod 2)
    (P : α → Prop) [DecidablePred P] (a b : α) (hab : a ≠ b) (hf : ∀ e, ¬ R e → f e = 0)
    (hP : ∀ e, R e → (P e ↔ e = a ∨ e = b)) :
    ∑ e, f e * (if P e then 1 else 0) = f a + f b := by
  have key : ∀ e, f e * (if P e then 1 else 0) =
      (if e = a then f e else 0) + (if e = b then f e else 0) := by
    intro e
    by_cases hR : R e
    · by_cases hea : e = a
      · subst hea
        have hPe : P e := (hP e hR).2 (Or.inl rfl)
        simp [hPe, hab]
      · by_cases heb : e = b
        · subst heb
          have hPe : P e := (hP e hR).2 (Or.inr rfl)
          simp [hPe, hea]
        · have hPe : ¬ P e := fun hp => ((hP e hR).1 hp).elim hea heb
          simp [hPe, hea, heb]
    · simp [hf e hR]
  simp [key, Finset.sum_add_distrib]

theorem tc_zmod_add_one : ∀ a b : ZMod 2, a + b = 1 → a = 1 ∨ b = 1 := by decide

theorem tc_zmod_add_zero : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide

theorem tc_zmod_pair : ∀ a b : ZMod 2, ¬ (a = 1 ∧ b = 1) →
    (if a + b = 1 then 1 else 0 : ℕ) = a.val + b.val := by decide

theorem tc_zmod_val : ∀ a : ZMod 2, (if a = 1 then 1 else 0 : ℕ) = a.val := by decide

theorem tc_two_same (P : Prop) [Decidable P] :
    (if P then (1 : ZMod 2) else 0) + (if P then 1 else 0) = 0 := by
  split_ifs <;> decide

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- The two types of a used edge agree. -/
theorem tcPr_type (hD : A.Detours val τ det x z) {i j : Fin 3} {d e : D} (hd : val d ≠ i)
    (he : val e ≠ j) (heq : tcPr A val τ det x z i d = tcPr A val τ det x z j e) : i = j :=
  hD.disj i j _ (tcPr_used A val τ det x z hd)
    (by rw [heq]; exact tcPr_used A val τ det x z he)

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- Inverting both sides of an equation of darts. -/
theorem dg_inv_eq_iff {e c : D} : A.inv e = c ↔ e = A.inv c :=
  ⟨fun hh => by rw [← hh, A.inv_inv], fun hh => by rw [hh, A.inv_inv]⟩

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- Equal used edges at a kept dart. -/
theorem tcPr_eq_iff_k (h : A.Tours val τ) (hD : A.Detours val τ det x z) {i : Fin 3} {b e : D}
    (hk : A.Kept val τ det x i b) (he : val e ≠ i) (hb : val b ≠ i) :
    tcPr A val τ det x z i e = tcPr A val τ det x z i b ↔ e = b ∨ e = τ i b := by
  constructor
  · intro heq
    rcases tcPr_eq_imp A val τ det x z h hD he hb heq with h1 | ⟨h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
  · rintro (rfl | rfl)
    · rfl
    · exact tcPr_tau A val τ det x z h hD hk

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- Equal used edges at a dart that is replaced by a detour. -/
theorem tcPr_eq_iff_nk (h : A.Tours val τ) (hD : A.Detours val τ det x z) {i : Fin 3} {b e : D}
    (hk : ¬ A.Kept val τ det x i b) (he : val e ≠ i) (hb : val b ≠ i) :
    tcPr A val τ det x z i e = tcPr A val τ det x z i b ↔ e = b := by
  constructor
  · intro heq
    rcases tcPr_eq_imp A val τ det x z h hD he hb heq with h1 | ⟨-, h2⟩
    · exact h1
    · exact absurd h2 hk
  · rintro rfl
    rfl

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- The partner of a dart replaced by a detour is replaced too. -/
theorem nk_tau (h : A.Tours val τ) (hD : A.Detours val τ det x z) {i : Fin 3} {d : D}
    (hk : ¬ A.Kept val τ det x i d) (hd : val d ≠ i) :
    ¬ A.Kept val τ det x i (τ i d) := by
  have hτd : val (τ i d) ≠ i := h.val_ne i d hd
  rw [not_kept_iff A val τ det x hτd, h.at_eq i d hd]
  obtain ⟨hdet, hc⟩ := (not_kept_iff A val τ det x hd).1 hk
  refine ⟨hdet, ?_⟩
  have hx : val (x (A.at' d) i) ≠ i := hD.x_val _ i hdet
  rcases hc with e | e
  · exact Or.inr (congrArg (τ i) e)
  · exact Or.inl ((congrArg (τ i) e).trans (h.invol i _ hx))

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- A detour at a kept dart avoids the dart. -/
theorem kept_ne_detour (h : A.Tours val τ) (hD : A.Detours val τ det x z) {i : Fin 3} {d : D}
    (hk : A.Kept val τ det x i d) {v : V} (hdet : i ∈ det v) :
    x v i ≠ d ∧ x v i ≠ τ i d := by
  have hdv : val d ≠ i := hk.1
  constructor
  · intro e
    apply hk.2
    have hat : A.at' d = v := by rw [← e]; exact hD.x_at v i hdet
    rw [hat]
    exact ⟨hdet, Or.inl e.symm⟩
  · intro e
    apply hk.2
    have hat : A.at' d = v := by
      rw [← h.at_eq i d hdv, ← e]
      exact hD.x_at v i hdet
    rw [hat]
    refine ⟨hdet, Or.inr ?_⟩
    rw [e, h.invol i d hdv]

open Classical in
/-- The bit of the equation `inl (i, e)`: `1` when it lies in `S` and `e` is active for `i`. -/
noncomputable def tcA (S : Finset ((Fin 3 × D) ⊕ (V × Fin 3))) (i : Fin 3) (e : D) : ZMod 2 :=
  if Sum.inl (i, e) ∈ S ∧ tcAct A val i e then 1 else 0

open Classical in
/-- The bit of the equation `inr (v, i)`: `1` when it lies in `S`
and a detour of type `i` is at `v`. -/
noncomputable def tcC (S : Finset ((Fin 3 × D) ⊕ (V × Fin 3))) (i : Fin 3) (v : V) : ZMod 2 :=
  if Sum.inr (v, i) ∈ S ∧ i ∈ det v then 1 else 0

/-- The sum of the bits of the two darts of the edge `{d, inv d}` of type `i`. -/
noncomputable def tcPi (S : Finset ((Fin 3 × D) ⊕ (V × Fin 3))) (i : Fin 3) (d : D) : ZMod 2 :=
  tcA A val S i d + tcA A val S i (A.inv d)

open Classical in
/-- The sum of the equations `inl (i, e)` against the used edge `q`. -/
noncomputable def tcSumA (S : Finset ((Fin 3 × D) ⊕ (V × Fin 3))) (i : Fin 3) (q : Sym2 D) :
    ZMod 2 :=
  ∑ e, tcA A val S i e * ((if tcPr A val τ det x z i e = q then 1 else 0) +
    (if tcPr A val τ det x z i (A.inv e) = q then 1 else 0))

open Classical in
/-- The sum of the equations `inr (v, i)` against the used edge `q`. -/
noncomputable def tcSumC (S : Finset ((Fin 3 × D) ⊕ (V × Fin 3))) (i : Fin 3) (q : Sym2 D) :
    ZMod 2 :=
  ∑ v, tcC det S i v * ((if tcPr A val τ det x z i (x v i) = q then 1 else 0) +
    (if tcPr A val τ det x z i (τ i (x v i)) = q then 1 else 0))

omit [Fintype V] [DecidableEq V] [DecidableEq D] in
/-- An active dart of type `i` has a value different from `i`. -/
theorem tcAct_ne {i : Fin 3} {e : D} (hh : tcAct A val i e) : val e ≠ i := by
  unfold tcAct at hh
  exact hh.1

omit [Fintype V] in
/-- A bit equal to `1` is an active equation. -/
theorem tcA_one (S : Finset ((Fin 3 × D) ⊕ (V × Fin 3))) {i : Fin 3} {e : D}
    (hh : tcA A val S i e = 1) : tcAct A val i e := by
  unfold tcA at hh
  split_ifs at hh with hc
  · exact hc.2
  · exact absurd hh (by decide)

omit [Fintype V] in
/-- An inactive dart has bit `0`. -/
theorem tcA_zero (S : Finset ((Fin 3 × D) ⊕ (V × Fin 3))) {i : Fin 3} {e : D}
    (he : ¬ val e ≠ i) : tcA A val S i e = 0 := by
  unfold tcA
  split_ifs with hc
  · exact absurd (tcAct_ne A val hc.2) he
  · rfl

omit [Fintype V] in
/-- A pair sum equal to `1` has an active dart, which is off the type. -/
theorem tcPi_val (hF : A.Flow val) (S : Finset ((Fin 3 × D) ⊕ (V × Fin 3))) {i : Fin 3} {d : D}
    (hh : tcPi A val S i d = 1) : val d ≠ i := by
  unfold tcPi at hh
  rcases tc_zmod_add_one _ _ hh with h1 | h1
  · exact tcAct_ne A val (tcA_one A val S h1)
  · have h2 := tcAct_ne A val (tcA_one A val S h1)
    rwa [hF.inv_eq] at h2

omit [Fintype V] in
/-- The pair sum is the same at both darts of an edge. -/
theorem tcPi_inv (S : Finset ((Fin 3 × D) ⊕ (V × Fin 3))) (i : Fin 3) (d : D) :
    tcPi A val S i (A.inv d) = tcPi A val S i d := by
  unfold tcPi
  rw [A.inv_inv, add_comm]

omit [Fintype V] in
/-- At a kept dart `d`, the equations of `inl` give the two pair sums of `d` and `τ d`. -/
theorem tcSumA_kept (h : A.Tours val τ) (hD : A.Detours val τ det x z) (hF : A.Flow val)
    (S : Finset ((Fin 3 × D) ⊕ (V × Fin 3))) {i : Fin 3} {d : D} (hdi : val d ≠ i)
    (hk : A.Kept val τ det x i d) :
    tcSumA A val τ det x z S i (tcPr A val τ det x z i d) =
      tcPi A val S i d + tcPi A val S i (τ i d) := by
  have hab1 : d ≠ τ i d := fun e => h.ne i d hdi e.symm
  have hab2 : A.inv d ≠ A.inv (τ i d) := fun e =>
    hab1 (by have h3 := congrArg A.inv e; rw [A.inv_inv, A.inv_inv] at h3; exact h3)
  have hf : ∀ e, ¬ (val e ≠ i) → tcA A val S i e = 0 := fun e he => tcA_zero A val S he
  have h1 : ∑ e, tcA A val S i e * (if tcPr A val τ det x z i e = tcPr A val τ det x z i d
      then 1 else 0) = tcA A val S i d + tcA A val S i (τ i d) :=
    tc_sum_two (fun e => val e ≠ i) (tcA A val S i)
      (fun e => tcPr A val τ det x z i e = tcPr A val τ det x z i d) d (τ i d) hab1 hf
      (fun e he => tcPr_eq_iff_k A val τ det x z h hD hk he hdi)
  have h2 : ∑ e, tcA A val S i e * (if tcPr A val τ det x z i (A.inv e) =
      tcPr A val τ det x z i d then 1 else 0) =
      tcA A val S i (A.inv d) + tcA A val S i (A.inv (τ i d)) :=
    tc_sum_two (fun e => val e ≠ i) (tcA A val S i)
      (fun e => tcPr A val τ det x z i (A.inv e) = tcPr A val τ det x z i d) (A.inv d)
      (A.inv (τ i d)) hab2 hf (fun e he => by
        have hinv : val (A.inv e) ≠ i := by rw [hF.inv_eq]; exact he
        rw [tcPr_eq_iff_k A val τ det x z h hD hk hinv hdi, dg_inv_eq_iff A, dg_inv_eq_iff A])
  unfold tcSumA
  simp only [mul_add, Finset.sum_add_distrib]
  rw [h1, h2]
  unfold tcPi
  ring

omit [Fintype V] in
/-- At a dart `b` replaced by a detour, the equations of `inl` give the pair sum of `b`. -/
theorem tcSumA_nk (h : A.Tours val τ) (hD : A.Detours val τ det x z) (hF : A.Flow val)
    (S : Finset ((Fin 3 × D) ⊕ (V × Fin 3))) {i : Fin 3} {b : D} (hb : val b ≠ i)
    (hk : ¬ A.Kept val τ det x i b) :
    tcSumA A val τ det x z S i (tcPr A val τ det x z i b) = tcPi A val S i b := by
  have hf : ∀ e, ¬ (val e ≠ i) → tcA A val S i e = 0 := fun e he => tcA_zero A val S he
  have h1 : ∑ e, tcA A val S i e * (if tcPr A val τ det x z i e = tcPr A val τ det x z i b
      then 1 else 0) = tcA A val S i b :=
    tc_sum_one (fun e => val e ≠ i) (tcA A val S i)
      (fun e => tcPr A val τ det x z i e = tcPr A val τ det x z i b) b hf
      (fun e he => tcPr_eq_iff_nk A val τ det x z h hD hk he hb)
  have h2 : ∑ e, tcA A val S i e * (if tcPr A val τ det x z i (A.inv e) =
      tcPr A val τ det x z i b then 1 else 0) = tcA A val S i (A.inv b) :=
    tc_sum_one (fun e => val e ≠ i) (tcA A val S i)
      (fun e => tcPr A val τ det x z i (A.inv e) = tcPr A val τ det x z i b) (A.inv b) hf
      (fun e he => by
        have hinv : val (A.inv e) ≠ i := by rw [hF.inv_eq]; exact he
        rw [tcPr_eq_iff_nk A val τ det x z h hD hk hinv hb, dg_inv_eq_iff A])
  unfold tcSumA
  simp only [mul_add, Finset.sum_add_distrib]
  rw [h1, h2]
  unfold tcPi
  rfl

omit [Fintype V] in
/-- The equations `inl` of a type `j` do not meet a used edge of another type. -/
theorem tcSumA_zero (hF : A.Flow val) (S : Finset ((Fin 3 × D) ⊕ (V × Fin 3))) {j : Fin 3}
    {q : Sym2 D} (hq : ∀ e, val e ≠ j → tcPr A val τ det x z j e ≠ q) :
    tcSumA A val τ det x z S j q = 0 := by
  unfold tcSumA
  apply Finset.sum_eq_zero
  intro e _
  by_cases hc : Sum.inl (j, e) ∈ S ∧ tcAct A val j e
  · have hA : tcA A val S j e = 1 := by
      unfold tcA
      split_ifs
      simp_all
    have hv : val e ≠ j := tcAct_ne A val hc.2
    have hv' : val (A.inv e) ≠ j := by rw [hF.inv_eq]; exact hv
    rw [hA, one_mul]
    simp [hq e hv, hq _ hv']
  · have hA : tcA A val S j e = 0 := by
      unfold tcA
      split_ifs
      simp_all
    rw [hA, zero_mul]

omit [Fintype D] in
/-- At a kept dart `d`, the equations `inr` of the detours do not meet the used edge. -/
theorem tcSumC_kept (h : A.Tours val τ) (hD : A.Detours val τ det x z)
    (S : Finset ((Fin 3 × D) ⊕ (V × Fin 3))) {i : Fin 3} {d : D} (hdi : val d ≠ i)
    (hk : A.Kept val τ det x i d) :
    tcSumC A val τ det x z S i (tcPr A val τ det x z i d) = 0 := by
  unfold tcSumC
  apply Finset.sum_eq_zero
  intro v _
  by_cases hdv : i ∈ det v
  · have hx : val (x v i) ≠ i := hD.x_val v i hdv
    have hne := kept_ne_detour A val τ det x z h hD hk hdv
    have h1 : ¬ (tcPr A val τ det x z i (x v i) = tcPr A val τ det x z i d) := fun hh => by
      rcases (tcPr_eq_iff_k A val τ det x z h hD hk hx hdi).1 hh with e | e
      · exact hne.1 e
      · exact hne.2 e
    have h2 : ¬ (tcPr A val τ det x z i (τ i (x v i)) = tcPr A val τ det x z i d) :=
      fun hh => by
        rcases (tcPr_eq_iff_k A val τ det x z h hD hk (h.val_ne i _ hx) hdi).1 hh with e | e
        · exact hne.2 ((h.invol i _ hx).symm.trans (congrArg (τ i) e))
        · exact hne.1 ((h.invol i _ hx).symm.trans ((congrArg (τ i) e).trans (h.invol i d hdi)))
    simp [h1, h2]
  · have hz : tcC det S i v = 0 := by
      unfold tcC
      rw [ite_eq_right_iff]
      exact fun hc => absurd hc.2 hdv
    rw [hz, zero_mul]

omit [Fintype D] in
/-- At a dart `b` replaced by a detour, the equations `inr` give the bit of the detour at `at b`. -/
theorem tcSumC_nk (h : A.Tours val τ) (hD : A.Detours val τ det x z)
    (S : Finset ((Fin 3 × D) ⊕ (V × Fin 3))) {i : Fin 3} {b : D}
    (hk : ¬ A.Kept val τ det x i b) (hb : val b ≠ i) :
    tcSumC A val τ det x z S i (tcPr A val τ det x z i b) = tcC det S i (A.at' b) := by
  obtain ⟨hdet, hxb⟩ := (not_kept_iff A val τ det x hb).1 hk
  unfold tcSumC
  rw [Finset.sum_eq_single (A.at' b)]
  · have hx : val (x (A.at' b) i) ≠ i := hD.x_val _ i hdet
    have hA : tcPr A val τ det x z i (x (A.at' b) i) = tcPr A val τ det x z i b ↔
        x (A.at' b) i = b := tcPr_eq_iff_nk A val τ det x z h hD hk hx hb
    have hB : tcPr A val τ det x z i (τ i (x (A.at' b) i)) = tcPr A val τ det x z i b ↔
        τ i (x (A.at' b) i) = b :=
      tcPr_eq_iff_nk A val τ det x z h hD hk (h.val_ne i _ hx) hb
    rcases hxb with e | e
    · have pA := hA.2 e.symm
      have pB : ¬ (tcPr A val τ det x z i (τ i (x (A.at' b) i)) = tcPr A val τ det x z i b) :=
        fun hh => h.ne i _ hx ((hB.1 hh).trans e)
      simp [pA, pB]
    · have pA : ¬ (tcPr A val τ det x z i (x (A.at' b) i) = tcPr A val τ det x z i b) :=
        fun hh => h.ne i _ hx ((hA.1 hh).trans e).symm
      have pB := hB.2 e.symm
      simp [pA, pB]
  · intro v' _ hv
    by_cases hdv : i ∈ det v'
    · have hx' : val (x v' i) ≠ i := hD.x_val v' i hdv
      have hA1 : ¬ (tcPr A val τ det x z i (x v' i) = tcPr A val τ det x z i b) := fun hh =>
        hv ((hD.x_at v' i hdv).symm.trans
          (congrArg A.at' ((tcPr_eq_iff_nk A val τ det x z h hD hk hx' hb).1 hh)))
      have hB1 : ¬ (tcPr A val τ det x z i (τ i (x v' i)) = tcPr A val τ det x z i b) :=
        fun hh => hv (((hD.x_at v' i hdv).symm.trans (h.at_eq i _ hx').symm).trans
          (congrArg A.at' ((tcPr_eq_iff_nk A val τ det x z h hD hk
            (h.val_ne i _ hx') hb).1 hh)))
      simp [hA1, hB1]
    · have hz : tcC det S i v' = 0 := by
        unfold tcC
        rw [ite_eq_right_iff]
        exact fun hc => absurd hc.2 hdv
      rw [hz, zero_mul]
  · intro hn
    exact absurd (Finset.mem_univ _) hn

omit [Fintype D] in
/-- The equations `inr` of a type `j` do not meet a used edge of another type. -/
theorem tcSumC_zero (h : A.Tours val τ) (hD : A.Detours val τ det x z)
    (S : Finset ((Fin 3 × D) ⊕ (V × Fin 3))) {j : Fin 3} {q : Sym2 D}
    (hq : ∀ e, val e ≠ j → tcPr A val τ det x z j e ≠ q) :
    tcSumC A val τ det x z S j q = 0 := by
  unfold tcSumC
  apply Finset.sum_eq_zero
  intro v _
  by_cases hc : Sum.inr (v, j) ∈ S ∧ j ∈ det v
  · have hx : val (x v j) ≠ j := hD.x_val v j hc.2
    have hx' : val (τ j (x v j)) ≠ j := h.val_ne j _ hx
    have h1 : tcC det S j v = 1 := by
      unfold tcC
      simp [hc]
    rw [h1, one_mul]
    simp [hq _ hx, hq _ hx']
  · have hz : tcC det S j v = 0 := by
      unfold tcC
      rw [ite_eq_right_iff]
      exact fun h' => absurd h' hc
    rw [hz, zero_mul]

omit [Fintype V] in
/-- The `inl` equations at `(j, e)` contribute the bit of `(j, e)` times its two used edges. -/
theorem tc_pw_inl (S : Finset ((Fin 3 × D) ⊕ (V × Fin 3))) (q : Sym2 D) (j : Fin 3) (e : D) :
    (if Sum.inl (j, e) ∈ S then
        (if tcU A val τ det x z (Sum.inl (j, e)) = q then (1 : ZMod 2) else 0) +
          (if tcW A val τ det x z (Sum.inl (j, e)) = q then 1 else 0)
      else 0) =
      tcA A val S j e * ((if tcPr A val τ det x z j e = q then 1 else 0) +
        (if tcPr A val τ det x z j (A.inv e) = q then 1 else 0)) := by
  by_cases hS : Sum.inl (j, e) ∈ S
  · by_cases ha : tcAct A val j e
    · have hA : tcA A val S j e = 1 := by
        unfold tcA
        simp [hS, ha]
      rw [hA, one_mul]
      simp [tcU, tcW, hS, ha]
      by_cases hq : tcPr A val τ det x z j e = q <;> simp [hq]
    · have hA : tcA A val S j e = 0 := by
        unfold tcA
        simp [ha]
      have hW : tcW A val τ det x z (Sum.inl (j, e)) = tcU A val τ det x z (Sum.inl (j, e)) := by
        simp [tcU, tcW, ha]
      rw [hA, zero_mul]
      simp only [hS, ↓reduceIte, hW]
      exact tc_two_same _
  · have hA : tcA A val S j e = 0 := by
      unfold tcA
      simp [hS]
    rw [hA, zero_mul]
    simp [hS]

omit [Fintype V] in
/-- The `inr` equations at `(v, j)` contribute the bit of `(v, j)` times its two used edges. -/
theorem tc_pw_inr (S : Finset ((Fin 3 × D) ⊕ (V × Fin 3))) (q : Sym2 D) (j : Fin 3) (v : V) :
    (if Sum.inr (v, j) ∈ S then
        (if tcU A val τ det x z (Sum.inr (v, j)) = q then (1 : ZMod 2) else 0) +
          (if tcW A val τ det x z (Sum.inr (v, j)) = q then 1 else 0)
      else 0) =
      tcC det S j v * ((if tcPr A val τ det x z j (x v j) = q then 1 else 0) +
        (if tcPr A val τ det x z j (τ j (x v j)) = q then 1 else 0)) := by
  by_cases hS : Sum.inr (v, j) ∈ S
  · by_cases hd : j ∈ det v
    · have hC : tcC det S j v = 1 := by
        unfold tcC
        simp [hS, hd]
      rw [hC, one_mul]
      simp [tcU, tcW, hS, hd]
      by_cases hq : tcPr A val τ det x z j (x v j) = q <;> simp [hq]
    · have hC : tcC det S j v = 0 := by
        unfold tcC
        simp [hd]
      have hW : tcW A val τ det x z (Sum.inr (v, j)) = tcU A val τ det x z (Sum.inr (v, j)) := by
        simp [tcU, tcW, hd]
      rw [hC, zero_mul]
      simp only [hS, ↓reduceIte, hW]
      exact tc_two_same _
  · have hC : tcC det S j v = 0 := by
      unfold tcC
      simp [hS]
    rw [hC, zero_mul]
    simp [hS]

/-- The sum of the parity identity over all equations, split by type. -/
theorem tc_split_full (S : Finset ((Fin 3 × D) ⊕ (V × Fin 3))) (q : Sym2 D) :
    ∑ p, (if p ∈ S then (if tcU A val τ det x z p = q then (1 : ZMod 2) else 0) +
      (if tcW A val τ det x z p = q then 1 else 0) else 0) =
      ∑ j, tcSumA A val τ det x z S j q + ∑ j, tcSumC A val τ det x z S j q := by
  rw [Fintype.sum_sum_type]
  congr 1
  · simp only [Fintype.sum_prod_type, tc_pw_inl, tcSumA]
  · simp only [Fintype.sum_prod_type, tc_pw_inr, tcSumC]
    exact Finset.sum_comm

/-- The parity identity at a used edge of type `i`: only the equations of type `i` remain. -/
theorem tc_split (h : A.Tours val τ) (hD : A.Detours val τ det x z) (hF : A.Flow val)
    (S : Finset ((Fin 3 × D) ⊕ (V × Fin 3))) (i : Fin 3) (q : Sym2 D)
    (hq : ∀ j e, val e ≠ j → tcPr A val τ det x z j e = q → j = i) :
    ∑ p, (if p ∈ S then (if tcU A val τ det x z p = q then (1 : ZMod 2) else 0) +
      (if tcW A val τ det x z p = q then 1 else 0) else 0) =
      tcSumA A val τ det x z S i q + tcSumC A val τ det x z S i q := by
  rw [tc_split_full A val τ det x z S q, ← Finset.sum_add_distrib, Finset.sum_eq_single i]
  · intro j _ hji
    have hz1 : tcSumA A val τ det x z S j q = 0 :=
      tcSumA_zero A val τ det x z hF S (fun e he heq => hji (hq j e he heq))
    have hz2 : tcSumC A val τ det x z S j q = 0 :=
      tcSumC_zero A val τ det x z h hD S (fun e he heq => hji (hq j e he heq))
    rw [hz1, hz2, add_zero]
  · intro hn
    exact absurd (Finset.mem_univ i) hn

omit [Fintype V] in
/-- The bit of an `inl` equation in the sum over `tcB`. -/
theorem tc_pw_B_inl (S : Finset ((Fin 3 × D) ⊕ (V × Fin 3))) (j : Fin 3) (e : D) :
    (if Sum.inl (j, e) ∈ S then tcB A val det (Sum.inl (j, e)) else 0) = tcA A val S j e := by
  by_cases hS : Sum.inl (j, e) ∈ S <;> by_cases ha : tcAct A val j e <;>
    simp [tcB, tcA, hS, ha]

omit [Fintype V] in
/-- The bit of an `inr` equation in the sum over `tcB`. -/
theorem tc_pw_B_inr (S : Finset ((Fin 3 × D) ⊕ (V × Fin 3))) (v : V) (j : Fin 3) :
    (if Sum.inr (v, j) ∈ S then tcB A val det (Sum.inr (v, j)) else 0) = tcC det S j v := by
  by_cases hS : Sum.inr (v, j) ∈ S <;> by_cases hd : j ∈ det v <;>
    simp [tcB, tcC, hS, hd]

/-- At a kept dart, the parity identity gives equal pair sums at `d` and `τ d`. -/
theorem tc_K (h : A.Tours val τ) (hD : A.Detours val τ det x z) (hF : A.Flow val)
    (S : Finset ((Fin 3 × D) ⊕ (V × Fin 3))) {i : Fin 3} {d : D} (hdi : val d ≠ i)
    (hk : A.Kept val τ det x i d)
    (h0 : tcSumA A val τ det x z S i (tcPr A val τ det x z i d) +
      tcSumC A val τ det x z S i (tcPr A val τ det x z i d) = 0) :
    tcPi A val S i d = tcPi A val S i (τ i d) := by
  rw [tcSumA_kept A val τ det x z h hD hF S hdi hk, tcSumC_kept A val τ det x z h hD S hdi hk,
    add_zero] at h0
  exact tc_zmod_add_zero _ _ h0

/-- At a dart replaced by a detour, the parity identity gives the pair sum of `b` as the bit
of the detour at `at b`. -/
theorem tc_N (h : A.Tours val τ) (hD : A.Detours val τ det x z) (hF : A.Flow val)
    (S : Finset ((Fin 3 × D) ⊕ (V × Fin 3))) {i : Fin 3} {b : D} (hb : val b ≠ i)
    (hk : ¬ A.Kept val τ det x i b)
    (h0 : tcSumA A val τ det x z S i (tcPr A val τ det x z i b) +
      tcSumC A val τ det x z S i (tcPr A val τ det x z i b) = 0) :
    tcPi A val S i b = tcC det S i (A.at' b) := by
  rw [tcSumA_nk A val τ det x z h hD hF S hb hk, tcSumC_nk A val τ det x z h hD S hk hb] at h0
  exact tc_zmod_add_zero _ _ h0

/-- The parity hypothesis of the solvability system, written as a sum over `ZMod 2`. -/
theorem tc_hpar (S : Finset ((Fin 3 × D) ⊕ (V × Fin 3)))
    (hS : ∀ q, Even ((S.filter fun p => tcU A val τ det x z p = q).card +
      (S.filter fun p => tcW A val τ det x z p = q).card)) (q : Sym2 D) :
    ∑ p, (if p ∈ S then (if tcU A val τ det x z p = q then (1 : ZMod 2) else 0) +
      (if tcW A val τ det x z p = q then 1 else 0) else 0) = 0 := by
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_add_distrib, Finset.sum_boole,
    Finset.sum_boole, ← Nat.cast_add]
  exact ZMod.natCast_eq_zero_iff_even.2 (hS q)

/-- For one type `i`, the equations of type `i` have an even number of solutions. -/
theorem tc_type_zero (h : A.Tours val τ) (hD : A.Detours val τ det x z) (hF : A.Flow val)
    {ord : V → ℕ} (hc : A.Correction val τ ord det) (S : Finset ((Fin 3 × D) ⊕ (V × Fin 3)))
    (hpar : ∀ q, ∑ p, (if p ∈ S then (if tcU A val τ det x z p = q then (1 : ZMod 2) else 0) +
      (if tcW A val τ det x z p = q then 1 else 0) else 0) = 0) (i : Fin 3) :
    ∑ e, tcA A val S i e + ∑ v, tcC det S i v = 0 := by
  have h0 : ∀ b, val b ≠ i → tcSumA A val τ det x z S i (tcPr A val τ det x z i b) +
      tcSumC A val τ det x z S i (tcPr A val τ det x z i b) = 0 := by
    intro b hb
    have hq : ∀ j e, val e ≠ j → tcPr A val τ det x z j e = tcPr A val τ det x z i b → j = i :=
      fun j e he heq => (tcPr_type A val τ det x z hD hb he heq.symm).symm
    rw [← tc_split A val τ det x z h hD hF S i _ hq]
    exact hpar _
  have hτ : ∀ d, val d ≠ i → tcPi A val S i d = tcPi A val S i (τ i d) := by
    intro d hd
    by_cases hk : A.Kept val τ det x i d
    · exact tc_K A val τ det x z h hD hF S hd hk (h0 d hd)
    · have hτd : val (τ i d) ≠ i := h.val_ne i d hd
      have e1 := tc_N A val τ det x z h hD hF S hd hk (h0 d hd)
      have e2 := tc_N A val τ det x z h hD hF S hτd (nk_tau A val τ det x z h hD hk hd)
        (h0 (τ i d) hτd)
      rw [e1, e2, h.at_eq i d hd]
  obtain ⟨T, hTdef⟩ : ∃ T : Finset D, T = Finset.univ.filter (fun d => tcPi A val S i d = 1) :=
    ⟨_, rfl⟩
  have hmem : ∀ d, d ∈ T ↔ tcPi A val S i d = 1 := fun d => by rw [hTdef]; simp
  have hTcl : A.TourClosed val τ i T := by
    refine ⟨fun d hd => tcPi_val A val hF S ((hmem d).1 hd), fun d => ?_, fun d hd => ?_⟩
    · rw [hmem, hmem, tcPi_inv A val S i d]
    · rw [hmem, hmem, hτ d hd]
  have hcount : T.card = 2 * ∑ d, (tcA A val S i d).val := by
    have hpair : ∀ d, (if tcPi A val S i d = 1 then 1 else 0 : ℕ) =
        (tcA A val S i d).val + (tcA A val S i (A.inv d)).val := fun d =>
      tc_zmod_pair (tcA A val S i d) (tcA A val S i (A.inv d)) (fun hh =>
        tcAct_not_both A val i d ⟨tcA_one A val S hh.1, tcA_one A val S hh.2⟩)
    have hinv : ∑ d, (tcA A val S i (A.inv d)).val = ∑ d, (tcA A val S i d).val :=
      Equiv.sum_comp (Function.Involutive.toPerm A.inv A.inv_inv) (fun d => (tcA A val S i d).val)
    rw [hTdef, Finset.card_filter, Finset.sum_congr rfl (fun d _ => hpair d),
      Finset.sum_add_distrib, hinv]
    ring
  have hEv : ∀ v, i ∈ det v → ((∃ d ∈ T, A.at' d = v) ↔ tcC det S i v = 1) := by
    intro v hdet
    have hxT : tcPi A val S i (x v i) = tcC det S i v := by
      have e := tc_N A val τ det x z h hD hF S (hD.x_val v i hdet)
        (not_kept_of_det A val τ det x z h hD hdet (Or.inl rfl)) (h0 (x v i) (hD.x_val v i hdet))
      rwa [hD.x_at v i hdet] at e
    have hxmem : x v i ∈ T ↔ tcC det S i v = 1 := by rw [hmem, hxT]
    constructor
    · rintro ⟨d, hdT, hat⟩
      have hiff := h.euler i T hTcl d (x v i) (by rw [hat, hD.x_at v i hdet])
        (hTcl.1 d hdT) (hD.x_val v i hdet)
      exact hxmem.1 (hiff.1 hdT)
    · intro hC
      exact ⟨x v i, hxmem.2 hC, hD.x_at v i hdet⟩
  have hfilt : (Finset.univ.filter fun v => i ∈ det v ∧ ∃ d ∈ T, A.at' d = v).card =
      ∑ v, (tcC det S i v).val := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hdet : i ∈ det v
    · simp only [hdet, true_and, hEv v hdet]
      exact tc_zmod_val _
    · have hz : tcC det S i v = 0 := by
        unfold tcC
        rw [ite_eq_right_iff]
        exact fun hh => absurd hh.2 hdet
      simp [hdet, hz]
  have hev := hc.parity i T hTcl
  rw [hcount, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2), hfilt] at hev
  have h2 := ZMod.natCast_eq_zero_iff_even.2 hev
  have e1 : ((∑ e, (tcA A val S i e).val : ℕ) : ZMod 2) = ∑ e, tcA A val S i e := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun e _ => ZMod.natCast_zmod_val _
  have e2 : ((∑ v, (tcC det S i v).val : ℕ) : ZMod 2) = ∑ v, tcC det S i v := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun v _ => ZMod.natCast_zmod_val _
  rw [Nat.cast_add, e1, e2] at h2
  exact h2

/-- The solvability hypothesis: every family of equations with even incidences has even
right-hand side, so the parity of the active equations of each type is even. -/
theorem tc_parity (h : A.Tours val τ) (hF : A.Flow val) {ord : V → ℕ}
    (hc : A.Correction val τ ord det) (hD : A.Detours val τ det x z) :
    ∀ S : Finset ((Fin 3 × D) ⊕ (V × Fin 3)),
      (∀ q, Even ((S.filter fun p => tcU A val τ det x z p = q).card +
        (S.filter fun p => tcW A val τ det x z p = q).card)) →
      ∑ p ∈ S, tcB A val det p = 0 := by
  intro S hS
  have hsum : ∑ p ∈ S, tcB A val det p = ∑ p, (if p ∈ S then tcB A val det p else 0) := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, tc_pw_B_inl, tc_pw_B_inr]
  have hcomm : ∑ v : V, ∑ j : Fin 3, tcC det S j v = ∑ j : Fin 3, ∑ v : V, tcC det S j v :=
    Finset.sum_comm
  rw [hcomm, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ =>
    tc_type_zero A val τ det x z h hD hF hc S (tc_hpar A val τ det x z S hS) i

end Parity

























section Main

/-- Paper `sec:r-graphs`: the colouring of the used edges by the classes and the solution bits. -/
theorem exists_isPartial_tours {val : D → Fin 3} {τ : Fin 3 → D → D} (hF : A.Flow val)
    (h : A.Tours val τ) {ord : V → ℕ} {det : V → Finset (Fin 3)} (hc : A.Correction val τ ord det)
    {x z : V → Fin 3 → D} (hD : A.Detours val τ det x z) {κ : Fin 3 → V → ZMod 2}
    (hκ : A.TourClasses val det z κ) :
    ∃ f, A.IsPartial (fun q => ∃ i, A.Used val τ det x z i q) 6 f := by
  obtain ⟨c, hc'⟩ :=
    MECD.CubicLine.exists_solution (tcU A val τ det x z) (tcW A val τ det x z) (tcB A val det)
    (tc_parity A val τ det x z h hF hc hD)
  refine ⟨fun q => (tcCls A val τ det x z κ q, decide (c q = 1)), ?_, ?_, ?_⟩
  · rintro q - ⟨i, hi⟩
    obtain ⟨e, he, rfl⟩ := used_rep A val τ det x z h hD hi
    show tcCls A val τ det x z κ (tcPr A val τ det x z i e) < 6
    rw [tcCls_pr A val τ det x z h hD κ he]
    have h1 := ZMod.val_lt (κ i (A.at' e))
    have h2 := i.isLt
    omega
  · intro d q q' hS hS' hP hP' hne hcls
    obtain ⟨p, hp, hpq⟩ := tc_sep A val τ det x z h hD hF κ hκ hS hS' hP hP' hne hcls
    have hsum : c q + c q' = 1 := by
      have hcp := hc' p
      rw [hp] at hcp
      rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at hcp; exact hcp
      · rw [h1, h2, add_comm] at hcp; exact hcp
    exact tc_zmod2 _ _ hsum
  · intro d q hS hP
    obtain ⟨q', hS', hP', hne, hcls⟩ := tc_part A val τ det x z h hD hF κ hκ hS hP
    exact ⟨q', hS', hP', hne, hcls⟩

end Main

end MECD.RLine
