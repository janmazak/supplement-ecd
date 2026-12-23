module

public import MECD.RLineDefs

@[expose] public section

/-! Combining partial colourings, and colouring the local cycles. -/

namespace MECD.RLine

variable {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] (A : DG V D)

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- Partial colourings of two disjoint parts combine with separate colours. -/
theorem IsPartial.combine {P Q : Sym2 D → Prop} {k l : ℕ} {f g : Sym2 D → ℕ × Bool}
    (hf : A.IsPartial P k f) (hg : A.IsPartial Q l g) (hPQ : ∀ q, P q → ¬ Q q) :
    ∃ h, A.IsPartial (fun q => P q ∨ Q q) (k + l) h := by
  classical
  refine ⟨fun q => if P q then f q else (k + (g q).1, (g q).2), ⟨?_, ?_, ?_⟩⟩
  · intro q hq hpq
    replace hpq : P q ∨ Q q := hpq
    by_cases hp : P q
    · rw [ite_eq_left hp]
      exact Nat.lt_of_lt_of_le (hf.lt q hq hp) (Nat.le_add_right k l)
    · rw [ite_eq_right hp]
      have hQ : Q q := hpq.resolve_left hp
      have := hg.lt q hq hQ
      show k + (g q).1 < k + l
      omega
  · intro d q q' hq hq' hpq hpq' hne heq
    replace hpq : P q ∨ Q q := hpq
    replace hpq' : P q' ∨ Q q' := hpq'
    by_cases hp : P q <;> by_cases hp' : P q'
    · rw [ite_eq_left hp, ite_eq_left hp'] at heq
      rw [ite_eq_left hp, ite_eq_left hp']
      exact hf.sep d q q' hq hq' hp hp' hne heq
    · exfalso
      have hQ' : Q q' := hpq'.resolve_left hp'
      rw [ite_eq_left hp, ite_eq_right hp'] at heq
      have heq' : (f q).1 = k + (g q').1 := heq
      have := hf.lt q hq.1 hp
      omega
    · exfalso
      have hQ : Q q := hpq.resolve_left hp
      rw [ite_eq_right hp, ite_eq_left hp'] at heq
      have heq' : k + (g q).1 = (f q').1 := heq
      have := hf.lt q' hq'.1 hp'
      omega
    · have hQ : Q q := hpq.resolve_left hp
      have hQ' : Q q' := hpq'.resolve_left hp'
      rw [ite_eq_right hp, ite_eq_right hp'] at heq
      rw [ite_eq_right hp, ite_eq_right hp']
      have heq' : (g q).1 = (g q').1 := by
        have h1 : k + (g q).1 = k + (g q').1 := heq
        omega
      exact hg.sep d q q' hq hq' hQ hQ' hne heq'
  · intro d q hq hpq
    replace hpq : P q ∨ Q q := hpq
    rcases hpq with hp | hQ
    · obtain ⟨q', hq', hp', hne, heq⟩ := hf.part d q hq hp
      refine ⟨q', hq', Or.inl hp', hne, ?_⟩
      rw [ite_eq_left hp, ite_eq_left hp']
      exact heq
    · have hp : ¬ P q := fun hp => hPQ q hp hQ
      obtain ⟨q', hq', hQ', hne, heq⟩ := hg.part d q hq hQ
      have hp' : ¬ P q' := fun hp' => hPQ q' hp' hQ'
      refine ⟨q', hq', Or.inr hQ', hne, ?_⟩
      rw [ite_eq_right hp, ite_eq_right hp']
      show k + (g q').1 = k + (g q).1
      rw [heq]

/-- Edges of the cycle through a list are pairs of entries of the list. -/
private theorem mem_zipWith_pair {X : Type*} :
    ∀ (l l' : List X) {q : Sym2 X}, q ∈ List.zipWith (fun a b => s(a, b)) l l' →
      ∃ a ∈ l, ∃ b ∈ l', q = s(a, b)
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: l, b :: l', q, h => by
    rw [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, by simp, b, by simp, rfl⟩
    · obtain ⟨x, hx, y, hy, rfl⟩ := mem_zipWith_pair l l' h
      exact ⟨x, by simp [hx], y, by simp [hy], rfl⟩

/-- The darts of an edge of a cycle lie on the cycle. -/
private theorem mem_of_mem_cycEdges {X : Type*} [DecidableEq X] {l : List X} {q : Sym2 X}
    (h : q ∈ cycEdges l) {x : X} (hx : x ∈ q) : x ∈ l := by
  have h' : q ∈ List.zipWith (fun a b => s(a, b)) l (l.rotate 1) := Multiset.mem_coe.1 h
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_zipWith_pair l _ h'
  rcases Sym2.mem_iff.1 hx with rfl | rfl
  · exact ha
  · exact List.mem_rotate.1 hb

/-- The edges of a list of cycles are the union of the edges of its members. -/
theorem mem_allCycEdges_iff {X : Type*} [DecidableEq X] (L : List (List X))
    (q : Sym2 X) : q ∈ allCycEdges L ↔ ∃ l ∈ L, q ∈ cycEdges l := by
  induction L with
  | nil => simp [allCycEdges]
  | cons a L ih =>
    have hsplit : allCycEdges (a :: L) = cycEdges a + allCycEdges L := by
      simp [allCycEdges]
    rw [hsplit, Multiset.mem_add]
    constructor
    · rintro (h | h)
      · exact ⟨a, by simp, h⟩
      · obtain ⟨l, hl, hq⟩ := ih.1 h
        exact ⟨l, by simp [hl], hq⟩
    · rintro ⟨l, hl, hq⟩
      rcases List.mem_cons.1 hl with hla | hl
      · rw [hla] at hq
        exact Or.inl hq
      · exact Or.inr (ih.2 ⟨l, hl, hq⟩)

/-- Distinct cycles of a family with no repeated edge share no edge. -/
theorem eq_of_mem_allCycEdges {X : Type*} [DecidableEq X] :
    ∀ (L : List (List X)), (allCycEdges L).Nodup → ∀ l ∈ L, ∀ l' ∈ L, ∀ q : Sym2 X,
      q ∈ cycEdges l → q ∈ cycEdges l' → l = l'
  | [], _, _, hl, _, _, _, _, _ => by simp at hl
  | a :: L, hn, l, hl, l', hl', q, hq, hq' => by
    have hsplit : allCycEdges (a :: L) = cycEdges a + allCycEdges L := by
      simp [allCycEdges]
    rw [hsplit, Multiset.nodup_add] at hn
    obtain ⟨-, hnL, hdisj⟩ := hn
    rcases List.mem_cons.1 hl with hla | hl1 <;> rcases List.mem_cons.1 hl' with hla' | hl2
    · rw [hla, hla']
    · subst hla
      exact absurd ((mem_allCycEdges_iff L q).2 ⟨l', hl2, hq'⟩)
        (Multiset.disjoint_left.1 hdisj hq)
    · subst hla'
      exact absurd ((mem_allCycEdges_iff L q).2 ⟨l, hl1, hq⟩)
        (Multiset.disjoint_left.1 hdisj hq')
    · exact eq_of_mem_allCycEdges L hnL l hl1 l' hl2 q hq hq'

omit [Fintype V] [DecidableEq V] [Fintype D] in
/-- Two local cycles through a common edge of the line graph are equal. -/
private theorem DG.LocalCycles.cyc_eq {P : Sym2 D → Prop} {cyc : V → List (List D)}
    (h : A.LocalCycles P cyc) {v w : V} {l l' : List D} (hl : l ∈ cyc v) (hl' : l' ∈ cyc w)
    {q : Sym2 D} (hq : q ∈ cycEdges l) (hq' : q ∈ cycEdges l') : l = l' := by
  obtain ⟨a, ha⟩ : ∃ a, a ∈ q := by
    induction q using Sym2.ind with
    | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
  have hv : A.at' a = v := ((h.mem_iff v q).1 ((mem_allCycEdges_iff _ _).2 ⟨l, hl, hq⟩)).2.1 a ha
  have hw : A.at' a = w := ((h.mem_iff w q).1 ((mem_allCycEdges_iff _ _).2 ⟨l', hl', hq'⟩)).2.1 a ha
  have hvw : v = w := hv.symm.trans hw
  subst hvw
  exact eq_of_mem_allCycEdges (cyc v) (h.edges_nodup v) l hl l' hl' q hq hq'

/-- A cycle of length 4 or 6 has a bit on its edges such that the two edges through each of its
darts get different bits. -/
theorem exists_cycle_bit {X : Type*} [DecidableEq X] (l : List X) (hn : l.Nodup)
    (hl : l.length = 4 ∨ l.length = 6) :
    ∃ bit : Sym2 X → Bool, ∀ x ∈ l, ∃ q1 q2 : Sym2 X, q1 ≠ q2 ∧
      (∀ q, (q ∈ cycEdges l ∧ x ∈ q) ↔ (q = q1 ∨ q = q2)) ∧ bit q1 ≠ bit q2 := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, l⟩⟩⟩⟩⟩⟩⟩
  · simp at hl
  · simp at hl
  · simp at hl
  · simp at hl
  · simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      and_true, not_false_eq_true, and_self] at hn
    obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := hn
    have hba := Ne.symm hab
    have hca := Ne.symm hac
    have hda := Ne.symm had
    have hcb := Ne.symm hbc
    have hdb := Ne.symm hbd
    have hdc := Ne.symm hcd
    refine ⟨fun q => decide (q = s(b, c) ∨ q = s(d, a)), ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx | hx | hx <;> rw [hx]
    · refine ⟨s(a, b), s(d, a), ?_, ?_, ?_⟩
      · simp_all
      · intro q
        constructor
        · rintro ⟨hq, hm⟩
          simp [cycEdges] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> simp_all [Sym2.mem_iff]
        · rintro (rfl | rfl) <;> simp [cycEdges]
      · simp_all
    · refine ⟨s(a, b), s(b, c), ?_, ?_, ?_⟩
      · simp_all
      · intro q
        constructor
        · rintro ⟨hq, hm⟩
          simp [cycEdges] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> simp_all [Sym2.mem_iff]
        · rintro (rfl | rfl) <;> simp [cycEdges]
      · simp_all
    · refine ⟨s(b, c), s(c, d), ?_, ?_, ?_⟩
      · simp_all
      · intro q
        constructor
        · rintro ⟨hq, hm⟩
          simp [cycEdges] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> simp_all [Sym2.mem_iff]
        · rintro (rfl | rfl) <;> simp [cycEdges]
      · simp_all
    · refine ⟨s(c, d), s(d, a), ?_, ?_, ?_⟩
      · simp_all
      · intro q
        constructor
        · rintro ⟨hq, hm⟩
          simp [cycEdges] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> simp_all [Sym2.mem_iff]
        · rintro (rfl | rfl) <;> simp [cycEdges]
      · simp_all
  · simp at hl
  · simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      and_true, not_false_eq_true, and_self] at hn
    obtain ⟨⟨hab, hac, had, hae, haf⟩, ⟨hbc, hbd, hbe, hbf⟩, ⟨hcd, hce, hcf⟩, ⟨hde, hdf⟩,
      hef⟩ := hn
    have hba := Ne.symm hab
    have hca := Ne.symm hac
    have hda := Ne.symm had
    have hea := Ne.symm hae
    have hfa := Ne.symm haf
    have hcb := Ne.symm hbc
    have hdb := Ne.symm hbd
    have heb := Ne.symm hbe
    have hfb := Ne.symm hbf
    have hdc := Ne.symm hcd
    have hec := Ne.symm hce
    have hfc := Ne.symm hcf
    have hed := Ne.symm hde
    have hfd := Ne.symm hdf
    have hfe := Ne.symm hef
    refine ⟨fun q => decide (q = s(b, c) ∨ q = s(d, e) ∨ q = s(f, a)), ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx | hx | hx | hx | hx <;> rw [hx]
    · refine ⟨s(a, b), s(f, a), ?_, ?_, ?_⟩
      · simp_all
      · intro q
        constructor
        · rintro ⟨hq, hm⟩
          simp [cycEdges] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [Sym2.mem_iff]
        · rintro (rfl | rfl) <;> simp [cycEdges]
      · simp_all
    · refine ⟨s(a, b), s(b, c), ?_, ?_, ?_⟩
      · simp_all
      · intro q
        constructor
        · rintro ⟨hq, hm⟩
          simp [cycEdges] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [Sym2.mem_iff]
        · rintro (rfl | rfl) <;> simp [cycEdges]
      · simp_all
    · refine ⟨s(b, c), s(c, d), ?_, ?_, ?_⟩
      · simp_all
      · intro q
        constructor
        · rintro ⟨hq, hm⟩
          simp [cycEdges] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [Sym2.mem_iff]
        · rintro (rfl | rfl) <;> simp [cycEdges]
      · simp_all
    · refine ⟨s(c, d), s(d, e), ?_, ?_, ?_⟩
      · simp_all
      · intro q
        constructor
        · rintro ⟨hq, hm⟩
          simp [cycEdges] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [Sym2.mem_iff]
        · rintro (rfl | rfl) <;> simp [cycEdges]
      · simp_all
    · refine ⟨s(d, e), s(e, f), ?_, ?_, ?_⟩
      · simp_all
      · intro q
        constructor
        · rintro ⟨hq, hm⟩
          simp [cycEdges] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [Sym2.mem_iff]
        · rintro (rfl | rfl) <;> simp [cycEdges]
      · simp_all
    · refine ⟨s(e, f), s(f, a), ?_, ?_, ?_⟩
      · simp_all
      · intro q
        constructor
        · rintro ⟨hq, hm⟩
          simp [cycEdges] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [Sym2.mem_iff]
        · rintro (rfl | rfl) <;> simp [cycEdges]
      · simp_all
  · simp at hl

omit [Fintype V] [DecidableEq V] [Fintype D] in
/-- Meeting of cycles through two edges that share a dart of the line graph. -/
private theorem DG.meets_of_star {l l' : List D} {d : D} {q q' : Sym2 D} (hq : A.Star d q)
    (hq' : A.Star d q') (hl : q ∈ cycEdges l) (hl' : q' ∈ cycEdges l') : A.Meets l l' := by
  rcases hq.2 with hd | hd <;> rcases hq'.2 with hd' | hd'
  · exact ⟨d, mem_of_mem_cycEdges hl hd, Or.inl (mem_of_mem_cycEdges hl' hd')⟩
  · exact ⟨d, mem_of_mem_cycEdges hl hd, Or.inr (mem_of_mem_cycEdges hl' hd')⟩
  · exact ⟨A.inv d, mem_of_mem_cycEdges hl hd, Or.inr (by
      rw [A.inv_inv]; exact mem_of_mem_cycEdges hl' hd')⟩
  · exact ⟨A.inv d, mem_of_mem_cycEdges hl hd, Or.inl (mem_of_mem_cycEdges hl' hd')⟩

/-- Greedy colouring of a finite set along a rank function, for sets with few earlier
neighbours. -/
private theorem exists_greedy_aux {ι : Type*} [DecidableEq ι] (R : ι → ι → Prop)
    [DecidableRel R] (hR : ∀ a b, R a b → R b a) (rk : ι → ℕ) (k : ℕ) (s : Finset ι) :
    (∀ a ∈ s, (s.filter fun b => b ≠ a ∧ R a b ∧ rk b ≤ rk a).card < k) →
      ∃ col : ι → ℕ, (∀ a ∈ s, col a < k) ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → R a b → col a ≠ col b := by
  refine Finset.induction_on_max_value rk s ?_ ?_
  · intro _
    exact ⟨fun _ => 0, by simp, by simp⟩
  · intro a s has hrk ih hcount
    have mono : ∀ x : ι, ∀ t t' : Finset ι, t ⊆ t' →
        (t.filter fun b => b ≠ x ∧ R x b ∧ rk b ≤ rk x).card ≤
          (t'.filter fun b => b ≠ x ∧ R x b ∧ rk b ≤ rk x).card := by
      intro x t t' htt'
      apply Finset.card_le_card
      intro y hy
      simp only [Finset.mem_filter] at hy ⊢
      exact ⟨htt' hy.1, hy.2⟩
    have hs : ∀ x ∈ s, (s.filter fun b => b ≠ x ∧ R x b ∧ rk b ≤ rk x).card < k := by
      intro x hx
      exact lt_of_le_of_lt (mono x s (insert a s) (Finset.subset_insert a s))
        (hcount x (Finset.mem_insert_of_mem hx))
    obtain ⟨col, hcol1, hcol2⟩ := ih hs
    -- the colours of the neighbours of `a` in `s`
    have hT : ((s.filter fun b => R a b).image col).card < k := by
      have hsub : s.filter (fun b => R a b) ⊆ (insert a s).filter
          (fun b => b ≠ a ∧ R a b ∧ rk b ≤ rk a) := by
        intro b hb
        rw [Finset.mem_filter] at hb
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_insert_of_mem hb.1, ?_, hb.2, hrk b hb.1⟩
        rintro rfl
        exact has hb.1
      calc ((s.filter fun b => R a b).image col).card
          ≤ (s.filter fun b => R a b).card := Finset.card_image_le
        _ ≤ ((insert a s).filter fun b => b ≠ a ∧ R a b ∧ rk b ≤ rk a).card :=
            Finset.card_le_card hsub
        _ < k := hcount a (Finset.mem_insert_self a s)
    obtain ⟨c, hc, hcT⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := (s.filter fun b => R a b).image col) (t := Finset.range k)
      (by rw [Finset.card_range]; exact hT)
    have hck : c < k := Finset.mem_range.1 hc
    refine ⟨fun x => if x = a then c else col x, ?_, ?_⟩
    · intro x hx
      show (if x = a then c else col x) < k
      rcases Finset.mem_insert.1 hx with hxa | hxs
      · rw [ite_eq_left hxa]
        exact hck
      · have hxa : x ≠ a := fun h' => has (h' ▸ hxs)
        rw [ite_eq_right hxa]
        exact hcol1 x hxs
    · intro x hx y hy hxy hR'
      show (if x = a then c else col x) ≠ (if y = a then c else col y)
      rcases Finset.mem_insert.1 hx with hxa | hxs <;>
        rcases Finset.mem_insert.1 hy with hya | hys
      · exact absurd (hxa.trans hya.symm) hxy
      · have hya' : y ≠ a := fun h' => has (h' ▸ hys)
        rw [ite_eq_left hxa, ite_eq_right hya']
        intro heq
        exact hcT (Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨hys, by rw [← hxa]; exact hR'⟩,
          heq.symm⟩)
      · have hxa' : x ≠ a := fun h' => has (h' ▸ hxs)
        rw [ite_eq_right hxa', ite_eq_left hya]
        intro heq
        exact hcT (Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hxs,
          by rw [← hya]; exact hR x y hR'⟩, heq⟩)
      · have hxa' : x ≠ a := fun h' => has (h' ▸ hxs)
        have hya' : y ≠ a := fun h' => has (h' ▸ hys)
        rw [ite_eq_right hxa', ite_eq_right hya']
        exact hcol2 x hxs y hys hxy hR'

/-- Greedy colouring along a rank function. -/
theorem exists_greedy {ι : Type*} [DecidableEq ι] (I : Finset ι) (R : ι → ι → Prop) [DecidableRel R]
    (hR : ∀ a b, R a b → R b a) (rk : ι → ℕ) (k : ℕ)
    (h : ∀ a ∈ I, (I.filter fun b => b ≠ a ∧ R a b ∧ rk b ≤ rk a).card < k) :
    ∃ col : ι → ℕ, (∀ a ∈ I, col a < k) ∧ ∀ a ∈ I, ∀ b ∈ I, a ≠ b → R a b → col a ≠ col b :=
  exists_greedy_aux R hR rk k I h

omit [Fintype V] [DecidableEq V] [Fintype D] in
/-- A proper colouring of the local cycles gives a partial colouring. -/
theorem LocalCycles.exists_isPartial {P : Sym2 D → Prop} {cyc : V → List (List D)}
    (h : A.LocalCycles P cyc) {k : ℕ} (col : List D → ℕ) (hk : ∀ v, ∀ l ∈ cyc v, col l < k)
    (hcol : ∀ v w, ∀ l ∈ cyc v, ∀ l' ∈ cyc w, l ≠ l' → A.Meets l l' → col l ≠ col l') :
    ∃ f, A.IsPartial (fun q => ¬ P q) k f := by
  classical
  -- every edge outside `P` lies on a local cycle
  have hex : ∀ q : Sym2 D, ∃ l : List D, (A.Valid q ∧ ¬ P q) →
      ∃ v, l ∈ cyc v ∧ q ∈ cycEdges l := by
    intro q
    induction q using Sym2.ind with
    | _ a b =>
      by_cases hq : A.Valid s(a, b) ∧ ¬ P s(a, b)
      · have hmem : s(a, b) ∈ allCycEdges (cyc (A.at' a)) :=
          (h.mem_iff _ _).2 ⟨hq.1, fun x hx => hq.1.2 x hx a (Sym2.mem_mk_left a b), hq.2⟩
        obtain ⟨l, hl, hq'⟩ := (mem_allCycEdges_iff _ _).1 hmem
        exact ⟨l, fun _ => ⟨A.at' a, hl, hq'⟩⟩
      · exact ⟨[], fun h' => absurd h' hq⟩
  choose L hL using hex
  -- a bit for every local cycle
  have hB : ∀ l : List D, ∃ bit : Sym2 D → Bool,
      (l.Nodup ∧ (l.length = 4 ∨ l.length = 6)) → ∀ x ∈ l, ∃ q1 q2 : Sym2 D, q1 ≠ q2 ∧
        (∀ q, (q ∈ cycEdges l ∧ x ∈ q) ↔ (q = q1 ∨ q = q2)) ∧ bit q1 ≠ bit q2 := by
    intro l
    by_cases hl : l.Nodup ∧ (l.length = 4 ∨ l.length = 6)
    · obtain ⟨bit, hbit⟩ := exists_cycle_bit l hl.1 hl.2
      exact ⟨bit, fun _ => hbit⟩
    · exact ⟨fun _ => false, fun h' => absurd h' hl⟩
  choose B hB using hB
  refine ⟨fun q => (col (L q), B (L q) q), ⟨?_, ?_, ?_⟩⟩
  · intro q hq hPq
    obtain ⟨v, hv, -⟩ := hL q ⟨hq, hPq⟩
    exact hk v _ hv
  · intro d q q' hq hq' hPq hPq' hne heq
    obtain ⟨v, hv, hqv⟩ := hL q ⟨hq.1, hPq⟩
    obtain ⟨w, hw, hqw⟩ := hL q' ⟨hq'.1, hPq'⟩
    have heq' : col (L q) = col (L q') := heq
    show B (L q) q ≠ B (L q') q'
    by_cases hll : L q = L q'
    · rw [← hll] at hqw ⊢
      have hat : ∀ x ∈ q, A.at' x = v := fun x hx =>
        h.at_eq v (L q) hv x (mem_of_mem_cycEdges hqv hx)
      have hat' : ∀ x ∈ q', A.at' x = v := fun x hx =>
        h.at_eq v (L q) hv x (mem_of_mem_cycEdges hqw hx)
      -- the two edges share a dart
      obtain ⟨e, he, he'⟩ : ∃ e, e ∈ q ∧ e ∈ q' := by
        rcases hq.2 with hd | hd <;> rcases hq'.2 with hd' | hd'
        · exact ⟨d, hd, hd'⟩
        · exact (A.at_inv_ne d (by rw [hat' _ hd', hat _ hd])).elim
        · exact (A.at_inv_ne d (by rw [hat _ hd, hat' _ hd'])).elim
        · exact ⟨A.inv d, hd, hd'⟩
      have heL : e ∈ L q := mem_of_mem_cycEdges hqv he
      obtain ⟨q1, q2, hne12, hiff, hbit⟩ := hB (L q) (h.nodup v (L q) hv) e heL
      have hq12 : q = q1 ∨ q = q2 := (hiff q).1 ⟨hqv, he⟩
      have hq'12 : q' = q1 ∨ q' = q2 := (hiff q').1 ⟨hqw, he'⟩
      rcases hq12 with h1 | h1 <;> rcases hq'12 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · have e1' : B (L q) q = B (L q) q1 := by rw [h1]
        have e2' : B (L q) q' = B (L q) q2 := by rw [h2]
        rw [e1', e2']
        exact hbit
      · have e1' : B (L q) q = B (L q) q2 := by rw [h1]
        have e2' : B (L q) q' = B (L q) q1 := by rw [h2]
        rw [e1', e2']
        exact hbit.symm
      · exact absurd (h1.trans h2.symm) hne
    · exfalso
      exact hcol v w _ hv _ hw hll (DG.meets_of_star A hq hq' hqv hqw) heq'
  · intro d q hq hPq
    obtain ⟨v, hv, hqv⟩ := hL q ⟨hq.1, hPq⟩
    obtain ⟨e, he, hem⟩ : ∃ e, (e = d ∨ e = A.inv d) ∧ e ∈ q := by
      rcases hq.2 with h' | h'
      · exact ⟨d, Or.inl rfl, h'⟩
      · exact ⟨A.inv d, Or.inr rfl, h'⟩
    have heL : e ∈ L q := mem_of_mem_cycEdges hqv hem
    obtain ⟨q1, q2, hne12, hiff, -⟩ := hB (L q) (h.nodup v (L q) hv) e heL
    have hq12 : q = q1 ∨ q = q2 := (hiff q).1 ⟨hqv, hem⟩
    -- the other edge of the cycle through `e`
    obtain ⟨q', hne', hq'L, hq'e⟩ : ∃ q', q' ≠ q ∧ q' ∈ cycEdges (L q) ∧ e ∈ q' := by
      rcases hq12 with h1 | h1
      · exact ⟨q2, fun h2 => hne12 (h1.symm.trans h2.symm), ((hiff q2).2 (Or.inr rfl)).1,
          ((hiff q2).2 (Or.inr rfl)).2⟩
      · exact ⟨q1, fun h2 => hne12 (h2.trans h1), ((hiff q1).2 (Or.inl rfl)).1,
          ((hiff q1).2 (Or.inl rfl)).2⟩
    obtain ⟨hV', -, hnP'⟩ := (h.mem_iff v q').1 ((mem_allCycEdges_iff _ _).2 ⟨L q, hv, hq'L⟩)
    have hstar : A.Star d q' := by
      refine ⟨hV', ?_⟩
      rcases he with h1 | h1
      · exact Or.inl (by rw [← h1]; exact hq'e)
      · exact Or.inr (by rw [← h1]; exact hq'e)
    obtain ⟨w, hw, hqw'⟩ := hL q' ⟨hV', hnP'⟩
    have hLq' : L q' = L q := DG.LocalCycles.cyc_eq A h hw hv hqw' hq'L
    refine ⟨q', hstar, hnP', hne', ?_⟩
    show col (L q') = col (L q)
    rw [hLq']

end MECD.RLine
