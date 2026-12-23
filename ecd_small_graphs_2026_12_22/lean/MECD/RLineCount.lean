module

public import MECD.RLineCycles

@[expose] public section

/-! Counting the local cycles that meet a given one (paper `prop:odd-colours-line`,
"Colouring the local cycles"). -/

namespace MECD.RLine

variable {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] (A : DG V D)

/-! Helper lemmas copied from `MECD/RLineCycles.lean` (they are private there). -/

omit [Fintype V] in
/-- Each dart `d` lies on at most `(deg v - 3) / 2` local cycles through its vertex `v`: the two
edges of such a cycle at `d` are not in `P`, and `d` has two edges in `P`. -/
private theorem card_cycles_through {P : Sym2 D → Prop} {cyc : V → List (List D)}
    (h : A.LocalCycles P cyc) (d : D)
    (hd : ∃ q q', q ≠ q' ∧ d ∈ q ∧ d ∈ q' ∧ A.Valid q ∧ A.Valid q' ∧ P q ∧ P q') :
    ((cyc (A.at' d)).toFinset.filter fun b => d ∈ b).card ≤ (A.deg (A.at' d) - 3) / 2 := by
  classical
  -- the valid edges containing `d`
  obtain ⟨E, memE⟩ : ∃ E : Finset (Sym2 D), ∀ q, q ∈ E ↔ A.Valid q ∧ d ∈ q :=
    ⟨Finset.univ.filter fun q => A.Valid q ∧ d ∈ q, fun q => by simp⟩
  -- there are `deg v - 1` such edges
  have hEle : E.card ≤ A.deg (A.at' d) - 1 := by
    have hmem : d ∈ Finset.univ.filter fun e => A.at' e = A.at' d := by simp
    have hsub : E ⊆ ((Finset.univ.filter fun e => A.at' e = A.at' d).erase d).image
        fun e => s(d, e) := by
      intro q hq
      obtain ⟨hV, hdq⟩ := (memE q).1 hq
      obtain ⟨e, rfl⟩ := Sym2.mem_iff_exists.1 hdq
      rw [Finset.mem_image]
      refine ⟨e, ?_, rfl⟩
      rw [Finset.mem_erase, Finset.mem_filter]
      exact ⟨fun he => hV.1 (Sym2.mk_isDiag_iff.2 he.symm), Finset.mem_univ _,
        (hV.2 d (Sym2.mem_mk_left _ _) e (Sym2.mem_mk_right _ _)).symm⟩
    have hcard : ((Finset.univ.filter fun e => A.at' e = A.at' d).erase d).card =
        A.deg (A.at' d) - 1 := by
      unfold DG.deg
      rw [Finset.card_erase_of_mem hmem]
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hcard.le)
  -- two edges of `E` lie in `P`
  obtain ⟨Pset, memP⟩ : ∃ Pset : Finset (Sym2 D), ∀ q, q ∈ Pset ↔ (A.Valid q ∧ d ∈ q) ∧ P q :=
    ⟨E.filter P, fun q => by simp [memE]⟩
  have hPc : 2 ≤ Pset.card := by
    obtain ⟨q, q', hne, hdq, hdq', hVq, hVq', hPq, hPq'⟩ := hd
    have hsub : ({q, q'} : Finset (Sym2 D)) ⊆ Pset := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (memP x).2 ⟨⟨hVq, hdq⟩, hPq⟩
      · exact (memP x).2 ⟨⟨hVq', hdq'⟩, hPq'⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hne] at this
  -- the cycles through `d`
  set L := (cyc (A.at' d)).toFinset.filter fun b => d ∈ b with hL
  have memL : ∀ l, l ∈ L ↔ l ∈ cyc (A.at' d) ∧ d ∈ l := fun l => by simp [hL]
  have hlc : ∀ l ∈ L, l ∈ cyc (A.at' d) := fun l hl => ((memL l).1 hl).1
  -- the edges of `E` on a cycle `l`
  obtain ⟨F, memF⟩ : ∃ F : List D → Finset (Sym2 D),
      ∀ l q, q ∈ F l ↔ q ∈ E ∧ q ∈ cycEdges l :=
    ⟨fun l => E.filter fun q => q ∈ cycEdges l, fun l q => by simp⟩
  have hvalid : ∀ w l, l ∈ cyc w → ∀ q ∈ cycEdges l, A.Valid q ∧ ¬ P q := by
    intro w l hl q hq
    obtain ⟨hV, -, hP'⟩ := (h.mem_iff w q).1 ((mem_allCycEdges_iff (cyc w) q).2 ⟨l, hl, hq⟩)
    exact ⟨hV, hP'⟩
  -- every cycle through `d` has two edges at `d`
  have hF2 : ∀ l ∈ L, 2 ≤ (F l).card := by
    intro l hl
    have hl' := hlc l hl
    have hdl := ((memL l).1 hl).2
    obtain ⟨hnd, hlen⟩ := h.nodup _ l hl'
    obtain ⟨_, hb⟩ := exists_cycle_bit l hnd hlen
    obtain ⟨q1, q2, hne12, hiff, -⟩ := hb d hdl
    have hq1 := (hiff q1).2 (Or.inl rfl)
    have hq2 := (hiff q2).2 (Or.inr rfl)
    have hsub : ({q1, q2} : Finset (Sym2 D)) ⊆ F l := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (memF l x).2 ⟨(memE x).2 ⟨(hvalid _ l hl' x hq1.1).1, hq1.2⟩, hq1.1⟩
      · exact (memF l x).2 ⟨(memE x).2 ⟨(hvalid _ l hl' x hq2.1).1, hq2.2⟩, hq2.1⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hne12] at this
  -- distinct cycles share no edge
  have hdisj : ∀ l ∈ L, ∀ l' ∈ L, l ≠ l' → Disjoint (F l) (F l') := by
    intro l hl l' hl' hne
    rw [Finset.disjoint_left]
    intro q hq hq'
    have h1 := ((memF l q).1 hq).2
    have h2 := ((memF l' q).1 hq').2
    exact hne (eq_of_mem_allCycEdges (cyc (A.at' d)) (h.edges_nodup _) l (hlc l hl) l'
      (hlc l' hl') q h1 h2)
  have hYc : 2 * L.card ≤ (L.biUnion F).card := by
    have hpd : (L : Set (List D)).PairwiseDisjoint F := by
      intro l hl l' hl' hne
      exact hdisj l hl l' hl' hne
    rw [Finset.card_biUnion hpd]
    have hs : ∑ _l ∈ L, 2 ≤ ∑ l ∈ L, (F l).card := Finset.sum_le_sum hF2
    simp only [Finset.sum_const, smul_eq_mul] at hs
    omega
  -- the cycle edges avoid `P`
  have hYP : Disjoint (L.biUnion F) Pset := by
    rw [Finset.disjoint_left]
    intro q hq hqP
    obtain ⟨l, hl, hq'⟩ := Finset.mem_biUnion.1 hq
    have hqc := ((memF l q).1 hq').2
    exact (hvalid _ l (hlc l hl) q hqc).2 ((memP q).1 hqP).2
  have hsubE : L.biUnion F ∪ Pset ⊆ E := by
    intro q hq
    rcases Finset.mem_union.1 hq with hq | hq
    · obtain ⟨l, -, hq'⟩ := Finset.mem_biUnion.1 hq
      exact ((memF l q).1 hq').1
    · exact (memE q).2 ((memP q).1 hq).1
  have hU := Finset.card_union_of_disjoint hYP
  have hle := Finset.card_le_card hsubE
  omega

/-- If every dart lies on two edges in `P` and there are few 6-cycles, the local cycles can be
coloured with `4 Δ - 15` colours. -/
theorem exists_isPartial_local {P : Sym2 D → Prop} {cyc : V → List (List D)}
    (h : A.LocalCycles P cyc) {Δ : ℕ} (hΔ : 7 ≤ Δ) (hdeg : ∀ v, A.deg v ≤ Δ)
    (h6 : ∀ v, ((cyc v).filter fun l => l.length = 6).length ≤ (A.deg v - 3) / 4)
    (hP : ∀ d, ∃ q q', q ≠ q' ∧ d ∈ q ∧ d ∈ q' ∧ A.Valid q ∧ A.Valid q' ∧ P q ∧ P q') :
    ∃ f, A.IsPartial (fun q => ¬ P q) (4 * Δ - 15) f := by
  classical
  -- the local cycles, and the ranks: squares have rank 1, six-cycles rank 0
  obtain ⟨I, memI⟩ : ∃ I : Finset (List D), ∀ l, l ∈ I ↔ ∃ v, l ∈ cyc v :=
    ⟨Finset.univ.biUnion fun v => (cyc v).toFinset, fun l => by simp⟩
  obtain ⟨rk, hrk⟩ : ∃ rk : List D → ℕ, ∀ b, rk b = if b.length = 6 then 0 else 1 :=
    ⟨fun b => if b.length = 6 then 0 else 1, fun _ => rfl⟩
  have hsymm : ∀ a b : List D, A.Meets a b → A.Meets b a := by
    rintro a b ⟨d, hda, hd | hd⟩
    · exact ⟨d, hd, Or.inl hda⟩
    · exact ⟨A.inv d, hd, Or.inr (by rw [A.inv_inv]; exact hda)⟩
  -- six-cycles through a dart and through its partner
  have L2 : ∀ e, ((cyc (A.at' e)).toFinset.filter fun b => e ∈ b ∧ b.length = 6).card ≤
      (A.deg (A.at' e) - 3) / 4 := by
    intro e
    refine (Finset.card_le_card ?_).trans ((List.toFinset_card_le _).trans (h6 (A.at' e)))
    intro b hb
    obtain ⟨hb1, -, hb3⟩ := Finset.mem_filter.1 hb
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨List.mem_toFinset.1 hb1, by simp [hb3]⟩
  -- the local cycles containing `d` or its partner `inv d`
  have K1 : ∀ d, (I.filter fun b => d ∈ b ∨ A.inv d ∈ b).card ≤
      (A.deg (A.at' d) - 3) / 2 + (A.deg (A.at' (A.inv d)) - 3) / 2 := by
    intro d
    have hsub : I.filter (fun b => d ∈ b ∨ A.inv d ∈ b) ⊆
        ((cyc (A.at' d)).toFinset.filter fun b => d ∈ b) ∪
          ((cyc (A.at' (A.inv d))).toFinset.filter fun b => A.inv d ∈ b) := by
      intro b hb
      obtain ⟨hbI, hdb⟩ := Finset.mem_filter.1 hb
      obtain ⟨u, hu⟩ := (memI b).1 hbI
      simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset]
      rcases hdb with hd | hd
      · have hu' : u = A.at' d := (h.at_eq u b hu d hd).symm
        exact Or.inl ⟨by rw [← hu']; exact hu, hd⟩
      · have hu' : u = A.at' (A.inv d) := (h.at_eq u b hu (A.inv d) hd).symm
        exact Or.inr ⟨by rw [← hu']; exact hu, hd⟩
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (card_cycles_through A h d (hP d))
        (card_cycles_through A h (A.inv d) (hP (A.inv d)))))
  -- the six-cycles containing `d` or `inv d`
  have K2 : ∀ d, (I.filter fun b => (d ∈ b ∨ A.inv d ∈ b) ∧ b.length = 6).card ≤
      (A.deg (A.at' d) - 3) / 4 + (A.deg (A.at' (A.inv d)) - 3) / 4 := by
    intro d
    have hsub : I.filter (fun b => (d ∈ b ∨ A.inv d ∈ b) ∧ b.length = 6) ⊆
        ((cyc (A.at' d)).toFinset.filter fun b => d ∈ b ∧ b.length = 6) ∪
          ((cyc (A.at' (A.inv d))).toFinset.filter fun b => A.inv d ∈ b ∧ b.length = 6) := by
      intro b hb
      obtain ⟨hbI, hdb, hl6⟩ := Finset.mem_filter.1 hb
      obtain ⟨u, hu⟩ := (memI b).1 hbI
      simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset]
      rcases hdb with hd | hd
      · have hu' : u = A.at' d := (h.at_eq u b hu d hd).symm
        exact Or.inl ⟨by rw [← hu']; exact hu, hd, hl6⟩
      · have hu' : u = A.at' (A.inv d) := (h.at_eq u b hu (A.inv d) hd).symm
        exact Or.inr ⟨by rw [← hu']; exact hu, hd, hl6⟩
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (L2 d) (L2 (A.inv d))))
  -- greedy condition: a local cycle `l` has fewer than `4 Δ - 15` neighbours of rank at most
  -- that of `l`; a square has at most `4 (Δ - 4)` of them, a six-cycle at most
  -- `6 (2 ((Δ - 3) / 4) - 1)` six-cycle neighbours
  have hcount : ∀ l ∈ I, (I.filter fun b => b ≠ l ∧ A.Meets l b ∧ rk b ≤ rk l).card <
      4 * Δ - 15 := by
    intro l hl
    obtain ⟨v0, hv0⟩ := (memI l).1 hl
    obtain ⟨-, hlen⟩ := h.nodup v0 l hv0
    obtain ⟨N, hNdef⟩ : ∃ N : D → Finset (List D), ∀ d,
        N d = I.filter fun b => (d ∈ b ∨ A.inv d ∈ b) ∧ rk b ≤ rk l :=
      ⟨fun d => I.filter fun b => (d ∈ b ∨ A.inv d ∈ b) ∧ rk b ≤ rk l, fun _ => rfl⟩
    have hcover : (I.filter fun b => b ≠ l ∧ A.Meets l b ∧ rk b ≤ rk l) ⊆
        l.toFinset.biUnion fun d => (N d).erase l := by
      intro b hb
      obtain ⟨hbI, hbl, ⟨d, hdl, hd⟩, hrkb⟩ := Finset.mem_filter.1 hb
      rw [Finset.mem_biUnion]
      refine ⟨d, List.mem_toFinset.2 hdl, ?_⟩
      rw [Finset.mem_erase, hNdef, Finset.mem_filter]
      exact ⟨hbl, hbI, hd, hrkb⟩
    have hX := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    have hself : ∀ d ∈ l, ((N d).erase l).card + 1 = (N d).card := fun d hd =>
      Finset.card_erase_add_one (by rw [hNdef, Finset.mem_filter]; exact ⟨hl, Or.inl hd, le_rfl⟩)
    have hlc : l.toFinset.card ≤ l.length := List.toFinset_card_le l
    rcases hlen with h4 | h6'
    · have hB : ∀ d ∈ l.toFinset, ((N d).erase l).card ≤ Δ - 4 := by
        intro d hd
        have h1 := hself d (List.mem_toFinset.1 hd)
        have h2 : (N d).card ≤ (A.deg (A.at' d) - 3) / 2 + (A.deg (A.at' (A.inv d)) - 3) / 2 := by
          refine (Finset.card_le_card ?_).trans (K1 d)
          intro b hb
          rw [hNdef, Finset.mem_filter] at hb
          exact Finset.mem_filter.2 ⟨hb.1, hb.2.1⟩
        have h3 := hdeg (A.at' d)
        have h3' := hdeg (A.at' (A.inv d))
        omega
      have hs := Finset.sum_le_card_nsmul l.toFinset (fun d => ((N d).erase l).card) (Δ - 4) hB
      rw [smul_eq_mul] at hs
      have hc : l.toFinset.card * (Δ - 4) ≤ 4 * (Δ - 4) := Nat.mul_le_mul_right _ (by omega)
      exact lt_of_le_of_lt (hX.trans (hs.trans hc)) (by omega)
    · have hrkl : rk l = 0 := by rw [hrk, ite_eq_left h6']
      have hB : ∀ d ∈ l.toFinset, ((N d).erase l).card ≤ 2 * ((Δ - 3) / 4) - 1 := by
        intro d hd
        have h1 := hself d (List.mem_toFinset.1 hd)
        have h2 : (N d).card ≤ (A.deg (A.at' d) - 3) / 4 + (A.deg (A.at' (A.inv d)) - 3) / 4 := by
          refine (Finset.card_le_card ?_).trans (K2 d)
          intro b hb
          rw [hNdef, Finset.mem_filter] at hb
          obtain ⟨hbI, hdb, hrkb⟩ := hb
          refine Finset.mem_filter.2 ⟨hbI, hdb, ?_⟩
          rw [hrkl, hrk] at hrkb
          by_contra hne
          rw [ite_eq_right hne] at hrkb
          omega
        have h3 := hdeg (A.at' d)
        have h3' := hdeg (A.at' (A.inv d))
        omega
      have hs := Finset.sum_le_card_nsmul l.toFinset (fun d => ((N d).erase l).card)
        (2 * ((Δ - 3) / 4) - 1) hB
      rw [smul_eq_mul] at hs
      have hc : l.toFinset.card * (2 * ((Δ - 3) / 4) - 1) ≤ 6 * (2 * ((Δ - 3) / 4) - 1) :=
        Nat.mul_le_mul_right _ (by omega)
      exact lt_of_le_of_lt (hX.trans (hs.trans hc)) (by omega)
  obtain ⟨col, hcol1, hcol2⟩ :=
    exists_greedy I (fun a b => A.Meets a b) hsymm rk (4 * Δ - 15) hcount
  exact LocalCycles.exists_isPartial A h col (fun v l hl => hcol1 l ((memI l).2 ⟨v, hl⟩))
    (fun v w l hl l' hl' hne hm => hcol2 l ((memI l).2 ⟨v, hl⟩) l' ((memI l').2 ⟨w, hl'⟩) hne hm)

end MECD.RLine
