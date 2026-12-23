module

public import MECD.RLineOdd
public import MECD.RLineMatching
public import MECD.RLineTransfer
public import MECD.MeredithExactIndex

@[expose] public section

/-! Line graphs of `r`-graphs (paper `thm:r-graphs`, `lem:euler-line`). -/

namespace MECD.RLine

open Graph

universe u v

variable {α : Type u} {β : Type v}

/-- The darts of a perfect matching, from Edmonds' theorem. -/
theorem exists_matching_darts {G : Graph α β} [Fintype V(G)] [DecidableEq V(G)] {D : Type*}
    [Fintype D] [DecidableEq D] {A : DG V(G) D} {e : D → β} (h : Models G A e) {r : ℕ} (hr : 0 < r)
    (hG : MECD.External.IsRGraph G r) :
    ∃ M : Finset D, (∀ d, d ∈ M ↔ A.inv d ∈ M) ∧ ∀ v, ∃! d, d ∈ M ∧ A.at' d = v := by
  classical
  obtain ⟨p, Mt, hp, hM, -⟩ := MECD.External.edmonds_rGraph G r hG
  have hrp : 0 < r * p := Nat.mul_pos hr hp
  have hPM : G.IsPerfectMatching (Mt ⟨0, hrp⟩) := hM ⟨0, hrp⟩
  refine ⟨Finset.univ.filter fun d => e d ∈ Mt ⟨0, hrp⟩, ?_, ?_⟩
  · intro d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h.e_inv]
  · intro v
    obtain ⟨b, ⟨hbN, hbv⟩, hbu⟩ := hPM.2.2 v.1 v.2
    obtain ⟨d, ⟨hd1, hd2⟩, -⟩ := h.dart b v hbv
    refine ⟨d, ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hd1]; exact hbN⟩, hd2⟩, ?_⟩
    rintro d' ⟨hd'M, hd'v⟩
    have hd'N : e d' ∈ Mt ⟨0, hrp⟩ := (Finset.mem_filter.1 hd'M).2
    have hinc : G.Inc (e d') v.1 := by
      have := (h.link d').inc_left
      rwa [hd'v] at this
    have he : e d' = b := hbu (e d') ⟨hd'N, hinc⟩
    exact h.dart_eq (he.trans hd1.symm) (hd'v.trans hd2.symm)

open Classical in
/-- In a loopless graph the darts at `v` whose edge lies in `S` number the selected degree
of `v`. -/
private theorem card_darts_selected {G : Graph α β} [G.Loopless] {D : Type*} [Fintype D]
    [DecidableEq D] [DecidableEq V(G)] {A : DG V(G) D} {e : D → β} (h : Models G A e)
    (S : Set β) (v : V(G)) :
    (Finset.univ.filter fun d => A.at' d = v ∧ e d ∈ S).card = G.selectedDegree S v := by
  classical
  have hset : {b : β | G.Inc b v ∧ b ∈ S} =
      ↑((Finset.univ.filter fun d => A.at' d = v ∧ e d ∈ S).image e) := by
    ext b
    constructor
    · rintro ⟨hinc, hbS⟩
      obtain ⟨d, ⟨hd1, hd2⟩, -⟩ := h.dart b v hinc
      have hdS : e d ∈ S := by rw [hd1]; exact hbS
      exact Finset.mem_coe.2 (Finset.mem_image.2
        ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ _, hd2, hdS⟩, hd1⟩)
    · intro hb
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
      obtain ⟨-, hdv, hdS⟩ := Finset.mem_filter.1 hd
      have hinc := (h.link d).inc_left
      rw [hdv] at hinc
      exact ⟨hinc, hdS⟩
  have hinj : Set.InjOn e ↑(Finset.univ.filter fun d => A.at' d = v ∧ e d ∈ S) := by
    intro d hd d' hd' hdd
    have hd1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2.1
    have hd2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hd')).2.1
    exact h.dart_eq hdd (hd1.trans hd2.symm)
  have hloop : Nat.card {b : β // G.IsLoopAt b v ∧ b ∈ S} = 0 := by
    have : IsEmpty {b : β // G.IsLoopAt b v ∧ b ∈ S} := ⟨fun x => G.not_isLoopAt x.1 v x.2.1⟩
    exact Nat.card_of_isEmpty
  unfold Graph.selectedDegree
  rw [hloop, add_zero,
    show Nat.card {b : β // G.Inc b v ∧ b ∈ S} = {b : β | G.Inc b v ∧ b ∈ S}.ncard from
      Nat.card_coe_set_eq _,
    hset, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj]

/-- A flow on an `r`-graph with `r` odd, from Rizzi's two disjoint joins. -/
theorem exists_flow {G : Graph α β} [Fintype V(G)] [DecidableEq V(G)] {D : Type*}
    [Fintype D] [DecidableEq D] {A : DG V(G) D} {e : D → β} (h : Models G A e) {r : ℕ} (hr : 3 < r)
    (hodd : Odd r) (hG : MECD.External.IsRGraph G r) : ∃ val, A.Flow val := by
  classical
  have := hG.loopless
  obtain ⟨J₁, J₂, hJ1, hJ2, hdisj⟩ := MECD.External.rizzi_disjoint_joins G r hr hG
  let val : D → Fin 3 := fun d => if e d ∈ J₁ then 0 else if e d ∈ J₂ then 1 else 2
  have hv0 : ∀ d, val d = 0 ↔ e d ∈ J₁ := by
    intro d
    by_cases h1 : e d ∈ J₁
    · simp [val, h1]
    · by_cases h2 : e d ∈ J₂ <;> simp [val, h1, h2]
  have hv1 : ∀ d, val d = 1 ↔ e d ∈ J₂ := by
    intro d
    by_cases h1 : e d ∈ J₁
    · have h2 : e d ∉ J₂ := fun h2 => Set.disjoint_left.1 hdisj h1 h2
      simp [val, h1, h2]
    · by_cases h2 : e d ∈ J₂ <;> simp [val, h1, h2]
  have hdeg : ∀ v : V(G), (Finset.univ.filter fun d => A.at' d = v).card = r :=
    fun v => (h.deg_eq v).trans (hG.degree v v.2)
  have hsum : ∀ v : V(G), ∑ i : Fin 3, (Finset.univ.filter fun d => A.at' d = v ∧ val d = i).card
      = r := by
    intro v
    rw [← hdeg v, Finset.card_eq_sum_card_fiberwise (f := val)
      (s := Finset.univ.filter fun d => A.at' d = v) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.filter_filter]
  have hodd0 : ∀ v : V(G), Odd (Finset.univ.filter fun d => A.at' d = v ∧ val d = 0).card := by
    intro v
    have hc : (Finset.univ.filter fun d => A.at' d = v ∧ val d = 0) =
        Finset.univ.filter fun d => A.at' d = v ∧ e d ∈ J₁ :=
      Finset.filter_congr fun d _ => and_congr_right fun _ => hv0 d
    rw [hc, card_darts_selected h J₁ v]
    exact hJ1.2 v v.2
  have hodd1 : ∀ v : V(G), Odd (Finset.univ.filter fun d => A.at' d = v ∧ val d = 1).card := by
    intro v
    have hc : (Finset.univ.filter fun d => A.at' d = v ∧ val d = 1) =
        Finset.univ.filter fun d => A.at' d = v ∧ e d ∈ J₂ :=
      Finset.filter_congr fun d _ => and_congr_right fun _ => hv1 d
    rw [hc, card_darts_selected h J₂ v]
    exact hJ2.2 v v.2
  have hodd2 : ∀ v : V(G), Odd (Finset.univ.filter fun d => A.at' d = v ∧ val d = 2).card := by
    intro v
    have hs := hsum v
    rw [Fin.sum_univ_three] at hs
    have h0 := Nat.odd_iff.1 (hodd0 v)
    have h1 := Nat.odd_iff.1 (hodd1 v)
    have h3 := Nat.odd_iff.1 hodd
    rw [Nat.odd_iff]
    omega
  refine ⟨val, ⟨fun d => ?_, fun v i => ?_⟩⟩
  · simp only [val, h.e_inv]
  · fin_cases i
    · exact hodd0 v
    · exact hodd1 v
    · exact hodd2 v

/-- The number of the value of a nowhere-zero `Z₂²`-flow: `(1,0)`, `(0,1)`, `(1,1)` give `0, 1, 2`. -/
def flowIndex (a : ZMod 2 × ZMod 2) : Fin 3 := if a = (1, 0) then 0 else if a = (0, 1) then 1 else 2

/-- Values summing to zero, none of them zero, whose number is odd: each value occurs an odd number of
times. -/
theorem odd_card_flowIndex {ι : Type*} [DecidableEq ι] (s : Finset ι) (φ : ι → ZMod 2 × ZMod 2)
    (h0 : ∀ i ∈ s, φ i ≠ 0) (hsum : ∑ i ∈ s, φ i = 0) (hodd : Odd s.card) (j : Fin 3) :
    Odd (s.filter fun i => flowIndex (φ i) = j).card := by
  have key : ∀ a : ZMod 2 × ZMod 2, a ≠ 0 → ∀ j : Fin 3,
      (if flowIndex a = j then (1 : ZMod 2) else 0) =
        1 + (if j = 0 then a.2 else if j = 1 then a.1 else a.1 + a.2) := by decide
  rw [← ZMod.natCast_eq_one_iff_odd, Finset.card_filter]
  push_cast
  rw [Finset.sum_congr rfl fun i hi => key (φ i) (h0 i hi) j, Finset.sum_add_distrib]
  have h1 : ∑ i ∈ s, (φ i).1 = 0 := by rw [← Prod.fst_sum, hsum]; rfl
  have h2 : ∑ i ∈ s, (φ i).2 = 0 := by rw [← Prod.snd_sum, hsum]; rfl
  have h3 : ∑ i ∈ s, (if j = 0 then (φ i).2 else if j = 1 then (φ i).1 else (φ i).1 + (φ i).2) = 0 := by
    split_ifs
    · exact h2
    · exact h1
    · rw [Finset.sum_add_distrib, h1, h2, add_zero]
  rw [h3, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact ZMod.natCast_eq_one_iff_odd.2 hodd

/-- Paper `prop:odd-colours-line`: a loopless multigraph with a nowhere-zero `Z₂²`-flow whose degrees are
at least 7 and congruent to 3 modulo 4. Connectedness is not needed. -/
theorem ecdIndex_lineMultigraph_le_of_flow (G : Graph α β) [G.Loopless] (hV : V(G).Finite)
    (hne : V(G).Nonempty) (hE : E(G).Finite) (φ : β → ZMod 2 × ZMod 2) (h0 : ∀ b ∈ E(G), φ b ≠ 0)
    (hsum : ∀ v ∈ V(G), ∑ᶠ b ∈ {b | G.Inc b v}, φ b = 0) (h7 : ∀ v ∈ V(G), 7 ≤ G.degree v)
    (h4 : ∀ v ∈ V(G), G.degree v % 4 = 3) {Δ : ℕ} (hΔ : ∀ v ∈ V(G), G.degree v ≤ Δ) :
    (lineMultigraph G).ecdIndex ≤ (4 * Δ - 9 : ℕ) := by
  classical
  have := hV.fintype
  obtain ⟨D, _, A, e, hA⟩ := exists_models G hV hE
  have hdeg : ∀ v : V(G), A.deg v = G.degree v := hA.deg_eq
  have hF : A.Flow fun d => flowIndex (φ (e d)) := by
    refine ⟨fun d => by rw [hA.e_inv], fun v i => ?_⟩
    have hset : {b | G.Inc b v} = e '' ((Finset.univ.filter fun d => A.at' d = v : Finset D) : Set D) := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and]
      constructor
      · intro hb
        obtain ⟨d, hd, -⟩ := hA.dart b v hb
        exact ⟨d, hd.2, hd.1⟩
      · rintro ⟨d, hd, rfl⟩
        exact hd ▸ (hA.link d).inc_left
    have hinj : Set.InjOn e ((Finset.univ.filter fun d => A.at' d = v : Finset D) : Set D) := by
      intro d hd d' hd' h
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hd hd'
      have hi : G.Inc (e d) v := hd ▸ (hA.link d).inc_left
      exact (hA.dart (e d) v hi).unique ⟨rfl, hd⟩ ⟨h.symm, hd'⟩
    have hs := hsum v v.2
    rw [hset, finsum_mem_image hinj, finsum_mem_coe_finset] at hs
    have h := odd_card_flowIndex _ (fun d => φ (e d)) (fun d _ => h0 _ (hA.link d).edge_mem) hs
      (Nat.odd_iff.2 (by have h1 := h4 v v.2; have h2 := hdeg v; unfold DG.deg at h2; omega)) i
    rwa [Finset.filter_filter] at h
  obtain ⟨v0, hv0⟩ := hne
  obtain ⟨f, hf⟩ := exists_isPartial_odd A hF ((h7 v0 hv0).trans (hΔ v0 hv0))
    (fun v => hdeg v ▸ h7 v v.2) (fun v => hdeg v ▸ h4 v v.2) fun v => hdeg v ▸ hΔ v v.2
  exact iInf₂_le _ (hA.hasKECD hf)

/-- Paper `thm:r-graphs`: the line graph of an `r`-graph with `r ≥ 4` has an ecd with `4 r - 9`
colours. -/
theorem ecdIndex_lineMultigraph_rGraph_le (G : Graph α β) {r : ℕ} (hr : 4 ≤ r)
    (hG : MECD.External.IsRGraph G r) : (lineMultigraph G).ecdIndex ≤ (4 * r - 9 : ℕ) := by
  classical
  have := hG.loopless
  have := hG.finite_vertices.fintype
  obtain ⟨D, _, A, e, hA⟩ := exists_models G hG.finite_vertices hG.finite_edges
  have hdeg : ∀ v, A.deg v = r := fun v => (hA.deg_eq v).trans (hG.degree v v.2)
  have main : ∃ k ≤ 4 * r - 9, ∃ f, A.IsPartial (fun _ => True) k f := by
    rcases Nat.even_or_odd r with h2 | h2
    · refine ⟨3 * r - 6, by omega, exists_isPartial_even A hr h2 hdeg fun S hS => ?_⟩
      have h1 : (Finset.univ.filter fun d => A.at' d ∈ S).card = S.card * r := by
        rw [Finset.card_eq_sum_card_fiberwise (f := A.at') (t := S) (fun d hd => by simpa using hd),
          Finset.sum_const_nat]
        intro v hv
        rw [← hdeg v, DG.deg, Finset.filter_filter]
        congr 1; ext d; simp only [Finset.mem_filter]; constructor
        · exact fun h => ⟨h.1, h.2.2⟩
        · exact fun h => ⟨h.1, h.2.symm ▸ hv, h.2⟩
      rw [h1]
      exact Nat.mul_dvd_mul (hA.even_of_closed (by omega) hG S hS).two_dvd h2.two_dvd
    · have h4 : r % 4 = 1 ∨ r % 4 = 3 := by obtain ⟨m, hm⟩ := h2; omega
      rcases h4 with h4 | h4
      · obtain ⟨M, h1, h3⟩ := exists_matching_darts hA (by omega) hG
        exact ⟨4 * r - 10, by omega, exists_isPartial_one_mod_four A h1 h3 (by omega) h4 hdeg⟩
      · obtain ⟨val, hF⟩ := exists_flow hA (by omega) h2 hG
        exact ⟨4 * r - 9, le_rfl, exists_isPartial_odd A hF (by omega)
          (fun v => by rw [hdeg]; omega) (fun v => by rw [hdeg]; exact h4) fun v => (hdeg v).le⟩
  obtain ⟨k, hk, f, hf⟩ := main
  exact (iInf₂_le k (hA.hasKECD hf)).trans (by exact_mod_cast hk)

/-- Every element of `Sym2 X` is a pair `s(a, b)`. -/
private theorem sym2_rep {X : Type*} (q : Sym2 X) : ∃ a b, q = s(a, b) :=
  Sym2.ind (fun a b => ⟨a, b, rfl⟩) q

/-- A pair of distinct darts at one vertex of `H` forms a valid pair of darts. -/
private theorem valid_of_forall {H : Graph α β} {D : Type*} {A : DG V(H) D} {q : Sym2 D}
    (v : α) (hnd : ¬ q.IsDiag) (hall : ∀ x ∈ q, (A.at' x : α) = v) : A.Valid q := by
  unfold DG.Valid
  exact ⟨hnd, fun x hx y hy => Subtype.ext ((hall x hx).trans (hall y hy).symm)⟩

/-- The pairs of distinct darts at the vertex `v` of `H`, as elements of `Sym2`. -/
private theorem mem_dart_pairs_iff {H : Graph α β} {D : Type*} [Fintype D] [DecidableEq D]
    [DecidableEq α] {A : DG V(H) D} (v : α) (q : Sym2 D) :
    q ∈ (Finset.univ.filter fun d => (A.at' d : α) = v).offDiag.image Sym2.mk.uncurry ↔
      ¬ q.IsDiag ∧ ∀ x ∈ q, (A.at' x : α) = v := by
  constructor
  · intro hq
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.1 hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hne
    refine ⟨Sym2.mk_isDiag_iff.not.2 hne, fun x hx => ?_⟩
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    · exact ha
    · exact hb
  · rintro ⟨hnd, hall⟩
    obtain ⟨a, b, rfl⟩ := sym2_rep q
    have hne : a ≠ b := fun h' => hnd (Sym2.mk_isDiag_iff.2 h')
    refine Finset.mem_image.2 ⟨(a, b), Finset.mem_offDiag.2 ⟨?_, ?_, hne⟩, rfl⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hall a (Sym2.mem_mk_left _ _)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hall b (Sym2.mem_mk_right _ _)

/-- The edges of the line graph of `H` form a finite set. -/
private theorem lineEdges_finite {H : Graph α β} {D : Type*} [Fintype D] [DecidableEq D]
    {A : DG V(H) D} {e : D → β} (h : Models H A e) : E(MECD.lineMultigraph H).Finite := by
  have hsub : E(MECD.lineMultigraph H) ⊆ ⋃ q1 : Sym2 D,
      {q : Sym2 β × α | A.Valid q1 ∧ Sym2.map e q1 = q.1 ∧ ∃ x ∈ q1, (A.at' x : α) = q.2} := by
    intro q hq
    obtain ⟨q1, hr⟩ := h.exists_rel hq
    exact Set.mem_iUnion.2 ⟨q1, hr⟩
  refine (Set.finite_iUnion fun q1 => ?_).subset hsub
  apply Set.Subsingleton.finite
  intro q hq q' hq'
  exact Models.rel_eq hq hq'

/-- Two distinct darts at the vertex `v` give the edge `(s(e a, e b), v)` of the line graph. -/
private theorem mem_lineEdges {H : Graph α β} {D : Type*} {A : DG V(H) D} {e : D → β}
    (h : Models H A e) {a b : D} (hab : a ≠ b) {v : α} (ha : (A.at' a : α) = v)
    (hb : (A.at' b : α) = v) : (Sym2.map e s(a, b), v) ∈ E(MECD.lineMultigraph H) := by
  refine ((MECD.lineMultigraph H).edge_mem_iff_exists_isLink _).2 ⟨e a, e b, ?_⟩
  refine MECD.lineMultigraph_isLink_iff.2
    ⟨rfl, h.e_ne hab (Subtype.ext (ha.trans hb.symm)), ?_, ?_⟩
  · have := (h.link a).inc_left
    rwa [ha] at this
  · have := (h.link b).inc_left
    rwa [hb] at this

/-- The number of edges of the line graph of `H` is the sum over the vertices `v` of `C(d(v), 2)`:
the edges at `v` are the pairs of distinct darts at `v`. -/
private theorem lineEdges_ncard {H : Graph α β} [H.Loopless] {D : Type*} [Fintype D]
    [DecidableEq D] [DecidableEq α] {A : DG V(H) D} {e : D → β} (h : Models H A e)
    (hV : V(H).Finite) :
    E(MECD.lineMultigraph H).ncard =
      ∑ v ∈ hV.toFinset, ((Finset.univ.filter fun d => (A.at' d : α) = v).card).choose 2 := by
  have hfin := lineEdges_finite h
  have hfib : ∀ q ∈ hfin.toFinset, q.2 ∈ hV.toFinset := by
    intro q hq
    obtain ⟨q1, -, -, x, -, hx⟩ := h.exists_rel (hfin.mem_toFinset.1 hq)
    rw [hV.mem_toFinset, ← hx]
    exact (A.at' x).2
  rw [Set.ncard_eq_toFinset_card _ hfin,
    Finset.card_eq_sum_card_fiberwise (f := fun q : Sym2 β × α => q.2) (t := hV.toFinset) hfib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Sym2.card_image_offDiag]
  symm
  refine Finset.card_bij (fun q1 _ => (Sym2.map e q1, v)) (fun q1 hq1 => ?_)
    (fun q1 hq1 q2 hq2 heq => ?_) (fun q hq => ?_)
  · obtain ⟨hnd, hall⟩ := (mem_dart_pairs_iff v q1).1 hq1
    obtain ⟨a, b, rfl⟩ := sym2_rep q1
    have hne : a ≠ b := fun h' => hnd (Sym2.mk_isDiag_iff.2 h')
    rw [Finset.mem_filter, hfin.mem_toFinset]
    exact ⟨mem_lineEdges h hne (hall a (Sym2.mem_mk_left _ _))
      (hall b (Sym2.mem_mk_right _ _)), rfl⟩
  · have hm : Sym2.map e q1 = Sym2.map e q2 := congrArg Prod.fst heq
    obtain ⟨hnd1, hall1⟩ := (mem_dart_pairs_iff v q1).1 hq1
    obtain ⟨hnd2, hall2⟩ := (mem_dart_pairs_iff v q2).1 hq2
    obtain ⟨a, b, rfl⟩ := sym2_rep q1
    obtain ⟨c, d, rfl⟩ := sym2_rep q2
    have hV1 : A.Valid s(a, b) := valid_of_forall v hnd1 hall1
    have hV2 : A.Valid s(c, d) := valid_of_forall v hnd2 hall2
    exact h.rel_unique (q := (Sym2.map e s(a, b), v))
      ⟨hV1, rfl, a, Sym2.mem_mk_left _ _, hall1 a (Sym2.mem_mk_left _ _)⟩
      ⟨hV2, hm.symm, c, Sym2.mem_mk_left _ _, hall2 c (Sym2.mem_mk_left _ _)⟩
  · obtain ⟨hqE, hqv⟩ := Finset.mem_filter.1 hq
    obtain ⟨q1, hval, hm, x, hx, hxq⟩ := h.exists_rel (hfin.mem_toFinset.1 hqE)
    obtain ⟨a, b, rfl⟩ := sym2_rep q1
    unfold DG.Valid at hval
    obtain ⟨hnd, hval2⟩ := hval
    have hall : ∀ y ∈ s(a, b), (A.at' y : α) = v := fun y hy =>
      (congrArg Subtype.val (hval2 y hy x hx)).trans (hxq.trans hqv)
    refine ⟨s(a, b), (mem_dart_pairs_iff v s(a, b)).2 ⟨hnd, hall⟩, ?_⟩
    exact Prod.ext hm hqv.symm

/-- The darts of `H` number twice the edges of `H`. -/
private theorem card_darts_univ {H : Graph α β} [H.Loopless] {D : Type*} [Fintype D]
    [DecidableEq D] {A : DG V(H) D} {e : D → β} (h : Models H A e) (hV : V(H).Finite) :
    (Finset.univ : Finset D).card = 2 * E(H).ncard := by
  classical
  have := hV.fintype
  have hdarts := h.card_darts Finset.univ (fun d => by simp)
  have hset : {b ∈ E(H) | ∃ v ∈ (Finset.univ : Finset V(H)), H.Inc b v} = E(H) := by
    ext b
    constructor
    · exact fun hb => hb.1
    · intro hb
      obtain ⟨x, y, hl⟩ := (H.edge_mem_iff_exists_isLink b).1 hb
      exact ⟨hb, ⟨x, hl.inc_left.vertex_mem⟩, Finset.mem_univ _, hl.inc_left⟩
  rw [hset] at hdarts
  simpa using hdarts

/-- The darts at the vertices of `H` (grouped by vertex) number twice the edges of `H`. -/
private theorem sum_card_dartsAt {H : Graph α β} [H.Loopless] {D : Type*} [Fintype D]
    [DecidableEq D] [DecidableEq α] {A : DG V(H) D} {e : D → β} (h : Models H A e)
    (hV : V(H).Finite) :
    ∑ v ∈ hV.toFinset, (Finset.univ.filter fun d => (A.at' d : α) = v).card =
      2 * E(H).ncard := by
  have hmem : ∀ d ∈ (Finset.univ : Finset D), (A.at' d : α) ∈ hV.toFinset :=
    fun d _ => hV.mem_toFinset.2 (A.at' d).2
  rw [← card_darts_univ h hV, Finset.card_eq_sum_card_fiberwise (f := fun d => (A.at' d : α))
    (t := hV.toFinset) hmem]

/-- At a vertex `v` of `H`, the number of darts is the degree of `v`. -/
private theorem card_dartsAt_eq {H : Graph α β} [H.Loopless] {D : Type*} [Fintype D]
    [DecidableEq D] [DecidableEq α] {A : DG V(H) D} {e : D → β} (h : Models H A e) (v : α)
    (hv : v ∈ V(H)) : (Finset.univ.filter fun d => (A.at' d : α) = v).card = H.degree v := by
  rw [show H.degree v = A.deg ⟨v, hv⟩ from (h.deg_eq ⟨v, hv⟩).symm]
  unfold DG.deg
  exact congrArg Finset.card
    (Finset.filter_congr fun d _ => ⟨fun h' => Subtype.ext h', fun h' => congrArg Subtype.val h'⟩)

/-- `2 C(x, 2) + x = x²`. -/
private theorem two_mul_choose_two_add (x : ℕ) : 2 * x.choose 2 + x = x * x := by
  rw [Nat.choose_two_right, Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self x)]
  cases x with
  | zero => rfl
  | succ k => simp only [Nat.add_sub_cancel]; ring

/-- `C(2m, 2) + m` is twice a square. -/
private theorem choose_two_double (m : ℕ) : (m + m).choose 2 + m = m * m + m * m := by
  have h := two_mul_choose_two_add (m + m)
  linarith [h]

/-- If every `c x` is even and `∑ c = 2 E`, then `∑ C(c x, 2)` even forces `E` even. -/
private theorem even_of_sum_choose {X : Type*} (t : Finset X) (c : X → ℕ) (E : ℕ)
    (hc : ∀ x ∈ t, Even (c x)) (hsum : ∑ x ∈ t, c x = 2 * E)
    (hX : Even (∑ x ∈ t, (c x).choose 2)) : Even E := by
  have key : ∀ x ∈ t, Even ((c x).choose 2 + c x / 2) := by
    intro x hx
    obtain ⟨m, hm⟩ := hc x hx
    have h1 : c x / 2 = m := by omega
    rw [h1, hm]
    exact ⟨m * m, choose_two_double m⟩
  have hsum2 : Even (∑ x ∈ t, ((c x).choose 2 + c x / 2)) :=
    Finset.sum_induction _ Even (fun a b ha hb => ha.add hb) ⟨0, rfl⟩ key
  rw [Finset.sum_add_distrib] at hsum2
  have h4 : ∑ x ∈ t, c x / 2 * 2 = ∑ x ∈ t, c x :=
    Finset.sum_congr rfl fun x hx => Nat.div_mul_cancel (even_iff_two_dvd.mp (hc x hx))
  rw [← Finset.sum_mul] at h4
  have h3 : ∑ x ∈ t, c x / 2 = E := by omega
  rw [h3] at hsum2
  exact (Nat.even_add.1 hsum2).1 hX

/-- Walking along one edge from `x` to `y` does not leave a set of vertices closed under `inv`. -/
private theorem step_mem {H : Graph α β} {D : Type*} {A : DG V(H) D} {e : D → β}
    (h : Models H A e) (S : Finset V(H)) (hS : ∀ d, A.at' d ∈ S ↔ A.at' (A.inv d) ∈ S)
    {x y : V(H)} (hadj : H.toSimpleGraph.Adj x y) (hx : x ∈ S) : y ∈ S := by
  obtain ⟨-, b, hb⟩ := hadj
  obtain ⟨d, hd1, hd2⟩ := h.exists_dart hb.inc_left
  have hdx : A.at' d = x := Subtype.ext hd2
  have hl2 : H.IsLink b (A.at' d : α) (A.at' (A.inv d) : α) := by
    have := h.link d
    rwa [hd1] at this
  rw [hd2] at hl2
  have hyeq : y = A.at' (A.inv d) := Subtype.ext (hb.right_unique hl2)
  rw [hyeq]
  apply (hS d).1
  rw [hdx]
  exact hx

/-- Along a walk, a closed set of vertices is preserved. -/
private theorem reach_mem {H : Graph α β} {D : Type*} {A : DG V(H) D} {e : D → β}
    (h : Models H A e) (S : Finset V(H)) (hS : ∀ d, A.at' d ∈ S ↔ A.at' (A.inv d) ∈ S)
    {x y : V(H)} (hr : H.toSimpleGraph.Reachable x y) : x ∈ S → y ∈ S := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact id
  | cons hadj _ ih => exact fun hx => ih (step_mem h S hS hadj hx)

/-- In a connected graph a nonempty set of vertices closed under the darts is all of `V(H)`. -/
private theorem closed_empty_or_univ {H : Graph α β} [Fintype V(H)] {D : Type*}
    {A : DG V(H) D} {e : D → β} (h : Models H A e) (hconn : H.Connected) (S : Finset V(H))
    (hS : ∀ d, A.at' d ∈ S ↔ A.at' (A.inv d) ∈ S) : S = ∅ ∨ S = Finset.univ := by
  by_cases hne : S.Nonempty
  · obtain ⟨u, hu⟩ := hne
    refine Or.inr (Finset.eq_univ_of_forall fun w => ?_)
    exact reach_mem h S hS
      (((Graph.connected_iff_toSimpleGraph (G := H)).1 hconn).preconnected u w) hu
  · exact Or.inl (Finset.not_nonempty_iff_eq_empty.1 hne)

/-- Paper `lem:euler-line`: a connected loopless multigraph with even degrees. -/
theorem hasECD_lineMultigraph_iff (H : Graph α β) [H.Loopless] (hV : V(H).Finite) (hE : E(H).Finite)
    (hconn : H.Connected) (hdeg : ∀ v ∈ V(H), Even (H.degree v)) :
    (∃ k, (lineMultigraph H).HasKECD k) ↔ Even E(H).ncard := by
  classical
  have := hV.fintype
  obtain ⟨D, hfD, A, e, hM⟩ := exists_models H hV hE
  have := hfD
  constructor
  · rintro ⟨k, hk⟩
    have hfin := lineEdges_finite hM
    have hev : Even E(MECD.lineMultigraph H).ncard := by
      rw [Set.ncard_eq_toFinset_card _ hfin]
      exact MECD.hasKECD_even_card hfin hk
    rw [lineEdges_ncard hM hV] at hev
    refine even_of_sum_choose hV.toFinset
      (fun v => (Finset.univ.filter fun d => (A.at' d : α) = v).card) E(H).ncard ?_
      (sum_card_dartsAt hM hV) hev
    intro v hv
    have hvV : v ∈ V(H) := hV.mem_toFinset.1 hv
    rw [card_dartsAt_eq hM v hvV]
    exact hdeg v hvV
  · intro hEven
    have hdeg' : ∀ v : V(H), Even (A.deg v) := fun v => by
      rw [hM.deg_eq v]
      exact hdeg v v.2
    have heven : ∀ S : Finset V(H), (∀ d, A.at' d ∈ S ↔ A.at' (A.inv d) ∈ S) →
        4 ∣ (Finset.univ.filter fun d => A.at' d ∈ S).card := by
      intro S hS
      rcases closed_empty_or_univ hM hconn S hS with rfl | rfl
      · simp
      · rw [Finset.filter_true_of_mem (fun d _ => Finset.mem_univ _), card_darts_univ hM hV]
        obtain ⟨m, hm⟩ := hEven
        exact ⟨m, by omega⟩
    obtain ⟨k, f, hf⟩ := exists_isPartial_of_even A hdeg' heven
    exact ⟨k, hM.hasKECD hf⟩

end MECD.RLine
