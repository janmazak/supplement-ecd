module

public import MECD.RLineDefs
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Tauto
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! Decomposing a clique (paper `lem:insert-four` and `lem:clique-detours`). -/

namespace MECD.RLine

variable {X : Type*} [DecidableEq X]

/-! ### Transport along injective relabellings -/

omit [DecidableEq X] in
/-- Relabelling the vertices of a cycle relabels its edges. -/
theorem cycEdges_map {Y : Type*} (f : X → Y) (l : List X) :
    cycEdges (l.map f) = (cycEdges l).map (Sym2.map f) := by
  unfold cycEdges
  rw [← List.map_rotate, Multiset.map_coe, List.zipWith_map, List.map_zipWith]
  rfl

omit [DecidableEq X] in
/-- Relabelling the vertices of a family of cycles relabels its edges. -/
theorem allCycEdges_map {Y : Type*} (f : X → Y) (L : List (List X)) :
    allCycEdges (L.map (List.map f)) = (allCycEdges L).map (Sym2.map f) := by
  induction L with
  | nil => simp [allCycEdges]
  | cons l L ih =>
    simp only [allCycEdges, List.map_cons, List.sum_cons, Multiset.map_add] at ih ⊢
    rw [cycEdges_map, ih]

/-- Relabelling the vertices of the complete graph by an injective map. -/
theorem allPairs_image {Y : Type*} [DecidableEq Y] (f : X → Y) (hf : Function.Injective f)
    (S : Finset X) : allPairs (S.image f) = (allPairs S).map (Sym2.map f) := by
  unfold allPairs
  rw [Finset.sym2_image, Finset.filter_val, Finset.filter_val,
    Finset.image_val_of_injOn (Sym2.map.injective hf).injOn, Multiset.filter_map]
  simp only [Function.comp_def, Sym2.isDiag_map hf]

/-! ### Basic edge lemmas -/

/-- An edge lies in the complete graph on `S` iff both ends are in `S` and distinct. -/
theorem mem_allPairs {S : Finset X} {a b : X} :
    s(a, b) ∈ allPairs S ↔ a ∈ S ∧ b ∈ S ∧ a ≠ b := by
  rw [allPairs, Finset.mem_val, Finset.mem_filter, Finset.mk_mem_sym2_iff,
    Sym2.mk_isDiag_iff, and_assoc]

omit [DecidableEq X] in
/-- The cycle through four vertices. -/
theorem cycEdges_four (a b c d : X) :
    cycEdges [a, b, c, d] = {s(a, b), s(b, c), s(c, d), s(d, a)} := by
  unfold cycEdges
  rfl

omit [DecidableEq X] in
/-- The cycle through six vertices. -/
theorem cycEdges_six (a b c d e f : X) :
    cycEdges [a, b, c, d, e, f] = {s(a, b), s(b, c), s(c, d), s(d, e), s(e, f), s(f, a)} := by
  unfold cycEdges
  rfl

omit [DecidableEq X] in
theorem allCycEdges_cons (l : List X) (L : List (List X)) :
    allCycEdges (l :: L) = cycEdges l + allCycEdges L := by
  simp [allCycEdges]

omit [DecidableEq X] in
theorem allCycEdges_nil : allCycEdges ([] : List (List X)) = 0 := by
  simp [allCycEdges]

omit [DecidableEq X] in
theorem allCycEdges_append (L₁ L₂ : List (List X)) :
    allCycEdges (L₁ ++ L₂) = allCycEdges L₁ + allCycEdges L₂ := by
  simp [allCycEdges, List.map_append, List.sum_append]

theorem allPairs_empty : allPairs (∅ : Finset X) = 0 := by
  simp [allPairs]

theorem allPairs_singleton (t : X) : allPairs ({t} : Finset X) = 0 := by
  simp [allPairs]

omit [DecidableEq X] in
/-- Summing the singletons of the images of a multiset. -/
theorem sum_map_singleton_comp {Y Z : Type*} (f : Y → Z) (m : Multiset Y) :
    (m.map fun y => ({f y} : Multiset Z)).sum = m.map f := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons y m ih => simp [ih, Multiset.singleton_add]

/-- Adding a vertex `x` to `T` adds the edges from `x` to `T`. -/
theorem allPairs_insert (x : X) (T : Finset X) (hx : x ∉ T) :
    allPairs (insert x T) = allPairs T + ∑ y ∈ T, ({s(x, y)} : Multiset (Sym2 X)) := by
  have hsum : ∑ y ∈ T, ({s(x, y)} : Multiset (Sym2 X)) = T.val.map (fun y => s(x, y)) := by
    rw [Finset.sum_eq_multiset_sum, sum_map_singleton_comp (fun y => s(x, y))]
  rw [hsum, ← Finset.cons_eq_insert x T hx]
  unfold allPairs
  rw [Finset.sym2_cons, Finset.filter_val, Finset.disjUnion_val, Multiset.filter_add,
    Finset.filter_val, Finset.map_val]
  rw [add_comm]
  congr 1
  rw [Finset.cons_val, Multiset.map_cons, Multiset.filter_cons_of_neg _ (by simp)]
  refine Multiset.filter_eq_self.2 ?_
  intro q hq
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hq
  intro h
  exact hx ((Sym2.mk_isDiag_iff.1 h) ▸ hy)

omit [DecidableEq X] in
theorem nodup_four_iff {p q r t : X} :
    [p, q, r, t].Nodup ↔ p ≠ q ∧ p ≠ r ∧ p ≠ t ∧ q ≠ r ∧ q ≠ t ∧ r ≠ t := by
  simp [List.nodup_cons]
  tauto

theorem sum_four (x p q r t : X) (hnew : [p, q, r, t].Nodup) :
    ∑ y ∈ ({p, q, r, t} : Finset X), ({s(x, y)} : Multiset (Sym2 X)) =
      {s(x, p), s(x, q), s(x, r), s(x, t)} := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := nodup_four_iff.1 hnew
  have hr : r ∉ ({t} : Finset X) := by simp [h6]
  have hq : q ∉ ({r, t} : Finset X) := by simp [h4, h5]
  have hp : p ∉ ({q, r, t} : Finset X) := by simp [h1, h2, h3]
  rw [Finset.sum_insert hp, Finset.sum_insert hq, Finset.sum_insert hr, Finset.sum_singleton]
  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]

theorem allPairs_four (p q r t : X) (hnew : [p, q, r, t].Nodup) :
    allPairs ({p, q, r, t} : Finset X) =
      {s(p, q), s(p, r), s(p, t), s(q, r), s(q, t), s(r, t)} := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := nodup_four_iff.1 hnew
  have hr : r ∉ ({t} : Finset X) := by simp [h6]
  have hq : q ∉ ({r, t} : Finset X) := by simp [h4, h5]
  have hp : p ∉ ({q, r, t} : Finset X) := by simp [h1, h2, h3]
  rw [allPairs_insert p _ hp, allPairs_insert q _ hq, allPairs_insert r _ hr, allPairs_singleton]
  simp only [Finset.sum_insert hq, Finset.sum_insert hr, Finset.sum_singleton, zero_add,
    Multiset.insert_eq_cons, ← Multiset.singleton_add]
  abel

/-- Edges of the complete graph on `S ∪ {p, q, r, t}`, with `p, q, r, t` new. -/
theorem allPairs_union_four (p q r t : X) (hnew : [p, q, r, t].Nodup) (S : Finset X) :
    (∀ z ∈ S, z ∉ ({p, q, r, t} : Finset X)) →
      allPairs (S ∪ {p, q, r, t}) =
        allPairs S + allPairs ({p, q, r, t} : Finset X) +
          ∑ x ∈ S, ({s(x, p), s(x, q), s(x, r), s(x, t)} : Multiset (Sym2 X)) := by
  induction S using Finset.induction_on with
  | empty => intro _; simp [allPairs_empty]
  | @insert x S hx ih =>
    intro hS
    have hxN : x ∉ ({p, q, r, t} : Finset X) := hS x (Finset.mem_insert_self x S)
    have hSN : ∀ z ∈ S, z ∉ ({p, q, r, t} : Finset X) :=
      fun z hz => hS z (Finset.mem_insert_of_mem hz)
    have hxSN : x ∉ S ∪ {p, q, r, t} := by rw [Finset.mem_union, not_or]; exact ⟨hx, hxN⟩
    have hdisj : Disjoint S {p, q, r, t} := Finset.disjoint_left.2 fun z hz hzN => hSN z hz hzN
    rw [Finset.insert_union, allPairs_insert x _ hxSN, ih hSN, Finset.sum_insert hx,
      allPairs_insert x S hx, Finset.sum_union hdisj, sum_four x p q r t hnew]
    abel

omit [DecidableEq X] in
/-- The edge identity behind the path of `insert_four`: the path, the two short cycles and the
long cycle use exactly the edges of the new vertices with `a`, `b`, `u`. -/
theorem path_identity (a b p q r t u : X) :
    ({s(a, p), s(p, q), s(q, r), s(r, t), s(t, b)} : Multiset (Sym2 X)) +
      ({s(a, r), s(r, p), s(p, b), s(b, a)} + {s(p, t), s(t, q), s(q, u), s(u, p)} +
        {s(a, q), s(q, b), s(b, r), s(r, u), s(u, t), s(t, a)}) =
      {s(a, b)} + {s(p, q), s(p, r), s(p, t), s(q, r), s(q, t), s(r, t)} +
        ({s(a, p), s(a, q), s(a, r), s(a, t)} + {s(b, p), s(b, q), s(b, r), s(b, t)} +
          {s(u, p), s(u, q), s(u, r), s(u, t)}) := by
  rw [Sym2.eq_swap (a := r) (b := p), Sym2.eq_swap (a := p) (b := b),
    Sym2.eq_swap (a := b) (b := a), Sym2.eq_swap (a := t) (b := q),
    Sym2.eq_swap (a := q) (b := u), Sym2.eq_swap (a := r) (b := u),
    Sym2.eq_swap (a := t) (b := a), Sym2.eq_swap (a := q) (b := b),
    Sym2.eq_swap (a := t) (b := b)]
  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
  abel

omit [DecidableEq X] in
/-- Bookkeeping for the final equation of `insert_four`. -/
theorem insert_four_arith {M : Type*} [AddCommMonoid M]
    {P c₁ c₂ c₃ F AC Sg ab Q ga gb gu : M}
    (key : P + (c₁ + c₂ + c₃) = ab + Q + (ga + gb + gu)) :
    P + F + ((c₁ + (c₂ + c₃)) + (AC + Sg)) = ab + F + AC + Q + (ga + (gb + (gu + Sg))) := by
  calc P + F + ((c₁ + (c₂ + c₃)) + (AC + Sg)) = (P + (c₁ + c₂ + c₃)) + (F + (AC + Sg)) := by abel
    _ = (ab + Q + (ga + gb + gu)) + (F + (AC + Sg)) := by rw [key]
    _ = ab + F + AC + Q + (ga + (gb + (gu + Sg))) := by abel

omit [DecidableEq X] in
/-- Two squares on `x, y` and the new vertices. -/
theorem square_pair_identity (x y p q r t : X) :
    ({s(x, p), s(p, y), s(y, q), s(q, x)} : Multiset (Sym2 X)) +
        {s(x, r), s(r, y), s(y, t), s(t, x)} =
      {s(x, p), s(x, q), s(x, r), s(x, t)} + {s(y, p), s(y, q), s(y, r), s(y, t)} := by
  rw [Sym2.eq_swap (a := p) (b := y), Sym2.eq_swap (a := q) (b := x),
    Sym2.eq_swap (a := r) (b := y), Sym2.eq_swap (a := t) (b := x)]
  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
  abel

/-- Squares covering the pairs of `R` by the new vertices `p, q, r, t`. -/
theorem squares_sum_aux (p q r t : X) (hnew : [p, q, r, t].Nodup) (n : ℕ) :
    ∀ R : Finset X, R.card = 2 * n → (∀ x ∈ R, x ∉ [p, q, r, t]) →
      ∃ L : List (List X), (∀ l ∈ L, l.Nodup ∧ l.length = 4) ∧
        allCycEdges L = ∑ x ∈ R, ({s(x, p), s(x, q), s(x, r), s(x, t)} : Multiset (Sym2 X)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := nodup_four_iff.1 hnew
  induction n with
  | zero =>
    intro R hR _
    rw [mul_zero, Finset.card_eq_zero] at hR
    subst hR
    exact ⟨[], by simp, by simp [allCycEdges]⟩
  | succ n ih =>
    intro R hR hRN
    obtain ⟨x, hx⟩ : R.Nonempty := by rw [← Finset.card_pos]; omega
    have hR1 : (R.erase x).card = 2 * n + 1 := by rw [Finset.card_erase_of_mem hx]; omega
    obtain ⟨y, hy⟩ : (R.erase x).Nonempty := by rw [← Finset.card_pos]; omega
    have hR2 : ((R.erase x).erase y).card = 2 * n := by rw [Finset.card_erase_of_mem hy]; omega
    have hyx : y ≠ x := (Finset.mem_erase.1 hy).1
    have hyR : y ∈ R := (Finset.mem_erase.1 hy).2
    obtain ⟨L, hL, hsum⟩ := ih ((R.erase x).erase y) hR2
      (fun z hz => hRN z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)))
    have hxp : x ≠ p := fun e => hRN x hx (by simp [e])
    have hxq : x ≠ q := fun e => hRN x hx (by simp [e])
    have hxr : x ≠ r := fun e => hRN x hx (by simp [e])
    have hxt : x ≠ t := fun e => hRN x hx (by simp [e])
    have hyp : y ≠ p := fun e => hRN y hyR (by simp [e])
    have hyq : y ≠ q := fun e => hRN y hyR (by simp [e])
    have hyr : y ≠ r := fun e => hRN y hyR (by simp [e])
    have hyt : y ≠ t := fun e => hRN y hyR (by simp [e])
    refine ⟨[x, p, y, q] :: [x, r, y, t] :: L, ?_, ?_⟩
    · intro l hl
      rcases List.mem_cons.1 hl with rfl | hl
      · refine ⟨?_, rfl⟩
        simp [List.nodup_cons, hyx.symm, hxp, hxq, hyp.symm, hyq, h1]
      rcases List.mem_cons.1 hl with rfl | hl
      · refine ⟨?_, rfl⟩
        simp [List.nodup_cons, hyx.symm, hxr, hxt, hyr.symm, hyt, h6]
      · exact hL l hl
    · rw [allCycEdges_cons, allCycEdges_cons, hsum, cycEdges_four, cycEdges_four,
        ← Finset.add_sum_erase R _ hx, ← Finset.add_sum_erase (R.erase x) _ hy, ← add_assoc,
        square_pair_identity]
      abel

/-- Exact six-cycle count for the witness in paper `lem:insert-four`. The edges `F` of a
subgraph of the complete graph on `S` and the cycles `L` partition its edges. Replace the edge
`ab` of `F` by a path through four new vertices. -/
theorem insert_four_exact {S : Finset X} (hS : Odd S.card) (hS3 : 3 ≤ S.card)
    {F : Multiset (Sym2 X)} {L : List (List X)} {k : ℕ}
    (hL : IsLocal L k) (hL6 : (L.filter fun l => l.length = 6).length = k) {a b : X}
    (hF : s(a, b) ::ₘ F + allCycEdges L = allPairs S) {p q r t : X}
    (hnew : [p, q, r, t].Nodup) (hnS : ∀ y ∈ [p, q, r, t], y ∉ S) :
    ∃ L', IsLocal L' (k + 1) ∧ (L'.filter fun l => l.length = 6).length = k + 1 ∧
      ({s(a, p), s(p, q), s(q, r), s(r, t), s(t, b)} : Multiset (Sym2 X)) + F + allCycEdges L' =
        allPairs (S ∪ {p, q, r, t}) := by
  have hab0 : s(a, b) ∈ allPairs S := by
    rw [← hF]
    exact Multiset.mem_add.2 (Or.inl (Multiset.mem_cons_self _ _))
  obtain ⟨ha, hb, hab⟩ := mem_allPairs.1 hab0
  have hbS : b ∈ S.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
  obtain ⟨u, huR⟩ : ((S.erase a).erase b).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hbS, Finset.card_erase_of_mem ha]
    omega
  obtain ⟨hub, huSa⟩ := Finset.mem_erase.1 huR
  obtain ⟨hua, huS⟩ := Finset.mem_erase.1 huSa
  have hRcard : (((S.erase a).erase b).erase u).card = S.card - 3 := by
    rw [Finset.card_erase_of_mem huR, Finset.card_erase_of_mem hbS, Finset.card_erase_of_mem ha]
    omega
  have hReven : Even (((S.erase a).erase b).erase u).card := by
    obtain ⟨m, hm⟩ := hS
    exact ⟨m - 1, by omega⟩
  set R := ((S.erase a).erase b).erase u with hRdef
  have hRS : ∀ x ∈ R, x ∈ S := fun x hx =>
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
  have hSN : ∀ z ∈ S, z ∉ ({p, q, r, t} : Finset X) := fun z hz hzN =>
    hnS z (by simpa using hzN) hz
  obtain ⟨m, hm⟩ := hReven
  obtain ⟨Lsq, hLsq, hLsqsum⟩ := squares_sum_aux p q r t hnew m R (by omega)
    (fun x hx hmem => hnS x hmem (hRS x hx))
  have hpS : p ∉ S := hnS p (by simp)
  have hqS : q ∉ S := hnS q (by simp)
  have hrS : r ∉ S := hnS r (by simp)
  have htS : t ∉ S := hnS t (by simp)
  have hNS : ∀ z ∈ S, ∀ w, w ∉ S → z ≠ w ∧ w ≠ z := fun z hz w hw =>
    ⟨fun e => hw (e ▸ hz), fun e => hw (e ▸ hz)⟩
  obtain ⟨fa_r, fr_a⟩ := hNS a ha r hrS
  obtain ⟨fa_p, fp_a⟩ := hNS a ha p hpS
  obtain ⟨fa_q, fq_a⟩ := hNS a ha q hqS
  obtain ⟨fa_t, ft_a⟩ := hNS a ha t htS
  obtain ⟨fb_r, fr_b⟩ := hNS b hb r hrS
  obtain ⟨fb_p, fp_b⟩ := hNS b hb p hpS
  obtain ⟨fb_q, fq_b⟩ := hNS b hb q hqS
  obtain ⟨fb_t, ft_b⟩ := hNS b hb t htS
  obtain ⟨fu_r, fr_u⟩ := hNS u huS r hrS
  obtain ⟨fu_p, fp_u⟩ := hNS u huS p hpS
  obtain ⟨fu_q, fq_u⟩ := hNS u huS q hqS
  obtain ⟨fu_t, ft_u⟩ := hNS u huS t htS
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := nodup_four_iff.1 hnew
  have hsq : (Lsq.filter fun l => l.length = 6) = [] := by
    rw [List.filter_eq_nil_iff]
    intro l hl
    simp [(hLsq l hl).2]
  let L' := [[a, r, p, b], [p, t, q, u], [a, q, b, r, u, t]] ++ (L ++ Lsq)
  have hcount : (L'.filter fun l => l.length = 6).length = k + 1 := by
    simp [L', List.filter_append, hsq, hL6]
  refine ⟨L', ⟨?_, hcount.le⟩, hcount, ?_⟩
  · intro l hl
    change l ∈ [[a, r, p, b], [p, t, q, u], [a, q, b, r, u, t]] ++ (L ++ Lsq) at hl
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with (rfl | rfl | rfl) | hl | hl
    · exact ⟨by simp [List.nodup_cons, fa_r, fa_p, hab, h2.symm, fr_b, fp_b], Or.inl rfl⟩
    · exact ⟨by simp [List.nodup_cons, h3, h1, fp_u, h5.symm, ft_u, fq_u], Or.inl rfl⟩
    · refine ⟨by simp [List.nodup_cons, fa_q, hab, fa_r, hua.symm, fa_t, fq_b, h4, fq_u, h5,
        fb_r, hub.symm, fb_t, fr_u, h6, fu_t], Or.inr rfl⟩
    · exact hL.1 l hl
    · obtain ⟨hn, hlen⟩ := hLsq l hl
      exact ⟨hn, Or.inl hlen⟩
  · rw [allCycEdges_append, allCycEdges_append, hLsqsum, allCycEdges_cons, allCycEdges_cons,
      allCycEdges_cons, allCycEdges_nil, cycEdges_four, cycEdges_four, cycEdges_six,
      allPairs_union_four p q r t hnew S hSN, allPairs_four p q r t hnew, ← hF,
      ← Finset.add_sum_erase S _ ha, ← Finset.add_sum_erase (S.erase a) _ hbS,
      ← Finset.add_sum_erase ((S.erase a).erase b) _ huR, ← hRdef]
    have key := path_identity a b p q r t u
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add, add_zero] at key ⊢
    exact insert_four_arith key

/-- The upper-bound form of `lem:insert-four` used in the inductive construction. -/
theorem insert_four {S : Finset X} (hS : Odd S.card) (hS3 : 3 ≤ S.card) {F : Multiset (Sym2 X)}
    {L : List (List X)} {h : ℕ} (hL : IsLocal L h) {a b : X}
    (hF : s(a, b) ::ₘ F + allCycEdges L = allPairs S) {p q r t : X}
    (hnew : [p, q, r, t].Nodup) (hnS : ∀ y ∈ [p, q, r, t], y ∉ S) :
    ∃ L', IsLocal L' (h + 1) ∧
      ({s(a, p), s(p, q), s(q, r), s(r, t), s(t, b)} : Multiset (Sym2 X)) + F + allCycEdges L' =
        allPairs (S ∪ {p, q, r, t}) := by
  obtain ⟨L', hL', -, hE'⟩ :=
    insert_four_exact hS hS3 ⟨hL.1, le_rfl⟩ rfl hF hnew hnS
  exact ⟨L', ⟨hL'.1, hL'.2.trans (Nat.add_le_add_right hL.2 1)⟩, hE'⟩

/-- The complement of a Hamilton cycle on seven vertices, for an injective labelling. -/
theorem base_seven (g : Fin 7 → X) (hg : Function.Injective g) :
    cycEdges [g 0, g 1, g 2, g 3, g 4, g 5, g 6] +
        allCycEdges [[g 0, g 2, g 4, g 6, g 1, g 3], [g 0, g 4, g 1, g 5], [g 2, g 5, g 3, g 6]] =
      allPairs (Finset.univ.image g) := by
  have key : cycEdges [(0 : Fin 7), 1, 2, 3, 4, 5, 6] +
      allCycEdges [[0, 2, 4, 6, 1, 3], [0, 4, 1, 5], [2, 5, 3, 6]] =
        allPairs (Finset.univ : Finset (Fin 7)) := by
    decide
  have h1 := cycEdges_map g [(0 : Fin 7), 1, 2, 3, 4, 5, 6]
  have h2 := allCycEdges_map g [[(0 : Fin 7), 2, 4, 6, 1, 3], [0, 4, 1, 5], [2, 5, 3, 6]]
  have h3 := allPairs_image g hg Finset.univ
  simp only [List.map_cons, List.map_nil] at h1 h2
  rw [h3, ← key, Multiset.map_add, ← h1, ← h2]

/-- The base case of `clique_cycles`: seven distinct vertices. -/
theorem clique_base (x0 x1 x2 x3 x4 x5 x6 : X) (hT : [x0, x1, x2, x3, x4, x5, x6].Nodup) :
    ∃ L, IsLocal L 1 ∧ cycEdges [x0, x1, x2, x3, x4, x5, x6] + allCycEdges L =
      allPairs [x0, x1, x2, x3, x4, x5, x6].toFinset := by
  have hg : Function.Injective (![x0, x1, x2, x3, x4, x5, x6] : Fin 7 → X) := by
    intro i j hij
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
      List.nodup_nil, or_false, and_true] at hT
    fin_cases i <;> fin_cases j <;> simp_all
  have hset : Finset.univ.image ![x0, x1, x2, x3, x4, x5, x6] =
      [x0, x1, x2, x3, x4, x5, x6].toFinset := by
    ext z
    simp [Fin.exists_fin_succ, eq_comm]
  refine ⟨[[x0, x2, x4, x6, x1, x3], [x0, x4, x1, x5], [x2, x5, x3, x6]], ⟨?_, ?_⟩, ?_⟩
  · intro l hl
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
      List.nodup_nil, or_false, and_true] at hT
    rcases hl with rfl | rfl | rfl
    · exact ⟨by simp [List.nodup_cons]; tauto, Or.inr rfl⟩
    · exact ⟨by simp [List.nodup_cons]; tauto, Or.inl rfl⟩
    · exact ⟨by simp [List.nodup_cons]; tauto, Or.inl rfl⟩
  · simp
  · have h := base_seven ![x0, x1, x2, x3, x4, x5, x6] hg
    rw [hset] at h
    simpa using h

omit [DecidableEq X] in
/-- Peeling four vertices off a cycle: the edge `s(x0, y)` becomes a path through `p q r t`. -/
theorem cycEdges_insert_four (x0 p q r t y : X) (rest : List X) :
    ∃ F : Multiset (Sym2 X), cycEdges (x0 :: y :: rest) = s(x0, y) ::ₘ F ∧
      cycEdges (x0 :: p :: q :: r :: t :: y :: rest) =
        {s(x0, p), s(p, q), s(q, r), s(r, t), s(t, y)} + F := by
  refine ⟨((List.zipWith (fun a b => s(a, b)) (y :: rest) (rest ++ [x0]) : List (Sym2 X)) :
    Multiset (Sym2 X)), ?_, ?_⟩
  · simp [cycEdges, List.rotate_cons_succ]
  · simp [cycEdges, List.rotate_cons_succ, Multiset.insert_eq_cons, Multiset.singleton_add]

/-- Induction for `clique_cycles`: the cycles of length `7 + 4 k`. -/
theorem clique_aux (k : ℕ) : ∀ T : List X, T.Nodup → T.length = 7 + 4 * k →
    ∃ L, IsLocal L (k + 1) ∧ cycEdges T + allCycEdges L = allPairs T.toFinset := by
  induction k with
  | zero =>
    intro T hT hlen
    obtain ⟨x0, x1, x2, x3, x4, x5, x6, rfl⟩ : ∃ x0 x1 x2 x3 x4 x5 x6 : X,
        T = [x0, x1, x2, x3, x4, x5, x6] := by
      rcases T with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5,
        _ | ⟨x6, _ | ⟨x7, rest⟩⟩⟩⟩⟩⟩⟩⟩
      all_goals first
        | exact ⟨_, _, _, _, _, _, _, rfl⟩
        | (simp only [List.length_cons, List.length_nil] at hlen; omega)
    exact clique_base x0 x1 x2 x3 x4 x5 x6 hT
  | succ k ih =>
    intro T hT hlen
    obtain ⟨x0, p, q, r, t, y, rest, rfl⟩ : ∃ x0 p q r t y : X, ∃ rest : List X,
        T = x0 :: p :: q :: r :: t :: y :: rest := by
      rcases T with _ | ⟨x0, _ | ⟨p, _ | ⟨q, _ | ⟨r, _ | ⟨t, _ | ⟨y, rest⟩⟩⟩⟩⟩⟩
      all_goals first
        | exact ⟨_, _, _, _, _, _, _, rfl⟩
        | (simp only [List.length_cons, List.length_nil] at hlen; omega)
    have hT2 : (x0 :: y :: rest).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at hT ⊢
      tauto
    have hlen2 : (x0 :: y :: rest).length = 7 + 4 * k := by
      simp only [List.length_cons] at hlen ⊢
      omega
    obtain ⟨L, hL, hE⟩ := ih (x0 :: y :: rest) hT2 hlen2
    obtain ⟨F, hF1, hF2⟩ := cycEdges_insert_four x0 p q r t y rest
    rw [hF1] at hE
    have hS : Odd (x0 :: y :: rest).toFinset.card := by
      rw [List.toFinset_card_of_nodup hT2, hlen2]
      exact ⟨3 + 2 * k, by omega⟩
    have hS3 : 3 ≤ (x0 :: y :: rest).toFinset.card := by
      rw [List.toFinset_card_of_nodup hT2, hlen2]
      omega
    have hnew : [p, q, r, t].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at hT ⊢
      tauto
    have hnS : ∀ z ∈ [p, q, r, t], z ∉ (x0 :: y :: rest).toFinset := by
      intro z hz hzS
      rw [List.mem_toFinset] at hzS
      simp only [List.nodup_cons, List.mem_cons, not_or] at hT
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz hzS
      rcases hz with rfl | rfl | rfl | rfl <;> tauto
    obtain ⟨L', hL', hE'⟩ := insert_four hS hS3 hL hE hnew hnS
    refine ⟨L', hL', ?_⟩
    have hset : (x0 :: y :: rest).toFinset ∪ {p, q, r, t} =
        (x0 :: p :: q :: r :: t :: y :: rest).toFinset := by
      ext z
      simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons, Finset.mem_insert,
        Finset.mem_singleton]
      tauto
    rw [hF2, ← hset]
    exact hE'

/-- Paper `lem:clique-detours`, first assertion: the complement of a Hamilton cycle. -/
theorem clique_cycles {T : List X} (hT : T.Nodup) (h7 : 7 ≤ T.length) (h4 : T.length % 4 = 3) :
    ∃ L, IsLocal L ((T.length - 3) / 4) ∧ cycEdges T + allCycEdges L = allPairs T.toFinset := by
  obtain ⟨L, hL, hE⟩ := clique_aux ((T.length - 7) / 4) T hT (by omega)
  refine ⟨L, ?_, hE⟩
  have hk : (T.length - 3) / 4 = (T.length - 7) / 4 + 1 := by omega
  rw [hk]
  exact hL

end MECD.RLine
