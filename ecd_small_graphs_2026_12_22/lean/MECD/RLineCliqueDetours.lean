module

public import MECD.RLineClique
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! Two detours in a clique (paper `lem:clique-detours`, second assertion). -/

namespace MECD.RLine

variable {X : Type*} [DecidableEq X]

/-- The consecutive pairs of a cyclic list. -/
def steps {Y : Type*} (w : List Y) : List (Y × Y) := w.zip (w.rotate 1)

/-- Edges of a path through the list `l`. -/
def pathE (l : List X) : Multiset (Sym2 X) :=
  (List.zipWith (fun a b => s(a, b)) l l.tail : List (Sym2 X))

omit [DecidableEq X] in
theorem pathE_single (a : X) : pathE [a] = 0 := by
  simp [pathE]

omit [DecidableEq X] in
theorem pathE_cons_cons (a b : X) (l : List X) :
    pathE (a :: b :: l) = s(a, b) ::ₘ pathE (b :: l) := by
  simp [pathE]

omit [DecidableEq X] in
theorem pathE_append_cons (A : List X) (c : X) (B : List X) :
    pathE (A ++ c :: B) = pathE (A ++ [c]) + pathE (c :: B) := by
  induction A with
  | nil => simp [pathE_single]
  | cons a A ih =>
    cases A with
    | nil => simp [pathE_cons_cons, pathE_single]
    | cons a' A' =>
      simp only [List.cons_append] at ih ⊢
      rw [pathE_cons_cons, ih, pathE_cons_cons, Multiset.cons_add]

/-- Chain: insert `4k` new vertices into the edge `ab` (iterated `insert_four`). -/
theorem chain_insert (k : ℕ) : ∀ (a b : X) (F : Multiset (Sym2 X)) (L : List (List X)) (h : ℕ)
    (S : Finset X) (P : List X), P.length = 4 * k → P.Nodup → (∀ y ∈ P, y ∉ S) →
    Odd S.card → 3 ≤ S.card → IsLocal L h → s(a, b) ::ₘ F + allCycEdges L = allPairs S →
    ∃ L', IsLocal L' (h + k) ∧
      pathE (a :: (P ++ [b])) + F + allCycEdges L' = allPairs (S ∪ P.toFinset) := by
  induction k with
  | zero =>
    intro a b F L h S P hP _ _ hS hS3 hL hF
    have hPn : P = [] := List.eq_nil_of_length_eq_zero (by simpa using hP)
    subst hPn
    refine ⟨L, by simpa using hL, ?_⟩
    simp only [List.nil_append, List.toFinset_nil, Finset.union_empty]
    rw [← hF]
    simp [pathE, Multiset.singleton_add]
  | succ k ih =>
    intro a b F L h S P hP hPn hPS hS hS3 hL hF
    obtain ⟨p, q, r, t, P', rfl⟩ : ∃ p q r t P', P = p :: q :: r :: t :: P' := by
      match P, hP with
      | p :: q :: r :: t :: P', _ => exact ⟨p, q, r, t, P', rfl⟩
    have hnodup : [p, q, r, t].Nodup := by
      have h1 := hPn
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
        List.nodup_nil, and_true] at h1 ⊢
      tauto
    have hnS : ∀ y ∈ [p, q, r, t], y ∉ S := by
      intro y hy
      apply hPS y
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
      tauto
    obtain ⟨L1, hL1, hid1⟩ := insert_four hS hS3 hL hF hnodup hnS
    have hfour : ({p, q, r, t} : Finset X).card = 4 := by
      have e : ({p, q, r, t} : Finset X) = [p, q, r, t].toFinset := by simp
      rw [e, List.toFinset_card_of_nodup hnodup]
      rfl
    have hdisj : Disjoint S {p, q, r, t} := by
      rw [Finset.disjoint_right]
      intro y hy hyS
      exact hnS y (by simpa using hy) hyS
    have hcard : (S ∪ {p, q, r, t}).card = S.card + 4 := by
      rw [Finset.card_union_of_disjoint hdisj, hfour]
    have hodd : Odd (S ∪ {p, q, r, t}).card := by
      rw [hcard]; exact hS.add_even (by decide)
    have h3 : 3 ≤ (S ∪ {p, q, r, t}).card := by rw [hcard]; omega
    have hPn' : P'.Nodup := (List.nodup_cons.1 (List.nodup_cons.1 (List.nodup_cons.1
      (List.nodup_cons.1 hPn).2).2).2).2
    have hp : p ∉ P' := fun h => (List.nodup_cons.1 hPn).1 (by simp [h])
    have hq : q ∉ P' := fun h => (List.nodup_cons.1 (List.nodup_cons.1 hPn).2).1 (by simp [h])
    have hr : r ∉ P' := fun h =>
      (List.nodup_cons.1 (List.nodup_cons.1 (List.nodup_cons.1 hPn).2).2).1 (by simp [h])
    have ht : t ∉ P' := fun h =>
      (List.nodup_cons.1 (List.nodup_cons.1 (List.nodup_cons.1 (List.nodup_cons.1 hPn).2).2).2).1
        (by simp [h])
    have hPS' : ∀ y ∈ P', y ∉ S ∪ {p, q, r, t} := by
      intro y hy hyU
      rcases Finset.mem_union.1 hyU with hyS | hyF
      · exact hPS y (by simp [hy]) hyS
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hyF
        rcases hyF with h | h | h | h
        · exact absurd (h ▸ hy) hp
        · exact absurd (h ▸ hy) hq
        · exact absurd (h ▸ hy) hr
        · exact absurd (h ▸ hy) ht
    have hP' : P'.length = 4 * k := by
      simp only [List.length_cons] at hP
      omega
    have hF' : s(t, b) ::ₘ ({s(a, p), s(p, q), s(q, r), s(r, t)} + F) + allCycEdges L1 =
        allPairs (S ∪ {p, q, r, t}) := by
      rw [← hid1]
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
      abel
    obtain ⟨L2, hL2, hid2⟩ := ih t b ({s(a, p), s(p, q), s(q, r), s(r, t)} + F) L1 (h + 1)
      (S ∪ {p, q, r, t}) P' hP' hPn' hPS' hodd h3 hL1 hF'
    refine ⟨L2, ?_, ?_⟩
    · have e : h + (k + 1) = h + 1 + k := by omega
      rw [e]
      exact hL2
    · have hfin : S ∪ (p :: q :: r :: t :: P').toFinset =
          (S ∪ {p, q, r, t}) ∪ P'.toFinset := by
        ext y
        simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert, Finset.mem_singleton,
          List.mem_toFinset]
        tauto
      have hpath : pathE (a :: ((p :: q :: r :: t :: P') ++ [b])) =
          {s(a, p), s(p, q), s(q, r), s(r, t)} + pathE (t :: (P' ++ [b])) := by
        simp only [List.cons_append]
        rw [pathE_cons_cons, pathE_cons_cons, pathE_cons_cons, pathE_cons_cons]
        simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
        abel
      rw [hpath, hfin, ← hid2]
      abel


theorem zipWith_eq_map_zip' {α β γ : Type*} (f : α → β → γ) :
    ∀ (a : List α) (b : List β), List.zipWith f a b = (List.zip a b).map (fun p => f p.1 p.2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    simp only [List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons]
    rw [zipWith_eq_map_zip' f as bs]

theorem steps_rotate (w : List Y) (r : ℕ) : steps (w.rotate r) = (steps w).rotate r := by
  rcases Nat.eq_zero_or_pos w.length with h0 | hpos
  · have : w = [] := List.eq_nil_of_length_eq_zero h0
    subst this; simp [steps]
  apply List.ext_getElem
  · simp [steps]
  · intro t h1 h2
    have key : ((t + 1) % w.length + r) % w.length = ((t + r) % w.length + 1) % w.length := by
      rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
    simp only [steps, List.getElem_zip, List.getElem_rotate, List.length_rotate, List.length_zip,
      Nat.min_self, key]

omit [DecidableEq X] in
theorem cycEdges_eq_steps (l : List X) :
    cycEdges l = ((steps l).map fun p => s(p.1, p.2) : Multiset (Sym2 X)) := by
  unfold cycEdges steps
  rw [zipWith_eq_map_zip']

omit [DecidableEq X] in
theorem cycEdges_rotate (l : List X) (r : ℕ) : cycEdges (l.rotate r) = cycEdges l := by
  rw [cycEdges_eq_steps, cycEdges_eq_steps, steps_rotate]
  apply Multiset.coe_eq_coe.2
  exact ((List.rotate_perm _ _).map _)

omit [DecidableEq X] in
theorem steps_map {Z : Type*} (f : X → Z) (l : List X) :
    steps (l.map f) = (steps l).map (Prod.map f f) := by
  unfold steps
  rw [← List.map_rotate, List.zip_map]

omit [DecidableEq X] in
theorem pathE_map {Z : Type*} [DecidableEq Z] (f : X → Z) :
    ∀ l : List X, pathE (l.map f) = (pathE l).map (Sym2.map f)
  | [] => by simp [pathE]
  | [a] => by simp [pathE_single]
  | a :: b :: l => by
    rw [List.map_cons, List.map_cons, pathE_cons_cons, pathE_cons_cons, Multiset.map_cons]
    rw [← List.map_cons, pathE_map f (b :: l)]
    simp [Sym2.map_mk]

omit [DecidableEq X] in
theorem zipWith_shift (c : X) : ∀ (v : X) (l : List X),
    List.zipWith (fun a b => s(a, b)) (v :: l) (l ++ [c]) =
      List.zipWith (fun a b => s(a, b)) (v :: (l ++ [c])) (l ++ [c])
  | v, [] => by simp
  | v, u :: l' => by
    simp only [List.cons_append, List.zipWith_cons_cons]
    rw [zipWith_shift c u l']

omit [DecidableEq X] in
theorem cycEdges_eq_pathE (v : X) (l : List X) : cycEdges (v :: l) = pathE (v :: (l ++ [v])) := by
  unfold cycEdges pathE
  simp only [List.rotate_cons_succ, List.rotate_zero, List.tail_cons]
  exact congrArg (fun L : List (Sym2 X) => (L : Multiset (Sym2 X))) (zipWith_shift v v l)

theorem cancel_release {G Q R T : Multiset (Sym2 X)} (x : Sym2 X) (hQ : Q ≤ G)
    (h : x ::ₘ G + R = T + Q) : x ::ₘ (G - Q) + R = T := by
  apply add_right_cancel (b := Q)
  have hG : G - Q + Q = G := tsub_add_cancel_of_le hQ
  calc x ::ₘ (G - Q) + R + Q = x ::ₘ (G - Q + Q) + R := by
        rw [Multiset.cons_add, Multiset.cons_add, add_right_comm _ R Q]
        simp [add_comm, add_left_comm]
    _ = T + Q := by rw [hG]; exact h



omit [DecidableEq X] in
theorem IsLocal_map {Z : Type*} [DecidableEq Z] (f : X → Z) (hf : Function.Injective f)
    {L : List (List X)} {h : ℕ} (hL : IsLocal L h) : IsLocal (L.map (List.map f)) h := by
  obtain ⟨h1, h2⟩ := hL
  refine ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
    obtain ⟨hn, hlen⟩ := h1 l0 hl0
    refine ⟨hn.map hf, ?_⟩
    simpa using hlen
  · simpa [List.filter_map, Function.comp_def] using h2

/-- Expand the double line in Figure 7. The edge 60 is kept separate from the
other used edges in `F7`. The list `B` contains the omitted vertices in order,
so `chain_insert` (repeated Lemma 14) restores the path from 6 back to 0. -/
theorem window_vertex (f : Fin 7 → X) (hf : Function.Injective f)
    (F7 : Multiset (Sym2 (Fin 7))) (L7 : List (List (Fin 7))) (D7 Q7 : Multiset (Sym2 (Fin 7)))
    (hL7 : IsLocal L7 0)
    (hA : s((6 : Fin 7), 0) ::ₘ F7 + allCycEdges L7 = allPairs (Finset.univ : Finset (Fin 7)))
    (hB : pathE [0, 1, 2, 3, 4, 5, 6] + D7 = F7 + Q7)
    (B : List X) (hBn : (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map f ++ B).Nodup)
    (k : ℕ) (hk : B.length = 4 * k) :
    ∃ L, IsLocal L k ∧
      cycEdges (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map f ++ B) +
          D7.map (Sym2.map f) + allCycEdges L =
        allPairs ((([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map f ++ B).toFinset) +
          Q7.map (Sym2.map f) := by
  set f' : Fin 7 ↪ X := ⟨f, hf⟩ with hf'
  set S : Finset X := Finset.univ.map f' with hS
  have hSf : ∀ y, y ∈ S ↔ y ∈ ([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map f := by
    intro y
    simp [hS, hf', Fin.exists_fin_succ, eq_comm]
  have hBnodup : B.Nodup := (List.nodup_append.1 hBn).2.1
  have hBdisj : ∀ y ∈ B, y ∉ S := by
    intro y hy hyS
    exact (List.nodup_append.1 hBn).2.2 y ((hSf y).1 hyS) y hy rfl
  have hLf : IsLocal (L7.map (List.map f)) 0 := IsLocal_map f hf hL7
  have hT : (allPairs (Finset.univ : Finset (Fin 7))).map (Sym2.map f) = allPairs S := by
    rw [← allPairs_image f hf Finset.univ, hS, Finset.map_eq_image]
    rfl
  have hA' : s(f 6, f 0) ::ₘ F7.map (Sym2.map f) + allCycEdges (L7.map (List.map f)) =
      allPairs S := by
    calc s(f 6, f 0) ::ₘ F7.map (Sym2.map f) + allCycEdges (L7.map (List.map f))
        = (s((6 : Fin 7), 0) ::ₘ F7 + allCycEdges L7).map (Sym2.map f) := by
          rw [Multiset.map_add, Multiset.map_cons, allCycEdges_map, Sym2.map_mk]
      _ = (allPairs (Finset.univ : Finset (Fin 7))).map (Sym2.map f) := by rw [hA]
      _ = allPairs S := hT
  have hodd : Odd S.card := by
    rw [hS, Finset.card_map, Finset.card_univ, Fintype.card_fin]; decide
  have h3 : 3 ≤ S.card := by
    rw [hS, Finset.card_map, Finset.card_univ, Fintype.card_fin]; decide
  obtain ⟨L', hL', hid⟩ := chain_insert k (f 6) (f 0) (F7.map (Sym2.map f))
    (L7.map (List.map f)) 0 S B hk hBnodup hBdisj hodd h3 hLf hA'
  have e1 : (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map f ++ B) =
      f 0 :: ((([1, 2, 3, 4, 5, 6] : List (Fin 7)).map f) ++ B) := by simp
  have e2 : f 0 :: ((([1, 2, 3, 4, 5, 6] : List (Fin 7)).map f) ++ B ++ [f 0]) =
      ([f 0, f 1, f 2, f 3, f 4, f 5] ++ f 6 :: (B ++ [f 0])) := by simp
  have e3 : ([f 0, f 1, f 2, f 3, f 4, f 5] ++ [f 6]) =
      ([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map f := by simp
  have hdec : cycEdges (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map f ++ B) =
      (pathE [0, 1, 2, 3, 4, 5, 6]).map (Sym2.map f) + pathE (f 6 :: (B ++ [f 0])) := by
    rw [e1, cycEdges_eq_pathE, e2, pathE_append_cons, e3, pathE_map]
  have hT2 : (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map f ++ B).toFinset = S ∪ B.toFinset := by
    ext y
    simp only [List.mem_toFinset, List.mem_append, Finset.mem_union, hSf]
  have hB' := congrArg (Multiset.map (Sym2.map f)) hB
  simp only [Multiset.map_add] at hB'
  refine ⟨L', by simpa using hL', ?_⟩
  rw [hdec, hT2]
  calc (pathE [0, 1, 2, 3, 4, 5, 6]).map (Sym2.map f) + pathE (f 6 :: (B ++ [f 0])) +
        D7.map (Sym2.map f) + allCycEdges L'
      = pathE (f 6 :: (B ++ [f 0])) + ((pathE [0, 1, 2, 3, 4, 5, 6]).map (Sym2.map f) +
        D7.map (Sym2.map f)) + allCycEdges L' := by abel
    _ = pathE (f 6 :: (B ++ [f 0])) + (F7.map (Sym2.map f) + Q7.map (Sym2.map f)) +
        allCycEdges L' := by rw [hB']
    _ = (pathE (f 6 :: (B ++ [f 0])) + F7.map (Sym2.map f) + allCycEdges L') +
        Q7.map (Sym2.map f) := by abel
    _ = allPairs (S ∪ B.toFinset) + Q7.map (Sym2.map f) := by rw [hid]


/-- Steps of a list at an index. -/
theorem mem_steps_of_index {Y : Type*} (w : List Y) (t : ℕ) (ht : t < w.length) :
    (w[t], w[(t + 1) % w.length]'(Nat.mod_lt _ (by omega))) ∈ steps w := by
  rw [List.mem_iff_getElem]
  refine ⟨t, by simp [steps]; omega, ?_⟩
  simp only [steps, List.getElem_zip, List.getElem_rotate]

/-- Consecutive window steps in a list whose first seven entries are given. -/
theorem mem_steps_of_index' {Y : Type*} (w : List Y) (t : ℕ) (ht : t + 1 < w.length) :
    (w[t], w[t + 1]) ∈ steps w := by
  have h := mem_steps_of_index w t (by omega)
  have e : (t + 1) % w.length = t + 1 := Nat.mod_eq_of_lt ht
  simp only [e] at h
  exact h

/-- The step entering the first vertex is the wrap step. -/
theorem mem_steps_wrap {Y : Type*} (w : List Y) (hw : w ≠ []) :
    (w.getLast hw, w.head hw) ∈ steps w := by
  have hn : 0 < w.length := List.length_pos_iff.2 hw
  have h := mem_steps_of_index w (w.length - 1) (by omega)
  have e : (w.length - 1 + 1) % w.length = 0 := by
    rw [Nat.sub_add_cancel hn]; exact Nat.mod_self _
  have hl : w[w.length - 1] = w.getLast hw := (List.getLast_eq_getElem hw).symm
  have hh : w[0] = w.head hw := (List.head_eq_getElem hw).symm
  simp only [e] at h
  rw [hl] at h
  rw [hh] at h
  exact h


/-- Cyclically consecutive labels differ. -/
def Proper (μ : List (Fin 3)) : Prop := ∀ p ∈ steps μ, p.1 ≠ p.2

/-- Figure 7, panels (a) to (d), then the same four panels read backwards.
Reversing the path sends edge index i to 5 - i and vertex index j to 6 - j. -/
def table : List (ℕ × ℕ × ℕ × ℕ) :=
  [(3, 4, 0, 1), (4, 3, 0, 1), (0, 1, 3, 0), (0, 1, 5, 0),
   (2, 1, 6, 5), (1, 2, 6, 5), (5, 4, 3, 6), (5, 4, 1, 6)]

/-- Read the labels on T, including the two loose ends in Figure 7.
`l t` enters vertex `t` and `l (t+1)` leaves it. For `cfg = (pe, pe2, z, z2)`,
the highlighted edges start at `pe, pe2` and have labels `I, J`, respectively.
The marked vertices `z, z2` miss these labels. The temporary edge 60 needs no label. -/
def WinOK (cfg : ℕ × ℕ × ℕ × ℕ) (I J : Fin 3) (l : ℕ → Fin 3) : Prop :=
  l (cfg.1 + 1) = I ∧ l (cfg.2.1 + 1) = J ∧ l cfg.2.2.1 ≠ I ∧ l (cfg.2.2.1 + 1) ≠ I ∧
    l cfg.2.2.2 ≠ J ∧ l (cfg.2.2.2 + 1) ≠ J

/-- The list `ν` starts with a window of seven labels `a0 .. a6`, followed by `B`; `e` is the
last label of `ν`, and some configuration of `table` applies with roles `I, J` (either order). -/
def WinForm (I J : Fin 3) (ν : List (Fin 3)) : Prop :=
  ∃ (a0 a1 a2 a3 a4 a5 a6 e : Fin 3) (B : List (Fin 3)),
    ν = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: B ∧
    (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: B).getLast? = some e ∧
    ∃ cfg ∈ table,
      WinOK cfg I J (fun t => ([e, a0, a1, a2, a3, a4, a5, a6] : List (Fin 3)).getD t 0) ∨
      WinOK cfg J I (fun t => ([e, a0, a1, a2, a3, a4, a5, a6] : List (Fin 3)).getD t 0)

/-- The list `ν` starts with `k a b c k` for some `k` different from `I` and `J`
(a shortening pattern). -/
def Short (I J : Fin 3) (ν : List (Fin 3)) : Prop :=
  ∃ k : Fin 3, k ≠ I ∧ k ≠ J ∧ ∃ (a b c : Fin 3) (B : List (Fin 3)), ν = k :: a :: b :: c :: k :: B

/-- Rotations preserve the set of consecutive pairs. -/
theorem steps_rotate_mem {Y : Type*} (w : List Y) (r : ℕ) (p : Y × Y) :
    p ∈ steps (w.rotate r) ↔ p ∈ steps w := by
  rw [steps_rotate, List.mem_rotate]

/-- Adjacent entries of a cyclic word form a step. -/
private theorem adj_mem {Y : Type*} (A C : List Y) (x y : Y) :
    (x, y) ∈ steps (A ++ x :: y :: C) := by
  refine (steps_rotate_mem _ A.length _).1 ?_
  rw [List.rotate_append_length_eq]
  simp [steps]

/-- Two adjacent entries of a proper cyclic word differ. -/
private theorem ne_of_adj (μ A C : List (Fin 3)) (x y : Fin 3) (hμ : Proper μ)
    (h : μ = A ++ x :: y :: C) : x ≠ y := by
  subst h
  exact hμ _ (adj_mem A C x y)

/-- Rotations of a proper cyclic word are proper. -/
private theorem proper_rotate (μ : List (Fin 3)) (r : ℕ) (hμ : Proper μ) :
    Proper (μ.rotate r) :=
  fun p hp => hμ p ((steps_rotate_mem μ r p).1 hp)

private theorem third_label : ∀ I J : Fin 3, ∃ k, k ≠ I ∧ k ≠ J := by decide

/-- Count vertices by their two incident labels, the consecutive pairs of the cyclic word. -/
private def misses (A : Fin 3) (p : Fin 3 × Fin 3) : ℕ :=
  if p.1 ≠ A ∧ p.2 ≠ A then 1 else 0

/-- Each A-edge accounts for two vertices. The others miss A. -/
private theorem odd_missing (μ : List (Fin 3)) (hμ : Proper μ) (hodd : Odd μ.length)
    (A : Fin 3) : Odd ((steps μ).map (misses A)).sum := by
  let hit := fun x : Fin 3 => if x = A then 1 else 0
  have split : (steps μ).map (fun p => misses A p + hit p.1 + hit p.2) =
      (steps μ).map (fun _ => 1) := by
    apply List.map_congr_left
    intro p hp
    have := hμ p hp
    unfold misses hit
    split_ifs <;> simp_all
  have left : (steps μ).map (fun p => hit p.1) = μ.map hit := by
    change (steps μ).map (hit ∘ Prod.fst) = _
    rw [← List.map_map, steps, List.map_fst_zip (by simp)]
  have right : (steps μ).map (fun p => hit p.2) = (μ.map hit).rotate 1 := by
    change (steps μ).map (hit ∘ Prod.snd) = _
    rw [← List.map_map, steps, List.map_snd_zip (by simp), List.map_rotate]
  have count := congrArg List.sum split
  rw [List.sum_map_add, List.sum_map_add, left, right, (List.rotate_perm _ _).sum_eq,
    List.map_const', List.sum_replicate_nat, Nat.mul_one] at count
  rw [show (steps μ).length = μ.length by simp [steps]] at count
  rw [Nat.odd_iff] at hodd ⊢
  omega

/-- Each vertex missing A is at exactly one end of a k-edge. -/
private theorem end_count : ∀ A k x y : Fin 3, k ≠ A → x ≠ y →
    misses A (x,y) = (if y = k then misses A (x,y) else 0) +
      (if x = k then misses A (x,y) else 0) := by decide

/-- Some k-edge has exactly one endpoint missing A, giving the paper's BCA
up to reversal. Otherwise the k-edges pair all vertices missing A. -/
private theorem flank_of_odd (μ : List (Fin 3)) (hμ : Proper μ) (hodd : Odd μ.length)
    (A k : Fin 3) (hne : k ≠ A) :
    ∃ r : ℕ, ∃ (x y : Fin 3) (M : List (Fin 3)),
      μ.rotate r = k :: y :: (M ++ [x]) ∧ x ≠ y := by
  let before := fun p : Fin 3 × Fin 3 => if p.2 = k then misses A p else 0
  let after := fun p : Fin 3 × Fin 3 => if p.1 = k then misses A p else 0
  have odd := odd_missing μ hμ hodd A
  have ends : (steps μ).map (misses A) = (steps μ).map (fun p => before p + after p) :=
    List.map_congr_left fun p hp => end_count A k p.1 p.2 hne (hμ p hp)
  rw [ends, List.sum_map_add] at odd
  -- Compare the two ends of each edge by shifting the second list one step.
  obtain ⟨i, hi, diff⟩ : ∃ i, ∃ hi : i < (steps μ).length,
      before (steps μ)[i] ≠ after (((steps μ).rotate 1)[i]'(by simpa using hi)) := by
    by_contra! same
    have he : (steps μ).map before = ((steps μ).rotate 1).map after := by
      apply List.ext_getElem
      · simp
      · intro i hi _
        rw [List.getElem_map, List.getElem_map]
        exact same i (by simpa using hi)
    rw [he, List.map_rotate, (List.rotate_perm _ _).sum_eq, Nat.odd_iff] at odd
    omega
  -- Rotate the two unequal contributions to the front, then read off x, k, y.
  have hi' : i < ((steps μ).rotate 1).length := by simpa using hi
  have left := (List.head?_rotate hi).trans (List.getElem?_eq_getElem hi)
  have right := (List.head?_rotate hi').trans (List.getElem?_eq_getElem hi')
  rw [← steps_rotate] at left
  rw [List.rotate_rotate, Nat.add_comm 1 i, ← List.rotate_rotate, ← steps_rotate μ i] at right
  generalize (steps μ)[i] = p at left diff
  generalize ((steps μ).rotate 1)[i] = q at right diff
  rcases hrot : μ.rotate i with _ | ⟨x, _ | ⟨c, _ | ⟨y, M⟩⟩⟩
  · rw [hrot] at left
    simp [steps] at left
  · have h := proper_rotate μ i hμ
    rw [hrot] at h
    exact (h (x,x) (by simp [steps]) rfl).elim
  · have h := congrArg List.length hrot
    simp at h
    simp [Nat.odd_iff, h] at hodd
  rw [hrot] at left right
  simp [steps] at left right
  subst p q
  have hc : c = k := by
    by_contra hn
    simp [before, after, hn] at diff
  subst c
  refine ⟨i + 1, x, y, M, ?_, ?_⟩
  · rw [← List.rotate_rotate, hrot]
    simp
  · intro h
    simp [before, after, misses, h, and_comm] at diff

/-- Every third label occurs on a properly labelled odd cycle. -/
theorem two_letter_parity (μ : List (Fin 3)) (hμ : Proper μ) (hodd : Odd μ.length)
    (I J : Fin 3) (_hIJ : I ≠ J) : ∃ x ∈ μ, x ≠ I ∧ x ≠ J := by
  obtain ⟨k, hkI, hkJ⟩ := third_label I J
  obtain ⟨r, x, y, M, hr, _⟩ := flank_of_odd μ hμ hodd I k hkI
  refine ⟨k, (List.mem_rotate (n := r)).mp ?_, hkI, hkJ⟩
  rw [hr]
  exact List.mem_cons_self

/-- Rotate to a k-edge with distinct neighbouring labels. -/
theorem flank (μ : List (Fin 3)) (hμ : Proper μ) (hodd : Odd μ.length) (k : Fin 3)
    (_hk : k ∈ μ) : ∃ r : ℕ, ∃ (x y : Fin 3) (M : List (Fin 3)),
      μ.rotate r = k :: y :: (M ++ [x]) ∧ x ≠ y := by
  obtain ⟨A, hA, _⟩ := third_label k k
  exact flank_of_odd μ hμ hodd A k hA.symm

/-- The order of roles does not matter. -/
theorem winForm_comm (I J : Fin 3) (ν : List (Fin 3)) : WinForm I J ν ↔ WinForm J I ν := by
  unfold WinForm
  constructor
  · rintro ⟨a0, a1, a2, a3, a4, a5, a6, e, B, h1, h2, cfg, hc, h⟩
    exact ⟨a0, a1, a2, a3, a4, a5, a6, e, B, h1, h2, cfg, hc, h.symm⟩
  · rintro ⟨a0, a1, a2, a3, a4, a5, a6, e, B, h1, h2, cfg, hc, h⟩
    exact ⟨a0, a1, a2, a3, a4, a5, a6, e, B, h1, h2, cfg, hc, h.symm⟩

/-- A list of length at least four ends with four entries. -/
private theorem split4 {α : Type*} (L : List α) : 4 ≤ L.length →
    ∃ (R : List α) (a b c d : α), L = R ++ [a, b, c, d] := by
  induction L with
  | nil => intro h; simp at h
  | cons x L ih =>
    intro h
    by_cases hL : 4 ≤ L.length
    · obtain ⟨R, a, b, c, d, hR⟩ := ih hL
      exact ⟨x :: R, a, b, c, d, by rw [hR]; simp⟩
    · have h3 : L.length = 3 := by simp at h; omega
      rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, L⟩⟩⟩⟩
      · simp at h3
      · simp at h3
      · simp at h3
      · exact ⟨[], x, a, b, c, rfl⟩
      · simp at h3

/-- A list of length at least two starts with two entries. -/
private theorem exists_two_cons {α : Type*} (L : List α) (h : 2 ≤ L.length) :
    ∃ (a b : α) (B : List α), L = a :: b :: B := by
  rcases L with _ | ⟨a, _ | ⟨b, B⟩⟩
  · simp at h
  · simp at h
  · exact ⟨a, b, B, rfl⟩

/-- Window witness with explicit entries. -/
private theorem winForm_intro (I J a0 a1 a2 a3 a4 a5 a6 e : Fin 3) (B : List (Fin 3))
    (hl : (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: B).getLast? = some e)
    (cfg : ℕ × ℕ × ℕ × ℕ) (hc : cfg ∈ table)
    (hw : WinOK cfg I J (fun t => ([e, a0, a1, a2, a3, a4, a5, a6] : List (Fin 3)).getD t 0) ∨
      WinOK cfg J I (fun t => ([e, a0, a1, a2, a3, a4, a5, a6] : List (Fin 3)).getD t 0)) :
    WinForm I J (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: B) :=
  ⟨a0, a1, a2, a3, a4, a5, a6, e, B, rfl, hl, cfg, hc, hw⟩

/-- The two alternatives after a given edge, and the forced label between
two differently labelled edges. -/
private theorem fin3_c3 : ∀ I J K c3 : Fin 3, K ≠ I → K ≠ J → I ≠ J → c3 ≠ K →
    c3 = I ∨ c3 = J := by decide

private theorem fin3_e2 : ∀ I J K e2 e3 : Fin 3, K ≠ I → K ≠ J → I ≠ J → e2 ≠ J →
    e2 ≠ e3 → e3 = K → e2 = I := by decide

/-- Group the eight extensions in the table after Figure 7 by their conclusions:
panel (a), panel (b), fourth edge C, third edge C. To use the same table in
reverse, interchange A and B. -/
private theorem extension_rows : ∀ A B C x y z : Fin 3,
    C ≠ A → C ≠ B → A ≠ B → A ≠ x → x ≠ y → y ≠ z →
    (((x = B ∨ x = C) ∧ y = A ∧ z = B) ∨ (x = C ∧ y = B ∧ z = A)) ∨
    ((((x = B ∨ x = C) ∧ y = A) ∨ (x = C ∧ y = B)) ∧ z = C) ∨
    (x = B ∧ y = C ∧ (z = A ∨ z = B)) := by
  intro A B C x y z hCA hCB hAB hAx hxy hyz
  have afterA := fun t => fin3_c3 B C A t hAB hCA.symm hCB.symm
  have afterB := fun t => fin3_c3 A C B t hAB.symm hCB.symm hCA.symm
  have afterC := fun t => fin3_c3 A B C t hCA hCB hAB
  rcases afterA x hAx.symm with rfl | rfl
  · rcases afterB y hxy.symm with rfl | rfl
    · rcases afterA z hyz.symm with rfl | rfl
      · exact .inl (.inl ⟨.inl rfl, rfl, rfl⟩)  -- BAB
      · exact .inr (.inl ⟨.inl ⟨.inl rfl, rfl⟩, rfl⟩)  -- BAC
    · exact .inr (.inr ⟨rfl, rfl, afterC z hyz.symm⟩)  -- BCA, BCB
  · rcases afterC y hxy.symm with rfl | rfl
    · rcases afterA z hyz.symm with rfl | rfl
      · exact .inl (.inl ⟨.inr rfl, rfl, rfl⟩)  -- CAB
      · exact .inr (.inl ⟨.inl ⟨.inr rfl, rfl⟩, rfl⟩)  -- CAC
    · rcases afterB z hyz.symm with rfl | rfl
      · exact .inl (.inr ⟨rfl, rfl, rfl⟩)  -- CBA
      · exact .inr (.inl ⟨.inr ⟨rfl, rfl⟩, rfl⟩)  -- CBC

/-- In the extension table the middle BCA is J K I. The right extension is
`c2 c3 c4`, the left extension `e4 e3 e2`. -/
theorem local_big (I J K : Fin 3) (hKI : K ≠ I) (hKJ : K ≠ J) (hIJ : I ≠ J)
    (M : List (Fin 3)) (hμ : Proper (K :: I :: (M ++ [J]))) (hn : 11 ≤ M.length + 3) :
    ∃ r : ℕ, WinForm I J ((K :: I :: (M ++ [J])).rotate r) ∨
      Short I J ((K :: I :: (M ++ [J])).rotate r) := by
  obtain ⟨c2, c3, c4, M1, rfl⟩ : ∃ c2 c3 c4 M1, M = c2 :: c3 :: c4 :: M1 := by
    rcases M with _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, M1⟩⟩⟩
    all_goals first
      | exact ⟨_, _, _, _, rfl⟩
      | simp at hn
  obtain ⟨R, e5, e4, e3, e2, rfl⟩ : ∃ (R : List (Fin 3)) (e5 e4 e3 e2 : Fin 3),
      M1 = R ++ [e5, e4, e3, e2] := by
    obtain ⟨R, a, b, c, d, h⟩ := split4 M1 (by simp at hn; omega)
    exact ⟨R, a, b, c, d, h⟩
  have hL : K :: I :: (c2 :: c3 :: c4 :: (R ++ [e5, e4, e3, e2]) ++ [J]) =
      (K :: I :: c2 :: c3 :: c4 :: R) ++ [e5, e4, e3, e2, J] := by simp
  rw [hL] at hμ ⊢
  have hIc2 : I ≠ c2 :=
    ne_of_adj _ [K] (c3 :: c4 :: (R ++ [e5, e4, e3, e2, J])) I c2 hμ (by simp)
  have hc2c3 : c2 ≠ c3 :=
    ne_of_adj _ [K, I] (c4 :: (R ++ [e5, e4, e3, e2, J])) c2 c3 hμ (by simp)
  have hc3c4 : c3 ≠ c4 :=
    ne_of_adj _ [K, I, c2] (R ++ [e5, e4, e3, e2, J]) c3 c4 hμ (by simp)
  have he2J : e2 ≠ J :=
    ne_of_adj _ (K :: I :: c2 :: c3 :: c4 :: R ++ [e5, e4, e3]) [] e2 J hμ (by simp)
  have he3e2 : e3 ≠ e2 :=
    ne_of_adj _ (K :: I :: c2 :: c3 :: c4 :: R ++ [e5, e4]) [J] e3 e2 hμ (by simp)
  have he4e3 : e4 ≠ e3 :=
    ne_of_adj _ (K :: I :: c2 :: c3 :: c4 :: R ++ [e5]) [e2, J] e4 e3 hμ (by simp)
  rcases extension_rows I J K c2 c3 c4 hKI hKJ hIJ hIc2 hc2c3 hc3c4 with
    forward | ⟨_, hc4K⟩ | ⟨hc2J, hc3K, _⟩
  · -- Read to the right: panels (a) and (b).
    obtain ⟨a5, a6, B, hT⟩ := exists_two_cons (R ++ [e5, e4, e3, e2, J]) (by simp)
    have hν0 : (K :: I :: c2 :: c3 :: c4 :: R) ++ [e5, e4, e3, e2, J] =
        K :: I :: c2 :: c3 :: c4 :: (a5 :: a6 :: B) := by
      rw [← hT]
      simp
    rcases forward with ⟨_, hc3I, hc4J⟩ | ⟨_, hc3J, hc4I⟩
    · refine ⟨0, Or.inl ?_⟩
      rw [List.rotate_zero, hν0]
      refine winForm_intro I J K I c2 c3 c4 a5 a6 J B ?_ (3, 4, 0, 1) (by decide) (Or.inl ?_)
      · rw [← hν0, List.getLast?_append]
        simp
      · simp [WinOK, hc3I, hc4J, hKI, hKJ, hIJ, hIJ.symm]
    · refine ⟨0, Or.inl ?_⟩
      rw [List.rotate_zero, hν0]
      refine winForm_intro I J K I c2 c3 c4 a5 a6 J B ?_ (4, 3, 0, 1) (by decide) (Or.inl ?_)
      · rw [← hν0, List.getLast?_append]
        simp
      · simp [WinOK, hc3J, hc4I, hKI, hKJ, hIJ, hIJ.symm]
  · -- pattern `K I c2 c3 K`: a shortening at rotation 0
    refine ⟨0, Or.inr ?_⟩
    rw [List.rotate_zero]
    exact ⟨K, hKI, hKJ, I, c2, c3, R ++ [e5, e4, e3, e2, J], by rw [hc4K]; simp⟩
  -- The right extension is BCA or BCB. Read to the left and interchange I and J.
  rcases extension_rows J I K e2 e3 e4 hKJ hKI hIJ.symm he2J.symm he3e2.symm he4e3.symm with
    backward | ⟨_, he4K⟩ | ⟨he2I, he3K, _⟩
  · -- The reflected panels (a) and (b).
    refine ⟨(K :: I :: c2 :: c3 :: c4 :: R).length, Or.inl ?_⟩
    rw [List.rotate_append_length_eq]
    rw [show [e5, e4, e3, e2, J] ++ (K :: I :: c2 :: c3 :: c4 :: R) =
        e5 :: e4 :: e3 :: e2 :: J :: K :: I :: (c2 :: c3 :: c4 :: R) by simp]
    obtain ⟨e, he⟩ : ∃ e,
        (e5 :: e4 :: e3 :: e2 :: J :: K :: I :: (c2 :: c3 :: c4 :: R)).getLast? = some e :=
      ⟨_, List.getLast?_cons⟩
    rcases backward with ⟨_, he3, he4⟩ | ⟨_, he3, he4⟩
    · refine winForm_intro I J e5 e4 e3 e2 J K I e (c2 :: c3 :: c4 :: R) he (2, 1, 6, 5)
        (by decide) (Or.inr ?_)
      simp [WinOK, he3, he4, hKI, hKJ, hIJ, hIJ.symm]
    · refine winForm_intro I J e5 e4 e3 e2 J K I e (c2 :: c3 :: c4 :: R) he (1, 2, 6, 5)
        (by decide) (Or.inr ?_)
      simp [WinOK, he3, he4, hKI, hKJ, hIJ, hIJ.symm]
  · -- pattern `K e3 e2 J K` at rotation `n - 4`
    refine ⟨(K :: I :: c2 :: c3 :: c4 :: R ++ [e5]).length, Or.inr ?_⟩
    rw [show (K :: I :: c2 :: c3 :: c4 :: R) ++ [e5, e4, e3, e2, J] =
        ((K :: I :: c2 :: c3 :: c4 :: R) ++ [e5]) ++ [e4, e3, e2, J] by simp,
      List.rotate_append_length_eq]
    exact ⟨K, hKI, hKJ, e3, e2, J, I :: c2 :: c3 :: c4 :: (R ++ [e5]), by rw [he4K]; simp⟩
  · -- Third edge K on both sides gives K I J K I J K, panel (d).
    refine ⟨(K :: I :: c2 :: c3 :: c4 :: R ++ [e5, e4, e3]).length, Or.inl ?_⟩
    rw [show (K :: I :: c2 :: c3 :: c4 :: R) ++ [e5, e4, e3, e2, J] =
        ((K :: I :: c2 :: c3 :: c4 :: R) ++ [e5, e4, e3]) ++ [e2, J] by simp,
      List.rotate_append_length_eq]
    rw [show [e2, J] ++ (K :: I :: c2 :: c3 :: c4 :: R ++ [e5, e4, e3]) =
        e2 :: J :: K :: I :: c2 :: c3 :: c4 :: (R ++ [e5, e4, e3]) by simp]
    refine winForm_intro I J e2 J K I c2 c3 c4 e3 (R ++ [e5, e4, e3]) ?_ (0, 1, 5, 0)
      (by decide) (Or.inl ?_)
    · rw [show e2 :: J :: K :: I :: c2 :: c3 :: c4 :: (R ++ [e5, e4, e3]) =
          (e2 :: J :: K :: I :: c2 :: c3 :: c4 :: R) ++ [e5, e4, e3] by simp,
        List.getLast?_append]
      simp
    · simp [WinOK, he2I, he3K, hc2J, hc3K, hKI, hKJ, hIJ, hIJ.symm]

/-- For d = 7 the fourth edge in one direction is the third in the other.
Read the extension table from J K I. In the last two cases rotate once to
make the chosen K-edge enter vertex 0 (vertex 6 in the reflected picture). -/
theorem local_seven (I J K c2 c3 c4 c5 : Fin 3) (hKI : K ≠ I) (hKJ : K ≠ J) (hIJ : I ≠ J)
    (hμ : Proper [K, I, c2, c3, c4, c5, J]) :
    ∃ r : ℕ, WinForm I J ([K, I, c2, c3, c4, c5, J].rotate r) := by
  have hIc2 : I ≠ c2 := ne_of_adj _ [K] [c3, c4, c5, J] I c2 hμ rfl
  have hc2c3 : c2 ≠ c3 := ne_of_adj _ [K, I] [c4, c5, J] c2 c3 hμ rfl
  have hc3c4 : c3 ≠ c4 := ne_of_adj _ [K, I, c2] [c5, J] c3 c4 hμ rfl
  have hc4c5 : c4 ≠ c5 := ne_of_adj _ [K, I, c2, c3] [J] c4 c5 hμ rfl
  have hc5J : c5 ≠ J := ne_of_adj _ [K, I, c2, c3, c4] [] c5 J hμ rfl
  rcases extension_rows I J K c2 c3 c4 hKI hKJ hIJ hIc2 hc2c3 hc3c4 with
    forward | ⟨backward, hc4K⟩ | ⟨hc2J, hc3K, hc4⟩
  · -- The chosen K-edge is 01 in (a) or (b).
    refine ⟨0, ?_⟩
    rw [List.rotate_zero]
    rcases forward with ⟨_, hc3I, hc4J⟩ | ⟨_, hc3J, hc4I⟩
    · refine winForm_intro I J K I c2 c3 c4 c5 J J [] rfl (3, 4, 0, 1) (by decide) (.inl ?_)
      simp [WinOK, hc3I, hc4J, hKI, hKJ, hIJ, hIJ.symm]
    · refine winForm_intro I J K I c2 c3 c4 c5 J J [] rfl (4, 3, 0, 1) (by decide) (.inl ?_)
      simp [WinOK, hc3J, hc4I, hKI, hKJ, hIJ, hIJ.symm]
  · -- Fourth edge K: read backwards with I and J interchanged.
    have hc5I : c5 = I := fin3_e2 I J K c5 c4 hKI hKJ hIJ hc5J hc4c5.symm hc4K
    refine ⟨1, ?_⟩
    change WinForm I J [I, c2, c3, c4, c5, J, K]
    rcases backward with ⟨_, hc3I⟩ | ⟨hc2K, hc3J⟩
    · refine winForm_intro I J I c2 c3 c4 c5 J K K [] rfl (5, 4, 3, 6) (by decide) (.inr ?_)
      simp [WinOK, hc3I, hc4K, hc5I, hKI, hKJ, hIJ, hIJ.symm]
    · refine winForm_intro I J I c2 c3 c4 c5 J K K [] rfl (5, 4, 1, 6) (by decide) (.inr ?_)
      simp [WinOK, hc2K, hc3J, hc5I, hKI, hKJ, hIJ, hIJ.symm]
  · -- Third edge K: the word is K I J K x y J.
    refine ⟨1, ?_⟩
    change WinForm I J [I, c2, c3, c4, c5, J, K]
    rcases hc4 with hc4I | hc4J
    · -- x = I forces y = K, giving (d).
      have hc5K : c5 = K := fin3_e2 K J I c5 c4 hKI.symm hIJ hKJ hc5J hc4c5.symm hc4I
      refine winForm_intro I J I c2 c3 c4 c5 J K K [] rfl (0, 1, 5, 0) (by decide) (.inl ?_)
      simp [WinOK, hc2J, hc5K, hKI, hKJ, hIJ, hIJ.symm]
    · -- x = J: both y = I and y = K give (c).
      refine winForm_intro I J I c2 c3 c4 c5 J K K [] rfl (0, 1, 3, 0) (by decide) (.inl ?_)
      simp [WinOK, hc2J, hc3K, hc4J, hKI, hKJ, hIJ, hIJ.symm]

/-- `Short` is symmetric in its two labels. -/
private theorem short_comm (I J : Fin 3) (ν : List (Fin 3)) (h : Short I J ν) : Short J I ν := by
  obtain ⟨k, hkI, hkJ, a, b, c, B, hν⟩ := h
  exact ⟨k, hkJ, hkI, a, b, c, B, hν⟩

/-- The two labels `y, x` of a flank are the labels `I, J` in some order. -/
private theorem fin3_pair : ∀ I J k x y : Fin 3, I ≠ J → k ≠ I → k ≠ J → x ≠ y → x ≠ k →
    y ≠ k → (y = I ∧ x = J) ∨ (y = J ∧ x = I) := by decide

/-- Swapping the roles of the two labels in a window or a shortening. -/
private theorem win_perm (I J y x : Fin 3) (ν : List (Fin 3))
    (hyx : (y = I ∧ x = J) ∨ (y = J ∧ x = I)) (h : WinForm y x ν) : WinForm I J ν := by
  rcases hyx with ⟨hy, hx⟩ | ⟨hy, hx⟩
  · rw [hy, hx] at h
    exact h
  · rw [hy, hx] at h
    exact (winForm_comm I J ν).2 h

/-- Swapping the roles of the two labels in a window or a shortening (either kind). -/
private theorem win_or_short_perm (I J y x : Fin 3) (ν : List (Fin 3))
    (hyx : (y = I ∧ x = J) ∨ (y = J ∧ x = I)) (h : WinForm y x ν ∨ Short y x ν) :
    WinForm I J ν ∨ Short I J ν := by
  rcases hyx with ⟨hy, hx⟩ | ⟨hy, hx⟩
  · rw [hy, hx] at h
    exact h
  · rw [hy, hx] at h
    rcases h with h | h
    · exact Or.inl ((winForm_comm I J ν).2 h)
    · exact Or.inr (short_comm J I ν h)

/-- For the lengths in Lemma 15, rotate to a shortening in Case 1 or to a
configuration from Figure 7 in Case 2. -/
theorem comb_main (μ : List (Fin 3)) (hμ : Proper μ) (hodd : Odd μ.length) (h7 : 7 ≤ μ.length)
    (h4 : μ.length % 4 = 3) (I J : Fin 3) (hIJ : I ≠ J) :
    ∃ r : ℕ, WinForm I J (μ.rotate r) ∨ (11 ≤ μ.length ∧ Short I J (μ.rotate r)) := by
  -- Case 1: use the induction step whenever a five-edge shortening is available.
  by_cases hcase : ∃ r, 11 ≤ μ.length ∧ Short I J (μ.rotate r)
  · obtain ⟨r, hr⟩ := hcase
    exact ⟨r, Or.inr hr⟩
  -- Case 2: find BCA by parity, then extend it using Figure 7.
  obtain ⟨k, hkI, hkJ⟩ := third_label I J
  obtain ⟨r, x, y, M, hr, hxy⟩ := flank_of_odd μ hμ hodd I k hkI
  have hνpr : Proper (k :: y :: (M ++ [x])) := hr ▸ proper_rotate μ r hμ
  have hνlen : μ.length = M.length + 3 := by
    have := congrArg List.length hr
    simp at this
    omega
  have hky : k ≠ y := ne_of_adj _ [] (M ++ [x]) k y hνpr rfl
  have hkx : k ≠ x := by
    have hp := proper_rotate (k :: y :: (M ++ [x])) (k :: y :: M).length hνpr
    have heq : (k :: y :: (M ++ [x])).rotate (k :: y :: M).length =
        x :: (k :: y :: M) := by
      simp
    rw [heq] at hp
    exact (ne_of_adj _ [] (y :: M) x k hp rfl).symm
  have hfin := fin3_pair I J k x y hIJ hkI hkJ hxy hkx.symm hky.symm
  rcases Nat.lt_or_ge μ.length 11 with hlt | hge
  · -- length seven
    have hlen7 : μ.length = 7 := by omega
    have hM4 : M.length = 4 := by omega
    obtain ⟨c2, c3, c4, c5, rfl⟩ : ∃ c2 c3 c4 c5, M = [c2, c3, c4, c5] := by
      rcases M with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, M⟩⟩⟩⟩⟩
      all_goals first
        | exact ⟨_, _, _, _, rfl⟩
        | simp at hM4
    obtain ⟨r', hW⟩ := local_seven y x k c2 c3 c4 c5 hky hkx hxy.symm hνpr
    refine ⟨r + r', Or.inl ?_⟩
    rw [← List.rotate_rotate μ r r', hr]
    exact win_perm I J y x _ hfin hW
  · -- length at least eleven
    obtain ⟨r', hW⟩ := local_big y x k hky hkx hxy.symm M hνpr (by omega)
    refine ⟨r + r', ?_⟩
    rw [← List.rotate_rotate μ r r', hr]
    rcases win_or_short_perm I J y x _ hfin hW with h | h
    · exact Or.inl h
    · exfalso
      apply hcase
      refine ⟨r + r', hge, ?_⟩
      rw [← List.rotate_rotate μ r r', hr]
      exact h

/-- The four coloured edges in the middle row of Figure 7. -/
def Dg (cfg : ℕ × ℕ × ℕ × ℕ) : Multiset (Sym2 (Fin 7)) :=
  ({s((Fin.ofNat 7 cfg.2.2.1), (Fin.ofNat 7 cfg.1)),
    s((Fin.ofNat 7 cfg.2.2.1), (Fin.ofNat 7 (cfg.1 + 1))),
    s((Fin.ofNat 7 cfg.2.2.2), (Fin.ofNat 7 cfg.2.1)),
    s((Fin.ofNat 7 cfg.2.2.2), (Fin.ofNat 7 (cfg.2.1 + 1)))} :
    Multiset (Sym2 (Fin 7)))

/-- The two highlighted edges of the original path in the top row. -/
def Qg (cfg : ℕ × ℕ × ℕ × ℕ) : Multiset (Sym2 (Fin 7)) :=
  ({s((Fin.ofNat 7 cfg.1), (Fin.ofNat 7 (cfg.1 + 1))),
    s((Fin.ofNat 7 cfg.2.1), (Fin.ofNat 7 (cfg.2.1 + 1)))} :
    Multiset (Sym2 (Fin 7)))

/-- Used edges except the closing edge 60. In (c) and (d), edge 01 occurs
in both `Dg` and `Qg`: the second detour uses the edge released by the first. -/
def F7Of (cfg : ℕ × ℕ × ℕ × ℕ) : Multiset (Sym2 (Fin 7)) :=
  pathE [0, 1, 2, 3, 4, 5, 6] + Dg cfg - Qg cfg

/-- The three 4-cycles in each column of Figure 7, in solid, dashed, dotted
order. Reading T backwards numbers the seven vertices by v ↦ 6 - v. -/
def sqOf (cfg : ℕ × ℕ × ℕ × ℕ) : List (List (Fin 7)) :=
  let a : List (List (Fin 7)) := [[0, 2, 4, 5], [1, 3, 4, 6], [2, 5, 3, 6]]
  let b : List (List (Fin 7)) := [[0, 2, 4, 3], [1, 5, 4, 6], [2, 5, 3, 6]]
  let c : List (List (Fin 7)) := [[0, 4, 1, 5], [1, 2, 4, 6], [2, 5, 3, 6]]
  let d : List (List (Fin 7)) := [[0, 4, 1, 3], [1, 2, 4, 6], [2, 5, 3, 6]]
  match cfg with
  | (3, 4, 0, 1) => a
  | (4, 3, 0, 1) => b
  | (0, 1, 3, 0) => c
  | (0, 1, 5, 0) => d
  | (2, 1, 6, 5) => a.map (List.map Fin.rev)
  | (1, 2, 6, 5) => b.map (List.map Fin.rev)
  | (5, 4, 3, 6) => c.map (List.map Fin.rev)
  | (5, 4, 1, 6) => d.map (List.map Fin.rev)
  | _ => []

set_option maxRecDepth 20000 in
theorem cfg_facts : ∀ cfg ∈ table,
    s((6 : Fin 7), 0) ::ₘ F7Of cfg + allCycEdges (sqOf cfg) =
      allPairs (Finset.univ : Finset (Fin 7)) ∧
    pathE [0, 1, 2, 3, 4, 5, 6] + Dg cfg = F7Of cfg + Qg cfg ∧
    ∀ l ∈ sqOf cfg, l.Nodup ∧ l.length = 4 := by
  decide


def GoodW (i j : Fin 3) (w : List (X × Fin 3)) : Prop :=
  ∃ p ∈ steps w, ∃ p' ∈ steps w, ∃ m ∈ steps w, ∃ m' ∈ steps w, ∃ L : List (List X),
    p.1.2 = i ∧ p'.1.2 = j ∧ m.1.2 ≠ i ∧ m.2.2 ≠ i ∧ m'.1.2 ≠ j ∧ m'.2.2 ≠ j ∧
    IsLocal L ((w.length - 3) / 4) ∧
    cycEdges (w.map Prod.fst) +
        ({s(m.2.1, p.1.1), s(m.2.1, p.2.1), s(m'.2.1, p'.1.1), s(m'.2.1, p'.2.1)} :
          Multiset (Sym2 X)) + allCycEdges L =
      allPairs (w.map Prod.fst).toFinset + {s(p.1.1, p.2.1), s(p'.1.1, p'.2.1)}

omit [DecidableEq X] in
theorem isLocal_mono {L : List (List X)} {h h' : ℕ} (hL : IsLocal L h) (hle : h ≤ h') :
    IsLocal L h' :=
  ⟨hL.1, le_trans hL.2 hle⟩

omit [DecidableEq X] in
theorem isLocal_zero_of (L : List (List X)) (h : ∀ l ∈ L, l.Nodup ∧ l.length = 4) :
    IsLocal L 0 := by
  refine ⟨fun l hl => ⟨(h l hl).1, Or.inl (h l hl).2⟩, ?_⟩
  have : (L.filter fun l => l.length = 6) = [] := by
    rw [List.filter_eq_nil_iff]
    intro l hl
    simp [(h l hl).2]
  simp [this]

omit [DecidableEq X] in
theorem ofFn_P6 (x : Fin 7 → X) : List.ofFn x = ([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map x := by
  rw [List.ofFn_eq_map]
  congr 1

theorem fin_ofNat_eq (t : ℕ) (ht : t < 7) : Fin.ofNat 7 t = (⟨t, ht⟩ : Fin 7) := by
  ext; simp [Nat.mod_eq_of_lt ht]

theorem lab_shift (e : Fin 3) (c : Fin 7 → Fin 3) (t : ℕ) (ht : t < 7) :
    ([e, c 0, c 1, c 2, c 3, c 4, c 5, c 6] : List (Fin 3)).getD (t + 1) 0 = c (Fin.ofNat 7 t) := by
  interval_cases t <;> rfl

theorem cfg_bounds : ∀ cfg ∈ table, cfg.1 < 6 ∧ cfg.2.1 < 6 ∧ cfg.2.2.1 < 7 ∧ cfg.2.2.2 < 7 := by
  decide

omit [DecidableEq X] in
theorem winword_getElem (x : Fin 7 → X) (c : Fin 7 → Fin 3) (Bw : List (X × Fin 3))
    (t : ℕ) (ht : t < 7) (h : t < ((List.ofFn fun t : Fin 7 => (x t, c t)) ++ Bw).length) :
    ((List.ofFn fun t : Fin 7 => (x t, c t)) ++ Bw)[t] =
      (x (Fin.ofNat 7 t), c (Fin.ofNat 7 t)) := by
  have h7 : t < (List.ofFn fun t : Fin 7 => (x t, c t)).length := by simpa using ht
  rw [List.getElem_append_left h7, List.getElem_ofFn, fin_ofNat_eq t ht]

theorem window_good (I J : Fin 3) (x : Fin 7 → X) (hx : Function.Injective x) (c : Fin 7 → Fin 3)
    (e : Fin 3) (Bw : List (X × Fin 3)) (hBlen : Bw.length % 4 = 0)
    (hnd : (List.ofFn x ++ Bw.map Prod.fst).Nodup)
    (hlast : (((List.ofFn fun t : Fin 7 => (x t, c t)) ++ Bw).map Prod.snd).getLast? = some e)
    (cfg : ℕ × ℕ × ℕ × ℕ) (hcfg : cfg ∈ table)
    (hW : WinOK cfg I J
      (fun t => ([e, c 0, c 1, c 2, c 3, c 4, c 5, c 6] : List (Fin 3)).getD t 0)) :
    GoodW I J ((List.ofFn fun t : Fin 7 => (x t, c t)) ++ Bw) := by
  obtain ⟨hA, hB, hsq⟩ := cfg_facts cfg hcfg
  obtain ⟨hb1, hb2, hb3, hb4⟩ := cfg_bounds cfg hcfg
  obtain ⟨pe, pe2, z, z2⟩ := cfg
  dsimp only at hb1 hb2 hb3 hb4
  simp only [WinOK] at hW
  obtain ⟨hW1, hW2, hW3, hW4, hW5, hW6⟩ := hW
  set w := (List.ofFn fun t : Fin 7 => (x t, c t)) ++ Bw with hw
  have hwlen : w.length = 7 + Bw.length := by simp [hw]; omega
  have hget : ∀ t (ht : t < 7) (h : t < w.length), w[t] = (x (Fin.ofNat 7 t), c (Fin.ofNat 7 t)) :=
    fun t ht h => winword_getElem x c Bw t ht h
  have hwmap : w.map Prod.fst =
      ([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map x ++ Bw.map Prod.fst := by
    rw [hw, List.map_append, List.map_ofFn, ofFn_P6]
    rfl
  have hwne : w ≠ [] := by
    intro h0; rw [h0] at hwlen; simp only [List.length_nil] at hwlen; omega
  have hBn : (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map x ++ Bw.map Prod.fst).Nodup := by
    rw [← ofFn_P6]; exact hnd
  obtain ⟨L, hL, hid⟩ := window_vertex x hx (F7Of (pe, pe2, z, z2)) (sqOf (pe, pe2, z, z2))
    (Dg (pe, pe2, z, z2)) (Qg (pe, pe2, z, z2)) (isLocal_zero_of _ (fun l hl => hsq l hl))
    hA hB (Bw.map Prod.fst) hBn (Bw.length / 4) (by simp; omega)
  have hpmem : ((x (Fin.ofNat 7 pe), c (Fin.ofNat 7 pe)),
      (x (Fin.ofNat 7 (pe + 1)), c (Fin.ofNat 7 (pe + 1)))) ∈ steps w := by
    have h := mem_steps_of_index' w pe (by omega)
    rwa [hget pe (by omega) (by omega), hget (pe + 1) (by omega) (by omega)] at h
  have hp2mem : ((x (Fin.ofNat 7 pe2), c (Fin.ofNat 7 pe2)),
      (x (Fin.ofNat 7 (pe2 + 1)), c (Fin.ofNat 7 (pe2 + 1)))) ∈ steps w := by
    have h := mem_steps_of_index' w pe2 (by omega)
    rwa [hget pe2 (by omega) (by omega), hget (pe2 + 1) (by omega) (by omega)] at h
  have detour : ∀ z' (hz : z' < 7), ∃ m ∈ steps w, m.2.1 = x (Fin.ofNat 7 z') ∧
      m.2.2 = c (Fin.ofNat 7 z') ∧
      m.1.2 = ([e, c 0, c 1, c 2, c 3, c 4, c 5, c 6] : List (Fin 3)).getD z' 0 := by
    intro z' hz
    rcases z' with _ | k
    · have hl : (w.getLast hwne).2 = e := by
        have h1 : w.getLast? = some (w.getLast hwne) := List.getLast?_eq_some_getLast hwne
        rw [List.getLast?_map, h1] at hlast
        simpa using hlast
      refine ⟨(w.getLast hwne, w.head hwne), mem_steps_wrap w hwne, ?_, ?_, ?_⟩
      · rw [List.head_eq_getElem hwne, hget 0 (by norm_num) (by omega)]
      · rw [List.head_eq_getElem hwne, hget 0 (by norm_num) (by omega)]
      · exact hl
    · have hk : k < 7 := by omega
      refine ⟨(w[k], w[k + 1]), ?_, ?_, ?_, ?_⟩
      · exact mem_steps_of_index' w k (by omega)
      · rw [hget (k + 1) (by omega) (by omega)]
      · rw [hget (k + 1) (by omega) (by omega)]
      · rw [hget k hk (by omega)]
        exact (lab_shift e c k hk).symm
  obtain ⟨m, hm, hm21, hm22, hm11⟩ := detour z hb3
  obtain ⟨m', hm', hm'21, hm'22, hm'11⟩ := detour z2 hb4
  have hD : ({s(x (Fin.ofNat 7 z), x (Fin.ofNat 7 pe)),
      s(x (Fin.ofNat 7 z), x (Fin.ofNat 7 (pe + 1))),
      s(x (Fin.ofNat 7 z2), x (Fin.ofNat 7 pe2)),
      s(x (Fin.ofNat 7 z2), x (Fin.ofNat 7 (pe2 + 1)))} :
        Multiset (Sym2 X)) = (Dg (pe, pe2, z, z2)).map (Sym2.map x) := by
    simp [Dg, Sym2.map_mk]
  have hQ : ({s(x (Fin.ofNat 7 pe), x (Fin.ofNat 7 (pe + 1))),
      s(x (Fin.ofNat 7 pe2), x (Fin.ofNat 7 (pe2 + 1)))} : Multiset (Sym2 X)) =
      (Qg (pe, pe2, z, z2)).map (Sym2.map x) := by
    simp [Qg, Sym2.map_mk]
  refine ⟨_, hpmem, _, hp2mem, m, hm, m', hm', L, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (lab_shift e c pe (by omega)).symm.trans hW1
  · exact (lab_shift e c pe2 (by omega)).symm.trans hW2
  · rw [hm11]; exact hW3
  · rw [hm22, ← lab_shift e c z hb3]; exact hW4
  · rw [hm'11]; exact hW5
  · rw [hm'22, ← lab_shift e c z2 hb4]; exact hW6
  · exact isLocal_mono hL (by omega)
  · dsimp only
    rw [hwmap, hm21, hm'21, hD, hQ]
    exact hid


theorem steps_six {Y : Type*} (u0 u1 u2 u3 u4 u5 : Y) (R : List Y) :
    steps (u0 :: u1 :: u2 :: u3 :: u4 :: u5 :: R) =
      (u0, u1) :: (u1, u2) :: (u2, u3) :: (u3, u4) :: (u4, u5) ::
        List.zip (u5 :: R) (R ++ [u0]) := by
  simp [steps]

theorem steps_two {Y : Type*} (u0 u5 : Y) (R : List Y) :
    steps (u0 :: u5 :: R) = (u0, u5) :: List.zip (u5 :: R) (R ++ [u0]) := by
  simp [steps]

omit [DecidableEq X] in
theorem cycEdges_steps (l : List (X × Fin 3)) :
    cycEdges (l.map Prod.fst) = ((steps l).map fun p => s(p.1.1, p.2.1) : Multiset (Sym2 X)) := by
  rw [cycEdges_eq_steps, steps_map, List.map_map]
  rfl

theorem goodW_comm {i j : Fin 3} {w : List (X × Fin 3)} (h : GoodW i j w) : GoodW j i w := by
  obtain ⟨p, hp, p', hp', m, hm, m', hm', L, h1, h2, h3, h4, h5, h6, hL, hid⟩ := h
  refine ⟨p', hp', p, hp, m', hm', m, hm, L, h2, h1, h5, h6, h3, h4, hL, ?_⟩
  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add] at hid ⊢
  convert hid using 1 <;> abel


theorem assemble_release {α : Type*} [DecidableEq α] (P G D Q A T : Multiset α)
    (hQ : Q ≤ G + D) (h : P + (G + D - Q) + A = T) : P + G + D + A = T + Q := by
  have e : G + D = (G + D - Q) + Q := (tsub_add_cancel_of_le hQ).symm
  generalize G + D - Q = X at e h
  calc P + G + D + A = P + (G + D) + A := by abel
    _ = P + (X + Q) + A := by rw [e]
    _ = (P + X + A) + Q := by abel
    _ = T + Q := by rw [h]

theorem good_shorten {i j k : Fin 3} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (x0 x1 x2 x3 x4 x5 : X) (a b c l5 : Fin 3) (R : List (X × Fin 3))
    (hG : GoodW i j ((x0, k) :: (x5, l5) :: R))
    (hnd : (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R.map Prod.fst).Nodup)
    (hodd : Odd (R.length + 2)) (h3 : 3 ≤ R.length + 2) :
    GoodW i j ((x0, k) :: (x1, a) :: (x2, b) :: (x3, c) :: (x4, k) :: (x5, l5) :: R) := by
  have hsw' : steps ((x0, k) :: (x5, l5) :: R) =
      ((x0, k), (x5, l5)) :: List.zip ((x5, l5) :: R) (R ++ [(x0, k)]) := steps_two _ _ _
  have hsw : steps ((x0, k) :: (x1, a) :: (x2, b) :: (x3, c) :: (x4, k) :: (x5, l5) :: R) =
      ((x0, k), (x1, a)) :: ((x1, a), (x2, b)) :: ((x2, b), (x3, c)) :: ((x3, c), (x4, k)) ::
        ((x4, k), (x5, l5)) :: List.zip ((x5, l5) :: R) (R ++ [(x0, k)]) := steps_six _ _ _ _ _ _ _
  obtain ⟨p, hp, p', hp', m, hm, m', hm', L, hp1, hp'1, hm1, hm2, hm'1, hm'2, hL, hid⟩ := hG
  set Zl := List.zip ((x5, l5) :: R) (R ++ [(x0, k)]) with hZl
  rw [hsw'] at hp hp' hm hm'
  have hpZ : p ∈ Zl := by
    rcases List.mem_cons.1 hp with h | h
    · exfalso; apply hki; rw [← hp1, h]
    · exact h
  have hp'Z : p' ∈ Zl := by
    rcases List.mem_cons.1 hp' with h | h
    · exfalso; apply hkj; rw [← hp'1, h]
    · exact h
  have htr : ∀ q ∈ ((x0, k), (x5, l5)) :: Zl, ∃ q' ∈ steps ((x0, k) :: (x1, a) :: (x2, b) ::
      (x3, c) :: (x4, k) :: (x5, l5) :: R), q'.1.2 = q.1.2 ∧ q'.2.1 = q.2.1 ∧ q'.2.2 = q.2.2 := by
    intro q hq
    rcases List.mem_cons.1 hq with h | h
    · refine ⟨((x4, k), (x5, l5)), ?_, ?_⟩
      · rw [hsw]; simp
      · subst h; exact ⟨rfl, rfl, rfl⟩
    · refine ⟨q, ?_, rfl, rfl, rfl⟩
      rw [hsw]; simp [h]
  obtain ⟨mw, hmw, hmw1, hmw2, hmw3⟩ := htr m hm
  obtain ⟨mw', hmw', hmw'1, hmw'2, hmw'3⟩ := htr m' hm'
  have hpw : p ∈ steps ((x0, k) :: (x1, a) :: (x2, b) :: (x3, c) :: (x4, k) :: (x5, l5) :: R) := by
    rw [hsw]; simp [hpZ]
  have hp'w : p' ∈
      steps ((x0, k) :: (x1, a) :: (x2, b) :: (x3, c) :: (x4, k) :: (x5, l5) :: R) := by
    rw [hsw]; simp [hp'Z]
  have hpp : p ≠ p' := by
    intro h; apply hij; rw [← hp1, ← hp'1, h]
  -- vertex facts
  have hperm : (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: R.map Prod.fst).Perm
      ([x1, x2, x3, x4] ++ (x0 :: x5 :: R.map Prod.fst)) :=
    (List.perm_middle (a := x0) (l₁ := [x1, x2, x3, x4]) (l₂ := x5 :: R.map Prod.fst)).symm
  obtain ⟨hA, hB, hAB⟩ := List.nodup_append.1 (hperm.nodup_iff.1 hnd)
  have hV'nd : (x0 :: x5 :: R.map Prod.fst).Nodup := hB
  have hfinW : (((x0, k) :: (x5, l5) :: R).map Prod.fst).toFinset =
      (x0 :: x5 :: R.map Prod.fst).toFinset := by
    simp
  have hsetEq : (x0 :: x5 :: R.map Prod.fst).toFinset ∪ {x1, x2, x3, x4} =
      (((x0, k) :: (x1, a) :: (x2, b) :: (x3, c) :: (x4, k) :: (x5, l5) :: R).map
        Prod.fst).toFinset := by
    ext y
    simp only [Finset.mem_union, List.mem_toFinset, List.map_cons, List.mem_cons,
      Finset.mem_insert, Finset.mem_singleton]
    simp only [or_assoc, or_comm, or_left_comm]
  have hnew : [x1, x2, x3, x4].Nodup := hA
  have hnS : ∀ y ∈ [x1, x2, x3, x4], y ∉ (x0 :: x5 :: R.map Prod.fst).toFinset := by
    intro y hy hyS
    rw [List.mem_toFinset] at hyS
    exact hAB y hy y hyS rfl
  have hcardS : (x0 :: x5 :: R.map Prod.fst).toFinset.card = R.length + 2 := by
    rw [List.toFinset_card_of_nodup hV'nd]; simp
  have hoddS : Odd (x0 :: x5 :: R.map Prod.fst).toFinset.card := by
    rw [hcardS]; exact hodd
  have h3S : 3 ≤ (x0 :: x5 :: R.map Prod.fst).toFinset.card := by
    rw [hcardS]; exact h3
  have hpp' : p ≠ p' := hpp
  have hE1 : cycEdges (((x0, k) :: (x5, l5) :: R).map Prod.fst) =
      s(x0, x5) ::ₘ ((Zl.map fun q : (X × Fin 3) × (X × Fin 3) => s(q.1.1, q.2.1) :
        List (Sym2 X)) : Multiset (Sym2 X)) := by
    rw [cycEdges_steps, hsw']
    simp only [List.map_cons, Multiset.cons_coe]
  have hE2 : cycEdges (((x0, k) :: (x1, a) :: (x2, b) :: (x3, c) :: (x4, k) :: (x5, l5) :: R).map
      Prod.fst) = ({s(x0, x1), s(x1, x2), s(x2, x3), s(x3, x4), s(x4, x5)} : Multiset (Sym2 X)) +
      ((Zl.map fun q : (X × Fin 3) × (X × Fin 3) => s(q.1.1, q.2.1) :
        List (Sym2 X)) : Multiset (Sym2 X)) := by
    rw [cycEdges_steps, hsw]
    simp only [List.map_cons, Multiset.cons_coe, Multiset.insert_eq_cons, Multiset.cons_add,
      Multiset.singleton_add]
  rw [hE1, hfinW, Multiset.cons_add] at hid
  have hsub : ({p, p'} : Multiset ((X × Fin 3) × (X × Fin 3))) ≤ (Zl : Multiset _) := by
    have hnd2 : ({p, p'} : Multiset ((X × Fin 3) × (X × Fin 3))).Nodup := by
      rw [Multiset.insert_eq_cons, Multiset.nodup_cons]
      simp [hpp]
    refine (Multiset.le_iff_subset hnd2).2 ?_
    intro y hy
    rw [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact Multiset.mem_coe.2 hpZ
    · exact Multiset.mem_coe.2 hp'Z
  have hQG0 : ({s(p.1.1, p.2.1), s(p'.1.1, p'.2.1)} : Multiset (Sym2 X)) ≤
      ((Zl.map fun q : (X × Fin 3) × (X × Fin 3) => s(q.1.1, q.2.1) :
        List (Sym2 X)) : Multiset (Sym2 X)) := by
    have h := Multiset.map_le_map hsub
      (f := fun q : (X × Fin 3) × (X × Fin 3) => s(q.1.1, q.2.1))
    simpa [Multiset.insert_eq_cons, Multiset.map_coe] using h
  have hQG : ({s(p.1.1, p.2.1), s(p'.1.1, p'.2.1)} : Multiset (Sym2 X)) ≤
      ((Zl.map fun q : (X × Fin 3) × (X × Fin 3) => s(q.1.1, q.2.1) :
        List (Sym2 X)) : Multiset (Sym2 X)) +
      ({s(m.2.1, p.1.1), s(m.2.1, p.2.1), s(m'.2.1, p'.1.1), s(m'.2.1, p'.2.1)} :
        Multiset (Sym2 X)) :=
    le_trans hQG0 (Multiset.le_add_right _ _)
  have hF' := cancel_release _ hQG hid
  obtain ⟨L'', hL'', hid''⟩ := insert_four hoddS h3S hL hF' hnew hnS
  refine ⟨p, hpw, p', hp'w, mw, hmw, mw', hmw', L'', hp1, hp'1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmw1]; exact hm1
  · rw [hmw3]; exact hm2
  · rw [hmw'1]; exact hm'1
  · rw [hmw'3]; exact hm'2
  · exact isLocal_mono hL'' (by simp only [List.length_cons]; omega)
  · rw [hE2, hmw2, hmw'2, ← hsetEq]
    exact assemble_release _ _ _ _ _ _ hQG hid''


theorem goodW_rotate {i j : Fin 3} (w : List (X × Fin 3)) (r : ℕ) (h : GoodW i j w) :
    GoodW i j (w.rotate r) := by
  obtain ⟨p, hp, p', hp', m, hm, m', hm', L, h1, h2, h3, h4, h5, h6, hL, hid⟩ := h
  refine ⟨p, ?_, p', ?_, m, ?_, m', ?_, L, h1, h2, h3, h4, h5, h6, ?_, ?_⟩
  · rw [steps_rotate, List.mem_rotate]; exact hp
  · rw [steps_rotate, List.mem_rotate]; exact hp'
  · rw [steps_rotate, List.mem_rotate]; exact hm
  · rw [steps_rotate, List.mem_rotate]; exact hm'
  · rw [List.length_rotate]; exact hL
  · rw [List.map_rotate, cycEdges_rotate, List.toFinset_eq_of_perm _ _ (List.rotate_perm _ _)]
    exact hid

theorem goodW_of_rotate {i j : Fin 3} (w : List (X × Fin 3)) (r : ℕ) (hn : 0 < w.length)
    (h : GoodW i j (w.rotate r)) : GoodW i j w := by
  rw [← List.rotate_mod] at h
  have h' := goodW_rotate (w.rotate (r % w.length)) (w.length - r % w.length) h
  rw [List.rotate_rotate, show r % w.length + (w.length - r % w.length) = w.length by
    have := Nat.mod_lt r hn; omega, List.rotate_length] at h'
  exact h'

theorem main_good {i j : Fin 3} (hij : i ≠ j) (n : ℕ) : ∀ w : List (X × Fin 3), w.length = n →
    (w.map Prod.fst).Nodup → 7 ≤ n → n % 4 = 3 → (∀ p ∈ steps w, p.1.2 ≠ p.2.2) →
    GoodW i j w := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hwn hnd h7 h4 hprop
  have hμ : Proper (w.map Prod.snd) := by
    intro p hp
    rw [steps_map] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact hprop q hq
  obtain ⟨r, hr⟩ := comb_main (w.map Prod.snd) hμ
    (by rw [List.length_map]; exact Nat.odd_iff.2 (by omega))
    (by rw [List.length_map]; omega) (by rw [List.length_map]; omega) i j hij
  apply goodW_of_rotate w r (by omega)
  have hw₁nd : ((w.rotate r).map Prod.fst).Nodup := by
    rw [List.map_rotate]; exact ((List.rotate_perm _ _).nodup_iff).2 hnd
  have hw₁prop : ∀ p ∈ steps (w.rotate r), p.1.2 ≠ p.2.2 := by
    intro p hp; rw [steps_rotate, List.mem_rotate] at hp; exact hprop p hp
  have hw₁len : (w.rotate r).length = n := by simp [hwn]
  have hr' : WinForm i j ((w.rotate r).map Prod.snd) ∨ (11 ≤ (w.map Prod.snd).length ∧
      Short i j ((w.rotate r).map Prod.snd)) := by
    rw [List.map_rotate]; exact hr
  generalize hw₁ : w.rotate r = w₁ at hw₁len hw₁nd hw₁prop hr' ⊢
  rw [List.length_map] at hr'
  rcases hr' with hWF | ⟨h11, hSh⟩
  · obtain ⟨a0, a1, a2, a3, a4, a5, a6, e, B, hν, hlast, cfg, hcfg, hW⟩ := hWF
    rcases w₁ with _ | ⟨⟨x0, b0⟩, _ | ⟨⟨x1, b1⟩, _ | ⟨⟨x2, b2⟩, _ | ⟨⟨x3, b3⟩, _ |
      ⟨⟨x4, b4⟩, _ | ⟨⟨x5, b5⟩, _ | ⟨⟨x6, b6⟩, Bw⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp only [List.length_nil, List.length_cons] at hw₁len; omega)
    simp only [List.map_cons, List.cons.injEq] at hν
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hν
    have hwordEq : (List.ofFn fun t : Fin 7 => (![x0, x1, x2, x3, x4, x5, x6] t,
        ![b0, b1, b2, b3, b4, b5, b6] t)) ++ Bw =
        (x0, b0) :: (x1, b1) :: (x2, b2) :: (x3, b3) :: (x4, b4) :: (x5, b5) :: (x6, b6) :: Bw := by
      simp [List.ofFn_succ]
    have hlastW : ((((List.ofFn fun t : Fin 7 => (![x0, x1, x2, x3, x4, x5, x6] t,
        ![b0, b1, b2, b3, b4, b5, b6] t)) ++ Bw)).map Prod.snd).getLast? = some e := by
      rw [hwordEq]; simpa using hlast
    have hofn : List.ofFn ![x0, x1, x2, x3, x4, x5, x6] = [x0, x1, x2, x3, x4, x5, x6] := by
      simp [List.ofFn_succ]
    have hnd' : (List.ofFn ![x0, x1, x2, x3, x4, x5, x6] ++ Bw.map Prod.fst).Nodup := by
      rw [hofn]; exact hw₁nd
    have hx : Function.Injective ![x0, x1, x2, x3, x4, x5, x6] :=
      List.nodup_ofFn.1 (List.nodup_append.1 hnd').1
    have hBlen : Bw.length % 4 = 0 := by simp only [List.length_cons] at hw₁len; omega
    rcases hW with hW | hW
    · have hG := window_good i j _ hx _ e Bw hBlen hnd' hlastW cfg hcfg hW
      rw [hwordEq] at hG
      exact hG
    · have hG := window_good j i _ hx _ e Bw hBlen hnd' hlastW cfg hcfg hW
      rw [hwordEq] at hG
      exact goodW_comm hG
  · have h11n : 11 ≤ n := by omega
    obtain ⟨k, hkI, hkJ, a, b, c, B, hν⟩ := hSh
    rcases w₁ with _ | ⟨⟨x0, b0⟩, _ | ⟨⟨x1, b1⟩, _ | ⟨⟨x2, b2⟩, _ | ⟨⟨x3, b3⟩, _ |
      ⟨⟨x4, b4⟩, _ | ⟨⟨x5, b5⟩, R⟩⟩⟩⟩⟩⟩
    all_goals try (simp only [List.length_nil, List.length_cons] at hw₁len; omega)
    simp only [List.map_cons, List.cons.injEq] at hν
    obtain ⟨h0, h1, h2, h3, h4', hB⟩ := hν
    subst h1 h2 h3 hB
    subst h0
    have hR : R.length + 6 = n := by simp only [List.length_cons] at hw₁len; omega
    have hndW' : (((x0, b0) :: (x5, b5) :: R).map Prod.fst).Nodup :=
      List.Nodup.sublist (List.Sublist.cons_cons x0 (List.Sublist.cons x1 (List.Sublist.cons x2
        (List.Sublist.cons x3 (List.Sublist.cons x4 (List.Sublist.refl _)))))) hw₁nd
    have hprop' : ∀ p ∈ steps ((x0, b0) :: (x5, b5) :: R), p.1.2 ≠ p.2.2 := by
      intro p hp
      rw [steps_two] at hp
      rcases List.mem_cons.1 hp with h | h
      · subst h
        have hb := hw₁prop ((x4, b4), (x5, b5)) (by rw [steps_six]; simp)
        rw [h4'] at hb
        exact hb
      · exact hw₁prop p (by rw [steps_six]; simp [h])
    have hG := ih (R.length + 2) (by omega) ((x0, b0) :: (x5, b5) :: R) (by simp)
      hndW' (by omega) (by omega) hprop'
    rw [h4']
    exact good_shorten hij hkI hkJ x0 x1 x2 x3 x4 x5 b1 b2 b3 b5 R hG hw₁nd
      (Nat.odd_iff.2 (by omega)) (by omega)

/-- Paper `lem:clique-detours`, second assertion. A labelled Hamilton cycle is a list of
vertices, each with the label of the edge to the next vertex. The `i`-detour replaces the
edge `p` of label `i` by the path through `y`, a vertex not incident with an edge of label
`i`, and similarly for `j`. -/
theorem clique_detours {w : List (X × Fin 3)} (hw : (w.map Prod.fst).Nodup) (h7 : 7 ≤ w.length)
    (h4 : w.length % 4 = 3) (hprop : ∀ p ∈ steps w, p.1.2 ≠ p.2.2) {i j : Fin 3} (hij : i ≠ j) :
    ∃ p ∈ steps w, ∃ p' ∈ steps w, ∃ m ∈ steps w, ∃ m' ∈ steps w, ∃ L,
      p.1.2 = i ∧ p'.1.2 = j ∧ m.1.2 ≠ i ∧ m.2.2 ≠ i ∧ m'.1.2 ≠ j ∧ m'.2.2 ≠ j ∧
      IsLocal L ((w.length - 3) / 4) ∧
      cycEdges (w.map Prod.fst) + ({s(m.2.1, p.1.1), s(m.2.1, p.2.1), s(m'.2.1, p'.1.1),
        s(m'.2.1, p'.2.1)} : Multiset (Sym2 X)) + allCycEdges L =
        allPairs (w.map Prod.fst).toFinset + {s(p.1.1, p.2.1), s(p'.1.1, p'.2.1)} :=
  main_good hij w.length w rfl hw h7 h4 hprop

end MECD.RLine
