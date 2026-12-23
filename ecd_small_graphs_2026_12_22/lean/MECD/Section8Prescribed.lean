module

public import MECD.Section8Defs
public import MECD.Section8Girth

@[expose] public section

/-!
# Adding a cycle on a prescribed set (paper `lem:prescribed-cycle`)

The proof draws the edges of the new cycle gradually, so that the graph stays simple. A state is a
cyclic order of `U`, given by a list `L`, with a set `T` of its cyclic pairs already drawn, such
that `F ∪ T` has girth at least `g` and `T` is disjoint from `F`. If the pair `ab` is not drawn,
there is a cyclic pair `cd` far from `a` and `b`; replacing `ab, cd` by `ac, bd` (a reversal in the
list) increases the number of drawn pairs.
-/

namespace MECD.Section8

variable {V : Type*}

/-- The unordered pairs of cyclically consecutive entries of a list. -/
def cycPairs (L : List V) : Set (Sym2 V) :=
  {e | ∃ A B : List V, ∃ a b : V, L = A ++ a :: b :: B ∧ e = s(a, b)} ∪
  {e | ∃ (M : List V) (a b : V), L = a :: M ++ [b] ∧ e = s(b, a)}

/-- Consecutive pairs of a list without the wrap-around pair. -/
private def pathPairs : List V → Set (Sym2 V)
  | x :: y :: L => insert s(x, y) (pathPairs (y :: L))
  | _ => ∅

/-- The recursive equation of `pathPairs`. -/
private lemma pathPairs_cons_cons (x y : V) (L : List V) :
    pathPairs (x :: y :: L) = insert s(x, y) (pathPairs (y :: L)) := rfl

/-- The consecutive pairs of a list, described by an existential. -/
private lemma mem_pathPairs_iff (L : List V) :
    pathPairs L = {e | ∃ A B : List V, ∃ a b : V, L = A ++ a :: b :: B ∧ e = s(a, b)} := by
  induction L with
  | nil =>
    ext e
    simp [pathPairs]
  | cons x L ih =>
    cases L with
    | nil =>
      rw [show pathPairs [x] = ∅ from rfl]
      ext e
      constructor
      · intro h
        simp at h
      · rintro ⟨A, B, a, b, h, -⟩
        have := congrArg List.length h
        simp only [List.length_nil, List.length_append, List.length_cons] at this
        omega
    | cons y L =>
      rw [pathPairs_cons_cons, ih]
      ext e
      simp only [Set.mem_insert_iff, ]
      constructor
      · rintro (rfl | ⟨A, B, a, b, h, rfl⟩)
        · exact ⟨[], L, x, y, rfl, rfl⟩
        · exact ⟨x :: A, B, a, b, by rw [h, List.cons_append], rfl⟩
      · rintro ⟨A, B, a, b, h, rfl⟩
        cases A with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact Or.inl rfl
        | cons z A =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, h⟩ := h
          exact Or.inr ⟨A, B, a, b, h, rfl⟩

/-- The pair closing a list into a cycle. -/
private def wrapPairs (L : List V) : Set (Sym2 V) :=
  {e | ∃ (M : List V) (a b : V), L = a :: M ++ [b] ∧ e = s(b, a)}

/-- The cyclic pairs are the consecutive pairs and the wrap-around pair. -/
private lemma cycPairs_eq_union (L : List V) :
    cycPairs L = pathPairs L ∪ wrapPairs L := by
  rw [mem_pathPairs_iff]
  rfl

/-- The wrap-around pair of `r :: (N ++ [l])` is `s(l, r)`. -/
private lemma wrapPairs_cons_snoc (r l : V) (N : List V) :
    wrapPairs (r :: (N ++ [l])) = {s(l, r)} := by
  ext e
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨M, a, b, h, rfl⟩
    obtain ⟨rfl, h2⟩ := List.cons.inj h
    obtain ⟨-, h3⟩ := List.append_inj' h2 rfl
    have hlb : l = b := by simpa using h3
    subst hlb
    rfl
  · rintro rfl
    exact ⟨N, r, l, rfl, rfl⟩

/-- Reversing a list keeps its wrap-around pair. -/
private lemma wrapPairs_reverse (L : List V) : wrapPairs L.reverse = wrapPairs L := by
  ext e
  constructor
  · rintro ⟨M, a, b, h, rfl⟩
    refine ⟨M.reverse, b, a, ?_, Sym2.eq_swap⟩
    have hL : L = (a :: M ++ [b]).reverse := by rw [← h, List.reverse_reverse]
    rw [hL]
    simp
  · rintro ⟨M, a, b, h, rfl⟩
    refine ⟨M.reverse, b, a, ?_, Sym2.eq_swap⟩
    have hL : L.reverse = (a :: M ++ [b]).reverse := by rw [← h]
    rw [hL]
    simp

/-- Cutting a path between two consecutive entries. -/
private lemma pathPairs_cut_aux (c d : V) (Y X : List V) (x : V) :
    pathPairs (x :: (X ++ c :: d :: Y)) =
      pathPairs (x :: (X ++ [c])) ∪ {s(c, d)} ∪ pathPairs (d :: Y) := by
  induction X generalizing x with
  | nil =>
    show pathPairs (x :: c :: d :: Y) = pathPairs (x :: [c]) ∪ {s(c, d)} ∪ pathPairs (d :: Y)
    simp only [pathPairs_cons_cons]
    rw [show pathPairs [c] = ∅ from rfl]
    ext e
    simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      or_false]
    tauto
  | cons x2 X ih =>
    simp only [List.cons_append, pathPairs_cons_cons]
    rw [ih x2]
    ext e
    simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]
    tauto

private lemma pathPairs_cut (X : List V) (c d : V) (Y : List V) :
    pathPairs (X ++ [c] ++ d :: Y) = pathPairs (X ++ [c]) ∪ {s(c, d)} ∪ pathPairs (d :: Y) := by
  cases X with
  | nil =>
    show pathPairs (c :: d :: Y) = pathPairs [c] ∪ {s(c, d)} ∪ pathPairs (d :: Y)
    rw [show pathPairs [c] = ∅ from rfl]
    simp only [Set.empty_union, pathPairs_cons_cons]
    rfl
  | cons x X =>
    have h := pathPairs_cut_aux c d Y X x
    simpa using h

/-- Reversing a list keeps its consecutive pairs. -/
private lemma pathPairs_reverse (L : List V) : pathPairs L.reverse = pathPairs L := by
  rw [mem_pathPairs_iff, mem_pathPairs_iff]
  ext e
  constructor
  · rintro ⟨A, B, a, b, h, rfl⟩
    refine ⟨B.reverse, A.reverse, b, a, ?_, Sym2.eq_swap⟩
    have hL : L = (A ++ a :: b :: B).reverse := by rw [← h, List.reverse_reverse]
    rw [hL]
    simp
  · rintro ⟨A, B, a, b, h, rfl⟩
    refine ⟨B.reverse, A.reverse, b, a, ?_, Sym2.eq_swap⟩
    have hL : L.reverse = (A ++ a :: b :: B).reverse := by rw [h]
    rw [hL]
    simp

/-- A nonempty list is an initial part followed by its last entry. -/
private lemma exists_snoc (X : List V) (h : X ≠ []) : ∃ X0 p, X = X0 ++ [p] :=
  ⟨X.dropLast, X.getLast h, (List.dropLast_append_getLast h).symm⟩

/-- Reversing a list keeps its cyclic pairs. -/
private lemma cycPairs_reverse (L : List V) : cycPairs L.reverse = cycPairs L := by
  rw [cycPairs_eq_union, cycPairs_eq_union, pathPairs_reverse, wrapPairs_reverse]

/-- Rotating a list keeps its cyclic pairs. -/
private lemma cycPairs_append_comm (A B : List V) : cycPairs (A ++ B) = cycPairs (B ++ A) := by
  rcases eq_or_ne A [] with rfl | hA
  · simp
  rcases eq_or_ne B [] with rfl | hB
  · simp
  obtain ⟨r, A1, rfl⟩ := List.exists_cons_of_ne_nil hA
  obtain ⟨q, B0, rfl⟩ := List.exists_cons_of_ne_nil hB
  obtain ⟨A0, p, hA0⟩ := exists_snoc (r :: A1) (List.cons_ne_nil _ _)
  obtain ⟨B1, l, hB1⟩ := exists_snoc (q :: B0) (List.cons_ne_nil _ _)
  have h1 : pathPairs ((r :: A1) ++ (q :: B0)) =
      pathPairs (r :: A1) ∪ {s(p, q)} ∪ pathPairs (q :: B0) := by
    rw [hA0, pathPairs_cut]
  have h2 : pathPairs ((q :: B0) ++ (r :: A1)) =
      pathPairs (q :: B0) ∪ {s(l, r)} ∪ pathPairs (r :: A1) := by
    rw [hB1, pathPairs_cut]
  have h3 : wrapPairs ((r :: A1) ++ (q :: B0)) = {s(l, r)} := by
    rw [hB1, show (r :: A1) ++ (B1 ++ [l]) = r :: ((A1 ++ B1) ++ [l]) by simp,
      wrapPairs_cons_snoc]
  have h4 : wrapPairs ((q :: B0) ++ (r :: A1)) = {s(p, q)} := by
    rw [hA0, show (q :: B0) ++ (A0 ++ [p]) = q :: ((B0 ++ A0) ++ [p]) by simp,
      wrapPairs_cons_snoc]
  rw [cycPairs_eq_union, cycPairs_eq_union, h1, h2, h3, h4]
  ext e
  simp only [Set.mem_union, Set.mem_singleton_iff]
  tauto


/-- The vertex at position `i` of a list. -/
private def cycVert (L : List V) [NeZero L.length] (i : ZMod L.length) : V :=
  L[i.val]'(ZMod.val_lt i)

/-- The value of `i + 1` in `ZMod n`. -/
private lemma val_succ {n : ℕ} [NeZero n] (i : ZMod n) (h2 : 2 ≤ n) :
    (i + 1).val = (i.val + 1) % n := by
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < n)]

/-- The vertex at position `i` when `i.val = k`. -/
private lemma cycVert_eq (L : List V) [NeZero L.length] (i : ZMod L.length) (k : ℕ)
    (hk : k < L.length) (h : i.val = k) : cycVert L i = L[k] := by
  unfold cycVert
  simp [h]

/-- Distinct positions of a list without repetitions give distinct vertices. -/
private lemma cycVert_inj (L : List V) [NeZero L.length] (hL : L.Nodup) :
    Function.Injective (cycVert L) := by
  intro i j hij
  have h1 : i.val = j.val := by
    unfold cycVert at hij
    exact (List.Nodup.getElem_inj_iff hL).mp hij
  exact ZMod.val_injective _ h1

/-- A list of length at least two has the form `a :: M ++ [b]`. -/
private lemma wrap_form (L : List V) (h : 2 ≤ L.length) : ∃ (M : List V) (a b : V),
    L = a :: M ++ [b] := by
  obtain ⟨a, L1, rfl⟩ := List.exists_cons_of_ne_nil (show L ≠ [] by
    intro h0; simp [h0] at h)
  have hL1 : L1 ≠ [] := by
    intro h0; simp [h0] at h
  obtain ⟨M, b, rfl⟩ := exists_snoc L1 hL1
  exact ⟨M, a, b, rfl⟩

/-- Consecutive positions `j, j + 1` give a linear cyclic pair. -/
private lemma pair_lin (L : List V) (j : ℕ) (hj : j + 1 < L.length) :
    s(L[j]'(by omega), L[j + 1]) ∈ cycPairs L := by
  have h1 : L.drop j = L[j] :: L.drop (j + 1) := List.drop_eq_getElem_cons (by omega)
  have h2 : L.drop (j + 1) = L[j + 1] :: L.drop (j + 1 + 1) := List.drop_eq_getElem_cons hj
  have h3 := List.take_append_drop j L
  rw [h1, h2] at h3
  exact Or.inl ⟨L.take j, L.drop (j + 1 + 1), L[j], L[j + 1], h3.symm, rfl⟩

/-- Every cyclic pair is given by a position in `ZMod`. -/
private lemma exists_of_mem_cycPairs (L : List V) [NeZero L.length] (h2 : 2 ≤ L.length)
    (e : Sym2 V) (he : e ∈ cycPairs L) :
    ∃ i : ZMod L.length, e = s(cycVert L i, cycVert L (i + 1)) := by
  rcases he with ⟨A, B, a, b, hL, rfl⟩ | ⟨M, a, b, hL, rfl⟩
  · have hj : A.length + 1 < L.length := by
      rw [hL]
      simp only [List.length_append, List.length_cons]
      omega
    refine ⟨(A.length : ZMod L.length), ?_⟩
    have hv : ((A.length : ℕ) : ZMod L.length).val = A.length :=
      ZMod.val_cast_of_lt (by omega)
    have hv1 : (((A.length : ℕ) : ZMod L.length) + 1).val = A.length + 1 := by
      rw [val_succ _ h2, hv, Nat.mod_eq_of_lt hj]
    have ea : cycVert L ((A.length : ℕ) : ZMod L.length) = a := by
      rw [cycVert_eq L _ A.length (by omega) hv]
      subst hL
      simp
    have eb : cycVert L (((A.length : ℕ) : ZMod L.length) + 1) = b := by
      rw [cycVert_eq L _ (A.length + 1) hj hv1]
      subst hL
      simp
    rw [ea, eb]
  · subst hL
    have hlen : (a :: M ++ [b]).length = M.length + 2 := by simp
    have hk : M.length + 1 < (a :: M ++ [b]).length := by omega
    refine ⟨((M.length + 1 : ℕ) : ZMod (a :: M ++ [b]).length), ?_⟩
    have hv : ((M.length + 1 : ℕ) : ZMod (a :: M ++ [b]).length).val = M.length + 1 :=
      ZMod.val_cast_of_lt hk
    have hv1 : (((M.length + 1 : ℕ) : ZMod (a :: M ++ [b]).length) + 1).val = 0 := by
      rw [val_succ _ h2, hv, hlen]
      simp
    have ea : cycVert (a :: M ++ [b]) ((M.length + 1 : ℕ) : ZMod (a :: M ++ [b]).length) = b := by
      rw [cycVert_eq _ _ (M.length + 1) hk hv]
      simp
    have eb : cycVert (a :: M ++ [b]) (((M.length + 1 : ℕ) : ZMod (a :: M ++ [b]).length) + 1)
        = a := by
      rw [cycVert_eq _ _ 0 (by omega) hv1]
      simp
    rw [ea, eb]

/-- Every position gives a cyclic pair. -/
private lemma mem_of_exists_cycPairs (L : List V) [NeZero L.length] (h2 : 2 ≤ L.length)
    (i : ZMod L.length) : s(cycVert L i, cycVert L (i + 1)) ∈ cycPairs L := by
  have hi := ZMod.val_lt i
  rcases Nat.lt_or_ge (i.val + 1) L.length with hj | hj
  · have hv1 : (i + 1).val = i.val + 1 := by rw [val_succ _ h2, Nat.mod_eq_of_lt hj]
    rw [cycVert_eq L i i.val hi rfl, cycVert_eq L (i + 1) (i.val + 1) hj hv1]
    exact pair_lin L i.val hj
  · obtain ⟨M, a, b, hL⟩ := wrap_form L h2
    have hv1 : (i + 1).val = 0 := by
      rw [val_succ _ h2]
      have : i.val + 1 = L.length := by omega
      rw [this, Nat.mod_self]
    have ea : cycVert L i = b := by
      rw [cycVert_eq L i (L.length - 1) (by omega) (by omega)]
      subst hL
      simp
    have eb : cycVert L (i + 1) = a := by
      rw [cycVert_eq L (i + 1) 0 (by omega) hv1]
      subst hL
      simp
    rw [ea, eb]
    exact Or.inr ⟨M, a, b, hL, rfl⟩

/-- The cyclic pairs form the range of the position map. -/
private lemma cycPairs_eq_range (L : List V) [NeZero L.length] (h2 : 2 ≤ L.length) :
    cycPairs L = Set.range (fun i : ZMod L.length => s(cycVert L i, cycVert L (i + 1))) := by
  ext e
  constructor
  · intro he
    obtain ⟨i, hi⟩ := exists_of_mem_cycPairs L h2 e he
    exact ⟨i, hi.symm⟩
  · rintro ⟨i, rfl⟩
    exact mem_of_exists_cycPairs L h2 i

/-- The position map of the cyclic pairs is injective for length at least three. -/
private lemma psi_inj (L : List V) [NeZero L.length] (h3 : 3 ≤ L.length) (hL : L.Nodup) :
    Function.Injective (fun i : ZMod L.length => s(cycVert L i, cycVert L (i + 1))) := by
  intro i j hij
  rcases Sym2.eq_iff.mp hij with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact cycVert_inj L hL h1
  · have hi : i = j + 1 := cycVert_inj L hL h1
    have hj : i + 1 = j := cycVert_inj L hL h2
    exfalso
    have hj' : j + 1 + 1 = j := by rw [hi] at hj; exact hj
    have h11 : (1 + 1 : ZMod L.length) = 0 := by
      have h' : j + (1 + 1) = j + 0 := by rw [← add_assoc, hj', add_zero]
      exact add_left_cancel h'
    have h20 : ((1 + 1 : ℕ) : ZMod L.length) = 0 := by
      rw [Nat.cast_add, Nat.cast_one]
      exact h11
    have hv := congrArg ZMod.val h20
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 1 + 1 < L.length), ZMod.val_zero] at hv
    omega

/-- A list without repetitions of length at least three has `length` cyclic pairs. -/
private lemma ncard_cycPairs (L : List V) [NeZero L.length] (h3 : 3 ≤ L.length)
    (hL : L.Nodup) : (cycPairs L).ncard = L.length := by
  rw [cycPairs_eq_range L (by omega), Set.ncard_range_of_injective (psi_inj L h3 hL),
    Nat.card_eq_fintype_card, ZMod.card]


/-- A vertex at a position of `L` lies in `L`. -/
private lemma cycVert_mem (L : List V) [NeZero L.length] (i : ZMod L.length) :
    cycVert L i ∈ L :=
  List.getElem_mem _

/-- Consecutive vertices of a list without repetitions are distinct. -/
private lemma cycVert_ne_succ (L : List V) [NeZero L.length] (h2 : 2 ≤ L.length)
    (hL : L.Nodup) (i : ZMod L.length) : cycVert L i ≠ cycVert L (i + 1) := by
  intro h
  have h' := cycVert_inj L hL h
  have h10 : (1 : ZMod L.length) = 0 := by
    calc (1 : ZMod L.length) = (i + 1) - i := by simp
      _ = i - i := by rw [← h']
      _ = 0 := sub_self i
  have hv := congrArg ZMod.val h10
  rw [ZMod.val_one_eq_one_mod, ZMod.val_zero, Nat.mod_eq_of_lt (by omega : 1 < L.length)] at hv
  omega

/-- At most two cyclic pairs of a list contain a given vertex. -/
private lemma pairs_at_le [Finite V] (L : List V) [NeZero L.length] (h2 : 2 ≤ L.length)
    (hL : L.Nodup)
    (v : V) : {e | e ∈ cycPairs L ∧ v ∈ e}.ncard ≤ 2 := by
  by_cases hv : v ∈ L
  · obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv
    have hkv : cycVert L ((j : ℕ) : ZMod L.length) = v := by
      rw [cycVert_eq L _ j hj (ZMod.val_cast_of_lt hj), hjv]
    have hsub : {e | e ∈ cycPairs L ∧ v ∈ e} ⊆
        {s(cycVert L ((j : ℕ) : ZMod L.length), cycVert L (((j : ℕ) : ZMod L.length) + 1)),
          s(cycVert L (((j : ℕ) : ZMod L.length) - 1), cycVert L ((j : ℕ) : ZMod L.length))} := by
      rintro e ⟨he, hve⟩
      obtain ⟨i, rfl⟩ := exists_of_mem_cycPairs L h2 e he
      rcases Sym2.mem_iff.mp hve with h | h
      · have hik : i = ((j : ℕ) : ZMod L.length) := cycVert_inj L hL (h.symm.trans hkv.symm)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        left
        rw [hik]
      · have hik : i = ((j : ℕ) : ZMod L.length) - 1 := by
          rw [eq_sub_iff_add_eq]
          exact cycVert_inj L hL (h.symm.trans hkv.symm)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        right
        rw [hik, sub_add_cancel]
    calc _ ≤ ({s(cycVert L ((j : ℕ) : ZMod L.length), cycVert L (((j : ℕ) : ZMod L.length) + 1)),
          s(cycVert L (((j : ℕ) : ZMod L.length) - 1), cycVert L ((j : ℕ) : ZMod L.length))}
          : Set (Sym2 V)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)
  · have hsub : {e | e ∈ cycPairs L ∧ v ∈ e} ⊆ ∅ := by
      rintro e ⟨he, hve⟩
      exfalso
      obtain ⟨i, rfl⟩ := exists_of_mem_cycPairs L h2 e he
      rcases Sym2.mem_iff.mp hve with h | h
      · exact hv (by rw [h]; exact cycVert_mem L i)
      · exact hv (by rw [h]; exact cycVert_mem L (i + 1))
    calc _ ≤ (∅ : Set (Sym2 V)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ 2 := by simp

/-- At most two pairs of `T ⊆ cycPairs L` contain a given vertex. -/
private lemma T_nbr_le [Finite V] (L : List V) [NeZero L.length] (h2 : 2 ≤ L.length) (hL : L.Nodup)
    (T : Set (Sym2 V)) (hT : T ⊆ cycPairs L) (v : V) : {u | s(v, u) ∈ T}.ncard ≤ 2 := by
  refine le_trans ?_ (pairs_at_le L h2 hL v)
  refine Set.ncard_le_ncard_of_injOn (fun u => s(v, u)) ?_ ?_ (Set.toFinite _)
  · intro u hu
    exact ⟨hT hu, Sym2.mem_mk_left v u⟩
  · intro u _ u' _ h
    exact Sym2.congr_right.mp h

/-- A vertex outside `L` lies in no pair of `cycPairs L`. -/
private lemma T_nbr_zero (L : List V) [NeZero L.length] (h2 : 2 ≤ L.length)
    (T : Set (Sym2 V)) (hT : T ⊆ cycPairs L) (v : V) (hv : v ∉ L) :
    {u | s(v, u) ∈ T}.ncard = 0 := by
  have hempty : {u | s(v, u) ∈ T} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨i, hi⟩ := exists_of_mem_cycPairs L h2 _ (hT hu)
    have hv' : v ∈ s(cycVert L i, cycVert L (i + 1)) := hi ▸ Sym2.mem_mk_left v u
    rcases Sym2.mem_iff.mp hv' with h | h
    · exact hv (by rw [h]; exact cycVert_mem L i)
    · exact hv (by rw [h]; exact cycVert_mem L (i + 1))
  rw [hempty, Set.ncard_empty]

/-- The cyclic pairs of a list form a cycle (helper with `NeZero`). -/
private lemma isCycleOn_cycPairs' (L : List V) (hL : L.Nodup) (h3 : 3 ≤ L.length) :
    IsCycleOn (SimpleGraph.fromEdgeSet (cycPairs L)) {v | v ∈ L} := by
  have : NeZero L.length := ⟨by omega⟩
  have h2 : 2 ≤ L.length := by omega
  refine ⟨L.length, cycVert L, h3, cycVert_inj L hL, ?_, ?_⟩
  · ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact cycVert_mem L i
    · intro hv
      have hv' : v ∈ L := hv
      obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv'
      refine ⟨((j : ℕ) : ZMod L.length), ?_⟩
      rw [cycVert_eq L _ j hj (ZMod.val_cast_of_lt hj), hjv]
  · intro a b
    rw [SimpleGraph.fromEdgeSet_adj, cycPairs_eq_range L h2]
    constructor
    · rintro ⟨⟨i, hi⟩, -⟩
      refine ⟨i, ?_⟩
      rcases Sym2.eq_iff.mp hi with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
      · exact Or.inl ⟨h1.symm, h2'.symm⟩
      · exact Or.inr ⟨h1.symm, h2'.symm⟩
    · rintro ⟨i, h⟩
      have hab : a ≠ b := by
        rcases h with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
        · rw [h1, h2']
          exact cycVert_ne_succ L h2 hL i
        · rw [h1, h2']
          exact (cycVert_ne_succ L h2 hL i).symm
      refine ⟨⟨i, ?_⟩, hab⟩
      rcases h with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
      · rw [h1, h2']
      · rw [h1, h2', Sym2.eq_swap]

/-- Rotating `A ++ x :: y :: B` to `y :: (B ++ A) ++ [x]`. -/
private lemma cycPairs_linear_rot (A B : List V) (x y : V) :
    (y :: (B ++ A) ++ [x]).Perm (A ++ x :: y :: B) ∧
      cycPairs (y :: (B ++ A) ++ [x]) = cycPairs (A ++ x :: y :: B) := by
  refine ⟨?_, ?_⟩
  · exact ((List.perm_append_comm).trans (List.perm_append_singleton x _).symm).symm
  · have e : (y :: (B ++ A) ++ [x]) = (y :: B) ++ (A ++ [x]) := by simp
    rw [e, cycPairs_append_comm]
    simp

/-- A cyclic pair of a list can be moved to the wrap-around position, with the same pairs. -/
private lemma exists_rot (L : List V) (a b : V) (h : s(a, b) ∈ cycPairs L) :
    ∃ M : List V, (b :: M ++ [a]).Perm L ∧ cycPairs (b :: M ++ [a]) = cycPairs L := by
  rcases h with ⟨A, B, x, y, hL, he⟩ | ⟨M, x, y, hL, he⟩
  · rcases Sym2.eq_iff.mp he with ⟨hxa, hyb⟩ | ⟨hya, hxb⟩
    · subst hxa hyb
      obtain ⟨h1, h2⟩ := cycPairs_linear_rot A B a b
      subst hL
      exact ⟨B ++ A, h1, h2⟩
    · subst hya hxb
      obtain ⟨h1, h2⟩ := cycPairs_linear_rot A B b a
      have e : b :: (B ++ A).reverse ++ [a] = (a :: (B ++ A) ++ [b]).reverse := by simp
      subst hL
      refine ⟨(B ++ A).reverse, ?_, ?_⟩
      · rw [e]
        exact (List.reverse_perm _).trans h1
      · rw [e, cycPairs_reverse, h2]
  · rcases Sym2.eq_iff.mp he with ⟨hya, hxb⟩ | ⟨hxa, hyb⟩
    · subst hya hxb
      subst hL
      exact ⟨M, List.Perm.refl _, rfl⟩
    · subst hxa hyb
      have e : b :: M.reverse ++ [a] = (a :: M ++ [b]).reverse := by simp
      subst hL
      refine ⟨M.reverse, ?_, ?_⟩
      · rw [e]
        exact List.reverse_perm _
      · rw [e, cycPairs_reverse]



/-- A union over `T` of sets of size at most `k` has at most `T.ncard * k` elements. -/
private lemma ncard_biUnion_le_mul' [Finite V] {X : Type*} [Finite X] {T : Set X}
    {A : X → Set (Sym2 V)}
    {k : ℕ} (hA : ∀ u ∈ T, (A u).ncard ≤ k) : (⋃ u ∈ T, A u).ncard ≤ T.ncard * k := by
  classical
  have hT := T.toFinite
  have hfin : ∀ u, (A u).Finite := fun u => Set.toFinite _
  calc (⋃ u ∈ T, A u).ncard
        = ((hT.toFinset.biUnion fun u => (hfin u).toFinset : Finset (Sym2 V)) :
            Set (Sym2 V)).ncard := by
          congr 1
          ext x
          simp
    _ = (hT.toFinset.biUnion fun u => (hfin u).toFinset).card := Set.ncard_coe_finset _
    _ ≤ ∑ u ∈ hT.toFinset, ((hfin u).toFinset).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ hT.toFinset, k := by
          refine Finset.sum_le_sum fun u hu => ?_
          rw [← Set.ncard_eq_toFinset_card _ (hfin u)]
          exact hA u ((Set.Finite.mem_toFinset hT).mp hu)
    _ = T.ncard * k := by
          rw [Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card T hT]

/-- The degree of `v` in `F ⊔ fromEdgeSet T` is at most `D`. -/
private lemma deg_le_of [Finite V] (F : SimpleGraph V) {D : ℕ}
    (hFdeg : ∀ v, (F.neighborSet v).ncard ≤ D) {U : Set V}
    (hU : ∀ v ∈ U, (F.neighborSet v).ncard + 2 ≤ D) (L : List V) [NeZero L.length]
    (h2 : 2 ≤ L.length) (hL : L.Nodup) (hLU : ∀ v, v ∈ L ↔ v ∈ U) (T : Set (Sym2 V))
    (hT : T ⊆ cycPairs L) (v : V) :
    ((F ⊔ SimpleGraph.fromEdgeSet T).neighborSet v).ncard ≤ D := by
  have hsub : (F ⊔ SimpleGraph.fromEdgeSet T).neighborSet v ⊆
      F.neighborSet v ∪ {u | s(v, u) ∈ T} := by
    intro u hu
    rw [SimpleGraph.mem_neighborSet, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj] at hu
    rcases hu with h | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hun := Set.ncard_union_le (F.neighborSet v) {u | s(v, u) ∈ T}
  by_cases hv : v ∈ L
  · have hvU : v ∈ U := (hLU v).mp hv
    have h1 := hU v hvU
    have h2' := T_nbr_le L h2 hL T hT v
    omega
  · have h0 := T_nbr_zero L h2 T hT v hv
    have h1 := hFdeg v
    omega

/-- Version of `ncard_cycPairs` with the `NeZero` instance inside the proof. -/
private lemma ncard_cycPairs' (L : List V) (hL : L.Nodup) (h3 : 3 ≤ L.length) :
    (cycPairs L).ncard = L.length := by
  have : NeZero L.length := ⟨by omega⟩
  exact ncard_cycPairs L h3 hL

/-- A list without repetitions with the elements of `U` has length `U.ncard`. -/
private lemma length_eq_ncard [Finite V] (L : List V) {U : Set V} (hL : L.Nodup)
    (hLU : ∀ v, v ∈ L ↔ v ∈ U) : L.length = U.ncard := by
  classical
  have hU : U = ((L.toFinset : Finset V) : Set V) := by
    ext v
    simp [hLU]
  rw [hU, Set.ncard_coe_finset, List.toFinset_card_of_nodup hL]

/-- The cyclic pairs of a list, cut at an interior pair `(c, d)`, rotated to the pair `(b, d)`. -/
private lemma cyc_pieces (A' B' : List V) (a b c d : V) :
    cycPairs ((b :: A') ++ c :: d :: (B' ++ [a])) =
        pathPairs ((b :: A') ++ [c]) ∪ {s(c, d)} ∪ pathPairs (d :: (B' ++ [a])) ∪ {s(a, b)} ∧
      cycPairs (((b :: A') ++ [c]).reverse ++ (d :: (B' ++ [a]))) =
        pathPairs ((b :: A') ++ [c]) ∪ {s(b, d)} ∪ pathPairs (d :: (B' ++ [a])) ∪ {s(a, c)} ∧
      (((b :: A') ++ [c]).reverse ++ (d :: (B' ++ [a]))).Perm
        ((b :: A') ++ c :: d :: (B' ++ [a])) := by
  have e1 : (b :: A') ++ c :: d :: (B' ++ [a]) = (b :: A') ++ [c] ++ d :: (B' ++ [a]) := by simp
  have e2 : (b :: A') ++ c :: d :: (B' ++ [a]) = b :: ((A' ++ c :: d :: B') ++ [a]) := by simp
  have hp1 : pathPairs ((b :: A') ++ c :: d :: (B' ++ [a])) =
      pathPairs ((b :: A') ++ [c]) ∪ {s(c, d)} ∪ pathPairs (d :: (B' ++ [a])) := by
    rw [e1, pathPairs_cut]
  have hw1 : wrapPairs ((b :: A') ++ c :: d :: (B' ++ [a])) = {s(a, b)} := by
    rw [e2, wrapPairs_cons_snoc]
  have e3 : ((b :: A') ++ [c]).reverse ++ (d :: (B' ++ [a])) =
      (c :: A'.reverse) ++ [b] ++ d :: (B' ++ [a]) := by simp
  have e4 : ((b :: A') ++ [c]).reverse ++ (d :: (B' ++ [a])) =
      c :: ((A'.reverse ++ [b] ++ d :: B') ++ [a]) := by simp
  have hp2 : pathPairs (((b :: A') ++ [c]).reverse ++ (d :: (B' ++ [a]))) =
      pathPairs ((b :: A') ++ [c]) ∪ {s(b, d)} ∪ pathPairs (d :: (B' ++ [a])) := by
    rw [e3, pathPairs_cut, show (c :: A'.reverse) ++ [b] = ((b :: A') ++ [c]).reverse by simp,
      pathPairs_reverse]
  have hw2 : wrapPairs (((b :: A') ++ [c]).reverse ++ (d :: (B' ++ [a]))) = {s(a, c)} := by
    rw [e4, wrapPairs_cons_snoc]
  have hperm : (((b :: A') ++ [c]).reverse ++ (d :: (B' ++ [a]))).Perm
      ((b :: A') ++ c :: d :: (B' ++ [a])) := by
    have e5 : ((b :: A') ++ [c]) ++ (d :: (B' ++ [a])) = (b :: A') ++ c :: d :: (B' ++ [a]) := by
      simp
    rw [← e5]
    exact (List.reverse_perm _).append_right _
  refine ⟨?_, ?_, hperm⟩
  · rw [cycPairs_eq_union, hp1, hw1]
  · rw [cycPairs_eq_union, hp2, hw2]


/-- One switch: the pair `cd` is replaced by `ac, bd`, with the girth kept. -/
private lemma switch_core [Finite V] {g : ℕ} {F : SimpleGraph V} {T : Set (Sym2 V)}
    (hgirth : (g : ℕ∞) ≤ (F ⊔ SimpleGraph.fromEdgeSet T).egirth) (hg : 3 ≤ g)
    (hTF : Disjoint T F.edgeSet) {L M A B : List V} {a b c d : V} (hnd : L.Nodup)
    (hL : L = b :: M ++ [a]) (hsplit : L = A ++ c :: d :: B) (hT : T ⊆ cycPairs L)
    (hab : s(a, b) ∉ T)
    (h1 : ∀ p : (F ⊔ SimpleGraph.fromEdgeSet T).Walk a c, g ≤ p.length)
    (h2 : ∀ p : (F ⊔ SimpleGraph.fromEdgeSet T).Walk b d, g ≤ p.length)
    (h3 : ∀ p : (F ⊔ SimpleGraph.fromEdgeSet T).Walk a d, g ≤ p.length)
    (h4 : ∀ p : (F ⊔ SimpleGraph.fromEdgeSet T).Walk b c, g ≤ p.length) :
    ∃ (L' : List V) (T' : Set (Sym2 V)), L'.Perm L ∧ T' ⊆ cycPairs L' ∧
      Disjoint T' F.edgeSet ∧ (g : ℕ∞) ≤ (F ⊔ SimpleGraph.fromEdgeSet T').egirth ∧
      T.ncard < T'.ncard := by
  have hab' : a ≠ b := by
    intro h
    subst h
    rw [hL] at hnd
    simp at hnd
  have hcd : c ≠ d := by
    intro h
    subst h
    rw [hsplit, List.nodup_append] at hnd
    have h' := hnd.2.1
    simp at h'
  have hac : a ≠ c := by
    intro h
    subst h
    have := h1 SimpleGraph.Walk.nil
    simp at this
    omega
  have hbd : b ≠ d := by
    intro h
    subst h
    have := h2 SimpleGraph.Walk.nil
    simp at this
    omega
  have hcb : c ≠ b := by
    intro h
    subst h
    have := h4 SimpleGraph.Walk.nil
    simp at this
    omega
  have hda : d ≠ a := by
    intro h
    subst h
    have := h3 SimpleGraph.Walk.nil
    simp at this
    omega
  -- the list decomposition: `A = b :: A'` and `B = B' ++ [a]`
  obtain ⟨A', rfl⟩ : ∃ A', A = b :: A' := by
    rcases A with _ | ⟨a1, A'⟩
    · exfalso
      have hh := hsplit.symm.trans hL
      simp only [List.nil_append] at hh
      exact hcb (List.cons.inj hh).1
    · have hh := hsplit.symm.trans hL
      simp only [List.cons_append] at hh
      obtain rfl := (List.cons.inj hh).1
      exact ⟨A', rfl⟩
  obtain ⟨B', rfl⟩ : ∃ B', B = B' ++ [a] := by
    rcases eq_or_ne B [] with hB | hB
    · exfalso
      subst hB
      have e1 : ((b :: A') ++ [c]) ++ [d] = (b :: M) ++ [a] := by
        rw [List.append_assoc]
        exact hsplit.symm.trans hL
      have hda' : d = a := by simpa using (List.append_inj' e1 rfl).2
      exact hda hda'
    · obtain ⟨B', x, rfl⟩ := exists_snoc B hB
      have hh := hsplit.symm.trans hL
      have e2 : ((b :: A') ++ c :: d :: B') ++ [x] = (b :: M) ++ [a] := by
        simpa using hh
      have hxa : x = a := by simpa using (List.append_inj' e2 rfl).2
      subst hxa
      exact ⟨B', rfl⟩
  subst hsplit
  obtain ⟨hp1, hp2, hperm⟩ := cyc_pieces A' B' a b c d
  rw [hp1] at hT
  have hGac : ¬ (F ⊔ SimpleGraph.fromEdgeSet T).Adj a c := fun h => by
    have := h1 (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)
    simp at this
    omega
  have hGbd : ¬ (F ⊔ SimpleGraph.fromEdgeSet T).Adj b d := fun h => by
    have := h2 (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)
    simp at this
    omega
  have hacF : s(a, c) ∉ F.edgeSet := fun h =>
    hGac ((SimpleGraph.sup_adj _ _ _ _).mpr (Or.inl ((SimpleGraph.mem_edgeSet F).mp h)))
  have hbdF : s(b, d) ∉ F.edgeSet := fun h =>
    hGbd ((SimpleGraph.sup_adj _ _ _ _).mpr (Or.inl ((SimpleGraph.mem_edgeSet F).mp h)))
  have hacT : s(a, c) ∉ T := fun h =>
    hGac ((SimpleGraph.sup_adj _ _ _ _).mpr (Or.inr ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨h, hac⟩)))
  have hbdT : s(b, d) ∉ T := fun h =>
    hGbd ((SimpleGraph.sup_adj _ _ _ _).mpr (Or.inr ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨h, hbd⟩)))
  have hacd : s(a, c) ≠ s(b, d) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h5, -⟩ | ⟨h5, -⟩
    · exact hab' h5
    · exact hda h5.symm
  -- the pairs of the new list
  have hsub : ∀ e ∈ T, e ≠ s(c, d) →
      e ∈ cycPairs (((b :: A') ++ [c]).reverse ++ (d :: (B' ++ [a]))) := by
    intro e he hne
    have h := hT he
    rw [hp2]
    simp only [Set.mem_union, Set.mem_singleton_iff] at h ⊢
    rcases h with ((h | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact absurd h hne
    · exact Or.inl (Or.inr h)
    · subst h
      exact absurd he hab
  by_cases hcdT : s(c, d) ∈ T
  · -- the pair `cd` is drawn: it is replaced by `ac` and `bd`
    have hcdG : (F ⊔ SimpleGraph.fromEdgeSet T).Adj c d :=
      (SimpleGraph.sup_adj _ _ _ _).mpr (Or.inr ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨hcdT, hcd⟩))
    have hX := le_egirth_switch (F ⊔ SimpleGraph.fromEdgeSet T) hgirth hac hbd hcdG h1 h2 h3
    have hcdF : s(c, d) ∉ F.edgeSet := Set.disjoint_left.mp hTF hcdT
    have hle : F ⊔ SimpleGraph.fromEdgeSet ((T \ {s(c, d)}) ∪ {s(a, c), s(b, d)}) ≤
        (F ⊔ SimpleGraph.fromEdgeSet T).deleteEdges {s(c, d)} ⊔ SimpleGraph.edge a c ⊔
          SimpleGraph.edge b d := by
      rw [SimpleGraph.le_iff_adj]
      intro x y hxy
      rcases (SimpleGraph.sup_adj _ _ _ _).mp hxy with hF | hT'
      · have hsF : s(x, y) ∈ F.edgeSet := (SimpleGraph.mem_edgeSet F).mpr hF
        have hne : s(x, y) ≠ s(c, d) := fun h => hcdF (by rw [← h]; exact hsF)
        exact (SimpleGraph.sup_adj _ _ _ _).mpr (Or.inl ((SimpleGraph.sup_adj _ _ _ _).mpr
          (Or.inl ((SimpleGraph.deleteEdges_adj).mpr
            ⟨(SimpleGraph.sup_adj _ _ _ _).mpr (Or.inl hF),
              fun h => hne (Set.mem_singleton_iff.mp h)⟩))))
      · rcases (SimpleGraph.fromEdgeSet_adj _).mp hT' with ⟨hmem, hxy'⟩
        simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hmem
        rcases hmem with ⟨hT1, hne⟩ | hac' | hbd'
        · refine (SimpleGraph.sup_adj _ _ _ _).mpr (Or.inl ((SimpleGraph.sup_adj _ _ _ _).mpr
            (Or.inl ((SimpleGraph.deleteEdges_adj).mpr
              ⟨(SimpleGraph.sup_adj _ _ _ _).mpr (Or.inr
                ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨hT1, hxy'⟩)), hne⟩))))
        · exact (SimpleGraph.sup_adj _ _ _ _).mpr (Or.inl ((SimpleGraph.sup_adj _ _ _ _).mpr
            (Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Sym2.eq_iff.mp hac', hxy'⟩))))
        · exact (SimpleGraph.sup_adj _ _ _ _).mpr (Or.inr
            ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Sym2.eq_iff.mp hbd', hxy'⟩))
    have hdisj : Disjoint (T \ {s(c, d)}) {s(a, c), s(b, d)} := by
      refine Set.disjoint_left.mpr (fun x hx hx' => ?_)
      rcases hx' with h | h
      · exact hacT (by rw [← h]; exact hx.1)
      · exact hbdT (by rw [← Set.mem_singleton_iff.mp h]; exact hx.1)
    have hc1 : ((T \ {s(c, d)}) ∪ {s(a, c), s(b, d)}).ncard = (T \ {s(c, d)}).ncard + 2 := by
      rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), Set.ncard_pair hacd]
    have hc2 : (T \ {s(c, d)}).ncard + 1 = T.ncard := Set.ncard_sdiff_singleton_add_one hcdT
    refine ⟨((b :: A') ++ [c]).reverse ++ (d :: (B' ++ [a])), (T \ {s(c, d)}) ∪ {s(a, c), s(b, d)},
      hperm, ?_, ?_, ?_, ?_⟩
    · intro e he
      rcases he with ⟨heT, hne⟩ | h
      · exact hsub e heT (fun h => hne (Set.mem_singleton_iff.mpr h))
      · rcases h with h | h
        · rw [h, hp2]
          simp
        · rw [Set.mem_singleton_iff.mp h, hp2]
          simp
    · exact Set.disjoint_union_left.mpr ⟨Set.disjoint_of_subset_left Set.sdiff_subset hTF,
        Set.disjoint_left.mpr (fun x hx hxF => by
          rcases hx with h | h
          · exact hacF (by rw [← h]; exact hxF)
          · exact hbdF (by rw [← Set.mem_singleton_iff.mp h]; exact hxF))⟩
    · exact hX.trans (SimpleGraph.egirth_anti hle)
    · rw [hc1]
      omega
  · -- the pair `cd` is not drawn: `ac` is added
    have hfar : ∀ p : (F ⊔ SimpleGraph.fromEdgeSet T).Walk a c, g ≤ p.length + 1 :=
      fun p => by
        have := h1 p
        omega
    have hY := le_egirth_sup_edge (F ⊔ SimpleGraph.fromEdgeSet T) hgirth hac hfar
    have hle : F ⊔ SimpleGraph.fromEdgeSet (T ∪ {s(a, c)}) ≤
        (F ⊔ SimpleGraph.fromEdgeSet T) ⊔ SimpleGraph.edge a c := by
      rw [SimpleGraph.le_iff_adj]
      intro x y hxy
      rcases (SimpleGraph.sup_adj _ _ _ _).mp hxy with hF | hT'
      · exact (SimpleGraph.sup_adj _ _ _ _).mpr (Or.inl ((SimpleGraph.sup_adj _ _ _ _).mpr
          (Or.inl hF)))
      · rcases (SimpleGraph.fromEdgeSet_adj _).mp hT' with ⟨hmem, hxy'⟩
        rcases hmem with hT1 | hac'
        · exact (SimpleGraph.sup_adj _ _ _ _).mpr (Or.inl ((SimpleGraph.sup_adj _ _ _ _).mpr
            (Or.inr ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨hT1, hxy'⟩))))
        · exact (SimpleGraph.sup_adj _ _ _ _).mpr (Or.inr
            ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hac'),
              hxy'⟩))
    refine ⟨((b :: A') ++ [c]).reverse ++ (d :: (B' ++ [a])), T ∪ {s(a, c)}, hperm, ?_, ?_, ?_, ?_⟩
    · intro e he
      rcases he with heT | h
      · exact hsub e heT (fun h => hcdT (by rw [← h]; exact heT))
      · rw [Set.mem_singleton_iff.mp h, hp2]
        simp
    · exact Set.disjoint_union_left.mpr ⟨hTF, Set.disjoint_singleton_left.mpr hacF⟩
    · exact hY.trans (SimpleGraph.egirth_anti hle)
    · rw [Set.ncard_union_eq (Set.disjoint_singleton_right.mpr hacT) (Set.toFinite _)
        (Set.toFinite _), Set.ncard_singleton]
      omega


/-- One step: a state in which some cyclic pair is not drawn can be improved. -/
theorem exists_better_state [Finite V] {D g : ℕ} (hg : 3 ≤ g) (F : SimpleGraph V)
    {U : Set V} (hFdeg : ∀ v, (F.neighborSet v).ncard ≤ D)
    (hU : ∀ v ∈ U, (F.neighborSet v).ncard + 2 ≤ D) (hcard : 4 * moore D (g - 1) < U.ncard)
    (L : List V) (hL : L.Nodup) (hLU : ∀ v, v ∈ L ↔ v ∈ U) (T : Set (Sym2 V))
    (hT : T ⊆ cycPairs L) (hTF : Disjoint T F.edgeSet)
    (hgirth : (g : ℕ∞) ≤ (F ⊔ SimpleGraph.fromEdgeSet T).egirth) (hne : T ≠ cycPairs L) :
    ∃ (L' : List V) (T' : Set (Sym2 V)), L'.Nodup ∧ (∀ v, v ∈ L' ↔ v ∈ U) ∧ T' ⊆ cycPairs L' ∧
      Disjoint T' F.edgeSet ∧ (g : ℕ∞) ≤ (F ⊔ SimpleGraph.fromEdgeSet T').egirth ∧
      T.ncard < T'.ncard := by

  have hmoore : 1 ≤ moore D (g - 1) := by unfold moore; omega
  have hLlen : L.length = U.ncard := length_eq_ncard L hL hLU
  have h3 : 3 ≤ L.length := by omega
  have h2 : 2 ≤ L.length := by omega
  have : NeZero L.length := ⟨by omega⟩
  -- an undrawn cyclic pair
  obtain ⟨e0, he0, he0T⟩ : ∃ e ∈ cycPairs L, e ∉ T := by
    by_contra hcon
    push Not at hcon
    exact hne (Set.Subset.antisymm hT hcon)
  obtain ⟨a0, b0, hab0, hab0T⟩ : ∃ a0 b0 : V, s(a0, b0) ∈ cycPairs L ∧ s(a0, b0) ∉ T := by
    induction e0 using Sym2.ind with
    | h x y => exact ⟨x, y, he0, he0T⟩
  -- rotate the list so that `a0 b0` is the wrap-around pair
  obtain ⟨M, hperm0, hcyc0⟩ := exists_rot L a0 b0 hab0
  obtain ⟨L1, hL1⟩ : ∃ L1 : List V, L1 = b0 :: M ++ [a0] := ⟨_, rfl⟩
  rw [← hL1] at hperm0 hcyc0
  have hperm1 : L1.Perm L := hperm0
  have hnd1 : L1.Nodup := hperm1.nodup_iff.mpr hL
  have hmem1 : ∀ v, v ∈ L1 ↔ v ∈ U := fun v => hperm1.mem_iff.trans (hLU v)
  have hlen1 : L1.length = L.length := hperm1.length_eq
  have hcyc1 : cycPairs L1 = cycPairs L := hcyc0
  have hT1 : T ⊆ cycPairs L1 := by
    rw [hcyc1]
    exact hT
  have hab1T : s(a0, b0) ∉ T := hab0T
  have hL1' : 2 ≤ L1.length := by omega
  have : NeZero L1.length := ⟨by omega⟩
  have hdeg : ∀ v, ((F ⊔ SimpleGraph.fromEdgeSet T).neighborSet v).ncard ≤ D :=
    fun v => deg_le_of F hFdeg hU L1 hL1' hnd1 hmem1 T hT1 v
  -- the ball around the chosen pair
  obtain ⟨S, hS⟩ : ∃ S : Set V, S =
      {x | ∃ p : (F ⊔ SimpleGraph.fromEdgeSet T).Walk a0 x, p.length ≤ g - 1} ∪
      {x | ∃ p : (F ⊔ SimpleGraph.fromEdgeSet T).Walk b0 x, p.length ≤ g - 1} := ⟨_, rfl⟩
  have hSa : a0 ∈ S := by
    rw [hS]
    exact Or.inl ⟨SimpleGraph.Walk.nil, by simp⟩
  have hSb : b0 ∈ S := by
    rw [hS]
    exact Or.inr ⟨SimpleGraph.Walk.nil, by simp⟩
  have hScard : S.ncard ≤ 2 * moore D (g - 1) := by
    have hA : {x | ∃ p : (F ⊔ SimpleGraph.fromEdgeSet T).Walk a0 x, p.length ≤ g - 1}.ncard ≤
        moore D (g - 1) := ncard_ball_le _ hdeg a0
    have hB : {x | ∃ p : (F ⊔ SimpleGraph.fromEdgeSet T).Walk b0 x, p.length ≤ g - 1}.ncard ≤
        moore D (g - 1) := ncard_ball_le _ hdeg b0
    rw [hS]
    calc _ ≤ _ := Set.ncard_union_le _ _
      _ ≤ 2 * moore D (g - 1) := by omega
  -- the cyclic pairs meeting the ball are few
  obtain ⟨X, hX⟩ : ∃ X : Set (Sym2 V), X = {e | e ∈ cycPairs L1 ∧ ∃ v ∈ S, v ∈ e} := ⟨_, rfl⟩
  have hXle : X.ncard ≤ 4 * moore D (g - 1) := by
    have hsub : X ⊆ ⋃ v ∈ S, {e | e ∈ cycPairs L1 ∧ v ∈ e} := by
      intro e he
      rw [hX] at he
      obtain ⟨he1, v, hv, hve⟩ := he
      exact Set.mem_iUnion₂.mpr ⟨v, hv, he1, hve⟩
    calc X.ncard ≤ (⋃ v ∈ S, {e | e ∈ cycPairs L1 ∧ v ∈ e}).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ S.ncard * 2 := ncard_biUnion_le_mul' (fun v _ => pairs_at_le L1 hL1' hnd1 v)
      _ ≤ 2 * moore D (g - 1) * 2 := Nat.mul_le_mul_right 2 hScard
      _ = 4 * moore D (g - 1) := by omega
  have hlt : X.ncard < (cycPairs L1).ncard := by
    rw [ncard_cycPairs' L1 hnd1 (by omega), hlen1]
    omega
  obtain ⟨e1, he1, he1X⟩ : ∃ e ∈ cycPairs L1, e ∉ X := by
    by_contra hcon
    push Not at hcon
    have := Set.ncard_le_ncard hcon (Set.toFinite _)
    omega
  obtain ⟨c, d, rfl⟩ : ∃ c d : V, e1 = s(c, d) := by
    induction e1 using Sym2.ind with
    | h x y => exact ⟨x, y, rfl⟩
  have hcS : c ∉ S := fun hc =>
    he1X (by rw [hX]; exact ⟨he1, c, hc, Sym2.mem_mk_left c d⟩)
  have hdS : d ∉ S := fun hd =>
    he1X (by rw [hX]; exact ⟨he1, d, hd, Sym2.mem_mk_right c d⟩)
  -- walks between the ends of the chosen pair and the new pair are long
  have w1 : ∀ p : (F ⊔ SimpleGraph.fromEdgeSet T).Walk a0 c, g ≤ p.length := fun p => by
    by_contra hlt
    push Not at hlt
    exact hcS (by rw [hS]; exact Or.inl ⟨p, by omega⟩)
  have w2 : ∀ p : (F ⊔ SimpleGraph.fromEdgeSet T).Walk b0 d, g ≤ p.length := fun p => by
    by_contra hlt
    push Not at hlt
    exact hdS (by rw [hS]; exact Or.inr ⟨p, by omega⟩)
  have w3 : ∀ p : (F ⊔ SimpleGraph.fromEdgeSet T).Walk a0 d, g ≤ p.length := fun p => by
    by_contra hlt
    push Not at hlt
    exact hdS (by rw [hS]; exact Or.inl ⟨p, by omega⟩)
  have w4 : ∀ p : (F ⊔ SimpleGraph.fromEdgeSet T).Walk b0 c, g ≤ p.length := fun p => by
    by_contra hlt
    push Not at hlt
    exact hcS (by rw [hS]; exact Or.inr ⟨p, by omega⟩)
  -- the position of `cd` in the list
  rcases he1 with ⟨A, B, x, y, hLA, hs⟩ | ⟨M', x, y, hLw, hs⟩
  · rcases Sym2.eq_iff.mp hs with ⟨hcx, hdy⟩ | ⟨hcy, hdx⟩
    · have hsplit : L1 = A ++ c :: d :: B := by rw [hLA, hcx, hdy]
      obtain ⟨L', T', hp', hsub', hdisj', hgir', hcard'⟩ :=
        switch_core hgirth hg hTF hnd1 hL1 hsplit hT1 hab1T w1 w2 w3 w4
      exact ⟨L', T', (hp'.trans hperm1).nodup_iff.mpr hL,
        fun v => (hp'.trans hperm1).mem_iff.trans (hLU v), hsub', hdisj', hgir', hcard'⟩
    · have hsplit : L1 = A ++ d :: c :: B := by rw [hLA, hcy, hdx]
      obtain ⟨L', T', hp', hsub', hdisj', hgir', hcard'⟩ :=
        switch_core (a := a0) (b := b0) (c := d) (d := c) hgirth hg hTF hnd1 hL1 hsplit hT1
          hab1T w3 w4 w1 w2
      exact ⟨L', T', (hp'.trans hperm1).nodup_iff.mpr hL,
        fun v => (hp'.trans hperm1).mem_iff.trans (hLU v), hsub', hdisj', hgir', hcard'⟩
  · -- the pair `cd` is the wrap-around pair of the list, so it contains `a0`
    exfalso
    have e := hLw.symm.trans hL1
    simp only [List.cons_append] at e
    have hya : y = a0 := by simpa using (List.append_inj' (List.cons.inj e).2 rfl).2
    rcases Sym2.eq_iff.mp hs with ⟨h5, -⟩ | ⟨-, h6⟩
    · exact hcS (by rw [h5, hya]; exact hSa)
    · exact hdS (by rw [h6, hya]; exact hSa)

/-- The cyclic pairs of a list without repetitions form a cycle. -/
theorem isCycleOn_cycPairs (L : List V) (hL : L.Nodup) (h3 : 3 ≤ L.length) :
    IsCycleOn (SimpleGraph.fromEdgeSet (cycPairs L)) {v | v ∈ L} := by
  exact isCycleOn_cycPairs' L hL h3

/-- Paper `lem:prescribed-cycle`. A graph of girth at least 3 is simple. -/
theorem exists_prescribed_cycle [Finite V] {D g : ℕ} (_hD : 2 ≤ D) (hg : 3 ≤ g) (F : SimpleGraph V)
    (hF : (g : ℕ∞) ≤ F.egirth) (hFdeg : ∀ v, (F.neighborSet v).ncard ≤ D) {U : Set V}
    (hU : ∀ v ∈ U, (F.neighborSet v).ncard + 2 ≤ D) (hcard : 4 * moore D (g - 1) < U.ncard) :
    ∃ C : SimpleGraph V, IsCycleOn C U ∧ Disjoint C.edgeSet F.edgeSet ∧
      (g : ℕ∞) ≤ (F ⊔ C).egirth := by

  have hmoore : 1 ≤ moore D (g - 1) := by unfold moore; omega
  have key : ∀ m : ℕ, ∀ (L : List V) (T : Set (Sym2 V)), U.ncard - T.ncard = m → L.Nodup →
      (∀ v, v ∈ L ↔ v ∈ U) → T ⊆ cycPairs L → Disjoint T F.edgeSet →
      (g : ℕ∞) ≤ (F ⊔ SimpleGraph.fromEdgeSet T).egirth →
      ∃ (L : List V) (T : Set (Sym2 V)), L.Nodup ∧ (∀ v, v ∈ L ↔ v ∈ U) ∧ T ⊆ cycPairs L ∧
        Disjoint T F.edgeSet ∧ (g : ℕ∞) ≤ (F ⊔ SimpleGraph.fromEdgeSet T).egirth ∧
        T = cycPairs L := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro L T hm hnd hLU hT hTF hgir
      by_cases hTeq : T = cycPairs L
      · exact ⟨L, T, hnd, hLU, hT, hTF, hgir, hTeq⟩
      · have hlen : L.length = U.ncard := length_eq_ncard L hnd hLU
        have h3 : 3 ≤ L.length := by omega
        obtain ⟨L', T', hnd', hLU', hT', hTF', hgir', hcard'⟩ :=
          exists_better_state hg F hFdeg hU hcard L hnd hLU T hT hTF hgir hTeq
        have hlen' : L'.length = U.ncard := length_eq_ncard L' hnd' hLU'
        have hTlt : T.ncard < (cycPairs L).ncard :=
          Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hT, hTeq⟩) (Set.toFinite _)
        have hcL : (cycPairs L).ncard = U.ncard := by
          rw [ncard_cycPairs' L hnd h3, hlen]
        have hT'le : T'.ncard ≤ U.ncard := by
          have h3' : 3 ≤ L'.length := by omega
          have := Set.ncard_le_ncard hT' (Set.toFinite _)
          rw [ncard_cycPairs' L' hnd' h3', hlen'] at this
          exact this
        exact ih (U.ncard - T'.ncard) (by omega) L' T' rfl hnd' hLU' hT' hTF' hgir'
  obtain ⟨L0, hnd0, hmem0⟩ : ∃ L0 : List V, L0.Nodup ∧ ∀ v, v ∈ L0 ↔ v ∈ U :=
    ⟨(Set.toFinite U).toFinset.toList, Finset.nodup_toList _, fun v => by simp⟩
  obtain ⟨L, T, hnd, hLU, hT, hTF, hgir, hTeq⟩ :=
    key _ L0 ∅ rfl hnd0 hmem0 (Set.empty_subset _) (by simp) (by
      rw [SimpleGraph.fromEdgeSet_empty, sup_bot_eq]
      exact hF)
  subst hTeq
  have hlen : L.length = U.ncard := length_eq_ncard L hnd hLU
  have h3 : 3 ≤ L.length := by omega
  have hset : {v | v ∈ L} = U := Set.ext hLU
  refine ⟨SimpleGraph.fromEdgeSet (cycPairs L), ?_, ?_, hgir⟩
  · have hc := isCycleOn_cycPairs L hnd h3
    rw [hset] at hc
    exact hc
  · rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact Set.disjoint_left.mpr (fun e he hFe => (Set.disjoint_left.mp hTF he.1) hFe)

end MECD.Section8
