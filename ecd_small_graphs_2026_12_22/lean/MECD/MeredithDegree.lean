module

public import MECD.Meredith

@[expose] public section

/-!
# Degrees in the Meredith expansion

For a loopless `G`, an incidence labelling `π` and `0 < d`, every incidence vertex `incidenceVertex a i` with `a ∈ V(G)` has
degree `d` in `expansion G π`: one cross edge `inl (lab π ha i).1` and the `d - 1` gadget edges
`inr (a, i, l)`. Every auxiliary vertex `auxiliary a l` has degree `d`: the `d` gadget edges
`inr (a, k, l)`. So the expansion is `d`-regular on its vertex set.
-/

namespace MECD.Meredith

open Graph

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β} {d : ℕ} {π : IncidenceLabelling G d}

namespace expansion

/-- A cross edge is incident to an incidence vertex exactly when it is the incidence vertex's labelled edge. -/
theorem inc_inl_incidenceVertex_iff {a : α} (ha : a ∈ V(G)) (i : Fin d) (e : β) :
    (expansion G π).Inc (Sum.inl e) (incidenceVertex a i) ↔ (lab π ha i).1 = e := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨a', b', _, ha', _, i', j', h1, _, hA, _⟩ := hy
    simp only [incidenceVertex, Sum.inl.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact hA
  · intro h
    obtain ⟨b, hab⟩ := (lab π ha i).2
    have hab' : G.IsLink e a b := h ▸ hab
    have hb : b ∈ V(G) := hab'.right_mem
    set j : Fin d := (π ⟨b, hb⟩).symm ⟨e, hab'.inc_right⟩ with hj
    have hl : (expansion G π).IsLink (Sum.inl e) (incidenceVertex a i) (incidenceVertex b j) :=
      ⟨a, b, hab', ha, hb, i, j, rfl, rfl, h, by simp [lab, hj]⟩
    exact ⟨_, hl⟩

/-- No cross edge is incident to an auxiliary vertex. -/
theorem not_inc_inl_auxiliary (a : α) (l : Fin (d - 1)) (e : β) :
    ¬ (expansion G π).Inc (Sum.inl e) (auxiliary a l) := by
  rintro ⟨y, hy⟩
  obtain ⟨a', b', _, _, _, i', j', h1, _, _, _⟩ := hy
  simp [auxiliary, incidenceVertex] at h1

/-- A gadget edge `(c, k, l)` is incident to the incidence vertex `(a, i)` exactly when `c = a` and `k = i`. -/
theorem inc_inr_incidenceVertex_iff {c a : α} {k i : Fin d} {l : Fin (d - 1)} (ha : a ∈ V(G)) :
    (expansion G π).Inc (Sum.inr (c, k, l)) (incidenceVertex a i) ↔ c = a ∧ k = i := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨_, h⟩ := hy
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · simp only [incidenceVertex, Sum.inl.injEq, Prod.mk.injEq] at h1
      exact ⟨h1.1.symm, h1.2.symm⟩
    · simp [incidenceVertex, auxiliary] at h1
  · rintro ⟨rfl, rfl⟩
    exact ⟨auxiliary _ l, ⟨ha, Or.inl ⟨rfl, rfl⟩⟩⟩

/-- A gadget edge `(c, k, l)` is incident to the auxiliary `(a, l')` exactly when `c = a` and
`l = l'`. -/
theorem inc_inr_auxiliary_iff {c a : α} {k : Fin d} {l l' : Fin (d - 1)} (ha : a ∈ V(G)) :
    (expansion G π).Inc (Sum.inr (c, k, l)) (auxiliary a l') ↔ c = a ∧ l = l' := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨_, h⟩ := hy
    rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · simp [incidenceVertex, auxiliary] at h1
    · simp only [auxiliary, Sum.inr.injEq, Prod.mk.injEq] at h1
      exact ⟨h1.1.symm, h1.2.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨incidenceVertex _ k, ⟨ha, Or.inr ⟨rfl, rfl⟩⟩⟩

/-- The incident edges of the incidence vertex `(a, i)`, indexed by `Option (Fin (d - 1))`: `none` is the cross
edge and `some l` is the gadget edge to the auxiliary `(a, l)`. -/
noncomputable def incidenceEquiv {a : α} (ha : a ∈ V(G)) (i : Fin d) :
    Option (Fin (d - 1)) ≃ {f : ExpEdge α β d // (expansion G π).Inc f (incidenceVertex a i)} :=
  Equiv.ofBijective
    (fun o => match o with
      | none => ⟨Sum.inl (lab π ha i).1, (inc_inl_incidenceVertex_iff ha i _).2 rfl⟩
      | some l => ⟨Sum.inr (a, i, l), (inc_inr_incidenceVertex_iff ha).2 ⟨rfl, rfl⟩⟩)
    (by
      constructor
      · intro o o' h
        cases o <;> cases o' <;> simp_all
      · rintro ⟨f, hf⟩
        rcases f with e | ⟨c, k, l⟩
        · obtain h := (inc_inl_incidenceVertex_iff ha i e).1 hf
          subst h
          exact ⟨none, rfl⟩
        · obtain ⟨rfl, rfl⟩ := (inc_inr_incidenceVertex_iff (c := c) (l := l) ha).1 hf
          exact ⟨some l, rfl⟩)

/-- The incident edges of the auxiliary `(a, l)`, indexed by `Fin d`. -/
noncomputable def auxIncEquiv {a : α} (ha : a ∈ V(G)) (l : Fin (d - 1)) :
    Fin d ≃ {f : ExpEdge α β d // (expansion G π).Inc f (auxiliary a l)} :=
  Equiv.ofBijective
    (fun k => ⟨Sum.inr (a, k, l), (inc_inr_auxiliary_iff (l := l) (l' := l) ha).2 ⟨rfl, rfl⟩⟩)
    (by
      constructor
      · intro k k' h
        simp at h
        exact h
      · rintro ⟨f, hf⟩
        rcases f with e | ⟨c, k, l'⟩
        · exact absurd hf (not_inc_inl_auxiliary a l e)
        · obtain ⟨rfl, rfl⟩ := (inc_inr_auxiliary_iff (k := k) (l := l') ha).1 hf
          exact ⟨k, rfl⟩)

theorem card_inc_incidenceVertex {a : α} {i : Fin d} (ha : a ∈ V(G)) (hd : 0 < d) :
    Nat.card {f : ExpEdge α β d // (expansion G π).Inc f (incidenceVertex a i)} = d := by
  rw [← Nat.card_congr (incidenceEquiv (π := π) ha i), Nat.card_eq_fintype_card,
    Fintype.card_option, Fintype.card_fin]
  omega

theorem card_inc_aux {a : α} {l : Fin (d - 1)} (ha : a ∈ V(G)) :
    Nat.card {f : ExpEdge α β d // (expansion G π).Inc f (auxiliary a l)} = d := by
  rw [← Nat.card_congr (auxIncEquiv (π := π) ha l), Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- No edge of the expansion is a loop. -/
theorem card_isLoopAt_eq_zero [G.Loopless] (x : Vertex α d) :
    Nat.card {f : ExpEdge α β d // (expansion G π).IsLoopAt f x} = 0 := by
  have : IsEmpty {f : ExpEdge α β d // (expansion G π).IsLoopAt f x} :=
    ⟨fun f => Graph.not_isLoopAt (expansion G π) f.1 x f.2⟩
  exact Nat.card_of_isEmpty

/-- The degree of an incidence vertex is `d`. -/
theorem degree_incidenceVertex [G.Loopless] {a : α} {i : Fin d} (ha : a ∈ V(G)) (hd : 0 < d) :
    (expansion G π).degree (incidenceVertex a i) = d := by
  unfold Graph.degree
  rw [card_inc_incidenceVertex (π := π) ha hd, card_isLoopAt_eq_zero, add_zero]

/-- The degree of an auxiliary vertex is `d`. -/
theorem degree_auxiliary [G.Loopless] {a : α} {l : Fin (d - 1)} (ha : a ∈ V(G)) :
    (expansion G π).degree (auxiliary a l) = d := by
  unfold Graph.degree
  rw [card_inc_aux (π := π) ha, card_isLoopAt_eq_zero, add_zero]

/-- The expansion is `d`-regular on its vertex set, for `0 < d`. -/
theorem degree_eq [G.Loopless] (hd : 0 < d) {x : Vertex α d} (hx : x ∈ V((expansion G π))) :
    (expansion G π).degree x = d := by
  rcases x with ⟨a, i⟩ | ⟨a, l⟩
  · exact degree_incidenceVertex (π := π) hx hd
  · exact degree_auxiliary (π := π) (l := l) hx

end expansion

end MECD.Meredith
