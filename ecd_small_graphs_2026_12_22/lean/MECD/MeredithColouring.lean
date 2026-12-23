module

public import MECD.MeredithDegree
public import MECD.MeredithGadget
public import Cubic.Multigraph.Coloring.Proper

@[expose] public section

/-!
# P26: proper edge colourings of the Meredith expansion (shared multigraph)

For a loopless graph `G` with an incidence labelling `π` and `d ≥ 1`, the expansion `expansion G π`
admits a proper `d`-edge-colouring (in the shared sense `Multipole.IsProperColouring` on
`toMultipole`) if and only if `G` does.

* Forward: the external colour of incidence vertex `i` at `v` is the colour of its cross edge. The gadget
  palette lemmas of `MECD.Meredith.Gadget` show that these external colours are pairwise distinct
  at each vertex, so the cross colouring is proper on `G`.
* Backward: colour the cross edge `inl e` by `c e`, and the gadget edge `inr (a, i, j)` by
  `offset a i + (j + 1) mod d`, where `offset a i` is the colour of the incidence vertex's cross edge.
-/

namespace MECD.Meredith

open Graph

universe u v

variable {α : Type u} {β : Type v}


section Arithmetic

theorem mod_add_right_inj {x y s d : ℕ} (hx : x < d) (hy : y < d)
    (h : (x + s) % d = (y + s) % d) : x = y := by
  have h1 : x + s ≡ y + s [MOD d] := h
  have h2 : x ≡ y [MOD d] := Nat.ModEq.add_right_cancel' s h1
  have h3 : x % d = y % d := h2
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h3

theorem mod_add_left_inj {x y s d : ℕ} (hx : x < d) (hy : y < d)
    (h : (s + x) % d = (s + y) % d) : x = y := by
  have h1 : s + x ≡ s + y [MOD d] := h
  have h2 : x ≡ y [MOD d] := Nat.ModEq.add_left_cancel' s h1
  have h3 : x % d = y % d := h2
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h3

theorem add_mod_ne_self {F m d : ℕ} (hF : F < d) (hm0 : 0 < m) (hmd : m < d)
    (h : (F + m) % d = F) : False := by
  have h2 : F + m ≡ F + 0 [MOD d] := by
    unfold Nat.ModEq
    rw [add_zero, h, Nat.mod_eq_of_lt hF]
  have h3 : m ≡ 0 [MOD d] := Nat.ModEq.add_left_cancel' F h2
  have h4 : d ∣ m := Nat.modEq_zero_iff_dvd.1 h3
  exact absurd (Nat.le_of_dvd hm0 h4) (by omega)

end Arithmetic

section Forward

variable {G : Graph α β} {d : ℕ} {π : IncidenceLabelling G d}

/-- Forward direction: a proper `d`-colouring of the expansion restricts to a proper
`d`-colouring of `G` (the colour of an edge is the colour of its cross edge). -/
theorem properColouring_of_expansion [G.Loopless] [NeZero d]
    {h : ExpEdge α β d → Fin d}
    (hh : (expansion G π).toMultipole.IsProperColouring h) :
    G.toMultipole.IsProperColouring (fun e => h (Sum.inl e)) := by
  rw [Graph.toMultipole_isProperColoring_iff_inc] at hh ⊢
  have hP : ∀ x : Vertex α d, owner x ∈ V(G) → ∀ e f,
      (expansion G π).Inc e x → (expansion G π).Inc f x → h e = h f → e = f := by
    intro x hx e f he hf hef
    exact (hh x hx).2 e f he hf hef
  -- the gadget and cross colours at each vertex
  have hrowInj : ∀ (v : {v : α // v ∈ V(G)}) (i : Fin d),
      Function.Injective (fun j : Fin (d - 1) => h (Sum.inr (v.1, i, j))) := by
    intro v i j j' heq
    have hi := (expansion.inc_inr_incidenceVertex_iff (π := π) (c := v.1) (a := v.1) (k := i) (i := i) (l := j)
      v.2).2 ⟨rfl, rfl⟩
    have hi' := (expansion.inc_inr_incidenceVertex_iff (π := π) (c := v.1) (a := v.1) (k := i) (i := i) (l := j')
      v.2).2 ⟨rfl, rfl⟩
    have := hP (incidenceVertex v.1 i) v.2 _ _ hi hi' heq
    simpa using this
  have hcolInj : ∀ (v : {v : α // v ∈ V(G)}) (j : Fin (d - 1)),
      Function.Injective (fun i : Fin d => h (Sum.inr (v.1, i, j))) := by
    intro v j i i' heq
    have hi := (expansion.inc_inr_auxiliary_iff (π := π) (c := v.1) (a := v.1) (k := i) (l := j)
      (l' := j) v.2).2 ⟨rfl, rfl⟩
    have hi' := (expansion.inc_inr_auxiliary_iff (π := π) (c := v.1) (a := v.1) (k := i') (l := j)
      (l' := j) v.2).2 ⟨rfl, rfl⟩
    have := hP (auxiliary v.1 j) v.2 _ _ hi hi' heq
    simpa using this
  have hrow : ∀ (v : {v : α // v ∈ V(G)}) (i : Fin d) (j : Fin (d - 1)),
      h (Sum.inl (π v i).1) ≠ h (Sum.inr (v.1, i, j)) := by
    intro v i j heq
    have hc := (expansion.inc_inl_incidenceVertex_iff (π := π) v.2 i (π v i).1).2 rfl
    have hg := (expansion.inc_inr_incidenceVertex_iff (π := π) (c := v.1) (a := v.1) (k := i) (i := i) (l := j)
      v.2).2 ⟨rfl, rfl⟩
    have := hP (incidenceVertex v.1 i) v.2 _ _ hc hg heq
    exact Sum.inl_ne_inr this
  -- the external colours at a vertex are pairwise distinct
  have hExt : ∀ v : {v : α // v ∈ V(G)},
      Function.Injective (fun i : Fin d => h (Sum.inl (π v i).1)) := by
    intro v
    by_cases hd2 : 2 ≤ d
    · exact Gadget.externalColors_injective hd2 (fun i j => h (Sum.inr (v.1, i, j)))
        ⟨fun i => hrowInj v i, fun j => hcolInj v j⟩
        (fun i => h (Sum.inl (π v i).1)) (fun i j => hrow v i j)
    · intro i i' _
      have := NeZero.ne d
      exact Fin.ext (by have := i.isLt; have := i'.isLt; omega)
  rintro x hx
  refine ⟨fun e => Graph.not_isLoopAt G e x, ?_⟩
  intro e f he hf hef
  let xv : {v : α // v ∈ V(G)} := ⟨x, hx⟩
  let i := (π xv).symm ⟨e, he⟩
  let i' := (π xv).symm ⟨f, hf⟩
  have he' : (π xv i).1 = e := by simp [i]
  have hf' : (π xv i').1 = f := by simp [i']
  have hii : i = i' := hExt xv (by
    show h (Sum.inl (π xv i).1) = h (Sum.inl (π xv i').1)
    rw [he', hf']
    exact hef)
  rw [← he', ← hf', hii]

end Forward

section Backward

variable {G : Graph α β} {d : ℕ} {π : IncidenceLabelling G d}

open Classical in
/-- The colour of the incidence vertex `(a, i)`: the value of the colour of its cross edge (0 outside `V(G)`). -/
noncomputable def offset (π : IncidenceLabelling G d) (c : β → Fin d) (a : α) (i : Fin d) : ℕ :=
  if h : a ∈ V(G) then (c (π ⟨a, h⟩ i).1).val else 0

/-- The colouring of the expansion built from a colouring `c` of `G`. -/
noncomputable def colourBack [NeZero d] (π : IncidenceLabelling G d) (c : β → Fin d) :
    ExpEdge α β d → Fin d
  | Sum.inl e => c e
  | Sum.inr (a, i, j) =>
      ⟨(offset π c a i + (j.val + 1)) % d, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne d))⟩

/-- A cross colour differs from the gadget colours at its incidence vertex. -/
theorem cross_ne_gadget [NeZero d] {c : β → Fin d} {a : α} (ha : a ∈ V(G)) (i : Fin d)
    (l : Fin (d - 1)) (e0 : β) (he0 : (π ⟨a, ha⟩ i).1 = e0) :
    colourBack π c (Sum.inl e0) ≠ colourBack π c (Sum.inr (a, i, l)) := by
  intro heq
  have hval : (c e0).val = (offset π c a i + (l.val + 1)) % d := congrArg Fin.val heq
  have hoff : offset π c a i = (c e0).val := by
    unfold offset
    rw [dite_eq_left ha, he0]
  have hlt : (c e0).val < d := (c e0).isLt
  have hl : 0 < l.val + 1 := Nat.succ_pos _
  have hld : l.val + 1 < d := by have := l.isLt; omega
  rw [hoff] at hval
  exact add_mod_ne_self hlt hl hld hval.symm

/-- Backward direction: a proper `d`-colouring of `G` gives a proper `d`-colouring of the
expansion. -/
theorem properColouring_expansion_of_base [G.Loopless] [NeZero d]
    {c : β → Fin d} (hc : G.toMultipole.IsProperColouring c) :
    (expansion G π).toMultipole.IsProperColouring (colourBack π c) := by
  rw [Graph.toMultipole_isProperColoring_iff_inc] at hc ⊢
  rintro x hx
  refine ⟨fun e => (expansion G π).not_isLoopAt e x, ?_⟩
  intro e f he hf hef
  rcases x with ⟨a, i⟩ | ⟨a, j⟩
  · have ha : a ∈ V(G) := hx
    have he1 : (expansion G π).Inc e (incidenceVertex a i) := he
    have hf1 : (expansion G π).Inc f (incidenceVertex a i) := hf
    rcases e with e0 | ⟨c1, k1, l1⟩ <;> rcases f with f0 | ⟨c2, k2, l2⟩
    · -- two cross edges at the same incidence vertex
      have h0 := (expansion.inc_inl_incidenceVertex_iff (π := π) ha i e0).1 he1
      have h1 := (expansion.inc_inl_incidenceVertex_iff (π := π) ha i f0).1 hf1
      have hinc0 : G.Inc e0 a := by rw [← h0]; exact (π ⟨a, ha⟩ i).2
      have hinc1 : G.Inc f0 a := by rw [← h1]; exact (π ⟨a, ha⟩ i).2
      have := (hc a ha).2 e0 f0 hinc0 hinc1 hef
      rw [this]
    · exfalso
      obtain ⟨hc2, hk2⟩ := (expansion.inc_inr_incidenceVertex_iff (π := π) (c := c2) (a := a) (k := k2)
        (i := i) (l := l2) ha).1 hf1
      subst c2
      subst k2
      have h0 := (expansion.inc_inl_incidenceVertex_iff (π := π) ha i e0).1 he1
      exact cross_ne_gadget ha i l2 e0 h0 hef
    · exfalso
      obtain ⟨hc1, hk1⟩ := (expansion.inc_inr_incidenceVertex_iff (π := π) (c := c1) (a := a) (k := k1)
        (i := i) (l := l1) ha).1 he1
      subst c1
      subst k1
      have h1 := (expansion.inc_inl_incidenceVertex_iff (π := π) ha i f0).1 hf1
      exact cross_ne_gadget ha i l1 f0 h1 hef.symm
    · obtain ⟨hc1, hk1⟩ := (expansion.inc_inr_incidenceVertex_iff (π := π) (c := c1) (a := a) (k := k1)
        (i := i) (l := l1) ha).1 he1
      subst c1
      subst k1
      obtain ⟨hc2, hk2⟩ := (expansion.inc_inr_incidenceVertex_iff (π := π) (c := c2) (a := a) (k := k2)
        (i := i) (l := l2) ha).1 hf1
      subst c2
      subst k2
      have hval : (offset π c a i + (l1.val + 1)) % d = (offset π c a i + (l2.val + 1)) % d :=
        congrArg Fin.val hef
      have hb1 : l1.val + 1 < d := by have := l1.isLt; have := NeZero.ne d; omega
      have hb2 : l2.val + 1 < d := by have := l2.isLt; have := NeZero.ne d; omega
      have hl : l1 = l2 := Fin.ext (by have := mod_add_left_inj hb1 hb2 hval; omega)
      subst hl
      rfl
  · have ha : a ∈ V(G) := hx
    have he1 : (expansion G π).Inc e (auxiliary a j) := he
    have hf1 : (expansion G π).Inc f (auxiliary a j) := hf
    rcases e with e0 | ⟨c1, k1, l1⟩
    · exact absurd he1 (expansion.not_inc_inl_auxiliary (π := π) a j e0)
    rcases f with f0 | ⟨c2, k2, l2⟩
    · exact absurd hf1 (expansion.not_inc_inl_auxiliary (π := π) a j f0)
    obtain ⟨hc1, hl1⟩ := (expansion.inc_inr_auxiliary_iff (π := π) (c := c1) (a := a) (k := k1)
      (l := l1) (l' := j) ha).1 he1
    subst c1
    subst l1
    obtain ⟨hc2, hl2⟩ := (expansion.inc_inr_auxiliary_iff (π := π) (c := c2) (a := a) (k := k2)
      (l := l2) (l' := j) ha).1 hf1
    subst c2
    subst l2
    have hval : (offset π c a k1 + (j.val + 1)) % d = (offset π c a k2 + (j.val + 1)) % d :=
      congrArg Fin.val hef
    have hoff : offset π c a k1 = offset π c a k2 := by
      have h1 : offset π c a k1 < d := by
        unfold offset; rw [dite_eq_left ha]; exact (c _).isLt
      have h2 : offset π c a k2 < d := by
        unfold offset; rw [dite_eq_left ha]; exact (c _).isLt
      exact mod_add_right_inj h1 h2 hval
    have hcol : c (π ⟨a, ha⟩ k1).1 = c (π ⟨a, ha⟩ k2).1 := by
      apply Fin.ext
      unfold offset at hoff
      rw [dite_eq_left ha, dite_eq_left ha] at hoff
      exact hoff
    have hinc1 : G.Inc (π ⟨a, ha⟩ k1).1 a := (π ⟨a, ha⟩ k1).2
    have hinc2 : G.Inc (π ⟨a, ha⟩ k2).1 a := (π ⟨a, ha⟩ k2).2
    have hedge := (hc a ha).2 _ _ hinc1 hinc2 hcol
    have hk : π ⟨a, ha⟩ k1 = π ⟨a, ha⟩ k2 := Subtype.ext hedge
    have hkk := (π ⟨a, ha⟩).injective hk
    subst hkk
    rfl

end Backward

/-- Paper `prop:fg-edge-colouring` (P26): for a loopless graph `G` with an incidence labelling and `d ≥ 1`, the expansion
admits a proper `d`-edge-colouring if and only if `G` does. -/
theorem exists_properColouring_expansion_iff {G : Graph α β} [G.Loopless] {d : ℕ} [NeZero d]
    (π : IncidenceLabelling G d) :
    (∃ c : β → Fin d, G.toMultipole.IsProperColouring c) ↔
      ∃ h : ExpEdge α β d → Fin d, (expansion G π).toMultipole.IsProperColouring h := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨colourBack π c, properColouring_expansion_of_base hc⟩
  · rintro ⟨h, hh⟩
    exact ⟨fun e => h (Sum.inl e), properColouring_of_expansion hh⟩

end MECD.Meredith
