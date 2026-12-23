module

public import MECD.Section8CycRun

@[expose] public section

/-! A cycle minus one of its edges is a path through all its vertices. -/

namespace MECD.Section8

open Graph

variable {V : Type*} {C : SimpleGraph V} {U : Set V}

/-- A cycle through the edge `zs`, listed as `ψ 0 = z, ..., ψ (m - 1) = s`. -/
private theorem exists_listing (h : IsCycleOn C U) {z s : V} (hzs : C.Adj z s) :
    ∃ (m : ℕ) (ψ : ℕ → V), 3 ≤ m ∧ (∀ i < m, ∀ j < m, ψ i = ψ j → i = j) ∧ ψ 0 = z ∧
      ψ (m - 1) = s ∧ U.ncard = m ∧ (∀ i, i + 1 < m → C.Adj (ψ i) (ψ (i + 1))) ∧
      ∀ e ∈ C.edgeSet, e ≠ s(z, s) → ∃ i, i + 1 < m ∧ e = s(ψ i, ψ (i + 1)) := by
  obtain ⟨m, φ, hm, hinj, hrange, hadj⟩ := h
  have : NeZero m := ⟨by omega⟩
  have hcard : U.ncard = m := by
    rw [← hrange, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
      Nat.card_zmod]
  -- it suffices to treat a parametrization that starts at `z` and ends at `s`
  have main : ∀ χ : ZMod m → V, Function.Injective χ → χ 0 = z → χ (-1) = s →
      (∀ a b, C.Adj a b ↔ ∃ i, (a = χ i ∧ b = χ (i + 1)) ∨ (b = χ i ∧ a = χ (i + 1))) →
      ∃ (m : ℕ) (ψ : ℕ → V), 3 ≤ m ∧ (∀ i < m, ∀ j < m, ψ i = ψ j → i = j) ∧ ψ 0 = z ∧
        ψ (m - 1) = s ∧ U.ncard = m ∧ (∀ i, i + 1 < m → C.Adj (ψ i) (ψ (i + 1))) ∧
        ∀ e ∈ C.edgeSet, e ≠ s(z, s) → ∃ i, i + 1 < m ∧ e = s(ψ i, ψ (i + 1)) := by
    intro χ hχ h0 h1 had
    have hlast : ((m - 1 : ℕ) : ZMod m) = -1 := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
    refine ⟨m, fun i => χ i, hm, fun i hi j hj hij => ?_, by simpa using h0, ?_, hcard,
      fun i _ => (had _ _).2 ⟨i, Or.inl ⟨rfl, by push_cast; rfl⟩⟩, ?_⟩
    · have h2 := congrArg ZMod.val (hχ hij)
      rwa [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at h2
    · change χ ((m - 1 : ℕ) : ZMod m) = s
      rw [hlast, h1]
    · intro e he hne
      induction e with
      | _ a b =>
        obtain ⟨i, hi⟩ := (had a b).1 ((SimpleGraph.mem_edgeSet C).1 he)
        have hs : s(a, b) = s(χ i, χ (i + 1)) := by
          rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
        have hv : ((i.val : ℕ) : ZMod m) = i := ZMod.natCast_zmod_val i
        refine ⟨i.val, ?_, ?_⟩
        · by_contra hlt
          have h3 := ZMod.val_lt i
          have h4 : i.val = m - 1 := by omega
          have h5 : i = -1 := by rw [← hv, h4, hlast]
          apply hne
          rw [hs, h5, neg_add_cancel, h0, h1]
          exact Sym2.eq_swap
        · simp only [Nat.cast_add, Nat.cast_one]
          rw [hv]
          exact hs
  obtain ⟨a, ha⟩ := (hadj z s).1 hzs
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- `s` follows `z`: reverse the direction
    refine main (fun i => φ (a - i)) (fun i j hij => sub_right_injective (hinj hij)) (by simp)
      (by simp) fun u v => ?_
    rw [hadj]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨a - (i + 1), ?_⟩
      have e1 : a - (a - (i + 1)) = i + 1 := sub_sub_cancel _ _
      have e2 : a - (a - (i + 1) + 1) = i := by
        rw [← sub_sub, e1, add_sub_cancel_right]
      rw [e1, e2]
      tauto
    · rintro ⟨i, hi⟩
      refine ⟨a - (i + 1), ?_⟩
      have e1 : a - (i + 1) + 1 = a - i := by rw [← sub_sub, sub_add_cancel]
      rw [e1]
      tauto
  · refine main (fun i => φ (a + 1 + i)) (fun i j hij => add_right_injective _ (hinj hij))
      (by simp) (by simp) fun u v => ?_
    rw [hadj]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i - (a + 1), ?_⟩
      have e1 : a + 1 + (i - (a + 1)) = i := add_sub_cancel _ _
      rw [← add_assoc, e1]
      exact hi
    · rintro ⟨i, hi⟩
      exact ⟨a + 1 + i, by rw [add_assoc (a + 1)]; exact hi⟩

/-- Deleting an edge `zs` of a cycle leaves a path from `z` to `s` through all its vertices. -/
theorem IsCycleOn.exists_path_of_adj (h : IsCycleOn C U) {z s : V} (hzs : C.Adj z s)
    {K : SimpleGraph V} (hK : ∀ e ∈ C.edgeSet, e ≠ s(z, s) → e ∈ K.edgeSet) :
    ∃ p : K.Walk z s, p.IsPath ∧ p.length + 1 = U.ncard ∧
      ∀ e, e ∈ p.edges ↔ e ∈ C.edgeSet ∧ e ≠ s(z, s) := by
  obtain ⟨m, ψ, hm, hinj, h0, h1, hcard, had, hcov⟩ := exists_listing h hzs
  have hne : ∀ i, i + 1 < m → s(ψ i, ψ (i + 1)) ≠ s(z, s) := by
    intro i hi he
    rw [← h0, ← h1] at he
    rcases Sym2.eq_iff.1 he with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · have := hinj _ (by omega) _ (by omega) h2
      have := hinj _ (by omega) _ (by omega) h3
      omega
    · have := hinj _ (by omega) _ (by omega) h3
      omega
  have walks : ∀ n, n < m → ∃ p : K.Walk (ψ 0) (ψ n), p.IsPath ∧ p.length = n ∧
      (∀ v ∈ p.support, ∃ i ≤ n, v = ψ i) ∧
      ∀ e, e ∈ p.edges ↔ ∃ i < n, e = s(ψ i, ψ (i + 1)) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨.nil, .nil, rfl, by simp, by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨p, hp, hl, hsup, hed⟩ := ih (by omega)
      have hadj : K.Adj (ψ n) (ψ (n + 1)) := (SimpleGraph.mem_edgeSet K).1
        (hK _ ((SimpleGraph.mem_edgeSet C).2 (had n hn)) (hne n hn))
      refine ⟨p.concat hadj, hp.concat (fun hmem => ?_) hadj, by simp [hl], ?_, ?_⟩
      · obtain ⟨i, hi, he⟩ := hsup _ hmem
        have := hinj _ hn _ (by omega) he
        omega
      · intro v hv
        rw [SimpleGraph.Walk.support_concat, List.mem_append,
          List.mem_singleton] at hv
        rcases hv with hv | rfl
        · obtain ⟨i, hi, he⟩ := hsup v hv
          exact ⟨i, by omega, he⟩
        · exact ⟨n + 1, le_rfl, rfl⟩
      · intro e
        rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
          List.mem_singleton, hed]
        constructor
        · rintro (⟨i, hi, he⟩ | rfl)
          · exact ⟨i, by omega, he⟩
          · exact ⟨n, by omega, rfl⟩
        · rintro ⟨i, hi, he⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h2 | rfl
          · exact Or.inl ⟨i, h2, he⟩
          · exact Or.inr he
  obtain ⟨p, hp, hl, -, hed⟩ := walks (m - 1) (by omega)
  subst h0 h1
  refine ⟨p, hp, by omega, fun e => ?_⟩
  rw [hed]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(SimpleGraph.mem_edgeSet C).2 (had i (by omega)), hne i (by omega)⟩
  · rintro ⟨he, hn⟩
    obtain ⟨i, hi, he'⟩ := hcov e he hn
    exact ⟨i, by omega, he'⟩

end MECD.Section8
