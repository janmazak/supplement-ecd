module

public import MECD.RegularReplacement
public import MECD.MeredithConnectivity
public import Cubic.Multigraph.VertexEdgeConnectivity
public import Cubic.Multigraph.CutIdentity

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-! Connectivity of the concrete regular replacement construction. -/

namespace MECD.RegularReplacement

open Graph

theorem full_vertex_mem {t : ℕ} {ht : 0 < t} (v : Vertex t) :
    v ∈ V(full t ht) := by
  cases v with
  | inl x => simp [full, stage]
  | inr x => simp [full, stage]

theorem full_link_attach {t : ℕ} {ht : 0 < t} (e : SeedEdge t) (b : Bool) :
    (full t ht).IsLink (.inr (e, .inl b))
      (.inl (if b then e.1 + 1 else e.1))
      (.inr (e, (b, zeroPort t ht))) := by
  rw [full, stage_isLink_iff]
  exact ⟨by simp [active], Or.inl rfl⟩

theorem full_link_internal {t : ℕ} {ht : 0 < t} (e : SeedEdge t)
    (i j : Port t) (hij : (i, j) ≠ (zeroPort t ht, zeroPort t ht)) :
    (full t ht).IsLink (.inr (e, .inr (i, j)))
      (.inr (e, (false, i))) (.inr (e, (true, j))) := by
  rw [full, stage_isLink_iff]
  exact ⟨by simp [active, hij], Or.inl rfl⟩

private def smallPort {t : ℕ} (ht : 0 < t) (i : Fin 2) : Port t :=
  ⟨i.val + 1, by have hi := i.isLt; omega⟩

private theorem exists_nonzero_port_survives {t : ℕ} {ht : 0 < t}
    {S : Set (Vertex t)} (hSfin : S.Finite) (hS : S.ncard < 2)
    (e : SeedEdge t) (b : Bool) :
    ∃ p : Port t, p ≠ zeroPort t ht ∧ .inr (e, (b, p)) ∉ S := by
  let f : Fin 2 → Vertex t := fun i => .inr (e, (b, smallPort ht i))
  have hfinj : Function.Injective f := by
    intro i j hij
    simp only [f, Sum.inr.injEq, Prod.mk.injEq] at hij
    rcases hij with ⟨_, ⟨_, hport⟩⟩
    apply Fin.ext
    have := congrArg Fin.val hport
    simp [smallPort] at this
    omega
  have himage : (f '' (Set.univ : Set (Fin 2))).ncard = 2 := by
    rw [Set.ncard_image_of_injective _ hfinj, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  by_contra h
  have hsub : f '' (Set.univ : Set (Fin 2)) ⊆ S := by
    rintro _ ⟨i, _, rfl⟩
    by_contra hiS
    have hi0 : smallPort ht i ≠ zeroPort t ht := by
      intro heq
      have hv := congrArg Fin.val heq
      simp [smallPort, zeroPort] at hv
    exact h ⟨smallPort ht i, hi0, hiS⟩
  have := Set.ncard_le_ncard hsub hSfin
  rw [himage] at this
  omega

private theorem exists_original_survivor {t : ℕ}
    {S : Set (Vertex t)} (hSfin : S.Finite) (hS : S.ncard < 2) :
    ∃ v : Fin 3, .inl v ∉ S := by
  let f : Fin 3 → Vertex t := fun v => .inl v
  have hfinj : Function.Injective f := by intro x y h; exact Sum.inl.inj h
  have himage : (f '' (Set.univ : Set (Fin 3))).ncard = 3 := by
    rw [Set.ncard_image_of_injective _ hfinj, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  by_contra h
  have hsub : f '' (Set.univ : Set (Fin 3)) ⊆ S := by
    rintro _ ⟨v, _, rfl⟩
    by_contra hvS
    exact h ⟨v, hvS⟩
  have := Set.ncard_le_ncard hsub hSfin
  rw [himage] at this
  omega

private theorem one_of_two_survives {t : ℕ} {S : Set (Vertex t)}
    (hSfin : S.Finite) (hS : S.ncard < 2) {x y : Vertex t} (hxy : x ≠ y) :
    x ∉ S ∨ y ∉ S := by
  by_cases hx : x ∈ S
  · right
    by_contra hy
    have hpair : ({x, y} : Set (Vertex t)).ncard = 2 := by
      rw [show ({x, y} : Set (Vertex t)) = insert x {y} by rfl,
        Set.ncard_insert_of_notMem (by simpa using hxy) (Set.toFinite _)]
      simp
    have hsub : ({x, y} : Set (Vertex t)) ⊆ S := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact hy
    have := Set.ncard_le_ncard hsub hSfin
    rw [hpair] at this
    omega
  · exact Or.inl hx

private theorem not_both_mem_small_set {t : ℕ} {S : Set (Vertex t)}
    (hSfin : S.Finite) (hS : S.ncard < 2) {x y : Vertex t} (hxy : x ≠ y) :
    ¬ (x ∈ S ∧ y ∈ S) := by
  intro h
  rcases one_of_two_survives hSfin hS hxy with hx | hy
  · exact hx h.1
  · exact hy h.2

private theorem fin3_ne_succ_local (a : Fin 3) : a ≠ a + 1 := by
  fin_cases a <;> decide

private theorem closure_gadget_of_false_anchor {t : ℕ} {ht : 0 < t}
    {S A : Set (Vertex t)} (hSfin : S.Finite) (hS : S.ncard < 2)
    (hcl : ∀ (f : Edge t) (y z : Vertex t),
      (full t ht).IsLink f y z → y ∈ A → z ∉ S → z ∈ A)
    (e : SeedEdge t) (hanchor : .inr (e, (false, zeroPort t ht)) ∈ A) :
    ∀ b p, .inr (e, (b, p)) ∉ S → .inr (e, (b, p)) ∈ A := by
  obtain ⟨q, hq0, hqS⟩ := exists_nonzero_port_survives hSfin hS e true
  have h0q : (zeroPort t ht, q) ≠ (zeroPort t ht, zeroPort t ht) := by
    intro h
    exact hq0 (Prod.mk.inj h).2
  have hTq : .inr (e, (true, q)) ∈ A :=
    hcl (.inr (e, .inr (zeroPort t ht, q))) _ _ (full_link_internal e _ _ h0q)
      hanchor hqS
  have hF : ∀ i, .inr (e, (false, i)) ∉ S → .inr (e, (false, i)) ∈ A := by
    intro i hi
    have hiq : (i, q) ≠ (zeroPort t ht, zeroPort t ht) := by
      intro h
      exact hq0 (Prod.mk.inj h).2
    exact hcl (.inr (e, .inr (i, q))) _ _ (Graph.IsLink.symm (full_link_internal e _ _ hiq))
      hTq hi
  obtain ⟨i, hi0, hiS⟩ := exists_nonzero_port_survives hSfin hS e false
  have hFi := hF i hiS
  intro b p hpS
  cases b with
  | false => exact hF p hpS
  | true =>
      have hip : (i, p) ≠ (zeroPort t ht, zeroPort t ht) := by
        intro h
        exact hi0 (Prod.mk.inj h).1
      exact hcl (.inr (e, .inr (i, p))) _ _ (full_link_internal e _ _ hip) hFi hpS

private theorem closure_gadget_of_true_anchor {t : ℕ} {ht : 0 < t}
    {S A : Set (Vertex t)} (hSfin : S.Finite) (hS : S.ncard < 2)
    (hcl : ∀ (f : Edge t) (y z : Vertex t),
      (full t ht).IsLink f y z → y ∈ A → z ∉ S → z ∈ A)
    (e : SeedEdge t) (hanchor : .inr (e, (true, zeroPort t ht)) ∈ A) :
    ∀ b p, .inr (e, (b, p)) ∉ S → .inr (e, (b, p)) ∈ A := by
  obtain ⟨i, hi0, hiS⟩ := exists_nonzero_port_survives hSfin hS e false
  have hi0p : (i, zeroPort t ht) ≠ (zeroPort t ht, zeroPort t ht) := by
    intro h
    exact hi0 (Prod.mk.inj h).1
  have hFi : .inr (e, (false, i)) ∈ A :=
    hcl (.inr (e, .inr (i, zeroPort t ht))) _ _
      (Graph.IsLink.symm (full_link_internal e _ _ hi0p)) hanchor hiS
  have hT : ∀ p, .inr (e, (true, p)) ∉ S → .inr (e, (true, p)) ∈ A := by
    intro p hpS
    have hip : (i, p) ≠ (zeroPort t ht, zeroPort t ht) := by
      intro h
      exact hi0 (Prod.mk.inj h).1
    exact hcl (.inr (e, .inr (i, p))) _ _ (full_link_internal e _ _ hip) hFi hpS
  obtain ⟨q, hq0, hqS⟩ := exists_nonzero_port_survives hSfin hS e true
  have hTq := hT q hqS
  intro b p hpS
  cases b with
  | true => exact hT p hpS
  | false =>
      have hpq : (p, q) ≠ (zeroPort t ht, zeroPort t ht) := by
        intro h
        exact hq0 (Prod.mk.inj h).2
      exact hcl (.inr (e, .inr (p, q))) _ _
        (Graph.IsLink.symm (full_link_internal e _ _ hpq)) hTq hpS

private theorem all_gadgets_in_closed_set {t : ℕ} {ht : 0 < t}
    {S A : Set (Vertex t)} (hSfin : S.Finite) (hS : S.ncard < 2)
    (hcl : ∀ (f : Edge t) (y z : Vertex t),
      (full t ht).IsLink f y z → y ∈ A → z ∉ S → z ∈ A)
    (hOriginal : ∀ v : Fin 3, .inl v ∉ S → .inl v ∈ A) :
    ∀ (e : SeedEdge t) (b : Bool) (p : Port t),
      .inr (e, (b, p)) ∉ S → .inr (e, (b, p)) ∈ A := by
  intro e b p hpS
  by_cases hFalseOrigS : (Sum.inl e.1 : Vertex t) ∈ S
  · have hTrueOrigN : (Sum.inl (e.1 + 1) : Vertex t) ∉ S := by
      by_contra h
      have hd : (Sum.inl e.1 : Vertex t) ≠ Sum.inl (e.1 + 1) := by
        intro he
        exact fin3_ne_succ_local e.1 (Sum.inl.inj he)
      exact not_both_mem_small_set hSfin hS hd ⟨hFalseOrigS, h⟩
    have hTrueZeroN : (Sum.inr (e, (true, zeroPort t ht)) : Vertex t) ∉ S := by
      by_contra h
      have hd : (Sum.inl e.1 : Vertex t) ≠ Sum.inr (e, (true, zeroPort t ht)) := by simp
      exact not_both_mem_small_set hSfin hS hd ⟨hFalseOrigS, h⟩
    have hTrueA := hOriginal (e.1 + 1) hTrueOrigN
    have hAnchor := hcl (.inr (e, .inl true)) _ _ (full_link_attach e true)
      hTrueA hTrueZeroN
    exact closure_gadget_of_true_anchor hSfin hS hcl e hAnchor b p hpS
  · have hFalseOrigN : (Sum.inl e.1 : Vertex t) ∉ S := hFalseOrigS
    have hFalseA := hOriginal e.1 hFalseOrigN
    by_cases hFalseZeroN : .inr (e, (false, zeroPort t ht)) ∉ S
    · have hAnchor := hcl (.inr (e, .inl false)) _ _ (full_link_attach e false)
        hFalseA hFalseZeroN
      exact closure_gadget_of_false_anchor hSfin hS hcl e hAnchor b p hpS
    · have hFalseZeroS : (Sum.inr (e, (false, zeroPort t ht)) : Vertex t) ∈ S := not_not.mp hFalseZeroN
      have hTrueOrigN : (Sum.inl (e.1 + 1) : Vertex t) ∉ S := by
        by_contra h
        have hd : (Sum.inr (e, (false, zeroPort t ht)) : Vertex t) ≠ Sum.inl (e.1 + 1) := by simp
        exact not_both_mem_small_set hSfin hS hd ⟨hFalseZeroS, h⟩
      have hTrueZeroN : (Sum.inr (e, (true, zeroPort t ht)) : Vertex t) ∉ S := by
        by_contra h
        have hd : (Sum.inr (e, (false, zeroPort t ht)) : Vertex t) ≠ Sum.inr (e, (true, zeroPort t ht)) := by simp
        exact not_both_mem_small_set hSfin hS hd ⟨hFalseZeroS, h⟩
      have hTrueA := hOriginal (e.1 + 1) hTrueOrigN
      have hAnchor := hcl (.inr (e, .inl true)) _ _ (full_link_attach e true)
        hTrueA hTrueZeroN
      exact closure_gadget_of_true_anchor hSfin hS hcl e hAnchor b p hpS

private theorem fin3_adjacent (u v : Fin 3) (huv : u ≠ v) :
    ∃ a : Fin 3, (a = u ∧ a + 1 = v) ∨ (a = v ∧ a + 1 = u) := by
  fin_cases u <;> fin_cases v <;> simp_all <;> decide

private theorem exists_untouched_parallel_copy {t : ℕ} {ht : 0 < t}
    {S : Set (Vertex t)} (hSfin : S.Finite) (hS : S.ncard < 2) (a : Fin 3) :
    ∃ j : Fin (2 * t),
      ∀ b p, .inr ((a, j), (b, p)) ∉ S := by
  by_cases hEmpty : S = ∅
  · subst S
    exact ⟨⟨0, by omega⟩, by simp⟩
  have hSne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hEmpty
  have hSpos : 0 < S.ncard := (Set.ncard_pos hSfin).2 hSne
  have hScard : S.ncard = 1 := by omega
  obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hScard
  cases w with
  | inl x =>
      refine ⟨⟨0, by omega⟩, ?_⟩
      intro b p hp
      simp [hw] at hp
  | inr z =>
      rcases z with ⟨e, bp⟩
      rcases bp with ⟨b0, p0⟩
      by_cases he : e = (a, ⟨0, by omega⟩)
      · refine ⟨⟨1, by omega⟩, ?_⟩
        intro b p hp
        have hv : (Sum.inr (((a, ⟨1, by omega⟩) : SeedEdge t), (b, p)) : Vertex t) =
            Sum.inr (e, (b0, p0)) := by simpa [hw] using hp
        have htag := congrArg (fun v : Vertex t => match v with
          | .inl _ => (a, (⟨1, by omega⟩ : Fin (2 * t)))
          | .inr (e, _) => e) hv
        have : (a, (⟨1, by omega⟩ : Fin (2 * t))) = e := htag
        rw [he] at this
        have hj : (⟨1, by omega⟩ : Fin (2 * t)) = ⟨0, by omega⟩ := congrArg Prod.snd this
        have : (1 : ℕ) = 0 := congrArg Fin.val hj
        omega
      · refine ⟨⟨0, by omega⟩, ?_⟩
        intro b p hp
        have hv : (Sum.inr (((a, ⟨0, by omega⟩) : SeedEdge t), (b, p)) : Vertex t) =
            Sum.inr (e, (b0, p0)) := by simpa [hw] using hp
        have htag := congrArg (fun v : Vertex t => match v with
          | .inl _ => (a, (⟨0, by omega⟩ : Fin (2 * t)))
          | .inr (e, _) => e) hv
        exact he htag.symm

private theorem other_endpoint_of_untouched_gadget {t : ℕ} {ht : 0 < t}
    {S A : Set (Vertex t)}
    (hcl : ∀ (f : Edge t) (y z : Vertex t),
      (full t ht).IsLink f y z → y ∈ A → z ∉ S → z ∈ A)
    (e : SeedEdge t)
    (huntouched : ∀ b p, .inr (e, (b, p)) ∉ S) :
    (.inl e.1 ∈ A → .inl (e.1 + 1) ∉ S → .inl (e.1 + 1) ∈ A) ∧
      (.inl (e.1 + 1) ∈ A → .inl e.1 ∉ S → .inl e.1 ∈ A) := by
  let p : Port t := ⟨1, by have := ht; omega⟩
  have hp0 : p ≠ zeroPort t ht := by
    intro h
    have := congrArg Fin.val h
    simp [p, zeroPort] at this
  have h0p : (zeroPort t ht, p) ≠ (zeroPort t ht, zeroPort t ht) := by
    intro h
    exact hp0 (Prod.mk.inj h).2
  have hp0' : (p, zeroPort t ht) ≠ (zeroPort t ht, zeroPort t ht) := by
    intro h
    exact hp0 (Prod.mk.inj h).1
  have hpp : (p, p) ≠ (zeroPort t ht, zeroPort t ht) := by
    intro h
    exact hp0 (Prod.mk.inj h).1
  constructor
  · intro hstart htargetS
    have hF0 : .inr (e, (false, zeroPort t ht)) ∈ A :=
      hcl (.inr (e, .inl false)) _ _ (full_link_attach e false) hstart
        (huntouched false (zeroPort t ht))
    have hT1 : .inr (e, (true, p)) ∈ A :=
      hcl (.inr (e, .inr (zeroPort t ht, p))) _ _
        (full_link_internal e _ _ h0p) hF0 (huntouched true p)
    have hF1 : .inr (e, (false, p)) ∈ A :=
      hcl (.inr (e, .inr (p, p))) _ _
        (Graph.IsLink.symm (full_link_internal e _ _ hpp)) hT1 (huntouched false p)
    have hT0 : .inr (e, (true, zeroPort t ht)) ∈ A :=
      hcl (.inr (e, .inr (p, zeroPort t ht))) _ _
        (full_link_internal e _ _ hp0') hF1 (huntouched true (zeroPort t ht))
    exact hcl (.inr (e, .inl true)) _ _
      (Graph.IsLink.symm (full_link_attach e true)) hT0 htargetS
  · intro hstart htargetS
    have hT0 : .inr (e, (true, zeroPort t ht)) ∈ A :=
      hcl (.inr (e, .inl true)) _ _ (full_link_attach e true) hstart
        (huntouched true (zeroPort t ht))
    have hF1 : .inr (e, (false, p)) ∈ A :=
      hcl (.inr (e, .inr (p, zeroPort t ht))) _ _
        (Graph.IsLink.symm (full_link_internal e _ _ hp0')) hT0 (huntouched false p)
    have hT1 : .inr (e, (true, p)) ∈ A :=
      hcl (.inr (e, .inr (p, p))) _ _
        (full_link_internal e _ _ hpp) hF1 (huntouched true p)
    have hF0 : .inr (e, (false, zeroPort t ht)) ∈ A :=
      hcl (.inr (e, .inr (zeroPort t ht, p))) _ _
        (Graph.IsLink.symm (full_link_internal e _ _ h0p)) hT1 (huntouched false (zeroPort t ht))
    exact hcl (.inr (e, .inl false)) _ _
      (Graph.IsLink.symm (full_link_attach e false)) hF0 htargetS

private theorem all_originals_in_closed_set {t : ℕ} {ht : 0 < t}
    {S A : Set (Vertex t)} (hSfin : S.Finite) (hS : S.ncard < 2)
    (hcl : ∀ (f : Edge t) (y z : Vertex t),
      (full t ht).IsLink f y z → y ∈ A → z ∉ S → z ∈ A)
    (base : Fin 3) (hbase : .inl base ∈ A) :
    ∀ v : Fin 3, .inl v ∉ S → .inl v ∈ A := by
  intro v hvS
  by_cases hv : v = base
  · subst v
    exact hbase
  obtain ⟨a, horient⟩ := fin3_adjacent base v (by intro h; exact hv h.symm)
  rcases horient with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · subst a
    obtain ⟨j, hj⟩ := exists_untouched_parallel_copy (ht := ht) hSfin hS base
    have htargetS : (Sum.inl ((base, j).1 + 1) : Vertex t) ∉ S := by
      change (Sum.inl (base + 1) : Vertex t) ∉ S
      rw [hb]
      exact hvS
    have hmem := (other_endpoint_of_untouched_gadget hcl (base, j) hj).1 hbase htargetS
    change (Sum.inl (base + 1) : Vertex t) ∈ A at hmem
    rw [hb] at hmem
    exact hmem
  · subst a
    obtain ⟨j, hj⟩ := exists_untouched_parallel_copy (ht := ht) hSfin hS v
    have hstart : (Sum.inl ((v, j).1 + 1) : Vertex t) ∈ A := by
      change (Sum.inl (v + 1) : Vertex t) ∈ A
      rw [hb]
      exact hbase
    have hmem := (other_endpoint_of_untouched_gadget hcl (v, j) hj).2 hstart hvS
    exact hmem

private theorem all_survivors_reachable {t : ℕ} {ht : 0 < t}
    {S : Set (Vertex t)} (hSfin : S.Finite) (hS : S.ncard < 2)
    (base : Fin 3) (hbaseS : .inl base ∉ S) :
    ∀ z (hz : z ∈ V(full t ht) \ S),
      ((full t ht).induce (V(full t ht) \ S)).toSimpleGraph.Reachable
        ⟨.inl base, ⟨full_vertex_mem _, hbaseS⟩⟩
        ⟨z, hz⟩ := by
  let H := (full t ht).induce (V(full t ht) \ S)
  have hFullLoopless : (full t ht).Loopless := stage_loopless t ht Finset.univ
  have hLoopless : H.Loopless := Graph.Loopless.anti (Graph.induce_le Set.sdiff_subset)
  have hLocalLoopless : H.Loopless := hLoopless
  let A : Set (Vertex t) := {z | ∃ hz : z ∈ V(full t ht) \ S,
    H.toSimpleGraph.Reachable ⟨.inl base, ⟨full_vertex_mem _, hbaseS⟩⟩ ⟨z, hz⟩}
  have hbaseA : .inl base ∈ A := by
    refine ⟨⟨full_vertex_mem _, hbaseS⟩, SimpleGraph.Reachable.refl _⟩
  have hcl : ∀ (f : Edge t) (y z : Vertex t),
      (full t ht).IsLink f y z → y ∈ A → z ∉ S → z ∈ A := by
    intro f y z hl hyA hzS
    obtain ⟨hyV, hyR⟩ := hyA
    have hzV : z ∈ V(full t ht) := hl.right_mem
    have hzVS : z ∈ V(full t ht) \ S := ⟨hzV, hzS⟩
    have hadj : H.toSimpleGraph.Adj ⟨y, hyV⟩ ⟨z, hzVS⟩ :=
      (toSimpleGraph_adj_iff _ _).2 ⟨f, hl, hyV, hzVS⟩
    exact ⟨hzVS, hyR.trans hadj.reachable⟩
  have hOriginal : ∀ v : Fin 3, .inl v ∉ S → .inl v ∈ A :=
    all_originals_in_closed_set hSfin hS hcl base hbaseA
  have hGadget : ∀ (e : SeedEdge t) (b : Bool) (p : Port t),
      .inr (e, (b, p)) ∉ S → .inr (e, (b, p)) ∈ A :=
    all_gadgets_in_closed_set hSfin hS hcl hOriginal
  have hAll : ∀ z, z ∈ V(full t ht) \ S → z ∈ A := by
    intro z hz
    cases z with
    | inl v => exact hOriginal v hz.2
    | inr ep =>
        rcases ep with ⟨e, bp⟩
        rcases bp with ⟨b, p⟩
        exact hGadget e b p hz.2
  intro z hz
  exact (hAll z hz).2

theorem full_vertexConnectedAt_two {t : ℕ} (ht : 0 < t) :
    MECD.Meredith.IsVertexConnectedAt (full t ht) 2 := by
  have hOriginalCard : 3 ≤ V(full t ht).ncard := by
    let f : Fin 3 → Vertex t := fun v => .inl v
    have hfinj : Function.Injective f := by intro x y h; exact Sum.inl.inj h
    have himage : (f '' (Set.univ : Set (Fin 3))).ncard = 3 := by
      rw [Set.ncard_image_of_injective _ hfinj, Set.ncard_univ, Nat.card_eq_fintype_card,
        Fintype.card_fin]
    have hsub : f '' (Set.univ : Set (Fin 3)) ⊆ V(full t ht) := by
      rintro _ ⟨v, _, rfl⟩
      exact full_vertex_mem _
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  constructor
  · omega
  · intro S hSV hS
    have hVfin : (V(full t ht)).Finite := Set.toFinite _
    have hSfin : S.Finite := hVfin.subset hSV
    obtain ⟨base, hbaseS⟩ := exists_original_survivor hSfin hS
    have hkey := all_survivors_reachable (ht := ht) hSfin hS base hbaseS
    rw [Graph.connected_iff_toSimpleGraph, SimpleGraph.connected_iff]
    refine ⟨fun x y => (hkey x.1 x.2).symm.trans (hkey y.1 y.2),
      ⟨⟨.inl base, ⟨full_vertex_mem _, hbaseS⟩⟩⟩⟩

theorem full_edgeConnAtLeast_two {t : ℕ} (ht : 0 < t) :
    (full t ht).EdgeConnAtLeast 2 := by
  have hFullLoopless : (full t ht).Loopless := stage_loopless t ht Finset.univ
  have hFiniteEdges : Finite E(full t ht) := (full_finite_edges t ht).to_subtype
  have hv := full_vertexConnectedAt_two ht
  exact Graph.edgeConnAtLeast_of_vertexConnected
    (Set.finite_of_ncard_pos (by have := hv.1; omega)) hv.isVertexConnected

@[simp] private theorem mem_shore_gadget_iff {t : ℕ} (e e' : SeedEdge t)
    (b : Bool) (p : Port t) :
    (Sum.inr (e', (b, p)) : Vertex t) ∈ shore t e ↔ e' = e := by
  constructor
  · rintro ⟨b', p', h⟩
    have h' := Sum.inr.inj h
    exact congrArg Prod.fst h'
  · intro h
    subst e'
    exact ⟨b, p, rfl⟩

@[simp] private theorem original_not_mem_shore {t : ℕ} (e : SeedEdge t) (v : Fin 3) :
    (Sum.inl v : Vertex t) ∉ shore t e := by
  simp [shore]

theorem full_shore_edgeBoundary {t : ℕ} {ht : 0 < t} (e : SeedEdge t) :
    (full t ht).edgeBoundary (shore t e) =
      {Sum.inr (e, Sum.inl false), Sum.inr (e, Sum.inl true)} := by
  ext f
  cases f with
  | inl e' => simp [Graph.edgeBoundary, full, stage, active, ends]
  | inr p =>
      rcases p with ⟨e', q⟩
      cases q with
      | inl b => cases b <;> simp [Graph.edgeBoundary, full, stage, active, ends]
      | inr ij =>
          rcases ij with ⟨i, j⟩
          simp [Graph.edgeBoundary, full, stage, active, ends]
          all_goals aesop

theorem full_not_edgeConnAtLeast_three {t : ℕ} {ht : 0 < t}
    (e : SeedEdge t) : ¬ (full t ht).EdgeConnAtLeast 3 := by
  intro hconn
  have hshoreV : shore t e ⊆ V(full t ht) := by
    rintro v ⟨b, p, rfl⟩
    exact full_vertex_mem _
  have hshoreNe : (shore t e).Nonempty := ⟨.inr (e, (false, zeroPort t ht)), ⟨false, zeroPort t ht, rfl⟩⟩
  have hcompNe : (V(full t ht) \ shore t e).Nonempty := by
    refine ⟨.inl e.1, ?_⟩
    exact ⟨full_vertex_mem _, by simp [shore]⟩
  have hbound : ((full t ht).edgeBoundary (shore t e)).ncard = 2 := by
    rw [full_shore_edgeBoundary]
    simp
  have := hconn (shore t e) hshoreV hshoreNe hcompNe
  rw [hbound] at this
  omega

private theorem shore_closed_after_zero_ports_deleted {t : ℕ} {ht : 0 < t}
    (e : SeedEdge t) (S : Set (Vertex t))
    (hfalseS : .inr (e, (false, zeroPort t ht)) ∈ S)
    (htrueS : .inr (e, (true, zeroPort t ht)) ∈ S)
    {f : Edge t} {y z : Vertex t} (hlink : (full t ht).IsLink f y z)
    (hy : y ∈ shore t e) (hyS : y ∉ S) (hz : z ∉ shore t e) : False := by
  have hf : f ∈ (full t ht).edgeBoundary (shore t e) :=
    (Graph.mem_edgeBoundary_iff_of_isLink (full t ht) hlink (shore t e)).2 (Or.inl ⟨hy, hz⟩)
  rw [full_shore_edgeBoundary] at hf
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with hf | hf
  · subst f
    rcases hlink.eq_and_eq_or_eq_and_eq (full_link_attach e false) with ⟨hy', _⟩ | ⟨hy', _⟩
    · rw [hy'] at hy
      simp [shore] at hy
    · have hdeleted : y ∈ S := by rw [hy']; exact hfalseS
      exact hyS hdeleted
  · subst f
    rcases hlink.eq_and_eq_or_eq_and_eq (full_link_attach e true) with ⟨hy', _⟩ | ⟨hy', _⟩
    · rw [hy'] at hy
      simp [shore] at hy
    · have hdeleted : y ∈ S := by rw [hy']; exact htrueS
      exact hyS hdeleted

theorem full_not_vertexConnectedAt_three {t : ℕ} {ht : 0 < t}
    (e : SeedEdge t) : ¬ MECD.Meredith.IsVertexConnectedAt (full t ht) 3 := by
  intro hconn
  let S : Set (Vertex t) :=
    {.inr (e, (false, zeroPort t ht)), .inr (e, (true, zeroPort t ht))}
  have hfalseS : .inr (e, (false, zeroPort t ht)) ∈ S := by simp [S]
  have htrueS : .inr (e, (true, zeroPort t ht)) ∈ S := by simp [S]
  have hSsub : S ⊆ V(full t ht) := by
    intro z hz
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> exact full_vertex_mem _
  have hScard : S.ncard = 2 := by
    simp [S]
  have hScardlt : S.ncard < 3 := by omega
  have hConn := hconn.2 S hSsub hScardlt
  let H := (full t ht).induce (V(full t ht) \ S)
  have hFullLoopless : (full t ht).Loopless := stage_loopless t ht Finset.univ
  have hLoopless : H.Loopless := Graph.Loopless.anti (Graph.induce_le Set.sdiff_subset)
  have hLocalLoopless : H.Loopless := hLoopless
  let x : Vertex t := .inr (e, (false, ⟨1, by have := ht; omega⟩))
  let y : Vertex t := .inl e.1
  have hxS : x ∉ S := by simp [S, x, zeroPort]
  have hyS : y ∉ S := by simp [S, y]
  have hxshore : x ∈ shore t e := by simp [x, shore]
  have hyshore : y ∉ shore t e := by simp [y, shore]
  have hxV : x ∈ V(full t ht) := full_vertex_mem x
  have hyV : y ∈ V(full t ht) := full_vertex_mem y
  have hreach :
      ((full t ht).induce (V(full t ht) \ S)).toSimpleGraph.Reachable
        ⟨x, ⟨hxV, hxS⟩⟩ ⟨y, ⟨hyV, hyS⟩⟩ := by
    exact ((Graph.connected_iff_toSimpleGraph _).mp hConn).preconnected
      ⟨x, ⟨hxV, hxS⟩⟩ ⟨y, ⟨hyV, hyS⟩⟩
  obtain ⟨walk⟩ := hreach
  have hstay : ∀ {u v : ↥(V(full t ht) \ S)},
      ((full t ht).induce (V(full t ht) \ S)).toSimpleGraph.Walk u v →
        (u : Vertex t) ∈ shore t e → (v : Vertex t) ∈ shore t e := by
    intro u v w
    induction w with
    | nil => exact id
    | @cons u v w huv rest ih =>
        intro hu
        have hadj := (toSimpleGraph_adj_iff _ _).1 huv
        obtain ⟨f, hlink, _, _⟩ := hadj
        have hvshore : (v : Vertex t) ∈ shore t e := by
          by_contra hv
          exact (shore_closed_after_zero_ports_deleted e S hfalseS htrueS hlink hu u.2.2 hv).elim
        exact ih hvshore
  have hyin := hstay walk hxshore
  exact hyshore hyin

end MECD.RegularReplacement
