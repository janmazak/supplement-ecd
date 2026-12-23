import ECDPackage.Encoding

namespace ECDPackage

open Std.Sat

private theorem clause_eval_iff (a : Nat → Bool) (xs : List (Nat × Bool)) :
    (clause xs).eval a = true ↔ ∃ lit, lit ∈ xs ∧ a lit.1 = lit.2 := by
  simp [clause, CNF.Clause.eval, List.any_eq_true]

private theorem negative_pair_clause_eval_iff (a : Nat → Bool) (x y : Nat) :
    (clause [negative x, negative y]).eval a = true ↔ a x = false ∨ a y = false := by
  simp [clause_eval_iff, negative]

theorem mem_halfColours {k : Nat} (s : HalfColour k) : s ∈ halfColours k := by
  rcases s with ⟨c, b⟩
  cases b <;> simp [halfColours, List.mem_flatMap]

private theorem halfColours_positive_clause_eval_iff (k e : Nat) (a : Nat → Bool) :
    (clause ((halfColours k).map fun s => positive (halfColourVar k e s))).eval a = true ↔
      ∃ s, s ∈ halfColours k ∧ a (halfColourVar k e s) = true := by
  rw [clause_eval_iff]
  simp only [List.mem_map]
  constructor
  · rintro ⟨lit, ⟨s, hs, hlit⟩, hval⟩
    have hlit' : (halfColourVar k e s, true) = lit := by
      simpa [positive] using hlit
    subst lit
    exact ⟨s, hs, hval⟩
  · rintro ⟨s, hs, hval⟩
    exact ⟨(halfColourVar k e s, true), ⟨s, hs, by simp [positive]⟩, hval⟩

private theorem exactlyOne_eval_iff (k e : Nat) (a : Nat → Bool) :
    (exactlyOneClauses k e).all (fun c => c.eval a) = true ↔
      (∃ s : HalfColour k, a (halfColourVar k e s) = true) ∧
      (∀ s t : HalfColour k,
        a (halfColourVar k e s) = true → a (halfColourVar k e t) = true → s = t) := by
  change (clause ((halfColours k).map fun s => positive (halfColourVar k e s)) ::
      ((halfColours k).flatMap fun s =>
        ((halfColours k).filter fun t => decide
          (halfColourVar k e s < halfColourVar k e t)).map fun t =>
          clause [negative (halfColourVar k e s), negative (halfColourVar k e t)])).all
      (fun c => c.eval a) = true ↔
        (∃ s : HalfColour k, a (halfColourVar k e s) = true) ∧
        (∀ s t : HalfColour k,
          a (halfColourVar k e s) = true → a (halfColourVar k e t) = true → s = t)
  rw [List.all_cons, Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨hhead, hpairs⟩
    have ⟨s, hs, hsTrue⟩ := (halfColours_positive_clause_eval_iff k e a).mp hhead
    refine ⟨?_, ?_⟩
    · exact ⟨s, hsTrue⟩
    · intro s t hsTrue htTrue
      have cannotBoth : ∀ x y : HalfColour k,
          halfColourVar k e x < halfColourVar k e y →
          a (halfColourVar k e x) = true → a (halfColourVar k e y) = true → False := by
        intro x y hxy hx hy
        have hc : (clause [negative (halfColourVar k e x),
            negative (halfColourVar k e y)]).eval a = true := hpairs _ (by
          simp only [List.mem_flatMap, List.mem_map, List.mem_filter]
          exact ⟨x, mem_halfColours x, y, ⟨mem_halfColours y, decide_eq_true hxy⟩, rfl⟩)
        have hfalse := (negative_pair_clause_eval_iff a _ _).mp hc
        simp [hx, hy] at hfalse
      rcases Nat.lt_trichotomy (halfColourVar k e s) (halfColourVar k e t) with h | h | h
      · exact (cannotBoth s t h hsTrue htTrue).elim
      · exact (halfColourVar_injective (Nat.zero_lt_of_lt s.1.isLt) h).2
      · exact (cannotBoth t s h htTrue hsTrue).elim
  · rintro ⟨hexists, hunique⟩
    refine ⟨(halfColours_positive_clause_eval_iff k e a).mpr ?_, ?_⟩
    · rcases hexists with ⟨s, hsTrue⟩
      exact ⟨s, mem_halfColours s, hsTrue⟩
    · intro c hc
      rcases List.mem_flatMap.mp hc with ⟨s, hs, hc⟩
      rcases List.mem_map.mp hc with ⟨t, ht, rfl⟩
      have hlt := of_decide_eq_true (List.mem_filter.mp ht).2
      have hne : s ≠ t := fun eq => (Nat.lt_irrefl _ (eq ▸ hlt))
      apply (negative_pair_clause_eval_iff a _ _).mpr
      by_cases hleft : a (halfColourVar k e s) = false
      · exact Or.inl hleft
      · by_cases hright : a (halfColourVar k e t) = false
        · exact Or.inr hright
        have hleft' : a (halfColourVar k e s) = true := by cases h : a (halfColourVar k e s) <;> simp_all
        have hright' : a (halfColourVar k e t) = true := by cases h : a (halfColourVar k e t) <;> simp_all
        exact (hne (hunique s t hleft' hright')).elim

private theorem exactlyOne_family_eval_iff (g : EdgeList) (k : Nat) (a : Nat → Bool) :
    ((List.range g.edges.size).flatMap (exactlyOneClauses k)).all
        (fun c => c.eval a) = true ↔
      (∀ e, e < g.edges.size → ∃ s : HalfColour k,
        a (halfColourVar k e s) = true) ∧
      (∀ e, e < g.edges.size → ∀ s t : HalfColour k,
        a (halfColourVar k e s) = true → a (halfColourVar k e t) = true → s = t) := by
  constructor
  · intro hall
    have hall' := List.all_eq_true.mp hall
    refine ⟨?_, ?_⟩
    · intro e he
      have heMem : e ∈ List.range g.edges.size := List.mem_range.mpr he
      have hlocal : (exactlyOneClauses k e).all (fun c => c.eval a) = true :=
        List.all_eq_true.mpr (fun c hc => hall' c (List.mem_flatMap.mpr ⟨e, heMem, hc⟩))
      exact (exactlyOne_eval_iff k e a).mp hlocal |>.1
    · intro e he s t hs ht
      have heMem : e ∈ List.range g.edges.size := List.mem_range.mpr he
      have hlocal : (exactlyOneClauses k e).all (fun c => c.eval a) = true :=
        List.all_eq_true.mpr (fun c hc => hall' c (List.mem_flatMap.mpr ⟨e, heMem, hc⟩))
      exact ((exactlyOne_eval_iff k e a).mp hlocal).2 s t hs ht
  · rintro ⟨hexists, hunique⟩
    apply List.all_eq_true.mpr
    intro c hc
    rcases List.mem_flatMap.mp hc with ⟨e, he, hc⟩
    have hlocal := (exactlyOne_eval_iff k e a).mpr
      ⟨hexists e (List.mem_range.mp he), fun s t hs ht =>
        hunique e (List.mem_range.mp he) s t hs ht⟩
    exact (List.all_eq_true.mp hlocal) c hc

private theorem incidentEdges_mem_iff (g : EdgeList) (v e : Nat) :
    e ∈ incidentEdges g v ↔ e < g.edges.size ∧ incident g v e = true := by
  simp [incidentEdges, List.mem_filter]

private theorem incidentVertex_lt {g : EdgeList} {v : Nat}
    (h : v ∈ incidentVertices g) : v < g.order := by
  exact of_decide_eq_true (List.mem_filter.mp (List.mem_eraseDups.mp h)).2

private theorem mem_incidentVertices_of_incident {g : EdgeList} {v e : Nat}
    (hv : v < g.order) (he : e < g.edges.size) (h : incident g v e = true) :
    v ∈ incidentVertices g := by
  apply List.mem_eraseDups.mpr
  refine List.mem_filter.mpr ⟨?_, decide_eq_true hv⟩
  apply List.mem_flatMap.mpr
  refine ⟨g.edges[e], by simp [Array.getElem_mem he], ?_⟩
  have hEnds : g.edges[e].1 = v ∨ g.edges[e].2 = v := by
    simpa [incident, getElem!_pos g.edges e he] using h
  rcases hEnds with hLeft | hRight
  · simp [hLeft]
  · simp [hRight]

private theorem mem_sameHalfClauses_iff (g : EdgeList) (k : Nat)
    (c : CNF.Clause Nat) :
    c ∈ sameHalfClauses g k ↔
      ∃ v, v ∈ incidentVertices g ∧ ∃ e, e ∈ incidentEdges g v ∧
        ∃ f, f ∈ incidentEdges g v ∧ e < f ∧
          ∃ s, s ∈ halfColours k ∧
            c = clause [negative (halfColourVar k e s), negative (halfColourVar k f s)] := by
  unfold sameHalfClauses
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨v, hv, e, he, f, hf, hc⟩
    by_cases hlt : e < f
    · rw [ite_eq_left hlt] at hc
      rcases List.mem_map.mp hc with ⟨s, hs, rfl⟩
      exact ⟨v, hv, e, he, f, hf, hlt, s, hs, rfl⟩
    · simp [hlt] at hc
  · rintro ⟨v, hv, e, he, f, hf, hlt, s, hs, rfl⟩
    refine ⟨v, hv, e, he, f, hf, ?_⟩
    rw [ite_eq_left hlt]
    exact List.mem_map.mpr ⟨s, hs, rfl⟩

private theorem sameHalf_eval_iff (g : EdgeList) (k : Nat) (a : Nat → Bool) :
    (sameHalfClauses g k).all (fun c => c.eval a) = true ↔
      (∀ v, v < g.order → ∀ e f, e < g.edges.size → f < g.edges.size →
        incident g v e = true → incident g v f = true → e ≠ f →
        ∀ s : HalfColour k, a (halfColourVar k e s) = true →
          a (halfColourVar k f s) = false) := by
  constructor
  · intro hall v hv e f he hf hve hvf hne s hs
    have hall' := List.all_eq_true.mp hall
    have heMem := (incidentEdges_mem_iff g v e).mpr ⟨he, hve⟩
    have hfMem := (incidentEdges_mem_iff g v f).mpr ⟨hf, hvf⟩
    have forbid : ∀ x y, x ∈ incidentEdges g v → y ∈ incidentEdges g v → x < y →
        a (halfColourVar k x s) = false ∨ a (halfColourVar k y s) = false := by
      intro x y hx hy hxy
      have hcMem := (mem_sameHalfClauses_iff g k _).mpr
        ⟨v, mem_incidentVertices_of_incident hv he hve, x, hx, y, hy,
          hxy, s, mem_halfColours s, rfl⟩
      exact (negative_pair_clause_eval_iff a _ _).mp (hall' _ hcMem)
    have hfalse : a (halfColourVar k e s) = false ∨ a (halfColourVar k f s) = false := by
      by_cases hlt : e < f
      · exact forbid e f heMem hfMem hlt
      · exact (forbid f e hfMem heMem (by omega)).symm
    rcases hfalse with hneg | hneg
    · simp_all
    · exact hneg
  · intro hlocal
    apply List.all_eq_true.mpr
    intro c hc
    rcases (mem_sameHalfClauses_iff g k c).mp hc with
      ⟨v, hv, e, heMem, f, hfMem, hlt, s, hs, rfl⟩
    have ⟨he, hve⟩ := (incidentEdges_mem_iff g v e).mp heMem
    have ⟨hf, hvf⟩ := (incidentEdges_mem_iff g v f).mp hfMem
    apply (negative_pair_clause_eval_iff a _ _).mpr
    by_cases heTrue : a (halfColourVar k e s) = false
    · exact Or.inl heTrue
    · right
      have heTrue' : a (halfColourVar k e s) = true := by
        cases h : a (halfColourVar k e s) <;> simp_all
      exact hlocal v (incidentVertex_lt hv) e f he hf hve hvf (Nat.ne_of_lt hlt) s heTrue'

private theorem negative_map_clause_eval_iff {α : Type} (a : Nat → Bool) (x : Nat)
    (ys : List α) (var : α → Nat) :
    (clause (negative x :: ys.map (fun y => positive (var y)))).eval a = true ↔
      a x = false ∨ ∃ y, y ∈ ys ∧ a (var y) = true := by
  rw [clause_eval_iff]
  constructor
  · rintro ⟨lit, hlit, hval⟩
    rcases List.mem_cons.mp hlit with hhead | htail
    · have hhead' : lit = (x, false) := by simpa [negative] using hhead
      subst lit
      exact Or.inl (by simpa [negative] using hval)
    · rcases List.mem_map.mp htail with ⟨y, hy, hmap⟩
      have hmap' : (var y, true) = lit := by simpa [positive] using hmap
      subst lit
      exact Or.inr ⟨y, hy, by simpa [positive] using hval⟩
  · rintro (hneg | ⟨y, hy, hpos⟩)
    · exact ⟨(x, false), by simp [negative], hneg⟩
    · refine ⟨(var y, true), ?_, hpos⟩
      simp only [List.mem_cons]
      exact Or.inr (List.mem_map.mpr ⟨y, hy, rfl⟩)

private theorem mem_oppositePartnerClauses_iff (g : EdgeList) (k : Nat)
    (c : CNF.Clause Nat) :
    c ∈ oppositePartnerClauses g k ↔
      ∃ v, v ∈ incidentVertices g ∧ ∃ e, e ∈ incidentEdges g v ∧
        ∃ s, s ∈ halfColours k ∧ c = clause
          (negative (halfColourVar k e s) ::
            (incidentEdges g v |>.filter (· != e)).map
              (fun f => positive (halfColourVar k f (s.1, not s.2)))) := by
  unfold oppositePartnerClauses
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨v, hv, e, he, s, hs, hEq⟩
    exact ⟨v, hv, e, he, s, hs, hEq.symm⟩
  · rintro ⟨v, hv, e, he, s, hs, hEq⟩
    exact ⟨v, hv, e, he, s, hs, hEq.symm⟩

private theorem oppositePartner_eval_iff (g : EdgeList) (k : Nat) (a : Nat → Bool) :
    (oppositePartnerClauses g k).all (fun c => c.eval a) = true ↔
      (∀ v, v < g.order → ∀ e, e < g.edges.size → incident g v e = true →
        ∀ s : HalfColour k, a (halfColourVar k e s) = true →
          ∃ f, f < g.edges.size ∧ f ≠ e ∧ incident g v f = true ∧
            a (halfColourVar k f (s.1, not s.2)) = true) := by
  constructor
  · intro hall v hv e he hve s hselected
    have hall' := List.all_eq_true.mp hall
    have heMem := (incidentEdges_mem_iff g v e).mpr ⟨he, hve⟩
    let partnerClause := clause
      (negative (halfColourVar k e s) ::
        (incidentEdges g v |>.filter (· != e)).map
          (fun f => positive (halfColourVar k f (s.1, not s.2))))
    have hcmem : partnerClause ∈ oppositePartnerClauses g k :=
      (mem_oppositePartnerClauses_iff g k partnerClause).mpr
      ⟨v, mem_incidentVertices_of_incident hv he hve, e, heMem, s, mem_halfColours s, rfl⟩
    have hcl : partnerClause.eval a = true := hall' partnerClause hcmem
    have hchoices := (negative_map_clause_eval_iff a (halfColourVar k e s)
      (incidentEdges g v |>.filter (· != e))
      (fun f => halfColourVar k f (s.1, not s.2))).mp hcl
    rcases hchoices with hnegative | ⟨f, hfMem, hpartner⟩
    · simp_all
    · have ⟨hf, hvef⟩ := (incidentEdges_mem_iff g v f).mp (List.mem_filter.mp hfMem).1
      have hne : f ≠ e := by simpa using (List.mem_filter.mp hfMem).2
      exact ⟨f, hf, hne, hvef, hpartner⟩
  · intro hlocal
    apply List.all_eq_true.mpr
    intro c hc
    rcases (mem_oppositePartnerClauses_iff g k c).mp hc with
      ⟨v, hv, e, heMem, s, hs, rfl⟩
    have ⟨he, hve⟩ := (incidentEdges_mem_iff g v e).mp heMem
    apply (negative_map_clause_eval_iff a (halfColourVar k e s)
      (incidentEdges g v |>.filter (· != e))
      (fun f => halfColourVar k f (s.1, not s.2))).mpr
    by_cases hselected : a (halfColourVar k e s) = false
    · exact Or.inl hselected
    · right
      have hselected' : a (halfColourVar k e s) = true := by
        cases h : a (halfColourVar k e s) <;> simp_all
      obtain ⟨f, hf, hne, hvf, hpartner⟩ := hlocal v (incidentVertex_lt hv) e he hve s hselected'
      have hfMem := (incidentEdges_mem_iff g v f).mpr ⟨hf, hvf⟩
      have hfiltered : f ∈ (incidentEdges g v).filter (· != e) := by
        simp only [List.mem_filter]
        exact ⟨hfMem, by simpa using hne⟩
      exact ⟨f, hfiltered, hpartner⟩

/-- The generated CNF evaluates to true exactly for assignments satisfying its four
edge-selection, uniqueness, parity-exclusion, and partner conditions. -/
theorem encode_eval_iff (g : EdgeList) (k : Nat) (a : Nat → Bool) :
    (encode g k).eval a = true ↔ EncodingSemantics g k a := by
  change ((encodeClauses g k).toArray.all (fun c => c.eval a)) = true ↔ _
  rw [List.all_toArray, encodeClauses]
  simp only [List.all_append, Bool.and_eq_true, and_assoc]
  change
    (((List.range g.edges.size).flatMap (exactlyOneClauses k)).all (fun c => c.eval a) = true ∧
      (sameHalfClauses g k).all (fun c => c.eval a) = true ∧
      (oppositePartnerClauses g k).all (fun c => c.eval a) = true) ↔
      EncodingSemantics g k a
  rw [exactlyOne_family_eval_iff, sameHalf_eval_iff, oppositePartner_eval_iff]
  unfold EncodingSemantics
  constructor
  · rintro ⟨⟨hA, hB⟩, hC, hD⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e
      exact hA e.val e.isLt
    · intro e s t hs ht
      exact hB e.val e.isLt s t hs ht
    · intro v e f hve hvf hne s hs
      exact hC v.val v.isLt e.val f.val e.isLt f.isLt hve hvf
        (by
          intro hEq
          apply hne
          exact Fin.ext hEq) s hs
    · intro v e hve s hs
      obtain ⟨f, hf, hne, hvf, hpartner⟩ := hD v.val v.isLt e.val e.isLt hve s hs
      refine ⟨⟨f, hf⟩, ?_, hvf, hpartner⟩
      intro hEq
      apply hne
      exact congrArg Fin.val hEq
  · rintro ⟨hA, hB, hC, hD⟩
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro e he
        exact hA ⟨e, he⟩
      · intro e he s t hs ht
        exact hB ⟨e, he⟩ s t hs ht
    · intro v hv e f he hf hve hvf hne s hs
      have hneFin : (⟨e, he⟩ : Fin g.edges.size) ≠ ⟨f, hf⟩ := by
        intro hEq
        apply hne
        exact congrArg Fin.val hEq
      exact hC ⟨v, hv⟩ ⟨e, he⟩ ⟨f, hf⟩ hve hvf hneFin s hs
    · intro v hv e he hve s hs
      obtain ⟨f, hne, hvf, hpartner⟩ := hD ⟨v, hv⟩ ⟨e, he⟩ hve s hs
      refine ⟨f.val, f.isLt, ?_, hvf, hpartner⟩
      intro hEq
      apply hne
      exact Fin.ext hEq

end ECDPackage
