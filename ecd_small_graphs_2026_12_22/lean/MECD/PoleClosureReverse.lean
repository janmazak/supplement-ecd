module

public import MECD.PoleClosure
public import MECD.PolePartition

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# The length of a block at the unique outside vertex

If a simple cycle has a block relative to the complement of its base vertex, the
prefix and suffix of the block are empty. The cycle therefore consists of the
two boundary edges and the run.
-/

namespace Graph

universe u v

/-- For a cycle based at the unique vertex outside the pole, a block occupies the
whole cycle apart from its two boundary edges. -/
theorem block_length_at_only_outside {α : Type u} {β : Type v} {H : Graph α β}
    (C : Graph.Walk.Cycle (G := H)) {t u : α} {R : H.Walk t u} {c₁ c₂ : β}
    (hB : IsBlock H (V(H) \ {C.base}) C.walk R c₁ c₂) :
    C.walk.length = R.length + 2 := by
  obtain ⟨a, z, h₁, h₂, p, q, hwalk, ha, hz, -, -, -, -⟩ := hB
  have haV : a ∈ V(H) := h₁.left_mem
  have hzV : z ∈ V(H) := h₂.right_mem
  have haeq : a = C.base := by
    by_contra hne
    exact ha ⟨haV, hne⟩
  have hzeq : z = C.base := by
    by_contra hne
    exact hz ⟨hzV, hne⟩
  subst a
  subst z
  have htails : C.walk.tails = p.tails ++ C.base :: (R.tails ++ u :: q.tails) := by
    rw [hwalk]
    simp only [Graph.Walk.tails_append_split, Graph.Walk.tails]
  have hnd : (p.tails ++ C.base :: (R.tails ++ u :: q.tails)).Nodup := by
    rw [← htails]
    exact C.simple
  have hp : p = Graph.Walk.nil C.base := by
    cases p with
    | nil => rfl
    | @cons x y z e h r =>
      simp only [Graph.Walk.tails] at hnd
      have hdisj := (List.nodup_append.mp hnd).2.2
      exact False.elim
        (hdisj C.base (by simp) C.base (by simp) rfl)
  have hnd' : (C.base :: (R.tails ++ u :: q.tails)).Nodup := by
    have ht := C.simple
    rw [htails, hp] at ht
    simp only [Graph.Walk.tails, List.nil_append] at ht
    exact ht
  have hq : q = Graph.Walk.nil C.base := by
    cases q with
    | nil => rfl
    | @cons x y z e h r =>
      have hnot := (List.nodup_cons.mp hnd').1
      exact False.elim (hnot (by simp [Graph.Walk.tails]))
  rw [hwalk, hp, hq]
  simp [Graph.Walk.append]

end Graph

namespace MECD

open Graph

universe u v

/-- An even-cycle decomposition rules out odd passage at a degree-four vertex. -/
theorem ecd_not_hasOddPassage {α : Type u} {β : Type v} (H : Graph α β) [H.Loopless]
    {w : α} (hw : w ∈ V(H)) (hdeg : H.degree w = 4) (hEfinite : (E(H)).Finite)
    (term : Fin 4 → α) (hinj : Function.Injective term)
    (hadj : ∀ i, H.Adj w (term i)) (D : Graph.EvenCycleDecomposition H) :
    ¬ HasOddPassage (H.induce (V(H) \ {w})) {v | H.Adj w v} := by
  classical
  let P : Set α := V(H) \ {w}
  let Q : Graph α β := H.induce P
  obtain ⟨star, hstarinj, hstarlink, hstarall⟩ :=
    MECD.fourStarEdges H hw hdeg hEfinite term hinj hadj
  have hwout : w ∉ P := by simp [P]
  have houtside : ∀ x, x ∈ V(H) → x ∉ P → x = w := by
    intro x hx hxP
    by_contra hxw
    exact hxP ⟨hx, hxw⟩
  have hAdjRange : ∀ v, H.Adj w v ↔ v ∈ Set.range term := by
    intro v
    constructor
    · intro hv
      obtain ⟨e, hlink⟩ := hv
      have hinc : H.Inc e w := ⟨v, hlink⟩
      obtain ⟨i, hi⟩ := (hstarall e).mp hinc
      subst e
      rcases Graph.ends_of_isLink (hstarlink i) hlink with ⟨-, hvt⟩ | ⟨hwv, htw⟩
      · exact ⟨i, hvt⟩
      · have hloop : H.IsLink (star i) w w := by simpa [htw] using hstarlink i
        exact (Graph.not_isLoopAt H (star i) w hloop).elim
    · rintro ⟨i, rfl⟩
      exact hadj i
  have hcross : Graph.CrossOut H P := by
    intro e x y hlink hx hnot hy
    exact hnot (Graph.PoleRuns.inside_of_link hlink hx hy)
  have htermInj : Graph.TermInj H P := by
    intro x hx e e' he he' hnot hnot'
    obtain ⟨y, hlink⟩ := he
    have hyout : y ∉ P := hcross e x y hlink hx hnot
    have hyw : y = w := houtside y hlink.right_mem hyout
    subst y
    have hew : H.Inc e w := ⟨x, hlink.symm⟩
    obtain ⟨i, rfl⟩ := (hstarall e).mp hew
    obtain ⟨y', hlink'⟩ := he'
    have hyout' : y' ∉ P := hcross e' x y' hlink' hx hnot'
    have hy'w : y' = w := houtside y' hlink'.right_mem hyout'
    subst y'
    have he'w : H.Inc e' w := ⟨x, hlink'.symm⟩
    obtain ⟨j, rfl⟩ := (hstarall e').mp he'w
    have hti : term i = x := by
      rcases Graph.ends_of_isLink (hstarlink i) hlink.symm with ⟨-, h⟩ | ⟨hwx, -⟩
      · exact h
      · exact (hwout (hwx ▸ hx)).elim
    have htj : term j = x := by
      rcases Graph.ends_of_isLink (hstarlink j) hlink'.symm with ⟨-, h⟩ | ⟨hwx, -⟩
      · exact h
      · exact (hwout (hwx ▸ hx)).elim
    have hij : i = j := hinj (hti.trans htj.symm)
    subst j
    rfl
  have hTerminal : ∀ x, Graph.IsTerminal H P x ↔ H.Adj w x := by
    intro x
    constructor
    · rintro ⟨hx, e, hinc, hnot⟩
      obtain ⟨y, hlink⟩ := hinc
      have hyout : y ∉ P := hcross e x y hlink hx hnot
      have hyw : y = w := houtside y hlink.right_mem hyout
      subst y
      exact ⟨e, hlink.symm⟩
    · intro hadj'
      obtain ⟨e, hlink⟩ := hadj'
      have hxV : x ∈ V(H) := hlink.right_mem
      have hxne : x ≠ w := by
        intro hxw
        subst x
        exact (Graph.not_isLoopAt H e w hlink).elim
      have hxP : x ∈ P := ⟨hxV, hxne⟩
      refine ⟨hxP, e, ⟨w, hlink.symm⟩, ?_⟩
      intro hinside
      exact hwout (hinside w x hlink).1
  have hT : ∀ x, Graph.IsTerminal H P x ↔
      x = term 0 ∨ x = term 1 ∨ x = term 2 ∨ x = term 3 := by
    intro x
    rw [hTerminal x, hAdjRange x]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (h | h | h | h)
      · exact ⟨0, h.symm⟩
      · exact ⟨1, h.symm⟩
      · exact ⟨2, h.symm⟩
      · exact ⟨3, h.symm⟩
  have hdist : ∀ i j : Fin 4, i ≠ j → term i ≠ term j := by
    intro i j hij heq
    exact hij (hinj heq)
  have h01 := hdist 0 1 (by decide)
  have h02 := hdist 0 2 (by decide)
  have h03 := hdist 0 3 (by decide)
  have h12 := hdist 1 2 (by decide)
  have h13 := hdist 1 3 (by decide)
  have h23 := hdist 2 3 (by decide)
  obtain ⟨x, y, z, t, R, R₁, hxy, hxz, hxt, hyz, hyt, hzt, hiff,
      hRnodup, hRP, hRI, hR₁nodup, hR₁P, hR₁I, hdisj, hpure, hcov, hblocks⟩ :=
    Graph.pole_cover (D := D) hcross htermInj h01 h02 h03 h12 h13 h23 hT
  have hRunEven : ∀ {a b c d : α} (S : H.Walk a b) (Other : H.Walk c d)
      (hab : a ≠ b)
      (hSinside : ∀ e ∈ S.edges, Graph.InsideEdge H P e)
      (hSother : ∀ e ∈ S.edges, e ∉ Other.edges)
      (hSavoid : ∀ k : Fin D.count,
        (∀ e ∈ (D.cycles k).walk.edges, Graph.InsideEdge H P e) →
          ∀ e ∈ S.edges, e ∉ (D.cycles k).walk.edges)
      (hSblocks : ∀ (k : Fin D.count) (a' b' : α) (S' : H.Walk a' b')
        (c₁' c₂' : β), Graph.IsBlock H P (Graph.outWalk P D k).walk S' c₁' c₂' →
          S'.edges = S.edges ∨ S'.edges = Other.edges), Even S.length := by
    intro a b c d S Other hab hSinside hSother hSavoid hSblocks
    have hSne : S.edges ≠ [] := by
      intro hnil
      have hlen : S.length = 0 := by simp [Graph.Walk.length_eq_edges_length, hnil]
      cases S with
      | nil => exact hab rfl
      | cons => simp [Graph.Walk.length] at hlen
    have hSome : ∃ e, e ∈ S.edges := by
      cases he : S.edges with
      | nil => exact (hSne he).elim
      | cons e es => exact ⟨e, by simp⟩
    obtain ⟨f, hfS⟩ := hSome
    have hfE : f ∈ E(H) := Graph.PolePartition.edge_mem_of_walk S hfS
    obtain ⟨k, hfk⟩ := (D.covers f).mp hfE
    have hCrossCycle : ∃ e ∈ (D.cycles k).walk.edges, ¬ Graph.InsideEdge H P e := by
      by_contra hno
      have hAll : ∀ e ∈ (D.cycles k).walk.edges, Graph.InsideEdge H P e := by
        intro e he
        by_contra hn
        exact hno ⟨e, he, hn⟩
      have hAvoid := hSavoid k hAll f hfS
      exact hAvoid hfk
    let C := Graph.outWalk P D k
    have hCout : C.base ∉ P := Graph.outWalk_base_out hCrossCycle
    have hCbaseV : C.base ∈ V(H) :=
      C.walk.tails_subset_vertexSet C.base C.base_mem_tails
    have hCbase : C.base = w := houtside C.base hCbaseV hCout
    have hPbase : P = V(H) \ {C.base} := by rw [hCbase]
    have hfC : f ∈ C.walk.edges := (Graph.mem_outWalk_edges_iff f).mpr hfk
    obtain ⟨a', b', S', c₁', c₂', hB', hfS'⟩ :=
      Graph.PoleRuns.exists_block_of_inside hcross hCout C.walk hfC (hSinside f hfS)
    have hSEq : S'.edges = S.edges := by
      rcases hSblocks k a' b' S' c₁' c₂' hB' with h | h
      · exact h
      · have hfOther : f ∈ Other.edges := by rw [← h]; exact hfS'
        exact False.elim (hSother f hfS hfOther)
    have hB'' : Graph.IsBlock H (V(H) \ {C.base}) C.walk S' c₁' c₂' := by
      rw [← hPbase]
      exact hB'
    have hlenBlock := Graph.block_length_at_only_outside C hB''
    have hlenCycle : C.walk.length = (D.cycles k).walk.length := by
      rw [Graph.Walk.length_eq_edges_length, Graph.Walk.length_eq_edges_length]
      exact (Graph.outWalk_edges_perm (P := P) (D := D) (k := k)).length_eq
    have hCeven : Even C.walk.length := by rw [hlenCycle]; exact D.even k
    rw [hlenBlock] at hCeven
    have hSlen : S.length = S'.length := by
      rw [Graph.Walk.length_eq_edges_length, Graph.Walk.length_eq_edges_length, hSEq]
    rw [Nat.even_iff] at hCeven ⊢
    omega
  have hAvoidR : ∀ k : Fin D.count,
      (∀ e ∈ (D.cycles k).walk.edges, Graph.InsideEdge H P e) →
        ∀ e ∈ R.edges, e ∉ (D.cycles k).walk.edges := by
    intro k hk e he
    exact hpure k hk e (List.mem_append_left _ he)
  have hAvoidR₁ : ∀ k : Fin D.count,
      (∀ e ∈ (D.cycles k).walk.edges, Graph.InsideEdge H P e) →
        ∀ e ∈ R₁.edges, e ∉ (D.cycles k).walk.edges := by
    intro k hk e he
    exact hpure k hk e (List.mem_append_right _ he)
  have hblocksR₁ : ∀ (k : Fin D.count) (a' b' : α) (S' : H.Walk a' b')
      (c₁' c₂' : β), Graph.IsBlock H P (Graph.outWalk P D k).walk S' c₁' c₂' →
        S'.edges = R₁.edges ∨ S'.edges = R.edges := by
    intro k a' b' S' c₁' c₂' hB'
    rcases hblocks k a' b' S' c₁' c₂' hB' with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hReven : Even R.length := hRunEven R R₁ hxy hRI
    (fun e he => hdisj e he) hAvoidR hblocks
  have hR₁disj : ∀ e ∈ R₁.edges, e ∉ R.edges := by
    intro e he he'
    exact hdisj e he' he
  have hR₁even : Even R₁.length := hRunEven R₁ R hzt hR₁I hR₁disj hAvoidR₁ hblocksR₁
  have hRpath : R.IsPath := by
    change R.vertices.Nodup
    exact hRnodup
  have hR₁path : R₁.IsPath := by
    change R₁.vertices.Nodup
    exact hR₁nodup
  let Rq : Q.Walk x y := MECD.hostWalkToInduce R hRP
  let R₁q : Q.Walk z t := MECD.hostWalkToInduce R₁ hR₁P
  have hRqpath : Rq.IsPath := by
    change (MECD.hostWalkToInduce R hRP).IsPath
    exact MECD.hostWalkToInduce_isPath R hRP hRpath
  have hR₁qpath : R₁q.IsPath := by
    change (MECD.hostWalkToInduce R₁ hR₁P).IsPath
    exact MECD.hostWalkToInduce_isPath R₁ hR₁P hR₁path
  have hRqlen : Rq.length = R.length := by
    change (MECD.hostWalkToInduce R hRP).length = R.length
    exact MECD.hostWalkToInduce_length R hRP
  have hR₁qlen : R₁q.length = R₁.length := by
    change (MECD.hostWalkToInduce R₁ hR₁P).length = R₁.length
    exact MECD.hostWalkToInduce_length R₁ hR₁P
  have hRqedges : Rq.edges = R.edges := by
    change (MECD.hostWalkToInduce R hRP).edges = R.edges
    exact MECD.hostWalkToInduce_edges R hRP
  have hR₁qedges : R₁q.edges = R₁.edges := by
    change (MECD.hostWalkToInduce R₁ hR₁P).edges = R₁.edges
    exact MECD.hostWalkToInduce_edges R₁ hR₁P
  have hCycleEdgesNe : ∀ k : Fin D.count, (D.cycles k).walk.edges ≠ [] := by
    intro k hnil
    have hpos := (D.cycles k).nonempty
    rw [Graph.Walk.length_eq_edges_length, hnil] at hpos
    simp at hpos
  let S := {k : Fin D.count //
    ∀ e ∈ (D.cycles k).walk.edges, Graph.InsideEdge H P e}
  have hCycleVertices (k : S) :
      ∀ v ∈ (D.cycles k.1).walk.vertices, v ∈ P := by
    exact Graph.PolePartition.vertices_mem_of_inside (D.cycles k.1).walk
      k.2 (hCycleEdgesNe k.1)
  let Ck : S → Graph.Walk.Cycle (G := Q) := fun k =>
    MECD.hostCycleToInduce (D.cycles k.1) (hCycleVertices k)
  have hCkedgesList (k : S) :
      (Ck k).walk.edges = (D.cycles k.1).walk.edges := by
    change (MECD.hostWalkToInduce (D.cycles k.1).walk (hCycleVertices k)).edges = _
    exact MECD.hostWalkToInduce_edges (D.cycles k.1).walk (hCycleVertices k)
  have hCkedges (k : S) (e : β) :
      e ∈ (Ck k).walk.edges ↔ e ∈ (D.cycles k.1).walk.edges := by
    rw [hCkedgesList]
  have hCklen (k : S) : (Ck k).walk.length = (D.cycles k.1).walk.length := by
    change (MECD.hostWalkToInduce (D.cycles k.1).walk (hCycleVertices k)).length = _
    exact MECD.hostWalkToInduce_length (D.cycles k.1).walk (hCycleVertices k)
  let enum : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let Pt : TwoPathEvenCyclePartition Q x y z t := {
    path₁ := Rq
    path₁_isPath := hRqpath
    path₂ := R₁q
    path₂_isPath := hR₁qpath
    terminals_distinct := ⟨hxy, hxz, hxt, hyz, hyt, hzt⟩
    cycleCount := Fintype.card S
    cycle := fun i => Ck (enum i)
    cycles_even := fun i => by
      rw [hCklen]
      exact D.even (enum i).1
    paths_edge_disjoint := by
      intro e h1 h2
      rw [hRqedges] at h1
      rw [hR₁qedges] at h2
      exact hdisj e h1 h2
    path₁_cycle_edge_disjoint := by
      intro i e h1 h2
      rw [hRqedges] at h1
      have h2' := (hCkedges (enum i) e).mp h2
      exact hpure (enum i).1 (enum i).2 e (List.mem_append_left _ h1) h2'
    path₂_cycle_edge_disjoint := by
      intro i e h1 h2
      rw [hR₁qedges] at h1
      have h2' := (hCkedges (enum i) e).mp h2
      exact hpure (enum i).1 (enum i).2 e (List.mem_append_right _ h1) h2'
    cycles_edge_disjoint := by
      intro i j e hij h1 h2
      have hi := (hCkedges (enum i) e).mp h1
      have hj := (hCkedges (enum j) e).mp h2
      have hk : (enum i).1 = (enum j).1 := D.unique hi hj
      have heq : enum i = enum j := Subtype.ext hk
      exact hij (enum.injective heq)
    edge_partition := by
      intro e
      constructor
      · intro he
        obtain ⟨a, b, hab⟩ := (Q.edge_mem_iff_exists_isLink e).mp he
        obtain ⟨hlink, haP, hbP⟩ := (Graph.induce_isLink H P e a b).mp hab
        have hinside : Graph.InsideEdge H P e :=
          Graph.PoleRuns.inside_of_link hlink haP hbP
        obtain ⟨k, hke⟩ := (D.covers e).mp hlink.edge_mem
        rcases hcov e hinside ⟨k, hke⟩ with hRedge | hR₁edge | ⟨k', hk'pure, hk'e⟩
        · left
          rw [hRqedges]
          exact hRedge
        · right; left
          rw [hR₁qedges]
          exact hR₁edge
        · right; right
          let sk : S := ⟨k', hk'pure⟩
          refine ⟨enum.symm sk, ?_⟩
          have heval : (enum (enum.symm sk)).1 = k' := by
            have h := Equiv.apply_symm_apply enum sk
            exact congrArg Subtype.val h
          have hk'e' : e ∈ (D.cycles (enum (enum.symm sk)).1).walk.edges := by
            rw [heval]
            exact hk'e
          exact (hCkedges (enum (enum.symm sk)) e).mpr hk'e'
      · rintro (he | he | ⟨i, he⟩)
        · exact Graph.PolePartition.edge_mem_of_walk Rq he
        · exact Graph.PolePartition.edge_mem_of_walk R₁q he
        · exact Graph.PolePartition.edge_mem_of_walk (Ck (enum i)).walk he
  }
  have hxadj : H.Adj w x := (hTerminal x).mp ((hiff x).mpr (Or.inl rfl))
  have hyadj : H.Adj w y := (hTerminal y).mp ((hiff y).mpr (Or.inr (Or.inl rfl)))
  have hzadJ : H.Adj w z :=
    (hTerminal z).mp ((hiff z).mpr (Or.inr (Or.inr (Or.inl rfl))))
  have htadj : H.Adj w t :=
    (hTerminal t).mp ((hiff t).mpr (Or.inr (Or.inr (Or.inr rfl))))
  intro hHOP
  have hodd := hHOP x y z t hxadj hyadj hzadJ htadj hxy hxz hxt hyz hyt hzt Pt
  have hRqeven : Even Rq.length := by rw [hRqlen]; exact hReven
  exact (Nat.not_even_iff_odd.mpr hodd.1) hRqeven

/-- For a finite loopless 4-regular graph and a vertex with four distinct neighbours, odd passage
after deleting that vertex is equivalent to the absence of an even-cycle decomposition. -/
theorem hasOddPassage_iff_noECD {α : Type u} {β : Type v} {H : Graph α β}
    [H.Loopless] (hVfinite : V(H).Finite) (hEfinite : (E(H)).Finite)
    (hreg : ∀ x ∈ V(H), H.degree x = 4) {w : α} (hw : w ∈ V(H))
    (hNcard : ({v | H.Adj w v} : Set α).ncard = 4) :
    HasOddPassage (H.induce (V(H) \ {w})) {v | H.Adj w v} ↔
      ¬ Nonempty (Graph.EvenCycleDecomposition H) := by
  classical
  let N : Set α := {v | H.Adj w v}
  have hNsubset : N ⊆ V(H) := by
    intro v hv
    obtain ⟨e, hlink⟩ := hv
    exact hlink.right_mem
  have hNfinite : N.Finite := hVfinite.subset hNsubset
  let : Fintype {v // v ∈ N} := hNfinite.fintype
  have hcard : Fintype.card {v // v ∈ N} = 4 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hNcard
  let e : {v // v ∈ N} ≃ Fin 4 := Fintype.equivOfCardEq (by
    rw [hcard, Fintype.card_fin])
  let term : Fin 4 → α := fun i => (e.symm i).val
  have hinj : Function.Injective term := by
    intro i j hij
    exact e.symm.injective (Subtype.ext hij)
  have hneighbors : ∀ v, H.Adj w v ↔ v ∈ Set.range term := by
    intro v
    constructor
    · intro hv
      have hvN : v ∈ N := by simpa [N] using hv
      refine ⟨e ⟨v, hvN⟩, ?_⟩
      change (e.symm (e ⟨v, hvN⟩)).val = v
      simp
    · rintro ⟨i, rfl⟩
      change (e.symm i).val ∈ N
      exact (e.symm i).property
  have hadj (i : Fin 4) : H.Adj w (term i) :=
    (hneighbors (term i)).2 ⟨i, rfl⟩
  constructor
  · intro hHOP hECD
    rcases hECD with ⟨D⟩
    exact (ecd_not_hasOddPassage H hw (hreg w hw) hEfinite term hinj hadj D) hHOP
  · intro hnoECD
    by_contra hnotHOP
    have hECD := not_hasOddPassage_implies_ecd hVfinite hEfinite hreg hw hinj
      hneighbors hnotHOP
    exact hnoECD hECD

end MECD
