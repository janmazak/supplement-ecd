module

public import MECD.CubicLineTrails
public import MECD.CubicLineTransfer
public import MECD.CycleConflictCounting
public import MECD.CycleProperties
public import Cubic.Multigraph.CycleEdgeSets

@[expose] public section

/-! Realizing the trails of Lemma 21 as elementary cycles in the line multigraph.
The triangle edges have the same indices as in `triEdge`. They retain their vertex
of origin, so that the argument also applies when two factor edges are parallel. -/

namespace MECD.CubicLine

open Graph
open scoped Classical

variable {α β : Type*} {G : Graph α β} {M : Set β} {R : Rot V(G)} {a m : V(G) → β}

/-- The actual line-graph edges selected in the triangle at each original vertex. -/
def selectedTriangles (R : Rot V(G)) (a m : V(G) → β) (p : V(G) → Fin 3 → ℕ) :
    Set (Sym2 β × α) := {q | ∃ v i, p v i = 1 ∧ triEdge R a m v i = q}

private theorem selected_finite [Finite V(G)] (p : V(G) → Fin 3 → ℕ) :
    (selectedTriangles R a m p).Finite := by
  apply (Set.finite_range (fun z : V(G) × Fin 3 => triEdge R a m z.1 z.2)).subset
  rintro _ ⟨v, i, -, rfl⟩
  exact ⟨(v, i), rfl⟩

private theorem selected_mem (hR : Represents G M R a m) (p : V(G) → Fin 3 → ℕ)
    (v : V(G)) (i : Fin 3) :
    triEdge R a m v i ∈ selectedTriangles R a m p ↔ p v i = 1 := by
  constructor
  · rintro ⟨w, j, h, hq⟩
    obtain ⟨rfl, rfl⟩ := triEdge_inj hR hq
    exact h
  · exact fun h => ⟨v, i, h, rfl⟩

private theorem selected_subset (hR : Represents G M R a m) (p : V(G) → Fin 3 → ℕ) :
    selectedTriangles R a m p ⊆ E(lineMultigraph G) := by
  rintro _ ⟨v, i, -, rfl⟩
  rcases fin3_cases i with rfl | rfl | rfl
  · exact ((inc_tri0 hR v _).mpr (Or.inr rfl)).edge_mem
  · exact ((inc_tri1 hR v _).mpr (Or.inr rfl)).edge_mem
  · exact ((inc_tri2 hR v _).mpr (Or.inr rfl)).edge_mem

private theorem count_four (S : Set (Sym2 β × α)) {e : β} (q : Fin 4 → Sym2 β × α)
    (hi : Function.Injective q) (hcov : ∀ f, (lineMultigraph G).Inc f e → ∃ j, q j = f)
    (hinc : ∀ j, (lineMultigraph G).Inc (q j) e) (b : Fin 4 → ℕ)
    (hb : ∀ j, b j ≤ 1) (hq : ∀ j, q j ∈ S ↔ b j = 1) :
    (lineMultigraph G).selectedDegree S e = b 0 + b 1 + (b 2 + b 3) := by
  let f : Fin 4 ≃ {x // (lineMultigraph G).Inc x e} :=
    Equiv.ofBijective (fun i => ⟨q i, hinc i⟩)
      ⟨fun _ _ h => hi (congrArg Subtype.val h), fun x => by
        obtain ⟨i, hi⟩ := hcov _ x.2
        exact ⟨i, Subtype.ext hi⟩⟩
  rw [Graph.selectedDegree_eq_card_incidenceSlots _ _ _ (fun x => Graph.not_isLoopAt _ x _) f,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  have h : (∑ j, if (f j).val ∈ S then 1 else 0 : ℕ) = ∑ j, b j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    change (if q j ∈ S then 1 else 0 : ℕ) = b j
    rw [hq]
    have := hb j
    split <;> omega
  rw [h]
  simp [Fin.sum_univ_succ, Nat.add_assoc]

private theorem selected_degrees (hM : G.IsPerfectMatching M) (hR : Represents G M R a m)
    (p : V(G) → Fin 3 → ℕ) (hp : ∀ v i, p v i ≤ 1) :
    let L := lineMultigraph G
    let T := selectedTriangles R a m p
    (∀ v, L.selectedDegree T (a v) = p v 0 + p v 2 + (p (R.σ v) 0 + p (R.σ v) 1)) ∧
    (∀ v, L.selectedDegree T (m v) = p v 1 + p v 2 + (p (R.p v) 1 + p (R.p v) 2)) := by
  constructor
  · intro v
    exact count_four _ (fourA R a m v) (fourA_injective hR v)
      (fourA_cover hM hR v) (inc_fourA hR v) ![p v 0, p v 2, p (R.σ v) 0, p (R.σ v) 1]
      (by intro j; fin_cases j <;> exact hp _ _)
      (by
        intro j
        fin_cases j
        exacts [selected_mem hR p v 0, selected_mem hR p v 2,
          selected_mem hR p (R.σ v) 0, selected_mem hR p (R.σ v) 1])
  · intro v
    exact count_four _ (fourM R a m v) (fourM_injective hR v)
      (fourM_cover hM hR v) (inc_fourM hM hR v) ![p v 1, p v 2, p (R.p v) 1, p (R.p v) 2]
      (by intro j; fin_cases j <;> exact hp _ _)
      (by
        intro j
        fin_cases j
        exacts [selected_mem hR p v 1, selected_mem hR p v 2,
          selected_mem hR p (R.p v) 1, selected_mem hR p (R.p v) 2])

/-- In every alternating arc colouring, each of red and blue has a decomposition
into pairwise vertex-disjoint elementary cycles of the line multigraph. -/
theorem tour_decomposition [Finite V(G)] (hM : G.IsPerfectMatching M)
    (hR : Represents G M R a m) {D : Finset V(G)} {c : V(G) → ZMod 2}
    (hc : R.TourCycles D c) (t : ZMod 2) :
    ∃ B : Graph.CycleDecomposition ((lineMultigraph G).restrict
        (selectedTriangles R a m (R.tourIncidence D c t))),
      ∀ i j, i ≠ j → Disjoint (B.cycles i).vertexSupport (B.cycles j).vertexSupport := by
  let p := R.tourIncidence D c t
  let T := selectedTriangles R a m p
  let H := (lineMultigraph G).restrict T
  have : H.Loopless := Graph.Loopless.anti Graph.restrict_le
  have hE : E(H).Finite := (selected_finite p).subset Set.inter_subset_right
  obtain ⟨ha, hm⟩ := selected_degrees hM hR p (by
    intro v i; unfold p Rot.tourIncidence; split_ifs <;> decide)
  have hd : ∀ x, H.degree x = 0 ∨ H.degree x = 2 := by
    intro x
    by_cases hx : x ∈ V(H)
    · unfold H
      rw [← Graph.selectedDegree_eq_degree_restrict]
      rcases edge_cases hM hR hx with ⟨v, rfl⟩ | ⟨v, rfl⟩
      · rw [ha, (hc t).1]
        split <;> simp
      · rw [hm]
        exact (hc t).2 v
    · exact Or.inl (Graph.degree_eq_zero_of_notMem hx)
  obtain ⟨B⟩ := Graph.exists_cycleDecomposition_of_even_degree hE (fun x _ => by
    rcases hd x with h | h <;> rw [h] <;> simp)
  refine ⟨B, fun i j hne => Set.disjoint_left.mpr ?_⟩
  intro x hi hj
  let I := Finset.univ.filter fun k => x ∈ (B.cycles k).vertexSupport
  have htwo : 2 ≤ I.card :=
    Finset.one_lt_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
      j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, hne⟩
  have hh : H.degree x = 2 * I.card := degree_eq_two_mul_card_cycles B x
  have := hd x
  omega

/-- The selected edges of one piece. The direct transition and the first half of a
detour follow the incoming arc. The last half belongs to the outgoing arc. -/
noncomputable def Rot.pieceIncidence {V : Type*} (R : Rot V) (D S : Finset V)
    (v : V) (i : Fin 3) : ℕ :=
  if InTrail D v i ∧ (if i = 2 then v else R.σ.symm v) ∈ S then 1 else 0

/-- Each arc contributes its vertex of the line graph, and each mark inserts the
matching edge at that position. -/
def pieceVertices (a m : V(G) → β) (D S : Finset V(G)) : Set β :=
  a '' (S : Set V(G)) ∪ m '' ((S : Set V(G)) ∩ (D : Set V(G)))

private theorem matching_eq (hM : G.IsPerfectMatching M) (hR : Represents G M R a m)
    (v w : V(G)) : m w = m v ↔ w = v ∨ w = R.p v := by
  constructor
  · intro h
    exact inc_m_iff hR v w (h ▸ inc_m hR w)
  · rintro (rfl | rfl)
    · rfl
    · exact m_p hM hR v

private theorem piece_size [DecidableEq V(G)] (hM : G.IsPerfectMatching M)
    (hR : Represents G M R a m) {D S : Finset V(G)}
    (hno : ∀ v ∈ S, v ∈ D → R.p v ∈ D → R.p v ∉ S) :
    (pieceVertices a m D S).ncard = S.card + (S ∩ D).card := by
  have hd : Disjoint (a '' (S : Set V(G))) (m '' ((S : Set V(G)) ∩ (D : Set V(G)))) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨v, -, rfl⟩ ⟨w, -, he⟩
    exact a_ne_m hR v w he.symm
  have hi : Set.InjOn m ((S : Set V(G)) ∩ (D : Set V(G))) := by
    rintro v ⟨hv, hvD⟩ w ⟨hw, hwD⟩ he
    rcases (matching_eq hM hR w v).mp he with heq | rfl
    · exact heq
    · exact (hno w hw hwD hvD hv).elim
  unfold pieceVertices
  rw [Set.ncard_union_eq hd (S.finite_toSet.image a)
      ((S.finite_toSet.inter_of_left _).image m), hi.ncard_image,
    Set.ncard_image_of_injective _ hR.a_inj, ← Finset.coe_inter,
    Set.ncard_coe_finset, Set.ncard_coe_finset]

/-- At each matching edge, the continuations are either unchanged or interchanged.
An interchange requires marks at both ends. -/
private def FollowsMarks {V : Type*} (R : Rot V) (D : Finset V) (f : Equiv.Perm V) : Prop :=
  ∀ v, (f (R.σ.symm v) = v ∧ f (R.σ.symm (R.p v)) = R.p v) ∨
    (v ∈ D ∧ R.p v ∈ D ∧ f (R.σ.symm v) = R.p v ∧ f (R.σ.symm (R.p v)) = v)

private theorem piece_degree (hM : G.IsPerfectMatching M) (hR : Represents G M R a m)
    {D S : Finset V(G)} {f : Equiv.Perm V(G)} (hf : FollowsMarks R D f)
    (hs : f.IsCycleOn (S : Set V(G))) (hno : ∀ v ∈ S, v ∈ D → R.p v ∈ D → R.p v ∉ S)
    (x : β) :
    (lineMultigraph G).selectedDegree (selectedTriangles R a m (R.pieceIncidence D S)) x =
      if x ∈ pieceVertices a m D S then 2 else 0 := by
  let p := R.pieceIncidence D S
  obtain ⟨ha, hm⟩ := selected_degrees hM hR p (by
    intro v i; unfold p Rot.pieceIncidence; split_ifs <;> decide)
  have hinv (v : V(G)) : v ∈ S ↔ f v ∈ S :=
    ⟨fun h => hs.1.mapsTo h, fun h => by simpa using hs.1.perm_inv.mapsTo h⟩
  have hleft (v : V(G)) : p v 0 + p v 2 = if v ∈ S then 1 else 0 := by
    by_cases h : v ∈ D
    · simp [p, Rot.pieceIncidence, InTrail, h]
    · have he : f (R.σ.symm v) = v := ((hf v).resolve_right (fun hs => h hs.1)).1
      have hh := hinv (R.σ.symm v)
      rw [he] at hh
      simp [p, Rot.pieceIncidence, InTrail, h, hh]
  have hright (v : V(G)) : p v 0 + p v 1 = if R.σ.symm v ∈ S then 1 else 0 := by
    by_cases h : v ∈ D <;> simp [p, Rot.pieceIncidence, InTrail, h]
  have hpair (v : V(G)) : p v 1 + p (R.p v) 1 = p v 2 + p (R.p v) 2 := by
    have hv := hinv (R.σ.symm v)
    have hw := hinv (R.σ.symm (R.p v))
    rcases hf v with ⟨e, e'⟩ | ⟨h, h', e, e'⟩
    · rw [e] at hv
      rw [e'] at hw
      simp [p, Rot.pieceIncidence, InTrail, hv, hw]
    · rw [e] at hv
      rw [e'] at hw
      simp [p, Rot.pieceIncidence, InTrail, h, h', hv, hw, add_comm]
  by_cases hx : x ∈ E(G)
  · rcases edge_cases hM hR hx with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · have hv : a v ∈ pieceVertices a m D S ↔ v ∈ S := by
        constructor
        · rintro (⟨w, hw, he⟩ | ⟨w, -, he⟩)
          · exact hR.a_inj he ▸ hw
          · exact (a_ne_m hR v w he.symm).elim
        · exact fun h => Or.inl ⟨v, h, rfl⟩
      rw [ha, hleft, hright, Equiv.symm_apply_apply, hv]
      split <;> rfl
    · have hv : m v ∈ pieceVertices a m D S ↔ (v ∈ D ∧ v ∈ S) ∨ (R.p v ∈ D ∧ R.p v ∈ S) := by
        constructor
        · rintro (⟨w, -, he⟩ | ⟨w, ⟨hsw, hdw⟩, he⟩)
          · exact (a_ne_m hR w v he).elim
          rcases (matching_eq hM hR v w).mp he with rfl | rfl
          · exact Or.inl ⟨hdw, hsw⟩
          · exact Or.inr ⟨hdw, hsw⟩
        · rintro (⟨hd, hs'⟩ | ⟨hd, hs'⟩)
          · exact Or.inr ⟨v, ⟨hs', hd⟩, rfl⟩
          · exact Or.inr ⟨R.p v, ⟨hs', hd⟩, m_p hM hR v⟩
      rw [hm, hv, show p v 1 + p v 2 + (p (R.p v) 1 + p (R.p v) 2) =
          2 * (p v 2 + p (R.p v) 2) by have := hpair v; omega]
      have hdis : v ∈ D ∧ v ∈ S → ¬ (R.p v ∈ D ∧ R.p v ∈ S) :=
        fun h h' => hno v h.2 h.1 h'.1 h'.2
      by_cases h : v ∈ D ∧ v ∈ S
      · simp [p, Rot.pieceIncidence, InTrail, h, hdis h]
      · by_cases h' : R.p v ∈ D ∧ R.p v ∈ S <;> simp [p, Rot.pieceIncidence, InTrail, h, h']
  · have hn : x ∉ pieceVertices a m D S := by
      rintro (⟨w, -, rfl⟩ | ⟨w, -, rfl⟩)
      · exact hx (hR.a_link w).edge_mem
      · exact hx (hR.m_link w).edge_mem
    have : ((lineMultigraph G).restrict (selectedTriangles R a m p)).Loopless :=
      Graph.Loopless.anti Graph.restrict_le
    rw [Graph.selectedDegree_eq_degree_restrict, ite_eq_right hn]
    exact Graph.degree_eq_zero_of_notMem hx

private theorem piece_connected (hM : G.IsPerfectMatching M) (hR : Represents G M R a m)
    {D S : Finset V(G)} {f : Equiv.Perm V(G)} (hf : FollowsMarks R D f)
    (hs : f.IsCycleOn (S : Set V(G))) {x y : β}
    (hx : x ∈ pieceVertices a m D S) (hy : y ∈ pieceVertices a m D S) :
    Relation.ReflTransGen (fun u w => ∃ q ∈ selectedTriangles R a m (R.pieceIncidence D S),
      (lineMultigraph G).IsLink q u w) x y := by
  let T := selectedTriangles R a m (R.pieceIncidence D S)
  let rel (u w : β) := ∃ q ∈ T, (lineMultigraph G).IsLink q u w
  let reaches := Relation.ReflTransGen rel
  have lastEdge (w : V(G)) (hw : w ∈ S) (hd : w ∈ D) : rel (a w) (m w) :=
    ⟨triEdge R a m w 2, ⟨w, 2, by simp [Rot.pieceIncidence, InTrail, hw, hd], rfl⟩,
      lineMultigraph_isLink_iff.mpr ⟨rfl, a_ne_m hR w w, inc_a_self hR w, inc_m hR w⟩⟩
  have flip : ∀ {u v}, rel u v → rel v u := by
    rintro u v ⟨q, hq, hl⟩
    exact ⟨q, hq, hl.symm⟩
  have step (v : V(G)) (hv : v ∈ S) : reaches (a v) (a (f v)) := by
    let w := R.σ v
    have hw : R.σ.symm w = v := R.σ.symm_apply_apply v
    have hnext := hf w
    rw [hw] at hnext
    by_cases hd : w ∈ D
    · have hfirst : rel (a v) (m w) := by
        refine ⟨triEdge R a m w 1, ⟨w, 1, by simp [Rot.pieceIncidence, InTrail, hd, hw, hv], rfl⟩,
          lineMultigraph_isLink_iff.mpr ?_⟩
        rw [← hw]
        exact ⟨rfl, a_ne_m hR _ _, inc_a_pred hR w, inc_m hR w⟩
      have hlast : f v ∈ D ∧ m (f v) = m w := by
        rcases hnext with ⟨h, -⟩ | ⟨-, hd', h, -⟩
        · rw [h]; exact ⟨hd, rfl⟩
        · rw [h]; exact ⟨hd', m_p hM hR w⟩
      have hl := flip (lastEdge (f v) (hs.1.mapsTo hv) hlast.1)
      rw [hlast.2] at hl
      exact (Relation.ReflTransGen.single hfirst).tail hl
    · have he := (hnext.resolve_right (fun h => hd h.1)).1
      apply Relation.ReflTransGen.single
      refine ⟨triEdge R a m w 0, ⟨w, 0, by simp [Rot.pieceIncidence, InTrail, hd, hw, hv], rfl⟩,
        lineMultigraph_isLink_iff.mpr ?_⟩
      rw [he, ← hw]
      exact ⟨rfl, fun h => symm_ne_self R w (hR.a_inj h), inc_a_pred hR w, inc_a_self hR w⟩
  have near (z : β) (hz : z ∈ pieceVertices a m D S) :
      ∃ w ∈ S, reaches z (a w) ∧ reaches (a w) z := by
    rcases hz with ⟨w, hw, rfl⟩ | ⟨w, ⟨hw, hd⟩, rfl⟩
    · exact ⟨w, hw, .refl, .refl⟩
    · exact ⟨w, hw, .single (flip (lastEdge w hw hd)), .single (lastEdge w hw hd)⟩
  obtain ⟨v, hv, h₁, -⟩ := near x hx
  obtain ⟨w, hw, -, h₂⟩ := near y hy
  obtain ⟨n, -, hn⟩ := hs.exists_pow_eq hv hw
  have hreach : ∀ n : ℕ, reaches (a v) (a ((f ^ n) v)) := by
    intro i
    induction i with
    | zero => exact Relation.ReflTransGen.refl
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (step _ (hs.1.mapsTo.perm_pow i hv))
  exact h₁.trans ((hn ▸ hreach n : reaches (a v) (a w)).trans h₂)

/-- A single nonempty orbit gives an elementary cycle, with exactly the edge
and vertex sets obtained by inserting the detours. -/
private theorem realize_piece [Finite V(G)] [DecidableEq V(G)] (hM : G.IsPerfectMatching M)
    (hR : Represents G M R a m) {D S : Finset V(G)} {f : Equiv.Perm V(G)}
    (hf : FollowsMarks R D f) (hs : f.IsCycleOn (S : Set V(G)))
    (hno : ∀ v ∈ S, v ∈ D → R.p v ∈ D → R.p v ∉ S) (hne : S.Nonempty) :
    ∃ C : Graph.Walk.Cycle (G := lineMultigraph G),
      C.edgeSupport = selectedTriangles R a m (R.pieceIncidence D S) ∧
      C.vertexSupport = pieceVertices a m D S ∧ C.walk.length = S.card + (S ∩ D).card := by
  let T := selectedTriangles R a m (R.pieceIncidence D S)
  have hd := piece_degree hM hR hf hs hno
  have ht : T.Finite := selected_finite _
  have mem : ∀ z, (∃ q ∈ T, (lineMultigraph G).Inc q z) → z ∈ pieceVertices a m D S := by
    rintro z ⟨q, hq, hinc⟩
    have h := Graph.selectedDegree_succ_le Set.finite_empty ht (Set.empty_subset _)
      hq (Set.notMem_empty _) hinc
    by_contra hn
    rw [hd, ite_eq_right hn] at h
    omega
  have hcyc : (lineMultigraph G).IsCycleEdgeSet T := by
    refine ⟨?_, selected_subset hR _, ht, fun x => ?_,
      fun x y hx hy => piece_connected hM hR hf hs (mem x hx) (mem y hy)⟩
    · obtain ⟨v, hv⟩ := hne
      by_cases h : R.σ v ∈ D
      · exact ⟨_, R.σ v, 1, by simp [Rot.pieceIncidence, InTrail, h, hv], rfl⟩
      · exact ⟨_, R.σ v, 0, by simp [Rot.pieceIncidence, InTrail, h, hv], rfl⟩
    · rw [hd]
      split <;> simp
  obtain ⟨C, hC⟩ := Graph.exists_cycle_edgeSupport_eq hcyc
  have hV : C.vertexSupport = pieceVertices a m D S := by
    ext x
    have he := C.selectedDegree_edgeSupport x
    rw [hC, hd] at he
    split_ifs at he <;> simp_all only
  exact ⟨C, hC, hV, by rw [← cycle_vertexSupport_ncard, hV, piece_size hM hR hno]⟩

/-- The two colour classes partition the edges of the original trail. -/
theorem trail_piece_partition (hR : Represents G M R a m) (D O : Finset V(G))
    (κ : V(G) → ZMod 2) :
    let T := fun S => selectedTriangles R a m (R.pieceIncidence D S)
    let P := fun t => T (O.filter fun v => κ v = t)
    T O = ⋃ t, P t ∧ Pairwise (fun i j => Disjoint (P i) (P j)) := by
  dsimp only
  constructor
  · ext q
    constructor
    · rintro ⟨v, i, hi, rfl⟩
      refine Set.mem_iUnion.mpr ⟨κ (if i = 2 then v else R.σ.symm v), v, i, ?_, rfl⟩
      simpa [Rot.pieceIncidence] using hi
    · intro h
      obtain ⟨t, v, i, hi, rfl⟩ := Set.mem_iUnion.mp h
      refine ⟨v, i, ?_, rfl⟩
      simp only [Rot.pieceIncidence, Finset.mem_filter] at hi ⊢
      split_ifs at hi ⊢ <;> first | rfl | tauto
  · intro i j hne
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨v, b, hi, rfl⟩ ⟨w, d, hj, he⟩
    obtain ⟨rfl, rfl⟩ := triEdge_inj hR he
    simp [Rot.pieceIncidence] at hi hj
    exact hne (hi.2.2.symm.trans hj.2.2)

private theorem follows_split {D : Finset V(G)} {κ : V(G) → ZMod 2} (ho : R.HasOneSplit D κ) :
    FollowsMarks R D (R.splitNext κ ho) := by
  intro v
  rw [splitNext_apply, splitNext_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  by_cases hv : R.splitAt κ v
  · have h := (ho.1 v).mp hv
    right
    simp [hv, (splitAt_partner R ho v).mp hv, R.p_p, h.1, h.2.1]
  · left
    simp [hv, mt (splitAt_partner R ho v).mpr hv]

private theorem disjoint_pieces [DecidableEq V(G)] (hM : G.IsPerfectMatching M)
    (hR : Represents G M R a m) {W D : Finset V(G)} {κ : V(G) → ZMod 2}
    (hmarks : R.Marks W D κ) (O P : Finset V(G)) (hO : R.σ.IsCycleOn (O : Set V(G)))
    (hP : R.σ.IsCycleOn (P : Set V(G))) (hne : O ≠ P) (t : ZMod 2) :
    Disjoint (pieceVertices a m D (O.filter fun v => κ v = t))
      (pieceVertices a m D (P.filter fun v => κ v = t)) := by
  have hd : ∀ v ∈ O, v ∉ P := fun v hv hv' =>
    hne (Finset.coe_injective ((hO.range_pow O.finite_toSet hv).symm.trans
      (hP.range_pow P.finite_toSet hv')))
  refine Set.disjoint_left.mpr ?_
  rintro _ (⟨v, hv, rfl⟩ | ⟨v, ⟨hv, hvD⟩, rfl⟩) (⟨w, hw, he⟩ | ⟨w, ⟨hw, hwD⟩, he⟩)
  · obtain rfl := hR.a_inj he
    exact hd w (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hw).1
  · exact a_ne_m hR v w he.symm
  · exact a_ne_m hR w v he
  · obtain ⟨hvO, hvκ⟩ := Finset.mem_filter.mp hv
    obtain ⟨hwP, hwκ⟩ := Finset.mem_filter.mp hw
    rcases (matching_eq hM hR v w).mp he with rfl | rfl
    · exact hd w hvO hwP
    · exact (hmarks.both v hvD hwD).1 (hvκ.trans hwκ.symm)

/-- Lemma 21 on the line multigraph itself. For the same marks throughout, the
two pieces of each factor trail partition it. Every nonempty piece is an elementary
even cycle of the stated length. Pieces of the same colour from different factor
cycles have disjoint vertex sets. Each red or blue class, for any alternating arc
colouring, is a disjoint union of elementary cycles. -/
theorem exists_marks_line_cycles [Fintype V(G)] [DecidableEq V(G)] (hM : G.IsPerfectMatching M)
    (hR : Represents G M R a m) {W : Finset V(G)} (hW : ∀ v ∈ W, R.p v ∈ W)
    (heven : ∀ S, R.Inv S → Even (S ∩ W).card) :
    ∃ (D : Finset V(G)) (κ : V(G) → ZMod 2), R.Marks W D κ ∧ R.HasOneSplit D κ ∧
      (∀ O : Finset V(G), R.σ.IsCycleOn (O : Set V(G)) →
        let T := fun S => selectedTriangles R a m (R.pieceIncidence D S)
        let P := fun t => T (O.filter fun v => κ v = t)
        T O = (⋃ t, P t) ∧ Pairwise (fun i j => Disjoint (P i) (P j)) ∧
        ∀ t, let S := O.filter fun v => κ v = t
             (S = ∅ ∧ P t = ∅) ∨ ∃ C : Graph.Walk.Cycle (G := lineMultigraph G),
               C.edgeSupport = P t ∧ C.vertexSupport = pieceVertices a m D S ∧
               C.walk.length = S.card + (S ∩ D).card ∧ Even C.walk.length) ∧
      (∀ O P : Finset V(G), R.σ.IsCycleOn (O : Set V(G)) → R.σ.IsCycleOn (P : Set V(G)) →
        O ≠ P → ∀ t, Disjoint (pieceVertices a m D (O.filter fun v => κ v = t))
          (pieceVertices a m D (P.filter fun v => κ v = t))) ∧
      ∀ c, R.IsArcColouring W c → ∀ t,
        ∃ B : Graph.CycleDecomposition ((lineMultigraph G).restrict
            (selectedTriangles R a m (R.tourIncidence D c t))),
          ∀ i j, i ≠ j → Disjoint (B.cycles i).vertexSupport (B.cycles j).vertexSupport := by
  obtain ⟨D, κ, hmarks, ho⟩ := exists_marks_oneSplit R hW heven
  refine ⟨D, κ, hmarks, ho, ?_, disjoint_pieces hM hR hmarks,
    fun _ hc => tour_decomposition hM hR (tourCycles_of_marks R hW hmarks hc)⟩
  intro O hO
  obtain ⟨hunion, hdis⟩ := trail_piece_partition hR D O κ
  refine ⟨hunion, hdis, ?_⟩
  intro t S
  rcases S.eq_empty_or_nonempty with h0 | hne
  · left
    refine ⟨h0, ?_⟩
    change selectedTriangles R a m (R.pieceIncidence D S) = ∅
    rw [h0]
    ext
    simp [selectedTriangles, Rot.pieceIncidence]
  right
  obtain ⟨hs, hp, hn⟩ := split_cycles R hmarks ho O hO t
  obtain ⟨C, hC, hv, hlen⟩ := realize_piece hM hR (follows_split ho) hs hn hne
  exact ⟨C, hC, hv, hlen, hlen.symm ▸ hp⟩

end MECD.CubicLine
