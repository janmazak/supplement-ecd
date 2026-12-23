module

public import MECD.Section8Defs
public import MECD.Section8Contraction
public import MECD.PaperScopeColoring

@[expose] public section

/-! Projection of an ecd across a cut (paper `lem:gadget-contraction`), by local colourings. -/

namespace MECD.Section8

open Graph

variable {α β : Type*} {G : Graph α β}

/-- The vertices incident with an edge of `E(G)`. -/
private def endVerts (G : Graph α β) : Set α := {v | ∃ e ∈ E(G), G.Inc e v}

private theorem mem_endVerts {v : α} : v ∈ endVerts G ↔ ∃ e ∈ E(G), G.Inc e v := Iff.rfl

/-- The edges of `E(G)` carrying the colour `(c, b)` under `f`. -/
private def colourSet (G : Graph α β) (f : β → ℕ × Bool) (c : ℕ) (b : Bool) : Set β :=
  {g | g ∈ E(G) ∧ f g = (c, b)}

private theorem mem_colourSet {f : β → ℕ × Bool} {c : ℕ} {b : Bool} {g : β} :
    g ∈ colourSet G f c b ↔ g ∈ E(G) ∧ f g = (c, b) := Iff.rfl

private theorem colourSet_subset (f : β → ℕ × Bool) (c : ℕ) (b : Bool) :
    colourSet G f c b ⊆ E(G) := fun _ h => h.1

private theorem colourSet_inter_finite (hE : E(G).Finite) (f : β → ℕ × Bool) (c : ℕ) (b : Bool)
    (Y : Set β) : (colourSet G f c b ∩ Y).Finite :=
  (hE.subset (colourSet_subset f c b)).subset Set.inter_subset_left

/-- The vertices incident with `E(G)` form a finite set when `E(G)` is finite. -/
private theorem endVerts_finite (hE : E(G).Finite) : (endVerts G).Finite := by
  have hfin : ∀ e ∈ E(G), {v | G.Inc e v}.Finite := by
    intro e he
    obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet he
    refine (Set.toFinite ({a, b} : Set α)).subset ?_
    rintro v ⟨y, hvy⟩
    rcases hvy.eq_and_eq_or_eq_and_eq hab with ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp [h1]
  refine ((hE.biUnion hfin : (⋃ e ∈ E(G), {v | G.Inc e v}).Finite)).subset ?_
  rintro v ⟨e, he, hinc⟩
  exact Set.mem_iUnion₂.2 ⟨e, he, hinc⟩

/-- Discarding the vertices that meet no edge does not change the internal edges. -/
private theorem innerEdges_inter_endVerts (X : Set α) :
    G.innerEdges (X ∩ endVerts G) = G.innerEdges X := by
  ext e
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨a, ha.1, b, hb.1, h⟩
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨a, ⟨ha, mem_endVerts.2 ⟨e, h.edge_mem, h.inc_left⟩⟩, b,
      ⟨hb, mem_endVerts.2 ⟨e, h.edge_mem, h.inc_right⟩⟩, h⟩

/-- Discarding the vertices that meet no edge does not change the boundary. -/
private theorem edgeBoundary_inter_endVerts (X : Set α) :
    G.edgeBoundary (X ∩ endVerts G) = G.edgeBoundary X := by
  ext e
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨a, ha.1, b, fun hbX => hb ⟨hbX, mem_endVerts.2 ⟨e, h.edge_mem, h.inc_right⟩⟩, h⟩
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨a, ⟨ha, mem_endVerts.2 ⟨e, h.edge_mem, h.inc_left⟩⟩, b, fun hbX => hb hbX.1, h⟩

/-- An edge with an end in `X` and an end outside `X` is not internal to `X`. -/
private theorem not_mem_innerEdges_of_mem_edgeBoundary {X : Set α} {g : β}
    (hg : g ∈ G.edgeBoundary X) : g ∉ G.innerEdges X := by
  rintro ⟨c, hc, d, hd, hcd⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hg
  rcases hcd.eq_and_eq_or_eq_and_eq hab with ⟨-, h2⟩ | ⟨h1, -⟩
  · exact hb (h2 ▸ hd)
  · exact hb (h1 ▸ hc)

/-- An internal edge has both of its ends in `X`. -/
private theorem mem_of_inc_innerEdges {X : Set α} {g : β} {v : α} (hg : g ∈ G.innerEdges X)
    (hv : G.Inc g v) : v ∈ X := by
  obtain ⟨c, hc, d, hd, hcd⟩ := hg
  rcases hv.eq_or_eq_of_isLink hcd with h | h
  · exact h ▸ hc
  · exact h ▸ hd

/-- A boundary edge other than `e` meets the distinguished vertex `x`. -/
private theorem inc_of_mem_boundary_of_ne {X : Set α} {x : α} {e g : β}
    (hex : ∀ g u v, G.IsLink g u v → u ∈ X → v ∉ X → (u ≠ x ↔ g = e))
    (hg : g ∈ G.edgeBoundary X) (hne : g ≠ e) : G.Inc g x := by
  obtain ⟨a, ha, b, hb, hab⟩ := hg
  have hax : a = x := by
    by_contra h
    exact hne ((hex g a b hab ha hb).1 h)
  exact ⟨b, hax ▸ hab⟩

private theorem not_self_bool (b : Bool) : b ≠ !b := by
  cases b <;> decide

private theorem bool_eq_not_of_ne (x y : Bool) (h : x ≠ y) : y = !x := by
  cases x <;> cases y <;> simp_all

/-- In a loopless graph the selected degree counts the selected incident edges. -/
private theorem selectedDegree_eq_ncard' [G.Loopless] (S : Set β) (w : α) :
    G.selectedDegree S w = {e | G.Inc e w ∧ e ∈ S}.ncard := by
  unfold Graph.selectedDegree
  have hloop : Nat.card {e : β // G.IsLoopAt e w ∧ e ∈ S} = 0 := by
    have : IsEmpty {e : β // G.IsLoopAt e w ∧ e ∈ S} :=
      ⟨fun x => G.not_isLoopAt x.1 w x.2.1⟩
    exact Nat.card_of_isEmpty
  rw [hloop, add_zero]
  exact Nat.card_coe_set_eq {e | G.Inc e w ∧ e ∈ S}

/-- The selected degree of a vertex in the two bits of one class agrees: each bit occurs at most
once at the vertex, and the partner condition pairs the bits. -/
private theorem selectedDegree_bit_eq [G.Loopless] (hE : E(G).Finite) {q : ℕ}
    {f : β → ℕ × Bool} (hf : LocalECDColoring G q f) (w : α) (c : ℕ) :
    G.selectedDegree (colourSet G f c true) w = G.selectedDegree (colourSet G f c false) w := by
  obtain ⟨hsep, hpart, -⟩ := hf
  rw [selectedDegree_eq_ncard', selectedDegree_eq_ncard']
  have hmem : ∀ (b : Bool) (a : β), a ∈ {e | G.Inc e w ∧ e ∈ colourSet G f c b} ↔
      G.Inc a w ∧ f a = (c, b) := by
    intro b a
    simp only [Set.mem_ofPred_eq, mem_colourSet]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.edge_mem, h.2⟩⟩
  have hfin : ∀ b : Bool, {e | G.Inc e w ∧ e ∈ colourSet G f c b}.Finite := fun b =>
    hE.subset fun e he => (mem_colourSet.1 he.2).1
  -- two incident edges of one bit have the same class, hence distinct bits: impossible
  have hone : ∀ (b : Bool) (a a' : β), G.Inc a w → G.Inc a' w → f a = (c, b) →
      f a' = (c, b) → a = a' := by
    intro b a a' ha ha' hfa hfa'
    by_contra hne
    have hcls : (f a).1 = (f a').1 := by rw [hfa, hfa']
    exact hsep w a a' ha ha' hne hcls (by rw [hfa, hfa'])
  have hle : ∀ b : Bool, {e | G.Inc e w ∧ e ∈ colourSet G f c b}.ncard ≤ 1 := by
    intro b
    rw [Set.ncard_le_one (hfin b)]
    intro a ha a' ha'
    rw [hmem] at ha ha'
    exact hone b a a' ha.1 ha'.1 ha.2 ha'.2
  -- the partner of an edge of bit `b` has the other bit
  have hflip : ∀ (a : β), G.Inc a w → ∃ h, G.Inc h w ∧ (f h).1 = (f a).1 ∧
      (f h).2 = !(f a).2 := by
    intro a ha
    obtain ⟨h, hh, hne, hcls⟩ := hpart w a ha
    exact ⟨h, hh, hcls, bool_eq_not_of_ne _ _ (hsep w a h ha hh (Ne.symm hne) hcls.symm)⟩
  have hne_iff : {e | G.Inc e w ∧ e ∈ colourSet G f c true}.Nonempty ↔
      {e | G.Inc e w ∧ e ∈ colourSet G f c false}.Nonempty := by
    constructor
    · rintro ⟨a, ha⟩
      rw [hmem] at ha
      obtain ⟨h, hh, hcls, hbit⟩ := hflip a ha.1
      exact ⟨h, (hmem false h).2 ⟨hh, Prod.ext (hcls.trans (by simp [ha.2]))
        (hbit.trans (by simp [ha.2]))⟩⟩
    · rintro ⟨a, ha⟩
      rw [hmem] at ha
      obtain ⟨h, hh, hcls, hbit⟩ := hflip a ha.1
      exact ⟨h, (hmem true h).2 ⟨hh, Prod.ext (hcls.trans (by simp [ha.2]))
        (hbit.trans (by simp [ha.2]))⟩⟩
  by_cases hA : {e | G.Inc e w ∧ e ∈ colourSet G f c true}.Nonempty
  · have hB := hne_iff.1 hA
    have h1 : {e | G.Inc e w ∧ e ∈ colourSet G f c true}.ncard ≠ 0 :=
      fun h => hA.ne_empty ((Set.ncard_eq_zero (hfin true)).1 h)
    have h2 : {e | G.Inc e w ∧ e ∈ colourSet G f c false}.ncard ≠ 0 :=
      fun h => hB.ne_empty ((Set.ncard_eq_zero (hfin false)).1 h)
    have h3 := hle true
    have h4 := hle false
    omega
  · have hB : ¬ {e | G.Inc e w ∧ e ∈ colourSet G f c false}.Nonempty :=
      fun h => hA (hne_iff.2 h)
    rw [Set.not_nonempty_iff_eq_empty] at hA hB
    rw [hA, hB]

/-- Double counting: for each class, the two bits contribute equally to the internal and boundary
edges once the selected degrees of the two bits agree at every vertex. -/
private theorem balance_bits [G.Loopless] (hE : E(G).Finite) {q : ℕ} {f : β → ℕ × Bool}
    (hf : LocalECDColoring G q f) (X : Set α) (c : ℕ) :
    2 * (colourSet G f c true ∩ G.innerEdges X).ncard +
        (colourSet G f c true ∩ G.edgeBoundary X).ncard =
      2 * (colourSet G f c false ∩ G.innerEdges X).ncard +
        (colourSet G f c false ∩ G.edgeBoundary X).ncard := by
  have hS : (X ∩ endVerts G).Finite := (endVerts_finite hE).subset Set.inter_subset_right
  have h1 := Graph.sum_selectedDegree_eq_two_mul_inner_add_boundary G
    (colourSet_subset f c true) ((hE.subset (colourSet_subset f c true))) hS
  have h2 := Graph.sum_selectedDegree_eq_two_mul_inner_add_boundary G
    (colourSet_subset f c false) ((hE.subset (colourSet_subset f c false))) hS
  rw [innerEdges_inter_endVerts, edgeBoundary_inter_endVerts] at h1 h2
  rw [Finset.sum_congr rfl (fun w _ => selectedDegree_bit_eq hE hf w c)] at h1
  exact h1.symm.trans h2

/-- Summing the internal edges over the colour classes below `q` gives all internal edges. -/
private theorem sum_colourSet_innerEdges (hE : E(G).Finite) {q : ℕ} {f : β → ℕ × Bool}
    (hbound : ∀ g ∈ E(G), (f g).1 < q) (X : Set α) :
    ∑ c ∈ Finset.range q, ((colourSet G f c true ∩ G.innerEdges X).ncard +
      (colourSet G f c false ∩ G.innerEdges X).ncard) = (G.innerEdges X).ncard := by
  classical
  have hsumF : ∀ A : Set β, A ⊆ E(G) →
      A.ncard = ∑ e ∈ hE.toFinset, (if e ∈ A then 1 else 0) := fun A hA =>
    Graph.ncard_eq_sum_ite _ (by rw [Set.Finite.coe_toFinset]; exact hA)
  have hsub : ∀ (c : ℕ) (b : Bool), colourSet G f c b ∩ G.innerEdges X ⊆ E(G) := fun c b =>
    Set.inter_subset_left.trans (colourSet_subset f c b)
  have hterm : ∀ c ∈ Finset.range q,
      ((colourSet G f c true ∩ G.innerEdges X).ncard +
        (colourSet G f c false ∩ G.innerEdges X).ncard) =
      ∑ g ∈ hE.toFinset,
        ((if g ∈ colourSet G f c true ∩ G.innerEdges X then 1 else 0) +
          (if g ∈ colourSet G f c false ∩ G.innerEdges X then 1 else 0)) := by
    intro c _
    rw [hsumF _ (hsub c true), hsumF _ (hsub c false), Finset.sum_add_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun e _ => by congr
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm, hsumF _ (Graph.innerEdges_subset G X)]
  apply Finset.sum_congr rfl
  intro g hg
  have hgE : g ∈ E(G) := hE.mem_toFinset.1 hg
  have hq := hbound g hgE
  rcases hfg : f g with ⟨a, bb⟩
  rw [hfg] at hq
  have hmemC : ∀ c b, g ∈ colourSet G f c b ∩ G.innerEdges X ↔
      g ∈ G.innerEdges X ∧ c = a ∧ b = bb := by
    intro c b
    simp only [Set.mem_inter_iff, mem_colourSet, hgE, hfg, Prod.mk.injEq, true_and]
    tauto
  simp only [hmemC]
  by_cases hI : g ∈ G.innerEdges X
  · cases bb <;> simp [hI, Finset.sum_ite_eq', Finset.mem_range, hq]
  · simp [hI]

/-- In a set `X` whose boundary edges all end at `x` except `e`, and with an even number of internal
edges, the boundary edges satisfy the local colouring condition of a single vertex. -/
theorem boundary_local [G.Loopless] (hE : E(G).Finite) {q : ℕ} {f : β → ℕ × Bool}
    (hf : LocalECDColoring G q f) {X : Set α} {x : α} {e : β}
    (he : e ∈ G.edgeBoundary X)
    (hex : ∀ g u v, G.IsLink g u v → u ∈ X → v ∉ X → (u ≠ x ↔ g = e))
    (heven : Even (G.innerEdges X).ncard) :
    (∀ g ∈ G.edgeBoundary X, ∀ h ∈ G.edgeBoundary X, g ≠ h → (f g).1 = (f h).1 →
      (f g).2 ≠ (f h).2) ∧
    (∀ g ∈ G.edgeBoundary X, ∃ h ∈ G.edgeBoundary X, h ≠ g ∧ (f h).1 = (f g).1) := by
  classical
  have heE : e ∈ E(G) := edgeBoundary_subset X he
  have hsep : ∀ (v : α) (g h : β), G.Inc g v → G.Inc h v → g ≠ h → (f g).1 = (f h).1 →
      (f g).2 ≠ (f h).2 := fun v g h hg hh hne hc => hf.1 v g h hg hh hne hc
  have hat : ∀ g ∈ G.edgeBoundary X, g ≠ e → G.Inc g x :=
    fun g hg hne => inc_of_mem_boundary_of_ne hex hg hne
  -- Boundary edges other than `e` all meet `x`; so at most one of them has a given colour.
  have hle1 : ∀ (c : ℕ) (bb : Bool), (∀ a ∈ G.edgeBoundary X, f a = (c, bb) → a ≠ e) →
      (colourSet G f c bb ∩ G.edgeBoundary X).ncard ≤ 1 := by
    intro c bb hno
    rw [Set.ncard_le_one (colourSet_inter_finite hE f c bb _)]
    rintro a ⟨ha1, ha2⟩ b ⟨hb1, hb2⟩
    by_contra hab
    have hfa : f a = (c, bb) := (mem_colourSet.1 ha1).2
    have hfb : f b = (c, bb) := (mem_colourSet.1 hb1).2
    have hane := hno a ha2 hfa
    have hbne := hno b hb2 hfb
    exact (hsep x a b (hat a ha2 hane) (hat b hb2 hbne) hab
      (by rw [hfa, hfb])) (by rw [hfa, hfb])
  -- Off the colour class of `e`, the two bits have equally many internal edges.
  have hcne : ∀ c, c ≠ (f e).1 → (colourSet G f c true ∩ G.innerEdges X).ncard =
      (colourSet G f c false ∩ G.innerEdges X).ncard := by
    intro c hc
    have hno : ∀ (bb : Bool), ∀ a ∈ G.edgeBoundary X, f a = (c, bb) → a ≠ e := by
      intro bb a _ hfa hae
      apply hc
      rw [← hae, hfa]
    have h1 := hle1 c true (hno true)
    have h2 := hle1 c false (hno false)
    have h3 := balance_bits hE hf X c
    omega
  -- The internal edges of the colour class of `e` form an even number (sum over classes).
  have hev0 : ∀ bb : Bool, 2 ∣ (colourSet G f (f e).1 bb ∩ G.innerEdges X).ncard +
      (colourSet G f (f e).1 (!bb) ∩ G.innerEdges X).ncard := by
    have hmem : (f e).1 ∈ Finset.range q := Finset.mem_range.2 (hf.2.2 e heE)
    have hsum := Finset.add_sum_erase (Finset.range q) (fun c =>
      (colourSet G f c true ∩ G.innerEdges X).ncard +
        (colourSet G f c false ∩ G.innerEdges X).ncard) hmem
    beta_reduce at hsum
    rw [sum_colourSet_innerEdges hE (fun g hg => hf.2.2 g hg) X] at hsum
    have herase : 2 ∣ ∑ c ∈ (Finset.range q).erase (f e).1,
        ((colourSet G f c true ∩ G.innerEdges X).ncard +
          (colourSet G f c false ∩ G.innerEdges X).ncard) := by
      apply Finset.dvd_sum
      intro c hc
      have hne := (Finset.mem_erase.1 hc).1
      rw [hcne c hne]
      omega
    have hev : 2 ∣ (G.innerEdges X).ncard := even_iff_two_dvd.1 heven
    intro bb
    cases bb
    · simp only [Bool.not_false]
      omega
    · simp only [Bool.not_true]
      omega
  -- Balance in either bit order.
  have hbal' : ∀ (c : ℕ) (bb : Bool),
      2 * (colourSet G f c bb ∩ G.innerEdges X).ncard +
          (colourSet G f c bb ∩ G.edgeBoundary X).ncard =
        2 * (colourSet G f c (!bb) ∩ G.innerEdges X).ncard +
          (colourSet G f c (!bb) ∩ G.edgeBoundary X).ncard := by
    intro c bb
    cases bb
    · simp only [Bool.not_false]
      exact (balance_bits hE hf X c).symm
    · simp only [Bool.not_true]
      exact balance_bits hE hf X c
  -- Two boundary edges of the colour of `e` with the bit of `e` are exactly `e` and `g`.
  have hkey : ∀ g ∈ G.edgeBoundary X, g ≠ e → (f g).1 = (f e).1 → (f g).2 = (f e).2 → False := by
    intro g hg hge hc1 hc2
    have hS : colourSet G f (f e).1 (f e).2 ∩ G.edgeBoundary X = {e, g} := by
      ext h
      constructor
      · rintro ⟨hh1, hh⟩
        by_cases hhe : h = e
        · exact Or.inl hhe
        · refine Or.inr ?_
          by_contra hhg
          have hcls : (f h).1 = (f g).1 := by rw [(mem_colourSet.1 hh1).2, hc1]
          exact (hsep x h g (hat h hh hhe) (hat g hg hge) hhg hcls)
            (by rw [(mem_colourSet.1 hh1).2, hc2])
      · intro hmem
        rcases hmem with h' | h'
        · rw [h']
          exact ⟨mem_colourSet.2 ⟨heE, rfl⟩, he⟩
        · rw [Set.mem_singleton_iff] at h'
          rw [h']
          exact ⟨mem_colourSet.2 ⟨edgeBoundary_subset X hg, Prod.ext hc1 hc2⟩, hg⟩
    have hcard2 : (colourSet G f (f e).1 (f e).2 ∩ G.edgeBoundary X).ncard = 2 := by
      rw [hS]
      exact Set.ncard_pair (Ne.symm hge)
    have hother := hle1 (f e).1 (!(f e).2) (fun a _ hfa hae =>
      not_self_bool (f e).2 (congrArg Prod.snd (hae ▸ hfa)))
    have hb := hbal' (f e).1 (f e).2
    have hev := hev0 (f e).2
    omega
  refine ⟨?_, ?_⟩
  · intro g hg h hh hgh hc
    by_cases hge : g = e
    · have hhe : h ≠ e := fun hhe => hgh (hge.trans hhe.symm)
      intro hbits
      exact hkey h hh hhe (by rw [← hc, hge]) (by rw [← hbits, hge])
    · by_cases hhe : h = e
      · intro hbits
        exact hkey g hg hge (by rw [hc, hhe]) (by rw [hbits, hhe])
      · exact hsep x g h (hat g hg hge) (hat h hh hhe) hgh hc
  · intro g hg
    by_contra hno
    have hno' : ∀ h ∈ G.edgeBoundary X, h ≠ g → (f h).1 ≠ (f g).1 :=
      fun h hh hhg hc => hno ⟨h, hh, hhg, hc⟩
    have hS' : colourSet G f (f g).1 (!(f g).2) ∩ G.edgeBoundary X = ∅ := by
      ext h
      constructor
      · rintro ⟨hh1, hh⟩
        exfalso
        have hhf := (mem_colourSet.1 hh1).2
        by_cases hhg : h = g
        · rw [hhg] at hhf
          exact not_self_bool (f g).2 (congrArg Prod.snd hhf)
        · exact hno' h hh hhg (by rw [hhf])
      · intro hmem
        exact False.elim hmem
    have hSb : colourSet G f (f g).1 (f g).2 ∩ G.edgeBoundary X = {g} := by
      ext h
      constructor
      · rintro ⟨hh1, hh⟩
        rw [Set.mem_singleton_iff]
        by_contra hhg
        have hhf := (mem_colourSet.1 hh1).2
        exact hno' h hh hhg (by rw [hhf])
      · intro hmem
        rw [Set.mem_singleton_iff] at hmem
        rw [hmem]
        exact ⟨mem_colourSet.2 ⟨edgeBoundary_subset X hg, rfl⟩, hg⟩
    have hb := hbal' (f g).1 (f g).2
    rw [hSb, hS', Set.ncard_singleton, Set.ncard_empty] at hb
    omega

/-- Vertices of `X` are sent to `x` by the contraction. -/
private theorem contractVertex_of_mem {X : Set α} {x a : α} (ha : a ∈ X) :
    contractVertex X x a = x := by
  simp [contractVertex, ha]

/-- Vertices outside `X` are fixed by the contraction. -/
private theorem contractVertex_of_not_mem {X : Set α} {x a : α} (ha : a ∉ X) :
    contractVertex X x a = a := by
  simp [contractVertex, ha]

/-- Links of the contracted graph: images of links of `G` that are not internal to `X`. -/
private theorem contractSet_isLink_iff {X : Set α} {x : α} {g : β} {u v : α} :
    (contractSet G X x).IsLink g u v ↔ (∃ a b, G.IsLink g a b ∧ contractVertex X x a = u ∧
      contractVertex X x b = v) ∧ g ∉ G.innerEdges X := Iff.rfl

/-- In the contracted graph, the edges at the contracted vertex are exactly the boundary edges. -/
private theorem contractSet_inc_x_iff {X : Set α} {x : α} (hx : x ∈ X) (g : β) :
    (contractSet G X x).Inc g x ↔ g ∈ G.edgeBoundary X := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨⟨a, b, hab, ha, hb⟩, hnot⟩ := contractSet_isLink_iff.1 hv
    have haX : a ∈ X := by
      by_contra h
      rw [contractVertex_of_not_mem h] at ha
      exact h (by rw [ha]; exact hx)
    have hbX : b ∉ X := fun hbX => hnot ⟨a, haX, b, hbX, hab⟩
    exact ⟨a, haX, b, hbX, hab⟩
  · intro hg
    have hnI := not_mem_innerEdges_of_mem_edgeBoundary hg
    obtain ⟨a, ha, b, -, hab⟩ := hg
    exact ⟨contractVertex X x b, contractSet_isLink_iff.2 ⟨⟨a, b, hab,
      contractVertex_of_mem ha, rfl⟩, hnI⟩⟩

/-- Outside `X`, the edges at a vertex are unchanged by the contraction. -/
private theorem contractSet_inc_out_iff {X : Set α} {x : α} (hx : x ∈ X) {v : α} (hv : v ∉ X)
    (g : β) : (contractSet G X x).Inc g v ↔ G.Inc g v ∧ g ∉ G.innerEdges X := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨⟨a, b, hab, ha, hb⟩, hnot⟩ := contractSet_isLink_iff.1 hu
    have haX : a ∉ X := by
      intro haX
      rw [contractVertex_of_mem haX] at ha
      exact hv (by rw [← ha]; exact hx)
    rw [contractVertex_of_not_mem haX] at ha
    exact ⟨⟨b, by rw [← ha]; exact hab⟩, hnot⟩
  · rintro ⟨⟨y, hy⟩, hnot⟩
    exact ⟨contractVertex X x y, contractSet_isLink_iff.2
      ⟨⟨v, y, hy, contractVertex_of_not_mem hv, rfl⟩, hnot⟩⟩

/-- A vertex of `X` other than `x` meets no edge of the contracted graph. -/
private theorem contractSet_not_inc_inside {X : Set α} {x v : α} (hv : v ∈ X) (hvx : v ≠ x)
    (g : β) : ¬ (contractSet G X x).Inc g v := by
  rintro ⟨u, hu⟩
  obtain ⟨⟨a, b, hab, ha, hb⟩, hnot⟩ := contractSet_isLink_iff.1 hu
  by_cases haX : a ∈ X
  · rw [contractVertex_of_mem haX] at ha
    exact hvx ha.symm
  · rw [contractVertex_of_not_mem haX] at ha
    exact haX (by rw [ha]; exact hv)

/-- Contraction keeps the entire edge map, including the parity bit, on surviving edges. -/
theorem contractSet_local [G.Loopless] (hE : E(G).Finite) {X : Set α} {x s : α}
    (hx : x ∈ X) (hs : s ∈ X) (hxs : x ≠ s) (heven : Even (G.innerEdges X).ncard) {e : β}
    (he : e ∈ G.edgeBoundary X) (hes : G.Inc e s)
    (hothers : ∀ g ∈ G.edgeBoundary X, g ≠ e → G.Inc g x) {q : ℕ}
    {f : β → ℕ × Bool} (hf : LocalECDColoring G q f) :
    LocalECDColoring (contractSet G X x) q f := by
  have hex : ∀ g u v, G.IsLink g u v → u ∈ X → v ∉ X → (u ≠ x ↔ g = e) := by
    intro g u v huv hu hv
    by_cases hge : g = e
    · have hsu : s = u := by
        rw [hge] at huv
        rcases hes.eq_or_eq_of_isLink huv with h1 | h1
        · exact h1
        · exact absurd (h1 ▸ hs : v ∈ X) hv
      have hux : u ≠ x := fun h => hxs (by rw [← h, ← hsu])
      exact ⟨fun _ => hge, fun _ => hux⟩
    · have hxu : x = u := by
        rcases (hothers g ⟨u, hu, v, hv, huv⟩ hge).eq_or_eq_of_isLink huv with h1 | h1
        · exact h1
        · exact absurd (h1 ▸ hx : v ∈ X) hv
      exact ⟨fun h => (h hxu.symm).elim, fun h => (hge h).elim⟩
  unfold LocalECDColoring
  refine ⟨?_, ?_, ?_⟩
  · intro v g h hg hh hne hc
    by_cases hvX : v ∈ X
    · by_cases hvx : v = x
      · rw [hvx, contractSet_inc_x_iff hx] at hg hh
        exact (boundary_local hE hf he hex heven).1 g hg h hh hne hc
      · exact absurd hg (contractSet_not_inc_inside hvX hvx g)
    · rw [contractSet_inc_out_iff hx hvX] at hg hh
      exact hf.1 v g h hg.1 hh.1 hne hc
  · intro v g hg
    by_cases hvX : v ∈ X
    · by_cases hvx : v = x
      · rw [hvx, contractSet_inc_x_iff hx] at hg
        obtain ⟨h, hh, hne, hc⟩ := (boundary_local hE hf he hex heven).2 g hg
        refine ⟨h, ?_, hne, hc⟩
        rw [hvx, contractSet_inc_x_iff hx]
        exact hh
      · exact absurd hg (contractSet_not_inc_inside hvX hvx g)
    · rw [contractSet_inc_out_iff hx hvX] at hg
      obtain ⟨h, hh, hne, hc⟩ := hf.2.1 v g hg.1
      refine ⟨h, (contractSet_inc_out_iff hx hvX h).2 ⟨hh, ?_⟩, hne, hc⟩
      intro hhI
      exact hvX (mem_of_inc_innerEdges hhI hh)
  · intro g hg
    exact hf.2.2 g ((mem_contractSet_edgeSet_iff G X x g).1 hg).1

/-- Paper `lem:gadget-contraction`, for each individual decomposition and colouring.
Every edge left in the contraction retains its original cycle colour. -/
theorem contractSet_coloured [G.Loopless] (hE : E(G).Finite) {X : Set α} {x s : α}
    (hx : x ∈ X) (hs : s ∈ X) (hxs : x ≠ s) (heven : Even (G.innerEdges X).ncard) {e : β}
    (he : e ∈ G.edgeBoundary X) (hes : G.Inc e s)
    (hothers : ∀ g ∈ G.edgeBoundary X, g ≠ e → G.Inc g x) {q : ℕ}
    (D : G.EvenCycleDecomposition) (c : Fin D.count → Fin q)
    (hc : ∀ i j, i ≠ j → c i = c j →
      Disjoint (D.cycles i).vertexSupport (D.cycles j).vertexSupport) :
    ∃ (D' : (contractSet G X x).EvenCycleDecomposition) (c' : Fin D'.count → Fin q),
      (∀ i j, i ≠ j → c' i = c' j →
        Disjoint (D'.cycles i).vertexSupport (D'.cycles j).vertexSupport) ∧
      ∀ i j a, a ∈ (D.cycles i).walk.edges → a ∈ (D'.cycles j).walk.edges → c' j = c i := by
  obtain ⟨f, hf, hcls⟩ := localECDColouring_of_coloured_decomposition D c hc
  have : (contractSet G X x).Loopless := contractSet_loopless X x hx
  have hEc : E(contractSet G X x).Finite :=
    hE.subset fun g hg => ((mem_contractSet_edgeSet_iff G X x g).1 hg).1
  obtain ⟨D', c', hc', hcls', -⟩ := isGeometricECDColoring_of_localECDColoring hEc
    (contractSet_local hE hx hs hxs heven he hes hothers hf)
  exact ⟨D', c', hc', fun i j a hi hj => Fin.ext ((hcls' j a hj).symm.trans (hcls i a hi))⟩

/-- Existence form of `lem:gadget-contraction`. -/
theorem contractSet_hasKECD [G.Loopless] (hE : E(G).Finite) {X : Set α} {x s : α}
    (hx : x ∈ X) (hs : s ∈ X) (hxs : x ≠ s) (heven : Even (G.innerEdges X).ncard) {e : β}
    (he : e ∈ G.edgeBoundary X) (hes : G.Inc e s)
    (hothers : ∀ g ∈ G.edgeBoundary X, g ≠ e → G.Inc g x) {q : ℕ} (hq : G.HasKECD q) :
    (contractSet G X x).HasKECD q := by
  obtain ⟨D, c, hc⟩ := hq
  obtain ⟨D', c', hc', -⟩ := contractSet_coloured hE hx hs hxs heven he hes hothers D c hc
  exact ⟨D', c', hc'⟩

end MECD.Section8
