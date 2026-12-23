module

public import MECD.Section8Replace
public import MECD.Section8Index

@[expose] public section

/-! Connectivity of the replaced graph (paper `thm:index-transfer`). -/

namespace MECD.Section8.Gadgets

open Graph

variable {α β W F : Type*} {H : Graph α β} (R : Gadgets H W F)

/-! ### Closure criteria for connectivity -/

/-- Along a walk inside `T`, a set closed under adjacency inside `T` keeps its vertices. -/
private theorem walk_closed {G : Graph α β} {T B : Set α}
    (h : ∀ x ∈ B, ∀ y ∈ T, G.Adj x y → y ∈ B) {a b : α} (p : (G.induce T).Walk a b) :
    a ∈ B → b ∈ B := by
  induction p with
  | nil => exact id
  | cons e hl q ih =>
    intro ha
    rw [Graph.induce_isLink] at hl
    exact ih (h _ ha _ hl.2.2 ⟨e, hl.1⟩)

/-- In a connected induced subgraph on `T`, a set closed under adjacency inside `T` that contains
one vertex contains all of `T`. -/
private theorem closure_of_connected {G : Graph α β} {T B : Set α} (hBT : B ⊆ T)
    (hc : (G.induce T).Connected) (h : ∀ x ∈ B, ∀ y ∈ T, G.Adj x y → y ∈ B) {u w : α}
    (hu : u ∈ B) (hw : w ∈ T) : w ∈ B := by
  have hc' : (G.induce T).toSimpleGraph.Connected := hc
  obtain ⟨p⟩ := (Graph.Walk.nonempty_iff_reachable (G := G.induce T) (hBT hu) hw).2
    (hc'.preconnected _ _)
  exact walk_closed h p hu

/-- Conversely, an induced subgraph on a nonempty `T` is connected when every nonempty closed
subset of `T` is all of `T`. -/
private theorem connected_of_closed {G : Graph α β} {T : Set α}
    (hne : T.Nonempty)
    (h : ∀ B ⊆ T, ∀ u ∈ B, (∀ x ∈ B, ∀ y ∈ T, G.Adj x y → y ∈ B) → ∀ w ∈ T, w ∈ B) :
    (G.induce T).Connected := by
  obtain ⟨t0, ht0⟩ := hne
  show (G.induce T).toSimpleGraph.Connected
  have : Nonempty V(G.induce T) := ⟨⟨t0, ht0⟩⟩
  refine ⟨fun a b => ?_⟩
  have hBT : {x | x ∈ T ∧ Nonempty ((G.induce T).Walk x a.1)} ⊆ T := fun x hx => hx.1
  have hcl : ∀ x ∈ {x | x ∈ T ∧ Nonempty ((G.induce T).Walk x a.1)}, ∀ y ∈ T, G.Adj x y →
      y ∈ {x | x ∈ T ∧ Nonempty ((G.induce T).Walk x a.1)} := by
    rintro x ⟨hx, ⟨p⟩⟩ y hy ⟨e, he⟩
    refine ⟨hy, ⟨Graph.Walk.cons e ?_ p⟩⟩
    rw [Graph.induce_isLink]
    exact ⟨he.symm, hy, hx⟩
  have ha : a.1 ∈ {x | x ∈ T ∧ Nonempty ((G.induce T).Walk x a.1)} :=
    ⟨a.2, ⟨Graph.Walk.nil a.1⟩⟩
  obtain ⟨-, ⟨p⟩⟩ := h _ hBT a.1 ha hcl b.1 b.2
  exact (Graph.Walk.reachable p b.2 a.2).symm

/-! ### Port facts -/

/-- The port of the gadget at `x` is one of its two marked vertices. -/
private theorem port_eq_or (x : α) (e : β) : R.port x e = R.s x ∨ R.port x e = R.root x := by
  unfold port
  split_ifs <;> simp

/-- The edge marked at `x` leaves `x` through `s x`. -/
private theorem port_mark (x : α) : R.port x (R.mark x) = R.s x := by
  unfold port
  simp

/-- Any edge at `x` other than the marked one leaves `x` through `root x`. -/
private theorem port_ne_mark (x : α) {e : β} (h : e ≠ R.mark x) : R.port x e = R.root x := by
  unfold port
  simp [Ne.symm h]

/-- An edge at `x` leaving `x` through `root x` is not the one that makes `s x` a port. -/
private theorem not_port_root {x : α} (hx : x ∈ V(H)) {a : α} {c : β}
    (h : a ≠ x ∨ c = R.mark x) : ¬(a = x ∧ R.port a c = R.root x) := by
  rintro ⟨hax, hp⟩
  rcases h with h | h
  · exact h hax
  · subst h
    rw [hax, R.port_mark] at hp
    exact R.root_ne_s x hx hp.symm

/-- Away from the edge marked at `x`, no edge leaves `x` through `s x`. -/
private theorem not_port_s {x : α} (hx : x ∈ V(H)) {a : α} {c : β}
    (h : a ≠ x ∨ c ≠ R.mark x) : ¬(a = x ∧ R.port a c = R.s x) := by
  rintro ⟨hax, hp⟩
  rcases h with h | h
  · exact h hax
  · rw [hax, R.port_ne_mark x h] at hp
    exact R.root_ne_s x hx hp

/-- The vertices of the gadget at `x` lie in `V(G)`. -/
private theorem fibre_subset {x : α} (hx : x ∈ V(H)) : R.fibre x ⊆ V(R.graph) := by
  intro p hp
  obtain ⟨h1, h2⟩ := hp
  exact R.mem_vertexSet.mpr ⟨by rw [h1]; exact hx, by rw [h1]; exact h2⟩

/-! ### Gadget-level and base-level closure -/

/-- Inside one gadget, a set closed in the graph that contains one vertex of a connected piece
contains the whole piece. -/
private theorem fibre_closed {S B : Set (α × W)} {y : α} (hy : y ∈ V(H))
    (hfib : ((R.K y).induce (V(R.K y) \ {v | (y, v) ∈ S})).Connected)
    (hBT : B ⊆ V(R.graph) \ S)
    (hcl : ∀ x ∈ B, ∀ z ∈ V(R.graph) \ S, R.graph.Adj x z → z ∈ B)
    {w w' : W} (hw : (y, w) ∈ B) (hw' : (y, w') ∈ V(R.graph) \ S) : (y, w') ∈ B := by
  have hsub : {v | (y, v) ∈ B} ⊆ V(R.K y) \ {v | (y, v) ∈ S} := by
    intro v hv
    have hv' : (y, v) ∈ B := hv
    exact ⟨((R.mem_vertexSet).mp (hBT hv').1).2, (hBT hv').2⟩
  have hcl' : ∀ x ∈ {v | (y, v) ∈ B}, ∀ z ∈ V(R.K y) \ {v | (y, v) ∈ S},
      (R.K y).Adj x z → z ∈ {v | (y, v) ∈ B} := by
    intro v hv z hz hadj
    obtain ⟨f, hf⟩ := hadj
    have hv' : (y, v) ∈ B := hv
    have hzG : (y, z) ∈ V(R.graph) \ S := ⟨R.mem_vertexSet.mpr ⟨hy, hz.1⟩, hz.2⟩
    exact hcl (y, v) hv' (y, z) hzG ⟨Sum.inr (y, f), R.isLink_inr.mpr ⟨hy, rfl, rfl, hf⟩⟩
  have hw'' : w' ∈ V(R.K y) \ {v | (y, v) ∈ S} :=
    ⟨((R.mem_vertexSet).mp hw'.1).2, hw'.2⟩
  exact closure_of_connected hsub hfib hcl' (u := w) (w := w') hw hw''

/-- Removing one vertex `x` leaves a connected graph; an edge `g` at `x` to `z` joins `x` to the
rest, and every edge not at `x` is allowed. -/
private theorem all_of_removed {G : Graph α β} [G.Loopless] {x : α}
    (hZ : (G.induce (V(G) \ {x})).Connected) {g : β} {z : α} (hg : G.IsLink g x z)
    {Y : Set α} (hYV : Y ⊆ V(G)) {u : α} (hu : u ∈ Y)
    (hcl : ∀ a ∈ Y, ∀ b ∈ V(G), ∀ e, G.IsLink e a b → (a ≠ x ∧ b ≠ x ∨ e = g) → b ∈ Y) :
    V(G) ⊆ Y := by
  have hzx : z ≠ x := fun h => Graph.Loopless.not_isLoopAt g x (h ▸ hg)
  have hzV : z ∈ V(G) := hg.right_mem
  have hne : ∀ w ∈ V(G) \ {x}, w ≠ x := fun w hw h => hw.2 (Set.mem_singleton_iff.mpr h)
  by_cases hZu : ∃ u' ∈ Y, u' ≠ x
  · obtain ⟨u', hu', hu'x⟩ := hZu
    have hZY : ∀ w ∈ V(G) \ {x}, w ∈ Y := by
      intro w hw
      have key := closure_of_connected (G := G) (T := V(G) \ {x}) (B := Y ∩ (V(G) \ {x}))
        Set.inter_subset_right hZ
        (fun a ha b hb ⟨c, hc⟩ => ⟨hcl a ha.1 b hb.1 c hc (Or.inl ⟨hne a ha.2, hne b hb⟩), hb⟩)
        (u := u') (w := w) ⟨hu', hYV hu', hu'x⟩ hw
      exact key.1
    have hzY : z ∈ Y := hZY z ⟨hzV, hzx⟩
    have hxY : x ∈ Y := hcl z hzY x hg.left_mem g hg.symm (Or.inr rfl)
    intro w hw
    by_cases hwx : w = x
    · rw [hwx]; exact hxY
    · exact hZY w ⟨hw, hwx⟩
  · push Not at hZu
    exfalso
    have hxY : x ∈ Y := by rw [← hZu u hu]; exact hu
    have hzY : z ∈ Y := hcl x hxY z hzV g hg (Or.inr rfl)
    exact hzx (hZu z hzY)

/-- A vertex of a loopless graph whose deletion of an endpoint of an incident edge `e` keeps the
rest connected has an incident edge different from `e`. -/
private theorem exists_other_inc {G : Graph α β} [G.Loopless]
    (h2 : MECD.Meredith.IsVertexConnectedAt G 2) {x : α} (hx : x ∈ V(G)) {e : β}
    (he : G.Inc e x) : ∃ c, c ≠ e ∧ G.Inc c x := by
  by_contra hall
  push Not at hall
  obtain ⟨y, hy⟩ := he
  have hyx : y ≠ x := fun h => Graph.Loopless.not_isLoopAt e x (h ▸ hy)
  obtain ⟨z, hzV, hzx, hzy⟩ : ∃ z ∈ V(G), z ≠ x ∧ z ≠ y := by
    by_contra hcon
    push Not at hcon
    have hsub : V(G) ⊆ {x, y} := fun z hz => by
      by_cases hzx : z = x
      · exact Or.inl hzx
      · exact Or.inr (hcon z hz hzx)
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_pair hyx.symm] at this
    have := h2.1
    omega
  have hyV : y ∈ V(G) := hy.right_mem
  have hc := h2.2 {y} (Set.singleton_subset_iff.mpr hyV) (by simp)
  have hc' : (G.induce (V(G) \ {y})).toSimpleGraph.Connected := hc
  have hxU : x ∈ V(G) \ {y} := ⟨hx, fun h => hyx (Set.mem_singleton_iff.mp h).symm⟩
  have hzU : z ∈ V(G) \ {y} := ⟨hzV, fun h => hzy (Set.mem_singleton_iff.mp h)⟩
  obtain ⟨p⟩ := (Graph.Walk.nonempty_iff_reachable hxU hzU).2 (hc'.preconnected _ _)
  cases p with
  | nil => exact hzx rfl
  | cons c hl q =>
    rw [Graph.induce_isLink] at hl
    have hcx : c = e := by
      by_contra hce
      exact hall c hce ⟨_, hl.1⟩
    have hl1 : G.IsLink e x _ := hcx ▸ hl.1
    rcases hl1.eq_and_eq_or_eq_and_eq hy with ⟨-, h⟩ | ⟨h1, -⟩
    · exact hl.2.2.2 (Set.mem_singleton_iff.mpr h)
    · exact hyx h1.symm

/-- The base graph is connected after deleting no vertex. -/
private theorem all_of_connected {G : Graph α β} {Y : Set α} (hc : (G.induce V(G)).Connected)
    (hYV : Y ⊆ V(G)) {u : α} (hu : u ∈ Y)
    (hcl : ∀ x ∈ Y, ∀ y ∈ V(G), G.Adj x y → y ∈ Y) : V(G) ⊆ Y :=
  fun _ hw => closure_of_connected hYV hc hcl hu hw

/-- Deleting `root x` and `s x` separates the rest of the gadget at `x`. -/
theorem not_isVertexConnectedAt_three [H.Loopless]
    (hKV : ∀ x ∈ V(H), V(R.K x).Finite) {x y : α} (hx : x ∈ V(H)) (hy : y ∈ V(H)) (hxy : x ≠ y)
    (h3 : 3 ≤ V(R.K x).ncard) : ¬ MECD.Meredith.IsVertexConnectedAt R.graph 3 := by
  intro h
  obtain ⟨S, hSdef⟩ : ∃ S : Set (α × W), S = {(x, R.root x), (x, R.s x)} := ⟨_, rfl⟩
  have hne : (x, R.root x) ≠ (x, R.s x) := fun h' => R.root_ne_s x hx (congrArg Prod.snd h')
  have hmemS : ∀ p, p ∈ S ↔ p = (x, R.root x) ∨ p = (x, R.s x) := fun p => by
    rw [hSdef]; rfl
  have hSsub : S ⊆ V(R.graph) := by
    rw [hSdef]
    exact Set.insert_subset_iff.mpr ⟨R.mem_vertexSet.mpr ⟨hx, R.root_mem x hx⟩,
      Set.singleton_subset_iff.mpr (R.mem_vertexSet.mpr ⟨hx, R.s_mem x hx⟩)⟩
  have hScard : S.ncard < 3 := by
    rw [hSdef, Set.ncard_pair hne]; norm_num
  have hc := h.2 S hSsub hScard
  obtain ⟨w, hw, hwr, hws⟩ : ∃ w ∈ V(R.K x), w ≠ R.root x ∧ w ≠ R.s x := by
    by_contra hcon
    push Not at hcon
    have hsub : V(R.K x) ⊆ {R.root x, R.s x} := fun w hw => by
      by_cases hwr : w = R.root x
      · exact Or.inl hwr
      · exact Or.inr (hcon w hw hwr)
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_pair (R.root_ne_s x hx)] at this
    have := hKV x hx
    omega
  have hw' : (x, w) ∈ V(R.graph) \ S := by
    refine ⟨R.mem_vertexSet.mpr ⟨hx, hw⟩, fun hmem => ?_⟩
    rcases (hmemS _).mp hmem with h' | h'
    · exact hwr (congrArg Prod.snd h')
    · exact hws (congrArg Prod.snd h')
  have hBT : {p : α × W | p ∈ V(R.graph) \ S ∧ p.1 = x} ⊆ V(R.graph) \ S := fun p hp => hp.1
  have hcl : ∀ a ∈ {p : α × W | p ∈ V(R.graph) \ S ∧ p.1 = x}, ∀ b ∈ V(R.graph) \ S,
      R.graph.Adj a b → b ∈ {p : α × W | p ∈ V(R.graph) \ S ∧ p.1 = x} := by
    rintro ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb ⟨g, hg⟩
    obtain ⟨haT, ha1⟩ := ha
    have ha1' : a1 = x := ha1
    rcases g with e | ⟨y', f⟩
    · exfalso
      have hm := R.isLink_inl.mp hg
      have hp : a2 = R.port a1 e := hm.2.1
      rw [ha1'] at hp
      rcases R.port_eq_or x e with h | h
      · exact haT.2 ((hmemS _).mpr (Or.inr (Prod.ext ha1' (hp.trans h))))
      · exact haT.2 ((hmemS _).mpr (Or.inl (Prod.ext ha1' (hp.trans h))))
    · have hm := R.isLink_inr.mp hg
      have hb1 : b1 = x := (hm.2.2.1 : b1 = y').trans ((hm.2.1 : a1 = y').symm.trans ha1')
      exact ⟨hb, hb1⟩
  have hu : (x, w) ∈ {p : α × W | p ∈ V(R.graph) \ S ∧ p.1 = x} := ⟨hw', rfl⟩
  have hyT : (y, R.root y) ∈ V(R.graph) \ S := by
    refine ⟨R.mem_vertexSet.mpr ⟨hy, R.root_mem y hy⟩, fun hmem => ?_⟩
    rcases (hmemS _).mp hmem with h' | h'
    · exact hxy (congrArg Prod.fst h').symm
    · exact hxy (congrArg Prod.fst h').symm
  have hfin := closure_of_connected hBT hc hcl hu hyT
  exact hxy hfin.2.symm

/-- The cut of `G` over a cut of `H` has the same number of edges. -/
theorem ncard_edgeBoundary_lift [H.Loopless] (A : Set α) (hA : A ⊆ V(H)) :
    (R.graph.edgeBoundary {p | p.1 ∈ A ∧ p.2 ∈ V(R.K p.1)}).ncard = (H.edgeBoundary A).ncard := by
  have hset : R.graph.edgeBoundary {p | p.1 ∈ A ∧ p.2 ∈ V(R.K p.1)} =
      Sum.inl '' H.edgeBoundary A := by
    ext g
    constructor
    · rintro ⟨u, hu, v, hv, hl⟩
      rcases g with e | ⟨x, f⟩
      · have hl' := R.isLink_inl.mp hl
        exact ⟨e, ⟨u.1, hu.1, v.1, fun hvA => hv ⟨hvA, (R.mem_vertexSet.mp hl.right_mem).2⟩,
          hl'.1⟩, rfl⟩
      · obtain ⟨-, h1, h2, -⟩ := R.isLink_inr.mp hl
        exact (hv ⟨by rw [h2, ← h1]; exact hu.1, (R.mem_vertexSet.mp hl.right_mem).2⟩).elim
    · rintro ⟨e, ⟨a, ha, b, hb, hl⟩, rfl⟩
      exact ⟨(a, R.port a e), ⟨ha, R.port_mem (hA ha) e⟩, (b, R.port b e),
        fun hbA => hb hbA.1, R.isLink_inl.mpr ⟨hl, rfl, rfl⟩⟩
  rw [hset, Set.ncard_image_of_injective _ Sum.inl_injective]

/-! ### Vertex connectivity of the replaced graph -/

theorem isVertexConnectedAt_two [H.Loopless] (hV : V(H).Finite)
    (h2 : MECD.Meredith.IsVertexConnectedAt H 2)
    (hKV : ∀ x ∈ V(H), V(R.K x).Finite) (hK : ∀ x ∈ V(H), (R.K x).Connected)
    (hKd : ∀ x ∈ V(H), ∀ v ∈ V(R.K x), ((R.K x).induce (V(R.K x) \ {v})).Connected) :
    MECD.Meredith.IsVertexConnectedAt R.graph 2 := by
  have hGV : V(R.graph).Finite := graph_finite_vertices R hV hKV
  have hcard : 2 < V(R.graph).ncard := by
    have hinj : V(H).ncard ≤ V(R.graph).ncard :=
      Set.ncard_le_ncard_of_injOn (fun x => (x, R.root x))
        (fun x hx => R.mem_vertexSet.mpr ⟨hx, R.root_mem x hx⟩)
        (fun x _ y _ hxy => (Prod.mk.inj hxy).1) hGV
    have := h2.1
    omega
  refine ⟨hcard, ?_⟩
  intro S hS hSc
  have hSf : S.Finite := hGV.subset hS
  have hTne : (V(R.graph) \ S).Nonempty := by
    by_contra hcon
    have hsub : V(R.graph) ⊆ S := fun p hp => by
      by_contra hpS
      exact hcon ⟨p, hp, hpS⟩
    have := Set.ncard_le_ncard hsub hSf
    omega
  have hsubS : ∀ a ∈ S, ∀ b ∈ S, a = b := by
    intro a ha b hb
    by_contra hne
    have hpair : ({a, b} : Set (α × W)) ⊆ S :=
      Set.insert_subset_iff.mpr ⟨ha, Set.singleton_subset_iff.mpr hb⟩
    have := Set.ncard_le_ncard hpair hSf
    rw [Set.ncard_pair hne] at this
    omega
  -- the fibres of `S` are connected after deleting the removed vertex
  have hfib : ∀ y ∈ V(H), ((R.K y).induce (V(R.K y) \ {v | (y, v) ∈ S})).Connected := by
    intro y hy
    by_cases hS0 : S = ∅
    · simpa [hS0] using hK y hy
    · obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr hS0
      have hSeq : S = {p} :=
        Set.eq_singleton_iff_unique_mem.mpr ⟨hp, fun b hb => hsubS b hb p hp⟩
      obtain ⟨x, v⟩ := p
      have hxv : x ∈ V(H) ∧ v ∈ V(R.K x) := R.mem_vertexSet.mp (hS hp)
      by_cases hyx : y = x
      · have hset : {w | (y, w) ∈ S} = {v} := by
          ext w; simp [hSeq, hyx]
        rw [hset]
        exact hKd y hy v (by rw [hyx]; exact hxv.2)
      · have hset : {w | (y, w) ∈ S} = ∅ := by
          ext w; simp [hSeq, hyx]
        rw [hset, Set.sdiff_empty, Graph.induce_vertexSet]
        exact hK y hy
  refine connected_of_closed hTne ?_
  intro B hBT u hu hcl w hw
  have hfst : ∀ p ∈ V(R.graph) \ S, p.1 ∈ V(H) := fun p hp => (R.mem_vertexSet.mp hp.1).1
  have hFF : ∀ y ∈ V(H), ∀ w₁ w₂ : W, (y, w₁) ∈ B → (y, w₂) ∈ V(R.graph) \ S → (y, w₂) ∈ B :=
    fun y hy w₁ w₂ h₁ h₂ => fibre_closed R hy (hfib y hy) hBT hcl h₁ h₂
  have hYC : ∀ a b : α, ∀ c : β, H.IsLink c a b → (a, R.port a c) ∈ V(R.graph) \ S →
      (b, R.port b c) ∈ V(R.graph) \ S → (∃ w₁, (a, w₁) ∈ B) → ∃ w₁, (b, w₁) ∈ B := by
    rintro a b c hl ha hb ⟨w₁, hw₁⟩
    have hab : (a, R.port a c) ∈ B := hFF a hl.left_mem w₁ _ hw₁ ha
    exact ⟨R.port b c, hcl _ hab _ hb ⟨Sum.inl c, R.isLink_inl.mpr ⟨hl, rfl, rfl⟩⟩⟩
  have hYV : {y | ∃ w₁, (y, w₁) ∈ B} ⊆ V(H) := by
    rintro y ⟨w₁, hw₁⟩
    exact hfst _ (hBT hw₁)
  have hu' : u.1 ∈ {y | ∃ w₁, (y, w₁) ∈ B} := ⟨u.2, hu⟩
  have hall : V(H) ⊆ {y | ∃ w₁, (y, w₁) ∈ B} := by
    by_cases hS0 : S = ∅
    · have hT0 : ∀ a ∈ V(H), ∀ c : β, (a, R.port a c) ∈ V(R.graph) \ S := fun a ha c =>
        ⟨R.mem_vertexSet.mpr ⟨ha, R.port_mem ha c⟩, by simp [hS0]⟩
      have hc : (H.induce V(H)).Connected := by
        simpa using h2.2 ∅ (Set.empty_subset _) (by simp)
      refine all_of_connected hc hYV hu' ?_
      rintro a ha b _ ⟨c, hl⟩
      exact hYC a b c hl (hT0 a hl.left_mem c) (hT0 b hl.right_mem c) ha
    · obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr hS0
      have hSeq : S = {p} :=
        Set.eq_singleton_iff_unique_mem.mpr ⟨hp, fun b hb => hsubS b hb p hp⟩
      obtain ⟨x, v⟩ := p
      obtain ⟨hx, hv⟩ : x ∈ V(H) ∧ v ∈ V(R.K x) := R.mem_vertexSet.mp (hS hp)
      have hmemT : ∀ a ∈ V(H), ∀ c : β, ¬ (a = x ∧ R.port a c = v) →
          (a, R.port a c) ∈ V(R.graph) \ S := by
        intro a ha c hne
        refine ⟨R.mem_vertexSet.mpr ⟨ha, R.port_mem ha c⟩, fun hmem => ?_⟩
        rw [hSeq, Set.mem_singleton_iff] at hmem
        exact hne (Prod.mk.inj hmem)
      have hZ : (H.induce (V(H) \ {x})).Connected :=
        h2.2 {x} (Set.singleton_subset_iff.mpr hx) (by simp)
      by_cases hvr : v = R.root x
      · subst hvr
        obtain ⟨z, hz⟩ := R.mark_inc x hx
        refine all_of_removed hZ hz hYV hu' ?_
        rintro a ha b _ c hl hab
        exact hYC a b c hl
          (hmemT a hl.left_mem c (not_port_root R hx (hab.imp (fun h => h.1) id)))
          (hmemT b hl.right_mem c (not_port_root R hx (hab.imp (fun h => h.2) id))) ha
      · by_cases hvs : v = R.s x
        · subst hvs
          obtain ⟨c0, hc0, hinc⟩ := exists_other_inc h2 hx (R.mark_inc x hx)
          obtain ⟨z, hz⟩ := hinc
          refine all_of_removed hZ hz hYV hu' ?_
          rintro a ha b _ c hl hab
          have hcne : c = c0 → c ≠ R.mark x := fun h => by rw [h]; exact hc0
          exact hYC a b c hl
            (hmemT a hl.left_mem c (not_port_s R hx (hab.imp (fun h => h.1) hcne)))
            (hmemT b hl.right_mem c (not_port_s R hx (hab.imp (fun h => h.2) hcne))) ha
        · have hc : (H.induce V(H)).Connected := by
            simpa using h2.2 ∅ (Set.empty_subset _) (by simp)
          refine all_of_connected hc hYV hu' ?_
          rintro a ha b _ ⟨c, hl⟩
          refine hYC a b c hl (hmemT a hl.left_mem c ?_) (hmemT b hl.right_mem c ?_) ha
          · rintro ⟨hax, hp'⟩
            rw [hax] at hp'
            rcases R.port_eq_or x c with h | h
            · rw [h] at hp'; exact hvs hp'.symm
            · rw [h] at hp'; exact hvr hp'.symm
          · rintro ⟨hbx, hp'⟩
            rw [hbx] at hp'
            rcases R.port_eq_or x c with h | h
            · rw [h] at hp'; exact hvs hp'.symm
            · rw [h] at hp'; exact hvr hp'.symm
  obtain ⟨w₀, hw₀⟩ := hall (hfst w hw)
  exact hFF w.1 (hfst w hw) w₀ w.2 hw₀ hw

/-- The edge connectivity of the replaced graph (paper `thm:index-transfer`). -/
theorem isEdgeConnectivity [H.Loopless] (hV : V(H).Finite) (hE : E(H).Finite) {k g l d : ℕ}
    (r : α → ℕ) (hr : ∀ x ∈ V(H), r x < k) (hr2 : ∀ x ∈ V(H), 2 ≤ r x)
    (hd : ∀ x ∈ V(H), H.degree x = 2 * r x)
    (hK : ∀ x ∈ V(H), GadgetCore (R.K x) (R.root x) (R.s x) k (r x) g)
    (hreg : ∀ p ∈ V(R.graph), R.graph.degree p = 2 * k)
    (hmax : ∀ x ∈ V(H), H.degree x ≤ d) (hatt : ∃ x ∈ V(H), H.degree x = d)
    (hl : IsEdgeConnectivity H l) :
    IsEdgeConnectivity R.graph (min l (2 * k - d + 2)) := by
  unfold IsEdgeConnectivity at hl ⊢
  obtain ⟨x0, hx0, hd0⟩ := hatt
  have hGV : V(R.graph).Finite :=
    graph_finite_vertices R hV (fun x hx => (hK x hx).finite_vertices)
  have hGE : E(R.graph).Finite :=
    graph_finite_edges R hV hE (fun x hx => (hK x hx).finite_edges)
  have hGL : R.graph.Loopless := graph_loopless R (fun x hx => by
    have := (hK x hx).simple
    infer_instance)
  have := hGL
  -- every edge set of a vertex set of `G` has an even boundary, since all degrees are `2k`
  have hpar : ∀ S : Set (α × W), S ⊆ V(R.graph) → Even (R.graph.edgeBoundary S).ncard := by
    intro S hS
    have hSf : S.Finite := hGV.subset hS
    have hsum : ∑ v ∈ hSf.toFinset, R.graph.degree v = ∑ v ∈ hSf.toFinset, 2 * k :=
      Finset.sum_congr rfl (fun v hv => hreg v (hS ((Set.Finite.mem_toFinset hSf).1 hv)))
    have h := sum_degree_eq_two_mul_inner_add_boundary R.graph hGE hSf
    rw [hsum, Finset.sum_const, smul_eq_mul] at h
    have h' : 2 * (hSf.toFinset.card * k) =
        2 * (R.graph.innerEdges S).ncard + (R.graph.edgeBoundary S).ncard := by
      exact (Nat.mul_left_comm _ 2 k).symm.trans h
    rw [Nat.even_iff]
    generalize hSf.toFinset.card * k = m at h'
    omega
  have hd_lt : d < 2 * k := by
    have h1 := hd x0 hx0
    have h2 := hr x0 hx0
    omega
  have hd_ge : 4 ≤ d := by
    have h1 := hd x0 hx0
    have h2 := hr2 x0 hx0
    omega
  refine ⟨?_, ?_⟩
  · intro S hS hSne hSc
    by_cases h1 : ∃ x ∈ V(H), ∃ w ∈ V(R.K x), ∃ w' ∈ V(R.K x), (x, w) ∈ S ∧ (x, w') ∉ S
    · -- the cut splits a gadget
      obtain ⟨x, hx, w, hw, w', hw', hwS, hw'S⟩ := h1
      have hcut := (hK x hx).cut {v | (x, v) ∈ S} w hw w' hw' hwS hw'S
      have hsub : (fun f : F => (Sum.inr (x, f) : β ⊕ (α × F))) ''
          (R.K x).edgeBoundary {v | (x, v) ∈ S} ⊆ R.graph.edgeBoundary S := by
        rintro _ ⟨f, ⟨p, hp, q, hq, hf⟩, rfl⟩
        exact ⟨(x, p), hp, (x, q), hq, R.isLink_inr.mpr ⟨hx, rfl, rfl, hf⟩⟩
      have himg := Set.ncard_image_of_injective ((R.K x).edgeBoundary {v | (x, v) ∈ S})
        (f := fun f : F => (Sum.inr (x, f) : β ⊕ (α × F)))
        (fun a b hab => (Prod.mk.inj (Sum.inr_injective hab)).2)
      have hle := Set.ncard_le_ncard hsub (hGE.subset (Graph.edgeBoundary_subset S))
      obtain ⟨c, hc⟩ := hpar S hS
      have hdx := hd x hx
      have hmx := hmax x hx
      have hrx := hr x hx
      omega
    · -- every gadget is inside `S` or disjoint from `S`
      have huni : ∀ x ∈ V(H), ∀ w ∈ V(R.K x), w ≠ R.root x →
          ((x, w) ∈ S ↔ (x, R.root x) ∈ S) := by
        intro x hx w hw _
        by_contra hne
        have hroot := R.root_mem x hx
        rcases (show ((x, w) ∈ S ∧ (x, R.root x) ∉ S) ∨ ((x, R.root x) ∈ S ∧ (x, w) ∉ S) by tauto)
          with h | h
        · exact h1 ⟨x, hx, w, hw, _, hroot, h.1, h.2⟩
        · exact h1 ⟨x, hx, _, hroot, w, hw, h.1, h.2⟩
      obtain ⟨A, hAdef⟩ : ∃ A : Set α, A = {x | (x, R.root x) ∈ S} := ⟨_, rfl⟩
      have hAV : A ⊆ V(H) := by
        intro a ha
        rw [hAdef] at ha
        exact (R.mem_vertexSet.mp (hS ha)).1
      have hmemA : ∀ p ∈ V(R.graph), p ∈ S ↔ p.1 ∈ A := by
        rintro ⟨a, b⟩ hp
        have hp' := R.mem_vertexSet.mp hp
        rw [hAdef]
        show (a, b) ∈ S ↔ (a, R.root a) ∈ S
        by_cases hbr : b = R.root a
        · rw [hbr]
        · exact huni a hp'.1 b hp'.2 hbr
      have hSeq : S = {p | p.1 ∈ A ∧ p.2 ∈ V(R.K p.1)} := by
        ext p
        constructor
        · intro hp
          exact ⟨(hmemA p (hS hp)).1 hp, (R.mem_vertexSet.mp (hS hp)).2⟩
        · rintro ⟨hA, hb⟩
          exact (hmemA p (R.mem_vertexSet.mpr ⟨hAV hA, hb⟩)).2 hA
      have hAne : A.Nonempty := by
        obtain ⟨p, hp⟩ := hSne
        exact ⟨p.1, (hmemA p (hS hp)).1 hp⟩
      have hcompl : (V(H) \ A).Nonempty := by
        obtain ⟨q, hq⟩ := hSc
        exact ⟨q.1, (R.mem_vertexSet.mp hq.1).1, fun hqA => hq.2 ((hmemA q hq.1).2 hqA)⟩
      have hcardEq : (R.graph.edgeBoundary S).ncard = (H.edgeBoundary A).ncard := by
        rw [hSeq]
        exact ncard_edgeBoundary_lift R A hAV
      have hl1 := hl.1 A hAV hAne hcompl
      omega
  · by_cases hlle : l ≤ 2 * k - d + 2
    · rw [min_eq_left hlle]
      obtain ⟨A, hAne, hAsub, hAcard⟩ := hl.2
      have hAV : A ⊆ V(H) := hAsub.subset
      refine ⟨{p | p.1 ∈ A ∧ p.2 ∈ V(R.K p.1)}, ?_, ?_, ?_⟩
      · obtain ⟨a, ha⟩ := hAne
        exact ⟨(a, R.root a), ha, R.root_mem a (hAV ha)⟩
      · refine Set.ssubset_iff_subset_ne.mpr ⟨fun p hp => R.mem_vertexSet.mpr ⟨hAV hp.1, hp.2⟩,
          fun heq => ?_⟩
        obtain ⟨z, hzV, hzA⟩ := Set.exists_of_ssubset hAsub
        have hz : (z, R.root z) ∈ V(R.graph) := R.mem_vertexSet.mpr ⟨hzV, R.root_mem z hzV⟩
        rw [← heq] at hz
        exact hzA hz.1
      · rw [ncard_edgeBoundary_lift R A hAV, hAcard]
    · have hmin : min l (2 * k - d + 2) = 2 * k - d + 2 := min_eq_right (by omega)
      rw [hmin]
      have hxmem : (x0, R.root x0) ∈ R.fibre x0 := ⟨rfl, R.root_mem x0 hx0⟩
      have he0 : Sum.inl (R.mark x0) ∈ R.graph.edgeBoundary (R.fibre x0) :=
        (R.mem_edgeBoundary_fibre hx0).mpr ⟨R.mark x0, rfl, R.mark_inc x0 hx0⟩
      have hb := MECD.Section8.gadget_boundary (G := R.graph) hGE hxmem
        (fun f u v hl hu hv => R.fibre_exceptional hx0 f u v hl hu hv) he0
      rw [hreg (x0, R.root x0) (R.mem_vertexSet.mpr ⟨hx0, R.root_mem x0 hx0⟩)] at hb
      have hfib := R.ncard_edgeBoundary_fibre hx0
      have hsub : R.fibre x0 \ {(x0, R.root x0)} ⊆ V(R.graph) :=
        fun p hp => fibre_subset R hx0 hp.1
      refine ⟨R.fibre x0 \ {(x0, R.root x0)},
        ⟨(x0, R.s x0), ⟨rfl, R.s_mem x0 hx0⟩,
          fun h => R.root_ne_s x0 hx0 (congrArg Prod.snd (Set.mem_singleton_iff.mp h)).symm⟩,
        ?_, ?_⟩
      · refine Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => ?_⟩
        have hmem : (x0, R.root x0) ∈ V(R.graph) :=
          R.mem_vertexSet.mpr ⟨hx0, R.root_mem x0 hx0⟩
        rw [← heq] at hmem
        exact hmem.2 (Set.mem_singleton _)
      · omega

end MECD.Section8.Gadgets
