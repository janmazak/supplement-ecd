module

public import Cubic.Multigraph.WalkAlternation
public import Cubic.Multigraph.Walk
public import Cubic.Multigraph.CycleIncidence
public import Cubic.Multigraph.Cycles.Veblen
public import Cubic.Multigraph.Decomposition
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Group.Nat.Even

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
Shared-library candidates proved by E2b: edge-class pairings and colourings as predicates on
multigraphs, and walk lemmas (splitting a walk at a vertex, parity of alternating walks,
distinct departure vertices of closed walks with few incident edges).
Consumer-local; the helper lemmas are private and do not depend on other consumer modules.
-/

namespace Graph

open scoped Classical

variable {α β : Type*}

/-! Definitions. -/

/-- A class pairing of the finite edge set `S`: `g` assigns a class and `s` a side to every
edge. Two distinct edges of `S` sharing a vertex never agree in both class and side, and every
edge of `S` at a vertex has a partner of the same class and opposite side at that vertex. -/
def IsClassPairing {ι : Type*} (G : Graph α β) (S : Finset β) (g : β → ι) (s : β → Bool) :
    Prop :=
  (∀ (v : α) (e f : β), e ∈ S → f ∈ S → G.Inc e v → G.Inc f v → g e = g f → s e = s f → e = f) ∧
  (∀ (v : α) (e : β), e ∈ S → G.Inc e v → ∃ f ∈ S, G.Inc f v ∧ g f = g e ∧ s f ≠ s e)

variable {G : Graph α β}

/-! ## Cycles and even cycle decompositions of class pairings (S2, S3)

For a class pairing `(g, s)` of `S`, the edges of one class at a vertex have at most one edge per
side, and both sides when present. Each class is therefore a disjoint union of alternating even
elementary cycles; `Graph.IsClassPairing.exists_evenCycleDecomposition` assembles them. -/

section ClassPairing

variable {ι : Type*}

/-- Two distinct edges of a class pairing that meet a common vertex with the same class have
opposite sides. -/
theorem IsClassPairing.side_ne {S : Finset β} {g : β → ι} {s : β → Bool}
    (hP : G.IsClassPairing S g s) {v : α} {e f : β} (he : e ∈ S) (hf : f ∈ S)
    (hve : G.Inc e v) (hvf : G.Inc f v) (hgef : g e = g f) (hef : e ≠ f) : s e ≠ s f :=
  fun hs => hef (hP.1 v e f he hf hve hvf hgef hs)

/-- The two ends of a link in a loopless multigraph are distinct. -/
theorem link_ne_of_loopless [G.Loopless] {e : β} {x z : α} (h : G.IsLink e x z) : x ≠ z := by
  intro hxz
  subst hxz
  exact Graph.Loopless.not_isLoopAt e x h

/-- A walk without edges has equal ends. -/
theorem Walk.eq_of_edges_eq_nil {x y : α} (p : G.Walk x y) (h : p.edges = []) : x = y := by
  cases p with
  | nil _ => rfl
  | cons e hl q => simp [Graph.Walk.edges] at h

/-- The first edge of a walk is incident to the start of the walk. -/
theorem Walk.inc_of_edges_head? {x y : α} (p : G.Walk x y) {f : β}
    (hf : p.edges.head? = some f) : G.Inc f x := by
  cases p with
  | nil u => simp [Graph.Walk.edges] at hf
  | cons e hl q =>
    simp only [Graph.Walk.edges, List.head?_cons, Option.some.injEq] at hf
    subst hf
    exact hl.inc_left

/-- The last edge of a walk is incident to the end of the walk. -/
theorem Walk.inc_of_edges_getLast? {x y : α} (p : G.Walk x y) {g' : β}
    (hg : p.edges.getLast? = some g') : G.Inc g' y := by
  induction p with
  | nil u => simp [Graph.Walk.edges] at hg
  | @cons a b c e hl q ih =>
    rw [Graph.Walk.edges_cons, List.getLast?_cons] at hg
    cases hq : q.edges.getLast? with
    | none =>
      rw [hq] at hg
      have hqe : q.edges = [] := List.getLast?_eq_none_iff.mp hq
      have hbc : b = c := Graph.Walk.eq_of_edges_eq_nil q hqe
      have hge : e = g' := by simpa using hg
      subst hbc
      subst hge
      exact hl.inc_right
    | some g'' =>
      rw [hq] at hg
      have hgg : g'' = g' := by simpa using hg
      subst hgg
      exact ih hq

/-- A departure vertex of a walk is incident to an edge of the walk. -/
theorem Walk.exists_inc_of_mem_tails {x y : α} (p : G.Walk x y) {v : α} (hv : v ∈ p.tails) :
    ∃ e ∈ p.edges, G.Inc e v := by
  induction p with
  | nil u => simp [Graph.Walk.tails] at hv
  | @cons a b c e hl q ih =>
    simp only [Graph.Walk.tails, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨e, by simp [Graph.Walk.edges], hl.inc_left⟩
    · obtain ⟨f, hf, hinc⟩ := ih hv
      exact ⟨f, by simp [Graph.Walk.edges, hf], hinc⟩

/-- An edge traversed by a walk has an endpoint. -/
theorem Walk.exists_inc_of_mem_edges {x y : α} (p : G.Walk x y) {e : β}
    (he : e ∈ p.edges) : ∃ z, G.Inc e z := by
  induction p with
  | nil u => simp [Graph.Walk.edges] at he
  | @cons a b c f hl q ih =>
    simp only [Graph.Walk.edges, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨a, hl.inc_left⟩
    · exact ih he

/-- Every endpoint of an edge traversed by a walk is a vertex of the walk. -/
theorem Walk.mem_vertices_of_inc {x y : α} (p : G.Walk x y) {e : β} {z : α}
    (he : e ∈ p.edges) (hinc : G.Inc e z) : z ∈ p.vertices := by
  induction p with
  | nil u => simp [Graph.Walk.edges] at he
  | @cons a b c f hl q ih =>
    simp only [Graph.Walk.edges, List.mem_cons] at he
    rcases he with rfl | he
    · rcases hinc.eq_or_eq_of_isLink hl with rfl | rfl
      · exact Graph.Walk.start_mem_vertices _
      · exact List.mem_cons_of_mem _ (Graph.Walk.start_mem_vertices q)
    · exact List.mem_cons_of_mem _ (ih he)

/-- An endpoint of an edge of an elementary cycle lies in the vertex support of the cycle. -/
theorem Walk.Cycle.mem_vertexSupport_of_inc (C : Graph.Walk.Cycle (G := G)) {e : β} {z : α}
    (he : e ∈ C.walk.edges) (hinc : G.Inc e z) : z ∈ C.vertexSupport := by
  have h1 := Graph.Walk.mem_vertices_of_inc C.walk he hinc
  rw [vertices_eq_tails_append] at h1
  rcases List.mem_append.mp h1 with h | h
  · exact C.mem_vertexSupport_of_mem_tails h
  · rw [List.mem_singleton] at h
    rw [h]
    exact Graph.Walk.Cycle.base_mem_vertexSupport C

/-- A closed walk in a loopless multigraph is not a single edge. -/
theorem Walk.false_of_edges_singleton [G.Loopless] {y : α} (r : G.Walk y y) {e : β}
    (h : r.edges = [e]) : False := by
  cases r with
  | nil _ => simp [Graph.Walk.edges] at h
  | cons f hl q =>
    simp only [Graph.Walk.edges, List.cons.injEq] at h
    obtain ⟨-, hq⟩ := h
    have hm := Graph.Walk.eq_of_edges_eq_nil q hq
    exact link_ne_of_loopless hl hm.symm

/-- In a nodup list, the number of entries equal to a member is one. -/
private theorem countP_eq_one_of_nodup_mem {l : List α} (hl : l.Nodup) {v : α} (hv : v ∈ l) :
    l.countP (fun u => decide (v = u)) = 1 := by
  induction l with
  | nil => simp at hv
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.countP_cons]
    rcases List.mem_cons.mp hv with rfl | hv'
    · have hnot : v ∉ l := hl.1
      have hz : l.countP (fun u => decide (v = u)) = 0 :=
        List.countP_eq_zero.mpr (fun u hu => by
          have : v ≠ u := fun h => hnot (h ▸ hu)
          simpa using this)
      simp [hz]
    · have hva : v ≠ a := fun h => hl.1 (h ▸ hv')
      rw [ih hl.2 hv']
      simp [hva]

/-- Consecutive edges of a trail inside a class pairing have opposite sides. -/
theorem IsClassPairing.isChain_edges {S : Finset β} {g : β → ι} {s : β → Bool}
    (hP : G.IsClassPairing S g s) {c : ι} {x y : α} (p : G.Walk x y) (hnd : p.edges.Nodup)
    (hH : ∀ e ∈ p.edges, e ∈ S ∧ g e = c) : p.edges.IsChain (fun e f => s e ≠ s f) := by
  induction p with
  | nil u => simp
  | @cons a b c' e hl q ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hH' : ∀ f ∈ q.edges, f ∈ S ∧ g f = c := fun f hf =>
      hH f (by simp [Graph.Walk.edges, hf])
    rw [Graph.Walk.edges_cons, List.isChain_cons]
    refine ⟨fun f hf => ?_, ih hnd'.2 hH'⟩
    have hfq : f ∈ q.edges := List.mem_of_mem_head? hf
    have hinc : G.Inc f b := Graph.Walk.inc_of_edges_head? q (Option.mem_def.mp hf)
    have hfne : e ≠ f := fun h => hnd'.1 (h ▸ hfq)
    exact hP.side_ne (hH e (by simp [Graph.Walk.edges])).1 (hH' f hfq).1 hl.inc_right hinc
      ((hH e (by simp [Graph.Walk.edges])).2.trans (hH' f hfq).2.symm) hfne

/-- If the last edge of a walk is `g'` and an edge `e ≠ g'` of it is incident to the end of the
walk, the walk splits into a prefix and a nonempty closed walk at its end. -/
theorem Walk.exists_closed_suffix {x y : α} (p : G.Walk x y) {g' e : β}
    (hg : p.edges.getLast? = some g') (he : e ∈ p.edges) (hinc : G.Inc e y) (hne : e ≠ g') :
    ∃ (q : G.Walk x y) (r : G.Walk y y), p.edges = q.edges ++ r.edges ∧ r.edges ≠ [] := by
  induction p with
  | nil u => simp [Graph.Walk.edges] at he
  | @cons a b c f hl q ih =>
    simp only [Graph.Walk.edges, List.mem_cons] at he
    rcases he with rfl | he
    · rcases hinc.eq_or_eq_of_isLink hl with rfl | rfl
      · exact ⟨Graph.Walk.nil _, Graph.Walk.cons _ hl q, by simp [Graph.Walk.edges],
          by simp [Graph.Walk.edges]⟩
      · refine ⟨Graph.Walk.cons _ hl (Graph.Walk.nil _), q, by simp [Graph.Walk.edges], ?_⟩
        intro hq
        rw [Graph.Walk.edges_cons, hq] at hg
        exact hne (by simpa using hg)
    · have hq0 : q.edges ≠ [] := List.ne_nil_of_mem he
      have hg' : q.edges.getLast? = some g' := by
        rw [Graph.Walk.edges_cons, List.getLast?_cons_of_ne_nil hq0] at hg
        exact hg
      obtain ⟨q', r, hsplit, hr⟩ := ih hg' he hinc
      exact ⟨Graph.Walk.cons _ hl q', r, by simp [Graph.Walk.edges, hsplit], hr⟩

/-- A nonempty list whose first and last entries are both `e` and which is nodup is `[e]`. -/
private theorem eq_singleton_of_head_last {l : List β} (hl : l.Nodup) {e : β}
    (he : l.head? = some e) (hg : l.getLast? = some e) : l = [e] := by
  obtain ⟨L, rfl⟩ : ∃ L, l = e :: L := ⟨_, List.eq_cons_of_mem_head? (Option.mem_def.mpr he)⟩
  cases L with
  | nil => rfl
  | cons a L' =>
    rw [List.getLast?_cons_of_ne_nil (by simp)] at hg
    have hemem : e ∈ a :: L' := List.mem_of_mem_getLast? (Option.mem_def.mpr hg)
    exact absurd hemem (List.nodup_cons.mp hl).1

/-- In a closed trail inside a class pairing, the first and last edges have opposite sides, and
more generally the trail has even length. -/
theorem IsClassPairing.even_of_closed [G.Loopless] {S : Finset β} {g : β → ι}
    {s : β → Bool} (hP : G.IsClassPairing S g s) {c : ι} {y : α} (r : G.Walk y y)
    (hne : r.edges ≠ []) (hnd : r.edges.Nodup) (hH : ∀ e ∈ r.edges, e ∈ S ∧ g e = c) :
    Even r.length := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (List.isSome_head?.mpr hne)
  obtain ⟨gl, hgl⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne)
  have hmem_e : e ∈ r.edges := List.mem_of_mem_head? (Option.mem_def.mpr he)
  have hmem_g : gl ∈ r.edges := List.mem_of_mem_getLast? (Option.mem_def.mpr hgl)
  have hne_eg : e ≠ gl := by
    intro heg
    subst heg
    exact Graph.Walk.false_of_edges_singleton r (eq_singleton_of_head_last hnd he hgl)
  have hs : s e ≠ s gl := hP.side_ne (hH e hmem_e).1 (hH gl hmem_g).1
    (Graph.Walk.inc_of_edges_head? r he) (Graph.Walk.inc_of_edges_getLast? r hgl)
    ((hH e hmem_e).2.trans (hH gl hmem_g).2.symm) hne_eg
  exact (Graph.Walk.alt_even r s (hP.isChain_edges r hnd hH) e gl he hgl).mpr hs

/-- A closed trail inside a class pairing has no repeated departure vertex. -/
theorem IsClassPairing.tails_nodup_closed [G.Loopless] {S : Finset β} {g : β → ι}
    {s : β → Bool} (hP : G.IsClassPairing S g s) {c : ι} {y : α} (r : G.Walk y y)
    (hnd : r.edges.Nodup) (hH : ∀ e ∈ r.edges, e ∈ S ∧ g e = c) : r.tails.Nodup := by
  refine Graph.Walk.tails_nodup_of_closed r hnd (fun v => ?_)
  have hFnd : (r.edges.filter (fun e => decide (G.Inc e v))).Nodup := List.Nodup.filter _ hnd
  have hmapnd : ((r.edges.filter (fun e => decide (G.Inc e v))).map s).Nodup := by
    apply List.Nodup.map_on _ hFnd
    intro e he f hf hsef
    rw [List.mem_filter] at he hf
    exact hP.1 v e f (hH e he.1).1 (hH f hf.1).1 (by simpa using he.2) (by simpa using hf.2)
      ((hH e he.1).2.trans (hH f hf.1).2.symm) hsef
  have hlen := hmapnd.length_le_card
  simpa [Fintype.card_bool] using hlen

/-- A two-regular walk: each closed elementary cycle has two distinct edges at each vertex of its
vertex support. -/
theorem Walk.Cycle.exists_two_inc [G.Loopless] (C : Graph.Walk.Cycle (G := G)) {v : α}
    (hv : v ∈ C.vertexSupport) :
    ∃ a b : β, a ∈ C.walk.edges ∧ b ∈ C.walk.edges ∧ a ≠ b ∧ G.Inc a v ∧ G.Inc b v := by
  have hnl : ∀ {e : β} {x z : α}, G.IsLink e x z → x ≠ z := fun h => link_ne_of_loopless h
  have hcount := countP_incident_closed hnl C.walk v
  have hone := countP_eq_one_of_nodup_mem C.simple (show v ∈ C.walk.tails by simpa [Graph.Walk.Cycle.vertexSupport_eq_tails] using hv)
  have hlen : (C.walk.edges.filter (fun e => decide (G.Inc e v))).length = 2 := by
    rw [← List.countP_eq_length_filter, hcount, hone]
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen
  have hnd := List.Nodup.filter (fun e => decide (G.Inc e v)) C.trail
  rw [hab] at hnd
  have ha : a ∈ C.walk.edges.filter (fun e => decide (G.Inc e v)) := by rw [hab]; simp
  have hb : b ∈ C.walk.edges.filter (fun e => decide (G.Inc e v)) := by rw [hab]; simp
  rw [List.mem_filter] at ha hb
  refine ⟨a, b, ha.1, hb.1, ?_, by simpa using ha.2, by simpa using hb.2⟩
  intro h
  subst h
  simp at hnd

/-- A class-`c` edge of `S` at a vertex of a cycle of class `c` already lies on the cycle. -/
theorem IsClassPairing.mem_of_cycle [G.Loopless] {S : Finset β} {g : β → ι} {s : β → Bool}
    (hP : G.IsClassPairing S g s) {c : ι} (C : Graph.Walk.Cycle (G := G))
    (hC : ∀ e ∈ C.walk.edges, e ∈ S ∧ g e = c) {v : α} (hv : v ∈ C.vertexSupport)
    {f : β} (hfS : f ∈ S) (hfc : g f = c) (hfv : G.Inc f v) : f ∈ C.walk.edges := by
  obtain ⟨a, b, ha, hb, hab, hia, hib⟩ := C.exists_two_inc hv
  have key : ∀ x y z : Bool, y ≠ z → x = y ∨ x = z := by decide
  have hsab : s a ≠ s b := hP.side_ne (hC a ha).1 (hC b hb).1 hia hib
    ((hC a ha).2.trans (hC b hb).2.symm) hab
  rcases key (s f) (s a) (s b) hsab with h | h
  · have hfa : f = a := hP.1 v f a hfS (hC a ha).1 hfv hia (hfc.trans (hC a ha).2.symm) h
    rw [hfa]
    exact ha
  · have hfb : f = b := hP.1 v f b hfS (hC b hb).1 hfv hib (hfc.trans (hC b hb).2.symm) h
    rw [hfb]
    exact hb

/-- Removing the edges of an elementary cycle of class `c` leaves a class pairing. -/
theorem IsClassPairing.filter_cycle [G.Loopless] {S : Finset β} {g : β → ι} {s : β → Bool}
    (hP : G.IsClassPairing S g s) {c : ι} (C : Graph.Walk.Cycle (G := G))
    (hC : ∀ e ∈ C.walk.edges, e ∈ S ∧ g e = c) :
    G.IsClassPairing (S.filter (fun e => e ∉ C.walk.edges)) g s := by
  refine ⟨fun v e f he hf hve hvf hgef hsef => ?_, fun v e he hve => ?_⟩
  · exact hP.1 v e f (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hf).1 hve hvf hgef hsef
  · obtain ⟨f, hfS, hfv, hfg, hfs⟩ := hP.2 v e (Finset.mem_filter.mp he).1 hve
    refine ⟨f, Finset.mem_filter.mpr ⟨hfS, fun hfC => (Finset.mem_filter.mp he).2 ?_⟩, hfv, hfg,
      hfs⟩
    have hec : g e = c := hfg.symm.trans (hC f hfC).2
    exact hP.mem_of_cycle C hC (C.mem_vertexSupport_of_inc hfC hfv) (Finset.mem_filter.mp he).1
      hec hve

/-- A nonempty class pairing contains a closed trail, by extending a maximal open trail. -/
theorem IsClassPairing.exists_closed_trail_aux {S : Finset β} {g : β → ι}
    {s : β → Bool} (hP : G.IsClassPairing S g s) (c : ι) :
    ∀ (n : ℕ) {x y : α} (p : G.Walk x y), S.card - p.length = n → p.edges ≠ [] →
      p.edges.Nodup → (∀ e ∈ p.edges, e ∈ S ∧ g e = c) →
      ∃ (w : α) (r : G.Walk w w), r.edges ≠ [] ∧ r.edges.Nodup ∧
        ∀ e ∈ r.edges, e ∈ S ∧ g e = c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x y p hn hne hnd hH
  obtain ⟨gl, hgl⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne)
  have hglmem : gl ∈ p.edges := List.mem_of_mem_getLast? (Option.mem_def.mpr hgl)
  have hglinc : G.Inc gl y := Graph.Walk.inc_of_edges_getLast? p hgl
  obtain ⟨f, hfS, hfinc, hfg, hfs⟩ := hP.2 y gl (hH gl hglmem).1 hglinc
  have hfc : g f = c := hfg.trans (hH gl hglmem).2
  by_cases hfp : f ∈ p.edges
  · have hfl : f ≠ gl := fun h => hfs (by rw [h])
    obtain ⟨q, r, hsplit, hrne⟩ := Graph.Walk.exists_closed_suffix p hgl hfp hfinc hfl
    refine ⟨y, r, hrne, ?_, fun e he => hH e (by rw [hsplit]; exact List.mem_append_right _ he)⟩
    rw [hsplit, List.nodup_append] at hnd
    exact hnd.2.1
  · obtain ⟨z, hfl⟩ := hfinc
    set p' : G.Walk x z := p.append (Graph.Walk.cons f hfl (Graph.Walk.nil z)) with hp'
    have hp'e : p'.edges = p.edges ++ [f] := by simp [hp', Graph.Walk.edges]
    have hp'l : p'.length = p.length + 1 := by simp [hp', Graph.Walk.length]
    have hnd' : p'.edges.Nodup := by
      rw [hp'e, List.nodup_append]
      refine ⟨hnd, by simp, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      exact fun h => hfp (h ▸ ha)
    have hH' : ∀ e ∈ p'.edges, e ∈ S ∧ g e = c := by
      intro e he
      rw [hp'e, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hH e he
      · exact ⟨hfS, hfc⟩
    have hbd := Graph.Walk.length_le_card_of_trail S p' hnd' (fun e he => (hH' e he).1)
    have hlt : S.card - p'.length < n := by omega
    exact ih _ hlt p' rfl (by simp [hp'e]) hnd' hH'

/-- A class pairing on an edge set contains an elementary cycle of even length, all of whose
edges have one class. -/
theorem IsClassPairing.exists_cycle [G.Loopless] {S : Finset β} {g : β → ι} {s : β → Bool}
    (hS : ∀ e ∈ S, e ∈ E(G)) (hP : G.IsClassPairing S g s) {e0 : β} (he0 : e0 ∈ S) :
    ∃ C : Graph.Walk.Cycle (G := G), Even C.walk.length ∧
      ∀ e ∈ C.walk.edges, e ∈ S ∧ g e = g e0 := by
  obtain ⟨x, z, hl⟩ := (G.edge_mem_iff_exists_isLink e0).mp (hS e0 he0)
  have hnd : (Graph.Walk.cons e0 hl (Graph.Walk.nil z)).edges.Nodup := by
    simp [Graph.Walk.edges]
  obtain ⟨w, r, hrne, hrnd, hrH⟩ := hP.exists_closed_trail_aux (g e0) _
    (Graph.Walk.cons e0 hl (Graph.Walk.nil z)) rfl (by simp [Graph.Walk.edges]) hnd (by
      intro e he
      simp only [Graph.Walk.edges, List.mem_singleton] at he
      subst he
      exact ⟨he0, rfl⟩)
  have hpos : 0 < r.length := by
    rw [Graph.Walk.length_eq_edges_length]
    exact List.length_pos_iff.mpr hrne
  exact ⟨⟨⟨w, r, hpos, hrnd⟩, hP.tails_nodup_closed r hrnd hrH⟩,
    hP.even_of_closed r hrne hrnd hrH, hrH⟩

/-- Induction on the number of edges: a class pairing of a finite set of edges yields a family of
even elementary cycles, indexed by a list, covering the set, each monochromatic, with the cycles
of one class pairwise vertex-disjoint. -/
theorem exists_cycleList_aux [G.Loopless] {g : β → ι} {s : β → Bool} :
    ∀ (n : ℕ) (S : Finset β), S.card = n → (∀ e ∈ S, e ∈ E(G)) → G.IsClassPairing S g s →
      ∃ L : List (Graph.Walk.Cycle (G := G) × ι),
        (∀ p ∈ L, Even p.1.walk.length ∧ ∀ e ∈ p.1.walk.edges, e ∈ S ∧ g e = p.2) ∧
        L.Pairwise (fun p q : Graph.Walk.Cycle (G := G) × ι =>
          p.2 = q.2 → Disjoint p.1.vertexSupport q.1.vertexSupport) ∧
        ∀ e ∈ S, ∃ p ∈ L, e ∈ p.1.walk.edges := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hn hS hP
  rcases S.eq_empty_or_nonempty with rfl | ⟨e0, he0⟩
  · exact ⟨[], by simp, by simp, by simp⟩
  · obtain ⟨C, hev, hC⟩ := hP.exists_cycle hS he0
    have hne : C.walk.edges ≠ [] := by
      rw [← List.length_pos_iff, ← Graph.Walk.length_eq_edges_length]
      exact C.nonempty
    obtain ⟨e1, he1⟩ := List.exists_mem_of_ne_nil _ hne
    have hsub : (S.filter (fun e => e ∉ C.walk.edges)).card < n := by
      rw [← hn]
      apply Finset.card_lt_card
      rw [Finset.filter_ssubset]
      exact ⟨e1, (hC e1 he1).1, fun h => h he1⟩
    obtain ⟨L', h1, h2, h3⟩ := ih _ hsub (S.filter (fun e => e ∉ C.walk.edges)) rfl
      (fun e he => hS e (Finset.mem_filter.mp he).1) (hP.filter_cycle C hC)
    refine ⟨(C, g e0) :: L', ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨hev, fun e he => hC e he⟩
      · exact ⟨(h1 p hp').1, fun e he =>
          ⟨(Finset.mem_filter.mp ((h1 p hp').2 e he).1).1, ((h1 p hp').2 e he).2⟩⟩
    · refine List.pairwise_cons.mpr ⟨fun p hp heq => ?_, h2⟩
      rw [Set.disjoint_left]
      intro v hvC hvp
      have hvt : v ∈ p.1.walk.tails := by
        simpa [Graph.Walk.Cycle.vertexSupport_eq_tails] using hvp
      obtain ⟨f, hf, hfinc⟩ := Graph.Walk.exists_inc_of_mem_tails p.1.walk hvt
      have hfS' := (h1 p hp).2 f hf
      have hfS := Finset.mem_filter.mp hfS'.1
      have hfc : g f = g e0 := hfS'.2.trans heq.symm
      exact hfS.2 (hP.mem_of_cycle C hC hvC hfS.1 hfc hfinc)
    · intro e he
      by_cases heC : e ∈ C.walk.edges
      · exact ⟨(C, g e0), by simp, heC⟩
      · obtain ⟨p, hp, hep⟩ := h3 e (Finset.mem_filter.mpr ⟨he, heC⟩)
        exact ⟨p, List.mem_cons_of_mem _ hp, hep⟩

/-- A class pairing on the finite edge set `E(G)` of a loopless multigraph yields an even cycle
decomposition in which each cycle has one class `cls i`, and cycles of the same class are
vertex-disjoint. -/
theorem IsClassPairing.exists_evenCycleDecomposition [G.Loopless] {g : β → ι} {s : β → Bool}
    (hE : E(G).Finite) (hP : G.IsClassPairing hE.toFinset g s) :
    ∃ (D : Graph.EvenCycleDecomposition G) (cls : Fin D.count → ι),
      (∀ i, ∀ e ∈ (D.cycles i).walk.edges, g e = cls i) ∧
      ∀ i j, i ≠ j → cls i = cls j →
        Disjoint (D.cycles i).vertexSupport (D.cycles j).vertexSupport := by
  have hS : ∀ e ∈ hE.toFinset, e ∈ E(G) := fun e he => (Set.Finite.mem_toFinset hE).mp he
  obtain ⟨L, h1, h2, h3⟩ := exists_cycleList_aux hE.toFinset.card hE.toFinset rfl hS hP
  have key : ∀ i j : Fin L.length, i ≠ j → (L.get i).2 = (L.get j).2 →
      Disjoint (L.get i).1.vertexSupport (L.get j).1.vertexSupport := by
    intro i j hij hcls
    rcases lt_or_gt_of_ne hij with h | h
    · exact List.pairwise_iff_get.mp h2 i j h hcls
    · exact (List.pairwise_iff_get.mp h2 j i h hcls.symm).symm
  refine ⟨Graph.EvenCycleDecomposition.mk L.length (fun i => (L.get i).1)
      (fun i => (h1 _ (List.get_mem L i)).1) ?_ ?_, fun i => (L.get i).2, ?_, ?_⟩
  · intro e
    constructor
    · intro he
      obtain ⟨p, hp, hep⟩ := h3 e ((Set.Finite.mem_toFinset hE).mpr he)
      obtain ⟨i, rfl⟩ := List.get_of_mem hp
      exact ⟨i, hep⟩
    · rintro ⟨i, hi⟩
      exact (Set.Finite.mem_toFinset hE).mp ((h1 _ (List.get_mem L i)).2 e hi).1
  · intro e i j hi hj
    by_contra hij
    have hgi : g e = (L.get i).2 := ((h1 _ (List.get_mem L i)).2 e hi).2
    have hgj : g e = (L.get j).2 := ((h1 _ (List.get_mem L j)).2 e hj).2
    obtain ⟨z, hz⟩ := Graph.Walk.exists_inc_of_mem_edges (L.get i).1.walk hi
    have hzi := (L.get i).1.mem_vertexSupport_of_inc hi hz
    have hzj := (L.get j).1.mem_vertexSupport_of_inc hj hz
    exact Set.disjoint_left.mp (key i j hij (hgi.symm.trans hgj)) hzi hzj
  · intro i e he
    exact ((h1 _ (List.get_mem L i)).2 e he).2
  · intro i j hij hcls
    exact key i j hij hcls

end ClassPairing

end Graph
