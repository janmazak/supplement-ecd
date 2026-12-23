module
public import Cubic.Multigraph.Connectivity
public import Cubic.Connectivity.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
@[expose] public section

/-!
# Vertex connectivity and edge connectivity on finite loopless multigraphs

Vertex connectivity is the deletion form `Cubic.Connectivity.IsVertexConnected H d`
(`Cubic/Connectivity/Vertex.lean`). The lemmas below work with counts, so they take the finiteness
of `V(H)` as an explicit hypothesis `hVfin`; for infinite `V(H)` the counts are `0` and say nothing,
so no infinite-vertex instance is claimed. The private bridge `ncard_form_of_vertexConnected`
turns the deletion form into the `ncard` form used in the proofs.

* `Graph.card_adj_ge_of_vertexConnected`: every vertex has at least `d` distinct neighbours.
* `Graph.ncard_le_edgeBoundary_of_pairs`: a set of crossing ordered pairs has at most as many
  elements as the edge boundary (each pair is witnessed by an edge; parallel edges are allowed).
* `Graph.card_mul_le_crossPairs`: a finite vertex set `A` with minimum neighbourhood size `d` has at
  least `|A| (d + 1 - |A|)` crossing pairs.
* `Graph.edgeConnAtLeast_of_vertexConnected`: vertex connectivity at level `d` implies
  `EdgeConnAtLeast d` (cut formulation) for a finite loopless multigraph.
* `Graph.connected_of_edgeConnAtLeast`: `EdgeConnAtLeast d` with `d ≥ 1` and a nonempty vertex set
  implies connectedness.

No simplicity hypothesis is used: distinct neighbours are counted, so parallel edges only help.
The loopless hypothesis is used to keep a vertex out of its own neighbourhood.
-/

namespace Graph

open scoped Classical

universe u v

variable {α : Type u} {β : Type v} {H : Graph α β}

/-- Arithmetic core of the counting step: if `1 ≤ m ≤ d` then `d ≤ m (d + 1 - m)`. -/
theorem le_mul_succ_sub_of_le (m d : ℕ) (hm : 1 ≤ m) (hmd : m ≤ d) :
    d ≤ m * (d + 1 - m) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, d + 1 - (m' + 1) = t + 1 := ⟨d - (m' + 1), by omega⟩
  rw [ht]
  have hd : d = m' + t + 1 := by omega
  rw [hd]
  nlinarith

/-- Deleting `S` is inducing on the complement `V(G) \ S`. Mathlib defines `deleteVerts` through
`induce`, but that definition is not exposed to this module, so the equation is proved by
`Graph.ext`. -/
private theorem deleteVerts_eq_induce (G : Graph α β) (S : Set α) :
    G.deleteVerts S = G.induce (V(G) \ S) :=
  Graph.ext ((Graph.vertexSet_deleteVerts G S).trans rfl) fun e x y => by
    rw [Graph.deleteVerts_isLink]
    constructor
    · rintro ⟨h, hx, hy⟩
      exact ⟨h, ⟨h.left_mem, hx⟩, ⟨h.right_mem, hy⟩⟩
    · rintro ⟨h, ⟨_, hx⟩, ⟨_, hy⟩⟩
      exact ⟨h, hx, hy⟩

/-- Bridge from the deletion form to the `ncard` form used below, for finite `V(H)`. The `encard`
bound `d < |V(H)|` becomes `d < V(H).ncard`, and a deletion of `S` with `S.encard < d` is a
deletion of `S.ncard < d` vertices of a finite set; `V(H) \ S` induces the same graph as
`H.deleteVerts S`. -/
private theorem ncard_form_of_vertexConnected {d : ℕ} (hVfin : V(H).Finite)
    (hconn : Cubic.Connectivity.IsVertexConnected H d) :
    d < V(H).ncard ∧ ∀ S : Set α, S ⊆ V(H) → S.ncard < d →
      (H.induce (V(H) \ S)).Connected := by
  have hdn : d < V(H).ncard := by
    have h := hconn.1
    rw [← hVfin.cast_ncard_eq] at h
    exact_mod_cast h
  refine ⟨hdn, fun S hS hSd => ?_⟩
  have hSe : S.encard < d := by
    rw [← (hVfin.subset hS).cast_ncard_eq]
    exact_mod_cast hSd
  have hc := hconn.2 S hS hSe
  rw [deleteVerts_eq_induce H S] at hc
  exact hc

/-- Deletion-based vertex connectivity forces every actual vertex to have at least `d` distinct
neighbours. The finiteness hypothesis `hVfin` is needed: the conclusion counts neighbours with
`ncard`, which is `0` on an infinite set. -/
theorem card_adj_ge_of_vertexConnected [H.Loopless] {d : ℕ} (hVfin : V(H).Finite)
    (hconn : Cubic.Connectivity.IsVertexConnected H d)
    {a : α} (ha : a ∈ V(H)) : d ≤ {b | H.Adj a b}.ncard := by
  obtain ⟨hd, hconn⟩ := ncard_form_of_vertexConnected hVfin hconn
  by_contra hlt
  rw [not_le] at hlt
  set S : Set α := {b | H.Adj a b} with hSdef
  have hSV : S ⊆ V(H) := fun b hb => (show H.Adj a b from hb).right_mem
  have haS : a ∉ S := by
    intro h
    obtain ⟨e, he⟩ := (show H.Adj a a from h)
    exact Graph.not_isLoopAt H e a he
  have hdiff : (V(H) \ S).ncard + S.ncard = V(H).ncard :=
    Set.ncard_sdiff_add_ncard_of_subset hSV hVfin
  have h2 : 1 < (V(H) \ S).ncard := by omega
  obtain ⟨w, hwVS, hwa⟩ := Set.exists_ne_of_one_lt_ncard h2 a
  have haVS : a ∈ V(H) \ S := ⟨ha, haS⟩
  have hc := (Graph.connected_iff_toSimpleGraph _).1 (hconn S hSV hlt)
  obtain ⟨p⟩ := hc.preconnected ⟨a, haVS⟩ ⟨w, hwVS⟩
  cases p with
  | nil => exact absurd rfl hwa
  | @cons _ z _ hadj _ =>
      obtain ⟨_, e, he⟩ := hadj
      exact z.2.2 (show H.Adj a z.1 from ⟨e, he.1⟩)

/-- Crossing pairs of a vertex set, mapped to their edges: the edge boundary has at least as many
elements. Each crossing pair is witnessed by some edge; the map from edges to endpoint pairs is
surjective onto the pairs, and distinct endpoint pairs are never identified by an edge. -/
theorem ncard_le_edgeBoundary_of_pairs [Finite E(H)] {A : Set α} {P : Set (α × α)}
    (hP : ∀ p ∈ P, p.1 ∈ A ∧ p.2 ∉ A ∧ H.Adj p.1 p.2) :
    P.ncard ≤ (H.edgeBoundary A).ncard := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨p0, hp0⟩
  · simp
  let g : β → α × α := fun e =>
    if h : ∃ q : α × α, q.1 ∈ A ∧ q.2 ∉ A ∧ H.IsLink e q.1 q.2 then h.choose else p0
  have hsub : P ⊆ g '' H.edgeBoundary A := by
    intro p hp
    obtain ⟨hpA, hpB, e, he⟩ := hP p hp
    have hex : ∃ q : α × α, q.1 ∈ A ∧ q.2 ∉ A ∧ H.IsLink e q.1 q.2 := ⟨p, hpA, hpB, he⟩
    refine ⟨e, ⟨p.1, hpA, p.2, hpB, he⟩, ?_⟩
    simp only [g, dite_eq_left hex]
    obtain ⟨hq1, hq2, hqe⟩ := hex.choose_spec
    rcases hqe.left_eq_or_eq he with h1 | h1
    · rcases hqe.right_eq_or_eq he with h2 | h2
      · exact absurd (by rw [h2]; exact hpA) hq2
      · exact Prod.ext h1 h2
    · exact (hpB (by rw [← h1]; exact hq1)).elim
  calc P.ncard ≤ (g '' H.edgeBoundary A).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (H.edgeBoundary A).ncard := Set.ncard_image_le (Set.toFinite _)

/-- Double counting: a finite vertex set `A` of a finite loopless multigraph in which every vertex
has at least `d` distinct neighbours has at least `|A| (d + 1 - |A|)` crossing pairs `(a, b)` with
`a ∈ A`, `b ∉ A` adjacent. -/
theorem card_mul_le_crossPairs [H.Loopless] (hV : V(H).Finite) {d : ℕ}
    (hdeg : ∀ a ∈ V(H), d ≤ {b | H.Adj a b}.ncard) {A : Set α} (hAV : A ⊆ V(H)) :
    A.ncard * (d + 1 - A.ncard) ≤ {p : α × α | p.1 ∈ A ∧ p.2 ∉ A ∧ H.Adj p.1 p.2}.ncard := by
  have hAfin : A.Finite := hV.subset hAV
  have hAcard : hAfin.toFinset.card = A.ncard := (Set.ncard_eq_toFinset_card A hAfin).symm
  -- neighbourhoods inside `V(H)` and their parts outside `A`
  let Ng : α → Finset α := fun a => hV.toFinset.filter (fun b => H.Adj a b)
  let M : α → Finset α := fun a => (Ng a).filter (fun b => b ∉ A)
  have hNg : ∀ a ∈ A, d ≤ (Ng a).card := by
    intro a ha
    have hcoe : ((Ng a : Finset α) : Set α) = {b | H.Adj a b} := by
      ext b
      simp only [Ng, Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨fun h => h.2, fun h => ⟨h.right_mem, h⟩⟩
    rw [← Set.ncard_coe_finset, hcoe]
    exact hdeg a (hAV ha)
  have hMcard : ∀ a ∈ hAfin.toFinset, d + 1 - A.ncard ≤ (M a).card := by
    intro a ha
    have haA : a ∈ A := hAfin.mem_toFinset.1 ha
    have hsplit : ((Ng a).filter (fun b => b ∈ A)).card +
        ((Ng a).filter (fun b => b ∉ A)).card = (Ng a).card :=
      Finset.card_filter_add_card_filter_not _
    have hin : ((Ng a).filter (fun b => b ∈ A)).card ≤ A.ncard - 1 := by
      have hsub : (Ng a).filter (fun b => b ∈ A) ⊆ hAfin.toFinset.erase a := by
        intro b hb
        rw [Finset.mem_filter] at hb
        refine Finset.mem_erase.2 ⟨?_, hAfin.mem_toFinset.2 hb.2⟩
        rintro rfl
        have hl : b ∈ hV.toFinset ∧ H.Adj b b := by
          simpa only [Ng, Finset.mem_filter] using hb.1
        obtain ⟨e, he⟩ := hl.2
        exact Graph.not_isLoopAt H e _ he
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem ha, hAcard] at this
      exact this
    have hcard := hNg a haA
    have hpos : 0 < A.ncard := (Set.ncard_pos hAfin).2 ⟨a, haA⟩
    have hMeq : (M a) = (Ng a).filter (fun b => ¬ b ∈ A) := rfl
    rw [hMeq]
    omega
  have hsum : hAfin.toFinset.card * (d + 1 - A.ncard) ≤ ∑ a ∈ hAfin.toFinset, (M a).card := by
    calc hAfin.toFinset.card * (d + 1 - A.ncard)
        = ∑ _a ∈ hAfin.toFinset, (d + 1 - A.ncard) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ hAfin.toFinset, (M a).card := Finset.sum_le_sum hMcard
  have hQ : (hAfin.toFinset.sigma M).card = ∑ a ∈ hAfin.toFinset, (M a).card :=
    Finset.card_sigma _ _
  have hPfin : {p : α × α | p.1 ∈ A ∧ p.2 ∉ A ∧ H.Adj p.1 p.2}.Finite :=
    (hAfin.prod hV).subset fun p hp => ⟨hp.1, hp.2.2.right_mem⟩
  have hinj : ((hAfin.toFinset.sigma M : Finset (Σ _ : α, α)) : Set (Σ _ : α, α)).ncard ≤
      {p : α × α | p.1 ∈ A ∧ p.2 ∉ A ∧ H.Adj p.1 p.2}.ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun x => (x.1, x.2)) ?_ ?_ hPfin
    · rintro ⟨a, b⟩ hx
      rw [Finset.mem_coe, Finset.mem_sigma] at hx
      have hb : (b ∈ hV.toFinset ∧ H.Adj a b) ∧ b ∉ A := by
        simpa only [M, Ng, Finset.mem_filter] using hx.2
      exact ⟨hAfin.mem_toFinset.1 hx.1, hb.2, hb.1.2⟩
    · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  calc A.ncard * (d + 1 - A.ncard)
      = hAfin.toFinset.card * (d + 1 - A.ncard) := by rw [hAcard]
    _ ≤ ∑ a ∈ hAfin.toFinset, (M a).card := hsum
    _ = (hAfin.toFinset.sigma M).card := hQ.symm
    _ = ((hAfin.toFinset.sigma M : Finset (Σ _ : α, α)) : Set (Σ _ : α, α)).ncard :=
        (Set.ncard_coe_finset _).symm
    _ ≤ _ := hinj

/-- Vertex connectivity at level `d` implies the cut formulation of `d`-edge-connectivity, for a
finite loopless multigraph. The proof splits on a small cut `A` (with `|∂A| < d`):
* if some vertex of `A` is not an endpoint of a crossing edge, deleting the inside endpoints
  `T` (fewer than `d` vertices) separates it from the other side;
* otherwise `A ⊆ T`, so `|A| < d`, and the crossing pairs number at least `|A| (d + 1 - |A|) ≥ d`.
-/
theorem edgeConnAtLeast_of_vertexConnected [H.Loopless] [Finite E(H)] {d : ℕ}
    (hVfin : V(H).Finite) (hconn : Cubic.Connectivity.IsVertexConnected H d) :
    H.EdgeConnAtLeast d := by
  have hnc := ncard_form_of_vertexConnected hVfin hconn
  unfold EdgeConnAtLeast
  intro A hAV hAne hBne
  by_contra hlt
  rw [not_le] at hlt
  have hAfin : A.Finite := hVfin.subset hAV
  set P : Set (α × α) := {p | p.1 ∈ A ∧ p.2 ∉ A ∧ H.Adj p.1 p.2} with hPdef
  set T : Set α := {a | a ∈ A ∧ ∃ b, b ∉ A ∧ H.Adj a b} with hTdef
  have hPfin : P.Finite := (hAfin.prod hVfin).subset fun p hp => ⟨hp.1, hp.2.2.right_mem⟩
  have hTsub : T ⊆ A := fun a ha => ha.1
  have hTfin : T.Finite := hAfin.subset hTsub
  have hTP : T ⊆ Prod.fst '' P := by
    rintro a ⟨haA, b, hbA, hab⟩
    exact ⟨(a, b), ⟨haA, hbA, hab⟩, rfl⟩
  have hPT : P.ncard ≤ (H.edgeBoundary A).ncard :=
    ncard_le_edgeBoundary_of_pairs (fun p hp => hp)
  have hTlt : T.ncard < d := by
    have h1 : T.ncard ≤ (Prod.fst '' P).ncard := Set.ncard_le_ncard hTP (hPfin.image _)
    have h2 : (Prod.fst '' P).ncard ≤ P.ncard := Set.ncard_image_le hPfin
    omega
  obtain ⟨y, hyV, hyA⟩ := hBne
  by_cases hs : ∃ a ∈ A, a ∉ T
  · obtain ⟨a, haA, haT⟩ := hs
    have hTV : T ⊆ V(H) := hTsub.trans hAV
    have hc := (Graph.connected_iff_toSimpleGraph _).1 (hnc.2 T hTV hTlt)
    obtain ⟨p⟩ := hc.preconnected ⟨a, hAV haA, haT⟩
      ⟨y, hyV, fun hyT => hyA (hTsub hyT)⟩
    have stay : ∀ {u w : ↥(V(H) \ T)},
        ((H.induce (V(H) \ T)).toSimpleGraph.Walk u w) → (u : α) ∈ A → (w : α) ∈ A := by
      intro u w q
      induction q with
      | nil => exact id
      | @cons x z w' hadj q ih =>
          intro hx
          obtain ⟨_, e, he⟩ := hadj
          by_cases hz : (z : α) ∈ A
          · exact ih hz
          · exact (x.2.2 (show (x : α) ∈ T from ⟨hx, z.1, hz, ⟨e, he.1⟩⟩)).elim
    exact hyA (stay p haA)
  · have hAT : A ⊆ T := fun a ha => by
      by_contra h
      exact hs ⟨a, ha, h⟩
    have hmT : A.ncard ≤ T.ncard := Set.ncard_le_ncard hAT hTfin
    have hdeg : ∀ a ∈ V(H), d ≤ {b | H.Adj a b}.ncard :=
      fun a ha => card_adj_ge_of_vertexConnected hVfin hconn ha
    have hcount := card_mul_le_crossPairs hVfin hdeg hAV
    have hm1 : 1 ≤ A.ncard := (Set.ncard_pos hAfin).2 hAne
    have hfin := le_mul_succ_sub_of_le A.ncard d hm1 (by omega)
    have := hfin.trans (hcount.trans hPT)
    omega

/-- An edge cut of size at least `d ≥ 1` on a nonempty finite-edge multigraph makes it connected. -/
theorem connected_of_edgeConnAtLeast {d : ℕ} (hd : 1 ≤ d) (hne : V(H).Nonempty)
    (hc : H.EdgeConnAtLeast d) : H.Connected := by
  obtain ⟨x0, hx0⟩ := hne
  rw [Graph.connected_iff_toSimpleGraph]
  refine (SimpleGraph.connected_iff _).2 ⟨?_, ⟨⟨x0, hx0⟩⟩⟩
  intro u v
  by_contra hnot
  set S : Set α := {x | ∃ hx : x ∈ V(H), H.toSimpleGraph.Reachable u ⟨x, hx⟩} with hSdef
  have hSV : S ⊆ V(H) := fun x hx => hx.choose
  have huS : u.1 ∈ S := ⟨u.2, SimpleGraph.Reachable.refl _⟩
  have hvS : v.1 ∉ S := by
    rintro ⟨hv, hr⟩
    exact hnot hr
  have hcut := hc S hSV ⟨u.1, huS⟩ ⟨v.1, v.2, hvS⟩
  obtain ⟨e, hex⟩ := Set.nonempty_of_ncard_ne_zero (show (H.edgeBoundary S).ncard ≠ 0 by omega)
  obtain ⟨x, hxS, y, hyS, hxy⟩ := hex
  have hyV : y ∈ V(H) := hxy.right_mem
  obtain ⟨hxV, hxr⟩ := hxS
  have hadj : H.toSimpleGraph.Adj ⟨x, hxV⟩ ⟨y, hyV⟩ :=
    ⟨fun h => hyS (by
      have hxy' : x = y := congrArg Subtype.val h
      rw [← hxy']
      exact ⟨hxV, hxr⟩), e, hxy⟩
  exact hyS ⟨hyV, hxr.trans hadj.reachable⟩

end Graph
