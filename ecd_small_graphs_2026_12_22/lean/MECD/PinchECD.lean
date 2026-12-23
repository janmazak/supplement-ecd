module

public import MECD.PinchedVertex

@[expose] public section

/-!
# The ecd of `pinch K M` from a cycle decomposition of `K`

Let `M` be an edge matching of `K`. A family of cycles `w i` decomposing `K`, each containing at
most one edge of `M`, becomes an even-cycle decomposition of `ofSimpleGraph (pinch K M)` once the
parity condition `hpar` holds:

* a cycle with no edge of `M` is copied by `some` and keeps its length;
* a cycle through `s(a,b)` in `M` is cut open at that edge; the other edges form a path from `b`
  to `a`, which is copied by `some` and closed by the two edges `b - none - a`, so its length grows
  by one and becomes even.

Cycles of one colour are vertex-disjoint on the `some` part, and at most one of them contains
`none`. The colouring is supplied by `hasKECD_ofSimpleGraph_of_colouredCycleFamily`.
-/

namespace MECD

open Graph

/-- The map `some` from `K` without the edges of `M` into `pinch K M`. -/
abbrev pinchSomeHom {W : Type*} (K : SimpleGraph W) (M : Set (Sym2 W)) :
    (K.deleteEdges M) →g pinch K M where
  toFun := some
  map_rel' := fun {a b} h => by
    rw [SimpleGraph.deleteEdges_adj] at h
    exact h

@[simp] theorem pinchSomeHom_apply {W : Type*} (K : SimpleGraph W) (M : Set (Sym2 W)) (y : W) :
    pinchSomeHom K M y = some y := rfl

theorem pinchSomeHom_injective {W : Type*} (K : SimpleGraph W) (M : Set (Sym2 W)) :
    Function.Injective (pinchSomeHom K M) :=
  fun _ _ h => Option.some.inj h

theorem exists_cons_of_isCycle {V : Type*} {G : SimpleGraph V} {u : V} (t : G.Walk u u)
    (hc : t.IsCycle) :
    ∃ (d : V) (h : G.Adj u d) (r : G.Walk d u), t = SimpleGraph.Walk.cons h r := by
  cases t with
  | nil => exact absurd hc SimpleGraph.Walk.not_isCycle_nil
  | cons h r => exact ⟨_, h, r, rfl⟩

theorem exists_cons_of_ne {V : Type*} {G : SimpleGraph V} {u v : V} (t : G.Walk u v)
    (hne : u ≠ v) :
    ∃ (d : V) (h : G.Adj u d) (r : G.Walk d v), t = SimpleGraph.Walk.cons h r := by
  cases t with
  | nil => exact absurd rfl hne
  | cons h r => exact ⟨_, h, r, rfl⟩

/-- An edge `s(a,b)` of a cycle `p` splits it: the other edges form a path from `b` to `a` with
the same vertices as `p`, one edge shorter. -/
theorem pinchECD_split {W : Type*} {K : SimpleGraph W} {x a b : W} (p : K.Walk x x)
    (hp : p.IsCycle) (he : s(a, b) ∈ p.edges) :
    ∃ P : K.Walk b a, P.IsPath ∧ P.length + 1 = p.length ∧
      (∀ f, f ∈ P.edges ↔ f ∈ p.edges ∧ f ≠ s(a, b)) ∧ (∀ y ∈ P.support, y ∈ p.support) := by
  classical
  have ha : a ∈ p.support := p.fst_mem_support_of_mem_edges he
  have hedges : ∀ f, f ∈ p.edges ↔ f ∈ (p.rotate a ha).edges := fun f =>
    (p.rotate_edges a ha).perm.mem_iff.symm
  have hsupp : ∀ y, y ∈ p.support ↔ y ∈ (p.rotate a ha).support := fun y =>
    (p.mem_support_rotate_iff a ha).symm
  have hqc : (p.rotate a ha).IsCycle := (SimpleGraph.Walk.isCycle_rotate ha).mpr hp
  have hqlen : (p.rotate a ha).length = p.length := p.length_rotate a ha
  have heq : s(a, b) ∈ (p.rotate a ha).edges := (hedges _).mp he
  generalize hq : p.rotate a ha = q at hqc hqlen heq hedges hsupp
  obtain ⟨c, h, r, rfl⟩ := exists_cons_of_isCycle q hqc
  rw [SimpleGraph.Walk.cons_isCycle_iff] at hqc
  simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at heq hedges
  simp only [SimpleGraph.Walk.length_cons] at hqlen
  simp only [SimpleGraph.Walk.support_cons] at hsupp
  by_cases hac : s(a, c) = s(a, b)
  · -- the rotated cycle starts with `s(a,b)`: its tail `r` is the path
    have hbc : b = c := (Sym2.congr_right.mp hac).symm
    subst c
    refine ⟨r, hqc.1, by omega, ?_, ?_⟩
    · intro f
      rw [hedges f]
      constructor
      · intro hf
        exact ⟨Or.inr hf, fun h' => hqc.2 (by rw [← h']; exact hf)⟩
      · rintro ⟨hf | hf, hne⟩
        · exact absurd hf hne
        · exact hf
    · intro y hy
      exact (hsupp y).mpr (List.mem_cons_of_mem _ hy)
  · -- otherwise `s(a,b)` is the last edge of the rotated cycle; reverse the tail
    have hab_r : s(a, b) ∈ r.edges := by
      rcases heq with h1 | h1
      · exact absurd h1.symm hac
      · exact h1
    obtain ⟨d, h1, r2, hr2⟩ := exists_cons_of_ne r.reverse h.ne
    have hrev : ∀ f, f ∈ r.edges ↔ f ∈ (SimpleGraph.Walk.cons h1 r2).edges := by
      intro f
      rw [← hr2, SimpleGraph.Walk.edges_reverse, List.mem_reverse]
    have hpath2 : (SimpleGraph.Walk.cons h1 r2).IsPath := by
      have := hqc.1.reverse
      rwa [hr2] at this
    rw [SimpleGraph.Walk.cons_isPath_iff] at hpath2
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hrev
    have hS2 : s(a, b) ∉ r2.edges := fun hm => hpath2.2 (r2.fst_mem_support_of_mem_edges hm)
    have hsd : s(a, b) = s(a, d) := by
      rcases (hrev _).mp hab_r with h2 | h2
      · exact h2
      · exact absurd h2 hS2
    have hbd : b = d := Sym2.congr_right.mp hsd
    subst d
    have hlr : r.length = r2.length + 1 := by
      rw [← SimpleGraph.Walk.length_reverse, hr2, SimpleGraph.Walk.length_cons]
    refine ⟨r2.concat h.symm, ?_, ?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_concat]
      exact hpath2
    · rw [SimpleGraph.Walk.length_concat]
      omega
    · intro f
      rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
        List.mem_singleton, hedges f, hrev f]
      have hsc : s(c, a) = s(a, c) := Sym2.eq_swap
      constructor
      · rintro (hf | hf)
        · exact ⟨Or.inr (Or.inr hf), fun hfe => hS2 (by rw [← hfe]; exact hf)⟩
        · exact ⟨Or.inl (hf.trans hsc), fun hfe => hac (hsc.symm.trans (hf.symm.trans hfe))⟩
      · rintro ⟨hf | hf | hf, hne⟩
        · exact Or.inr (hf.trans hsc.symm)
        · exact absurd hf hne
        · exact Or.inl hf
    · intro y hy
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · have hyr : y ∈ r.support := by
          have : y ∈ r.reverse.support := by
            rw [hr2, SimpleGraph.Walk.support_cons]
            exact List.mem_cons_of_mem _ hy
          rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
        exact (hsupp y).mpr (List.mem_cons_of_mem _ hyr)
      · exact ha

/-- Lifting a path of `K` avoiding `M` to `pinch K M`: the same vertices, with `some` applied. -/
theorem pinchECD_lift {W : Type*} {K : SimpleGraph W} {M : Set (Sym2 W)} {b a : W}
    (P : K.Walk b a) (hP : P.IsPath) (hnot : ∀ f ∈ P.edges, f ∉ M) :
    ∃ P' : (pinch K M).Walk (some b) (some a), P'.IsPath ∧ P'.length = P.length ∧
      (∀ y, some y ∈ P'.support ↔ y ∈ P.support) ∧ none ∉ P'.support ∧
      (∀ g, g ∈ P'.edges ↔ ∃ f ∈ P.edges, g = Sym2.map some f) := by
  have hK : ∀ f ∈ P.edges, f ∈ (K.deleteEdges M).edgeSet := fun f hf => by
    rw [SimpleGraph.edgeSet_deleteEdges]
    exact ⟨P.edges_subset_edgeSet hf, hnot f hf⟩
  refine ⟨(P.transfer (K.deleteEdges M) hK).map (pinchSomeHom K M), ?_, ?_, ?_, ?_, ?_⟩
  · exact (SimpleGraph.Walk.isPath_map_iff_of_injective (pinchSomeHom_injective K M)).mpr
      ((SimpleGraph.Walk.isPath_transfer hK).mpr hP)
  · simp [SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_transfer]
  · intro y
    simp [SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_transfer]
  · simp [SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_transfer]
  · intro g
    simp only [SimpleGraph.Walk.edges_map, SimpleGraph.Walk.edges_transfer, List.mem_map]
    constructor
    · rintro ⟨f, hf, hg⟩
      exact ⟨f, hf, hg.symm⟩
    · rintro ⟨f, hf, hg⟩
      exact ⟨f, hf, hg.symm⟩

/-- Two `some`-edges of `pinch K M` come from one edge of `K`. -/
theorem pinchECD_sym2_some {W : Type*} {a b a' b' : W}
    (h : s(some a, some b) = s(some a', some b')) : s(a, b) = s(a', b') := by
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [Option.some.injEq] at h1 h2
    rw [h1, h2]
  · simp only [Option.some.injEq] at h1 h2
    rw [h1, h2, Sym2.eq_swap]

/-- Each cycle `p` of `K` with at most one edge of `M` and the parity condition gives an even
cycle of `pinch K M`, with the edge and vertex properties needed for the decomposition. -/
theorem pinchECD_cycle {W : Type*} {K : SimpleGraph W} {M : Set (Sym2 W)}
    {x : W} (p : K.Walk x x) (hp : p.IsCycle)
    (hone : ∀ e ∈ M, ∀ f ∈ M, e ∈ p.edges → f ∈ p.edges → e = f)
    (hpar : Even p.length ↔ ∀ e ∈ M, e ∉ p.edges) :
    ∃ (y : Option W) (q : (pinch K M).Walk y y), q.IsCycle ∧ Even q.length ∧
      (∀ a b, s(a, b) ∈ p.edges → s(a, b) ∉ M → s(some a, some b) ∈ q.edges) ∧
      (∀ f ∈ M, f ∈ p.edges → ∀ a ∈ f, s(none, some a) ∈ q.edges) ∧
      (∀ g ∈ q.edges, (∃ a b, g = s(some a, some b) ∧ s(a, b) ∈ p.edges ∧ s(a, b) ∉ M) ∨
        (∃ f ∈ M, f ∈ p.edges ∧ ∃ c ∈ f, g = s(none, some c))) ∧
      (none ∈ q.support → ∃ f ∈ M, f ∈ p.edges) ∧
      (∀ c, some c ∈ q.support → c ∈ p.support) := by
  by_cases hB : ∃ e ∈ M, e ∈ p.edges
  · obtain ⟨e, heM, hep⟩ := hB
    obtain ⟨a, b, rfl⟩ : ∃ a b, e = s(a, b) :=
      Sym2.ind (f := fun e => ∃ a b, e = s(a, b)) (fun a b => ⟨a, b, rfl⟩) e
    have hab : a ≠ b := (p.adj_of_mem_edges hep).ne
    obtain ⟨P, hPpath, hPlen, hPedges, hPsupp⟩ := pinchECD_split p hp hep
    have hPnot : ∀ f ∈ P.edges, f ∉ M := fun f hf hfM =>
      ((hPedges f).mp hf).2 (hone f hfM _ heM ((hPedges f).mp hf).1 hep)
    obtain ⟨P', hP'path, hP'len, hP'supp, hP'none, hP'edges⟩ := pinchECD_lift P hPpath hPnot
    have hodd : ¬ Even p.length := fun h' => (hpar.mp h') _ heM hep
    have hq1 : (pinch K M).Adj none (some b) := ⟨s(a, b), heM, Sym2.mem_mk_right a b⟩
    have hq2 : (pinch K M).Adj (some a) none := ⟨s(a, b), heM, Sym2.mem_mk_left a b⟩
    have hqedges : ∀ g, g ∈ (SimpleGraph.Walk.cons hq1 (P'.concat hq2)).edges ↔
        g = s(none, some b) ∨ (∃ f ∈ P.edges, g = Sym2.map some f) ∨ g = s(some a, none) := by
      intro g
      simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_concat,
        List.concat_eq_append, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false,
        hP'edges]
    refine ⟨none, SimpleGraph.Walk.cons hq1 (P'.concat hq2), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- the cycle
      rw [SimpleGraph.Walk.cons_isCycle_iff]
      refine ⟨(SimpleGraph.Walk.isPath_concat hq2).mpr ⟨hP'path, hP'none⟩, ?_⟩
      intro hmem
      rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
        List.mem_singleton] at hmem
      rcases hmem with hmem | hmem
      · exact hP'none (P'.fst_mem_support_of_mem_edges hmem)
      · rcases Sym2.eq_iff.mp hmem with ⟨h1, _⟩ | ⟨_, h2⟩
        · simp at h1
        · exact hab (Option.some.inj h2).symm
    · -- even length
      rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_concat, hP'len]
      exact Nat.even_add_one.mpr (by rw [hPlen]; exact hodd)
    · -- edges of `K` avoiding `M`
      intro a' b' hab' hnab'
      rw [hqedges]
      right
      left
      refine ⟨s(a', b'), ?_, (Sym2.map_mk some a' b').symm⟩
      exact (hPedges _).mpr ⟨hab', fun h' => hnab' (by rw [h']; exact heM)⟩
    · -- edges at `none`
      intro f hfM hfp c hc
      have hfe : f = s(a, b) := hone f hfM _ heM hfp hep
      subst hfe
      rw [hqedges]
      rcases Sym2.mem_iff.mp hc with h' | h'
      · right
        right
        rw [h']
        exact Sym2.eq_swap
      · left
        rw [h']
    · -- every edge is of one of the two kinds
      intro g hg
      rw [hqedges] at hg
      rcases hg with rfl | ⟨f, hf, rfl⟩ | rfl
      · right
        exact ⟨s(a, b), heM, hep, b, Sym2.mem_mk_right a b, rfl⟩
      · left
        obtain ⟨x', y', rfl⟩ : ∃ x' y', f = s(x', y') :=
          Sym2.ind (f := fun f => ∃ x' y', f = s(x', y')) (fun x y => ⟨x, y, rfl⟩) f
        refine ⟨x', y', Sym2.map_mk some x' y', ((hPedges _).mp hf).1, ?_⟩
        exact fun hM' => ((hPedges _).mp hf).2 (hone _ hM' _ heM ((hPedges _).mp hf).1 hep)
      · right
        exact ⟨s(a, b), heM, hep, a, Sym2.mem_mk_left a b, Sym2.eq_swap⟩
    · intro _
      exact ⟨s(a, b), heM, hep⟩
    · intro c hc
      rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat,
        List.mem_cons, List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | hc | hc
      · simp at hc
      · exact hPsupp c ((hP'supp c).mp hc)
      · simp at hc
  · -- no edge of `M` lies on `p`: copy the cycle by `some`
    have hnot : ∀ e ∈ M, e ∉ p.edges := fun e he hep => hB ⟨e, he, hep⟩
    have hK : ∀ f ∈ p.edges, f ∈ (K.deleteEdges M).edgeSet := fun f hf => by
      rw [SimpleGraph.edgeSet_deleteEdges]
      exact ⟨p.edges_subset_edgeSet hf, fun hfM => hnot f hfM hf⟩
    have hqc : ((p.transfer (K.deleteEdges M) hK).map (pinchSomeHom K M)).IsCycle :=
      SimpleGraph.Walk.IsCycle.map (pinchSomeHom_injective K M)
        ((SimpleGraph.Walk.isCycle_transfer hK).mpr hp)
    refine ⟨some x, (p.transfer (K.deleteEdges M) hK).map (pinchSomeHom K M), hqc, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_transfer]
      exact hpar.mpr hnot
    · intro a b hab hnab
      rw [SimpleGraph.Walk.edges_map, SimpleGraph.Walk.edges_transfer, List.mem_map]
      exact ⟨s(a, b), hab, Sym2.map_mk some a b⟩
    · intro f hfM hfp
      exact absurd hfp (hnot f hfM)
    · intro g hg
      rw [SimpleGraph.Walk.edges_map, SimpleGraph.Walk.edges_transfer, List.mem_map] at hg
      obtain ⟨f, hf, rfl⟩ := hg
      obtain ⟨a, b, rfl⟩ : ∃ a b, f = s(a, b) :=
        Sym2.ind (f := fun e => ∃ a b, e = s(a, b)) (fun a b => ⟨a, b, rfl⟩) f
      exact Or.inl ⟨a, b, Sym2.map_mk some a b, hf, fun hM' => hnot _ hM' hf⟩
    · intro hn
      simp [SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_transfer] at hn
    · intro c hc
      rw [SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_transfer, List.mem_map] at hc
      obtain ⟨y, hy, hyc⟩ := hc
      simp only [pinchSomeHom_apply, Option.some.injEq] at hyc
      subst hyc
      exact hy

/-- A decomposition of `K` into cycles `w i`, each with at most one edge in the matching `M`, gives
an ecd of `pinch K M` if every length becomes even after the subdivision. A colouring in which
cycles of one colour are disjoint, and at most one of them meets `M`, remains valid. -/
theorem hasKECD_pinch {W : Type*} {K : SimpleGraph W} {M : Set (Sym2 W)}
    (hM : IsEdgeMatching K M) {n k : ℕ} (x : Fin n → W) (w : ∀ i, K.Walk (x i) (x i))
    (hcyc : ∀ i, (w i).IsCycle) (hcover : ∀ e ∈ K.edgeSet, ∃ i, e ∈ (w i).edges)
    (hdisj : ∀ i j e, e ∈ (w i).edges → e ∈ (w j).edges → i = j)
    (hone : ∀ i, ∀ e ∈ M, ∀ f ∈ M, e ∈ (w i).edges → f ∈ (w i).edges → e = f)
    (hpar : ∀ i, Even (w i).length ↔ ∀ e ∈ M, e ∉ (w i).edges)
    (c : Fin n → Fin k)
    (hc : ∀ i j, i ≠ j → c i = c j → Disjoint {a | a ∈ (w i).support} {a | a ∈ (w j).support})
    (hcM : ∀ i j, c i = c j → (∃ e ∈ M, e ∈ (w i).edges) → (∃ e ∈ M, e ∈ (w j).edges) → i = j) :
    (ofSimpleGraph (pinch K M)).HasKECD k := by
  have hfam := fun i => pinchECD_cycle (w i) (hcyc i) (hone i) (hpar i)
  choose y q hqcyc hqeven hE1 hE2 hP3 hQ5 hQ6 using hfam
  refine hasKECD_ofSimpleGraph_of_colouredCycleFamily y q hqcyc hqeven ?_ ?_ c ?_
  · intro g hg
    induction g using Sym2.ind with
    | h u v =>
      rw [SimpleGraph.mem_edgeSet] at hg
      rcases u with _ | a <;> rcases v with _ | b
      · exact (show False from hg).elim
      · obtain ⟨f, hfM, hbf⟩ : ∃ f ∈ M, b ∈ f := hg
        obtain ⟨i, hi⟩ := hcover f (hM.1 hfM)
        exact ⟨i, hE2 i f hfM hi b hbf⟩
      · obtain ⟨f, hfM, haf⟩ : ∃ f ∈ M, a ∈ f := hg
        obtain ⟨i, hi⟩ := hcover f (hM.1 hfM)
        exact ⟨i, by rw [Sym2.eq_swap]; exact hE2 i f hfM hi a haf⟩
      · have h' : K.Adj a b ∧ s(a, b) ∉ M := hg
        obtain ⟨i, hi⟩ := hcover s(a, b) (K.mem_edgeSet.mpr h'.1)
        exact ⟨i, hE1 i a b hi h'.2⟩
  · intro i j g hgi hgj
    rcases hP3 i g hgi with ⟨a, b, hg1, hab, _⟩ | ⟨f, hfM, hfp, a, ha, hg1⟩ <;>
      rcases hP3 j g hgj with ⟨a', b', hg2, hab', _⟩ | ⟨f', hfM', hfp', a', ha', hg2⟩
    · have hs := pinchECD_sym2_some (hg1.symm.trans hg2)
      exact hdisj i j _ hab (by rw [hs]; exact hab')
    · have h2 := hg1.symm.trans hg2
      rcases Sym2.eq_iff.mp h2 with ⟨h3, _⟩ | ⟨_, h4⟩
      · simp at h3
      · simp at h4
    · have h2 := hg1.symm.trans hg2
      rcases Sym2.eq_iff.mp h2 with ⟨h3, _⟩ | ⟨h3, _⟩
      · simp at h3
      · simp at h3
    · have h2 := hg1.symm.trans hg2
      rcases Sym2.eq_iff.mp h2 with ⟨_, h3⟩ | ⟨h3, _⟩
      · have haa : a = a' := Option.some.inj h3
        have hff : f = f' := hM.2 f hfM f' hfM' a ha (haa ▸ ha')
        exact hdisj i j f hfp (by rw [hff]; exact hfp')
      · simp at h3
  · intro i j hij hcij y hyi hyj
    rcases y with _ | a
    · obtain ⟨f, hfM, hfp⟩ := hQ5 i hyi
      obtain ⟨f', hfM', hfp'⟩ := hQ5 j hyj
      exact absurd (hcM i j hcij ⟨f, hfM, hfp⟩ ⟨f', hfM', hfp'⟩) hij
    · exact Set.disjoint_left.mp (hc i j hij hcij) (hQ6 i a hyi) (hQ6 j a hyj)

end MECD
