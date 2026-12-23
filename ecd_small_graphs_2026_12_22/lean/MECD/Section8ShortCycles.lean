module

public import MECD.Section8Replace
public import Cubic.Multigraph.WalkSplit

@[expose] public section

/-! Short cycles of the replaced graph (paper `thm:index-transfer`). -/

namespace MECD.Section8.Gadgets

open Graph

variable {α β W F : Type*} {H : Graph α β} (R : Gadgets H W F)

/-- Membership in the fibre over `x`, unfolded. -/
private theorem sc_mem_fibre {x : α} {p : α × W} :
    p ∈ R.fibre x ↔ p.1 = x ∧ p.2 ∈ V(R.K x) := Iff.rfl

/-- The port of the marked edge at `x` is `s x`. -/
private theorem sc_port_mark {x : α} : R.port x (R.mark x) = R.s x := by
  simp [Gadgets.port]

/-- The port of an edge at a vertex where it is not marked is the root. -/
private theorem sc_port_root {x : α} {e : β} (h : R.mark x ≠ e) :
    R.port x e = R.root x := by
  simp [Gadgets.port, h]

/-- A port equal to the root is not the marked edge's port. -/
private theorem sc_mark_ne_of_port_root {x : α} (hx : x ∈ V(H)) {e : β}
    (h : R.port x e = R.root x) : R.mark x ≠ e := by
  intro hm
  subst hm
  exact R.root_ne_s x hx (sc_port_mark R |>.symm.trans h).symm

/-- The two ends of a link of a loopless graph are distinct. -/
private theorem sc_ne_of_isLink {V E : Type*} {G : Graph V E} [G.Loopless] {e : E} {u v : V}
    (h : G.IsLink e u v) : u ≠ v := by
  intro huv
  subst huv
  exact G.not_isLoopAt e _ h

/-- Every edge of a walk is traversed between two vertices of the walk. -/
private theorem sc_walk_edge_ends {V E : Type*} {G : Graph V E} {u v : V} (p : G.Walk u v)
    {f : E} (hf : f ∈ p.edges) : ∃ a b, G.IsLink f a b ∧ a ∈ p.vertices ∧ b ∈ p.vertices := by
  induction p with
  | nil z => simp [Graph.Walk.edges] at hf
  | @cons a b c e h p ih =>
    rcases List.mem_cons.mp (show f ∈ e :: p.edges by simpa [Graph.Walk.edges] using hf) with
      rfl | hf'
    · exact ⟨a, b, h, by simp [Graph.Walk.vertices],
        List.mem_cons_of_mem _ (Graph.Walk.start_mem_vertices p)⟩
    · obtain ⟨a', b', hl, ha', hb'⟩ := ih hf'
      exact ⟨a', b', hl, List.mem_cons_of_mem _ ha', List.mem_cons_of_mem _ hb'⟩

/-- Push a walk along vertex and edge maps that send every link used by the walk to a link. -/
private theorem sc_walk_map {V E : Type*} {G : Graph V E} {V' E' : Type*} {H' : Graph V' E'}
    (vf : V → V') (ef : E → E') : ∀ {x y : V} (p : G.Walk x y),
      (∀ e a b, e ∈ p.edges → G.IsLink e a b → a ∈ p.vertices → H'.IsLink (ef e) (vf a) (vf b)) →
      ∃ q : H'.Walk (vf x) (vf y), q.edges = p.edges.map ef ∧ q.vertices = p.vertices.map vf ∧
        q.tails = p.tails.map vf := by
  intro x y p
  induction p with
  | nil z =>
    intro _
    exact ⟨.nil _, rfl, rfl, rfl⟩
  | @cons a b c e h p ih =>
    intro hp
    obtain ⟨q, hqe, hqv, hqt⟩ := ih fun e' a' b' he' hl' ha' =>
      hp e' a' b' (by simp [Graph.Walk.edges, he']) hl' (by simp [Graph.Walk.vertices, ha'])
    refine ⟨.cons (ef e) (hp e a b (by simp [Graph.Walk.edges]) h
      (by simp [Graph.Walk.vertices])) q, ?_, ?_, ?_⟩
    · simp [Graph.Walk.edges, hqe]
    · simp [Graph.Walk.vertices, hqv]
    · simp [Graph.Walk.tails, hqt]

/-- A walk of `R.graph` all of whose edges are `inr` edges of the gadget at `x` is a walk of
`R.K x` with the same length, departure vertices and edges. -/
private theorem sc_fibre_walk (x : α) {u v : α × W} (p : R.graph.Walk u v) :
    (∀ g ∈ p.edges, ∃ f : F, g = .inr (x, f)) →
    ∃ q : (R.K x).Walk u.2 v.2, q.length = p.length ∧ q.tails = p.tails.map Prod.snd ∧
      p.edges = q.edges.map (fun f => (Sum.inr (x, f) : β ⊕ (α × F))) := by
  induction p with
  | nil z =>
    intro _
    exact ⟨.nil _, rfl, rfl, rfl⟩
  | @cons a b c g h p ih =>
    intro hedges
    obtain ⟨f, hf⟩ := hedges g (by simp [Graph.Walk.edges])
    subst hf
    obtain ⟨-, -, -, hK⟩ := R.isLink_inr.1 h
    obtain ⟨q, hql, hqt, hqe⟩ := ih fun g' hg' => hedges g' (by simp [Graph.Walk.edges, hg'])
    exact ⟨.cons f hK q, by simp [hql], by simp [Graph.Walk.tails, hqt], by simp [hqe]⟩

/-- Every edge of a walk inside the fibre over `x` is an `inr` edge of the gadget at `x`, since an
`inl` edge joins two different fibres of the loopless graph `H`. -/
private theorem sc_inr_of_inside [H.Loopless] {x : α} {u v : α × W} (p : R.graph.Walk u v)
    (hp : ∀ z ∈ p.vertices, z ∈ R.fibre x) : ∀ g ∈ p.edges, ∃ f : F, g = .inr (x, f) := by
  intro g hg
  obtain ⟨a, b, hl, ha, hb⟩ := sc_walk_edge_ends p hg
  have hax := ((sc_mem_fibre R).mp (hp a ha)).1
  have hbx := ((sc_mem_fibre R).mp (hp b hb)).1
  cases g with
  | inl e =>
    exfalso
    obtain ⟨hab, -, -⟩ := R.isLink_inl.1 hl
    exact sc_ne_of_isLink hab (hax.trans hbx.symm)
  | inr z =>
    obtain ⟨y, f⟩ := z
    obtain ⟨-, hay, -, -⟩ := R.isLink_inr.1 hl
    exact ⟨f, by rw [show y = x from hay.symm.trans hax]⟩

/-- An edge leaving the fibre over `x` from a vertex `u` of the fibre is an `inl` edge; its end
`u.2` is the root, or it is `s x` and the edge is the marked edge at `x`. -/
private theorem sc_exit {x : α} {g : β ⊕ (α × F)} {u v : α × W}
    (hl : R.graph.IsLink g u v) (hu : u ∈ R.fibre x) (hv : v ∉ R.fibre x) :
    u.2 = R.root x ∨ (u.2 = R.s x ∧ g = .inl (R.mark x)) := by
  obtain ⟨hu1, -⟩ := (sc_mem_fibre R).mp hu
  cases g with
  | inl e =>
    obtain ⟨-, hu2, -⟩ := R.isLink_inl.1 hl
    rw [hu1] at hu2
    by_cases hm : R.mark x = e
    · subst hm
      exact Or.inr ⟨by rw [hu2, sc_port_mark R], rfl⟩
    · exact Or.inl (by rw [hu2, sc_port_root R hm])
  | inr z =>
    obtain ⟨y, f⟩ := z
    obtain ⟨-, hu1', hv1, hK⟩ := R.isLink_inr.1 hl
    have hyx : y = x := hu1'.symm.trans hu1
    exact absurd ((sc_mem_fibre R).mpr ⟨hv1.trans hyx, by rw [← hyx]; exact hK.right_mem⟩) hv

/-- A walk of `R.K x` joining the root and `s x` in either order gives a walk from the root to
`s x` of the same length. -/
private theorem sc_root_s_walk {x : α} {a b : W} (Q : (R.K x).Walk a b)
    (h : (a = R.root x ∧ b = R.s x) ∨ (a = R.s x ∧ b = R.root x)) :
    ∃ P : (R.K x).Walk (R.root x) (R.s x), P.length = Q.length := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨Q, rfl⟩
  · exact ⟨Q.reverse, Graph.Walk.length_reverse Q⟩

/-- A closed walk of `R.graph` based at a vertex of the fibre over `x` other than the root is at
least `g` long, when the gadgets have girth `g` and the root-to-`s` distance is at least `g - 1`. -/
private theorem sc_long_closed [H.Loopless] {g : ℕ}
    (hgirth : ∀ x ∈ V(H), (R.K x).GirthAtLeast g)
    (hfar : ∀ x ∈ V(H), ∀ p : (R.K x).Walk (R.root x) (R.s x), g ≤ p.length + 1)
    {x : α} (hx : x ∈ V(H)) {b : α × W} (hb : b ∈ R.fibre x) (hbr : b.2 ≠ R.root x)
    (p : R.graph.Walk b b) (hpos : 0 < p.length) (hnd : p.tails.Nodup) (htr : p.edges.Nodup) :
    g ≤ p.length := by
  by_cases hA : ∀ z ∈ p.vertices, z ∈ R.fibre x
  · -- The closed walk stays in the fibre, so it is a cycle of the gadget.
    obtain ⟨q, hql, hqt, hqe⟩ := sc_fibre_walk R x p (sc_inr_of_inside R p hA)
    have hqtr : q.edges.Nodup := by
      rw [hqe] at htr
      exact List.Nodup.of_map _ htr
    have hqnd : q.tails.Nodup := by
      rw [hqt]
      refine List.Nodup.map_on ?_ hnd
      intro u hu v hv huv
      have hu' := (sc_mem_fibre R).mp (hA u
        ((Graph.Walk.mem_vertices_iff_mem_tails_or_eq_end p u).mpr (Or.inl hu)))
      have hv' := (sc_mem_fibre R).mp (hA v
        ((Graph.Walk.mem_vertices_iff_mem_tails_or_eq_end p v).mpr (Or.inl hv)))
      exact Prod.ext (hu'.1.trans hv'.1.symm) huv
    have hC : 0 < q.length := hql ▸ hpos
    exact (hgirth x hx ⟨⟨b.2, q, hC, hqtr⟩, hqnd⟩).trans hql.le
  · -- The closed walk leaves the fibre; the run through `b` gives a path from root to `s x`.
    simp only [not_forall] at hA
    obtain ⟨v, hv, hvX⟩ := hA
    have hvt : v ∈ p.tails := by
      rcases (Graph.Walk.mem_vertices_iff_mem_tails_or_eq_end p v).mp hv with h | h
      · exact h
      · exact absurd (by rw [h]; exact hb) hvX
    obtain ⟨s, t, hp⟩ := Graph.Walk.exists_split_at_tail p hvt
    obtain ⟨m1, w1, e1, h1, q, r1, hs, hq, hw1⟩ := Graph.Walk.exists_first_exit s hb hvX
    obtain ⟨m2, w2, e2, h2, q', r2, ht, hq', hw2⟩ := Graph.Walk.exists_first_exit t.reverse hb hvX
    have hm1 : m1 ∈ R.fibre x := hq m1 (Graph.Walk.finish_mem_vertices q)
    have hm2 : m2 ∈ R.fibre x := hq' m2 (Graph.Walk.finish_mem_vertices q')
    have hsT : p.tails = s.tails ++ t.tails := by rw [hp, Graph.Walk.tails_append_split]
    have hsE : p.edges = s.edges ++ t.edges := by rw [hp, Graph.Walk.edges_append]
    have hlenp : p.length = s.length + t.length := by rw [hp, Graph.Walk.length_append]
    have hlens : s.length = q.length + (r1.length + 1) := by
      rw [hs, Graph.Walk.length_append, Graph.Walk.length_cons]
    have hlent : t.length = q'.length + (r2.length + 1) := by
      have h := Graph.Walk.length_reverse t
      rw [ht, Graph.Walk.length_append, Graph.Walk.length_cons] at h
      exact h.symm
    have hm1s : m1 ∈ s.tails := by
      rw [hs, Graph.Walk.tails_append_split]
      simp [Graph.Walk.tails]
    have hm2rev : m2 ∈ t.reverse.tails := by
      rw [ht, Graph.Walk.tails_append_split]
      simp [Graph.Walk.tails]
    have he1 : e1 ∈ s.edges := by
      rw [hs, Graph.Walk.edges_append]
      simp [Graph.Walk.edges]
    have he2 : e2 ∈ t.edges := by
      have h := Graph.Walk.edges_reverse t
      rw [ht, Graph.Walk.edges_append] at h
      have hmem : e2 ∈ t.edges.reverse := by
        rw [← h]
        simp [Graph.Walk.edges]
      exact List.mem_reverse.mp hmem
    have hmixed : (m2.2 = R.root x ∧ m1.2 = R.s x) ∨ (m2.2 = R.s x ∧ m1.2 = R.root x) := by
      rcases sc_exit R h1 hm1 hw1 with h1r | ⟨h1s, he1m⟩
      · rcases sc_exit R h2 hm2 hw2 with h2r | ⟨h2s, he2m⟩
        · -- Both exits at the root: the common end `m1 = m2` is a tail twice.
          exfalso
          have hm12 : m1 = m2 :=
            Prod.ext (((sc_mem_fibre R).mp hm1).1.trans ((sc_mem_fibre R).mp hm2).1.symm)
              (h1r.trans h2r.symm)
          have hm2t : m2 ∈ t.tails := by
            have hmem : m2 ∈ t.reverse.tails ++ [v] := List.mem_append_left _ hm2rev
            rw [Graph.Walk.tails_reverse_append_start t, List.mem_cons] at hmem
            rcases hmem with h' | h'
            · exact absurd ((congrArg Prod.snd h').symm.trans h2r) hbr
            · exact List.mem_reverse.mp h'
          have hnd' : (s.tails ++ t.tails).Nodup := by
            rw [← hsT]
            exact hnd
          exact (List.nodup_append.mp hnd').2.2 m1 hm1s m2 hm2t hm12
        · exact Or.inr ⟨h2s, h1r⟩
      · rcases sc_exit R h2 hm2 hw2 with h2r | ⟨h2s, he2m⟩
        · exact Or.inl ⟨h2r, h1s⟩
        · -- Both exits at `s x`: the marked edge would be used twice.
          exfalso
          have hee : e1 = e2 := he1m.trans he2m.symm
          have htr' : (s.edges ++ t.edges).Nodup := by
            rw [← hsE]
            exact htr
          exact (List.nodup_append.mp htr').2.2 e1 he1 e2 he2 hee
    have hWin : ∀ z ∈ (q'.reverse.append q).vertices, z ∈ R.fibre x := by
      intro z hz
      rw [Graph.Walk.mem_vertices_append, Graph.Walk.mem_vertices_reverse] at hz
      rcases hz with hz | hz
      · exact hq' z hz
      · exact hq z hz
    obtain ⟨Q, hQl, -, -⟩ := sc_fibre_walk R x (q'.reverse.append q)
      (sc_inr_of_inside R (q'.reverse.append q) hWin)
    obtain ⟨P, hP⟩ := sc_root_s_walk R Q hmixed
    have hfP := hfar x hx P
    have hQlen : (q'.reverse.append q).length = q'.length + q.length := by
      rw [Graph.Walk.length_append, Graph.Walk.length_reverse]
    omega

/-- A cycle of `G` visiting a gadget vertex other than the root is long. -/
theorem long_of_visits [H.Loopless] {g : ℕ}
    (hgirth : ∀ x ∈ V(H), (R.K x).GirthAtLeast g)
    (hfar : ∀ x ∈ V(H), ∀ p : (R.K x).Walk (R.root x) (R.s x), g ≤ p.length + 1)
    (C : Graph.Walk.Cycle (G := R.graph)) {x : α} {w : W} (hw : w ≠ R.root x)
    (hC : (x, w) ∈ C.vertexSupport) : g ≤ C.walk.length := by
  have hV : (x, w) ∈ V(R.graph) := C.vertexSupport_subset_vertexSet hC
  obtain ⟨hx, hwK⟩ := R.mem_vertexSet.mp hV
  have hbt : (x, w) ∈ C.walk.tails := by
    rw [Graph.Walk.Cycle.vertexSupport_eq_tails] at hC
    exact hC
  obtain ⟨D, hDb, hDe, -⟩ := C.exists_rotate hbt
  have hlen : D.walk.length = C.walk.length := by
    rw [Graph.Walk.length_eq_edges_length, Graph.Walk.length_eq_edges_length]
    exact hDe.length_eq
  rw [← hlen]
  refine sc_long_closed R hgirth hfar hx (b := D.base) ?_ ?_ D.walk D.nonempty D.simple D.trail
  · exact (sc_mem_fibre R).mpr ⟨by simp [hDb], by simp only [hDb]; exact hwK⟩
  · rw [hDb]
    exact hw

/-- A cycle of `G` shorter than `g` is a cycle of `H` of the same length avoiding all marked
edges. -/
theorem short_cycle_of_graph [H.Loopless] (hK : ∀ x ∈ V(H), (R.K x).Loopless) {g : ℕ}
    (hgirth : ∀ x ∈ V(H), (R.K x).GirthAtLeast g)
    (hfar : ∀ x ∈ V(H), ∀ p : (R.K x).Walk (R.root x) (R.s x), g ≤ p.length + 1)
    (C : Graph.Walk.Cycle (G := R.graph)) (hC : C.walk.length < g) :
    ∃ D : Graph.Walk.Cycle (G := H), (∀ e ∈ D.walk.edges, ¬ R.Marked e) ∧
      C.walk.edges = D.walk.edges.map Sum.inl ∧
      C.walk.vertices = D.walk.vertices.map fun x => (x, R.root x) := by
  -- Every vertex of `C` is a root, by `long_of_visits`.
  have hvert : ∀ v ∈ C.walk.vertices, v.2 = R.root v.1 := by
    rintro ⟨x, w⟩ hv
    by_contra hne
    have := long_of_visits R hgirth hfar C hne hv
    omega
  -- Hence every edge of `C` is an `inl` edge: an `inr` edge would be a loop of a gadget.
  have hinl : ∀ e' ∈ C.walk.edges, ∃ e, e' = Sum.inl e := by
    intro e' he'
    cases e' with
    | inl e => exact ⟨e, rfl⟩
    | inr z =>
      exfalso
      obtain ⟨y, f⟩ := z
      obtain ⟨a, b, hl, ha, hb⟩ := sc_walk_edge_ends C.walk he'
      obtain ⟨hy, hay, hby, hKl⟩ := R.isLink_inr.1 hl
      have := hK y hy
      have ha2 := hvert a ha
      have hb2 := hvert b hb
      rw [hay] at ha2
      rw [hby] at hb2
      rw [ha2, hb2] at hKl
      exact (R.K y).not_isLoopAt f (R.root y) hKl
  -- The edges of `C` are not marked: a marked edge at `x` would have `s x` as a port.
  have hnm : ∀ e, Sum.inl e ∈ C.walk.edges → ¬ R.Marked e := by
    rintro e he ⟨x, hx, hmx⟩
    obtain ⟨a, b, hl, ha, hb⟩ := sc_walk_edge_ends C.walk he
    obtain ⟨hab, ha2, hb2⟩ := R.isLink_inl.1 hl
    have ha1 := hvert a ha
    have hb1 := hvert b hb
    have hma : R.mark a.1 ≠ e := sc_mark_ne_of_port_root R hab.left_mem (ha2.symm.trans ha1)
    have hmb : R.mark b.1 ≠ e := sc_mark_ne_of_port_root R hab.right_mem (hb2.symm.trans hb1)
    obtain ⟨y, hy⟩ : H.Inc e x := hmx ▸ R.mark_inc x hx
    rcases hy.left_eq_or_eq hab with h | h
    · exact hma (by rw [← h]; exact hmx)
    · exact hmb (by rw [← h]; exact hmx)
  obtain ⟨g', hg'⟩ := List.exists_mem_of_ne_nil C.walk.edges (fun h => by
    have := C.nonempty
    simp [Graph.Walk.length_eq_edges_length, h] at this)
  obtain ⟨e0, rfl⟩ := hinl g' hg'
  obtain ⟨q, hqe, hqv, hqt⟩ := sc_walk_map (H' := H) Prod.fst (Sum.elim id (fun _ => e0))
    C.walk (by
      intro e' a b he' hl _
      obtain ⟨e, rfl⟩ := hinl e' he'
      exact (R.isLink_inl.1 hl).1)
  have hqlen : q.length = C.walk.length := by
    rw [Graph.Walk.length_eq_edges_length, Graph.Walk.length_eq_edges_length, hqe,
      List.length_map]
  have hqpos : 0 < q.length := by
    rw [hqlen]
    exact C.nonempty
  have hqtr : q.edges.Nodup := by
    rw [hqe]
    refine List.Nodup.map_on ?_ (C.trail : C.walk.edges.Nodup)
    intro e1 he1 e2 he2 hee
    obtain ⟨d1, rfl⟩ := hinl e1 he1
    obtain ⟨d2, rfl⟩ := hinl e2 he2
    exact congrArg Sum.inl (show d1 = d2 from hee)
  have hqnd : q.tails.Nodup := by
    rw [hqt]
    refine List.Nodup.map_on ?_ C.simple
    intro v hv v' hv' hvv
    have hvm := (Graph.Walk.mem_vertices_iff_mem_tails_or_eq_end C.walk v).mpr (Or.inl hv)
    have hvm' := (Graph.Walk.mem_vertices_iff_mem_tails_or_eq_end C.walk v').mpr (Or.inl hv')
    have hr : R.root v.1 = R.root v'.1 := by rw [hvv]
    exact Prod.ext hvv ((hvert v hvm).trans (hr.trans (hvert v' hvm').symm))
  refine ⟨⟨⟨C.base.1, q, hqpos, hqtr⟩, hqnd⟩, ?_, ?_, ?_⟩
  · intro e' he'
    change e' ∈ q.edges at he'
    rw [hqe, List.mem_map] at he'
    obtain ⟨g1, hg1, rfl⟩ := he'
    obtain ⟨d, rfl⟩ := hinl g1 hg1
    exact hnm d hg1
  · change C.walk.edges = q.edges.map Sum.inl
    rw [hqe, List.map_map]
    exact (List.map_id _).symm.trans (List.map_congr_left fun g1 hg1 => by
      obtain ⟨d, rfl⟩ := hinl g1 hg1
      rfl)
  · change C.walk.vertices = q.vertices.map (fun x => (x, R.root x))
    rw [hqv, List.map_map]
    exact (List.map_id _).symm.trans (List.map_congr_left fun v hv => Prod.ext rfl (hvert v hv))

/-- A cycle of `H` avoiding all marked edges is a cycle of `G`. -/
theorem cycle_of_unmarked (D : Graph.Walk.Cycle (G := H))
    (hD : ∀ e ∈ D.walk.edges, ¬ R.Marked e) :
    ∃ C : Graph.Walk.Cycle (G := R.graph), C.walk.edges = D.walk.edges.map Sum.inl ∧
      C.walk.vertices = D.walk.vertices.map fun x => (x, R.root x) := by
  obtain ⟨q, hqe, hqv, hqt⟩ := sc_walk_map (H' := R.graph) (fun x => (x, R.root x))
    (Sum.inl : β → β ⊕ (α × F)) D.walk (by
      intro e a b he hl _
      have hnm : ∀ x ∈ V(H), R.mark x ≠ e := fun x hx h => hD e he ⟨x, hx, h⟩
      exact R.isLink_inl.2 ⟨hl, (sc_port_root R (hnm a hl.left_mem)).symm,
        (sc_port_root R (hnm b hl.right_mem)).symm⟩)
  have hqlen : q.length = D.walk.length := by
    rw [Graph.Walk.length_eq_edges_length, Graph.Walk.length_eq_edges_length, hqe,
      List.length_map]
  have hqpos : 0 < q.length := by
    rw [hqlen]
    exact D.nonempty
  have hqtr : q.edges.Nodup := by
    rw [hqe]
    exact List.Nodup.map Sum.inl_injective (D.trail : D.walk.edges.Nodup)
  have hqnd : q.tails.Nodup := by
    rw [hqt]
    exact List.Nodup.map (fun a b h => congrArg Prod.fst h) (D.simple : D.walk.tails.Nodup)
  exact ⟨⟨⟨(D.base, R.root D.base), q, hqpos, hqtr⟩, hqnd⟩, hqe, hqv⟩

end MECD.Section8.Gadgets
