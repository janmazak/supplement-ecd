module

public import MECD.PoleLemmaAbstract
public import MECD.PoleOddPassage
public import MECD.PrereqE4e

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Pulling the pole runs back to the piece (E4h, obligation 6)

Given an embedding `f : Graph.Embedding Q X` whose image is the pole `P`, and the runs `R`, `R₁` and
the pure cycles of an ecd of `X` (from `Graph.pole_cover`), the runs and the pure cycles pull back to
`Q`. They form a `MECD.TwoPathEvenCyclePartition` of `Q`, so `MECD.HasOddPassage Q T` makes both runs
odd.

* `Graph.PolePartition.pull_path`: a vertex-simple walk inside the image pulls back to a vertex-simple
  walk of the same length;
* `Graph.PolePartition.pull_cycle`: an elementary cycle inside the image pulls back to an elementary cycle;
* `Graph.PolePartition.odd_runs`: the two runs of the pole are odd.
-/

namespace Graph

universe u v w z

namespace PolePartition

variable {α : Type u} {β : Type v} {W : Type w} {F : Type z}

/-- The vertices of a walk with inside edges, and at least one edge, lie in the pole. -/
theorem vertices_mem_of_inside {X : Graph α β} {P : Set α} :
    ∀ {x y : α} (p : X.Walk x y), (∀ e ∈ p.edges, InsideEdge X P e) → p.edges ≠ [] →
      ∀ z ∈ p.vertices, z ∈ P := by
  intro x y p
  induction p with
  | nil _ => intro _ h; exact absurd rfl h
  | @cons x0 y0 z0 e h q ih =>
      intro hin _ z hz
      have hx : x0 ∈ P ∧ y0 ∈ P := hin e (by simp [Graph.Walk.edges]) x0 y0 h
      have hq : ∀ g ∈ q.edges, InsideEdge X P g := fun g hg => hin g (by simp [Graph.Walk.edges, hg])
      simp only [Graph.Walk.vertices, List.mem_cons] at hz
      rcases hz with hz | hz
      · rw [hz]; exact hx.1
      · by_cases hqe : q.edges = []
        · have hzy : z = y0 := by
            cases q with
            | nil _ => simpa [Graph.Walk.vertices] using hz
            | cons _ _ _ => simp [Graph.Walk.edges] at hqe
          rw [hzy]; exact hx.2
        · exact ih hq hqe z hz

/-- Pulling back a vertex-simple walk of the image: the pulled-back walk is vertex-simple of the same
length, with the same ends preimages. -/
theorem pull_path {Q : Graph W F} {X : Graph α β} (f : Graph.Embedding Q X) {x y : α}
    (p : X.Walk x y) (hp : p.IsPath) (hx : x ∈ Set.range f.vertexMap)
    (hv : ∀ z ∈ p.vertices, z ∈ Set.range f.vertexMap)
    (he : ∀ e ∈ p.edges, e ∈ Set.range f.edgeMap) :
    ∃ (x' y' : W) (q : Q.Walk x' y'), f.vertexMap x' = x ∧ f.vertexMap y' = y ∧
      q.edges.map f.edgeMap = p.edges ∧ q.IsPath ∧ q.length = p.length := by
  obtain ⟨x', y', q, hx', hy', he', ht'⟩ := Graph.Walk.exists_pullback f p hx hv he
  refine ⟨x', y', q, hx', hy', he', ?_, ?_⟩
  · have hvq : q.vertices.map f.vertexMap = p.vertices := by
      rw [Graph.vertices_eq_tails_append, Graph.vertices_eq_tails_append, List.map_append,
        ht']
      simp [hy']
    show q.vertices.Nodup
    exact List.Nodup.of_map f.vertexMap (by rw [hvq]; exact hp)
  · rw [Graph.Walk.length_eq_edges_length, Graph.Walk.length_eq_edges_length, ← he']
    simp

/-- Pulling back an elementary cycle of the image: the pulled-back cycle has the same length, and
its edges are exactly the preimages of the edges of the cycle. -/
theorem pull_cycle {Q : Graph W F} {X : Graph α β} (f : Graph.Embedding Q X)
    (C : Graph.Walk.Cycle (G := X)) (hv : ∀ z ∈ C.walk.vertices, z ∈ Set.range f.vertexMap)
    (he : ∀ e ∈ C.walk.edges, e ∈ Set.range f.edgeMap) :
    ∃ C' : Graph.Walk.Cycle (G := Q), (∀ e, e ∈ C'.walk.edges ↔ f.edgeMap e ∈ C.walk.edges) ∧
      C'.walk.length = C.walk.length := by
  obtain ⟨x', y', q, hx', hy', he', ht'⟩ :=
    Graph.Walk.exists_pullback f C.walk (hv C.base (Graph.Walk.start_mem_vertices C.walk))
      hv he
  have hxy : y' = x' := f.vertexMap_injective (hy'.trans hx'.symm)
  subst hxy
  have hlen : q.length = C.walk.length := by
    rw [Graph.Walk.length_eq_edges_length, Graph.Walk.length_eq_edges_length, ← he']
    simp
  refine ⟨{ base := y', walk := q, nonempty := ?_, trail := ?_, simple := ?_ }, ?_, hlen⟩
  · rw [hlen]; exact C.nonempty
  · show q.edges.Nodup
    exact List.Nodup.of_map f.edgeMap (by rw [he']; exact C.trail)
  · show q.tails.Nodup
    exact List.Nodup.of_map f.vertexMap (by rw [ht']; exact C.simple)
  · intro e
    show e ∈ q.edges ↔ f.edgeMap e ∈ C.walk.edges
    rw [← he']
    constructor
    · intro h; exact List.mem_map_of_mem h
    · intro h
      obtain ⟨g, hg, hge⟩ := List.mem_map.mp h
      have : g = e := f.edgeMap_injective hge
      rw [← this]; exact hg

/-- A walk with an edge lies in the edge set of the graph. -/
theorem edge_mem_of_walk {X : Graph α β} {x y : α} (p : X.Walk x y) {e : β} (he : e ∈ p.edges) :
    e ∈ E(X) := by
  obtain ⟨u, w, -, -, hl⟩ := Graph.Walk.mem_edges_ends p he
  exact Graph.Inc.edge_mem (show X.Inc e u from ⟨w, hl⟩)

/-- The two runs of a pole, with the pure cycles, form an odd-passage partition of the piece `Q`. -/
theorem odd_runs {Q : Graph W F} {X : Graph α β} (f : Graph.Embedding Q X) {P : Set α}
    (hP : P = Set.range f.vertexMap)
    (hinside : ∀ g, g ∈ E(X) → InsideEdge X P g → g ∈ Set.range f.edgeMap)
    {D : Graph.EvenCycleDecomposition X} {x y z w : α} (R : X.Walk x y) (R₁ : X.Walk z w)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (hterm : ∀ q, IsTerminal X P q ↔ q = x ∨ q = y ∨ q = z ∨ q = w)
    (hRpath : R.IsPath) (hRP : ∀ q ∈ R.vertices, q ∈ P) (hRI : ∀ g ∈ R.edges, InsideEdge X P g)
    (hR₁path : R₁.IsPath) (hR₁P : ∀ q ∈ R₁.vertices, q ∈ P) (hR₁I : ∀ g ∈ R₁.edges, InsideEdge X P g)
    (hdisj : ∀ g ∈ R.edges, g ∉ R₁.edges)
    (hpure : ∀ k : Fin D.count, (∀ e ∈ (D.cycles k).walk.edges, InsideEdge X P e) →
      ∀ g ∈ R.edges ++ R₁.edges, g ∉ (D.cycles k).walk.edges)
    (hcov : ∀ g, InsideEdge X P g → (∃ k, g ∈ (D.cycles k).walk.edges) →
      g ∈ R.edges ∨ g ∈ R₁.edges ∨
        ∃ k, (∀ e ∈ (D.cycles k).walk.edges, InsideEdge X P e) ∧ g ∈ (D.cycles k).walk.edges)
    (hHOP : MECD.HasOddPassage Q {q | IsTerminal X P (f.vertexMap q)}) :
    Odd R.length ∧ Odd R₁.length := by
  classical
  have hPr : ∀ q, q ∈ P ↔ q ∈ Set.range f.vertexMap := fun q => by rw [hP]
  obtain ⟨x', y', Rq, hx', hy', hRe, hRq, hRlen⟩ :=
    pull_path f R hRpath ((hPr x).mp (hRP x (Graph.Walk.start_mem_vertices R)))
      (fun q hq => (hPr q).mp (hRP q hq)) (fun e he => hinside e (edge_mem_of_walk R he) (hRI e he))
  obtain ⟨z', w', R₁q, hz', hw', hR₁e, hR₁q, hR₁len⟩ :=
    pull_path f R₁ hR₁path ((hPr z).mp (hR₁P z (Graph.Walk.start_mem_vertices R₁)))
      (fun q hq => (hPr q).mp (hR₁P q hq))
      (fun e he => hinside e (edge_mem_of_walk R₁ he) (hR₁I e he))
  have hne : ∀ k : Fin D.count, (D.cycles k).walk.edges ≠ [] := by
    intro k h
    have hpos := (D.cycles k).nonempty
    rw [Graph.Walk.length_eq_edges_length, h] at hpos
    simp at hpos
  -- the pure cycles, pulled back
  let S := {k : Fin D.count // ∀ e ∈ (D.cycles k).walk.edges, InsideEdge X P e}
  have hcyc : ∀ k : S, ∃ C' : Graph.Walk.Cycle (G := Q),
      (∀ e, e ∈ C'.walk.edges ↔ f.edgeMap e ∈ (D.cycles k.1).walk.edges) ∧
        C'.walk.length = (D.cycles k.1).walk.length := by
    intro k
    apply pull_cycle f (D.cycles k.1)
    · intro v hv
      exact (hPr v).mp (vertices_mem_of_inside (D.cycles k.1).walk k.2 (hne k.1) v hv)
    · intro e he
      exact hinside e (edge_mem_of_walk (D.cycles k.1).walk he) (k.2 e he)
  choose Ck hCk using hcyc
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  have dist : ∀ {p q : W} {m n : α}, f.vertexMap p = m → f.vertexMap q = n → m ≠ n → p ≠ q :=
    fun hp hq hmn hpq => hmn (by rw [← hp, ← hq, hpq])
  have hx'y' : x' ≠ y' := dist hx' hy' hxy
  have hx'z' : x' ≠ z' := dist hx' hz' hxz
  have hx'w' : x' ≠ w' := dist hx' hw' hxw
  have hy'z' : y' ≠ z' := dist hy' hz' hyz
  have hy'w' : y' ≠ w' := dist hy' hw' hyw
  have hz'w' : z' ≠ w' := dist hz' hw' hzw
  have memP : ∀ q : W, f.vertexMap q ∈ Set.range f.vertexMap := fun q => ⟨q, rfl⟩
  let Pt : MECD.TwoPathEvenCyclePartition Q x' y' z' w' :=
    { path₁ := Rq
      path₁_isPath := hRq
      path₂ := R₁q
      path₂_isPath := hR₁q
      terminals_distinct := ⟨hx'y', hx'z', hx'w', hy'z', hy'w', hz'w'⟩
      cycleCount := Fintype.card S
      cycle := fun i => Ck (e i)
      cycles_even := fun i => by
        rw [(hCk (e i)).2]
        exact D.even (e i).1
      paths_edge_disjoint := by
        intro g h1 h2
        have hA : f.edgeMap g ∈ R.edges := by
          rw [← hRe]; exact List.mem_map_of_mem h1
        have hB : f.edgeMap g ∈ R₁.edges := by
          rw [← hR₁e]; exact List.mem_map_of_mem h2
        exact hdisj _ hA hB
      path₁_cycle_edge_disjoint := by
        intro i g h1 h2
        have hA : f.edgeMap g ∈ R.edges := by
          rw [← hRe]; exact List.mem_map_of_mem h1
        exact hpure (e i).1 (e i).2 (f.edgeMap g) (List.mem_append_left _ hA)
          (((hCk (e i)).1 g).mp h2)
      path₂_cycle_edge_disjoint := by
        intro i g h1 h2
        have hA : f.edgeMap g ∈ R₁.edges := by
          rw [← hR₁e]; exact List.mem_map_of_mem h1
        exact hpure (e i).1 (e i).2 (f.edgeMap g) (List.mem_append_right _ hA)
          (((hCk (e i)).1 g).mp h2)
      cycles_edge_disjoint := by
        intro i j g hij h1 h2
        have hi : f.edgeMap g ∈ (D.cycles (e i).1).walk.edges := ((hCk (e i)).1 g).mp h1
        have hj : f.edgeMap g ∈ (D.cycles (e j).1).walk.edges := ((hCk (e j)).1 g).mp h2
        have hk : (e i).1 = (e j).1 := D.unique hi hj
        exact hij (e.injective (Subtype.ext hk))
      edge_partition := by
        intro g
        constructor
        · intro hg
          obtain ⟨a, b, hab⟩ := (Q.edge_mem_iff_exists_isLink g).mp hg
          have hfin : InsideEdge X P (f.edgeMap g) :=
            PoleRuns.inside_of_link ((f.isLink_iff g a b).mp hab) ((hPr _).mpr (memP a))
              ((hPr _).mpr (memP b))
          have hmemE : f.edgeMap g ∈ E(X) := (f.edge_mem_iff g).mp hg
          obtain ⟨k, hk⟩ := (D.covers (f.edgeMap g)).mp hmemE
          rcases hcov (f.edgeMap g) hfin ⟨k, hk⟩ with h | h | ⟨k', hk'pure, hk'mem⟩
          · left
            rw [← hRe] at h
            obtain ⟨g', hg', hgg⟩ := List.mem_map.mp h
            rw [← f.edgeMap_injective hgg]; exact hg'
          · right; left
            rw [← hR₁e] at h
            obtain ⟨g', hg', hgg⟩ := List.mem_map.mp h
            rw [← f.edgeMap_injective hgg]; exact hg'
          · right; right
            refine ⟨e.symm ⟨k', hk'pure⟩, ?_⟩
            have hi : (e (e.symm ⟨k', hk'pure⟩)).1 = k' :=
              congrArg Subtype.val (Equiv.apply_symm_apply e _)
            rw [(hCk (e (e.symm ⟨k', hk'pure⟩))).1 g, hi]
            exact hk'mem
        · rintro (h | h | ⟨i, hi⟩)
          · exact edge_mem_of_walk Rq h
          · exact edge_mem_of_walk R₁q h
          · exact edge_mem_of_walk (Ck (e i)).walk hi }
  have hodd := hHOP x' y' z' w'
    (by show IsTerminal X P (f.vertexMap x'); rw [hx']; exact (hterm x).mpr (Or.inl rfl))
    (by show IsTerminal X P (f.vertexMap y'); rw [hy']; exact (hterm y).mpr (Or.inr (Or.inl rfl)))
    (by show IsTerminal X P (f.vertexMap z'); rw [hz']; exact (hterm z).mpr (Or.inr (Or.inr (Or.inl rfl))))
    (by show IsTerminal X P (f.vertexMap w'); rw [hw']; exact (hterm w).mpr (Or.inr (Or.inr (Or.inr rfl))))
    hx'y' hx'z' hx'w' hy'z' hy'w' hz'w' Pt
  constructor
  · rw [← hRlen]; exact hodd.1
  · rw [← hR₁len]; exact hodd.2

end PolePartition

end Graph
