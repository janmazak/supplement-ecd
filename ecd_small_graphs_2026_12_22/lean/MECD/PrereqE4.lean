module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Cubic.Multigraph.Walk
public import Cubic.Multigraph.CycleIncidence
public import Cubic.Multigraph.CutIdentity
public import Mathlib.Data.Set.Finite.Lattice
public import Cubic.Multigraph.Connectivity
public import Cubic.Multigraph.Degree
public import Mathlib.Data.Set.Finite.Lattice

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# General walk lemmas for the shared multigraph framework (E4 prerequisites)

Lemmas about walks in an arbitrary `Graph α β`, with no simplicity assumption. They are stated in
the `Graph` namespace so that they can move into the shared library unchanged. Each has only the
hypotheses it needs.

* `Graph.sideEdges G P`: edges with an end in `P`.
* `Graph.walk_stay`: a walk that starts in a set closed under edges stays in it.
* `Graph.walk_side`: a walk whose tails avoid `v` stays on one side of a partition that is
  closed except at `v`.
* `Graph.closed_walk_pure`: a closed walk of positive length with nodup tails lies on one side
  of such a partition, when the sides cover the vertices other than `v`.
-/

namespace Graph

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Edges with an end in `P`. -/
def sideEdges (G : Graph α β) (P : Set α) : Set β := {e | ∃ x ∈ P, G.Inc e x}

/-- A walk starting in a set closed under edges stays in that set. -/
theorem walk_stay {P : Set α} (hP : ∀ x ∈ P, ∀ (e : β) (y : α), G.IsLink e x y → y ∈ P)
    {a b : α} (p : G.Walk a b) : a ∈ P → b ∈ P := by
  induction p with
  | nil _ => exact id
  | @cons x y _ e h q ih => intro ha; exact ih (hP x ha e y h)

/-- A walk from a vertex of `P` whose tails avoid `v` stays on the side of `P`. The set `P` is
closed under edges except at `v`. -/
theorem walk_side {v : α} {P : Set α}
    (hP : ∀ x ∈ P, ∀ (e : β) (y : α), G.IsLink e x y → y ∈ P ∨ y = v)
    {a b : α} (p : G.Walk a b) :
    a ∈ P → (∀ z ∈ p.tails, z ≠ v) → (∀ e ∈ p.edges, e ∈ sideEdges G P) ∧ (b ≠ v → b ∈ P) := by
  induction p with
  | nil x =>
    intro ha _
    exact ⟨by simp [Graph.Walk.edges], fun _ => ha⟩
  | @cons x y z e h q ih =>
    intro ha htails
    have hT : ∀ w ∈ q.tails, w ≠ v := fun w hw => htails w (by simp [Graph.Walk.tails, hw])
    have hxe : e ∈ sideEdges G P := ⟨x, ha, h.inc_left⟩
    rcases hP x ha e y h with hy | hy
    · obtain ⟨hedges, hend⟩ := ih hy hT
      refine ⟨?_, hend⟩
      intro f hf
      simp only [Graph.Walk.edges, List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact hxe
      · exact hedges f hf
    · subst hy
      cases q with
      | nil _ =>
        refine ⟨?_, fun hne => absurd rfl hne⟩
        intro f hf
        simp only [Graph.Walk.edges, List.mem_cons, List.not_mem_nil, or_false] at hf
        subst hf
        exact hxe
      | cons e' h' q' =>
        have hyT : y ∈ (Graph.Walk.cons e' h' q').tails := by simp [Graph.Walk.tails]
        exact absurd rfl (hT y hyT)

/-- A walk through `v` splits at a visit to `v`: the first half avoids `v` in its tails, the
second half starts at `v`, and the edge and tail lists concatenate. -/
theorem walk_split {v : α} :
    ∀ {x y : α} (p : G.Walk x y), v ∈ p.tails →
      ∃ (p1 : G.Walk x v) (p2 : G.Walk v y),
        p.edges = p1.edges ++ p2.edges ∧ p.tails = p1.tails ++ p2.tails ∧
        (∀ z ∈ p1.tails, z ≠ v) := by
  intro x y p
  induction p with
  | nil _ => intro hv; simp [Graph.Walk.tails] at hv
  | @cons x y z e h q ih =>
    intro hv
    by_cases hxv : x = v
    · subst hxv
      refine ⟨Graph.Walk.nil x, Graph.Walk.cons e h q, ?_, ?_, ?_⟩
      · simp [Graph.Walk.edges]
      · simp [Graph.Walk.tails]
      · intro z hz; simp [Graph.Walk.tails] at hz
    · have hvq : v ∈ q.tails := by
        simp only [Graph.Walk.tails, List.mem_cons] at hv
        rcases hv with h1 | h1
        · exact absurd h1.symm hxv
        · exact h1
      obtain ⟨p1, p2, he, ht, havoid⟩ := ih hvq
      refine ⟨Graph.Walk.cons e h p1, p2, ?_, ?_, ?_⟩
      · simp [Graph.Walk.edges, he]
      · simp [Graph.Walk.tails, ht]
      · intro w hw
        simp only [Graph.Walk.tails, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact hxv
        · exact havoid w hw

/-- The base of a closed walk of positive length is among its tails. -/
theorem base_mem_tails_of_pos {x : α} (p : G.Walk x x) (hpos : 0 < p.length) :
    x ∈ p.tails := by
  cases p with
  | nil _ => simp [Graph.Walk.length] at hpos
  | cons e h q => simp [Graph.Walk.tails]

/-- A closed walk of positive length through a cut vertex `v` is pure: all its edges lie on one
side of the partition `P`, `Q`. The sides cover the vertices other than `v`, and each side is
closed under edges except at `v`. A closed walk with nodup tails visits `v` at most once, so it
splits into a segment from the base to `v` and a segment from `v` back to the base. -/
theorem closed_walk_pure [G.Loopless] {v : α} {P Q : Set α}
    (hP : ∀ x ∈ P, ∀ (e : β) (y : α), G.IsLink e x y → y ∈ P ∨ y = v)
    (hQ : ∀ x ∈ Q, ∀ (e : β) (y : α), G.IsLink e x y → y ∈ Q ∨ y = v)
    (hcov : ∀ x ∈ V(G), x ≠ v → x ∈ P ∨ x ∈ Q)
    {x : α} (p : G.Walk x x) (hpos : 0 < p.length) (hnd : p.tails.Nodup) :
    (∀ e ∈ p.edges, e ∈ sideEdges G P) ∨ (∀ e ∈ p.edges, e ∈ sideEdges G Q) := by
  by_cases hvt : v ∈ p.tails
  · obtain ⟨p1, p2, he, ht, havoid⟩ := walk_split p hvt
    cases p2 with
    | nil _ =>
      cases p1 with
      | nil _ =>
        exfalso
        have hl := Graph.Walk.length_eq_edges_length p
        rw [he] at hl
        simp [Graph.Walk.edges] at hl
        omega
      | cons e' h' q' =>
        exact absurd rfl (havoid _ (by simp [Graph.Walk.tails]))
    | @cons _ y1 _ e0 h0 q0 =>
      have hT : ((Graph.Walk.cons e0 h0 q0 : G.Walk v x).tails) = v :: q0.tails := rfl
      rw [ht, hT] at hnd
      simp only [List.nodup_append, List.nodup_cons] at hnd
      obtain ⟨_, ⟨hvq0, _⟩, _⟩ := hnd
      have hq0 : ∀ w ∈ q0.tails, w ≠ v := fun w hw hwv => hvq0 (hwv ▸ hw)
      have hy1 : y1 ≠ v := by
        intro hy
        cases q0 with
        | nil _ => exact Graph.not_isLoopAt G e0 _ (hy ▸ h0)
        | cons e1 h1 q1 =>
          have hyT : y1 ∈ (Graph.Walk.cons e1 h1 q1).tails := by simp [Graph.Walk.tails]
          exact hq0 y1 hyT hy
      have hy1mem : y1 ∈ V(G) := h0.inc_right.vertex_mem
      -- the whole walk lies on the side of `y1`
      have seg : ∀ X : Set α, (∀ x ∈ X, ∀ (e : β) (y : α), G.IsLink e x y → y ∈ X ∨ y = v) →
          y1 ∈ X → (∀ e ∈ p.edges, e ∈ sideEdges G X) := by
        intro X hX hyX f hf
        rw [he] at hf
        simp only [Graph.Walk.edges, List.mem_append, List.mem_cons] at hf
        rcases hf with hf | rfl | hf
        · cases p1 with
          | nil _ => simp [Graph.Walk.edges] at hf
          | cons e' h' q' =>
            have hxv : x ≠ v := havoid x (by simp [Graph.Walk.tails])
            obtain ⟨_, hxX⟩ := walk_side hX q0 hyX hq0
            exact (walk_side hX _ (hxX hxv) havoid).1 f hf
        · exact ⟨y1, hyX, h0.inc_right⟩
        · exact (walk_side hX q0 hyX hq0).1 f hf
      rcases hcov y1 hy1mem hy1 with hyP | hyQ
      · exact Or.inl (seg P hP hyP)
      · exact Or.inr (seg Q hQ hyQ)
  · have hbase : x ∈ p.tails := base_mem_tails_of_pos p hpos
    have hxv : x ≠ v := fun h => hvt (h ▸ hbase)
    have hxmem : x ∈ V(G) := Graph.Walk.tails_subset_vertexSet p x hbase
    have havoid : ∀ z ∈ p.tails, z ≠ v := fun z hz hzv => hvt (hzv ▸ hz)
    rcases hcov x hxmem hxv with hxP | hxQ
    · exact Or.inl (walk_side hP p hxP havoid).1
    · exact Or.inr (walk_side hQ p hxQ havoid).1

/-- The edges with an end in a finite vertex set, when each vertex has finitely many incident
edges, form a finite set. -/
theorem sideEdges_finite {S : Set α} (hS : S.Finite) (hinc : ∀ x ∈ S, {e : β | G.Inc e x}.Finite) :
    (sideEdges G S).Finite := by
  refine (Set.Finite.biUnion hS fun x hx => hinc x hx).subset ?_
  rintro f ⟨x, hx, hf⟩
  exact Set.mem_biUnion hx hf


/-- Edge-counting identity for a closed side `S` of a cut vertex `v`: `2 |E(S)| = 4 |S| + |J|`,
where `E(S)` are the edges with an end in `S` and `J` those of them that also end at `v`. -/
theorem side_count [G.Loopless] {v : α} {S : Set α} (hSfin : S.Finite) (hvS : v ∉ S)
    (hS4 : ∀ x ∈ S, G.degree x = 4)
    (hclose : ∀ x ∈ S, ∀ (e : β) (y : α), G.IsLink e x y → y ∈ S ∨ y = v)
    (hinc : ∀ x ∈ S, {e : β | G.Inc e x}.Finite) :
    2 * (sideEdges G S).ncard = 4 * S.ncard + {e : β | G.Inc e v ∧ e ∈ sideEdges G S}.ncard := by
  classical
  have hEf : (sideEdges G S).Finite := sideEdges_finite hSfin hinc
  set Sf := hSfin.toFinset with hSf
  set Ef := hEf.toFinset with hEf'
  have hdeg : ∀ x ∈ S, (Ef.filter (fun e => G.Inc e x)).card = 4 := by
    intro x hx
    have h1 : {e : β | G.Inc e x}.ncard = 4 := by
      rw [← Nat.card_coe_set_eq]
      show Nat.card {e : β // G.Inc e x} = 4
      rw [← Graph.degree_eq_incidence_card]
      exact hS4 x hx
    have h2 : {e : β | G.Inc e x} = ↑(Ef.filter (fun e => G.Inc e x)) := by
      ext e
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, hEf', Set.Finite.mem_toFinset]
      constructor
      · intro h; exact ⟨⟨x, hx, h⟩, h⟩
      · intro h; exact h.2
    rw [h2, Set.ncard_coe_finset] at h1
    exact h1
  -- each edge meeting `S` contributes 2 in total to its `S`-incidences and its `v`-incidence
  have hloc : ∀ e ∈ Ef, (Sf.filter (fun x => G.Inc e x)).card +
      (if G.Inc e v then 1 else 0) = 2 := by
    intro e he
    have heS : e ∈ sideEdges G S := (Set.Finite.mem_toFinset hEf).mp he
    obtain ⟨x, hx, hinc'⟩ := heS
    obtain ⟨y, hxy⟩ := hinc'
    by_cases hyv : y = v
    · rw [hyv] at hxy
      have hinv : G.Inc e v := hxy.inc_right
      have hfil : Sf.filter (fun z => G.Inc e z) = {x} := by
        ext z
        simp only [Finset.mem_filter, hSf, Set.Finite.mem_toFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨hz, hzi⟩
          rcases hzi.eq_or_eq_of_isLink hxy with h1 | h1
          · exact h1
          · exact absurd (h1 ▸ hz) hvS
        · rintro rfl
          exact ⟨hx, hxy.inc_left⟩
      rw [hfil, Finset.card_singleton, ite_eq_left hinv]
    · have hyS : y ∈ S := (hclose x hx e y hxy).resolve_right hyv
      have hxy' : x ≠ y := by
        intro h
        subst h
        exact Graph.not_isLoopAt G e _ hxy
      have hfil : Sf.filter (fun z => G.Inc e z) = {x, y} := by
        ext z
        simp only [Finset.mem_filter, hSf, Set.Finite.mem_toFinset, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨_, hzi⟩
          exact hzi.eq_or_eq_of_isLink hxy
        · rintro (rfl | rfl)
          · exact ⟨hx, hxy.inc_left⟩
          · exact ⟨hyS, hxy.inc_right⟩
      have hnv : ¬ G.Inc e v := by
        intro hinv
        rcases hinv.eq_or_eq_of_isLink hxy with h1 | h1
        · exact hvS (h1 ▸ hx)
        · exact hyv h1.symm
      rw [hfil, Finset.card_pair hxy', ite_eq_right hnv]
  -- double counting the incidences between `Sf` and `Ef`
  have hdc : ∑ x ∈ Sf, (Ef.filter (fun e => G.Inc e x)).card =
      ∑ e ∈ Ef, (Sf.filter (fun x => G.Inc e x)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hLHS : ∑ x ∈ Sf, (Ef.filter (fun e => G.Inc e x)).card = 4 * Sf.card := by
    rw [Finset.sum_congr rfl (fun x hx => hdeg x ((Set.Finite.mem_toFinset hSfin).mp hx)),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum2 : ∑ e ∈ Ef, ((Sf.filter (fun x => G.Inc e x)).card +
      (if G.Inc e v then 1 else 0)) = ∑ e ∈ Ef, 2 :=
    Finset.sum_congr rfl (fun e he => hloc e he)
  rw [Finset.sum_add_distrib, ← hdc, hLHS, Finset.sum_const, smul_eq_mul,
    ← Finset.card_filter] at hsum2
  have hJ : {e : β | G.Inc e v ∧ e ∈ sideEdges G S} = ↑(Ef.filter (fun e => G.Inc e v)) := by
    ext e
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, hEf', Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩; exact ⟨h1, h2⟩
  rw [Set.ncard_eq_toFinset_card (sideEdges G S) hEf, Set.ncard_eq_toFinset_card S hSfin, hJ,
    Set.ncard_coe_finset, ← hSf, ← hEf']
  omega


/-! ### Walk and cycle counting lemmas (odd passage, cycle lengths)

A walk is a path when its vertex list has no repetition. Parallel edges give distinct walks, so a
path can use two parallel edges only through two different vertex pairs; the edge-identity lemmas
below show that a vertex-nodup walk has distinct edge identities. -/

namespace Walk

/-- A walk is a path when its vertex list has no repetition. -/
def IsPath {x y : α} (p : G.Walk x y) : Prop := p.vertices.Nodup

theorem vertices_length {x y : α} (p : G.Walk x y) : p.vertices.length = p.length + 1 := by
  induction p with
  | nil _ => rfl
  | cons e h q ih => simp [Graph.Walk.vertices, Graph.Walk.length, ih]

theorem tails_length {x y : α} (p : G.Walk x y) : p.tails.length = p.length := by
  induction p with
  | nil _ => rfl
  | cons e h q ih => simp [Graph.Walk.tails, Graph.Walk.length, ih]

/-- A path has fewer edges than the ambient vertex type has elements. -/
theorem IsPath.length_lt_card [Fintype α] {x y : α} {p : G.Walk x y} (hp : p.IsPath) :
    p.length < Fintype.card α := by
  have h : p.vertices.length ≤ Fintype.card α := hp.length_le_card
  rw [vertices_length] at h
  omega

/-- Every edge identity of a walk has both ends among the walk's vertices. -/
theorem mem_edges_ends {x y : α} (p : G.Walk x y) {e : β} (he : e ∈ p.edges) :
    ∃ u w, u ∈ p.vertices ∧ w ∈ p.vertices ∧ G.IsLink e u w := by
  induction p with
  | nil _ => simp [Graph.Walk.edges] at he
  | @cons x' y' z f h q ih =>
    simp only [Graph.Walk.edges, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨x', y', List.mem_cons_self, List.mem_cons_of_mem _ (Graph.Walk.start_mem_vertices q),
        h⟩
    · obtain ⟨u, w, hu, hw, hl⟩ := ih he
      exact ⟨u, w, List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hw, hl⟩

/-- The edge identities of a path are distinct. -/
theorem IsPath.edges_nodup {x y : α} {p : G.Walk x y} (hp : p.IsPath) : p.edges.Nodup := by
  induction p with
  | nil _ => simp [Graph.Walk.edges]
  | @cons x' y' z f h q ih =>
    have hnd : (x' :: q.vertices).Nodup := hp
    rw [List.nodup_cons] at hnd
    simp only [Graph.Walk.edges, List.nodup_cons]
    refine ⟨fun hf => ?_, ih hnd.2⟩
    obtain ⟨u, w, hu, hw, hl⟩ := mem_edges_ends q hf
    rcases h.inc_left.eq_or_eq_of_isLink hl with rfl | rfl
    · exact hnd.1 hu
    · exact hnd.1 hw

/-- The number of vertices of a closed cycle with nodup tails is at most the number of vertices of
the ambient type. -/
theorem Cycle.length_le_card [Fintype α] (C : Graph.Walk.Cycle (G := G)) :
    C.walk.length ≤ Fintype.card α := by
  have h : C.walk.tails.length ≤ Fintype.card α := C.simple.length_le_card
  rwa [tails_length] at h

/-- A cycle of length one is a loop, which a loopless graph does not have. -/
theorem Cycle.length_ne_one [G.Loopless] (C : Graph.Walk.Cycle (G := G)) :
    C.walk.length ≠ 1 := by
  obtain ⟨⟨base, walk, hpos, htrail⟩, hsimple⟩ := C
  cases walk with
  | nil => simp [Graph.Walk.length] at hpos
  | @cons _ y _ e h p =>
    intro hlen
    cases p with
    | nil => exact h.ne rfl
    | cons f h' q => simp [Graph.Walk.length] at hlen

/-- A cycle of length two in a simple graph would repeat an edge identity. -/
theorem Cycle.length_ne_two [G.Simple] (C : Graph.Walk.Cycle (G := G)) :
    C.walk.length ≠ 2 := by
  obtain ⟨⟨base, walk, hpos, htrail⟩, hsimple⟩ := C
  cases walk with
  | nil => simp [Graph.Walk.length] at hpos
  | @cons _ y _ e h p =>
    intro hlen
    cases p with
    | nil => simp [Graph.Walk.length] at hlen
    | @cons _ z _ f h' q =>
      cases q with
      | nil =>
        have hne : e ≠ f := by
          simpa [Graph.Walk.IsTrail, Graph.Walk.edges] using htrail
        exact hne (h.eq h'.symm)
      | cons _ _ _ => simp [Graph.Walk.length] at hlen

end Walk

/-! ### Splitting closed walks and cycles at an edge

A cycle through an edge `e` is the edge `e` followed by a vertex-nodup path `R` from the far end of
`e` back to its near end. The lemmas below are the list identities behind this. -/

namespace Walk

/-- Every edge occurrence of a walk splits the walk around that occurrence. -/
theorem exists_split_edge {a b : α} (W : G.Walk a b) {e : β} (he : e ∈ W.edges) :
    ∃ (x y : α) (h : G.IsLink e x y) (p : G.Walk a x) (q : G.Walk y b),
      W = p.append (Graph.Walk.cons e h q) := by
  induction W with
  | nil _ => simp [Graph.Walk.edges] at he
  | @cons x' y' z f hf q ih =>
    simp only [Graph.Walk.edges, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨x', y', hf, Graph.Walk.nil x', q, rfl⟩
    · obtain ⟨x, y, h, p, r, hW⟩ := ih he
      exact ⟨x, y, h, Graph.Walk.cons f hf p, r, by rw [hW]; rfl⟩

/-- A cycle through an edge `e` is `e` followed by a vertex-nodup path `R` from the far end of `e`
back to its near end. The edges of the cycle are exactly `e` and the edges of `R`, and `e` does
not occur in `R`. -/
theorem Cycle.exists_path_of_mem_edges (C : Graph.Walk.Cycle (G := G)) {e : β}
    (he : e ∈ C.walk.edges) :
    ∃ (x y : α) (_h : G.IsLink e x y) (R : G.Walk y x), R.IsPath ∧
      (∀ f, f ∈ C.walk.edges ↔ f = e ∨ f ∈ R.edges) ∧ e ∉ R.edges ∧
      C.walk.length = R.length + 1 ∧ (∀ z ∈ R.vertices, z ∈ C.walk.tails) := by
  obtain ⟨x, y, h, p, q, hW⟩ := exists_split_edge C.walk he
  have htails : (p.append (Graph.Walk.cons e h q)).tails.Nodup := by
    rw [← hW]; exact C.simple
  have htrail : (p.append (Graph.Walk.cons e h q)).edges.Nodup := by
    rw [← hW]; exact C.trail
  refine ⟨x, y, h, q.append p, ?_, ?_, ?_, ?_, ?_⟩
  · -- the vertices of `q.append p` are a permutation of the tails of the cycle
    show (q.append p).vertices.Nodup
    rw [Graph.vertices_eq_tails_append, Graph.Walk.tails_append_split]
    have hperm : (q.tails ++ p.tails ++ [x]).Perm (p.tails ++ x :: q.tails) :=
      (List.perm_append_singleton x _).trans
        (((List.perm_append_comm).cons x).trans List.perm_middle.symm)
    rw [Graph.Walk.tails_append_split] at htails
    exact hperm.nodup_iff.mpr htails
  · intro f
    rw [hW, Graph.Walk.edges_append p, Graph.Walk.edges_append q]
    simp only [Graph.Walk.edges, List.mem_append, List.mem_cons]
    tauto
  · intro hin
    have htr : (p.edges ++ (e :: q.edges)).Nodup := by
      have h' := htrail
      rw [Graph.Walk.edges_append] at h'
      simpa [Graph.Walk.edges] using h'
    have hnd := List.nodup_append.mp htr
    rw [Graph.Walk.edges_append] at hin
    rcases List.mem_append.mp hin with h1 | h1
    · exact (List.nodup_cons.mp hnd.2.1).1 h1
    · exact hnd.2.2 e h1 e (List.mem_cons_self) rfl
  · rw [hW, length_append, length_append]
    simp [Graph.Walk.length]
    omega
  · intro z hz
    rw [hW, Graph.Walk.tails_append_split]
    rw [Graph.vertices_eq_tails_append, Graph.Walk.tails_append_split] at hz
    simp only [Graph.Walk.tails, List.mem_append, List.mem_cons] at hz ⊢
    tauto

end Walk

end Graph
