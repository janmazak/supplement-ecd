module

public import Cubic.Multigraph.Decomposition
public import Cubic.Multigraph.Degree
public import Cubic.Multigraph.CycleIncidence
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Veblen's cycle decomposition of even edge sets

In a finite loopless multigraph, a finite set `S` of edges in which every vertex meets an even
number of edges of `S` splits into pairwise edge-disjoint elementary cycles that cover exactly `S`
(`Graph.exists_cycle_family`). Parallel edges are distinct edges, so a digon is a cycle of length
two. Taking `S = E(G)` gives a cycle decomposition of an even-degree multigraph
(`Graph.exists_cycleDecomposition_of_even_degree`).

Caution: these are decompositions into elementary cycles of arbitrary lengths. They are not
decompositions into even cycles. An even-degree graph has a cycle partition, but its cycles need
not have even length; `Graph.EvenCycleDecomposition` is a stronger witness that is not the
unconditional output of Veblen's theorem.
-/

namespace Graph

open scoped Classical

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- A finite decomposition of the actual edge set into elementary cycles, with no restriction on
their lengths. Parallel edges stay distinct, and a digon is a cycle of length two. Every
`Graph.EvenCycleDecomposition` is a cycle decomposition by forgetting evenness. -/
structure CycleDecomposition (G : Graph α β) where
  /-- The number of cycles in the decomposition. -/
  count : ℕ
  /-- The cycles, indexed by `Fin count`. -/
  cycles : Fin count → Walk.Cycle (G := G)
  /-- Every actual edge lies in some cycle of the family. -/
  covers : ∀ e, e ∈ E(G) ↔ ∃ i, e ∈ (cycles i).walk.edges
  /-- Distinct indexed cycles share no edge identity. -/
  unique : ∀ {e : β} {i j : Fin count}, e ∈ (cycles i).walk.edges → e ∈ (cycles j).walk.edges → i = j

namespace CycleDecomposition

variable {G : Graph α β}

/-- Edge occurrence in one member of a cycle decomposition. -/
def Occurs (D : CycleDecomposition G) (i : Fin D.count) (e : β) : Prop :=
  e ∈ (D.cycles i).walk.edges

end CycleDecomposition

/-- Forgetting evenness turns an even cycle decomposition into a cycle decomposition. -/
def EvenCycleDecomposition.toCycleDecomposition {G : Graph α β}
    (D : EvenCycleDecomposition G) : CycleDecomposition G where
  count := D.count
  cycles := D.cycles
  covers := D.covers
  unique := D.unique

/-- Every even cycle decomposition is a cycle decomposition. -/
instance {G : Graph α β} : Coe (EvenCycleDecomposition G) (CycleDecomposition G) :=
  ⟨EvenCycleDecomposition.toCycleDecomposition⟩

/-- Number of edges of the finite set `S` that are incident to `x`. -/
noncomputable def incCount (G : Graph α β) (S : Finset β) (x : α) : ℕ :=
  (S.filter (fun e => G.Inc e x)).card

/-- A vertex outside `V(G)` meets no edge, so its degree vanishes. -/
theorem degree_eq_zero_of_notMem {G : Graph α β} [G.Loopless] {x : α} (hx : x ∉ V(G)) :
    G.degree x = 0 := by
  have : IsEmpty {e // G.Inc e x} := ⟨fun e => hx e.2.vertex_mem⟩
  rw [Graph.degree_eq_incidence_card]
  exact Nat.card_of_isEmpty

/-- A vertex outside `V(G)` meets no edge, so its incidence count vanishes. -/
theorem incCount_eq_zero_of_notMem {G : Graph α β} {S : Finset β} {x : α} (hx : x ∉ V(G)) :
    incCount G S x = 0 := by
  unfold incCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun _ _ he => hx he.vertex_mem

/-- Even incidence counts on the vertex set give even incidence counts at every vertex. -/
theorem even_incCount_of_forall_mem {G : Graph α β} {S : Finset β}
    (heven : ∀ x ∈ V(G), Even (incCount G S x)) (x : α) : Even (incCount G S x) := by
  by_cases hx : x ∈ V(G)
  · exact heven x hx
  · rw [incCount_eq_zero_of_notMem hx]
    exact ⟨0, rfl⟩

/-- A walk whose traversed edges lie in `S` and whose vertex list is nodup. -/
def IsPathIn (G : Graph α β) (S : Finset β) {x y : α} (p : G.Walk x y) : Prop :=
  (∀ e ∈ p.edges, e ∈ S) ∧ p.vertices.Nodup

namespace Walk

variable {G : Graph α β}

/-- Both ends of an edge traversed by a walk lie on the walk. -/
private theorem left_mem_vertices_of_mem_edges {x y : α} (p : G.Walk x y) {e : β} {v u : α}
    (he : e ∈ p.edges) (hl : G.IsLink e v u) : v ∈ p.vertices ∧ u ∈ p.vertices := by
  induction p with
  | nil => simp [Graph.Walk.edges] at he
  | @cons a b c f h q ih =>
    simp only [Graph.Walk.edges, List.mem_cons] at he
    rcases he with rfl | he
    · have hv : v = a ∨ v = b := hl.inc_left.eq_or_eq_of_isLink h
      have hu : u = a ∨ u = b := hl.inc_right.eq_or_eq_of_isLink h
      have ha : a ∈ (Graph.Walk.cons e h q).vertices := Graph.Walk.start_mem_vertices _
      have hb : b ∈ (Graph.Walk.cons e h q).vertices :=
        List.mem_cons_of_mem _ (Graph.Walk.start_mem_vertices q)
      constructor
      · rcases hv with h1 | h1 <;> rw [h1] <;> assumption
      · rcases hu with h1 | h1 <;> rw [h1] <;> assumption
    · obtain ⟨h1, h2⟩ := ih he
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

/-- A walk with distinct vertices traverses distinct edges. -/
theorem edges_nodup_of_vertices_nodup {x y : α} (p : G.Walk x y)
    (hp : p.vertices.Nodup) : p.edges.Nodup := by
  induction p with
  | nil => simp [Graph.Walk.edges]
  | @cons a b c f h q ih =>
    have hq : q.vertices.Nodup := (List.nodup_cons.mp hp).2
    have hnot : a ∉ q.vertices := (List.nodup_cons.mp hp).1
    simp only [Graph.Walk.edges, List.nodup_cons]
    refine ⟨?_, ih hq⟩
    intro hf
    exact hnot (left_mem_vertices_of_mem_edges q hf h).1

/-- A closed walk with distinct vertices is the empty walk. -/
theorem edges_eq_nil_of_closed_nodup {w : α} (p : G.Walk w w)
    (hp : p.vertices.Nodup) : p.edges = [] := by
  cases p with
  | nil => rfl
  | @cons _ _ _ f h q =>
    exact ((List.nodup_cons.mp hp).1 (Graph.Walk.finish_mem_vertices q)).elim

/-- Two edges of a walk with distinct vertices that are both incident to its end are equal. -/
theorem eq_of_inc_end {x y : α} (p : G.Walk x y) (hp : p.vertices.Nodup) {e f : β}
    (he : e ∈ p.edges) (hf : f ∈ p.edges) (hie : G.Inc e y) (hif : G.Inc f y) : e = f := by
  induction p with
  | nil => simp [Graph.Walk.edges] at he
  | @cons a b c g h q ih =>
    have hq : q.vertices.Nodup := (List.nodup_cons.mp hp).2
    have hnot : a ∉ q.vertices := (List.nodup_cons.mp hp).1
    have hcq : c ∈ q.vertices := Graph.Walk.finish_mem_vertices q
    simp only [Graph.Walk.edges, List.mem_cons] at he hf
    rcases he with he | he <;> rcases hf with hf | hf
    · rw [he, hf]
    · exfalso
      rw [he] at hie
      rcases hie.eq_or_eq_of_isLink h with hca | hcb
      · exact hnot (hca ▸ hcq)
      · subst hcb
        have h0 := edges_eq_nil_of_closed_nodup q hq
        rw [h0] at hf
        simp at hf
    · exfalso
      rw [hf] at hif
      rcases hif.eq_or_eq_of_isLink h with hca | hcb
      · exact hnot (hca ▸ hcq)
      · subst hcb
        have h0 := edges_eq_nil_of_closed_nodup q hq
        rw [h0] at he
        simp at he
    · exact ih hq he hf hie hif

/-- A nonempty walk leaves its end along an edge: some traversed edge is incident to the end. -/
theorem exists_mem_edges_inc_end {x y : α} (p : G.Walk x y) (hpos : 0 < p.length) :
    ∃ g ∈ p.edges, G.Inc g y := by
  induction p with
  | nil => simp [Graph.Walk.length] at hpos
  | @cons a b c g h q ih =>
    cases q with
    | nil => exact ⟨g, by simp [Graph.Walk.edges], h.inc_right⟩
    | cons f h' q' =>
      obtain ⟨k, hk, hkinc⟩ := ih (by simp [Graph.Walk.length])
      refine ⟨k, ?_, hkinc⟩
      simp only [Graph.Walk.edges, List.mem_cons] at hk ⊢
      exact Or.inr hk

/-- Appending one edge at the end adds the new end to the vertex list. -/
theorem vertices_append_single {x y z : α} (p : G.Walk x y) {f : β} (h : G.IsLink f y z) :
    (p.append (Graph.Walk.cons f h (Graph.Walk.nil z))).vertices = p.vertices ++ [z] := by
  induction p with
  | nil u => simp [Graph.Walk.append, Graph.Walk.vertices]
  | @cons a b c e h' q ih => simp [Graph.Walk.append, Graph.Walk.vertices, ih]

/-- Tails of a concatenation. -/
theorem tails_append' {x y z : α} (p : G.Walk x y) (q : G.Walk y z) :
    (p.append q).tails = p.tails ++ q.tails := by
  induction p with
  | nil u => simp [Graph.Walk.append, Graph.Walk.tails]
  | @cons a b c e h p ih => simp [Graph.Walk.append, Graph.Walk.tails, ih]

/-- Splitting a walk at a vertex on it. -/
theorem exists_split_of_mem_vertices {x y : α} (p : G.Walk x y) {z : α}
    (hz : z ∈ p.vertices) :
    ∃ (q : G.Walk x z) (r : G.Walk z y), p.edges = q.edges ++ r.edges ∧
      r.vertices.Sublist p.vertices := by
  induction p with
  | nil u =>
    simp only [Graph.Walk.vertices, List.mem_singleton] at hz
    subst hz
    exact ⟨Graph.Walk.nil _, Graph.Walk.nil _, by simp [Graph.Walk.edges],
      by simp [Graph.Walk.vertices]⟩
  | @cons a b c e h p ih =>
    by_cases hza : z = a
    · subst hza
      exact ⟨Graph.Walk.nil _, Graph.Walk.cons e h p, by simp [Graph.Walk.edges],
        List.Sublist.refl _⟩
    · have hz' : z ∈ p.vertices := by
        simp only [Graph.Walk.vertices, List.mem_cons] at hz
        rcases hz with hz | hz
        · exact absurd hz hza
        · exact hz
      obtain ⟨q, r, hE, hS⟩ := ih hz'
      refine ⟨Graph.Walk.cons e h q, r, ?_, ?_⟩
      · simp [Graph.Walk.edges, hE]
      · exact hS.trans (List.sublist_cons_self a p.vertices)

/-- A walk of nodup vertices with edges in `S` has at most `|S|` edges. -/
theorem length_le_card_of_isPathIn {S : Finset β} {x y : α} {p : G.Walk x y}
    (hp : IsPathIn G S p) : p.length ≤ S.card := by
  have hnd := edges_nodup_of_vertices_nodup p hp.2
  have hsub : p.edges.toFinset ⊆ S := by
    intro e he
    exact hp.1 e (List.mem_toFinset.mp he)
  rw [Graph.Walk.length_eq_edges_length, ← List.toFinset_card_of_nodup hnd]
  exact Finset.card_le_card hsub

/-- An elementary cycle has exactly two incident edge traversals at each vertex of its
support, and none elsewhere. -/
theorem cycle_countP_incident (hnl : ∀ {e : β} {x z : α}, G.IsLink e x z → x ≠ z)
    (C : Graph.Walk.Cycle (G := G)) (v : α) :
    C.walk.edges.countP (fun e => decide (G.Inc e v)) = if v ∈ C.walk.tails then 2 else 0 := by
  rw [countP_incident_closed hnl C.walk v, countP_eq_ite_of_nodup C.simple v]
  by_cases hv : v ∈ C.walk.tails <;> simp [hv]

/-- Some path of length `n` inside `S`. -/
private def HasPathOfLength (G : Graph α β) (S : Finset β) (n : ℕ) : Prop :=
  ∃ (x y : α) (p : G.Walk x y), IsPathIn G S p ∧ p.length = n

/-- An even-degree finite edge set with an edge `e0` contains an elementary cycle inside it.
Take a longest path in `S`; its end has another `S`-edge `f` not on the path. If `f` leads
off the path, the path extends; otherwise the suffix from the reached vertex closes with `f`. -/
theorem exists_cycle_in_edges [G.Loopless] (S : Finset β) (hS : ∀ e ∈ S, e ∈ E(G))
    (heven : ∀ x, Even (incCount G S x)) {e0 : β} (he0 : e0 ∈ S) :
    ∃ C : Graph.Walk.Cycle (G := G), ∀ e ∈ C.walk.edges, e ∈ S := by
  obtain ⟨a, b, hab⟩ := exists_isLink_of_mem_edgeSet (hS e0 he0)
  have hP1 : HasPathOfLength G S 1 := by
    refine ⟨a, b, Graph.Walk.cons e0 hab (Graph.Walk.nil b), ⟨?_, ?_⟩, by simp [Graph.Walk.length]⟩
    · intro e he
      simp [Graph.Walk.edges] at he
      rw [he]
      exact he0
    · simp [Graph.Walk.vertices, hab.ne]
  have hS0 : 1 ≤ S.card := Finset.card_pos.mpr ⟨e0, he0⟩
  have hbound : ∀ n, HasPathOfLength G S n → n ≤ S.card := by
    rintro n ⟨x, y, p, hp, rfl⟩
    exact length_le_card_of_isPathIn hp
  have hPm := Nat.findGreatest_spec (P := HasPathOfLength G S) hS0 hP1
  have hmax : ∀ q, HasPathOfLength G S q →
      q ≤ Nat.findGreatest (HasPathOfLength G S) S.card :=
    fun q hq => Nat.le_findGreatest (hbound q hq) hq
  generalize hm : Nat.findGreatest (HasPathOfLength G S) S.card = m at hPm hmax
  obtain ⟨x, y, p, hp, hlen⟩ := hPm
  have hm1 : 1 ≤ m := hmax 1 hP1
  have hpos : 0 < p.length := by omega
  obtain ⟨g, hg, hgy⟩ := exists_mem_edges_inc_end p hpos
  have hgS : g ∈ S := hp.1 g hg
  have hT2 : 2 ≤ (S.filter (fun f => G.Inc f y)).card := by
    have h1 : 0 < (S.filter (fun f => G.Inc f y)).card :=
      Finset.card_pos.mpr ⟨g, Finset.mem_filter.mpr ⟨hgS, hgy⟩⟩
    obtain ⟨k, hk⟩ := heven y
    unfold incCount at hk
    omega
  obtain ⟨f, hfS, hfy, hfp⟩ : ∃ f ∈ S, G.Inc f y ∧ f ∉ p.edges := by
    by_contra hcon
    have hall : ∀ f ∈ S, G.Inc f y → f ∈ p.edges := by
      intro f hf hfy
      by_contra hfp
      exact hcon ⟨f, hf, hfy, hfp⟩
    have hle : (S.filter (fun f => G.Inc f y)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [Finset.mem_filter] at ha hb
      exact eq_of_inc_end p hp.2 (hall a ha.1 ha.2) (hall b hb.1 hb.2) ha.2 hb.2
    omega
  obtain ⟨z, hz⟩ := hfy
  have hzy : z ≠ y := hz.ne.symm
  by_cases hzp : z ∈ p.vertices
  · obtain ⟨q, r, hsplit, hsub⟩ := exists_split_of_mem_vertices p hzp
    have hrv : r.vertices.Nodup := hsub.nodup hp.2
    have hrE : r.edges.Nodup := edges_nodup_of_vertices_nodup r hrv
    have hrsub : r.edges.Sublist p.edges := by
      rw [hsplit]
      exact List.sublist_append_right _ _
    have hfr : f ∉ r.edges := fun h => hfp (hrsub.subset h)
    have hrvt := Graph.vertices_eq_tails_append r
    rw [hrvt] at hrv
    have hrt : r.tails.Nodup := (List.nodup_append.mp hrv).1
    have hyt : y ∉ r.tails := fun h =>
      (List.nodup_append.mp hrv).2.2 y h y (List.mem_singleton_self y) rfl
    refine ⟨⟨⟨z, r.append (Graph.Walk.cons f hz (Graph.Walk.nil z)), ?_, ?_⟩, ?_⟩, ?_⟩
    · simp [Graph.Walk.length_append, Graph.Walk.length]
    · show (r.append (Graph.Walk.cons f hz (Graph.Walk.nil z))).edges.Nodup
      rw [Graph.Walk.edges_append]
      simp only [Graph.Walk.edges]
      refine List.nodup_append.mpr ⟨hrE, by simp, ?_⟩
      intro a ha b hb hab
      rw [List.mem_singleton.mp hb] at hab
      subst hab
      exact hfr ha
    · show (r.append (Graph.Walk.cons f hz (Graph.Walk.nil z))).tails.Nodup
      rw [tails_append']
      simp only [Graph.Walk.tails]
      refine List.nodup_append.mpr ⟨hrt, by simp, ?_⟩
      intro a ha b hb hab
      rw [List.mem_singleton.mp hb] at hab
      subst hab
      exact hyt ha
    · intro e he
      rw [Graph.Walk.edges_append] at he
      simp only [Graph.Walk.edges, List.mem_append, List.mem_singleton] at he
      rcases he with he | he
      · exact hp.1 e (hrsub.subset he)
      · rw [he]
        exact hfS
  · exfalso
    have hp' : HasPathOfLength G S (m + 1) := by
      refine ⟨x, z, p.append (Graph.Walk.cons f hz (Graph.Walk.nil z)), ⟨?_, ?_⟩, ?_⟩
      · intro e he
        rw [Graph.Walk.edges_append] at he
        simp only [Graph.Walk.edges, List.mem_append, List.mem_singleton] at he
        rcases he with he | he
        · exact hp.1 e he
        · rw [he]
          exact hfS
      · rw [vertices_append_single p hz]
        refine List.nodup_append.mpr ⟨hp.2, by simp, ?_⟩
        intro a ha b hb hab
        rw [List.mem_singleton.mp hb] at hab
        subst hab
        exact hzp ha
      · simp [Graph.Walk.length_append, Graph.Walk.length, hlen]
    have := hmax (m + 1) hp'
    omega

/-- A trail inside a finite set has at most as many edges as the set has elements. -/
theorem length_le_card_of_trail (S : Finset β) {x y : α} (p : G.Walk x y)
    (hnd : p.edges.Nodup) (hS : ∀ e ∈ p.edges, e ∈ S) : p.length ≤ S.card := by
  rw [Graph.Walk.length_eq_edges_length]
  calc p.edges.length = p.edges.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ S.card := Finset.card_le_card (fun e he => hS e (List.mem_toFinset.mp he))

end Walk

/-- Counting incident edges of a finite set splits along an elementary cycle inside it. -/
theorem card_toFinset_filter_eq_countP [DecidableEq β] {l : List β} (hl : l.Nodup)
    (P : β → Prop) [DecidablePred P] :
    (l.toFinset.filter P).card = l.countP (fun e => decide (P e)) := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hl.filter _),
    List.toFinset_filter]
  congr 1

/-- Splitting the incidence count of a finite edge set at `x` along an elementary cycle `C` inside
it: the edges of the set off `C`, plus the incidences of `C` at `x`. -/
theorem incCount_eq_add_cycle {G : Graph α β} (C : Walk.Cycle (G := G))
    (S : Finset β) (hsub : ∀ e ∈ C.walk.edges, e ∈ S) (x : α) :
    incCount G S x = incCount G (S.filter (fun e => e ∉ C.walk.edges)) x +
      C.walk.edges.countP (fun e => decide (G.Inc e x)) := by
  unfold incCount
  rw [← Finset.card_filter_add_card_filter_not (s := S.filter (fun e => G.Inc e x))
    (fun e => e ∈ C.walk.edges)]
  have h1 : (S.filter (fun e => G.Inc e x)).filter (fun e => e ∈ C.walk.edges) =
      C.walk.edges.toFinset.filter (fun e => G.Inc e x) := by
    ext e
    simp only [Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨⟨_, hI⟩, hC⟩
      exact ⟨hC, hI⟩
    · rintro ⟨hC, hI⟩
      exact ⟨⟨hsub e hC, hI⟩, hC⟩
  have h2 : (S.filter (fun e => G.Inc e x)).filter (fun e => ¬ (e ∈ C.walk.edges)) =
      (S.filter (fun e => e ∉ C.walk.edges)).filter (fun e => G.Inc e x) := by
    ext e
    simp only [Finset.mem_filter]
    tauto
  rw [h1, h2, card_toFinset_filter_eq_countP C.trail (fun e => G.Inc e x)]
  exact Nat.add_comm _ _

/-- Veblen's cycle family: a finite edge set whose incidence counts are even on the vertex set
splits into pairwise edge-disjoint elementary cycles covering exactly that edge set. -/
theorem exists_cycle_family {G : Graph α β} [G.Loopless] (S : Finset β)
    (hS : ∀ e ∈ S, e ∈ E(G)) (heven : ∀ x ∈ V(G), Even (incCount G S x)) :
    ∃ L : List (Walk.Cycle (G := G)), (∀ C ∈ L, ∀ e ∈ C.walk.edges, e ∈ S) ∧
        (∀ e ∈ S, ∃ C ∈ L, e ∈ C.walk.edges) ∧
        L.Pairwise (fun C D => ∀ e, e ∈ C.walk.edges → e ∈ D.walk.edges → False) := by
  induction S using Finset.strongInduction with
  | H S ih =>
  rcases S.eq_empty_or_nonempty with hempty | ⟨e0, he0⟩
  · refine ⟨[], by simp, ?_, by simp⟩
    intro e he
    simp [hempty] at he
  · obtain ⟨C, hC⟩ := Walk.exists_cycle_in_edges S hS (even_incCount_of_forall_mem heven) he0
    have hcount : ∀ x, C.walk.edges.countP (fun e => decide (G.Inc e x)) =
        if x ∈ C.walk.tails then 2 else 0 :=
      fun x => Walk.cycle_countP_incident (fun {_ _ _} h => h.ne) C x
    have heven' : ∀ x, Even (incCount G (S.filter (fun e => e ∉ C.walk.edges)) x) := by
      intro x
      have h1 := incCount_eq_add_cycle C S hC x
      have h2 := even_incCount_of_forall_mem heven x
      rw [h1, hcount x] at h2
      split_ifs at h2 with hx
      · exact (Nat.even_add.mp h2).mpr even_two
      · simpa using h2
    have hedge : ∃ e1, e1 ∈ C.walk.edges := by
      have hlen := Graph.Walk.length_eq_edges_length C.walk
      have hpos := C.nonempty
      rcases hedges : C.walk.edges with _ | ⟨a, l⟩
      · rw [hedges] at hlen
        simp at hlen
        omega
      · exact ⟨a, by simp⟩
    obtain ⟨e1, he1⟩ := hedge
    have hlt : S.filter (fun e => e ∉ C.walk.edges) ⊂ S :=
      Finset.filter_ssubset.mpr ⟨e1, hC e1 he1, fun h => h he1⟩
    obtain ⟨L', hL1, hL2, hL3⟩ := ih _ hlt
      (fun e he => hS e (Finset.mem_filter.mp he).1) (fun x _ => heven' x)
    refine ⟨C :: L', ?_, ?_, ?_⟩
    · intro D hD e he
      rcases List.mem_cons.mp hD with rfl | hD
      · exact hC e he
      · exact (Finset.mem_filter.mp (hL1 D hD e he)).1
    · intro e he
      by_cases hec : e ∈ C.walk.edges
      · exact ⟨C, List.mem_cons_self, hec⟩
      · obtain ⟨D, hD, hed⟩ := hL2 e (Finset.mem_filter.mpr ⟨he, hec⟩)
        exact ⟨D, List.mem_cons_of_mem _ hD, hed⟩
    · refine List.Pairwise.cons ?_ hL3
      intro D hD e heC heD
      exact (Finset.mem_filter.mp (hL1 D hD e heD)).2 heC

/-- **Veblen.** A finite loopless multigraph whose vertices all have even degree has a
decomposition of its edges into elementary cycles (digons allowed). -/
theorem exists_cycleDecomposition_of_even_degree {G : Graph α β} [G.Loopless]
    (hE : E(G).Finite) (heven : ∀ x ∈ V(G), Even (G.degree x)) :
    Nonempty (CycleDecomposition G) := by
  set S := hE.toFinset with hSdef
  have hS : ∀ e ∈ S, e ∈ E(G) := fun e he => (Set.Finite.mem_toFinset hE).mp he
  have hinc : ∀ x, incCount G S x = G.degree x := by
    intro x
    rw [Graph.degree_eq_incidence_card]
    have hset : ({e | G.Inc e x} : Set β) = ↑(S.filter (fun e => G.Inc e x)) := by
      ext e
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, hSdef, Set.Finite.mem_toFinset]
      constructor
      · intro h
        exact ⟨h.edge_mem, h⟩
      · intro h
        exact h.2
    rw [show Nat.card {e // G.Inc e x} = Nat.card ↥({e | G.Inc e x} : Set β) from rfl,
      Nat.card_coe_set_eq, hset, Set.ncard_coe_finset]
    rfl
  have hevenS : ∀ x ∈ V(G), Even (incCount G S x) := fun x hx => by
    rw [hinc x]
    exact heven x hx
  obtain ⟨L, h1, h2, h3⟩ := exists_cycle_family S hS hevenS
  refine ⟨{ count := L.length
            cycles := fun i => L[i.val]'i.isLt
            covers := ?_
            unique := ?_ }⟩
  · intro e
    constructor
    · intro he
      obtain ⟨C, hC, hec⟩ := h2 e ((Set.Finite.mem_toFinset hE).mpr he)
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hC
      exact ⟨⟨i, hi⟩, hec⟩
    · rintro ⟨i, hi⟩
      exact (Set.Finite.mem_toFinset hE).mp (h1 _ (List.getElem_mem _) e hi)
  · intro e i j hi hj
    by_contra hij
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact List.pairwise_iff_getElem.mp h3 i.val j.val i.isLt j.isLt hlt e hi hj
    · exact List.pairwise_iff_getElem.mp h3 j.val i.val j.isLt i.isLt hlt e hj hi

/-- Deleting the edges of an elementary cycle `C` from a finite edge set `S` containing them
subtracts exactly two incidences at each vertex of `C` and none elsewhere. -/
theorem incCount_sdiff_add_cycle {G : Graph α β} [G.Loopless] (C : Walk.Cycle (G := G))
    (S : Finset β) (hsub : ∀ e ∈ C.walk.edges, e ∈ S) (x : α) :
    incCount G (S.filter (fun e => e ∉ C.walk.edges)) x +
      (if x ∈ C.walk.tails then 2 else 0) = incCount G S x := by
  rw [incCount_eq_add_cycle C S hsub x]
  rw [Walk.cycle_countP_incident (fun {_ _ _} h => h.ne) C x]

/-- Parity form of `incCount_sdiff_add_cycle`: removing an elementary cycle preserves even
incidence counts of a finite edge set. -/
theorem even_incCount_sdiff {G : Graph α β} [G.Loopless] (C : Walk.Cycle (G := G))
    (S : Finset β) (hsub : ∀ e ∈ C.walk.edges, e ∈ S)
    (heven : ∀ x, Even (incCount G S x)) (x : α) :
    Even (incCount G (S.filter (fun e => e ∉ C.walk.edges)) x) := by
  have h := incCount_sdiff_add_cycle C S hsub x
  have h2 := heven x
  rw [← h] at h2
  split_ifs at h2 with hx
  · exact (Nat.even_add.mp h2).mpr even_two
  · simpa using h2

/-- Incidences of a sum of two disjoint finite edge sets. -/
theorem incCount_add_le_of_disjoint (F A B : Finset β) (hA : A ⊆ F) (hB : B ⊆ F)
    (hd : Disjoint A B) (x : α) :
    incCount G A x + incCount G B x ≤ incCount G F x := by
  unfold incCount
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd)]
  apply Finset.card_le_card
  intro e he
  rcases Finset.mem_union.mp he with h | h
  · exact Finset.mem_filter.mpr ⟨hA (Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2⟩
  · exact Finset.mem_filter.mpr ⟨hB (Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2⟩

/-- Two edge-disjoint elementary cycles inside `F` cannot both pass through `x` when `F` has at
most two incidences at `x`. -/
theorem Walk.Cycle.not_both_through [G.Loopless] (F : Finset β) {x : α}
    (hF : incCount G F x ≤ 2) (C D : Walk.Cycle (G := G))
    (hC : ∀ e ∈ C.walk.edges, e ∈ F) (hD : ∀ e ∈ D.walk.edges, e ∈ F)
    (hdisj : ∀ e, e ∈ C.walk.edges → e ∈ D.walk.edges → False)
    (hxC : x ∈ C.walk.tails) (hxD : x ∈ D.walk.tails) : False := by
  have hdisjF : Disjoint C.walk.edges.toFinset D.walk.edges.toFinset :=
    Finset.disjoint_left.mpr (fun e h1 h2 =>
      hdisj e (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2))
  have hA := incCount_add_le_of_disjoint (G := G) F C.walk.edges.toFinset D.walk.edges.toFinset
    (fun e h => hC e (List.mem_toFinset.mp h)) (fun e h => hD e (List.mem_toFinset.mp h))
    hdisjF x
  have hCc : incCount G C.walk.edges.toFinset x = 2 := by
    unfold incCount
    rw [card_toFinset_filter_eq_countP C.trail (fun e => G.Inc e x),
      cycle_countP_incident (fun {_ _ _} h => h.ne) C x, ite_eq_left hxC]
  have hDc : incCount G D.walk.edges.toFinset x = 2 := by
    unfold incCount
    rw [card_toFinset_filter_eq_countP D.trail (fun e => G.Inc e x),
      cycle_countP_incident (fun {_ _ _} h => h.ne) D x, ite_eq_left hxD]
  omega

/-- Edge incidence of a finite edge set covered by a list of pairwise edge-disjoint elementary
cycles inside it: each cycle through `x` contributes two. -/
theorem incCount_eq_sum_family [G.Loopless] (x : α) :
    ∀ (L : List (Walk.Cycle (G := G))) (S : Finset β),
      (∀ C ∈ L, ∀ e ∈ C.walk.edges, e ∈ S) → (∀ e ∈ S, ∃ C ∈ L, e ∈ C.walk.edges) →
      L.Pairwise (fun C D => ∀ e, e ∈ C.walk.edges → e ∈ D.walk.edges → False) →
      incCount G S x = (L.map (fun C => if x ∈ C.walk.tails then 2 else 0)).sum := by
  intro L
  induction L with
  | nil =>
    intro S _ hcov _
    simp only [List.map_nil, List.sum_nil]
    unfold incCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he _
    obtain ⟨C, hC, _⟩ := hcov e he
    simp at hC
  | cons C L ih =>
    intro S hsub hcov hpair
    have hCS : ∀ e ∈ C.walk.edges, e ∈ S := hsub C (List.mem_cons_self)
    have hsplit := incCount_sdiff_add_cycle C S hCS x
    have hpairL : L.Pairwise (fun C D => ∀ e, e ∈ C.walk.edges → e ∈ D.walk.edges → False) :=
      (List.pairwise_cons.mp hpair).2
    have hdisjC : ∀ D ∈ L, ∀ e, e ∈ C.walk.edges → e ∈ D.walk.edges → False :=
      (List.pairwise_cons.mp hpair).1
    have hsub' : ∀ D ∈ L, ∀ e ∈ D.walk.edges, e ∈ S.filter (fun e => e ∉ C.walk.edges) := by
      intro D hD e he
      refine Finset.mem_filter.mpr ⟨hsub D (List.mem_cons_of_mem _ hD) e he, ?_⟩
      intro heC
      exact hdisjC D hD e heC he
    have hcov' : ∀ e ∈ S.filter (fun e => e ∉ C.walk.edges), ∃ D ∈ L, e ∈ D.walk.edges := by
      intro e he
      obtain ⟨heS, heC⟩ := Finset.mem_filter.mp he
      obtain ⟨D, hD, heD⟩ := hcov e heS
      rcases List.mem_cons.mp hD with rfl | hDL
      · exact absurd heD heC
      · exact ⟨D, hDL, heD⟩
    have := ih (S.filter (fun e => e ∉ C.walk.edges))
      (fun D hD e he => hsub' D hD e he) hcov' hpairL
    simp only [List.map_cons, List.sum_cons]
    omega

end Graph
