module

public import MECD.PoleOddPassage
public import MECD.OddPassage
public import MECD.PoleLemmaAbstract
public import MECD.SharedLemmas.SharedLemmasE2
public import MECD.TwoEdgeCutECD
public import Cubic.Multigraph.WalkMap
public import Cubic.Multigraph.Transport
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Closing odd-passage paths at a degree-four vertex

F20: for a finite loopless 4-regular multigraph `H`, deleting a vertex `w` with four distinct
neighbours yields a graph with odd passage exactly when `H` has no even-cycle decomposition. Parallel edges away from `w` and
disconnected graphs are allowed.
-/

namespace MECD

open Graph

universe u v

/-- A walk of an induced subgraph maps to the ambient graph, retaining vertex and edge names. -/
def induceWalkToHost {α : Type u} {β : Type v} {H : Graph α β} {S : Set α}
    {x y : α} (p : (H.induce S).Walk x y) : H.Walk x y :=
  Graph.Walk.mapHom id id
    (fun e a b h => (Graph.induce_isLink H S e a b).mp h |>.1) p

/-- An ambient walk whose vertices stay in `S` restricts to the induced subgraph. -/
def hostWalkToInduce {α : Type u} {β : Type v} {H : Graph α β} {S : Set α}
    {x y : α} (p : H.Walk x y) (hp : ∀ z ∈ p.vertices, z ∈ S) :
    (H.induce S).Walk x y :=
  match p with
  | .nil x => .nil x
  | .cons e h q =>
      .cons e ((Graph.induce_isLink H S e _ _).mpr
        ⟨h, hp _ (by simp [Graph.Walk.vertices]),
          hp _ (by simp [Graph.Walk.vertices])⟩)
        (hostWalkToInduce q (fun z hz => hp z (by simp [Graph.Walk.vertices, hz])))

theorem induceWalkToHost_length {α : Type u} {β : Type v} {H : Graph α β} {S : Set α}
    {x y : α} (p : (H.induce S).Walk x y) : (induceWalkToHost p).length = p.length := by
  simp [induceWalkToHost]

theorem induceWalkToHost_vertices {α : Type u} {β : Type v} {H : Graph α β} {S : Set α}
    {x y : α} (p : (H.induce S).Walk x y) : (induceWalkToHost p).vertices = p.vertices := by
  simp [induceWalkToHost]

theorem induceWalkToHost_edges {α : Type u} {β : Type v} {H : Graph α β} {S : Set α}
    {x y : α} (p : (H.induce S).Walk x y) : (induceWalkToHost p).edges = p.edges := by
  simp [induceWalkToHost]

theorem induceWalkToHost_tails {α : Type u} {β : Type v} {H : Graph α β} {S : Set α}
    {x y : α} (p : (H.induce S).Walk x y) : (induceWalkToHost p).tails = p.tails := by
  simp [induceWalkToHost]

theorem induceWalkToHost_isPath {α : Type u} {β : Type v} {H : Graph α β} {S : Set α}
    {x y : α} (p : (H.induce S).Walk x y) (hp : p.IsPath) :
    (induceWalkToHost p).IsPath := by
  change (induceWalkToHost p).vertices.Nodup
  rw [induceWalkToHost_vertices]
  exact hp

def induceCycleToHost {α : Type u} {β : Type v} {H : Graph α β} {S : Set α}
    (C : Graph.Walk.Cycle (G := H.induce S)) : Graph.Walk.Cycle (G := H) :=
  Graph.Walk.Cycle.mapHom id id
    (fun e a b h => (Graph.induce_isLink H S e a b).mp h |>.1)
    Function.injective_id Function.injective_id C

@[simp] theorem induceCycleToHost_length {α : Type u} {β : Type v} {H : Graph α β}
    {S : Set α} (C : Graph.Walk.Cycle (G := H.induce S)) :
    (induceCycleToHost C).walk.length = C.walk.length := by
  change (induceWalkToHost C.walk).length = C.walk.length
  exact induceWalkToHost_length C.walk

@[simp] theorem induceCycleToHost_edges {α : Type u} {β : Type v} {H : Graph α β}
    {S : Set α} (C : Graph.Walk.Cycle (G := H.induce S)) :
    (induceCycleToHost C).walk.edges = C.walk.edges := by
  change (induceWalkToHost C.walk).edges = C.walk.edges
  exact induceWalkToHost_edges C.walk

theorem hostWalkToInduce_length {α : Type u} {β : Type v} {H : Graph α β} {S : Set α}
    {x y : α} (p : H.Walk x y) (hp : ∀ z ∈ p.vertices, z ∈ S) :
    (hostWalkToInduce p hp).length = p.length := by
  induction p with
  | nil => rfl
  | @cons x y z e h q ih => simp [hostWalkToInduce, ih]

theorem hostWalkToInduce_vertices {α : Type u} {β : Type v} {H : Graph α β} {S : Set α}
    {x y : α} (p : H.Walk x y) (hp : ∀ z ∈ p.vertices, z ∈ S) :
    (hostWalkToInduce p hp).vertices = p.vertices := by
  induction p with
  | nil => rfl
  | @cons x y z e h q ih =>
      change x :: (hostWalkToInduce q _).vertices = x :: q.vertices
      rw [ih]

theorem hostWalkToInduce_edges {α : Type u} {β : Type v} {H : Graph α β} {S : Set α}
    {x y : α} (p : H.Walk x y) (hp : ∀ z ∈ p.vertices, z ∈ S) :
    (hostWalkToInduce p hp).edges = p.edges := by
  induction p with
  | nil => rfl
  | @cons x y z e h q ih =>
      change e :: (hostWalkToInduce q _).edges = e :: q.edges
      rw [ih]

theorem hostWalkToInduce_tails {α : Type u} {β : Type v} {H : Graph α β} {S : Set α}
    {x y : α} (p : H.Walk x y) (hp : ∀ z ∈ p.vertices, z ∈ S) :
    (hostWalkToInduce p hp).tails = p.tails := by
  induction p with
  | nil => rfl
  | @cons x y z e h q ih =>
      change x :: (hostWalkToInduce q _).tails = x :: q.tails
      rw [ih]

theorem hostWalkToInduce_isPath {α : Type u} {β : Type v} {H : Graph α β} {S : Set α}
    {x y : α} (p : H.Walk x y) (hp : ∀ z ∈ p.vertices, z ∈ S) (hpath : p.IsPath) :
    (hostWalkToInduce p hp).IsPath := by
  change (hostWalkToInduce p hp).vertices.Nodup
  rw [hostWalkToInduce_vertices]
  exact hpath

def hostCycleToInduce {α : Type u} {β : Type v} {H : Graph α β} {S : Set α}
    (C : Graph.Walk.Cycle (G := H)) (hp : ∀ z ∈ C.walk.vertices, z ∈ S) :
    Graph.Walk.Cycle (G := H.induce S) := by
  refine {
    base := C.base
    walk := hostWalkToInduce C.walk hp
    nonempty := ?_
    trail := ?_
    simple := ?_ }
  · rw [hostWalkToInduce_length]
    exact C.nonempty
  · change (hostWalkToInduce C.walk hp).edges.Nodup
    rw [hostWalkToInduce_edges]
    exact C.trail
  ·
    rw [hostWalkToInduce_tails]
    exact C.simple

namespace TwoPathEvenCyclePartition

variable {α : Type u} {β : Type v} {Q : Graph α β}
  {a b c d : α} (P : TwoPathEvenCyclePartition Q a b c d)

/-- In a partition of an even edge set into two paths and even cycles, the path lengths have equal
parity. -/
theorem paths_same_parity (hEfinite : (E(Q)).Finite) (hE : Even (Set.ncard E(Q))) :
    (Even P.path₁.length ↔ Even P.path₂.length) := by
  classical
  let E : Finset β := hEfinite.toFinset
  have hEmem : ∀ e, e ∈ E ↔
      (e ∈ P.path₁.edges ∨ e ∈ P.path₂.edges ∨ ∃ i, e ∈ (P.cycle i).walk.edges) := by
    intro e
    simp only [E, Set.Finite.mem_toFinset]
    exact P.edge_partition e
  have hS1 : P.path₁.edges.toFinset.card = P.path₁.length := by
    rw [List.toFinset_card_of_nodup P.path₁_isPath.edges_nodup,
      Graph.Walk.length_eq_edges_length]
  have hS2 : P.path₂.edges.toFinset.card = P.path₂.length := by
    rw [List.toFinset_card_of_nodup P.path₂_isPath.edges_nodup,
      Graph.Walk.length_eq_edges_length]
  have hC : ∀ i, (P.cycle i).walk.edges.toFinset.card = (P.cycle i).walk.length := by
    intro i
    rw [List.toFinset_card_of_nodup (P.cycle i).trail,
      Graph.Walk.length_eq_edges_length]
  have hpair : ((Finset.univ : Finset (Fin P.cycleCount)) : Set (Fin P.cycleCount)).PairwiseDisjoint
      (fun i => (P.cycle i).walk.edges.toFinset) := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun e hi hj =>
      P.cycles_edge_disjoint i j e hij (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj)
  have hPU : Disjoint (P.path₁.edges.toFinset ∪ P.path₂.edges.toFinset)
      (Finset.univ.biUnion (fun i : Fin P.cycleCount => (P.cycle i).walk.edges.toFinset)) := by
    rw [Finset.disjoint_left]
    intro e he hUe
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hUe
    rcases Finset.mem_union.mp he with h1 | h2
    · exact P.path₁_cycle_edge_disjoint i e (List.mem_toFinset.mp h1) (List.mem_toFinset.mp hi)
    · exact P.path₂_cycle_edge_disjoint i e (List.mem_toFinset.mp h2) (List.mem_toFinset.mp hi)
  have hP12 : Disjoint P.path₁.edges.toFinset P.path₂.edges.toFinset :=
    Finset.disjoint_left.mpr fun e h1 h2 =>
      P.paths_edge_disjoint e (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
  have hEeq : E = (P.path₁.edges.toFinset ∪ P.path₂.edges.toFinset) ∪
      Finset.univ.biUnion (fun i : Fin P.cycleCount => (P.cycle i).walk.edges.toFinset) := by
    ext e
    rw [hEmem e, Finset.mem_union, Finset.mem_union, Finset.mem_biUnion]
    simp only [List.mem_toFinset, Finset.mem_univ, true_and]
    tauto
  have hcount : E.card = P.path₁.length + P.path₂.length +
      ∑ i : Fin P.cycleCount, (P.cycle i).walk.length := by
    rw [hEeq, Finset.card_union_of_disjoint hPU, Finset.card_union_of_disjoint hP12,
      Finset.card_biUnion hpair, Finset.sum_congr rfl (fun i _ => hC i), hS1, hS2]
  have hEeven : Even E.card := by
    dsimp only [E]
    rw [← Set.ncard_eq_toFinset_card (E(Q)) hEfinite]
    exact hE
  have hCyclesEven : Even (∑ i : Fin P.cycleCount, (P.cycle i).walk.length) := by
    have hsumeven : ∀ s : Finset (Fin P.cycleCount),
        (∀ i ∈ s, Even (P.cycle i).walk.length) →
          Even (∑ i ∈ s, (P.cycle i).walk.length) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro; simp
      | @insert i s hi ih =>
          intro he
          rw [Finset.sum_insert hi]
          obtain ⟨k, hk⟩ := he i (Finset.mem_insert_self i s)
          obtain ⟨j, hj⟩ := ih (fun l hl => he l (Finset.mem_insert_of_mem hl))
          exact ⟨k + j, by omega⟩
    exact hsumeven Finset.univ (fun i _ => P.cycles_even i)
  have hpaths : Even (P.path₁.length + P.path₂.length) := by
    rw [Nat.even_iff] at hEeven hCyclesEven ⊢
    rw [hcount] at hEeven
    omega
  constructor <;> intro h
  · rw [Nat.even_iff]
    rw [Nat.even_iff] at h hpaths
    omega
  · rw [Nat.even_iff]
    rw [Nat.even_iff] at h hpaths
    omega

end TwoPathEvenCyclePartition

/-- Four distinct neighbours of a degree-four vertex correspond to its four distinct incident
edge identities. -/
theorem fourStarEdges {α : Type u} {β : Type v} (H : Graph α β) [H.Loopless]
    {w : α} (_hw : w ∈ V(H)) (hdeg : H.degree w = 4) (hEdgesFinite : (E(H)).Finite)
    (term : Fin 4 → α) (hinj : Function.Injective term)
    (hadj : ∀ i, H.Adj w (term i)) :
    ∃ edge : Fin 4 → β, Function.Injective edge ∧
      (∀ i, H.IsLink (edge i) w (term i)) ∧
      (∀ e, H.Inc e w ↔ e ∈ Set.range edge) := by
  classical
  have hex (i : Fin 4) : ∃ e, H.IsLink e w (term i) := hadj i
  let edge : Fin 4 → β := fun i => Classical.choose (hex i)
  have hlink (i : Fin 4) : H.IsLink (edge i) w (term i) := Classical.choose_spec (hex i)
  have hinjEdge : Function.Injective edge := by
    intro i j hij
    have hlink' : H.IsLink (edge i) w (term j) := by
      exact hij.symm ▸ hlink j
    rcases Graph.ends_of_isLink (hlink i) hlink' with ⟨-, hterm⟩ | ⟨hwj, hterm⟩
    · exact hinj hterm
    · have hloop : H.IsLink (edge i) w w := by simpa only [hterm] using hlink i
      exact (Graph.not_isLoopAt H (edge i) w hloop).elim
  let I : Finset β := hEdgesFinite.toFinset.filter (fun e => H.Inc e w)
  have hIset : ({e : β | H.Inc e w} : Set β) = (I : Set β) := by
    ext e
    simp only [I, Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
    constructor
    · intro he
      exact ⟨he.edge_mem, he⟩
    · rintro ⟨-, he⟩
      exact he
  have hIcard : I.card = 4 := by
    have hcard : ({e : β | H.Inc e w} : Set β).ncard = 4 := by
      rw [← Nat.card_coe_set_eq]
      change Nat.card {e : β // H.Inc e w} = 4
      rw [← Graph.degree_eq_incidence_card]
      exact hdeg
    rw [hIset, Set.ncard_coe_finset] at hcard
    exact hcard
  have hsub : Finset.univ.image edge ⊆ I := by
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
    simp only [I, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨(hlink i).edge_mem, (hlink i).inc_left⟩
  have himageCard : (Finset.univ.image edge).card = 4 := by
    rw [Finset.card_image_iff.mpr (fun _ _ _ _ h => hinjEdge h)]
    simp
  have himage : Finset.univ.image edge = I :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hIcard, himageCard])
  refine ⟨edge, hinjEdge, hlink, ?_⟩
  intro e
  constructor
  · intro he
    have heI : e ∈ I := by
      exact Finset.mem_filter.mpr
        ⟨(Set.Finite.mem_toFinset hEdgesFinite).mpr he.edge_mem, he⟩
    have heImage : e ∈ Finset.univ.image edge := by rw [himage]; exact heI
    obtain ⟨i, -, hEq⟩ := Finset.mem_image.mp heImage
    exact ⟨i, hEq⟩
  · rintro ⟨i, rfl⟩
    exact (hlink i).inc_left

/-- An edge incident with a vertex outside the induced vertex set is not retained by the induced
graph. -/
theorem not_mem_induce_edge_of_incident {α : Type u} {β : Type v} {H : Graph α β}
    [H.Loopless] {S : Set α} {w : α} (hw : w ∉ S) {e : β}
    (he : e ∈ E(H.induce S)) : ¬ H.Inc e w := by
  obtain ⟨x, y, hxy⟩ := (H.induce S).edge_mem_iff_exists_isLink e |>.mp he
  have hHxy : H.IsLink e x y := (Graph.induce_isLink H S e x y).mp hxy |>.1
  have hxS := (Graph.induce_isLink H S e x y).mp hxy |>.2.1
  have hyS := (Graph.induce_isLink H S e x y).mp hxy |>.2.2
  intro hinc
  obtain ⟨z, hwz⟩ := hinc
  rcases Graph.ends_of_isLink hHxy hwz with ⟨hxw, _⟩ | ⟨_, hyw⟩
  · exact hw (hxw ▸ hxS)
  · exact hw (hyw ▸ hyS)

/-- Deleting `w` removes exactly the incident edges, which are enumerated by `edge`. -/
theorem deletePole_edge_partition {α : Type u} {β : Type v} {H : Graph α β}
    [H.Loopless] {w : α} {term : Fin 4 → α} {edge : Fin 4 → β}
    (hstar : ∀ e, H.Inc e w ↔ e ∈ Set.range edge)
    (hlink : ∀ i, H.IsLink (edge i) w (term i)) :
    ∀ e, e ∈ E(H) ↔ e ∈ E(H.induce (V(H) \ {w})) ∨ e ∈ Set.range edge := by
  intro e
  constructor
  · intro he
    by_cases hi : H.Inc e w
    · exact Or.inr (hstar e |>.mp hi)
    · obtain ⟨x, y, hxy⟩ := (H.edge_mem_iff_exists_isLink e).mp he
      have hxne : x ≠ w := by
        intro hxw
        subst x
        exact hi hxy.inc_left
      have hyne : y ≠ w := by
        intro hyw
        subst y
        exact hi hxy.inc_right
      have hQxy : (H.induce (V(H) \ {w})).IsLink e x y :=
        (Graph.induce_isLink H (V(H) \ {w}) e x y).mpr
          ⟨hxy, ⟨hxy.left_mem, hxne⟩, ⟨hxy.right_mem, hyne⟩⟩
      exact Or.inl ((H.induce (V(H) \ {w})).edge_mem_iff_exists_isLink e |>.mpr
        ⟨x, y, hQxy⟩)
  · rintro (he | ⟨i, rfl⟩)
    · obtain ⟨x, y, hxy⟩ := ((H.induce (V(H) \ {w})).edge_mem_iff_exists_isLink e).mp he
      exact (H.edge_mem_iff_exists_isLink e).mpr
        ⟨x, y, (Graph.induce_isLink H (V(H) \ {w}) e x y).mp hxy |>.1⟩
    · exact (hlink i).edge_mem

/-- A loopless 4-regular finite graph loses an even edge set when one vertex is deleted. -/
theorem deletePole_edgeSet_even {α : Type u} {β : Type v} {H : Graph α β}
    [H.Loopless] {w : α} (hVfinite : V(H).Finite) (hEfinite : (E(H)).Finite)
    (hreg : ∀ x ∈ V(H), H.degree x = 4) (hw : w ∈ V(H))
    {term : Fin 4 → α} (hinj : Function.Injective term)
    (hneighbors : ∀ v, H.Adj w v ↔ v ∈ Set.range term) :
    Even (Set.ncard E(H.induce (V(H) \ {w}))) := by
  classical
  let Q := H.induce (V(H) \ {w})
  have hadj (i : Fin 4) : H.Adj w (term i) :=
    (hneighbors (term i)).2 ⟨i, rfl⟩
  obtain ⟨edge, hedgeInj, hlink, hstar⟩ :=
    fourStarEdges H hw (hreg w hw) hEfinite term hinj hadj
  have hsplit := deletePole_edge_partition hstar hlink
  have hQsub : E(Q) ⊆ E(H) := by
    intro e he
    obtain ⟨x, y, hxy⟩ := (Q.edge_mem_iff_exists_isLink e).mp he
    exact (H.edge_mem_iff_exists_isLink e).mpr
      ⟨x, y, (Graph.induce_isLink H (V(H) \ {w}) e x y).mp hxy |>.1⟩
  have hQfinite : (E(Q)).Finite := hEfinite.subset hQsub
  have hStarFinite : (Set.range edge).Finite := Set.finite_range edge
  have hdisj : Disjoint (E(Q)) (Set.range edge) := by
    rw [Set.disjoint_left]
    intro e heQ heStar
    have hInc : H.Inc e w := (hstar e).mpr heStar
    exact not_mem_induce_edge_of_incident (by simp) heQ hInc
  have hcard : Set.ncard E(H) = Set.ncard E(Q) + 4 := by
    have hEq : E(H) = E(Q) ∪ Set.range edge := by
      ext e
      exact hsplit e
    rw [hEq, Set.ncard_union_eq hdisj hQfinite hStarFinite,
      Set.ncard_range_of_injective hedgeInj]
    simp
  have hhand := Graph.sum_degree_eq_two_mul_ncard (G := H) hVfinite hEfinite
  have hsum4 : ∑ x ∈ hVfinite.toFinset, H.degree x = 4 * Set.ncard V(H) := by
    calc
      _ = ∑ x ∈ hVfinite.toFinset, 4 :=
        Finset.sum_congr rfl (fun x hx => hreg x ((Set.Finite.mem_toFinset hVfinite).mp hx))
      _ = 4 * Set.ncard V(H) := by
        rw [Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card V(H) hVfinite,
          Nat.mul_comm]
  have hEvenH : Even (Set.ncard E(H)) := by
    refine ⟨Set.ncard V(H), ?_⟩
    have hsum : 4 * Set.ncard V(H) = 2 * Set.ncard E(H) := by
      rw [← hsum4]
      exact hhand
    omega
  obtain ⟨k, hk⟩ := hEvenH
  change Even (Set.ncard E(Q))
  refine ⟨k - 2, ?_⟩
  omega


/-- Closing a path avoiding `w` by two distinct incident edges gives an elementary cycle. -/
def closePathCycle {α : Type u} {β : Type v} {H : Graph α β} {w a b : α}
    (p : H.Walk a b) (hp : p.IsPath) (havoid : ∀ x ∈ p.vertices, x ≠ w)
    {e₁ e₂ : β} (h₁ : H.IsLink e₁ w a) (h₂ : H.IsLink e₂ b w)
    (he₁ : e₁ ∉ p.edges) (he₂ : e₂ ∉ p.edges) (h12 : e₁ ≠ e₂) :
    Graph.Walk.Cycle (G := H) where
  base := w
  walk := Graph.Walk.cons e₁ h₁ (p.append (Graph.Walk.cons e₂ h₂ (Graph.Walk.nil w)))
  nonempty := by simp
  trail := by
    simp only [Graph.Walk.IsTrail, Graph.Walk.edges, Graph.Walk.edges_append]
    have hnot : e₁ ∉ p.edges ++ [e₂] := by
      intro he
      rcases List.mem_append.mp he with he | he
      · exact he₁ he
      · simp only [List.mem_singleton] at he
        exact h12 he
    apply List.nodup_cons.mpr
    refine ⟨hnot, ?_⟩
    rw [List.nodup_append]
    refine ⟨hp.edges_nodup, by simp, ?_⟩
    intro e he f hf hne
    simp only [List.mem_singleton] at hf
    subst f
    subst e
    exact he₂ he
  simple := by
    have htails :
        (Graph.Walk.cons e₁ h₁ (p.append (Graph.Walk.cons e₂ h₂ (Graph.Walk.nil w)))).tails =
          w :: p.vertices := by
      calc
        _ = w :: (p.append (Graph.Walk.cons e₂ h₂ (Graph.Walk.nil w))).tails := rfl
        _ = w :: (p.tails ++ (Graph.Walk.cons e₂ h₂ (Graph.Walk.nil w)).tails) := by
          rw [Graph.Walk.tails_append_split]
        _ = w :: (p.tails ++ [b]) := by simp [Graph.Walk.tails]
        _ = w :: p.vertices := by rw [← Graph.vertices_eq_tails_append]
    rw [htails]
    apply List.nodup_cons.mpr
    refine ⟨?_, hp⟩
    intro hw
    exact (havoid w hw) rfl

@[simp] theorem closePathCycle_length {α : Type u} {β : Type v} {H : Graph α β} {w a b : α}
    (p : H.Walk a b) (hp : p.IsPath) (havoid : ∀ x ∈ p.vertices, x ≠ w)
    {e₁ e₂ : β} (h₁ : H.IsLink e₁ w a) (h₂ : H.IsLink e₂ b w)
    (he₁ : e₁ ∉ p.edges) (he₂ : e₂ ∉ p.edges) (h12 : e₁ ≠ e₂) :
    (closePathCycle p hp havoid h₁ h₂ he₁ he₂ h12).walk.length = p.length + 2 := by
  simp [closePathCycle, Graph.Walk.length_append]

@[simp] theorem closePathCycle_mem_edges {α : Type u} {β : Type v} {H : Graph α β} {w a b : α}
    (p : H.Walk a b) (hp : p.IsPath) (havoid : ∀ x ∈ p.vertices, x ≠ w)
    {e₁ e₂ : β} (h₁ : H.IsLink e₁ w a) (h₂ : H.IsLink e₂ b w)
    (he₁ : e₁ ∉ p.edges) (he₂ : e₂ ∉ p.edges) (h12 : e₁ ≠ e₂) (e : β) :
    e ∈ (closePathCycle p hp havoid h₁ h₂ he₁ he₂ h12).walk.edges ↔
      e = e₁ ∨ e ∈ p.edges ∨ e = e₂ := by
  simp [closePathCycle, Graph.Walk.edges_append]

/-- Closing both even paths of a two-path partition, while retaining its even cycles, gives an
even-cycle decomposition when the resulting cycle edge classes partition the host graph. -/
theorem ecd_of_passage_closure {α : Type u} {β : Type v} {H : Graph α β} {S : Set α}
    {a b c d : α} (P : TwoPathEvenCyclePartition (H.induce S) a b c d)
    (C₁ C₂ : Graph.Walk.Cycle (G := H))
    (hC₁ : Even C₁.walk.length) (hC₂ : Even C₂.walk.length)
    (hcover : ∀ e, e ∈ E(H) ↔
      (∃ i, e ∈ (P.cycle i).walk.edges) ∨ e ∈ C₁.walk.edges ∨ e ∈ C₂.walk.edges)
    (hD₁ : ∀ i e, e ∈ (P.cycle i).walk.edges → e ∉ C₁.walk.edges)
    (hD₂ : ∀ i e, e ∈ (P.cycle i).walk.edges → e ∉ C₂.walk.edges)
    (h₁₂ : ∀ e, e ∈ C₁.walk.edges → e ∉ C₂.walk.edges) :
    Nonempty (Graph.EvenCycleDecomposition H) := by
  classical
  let ι := Fin P.cycleCount ⊕ Bool
  let cyc : ι → Graph.Walk.Cycle (G := H) :=
    Sum.elim (fun i => induceCycleToHost (P.cycle i)) (fun b => if b then C₂ else C₁)
  have heven : ∀ i, Even (cyc i).walk.length := by
    intro i
    cases i with
    | inl i => simpa [cyc] using P.cycles_even i
    | inr b => cases b <;> simp [cyc, hC₁, hC₂]
  have hcov : ∀ e, e ∈ E(H) ↔ ∃ i, e ∈ (cyc i).walk.edges := by
    intro e
    constructor
    · intro he
      rcases (hcover e).mp he with ⟨i, hi⟩ | h₁ | h₂
      · exact ⟨Sum.inl i, by simpa [cyc] using hi⟩
      · exact ⟨Sum.inr false, by simpa [cyc] using h₁⟩
      · exact ⟨Sum.inr true, by simpa [cyc] using h₂⟩
    · rintro ⟨i, hi⟩
      cases i with
      | inl i =>
          have hi' : e ∈ (P.cycle i).walk.edges := by simpa [cyc] using hi
          exact (hcover e).2 (Or.inl ⟨i, hi'⟩)
      | inr b =>
          cases b with
          | false => exact (hcover e).2 (Or.inr (Or.inl (by simpa [cyc] using hi)))
          | true => exact (hcover e).2 (Or.inr (Or.inr (by simpa [cyc] using hi)))
  have huniq : ∀ {e : β} {i j : ι}, e ∈ (cyc i).walk.edges →
      e ∈ (cyc j).walk.edges → i = j := by
    intro e i j hi hj
    cases i with
    | inl i =>
        cases j with
        | inl j =>
            have hi' : e ∈ (P.cycle i).walk.edges := by simpa [cyc] using hi
            have hj' : e ∈ (P.cycle j).walk.edges := by simpa [cyc] using hj
            by_contra hne
            exact P.cycles_edge_disjoint i j e
              (fun h => hne (congrArg Sum.inl h)) hi' hj'
        | inr b =>
            cases b with
            | false =>
                have hi' : e ∈ (P.cycle i).walk.edges := by simpa [cyc] using hi
                have hj' : e ∈ C₁.walk.edges := by simpa [cyc] using hj
                exact (hD₁ i e hi' hj').elim
            | true =>
                have hi' : e ∈ (P.cycle i).walk.edges := by simpa [cyc] using hi
                have hj' : e ∈ C₂.walk.edges := by simpa [cyc] using hj
                exact (hD₂ i e hi' hj').elim
    | inr b =>
        cases j with
        | inl j =>
            cases b with
            | false =>
                have hi' : e ∈ C₁.walk.edges := by simpa [cyc] using hi
                have hj' : e ∈ (P.cycle j).walk.edges := by simpa [cyc] using hj
                exact (hD₁ j e hj' hi').elim
            | true =>
                have hi' : e ∈ C₂.walk.edges := by simpa [cyc] using hi
                have hj' : e ∈ (P.cycle j).walk.edges := by simpa [cyc] using hj
                exact (hD₂ j e hj' hi').elim
        | inr c =>
            cases b <;> cases c
            · rfl
            · have hi' : e ∈ C₁.walk.edges := by simpa [cyc] using hi
              have hj' : e ∈ C₂.walk.edges := by simpa [cyc] using hj
              exact (h₁₂ e hi' hj').elim
            · have hi' : e ∈ C₂.walk.edges := by simpa [cyc] using hi
              have hj' : e ∈ C₁.walk.edges := by simpa [cyc] using hj
              exact (h₁₂ e hj' hi').elim
            · rfl
  let col : ι → Fin (Fintype.card ι) := Fintype.equivFin ι
  have hcol : ∀ i j, i ≠ j → col i = col j →
      Disjoint (cyc i).vertexSupport (cyc j).vertexSupport := by
    intro i j hij hcol
    exact False.elim (hij ((Fintype.equivFin ι).injective hcol))
  obtain ⟨D, _, _⟩ := hasKECD_of_family cyc heven hcov huniq col hcol
  exact ⟨D⟩

/-- If odd passage fails after deleting a degree-four vertex, closing its two paths produces an
even-cycle decomposition of the original graph. -/
theorem not_hasOddPassage_implies_ecd {α : Type u} {β : Type v} {H : Graph α β}
    [H.Loopless] (hVfinite : V(H).Finite) (hEfinite : (E(H)).Finite)
    (hreg : ∀ x ∈ V(H), H.degree x = 4) {w : α} (hw : w ∈ V(H))
    {term : Fin 4 → α} (hinj : Function.Injective term)
    (hneighbors : ∀ v, H.Adj w v ↔ v ∈ Set.range term) :
    ¬ HasOddPassage (H.induce (V(H) \ {w})) {v | H.Adj w v} →
      Nonempty (Graph.EvenCycleDecomposition H) := by
  classical
  intro hnot
  let Q := H.induce (V(H) \ {w})
  have hadj (i : Fin 4) : H.Adj w (term i) :=
    (hneighbors (term i)).2 ⟨i, rfl⟩
  obtain ⟨edge, hedgeInj, hlinks, hstar⟩ :=
    fourStarEdges H hw (hreg w hw) hEfinite term hinj hadj
  have hsplit := deletePole_edge_partition hstar hlinks
  have hQfinite : (E(Q)).Finite := by
    apply hEfinite.subset
    intro e he
    obtain ⟨x, y, hxy⟩ := (Q.edge_mem_iff_exists_isLink e).mp he
    exact (H.edge_mem_iff_exists_isLink e).mpr
      ⟨x, y, (Graph.induce_isLink H (V(H) \ {w}) e x y).mp hxy |>.1⟩
  have hQeven : Even (Set.ncard E(Q)) :=
    deletePole_edgeSet_even hVfinite hEfinite hreg hw hinj hneighbors
  unfold HasOddPassage at hnot
  push Not at hnot
  rcases hnot with
    ⟨a, b, c, d, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd, P, hnotOdd⟩
  have hparity := P.paths_same_parity hQfinite hQeven
  have hEvenPaths : Even P.path₁.length ∧ Even P.path₂.length := by
    by_cases hEven1 : Even P.path₁.length
    · exact ⟨hEven1, hparity.mp hEven1⟩
    · have hnotEven2 : ¬ Even P.path₂.length := by
        intro hEven2
        exact hEven1 (hparity.mpr hEven2)
      have hOdd1 : Odd P.path₁.length := Nat.not_even_iff_odd.mp hEven1
      have hOdd2 : Odd P.path₂.length := Nat.not_even_iff_odd.mp hnotEven2
      exact False.elim (hnotOdd hOdd1 hOdd2)
  obtain ⟨ia, hia⟩ := (hneighbors a).mp ha
  obtain ⟨ib, hib⟩ := (hneighbors b).mp hb
  obtain ⟨ic, hic⟩ := (hneighbors c).mp hc
  obtain ⟨id, hid⟩ := (hneighbors d).mp hd
  have hiaib : ia ≠ ib := by
    intro h
    exact hab (hia.symm.trans ((congrArg term h).trans hib))
  have hiaic : ia ≠ ic := by
    intro h
    exact hac (hia.symm.trans ((congrArg term h).trans hic))
  have hiaid : ia ≠ id := by
    intro h
    exact had (hia.symm.trans ((congrArg term h).trans hid))
  have hibc : ib ≠ ic := by
    intro h
    exact hbc (hib.symm.trans ((congrArg term h).trans hic))
  have hibd : ib ≠ id := by
    intro h
    exact hbd (hib.symm.trans ((congrArg term h).trans hid))
  have hicd : ic ≠ id := by
    intro h
    exact hcd (hic.symm.trans ((congrArg term h).trans hid))
  have hindices : ∀ i : Fin 4, i = ia ∨ i = ib ∨ i = ic ∨ i = id := by
    let f : Fin 4 → Fin 4 := ![ia, ib, ic, id]
    have hfinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [f]
    have hfsurj : Function.Surjective f := Finite.surjective_of_injective hfinj
    intro i
    obtain ⟨j, hj⟩ := hfsurj i
    fin_cases j
    · exact Or.inl (by simpa [f] using hj.symm)
    · exact Or.inr (Or.inl (by simpa [f] using hj.symm))
    · exact Or.inr (Or.inr (Or.inl (by simpa [f] using hj.symm)))
    · exact Or.inr (Or.inr (Or.inr (by simpa [f] using hj.symm)))
  have hA : H.IsLink (edge ia) w a := by simpa [hia] using hlinks ia
  have hB : H.IsLink (edge ib) b w := by
    have h := (hlinks ib).symm
    simpa only [hib] using h
  have hC : H.IsLink (edge ic) w c := by simpa [hic] using hlinks ic
  have hD : H.IsLink (edge id) d w := by
    have h := (hlinks id).symm
    simpa only [hid] using h
  have haQ : a ∈ V(Q) := by
    simpa [Q] using (show a ∈ V(H) \ {w} from ⟨hA.right_mem, by simpa using hA.ne.symm⟩)
  have hcQ : c ∈ V(Q) := by
    simpa [Q] using (show c ∈ V(H) \ {w} from ⟨hC.right_mem, by simpa using hC.ne.symm⟩)
  let p₁ : H.Walk a b := induceWalkToHost P.path₁
  let p₂ : H.Walk c d := induceWalkToHost P.path₂
  have hp₁ : p₁.IsPath := induceWalkToHost_isPath P.path₁ P.path₁_isPath
  have hp₂ : p₂.IsPath := induceWalkToHost_isPath P.path₂ P.path₂_isPath
  have havoid₁ : ∀ x ∈ p₁.vertices, x ≠ w := by
    rw [induceWalkToHost_vertices]
    intro x hx
    have hxQ : x ∈ V(Q) := P.path₁.vertices_subset_vertexSet haQ x hx
    have hxS : x ∈ V(H) \ {w} := by simpa [Q] using hxQ
    simpa using hxS.2
  have havoid₂ : ∀ x ∈ p₂.vertices, x ≠ w := by
    rw [induceWalkToHost_vertices]
    intro x hx
    have hxQ : x ∈ V(Q) := P.path₂.vertices_subset_vertexSet hcQ x hx
    have hxS : x ∈ V(H) \ {w} := by simpa [Q] using hxQ
    simpa using hxS.2
  have hstarNotPath₁ : ∀ i, edge i ∉ p₁.edges := by
    intro i hi
    have hQi : edge i ∈ E(Q) :=
      Graph.Walk.edge_mem_of_mem_edges P.path₁ (by
        simpa only [p₁, induceWalkToHost_edges] using hi)
    exact not_mem_induce_edge_of_incident (by simp) hQi (hlinks i).inc_left
  have hstarNotPath₂ : ∀ i, edge i ∉ p₂.edges := by
    intro i hi
    have hQi : edge i ∈ E(Q) :=
      Graph.Walk.edge_mem_of_mem_edges P.path₂ (by
        simpa only [p₂, induceWalkToHost_edges] using hi)
    exact not_mem_induce_edge_of_incident (by simp) hQi (hlinks i).inc_left
  let C₁ := closePathCycle p₁ hp₁ havoid₁ hA hB (hstarNotPath₁ ia)
    (hstarNotPath₁ ib) (fun h => hiaib (hedgeInj h))
  let C₂ := closePathCycle p₂ hp₂ havoid₂ hC hD (hstarNotPath₂ ic)
    (hstarNotPath₂ id) (fun h => hicd (hedgeInj h))
  have hlen₁ : p₁.length = P.path₁.length := induceWalkToHost_length P.path₁
  have hlen₂ : p₂.length = P.path₂.length := induceWalkToHost_length P.path₂
  have hC₁even : Even C₁.walk.length := by
    have hlen : C₁.walk.length = P.path₁.length + 2 := by
      change (closePathCycle p₁ hp₁ havoid₁ hA hB (hstarNotPath₁ ia)
        (hstarNotPath₁ ib) (fun h => hiaib (hedgeInj h))).walk.length = _
      rw [closePathCycle_length, hlen₁]
    obtain ⟨n, hn⟩ := hEvenPaths.1
    rw [hlen]
    exact ⟨n + 1, by omega⟩
  have hC₂even : Even C₂.walk.length := by
    have hlen : C₂.walk.length = P.path₂.length + 2 := by
      change (closePathCycle p₂ hp₂ havoid₂ hC hD (hstarNotPath₂ ic)
        (hstarNotPath₂ id) (fun h => hicd (hedgeInj h))).walk.length = _
      rw [closePathCycle_length, hlen₂]
    obtain ⟨n, hn⟩ := hEvenPaths.2
    rw [hlen]
    exact ⟨n + 1, by omega⟩
  have hC₁mem (e : β) : e ∈ C₁.walk.edges ↔
      e = edge ia ∨ e ∈ p₁.edges ∨ e = edge ib := by
    simp [C₁, closePathCycle_mem_edges]
  have hC₂mem (e : β) : e ∈ C₂.walk.edges ↔
      e = edge ic ∨ e ∈ p₂.edges ∨ e = edge id := by
    simp [C₂, closePathCycle_mem_edges]
  have hD₁ : ∀ i e, e ∈ (P.cycle i).walk.edges → e ∉ C₁.walk.edges := by
    intro i e he hC
    have heQ : e ∈ E(Q) := Graph.Walk.edge_mem_of_mem_edges (P.cycle i).walk he
    rcases (hC₁mem e).mp hC with hA' | hpath | hB'
    · have hInc : H.Inc e w := by rw [hA']; exact (hlinks ia).inc_left
      exact (not_mem_induce_edge_of_incident (w := w) (by simp) heQ) hInc
    · exact P.path₁_cycle_edge_disjoint i e (by
        simpa only [p₁, induceWalkToHost_edges] using hpath) he
    · have hInc : H.Inc e w := by rw [hB']; exact (hlinks ib).inc_left
      exact (not_mem_induce_edge_of_incident (w := w) (by simp) heQ) hInc
  have hD₂ : ∀ i e, e ∈ (P.cycle i).walk.edges → e ∉ C₂.walk.edges := by
    intro i e he hC
    have heQ : e ∈ E(Q) := Graph.Walk.edge_mem_of_mem_edges (P.cycle i).walk he
    rcases (hC₂mem e).mp hC with hC' | hpath | hD'
    · have hInc : H.Inc e w := by rw [hC']; exact (hlinks ic).inc_left
      exact (not_mem_induce_edge_of_incident (w := w) (by simp) heQ) hInc
    · exact P.path₂_cycle_edge_disjoint i e (by
        simpa only [p₂, induceWalkToHost_edges] using hpath) he
    · have hInc : H.Inc e w := by rw [hD']; exact (hlinks id).inc_left
      exact (not_mem_induce_edge_of_incident (w := w) (by simp) heQ) hInc
  have hC₁C₂ : ∀ e, e ∈ C₁.walk.edges → e ∉ C₂.walk.edges := by
    intro e he₁ he₂
    rcases (hC₁mem e).mp he₁ with hia' | hp₁' | hib'
    · rcases (hC₂mem e).mp he₂ with hic' | hp₂' | hid'
      · exact hiaic (hedgeInj (hia'.symm.trans hic'))
      · have hp : edge ia ∈ p₂.edges := by rw [← hia']; exact hp₂'
        exact hstarNotPath₂ ia hp
      · exact hiaid (hedgeInj (hia'.symm.trans hid'))
    · rcases (hC₂mem e).mp he₂ with hic' | hp₂' | hid'
      · have hp : edge ic ∈ p₁.edges := by rw [← hic']; exact hp₁'
        exact hstarNotPath₁ ic hp
      · exact P.paths_edge_disjoint e (by
          simpa only [p₁, induceWalkToHost_edges] using hp₁') (by
          simpa only [p₂, induceWalkToHost_edges] using hp₂')
      · have hp : edge id ∈ p₁.edges := by rw [← hid']; exact hp₁'
        exact hstarNotPath₁ id hp
    · rcases (hC₂mem e).mp he₂ with hic' | hp₂' | hid'
      · exact hibc (hedgeInj (hib'.symm.trans hic'))
      · have hp : edge ib ∈ p₂.edges := by rw [← hib']; exact hp₂'
        exact hstarNotPath₂ ib hp
      · exact hibd (hedgeInj (hib'.symm.trans hid'))
  have hcover : ∀ e, e ∈ E(H) ↔
      (∃ i, e ∈ (P.cycle i).walk.edges) ∨ e ∈ C₁.walk.edges ∨ e ∈ C₂.walk.edges := by
    intro e
    constructor
    · intro he
      rcases (hsplit e).mp he with hQ | ⟨i, rfl⟩
      · rcases (P.edge_partition e).mp hQ with hpath₁ | hpath₂ | ⟨i, hi⟩
        · exact Or.inr (Or.inl ((hC₁mem e).2 (Or.inr (Or.inl (by
            simpa only [p₁, induceWalkToHost_edges] using hpath₁)))))
        · exact Or.inr (Or.inr ((hC₂mem e).2 (Or.inr (Or.inl (by
            simpa only [p₂, induceWalkToHost_edges] using hpath₂)))))
        · exact Or.inl ⟨i, by simpa using hi⟩
      · rcases hindices i with hi | hi | hi | hi
        · subst i
          exact Or.inr (Or.inl ((hC₁mem _).2 (Or.inl rfl)))
        · subst i
          exact Or.inr (Or.inl ((hC₁mem _).2 (Or.inr (Or.inr rfl))))
        · subst i
          exact Or.inr (Or.inr ((hC₂mem _).2 (Or.inl rfl)))
        · subst i
          exact Or.inr (Or.inr ((hC₂mem _).2 (Or.inr (Or.inr rfl))))
    · rintro (⟨i, hi⟩ | hi | hi)
      · exact Graph.Walk.edge_mem_of_mem_edges (induceCycleToHost (P.cycle i)).walk
          (by simpa only [induceCycleToHost_edges] using hi)
      · exact Graph.Walk.edge_mem_of_mem_edges C₁.walk hi
      · exact Graph.Walk.edge_mem_of_mem_edges C₂.walk hi
  exact ecd_of_passage_closure P C₁ C₂ hC₁even hC₂even hcover hD₁ hD₂ hC₁C₂
end MECD
