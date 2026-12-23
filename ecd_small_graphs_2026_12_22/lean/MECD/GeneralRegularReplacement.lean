module

public import MECD.EdgeInsertion
public import MECD.GeneralRegularReplacementGadget

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# General regular edge replacement (`lem:regular-edge-replacement`)

The fixed-carrier stages replace a selected set of actual edges. Each edge retains its identity in
the seed subtype, so parallel edges receive disjoint fresh gadgets.
-/

namespace MECD.GeneralRegularReplacement

open Graph
open Classical

universe u v

variable {α : Type u} {β : Type v}

/-- An edge name that belongs to the actual edge set of the seed graph. -/
abbrev SeedEdge (G : Graph α β) := {e : β // e ∈ E(G)}

/-- Ports on either side of a replacement gadget. -/
abbrev Port (k : ℕ) := Fin (2 * k)

/-- Ambient vertices of a replacement stage. -/
abbrev Vertex (G : Graph α β) (k : ℕ) := α ⊕ (SeedEdge G × (Bool × Port k))

/-- Ambient edge names of a replacement stage. -/
abbrev Edge (G : Graph α β) (k : ℕ) :=
  SeedEdge G ⊕ (SeedEdge G × (Bool ⊕ (Port k × Port k)))

/-- A chosen orientation of an actual seed edge. -/
noncomputable def seedEnds (G : Graph α β) (e : SeedEdge G) : α × α :=
  let h := (G.edge_mem_iff_exists_isLink e.1).mp e.2
  (Classical.choose h, Classical.choose (Classical.choose_spec h))

theorem seedEnds_isLink (G : Graph α β) (e : SeedEdge G) :
    G.IsLink e.1 (seedEnds G e).1 (seedEnds G e).2 :=
  Classical.choose_spec (Classical.choose_spec ((G.edge_mem_iff_exists_isLink e.1).mp e.2))

/-- The edge names active after replacing exactly the edges in `S`. -/
def active (G : Graph α β) (k : ℕ) [NeZero (2 * k)] (S : Finset (SeedEdge G)) : Edge G k → Prop
  | .inl e => ⟨e, e.2⟩ ∉ S
  | .inr (e, .inl _) => e ∈ S
  | .inr (e, .inr (i, j)) => e ∈ S ∧ (i, j) ≠ (0, 0)

/-- Endpoints in a stage. The missing port pair `(0,0)` is represented by the two attachments. -/
noncomputable def ends (G : Graph α β) (k : ℕ) [NeZero (2 * k)] : Edge G k → Vertex G k × Vertex G k
  | .inl e => (.inl (seedEnds G e).1, .inl (seedEnds G e).2)
  | .inr (e, .inl b) =>
      (.inl (if b then (seedEnds G e).2 else (seedEnds G e).1), .inr (e, (b, 0)))
  | .inr (e, .inr (i, j)) => (.inr (e, (false, i)), .inr (e, (true, j)))

/-- The graph after replacing the edges in `S`. -/
noncomputable def stage (G : Graph α β) (k : ℕ) [NeZero (2 * k)]
    (S : Finset (SeedEdge G)) : Graph (Vertex G k) (Edge G k) where
  vertexSet := {v | match v with
    | .inl x => x ∈ V(G)
    | .inr (e, _) => e ∈ S}
  IsLink f x y := active G k S f ∧ ((ends G k f = (x, y)) ∨ (ends G k f = (y, x)))
  edgeSet := {f | active G k S f}
  isLink_symm := by
    intro f _
    constructor
    intro x y hxy
    exact ⟨hxy.1, hxy.2.elim Or.inr Or.inl⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro f x y u v hxy huv
    rcases hxy with ⟨_, hxy⟩
    rcases huv with ⟨_, huv⟩
    rcases hxy with hxy | hxy <;> rcases huv with huv | huv <;>
      simp_all [ends]
  edge_mem_iff_exists_isLink := by
    intro f
    constructor
    · intro hf
      exact ⟨(ends G k f).1, (ends G k f).2, hf, Or.inl rfl⟩
    · rintro ⟨x, y, hxy⟩
      exact hxy.1
  left_mem_of_isLink := by
    intro f x y hxy
    have ha := hxy.1
    have hleft : x = (ends G k f).1 ∨ x = (ends G k f).2 := by
      rcases hxy.2 with hxy | hyx
      · exact Or.inl (congrArg Prod.fst hxy).symm
      · exact Or.inr (congrArg Prod.snd hyx).symm
    rcases hleft with hleft | hleft
    · rw [hleft]
      cases f with
      | inl e =>
        change (seedEnds G e).1 ∈ V(G)
        exact (seedEnds_isLink G e).left_mem
      | inr p =>
        rcases p with ⟨e, q⟩
        cases q with
        | inl b =>
          cases b
          · change (seedEnds G e).1 ∈ V(G)
            exact (seedEnds_isLink G e).left_mem
          · change (seedEnds G e).2 ∈ V(G)
            exact (seedEnds_isLink G e).right_mem
        | inr ij =>
          change e ∈ S
          exact ha.1
    · rw [hleft]
      cases f with
      | inl e =>
        change (seedEnds G e).2 ∈ V(G)
        exact (seedEnds_isLink G e).right_mem
      | inr p =>
        rcases p with ⟨e, q⟩
        cases q with
        | inl b =>
          have he : e ∈ S := by simpa [active] using ha
          change e ∈ S
          exact he
        | inr ij =>
          change e ∈ S
          exact ha.1

/-- The chosen endpoints of every active stage edge are distinct if the seed is loopless. -/
theorem ends_ne (G : Graph α β) (k : ℕ) [NeZero (2 * k)] [G.Loopless] (f : Edge G k) :
    (ends G k f).1 ≠ (ends G k f).2 := by
  cases f with
  | inl e =>
    intro h
    have hxy : (seedEnds G e).1 = (seedEnds G e).2 := Sum.inl.inj h
    have hloop : G.IsLink e.1 (seedEnds G e).1 (seedEnds G e).1 := by
      have hl := seedEnds_isLink G e
      rw [← hxy] at hl
      exact hl
    exact Graph.Loopless.not_isLoopAt e.1 (seedEnds G e).1 hloop
  | inr p =>
    rcases p with ⟨e, q⟩
    cases q with
    | inl b => simp [ends]
    | inr ij =>
      intro h
      have hb : false = true := by
        have hp := Sum.inr.inj h
        exact congrArg (fun z : SeedEdge G × (Bool × Port k) => z.2.1) hp
      cases hb

/-- Every stage is loopless when the seed graph is loopless. -/
theorem stage_loopless (G : Graph α β) (k : ℕ) [NeZero (2 * k)]
    (S : Finset (SeedEdge G)) [G.Loopless] : (stage G k S).Loopless := by
  refine ⟨?_⟩
  intro f x h
  rcases h with ⟨_, h | h⟩
  · have heq : (ends G k f).1 = (ends G k f).2 :=
      (congrArg Prod.fst h).trans (congrArg Prod.snd h).symm
    exact (ends_ne G k f) heq
  · have heq : (ends G k f).1 = (ends G k f).2 :=
      (congrArg Prod.fst h).trans (congrArg Prod.snd h).symm
    exact (ends_ne G k f) heq

/-- The graph after replacing every actual seed edge. -/
noncomputable def full (G : Graph α β) (k : ℕ) [NeZero (2 * k)]
    [Fintype (SeedEdge G)] : Graph (Vertex G k) (Edge G k) :=
  stage G k Finset.univ

theorem stage_isLink_iff (G : Graph α β) (k : ℕ) [NeZero (2 * k)] (S : Finset (SeedEdge G))
    (f : Edge G k) (x y : Vertex G k) :
    (stage G k S).IsLink f x y ↔
      active G k S f ∧ ((ends G k f = (x, y)) ∨ (ends G k f = (y, x))) := Iff.rfl

theorem stage_inc_iff (G : Graph α β) (k : ℕ) [NeZero (2 * k)] (S : Finset (SeedEdge G))
    (f : Edge G k) (x : Vertex G k) :
    (stage G k S).Inc f x ↔
      active G k S f ∧ (x = (ends G k f).1 ∨ x = (ends G k f).2) := by
  constructor
  · rintro ⟨y, hxy⟩
    rcases hxy with ⟨hf, hxy | hyx⟩
    · exact ⟨hf, Or.inl (congrArg Prod.fst hxy).symm⟩
    · exact ⟨hf, Or.inr (congrArg Prod.snd hyx).symm⟩
  · rintro ⟨hf, hx | hx⟩
    · exact ⟨(ends G k f).2, ⟨hf, Or.inl (Prod.ext hx.symm rfl)⟩⟩
    · exact ⟨(ends G k f).1, ⟨hf, Or.inr (Prod.ext rfl hx.symm)⟩⟩

/- Incidence and finiteness lemmas used by the index and regularity arguments. -/

/-- Incidence at a seed edge is precisely incidence at one of its chosen endpoints. -/
theorem seedEnds_inc_iff (G : Graph α β) (e : SeedEdge G) (x : α) :
    G.Inc e.1 x ↔ x = (seedEnds G e).1 ∨ x = (seedEnds G e).2 := by
  constructor
  · rintro ⟨y, hxy⟩
    exact hxy.left_eq_or_eq (seedEnds_isLink G e)
  · rintro (rfl | rfl)
    · exact (seedEnds_isLink G e).inc_left
    · exact (seedEnds_isLink G e).inc_right

/-- The actual vertex set of a stage is finite when the seed vertex set is finite. -/
theorem stage_vertices_finite (G : Graph α β) (k : ℕ) [NeZero (2 * k)]
    (S : Finset (SeedEdge G)) (hV : V(G).Finite) (hE : E(G).Finite) :
    V(stage G k S).Finite := by
  classical
  have hseedFinite : Finite (SeedEdge G) := hE.to_subtype
  have hfinite : (Sum.inl '' V(G) ∪ Set.range (Sum.inr :
      SeedEdge G × (Bool × Port k) → Vertex G k)).Finite :=
    (hV.image Sum.inl).union (Set.finite_range _)
  apply hfinite.subset
  intro v hv
  cases v with
  | inl x => exact Set.mem_union_left _ ⟨x, hv, rfl⟩
  | inr p => exact Set.mem_union_right _ ⟨p, rfl⟩

/- The instance is local and used only to infer finiteness of the ambient edge-name type. -/
set_option linter.style.haveILetI false in
/-- The actual edge set of a stage is finite when the seed edge set is finite. -/
theorem stage_edges_finite (G : Graph α β) (k : ℕ) [NeZero (2 * k)]
    (S : Finset (SeedEdge G)) (hE : E(G).Finite) : E(stage G k S).Finite := by
  letI : Fintype (SeedEdge G) := hE.fintype
  exact Set.toFinite _

end MECD.GeneralRegularReplacement
