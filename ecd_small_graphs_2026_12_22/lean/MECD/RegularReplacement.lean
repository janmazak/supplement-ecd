module

public import MECD.Core
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Regular replacement construction (`thm:simple-regular-large-index`)

The concrete graph stages used in the proof of the paper's simple regular large-index theorem.
-/

namespace MECD.RegularReplacement

open Graph

/-- The edge names of the three-vertex seed graph. -/
abbrev SeedEdge (t : ℕ) := Fin 3 × Fin (2 * t)

/-- Ports of a replacement gadget. -/
abbrev Port (t : ℕ) := Fin (4 * t)

/-- The port corresponding to the two attachments. -/
def zeroPort (t : ℕ) (ht : 0 < t) : Port t := ⟨0, by omega⟩

/-- Ambient vertices of a replacement stage. -/
abbrev Vertex (t : ℕ) := Fin 3 ⊕ (SeedEdge t × (Bool × Port t))

/-- Ambient edge names of a replacement stage. -/
abbrev Edge (t : ℕ) := SeedEdge t ⊕ (SeedEdge t × (Bool ⊕ (Port t × Port t)))

def active (t : ℕ) (ht : 0 < t) (S : Finset (SeedEdge t)) : Edge t → Prop
  | .inl e => e ∉ S
  | .inr (e, .inl _) => e ∈ S
  | .inr (e, .inr (i, j)) => e ∈ S ∧ (i, j) ≠ (zeroPort t ht, zeroPort t ht)

def ends (t : ℕ) (ht : 0 < t) : Edge t → Vertex t × Vertex t
  | .inl e => (.inl e.1, .inl (e.1 + 1))
  | .inr (e, .inl b) =>
      (.inl (if b then e.1 + 1 else e.1), .inr (e, (b, zeroPort t ht)))
  | .inr (e, .inr (i, j)) => (.inr (e, (false, i)), .inr (e, (true, j)))

/-- The graph after replacing the seed edges in `S`. -/
def stage (t : ℕ) (ht : 0 < t) (S : Finset (SeedEdge t)) : Graph (Vertex t) (Edge t) where
  vertexSet := {v | match v with
    | .inl _ => True
    | .inr (e, _) => e ∈ S}
  IsLink f x y := active t ht S f ∧ ((ends t ht f = (x, y)) ∨ (ends t ht f = (y, x)))
  edgeSet := {f | active t ht S f}
  isLink_symm := by
    intro f _
    exact ⟨fun _ _ h => ⟨h.1,
      h.2.elim (fun hxy => Or.inr hxy) (fun hyx => Or.inl hyx)⟩⟩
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
      exact ⟨(ends t ht f).1, (ends t ht f).2, hf, Or.inl rfl⟩
    · rintro ⟨x, y, hxy⟩
      exact hxy.1
  left_mem_of_isLink := by
    intro f x y hxy
    have ha := hxy.1
    have hleft : x = (ends t ht f).1 ∨ x = (ends t ht f).2 := by
      rcases hxy.2 with hxy | hyx
      · exact Or.inl (congrArg Prod.fst hxy).symm
      · exact Or.inr (congrArg Prod.snd hyx).symm
    rcases hleft with hleft | hleft
    · rw [hleft]
      cases f with
      | inl e => simp [ends]
      | inr p =>
        rcases p with ⟨e, q⟩
        cases q with
        | inl b => simp [ends]
        | inr ij => simpa [ends] using ha.1
    · rw [hleft]
      cases f with
      | inl e => simp [ends]
      | inr p =>
        rcases p with ⟨e, q⟩
        cases q with
        | inl b => simpa [ends, active] using ha
        | inr ij => simpa [ends] using ha.1

/-- The graph after all seed edges have been replaced. -/
def full (t : ℕ) (ht : 0 < t) : Graph (Vertex t) (Edge t) :=
  stage t ht Finset.univ

/-- The gadget vertices belonging to seed edge `e`. -/
def shore (t : ℕ) (e : SeedEdge t) : Set (Vertex t) :=
  {v | ∃ b i, v = .inr (e, (b, i))}

theorem fin3_ne_succ : ∀ a : Fin 3, a ≠ a + 1 := by decide

private theorem ends_ne (t : ℕ) (ht : 0 < t) (f : Edge t) :
    (ends t ht f).1 ≠ (ends t ht f).2 := by
  cases f with
  | inl e =>
    intro h
    exact fin3_ne_succ e.1 (Sum.inl.inj h)
  | inr p =>
    rcases p with ⟨e, q⟩
    cases q with
    | inl b => cases b <;> simp [ends]
    | inr ij => simp [ends]

instance stage_loopless (t : ℕ) (ht : 0 < t) (S : Finset (SeedEdge t)) :
    (stage t ht S).Loopless := by
  refine ⟨?_⟩
  intro f x h
  have hends : (ends t ht f).1 = (ends t ht f).2 := by
    rcases h with ⟨_, h | h⟩
    · exact (congrArg Prod.fst h).trans (congrArg Prod.snd h).symm
    · exact (congrArg Prod.fst h).trans (congrArg Prod.snd h).symm
  exact (ends_ne t ht f) hends

/-- A stage edge is linked precisely to the two ends specified by the construction. -/
theorem stage_isLink_iff (t : ℕ) (ht : 0 < t) (S : Finset (SeedEdge t))
    (f : Edge t) (x y : Vertex t) :
    (stage t ht S).IsLink f x y ↔
      active t ht S f ∧ (ends t ht f = (x, y) ∨ ends t ht f = (y, x)) := Iff.rfl

theorem stage_inc_iff (t : ℕ) (ht : 0 < t) (S : Finset (SeedEdge t))
    (f : Edge t) (v : Vertex t) :
    (stage t ht S).Inc f v ↔
      active t ht S f ∧ (v = (ends t ht f).1 ∨ v = (ends t ht f).2) := by
  constructor
  · rintro ⟨w, hw⟩
    rw [stage_isLink_iff] at hw
    rcases hw.2 with h | h
    · exact ⟨hw.1, Or.inl (congrArg Prod.fst h).symm⟩
    · exact ⟨hw.1, Or.inr (congrArg Prod.snd h).symm⟩
  · rintro ⟨ha, hv | hv⟩
    · refine ⟨(ends t ht f).2, ?_⟩
      rw [stage_isLink_iff]
      exact ⟨ha, Or.inl (Prod.ext hv.symm rfl)⟩
    · refine ⟨(ends t ht f).1, ?_⟩
      rw [stage_isLink_iff]
      exact ⟨ha, Or.inr (Prod.ext rfl hv.symm)⟩

@[simp] theorem full_vertexSet (t : ℕ) (ht : 0 < t) :
    V(full t ht) = Set.univ := by
  ext v
  cases v with
  | inl a => simp [full, stage]
  | inr p => simp [full, stage]

theorem stage_finite_vertices (t : ℕ) (ht : 0 < t) (S : Finset (SeedEdge t)) :
    (V(stage t ht S)).Finite := Set.toFinite _

theorem stage_finite_edges (t : ℕ) (ht : 0 < t) (S : Finset (SeedEdge t)) :
    (E(stage t ht S)).Finite := Set.toFinite _

theorem full_finite_vertices (t : ℕ) (ht : 0 < t) :
    (V(full t ht)).Finite := Set.toFinite _

theorem full_finite_edges (t : ℕ) (ht : 0 < t) :
    (E(full t ht)).Finite := Set.toFinite _

/-- The complete bipartite graph with two parts of size `4 * t`. -/
def completeBipartite (t : ℕ) : Graph (Bool × Port t) (Port t × Port t) where
  vertexSet := Set.univ
  IsLink e x y :=
    (x = (false, e.1) ∧ y = (true, e.2)) ∨
      (x = (true, e.2) ∧ y = (false, e.1))
  edgeSet := Set.univ
  isLink_symm := by
    intro e _
    exact ⟨fun _ _ h => h.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro e x y u v h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink := by
    intro e
    exact ⟨fun _ => ⟨(false, e.1), (true, e.2), Or.inl ⟨rfl, rfl⟩⟩,
      fun _ => Set.mem_univ _⟩
  left_mem_of_isLink := by
    intro e x y h
    exact Set.mem_univ _

instance completeBipartite_loopless (t : ℕ) : (completeBipartite t).Loopless := by
  refine ⟨?_⟩
  intro e x h
  rcases h with ⟨hx, hx'⟩ | ⟨hx, hx'⟩
  · have hEq := hx.symm.trans hx'
    cases hEq
  · have hEq := hx.symm.trans hx'
    cases hEq

instance completeBipartite_simple (t : ℕ) : (completeBipartite t).Simple where
  toLoopless := completeBipartite_loopless t
  eq_of_isLink := by
    intro e f x y he hf
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hf with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      simp_all [Prod.mk.injEq] <;> cases e <;> cases f <;> simp_all

theorem completeBipartite_inc_iff (t : ℕ) (e : Port t × Port t) (v : Bool × Port t) :
    (completeBipartite t).Inc e v ↔
      (v.1 = false ∧ v.2 = e.1) ∨ (v.1 = true ∧ v.2 = e.2) := by
  constructor
  · rintro ⟨w, hw⟩
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
    · exact Or.inr ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  · rintro (⟨hb, hi⟩ | ⟨hb, hi⟩)
    · rcases v with ⟨b, i⟩
      change b = false at hb
      change i = e.1 at hi
      subst b
      subst i
      exact ⟨(true, e.2), Or.inl ⟨rfl, rfl⟩⟩
    · rcases v with ⟨b, i⟩
      change b = true at hb
      change i = e.2 at hi
      subst b
      subst i
      exact ⟨(false, e.1), Or.inr ⟨rfl, rfl⟩⟩

def completeBipartiteIncEquiv (t : ℕ) (v : Bool × Port t) :
    {e : Port t × Port t // (completeBipartite t).Inc e v} ≃ Port t := by
  cases v with
  | mk b i =>
    cases b
    · exact
      { toFun := fun e => e.1.2
        invFun := fun j => ⟨(i, j), by
          apply (completeBipartite_inc_iff t (i, j) (false, i)).2
          exact Or.inl ⟨rfl, rfl⟩⟩
        left_inv := by
          intro e
          apply Subtype.ext
          apply Prod.ext
          · exact (((completeBipartite_inc_iff t e.1 (false, i)).1 e.2).resolve_right (by simp)).2
          · rfl
        right_inv := by intro j; rfl }
    · exact
      { toFun := fun e => e.1.1
        invFun := fun j => ⟨(j, i), by
          apply (completeBipartite_inc_iff t (j, i) (true, i)).2
          exact Or.inr ⟨rfl, rfl⟩⟩
        left_inv := by
          intro e
          apply Subtype.ext
          apply Prod.ext
          · rfl
          · exact (((completeBipartite_inc_iff t e.1 (true, i)).1 e.2).resolve_left (by simp)).2
        right_inv := by intro j; rfl }

theorem completeBipartite_degree (t : ℕ) (v : Bool × Port t) :
    (completeBipartite t).degree v = 4 * t := by
  rw [Graph.degree_eq_incidence_card (G := completeBipartite t) v,
    Nat.card_congr (completeBipartiteIncEquiv t v), Nat.card_fin]

theorem completeBipartite_maxDegree (t : ℕ) (ht : 0 < t) :
    maxDegree (completeBipartite t) = ((4 * t : ℕ) : ℕ∞) := by
  apply le_antisymm
  · apply maxDegree_le_of_forall
    intro v _
    rw [completeBipartite_degree]
  · have h := degree_le_maxDegree
      (G := completeBipartite t) (x := (false, zeroPort t ht)) (Set.mem_univ _)
    rw [completeBipartite_degree] at h
    exact h

end MECD.RegularReplacement
