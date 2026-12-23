module

public import MECD.TwoEdgeCut
public import MECD.PrereqE4h

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Walks between `G` and a side closure (P15 support)

Walks of `G` inside a side `A` become walks of `sideClosure G A`, with edges `Sum.inl`. Conversely a
walk of the closure that uses no fresh edge becomes a walk of `G`. Both conversions keep vertex and
tail lists, so vertex-nodup paths and elementary cycles transfer.
-/

namespace MECD

open Graph

universe u v

variable {α : Type u} {β : Type v}

section Conversions

variable {G : Graph α β} {A : Set α} {x₁ x₂ : α} {hx₁ : x₁ ∈ A} {hx₂ : x₂ ∈ A}

/-- A walk of `G` whose vertices all lie in `A` is a walk of the closure, with edges `Sum.inl`. -/
def walkToSide : {u v : α} → (p : G.Walk u v) → (∀ z ∈ p.vertices, z ∈ A) →
    (sideClosure G A hx₁ hx₂).Walk u v
  | _, _, .nil x, _ => .nil x
  | _, _, .cons e h q, hA =>
    .cons (Sum.inl e)
      ⟨h, hA _ (by simp [Graph.Walk.vertices]), hA _ (by simp [Graph.Walk.vertices])⟩
      (walkToSide q (fun z hz => hA z (by simp [Graph.Walk.vertices, hz])))

theorem vertices_walkToSide : ∀ {u v : α} (p : G.Walk u v) (hA : ∀ z ∈ p.vertices, z ∈ A),
    (walkToSide (hx₁ := hx₁) (hx₂ := hx₂) p hA).vertices = p.vertices
  | _, _, .nil _, _ => rfl
  | _, _, .cons e h q, hA => by
    simp only [walkToSide, Graph.Walk.vertices]
    rw [vertices_walkToSide q]

theorem tails_walkToSide : ∀ {u v : α} (p : G.Walk u v) (hA : ∀ z ∈ p.vertices, z ∈ A),
    (walkToSide (hx₁ := hx₁) (hx₂ := hx₂) p hA).tails = p.tails
  | _, _, .nil _, _ => rfl
  | _, _, .cons e h q, hA => by
    simp only [walkToSide, Graph.Walk.tails]
    rw [tails_walkToSide q]

theorem edges_walkToSide : ∀ {u v : α} (p : G.Walk u v) (hA : ∀ z ∈ p.vertices, z ∈ A),
    (walkToSide (hx₁ := hx₁) (hx₂ := hx₂) p hA).edges = p.edges.map Sum.inl
  | _, _, .nil _, _ => rfl
  | _, _, .cons e h q, hA => by
    simp only [walkToSide, Graph.Walk.edges, List.map_cons]
    rw [edges_walkToSide q]

/-- A walk of the closure all of whose edges are old edges is a walk of `G`. -/
def walkOfSide : {u v : α} → (p : (sideClosure G A hx₁ hx₂).Walk u v) →
    (∀ f ∈ p.edges, ∃ e, f = Sum.inl e) → G.Walk u v
  | _, _, .nil x, _ => .nil x
  | _, _, .cons (Sum.inl e) h q, hp =>
    .cons e h.1 (walkOfSide q (fun g hg => hp g (by simp [Graph.Walk.edges, hg])))
  | _, _, .cons (Sum.inr _) _ _, hp => by
    exfalso
    obtain ⟨e, he⟩ := hp (Sum.inr ()) (by simp [Graph.Walk.edges])
    cases he

theorem vertices_walkOfSide : ∀ {u v : α} (p : (sideClosure G A hx₁ hx₂).Walk u v)
    (hp : ∀ f ∈ p.edges, ∃ e, f = Sum.inl e),
    (walkOfSide p hp).vertices = p.vertices
  | _, _, .nil _, _ => rfl
  | _, _, .cons (Sum.inl e) h q, hp => by
    simp only [walkOfSide, Graph.Walk.vertices]
    rw [vertices_walkOfSide q]
  | _, _, .cons (Sum.inr _) _ _, hp => by
    exfalso
    obtain ⟨e, he⟩ := hp (Sum.inr ()) (by simp [Graph.Walk.edges])
    cases he

theorem tails_walkOfSide : ∀ {u v : α} (p : (sideClosure G A hx₁ hx₂).Walk u v)
    (hp : ∀ f ∈ p.edges, ∃ e, f = Sum.inl e),
    (walkOfSide p hp).tails = p.tails
  | _, _, .nil _, _ => rfl
  | _, _, .cons (Sum.inl e) h q, hp => by
    simp only [walkOfSide, Graph.Walk.tails]
    rw [tails_walkOfSide q]
  | _, _, .cons (Sum.inr _) _ _, hp => by
    exfalso
    obtain ⟨e, he⟩ := hp (Sum.inr ()) (by simp [Graph.Walk.edges])
    cases he

theorem edges_walkOfSide : ∀ {u v : α} (p : (sideClosure G A hx₁ hx₂).Walk u v)
    (hp : ∀ f ∈ p.edges, ∃ e, f = Sum.inl e),
    (walkOfSide p hp).edges.map Sum.inl = p.edges
  | _, _, .nil _, _ => rfl
  | _, _, .cons (Sum.inl e) h q, hp => by
    simp only [walkOfSide, Graph.Walk.edges, List.map_cons]
    rw [edges_walkOfSide q]
  | _, _, .cons (Sum.inr _) _ _, hp => by
    exfalso
    obtain ⟨e, he⟩ := hp (Sum.inr ()) (by simp [Graph.Walk.edges])
    cases he

end Conversions

/-- A path `R` from `s` to `t` that avoids the edge `e₁` and uses `e₂` splits at `e₂`: `R` is a
path `p` from `s` to `u`, then `e₂ = uv`, then a path `q` from `v` to `t`. The two pieces avoid the
cut, keep the side of their endpoints, and the side changes across `e₂` as the cut requires. -/
theorem ProperTwoEdgeCut.split_path {G : Graph α β} {A : Set α} (T : ProperTwoEdgeCut G A)
    {s t : α} (R : G.Walk s t) (hR : R.IsPath) (hnot : T.e₁ ∉ R.edges) (hin : T.e₂ ∈ R.edges) :
    ∃ (u v : α) (hl : G.IsLink T.e₂ u v) (p : G.Walk s u) (q : G.Walk v t),
      R = p.append (Graph.Walk.cons T.e₂ hl q) ∧ p.IsPath ∧ q.IsPath ∧
      T.e₂ ∉ p.edges ∧ T.e₂ ∉ q.edges ∧
      (∀ f ∈ p.edges, f ∈ R.edges) ∧ (∀ f ∈ q.edges, f ∈ R.edges) ∧
      (∀ z ∈ p.vertices, z ∈ A ↔ s ∈ A) ∧ (∀ z ∈ q.vertices, z ∈ A ↔ v ∈ A) ∧
      (t ∈ A ↔ v ∈ A) := by
  obtain ⟨u, v, hl, p, q, hR'⟩ := Graph.Walk.exists_split_edge R hin
  have hnodup : (p.append (Graph.Walk.cons T.e₂ hl q)).edges.Nodup := by
    rw [← hR']; exact hR.edges_nodup
  have hvert : (p.append (Graph.Walk.cons T.e₂ hl q)).vertices.Nodup := by
    rw [← hR']; exact hR
  rw [Graph.Walk.vertices_append_eq] at hvert
  have hnodup2 : (p.edges ++ (T.e₂ :: q.edges)).Nodup := by
    have h' := hnodup
    rw [Graph.Walk.edges_append] at h'
    simpa [Graph.Walk.edges] using h'
  have hnodupE := List.nodup_append.mp hnodup2
  have hvertN := List.nodup_append.mp hvert
  have hp_path : p.IsPath := hvertN.1
  have hq_vert : q.vertices.Nodup := by
    have h2 := hvertN.2.1
    simpa [Graph.Walk.vertices] using h2
  have hq_path : q.IsPath := hq_vert
  have hfe : ∀ f ∈ p.edges, f ∈ R.edges := by
    intro f hf
    rw [hR', Graph.Walk.edges_append p]
    simp [Graph.Walk.edges, hf]
  have hfq : ∀ f ∈ q.edges, f ∈ R.edges := by
    intro f hf
    rw [hR', Graph.Walk.edges_append p]
    simp [Graph.Walk.edges, hf]
  have hpe : T.e₂ ∉ p.edges := fun h => hnodupE.2.2 T.e₂ h T.e₂ (by simp) rfl
  have hqe : T.e₂ ∉ q.edges := fun h => (List.nodup_cons.mp hnodupE.2.1).1 h
  have hpcut : ∀ f ∈ p.edges, f ≠ T.e₁ ∧ f ≠ T.e₂ := fun f hf =>
    ⟨fun h => hnot (h ▸ hfe f hf), fun h => hpe (h ▸ hf)⟩
  have hqcut : ∀ f ∈ q.edges, f ≠ T.e₁ ∧ f ≠ T.e₂ := fun f hf =>
    ⟨fun h => hnot (h ▸ hfq f hf), fun h => hqe (h ▸ hf)⟩
  have hu : u ∈ p.vertices := Graph.Walk.finish_mem_vertices p
  have hv : v ∈ q.vertices := Graph.Walk.start_mem_vertices q
  have hpside : ∀ z ∈ p.vertices, z ∈ A ↔ s ∈ A := fun z hz => T.mem_side_iff_of_avoid p hpcut z hz
  have hqside : ∀ z ∈ q.vertices, z ∈ A ↔ v ∈ A := fun z hz => T.mem_side_iff_of_avoid q hqcut z hz
  have ht : t ∈ q.vertices := Graph.Walk.finish_mem_vertices q
  exact ⟨u, v, hl, p, q, hR', hp_path, hq_path, hpe, hqe, hfe, hfq, hpside, hqside,
    (hqside t ht)⟩

/-- Edges of a walk whose vertices all lie outside `A` are not inner edges of `A`. -/
theorem not_mem_innerEdges_of_vertices_outside {G : Graph α β} {A : Set α} {a b : α}
    (p : G.Walk a b) (hp : ∀ z ∈ p.vertices, z ∉ A) {f : β} (hf : f ∈ p.edges) :
    f ∉ G.innerEdges A := by
  rintro ⟨x, hxA, y, hyA, hl⟩
  obtain ⟨u, w, hu, hw, hlu⟩ := Graph.Walk.mem_edges_ends p hf
  rcases G.eq_or_eq_of_isLink_of_isLink hl hlu with h | h
  · exact hp u hu (h ▸ hxA)
  · exact hp w hw (h ▸ hxA)

end MECD
