module

public import MECD.PolePartition

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# From edge-list runs to blocks (E4h, general)

Graph-level transfer used by the endpoint of P16. A family of poles `Pl a` with the properties

* `hdisj`: a vertex lies in at most one pole;
* `hcr`: every pole has the cross-out property `CrossOut`;

and a predicate `cross` of cross edges (never inside a pole, `hcross_out`), suppose that every non-cross
edge is inside some pole (`hpiece`). Then every nonempty run `r` of non-cross edges in a closed walk
`W`, sitting between two cross edges, is the run of a block of `W` with respect to one pole.

* `Graph.Walk.split_at_edge`: a walk whose edge list is `A ++ e :: L` splits at its `e`-step;
* `Graph.PoleTransfer.inner_run`: a walk starting in a pole, with all edges inside poles, has all its
  edges inside the same pole;
* `Graph.PoleTransfer.block_of_run`: the transfer of runs to blocks.
-/

namespace Graph

universe u v

variable {α : Type u} {β : Type v}

namespace Walk

/-- A walk whose edge list is `A ++ e :: L` splits at its `e`-step. -/
theorem split_at_edge {X : Graph α β} {x y : α} (P : X.Walk x y) (A L : List β) (e : β)
    (hP : P.edges = A ++ e :: L) :
    ∃ (z z' : α) (P₁ : X.Walk x z) (h : X.IsLink e z z') (P₂ : X.Walk z' y),
      P = P₁.append (Walk.cons e h P₂) ∧ P₁.edges = A ∧ P₂.edges = L := by
  induction P generalizing A with
  | nil _ => cases A <;> simp [Walk.edges] at hP
  | @cons x0 y0 z0 g h Q ih =>
      cases A with
      | nil =>
          simp only [Walk.edges, List.nil_append, List.cons.injEq] at hP
          obtain ⟨rfl, hQ⟩ := hP
          exact ⟨x0, y0, Walk.nil x0, h, Q, rfl, rfl, hQ⟩
      | cons a A' =>
          simp only [Walk.edges, List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hQ⟩ := hP
          obtain ⟨z, z', P₁, hl, P₂, hP₁, hA, hL⟩ := ih A' hQ
          refine ⟨z, z', Walk.cons g h P₁, hl, P₂, ?_, ?_, hL⟩
          · rw [hP₁]; rfl
          · simp only [Walk.edges, hA]

end Walk

namespace PoleTransfer

variable {γ : Type _} {E : Type _} {ι : Type _} {X : Graph γ E}

/-- A walk starting in a pole, whose edges all lie inside poles, has every edge inside the pole of its
start. -/
theorem inner_run (Pl : ι → Set γ) (hdisj : ∀ (x : γ) (a b : ι), x ∈ Pl a → x ∈ Pl b → a = b) :
    ∀ {x y : γ} (p : X.Walk x y) (a : ι), x ∈ Pl a → (∀ g ∈ p.edges, ∃ b, InsideEdge X (Pl b) g) →
      ∀ g ∈ p.edges, InsideEdge X (Pl a) g := by
  intro x y p
  induction p with
  | nil _ => intro a _ _ g hg; simp [Graph.Walk.edges] at hg
  | @cons x0 y0 z0 g h q ih =>
      intro a hx hin f hf
      obtain ⟨b, hb⟩ := hin g (by simp [Graph.Walk.edges])
      have hxb : x0 ∈ Pl b := (hb x0 y0 h).1
      have hyb : y0 ∈ Pl b := (hb x0 y0 h).2
      have hab : a = b := hdisj x0 a b hx hxb
      subst hab
      simp only [Graph.Walk.edges, List.mem_cons] at hf
      rcases hf with rfl | hf
      · intro u w hl
        have := hb u w hl
        exact this
      · exact ih a hyb (fun k hk => hin k (by simp [Graph.Walk.edges, hk])) f hf

/-- The transfer: a run of non-cross edges between two cross edges of a closed walk is the run of a
block of the walk, with respect to one pole. -/
theorem block_of_run {Pl : ι → Set γ} {cross : E → Prop}
    (hdisj : ∀ (x : γ) (a b : ι), x ∈ Pl a → x ∈ Pl b → a = b)
    (hcr : ∀ a, CrossOut X (Pl a))
    (hcross_out : ∀ (g : E) (x y : γ), cross g → X.IsLink g x y → ∀ a, ¬ InsideEdge X (Pl a) g)
    (hpiece : ∀ g, g ∈ E(X) → ¬ cross g → ∃ b, InsideEdge X (Pl b) g)
    {b0 : γ} (W : X.Walk b0 b0) (A₀ : List E) (cA c : E) (L' r : List E)
    (hW : W.edges = A₀ ++ cA :: (r ++ c :: L'))
    (hcA : cross cA) (hc : cross c) (hr : ∀ g ∈ r, ¬ cross g) (hne : r ≠ []) :
    ∃ (a : ι) (t u : γ) (R : X.Walk t u) (c₁ c₂ : E),
      IsBlock X (Pl a) W R c₁ c₂ ∧ R.edges = r := by
  obtain ⟨z, z', P₁, hA, P₂, hP₁, -, hP₂e⟩ := Walk.split_at_edge W A₀ (r ++ c :: L') cA hW
  obtain ⟨z₂, R, Q, hP₂, hRe, hQe⟩ := Graph.Walk.split_prefix_edges P₂ r (c :: L') hP₂e
  obtain ⟨t, hc', Q₃, hQ, -⟩ := Graph.Walk.exists_cons_of_edges_cons Q hQe
  -- every edge of the run is a non-cross edge of the walk, hence inside some pole
  have hRin : ∀ g ∈ R.edges, ∃ b, InsideEdge X (Pl b) g := by
    intro g hg
    have hgr : g ∈ r := by rw [← hRe]; exact hg
    have hgE : g ∈ E(X) := PolePartition.edge_mem_of_walk W (by rw [hW]; simp [hgr])
    exact hpiece g hgE (hr g hgr)
  -- the first edge of the run fixes the pole, which contains its start `z'`
  obtain ⟨g₀, r₀, hr0⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨w₀, hg₀, R', hRcons, -⟩ := Graph.Walk.exists_cons_of_edges_cons R (hRe.trans hr0)
  obtain ⟨a, ha⟩ := hRin g₀ (by rw [hRe, hr0]; exact List.mem_cons_self)
  have hz'a : z' ∈ Pl a := (ha z' w₀ hg₀).1
  have hR_in : ∀ g ∈ R.edges, InsideEdge X (Pl a) g := inner_run Pl hdisj R a hz'a hRin
  have hV : ∀ v ∈ R.vertices, v ∈ Pl a :=
    PolePartition.vertices_mem_of_inside R hR_in (by rw [hRe]; exact hne)
  have hz₂a : z₂ ∈ Pl a := hV z₂ (Graph.Walk.finish_mem_vertices R)
  have hnA : ¬ InsideEdge X (Pl a) cA := hcross_out cA z z' hcA hA a
  have hnc : ¬ InsideEdge X (Pl a) c := hcross_out c z₂ t hc hc' a
  have hz_out : z ∉ Pl a := hcr a cA z' z hA.symm hz'a hnA
  have ht_out : t ∉ Pl a := hcr a c z₂ t hc' hz₂a hnc
  have hWeq : W = P₁.append (Walk.cons cA hA (R.append (Walk.cons c hc' Q₃))) := by
    rw [hP₁, hP₂, hQ]
  exact ⟨a, z', z₂, R, cA, c, ⟨z, t, hA, hc', P₁, Q₃, hWeq, hz_out, ht_out, hV, hR_in, hnA, hnc⟩,
    hRe⟩

end PoleTransfer

end Graph
