module

public import MECD.PoleBlocks

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Lemma A, abstract form: the two runs of a pole (E4h)

Let `P` be a pole (a vertex set of `X`) with four terminals `a b c d`, satisfying
`CrossOut X P` and `TermInj X P`, and let `D` be an even cycle decomposition of `X`. Then the
block structure of the cycles of `D` through the pole has exactly two mated pairs of terminals, and
the two blocks `R` (ends `x₁ y₁`) and `R₁` (ends `z₁ w₁`) satisfy:

* `R`, `R₁` are vertex-simple paths inside `P` whose edges are inside edges, and they are
  edge-disjoint;
* no pure cycle (all edges inside `P`) meets `R` or `R₁`;
* every inside edge of a decomposition cycle lies in `R`, in `R₁`, or in a pure cycle;
* every block of a base-outside rotation of a cycle has run `R` or `R₁`.

`pole_cover` is the statement; it is pure bookkeeping on top of the block lemmas of `PoleBlocks`.
-/

namespace Graph

universe u v

variable {α : Type u} {β : Type v}

open PoleRuns PoleMate

variable {X : Graph α β} {P : Set α} {D : Graph.EvenCycleDecomposition X}

/-- Orientation bookkeeping for two mated pairs: the ends of the two blocks are the four distinct
terminals. -/
theorem orient_distinct {x y z w x₁ y₁ z₁ w₁ : α}
    (hxy : (x₁ = x ∧ y₁ = y) ∨ (x₁ = y ∧ y₁ = x))
    (hzw : (z₁ = z ∧ w₁ = w) ∨ (z₁ = w ∧ w₁ = z))
    (h1 : x ≠ y) (h2 : x ≠ z) (h3 : x ≠ w) (h4 : y ≠ z) (h5 : y ≠ w) (h6 : z ≠ w) :
    x₁ ≠ y₁ ∧ x₁ ≠ z₁ ∧ x₁ ≠ w₁ ∧ y₁ ≠ z₁ ∧ y₁ ≠ w₁ ∧ z₁ ≠ w₁ ∧
      ∀ q, (q = x ∨ q = y ∨ q = z ∨ q = w) ↔ (q = x₁ ∨ q = y₁ ∨ q = z₁ ∨ q = w₁) := by
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hzw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun q => by tauto⟩ <;>
    first | assumption | exact Ne.symm (by assumption)

/-- Two blocks of one walk entered through the same terminal cross edge: the run of a block of the
same cycle through the terminal is the given run. -/
theorem edges_eq_of_end (hterm : TermInj X P) {k₀ k : Fin D.count}
    {t u t' u' p : α} {R : X.Walk t u} {R' : X.Walk t' u'} {c₁ c₂ c₁' c₂' c : β}
    (hB : IsBlock X P (outWalk P D k₀).walk R c₁ c₂) (hB' : IsBlock X P (outWalk P D k).walk R' c₁' c₂')
    (hc : c = c₁ ∨ c = c₂) (hci : X.Inc c p) (hcn : ¬ InsideEdge X P c) (hp : p ∈ P)
    (hci' : X.Inc c₁' p) (hcn' : ¬ InsideEdge X P c₁') :
    R'.edges = R.edges := by
  have hceq : c = c₁' := hterm p hp c c₁' hci hci' hcn hcn'
  have hm1 : c ∈ (outWalk P D k₀).walk.edges := by
    rcases hc with h | h
    · rw [h]; exact (block_edges_mem hB).1
    · rw [h]; exact (block_edges_mem hB).2
  have hm2 : c ∈ (outWalk P D k).walk.edges := by
    rw [hceq]; exact (block_edges_mem hB').1
  have hk : k₀ = k := outWalk_unique hm1 hm2
  subst hk
  exact (block_unique outWalk_trail hB hB' hc (Or.inl hceq)).2.2.symm

set_option maxHeartbeats 1000000 in
/-- Lemma A (abstract form): the two runs of the pole. -/
theorem pole_cover
    (hcross : CrossOut X P) (hterm : TermInj X P) {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hT : ∀ z, IsTerminal X P z ↔ z = a ∨ z = b ∨ z = c ∨ z = d) :
    ∃ (x y z w : α) (R : X.Walk x y) (R₁ : X.Walk z w),
      x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w ∧
      (∀ q, IsTerminal X P q ↔ q = x ∨ q = y ∨ q = z ∨ q = w) ∧
      R.vertices.Nodup ∧ (∀ q ∈ R.vertices, q ∈ P) ∧ (∀ f ∈ R.edges, InsideEdge X P f) ∧
      R₁.vertices.Nodup ∧ (∀ q ∈ R₁.vertices, q ∈ P) ∧ (∀ f ∈ R₁.edges, InsideEdge X P f) ∧
      (∀ f ∈ R.edges, f ∉ R₁.edges) ∧
      (∀ k : Fin D.count, (∀ e ∈ (D.cycles k).walk.edges, InsideEdge X P e) →
        ∀ f ∈ R.edges ++ R₁.edges, f ∉ (D.cycles k).walk.edges) ∧
      (∀ f, InsideEdge X P f → (∃ k, f ∈ (D.cycles k).walk.edges) →
        f ∈ R.edges ∨ f ∈ R₁.edges ∨
          ∃ k, (∀ e ∈ (D.cycles k).walk.edges, InsideEdge X P e) ∧ f ∈ (D.cycles k).walk.edges) ∧
      (∀ (k : Fin D.count) (t' u' : α) (R' : X.Walk t' u') (c₁' c₂' : β),
        IsBlock X P (outWalk P D k).walk R' c₁' c₂' → R'.edges = R.edges ∨ R'.edges = R₁.edges) := by
  obtain ⟨x, y, z, w, hM1, hM2, hxy, hxz, hxw, hyz, hyw, hzw, hiff⟩ :=
    exists_pairing_of_four (IsTerminal X P) (Mate P D) (fun _ _ h => h.symm)
      (fun _ _ _ h1 h2 => Mate.unique hcross hterm h1 h2) (fun _ hx => Mate.exists hcross hx)
      (fun _ _ h => Mate.terminal h) (fun _ _ h => Mate.ne hterm h) hab hac had hbc hbd hcd hT
  obtain ⟨k₁, x₁, y₁, R, c₁, c₂, hB₁, hxy₁⟩ := hM1
  obtain ⟨k₂, z₁, w₁, R₁, d₁, d₂, hB₂, hzw₁⟩ := hM2
  obtain ⟨h1, h2, h3, h4, h5, h6, hiff'⟩ :=
    orient_distinct hxy₁ hzw₁ hxy hxz hxw hyz hyw hzw
  have hall : ∀ q, IsTerminal X P q ↔ (q = x₁ ∨ q = y₁ ∨ q = z₁ ∨ q = w₁) :=
    fun q => (hiff q).trans (hiff' q)
  -- the entry and exit links of the two blocks
  -- the first run `R` is a block of `k₁`, the second `R₁` a block of `k₂`
  have O7 : ∀ (k : Fin D.count) (t' u' : α) (R' : X.Walk t' u') (c₁' c₂' : β),
      IsBlock X P (outWalk P D k).walk R' c₁' c₂' → R'.edges = R.edges ∨ R'.edges = R₁.edges := by
    intro k t' u' R' c₁' c₂' hB'
    obtain ⟨a', h', hn'⟩ := hB'.entry_link
    have htP : t' ∈ P := hB'.vert t' (Graph.Walk.start_mem_vertices R')
    have hT' : IsTerminal X P t' := ⟨htP, c₁', ⟨a', h'.symm⟩, hn'⟩
    rcases (hall t').mp hT' with h | h | h | h
    · obtain ⟨a₁, h₁, hn₁⟩ := hB₁.entry_link
      left
      exact edges_eq_of_end hterm (c := c₁) (p := t') hB₁ hB' (Or.inl rfl)
        (by rw [h]; exact ⟨a₁, h₁.symm⟩) hn₁ htP ⟨a', h'.symm⟩ hn'
    · obtain ⟨w₁', h₂, hn₂⟩ := hB₁.exit_link
      left
      exact edges_eq_of_end hterm (c := c₂) (p := t') hB₁ hB' (Or.inr rfl)
        (by rw [h]; exact ⟨w₁', h₂⟩) hn₂ htP ⟨a', h'.symm⟩ hn'
    · obtain ⟨a₂, h₃, hn₃⟩ := hB₂.entry_link
      right
      exact edges_eq_of_end hterm (c := d₁) (p := t') hB₂ hB' (Or.inl rfl)
        (by rw [h]; exact ⟨a₂, h₃.symm⟩) hn₃ htP ⟨a', h'.symm⟩ hn'
    · obtain ⟨w₂', h₄, hn₄⟩ := hB₂.exit_link
      right
      exact edges_eq_of_end hterm (c := d₂) (p := t') hB₂ hB' (Or.inr rfl)
        (by rw [h]; exact ⟨w₂', h₄⟩) hn₄ htP ⟨a', h'.symm⟩ hn'
  -- the two runs are edge-disjoint
  have O4 : ∀ f ∈ R.edges, f ∉ R₁.edges := by
    intro f hf hf'
    have hkk : k₁ = k₂ := outWalk_unique (hB₁.run_mem hf) (hB₂.run_mem hf')
    subst hkk
    have hcc : c₁ = d₁ := entry_eq_of_shared_inner outWalk_trail hB₁ hB₂ hf hf'
    subst hcc
    obtain ⟨a₁, h₁, hn₁⟩ := hB₁.entry_link
    obtain ⟨a₂, h₂', -⟩ := hB₂.entry_link
    have htx : x₁ ∈ P := hB₁.vert x₁ (Graph.Walk.start_mem_vertices R)
    have htz : z₁ ∈ P := hB₂.vert z₁ (Graph.Walk.start_mem_vertices R₁)
    exact h2 (pole_end_unique hcross h₁ h₂' htx htz hn₁)
  -- pure cycles avoid both runs
  have O5 : ∀ k : Fin D.count, (∀ e ∈ (D.cycles k).walk.edges, InsideEdge X P e) →
      ∀ f ∈ R.edges ++ R₁.edges, f ∉ (D.cycles k).walk.edges := by
    intro k hpure f hf hfk
    rcases List.mem_append.mp hf with hf | hf
    · have hkk : k₁ = k := outWalk_unique (hB₁.run_mem hf) ((mem_outWalk_edges_iff f).mpr hfk)
      subst hkk
      obtain ⟨-, -, hn₁⟩ := hB₁.entry_link
      exact hn₁ (hpure c₁ ((mem_outWalk_edges_iff c₁).mp (block_edges_mem hB₁).1))
    · have hkk : k₂ = k := outWalk_unique (hB₂.run_mem hf) ((mem_outWalk_edges_iff f).mpr hfk)
      subst hkk
      obtain ⟨-, -, hn₂⟩ := hB₂.entry_link
      exact hn₂ (hpure d₁ ((mem_outWalk_edges_iff d₁).mp (block_edges_mem hB₂).1))
  -- every inside edge of a decomposition cycle lies in a run or in a pure cycle
  have O6 : ∀ f, InsideEdge X P f → (∃ k, f ∈ (D.cycles k).walk.edges) →
      f ∈ R.edges ∨ f ∈ R₁.edges ∨
        ∃ k, (∀ e ∈ (D.cycles k).walk.edges, InsideEdge X P e) ∧ f ∈ (D.cycles k).walk.edges := by
    intro f hfI hex
    obtain ⟨k, hk⟩ := hex
    by_cases hcr : ∃ e ∈ (D.cycles k).walk.edges, ¬ InsideEdge X P e
    · have hb := outWalk_base_out hcr
      have hfW : f ∈ (outWalk P D k).walk.edges := (mem_outWalk_edges_iff f).mpr hk
      obtain ⟨t, u, R', c₁', c₂', hB', hfR⟩ :=
        exists_block_of_inside hcross hb (outWalk P D k).walk hfW hfI
      rcases O7 k t u R' c₁' c₂' hB' with h | h
      · exact Or.inl (by rw [← h]; exact hfR)
      · exact Or.inr (Or.inl (by rw [← h]; exact hfR))
    · refine Or.inr (Or.inr ⟨k, fun e he => ?_, hk⟩)
      by_contra hn
      exact hcr ⟨e, he, hn⟩
  refine ⟨x₁, y₁, z₁, w₁, R, R₁, h1, h2, h3, h4, h5, h6, hall,
    block_vertices_nodup outWalk_tails_nodup hB₁, hB₁.vert, hB₁.inner,
    block_vertices_nodup outWalk_tails_nodup hB₂, hB₂.vert, hB₂.inner, O4, O5, O6, O7⟩

end Graph
