module

public import MECD.PoleOutWalk
public import MECD.PrereqE4h

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Blocks, terminal pairing and the pairing lemma (E4h, Lemma A layer)

* `TermInj X P`: a vertex of `P` has at most one non-inside incident edge.
* `PoleRuns.entry_ne_exit`, `PoleRuns.ends_unique`, `PoleRuns.entry_eq_of_shared_inner`: two blocks of
  one walk with nodup edges that share a cross occurrence (or an inside edge) have the same ends (or
  the same entry edge).
* `Mate X P D t v`: some block of a base-outside rotation of an ecd cycle has ends `t` and `v`.
  Its properties: symmetric, irreflexive, functional, every terminal has a mate, mates are terminals.
* `exists_pairing_of_four`: a symmetric functional relation on four terminals decomposes them into two
  mated pairs (general logic, no graph).
-/

namespace Graph

universe u v

variable {α : Type u} {β : Type v}

/-- A vertex of `P` has at most one non-inside incident edge. -/
def TermInj (X : Graph α β) (P : Set α) : Prop :=
  ∀ t ∈ P, ∀ c c' : β, X.Inc c t → X.Inc c' t → ¬ InsideEdge X P c → ¬ InsideEdge X P c' → c = c'

/-- A terminal: a vertex of `P` with a non-inside incident edge. -/
def IsTerminal (X : Graph α β) (P : Set α) (t : α) : Prop :=
  t ∈ P ∧ ∃ c : β, X.Inc c t ∧ ¬ InsideEdge X P c

namespace PoleRuns

variable {X : Graph α β} {P : Set α}

/-- The entry and exit edges of a block of a nodup walk are distinct. -/
theorem entry_ne_exit {b : α} {W : X.Walk b b} (hnd : W.edges.Nodup) {t u : α}
    {R : X.Walk t u} {c₁ c₂ : β} (hB : IsBlock X P W R c₁ c₂) : c₁ ≠ c₂ := by
  obtain ⟨a, w, h₁, h₂, p, q, hW, -, -, -, -, -, -⟩ := hB
  have e1 : W.edges = p.edges ++ c₁ :: (R.edges ++ c₂ :: q.edges) := by
    rw [hW, edges_of_block]
  rw [e1] at hnd
  intro h
  subst h
  exact (List.nodup_cons.mp (List.nodup_middle.mp hnd)).1 (by simp)

/-- The entry and exit edges of a block are edges of the walk. -/
theorem block_edges_mem {b : α} {W : X.Walk b b} {t u : α} {R : X.Walk t u} {c₁ c₂ : β}
    (hB : IsBlock X P W R c₁ c₂) : c₁ ∈ W.edges ∧ c₂ ∈ W.edges := by
  obtain ⟨a, w, h₁, h₂, p, q, hW, -, -, -, -, -, -⟩ := hB
  rw [hW, edges_of_block]
  simp

/-- Two blocks of one walk with nodup edges sharing a cross occurrence have the same ends. -/
theorem ends_unique {b : α} {W : X.Walk b b} (hcross : CrossOut X P) (hnd : W.edges.Nodup)
    {t u t' u' : α} {R : X.Walk t u} {R' : X.Walk t' u'} {c₁ c₂ c₁' c₂' c : β}
    (hB : IsBlock X P W R c₁ c₂) (hB' : IsBlock X P W R' c₁' c₂')
    (hc : c = c₁ ∨ c = c₂) (hc' : c = c₁' ∨ c = c₂') : t = t' ∧ u = u' := by
  obtain ⟨h1, h2, -⟩ := block_unique hnd hB hB' hc hc'
  obtain ⟨a, w, k₁, k₂, p, q, hW, ha, hw, hRV, hRE, hn₁, hn₂⟩ := hB
  obtain ⟨a', w', k₁', k₂', p', q', hW', ha', hw', hRV', hRE', hn₁', hn₂'⟩ := hB'
  have ht : t ∈ P := hRV t (Graph.Walk.start_mem_vertices R)
  have ht' : t' ∈ P := hRV' t' (Graph.Walk.start_mem_vertices R')
  have hu : u ∈ P := hRV u (Graph.Walk.finish_mem_vertices R)
  have hu' : u' ∈ P := hRV' u' (Graph.Walk.finish_mem_vertices R')
  constructor
  · rw [← h1] at k₁'
    exact pole_end_unique hcross k₁ k₁' ht ht' hn₁
  · rw [← h2] at k₂'
    exact pole_end_unique hcross k₂.symm k₂'.symm hu hu' hn₂

/-- Two blocks of one walk with nodup edges that share an inside edge have the same entry edge. -/
theorem entry_eq_of_shared_inner {b : α} {W : X.Walk b b} (hnd : W.edges.Nodup) {t u t' u' : α}
    {R : X.Walk t u} {R' : X.Walk t' u'} {c₁ c₂ c₁' c₂' : β}
    (hB : IsBlock X P W R c₁ c₂) (hB' : IsBlock X P W R' c₁' c₂') {f : β}
    (hf : f ∈ R.edges) (hf' : f ∈ R'.edges) : c₁ = c₁' := by
  obtain ⟨a, w, k₁, k₂, p, q, hW, -, -, -, hRE, hn₁, -⟩ := hB
  obtain ⟨a', w', k₁', k₂', p', q', hW', -, -, -, hRE', hn₁', -⟩ := hB'
  have e1 : W.edges = p.edges ++ c₁ :: (R.edges ++ c₂ :: q.edges) := by
    rw [hW, edges_of_block]
  have e2 : W.edges = p'.edges ++ c₁' :: (R'.edges ++ c₂' :: q'.edges) := by
    rw [hW', edges_of_block]
  obtain ⟨R₀, R₂, hR⟩ := List.append_of_mem hf
  obtain ⟨R₀', R₂', hR'⟩ := List.append_of_mem hf'
  have f1 : W.edges = (p.edges ++ c₁ :: R₀) ++ f :: (R₂ ++ c₂ :: q.edges) := by
    rw [e1, hR]; simp
  have f2 : W.edges = (p'.edges ++ c₁' :: R₀') ++ f :: (R₂' ++ c₂' :: q'.edges) := by
    rw [e2, hR']; simp
  have hn1 : ((p.edges ++ c₁ :: R₀) ++ f :: (R₂ ++ c₂ :: q.edges)).Nodup := by
    rw [← f1]; exact hnd
  have hn2 : ((p'.edges ++ c₁' :: R₀') ++ f :: (R₂' ++ c₂' :: q'.edges)).Nodup := by
    rw [← f2]; exact hnd
  obtain ⟨hl, -, -⟩ := edges_split_unique (χ := fun g => g = f)
    (p.edges ++ c₁ :: R₀) (p'.edges ++ c₁' :: R₀') (R₂ ++ c₂ :: q.edges)
    (R₂' ++ c₂' :: q'.edges) f f (f1.symm.trans f2)
    (fun g hg => ne_of_mem_prefix_of_nodup hn1 g hg) (fun g hg => ne_of_mem_prefix_of_nodup hn2 g hg)
    rfl rfl
  have hin : ∀ g ∈ R₀, ¬ ¬ InsideEdge X P g := by
    intro g hg
    have hgR : g ∈ R.edges := by rw [hR]; exact List.mem_append_left _ hg
    exact not_not.mpr (hRE g hgR)
  have hin' : ∀ g ∈ R₀', ¬ ¬ InsideEdge X P g := by
    intro g hg
    have hgR : g ∈ R'.edges := by rw [hR']; exact List.mem_append_left _ hg
    exact not_not.mpr (hRE' g hgR)
  exact (split_last_unique (χ := fun g => ¬ InsideEdge X P g) p.edges p'.edges R₀ R₀' c₁ c₁'
    hl (fun g hg => hin g hg) (fun g hg => hin' g hg) hn₁ hn₁').1



end PoleRuns

variable {X : Graph α β} {P : Set α}

/-- A block of a walk: the run has its vertices in `P` and inside edges, and the entry and exit edges
are non-inside. -/
theorem IsBlock.vert {b : α} {W : X.Walk b b} {t u : α} {R : X.Walk t u} {c₁ c₂ : β}
    (hB : IsBlock X P W R c₁ c₂) : ∀ z ∈ R.vertices, z ∈ P := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hRV, -, -, -⟩ := hB
  exact hRV

theorem IsBlock.inner {b : α} {W : X.Walk b b} {t u : α} {R : X.Walk t u} {c₁ c₂ : β}
    (hB : IsBlock X P W R c₁ c₂) : ∀ f ∈ R.edges, InsideEdge X P f := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hRE, -, -⟩ := hB
  exact hRE

theorem IsBlock.entry_link {b : α} {W : X.Walk b b} {t u : α} {R : X.Walk t u} {c₁ c₂ : β}
    (hB : IsBlock X P W R c₁ c₂) : ∃ a, X.IsLink c₁ a t ∧ ¬ InsideEdge X P c₁ := by
  obtain ⟨a, w, h₁, -, p, q, hW, -, -, -, -, hn₁, -⟩ := hB
  exact ⟨a, h₁, hn₁⟩

theorem IsBlock.exit_link {b : α} {W : X.Walk b b} {t u : α} {R : X.Walk t u} {c₁ c₂ : β}
    (hB : IsBlock X P W R c₁ c₂) : ∃ w, X.IsLink c₂ u w ∧ ¬ InsideEdge X P c₂ := by
  obtain ⟨a, w, -, h₂, p, q, hW, -, -, -, -, -, hn₂⟩ := hB
  exact ⟨w, h₂, hn₂⟩



/-- A block's run edges are edges of its walk. -/
theorem IsBlock.run_mem {b : α} {W : X.Walk b b} {t u : α} {R : X.Walk t u} {c₁ c₂ : β}
    (hB : IsBlock X P W R c₁ c₂) {f : β} (hf : f ∈ R.edges) : f ∈ W.edges := by
  obtain ⟨a, w, h₁, h₂, p, q, hW, -, -, -, -, -, -⟩ := hB
  rw [hW]
  simp [Graph.Walk.edges_append, Graph.Walk.edges, hf]

namespace PoleMate

open PoleRuns

variable {X : Graph α β} {P : Set α} {D : Graph.EvenCycleDecomposition X}

/-- `Mate P D t v`: some block of a base-outside rotation of a cycle of the decomposition has ends
`t` and `v` (in either order). -/
def Mate (P : Set α) (D : Graph.EvenCycleDecomposition X) (t v : α) : Prop :=
  ∃ (k : Fin D.count) (x y : α) (R : X.Walk x y) (c₁ c₂ : β),
    IsBlock X P (outWalk P D k).walk R c₁ c₂ ∧ ((x = t ∧ y = v) ∨ (x = v ∧ y = t))

theorem Mate.symm {t v : α} (h : Mate P D t v) : Mate P D v t := by
  obtain ⟨k, x, y, R, c₁, c₂, hB, hxy⟩ := h
  exact ⟨k, x, y, R, c₁, c₂, hB, hxy.symm⟩

theorem Mate.mem {t v : α} (h : Mate P D t v) : t ∈ P ∧ v ∈ P := by
  obtain ⟨k, x, y, R, c₁, c₂, hB, hxy⟩ := h
  have hx : x ∈ P := hB.vert x (Graph.Walk.start_mem_vertices R)
  have hy : y ∈ P := hB.vert y (Graph.Walk.finish_mem_vertices R)
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hx, hy⟩
  · exact ⟨hy, hx⟩

/-- The mated end of a block is a terminal: the block's cross edge at that end is non-inside. -/
theorem Mate.terminal {t v : α} (h : Mate P D t v) :
    IsTerminal X P v := by
  obtain ⟨k, x, y, R, c₁, c₂, hB, hxy⟩ := h
  have hv : v ∈ P := (Mate.mem ⟨k, x, y, R, c₁, c₂, hB, hxy⟩).2
  refine ⟨hv, ?_⟩
  rcases hxy with ⟨-, hyv⟩ | ⟨hxv, -⟩
  · obtain ⟨w, h₂, hn₂⟩ := hB.exit_link
    subst hyv
    exact ⟨c₂, ⟨w, h₂⟩, hn₂⟩
  · obtain ⟨a, h₁, hn₁⟩ := hB.entry_link
    subst hxv
    exact ⟨c₁, ⟨a, h₁.symm⟩, hn₁⟩

/-- A mated pair has distinct ends. -/
theorem Mate.ne (hterm : TermInj X P) {t v : α} (h : Mate P D t v) : t ≠ v := by
  obtain ⟨k, x, y, R, c₁, c₂, hB, hxy⟩ := h
  intro htv
  subst htv
  obtain ⟨hx1, hy1⟩ : x = t ∧ y = t := by rcases hxy with h | h <;> exact h
  obtain ⟨a, h₁, hn₁⟩ := hB.entry_link
  obtain ⟨w, h₂, hn₂⟩ := hB.exit_link
  have hi1 : X.Inc c₁ t := ⟨a, hx1 ▸ h₁.symm⟩
  have hi2 : X.Inc c₂ t := ⟨w, hy1 ▸ h₂⟩
  have htP : t ∈ P := hx1 ▸ hB.vert x (Graph.Walk.start_mem_vertices R)
  have hc : c₁ = c₂ := hterm t htP c₁ c₂ hi1 hi2 hn₁ hn₂
  exact entry_ne_exit outWalk_trail hB hc

/-- Every terminal has a mate: its cross edge lies in a cycle, and the block of that cycle through the
cross edge has another end. -/
theorem Mate.exists (hcross : CrossOut X P) {t : α} (ht : IsTerminal X P t) :
    ∃ v, Mate P D t v := by
  obtain ⟨htP, c, hinc, hci⟩ := ht
  obtain ⟨k, hk⟩ := (D.covers c).mp hinc.edge_mem
  have hcyc : ∃ e ∈ (D.cycles k).walk.edges, ¬ InsideEdge X P e := ⟨c, hk, hci⟩
  have hb : (outWalk P D k).base ∉ P := outWalk_base_out hcyc
  have hcW : c ∈ (outWalk P D k).walk.edges := (mem_outWalk_edges_iff c).mpr hk
  obtain ⟨a, ha⟩ := hinc
  obtain ⟨s, u, R, c₁, c₂, hB, hcase⟩ :=
    exists_block_of_cross hcross hb (outWalk P D k).walk hcW hci ha.symm htP
  rcases hcase with ⟨-, hs⟩ | ⟨-, hu⟩
  · exact ⟨u, k, s, u, R, c₁, c₂, hB, Or.inl ⟨hs, rfl⟩⟩
  · exact ⟨s, k, s, u, R, c₁, c₂, hB, Or.inr ⟨rfl, hu⟩⟩

/-- Mates are unique: two blocks through the same terminal have the same other end. -/
theorem Mate.unique (hcross : CrossOut X P) (hterm : TermInj X P) {t v v' : α}
    (h : Mate P D t v) (h' : Mate P D t v') : v = v' := by
  have htP : t ∈ P := (Mate.mem h).1
  obtain ⟨k, x, y, R, c₁, c₂, hB, hxy⟩ := h
  obtain ⟨k', x', y', R', c₁', c₂', hB', hxy'⟩ := h'
  -- the cross occurrence at `t` in each block
  have hcross_occ : ∃ c, (c = c₁ ∨ c = c₂) ∧ X.Inc c t ∧ ¬ InsideEdge X P c := by
    rcases hxy with ⟨h1, -⟩ | ⟨-, h2⟩
    · obtain ⟨a, h₁, hn₁⟩ := hB.entry_link
      exact ⟨c₁, Or.inl rfl, ⟨a, h1 ▸ h₁.symm⟩, hn₁⟩
    · obtain ⟨w, h₂, hn₂⟩ := hB.exit_link
      exact ⟨c₂, Or.inr rfl, ⟨w, h2 ▸ h₂⟩, hn₂⟩
  have hcross_occ' : ∃ c, (c = c₁' ∨ c = c₂') ∧ X.Inc c t ∧ ¬ InsideEdge X P c := by
    rcases hxy' with ⟨h1, -⟩ | ⟨-, h2⟩
    · obtain ⟨a, h₁, hn₁⟩ := hB'.entry_link
      exact ⟨c₁', Or.inl rfl, ⟨a, h1 ▸ h₁.symm⟩, hn₁⟩
    · obtain ⟨w, h₂, hn₂⟩ := hB'.exit_link
      exact ⟨c₂', Or.inr rfl, ⟨w, h2 ▸ h₂⟩, hn₂⟩
  obtain ⟨c, hc, hci, hcn⟩ := hcross_occ
  obtain ⟨c', hc', hci', hcn'⟩ := hcross_occ'
  have hcc : c = c' := hterm t htP c c' hci hci' hcn hcn'
  subst hcc
  have hkk : k = k' := by
    apply outWalk_unique (P := P) (D := D)
    · rcases hc with rfl | rfl
      · exact (block_edges_mem hB).1
      · exact (block_edges_mem hB).2
    · rcases hc' with rfl | rfl
      · exact (block_edges_mem hB').1
      · exact (block_edges_mem hB').2
  subst hkk
  obtain ⟨hxx, hyy⟩ := ends_unique hcross outWalk_trail hB hB' hc hc'
  rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hxy' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
    subst_vars <;> simp_all

end PoleMate

/-- Pairing of four terminals: a symmetric functional relation on the four terminals `a b c d` splits
them into two mated pairs. Pure logic. -/
theorem exists_pairing_of_four {γ : Type*} (Tm : γ → Prop) (M : γ → γ → Prop)
    (hsym : ∀ x y, M x y → M y x)
    (huniq : ∀ x y z, M x y → M x z → y = z)
    (hex : ∀ x, Tm x → ∃ y, M x y)
    (hTm : ∀ x y, M x y → Tm y)
    (hne : ∀ x y, M x y → x ≠ y)
    {a b c d : γ} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (hT : ∀ z, Tm z ↔ z = a ∨ z = b ∨ z = c ∨ z = d) :
    ∃ x y z w, M x y ∧ M z w ∧ x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w ∧
      ∀ q, Tm q ↔ q = x ∨ q = y ∨ q = z ∨ q = w := by
  have rest : ∀ (p e f : γ), M a p → (∀ q, Tm q ↔ q = a ∨ q = p ∨ q = e ∨ q = f) →
      p ≠ e → p ≠ f → e ≠ f → a ≠ e → a ≠ f → M e f := by
    intro p e f hM hT' hpe hpf hef hae haf
    obtain ⟨g, hMe⟩ := hex e ((hT' e).mpr (Or.inr (Or.inr (Or.inl rfl))))
    rcases (hT' g).mp (hTm e g hMe) with h | h | h | h
    · rw [h] at hMe
      exact absurd (huniq a p e hM (hsym _ _ hMe)) hpe
    · rw [h] at hMe
      exact absurd (huniq p a e (hsym _ _ hM) (hsym _ _ hMe)) hae
    · exact absurd h.symm (hne _ _ hMe)
    · rw [h] at hMe
      exact hMe
  obtain ⟨y0, hMy0⟩ := hex a ((hT a).mpr (Or.inl rfl))
  rcases (hT y0).mp (hTm _ _ hMy0) with h | h | h | h
  · exact absurd h.symm (hne _ _ hMy0)
  · rw [h] at hMy0
    exact ⟨a, b, c, d, hMy0, rest b c d hMy0 hT hbc hbd hcd hac had, hab, hac, had, hbc, hbd, hcd, hT⟩
  · rw [h] at hMy0
    refine ⟨a, c, b, d, hMy0, rest c b d hMy0 (fun q => by rw [hT q]; tauto) hbc.symm hcd hbd hab had,
      hac, hab, had, hbc.symm, hcd, hbd, fun q => by rw [hT q]; tauto⟩
  · rw [h] at hMy0
    refine ⟨a, d, b, c, hMy0, rest d b c hMy0 (fun q => by rw [hT q]; tauto) hbd.symm hcd.symm hbc
      hab hac, had, hab, hac, hbd.symm, hcd.symm, hbc, fun q => by rw [hT q]; tauto⟩

end Graph
