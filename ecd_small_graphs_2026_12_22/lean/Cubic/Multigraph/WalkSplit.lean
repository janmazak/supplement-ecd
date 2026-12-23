module
public import Cubic.Multigraph.Walk
@[expose] public section

/-!
# Splitting walks along a vertex set

* `Graph.Walk.exists_split_at_vertex`: a walk through a vertex factors through it.
* `Graph.Walk.exists_first_exit`: a walk that starts in `S` and ends outside `S` leaves `S` along
  a first edge, and everything before that edge stays in `S`.
* `Graph.Walk.exists_first_entry`: a walk that starts outside `S` and visits `S` enters `S` along
  a first edge, and everything before that edge stays outside `S`.
* `Graph.Walk.exists_run_of_closed`: a closed walk based outside `S` that visits `S` factors as
  an outside prefix, a maximal run inside `S` whose two boundary edges lead outside `S`, and an
  outside suffix.
-/

namespace Graph

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

namespace Walk

/-- A walk through a vertex factors into a walk to that vertex and a walk from it. -/
theorem exists_split_at_vertex {x y : α} (p : G.Walk x y) (v : α) (hv : v ∈ p.vertices) :
    ∃ (s : G.Walk x v) (t : G.Walk v y), p = s.append t := by
  revert hv
  induction p with
  | nil z =>
      intro hv
      have hz : v = z := by simpa [vertices] using hv
      subst hz
      exact ⟨.nil _, .nil _, rfl⟩
  | @cons a b c e h p ih =>
      intro hv
      simp only [vertices, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact ⟨.nil _, .cons e h p, rfl⟩
      · obtain ⟨s, t, rfl⟩ := ih hv
        exact ⟨.cons e h s, t, rfl⟩

/-- A walk that starts in `S` and ends outside `S` first leaves `S` along an edge `e` from a
vertex `m` of `S` to a vertex `w` outside `S`. The part before `e` stays inside `S`. -/
theorem exists_first_exit {S : Set α} {x y : α} (p : G.Walk x y) :
    x ∈ S → y ∉ S → ∃ (m w : α) (e : β) (h : G.IsLink e m w)
      (q : G.Walk x m) (r : G.Walk w y),
      p = q.append (.cons e h r) ∧ (∀ z ∈ q.vertices, z ∈ S) ∧ w ∉ S := by
  induction p with
  | nil z =>
      intro hx hy
      exact absurd hx hy
  | @cons a b c e h p ih =>
      intro ha hc
      by_cases hb : b ∈ S
      · obtain ⟨m, w, e', h', q, r, hp, hq, hw⟩ := ih hb hc
        refine ⟨m, w, e', h', .cons e h q, r, ?_, ?_, hw⟩
        · subst hp
          rfl
        · intro z hz
          simp only [vertices, List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact ha
          · exact hq z hz
      · refine ⟨a, b, e, h, .nil _, p, rfl, ?_, hb⟩
        intro z hz
        have hza : z = a := by simpa [vertices] using hz
        subst hza
        exact ha

/-- A walk that starts outside `S` and visits `S` first enters `S` along an edge `e` from a
vertex `w` outside `S` to a vertex `a` of `S`. The part before `e` stays outside `S`. -/
theorem exists_first_entry {S : Set α} {x y : α} (p : G.Walk x y) :
    x ∉ S → (∃ z, z ∈ p.vertices ∧ z ∈ S) →
      ∃ (w a : α) (e : β) (h : G.IsLink e w a)
        (s : G.Walk x w) (r : G.Walk a y),
        p = s.append (.cons e h r) ∧ (∀ z ∈ s.vertices, z ∉ S) ∧ a ∈ S := by
  induction p with
  | nil z =>
      intro hx hz
      obtain ⟨w, hw, hwS⟩ := hz
      have hwz : w = z := by simpa [vertices] using hw
      subst hwz
      exact absurd hwS hx
  | @cons a b c e h p ih =>
      intro hx hz
      by_cases hb : b ∈ S
      · refine ⟨a, b, e, h, .nil _, p, rfl, ?_, hb⟩
        intro z hz
        have hza : z = a := by simpa [vertices] using hz
        subst hza
        exact hx
      · have hzp : ∃ z, z ∈ p.vertices ∧ z ∈ S := by
          obtain ⟨z, hz, hzS⟩ := hz
          simp only [vertices, List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact absurd hzS hx
          · exact ⟨z, hz, hzS⟩
        obtain ⟨w', a', e', h', s', r', hp, hs, ha'⟩ := ih hb hzp
        refine ⟨w', a', e', h', .cons e h s', r', ?_, ?_, ha'⟩
        · subst hp
          rfl
        · intro z hz'
          simp only [vertices, List.mem_cons] at hz'
          rcases hz' with rfl | hz'
          · exact hx
          · exact hs z hz'

/-- A closed walk based outside `S` that visits `S` decomposes as an outside prefix `s`, followed
by a single edge `e₁` into `S`, a walk `q` inside `S`, an edge `e₂` out of `S` to a vertex `w₂`
outside `S`, and an outside suffix `t` back to the base. The run `q` is therefore a maximal
subwalk inside `S` whose two boundary edges have outside endpoints. -/
theorem exists_run_of_closed {S : Set α} {c : α} (p : G.Walk c c) (hc : c ∉ S)
    (hS : ∃ z, z ∈ p.vertices ∧ z ∈ S) :
    ∃ (w₁ a m w₂ : α) (e₁ e₂ : β) (h₁ : G.IsLink e₁ w₁ a) (h₂ : G.IsLink e₂ m w₂)
      (s : G.Walk c w₁) (q : G.Walk a m) (t : G.Walk w₂ c),
      p = s.append (.cons e₁ h₁ (q.append (.cons e₂ h₂ t))) ∧
      (∀ z ∈ s.vertices, z ∉ S) ∧ (∀ z ∈ q.vertices, z ∈ S) ∧ w₂ ∉ S := by
  obtain ⟨w₁, a, e₁, h₁, s, r, hp, hs, ha⟩ := exists_first_entry p hc hS
  obtain ⟨m, w₂, e₂, h₂, q, t, hr, hq, hw⟩ := exists_first_exit r ha hc
  subst hr
  subst hp
  exact ⟨w₁, a, m, w₂, e₁, e₂, h₁, h₂, s, q, t, rfl, hs, hq, hw⟩

end Walk

end Graph
