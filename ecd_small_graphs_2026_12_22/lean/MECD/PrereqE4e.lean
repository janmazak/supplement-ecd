module

public import Cubic.Multigraph.Transport
public import Cubic.Multigraph.Walk
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Algebra.Ring.Parity

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# General walk facts for pole substitution (E4e)

Graph-level facts with no paper content, written to be movable into `Cubic/Multigraph/`:

* `Graph.Walk.exists_pullback`: a walk of `H` lying inside the image of an embedding `G → H`
  is the image of a walk of `G`, with the same edge sequence and the same tails (so trail,
  elementary-cycle and path properties transfer).
* `AltOdd χ L`: a list of edge identities is an alternation of non-empty odd runs of
  non-`χ` edges, each followed by one `χ` edge. Such a list has even length.
* `RunsOdd χ L`: the run hypothesis in the form that a decomposition argument proves; it implies
  `AltOdd χ L` when `L` ends with a `χ` edge (`altOdd_of_runsOdd`).
-/

namespace Graph

universe u v u' v'

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}

namespace Walk

variable {G : Graph α β} {H : Graph α' β'}

/-- Pull a walk of `H` back along an embedding `f : G → H` when all of its vertices and edges
lie in the image of `f`. The pulled-back walk has the same edge sequence (pushed forward along
`f.edgeMap`) and the same tails (pushed forward along `f.vertexMap`). -/
theorem exists_pullback (f : Graph.Embedding G H) {x y : α'} (p : H.Walk x y) :
    x ∈ Set.range f.vertexMap → (∀ z ∈ p.vertices, z ∈ Set.range f.vertexMap) →
    (∀ e ∈ p.edges, e ∈ Set.range f.edgeMap) →
    ∃ (x' y' : α) (q : G.Walk x' y'), f.vertexMap x' = x ∧ f.vertexMap y' = y ∧
      q.edges.map f.edgeMap = p.edges ∧ q.tails.map f.vertexMap = p.tails := by
  induction p with
  | nil x0 =>
      intro hx _ _
      obtain ⟨x', rfl⟩ := hx
      exact ⟨x', x', .nil x', rfl, rfl, by simp [Graph.Walk.edges], by simp [Graph.Walk.tails]⟩
  | @cons a b c e h p ih =>
      intro hx hv he
      obtain ⟨e0, rfl⟩ := he e (by simp [Graph.Walk.edges])
      have hb : b ∈ Set.range f.vertexMap := hv b (by simp [Graph.Walk.vertices])
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨y', z', q, hy', hz', hedges, htails⟩ :=
        ih hb
          (fun w hw => hv w (by simp only [Graph.Walk.vertices, List.mem_cons]; exact Or.inr hw))
          (fun g hg => he g (by simp only [Graph.Walk.edges, List.mem_cons]; exact Or.inr hg))
      have hlink : G.IsLink e0 x' y' := by
        rw [f.isLink_iff e0 x' y', hy']
        exact h
      refine ⟨x', z', .cons e0 hlink q, rfl, hz', ?_, ?_⟩
      · simp only [Graph.Walk.edges, List.map_cons]
        rw [hedges]
      · simp only [Graph.Walk.tails, List.map_cons]
        rw [htails]

end Walk

/-! ### Alternating odd runs -/

section Alternation

variable {β : Type*}

/-- `AltOdd χ L`: `L` is a concatenation of blocks `r ++ c :: _` where each `r` is a non-empty
odd-length list of non-`χ` edges and `c` is a `χ` edge; the list may end after a `χ` edge. -/
inductive AltOdd (χ : β → Prop) : List β → Prop
  | nil : AltOdd χ []
  | block (r : List β) (c : β) (L : List β) :
      r ≠ [] → Odd r.length → (∀ f ∈ r, ¬ χ f) → χ c → AltOdd χ L → AltOdd χ (r ++ c :: L)

/-- An alternating odd-run list has even length: each block contributes an odd run plus one
`χ` edge, which is even. -/
theorem AltOdd.even_length {χ : β → Prop} : ∀ {L : List β}, AltOdd χ L → Even L.length
  | _, .nil => ⟨0, rfl⟩
  | _, .block r c L _ hr _ _ hL => by
      have ih := hL.even_length
      rw [List.length_append, List.length_cons]
      obtain ⟨k, hk⟩ := hr
      obtain ⟨m, hm⟩ := ih
      exact ⟨k + m + 1, by omega⟩

/-- `EndsCross χ L`: `L` is non-empty and its last element satisfies `χ`. -/
def EndsCross (χ : β → Prop) (L : List β) : Prop :=
  ∃ a, L.getLast? = some a ∧ χ a

/-- The run hypothesis: every block `r` of `L`, preceded by the empty list or by a list ending in a
`χ` edge, and followed by a `χ` edge `c`, is a non-empty odd run of non-`χ` edges. The prefix is
the part of `L` before the block, so the block is maximal. -/
def RunsOdd (χ : β → Prop) (L : List β) : Prop :=
  ∀ (A r : List β) (c : β) (L' : List β), L = A ++ (r ++ c :: L') →
    (A = [] ∨ EndsCross χ A) → (∀ f ∈ r, ¬ χ f) → χ c → r ≠ [] ∧ Odd r.length

/-- Splitting a list at its first `χ` element. -/
theorem exists_first_cross {χ : β → Prop} :
    ∀ {L : List β}, (∃ f ∈ L, χ f) →
      ∃ (r : List β) (c : β) (L' : List β), L = r ++ c :: L' ∧ (∀ f ∈ r, ¬ χ f) ∧ χ c
  | [], h => by
      obtain ⟨f, hf, _⟩ := h
      simp at hf
  | g :: L, h => by
      by_cases hg : χ g
      · exact ⟨[], g, L, by simp, by simp, hg⟩
      · have hL : ∃ f ∈ L, χ f := by
          obtain ⟨f, hf, hχ⟩ := h
          rcases List.mem_cons.mp hf with rfl | hf
          · exact absurd hχ hg
          · exact ⟨f, hf, hχ⟩
        obtain ⟨r, c, L', hL', hr, hc⟩ := exists_first_cross hL
        refine ⟨g :: r, c, L', by simp [hL'], ?_, hc⟩
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact hg
        · exact hr f hf

theorem getLast?_cons_of_ne {c : β} {A : List β} (hA : A ≠ []) :
    (c :: A).getLast? = A.getLast? := by
  cases A with
  | nil => exact absurd rfl hA
  | cons a A => simp [List.getLast?_cons_cons]

theorem endsCross_block {χ : β → Prop} {r A : List β} {c : β} (hc : χ c)
    (hA : A = [] ∨ EndsCross χ A) : EndsCross χ (r ++ c :: A) := by
  rcases hA with rfl | ⟨a, ha, hχ⟩
  · exact ⟨c, by simp, hc⟩
  · have hne : A ≠ [] := by
      intro h
      subst h
      simp at ha
    refine ⟨a, ?_, hχ⟩
    rw [List.getLast?_append_of_ne_nil r (List.cons_ne_nil c A), getLast?_cons_of_ne hne, ha]

theorem endsCross_of_tail {χ : β → Prop} {r L' : List β} {c : β}
    (hL : EndsCross χ (r ++ c :: L')) (hL' : L' ≠ []) : EndsCross χ L' := by
  obtain ⟨a, ha, hχ⟩ := hL
  rw [List.getLast?_append_of_ne_nil r (List.cons_ne_nil c L'), getLast?_cons_of_ne hL'] at ha
  exact ⟨a, ha, hχ⟩

theorem runsOdd_tail {χ : β → Prop} {r L' : List β} {c : β} (hc : χ c)
    (h : RunsOdd χ (r ++ c :: L')) : RunsOdd χ L' := by
  intro A r' c' L'' hdec hA hr' hc'
  refine h (r ++ c :: A) r' c' L'' ?_ (Or.inr (endsCross_block hc hA)) hr' hc'
  rw [hdec]
  simp

/-- A run-hypothesis list that is empty or ends with a `χ` edge is an alternating odd-run list. -/
theorem altOdd_of_runsOdd {χ : β → Prop} :
    ∀ (n : ℕ) (L : List β), L.length ≤ n → (L = [] ∨ EndsCross χ L) → RunsOdd χ L →
      AltOdd χ L
  | 0, L, hn, _, _ => by
      have hL : L = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hL
      exact AltOdd.nil
  | n + 1, L, hn, hend, hruns => by
      by_cases hL : L = []
      · subst hL
        exact AltOdd.nil
      have hex : ∃ f ∈ L, χ f := by
        rcases hend with h | ⟨a, ha, hχ⟩
        · exact absurd h hL
        · obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp ha
          exact ⟨a, by simp, hχ⟩
      obtain ⟨r, c, L', hsplit, hr, hc⟩ := exists_first_cross hex
      have hruns' : RunsOdd χ L := hruns
      rw [hsplit] at hruns'
      obtain ⟨hne, hodd⟩ := hruns' [] r c L' (by simp) (Or.inl rfl) hr hc
      have hlen : L'.length ≤ n := by
        have := congrArg List.length hsplit
        simp only [List.length_append, List.length_cons] at this
        omega
      have hend' : L' = [] ∨ EndsCross χ L' := by
        by_cases hL' : L' = []
        · exact Or.inl hL'
        · right
          have hend2 : EndsCross χ (r ++ c :: L') := by
            rw [← hsplit]
            rcases hend with h | hE
            · exact absurd h hL
            · exact hE
          exact endsCross_of_tail hend2 hL'
      have hruns2 : RunsOdd χ (r ++ c :: L') := by rw [← hsplit]; exact hruns
      have hrest := altOdd_of_runsOdd n L' hlen hend' (runsOdd_tail hc hruns2)
      rw [hsplit]
      exact AltOdd.block r c L' hne hodd hr hc hrest

end Alternation

end Graph
