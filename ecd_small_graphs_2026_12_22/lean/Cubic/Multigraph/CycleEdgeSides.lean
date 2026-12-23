module

public import Cubic.Multigraph.Walk
public import Mathlib.Data.List.Chain
public import Mathlib.Algebra.Group.Nat.Even
import Cubic.Multigraph.ForestBoundary

@[expose] public section

/-!
# Proper two-colouring of the edges of an even elementary cycle

For an elementary cycle of even length, the edges of the cycle can be coloured by the
parity of their position in the cycle so that any two distinct cycle edges meeting a common
vertex receive different colours. This is the side-assignment used for even cycle
decompositions.
-/

namespace Graph

variable {α β : Type*} {G : Graph α β}

/-- The first vertex of a walk, read from the vertex list. -/
private theorem vertices_getElem?_zero {x y : α} (p : G.Walk x y) :
    p.vertices[0]? = some x := by
  cases p <;> simp [Walk.vertices]

/-- The last vertex of a walk, read from the vertex list at index equal to its length. -/
private theorem vertices_getElem?_length {x y : α} (p : G.Walk x y) :
    p.vertices[p.length]? = some y := by
  induction p with
  | nil z => simp [Walk.vertices, Walk.length]
  | cons e h p ih => simp [Walk.vertices, Walk.length, ih]

/-- Below the length of a walk, the tail list and the vertex list agree index by index. -/
private theorem tails_getElem?_eq_vertices {x y : α} (p : G.Walk x y) :
    ∀ k, k < p.length → p.tails[k]? = p.vertices[k]? := by
  induction p with
  | nil z => intro k hk; simp [Walk.length] at hk
  | cons e h p ih =>
      intro k hk
      cases k with
      | zero => simp [Walk.tails, Walk.vertices]
      | succ k =>
          have hk' : k < p.length := by
            simp only [Walk.length] at hk
            omega
          simp only [Walk.tails, Walk.vertices, List.getElem?_cons_succ]
          exact ih k hk'

/-- The edge at index `i` of a walk is an edge joining the vertices at indices `i` and `i + 1`
of the vertex list. -/
private theorem link_of_edges_getElem? {x y : α} (p : G.Walk x y) :
    ∀ (i : ℕ) (e : β), p.edges[i]? = some e →
      ∃ a b, p.vertices[i]? = some a ∧ p.vertices[i + 1]? = some b ∧ G.IsLink e a b := by
  induction p with
  | nil z => intro i e h; simp [Walk.edges] at h
  | @cons a m z f h p ih =>
      intro i e hi
      cases i with
      | zero =>
          simp only [Walk.edges, List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          refine ⟨a, m, by simp [Walk.vertices], ?_, h⟩
          simp [Walk.vertices, vertices_getElem?_zero p]
      | succ i =>
          simp only [Walk.edges, List.getElem?_cons_succ] at hi
          obtain ⟨a', b', ha, hb, hl⟩ := ih i e hi
          refine ⟨a', b', ?_, ?_, hl⟩
          · simpa [Walk.vertices] using ha
          · simpa [Walk.vertices] using hb

/-- Combinatorial core: if a vertex `v` is one of the two endpoints of the edges at indices
`i ≠ j` of a closed walk of even length whose vertex list is injective on the first `n` indices
(with the closing vertex equal to the base), then the indices have different parity. -/
private theorem parity_of_shared_endpoint (n i j : ℕ) (W : ℕ → Option α) (v : α)
    (hn : n % 2 = 0) (hi : i < n) (hj : j < n) (hij : i ≠ j)
    (hW : ∀ k l, k < n → l < n → W k = W l → k = l)
    (hWn : W n = W 0)
    (h1 : some v = W i ∨ some v = W (i + 1))
    (h2 : some v = W j ∨ some v = W (j + 1)) :
    i % 2 ≠ j % 2 := by
  have hW' : ∀ k l, k ≤ n → l ≤ n → W k = W l →
      k = l ∨ (k = 0 ∧ l = n) ∨ (k = n ∧ l = 0) := by
    intro k l hk hl h
    rcases Nat.lt_or_eq_of_le hk with hk' | hk' <;>
      rcases Nat.lt_or_eq_of_le hl with hl' | hl'
    · exact Or.inl (hW k l hk' hl' h)
    · subst hl'
      have h0 : W k = W 0 := h.trans hWn
      have := hW k 0 hk' (by omega) h0
      omega
    · subst hk'
      have h0 : W 0 = W l := hWn.symm.trans h
      have := hW 0 l (by omega) hl' h0
      omega
    · subst hk'
      subst hl'
      exact Or.inl rfl
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · have := hW' i j (by omega) (by omega) (h1.symm.trans h2)
    omega
  · have := hW' i (j + 1) (by omega) (by omega) (h1.symm.trans h2)
    omega
  · have := hW' (i + 1) j (by omega) (by omega) (h1.symm.trans h2)
    omega
  · have := hW' (i + 1) (j + 1) (by omega) (by omega) (h1.symm.trans h2)
    omega

/-- In an elementary cycle of even length, the edges of the cycle can be two-coloured so that
any two distinct cycle edges sharing a vertex receive different colours. The colour of an edge
is the parity of its position in the edge list of the cycle. -/
theorem Walk.Cycle.exists_proper_side (C : Graph.Walk.Cycle (G := G))
    (heven : Even C.walk.length) :
    ∃ s : β → Bool, ∀ v e f, e ∈ C.walk.edges → f ∈ C.walk.edges → G.Inc e v → G.Inc f v →
      e ≠ f → s e ≠ s f := by
  classical
  refine ⟨fun e => decide (C.walk.edges.idxOf e % 2 = 1), ?_⟩
  show ∀ v e f, e ∈ C.walk.edges → f ∈ C.walk.edges → G.Inc e v → G.Inc f v →
      e ≠ f → decide (C.walk.edges.idxOf e % 2 = 1) ≠ decide (C.walk.edges.idxOf f % 2 = 1)
  intro v e f he hf hve hvf hef
  have hnd : C.walk.edges.Nodup := C.trail
  have htn : C.walk.tails.Nodup := C.simple
  have hev : C.walk.length % 2 = 0 := Nat.even_iff.mp heven
  have hpos : 0 < C.walk.length := C.nonempty
  have hlenE : C.walk.length = C.walk.edges.length := Walk.length_eq_edges_length C.walk
  -- Index of an edge of the list is its position, because the list has no repeats.
  have hidx : ∀ k (x : β), k < C.walk.edges.length → C.walk.edges[k]? = some x →
      C.walk.edges.idxOf x = k := by
    intro k x hk hkx
    have hm : x ∈ C.walk.edges := List.mem_iff_getElem?.mpr ⟨k, hkx⟩
    have h1 := List.idxOf_lt_length_of_mem hm
    have h2 : C.walk.edges[C.walk.edges.idxOf x]? = some x := by
      rw [List.getElem?_eq_getElem h1, List.getElem_idxOf h1]
    exact (List.Nodup.getElem?_inj h1 hnd).mp (h2.trans hkx.symm)
  -- Vertex list is injective on the first `length` indices.
  have hW : ∀ k l, k < C.walk.length → l < C.walk.length →
      C.walk.vertices[k]? = C.walk.vertices[l]? → k = l := by
    intro k l hk hl h
    rw [← tails_getElem?_eq_vertices C.walk k hk,
      ← tails_getElem?_eq_vertices C.walk l hl] at h
    have hk2 : k < C.walk.tails.length := by rw [tails_length]; exact hk
    exact (List.Nodup.getElem?_inj hk2 htn).mp h
  have hWn : C.walk.vertices[C.walk.length]? = C.walk.vertices[0]? := by
    rw [vertices_getElem?_length, vertices_getElem?_zero]
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hf
  have hiE : i < C.walk.edges.length := (List.getElem?_eq_some_iff.mp hi).1
  have hjE : j < C.walk.edges.length := (List.getElem?_eq_some_iff.mp hj).1
  have hilt : i < C.walk.length := by rw [hlenE]; exact hiE
  have hjlt : j < C.walk.length := by rw [hlenE]; exact hjE
  have hsi : C.walk.edges.idxOf e = i := hidx i e hiE hi
  have hsj : C.walk.edges.idxOf f = j := hidx j f hjE hj
  have hij : i ≠ j := by
    rintro rfl
    have := hi.symm.trans hj
    exact hef (Option.some.inj this)
  obtain ⟨a, b, ha, hb, hlink⟩ := link_of_edges_getElem? C.walk i e hi
  obtain ⟨c, d, hc, hd, hlink'⟩ := link_of_edges_getElem? C.walk j f hj
  have hve' : v = a ∨ v = b := hve.eq_or_eq_of_isLink hlink
  have hvf' : v = c ∨ v = d := hvf.eq_or_eq_of_isLink hlink'
  have h1 : some v = C.walk.vertices[i]? ∨ some v = C.walk.vertices[i + 1]? := by
    rcases hve' with h | h
    · exact Or.inl (by rw [h, ha])
    · exact Or.inr (by rw [h, hb])
  have h2 : some v = C.walk.vertices[j]? ∨ some v = C.walk.vertices[j + 1]? := by
    rcases hvf' with h | h
    · exact Or.inl (by rw [h, hc])
    · exact Or.inr (by rw [h, hd])
  have hpar : i % 2 ≠ j % 2 :=
    parity_of_shared_endpoint C.walk.length i j (fun k => C.walk.vertices[k]?) v hev
      hilt hjlt hij hW hWn h1 h2
  rw [hsi, hsj]
  intro hs
  rw [decide_eq_decide] at hs
  omega

end Graph
