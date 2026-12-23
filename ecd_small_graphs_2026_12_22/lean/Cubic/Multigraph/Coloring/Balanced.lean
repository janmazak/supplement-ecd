module

public import Cubic.Multigraph.Cycles.Euler
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Balanced two-colorings of Euler circuits

Along an Euler circuit the edge colors alternate, and this gives an edge two-coloring in which
every vertex sees equally many edges of each color (`Graph.exists_balanced_coloring`). The coloring
is the alternating coloring of an Euler circuit of a finite connected loopless multigraph with even
degrees and an even number of edges. Parallel edges and digons are allowed.

Caution: the coloring is a two-coloring of the edges, not a decomposition of the edges into even
cycles.
-/

namespace Graph

open scoped Classical

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- The sign of a bit: `true` is `+1` and `false` is `-1`. -/
def bitSign (b : Bool) : ℤ := if b then 1 else -1

/-- Negating a bit negates its sign. -/
theorem bitSign_not (b : Bool) : bitSign (!b) = -bitSign b := by
  cases b <;> simp [bitSign]

/-- The sign of a bit is twice the indicator of `true`, minus one. -/
theorem bitSign_eq_two_mul (b : Bool) :
    bitSign b = 2 * (if b = true then 1 else 0) - 1 := by
  cases b <;> simp [bitSign]

/-- The signed count of the edges of a walk that meet `v`, with the bit `c e` of each edge `e`. -/
noncomputable def altSum (c : β → Bool) (v : α) : {x y : α} → G.Walk x y → ℤ
  | _, _, .nil _ => 0
  | _, _, .cons e _ p => (if G.Inc e v then bitSign (c e) else 0) + altSum c v p

/-- The bits along a walk alternate, the first edge carrying `b`. -/
def Alternating (c : β → Bool) : {x y : α} → G.Walk x y → Bool → Prop
  | _, _, .nil _, _ => True
  | _, _, .cons e _ p, b => c e = b ∧ Alternating c p (!b)

/-- The empty walk alternates for every first bit. -/
theorem alternating_nil (c : β → Bool) (x : α) (b : Bool) :
    Alternating c (Walk.nil (G := G) x) b = True := rfl

/-- A walk alternates from `b` exactly when its first edge has bit `b` and the rest alternates from `!b`. -/
theorem alternating_cons (c : β → Bool) {x y z : α} (e : β) (h : G.IsLink e x y)
    (p : G.Walk y z) (b : Bool) :
    Alternating c (Walk.cons e h p) b ↔ c e = b ∧ Alternating c p (!b) := Iff.rfl

/-- The signed count of the empty walk is zero. -/
theorem altSum_nil (c : β → Bool) (v : α) (x : α) :
    altSum c v (Walk.nil (G := G) x) = 0 := rfl

/-- The signed count of a walk splits off its first edge. -/
theorem altSum_cons (c : β → Bool) (v : α) {x y z : α} (e : β) (h : G.IsLink e x y)
    (p : G.Walk y z) :
    altSum c v (Walk.cons e h p) = (if G.Inc e v then bitSign (c e) else 0) + altSum c v p :=
  rfl

/-- Alternation depends only on the bits of the edges traversed. -/
theorem alternating_congr {c c' : β → Bool} :
    ∀ {x y : α} (p : G.Walk x y) (b : Bool), (∀ e ∈ p.edges, c e = c' e) →
      (Alternating c p b ↔ Alternating c' p b)
  | _, _, .nil _, _, _ => Iff.rfl
  | _, _, .cons e h p, b, hc => by
    have he : c e = c' e := hc e (by simp [Walk.edges])
    have ih := alternating_congr p (!b) (fun f hf => hc f (by simp [Walk.edges, hf]))
    rw [alternating_cons, alternating_cons, he]
    exact and_congr Iff.rfl ih

/-- A trail carries bits that alternate along its edges, with any prescribed first bit. -/
theorem exists_alternating : ∀ {x y : α} (p : G.Walk x y), p.edges.Nodup → ∀ b : Bool,
    ∃ c : β → Bool, Alternating c p b
  | _, _, .nil _, _, b => ⟨fun _ => b, trivial⟩
  | _, _, .cons e h q, hp, b => by
    rw [Walk.edges, List.nodup_cons] at hp
    obtain ⟨c', hc'⟩ := exists_alternating q hp.2 (!b)
    refine ⟨fun f => if f = e then b else c' f, ?_⟩
    rw [alternating_cons]
    refine ⟨by simp, ?_⟩
    refine (alternating_congr q (!b) ?_).2 hc'
    intro f hf
    have hfe : f ≠ e := fun h' => hp.1 (h' ▸ hf)
    simp [hfe]

/-- Telescoping: the signed count of an alternating walk at `v` is `±([v = x] - (-1)^len [v = y])`. -/
theorem altSum_eq_of_alternating [G.Loopless] {c : β → Bool} (v : α) {x y : α}
    (p : G.Walk x y) : ∀ {b : Bool}, Alternating c p b →
      altSum c v p = bitSign b *
        ((if v = x then 1 else 0) - (-1 : ℤ) ^ p.length * (if v = y then 1 else 0)) := by
  induction p with
  | nil x' =>
    intro b _
    simp [altSum_nil, Walk.length]
  | @cons x' y' z' e h q ih =>
    intro b hc
    rw [alternating_cons] at hc
    have hne : x' ≠ y' := h.ne
    have hinc : G.Inc e v ↔ v = x' ∨ v = y' := by
      constructor
      · rintro ⟨w, hw⟩
        exact G.eq_or_eq_of_isLink_of_isLink hw h
      · rintro (rfl | rfl)
        · exact ⟨y', h⟩
        · exact ⟨x', h.symm⟩
    have key : (if G.Inc e v then bitSign (c e) else 0) =
        bitSign (c e) * ((if v = x' then 1 else 0) + (if v = y' then 1 else 0)) := by
      by_cases hvx : v = x'
      · have hvy : v ≠ y' := fun hvy => hne (hvx.symm.trans hvy)
        rw [ite_eq_left (hinc.2 (Or.inl hvx)), ite_eq_left hvx, ite_eq_right hvy]
        simp
      · by_cases hvy : v = y'
        · rw [ite_eq_left (hinc.2 (Or.inr hvy)), ite_eq_right hvx, ite_eq_left hvy]
          simp
        · rw [ite_eq_right (fun hI => (hinc.1 hI).elim hvx hvy), ite_eq_right hvx, ite_eq_right hvy]
          simp
    have hl : (Walk.cons e h q).length = q.length + 1 := rfl
    rw [altSum_cons, key, ih hc.2, hc.1, bitSign_not, hl, pow_succ]
    ring

/-- The signed count as a sum over the edge list. -/
theorem altSum_eq_sum (c : β → Bool) (v : α) : ∀ {x y : α} (p : G.Walk x y),
    altSum c v p = (p.edges.map (fun e => if G.Inc e v then bitSign (c e) else 0)).sum
  | _, _, .nil _ => by simp [altSum_nil, Walk.edges]
  | _, _, .cons e h p => by
    rw [altSum_cons, Walk.edges, List.map_cons, List.sum_cons, altSum_eq_sum c v p]

/-- **Balanced Euler coloring.** A finite connected loopless multigraph with all degrees even and
an even number of edges has an edge 2-coloring in which every vertex sees equally many edges of
color `true` and of color `false`. -/
theorem exists_balanced_coloring [G.Loopless] (hE : E(G).Finite) (hconn : G.Connected)
    (heven : ∀ x ∈ V(G), Even (G.degree x)) (hevenCard : Even hE.toFinset.card) :
    ∃ c : β → Bool, ∀ v : α,
      ((hE.toFinset.filter (fun e => G.Inc e v)).filter (fun e => c e = true)).card =
      ((hE.toFinset.filter (fun e => G.Inc e v)).filter (fun e => c e = false)).card := by
  by_cases hem : hE.toFinset.Nonempty
  swap
  · refine ⟨fun _ => true, fun v => ?_⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp hem]
    simp
  obtain ⟨e0, he0⟩ := hem
  have hE0 : e0 ∈ E(G) := (Set.Finite.mem_toFinset hE).1 he0
  obtain ⟨C, hnd, hcov⟩ := exists_eulerCircuit hE hconn heven ⟨e0, hE0⟩
  have hsub : ∀ e ∈ C.walk.edges, e ∈ hE.toFinset := fun e he =>
    (Set.Finite.mem_toFinset hE).2 (Walk.edge_mem_of_mem_edges C.walk he)
  have htf : C.walk.edges.toFinset = hE.toFinset := by
    ext e
    rw [List.mem_toFinset, Set.Finite.mem_toFinset]
    exact ⟨fun h => Walk.edge_mem_of_mem_edges C.walk h, fun h => hcov e h⟩
  have hlen : C.walk.length = hE.toFinset.card := by
    rw [Graph.Walk.length_eq_edges_length, ← htf, List.toFinset_card_of_nodup hnd]
  obtain ⟨c, hc⟩ := exists_alternating C.walk hnd false
  refine ⟨c, fun v => ?_⟩
  have hzero : altSum c v C.walk = 0 := by
    rw [altSum_eq_of_alternating v C.walk hc, (show Even C.walk.length from hlen ▸ hevenCard).neg_one_pow]
    simp
  have hsum : ∑ e ∈ hE.toFinset, (if G.Inc e v then bitSign (c e) else 0) = 0 := by
    have h1 : (C.walk.edges.map (fun e => if G.Inc e v then bitSign (c e) else 0)).sum =
        ∑ e ∈ C.walk.edges.toFinset, (if G.Inc e v then bitSign (c e) else 0) :=
      (List.sum_toFinset _ hnd).symm
    rw [← htf, ← h1, ← altSum_eq_sum, hzero]
  rw [← Finset.sum_filter] at hsum
  set T := hE.toFinset.filter (fun e => G.Inc e v) with hT
  have h2 : ∑ e ∈ T, bitSign (c e) = 2 * ((T.filter (fun e => c e = true)).card : ℤ) - T.card := by
    rw [Finset.sum_congr rfl (fun e _ => bitSign_eq_two_mul (c e)), Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_boole]
    simp
  have h3 : (T.filter (fun e => c e = true)).card + (T.filter (fun e => c e = false)).card =
      T.card := by
    have := Finset.card_filter_add_card_filter_not (s := T) (fun e => c e = true)
    simpa using this
  omega

end Graph
