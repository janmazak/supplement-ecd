module
public import Mathlib.Combinatorics.Graph.Simple
public import Cubic.Multigraph.Degree
@[expose] public section

/-!
# Orientations and darts of multigraphs

An orientation assigns an order to the two ends of each actual edge. Darts are
edge incidences, represented by an actual edge together with a Boolean side tag;
the tag keeps the two incidences of a loop distinct.
-/

namespace Graph

universe u v

variable {α : Type u} {β : Type v}

/-- An orientation of a graph. Endpoints are defined only for edges in `E(G)`. -/
structure OrientedGraph (G : Graph α β) where
  tail : E(G) → α
  head : E(G) → α
  isLink : ∀ e : E(G), G.IsLink e (tail e) (head e)

/-- Every graph admits a noncomputable orientation, obtained by choosing one ordered pair of
ends for each actual edge. -/
noncomputable def OrientedGraph.ofGraph (G : Graph α β) : OrientedGraph G where
  tail e := Classical.choose (G.exists_isLink_of_mem_edgeSet e.2)
  head e := Classical.choose (Classical.choose_spec (G.exists_isLink_of_mem_edgeSet e.2))
  isLink e := Classical.choose_spec
    (Classical.choose_spec (G.exists_isLink_of_mem_edgeSet e.2))

/-- The two incidence darts on an actual edge of `G`. -/
abbrev Dart (G : Graph α β) := E(G) × Bool

namespace OrientedGraph

variable {G : Graph α β} (O : OrientedGraph G)

/-- The initial endpoint of a dart. -/
def origin (d : Dart G) : α := if d.2 then O.head d.1 else O.tail d.1

/-- The terminal endpoint of a dart. -/
def target (d : Dart G) : α := if d.2 then O.tail d.1 else O.head d.1

/-! ### Reversal of incidence tags -/

/-- Reverse a dart by switching to the other incidence of its edge. -/
def Dart.reverse (d : Dart G) : Dart G := (d.1, !d.2)

@[simp] theorem reverse_reverse (d : Dart G) : Dart.reverse (Dart.reverse d) = d := by
  cases d with
  | mk e b => cases b <;> rfl

@[simp] theorem origin_reverse (d : Dart G) : O.origin (Dart.reverse d) = O.target d := by
  cases d with
  | mk e b => cases b <;> rfl

@[simp] theorem target_reverse (d : Dart G) : O.target (Dart.reverse d) = O.origin d := by
  cases d with
  | mk e b => cases b <;> rfl

/-- The endpoints of a dart are linked by its underlying edge. -/
theorem isLink_origin_target (d : Dart G) :
    G.IsLink d.1 (O.origin d) (O.target d) := by
  rcases d with ⟨e, b⟩
  cases b
  · exact O.isLink e
  · exact (O.isLink e).symm

/-- All darts belonging to a particular edge. -/
abbrev dartsOn (e : E(G)) := {d : Dart G // d.1 = e}

/-- The two darts of an edge are in bijection with its two incidence tags. -/
def dartsOnEquiv (e : E(G)) : dartsOn e ≃ Bool where
  toFun d := d.1.2
  invFun b := ⟨(e, b), rfl⟩
  left_inv d := by
    rcases d with ⟨⟨f, b⟩, h⟩
    cases h
    rfl
  right_inv _ := rfl

@[simp] theorem card_dartsOn [Fintype (E(G))] [DecidableEq β] (e : E(G)) :
    Fintype.card (dartsOn e) = 2 := by
  rw [Fintype.card_congr (dartsOnEquiv e)]
  decide

/-- A loop has two distinct darts, both starting at its incident vertex. -/
theorem loop_darts_origin (e : E(G)) (x : α) (he : G.IsLoopAt e x) :
    ∀ d : dartsOn e, O.origin d.1 = x := by
  intro d
  have htail : O.tail e = x := (he.eq_of_inc (O.isLink e).inc_left).symm
  have hhead : O.head e = x := (he.eq_of_inc (O.isLink e).inc_right).symm
  rcases d with ⟨⟨f, b⟩, rfl⟩
  cases b <;> simp [origin, htail, hhead]

/-- The darts of a specified edge that start at `x`. -/
abbrev dartsOnAt (e : E(G)) (x : α) := {d : dartsOn e // O.origin d.1 = x}

/-- For a loop, both edge incidences are counted at its unique endpoint. -/
def loopDartsOnAtEquiv (e : E(G)) (x : α) (he : G.IsLoopAt e x) :
    O.dartsOnAt e x ≃ dartsOn e where
  toFun d := d.1
  invFun d := ⟨d, O.loop_darts_origin e x he d⟩
  left_inv d := by cases d; rfl
  right_inv _ := rfl

@[simp] theorem card_loopDartsOnAt [Fintype (E(G))] [DecidableEq β] [DecidableEq α]
    (e : E(G)) (x : α) (he : G.IsLoopAt e x) : Fintype.card (O.dartsOnAt e x) = 2 := by
  rw [Fintype.card_congr (loopDartsOnAtEquiv (O := O) e x he), card_dartsOn e]

/-- Endpoint-incidence degree induced by this orientation. Each loop contributes both darts. -/
noncomputable def incidenceDegree (x : α) : ℕ :=
  Nat.card {d : Dart G // O.origin d = x}

private lemma head_eq_of_inc_not_tail {e : E(G)} {x : α} (he : G.Inc e x)
    (ht : O.tail e ≠ x) : O.head e = x := by
  obtain ⟨y, hxy⟩ := he
  rcases hxy.eq_and_eq_or_eq_and_eq (O.isLink e) with ⟨hxt, _⟩ | ⟨hxh, _⟩
  · exact (ht hxt.symm).elim
  · exact hxh.symm

private lemma tail_eq_of_loop {e : E(G)} {x : α} (he : G.IsLoopAt e x) : O.tail e = x :=
  (he.eq_of_inc (O.isLink e).inc_left).symm

private lemma head_eq_of_loop {e : E(G)} {x : α} (he : G.IsLoopAt e x) : O.head e = x :=
  (he.eq_of_inc (O.isLink e).inc_right).symm

private noncomputable def originDartsToSum (x : α) :
    {d : Dart G // O.origin d = x} →
      ({e : β // G.Inc e x} ⊕ {e : β // G.IsLoopAt e x})
  | ⟨⟨e, false⟩, hd⟩ => by
      have ht : O.tail e = x := by simpa [origin] using hd
      exact Sum.inl ⟨e, ⟨O.head e, by simpa [ht] using O.isLink e⟩⟩
  | ⟨⟨e, true⟩, hd⟩ => by
      have hh : O.head e = x := by simpa [origin] using hd
      by_cases ht : O.tail e = x
      · exact Sum.inr ⟨e, by simpa only [Graph.IsLoopAt, ht, hh] using O.isLink e⟩
      · exact Sum.inl ⟨e, ⟨O.tail e, by simpa [hh] using (O.isLink e).symm⟩⟩

private noncomputable def originDartsFromSum (x : α) :
    ({e : β // G.Inc e x} ⊕ {e : β // G.IsLoopAt e x}) →
      {d : Dart G // O.origin d = x}
  | Sum.inl e => by
      by_cases ht : O.tail ⟨e.1, e.2.edge_mem⟩ = x
      · exact ⟨(⟨e.1, e.2.edge_mem⟩, false), by simp [origin, ht]⟩
      · have hh := O.head_eq_of_inc_not_tail e.2 ht
        exact ⟨(⟨e.1, e.2.edge_mem⟩, true), by simp [origin, hh]⟩
  | Sum.inr e => by
      let f : E(G) := ⟨e.1, e.2.edge_mem⟩
      have hh := O.head_eq_of_loop (e := f) e.2
      exact ⟨(f, true), by simp [origin, hh]⟩

/-- The oriented dart fibre at `x` is equivalent to incident edge identities plus one
additional copy of each loop edge at `x`. -/
noncomputable def originDartsEquiv (x : α) :
    {d : Dart G // O.origin d = x} ≃
      ({e : β // G.Inc e x} ⊕ {e : β // G.IsLoopAt e x}) := by
  let originDartsToSum : {d : Dart G // O.origin d = x} →
      ({e : β // G.Inc e x} ⊕ {e : β // G.IsLoopAt e x})
    | ⟨⟨e, false⟩, hd⟩ => by
        have ht : O.tail e = x := by simpa [origin] using hd
        exact Sum.inl ⟨e, ⟨O.head e, by simpa [ht] using O.isLink e⟩⟩
    | ⟨⟨e, true⟩, hd⟩ => by
        have hh : O.head e = x := by simpa [origin] using hd
        by_cases ht : O.tail e = x
        · exact Sum.inr ⟨e, by simpa only [Graph.IsLoopAt, ht, hh] using O.isLink e⟩
        · exact Sum.inl ⟨e, ⟨O.tail e, by simpa [hh] using (O.isLink e).symm⟩⟩
  let originDartsFromSum :
      ({e : β // G.Inc e x} ⊕ {e : β // G.IsLoopAt e x}) →
        {d : Dart G // O.origin d = x}
    | Sum.inl e => by
        by_cases ht : O.tail ⟨e.1, e.2.edge_mem⟩ = x
        · exact ⟨(⟨e.1, e.2.edge_mem⟩, false), by simp [origin, ht]⟩
        · have hh : O.head ⟨e.1, e.2.edge_mem⟩ = x := by
            obtain ⟨y, hxy⟩ := e.2
            rcases hxy.eq_and_eq_or_eq_and_eq (O.isLink ⟨e.1, e.2.edge_mem⟩) with
                ⟨hxt, _⟩ | ⟨hxh, _⟩
            · exact (ht hxt.symm).elim
            · exact hxh.symm
          exact ⟨(⟨e.1, e.2.edge_mem⟩, true), by simp [origin, hh]⟩
    | Sum.inr e => by
        let f : E(G) := ⟨e.1, e.2.edge_mem⟩
        have hh : O.head f = x := (e.2.eq_of_inc (O.isLink f).inc_right).symm
        exact ⟨(f, true), by simp [origin, f, hh]⟩
  refine
    { toFun := originDartsToSum
      invFun := originDartsFromSum
      left_inv := ?_
      right_inv := ?_ }
  · intro d
    rcases d with ⟨⟨e, b⟩, hd⟩
    cases b with
    | false =>
        have ht : O.tail e = x := by simpa [origin] using hd
        simp [originDartsToSum, originDartsFromSum, origin, ht]
    | true =>
        have hh : O.head e = x := by simpa [origin] using hd
        by_cases ht : O.tail e = x
        · simp [originDartsToSum, originDartsFromSum, origin, ht]
        · simp [originDartsToSum, originDartsFromSum, origin, ht]
  · intro s
    cases s with
    | inl e =>
        by_cases ht : O.tail ⟨e.1, e.2.edge_mem⟩ = x
        · simp [originDartsToSum, originDartsFromSum, origin, ht]
        · simp [originDartsToSum, originDartsFromSum, origin, ht]
    | inr e =>
        let f : E(G) := ⟨e.1, e.2.edge_mem⟩
        have ht : O.tail f = x := (e.2.eq_of_inc (O.isLink f).inc_left).symm
        simp [originDartsToSum, originDartsFromSum, origin, f, ht]

/-- The dart-fibre definition agrees with `Graph.degree`, including loops. -/
theorem incidenceDegree_eq_degree [Finite (E(G))] (x : α) :
    O.incidenceDegree x = G.degree x := by
  classical
  have : Finite {e : β // G.Inc e x} := Finite.of_injective
    (f := fun e : {e : β // G.Inc e x} => (⟨e.1, e.2.edge_mem⟩ : E(G)))
    (by
      intro e f h
      apply Subtype.ext
      exact congrArg (fun z : E(G) => (z : β)) h)
  have : Finite {e : β // G.IsLoopAt e x} := Finite.of_injective
    (f := fun e : {e : β // G.IsLoopAt e x} => (⟨e.1, e.2.edge_mem⟩ : E(G)))
    (by
      intro e f h
      apply Subtype.ext
      exact congrArg (fun z : E(G) => (z : β)) h)
  unfold incidenceDegree Graph.degree
  rw [Nat.card_congr (O.originDartsEquiv x), Nat.card_sum]

end OrientedGraph
end Graph
