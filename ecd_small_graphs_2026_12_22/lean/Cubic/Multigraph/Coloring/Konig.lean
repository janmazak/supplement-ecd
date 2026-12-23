module

public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Cubic.Multigraph.Multipole
public import Cubic.Multigraph.State

@[expose] public section

/-!
# König's edge-colouring theorem for regular bipartite multigraphs

Let `G : Graph α β` be a finite loopless bipartite multigraph: `col : α → Bool` is a bipartition of
its vertices, every edge joins the two colour classes, and every vertex of `V(G)` has degree `k`.
Then the edges of `G` can be properly coloured with `k` colours
(`Konig.exists_properColouring_of_regular`), and for `k > 0` the graph has a perfect matching
(`Konig.exists_perfectMatching_of_regular`). Parallel edges are distinct edge names, so they are
coloured and matched separately.

The proofs go through an edge-function form (a finite edge set with left and right ends). That form
is private: the two theorems above are the only public statements.
-/

namespace Konig

open scoped Classical

universe u v w

variable {L : Type u} {R : Type v} {ε : Type w}

/-- Edges of `S` whose left end lies in `T`: their number is `d` times `|T|` when every
left vertex of `T` has exactly `d` edges of `S`. -/
private theorem card_filter_mem_left {l : ε → L} {S : Finset ε} {d : ℕ} {T : Finset L}
    (hT : ∀ x ∈ T, (S.filter (fun e => l e = x)).card = d) :
    (S.filter (fun e => l e ∈ T)).card = d * T.card := by
  have hsum := Finset.card_eq_sum_card_fiberwise (s := S.filter (fun e => l e ∈ T)) (f := l)
    (t := T) (fun e he => (Finset.mem_filter.mp he).2)
  have hfib : ∀ x ∈ T, ((S.filter (fun e => l e ∈ T)).filter (fun e => l e = x)).card = d := by
    intro x hx
    rw [← hT x hx]
    congr 1
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2 ▸ hx⟩, h2⟩
  rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const]
  simp [mul_comm]

/-- Hall step: a finite edge set in which each edge's left and right fibres have `d > 0`
edges contains a perfect matching of its ends. -/
private theorem exists_matching_of_regular {l : ε → L} {r : ε → R} {d : ℕ} (hd : 0 < d)
    {S : Finset ε} (hl : ∀ e ∈ S, (S.filter (fun f => l f = l e)).card = d)
    (hr : ∀ e ∈ S, (S.filter (fun f => r f = r e)).card = d) :
    ∃ M ⊆ S, (∀ e ∈ S, ∃ f ∈ M, l f = l e) ∧ (∀ e ∈ S, ∃ f ∈ M, r f = r e) ∧
      (∀ f ∈ M, ∀ g ∈ M, l f = l g → f = g) ∧ (∀ f ∈ M, ∀ g ∈ M, r f = r g → f = g) := by
  set X : Finset L := S.image l with hXdef
  set Y : Finset R := S.image r with hYdef
  have hlX : ∀ x ∈ X, (S.filter (fun e => l e = x)).card = d := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    exact hl e he
  have hrY : ∀ y ∈ Y, (S.filter (fun e => r e = y)).card = d := by
    intro y hy
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
    exact hr e he
  have hSX : S.card = d * X.card := by
    have := card_filter_mem_left (l := l) (S := S) (d := d) (T := X) hlX
    have hall : S.filter (fun e => l e ∈ X) = S := by
      apply Finset.filter_true_of_mem
      intro e he
      exact Finset.mem_image_of_mem l he
    rw [hall] at this
    exact this
  have hSY : S.card = d * Y.card := by
    have := card_filter_mem_left (l := r) (S := S) (d := d) (T := Y) hrY
    have hall : S.filter (fun e => r e ∈ Y) = S := by
      apply Finset.filter_true_of_mem
      intro e he
      exact Finset.mem_image_of_mem r he
    rw [hall] at this
    exact this
  have hXY : X.card = Y.card := by
    have h := hSX.symm.trans hSY
    exact Nat.eq_of_mul_eq_mul_left hd h
  -- Hall's family indexed by the left vertices of `S`.
  let t : ↥X → Finset R := fun x => (S.filter (fun f => l f = x.1)).image r
  have hHall : ∀ s : Finset ↥X, s.card ≤ (s.biUnion t).card := by
    intro s
    set T : Finset L := s.image Subtype.val with hTdef
    have hTcard : T.card = s.card := by
      rw [hTdef, Finset.card_image_of_injective _ Subtype.val_injective]
    have hTX : ∀ x ∈ T, (S.filter (fun e => l e = x)).card = d := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact hlX y y.2
    set E : Finset ε := S.filter (fun e => l e ∈ T) with hEdef
    have hE : E.card = d * T.card := card_filter_mem_left hTX
    set N : Finset R := s.biUnion t with hNdef
    have hEN : ∀ e ∈ E, r e ∈ N := by
      intro e he
      obtain ⟨heS, hlT⟩ := Finset.mem_filter.mp he
      obtain ⟨x, hx, hxl⟩ := Finset.mem_image.mp hlT
      refine Finset.mem_biUnion.mpr ⟨x, hx, ?_⟩
      exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hxl.symm⟩, rfl⟩
    have hfib : ∀ y ∈ N, (E.filter (fun e => r e = y)).card ≤ d := by
      intro y hy
      obtain ⟨x, _, hyx⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hyx
      have hfS : f ∈ S := (Finset.mem_filter.mp hf).1
      rw [← hr f hfS]
      apply Finset.card_le_card
      intro e he
      obtain ⟨heE, hry⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heE).1, hry⟩
    have hsum : E.card ≤ d * N.card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := r) (t := N) hEN]
      calc (∑ y ∈ N, (E.filter (fun e => r e = y)).card)
          ≤ ∑ _y ∈ N, d := Finset.sum_le_sum hfib
        _ = d * N.card := by simp [Finset.sum_const, mul_comm]
    have hmul : d * T.card ≤ d * N.card := by
      rw [← hE]
      exact hsum
    have := Nat.le_of_mul_le_mul_left hmul hd
    rw [hTcard] at this
    exact this
  obtain ⟨g, hginj, hgt⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  -- choose one edge per left vertex
  have hchoose : ∀ x : X, ∃ f ∈ S, l f = x.1 ∧ r f = g x := by
    intro x
    obtain ⟨f, hf, hfr⟩ := Finset.mem_image.mp (hgt x)
    exact ⟨f, (Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2, hfr⟩
  choose e heS hel her using hchoose
  -- the image of `g` is all of `Y`
  have himg : (Finset.univ : Finset ↥X).image g = Y := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨f, hf, hfr⟩ := Finset.mem_image.mp (hgt x)
      rw [← hfr]
      exact Finset.mem_image.mpr ⟨f, (Finset.mem_filter.mp hf).1, rfl⟩
    · rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_coe, hXY]
  refine ⟨(Finset.univ : Finset ↥X).image e, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hf
    exact heS x
  · intro e' he'
    refine ⟨e ⟨l e', Finset.mem_image_of_mem l he'⟩, Finset.mem_image.mpr
      ⟨⟨l e', Finset.mem_image_of_mem l he'⟩, Finset.mem_univ _, rfl⟩, ?_⟩
    exact hel _
  · intro e' he'
    have hry : r e' ∈ (Finset.univ : Finset X).image g := by
      rw [himg]
      exact Finset.mem_image_of_mem r he'
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hry
    refine ⟨e x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, ?_⟩
    rw [her x, hx]
  · intro f hf g' hg' hfg
    obtain ⟨x1, _, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨x2, _, rfl⟩ := Finset.mem_image.mp hg'
    have : x1 = x2 := by
      apply Subtype.ext
      rw [← hel x1, ← hel x2, hfg]
    rw [this]
  · intro f hf g' hg' hfg
    obtain ⟨x1, _, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨x2, _, rfl⟩ := Finset.mem_image.mp hg'
    rw [her x1, her x2] at hfg
    rw [hginj hfg]

/-- Removing a perfect-matching set `M ⊆ S` (one edge per left and per right end) lowers
each fibre count by one. -/
private theorem card_filter_sdiff_add {ε' : Type w} (S M : Finset ε') (hMS : M ⊆ S) (P : ε' → Prop) :
    ((S \ M).filter P).card + (M.filter P).card = (S.filter P).card := by
  have hsplit : S.filter P = (S \ M).filter P ∪ M.filter P := by
    ext x
    by_cases hx : x ∈ M
    · simp [hx, hMS hx]
    · simp [hx]
  rw [hsplit, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx1).1).2 (Finset.mem_filter.mp hx2).1

/-- **König (edge-function form, private).** If every edge of the finite set `S` has `k` edges of `S`
sharing its left end and `k` sharing its right end, then the edges of `S` can be colored
with the colors `0, …, k-1` so that two distinct edges with a common end get distinct
colors. -/
private theorem exists_coloring_of_regular {l : ε → L} {r : ε → R} (k : ℕ) :
    ∀ (S : Finset ε), (∀ e ∈ S, (S.filter (fun f => l f = l e)).card = k) →
      (∀ e ∈ S, (S.filter (fun f => r f = r e)).card = k) →
      ∃ c : ε → ℕ, (∀ e ∈ S, c e < k) ∧
        ∀ e ∈ S, ∀ f ∈ S, e ≠ f → (l e = l f → c e ≠ c f) ∧ (r e = r f → c e ≠ c f) := by
  induction k with
  | zero =>
    intro S hl _
    have key : ∀ e ∈ S, False := by
      intro e he
      have hpos : 0 < (S.filter (fun f => l f = l e)).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
      have := hl e he
      omega
    exact ⟨fun _ => 0, fun e he => (key e he).elim, fun e he => (key e he).elim⟩
  | succ k ih =>
    intro S hl hr
    obtain ⟨M, hMS, hLc, hRc, hLu, hRu⟩ :=
      exists_matching_of_regular (Nat.succ_pos k) hl hr
    -- each left and right fibre of `M` inside `S` is a singleton
    have hMl : ∀ e ∈ S, (M.filter (fun f => l f = l e)).card = 1 := by
      intro e he
      obtain ⟨f, hfM, hlf⟩ := hLc e he
      rw [Finset.card_eq_one]
      refine ⟨f, ?_⟩
      ext g
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hgM, hlg⟩
        exact hLu g hgM f hfM (hlg.trans hlf.symm)
      · rintro rfl
        exact ⟨hfM, hlf⟩
    have hMr : ∀ e ∈ S, (M.filter (fun f => r f = r e)).card = 1 := by
      intro e he
      obtain ⟨f, hfM, hrf⟩ := hRc e he
      rw [Finset.card_eq_one]
      refine ⟨f, ?_⟩
      ext g
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hgM, hrg⟩
        exact hRu g hgM f hfM (hrg.trans hrf.symm)
      · rintro rfl
        exact ⟨hfM, hrf⟩
    have hl' : ∀ e ∈ S \ M, ((S \ M).filter (fun f => l f = l e)).card = k := by
      intro e he
      have heS : e ∈ S := (Finset.mem_sdiff.mp he).1
      have h1 := card_filter_sdiff_add S M hMS (fun f => l f = l e)
      have h2 := hl e heS
      have h3 := hMl e heS
      omega
    have hr' : ∀ e ∈ S \ M, ((S \ M).filter (fun f => r f = r e)).card = k := by
      intro e he
      have heS : e ∈ S := (Finset.mem_sdiff.mp he).1
      have h1 := card_filter_sdiff_add S M hMS (fun f => r f = r e)
      have h2 := hr e heS
      have h3 := hMr e heS
      omega
    obtain ⟨c', hc'lt, hc'⟩ := ih (S \ M) hl' hr'
    refine ⟨fun e => if e ∈ M then k else c' e, ?_, ?_⟩
    · intro e he
      by_cases heM : e ∈ M
      · simp [heM]
      · have heS' : e ∈ S \ M := Finset.mem_sdiff.mpr ⟨he, heM⟩
        simp only [heM, ite_false]
        exact Nat.lt_succ_of_lt (hc'lt e heS')
    · intro e he f hf hef
      by_cases heM : e ∈ M <;> by_cases hfM : f ∈ M
      · -- both in `M`
        constructor
        · intro hlef
          exact absurd (hLu e heM f hfM hlef) hef
        · intro href
          exact absurd (hRu e heM f hfM href) hef
      · have heS' : f ∈ S \ M := Finset.mem_sdiff.mpr ⟨hf, hfM⟩
        have hlt := hc'lt f heS'
        simp only [heM, hfM, ite_true, ite_false]
        constructor
        · intro _; omega
        · intro _; omega
      · have heS' : e ∈ S \ M := Finset.mem_sdiff.mpr ⟨he, heM⟩
        have hlt := hc'lt e heS'
        simp only [heM, hfM, ite_true, ite_false]
        constructor
        · intro _; omega
        · intro _; omega
      · have heS' : e ∈ S \ M := Finset.mem_sdiff.mpr ⟨he, heM⟩
        have hfS' : f ∈ S \ M := Finset.mem_sdiff.mpr ⟨hf, hfM⟩
        simp only [heM, hfM, ite_false]
        obtain ⟨hA, hB⟩ := hc' e heS' f hfS' hef
        exact ⟨hA, hB⟩

section GraphForm

open Graph

variable {α : Type u} {β : Type v}

/-- In a bipartition `col`, an edge of `E(G)` has an end of each colour. -/
private theorem exists_end_of_mem {G : Graph α β} {col : α → Bool}
    (hcol : ∀ e x y, G.IsLink e x y → col x ≠ col y) {e : β} (he : e ∈ E(G)) (b : Bool) :
    ∃ x, G.Inc e x ∧ col x = b := by
  obtain ⟨x, y, hxy⟩ := (G.edge_mem_iff_exists_isLink e).mp he
  by_cases hx : col x = b
  · exact ⟨x, hxy.inc_left, hx⟩
  · refine ⟨y, hxy.inc_right, ?_⟩
    have h := hcol e x y hxy
    revert h hx
    generalize col x = p
    generalize col y = q
    cases p <;> cases q <;> cases b <;> simp

/-- Two ends of one edge with the same colour are equal. -/
private theorem eq_of_inc_of_col {G : Graph α β} {col : α → Bool}
    (hcol : ∀ e x y, G.IsLink e x y → col x ≠ col y) {e : β} {x y : α}
    (hx : G.Inc e x) (hy : G.Inc e y) (hxy : col x = col y) : x = y := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  rcases G.eq_or_eq_of_isLink_of_isLink ha hb with h | h
  · exact h
  · subst h
    exact absurd hxy.symm (hcol e y x hb)

/-- A loop is impossible in a bipartition, so no edge in `E(G)` is a loop. -/
private theorem card_loops_eq_zero {G : Graph α β} {col : α → Bool}
    (hcol : ∀ e x y, G.IsLink e x y → col x ≠ col y) (x : α) :
    Nat.card {e : β // G.IsLoopAt e x} = 0 := by
  have : IsEmpty {e : β // G.IsLoopAt e x} := ⟨fun e => hcol e.1 x x e.2 rfl⟩
  exact Nat.card_of_isEmpty

/-- Selected loops at a vertex of a bipartition: there are none. -/
private theorem card_selected_loops_eq_zero {G : Graph α β} {col : α → Bool}
    (hcol : ∀ e x y, G.IsLink e x y → col x ≠ col y) (x : α) (S : Set β) :
    Nat.card {e : β // G.IsLoopAt e x ∧ e ∈ S} = 0 := by
  have : IsEmpty {e : β // G.IsLoopAt e x ∧ e ∈ S} := ⟨fun e => hcol e.1 x x e.2.1 rfl⟩
  exact Nat.card_of_isEmpty

/-- The edges of `E(G)` whose chosen end `ε' f` is `x` number `G.degree x`, when `x` has the
colour of all these ends. -/
private theorem card_fibre_eq_degree {G : Graph α β} [Fintype E(G)] {col : α → Bool}
    (hcol : ∀ e x y, G.IsLink e x y → col x ≠ col y) {b : Bool} {ε' : E(G) → α}
    (hspec : ∀ f, G.Inc f.1 (ε' f) ∧ col (ε' f) = b) {x : α} (hx : col x = b) :
    (Finset.univ.filter (fun f : E(G) => ε' f = x)).card = G.degree x := by
  have hinc : Nat.card {e : β // G.Inc e x} = (Finset.univ.filter (fun f : E(G) => ε' f = x)).card := by
    let eqv : {e : β // G.Inc e x} ≃ {f : E(G) // G.Inc f.1 x} :=
      { toFun := fun e => ⟨⟨e.1, e.2.edge_mem⟩, e.2⟩
        invFun := fun f => ⟨f.1.1, f.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    apply Finset.filter_congr
    intro f _
    constructor
    · intro h
      exact (eq_of_inc_of_col hcol h (hspec f).1 (by rw [hx, (hspec f).2])).symm
    · intro h
      rw [← h]
      exact (hspec f).1
  unfold Graph.degree
  rw [card_loops_eq_zero hcol x, add_zero, hinc]

/-- In a bipartition, a set of edges with exactly one chosen end per colour class gives one
selected edge at each vertex of that colour that is incident to an edge. -/
private theorem card_selected_eq_one {G : Graph α β} [Fintype E(G)] {col : α → Bool}
    (hcol : ∀ e x y, G.IsLink e x y → col x ≠ col y) {b : Bool} {ε' : E(G) → α}
    (hspec : ∀ f, G.Inc f.1 (ε' f) ∧ col (ε' f) = b) {M : Finset E(G)}
    (hcov : ∀ e : E(G), ∃ f ∈ M, ε' f = ε' e)
    (huniq : ∀ f ∈ M, ∀ g ∈ M, ε' f = ε' g → f = g) {x : α} (hx : col x = b)
    (hdeg : 0 < G.degree x) :
    Nat.card {e : β // G.Inc e x ∧ e ∈ ((M.image Subtype.val : Finset β) : Set β)} = 1 := by
  have hex : ∃ e, G.Inc e x := by
    by_contra hno
    have : IsEmpty {e : β // G.Inc e x} := ⟨fun e => hno ⟨e.1, e.2⟩⟩
    have h0 : Nat.card {e : β // G.Inc e x} = 0 := Nat.card_of_isEmpty
    unfold Graph.degree at hdeg
    rw [h0, card_loops_eq_zero hcol x, add_zero] at hdeg
    exact lt_irrefl 0 hdeg
  obtain ⟨e0, he0⟩ := hex
  let f0 : E(G) := ⟨e0, he0.edge_mem⟩
  have hεx : ε' f0 = x := eq_of_inc_of_col hcol (hspec f0).1 he0 (by rw [(hspec f0).2, hx])
  obtain ⟨f, hfM, hf⟩ := hcov f0
  have hfx : G.Inc f.1 x := by
    have h := (hspec f).1
    rwa [hf.trans hεx] at h
  have hmem : f.1 ∈ ((M.image Subtype.val : Finset β) : Set β) :=
    Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨f, hfM, rfl⟩)
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨f.1, hfx, hmem⟩, ?_⟩
  intro y
  apply Subtype.ext
  obtain ⟨hyinc, hymem⟩ := y.2
  obtain ⟨g, hgM, hgy⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hymem)
  have hgI : G.Inc g.1 x := by
    rw [hgy]
    exact hyinc
  have hgx : ε' g = x := eq_of_inc_of_col hcol (hspec g).1 hgI (by rw [(hspec g).2, hx])
  have hgf : g = f := huniq g hgM f hfM (hgx.trans (hf.trans hεx).symm)
  rw [← hgy, hgf]


/-- **König on the Graph API (proper colouring).** Let `G` be a finite bipartite multigraph with
bipartition `col` (every edge joins the two colour classes, so `G` is loopless), and let every
vertex of `V(G)` have degree `k`. Then the edges of `G` can be coloured with colours `0, …, k-1`
so that no two distinct edges sharing an end get the same colour, i.e. `IsProperColouring`
holds for the colouring of the multipole `G.toMultipole`. Parallel edges are distinct edge names
and are coloured separately. -/
theorem exists_properColouring_of_regular {G : Graph α β} (col : α → Bool)
    (hcol : ∀ e x y, G.IsLink e x y → col x ≠ col y) {k : ℕ}
    (hreg : ∀ v ∈ V(G), G.degree v = k) (hE : E(G).Finite) :
    ∃ c : β → ℕ, (∀ e ∈ E(G), c e < k) ∧ G.toMultipole.IsProperColouring c := by
  classical
  have : Fintype E(G) := hE.fintype
  have hL : ∀ f : E(G), ∃ x, G.Inc f.1 x ∧ col x = false :=
    fun f => exists_end_of_mem hcol f.2 false
  have hR : ∀ f : E(G), ∃ x, G.Inc f.1 x ∧ col x = true :=
    fun f => exists_end_of_mem hcol f.2 true
  choose l hl using hL
  choose r hr using hR
  have hfl : ∀ e ∈ (Finset.univ : Finset E(G)),
      ((Finset.univ : Finset E(G)).filter (fun f => l f = l e)).card = k := by
    intro e _
    rw [card_fibre_eq_degree hcol (hspec := hl) (hx := (hl e).2)]
    exact hreg _ (hl e).1.vertex_mem
  have hfr : ∀ e ∈ (Finset.univ : Finset E(G)),
      ((Finset.univ : Finset E(G)).filter (fun f => r f = r e)).card = k := by
    intro e _
    rw [card_fibre_eq_degree hcol (hspec := hr) (hx := (hr e).2)]
    exact hreg _ (hr e).1.vertex_mem
  obtain ⟨c', hc'lt, hc'⟩ := exists_coloring_of_regular (l := l) (r := r) k Finset.univ hfl hfr
  refine ⟨fun e => if h : e ∈ E(G) then c' ⟨e, h⟩ else 0, ?_, ?_⟩
  · intro e he
    simp only [dite_eq_left he]
    exact hc'lt ⟨e, he⟩ (Finset.mem_univ _)
  · intro x hx
    rw [Graph.toMultipole_internal] at hx
    refine ⟨fun e he => hcol e x x he rfl, ?_⟩
    intro e f he hf hef
    have he' : e ∈ E(G) := he.edge_mem
    have hf' : f ∈ E(G) := hf.edge_mem
    simp only [dite_eq_left he', dite_eq_left hf'] at hef
    by_contra hne
    have hne' : (⟨e, he'⟩ : E(G)) ≠ ⟨f, hf'⟩ := fun h => hne (congrArg Subtype.val h)
    obtain ⟨h1, h2⟩ := hc' _ (Finset.mem_univ _) _ (Finset.mem_univ _) hne'
    cases hxc : col x
    · have hl1 : l ⟨e, he'⟩ = x :=
        eq_of_inc_of_col hcol (hl ⟨e, he'⟩).1 he (by rw [(hl ⟨e, he'⟩).2, hxc])
      have hl2 : l ⟨f, hf'⟩ = x :=
        eq_of_inc_of_col hcol (hl ⟨f, hf'⟩).1 hf (by rw [(hl ⟨f, hf'⟩).2, hxc])
      exact h1 (hl1.trans hl2.symm) hef
    · have hr1 : r ⟨e, he'⟩ = x :=
        eq_of_inc_of_col hcol (hr ⟨e, he'⟩).1 he (by rw [(hr ⟨e, he'⟩).2, hxc])
      have hr2 : r ⟨f, hf'⟩ = x :=
        eq_of_inc_of_col hcol (hr ⟨f, hf'⟩).1 hf (by rw [(hr ⟨f, hf'⟩).2, hxc])
      exact h2 (hr1.trans hr2.symm) hef

/-- **König on the Graph API (perfect matching).** Let `G` be a finite bipartite multigraph with
bipartition `col` and let every vertex of `V(G)` have degree `k > 0`. Then `G` has a perfect
matching: a set `S ⊆ E(G)` of edges meeting every vertex of `V(G)` exactly once
(`IsPerfectMatchingState` of `G.toMultipole`). -/
theorem exists_perfectMatching_of_regular {G : Graph α β} (col : α → Bool)
    (hcol : ∀ e x y, G.IsLink e x y → col x ≠ col y) {k : ℕ} (hk : 0 < k)
    (hreg : ∀ v ∈ V(G), G.degree v = k) (hE : E(G).Finite) :
    ∃ S : Set β, G.toMultipole.IsPerfectMatchingState S := by
  classical
  have : Fintype E(G) := hE.fintype
  have hL : ∀ f : E(G), ∃ x, G.Inc f.1 x ∧ col x = false :=
    fun f => exists_end_of_mem hcol f.2 false
  have hR : ∀ f : E(G), ∃ x, G.Inc f.1 x ∧ col x = true :=
    fun f => exists_end_of_mem hcol f.2 true
  choose l hl using hL
  choose r hr using hR
  have hfl : ∀ e ∈ (Finset.univ : Finset E(G)),
      ((Finset.univ : Finset E(G)).filter (fun f => l f = l e)).card = k := by
    intro e _
    rw [card_fibre_eq_degree hcol (hspec := hl) (hx := (hl e).2)]
    exact hreg _ (hl e).1.vertex_mem
  have hfr : ∀ e ∈ (Finset.univ : Finset E(G)),
      ((Finset.univ : Finset E(G)).filter (fun f => r f = r e)).card = k := by
    intro e _
    rw [card_fibre_eq_degree hcol (hspec := hr) (hx := (hr e).2)]
    exact hreg _ (hr e).1.vertex_mem
  obtain ⟨M, -, hLc, hRc, hLu, hRu⟩ := exists_matching_of_regular hk hfl hfr
  refine ⟨((M.image Subtype.val : Finset β) : Set β), ?_⟩
  unfold Graph.Multipole.IsPerfectMatchingState Graph.Multipole.IsDegreeState
    Graph.Multipole.IsLocalDegreeState
  refine ⟨?_, Finset.finite_toSet _, ?_⟩
  · intro e he
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    exact f.2
  · intro x hx
    rw [Graph.toMultipole_internal] at hx
    have hxV : x ∈ V(G) := hx
    have hdeg : 0 < G.degree x := by rw [hreg x hxV]; exact hk
    rw [Graph.Multipole.selectedDegree_eq_graph]
    show Nat.card {e : β // G.Inc e x ∧ e ∈ ((M.image Subtype.val : Finset β) : Set β)} +
      Nat.card {e : β // G.IsLoopAt e x ∧ e ∈ ((M.image Subtype.val : Finset β) : Set β)} = 1
    rw [card_selected_loops_eq_zero hcol x, add_zero]
    cases hxc : col x
    · exact card_selected_eq_one hcol hl (M := M) (fun e => hLc e (Finset.mem_univ e))
        (fun f hf g hg h => hLu f hf g hg h) hxc hdeg
    · exact card_selected_eq_one hcol hr (M := M) (fun e => hRc e (Finset.mem_univ e))
        (fun f hf g hg h => hRu f hf g hg h) hxc hdeg

end GraphForm

end Konig
