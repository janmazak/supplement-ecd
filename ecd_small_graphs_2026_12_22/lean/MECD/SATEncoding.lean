module

public import MECD.Core
public import MECD.ColoringCharacterization
public import MECD.ElementaryBounds
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Common

@[expose] public section

/-!
# Correctness of the two SAT encodings (paper Section "SAT and backtracking")

Each structure lists the clauses of an encoding, evaluated at a Boolean assignment; its fields follow
the numbering of the paper. `Inc e v` is `e ∈ δ(v)`, and `p e` is true when `e` receives the even
colour of its class. The theorems say that the clause set is satisfiable exactly when the graph has
an ecd (respectively a `k`-ecd), without and with the symmetry-breaking clauses.
-/

namespace MECD.SATEncoding

open Graph

variable {α β : Type*} {G : Graph α β}

/-- Clauses 1-3 of the encoding of ecd existence. `s s(e, f)` says that the distinct edges `e` and
`f` lie in one colour class. -/
structure ExistenceClauses (G : Graph α β) (s : Sym2 β → Bool) (p : β → Bool) : Prop where
  opposite : ∀ v e f, G.Inc e v → G.Inc f v → e ≠ f →
    (!s s(e, f) || !p e || !p f) = true ∧ (!s s(e, f) || p e || p f) = true
  partner : ∀ v e, G.Inc e v → ∃ f, G.Inc f v ∧ f ≠ e ∧ s s(e, f) = true
  transitive : ∀ e f g, e ∈ E(G) → f ∈ E(G) → g ∈ E(G) → e ≠ f → f ≠ g → e ≠ g →
    (!s s(e, f) || !s s(f, g) || s s(e, g)) = true

/-- Clause 4 of the existence encoding: the smallest edge of every class has even parity. -/
def ExistenceSymmetry [LinearOrder β] (G : Graph α β) (s : Sym2 β → Bool) (p : β → Bool) : Prop :=
  ∀ e ∈ E(G), p e = true ∨ ∃ f ∈ E(G), f < e ∧ s s(e, f) = true

/-- Clauses 1-4 of the encoding of a `k`-ecd. `c e i` says that `e` lies in class `i`. -/
structure BoundedClauses (G : Graph α β) (k : ℕ) (c : β → Fin k → Bool) (p : β → Bool) : Prop where
  some_class : ∀ e ∈ E(G), ∃ i, c e i = true
  one_class : ∀ e ∈ E(G), ∀ i j, i < j → (!c e i || !c e j) = true
  opposite : ∀ v e f, G.Inc e v → G.Inc f v → e ≠ f → ∀ i,
    (!c e i || !c f i || !p e || !p f) = true ∧ (!c e i || !c f i || p e || p f) = true
  partner : ∀ v e, G.Inc e v → ∀ i,
    c e i = false ∨ ∃ f, G.Inc f v ∧ f ≠ e ∧ c f i = true

/-- Clauses 5 and 6 of the `k`-ecd encoding. -/
structure BoundedSymmetry [LinearOrder β] (G : Graph α β) (k : ℕ) (c : β → Fin k → Bool)
    (p : β → Bool) : Prop where
  least_even : ∀ e ∈ E(G), ∀ i,
    c e i = false ∨ p e = true ∨ ∃ f ∈ E(G), f < e ∧ c f i = true
  class_order : ∀ e ∈ E(G), ∀ i j : Fin k, j.val = i.val + 1 →
    c e j = false ∨ ∃ f ∈ E(G), f < e ∧ c f i = true

/-! ### Boolean helpers -/

theorem clauses_of_imp {x y a b : Bool} (h : x = true → y = true → a ≠ b) :
    (!x || !y || !a || !b) = true ∧ (!x || !y || a || b) = true := by
  revert h
  cases x <;> cases y <;> cases a <;> cases b <;> decide

theorem ne_of_clauses {x y a b : Bool} (hx : x = true) (hy : y = true)
    (h1 : (!x || !y || !a || !b) = true) (h2 : (!x || !y || a || b) = true) : a ≠ b := by
  subst hx hy
  revert h1 h2
  cases a <;> cases b <;> decide

theorem clauses3_of_imp {x a b : Bool} (h : x = true → a ≠ b) :
    (!x || !a || !b) = true ∧ (!x || a || b) = true := by
  revert h
  cases x <;> cases a <;> cases b <;> decide

theorem ne_of_clauses3 {x a b : Bool} (hx : x = true)
    (h1 : (!x || !a || !b) = true) (h2 : (!x || a || b) = true) : a ≠ b := by
  subst hx
  revert h1 h2
  cases a <;> cases b <;> decide

theorem bool_decide_ne {a b c : Bool} (h : a ≠ b) : decide (a = c) ≠ decide (b = c) := by
  revert h
  cases a <;> cases b <;> cases c <;> decide

/-- The same-class relation of a colouring, as a Boolean function on unordered pairs of edges. -/
def sameClass (f : β → ℕ × Bool) : Sym2 β → Bool :=
  Sym2.lift ⟨fun a b => decide ((f a).1 = (f b).1), fun a b => by
    dsimp only
    exact decide_eq_decide.mpr eq_comm⟩

theorem sameClass_mk (f : β → ℕ × Bool) (a b : β) :
    sameClass f s(a, b) = decide ((f a).1 = (f b).1) :=
  rfl

/-! ### Clauses from a local colouring -/

/-- A local ecd colouring gives the clauses 1-4 of the `k`-ecd encoding: `c e i` says that the
class of `e` is `i`, and `p e` is its parity bit. -/
theorem boundedClauses_of_localECDColoring {k : ℕ} {f : β → ℕ × Bool}
    (hf : LocalECDColoring G k f) :
    BoundedClauses G k (fun e i => decide ((f e).1 = i.val)) (fun e => (f e).2) := by
  obtain ⟨hA, hB, hC⟩ := hf
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    exact ⟨⟨(f e).1, hC e he⟩, decide_eq_true rfl⟩
  · intro e _ i j hij
    have hlt : i.val < j.val := hij
    by_cases h1 : (f e).1 = i.val
    · have h3 : i.val ≠ j.val := by omega
      simp [h1, h3]
    · simp [h1]
  · intro v e g hev hgv hne i
    refine clauses_of_imp (fun hx hy => ?_)
    exact hA v e g hev hgv hne ((of_decide_eq_true hx).trans (of_decide_eq_true hy).symm)
  · intro v e hev i
    by_cases hi : (f e).1 = i.val
    · obtain ⟨g, hgv, hne, hcl⟩ := hB v e hev
      exact Or.inr ⟨g, hgv, hne, by simp [hcl, hi]⟩
    · exact Or.inl (by simp [hi])

/-- An assignment satisfying the bounded clauses decodes to a local ecd colouring, by
`prop:ecd-colouring-characterization`. -/
theorem localECDColoring_of_boundedClauses {k : ℕ} {c : β → Fin k → Bool} {p : β → Bool}
    (h : BoundedClauses G k c p) : ∃ f : β → ℕ × Bool, LocalECDColoring G k f := by
  classical
  choose I hI using h.some_class
  have huniq : ∀ e (he : e ∈ E(G)) (j : Fin k), c e j = true → j = I e he := by
    intro e he j hj
    rcases lt_trichotomy j (I e he) with hlt | heq | hgt
    · have key := h.one_class e he j (I e he) hlt
      rw [hj, hI e he] at key
      simp at key
    · exact heq
    · have key := h.one_class e he (I e he) j hgt
      rw [hI e he, hj] at key
      simp at key
  obtain ⟨cls, hcls⟩ : ∃ cls : β → ℕ, ∀ e (he : e ∈ E(G)), cls e = (I e he).val :=
    ⟨fun e => if hex : e ∈ E(G) then (I e hex).val else 0, fun e he => dite_eq_left he⟩
  refine ⟨fun e => (cls e, p e), ?_, ?_, ?_⟩
  · intro v e g hev hgv hne hcl
    have he := hev.edge_mem
    have hg := hgv.edge_mem
    have hcl' : cls e = cls g := hcl
    have hI2 : I e he = I g hg := Fin.ext (by rw [← hcls e he, ← hcls g hg]; exact hcl')
    have hce : c e (I e he) = true := hI e he
    have hcg : c g (I e he) = true := by rw [hI2]; exact hI g hg
    exact ne_of_clauses hce hcg (h.opposite v e g hev hgv hne (I e he)).1
      (h.opposite v e g hev hgv hne (I e he)).2
  · intro v e hev
    have he := hev.edge_mem
    rcases h.partner v e hev (I e he) with hf | ⟨g, hgv, hne, hcg⟩
    · exact absurd (hf.symm.trans (hI e he)) Bool.false_ne_true
    · have hg := hgv.edge_mem
      have hI2 : I e he = I g hg := huniq g hg (I e he) hcg
      refine ⟨g, hgv, hne, ?_⟩
      show cls g = cls e
      rw [hcls g hg, hcls e he, hI2]
  · intro e he
    show cls e < k
    rw [hcls e he]
    exact (I e he).isLt

/-! ### Normalization of local colourings -/

section Normalization

variable [LinearOrder β]

/-- The least edge of `S` in the class of `e` under `f`; `e` itself when no edge of `S` lies in
that class. -/
def minInClass (S : Finset β) (f : β → ℕ × Bool) (e : β) : β :=
  if h : (S.filter (fun x => (f x).1 = (f e).1)).Nonempty then
    (S.filter (fun x => (f x).1 = (f e).1)).min' h
  else e

/-- The number of least edges of classes of `S` that precede the least edge of the class of `e`. -/
def classRank (S : Finset β) (f : β → ℕ × Bool) (e : β) : ℕ :=
  (S.filter (fun y => minInClass S f y = y ∧ y < minInClass S f e)).card

theorem minInClass_eq {S : Finset β} {f : β → ℕ × Bool} {e : β}
    (hne : (S.filter (fun x => (f x).1 = (f e).1)).Nonempty) :
    minInClass S f e = (S.filter (fun x => (f x).1 = (f e).1)).min' hne :=
  dite_eq_left hne

theorem minInClass_spec {S : Finset β} {f : β → ℕ × Bool} {e : β} (he : e ∈ S) :
    minInClass S f e ∈ S ∧ (f (minInClass S f e)).1 = (f e).1 ∧ minInClass S f e ≤ e := by
  have hne : (S.filter (fun x => (f x).1 = (f e).1)).Nonempty :=
    ⟨e, Finset.mem_filter.2 ⟨he, rfl⟩⟩
  have hmem := Finset.mem_filter.1 (Finset.min'_mem _ hne)
  have heS : e ∈ S.filter (fun x => (f x).1 = (f e).1) := Finset.mem_filter.2 ⟨he, rfl⟩
  rw [minInClass_eq hne]
  exact ⟨hmem.1, hmem.2, Finset.min'_le _ _ heS⟩

theorem minInClass_le {S : Finset β} {f : β → ℕ × Bool} {e x : β} (hx : x ∈ S)
    (hxe : (f x).1 = (f e).1) : minInClass S f e ≤ x := by
  have hne : (S.filter (fun y => (f y).1 = (f e).1)).Nonempty :=
    ⟨x, Finset.mem_filter.2 ⟨hx, hxe⟩⟩
  rw [minInClass_eq hne]
  exact Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hx, hxe⟩)

theorem minInClass_eq_of_class {S : Finset β} {f : β → ℕ × Bool} {x y : β} (hx : x ∈ S)
    (hy : y ∈ S) (h : (f x).1 = (f y).1) : minInClass S f x = minInClass S f y := by
  obtain ⟨hxS, hxc, -⟩ := minInClass_spec hx
  obtain ⟨hyS, hyc, -⟩ := minInClass_spec hy
  apply le_antisymm
  · exact minInClass_le hyS (hyc.trans h.symm)
  · exact minInClass_le hxS (hxc.trans h)

theorem minInClass_idem {S : Finset β} {f : β → ℕ × Bool} {e : β} (he : e ∈ S) :
    minInClass S f (minInClass S f e) = minInClass S f e := by
  obtain ⟨hS1, hc, -⟩ := minInClass_spec he
  exact minInClass_eq_of_class hS1 he hc

theorem class_eq_iff_minInClass_eq {S : Finset β} {f : β → ℕ × Bool} {x y : β} (hx : x ∈ S)
    (hy : y ∈ S) : (f x).1 = (f y).1 ↔ minInClass S f x = minInClass S f y := by
  refine ⟨minInClass_eq_of_class hx hy, fun h => ?_⟩
  obtain ⟨-, hxc, -⟩ := minInClass_spec hx
  obtain ⟨-, hyc, -⟩ := minInClass_spec hy
  rw [← hxc, h, hyc]

theorem classRank_congr {S : Finset β} {f : β → ℕ × Bool} {x y : β}
    (h : minInClass S f x = minInClass S f y) : classRank S f x = classRank S f y := by
  unfold classRank
  rw [h]

theorem classRank_lt {S : Finset β} {f : β → ℕ × Bool} {x y : β} (hx : x ∈ S)
    (hlt : minInClass S f x < minInClass S f y) : classRank S f x < classRank S f y := by
  have hsub : S.filter (fun z => minInClass S f z = z ∧ z < minInClass S f x) ⊆
      S.filter (fun z => minInClass S f z = z ∧ z < minInClass S f y) := by
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.1, lt_trans hz.2.2 hlt⟩
  have hss : S.filter (fun z => minInClass S f z = z ∧ z < minInClass S f x) ⊂
      S.filter (fun z => minInClass S f z = z ∧ z < minInClass S f y) := by
    rw [Finset.ssubset_iff_of_subset hsub]
    exact ⟨minInClass S f x, Finset.mem_filter.2 ⟨(minInClass_spec hx).1, minInClass_idem hx, hlt⟩,
      fun hmem => lt_irrefl _ (Finset.mem_filter.1 hmem).2.2⟩
  unfold classRank
  exact Finset.card_lt_card hss

theorem minInClass_eq_of_classRank_eq {S : Finset β} {f : β → ℕ × Bool} {x y : β} (hx : x ∈ S)
    (hy : y ∈ S) (h : classRank S f x = classRank S f y) :
    minInClass S f x = minInClass S f y := by
  rcases lt_trichotomy (minInClass S f x) (minInClass S f y) with hlt | heq | hgt
  · exact absurd h (classRank_lt hx hlt).ne
  · exact heq
  · exact absurd h (classRank_lt hy hgt).ne'

theorem classRank_lt_of_lt {S : Finset β} {f : β → ℕ × Bool} {k : ℕ}
    (hk : ∀ y ∈ S, (f y).1 < k) {x : β} (hx : x ∈ S) : classRank S f x < k := by
  have hmaps : Set.MapsTo (fun y => (f y).1) ↑(S.filter (fun y => minInClass S f y = y))
      ↑(Finset.range k) := by
    intro y hy
    have hy' := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
    exact Finset.mem_coe.2 (Finset.mem_range.2 (hk y hy'.1))
  have hinj : Set.InjOn (fun y => (f y).1) ↑(S.filter (fun y => minInClass S f y = y)) := by
    intro y hy z hz hyz
    have hy' := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
    have hz' := Finset.mem_filter.1 (Finset.mem_coe.1 hz)
    have hμ : minInClass S f y = minInClass S f z := minInClass_eq_of_class hy'.1 hz'.1 hyz
    rw [hy'.2, hz'.2] at hμ
    exact hμ
  have hcard := Finset.card_le_card_of_injOn (fun y => (f y).1) hmaps hinj
  rw [Finset.card_range] at hcard
  have hsub : S.filter (fun y => minInClass S f y = y ∧ y < minInClass S f x) ⊆
      S.filter (fun y => minInClass S f y = y) := by
    intro y hy
    rw [Finset.mem_filter] at hy ⊢
    exact ⟨hy.1, hy.2.1⟩
  have hss : S.filter (fun y => minInClass S f y = y ∧ y < minInClass S f x) ⊂
      S.filter (fun y => minInClass S f y = y) := by
    rw [Finset.ssubset_iff_of_subset hsub]
    exact ⟨minInClass S f x, Finset.mem_filter.2 ⟨(minInClass_spec hx).1, minInClass_idem hx⟩,
      fun hmem => lt_irrefl _ (Finset.mem_filter.1 hmem).2.2⟩
  unfold classRank
  have hlt := Finset.card_lt_card hss
  omega

end Normalization

/-- A local ecd colouring can be renamed so that its classes appear in the order of their least
edges and the least edge of every class has even parity (bit `true`). -/
theorem exists_normalized_localECDColoring [LinearOrder β] (hE : E(G).Finite) {k : ℕ}
    {f : β → ℕ × Bool} (hf : LocalECDColoring G k f) :
    ∃ g : β → ℕ × Bool, LocalECDColoring G k g ∧
      (∀ e ∈ E(G), (g e).2 = true ∨ ∃ h ∈ E(G), h < e ∧ (g h).1 = (g e).1) ∧
      (∀ e ∈ E(G), ∀ i, (g e).1 = i + 1 → ∃ h ∈ E(G), h < e ∧ (g h).1 = i) := by
  obtain ⟨hA, hB, hC⟩ := hf
  obtain ⟨S, hS⟩ : ∃ S : Finset β, ∀ e, e ∈ S ↔ e ∈ E(G) :=
    ⟨hE.toFinset, fun e => hE.mem_toFinset⟩
  refine ⟨fun e => (classRank S f e, decide ((f e).2 = (f (minInClass S f e)).2)),
    ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro v e h hev hhv hne hcl
    have he : e ∈ S := (hS e).2 hev.edge_mem
    have hh : h ∈ S := (hS h).2 hhv.edge_mem
    have hμ : minInClass S f e = minInClass S f h :=
      minInClass_eq_of_classRank_eq he hh hcl
    have hc : (f e).1 = (f h).1 := (class_eq_iff_minInClass_eq he hh).2 hμ
    show decide ((f e).2 = (f (minInClass S f e)).2) ≠
      decide ((f h).2 = (f (minInClass S f h)).2)
    rw [hμ]
    exact bool_decide_ne (hA v e h hev hhv hne hc)
  · intro v e hev
    obtain ⟨h, hhv, hne, hc⟩ := hB v e hev
    have he : e ∈ S := (hS e).2 hev.edge_mem
    have hh : h ∈ S := (hS h).2 hhv.edge_mem
    refine ⟨h, hhv, hne, ?_⟩
    show classRank S f h = classRank S f e
    exact classRank_congr (minInClass_eq_of_class hh he hc)
  · intro e he
    show classRank S f e < k
    exact classRank_lt_of_lt (fun y hy => hC y ((hS y).1 hy)) ((hS e).2 he)
  · intro e he
    have he' : e ∈ S := (hS e).2 he
    obtain ⟨hμS, -, hμle⟩ := minInClass_spec he'
    by_cases hEq : minInClass S f e = e
    · left
      show decide ((f e).2 = (f (minInClass S f e)).2) = true
      simp [hEq]
    · right
      refine ⟨minInClass S f e, (hS _).1 hμS, lt_of_le_of_ne hμle hEq, ?_⟩
      show classRank S f (minInClass S f e) = classRank S f e
      exact classRank_congr (minInClass_idem he')
  · intro e he i hi
    have he' : e ∈ S := (hS e).2 he
    have hAcard : (S.filter (fun y => minInClass S f y = y ∧ y < minInClass S f e)).card =
        i + 1 := hi
    have hAne : (S.filter (fun y => minInClass S f y = y ∧ y < minInClass S f e)).Nonempty :=
      Finset.card_pos.1 (by omega)
    obtain ⟨y, hyA, hymax⟩ : ∃ y ∈ S.filter (fun y => minInClass S f y = y ∧
        y < minInClass S f e), ∀ z ∈ S.filter (fun y => minInClass S f y = y ∧
        y < minInClass S f e), z ≤ y :=
      ⟨_, Finset.max'_mem _ hAne, fun z hz => Finset.le_max' _ z hz⟩
    obtain ⟨hyS, hyfix, hylt⟩ := Finset.mem_filter.1 hyA
    refine ⟨y, (hS y).1 hyS, lt_of_lt_of_le hylt (minInClass_spec he').2.2, ?_⟩
    show classRank S f y = i
    have hset : S.filter (fun z => minInClass S f z = z ∧ z < minInClass S f y) =
        (S.filter (fun z => minInClass S f z = z ∧ z < minInClass S f e)).erase y := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hzS, hzfix, hzlt⟩
        have hzy : z < y := by rw [hyfix] at hzlt; exact hzlt
        exact ⟨hzy.ne, hzS, hzfix, lt_trans hzy hylt⟩
      · rintro ⟨hzy, hzS, hzfix, hzlt⟩
        have hzle : z ≤ y := hymax z (Finset.mem_filter.2 ⟨hzS, hzfix, hzlt⟩)
        exact ⟨hzS, hzfix, by rw [hyfix]; exact lt_of_le_of_ne hzle hzy⟩
    unfold classRank
    rw [hset, Finset.card_erase_of_mem hyA]
    omega

/-- The `k`-ecd encoding (clauses 1-4) is satisfiable iff `G` admits a `k`-ecd. -/
theorem boundedClauses_satisfiable_iff [G.Loopless] (hE : E(G).Finite) (k : ℕ) :
    (∃ c p, BoundedClauses G k c p) ↔ G.HasKECD k := by
  constructor
  · rintro ⟨c, p, hc⟩
    obtain ⟨f, hf⟩ := localECDColoring_of_boundedClauses hc
    exact localECDColouringOn_implies_hasKECD hE hf
  · intro hk
    obtain ⟨f, hf⟩ := (hasKECD_iff_exists_localECDColouring hE).mp hk
    exact ⟨_, _, boundedClauses_of_localECDColoring hf⟩

/-- The symmetry-breaking clauses 5-6 do not change satisfiability of the `k`-ecd encoding. -/
theorem boundedClauses_symmetry_satisfiable_iff [LinearOrder β] [G.Loopless] (hE : E(G).Finite)
    (k : ℕ) :
    (∃ c p, BoundedClauses G k c p ∧ BoundedSymmetry G k c p) ↔ G.HasKECD k := by
  constructor
  · rintro ⟨c, p, hc, -⟩
    exact (boundedClauses_satisfiable_iff hE k).mp ⟨c, p, hc⟩
  · intro hk
    obtain ⟨f, hf⟩ := (hasKECD_iff_exists_localECDColouring hE).mp hk
    obtain ⟨g, hg, N1, N2⟩ := exists_normalized_localECDColoring hE hf
    refine ⟨_, _, boundedClauses_of_localECDColoring hg, ?_⟩
    refine ⟨?_, ?_⟩
    · intro e he i
      by_cases hi : (g e).1 = i.val
      · rcases N1 e he with h1 | ⟨h, hh, hlt, hgh⟩
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr ⟨h, hh, hlt, decide_eq_true (hgh.trans hi)⟩)
      · exact Or.inl (decide_eq_false hi)
    · intro e he i j hij
      by_cases hj : (g e).1 = j.val
      · obtain ⟨h, hh, hlt, hgh⟩ := N2 e he i.val (hj.trans hij)
        exact Or.inr ⟨h, hh, hlt, decide_eq_true hgh⟩
      · exact Or.inl (decide_eq_false hj)

/-! ### Existence clauses -/

/-- A finite setoid has its classes numbered by an initial segment of `ℕ`. -/
theorem exists_index_of_setoid {γ : Type*} [Finite γ] (S : Setoid γ) :
    ∃ (k : ℕ) (idx : γ → ℕ), (∀ a, idx a < k) ∧ ∀ a b, idx a = idx b ↔ a ≈ b := by
  refine ⟨Nat.card (Quotient S), fun a => (Finite.equivFin (Quotient S) (Quotient.mk S a)).val,
    fun a => (Finite.equivFin (Quotient S) (Quotient.mk S a)).isLt, fun a b => ?_⟩
  dsimp only
  rw [Fin.val_inj, Equiv.apply_eq_iff_eq, Quotient.eq]

/-- An assignment satisfying the existence clauses gives a local ecd colouring with finitely many
classes: transitivity makes "equal or in one class" an equivalence relation on `E(G)`. -/
theorem localECDColoring_of_existenceClauses (hE : E(G).Finite) {s : Sym2 β → Bool} {p : β → Bool}
    (h : ExistenceClauses G s p) : ∃ (k : ℕ) (f : β → ℕ × Bool), LocalECDColoring G k f := by
  classical
  have : Finite E(G) := hE.to_subtype
  have hr : Equivalence (fun a b : E(G) => a.1 = b.1 ∨ s s(a.1, b.1) = true) := by
    refine ⟨fun a => Or.inl rfl, fun {a b} hab => ?_, fun {a b c} hab hbc => ?_⟩
    · show b.1 = a.1 ∨ s s(b.1, a.1) = true
      rcases hab with hab | hab
      · exact Or.inl hab.symm
      · exact Or.inr (by rw [Sym2.eq_swap]; exact hab)
    · show a.1 = c.1 ∨ s s(a.1, c.1) = true
      by_cases hab0 : a.1 = b.1
      · rcases hbc with hbc | hbc
        · exact Or.inl (hab0.trans hbc)
        · exact Or.inr (by rw [hab0]; exact hbc)
      · by_cases hbc0 : b.1 = c.1
        · exact Or.inr (by rw [← hbc0]; exact Or.resolve_left hab hab0)
        · by_cases hac0 : a.1 = c.1
          · exact Or.inl hac0
          · have hs1 : s s(a.1, b.1) = true := Or.resolve_left hab hab0
            have hs2 : s s(b.1, c.1) = true := Or.resolve_left hbc hbc0
            have ht := h.transitive a.1 b.1 c.1 a.2 b.2 c.2 hab0 hbc0 hac0
            rw [hs1, hs2] at ht
            exact Or.inr (by simpa using ht)
  obtain ⟨k, idx, hidx, hiff⟩ := exists_index_of_setoid (⟨_, hr⟩ : Setoid E(G))
  obtain ⟨cls, hcls⟩ : ∃ cls : β → ℕ, ∀ e (he : e ∈ E(G)), cls e = idx ⟨e, he⟩ :=
    ⟨fun e => if hx : e ∈ E(G) then idx ⟨e, hx⟩ else 0, fun e he => dite_eq_left he⟩
  have hclsIff : ∀ x y (hx : x ∈ E(G)) (hy : y ∈ E(G)),
      cls x = cls y ↔ (x = y ∨ s s(x, y) = true) := by
    intro x y hx hy
    rw [hcls x hx, hcls y hy]
    exact hiff ⟨x, hx⟩ ⟨y, hy⟩
  refine ⟨k, fun e => (cls e, p e), ?_, ?_, ?_⟩
  · intro v e g hev hgv hne hcl
    have hcl' : cls e = cls g := hcl
    have hs : s s(e, g) = true :=
      Or.resolve_left ((hclsIff e g hev.edge_mem hgv.edge_mem).1 hcl') hne
    exact ne_of_clauses3 hs (h.opposite v e g hev hgv hne).1 (h.opposite v e g hev hgv hne).2
  · intro v e hev
    obtain ⟨g, hgv, hne, hs⟩ := h.partner v e hev
    refine ⟨g, hgv, hne, ?_⟩
    show cls g = cls e
    exact (hclsIff g e hgv.edge_mem hev.edge_mem).2 (Or.inr (by rw [Sym2.eq_swap]; exact hs))
  · intro e he
    show cls e < k
    rw [hcls e he]
    exact hidx _

/-- The same-class Boolean function of a local ecd colouring satisfies the existence clauses. -/
theorem existenceClauses_of_localECDColoring {k : ℕ} {f : β → ℕ × Bool}
    (hf : LocalECDColoring G k f) : ExistenceClauses G (sameClass f) (fun e => (f e).2) := by
  obtain ⟨hA, hB, -⟩ := hf
  refine ⟨?_, ?_, ?_⟩
  · intro v e g hev hgv hne
    refine clauses3_of_imp (fun hs => ?_)
    rw [sameClass_mk] at hs
    exact hA v e g hev hgv hne (of_decide_eq_true hs)
  · intro v e hev
    obtain ⟨g, hgv, hne, hc⟩ := hB v e hev
    exact ⟨g, hgv, hne, by rw [sameClass_mk]; exact decide_eq_true hc.symm⟩
  · intro a b c _ _ _ _ _ _
    simp only [sameClass_mk]
    by_cases hab : (f a).1 = (f b).1
    · by_cases hbc : (f b).1 = (f c).1
      · simp [hab, hbc]
      · simp [hab, hbc]
    · simp [hab]

/-- The existence encoding (clauses 1-3) is satisfiable iff `G` has an ecd. -/
theorem existenceClauses_satisfiable_iff [G.Loopless] (hE : E(G).Finite) :
    (∃ s p, ExistenceClauses G s p) ↔ Nonempty (Graph.EvenCycleDecomposition G) := by
  constructor
  · rintro ⟨s, p, h⟩
    obtain ⟨k, f, hf⟩ := localECDColoring_of_existenceClauses hE h
    obtain ⟨D, -, -⟩ := localECDColouringOn_implies_hasKECD hE hf
    exact ⟨D⟩
  · rintro ⟨D⟩
    obtain ⟨f, hf⟩ := (hasKECD_iff_exists_localECDColouring hE).mp (hasKECD_count D)
    exact ⟨_, _, existenceClauses_of_localECDColoring hf⟩

/-- The symmetry-breaking clause 4 does not change satisfiability of the existence encoding. -/
theorem existenceClauses_symmetry_satisfiable_iff [LinearOrder β] [G.Loopless] (hE : E(G).Finite) :
    (∃ s p, ExistenceClauses G s p ∧ ExistenceSymmetry G s p) ↔
      Nonempty (Graph.EvenCycleDecomposition G) := by
  constructor
  · rintro ⟨s, p, h, -⟩
    exact (existenceClauses_satisfiable_iff hE).mp ⟨s, p, h⟩
  · rintro ⟨D⟩
    obtain ⟨f, hf⟩ := (hasKECD_iff_exists_localECDColouring hE).mp (hasKECD_count D)
    obtain ⟨g, hg, N1, -⟩ := exists_normalized_localECDColoring hE hf
    refine ⟨sameClass g, fun e => (g e).2, existenceClauses_of_localECDColoring hg, ?_⟩
    unfold ExistenceSymmetry
    intro e he
    rcases N1 e he with h1 | ⟨h, hh, hlt, hgh⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h, hh, hlt, by rw [sameClass_mk]; exact decide_eq_true hgh.symm⟩

end MECD.SATEncoding
