module

public import MECD.Core
public import MECD.CycleProperties
public import MECD.CycleAssembly
public import Cubic.Multigraph.CycleEdgeSides

@[expose] public section

/-! Colourings and the ecd index (paper P02, P04; E2b, continued by E2c).

P02 (`prop:ecd_coloring_characterization`, realisation): for a loopless finite multigraph `G`,
`Graph.HasKECD G k` holds iff there is a local ecd colouring `f` with classes `< k`
(`hasKECD_iff_exists_localECDColouring`). The fixed-map form (geometric colourings against local
ones) is in `MECD.PaperScopeColoring`.

P04 (`prop:ecd_index_chromatic_index`, Bonisoli): a `2k`-regular loopless finite multigraph has
ecd index `k` iff it has a proper `2k`-edge-colouring (`isECDIndex_iff_exists_properEdgeColouring`).
Multigraph scope: parallel edges and digons allowed, as in the paper. Colourings are natural-valued
and bounded on `E(G)` only, so `k = 0` with an ambient edge type is correct. -/

namespace MECD

open Graph
open scoped Classical

variable {α β : Type*} {G : Graph α β}

/-- The edges of `E(G)` incident with `x`, as a finite set (for a finite `E(G)`). -/
noncomputable def incFinset (hE : E(G).Finite) (x : α) : Finset β :=
  hE.toFinset.filter (fun e => G.Inc e x)

theorem mem_incFinset {hE : E(G).Finite} {x : α} {e : β} :
    e ∈ incFinset hE x ↔ e ∈ E(G) ∧ G.Inc e x := by
  unfold incFinset
  rw [Finset.mem_filter, Set.Finite.mem_toFinset]

/-- The incident edges of a vertex of a finite loopless graph are counted by its degree. -/
theorem card_incFinset [G.Loopless] (hE : E(G).Finite) (x : α) :
    (incFinset hE x).card = G.degree x := by
  rw [Graph.degree_eq_incidence_card, ← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun e => by
    rw [mem_incFinset]
    exact ⟨fun h => h.2, fun h => ⟨mem_edgeSet_of_inc h, h⟩⟩)

/-- A proper colouring with at most `m` colours on `E(G)` gives degree at most `m`. -/
theorem degree_le_of_properColouring [G.Loopless] (hE : E(G).Finite) {m : ℕ} {c : β → ℕ}
    (hc : ∀ e ∈ E(G), c e < m) (hp : ProperEdgeColoring G c) (x : α) :
    G.degree x ≤ m := by
  rw [← card_incFinset hE x]
  have hinj : Set.InjOn c (incFinset hE x : Set β) := by
    intro a ha b hb hab
    by_contra hne
    exact hp x a b (mem_incFinset.mp ha).2 (mem_incFinset.mp hb).2 hne hab
  have hsub : (incFinset hE x).image c ⊆ Finset.range m := by
    intro t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_range.mpr (hc a (mem_incFinset.mp ha).1)
  calc (incFinset hE x).card = ((incFinset hE x).image c).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range m).card := Finset.card_le_card hsub
    _ = m := Finset.card_range m

/-! ### P02: realisation of ecd colourings -/

/-- An ecd of `G` gives a local ecd colouring: the class of an edge is the class of its cycle, and
the parity bit is a proper side colouring of that cycle (`Walk.Cycle.exists_proper_side`). -/
theorem localECDColouring_of_coloured_decomposition [G.Loopless] {k : ℕ}
    (D : Graph.EvenCycleDecomposition G) (cl : Fin D.count → Fin k)
    (hcl : ∀ i j, i ≠ j → cl i = cl j →
      Disjoint (D.cycles i).vertexSupport (D.cycles j).vertexSupport) :
    ∃ f : β → ℕ × Bool, LocalECDColoring G k f ∧
      ∀ i e, e ∈ (D.cycles i).walk.edges → (f e).1 = (cl i : ℕ) := by
  have hs : ∀ i : Fin D.count, ∃ s : β → Bool, ∀ v e f,
      e ∈ (D.cycles i).walk.edges → f ∈ (D.cycles i).walk.edges →
        G.Inc e v → G.Inc f v → e ≠ f → s e ≠ s f := fun i =>
    Graph.Walk.Cycle.exists_proper_side (D.cycles i) (D.even i)
  choose s hsSpec using hs
  let f : β → ℕ × Bool := fun e =>
    if hex : ∃ i, e ∈ (D.cycles i).walk.edges then
      ((cl (Classical.choose hex) : ℕ), s (Classical.choose hex) e)
    else (0, false)
  have hval : ∀ (i : Fin D.count) (e : β), e ∈ (D.cycles i).walk.edges →
      f e = ((cl i : ℕ), s i e) := by
    intro i e hie
    have hex : ∃ j, e ∈ (D.cycles j).walk.edges := ⟨i, hie⟩
    have hj := D.unique (Classical.choose_spec hex) hie
    simp only [f, dite_eq_left hex]
    rw [hj]
  have hcls : ∀ (i : Fin D.count) (e : β), e ∈ (D.cycles i).walk.edges →
      (f e).1 = (cl i : ℕ) := fun i e hie => by
    rw [hval i e hie]
  refine ⟨f, ⟨?_, ?_, ?_⟩, hcls⟩
  · intro v e e' hev hev' hne hc hb
    obtain ⟨i, hi⟩ := (D.covers e).mp (mem_edgeSet_of_inc hev)
    obtain ⟨j, hj⟩ := (D.covers e').mp (mem_edgeSet_of_inc hev')
    have hcl2 : (cl i : ℕ) = (cl j : ℕ) := (hcls i e hi).symm.trans (hc.trans (hcls j e' hj))
    by_cases hij : i = j
    · subst hij
      rw [hval i e hi, hval i e' hj] at hb
      exact hsSpec i v e e' hi hj hev hev' hne hb
    · exact Set.disjoint_left.mp (hcl i j hij (Fin.ext hcl2))
        (cycle_mem_vertexSupport_of_inc (D.cycles i) hi hev)
        (cycle_mem_vertexSupport_of_inc (D.cycles j) hj hev')
  · intro v e hev
    obtain ⟨i, hi⟩ := (D.covers e).mp (mem_edgeSet_of_inc hev)
    obtain ⟨h, hh, hvh, hne⟩ := cycle_exists_partner (D.cycles i) hi hev
    exact ⟨h, hvh, hne, by rw [hcls i h hh, hcls i e hi]⟩
  · intro e he
    obtain ⟨i, hi⟩ := (D.covers e).mp he
    rw [hcls i e hi]
    exact (cl i).isLt

theorem hasKECD_implies_localECDColouring [G.Loopless] {k : ℕ} (h : Graph.HasKECD G k) :
    ∃ f : β → ℕ × Bool, LocalECDColoring G k f := by
  obtain ⟨D, cl, hcl⟩ := h
  obtain ⟨f, hf, -⟩ := localECDColouring_of_coloured_decomposition D cl hcl
  exact ⟨f, hf⟩

/-- P02 (realisation): for a loopless finite multigraph, an ecd with `k` classes exists iff a local
ecd colouring with `k` classes exists. -/
theorem hasKECD_iff_exists_localECDColouring [G.Loopless] (hE : E(G).Finite) {k : ℕ} :
    Graph.HasKECD G k ↔ ∃ f : β → ℕ × Bool, LocalECDColoring G k f :=
  ⟨fun h => hasKECD_implies_localECDColouring h,
    fun ⟨_, hf⟩ => localECDColouringOn_implies_hasKECD hE hf⟩

/-! ### P04: the ecd index of a `2k`-regular graph -/

/-- Packing a class and a bit into one colour `2a + b` is injective on pairs. -/
theorem pack_injective {a a' : ℕ} {b b' : Bool}
    (h : 2 * a + (if b then 1 else 0) = 2 * a' + (if b' then 1 else 0)) :
    a = a' ∧ b = b' := by
  cases b <;> cases b' <;> simp at h ⊢ <;> omega

/-- A local ecd colouring gives a proper colouring with palette `2 * class + bit`. -/
theorem properColouring_of_localECDColouring {k : ℕ} {f : β → ℕ × Bool}
    (hf : LocalECDColoring G k f) :
    ∃ c : β → ℕ, (∀ e ∈ E(G), c e < 2 * k) ∧ ProperEdgeColoring G c := by
  obtain ⟨hsep, _hpart, hbound⟩ := hf
  refine ⟨fun e => 2 * (f e).1 + (if (f e).2 then 1 else 0), ?_, ?_⟩
  · intro e he
    have hk := hbound e he
    show 2 * (f e).1 + (if (f e).2 then 1 else 0) < 2 * k
    split_ifs <;> omega
  · intro v e h hev hhv hne hc
    have hc' : 2 * (f e).1 + (if (f e).2 then 1 else 0) =
        2 * (f h).1 + (if (f h).2 then 1 else 0) := hc
    by_cases hcl : (f e).1 = (f h).1
    · exact hsep v e h hev hhv hne hcl (pack_injective hc').2
    · exact hcl (pack_injective hc').1

/-- A proper colouring with palette `2k` on a `2k`-regular graph gives a local ecd colouring. -/
theorem localECDColouring_of_properColouring [G.Loopless] (hE : E(G).Finite) {k : ℕ}
    (hreg : ∀ v ∈ V(G), G.degree v = 2 * k) {c : β → ℕ} (hc : ∀ e ∈ E(G), c e < 2 * k)
    (hp : ProperEdgeColoring G c) :
    LocalECDColoring G k (fun e => (c e / 2, decide (c e % 2 = 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v e h hev hhv hne hcl hb
    have hne' : c e ≠ c h := hp v e h hev hhv hne
    have hcl' : c e / 2 = c h / 2 := hcl
    have key : c e % 2 ≠ c h % 2 := by omega
    apply key
    have hb' : decide (c e % 2 = 1) = decide (c h % 2 = 1) := hb
    rcases Nat.mod_two_eq_zero_or_one (c e) with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one (c h) with h2 | h2 <;>
      simp [h1, h2] at hb' ⊢
  · intro v e hev
    have hvV : v ∈ V(G) := by
      obtain ⟨y, hl⟩ := hev
      exact hl.left_mem
    have he : e ∈ E(G) := mem_edgeSet_of_inc hev
    have hTcard : (incFinset hE v).card = 2 * k := by
      rw [card_incFinset hE v, hreg v hvV]
    have hinj : Set.InjOn c (incFinset hE v : Set β) := by
      intro a ha b hb hab
      by_contra hne
      exact hp v a b (mem_incFinset.mp ha).2 (mem_incFinset.mp hb).2 hne hab
    have hsub : (incFinset hE v).image c ⊆ Finset.range (2 * k) := by
      intro t ht
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_range.mpr (hc a (mem_incFinset.mp ha).1)
    have hcard : ((incFinset hE v).image c).card = (Finset.range (2 * k)).card := by
      rw [Finset.card_image_of_injOn hinj, hTcard, Finset.card_range]
    have himage : (incFinset hE v).image c = Finset.range (2 * k) :=
      Finset.eq_of_subset_of_card_le hsub hcard.ge
    have hcv : c e < 2 * k := hc e he
    obtain ⟨q, hq, hqne, hqdiv⟩ : ∃ q, q < 2 * k ∧ q ≠ c e ∧ q / 2 = c e / 2 :=
      ⟨if c e % 2 = 0 then c e + 1 else c e - 1,
        by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩
    have hqmem : q ∈ (incFinset hE v).image c := by
      rw [himage]
      exact Finset.mem_range.mpr hq
    obtain ⟨h, hhT, hch⟩ := Finset.mem_image.mp hqmem
    refine ⟨h, (mem_incFinset.mp hhT).2, ?_, ?_⟩
    · intro heq
      exact hqne (by rw [← hch, heq])
    · show c h / 2 = c e / 2
      rw [hch]
      exact hqdiv
  · intro e he
    show c e / 2 < k
    have := hc e he
    omega

/-- Bonisoli's characterization (P04): a `2k`-regular loopless finite multigraph has ecd index `k`
iff it has a proper `2k`-edge-colouring. -/
theorem isECDIndex_iff_exists_properEdgeColouring [G.Loopless] (hE : E(G).Finite)
    (hV : V(G).Nonempty) {k : ℕ} (hreg : ∀ v ∈ V(G), G.degree v = 2 * k) :
    Graph.IsECDIndex G k ↔ ∃ c : β → ℕ, (∀ e ∈ E(G), c e < 2 * k) ∧ ProperEdgeColoring G c := by
  constructor
  · rintro ⟨hk, -⟩
    obtain ⟨f, hf⟩ := hasKECD_implies_localECDColouring hk
    exact properColouring_of_localECDColouring hf
  · rintro ⟨c, hc, hp⟩
    have hkecd : Graph.HasKECD G k :=
      localECDColouringOn_implies_hasKECD hE (localECDColouring_of_properColouring hE hreg hc hp)
    refine ⟨hkecd, fun l hl => ?_⟩
    obtain ⟨v, hv⟩ := hV
    obtain ⟨f, hf⟩ := hasKECD_implies_localECDColouring hl
    obtain ⟨c', hc', hp'⟩ := properColouring_of_localECDColouring hf
    have hdeg := degree_le_of_properColouring hE hc' hp' v
    rw [hreg v hv] at hdeg
    omega

end MECD
