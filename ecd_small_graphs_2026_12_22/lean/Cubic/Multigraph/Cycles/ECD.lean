module

public import Cubic.Multigraph.Decomposition
public import Mathlib.Data.ENat.Lattice

@[expose] public section

/-!
# Even-cycle decomposition palettes and the ecd index

A graph `G` has a `k`-ecd when it has an even-cycle decomposition whose cycles can be coloured by
`Fin k` so that distinct cycles of one colour have disjoint vertex supports. The ecd index is the
least such `k`.

The paper's graphs are loopless multigraphs with parallel edges allowed; a cycle of an
even-cycle decomposition may be a digon formed by two parallel edges. All notions are stated on
`Graph α β` with `Graph.Walk.Cycle` and `Graph.EvenCycleDecomposition`.

* `Graph.HasKECD G k`: `G` has a `k`-ecd.
* `Graph.IsECDIndex G k`: `k` is the least palette size of a `k`-ecd.
* `Graph.ecdIndex G : ℕ∞`: the least `k` with `HasKECD G k`, and `⊤` when no such `k` exists.
-/

namespace Graph

variable {α β : Type*}

/-- A `k`-ecd: an even-cycle decomposition with a `Fin k`-colouring of its cycles in which
distinct cycles of the same colour have disjoint vertex supports. -/
def HasKECD (G : Graph α β) (k : ℕ) : Prop :=
  ∃ D : Graph.EvenCycleDecomposition G, ∃ c : Fin D.count → Fin k,
    ∀ i j : Fin D.count, i ≠ j → c i = c j →
      Disjoint (D.cycles i).vertexSupport (D.cycles j).vertexSupport

/-- `k` is the ecd index of `G`: a `k`-ecd exists and no smaller palette suffices. -/
def IsECDIndex (G : Graph α β) (k : ℕ) : Prop :=
  HasKECD G k ∧ ∀ l : ℕ, HasKECD G l → k ≤ l

/-- The ecd index as an extended natural number; `⊤` when no ecd exists. -/
noncomputable def ecdIndex (G : Graph α β) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : HasKECD G k), (k : ℕ∞)

theorem hasKECD_mono {G : Graph α β} {k l : ℕ} (hkl : k ≤ l) (h : HasKECD G k) :
    HasKECD G l := by
  obtain ⟨D, c, hc⟩ := h
  refine ⟨D, fun i => Fin.castLE hkl (c i), ?_⟩
  intro i j hij heq
  exact hc i j hij (Fin.castLE_injective hkl heq)

theorem ecdIndex_le_of_hasKECD {G : Graph α β} {k : ℕ} (h : HasKECD G k) :
    ecdIndex G ≤ k :=
  iInf₂_le k h

theorem le_ecdIndex {G : Graph α β} {k : ℕ} (h : ∀ l : ℕ, HasKECD G l → k ≤ l) :
    (k : ℕ∞) ≤ ecdIndex G :=
  le_iInf₂ fun l hl => by exact_mod_cast h l hl

theorem ecdIndex_eq_of_isECDIndex {G : Graph α β} {k : ℕ} (h : IsECDIndex G k) :
    ecdIndex G = k :=
  le_antisymm (ecdIndex_le_of_hasKECD h.1) (le_ecdIndex h.2)

theorem isECDIndex_of_ecdIndex_eq {G : Graph α β} {k : ℕ} (hk : HasKECD G k)
    (h : ecdIndex G = k) : IsECDIndex G k := by
  refine ⟨hk, fun l hl => ?_⟩
  have hle : ecdIndex G ≤ l := ecdIndex_le_of_hasKECD hl
  rw [h] at hle
  exact_mod_cast hle

theorem isECDIndex_iff_hasKECD_and_ecdIndex {G : Graph α β} {k : ℕ} :
    IsECDIndex G k ↔ HasKECD G k ∧ ecdIndex G = k :=
  ⟨fun h => ⟨h.1, ecdIndex_eq_of_isECDIndex h⟩,
    fun h => isECDIndex_of_ecdIndex_eq h.1 h.2⟩

/-- Assembly of a `k`-ecd from one list of cycles, each tagged by its colour in `Fin k`.

Every listed cycle has even length. Every edge of `G` lies in some listed cycle (`hcov`). No two
distinct listed cycles share an edge (`hedge`), so the listed cycles form the even-cycle
decomposition, and the cover is unique. Two distinct listed cycles of one colour have disjoint
vertex supports (`hvert`), which is the colouring condition of `HasKECD`. -/
theorem hasKECD_of_list {G : Graph α β} {k : ℕ}
    (Lst : List (Fin k × Walk.Cycle (G := G)))
    (heven : ∀ p ∈ Lst, Even p.2.walk.length)
    (hcov : ∀ e, e ∈ E(G) ↔ ∃ p ∈ Lst, e ∈ p.2.walk.edges)
    (hedge : Lst.Pairwise fun p q => ∀ e, e ∈ p.2.walk.edges → e ∈ q.2.walk.edges → False)
    (hvert : Lst.Pairwise fun p q => p.1 = q.1 → Disjoint p.2.vertexSupport q.2.vertexSupport) :
    G.HasKECD k := by
  refine ⟨{ count := Lst.length
            cycles := fun i => (Lst[i.val]'i.isLt).2
            even := fun i => heven _ (List.getElem_mem _)
            covers := ?_
            unique := ?_ }, fun i => (Lst[i.val]'i.isLt).1, ?_⟩
  · intro e
    rw [hcov e]
    constructor
    · rintro ⟨p, hp, hep⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      exact ⟨⟨i, hi⟩, hep⟩
    · rintro ⟨i, hi⟩
      exact ⟨_, List.getElem_mem _, hi⟩
  · intro e i j hi hj
    by_contra hij
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact List.pairwise_iff_getElem.mp hedge i.val j.val i.isLt j.isLt hlt e hi hj
    · exact List.pairwise_iff_getElem.mp hedge j.val i.val j.isLt i.isLt hlt e hj hi
  · intro i j hij hc
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact List.pairwise_iff_getElem.mp hvert i.val j.val i.isLt j.isLt hlt hc
    · exact (List.pairwise_iff_getElem.mp hvert j.val i.val j.isLt i.isLt hlt hc.symm).symm

end Graph
