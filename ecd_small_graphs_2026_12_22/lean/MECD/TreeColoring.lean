module

public import MECD.TreeDecomposition
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

@[expose] public section

/-!
## Tree-decomposition colouring (paper P10, `thm:tree-decomposition-ecd-bound`)

A finite graph with a tree decomposition whose bags have at most `B` vertices is `B`-colourable,
that is `chi <= tw + 1` (`MECD.finite_treeDecomposition_bagCard_colorable`). The proof is the
standard greedy argument, based on a degeneracy lemma: if `W` is a nonempty vertex set and every
bag lies in `W`, then some `z in W` has at most `B - 1` neighbours in `W`.

The degeneracy lemma is proved by induction on the set `S` of tree nodes still in use. If `S` has
one node `s`, then `W` lies in `bag s`. Otherwise take a leaf `t` of the subtree spanned by `S`,
with unique neighbour `p` in `S`. If some `z` lies in `bag t` but not in `bag p`, then `t` is the
only node of `S` containing `z`, so every neighbour of `z` in `W` lies in `bag t`. Otherwise
`bag t` is contained in `bag p`, and `t` can be deleted from `S`.
-/

open scoped Classical

namespace MECD

namespace TreeColoring

/-- Walks inside `A` can avoid a leaf `t` whose only neighbour in `A` is `p`. -/
theorem walk_avoid_leaf {N : Type} {T : SimpleGraph N} {A : Set N} {t p : N}
    (hleaf : ∀ y ∈ A, T.Adj t y → y = p) {a b : N} (w : T.Walk a b)
    (hw : ∀ z ∈ w.support, z ∈ A) :
    (a ≠ t → b ≠ t → ∃ w' : T.Walk a b, ∀ z ∈ w'.support, z ∈ A ∧ z ≠ t) ∧
      (a = t → b ≠ t → ∃ w' : T.Walk p b, ∀ z ∈ w'.support, z ∈ A ∧ z ≠ t) := by
  induction w with
  | nil =>
    constructor
    · intro ha _
      refine ⟨SimpleGraph.Walk.nil, fun z hz => ?_⟩
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      rw [hz]
      exact ⟨hw _ (by simp), ha⟩
    · intro ha hb
      exact absurd ha hb
  | @cons a c b h w ih =>
    have hA : a ∈ A := hw a (by simp)
    have hw' : ∀ z ∈ w.support, z ∈ A := fun z hz => hw z (by simp [hz])
    obtain ⟨ih1, ih2⟩ := ih hw'
    constructor
    · intro hat hbt
      by_cases hct : c = t
      · obtain ⟨w', hw''⟩ := ih2 hct hbt
        have hap : a = p := hleaf a hA (by rw [← hct]; exact h.symm)
        subst hap
        exact ⟨w', hw''⟩
      · obtain ⟨w', hw''⟩ := ih1 hct hbt
        refine ⟨SimpleGraph.Walk.cons h w', fun z hz => ?_⟩
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact ⟨hA, hat⟩
        · exact hw'' z hz
    · intro hat hbt
      have hta : T.Adj t c := by rw [← hat]; exact h
      have hcp : c = p := hleaf c (hw c (by simp)) hta
      have hct : c ≠ t := (T.ne_of_adj hta).symm
      obtain ⟨w', hw''⟩ := ih1 hct hbt
      subst hcp
      exact ⟨w', hw''⟩

/-- A walk in the ambient graph whose support lies in `C` gives a reachability statement in the
induced graph. -/
theorem reach_induce {N : Type} {T : SimpleGraph N} {C : Set N} {a b : N} (w : T.Walk a b) :
    ∀ (ha : a ∈ C) (hb : b ∈ C), (∀ z ∈ w.support, z ∈ C) →
      (T.induce C).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction w with
  | nil => intro ha _ _; exact SimpleGraph.Reachable.refl _
  | @cons a u b h w ih =>
    intro ha hb hw
    have hu : u ∈ C := hw u (by simp)
    have hadj : (T.induce C).Adj ⟨a, ha⟩ ⟨u, hu⟩ := h
    exact hadj.reachable.trans (ih hu hb fun z hz => hw z (by simp [hz]))

/-- Walk-connectedness inside `C` gives connectedness of the induced graph. -/
theorem connected_induce_of_walks {N : Type} {T : SimpleGraph N} {C : Set N} (x0 : N)
    (hx0 : x0 ∈ C) (hC : ∀ x ∈ C, ∀ y ∈ C, ∃ w : T.Walk x y, ∀ z ∈ w.support, z ∈ C) :
    (T.induce C).Connected := by
  have : Nonempty C := ⟨⟨x0, hx0⟩⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨w, hw⟩ := hC x.1 x.2 y.1 y.2
  exact reach_induce w x.2 y.2 hw

/-- Connectedness of the induced graph gives walks inside the set. -/
theorem walk_of_connected_induce {N : Type} {T : SimpleGraph N} {C : Set N}
    (hC : (T.induce C).Connected) {x y : N} (hx : x ∈ C) (hy : y ∈ C) :
    ∃ w : T.Walk x y, ∀ z ∈ w.support, z ∈ C := by
  obtain ⟨p⟩ := hC.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  have key : ∀ (a b : C) (q : (T.induce C).Walk a b),
      ∃ w : T.Walk a.1 b.1, ∀ z ∈ w.support, z ∈ C := by
    intro a b q
    induction q with
    | @nil u =>
      refine ⟨SimpleGraph.Walk.nil, fun z hz => ?_⟩
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      rw [hz]
      exact u.2
    | @cons a' u' b' h q ih =>
      obtain ⟨w, hw⟩ := ih
      have h' : T.Adj a'.1 u'.1 := h
      refine ⟨SimpleGraph.Walk.cons h' w, fun z hz => ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact a'.2
      · exact hw z hz
  exact key ⟨x, hx⟩ ⟨y, hy⟩ p

/-- A walk from `t` to a different node leaves `t` through a neighbour lying on the walk. -/
theorem adj_of_walk_ne {N : Type} {T : SimpleGraph N} {t x : N} (w : T.Walk t x)
    (hx : x ≠ t) : ∃ y, T.Adj t y ∧ y ∈ w.support := by
  cases w with
  | nil => exact absurd rfl hx
  | cons h q => exact ⟨_, h, by simp⟩

/-- A set of nodes spanning a connected subgraph with at least two nodes has a leaf, i.e. a node
with a unique neighbour inside the set. -/
theorem exists_leaf {N : Type} [Fintype N] {T : SimpleGraph N} (hT : T.IsTree) {C : Set N}
    (hne : C.Nontrivial)
    (hC : ∀ x ∈ C, ∀ y ∈ C, ∃ w : T.Walk x y, ∀ z ∈ w.support, z ∈ C) :
    ∃ t ∈ C, ∃ p ∈ C, T.Adj t p ∧ ∀ y ∈ C, T.Adj t y → y = p := by
  obtain ⟨x0, hx0, y0, hy0, hxy⟩ := hne
  have : Nontrivial C :=
    ⟨⟨⟨x0, hx0⟩, ⟨y0, hy0⟩, fun h => hxy (congrArg Subtype.val h)⟩⟩
  have htree : (T.induce C).IsTree :=
    ⟨connected_induce_of_walks x0 hx0 hC, hT.isAcyclic.induce C⟩
  obtain ⟨t, ht⟩ := htree.exists_vert_degree_one_of_nontrivial
  obtain ⟨u, hu, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp ht
  refine ⟨t.1, t.2, u.1, u.2, hu, fun y hy hty => ?_⟩
  exact congrArg Subtype.val (huniq ⟨y, hy⟩ hty)

/-- Degeneracy: if every bag lies in the nonempty set `W`, the bags have at most `B` vertices and
the bags of the vertices of `W` form a tree decomposition of the graph on `W`, then some `z in W`
has fewer than `B` neighbours in `W`. This is the induction over the active set `S` of nodes. -/
theorem low_degree_aux {V : Type*} [DecidableEq V] {N : Type} [Fintype N]
    (H : SimpleGraph V) {T : SimpleGraph N} (hT : T.IsTree) (B : ℕ) (bag : N → Finset V)
    (W : Finset V) (hW : W.Nonempty) (hsub : ∀ x, bag x ⊆ W) (hcard : ∀ x, (bag x).card ≤ B) :
    ∀ n : ℕ, ∀ S : Finset N, S.card ≤ n → S.Nonempty →
      (∀ x ∈ S, ∀ y ∈ S, ∃ w : T.Walk x y, ∀ z ∈ w.support, z ∈ S) →
      (∀ v ∈ W, ∃ x ∈ S, v ∈ bag x) →
      (∀ u ∈ W, ∀ v ∈ W, H.Adj u v → ∃ x ∈ S, u ∈ bag x ∧ v ∈ bag x) →
      (∀ v x y, x ∈ S → y ∈ S → v ∈ bag x → v ∈ bag y →
        ∃ w : T.Walk x y, ∀ z ∈ w.support, z ∈ S ∧ v ∈ bag z) →
      ∃ v ∈ W, (W.filter (H.Adj v)).card < B := by
  intro n
  induction n with
  | zero =>
    intro S hS hne
    have := hne.card_pos
    exact absurd hS (by omega)
  | succ n ih =>
    intro S hS hne hconnS hcov hedge hrun
    by_cases h2 : 1 < S.card
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
      obtain ⟨t, ht, p, hp, htp, hleaf⟩ :=
        exists_leaf (C := (S : Set N)) hT ⟨a, ha, b, hb, hab⟩
          (fun x hx y hy => hconnS x hx y hy)
      have htS : t ∈ S := Finset.mem_coe.mp ht
      have hpS : p ∈ S := Finset.mem_coe.mp hp
      have hleafS : ∀ y ∈ S, T.Adj t y → y = p :=
        fun y hy h => hleaf y (Finset.mem_coe.mpr hy) h
      have hpt : p ≠ t := (T.ne_of_adj htp).symm
      by_cases hcase : ∃ v ∈ bag t, v ∉ bag p
      · -- the leaf `t` is the only node of `S` containing `z`
        obtain ⟨z, hzt, hzp⟩ := hcase
        refine ⟨z, hsub t hzt, ?_⟩
        have hsubset : W.filter (H.Adj z) ⊆ (bag t).erase z := by
          intro u hu
          obtain ⟨huW, hzu⟩ := Finset.mem_filter.mp hu
          obtain ⟨x, hxS, hzx, hux⟩ := hedge z (hsub t hzt) u huW hzu
          have hxt : x = t := by
            by_contra hxt
            obtain ⟨w, hw⟩ := hrun z t x htS hxS hzt hzx
            obtain ⟨y, hty, hy⟩ := adj_of_walk_ne w hxt
            have hyS : y ∈ S := (hw y hy).1
            have hzy : z ∈ bag y := (hw y hy).2
            have hyp : y = p := hleafS y hyS hty
            rw [hyp] at hzy
            exact hzp hzy
          rw [hxt] at hux
          exact Finset.mem_erase.mpr ⟨(H.ne_of_adj hzu).symm, hux⟩
        calc (W.filter (H.Adj z)).card ≤ ((bag t).erase z).card := Finset.card_le_card hsubset
          _ < B := by
            have := Finset.card_erase_add_one hzt
            have := hcard t
            omega
      · -- `bag t ⊆ bag p`: delete the leaf `t` from `S`
        simp only [not_exists, not_and, not_not] at hcase
        have hcardS : (S.erase t).card ≤ n := by
          have := Finset.card_erase_add_one htS
          omega
        have hpS' : p ∈ S.erase t := Finset.mem_erase.mpr ⟨hpt, hpS⟩
        have hconn' : ∀ x ∈ S.erase t, ∀ y ∈ S.erase t,
            ∃ w : T.Walk x y, ∀ z ∈ w.support, z ∈ S.erase t := by
          intro x hx y hy
          obtain ⟨hxt, hxS⟩ := Finset.mem_erase.mp hx
          obtain ⟨hyt, hyS⟩ := Finset.mem_erase.mp hy
          obtain ⟨w, hw⟩ := hconnS x hxS y hyS
          have hA : ∀ z ∈ w.support, z ∈ (S : Set N) := fun z hz => Finset.mem_coe.mpr (hw z hz)
          obtain ⟨w', hw'⟩ :=
            (walk_avoid_leaf (A := (S : Set N)) hleaf w hA).1 hxt hyt
          refine ⟨w', fun z hz => ?_⟩
          obtain ⟨hz1, hz2⟩ := hw' z hz
          exact Finset.mem_erase.mpr ⟨hz2, Finset.mem_coe.mp hz1⟩
        have hcov' : ∀ v ∈ W, ∃ x ∈ S.erase t, v ∈ bag x := by
          intro v hv
          obtain ⟨x, hxS, hvx⟩ := hcov v hv
          by_cases hxt : x = t
          · rw [hxt] at hvx
            exact ⟨p, hpS', hcase v hvx⟩
          · exact ⟨x, Finset.mem_erase.mpr ⟨hxt, hxS⟩, hvx⟩
        have hedge' : ∀ u ∈ W, ∀ v ∈ W, H.Adj u v → ∃ x ∈ S.erase t, u ∈ bag x ∧ v ∈ bag x := by
          intro u hu v hv huv
          obtain ⟨x, hxS, hux, hvx⟩ := hedge u hu v hv huv
          by_cases hxt : x = t
          · rw [hxt] at hux hvx
            exact ⟨p, hpS', hcase u hux, hcase v hvx⟩
          · exact ⟨x, Finset.mem_erase.mpr ⟨hxt, hxS⟩, hux, hvx⟩
        have hrun' : ∀ v x y, x ∈ S.erase t → y ∈ S.erase t → v ∈ bag x → v ∈ bag y →
            ∃ w : T.Walk x y, ∀ z ∈ w.support, z ∈ S.erase t ∧ v ∈ bag z := by
          intro v x y hx hy hvx hvy
          obtain ⟨hxt, hxS⟩ := Finset.mem_erase.mp hx
          obtain ⟨hyt, hyS⟩ := Finset.mem_erase.mp hy
          obtain ⟨w, hw⟩ := hrun v x y hxS hyS hvx hvy
          have hA : ∀ z ∈ w.support, z ∈ {z : N | z ∈ S ∧ v ∈ bag z} :=
            fun z hz => hw z hz
          have hleafA : ∀ y ∈ {z : N | z ∈ S ∧ v ∈ bag z}, T.Adj t y → y = p :=
            fun y hy h => hleafS y (show y ∈ S ∧ v ∈ bag y from hy).1 h
          obtain ⟨w', hw'⟩ := (walk_avoid_leaf hleafA w hA).1 hxt hyt
          refine ⟨w', fun z hz => ?_⟩
          obtain ⟨hz1, hz2⟩ := hw' z hz
          obtain ⟨hzS, hzv⟩ : z ∈ S ∧ v ∈ bag z := hz1
          exact ⟨Finset.mem_erase.mpr ⟨hz2, hzS⟩, hzv⟩
        exact ih (S.erase t) hcardS ⟨p, hpS'⟩ hconn' hcov' hedge' hrun'
    · -- a single node `s`: all of `W` lies in its bag
      have hS1 : S.card = 1 := by
        have := hne.card_pos
        omega
      obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hS1
      obtain ⟨z, hz⟩ := hW
      have hWbag : W ⊆ bag s := by
        intro u hu
        obtain ⟨x, hx, hux⟩ := hcov u hu
        rw [Finset.mem_singleton.mp hx] at hux
        exact hux
      refine ⟨z, hz, ?_⟩
      have hsub' : W.filter (H.Adj z) ⊆ W.erase z := by
        intro u hu
        obtain ⟨huW, hzu⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_erase.mpr ⟨(H.ne_of_adj hzu).symm, huW⟩
      calc (W.filter (H.Adj z)).card ≤ (W.erase z).card := Finset.card_le_card hsub'
        _ < W.card := Finset.card_erase_lt_of_mem hz
        _ ≤ (bag s).card := Finset.card_le_card hWbag
        _ ≤ B := hcard s

/-- Degeneracy for a tree decomposition whose bags lie in `W`. -/
theorem exists_low_degree {V : Type*} [DecidableEq V] {N : Type} [Fintype N]
    (H : SimpleGraph V) {T : SimpleGraph N} (hT : T.IsTree) (B : ℕ) (bag : N → Finset V)
    (W : Finset V) (hW : W.Nonempty) (hsub : ∀ x, bag x ⊆ W) (hcard : ∀ x, (bag x).card ≤ B)
    (hcov : ∀ v ∈ W, ∃ x, v ∈ bag x)
    (hedge : ∀ u ∈ W, ∀ v ∈ W, H.Adj u v → ∃ x, u ∈ bag x ∧ v ∈ bag x)
    (hconn : ∀ v x y, v ∈ bag x → v ∈ bag y → ∃ w : T.Walk x y, ∀ z ∈ w.support, v ∈ bag z) :
    ∃ v ∈ W, (W.filter (H.Adj v)).card < B := by
  obtain ⟨v0, hv0⟩ := hW
  obtain ⟨x0, _⟩ := hcov v0 hv0
  refine low_degree_aux H hT B bag W ⟨v0, hv0⟩ hsub hcard _ Finset.univ (le_refl _)
    ⟨x0, Finset.mem_univ _⟩ ?_ ?_ ?_ ?_
  · intro x _ y _
    obtain ⟨w⟩ := hT.connected.preconnected x y
    exact ⟨w, fun z _ => Finset.mem_univ z⟩
  · intro v hv
    obtain ⟨x, hx⟩ := hcov v hv
    exact ⟨x, Finset.mem_univ _, hx⟩
  · intro u hu v hv huv
    obtain ⟨x, hx⟩ := hedge u hu v hv huv
    exact ⟨x, Finset.mem_univ _, hx⟩
  · intro v x y _ _ hx hy
    obtain ⟨w, hw⟩ := hconn v x y hx hy
    exact ⟨w, fun z hz => ⟨Finset.mem_univ z, hw z hz⟩⟩

/-- Greedy colouring: for every finite vertex set `W`, a `B`-colouring of `H` restricted to `W`,
provided every bag has at most `B` vertices and `B >= 1`. -/
theorem colour_aux {V : Type*} [DecidableEq V] [Fintype V] {N : Type} [Fintype N]
    (H : SimpleGraph V) {T : SimpleGraph N} (hT : T.IsTree) (B : ℕ) (hB : 0 < B)
    (bag : N → Finset V) (hcard : ∀ x, (bag x).card ≤ B) (hcov : ∀ v, ∃ x, v ∈ bag x)
    (hedge : ∀ ⦃u v⦄, H.Adj u v → ∃ x, u ∈ bag x ∧ v ∈ bag x)
    (hconn : ∀ v x y, v ∈ bag x → v ∈ bag y → ∃ w : T.Walk x y, ∀ z ∈ w.support, v ∈ bag z) :
    ∀ n : ℕ, ∀ W : Finset V, W.card = n →
      ∃ c : V → Fin B, ∀ u ∈ W, ∀ v ∈ W, H.Adj u v → c u ≠ c v := by
  intro n
  induction n with
  | zero =>
    intro W hW
    refine ⟨fun _ => ⟨0, hB⟩, fun u hu => ?_⟩
    rw [Finset.card_eq_zero.mp hW] at hu
    simp at hu
  | succ n ih =>
    intro W hW
    have hWne : W.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨z, hzW, hdeg⟩ := exists_low_degree H hT B (fun x => bag x ∩ W) W hWne
      (fun x => Finset.inter_subset_right)
      (fun x => (Finset.card_le_card Finset.inter_subset_left).trans (hcard x))
      (fun v hv => by
        obtain ⟨x, hx⟩ := hcov v
        exact ⟨x, Finset.mem_inter.mpr ⟨hx, hv⟩⟩)
      (fun u hu v hv huv => by
        obtain ⟨x, hux, hvx⟩ := hedge huv
        exact ⟨x, Finset.mem_inter.mpr ⟨hux, hu⟩, Finset.mem_inter.mpr ⟨hvx, hv⟩⟩)
      (fun v x y hx hy => by
        obtain ⟨w, hw⟩ := hconn v x y (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1
        exact ⟨w, fun z hz => Finset.mem_inter.mpr ⟨hw z hz, (Finset.mem_inter.mp hx).2⟩⟩)
    have hcardErase : (W.erase z).card = n := by
      rw [Finset.card_erase_of_mem hzW]
      omega
    obtain ⟨c', hc'⟩ := ih (W.erase z) hcardErase
    have hk : ∃ k : Fin B, ∀ u ∈ W.erase z, H.Adj z u → c' u ≠ k := by
      by_contra hcon
      have hall : ∀ k : Fin B, ∃ u ∈ W.filter (H.Adj z), c' u = k := by
        intro k
        by_contra hk'
        apply hcon
        exact ⟨k, fun u hu hzu hck => hk' ⟨u, Finset.mem_filter.mpr
          ⟨Finset.mem_of_mem_erase hu, hzu⟩, hck⟩⟩
      have hsurj : (Finset.univ : Finset (Fin B)) ⊆ (W.filter (H.Adj z)).image c' := by
        intro k _
        obtain ⟨u, hu, hck⟩ := hall k
        exact Finset.mem_image.mpr ⟨u, hu, hck⟩
      have h1 := Finset.card_le_card hsurj
      have h2 : ((W.filter (H.Adj z)).image c').card ≤ (W.filter (H.Adj z)).card :=
        Finset.card_image_le
      rw [Finset.card_univ, Fintype.card_fin] at h1
      omega
    obtain ⟨k, hk⟩ := hk
    refine ⟨Function.update c' z k, fun u hu w hw huw => ?_⟩
    by_cases hu' : u = z
    · by_cases hw' : w = z
      · exact absurd huw (by rw [hu', hw']; exact H.irrefl)
      · have hzw : H.Adj z w := by rw [← hu']; exact huw
        rw [hu', Function.update_self, Function.update_of_ne hw']
        exact (hk w (Finset.mem_erase.mpr ⟨hw', hw⟩) hzw).symm
    · by_cases hw' : w = z
      · have hzu : H.Adj z u := by rw [← hw']; exact huw.symm
        rw [hw', Function.update_self, Function.update_of_ne hu']
        exact hk u (Finset.mem_erase.mpr ⟨hu', hu⟩) hzu
      · rw [Function.update_of_ne hu', Function.update_of_ne hw']
        exact hc' u (Finset.mem_erase.mpr ⟨hu', hu⟩) w (Finset.mem_erase.mpr ⟨hw', hw⟩) huw

end TreeColoring

/-- A finite graph with a tree decomposition whose bags have at most `B` vertices is
`B`-colourable (equivalently, `chi <= treewidth + 1`). Paper P10 (`thm:tree-decomposition-ecd-bound`)
uses this for the cycle conflict graph. -/
theorem finite_treeDecomposition_bagCard_colorable {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (B : ℕ) (TD : TreeDecomposition H)
    (hbag : ∀ x, (TD.bag x).card ≤ B) :
    H.Colorable B := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · have hempty : IsEmpty V := ⟨fun v => by
      obtain ⟨x, hx⟩ := TD.vertex_cover v
      have h0 : TD.bag x = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (hbag x))
      simp [h0] at hx⟩
    exact ⟨SimpleGraph.Coloring.mk (fun v => isEmptyElim v) (by intro v; exact isEmptyElim v)⟩
  · have hconn : ∀ v x y, v ∈ TD.bag x → v ∈ TD.bag y →
        ∃ w : TD.tree.Walk x y, ∀ z ∈ w.support, v ∈ TD.bag z := by
      intro v x y hx hy
      obtain ⟨w, hw⟩ := TreeColoring.walk_of_connected_induce (TD.running_intersection v) hx hy
      exact ⟨w, fun z hz => hw z hz⟩
    obtain ⟨c, hc⟩ := TreeColoring.colour_aux H TD.tree_isTree B hB TD.bag hbag TD.vertex_cover
      TD.edge_cover hconn _ Finset.univ rfl
    exact ⟨SimpleGraph.Coloring.mk c (fun {a b} hab =>
      hc a (Finset.mem_univ a) b (Finset.mem_univ b) hab)⟩

end MECD
