module

public import Cubic.Multigraph.Degree
public import Mathlib.Data.Finset.Card
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-! Degree depends only on the selected edges incident at the vertex being counted. -/

namespace Graph

variable {α β : Type*} (G : Graph α β) {S T : Set β} {x : α}

theorem selectedDegree_congrAt (h : ∀ e, G.Inc e x → (e ∈ S ↔ e ∈ T)) :
    G.selectedDegree S x = G.selectedDegree T x := by
  let ie : {e : β // G.Inc e x ∧ e ∈ S} ≃ {e : β // G.Inc e x ∧ e ∈ T} :=
    { toFun := fun e => ⟨e.val, e.property.1, (h e.val e.property.1).mp e.property.2⟩
      invFun := fun e => ⟨e.val, e.property.1, (h e.val e.property.1).mpr e.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let le : {e : β // G.IsLoopAt e x ∧ e ∈ S} ≃
      {e : β // G.IsLoopAt e x ∧ e ∈ T} :=
    { toFun := fun e => ⟨e.val, e.property.1,
        (h e.val e.property.1.inc_left).mp e.property.2⟩
      invFun := fun e => ⟨e.val, e.property.1,
        (h e.val e.property.1.inc_left).mpr e.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold selectedDegree
  rw [Nat.card_congr ie, Nat.card_congr le]

theorem degree_eq_selectedDegree_of_inc_subset (h : ∀ e, G.Inc e x → e ∈ S) :
    G.degree x = G.selectedDegree S x := by
  rw [← selectedDegree_edgeSet]
  apply selectedDegree_congrAt
  intro e he
  exact iff_of_true he.edge_mem (h e he)

/-- A distinct list of exactly the incident edges counts degree at a loop-free vertex.
This supports finite degree certificates for any degree and any ambient name type. -/
theorem degree_eq_length_of_incident_list (L : List β) (hn : L.Nodup)
    (hinc : ∀ e, G.Inc e x ↔ e ∈ L) (hloop : ∀ e, ¬ G.IsLoopAt e x) :
    G.degree x = L.length := by
  classical
  let ie : {e : β // G.Inc e x} ≃ {e : β // e ∈ L.toFinset} :=
    { toFun := fun e => ⟨e.val, by
        simpa only [List.mem_toFinset] using (hinc e.val).mp e.property⟩
      invFun := fun e => ⟨e.val, (hinc e.val).mpr (by
        simpa only [List.mem_toFinset] using e.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : IsEmpty {e : β // G.IsLoopAt e x} := ⟨fun e => hloop e.val e.property⟩
  have hlo : Nat.card {e : β // G.IsLoopAt e x} = 0 := Nat.card_of_isEmpty
  unfold degree
  rw [Nat.card_congr ie, hlo, Nat.add_zero,
    Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup hn]

end Graph
