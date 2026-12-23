module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.Common

@[expose] public section

/-! Graph-free palette counting for the Meredith gadget `K_{d,d-1}`.
A proper internal colouring leaves one colour missing at each incidence vertex,
and missing colours at distinct incidence vertices are distinct. -/

namespace MECD.Meredith

namespace Gadget

/-- Colors on the internal edges of one Meredith gadget. -/
def InternalColors (d : Nat) := Fin d → Fin (d - 1) → Fin d

/-- A proper internal palette assignment is injective along every incidence vertex and
every auxiliary vertex. -/
def IsProperInternal {d : Nat} (c : InternalColors d) : Prop :=
  (∀ i, Function.Injective (c i)) ∧
  (∀ j, Function.Injective (fun i => c i j))

/-- Colors used internally at incidence vertex `i`. -/
def rowColors {d : Nat} (c : InternalColors d) (i : Fin d) : Finset (Fin d) :=
  Finset.univ.image (c i)

theorem rowColors_card {d : Nat} (c : InternalColors d)
    (hproper : IsProperInternal c) (i : Fin d) : (rowColors c i).card = d - 1 := by
  rw [rowColors, Finset.card_image_of_injective Finset.univ (hproper.1 i),
    Finset.card_univ, Fintype.card_fin]

private theorem missingColor_card {d : Nat} [NeZero d] (c : InternalColors d)
    (hproper : IsProperInternal c) (i : Fin d) :
    (Finset.univ \ rowColors c i).card = 1 := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, rowColors_card c hproper i]
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  omega

/-- The unique color omitted from the internal edges at a fixed incidence vertex. -/
noncomputable def missingColor {d : Nat} [NeZero d] (c : InternalColors d)
    (hproper : IsProperInternal c) (i : Fin d) : Fin d := by
  have hcard : (Finset.univ \ rowColors c i).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, rowColors_card c hproper i]
    have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    omega
  have hpos : 0 < (Finset.univ \ rowColors c i).card := by omega
  exact Classical.choose (Finset.card_pos.mp hpos)

theorem missingColor_mem {d : Nat} [NeZero d] (c : InternalColors d)
    (hproper : IsProperInternal c) (i : Fin d) :
    missingColor c hproper i ∈ Finset.univ \ rowColors c i := by
  unfold missingColor
  exact Classical.choose_spec (Finset.card_pos.mp (by
    have hcard : (Finset.univ \ rowColors c i).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, rowColors_card c hproper i]
      have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
      omega
    omega))

theorem missingColor_not_used {d : Nat} [NeZero d] (c : InternalColors d)
    (hproper : IsProperInternal c) (i : Fin d) (j : Fin (d - 1)) :
    missingColor c hproper i ≠ c i j := by
  intro h
  have hmem : c i j ∈ rowColors c i := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have hnot := missingColor_mem c hproper i
  rw [h] at hnot
  exact (Finset.mem_sdiff.mp hnot).2 hmem

/-- Distinct incidence vertices omit distinct colors when every auxiliary sees a proper
`d`-coloring of all its incident internal edges. -/
theorem missingColor_injective {d : Nat} [NeZero d] (hd : 2 ≤ d)
    (c : InternalColors d) (hproper : IsProperInternal c) :
    Function.Injective (missingColor c hproper) := by
  classical
  intro i i' hmissing
  by_contra hne
  let z := missingColor c hproper i
  let row : Fin (d - 1) → Fin d := fun j =>
    Classical.choose ((Finite.injective_iff_surjective).mp (hproper.2 j) z)
  have hrowColor (j : Fin (d - 1)) : c (row j) j = z :=
    Classical.choose_spec ((Finite.injective_iff_surjective).mp (hproper.2 j) z)
  have hrow_inj : Function.Injective row := by
    intro j j' h
    apply hproper.1 (row j)
    calc
      c (row j) j = z := hrowColor j
      _ = c (row j') j' := (hrowColor j').symm
      _ = c (row j) j' := by rw [h]
  have hrow_ne_i (j : Fin (d - 1)) : row j ≠ i := by
    intro h
    have hbad := missingColor_not_used c hproper i j
    apply hbad
    calc
      missingColor c hproper i = z := rfl
      _ = c (row j) j := (hrowColor j).symm
      _ = c i j := by rw [h]
  have hrow_ne_i' (j : Fin (d - 1)) : row j ≠ i' := by
    intro h
    have hbad := missingColor_not_used c hproper i' j
    apply hbad
    calc
      missingColor c hproper i' = z := by dsimp [z]; exact hmissing.symm
      _ = c (row j) j := (hrowColor j).symm
      _ = c i' j := by rw [h]
  let S : Finset (Fin d) := Finset.univ.erase i |>.erase i'
  have hmap : Set.MapsTo row (Finset.univ : Finset (Fin (d - 1))) S := by
    intro j _
    simp [S, hrow_ne_i j, hrow_ne_i' j]
  have hinj : Set.InjOn row (Finset.univ : Finset (Fin (d - 1))) := by
    intro j _ j' _ h
    exact hrow_inj h
  have hle := Finset.card_le_card_of_injOn row hmap hinj
  have hcardS : S.card = d - 2 := by
    rw [show S = (Finset.univ.erase i).erase i' by rfl]
    rw [Finset.card_erase_of_mem (by simp [Ne.symm hne]),
      Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  rw [Finset.card_univ, Fintype.card_fin, hcardS] at hle
  omega

/-- The colors omitted by the internal edges are exactly the external colors;
the external colors are therefore pairwise distinct. -/
theorem externalColors_injective {d : Nat} [NeZero d] (hd : 2 ≤ d)
    (c : InternalColors d) (hproper : IsProperInternal c)
    (external : Fin d → Fin d)
    (hexternal : ∀ i j, external i ≠ c i j) : Function.Injective external := by
  have heq (i : Fin d) : external i = missingColor c hproper i := by
    have hnot : external i ∉ rowColors c i := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨j, -, hj⟩
      exact hexternal i j hj.symm
    have hext : external i ∈ Finset.univ \ rowColors c i :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
    have hmiss := missingColor_mem c hproper i
    have hcard : (Finset.univ \ rowColors c i).card ≤ 1 := by
      rw [missingColor_card c hproper i]
    exact (Finset.card_le_one_iff.mp hcard) hext hmiss
  intro i i' h
  apply missingColor_injective hd c hproper
  calc
    missingColor c hproper i = external i := (heq i).symm
    _ = external i' := h
    _ = missingColor c hproper i' := heq i'

end Gadget

end MECD.Meredith
