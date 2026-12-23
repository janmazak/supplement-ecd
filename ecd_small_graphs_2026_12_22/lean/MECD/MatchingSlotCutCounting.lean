module

public import Mathlib.Tactic.Common
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Basic

@[expose] public section

/-! A finite list of disjoint paired slots counts the outgoing endpoints of
any label cut exactly once. This is a graph-free lemma for concrete
Meredith-incidence vertex certificates. -/

namespace MECD.Meredith

def matchingSlotEndpoints {P : Type*} (slots : List (P × P)) : List P :=
  slots.flatMap fun e => [e.1, e.2]

def matchingSlotCrosses {P L : Type*} [DecidableEq L]
    (label : P → L) (A : Finset L) (e : P × P) : Bool :=
  decide (label e.1 ∈ A) != decide (label e.2 ∈ A)

private def slotOutgoing {P L : Type*} [DecidableEq L]
    (label : P → L) (mate : P → P) (A : Finset L) (p : P) : Bool :=
  decide (label p ∈ A) && ! decide (label (mate p) ∈ A)

private theorem slot_outgoing_endpoints_length
    {P L : Type*} [DecidableEq L]
    (label : P → L) (mate : P → P) (A : Finset L)
    (hinv : ∀ p, mate (mate p) = p)
    (e : P × P) (hmate : mate e.1 = e.2) :
    (([e.1, e.2]).filter (slotOutgoing label mate A)).length =
      if matchingSlotCrosses label A e then 1 else 0 := by
  classical
  have hmate2 : mate e.2 = e.1 := by
    calc
      mate e.2 = mate (mate e.1) := by rw [hmate]
      _ = e.1 := hinv e.1
  by_cases hleft : label e.1 ∈ A <;> by_cases hright : label e.2 ∈ A <;>
    simp [matchingSlotCrosses, slotOutgoing, hleft, hright, hmate, hmate2]

private theorem slot_filter_flatMap_length
    {P L : Type*} [DecidableEq L]
    (label : P → L) (mate : P → P) (A : Finset L)
    (hinv : ∀ p, mate (mate p) = p)
    (slots : List (P × P))
    (hmate : ∀ e ∈ slots, mate e.1 = e.2) :
    ((matchingSlotEndpoints slots).filter (slotOutgoing label mate A)).length =
      (slots.filter (matchingSlotCrosses label A)).length := by
  classical
  induction slots with
  | nil => simp [matchingSlotEndpoints]
  | cons e es ih =>
      have hslot := hmate e (by simp)
      have htail : ∀ e' ∈ es, mate e'.1 = e'.2 := by
        intro e' he'
        exact hmate e' (by simp [he'])
      simp only [matchingSlotEndpoints, List.flatMap_cons, List.filter_append,
        List.length_append]
      rw [slot_outgoing_endpoints_length label mate A hinv e hslot]
      have ih' :
          ((List.flatMap (fun e' : P × P => [e'.1, e'.2]) es).filter
            (slotOutgoing label mate A)).length =
            (es.filter (matchingSlotCrosses label A)).length := by
        simpa [matchingSlotEndpoints] using ih htail
      by_cases hc : matchingSlotCrosses label A e
      · simp [hc]
        rw [ih']
        omega
      · simp [hc, ih']

/-- The outgoing endpoints of a finite label cut are in bijection with the
crossing paired slots. `endpointNodup` and `endpointComplete` state that the
slot list enumerates every incidence vertex exactly once; `mateFirst` orients each listed
pair along the fixed-point-free incidence involution. -/
theorem matchingSlotCutCount_eq
    {P L : Type*} [Fintype P] [DecidableEq P]
    [DecidableEq L]
    (label : P → L) (mate : P → P)
    (hinv : ∀ p, mate (mate p) = p)
    (slots : List (P × P)) (A : Finset L)
    (endpointNodup : (matchingSlotEndpoints slots).Nodup)
    (endpointComplete : ∀ p, p ∈ matchingSlotEndpoints slots)
    (mateFirst : ∀ e ∈ slots, mate e.1 = e.2) :
    (Finset.univ.filter fun p => label p ∈ A ∧ label (mate p) ∉ A).card =
      (slots.filter (matchingSlotCrosses label A)).length := by
  classical
  let ends := matchingSlotEndpoints slots
  have hfilterSet : (ends.filter (slotOutgoing label mate A)).toFinset =
      Finset.univ.filter (fun p => label p ∈ A ∧ label (mate p) ∉ A) := by
    ext p
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hout⟩
      simpa [slotOutgoing] using hout
    · intro hout
      exact ⟨endpointComplete p, by simpa [slotOutgoing] using hout⟩
  calc
    (Finset.univ.filter fun p => label p ∈ A ∧ label (mate p) ∉ A).card =
        (ends.filter (slotOutgoing label mate A)).toFinset.card := by
          rw [hfilterSet]
    _ = (ends.filter (slotOutgoing label mate A)).length :=
      List.toFinset_card_of_nodup (endpointNodup.filter _)
    _ = (slots.filter (matchingSlotCrosses label A)).length :=
      slot_filter_flatMap_length label mate A hinv slots mateFirst

end MECD.Meredith
