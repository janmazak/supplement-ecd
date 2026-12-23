module

public import MECD.RegularReplacement
public import MECD.ThreeVertexFamily

@[expose] public section

set_option linter.unusedVariables true
set_option linter.unusedVariables.funArgs true
set_option linter.unusedVariables.patternVars true
set_option linter.unusedSectionVars true

/-!
# Regular replacement degrees (`thm:simple-regular-large-index`)

The incidence bijections proving regularity of every stage and simplicity of the full graph.
-/

namespace MECD.RegularReplacement

open Graph

/-- Select the internal or attaching edge corresponding to an opposite-side port. -/
def gadgetEdge (t : ℕ) (ht : 0 < t) (e : SeedEdge t) (b : Bool)
    (i j : Port t) : Edge t :=
  if i = zeroPort t ht ∧ j = zeroPort t ht then .inr (e, .inl b)
  else .inr (e, .inr (if b then (j, i) else (i, j)))

/-- Recover the opposite-side port from an edge incident to the fixed gadget side. -/
def gadgetPortOfEdge (t : ℕ) (ht : 0 < t) (b : Bool) (f : Edge t) : Port t :=
  match f with
  | .inl _ => zeroPort t ht
  | .inr (_, .inl _) => zeroPort t ht
  | .inr (_, .inr (i, j)) => if b then i else j

/-- At a gadget vertex, incident stage edges correspond bijectively to ports on the other side.
The omitted zero-zero edge is represented by the attaching edge when the given port is zero. -/
def stageGadgetIncEquiv (t : ℕ) (ht : 0 < t) (S : Finset (SeedEdge t))
    (e : SeedEdge t) (he : e ∈ S) (b : Bool) (i : Port t) :
    {f : Edge t // (stage t ht S).Inc f (.inr (e, (b, i)))} ≃ Port t := by
  classical
  refine
    { toFun := fun f => gadgetPortOfEdge t ht b f.1
      invFun := fun j => ⟨gadgetEdge t ht e b i j, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · apply (stage_inc_iff t ht S (gadgetEdge t ht e b i j)
      (.inr (e, (b, i)))).2
    refine ⟨?_, ?_⟩
    · by_cases h0 : i = zeroPort t ht ∧ j = zeroPort t ht
      · simp [gadgetEdge, active, h0, he]
      · have hpair : (if b then (j, i) else (i, j)) ≠
            (zeroPort t ht, zeroPort t ht) := by
          intro hp
          cases b
          · apply h0
            exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
          · apply h0
            exact ⟨congrArg Prod.snd hp, congrArg Prod.fst hp⟩
        simp [gadgetEdge, active, h0, he, hpair]
    · by_cases h0 : i = zeroPort t ht ∧ j = zeroPort t ht
      · rcases h0 with ⟨rfl, rfl⟩
        cases b <;> simp [gadgetEdge, ends, zeroPort]
      · cases b <;> simp [gadgetEdge, ends, h0]
  · intro f
    apply Subtype.ext
    rcases f with ⟨f, hf⟩
    have hi := (stage_inc_iff t ht S f (.inr (e, (b, i)))).mp hf
    cases f with
    | inl f => simp [active, ends] at hi
    | inr p =>
      rcases p with ⟨e', q⟩
      cases q with
      | inl b' =>
        simp only [active, ends, zeroPort] at hi
        cases b' <;> cases b <;> simp_all [gadgetPortOfEdge, gadgetEdge, zeroPort]
      | inr ij =>
        simp only [active, ends, zeroPort] at hi
        cases b with
        | false =>
          rcases hi.2 with hleft | hright
          · rcases hleft with ⟨heq, hport⟩
            have hpair : ¬ (ij.1 = zeroPort t ht ∧ ij.2 = zeroPort t ht) := by
              intro hp
              apply hi.1.2
              exact Prod.ext hp.1 hp.2
            simp [gadgetPortOfEdge, gadgetEdge, hpair]
          · simp at hright
        | true =>
          rcases hi.2 with hleft | hright
          · simp at hleft
          · rcases hright with ⟨heq, hport⟩
            have hpair : ¬ (ij.1 = zeroPort t ht ∧ ij.2 = zeroPort t ht) := by
              intro hp
              apply hi.1.2
              exact Prod.ext hp.1 hp.2
            have hpair' : ¬ (ij.2 = zeroPort t ht ∧ ij.1 = zeroPort t ht) :=
              fun h => hpair ⟨h.2, h.1⟩
            simp [gadgetPortOfEdge, gadgetEdge, hpair']
  · intro j
    by_cases h0 : i = zeroPort t ht ∧ j = zeroPort t ht
    · rcases h0 with ⟨hi, hj⟩
      subst i
      subst j
      simp [gadgetEdge, gadgetPortOfEdge, zeroPort]
    · cases b <;> simp [gadgetEdge, gadgetPortOfEdge, h0]

theorem stage_gadget_degree (t : ℕ) (ht : 0 < t) (S : Finset (SeedEdge t))
    (e : SeedEdge t) (he : e ∈ S) (b : Bool) (i : Port t) :
    (stage t ht S).degree (.inr (e, (b, i))) = 4 * t := by
  rw [Graph.degree_eq_incidence_card (G := stage t ht S) (.inr (e, (b, i))),
    Nat.card_congr (stageGadgetIncEquiv t ht S e he b i), Nat.card_fin]

def originalEdgeAt (t : ℕ) (S : Finset (SeedEdge t))
    (a : Fin 3) (e : SeedEdge t) : Edge t :=
  if e ∈ S then .inr (e, .inl (decide (a = e.1 + 1))) else .inl e

def seedOf (t : ℕ) : Edge t → SeedEdge t
  | .inl e => e
  | .inr (e, _) => e

theorem endpoint_if (a c : Fin 3) (h : a = c ∨ a = c + 1) :
    a = (if decide (a = c + 1) then c + 1 else c) := by
  by_cases hs : a = c + 1
  · simp [hs]
  · have hEq : a = c := h.resolve_right hs
    rw [hEq]
    simp

/-- Incidences at an original vertex correspond to incidences in the three-vertex seed graph. -/
def stageOriginalIncEquiv (t : ℕ) (ht : 0 < t) (S : Finset (SeedEdge t)) (a : Fin 3) :
    {f : Edge t // (stage t ht S).Inc f (.inl a)} ≃
      {e : SeedEdge t // (threeVertexGraph t).Inc e a} where
  toFun f := by
    rcases f with ⟨edge, hInc⟩
    refine ⟨seedOf t edge, ?_⟩
    have hi := (stage_inc_iff t ht S edge (.inl a)).mp hInc
    apply (threeVertexGraph_inc_iff t (seedOf t edge) a).2
    cases edge with
    | inl e =>
      rcases hi.2 with h | h
      · left
        change Sum.inl a = Sum.inl e.1 at h
        exact Sum.inl.inj h
      · right
        change Sum.inl a = Sum.inl (e.1 + 1) at h
        exact Sum.inl.inj h
    | inr p =>
      rcases p with ⟨e, q⟩
      cases q with
      | inl b =>
        rcases hi.2 with h | h
        · cases b
          · left
            change Sum.inl a = Sum.inl e.1 at h
            exact Sum.inl.inj h
          · right
            change Sum.inl a = Sum.inl (e.1 + 1) at h
            exact Sum.inl.inj h
        · simp [ends] at h
      | inr ij =>
        rcases hi.2 with h | h <;> simp [ends] at h
  invFun e := by
    rcases e with ⟨edge, hInc⟩
    have hSeed := (threeVertexGraph_inc_iff t edge a).1 hInc
    refine ⟨originalEdgeAt t S a edge, ?_⟩
    rw [stage_inc_iff]
    by_cases hs : edge ∈ S
    · refine ⟨by simp [active, originalEdgeAt, hs], ?_⟩
      have hEnd := endpoint_if a edge.1 hSeed
      simp only [originalEdgeAt, ite_eq_left hs, ends]
      exact Or.inl (congrArg Sum.inl hEnd)
    · refine ⟨by simp [active, originalEdgeAt, hs], ?_⟩
      simp [originalEdgeAt, hs, ends]
      rcases hSeed with hA | hA
      · left
        exact hA
      · right
        exact hA
  left_inv f := by
    apply Subtype.ext
    rcases f with ⟨edge, hInc⟩
    have hi := (stage_inc_iff t ht S edge (.inl a)).mp hInc
    cases edge with
    | inl e =>
      have hs : e ∉ S := hi.1
      simp [originalEdgeAt, seedOf, hs]
    | inr p =>
      rcases p with ⟨e, q⟩
      cases q with
      | inl b =>
        have hs : e ∈ S := hi.1
        rcases hi.2 with h | h
        · cases b
          · have ha : a = e.1 := by
              change Sum.inl a = Sum.inl e.1 at h
              exact Sum.inl.inj h
            simp [originalEdgeAt, seedOf, hs, ha]
          · have ha : a = e.1 + 1 := by
              change Sum.inl a = Sum.inl (e.1 + 1) at h
              exact Sum.inl.inj h
            simp [originalEdgeAt, seedOf, hs, ha]
        · simp [ends] at h
      | inr ij => simp [ends] at hi
  right_inv e := by
    apply Subtype.ext
    rcases e with ⟨edge, _⟩
    by_cases hs : edge ∈ S <;> simp [seedOf, originalEdgeAt, hs]

theorem stage_original_degree (t : ℕ) (ht : 0 < t) (S : Finset (SeedEdge t))
    (a : Fin 3) :
    (stage t ht S).degree (.inl a) = 4 * t := by
  rw [Graph.degree_eq_incidence_card (G := stage t ht S) (.inl a),
    Nat.card_congr (stageOriginalIncEquiv t ht S a),
    ← Graph.degree_eq_incidence_card (G := threeVertexGraph t) a,
    threeVertexGraph_degree]

theorem stage_degree (t : ℕ) (ht : 0 < t) (S : Finset (SeedEdge t))
    (v : Vertex t) (hv : v ∈ V(stage t ht S)) :
    (stage t ht S).degree v = 4 * t := by
  cases v with
  | inl a => exact stage_original_degree t ht S a
  | inr p =>
    rcases p with ⟨e, q⟩
    rcases q with ⟨b, i⟩
    have he : e ∈ S := by simpa [stage] using hv
    exact stage_gadget_degree t ht S e he b i

instance full_simple (t : ℕ) (ht : 0 < t) : (full t ht).Simple where
  toLoopless := stage_loopless t ht Finset.univ
  eq_of_isLink := by
    intro f g x y hf hg
    change (stage t ht Finset.univ).IsLink f x y at hf
    change (stage t ht Finset.univ).IsLink g x y at hg
    rw [stage_isLink_iff] at hf hg
    rcases hf with ⟨hfactive, hfends⟩
    rcases hg with ⟨hgactive, hge⟩
    cases f with
    | inl e => simp [active] at hfactive
    | inr p =>
      clear hfactive
      rcases p with ⟨e, q⟩
      cases q with
      | inl b =>
        cases g with
        | inl f => simp [active] at hgactive
        | inr p =>
          clear hgactive
          rcases p with ⟨f, r⟩
          cases r with
          | inl c =>
            rcases hfends with hf | hf <;> rcases hge with hg | hg
            · have hG : (Sum.inr (e, (b, zeroPort t ht)) : Vertex t) =
                  Sum.inr (f, (c, zeroPort t ht)) := by
                calc
                  Sum.inr (e, (b, zeroPort t ht)) = y := congrArg Prod.snd hf
                  _ = Sum.inr (f, (c, zeroPort t ht)) := (congrArg Prod.snd hg).symm
              have houter := Sum.inr.inj hG
              have hef : e = f := congrArg Prod.fst houter
              have hbc : b = c := congrArg Prod.fst (congrArg Prod.snd houter)
              subst f
              subst c
              rfl
            · have hbad : Sum.inl (if b then e.1 + 1 else e.1) =
                  Sum.inr (f, (c, zeroPort t ht)) := by
                calc
                  Sum.inl (if b then e.1 + 1 else e.1) = x := congrArg Prod.fst hf
                  _ = Sum.inr (f, (c, zeroPort t ht)) := (congrArg Prod.snd hg).symm
              cases hbad
            · have hbad : Sum.inl (if b then e.1 + 1 else e.1) =
                  Sum.inr (f, (c, zeroPort t ht)) := by
                calc
                  Sum.inl (if b then e.1 + 1 else e.1) = y := congrArg Prod.fst hf
                  _ = Sum.inr (f, (c, zeroPort t ht)) := (congrArg Prod.snd hg).symm
              cases hbad
            · have hG : (Sum.inr (e, (b, zeroPort t ht)) : Vertex t) =
                  Sum.inr (f, (c, zeroPort t ht)) := by
                calc
                  Sum.inr (e, (b, zeroPort t ht)) = x := congrArg Prod.snd hf
                  _ = Sum.inr (f, (c, zeroPort t ht)) := (congrArg Prod.snd hg).symm
              have houter := Sum.inr.inj hG
              have hef : e = f := congrArg Prod.fst houter
              have hbc : b = c := congrArg Prod.fst (congrArg Prod.snd houter)
              subst f
              subst c
              rfl
          | inr ij =>
            rcases hfends with hf | hf <;> rcases hge with hg | hg
            · have hbad : Sum.inl (if b then e.1 + 1 else e.1) =
                  Sum.inr (f, (false, ij.1)) := by
                calc
                  Sum.inl (if b then e.1 + 1 else e.1) = x := congrArg Prod.fst hf
                  _ = Sum.inr (f, (false, ij.1)) := (congrArg Prod.fst hg).symm
              cases hbad
            · have hbad : Sum.inl (if b then e.1 + 1 else e.1) =
                  Sum.inr (f, (true, ij.2)) := by
                calc
                  Sum.inl (if b then e.1 + 1 else e.1) = x := congrArg Prod.fst hf
                  _ = Sum.inr (f, (true, ij.2)) := (congrArg Prod.snd hg).symm
              cases hbad
            · have hbad : Sum.inl (if b then e.1 + 1 else e.1) =
                  Sum.inr (f, (true, ij.2)) := by
                calc
                  Sum.inl (if b then e.1 + 1 else e.1) = y := congrArg Prod.fst hf
                  _ = Sum.inr (f, (true, ij.2)) := (congrArg Prod.snd hg).symm
              cases hbad
            · have hbad : Sum.inl (if b then e.1 + 1 else e.1) =
                  Sum.inr (f, (false, ij.1)) := by
                calc
                  Sum.inl (if b then e.1 + 1 else e.1) = y := congrArg Prod.fst hf
                  _ = Sum.inr (f, (false, ij.1)) := (congrArg Prod.fst hg).symm
              cases hbad
      | inr ij =>
        cases g with
        | inl f => simp [active] at hgactive
        | inr p =>
          clear hgactive
          rcases p with ⟨f, r⟩
          cases r with
          | inl c =>
            rcases hfends with hf | hf <;> rcases hge with hg | hg
            · have hbad : Sum.inr (e, (false, ij.1)) =
                  Sum.inl (if c then f.1 + 1 else f.1) := by
                calc
                  Sum.inr (e, (false, ij.1)) = x := congrArg Prod.fst hf
                  _ = Sum.inl (if c then f.1 + 1 else f.1) := (congrArg Prod.fst hg).symm
              cases hbad
            · have hbad : Sum.inr (e, (true, ij.2)) =
                  Sum.inl (if c then f.1 + 1 else f.1) := by
                calc
                  Sum.inr (e, (true, ij.2)) = y := congrArg Prod.snd hf
                  _ = Sum.inl (if c then f.1 + 1 else f.1) := (congrArg Prod.fst hg).symm
              cases hbad
            · have hbad : Sum.inr (e, (true, ij.2)) =
                  Sum.inl (if c then f.1 + 1 else f.1) := by
                calc
                  Sum.inr (e, (true, ij.2)) = x := congrArg Prod.snd hf
                  _ = Sum.inl (if c then f.1 + 1 else f.1) := (congrArg Prod.fst hg).symm
              cases hbad
            · have hbad : Sum.inr (e, (false, ij.1)) =
                  Sum.inl (if c then f.1 + 1 else f.1) := by
                calc
                  Sum.inr (e, (false, ij.1)) = y := congrArg Prod.fst hf
                  _ = Sum.inl (if c then f.1 + 1 else f.1) := (congrArg Prod.fst hg).symm
              cases hbad
          | inr ij' =>
            rcases hfends with hf | hf <;> rcases hge with hg | hg
            · have h1 : (Sum.inr (e, (false, ij.1)) : Vertex t) =
                  Sum.inr (f, (false, ij'.1)) := by
                calc
                  Sum.inr (e, (false, ij.1)) = x := congrArg Prod.fst hf
                  _ = Sum.inr (f, (false, ij'.1)) := (congrArg Prod.fst hg).symm
              have h2 : (Sum.inr (e, (true, ij.2)) : Vertex t) =
                  Sum.inr (f, (true, ij'.2)) := by
                calc
                  Sum.inr (e, (true, ij.2)) = y := congrArg Prod.snd hf
                  _ = Sum.inr (f, (true, ij'.2)) := (congrArg Prod.snd hg).symm
              have ho1 := Sum.inr.inj h1
              have ho2 := Sum.inr.inj h2
              have heq : e = f := congrArg Prod.fst ho1
              have heq' : e = f := congrArg Prod.fst ho2
              have hp1 : ij.1 = ij'.1 :=
                congrArg (fun z : SeedEdge t × (Bool × Port t) => z.2.2) ho1
              have hp2 : ij.2 = ij'.2 :=
                congrArg (fun z : SeedEdge t × (Bool × Port t) => z.2.2) ho2
              subst f
              have hij : ij = ij' := Prod.ext hp1 hp2
              subst ij'
              rfl
            · have hbad : (Sum.inr (e, (false, ij.1)) : Vertex t) = Sum.inr (f, (true, ij'.2)) := by
                calc
                  Sum.inr (e, (false, ij.1)) = x := congrArg Prod.fst hf
                  _ = Sum.inr (f, (true, ij'.2)) := (congrArg Prod.snd hg).symm
              have hb := congrArg (fun z : SeedEdge t × (Bool × Port t) => z.2.1)
                (Sum.inr.inj hbad)
              cases hb
            · have hbad : (Sum.inr (e, (true, ij.2)) : Vertex t) = Sum.inr (f, (false, ij'.1)) := by
                calc
                  Sum.inr (e, (true, ij.2)) = x := congrArg Prod.snd hf
                  _ = Sum.inr (f, (false, ij'.1)) := (congrArg Prod.fst hg).symm
              have hb := congrArg (fun z : SeedEdge t × (Bool × Port t) => z.2.1)
                (Sum.inr.inj hbad)
              cases hb
            · have h1 : (Sum.inr (e, (false, ij.1)) : Vertex t) =
                  Sum.inr (f, (false, ij'.1)) := by
                calc
                  Sum.inr (e, (false, ij.1)) = y := congrArg Prod.fst hf
                  _ = Sum.inr (f, (false, ij'.1)) := (congrArg Prod.fst hg).symm
              have h2 : (Sum.inr (e, (true, ij.2)) : Vertex t) =
                  Sum.inr (f, (true, ij'.2)) := by
                calc
                  Sum.inr (e, (true, ij.2)) = x := congrArg Prod.snd hf
                  _ = Sum.inr (f, (true, ij'.2)) := (congrArg Prod.snd hg).symm
              have ho1 := Sum.inr.inj h1
              have ho2 := Sum.inr.inj h2
              have heq : e = f := congrArg Prod.fst ho1
              have hp1 : ij.1 = ij'.1 :=
                congrArg (fun z : SeedEdge t × (Bool × Port t) => z.2.2) ho1
              have hp2 : ij.2 = ij'.2 :=
                congrArg (fun z : SeedEdge t × (Bool × Port t) => z.2.2) ho2
              subst f
              have hij : ij = ij' := Prod.ext hp1 hp2
              subst ij'
              rfl

end MECD.RegularReplacement
