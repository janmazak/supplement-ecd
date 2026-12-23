import ECDPackage.Encoding
import ECDPackage.ClauseCorrectness

namespace ECDPackage

private theorem boolNeFlip {x y : Bool} (h : x ≠ y) : y = not x := by
  cases x <;> cases y <;> simp_all

/-- A proof that the selected-edge list contains a true half-colour. -/
private theorem assignmentLabelHasSelected (g : EdgeList) (k : Nat) (a : Nat → Bool)
    (atLeastOne : ∀ e : Fin g.edges.size, ∃ s : HalfColour k,
      a (halfColourVar k e.val s) = true) (e : Fin g.edges.size) :
    ((halfColours k).find? (fun s => a (halfColourVar k e.val s))).isSome :=
  List.find?_isSome.mpr (by
    obtain ⟨s, hs⟩ := atLeastOne e
    refine ⟨s, ?_, ?_⟩
    · cases s with
      | mk c b => cases b <;> simp [halfColours]
    · exact hs)

/-- Select the first true half-colour variable. The proof argument guarantees that a
true variable exists on each edge; it is erased when the executable is compiled. -/
def assignmentLabel (g : EdgeList) (k : Nat) (a : Nat → Bool)
    (atLeastOne : ∀ e : Fin g.edges.size, ∃ s : HalfColour k,
      a (halfColourVar k e.val s) = true) (e : Fin g.edges.size) : HalfColour k :=
  (halfColours k).find? (fun s => a (halfColourVar k e.val s)) |>.get
    (assignmentLabelHasSelected g k a atLeastOne e)

theorem assignmentLabel_selected (g : EdgeList) (k : Nat) (a : Nat → Bool)
    (atLeastOne : ∀ e : Fin g.edges.size, ∃ s : HalfColour k,
      a (halfColourVar k e.val s) = true) (e : Fin g.edges.size) :
    a (halfColourVar k e.val (assignmentLabel g k a atLeastOne e)) = true := by
  exact List.find?_some
    (p := fun s => a (halfColourVar k e.val s))
    (l := halfColours k)
    (Option.some_get (assignmentLabelHasSelected g k a atLeastOne e)).symm

theorem assignmentLabel_eq_of_selected (g : EdgeList) (k : Nat) (a : Nat → Bool)
    (atLeastOne : ∀ e : Fin g.edges.size, ∃ s : HalfColour k,
      a (halfColourVar k e.val s) = true)
    (atMostOne : ∀ e : Fin g.edges.size, ∀ s t : HalfColour k,
      a (halfColourVar k e.val s) = true →
      a (halfColourVar k e.val t) = true → s = t)
    (e : Fin g.edges.size) (s : HalfColour k)
    (hs : a (halfColourVar k e.val s) = true) :
    assignmentLabel g k a atLeastOne e = s :=
  atMostOne e _ _ (assignmentLabel_selected g k a atLeastOne e) hs

/-- A satisfying assignment of the local clause conditions decodes to the paper's
colouring criterion. -/
theorem assignmentLabel_isECDColouring (g : EdgeList) (k : Nat) (a : Nat → Bool)
    (h : EncodingSemantics g k a) :
    IsECDColouring g k (assignmentLabel g k a h.1) := by
  rcases h with ⟨hSome, hUnique, hNoSame, hPartner⟩
  let label := assignmentLabel g k a hSome
  change IsECDColouring g k label
  have hColorParity : ∀ v : Fin g.order, ∀ e f : Fin g.edges.size,
      incident g v e.val = true → incident g v f.val = true → e ≠ f →
      (label e).1 = (label f).1 → (label e).2 ≠ (label f).2 := by
    intro v e f he hf hne hc hpar
    have hs : label e = label f := Prod.ext hc hpar
    have hfe := assignmentLabel_selected g k a hSome f
    change a (halfColourVar k f.val (label f)) = true at hfe
    have hfalse := hNoSame v e f he hf hne (label e)
      (assignmentLabel_selected g k a hSome e)
    rw [hs] at hfalse
    exact Bool.false_ne_true (hfalse.symm.trans hfe)
  constructor
  · exact hColorParity
  · intro v e he
    let s := label e
    have hs : a (halfColourVar k e.val s) = true := by
      exact assignmentLabel_selected g k a hSome e
    obtain ⟨f, hfe, hf, hfp⟩ := hPartner v e he s hs
    let t : HalfColour k := (s.1, not s.2)
    have ht : label f = t :=
      assignmentLabel_eq_of_selected g k a hSome hUnique f t hfp
    have hfc : (label f).1 = (label e).1 := by
      simpa [t, s] using congrArg Prod.fst ht
    refine ⟨f, hfe, hf, hfc, ?_⟩
    · intro f' hfe' hf' hfc
      have hpar : (label e).2 ≠ (label f').2 :=
        hColorParity v e f' he hf' hfe'.symm hfc.symm
      have hflip : (label f').2 = not (label e).2 := boolNeFlip hpar
      have hlabel : label f' = ((label e).1, not (label e).2) :=
        Prod.ext hfc hflip
      have hf'true : a (halfColourVar k f'.val t) = true := by
        change a (halfColourVar k f'.val ((label e).1, not (label e).2)) = true
        rw [← hlabel]
        exact assignmentLabel_selected g k a hSome f'
      by_cases heq : f' = f
      · exact heq
      · have hneff : f ≠ f' := by
          intro hff'
          apply heq
          exact hff'.symm
        have hfalse' := hNoSame v f f' hf hf' hneff t hfp
        exact False.elim (Bool.false_ne_true (hfalse'.symm.trans hf'true))

/-- A Boolean assignment induced by a proposed edge half-colouring. -/
noncomputable def assignmentOfLabel (g : EdgeList) (k : Nat)
    (label : Fin g.edges.size → HalfColour k) (v : Nat) : Bool :=
  decide (∃ e : Fin g.edges.size, v = halfColourVar k e.val (label e))

theorem assignmentOfLabel_true_iff (g : EdgeList) (k : Nat)
    (label : Fin g.edges.size → HalfColour k) (hk : 0 < k)
    (e : Fin g.edges.size) (s : HalfColour k) :
    assignmentOfLabel g k label (halfColourVar k e.val s) = true ↔ s = label e := by
  classical
  rw [assignmentOfLabel, decide_eq_true_eq]
  constructor
  · rintro ⟨f, hcode⟩
    have hi := halfColourVar_injective hk hcode.symm
    have hef : e = f := Fin.ext hi.1.symm
    subst f
    exact hi.2.symm
  · intro h
    exact ⟨e, by rw [h]⟩

/-- Every colouring satisfying the paper's criterion gives a satisfying assignment
of the four local encoding conditions. -/
theorem isECDColouring_to_encodingSemantics (g : EdgeList) (k : Nat)
    (label : Fin g.edges.size → HalfColour k) (hECD : IsECDColouring g k label) :
    EncodingSemantics g k (assignmentOfLabel g k label) := by
  constructor
  · intro e
    exact ⟨label e, (assignmentOfLabel_true_iff g k label
      (Nat.zero_lt_of_lt (label e).1.isLt) e (label e)).2 rfl⟩
  constructor
  · intro e s t hs ht
    have hk : 0 < k := Nat.zero_lt_of_lt s.1.isLt
    have hs' := (assignmentOfLabel_true_iff g k label hk e s).1 hs
    have ht' := (assignmentOfLabel_true_iff g k label hk e t).1 ht
    exact hs'.trans ht'.symm
  constructor
  · intro v e f he hf hne s hs
    have hk : 0 < k := Nat.zero_lt_of_lt s.1.isLt
    have hs' := (assignmentOfLabel_true_iff g k label hk e s).1 hs
    have hnot : ¬ assignmentOfLabel g k label (halfColourVar k f.val s) = true := by
      intro hft
      have hf' := (assignmentOfLabel_true_iff g k label hk f s).1 hft
      have hc : (label e).1 = (label f).1 := by
        exact (congrArg Prod.fst hs'.symm).trans (congrArg Prod.fst hf')
      have hp := hECD.1 v e f he hf hne hc
      exact hp (congrArg Prod.snd (hs'.symm.trans hf'))
    cases hval : assignmentOfLabel g k label (halfColourVar k f.val s) <;> simp_all
  · intro v e he s hs
    have hk : 0 < k := Nat.zero_lt_of_lt s.1.isLt
    have hs' := (assignmentOfLabel_true_iff g k label hk e s).1 hs
    obtain ⟨f, hfe, hf, hfc, -⟩ := hECD.2 v e he
    have hpar := hECD.1 v e f he hf hfe.symm hfc.symm
    have hflip : (label f).2 = not s.2 := by
      have hflip' := boolNeFlip hpar
      exact hflip'.trans (congrArg (fun x : HalfColour k => not x.2) hs'.symm)
    have hclass : (label f).1 = s.1 :=
      hfc.trans (congrArg Prod.fst hs'.symm)
    have hlabel : label f = (s.1, not s.2) := Prod.ext hclass hflip
    refine ⟨f, hfe, hf, ?_⟩
    exact (assignmentOfLabel_true_iff g k label hk f (s.1, not s.2)).2 hlabel.symm

/-- The bounded encoding is satisfiable exactly when the paper's local ECD criterion
has a colouring with at most `k` colour classes. -/
theorem encode_sat_iff_isECDColouring (g : EdgeList) (k : Nat) :
    (∃ label : Fin g.edges.size → HalfColour k, IsECDColouring g k label) ↔
      ∃ a : Nat → Bool, (encode g k).eval a = true := by
  constructor
  · rintro ⟨label, hlabel⟩
    let a := assignmentOfLabel g k label
    exact ⟨a, (encode_eval_iff g k a).mpr
      (isECDColouring_to_encodingSemantics g k label hlabel)⟩
  · rintro ⟨a, hSat⟩
    have hSem := (encode_eval_iff g k a).mp hSat
    exact ⟨assignmentLabel g k a hSem.1,
      assignmentLabel_isECDColouring g k a hSem⟩

private theorem IsECDColouring.relabel {g : EdgeList} {k l : Nat}
    {label : Fin g.edges.size → HalfColour k} (h : IsECDColouring g k label)
    (colour : Fin g.edges.size → Fin l)
    (hcolour : ∀ e f, colour e = colour f ↔ (label e).1 = (label f).1) :
    IsECDColouring g l (fun e => (colour e, (label e).2)) := by
  constructor
  · intro v e f he hf hne hclass
    exact h.1 v e f he hf hne ((hcolour e f).mp hclass)
  · intro v e he
    obtain ⟨f, hne, hf, hclass, huniq⟩ := h.2 v e he
    refine ⟨f, hne, hf, (hcolour f e).mpr hclass, ?_⟩
    intro f' hf'ne hf' hf'class
    exact huniq f' hf'ne hf' ((hcolour f' e).mp hf'class)

/-- A larger palette can reuse all the original colour labels. -/
theorem IsECDColouring.widen {g : EdgeList} {k l : Nat}
    {label : Fin g.edges.size → HalfColour k} (h : IsECDColouring g k label) (hle : k ≤ l) :
    IsECDColouring g l (fun e => (Fin.castLE hle (label e).1, (label e).2)) := by
  apply h.relabel
  intro e f
  constructor
  · intro hEq
    exact Fin.ext (congrArg (fun c : Fin l => c.val) hEq)
  · exact congrArg (Fin.castLE hle)

/-- At most one colour class per edge is needed. Classes can be numbered by the
first edge using them, preserving class equality and each edge's parity. -/
theorem exists_isECDColouring_iff_min_edges (g : EdgeList) (k : Nat) :
    (∃ label, IsECDColouring g k label) ↔
      ∃ label, IsECDColouring g (min k g.edges.size) label := by
  constructor
  · rintro ⟨label, hlabel⟩
    by_cases hk : k ≤ g.edges.size
    · rw [Nat.min_eq_left hk]
      exact ⟨label, hlabel⟩
    rw [Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hk))]
    let classes := (List.finRange g.edges.size).map fun e => (label e).1
    have hidx (e : Fin g.edges.size) : classes.idxOf (label e).1 < classes.length :=
      List.idxOf_lt_length_of_mem (List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩)
    let colour (e : Fin g.edges.size) : Fin g.edges.size :=
      ⟨classes.idxOf (label e).1, by simpa [classes] using hidx e⟩
    have recover (e : Fin g.edges.size) :
        classes[classes.idxOf (label e).1]? = some (label e).1 := by
      rw [List.getElem?_eq_getElem (hidx e), List.getElem_idxOf]
    refine ⟨_, hlabel.relabel colour ?_⟩
    intro e f
    constructor
    · intro hEq
      have hvalue := congrArg (fun c : Fin g.edges.size => c.val) hEq
      exact Option.some.inj
        ((recover e).symm.trans ((congrArg (fun i => classes[i]?) hvalue).trans (recover f)))
    · intro hEq
      exact Fin.ext (congrArg classes.idxOf hEq)
  · rintro ⟨label, hlabel⟩
    exact ⟨_, hlabel.widen (Nat.min_le_left _ _)⟩

end ECDPackage
