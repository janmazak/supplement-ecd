module

public import MECD.PairedCirculantGenerators
public import MECD.External.Vizing

@[expose] public section

/-!
# Examples from Section "When is the lower bound attained?"

* `ecdIndex_circulant_steps_mod_three_mul`: steps `j, m + j` for `1 ≤ j ≤ r` modulo `3m`, `m > 2r`
  odd, give index `2r + 1`. The quotient `C_m(1, ..., r)` is coloured by Vizing's theorem, as in the
  paper; that theorem is a cited axiom (`MECD.External.Vizing`).
* `not_same_parity_one_two`, `not_same_parity_one_three`: orders at which `C_n(1,2)` and `C_n(1,3)`
  fail the parity hypothesis of `thm:circulant-two-hamiltonian-cycles`.
-/

namespace MECD.CirculantExamples

open Graph

/-- The steps `j` and `m + j` for `1 ≤ j ≤ r`. -/
def shiftedSteps (m : ℕ) {r : ℕ} (p : Fin r × Bool) : ℕ :=
  (if p.2 then m else 0) + (p.1.val + 1)

/-! ### Auxiliary lemmas for the circulant upper bound -/

theorem exNatCast_ne_zero {N a : ℕ} (ha : 0 < a) (han : a < N) : (a : ZMod N) ≠ 0 := by
  intro h
  have hdvd : N ∣ a := (ZMod.natCast_eq_zero_iff a N).mp h
  have hle : N ≤ a := Nat.le_of_dvd ha hdvd
  omega

theorem exShifted_pos {m r : ℕ} (p : Fin r × Bool) : 0 < shiftedSteps m p := by
  unfold shiftedSteps
  omega

theorem exShifted_le {m r : ℕ} (p : Fin r × Bool) :
    shiftedSteps m p ≤ m + r := by
  have hi := p.1.isLt
  unfold shiftedSteps
  split_ifs <;> omega

theorem exShifted_two_lt {m r : ℕ} (hmr : 2 * r < m) (p : Fin r × Bool) :
    2 * shiftedSteps m p < 3 * m := by
  have := exShifted_le (m := m) p
  omega

theorem exShifted_false {m r : ℕ} (i : Fin r) :
    shiftedSteps m (i, false) = i.val + 1 := by
  simp [shiftedSteps]

theorem exShifted_true {m r : ℕ} (i : Fin r) :
    shiftedSteps m (i, true) = m + (i.val + 1) := by
  simp [shiftedSteps]

theorem exShifted_injective {m r : ℕ} (hmr : 2 * r < m) :
    Function.Injective (shiftedSteps m (r := r)) := by
  rintro ⟨i, bi⟩ ⟨j, bj⟩ h
  have hi := i.isLt
  have hj := j.isLt
  cases bi <;> cases bj
  · rw [exShifted_false, exShifted_false] at h
    have hfin : i = j := Fin.ext (by omega)
    subst hfin
    rfl
  · exfalso
    rw [exShifted_false, exShifted_true] at h
    omega
  · exfalso
    rw [exShifted_true, exShifted_false] at h
    omega
  · rw [exShifted_true, exShifted_true] at h
    have hfin : i = j := Fin.ext (by omega)
    subst hfin
    rfl

/-- The signed generator `+shiftedSteps m p` (for `s = false`) or `-shiftedSteps m p` (for
`s = true`) in `ZMod (3 * m)`. -/
def exStep (m : ℕ) {r : ℕ} (x : (Fin r × Bool) × Bool) : ZMod (3 * m) :=
  signedNatGenerator (n := 3 * m) (shiftedSteps m (r := r)) x

theorem exStep_false (m : ℕ) {r : ℕ} (p : Fin r × Bool) :
    exStep m (p, false) = ((shiftedSteps m p : ℕ) : ZMod (3 * m)) := rfl

theorem exStep_true (m : ℕ) {r : ℕ} (p : Fin r × Bool) :
    exStep m (p, true) = -((shiftedSteps m p : ℕ) : ZMod (3 * m)) := rfl

theorem exStep_neg (m : ℕ) {r : ℕ} (p : Fin r × Bool) (s : Bool) :
    -exStep m (p, s) = exStep m (p, !s) := by
  cases s <;> simp [exStep_false, exStep_true]

theorem exStep_ne_zero {m r : ℕ} (hmr : 2 * r < m) (p : Fin r × Bool) (s : Bool) :
    exStep m (p, s) ≠ 0 := by
  have hk : 0 < shiftedSteps m p := exShifted_pos (m := m) p
  have hl : shiftedSteps m p < 3 * m := by
    have := exShifted_le (m := m) p
    omega
  cases s
  · rw [exStep_false]
    exact exNatCast_ne_zero hk hl
  · rw [exStep_true]
    exact neg_ne_zero.mpr (exNatCast_ne_zero hk hl)

theorem exStep_injective {m r : ℕ} (hmr : 2 * r < m) :
    Function.Injective (exStep m (r := r)) :=
  signedNatGenerator_injective (n := 3 * m) (shiftedSteps m (r := r))
    (exShifted_injective hmr) (fun p => exShifted_pos (m := m) p)
    (fun p => exShifted_two_lt hmr p)

/-- The residue of `shiftedSteps m p` modulo `m` is `j + 1`, where `j = p.1`. -/
theorem exShifted_mod (m : ℕ) {r : ℕ} (p : Fin r × Bool) :
    ((shiftedSteps m p : ℕ) : ZMod m) = ((p.1.val + 1 : ℕ) : ZMod m) := by
  obtain ⟨j, b⟩ := p
  cases b <;> simp [shiftedSteps]

/-- Reduction modulo `m`, the ring map `ZMod (3 * m) → ZMod m`. -/
def exRho (m : ℕ) : ZMod (3 * m) →+* ZMod m :=
  ZMod.castHom (dvd_mul_left m 3) (ZMod m)

theorem exRho_natCast (m k : ℕ) : exRho m (k : ZMod (3 * m)) = (k : ZMod m) :=
  map_natCast _ k

/-- The residue `±(j + 1)` of a signed generator, in `ZMod m`. -/
def exQStep (m : ℕ) {r : ℕ} (j : Fin r) (s : Bool) : ZMod m :=
  if s then -((j.val + 1 : ℕ) : ZMod m) else ((j.val + 1 : ℕ) : ZMod m)

theorem exRho_step (m : ℕ) {r : ℕ} (p : Fin r × Bool) (s : Bool) :
    exRho m (exStep m (p, s)) = exQStep m p.1 s := by
  cases s
  · rw [exStep_false, exRho_natCast, exShifted_mod]
    simp [exQStep]
  · rw [exStep_true, map_neg, exRho_natCast, exShifted_mod]
    simp [exQStep]

theorem exQStep_false (m : ℕ) {r : ℕ} (j : Fin r) :
    exQStep m j false = ((j.val + 1 : ℕ) : ZMod m) := rfl

theorem exQStep_true (m : ℕ) {r : ℕ} (j : Fin r) :
    exQStep m j true = -((j.val + 1 : ℕ) : ZMod m) := rfl

/-- Distinct residues: `±(j + 1) = ±(k + 1)` in `ZMod m` forces `j = k` and equal signs, since
`2 * r < m`. -/
theorem exQStep_inj {m r : ℕ} (hmr : 2 * r < m) (j k : Fin r) (s t : Bool)
    (h : exQStep m j s = exQStep m k t) : j = k ∧ s = t := by
  have hj := j.isLt
  have hk := k.isLt
  cases s <;> cases t
  · rw [exQStep_false, exQStep_false] at h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    exact ⟨Fin.ext (by omega), rfl⟩
  · exfalso
    rw [exQStep_false, exQStep_true] at h
    have h2 : ((j.val + 1 : ℕ) : ZMod m) + ((k.val + 1 : ℕ) : ZMod m) = 0 := by
      rw [h]
      ring
    rw [← Nat.cast_add] at h2
    have hdvd : m ∣ (j.val + 1) + (k.val + 1) := (ZMod.natCast_eq_zero_iff _ m).mp h2
    have hle : m ≤ (j.val + 1) + (k.val + 1) := Nat.le_of_dvd (by omega) hdvd
    omega
  · exfalso
    rw [exQStep_true, exQStep_false] at h
    have h2 : ((j.val + 1 : ℕ) : ZMod m) + ((k.val + 1 : ℕ) : ZMod m) = 0 := by
      rw [← h]
      ring
    rw [← Nat.cast_add] at h2
    have hdvd : m ∣ (j.val + 1) + (k.val + 1) := (ZMod.natCast_eq_zero_iff _ m).mp h2
    have hle : m ≤ (j.val + 1) + (k.val + 1) := Nat.le_of_dvd (by omega) hdvd
    omega
  · rw [exQStep_true, exQStep_true] at h
    have hv := congrArg ZMod.val (neg_inj.mp h)
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    exact ⟨Fin.ext (by omega), rfl⟩

/-- The parity bit of a step: `true` exactly for the steps `±(m + j)`, `false` for `±j`. -/
def exBit (m : ℕ) (x : ZMod (3 * m)) : Bool :=
  decide (m ≤ x.val ∧ x.val < 2 * m)

theorem exBit_step (m : ℕ) {r : ℕ} (hmr : 2 * r < m) (p : Fin r × Bool) (s : Bool) :
    exBit m (exStep m (p, s)) = p.2 := by
  have hval : ∀ (x : ZMod (3 * m)) (k : ℕ), k < 3 * m → x = (k : ZMod (3 * m)) →
      exBit m x = decide (m ≤ k ∧ k < 2 * m) := by
    intro x k hk hx
    subst hx
    unfold exBit
    rw [ZMod.val_natCast_of_lt hk]
  have hk := exShifted_pos (m := m) p
  have hl := exShifted_le (m := m) p
  have hj := p.1.isLt
  obtain ⟨j, b⟩ := p
  cases s
  · rw [exStep_false, hval _ (shiftedSteps m (j, b)) (by omega) rfl]
    cases b <;> simp only [shiftedSteps] <;> simp <;> omega
  · have hx : -((shiftedSteps m (j, b) : ℕ) : ZMod (3 * m)) =
        ((3 * m - shiftedSteps m (j, b) : ℕ) : ZMod (3 * m)) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    rw [exStep_true, hval _ (3 * m - shiftedSteps m (j, b)) (by omega) hx]
    cases b <;> simp only [shiftedSteps] <;> simp <;> omega

/-- The quotient circulant `C_m(1, ..., r)` is adjacency with difference in the set. -/
theorem exCirc_adj_iff {N : ℕ} (S : Set (ZMod N)) (x y : ZMod N) :
    (SimpleGraph.circulantGraph S).Adj x y ↔ x ≠ y ∧ (x - y ∈ S ∨ y - x ∈ S) := by
  simp only [SimpleGraph.circulantGraph, SimpleGraph.fromRel_adj]

/-- Adjacency in the ambient circulant gives a signed step from the first end. -/
theorem exAdj_step (m r : ℕ) {v a : ZMod (3 * m)}
    (h : (SimpleGraph.circulantGraph
      (PairedCirculant.pairedSteps (n := 3 * m) (shiftedSteps m (r := r)))).Adj v a) :
    ∃ (p : Fin r × Bool) (s : Bool), a - v = exStep m (p, s) := by
  rw [exCirc_adj_iff] at h
  obtain ⟨-, h1 | h1⟩ := h
  · obtain ⟨p, hp⟩ := h1
    have hp' : ((shiftedSteps m p : ℕ) : ZMod (3 * m)) = v - a := hp
    refine ⟨p, true, ?_⟩
    rw [exStep_true, hp', neg_sub]
  · obtain ⟨p, hp⟩ := h1
    have hp' : ((shiftedSteps m p : ℕ) : ZMod (3 * m)) = a - v := hp
    refine ⟨p, false, ?_⟩
    rw [exStep_false, hp']

/-- Each signed step from `v` is an edge of the ambient circulant. -/
theorem exAdj_stepAdd (m r : ℕ) (hmr : 2 * r < m) (v : ZMod (3 * m)) (p : Fin r × Bool)
    (s : Bool) :
    (SimpleGraph.circulantGraph
      (PairedCirculant.pairedSteps (n := 3 * m) (shiftedSteps m (r := r)))).Adj v
      (v + exStep m (p, s)) := by
  rw [exCirc_adj_iff]
  refine ⟨?_, ?_⟩
  · intro h
    apply exStep_ne_zero hmr p s
    have h2 : v + exStep m (p, s) - v = 0 := by
      rw [← h, sub_self]
    rwa [add_sub_cancel_left] at h2
  · cases s
    · right
      refine ⟨p, ?_⟩
      show ((shiftedSteps m p : ℕ) : ZMod (3 * m)) = v + exStep m (p, false) - v
      rw [exStep_false, add_sub_cancel_left]
    · left
      refine ⟨p, ?_⟩
      show ((shiftedSteps m p : ℕ) : ZMod (3 * m)) = v - (v + exStep m (p, true))
      rw [exStep_true]
      ring

/-- The image of an ambient edge in the quotient is an edge of `C_m(1, ..., r)`. -/
theorem exQuot_adj {m r : ℕ} (hmr : 2 * r < m) {v a : ZMod (3 * m)} {p : Fin r × Bool}
    {s : Bool} (hps : a - v = exStep m (p, s)) :
    (SimpleGraph.circulantGraph (Set.range fun j : Fin r => ((j.val + 1 : ℕ) : ZMod m))).Adj
      (exRho m v) (exRho m a) := by
  have hq : exRho m a - exRho m v = exQStep m p.1 s := by
    rw [← map_sub, hps, exRho_step]
  have hp1 := p.1.isLt
  have h1 : ((p.1.val + 1 : ℕ) : ZMod m) ≠ 0 :=
    exNatCast_ne_zero (by omega) (by omega)
  have hne : exQStep m p.1 s ≠ 0 := by
    cases s
    · rw [exQStep_false]
      exact h1
    · rw [exQStep_true]
      exact neg_ne_zero.mpr h1
  have hne' : exRho m v ≠ exRho m a := by
    intro h
    apply hne
    rw [← hq, h, sub_self]
  rw [exCirc_adj_iff]
  refine ⟨hne', ?_⟩
  cases s
  · right
    exact ⟨p.1, by rw [hq]; simp [exQStep]⟩
  · left
    exact ⟨p.1, by rw [← neg_sub, hq]; simp [exQStep]⟩

/-- The colour pair of an ordered pair of ambient vertices (before symmetrization). -/
def exPair {m r : ℕ} (c : Sym2 (ZMod m) → Fin (2 * r + 1)) (u w : ZMod (3 * m)) :
    ℕ × Bool :=
  ((c s(exRho m u, exRho m w)).val, exBit m (u - w) || exBit m (w - u))

theorem exPair_symm {m r : ℕ} (c : Sym2 (ZMod m) → Fin (2 * r + 1)) (u w : ZMod (3 * m)) :
    exPair c u w = exPair c w u := by
  unfold exPair
  rw [Sym2.eq_swap, Bool.or_comm]

/-- The local ecd colouring of the ambient circulant, from a colouring of the quotient. -/
def exColour {m r : ℕ} (c : Sym2 (ZMod m) → Fin (2 * r + 1)) :
    Sym2 (ZMod (3 * m)) → ℕ × Bool :=
  Sym2.lift ⟨exPair c, exPair_symm c⟩

theorem exColour_mk {m r : ℕ} (c : Sym2 (ZMod m) → Fin (2 * r + 1)) (u w : ZMod (3 * m)) :
    exColour c s(u, w) = exPair c u w :=
  rfl

theorem exInc_form {X : Type*} {H : SimpleGraph X} {e : Sym2 X} {v : X}
    (h : (Graph.ofSimpleGraph H).Inc e v) : ∃ a, e = s(v, a) ∧ H.Adj v a := by
  obtain ⟨he, hv⟩ := (Graph.ofSimpleGraph_inc H).mp h
  obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.mp hv
  exact ⟨a, rfl, (SimpleGraph.mem_edgeSet H).mp he⟩

theorem exInc_of_adj {X : Type*} {H : SimpleGraph X} {v a : X} (h : H.Adj v a) :
    (Graph.ofSimpleGraph H).Inc s(v, a) v :=
  (Graph.ofSimpleGraph_inc H).mpr ⟨(SimpleGraph.mem_edgeSet H).mpr h, Sym2.mem_mk_left v a⟩

/-- The local ecd colouring of the ambient circulant `C_{3m}(1, m+1, ..., r, m+r)` (as steps
`j` and `m + j`) induced by a proper edge colouring of the quotient `C_m(1, ..., r)`. -/
theorem exLocal {m r : ℕ} (hmr : 2 * r < m) (c : Sym2 (ZMod m) → Fin (2 * r + 1))
    (hc : ProperEdgeColoring (Graph.ofSimpleGraph (SimpleGraph.circulantGraph
      (Set.range fun j : Fin r => ((j.val + 1 : ℕ) : ZMod m)))) c) :
    LocalECDColoring (Graph.ofSimpleGraph (SimpleGraph.circulantGraph
      (PairedCirculant.pairedSteps (n := 3 * m) (shiftedSteps m (r := r))))) (2 * r + 1)
      (exColour c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v e h he hh hne hcl hb
    obtain ⟨a, rfl, hadjA⟩ := exInc_form he
    obtain ⟨b, rfl, hadjB⟩ := exInc_form hh
    obtain ⟨p, s, hps⟩ := exAdj_step m r hadjA
    obtain ⟨q, t, hqt⟩ := exAdj_step m r hadjB
    have hQa := exQuot_adj hmr hps
    have hQb := exQuot_adj hmr hqt
    have hcl' : c s(exRho m v, exRho m a) = c s(exRho m v, exRho m b) := Fin.ext hcl
    have hedge : s(exRho m v, exRho m a) = s(exRho m v, exRho m b) := by
      by_contra hne'
      exact hc (exRho m v) _ _ (exInc_of_adj hQa) (exInc_of_adj hQb) hne' hcl'
    have hρ : exRho m a = exRho m b := by
      rcases Sym2.eq_iff.mp hedge with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2
      · exact absurd h2.symm hQa.ne
    have hq : exQStep m p.1 s = exQStep m q.1 t := by
      rw [← exRho_step m p s, ← exRho_step m q t, ← hps, ← hqt, map_sub, map_sub, hρ]
    obtain ⟨hj, hst⟩ := exQStep_inj hmr p.1 q.1 s t hq
    have hpq : p.2 ≠ q.2 := by
      intro hb2
      have hpq' : p = q := Prod.ext hj hb2
      subst hpq'
      subst hst
      apply hne
      have hab : a - v = b - v := hps.trans hqt.symm
      rw [sub_left_inj.mp hab]
    have hbitA : (exColour c s(v, a)).2 = p.2 := by
      have hva : v - a = exStep m (p, !s) := by
        rw [← neg_sub, hps, exStep_neg]
      show (exBit m (v - a) || exBit m (a - v)) = p.2
      rw [hva, hps, exBit_step m hmr, exBit_step m hmr, Bool.or_self]
    have hbitB : (exColour c s(v, b)).2 = q.2 := by
      have hvb : v - b = exStep m (q, !t) := by
        rw [← neg_sub, hqt, exStep_neg]
      show (exBit m (v - b) || exBit m (b - v)) = q.2
      rw [hvb, hqt, exBit_step m hmr, exBit_step m hmr, Bool.or_self]
    rw [hbitA, hbitB] at hb
    exact hpq hb
  · intro v e he
    obtain ⟨a, rfl, hadj⟩ := exInc_form he
    obtain ⟨p, s, hps⟩ := exAdj_step m r hadj
    refine ⟨s(v, v + exStep m ((p.1, !p.2), s)),
      exInc_of_adj (exAdj_stepAdd m r hmr v (p.1, !p.2) s), ?_, ?_⟩
    · intro heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · have h3 : exStep m ((p.1, !p.2), s) = a - v := by
          rw [← h2]
          abel
        rw [hps] at h3
        have h4 := exStep_injective hmr h3
        have h5 := congrArg (fun x => x.1.2) h4
        cases hp2 : p.2 <;> simp_all
      · apply exStep_ne_zero hmr p s
        rw [← hps, ← h1, sub_self]
    · have hA : exRho m a = exRho m v + exRho m (a - v) := by
        rw [← map_add]
        congr 1
        abel
      have e1 : exRho m (v + exStep m ((p.1, !p.2), s)) = exRho m a := by
        rw [map_add, exRho_step, hA, hps, exRho_step]
      show (c s(exRho m v, exRho m (v + exStep m ((p.1, !p.2), s)))).val =
        (c s(exRho m v, exRho m a)).val
      rw [e1]
  · intro e _
    induction e using Sym2.ind with
    | _ u w => exact (c _).isLt

theorem ecdIndex_circulant_steps_mod_three_mul {m r : ℕ} (hr : 1 ≤ r) (hm : Odd m) (hmr : 2 * r < m)
    [NeZero m] [NeZero (3 * m)] :
    (ofSimpleGraph (SimpleGraph.circulantGraph
      (PairedCirculant.pairedSteps (n := 3 * m) (shiftedSteps m (r := r))))).ecdIndex =
        2 * (r : ℕ∞) + 1 := by
  classical
  obtain ⟨c, hc⟩ := MECD.External.vizing_properColouring (D := 2 * r)
    (SimpleGraph.circulantGraph (Set.range fun j : Fin r => ((j.val + 1 : ℕ) : ZMod m)))
    (fun v => by
      have h := circulant_natCast_generator_degree (n := m) (fun j : Fin r => j.val + 1)
        (fun i j hij => Fin.ext (by simpa using hij)) (fun j => Nat.succ_pos _)
        (fun j => by have := j.isLt; omega) v
      rw [Fintype.card_fin] at h
      convert h.le using 2)
  have hodd3 : Odd (3 * m) := Odd.mul ⟨1, rfl⟩ hm
  have hK : Graph.HasKECD (ofSimpleGraph (SimpleGraph.circulantGraph
      (PairedCirculant.pairedSteps (n := 3 * m) (shiftedSteps m (r := r))))) (2 * r + 1) :=
    (hasKECD_iff_exists_localECDColouring (Set.toFinite _)).mpr ⟨_, exLocal hmr c hc⟩
  have hupper := Graph.ecdIndex_le_of_hasKECD hK
  have hreg : ∀ v ∈ V(ofSimpleGraph (SimpleGraph.circulantGraph
      (PairedCirculant.pairedSteps (n := 3 * m) (shiftedSteps m (r := r))))),
      (ofSimpleGraph (SimpleGraph.circulantGraph
        (PairedCirculant.pairedSteps (n := 3 * m) (shiftedSteps m (r := r))))).degree v = 4 * r := by
    intro v _
    rw [PairedCirculant.pairedSteps_degree (n := 3 * m) (shiftedSteps m (r := r))
      (exShifted_injective hmr) (fun p => exShifted_pos (m := m) p)
      (fun p => exShifted_two_lt hmr p) v, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    ring
  have hlower := MECD.ecdIndex_ge_halfDegree_add_one_of_odd_order_of_fourRegular (r := r)
    (by omega) (Set.toFinite _) hreg (by simpa using hodd3)
  rcases hlower with htop | hlow
  · exfalso
    rw [htop] at hupper
    exact ENat.natCast_ne_top _ (top_le_iff.mp hupper)
  · have heq : ((2 * r + 1 : ℕ) : ℕ∞) = 2 * (r : ℕ∞) + 1 := by
      push_cast
      ring
    rw [← heq]
    exact le_antisymm hupper hlow

/-- If `a * b = 1` in `ZMod n`, then `a⁻¹ = b`. -/
theorem exInv_eq {n : ℕ} {a b : ZMod n} (h : a * b = 1) : a⁻¹ = b := by
  have hu : IsUnit a := ⟨⟨a, b, h, by rw [mul_comm]; exact h⟩, rfl⟩
  calc a⁻¹ = a⁻¹ * (a * b) := by rw [h, mul_one]
    _ = (a⁻¹ * a) * b := by rw [mul_assoc]
    _ = b := by rw [ZMod.inv_mul_of_unit a hu, one_mul]

theorem not_same_parity_one_two {n : ℕ} [NeZero n] (hn : 5 ≤ n) (h : n % 4 = 1) :
    ((2 : ZMod n) * 1⁻¹).val % 2 ≠ ((1 : ZMod n) * 2⁻¹).val % 2 := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4 * q + 1 := ⟨n / 4, by omega⟩
  have hmul : (2 : ZMod n) * ((2 * q + 1 : ℕ) : ZMod n) = 1 := by
    have e1 : (2 : ZMod n) * ((2 * q + 1 : ℕ) : ZMod n) = ((2 * (2 * q + 1) : ℕ) : ZMod n) := by
      push_cast
      ring
    rw [e1, show 2 * (2 * q + 1) = n + 1 by omega, Nat.cast_succ, ZMod.natCast_self, zero_add]
  have hinv : (2 : ZMod n)⁻¹ = ((2 * q + 1 : ℕ) : ZMod n) := exInv_eq hmul
  have hv2 : (2 : ZMod n).val = 2 := by
    have := ZMod.val_natCast n 2
    rw [Nat.cast_ofNat] at this
    rw [this, Nat.mod_eq_of_lt (by omega)]
  rw [ZMod.inv_one, mul_one, one_mul, hinv, hv2, ZMod.val_natCast,
    Nat.mod_eq_of_lt (by omega : 2 * q + 1 < n)]
  omega

theorem not_same_parity_one_three {n : ℕ} [NeZero n] (hn : 7 ≤ n) (h : n % 6 = 5) :
    ((3 : ZMod n) * 1⁻¹).val % 2 ≠ ((1 : ZMod n) * 3⁻¹).val % 2 := by
  obtain ⟨q, hq⟩ : ∃ q, n = 6 * q + 5 := ⟨n / 6, by omega⟩
  have hmul : (3 : ZMod n) * ((2 * q + 2 : ℕ) : ZMod n) = 1 := by
    have e1 : (3 : ZMod n) * ((2 * q + 2 : ℕ) : ZMod n) = ((3 * (2 * q + 2) : ℕ) : ZMod n) := by
      push_cast
      ring
    rw [e1, show 3 * (2 * q + 2) = n + 1 by omega, Nat.cast_succ, ZMod.natCast_self, zero_add]
  have hinv : (3 : ZMod n)⁻¹ = ((2 * q + 2 : ℕ) : ZMod n) := exInv_eq hmul
  have hv3 : (3 : ZMod n).val = 3 := by
    have := ZMod.val_natCast n 3
    rw [Nat.cast_ofNat] at this
    rw [this, Nat.mod_eq_of_lt (by omega)]
  rw [ZMod.inv_one, mul_one, one_mul, hinv, hv3, ZMod.val_natCast,
    Nat.mod_eq_of_lt (by omega : 2 * q + 2 < n)]
  omega

end MECD.CirculantExamples
