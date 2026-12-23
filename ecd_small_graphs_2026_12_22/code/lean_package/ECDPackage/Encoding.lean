import ECDPackage.Input

namespace ECDPackage

open Std.Sat

/-- The half-colour assigned to an edge: its colour and its endpoint parity. -/
abbrev HalfColour (k : Nat) := Fin k × Bool

def halfColours (k : Nat) : List (HalfColour k) :=
  (List.finRange k).flatMap fun c => [(c, false), (c, true)]

/-- A natural-number variable identifies an edge and one of its half-colours. -/
def halfColourVar (k : Nat) (e : Nat) (s : HalfColour k) : Nat :=
  2 * (k * e + s.1.val) + s.2.toNat

/-- The variable numbering does not identify two distinct edge half-colours when `k > 0`. -/
theorem halfColourVar_injective {k e f : Nat} {s t : HalfColour k} (hk : 0 < k)
    (h : halfColourVar k e s = halfColourVar k f t) : e = f ∧ s = t := by
  have hs : s.2.toNat < 2 := by cases s.2 <;> decide
  have ht : t.2.toNat < 2 := by cases t.2 <;> decide
  unfold halfColourVar at h
  have hpar := congrArg (· % 2) h
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at hpar
  have hp : s.2 = t.2 := by
    cases h1 : s.2 <;> cases h2 : t.2 <;> simp_all
  have hcode := congrArg (· / 2) h
  simp only [Nat.mul_add_div (by decide : 0 < 2), Nat.div_eq_of_lt hs,
    Nat.div_eq_of_lt ht, Nat.add_zero] at hcode
  have he := congrArg (· / k) hcode
  simp only [Nat.mul_add_div hk, Nat.div_eq_of_lt s.1.isLt,
    Nat.div_eq_of_lt t.1.isLt, Nat.add_zero] at he
  have hc := congrArg (· % k) hcode
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt s.1.isLt,
    Nat.mod_eq_of_lt t.1.isLt] at hc
  exact ⟨he, Prod.ext (Fin.ext hc) hp⟩

def positive (v : Nat) : Nat × Bool := (v, true)
def negative (v : Nat) : Nat × Bool := (v, false)

def clause (xs : List (Nat × Bool)) : CNF.Clause Nat :=
  CNF.Clause.ofLiterals xs

def exactlyOneClauses (k e : Nat) : List (CNF.Clause Nat) :=
  let ss := halfColours k
  clause (ss.map fun s => positive (halfColourVar k e s)) ::
    ss.flatMap fun s =>
      (ss.filter fun t => decide (halfColourVar k e s < halfColourVar k e t)).map fun t =>
        clause [negative (halfColourVar k e s), negative (halfColourVar k e t)]

def incident (g : EdgeList) (v e : Nat) : Bool := Id.run do
  let (x, y) := g.edges[e]!
  return x == v || y == v

def incidentEdges (g : EdgeList) (v : Nat) : List Nat :=
  (List.range g.edges.size).filter (fun e => incident g v e)

/-- Vertices at which an incidence clause can be generated. The range filter preserves
the local criterion even on raw edge lists supplied directly to the library. -/
def incidentVertices (g : EdgeList) : List Nat :=
  ((g.edges.toList.flatMap fun (u, v) => [u, v]).filter (· < g.order)).eraseDups

def sameHalfClauses (g : EdgeList) (k : Nat) : List (CNF.Clause Nat) :=
  (incidentVertices g).flatMap fun v =>
    let es := incidentEdges g v
    es.flatMap fun e => es.flatMap fun f =>
      if e < f then
        (halfColours k).map fun s =>
          clause [negative (halfColourVar k e s), negative (halfColourVar k f s)]
      else []

def oppositePartnerClauses (g : EdgeList) (k : Nat) : List (CNF.Clause Nat) :=
  (incidentVertices g).flatMap fun v =>
    let es := incidentEdges g v
    es.flatMap fun e =>
      (halfColours k).map fun s =>
        clause ([negative (halfColourVar k e s)] ++
          (es.filter (· != e)).map fun f =>
            positive (halfColourVar k f (s.1, not s.2)))

/-- The edge-selection and incidence clauses, in DIMACS emission order. -/
def encodeClauses (g : EdgeList) (k : Nat) : List (CNF.Clause Nat) :=
  (List.range g.edges.size).flatMap (exactlyOneClauses k) ++
    sameHalfClauses g k ++ oppositePartnerClauses g k

/-- The bounded-ECD CNF, using one variable for each edge and half-colour. -/
def encode (g : EdgeList) (k : Nat) : CNF Nat := ⟨(encodeClauses g k).toArray⟩

/-- The local criterion from `prop:ecd-colouring-characterization`: incident edges in one
colour class have opposite parities, and each incident edge has exactly one other incident
edge in its colour class. It describes an ECD colouring of a simple graph when the edge
list has distinct nonloop edges and all endpoints are within the declared order. -/
def IsECDColouring (g : EdgeList) (k : Nat)
    (label : Fin g.edges.size → HalfColour k) : Prop :=
  (∀ v : Fin g.order, ∀ e f : Fin g.edges.size,
      incident g v e.val = true → incident g v f.val = true → e ≠ f →
      (label e).1 = (label f).1 → (label e).2 ≠ (label f).2) ∧
  (∀ v : Fin g.order, ∀ e : Fin g.edges.size,
      incident g v e.val = true →
      ∃ f : Fin g.edges.size,
        f ≠ e ∧ incident g v f.val = true ∧ (label f).1 = (label e).1 ∧
        ∀ f' : Fin g.edges.size,
          f' ≠ e → incident g v f'.val = true → (label f').1 = (label e).1 → f' = f)

/-- The four local Boolean conditions represented by the encoding clauses. -/
def EncodingSemantics (g : EdgeList) (k : Nat) (a : Nat → Bool) : Prop :=
  (∀ e : Fin g.edges.size, ∃ s : HalfColour k,
    a (halfColourVar k e.val s) = true) ∧
  (∀ e : Fin g.edges.size, ∀ s t : HalfColour k,
    a (halfColourVar k e.val s) = true →
    a (halfColourVar k e.val t) = true → s = t) ∧
  (∀ v : Fin g.order, ∀ e f : Fin g.edges.size,
    incident g v e.val = true → incident g v f.val = true → e ≠ f →
    ∀ s : HalfColour k,
      a (halfColourVar k e.val s) = true →
      a (halfColourVar k f.val s) = false) ∧
  (∀ v : Fin g.order, ∀ e : Fin g.edges.size,
    incident g v e.val = true → ∀ s : HalfColour k,
      a (halfColourVar k e.val s) = true →
      ∃ f : Fin g.edges.size, f ≠ e ∧ incident g v f.val = true ∧
        a (halfColourVar k f.val (s.1, not s.2)) = true)

end ECDPackage
