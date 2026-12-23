import ECDPackage

open ECDPackage

private def parseBound (s : String) : IO Nat :=
  match parseDecimalNat? s with
  | some k => pure k
  | none => throw <| IO.Error.userError s!"invalid nonnegative colour bound: {reprStr s}"

private def readGraph (path : String) (allowParallelEdges : Bool) : IO EdgeList := do
  let input ← try
    IO.FS.readFile path
  catch error =>
    throw <| IO.Error.userError s!"could not read edge list {reprStr path}: {error}"
  let parsed := if allowParallelEdges then parseMultigraphEdgeList input else parseEdgeList input
  match parsed with
  | .ok g => pure g
  | .error err => throw <| IO.Error.userError s!"invalid edge list: {err}"

-- The proof argument ties the printed labels to a checked colouring.
private def printColouring (g : EdgeList) (k : Nat)
    (label : Fin g.edges.size → HalfColour k)
    (_verified : IsECDColouring g k label) : IO Unit := do
  IO.println s!"SAT (Lean-checked {k}-ecd colouring)"
  for e in List.finRange g.edges.size do
    let (u, v) := g.edges[e.val]
    let half := label e
    let colour := 2 * half.1.val + if half.2 then 2 else 1
    IO.println s!"{u} {v} {colour}"

-- Only a proof of nonexistence reaches this output.
private def printNoColouring (g : EdgeList) (k : Nat)
    (_verified : ¬ ∃ label : Fin g.edges.size → HalfColour k,
      IsECDColouring g k label) : IO Unit := do
  IO.println s!"UNSAT (Lean-checked: no {k}-ecd colouring)"

private def checkGraph (path bound : String) (allowParallelEdges : Bool := false) : IO Unit := do
  let k ← parseBound bound
  let graph ← readGraph path allowParallelEdges
  let effectiveBound := min k graph.edges.size
  let cnf := encode graph effectiveBound
  let equivalence := (exists_isECDColouring_iff_min_edges graph k).trans
    (encode_sat_iff_isECDColouring graph effectiveBound)
  let result ← solve cnf
  match result with
  | .sat assignment hSat =>
      let hSem := (encode_eval_iff graph effectiveBound assignment).mp hSat
      let label := assignmentLabel graph effectiveBound assignment hSem.1
      have hECD := assignmentLabel_isECDColouring graph effectiveBound assignment hSem
      let hle : effectiveBound ≤ k := Nat.min_le_left _ _
      printColouring graph k (fun e => (Fin.castLE hle (label e).1, (label e).2))
        (hECD.widen hle)
  | .unsat hUnsat =>
      have hNoSat : ¬ ∃ a : Nat → Bool, cnf.eval a = true := by
        intro h
        obtain ⟨a, ha⟩ := h
        have hf := hUnsat a
        rw [ha] at hf
        cases hf
      have hNoECD : ¬ ∃ label : Fin graph.edges.size → HalfColour k,
          IsECDColouring graph k label := by
        intro h
        exact hNoSat (equivalence.mp h)
      printNoColouring graph k hNoECD

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | [path, bound] => checkGraph path bound
    | ["--multigraph", path, bound] => checkGraph path bound true
    | _ => throw <| IO.Error.userError "usage: ecd-check [--multigraph] EDGE-LIST K"
    return 0
  catch error =>
    IO.eprintln s!"ecd-check: {error}"
    return 1
