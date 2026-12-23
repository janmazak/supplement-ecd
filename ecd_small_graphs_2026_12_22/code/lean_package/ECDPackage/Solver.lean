import Std.Sat.CNF.Dimacs
import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

namespace ECDPackage

open Std.Sat
open Std.Tactic.BVDecide

/-- A checked assignment or a proof of unsatisfiability. -/
inductive CheckedResult (cnf : CNF Nat) where
  | sat (assignment : Nat → Bool) (satisfies : cnf.eval assignment = true)
  | unsat (proof : cnf.Unsat)

/-- An empty clause is a direct, kernel-checked certificate of unsatisfiability. -/
theorem unsat_of_empty_clause_mem (cnf : CNF Nat)
    (h : (CNF.Clause.empty : CNF.Clause Nat) ∈ cnf.clauses) : cnf.Unsat := by
  intro assignment
  change cnf.eval assignment = false
  have hnot : cnf.eval assignment ≠ true := by
    intro heval
    have hall := Array.all_eq_true_iff_forall_mem.mp heval
    have hempty := hall _ h
    simp at hempty
  cases heval : cnf.eval assignment <;> simp_all

private def diagnosticExcerpt (s : String) : String :=
  let preview := (s.take 513).toString
  if preview.length > 512 then reprStr (preview.take 512).toString ++ " (truncated)"
  else reprStr preview

private def bundledCadical : IO System.FilePath := do
  let out ← IO.Process.output { cmd := "lean", args := #["--print-prefix"] }
  if out.exitCode != 0 then
    throw <| IO.Error.userError
      s!"lean --print-prefix exited {out.exitCode}; stderr: {diagnosticExcerpt out.stderr}"
  let toolchainRoot := out.stdout.trimAscii.toString
  if toolchainRoot.isEmpty then throw <| IO.Error.userError "Lean returned an empty toolchain prefix"
  if toolchainRoot.contains '\n' || toolchainRoot.contains '\r' then
    throw <| IO.Error.userError
      s!"lean --print-prefix returned multiple lines: {diagnosticExcerpt out.stdout}"
  let solver := System.FilePath.mk toolchainRoot / "bin" / "cadical"
  unless ← solver.pathExists do
    throw <| IO.Error.userError s!"the active Lean toolchain has no CaDiCaL binary at {solver}"
  return solver

private def checkTempDir : IO Unit := do
  if let some path ← IO.getEnv "TMPDIR" then
    unless path.isEmpty do
      -- Lean 4.35.0 can crash if its temporary-directory base is missing.
      unless ← (System.FilePath.mk path).isDir do
        throw <| IO.Error.userError s!"TMPDIR must name an existing directory: {reprStr path}"

private def assignmentOfModel (cnf : CNF Nat) (model : Array (Bool × Nat)) : Except String (Nat → Bool) := do
  let largest := cnf.clauses.foldl
    (fun acc clause => clause.atoms.foldl Nat.max acc) 0
  let mut values : Std.HashMap Nat Bool := {}
  for (value, dimacsId) in model do
    if dimacsId == 0 then throw "SAT model contains variable zero"
    if dimacsId > largest + 1 then
      throw s!"SAT model refers to DIMACS variable {dimacsId}, beyond the declared range"
    let varId := dimacsId - 1
    match values[varId]? with
    | some old =>
      if old != value then throw s!"SAT model assigns variable {dimacsId} both values"
    | none => values := values.insert varId value
  return fun varId => (values[varId]?).getD false

private def solverLines (output : String) : List String :=
  ((output.splitOn "\n").map (fun line => line.trimAscii.toString)).filter fun line =>
    !line.isEmpty && line != "c" && !line.startsWith "c " && !line.startsWith "c\t"

/-- Parse the model lines after the SAT status, including the final zero. -/
private def parseModelLines (lines : List String) : Except String (Array (Bool × Nat)) := do
  let mut model := #[]
  let mut ended := false
  for line in lines do
    if ended then throw "unexpected output after the end of the SAT model"
    let ts := (line.splitToList Char.isWhitespace).filter (fun word => !word.isEmpty) |>.toArray
    if ts.isEmpty || ts[0]! != "v" then
      throw s!"unexpected SAT model line: {diagnosticExcerpt line}"
    if ts.size == 1 then throw "empty SAT model line"
    for i in [:ts.size - 1] do
      let token := ts[i + 1]!
      if let some literal := token.toInt? then
        if literal == 0 then
          if token != "0" || i + 1 != ts.size - 1 then
            throw "SAT model terminator must be the final token on a line"
          ended := true
        else if ended then
          throw "literal after SAT model terminator"
        else if literal > 0 then
          model := model.push (true, literal.natAbs)
        else
          model := model.push (false, literal.natAbs)
      else
        throw s!"invalid literal in SAT model: {diagnosticExcerpt token}"
  if !ended then throw "SAT model has no terminating zero"
  return model

/--
Run the CaDiCaL shipped with the active Lean toolchain on a `CNF Nat`.
SAT models are checked against the input formula. UNSAT is established by an
empty input clause or by a certificate accepted by Lean's LRAT checker.

This has no implicit time limit. Solver errors, malformed output, and invalid
or missing LRAT certificates are reported as `IO` errors.
-/
def solve (cnf : CNF Nat) : IO (CheckedResult cnf) := do
  if h : (CNF.Clause.empty : CNF.Clause Nat) ∈ cnf.clauses then
    return .unsat (unsat_of_empty_clause_mem cnf h)
  checkTempDir
  let solver ← bundledCadical
  IO.FS.withTempDir fun dir => do
    let cnfPath := dir / "problem.cnf"
    let proofPath := dir / "proof.lrat"
    IO.FS.writeFile cnfPath cnf.dimacs
    let out ← IO.Process.output {
      cmd := solver.toString
      args := #[cnfPath.toString, proofPath.toString, "--lrat", "--binary=false", "--quiet", "--shrink=0"]
    }
    let lines := solverLines out.stdout
    if lines.head? == some "s SATISFIABLE" then
      if out.exitCode != 10 then
        throw <| IO.Error.userError s!"CaDiCaL reported SAT with unexpected exit code {out.exitCode}"
      let model ← match parseModelLines (lines.drop 1) with
        | .ok assignment => pure assignment
        | .error err => throw <| IO.Error.userError s!"could not parse CaDiCaL model: {err}"
      let assignment ← match assignmentOfModel cnf model with
        | .ok assignment => pure assignment
        | .error err => throw <| IO.Error.userError err
      if h : cnf.eval assignment = true then
        return .sat assignment h
      else
        throw <| IO.Error.userError "CaDiCaL's model does not satisfy the input CNF"
    else if lines == ["s UNSATISFIABLE"] then
      if out.exitCode != 20 then
        throw <| IO.Error.userError s!"CaDiCaL reported UNSAT with unexpected exit code {out.exitCode}"
      let proof ← try
        LRAT.loadLRATProof proofPath
      catch e =>
        throw <| IO.Error.userError s!"could not load CaDiCaL's LRAT certificate: {e}"
      if h : LRAT.check proof cnf then
        return .unsat (LRAT.check_sound proof cnf h)
      else
        throw <| IO.Error.userError "CaDiCaL's LRAT certificate failed Lean's checker"
    else
      throw <| IO.Error.userError
        s!"CaDiCaL failed (exit {out.exitCode}); stdout: {diagnosticExcerpt out.stdout}; stderr: {diagnosticExcerpt out.stderr}"

end ECDPackage
