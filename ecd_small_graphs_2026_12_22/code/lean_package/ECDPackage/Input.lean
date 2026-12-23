import Std

namespace ECDPackage

/-- Raw graph data. Each array position names a distinct edge. -/
structure EdgeList where
  order : Nat
  edges : Array (Nat × Nat)
  deriving Repr, Inhabited

private def tokens (input : String) : Array String :=
  (input.splitToList Char.isWhitespace).filter (fun word => !word.isEmpty) |>.toArray

/-- Parse a nonempty string of ASCII decimal digits. Leading zeros are allowed. -/
def parseDecimalNat? (s : String) : Option Nat :=
  if !s.isEmpty && s.all Char.isDigit then s.toNat? else none

private def natural (s : String) : Except String Nat :=
  match parseDecimalNat? s with
  | some n => .ok n
  | none => .error s!"expected a nonnegative decimal integer, got {reprStr s}"

private def parseEdgeListWithParallelEdges (allowParallelEdges : Bool)
    (input : String) : Except String EdgeList := do
  let ts := tokens input
  if ts.size < 2 then throw "expected the vertex and edge counts"
  let n ← natural ts[0]!
  let m ← natural ts[1]!
  if ts.size != 2 + 2 * m then
    throw s!"expected {2 + 2 * m} integers for one graph, got {ts.size} tokens"
  let mut edges := #[]
  let mut seen : Std.HashSet (Nat × Nat) := {}
  for i in [:m] do
    let u ← natural ts[2 + 2 * i]!
    let v ← natural ts[3 + 2 * i]!
    if u ≥ n || v ≥ n then throw s!"edge endpoint out of range: ({u}, {v}) for order {n}"
    if u == v then throw s!"loop at vertex {u}"
    let key := if u < v then (u, v) else (v, u)
    if seen.contains key && !allowParallelEdges then
      throw s!"duplicate edge: ({u}, {v})"
    seen := seen.insert key
    edges := edges.push (u, v)
  return ⟨n, edges⟩

/-- Parse `showg -q -e` output for one simple graph. -/
def parseEdgeList (input : String) : Except String EdgeList :=
  parseEdgeListWithParallelEdges false input

/-- Parse `n m` and `m` endpoint pairs as a loopless multigraph.
Repeated pairs represent distinct parallel edges. -/
def parseMultigraphEdgeList (input : String) : Except String EdgeList :=
  parseEdgeListWithParallelEdges true input

end ECDPackage
