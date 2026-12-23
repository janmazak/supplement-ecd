module

public import MECD.ConnectivityPaper
public import MECD.MeredithConnectivity
public import MECD.TextClaimsConnectivity
public import Cubic.Multigraph.Girth.Egirth
public import Cubic.Multigraph.VertexEdgeConnectivity

@[expose] public section

/-!
# Definitions for Section 8 (raising the degree and the girth)

* `Gadgets H W F`: a marking of `H` with one gadget per vertex; `Gadgets.graph` is the paper's `G`.
* `TransferGadget K root s k r g`: the properties of one gadget used in `thm:index-transfer`.
* `CycRun G φ ε`: a cycle given by cyclic sequences of vertices and edges.
* `IsCycleOn C U`: the simple graph `C` is a cycle on exactly the vertex set `U`.
* `IsEdgeConnectivity G l`: `l` is the size of a smallest edge cut of `G`.
-/

namespace MECD.Section8

open Graph

variable {α β W F : Type*}

/-- `l` is the edge connectivity: no cut is smaller and some cut has `l` edges. -/
def IsEdgeConnectivity (G : Graph α β) (l : ℕ) : Prop :=
  G.EdgeConnAtLeast l ∧
    ∃ A : Set α, A.Nonempty ∧ A ⊂ V(G) ∧ (G.edgeBoundary A).ncard = l

/-- A marking of `H` (one incident edge `mark x` at each vertex `x`) with a gadget `K x` at each
vertex. The vertex `x` of `H` becomes `root x`, and the marked end moves to `s x`. -/
structure Gadgets (H : Graph α β) (W F : Type*) where
  mark : α → β
  mark_inc : ∀ x ∈ V(H), H.Inc (mark x) x
  K : α → Graph W F
  root : α → W
  s : α → W
  root_mem : ∀ x ∈ V(H), root x ∈ V(K x)
  s_mem : ∀ x ∈ V(H), s x ∈ V(K x)
  root_ne_s : ∀ x ∈ V(H), root x ≠ s x

namespace Gadgets

variable {H : Graph α β} (R : Gadgets H W F)

open Classical in
/-- The vertex of the gadget at `x` that receives the end at `x` of the edge `e`. -/
noncomputable def port (x : α) (e : β) : W := if R.mark x = e then R.s x else R.root x

theorem port_mem {x : α} (hx : x ∈ V(H)) (e : β) : R.port x e ∈ V(R.K x) := by
  unfold port
  split
  · exact R.s_mem x hx
  · exact R.root_mem x hx

/-- The graph `G` of the paper: the edges of `H` with their marked ends moved, and the gadgets. -/
def graph : Graph (α × W) (β ⊕ (α × F)) where
  vertexSet := {p | p.1 ∈ V(H) ∧ p.2 ∈ V(R.K p.1)}
  IsLink f p q := match f with
    | .inl e => H.IsLink e p.1 q.1 ∧ p.2 = R.port p.1 e ∧ q.2 = R.port q.1 e
    | .inr (x, f) => x ∈ V(H) ∧ p.1 = x ∧ q.1 = x ∧ (R.K x).IsLink f p.2 q.2
  isLink_symm := by
    rintro (e | ⟨x, f⟩) _
    · exact ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
    · exact ⟨fun _ _ h => ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro (e | ⟨x, f⟩) ⟨a, i⟩ ⟨b, j⟩ ⟨c, l⟩ ⟨d, m⟩ h1 h2
    · obtain ⟨h1, h1a, h1b⟩ := h1
      obtain ⟨h2, h2a, h2b⟩ := h2
      dsimp only at *
      subst h1a h1b h2a h2b
      rcases H.eq_or_eq_of_isLink_of_isLink h1 h2 with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h])
    · obtain ⟨-, rfl, h1b, h1⟩ := h1
      obtain ⟨-, h2a, h2b, h2⟩ := h2
      dsimp only at *
      subst h2a h2b
      rcases (R.K _).eq_or_eq_of_isLink_of_isLink h1 h2 with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h])
  left_mem_of_isLink := by
    rintro (e | ⟨x, f⟩) ⟨a, i⟩ ⟨b, j⟩ h
    · obtain ⟨h1, h2, -⟩ := h
      dsimp only at *
      exact ⟨h1.left_mem, by dsimp only; rw [h2]; exact R.port_mem h1.left_mem e⟩
    · obtain ⟨hx, rfl, -, h⟩ := h
      exact ⟨hx, h.left_mem⟩

theorem isLink_inl {e : β} {p q : α × W} : R.graph.IsLink (.inl e) p q ↔
    H.IsLink e p.1 q.1 ∧ p.2 = R.port p.1 e ∧ q.2 = R.port q.1 e := Iff.rfl

theorem isLink_inr {x : α} {f : F} {p q : α × W} : R.graph.IsLink (.inr (x, f)) p q ↔
    x ∈ V(H) ∧ p.1 = x ∧ q.1 = x ∧ (R.K x).IsLink f p.2 q.2 := Iff.rfl

theorem mem_vertexSet {p : α × W} : p ∈ V(R.graph) ↔ p.1 ∈ V(H) ∧ p.2 ∈ V(R.K p.1) := Iff.rfl

/-- The vertex set `V_x` of the gadget at `x`, as a subset of `V(G)`. -/
def fibre (x : α) : Set (α × W) := {p | p.1 = x ∧ p.2 ∈ V(R.K x)}

/-- The edge `e` of `H` is marked at some vertex. -/
def Marked (e : β) : Prop := ∃ x ∈ V(H), R.mark x = e

end Gadgets

/-- The colouring of a gadget by its edge-disjoint pieces with alternating bits. Class 0 is the path
from `root` to `s`, classes `1, ..., k - r` are the cycles through `root`, and classes
`k - r + 1, ..., k` are the cycles avoiding `root`. -/
structure GadgetColouring (K : Graph W F) (root s : W) (k r : ℕ) (col : F → ℕ × Bool) : Prop where
  lt : ∀ e ∈ E(K), (col e).1 < k + 1
  alt : ∀ v e h, K.Inc e v → K.Inc h v → e ≠ h → (col e).1 = (col h).1 → (col e).2 ≠ (col h).2
  partner : ∀ v e, K.Inc e v → ((col e).1 ≠ 0 ∨ (v ≠ root ∧ v ≠ s)) →
    ∃ h, K.Inc h v ∧ h ≠ e ∧ (col h).1 = (col e).1
  root_class : ∀ e, K.Inc e root → (col e).1 ≤ k - r
  /-- The path has one edge at each end, and the two end edges have opposite bits. -/
  path_ends : ∃ p₀ p₁, K.Inc p₀ root ∧ (col p₀).1 = 0 ∧ (∀ e, K.Inc e root → (col e).1 = 0 → e = p₀) ∧
    K.Inc p₁ s ∧ (col p₁).1 = 0 ∧ (∀ e, K.Inc e s → (col e).1 = 0 → e = p₁) ∧
    (col p₀).2 ≠ (col p₁).2

/-- The structural properties used for the construction of prescribed order.
They hold for gadgets of either parity. -/
structure GadgetCore (K : Graph W F) (root s : W) (k r g : ℕ) : Prop where
  simple : K.Simple
  finite_vertices : V(K).Finite
  finite_edges : E(K).Finite
  three_le : 3 ≤ V(K).ncard
  root_mem : root ∈ V(K)
  s_mem : s ∈ V(K)
  root_ne_s : root ≠ s
  degree_root : K.degree root = 2 * (k - r) + 1
  degree_s : K.degree s + 1 = 2 * k
  degree_other : ∀ v ∈ V(K), v ≠ root → v ≠ s → K.degree v = 2 * k
  girth : K.GirthAtLeast g
  /-- The distance from `root` to `s` is at least `g - 1`. -/
  far : ∀ p : K.Walk root s, g ≤ p.length + 1
  connected : K.Connected
  connected_delete : ∀ v ∈ V(K), (K.induce (V(K) \ {v})).Connected
  /-- A cut that splits the gadget. -/
  cut : ∀ A : Set W, ∀ u ∈ V(K), ∀ v ∈ V(K), u ∈ A → v ∉ A →
    2 * (k - r) + 1 ≤ (K.edgeBoundary A).ncard

/-- The index transfer additionally uses the even order and a colouring of the gadget. -/
structure TransferGadget (K : Graph W F) (root s : W) (k r g : ℕ) : Prop
    extends GadgetCore K root s k r g where
  even_order : Even V(K).ncard
  colouring : ∃ col, GadgetColouring K root s k r col

/-- A cycle in `G` given by cyclic sequences of distinct vertices and distinct edges. -/
structure CycRun {m : ℕ} (G : Graph α β) (φ : ZMod m → α) (ε : ZMod m → β) : Prop where
  vertex_inj : Function.Injective φ
  edge_inj : Function.Injective ε
  link : ∀ i, G.IsLink (ε i) (φ i) (φ (i + 1))

/-- The simple graph `C` is a cycle whose vertex set is exactly `U`. -/
def IsCycleOn {V : Type*} (C : SimpleGraph V) (U : Set V) : Prop :=
  ∃ (m : ℕ) (φ : ZMod m → V), 3 ≤ m ∧ Function.Injective φ ∧ Set.range φ = U ∧
    ∀ a b, C.Adj a b ↔ ∃ i, (a = φ i ∧ b = φ (i + 1)) ∨ (b = φ i ∧ a = φ (i + 1))

/-- The Moore bound `M(d, R)` of the paper. -/
def moore (d R : ℕ) : ℕ := 1 + d * ∑ i ∈ Finset.range R, (d - 1) ^ i

end MECD.Section8
