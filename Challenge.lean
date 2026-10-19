/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Berge's theorem, the Tutte–Berge formula and the Gallai–Edmonds structure theorem

For a finite simple graph `G` and a matching `M` (Mathlib's `Subgraph.IsMatching`):

* `BergeTheorem.isMaximum_iff_not_exists_augmenting`: **Berge (1957).** `M` has maximum size
  among all matchings if and only if there is no `M`-augmenting path: a path whose two distinct
  end vertices are not covered by `M` and whose edges alternate between edges outside `M` and
  edges of `M`, starting with an edge outside `M`.
* `BergeTheorem.two_mul_card_add_le`: weak Tutte–Berge inequality: for every matching `M` and
  every vertex set `U`, `2 |M| + odd(G − U) ≤ |V| + |U|`, where `odd(G − U)` is the number of
  connected components of odd order of `G − U`.
* `BergeTheorem.exists_tutte_berge`: **Tutte–Berge formula (Berge 1958).** There are a matching
  `M` and a vertex set `U` with `2 |M| + odd(G − U) = |V| + |U|`; so the maximum size of a
  matching is the minimum of `(|V| + |U| - odd(G - U)) / 2`.

**Version 2: the Gallai–Edmonds structure theorem.** Let `D(G)` be the set of vertices missed by
at least one maximum matching, `A(G)` the vertices outside `D(G)` with a neighbour in `D(G)`, and
`C(G)` the remaining vertices (`GallaiEdmonds.setD`, `setA`, `setC`; the definitions are stated
below verbatim, with the same names as in the library). Then:

* `GallaiEdmondsTheorem.factorCritical`: every connected component of `G[D(G)]` is
  factor-critical (deleting any one of its vertices leaves a set with a perfect matching).
* `GallaiEdmondsTheorem.perfectMatching_C`: `G[C(G)]` has a perfect matching.
* `GallaiEdmondsTheorem.maximumMatching_structure`: every maximum matching matches `C(G)` within
  itself, matches every vertex of `A(G)` into `D(G)`, sends distinct vertices of `A(G)` into
  distinct components of `G[D(G)]`, and leaves at most one vertex of each component of `G[D(G)]`
  unmatched within that component.
* `GallaiEdmondsTheorem.two_mul_card_add`: **the Gallai–Edmonds formula**: for every maximum
  matching `M`, `2|M| + c(D(G)) = |V| + |A(G)|`, where `c(D(G))` is the number of components of
  `G[D(G)]`.

The Mathlib definitions used in these statements are reproduced verbatim, with file and line at the
pinned Mathlib revision, in `MATHLIB_DEFINITIONS.md` at the root of this repository.
-/

@[expose] public section

open SimpleGraph

namespace BergeTheorem

variable {V : Type*}

/-- The number of connected components of odd order of `G − U` (as in Mathlib's
`SimpleGraph.IsTutteViolator`). -/
noncomputable def oddCount (G : SimpleGraph V) (U : Set V) : ℕ :=
  ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard

/-- `p` is an `M`-augmenting path: a path between two distinct vertices not covered by `M`, whose
`i`-th edge lies in `M` exactly when `i` is odd. -/
def IsAugmentingPath {G : SimpleGraph V} (M : G.Subgraph) {u v : V} (p : G.Walk u v) : Prop :=
  p.IsPath ∧ u ≠ v ∧ u ∉ M.verts ∧ v ∉ M.verts ∧
    ∀ i < p.length, (s(p.getVert i, p.getVert (i + 1)) ∈ M.edgeSet ↔ Odd i)

/-- **Berge's theorem (1957).** A matching of a finite graph is maximum if and only if there is no
augmenting path. -/
theorem isMaximum_iff_not_exists_augmenting [Finite V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) :
    (∀ M' : G.Subgraph, M'.IsMatching → M'.edgeSet.ncard ≤ M.edgeSet.ncard) ↔
      ¬ ∃ (u v : V) (p : G.Walk u v), IsAugmentingPath M p := by
  sorry

/-- **Weak Tutte–Berge inequality.** For every matching `M` and vertex set `U` of a finite graph,
`2 |M| + odd(G − U) ≤ |V| + |U|`. -/
theorem two_mul_card_add_le [Finite V] {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching)
    (U : Set V) : 2 * M.edgeSet.ncard + oddCount G U ≤ Nat.card V + U.ncard := by
  sorry

/-- **The Tutte–Berge formula.** A finite graph has a matching `M` and a vertex set `U` with
`2 |M| + odd(G − U) = |V| + |U|`. -/
theorem exists_tutte_berge [Finite V] (G : SimpleGraph V) :
    ∃ (M : G.Subgraph) (U : Set V), M.IsMatching ∧
      2 * M.edgeSet.ncard + oddCount G U = Nat.card V + U.ncard := by
  sorry

end BergeTheorem

/-! ### Gallai–Edmonds (version 2): definitions, verbatim from the library
(`GallaiEdmondsLib/GallaiEdmonds.lean`) -/

namespace GallaiEdmonds

variable {V : Type*} (G : SimpleGraph V)

/-- `M` is a maximum matching of `G`. -/
def IsMaximumMatching (M : G.Subgraph) : Prop :=
  M.IsMatching ∧ ∀ M' : G.Subgraph, M'.IsMatching → M'.edgeSet.ncard ≤ M.edgeSet.ncard

/-- `D(G)`: the vertices missed by at least one maximum matching. -/
def setD : Set V := {v | ∃ M : G.Subgraph, IsMaximumMatching G M ∧ v ∉ M.verts}

/-- `A(G)`: the vertices outside `D(G)` adjacent to a vertex of `D(G)`. -/
def setA : Set V := {v | v ∉ setD G ∧ ∃ u ∈ setD G, G.Adj u v}

/-- `C(G)`: the vertices in neither `D(G)` nor `A(G)`. -/
def setC : Set V := {v | v ∉ setD G ∧ v ∉ setA G}

/-- `S` has a perfect matching: some matching of `G` has vertex set exactly `S`. -/
def HasPerfectMatchingOn (S : Set V) : Prop :=
  ∃ M : G.Subgraph, M.IsMatching ∧ M.verts = S

/-- The vertex set of a connected component of `G[D(G)]`. -/
def compSet (c : (G.induce (setD G)).ConnectedComponent) : Set V :=
  {v | ∃ h : v ∈ setD G, (G.induce (setD G)).connectedComponentMk ⟨v, h⟩ = c}

end GallaiEdmonds

/-! ### The Gallai–Edmonds structure theorem (version 2) -/

namespace GallaiEdmondsTheorem

open GallaiEdmonds

variable {V : Type*} (G : SimpleGraph V)

/-- Every connected component of `G[D(G)]` is factor-critical. -/
theorem factorCritical [Finite V] (c : (G.induce (setD G)).ConnectedComponent) :
    ∀ v ∈ compSet G c, HasPerfectMatchingOn G (compSet G c \ {v}) := by
  sorry

/-- `G[C(G)]` has a perfect matching. -/
theorem perfectMatching_C [Finite V] : HasPerfectMatchingOn G (setC G) := by
  sorry

/-- The structure of every maximum matching. -/
theorem maximumMatching_structure [Finite V] {M : G.Subgraph} (hM : IsMaximumMatching G M) :
    (∀ v ∈ setC G, ∃ w ∈ setC G, M.Adj v w) ∧
    (∀ a ∈ setA G, ∃ u ∈ setD G, M.Adj a u) ∧
    (∀ a ∈ setA G, ∀ a' ∈ setA G, ∀ u u' : ↥(setD G), a ≠ a' → M.Adj a u → M.Adj a' u' →
      (G.induce (setD G)).connectedComponentMk u ≠
        (G.induce (setD G)).connectedComponentMk u') ∧
    (∀ c : (G.induce (setD G)).ConnectedComponent, ∀ v ∈ compSet G c, ∀ w ∈ compSet G c,
      v ≠ w → (∃ x ∈ compSet G c, M.Adj v x) ∨ (∃ x ∈ compSet G c, M.Adj w x)) := by
  sorry

/-- **The Gallai–Edmonds formula.** For every maximum matching `M`,
`2|M| + c(D(G)) = |V| + |A(G)|`. -/
theorem two_mul_card_add [Finite V] {M : G.Subgraph} (hM : IsMaximumMatching G M) :
    2 * M.edgeSet.ncard + Nat.card (G.induce (setD G)).ConnectedComponent =
      Nat.card V + (setA G).ncard := by
  sorry

end GallaiEdmondsTheorem
