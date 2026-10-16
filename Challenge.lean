/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Berge's augmenting path theorem and the Tutte–Berge formula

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
