/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import BergeLib.Berge
public import GallaiEdmondsLib.GallaiEdmonds

/-!
# Proofs of the statements in `Challenge.lean`

The definitions below are verbatim copies of those in `Challenge.lean`; they coincide with those
of `BergeLib/Berge.lean` (namespace `BergeMatching`), where the theorems are proved: the
Tutte–Berge inequality and formula by adding universal vertices and applying Mathlib's Tutte
theorem, and Berge's theorem by two inductions (along the augmenting path, and on the size of a
larger matching).

The Gallai–Edmonds theorem (version 2) is proved in `GallaiEdmondsLib/` (namespace
`GallaiEdmonds`), on top of `BergeLib/`; its definitions are the library's own and are
reproduced verbatim in `Challenge.lean`.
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
      ¬ ∃ (u v : V) (p : G.Walk u v), IsAugmentingPath M p :=
  BergeMatching.isMaximum_iff_not_exists_augmenting hM

/-- **Weak Tutte–Berge inequality.** For every matching `M` and vertex set `U` of a finite graph,
`2 |M| + odd(G − U) ≤ |V| + |U|`. -/
theorem two_mul_card_add_le [Finite V] {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching)
    (U : Set V) : 2 * M.edgeSet.ncard + oddCount G U ≤ Nat.card V + U.ncard :=
  BergeMatching.two_mul_card_add_le hM U

/-- **The Tutte–Berge formula.** A finite graph has a matching `M` and a vertex set `U` with
`2 |M| + odd(G − U) = |V| + |U|`. -/
theorem exists_tutte_berge [Finite V] (G : SimpleGraph V) :
    ∃ (M : G.Subgraph) (U : Set V), M.IsMatching ∧
      2 * M.edgeSet.ncard + oddCount G U = Nat.card V + U.ncard :=
  BergeMatching.exists_tutte_berge G

end BergeTheorem

/-! ### The Gallai–Edmonds structure theorem (version 2) -/

namespace GallaiEdmondsTheorem

open GallaiEdmonds

variable {V : Type*} (G : SimpleGraph V)

/-- Every connected component of `G[D(G)]` is factor-critical. -/
theorem factorCritical [Finite V] (c : (G.induce (setD G)).ConnectedComponent) :
    ∀ v ∈ compSet G c, HasPerfectMatchingOn G (compSet G c \ {v}) :=
  GallaiEdmonds.factorCritical G c

/-- `G[C(G)]` has a perfect matching. -/
theorem perfectMatching_C [Finite V] : HasPerfectMatchingOn G (setC G) :=
  GallaiEdmonds.perfectMatching_C G

/-- The structure of every maximum matching. -/
theorem maximumMatching_structure [Finite V] {M : G.Subgraph} (hM : IsMaximumMatching G M) :
    (∀ v ∈ setC G, ∃ w ∈ setC G, M.Adj v w) ∧
    (∀ a ∈ setA G, ∃ u ∈ setD G, M.Adj a u) ∧
    (∀ a ∈ setA G, ∀ a' ∈ setA G, ∀ u u' : ↥(setD G), a ≠ a' → M.Adj a u → M.Adj a' u' →
      (G.induce (setD G)).connectedComponentMk u ≠
        (G.induce (setD G)).connectedComponentMk u') ∧
    (∀ c : (G.induce (setD G)).ConnectedComponent, ∀ v ∈ compSet G c, ∀ w ∈ compSet G c,
      v ≠ w → (∃ x ∈ compSet G c, M.Adj v x) ∨ (∃ x ∈ compSet G c, M.Adj w x)) :=
  GallaiEdmonds.maximumMatching_structure G hM

/-- **The Gallai–Edmonds formula.** For every maximum matching `M`,
`2|M| + c(D(G)) = |V| + |A(G)|`. -/
theorem two_mul_card_add [Finite V] {M : G.Subgraph} (hM : IsMaximumMatching G M) :
    2 * M.edgeSet.ncard + Nat.card (G.induce (setD G)).ConnectedComponent =
      Nat.card V + (setA G).ncard :=
  GallaiEdmonds.two_mul_card_add G hM

end GallaiEdmondsTheorem
