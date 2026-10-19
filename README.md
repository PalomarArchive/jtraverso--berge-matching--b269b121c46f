# Berge's theorem, the Tutte–Berge formula and the Gallai–Edmonds theorem in Lean 4

Author and maintainer: **Juan Pablo Traverso Gianini**. Licence: Apache-2.0 (see `LICENSE`).

This repository formalizes, for finite simple graphs:

1. **Berge's theorem (1957).** A matching `M` is maximum if and only if there is no `M`-augmenting
   path (`BergeTheorem.isMaximum_iff_not_exists_augmenting`).
2. **Weak Tutte–Berge inequality.** For every matching `M` and vertex set `U`,
   `2 |M| + odd(G − U) ≤ |V| + |U|` (`BergeTheorem.two_mul_card_add_le`). Here `odd(G − U)` is
   the number of odd-order connected components of `G − U`, counted as in Mathlib's
   `IsTutteViolator`.
3. **Tutte–Berge formula (Berge 1958).** Some matching `M` and vertex set `U` give equality
   (`BergeTheorem.exists_tutte_berge`). So the maximum size of a matching is
   `min_U (|V| + |U| − odd(G − U)) / 2`.

An `M`-augmenting path is a path between two distinct vertices not covered by `M` whose `i`-th
edge lies in `M` exactly when `i` is odd. Matchings are Mathlib's `Subgraph.IsMatching`.

**Version 2** adds the **Gallai–Edmonds structure theorem** (Gallai 1963–64, Edmonds 1965). Let
`D(G)` be the set of vertices missed by at least one maximum matching, `A(G)` the vertices outside
`D(G)` with a neighbour in `D(G)`, and `C(G)` the rest (`GallaiEdmonds.setD`, `setA`, `setC`).

4. Every connected component of `G[D(G)]` is factor-critical: deleting any one of its vertices
   leaves a set with a perfect matching (`GallaiEdmondsTheorem.factorCritical`).
5. `G[C(G)]` has a perfect matching (`GallaiEdmondsTheorem.perfectMatching_C`).
6. Every maximum matching matches `C(G)` within itself, matches each vertex of `A(G)` into `D(G)`,
   sends distinct vertices of `A(G)` into distinct components of `G[D(G)]`, and leaves at most one
   vertex of each component of `G[D(G)]` unmatched within it
   (`GallaiEdmondsTheorem.maximumMatching_structure`).
7. **The Gallai–Edmonds formula**: for every maximum matching `M`,
   `2|M| + c(D(G)) = |V| + |A(G)|`, where `c(D(G))` is the number of components of `G[D(G)]`
   (`GallaiEdmondsTheorem.two_mul_card_add`).

A set `S` has a perfect matching if some matching of `G` has vertex set exactly `S`. Mathlib has
Tutte's theorem but not this structure theorem. The definitions are stated in `Challenge.lean`
verbatim, with the same names as in the library. `comparator.json` selects only the theorems; the
definitions are not selected separately and enter the check only as part of the theorem
statements that use them.

## Files

- [`Challenge.lean`](Challenge.lean): the audited statements. It imports only Mathlib.
- [`Solution.lean`](Solution.lean), [`BergeLib/Berge.lean`](BergeLib/Berge.lean) and
  (version 2) `GallaiEdmondsLib/`: the proofs.
- [`comparator.json`](comparator.json): the theorems that are compared.
- [`MATHLIB_DEFINITIONS.md`](MATHLIB_DEFINITIONS.md): verbatim copies of the Mathlib definitions
  used.
- [`formalization.yaml`](formalization.yaml): provenance, sources and process.

## How the proofs go

* **Weak inequality.**
  1. Add one new vertex for each vertex left uncovered by `M`, and make the new vertices adjacent
     to everything.
  2. `M`, together with a matching of each uncovered vertex to its own new vertex, is a perfect
     matching of the enlarged graph.
  3. Mathlib's `not_isTutteViolator_of_isPerfectMatching`, applied to `U` together with all the
     new vertices, gives the bound.
* **Formula.**
  1. Take `U₀` maximising `odd(G − U) − |U|`, and let `d` be that maximum.
  2. Add `d` universal vertices. A parity argument together with the choice of `d` shows that
     the enlarged graph has no Tutte violator.
  3. Mathlib's Tutte theorem then gives a perfect matching. Restricting it to `G` gives a
     matching with `2|M| ≥ |V| − d`, and the weak inequality gives equality.
* **Berge.**
  - If there is an augmenting path, switch the matched and unmatched edges along it. This is an
    induction along the path, and it gives a larger matching.
  - If `M` is not maximum, take a larger matching and induct on its size, removing matched pairs,
    to build an augmenting path.
* **Gallai–Edmonds** (version 2, `GallaiEdmondsLib/`, on top of `BergeLib/`).
  1. Call `U` a barrier if it attains the maximum of `odd(G − U) − |U|` (so equality holds in the
     Tutte–Berge formula). Equality forces every maximum matching to match `U` into distinct odd
     components of `G − U`, to be perfect on the even components, and to be near-perfect on each
     odd component.
  2. Among all barriers take one minimising the number of vertices in odd components. Tutte–Berge
     inside an odd component shows that it is factor-critical. A surplus argument shows that
     every set `s ⊆ U` is adjacent to at least `|s|` odd components other than any given one.
  3. Hall's theorem (from Mathlib) then matches `U` into odd components avoiding any given one.
     So every vertex of an odd component is missed by some maximum matching.
  4. Hence `D(G)` is the union of the odd components, `A(G) = U` and `C(G)` is the union of the
     even components, and the four statements follow.

## Sources

* C. Berge, *Two theorems in graph theory*, Proc. Nat. Acad. Sci. USA 43 (1957) 842–844,
  doi:10.1073/pnas.43.9.842.
* C. Berge, *Sur le couplage maximum d'un graphe*, C. R. Acad. Sci. Paris 247 (1958) 258–259.
* W. T. Tutte, *The factorization of linear graphs*, J. London Math. Soc. 22 (1947) 107–111,
  doi:10.1112/jlms/s1-22.2.107. This is the source of the theorem used, which is already in
  Mathlib.
* T. Gallai, *Kritische Graphen II*, Magyar Tud. Akad. Mat. Kutató Int. Közl. 8 (1963) 373–395,
  and *Maximale Systeme unabhängiger Kanten*, ibid. 9 (1964) 401–413.
* J. Edmonds, *Paths, trees, and flowers*, Canad. J. Math. 17 (1965) 449–467,
  doi:10.4153/CJM-1965-045-4.
* L. Lovász, M. D. Plummer, *Matching Theory*, AMS Chelsea (2009), doi:10.1090/chel/367
  (Chapter 3).

## Authorship and use of AI

The author chose the results. The statements and proof plans were written with Claude in Claude
Code; the statements of version 2 were first checked exhaustively on all graphs with at most
seven vertices. Harmonic's Aristotle produced the proofs (one run for each version), which were
audited and rebuilt locally. Lean
checks everything mechanically. See `formalization.yaml`.

## Building

Lean `v4.35.0-rc3`, Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`:

```bash
lake exe cache get
lake build
```
